#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""TreControl — Telegram control plane and device-pairing API.

The Telegram bot manages accounts, device ownership, permissions and command
requests. A separately installed, visible Electron agent connects outbound to
this API and performs only the operations enabled by its local owner.

Security model:
- devices are paired with short-lived one-time codes;
- pairing requires a second confirmation in Telegram showing PC/OS details;
- every agent request is authenticated with a per-device bearer token;
- every Telegram action is checked against the device owner;
- Shell is OFF by default, must be enabled locally and confirmed per command;
- disabling a module cancels its queued commands immediately.

Python: 3.9+
"""

import asyncio
import hashlib
import hmac
import ipaddress
import json
import logging
import math
import os
import re
import secrets
import sqlite3
import time
import uuid
from contextlib import contextmanager
from datetime import datetime, timezone
from urllib.parse import parse_qsl
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple

import uvicorn
from aiogram import Bot, Dispatcher, F
from aiogram.exceptions import TelegramBadRequest, TelegramForbiddenError
from aiogram.filters import Command, CommandStart
from aiogram.fsm.context import FSMContext
from aiogram.fsm.state import State, StatesGroup
from aiogram.types import (
    CallbackQuery,
    InlineKeyboardButton,
    InlineKeyboardMarkup,
    KeyboardButton,
    Message,
    ReplyKeyboardMarkup,
    BufferedInputFile,
    WebAppInfo,
)
from fastapi import Depends, FastAPI, File, HTTPException, Request, UploadFile, WebSocket, WebSocketDisconnect
from fastapi.security import HTTPAuthorizationCredentials, HTTPBearer
from pydantic import BaseModel, Field


# =============================================================================
# Configuration
# =============================================================================

APP_NAME = "TreControl"
APP_VERSION = "0.2.7"
BOT_TOKEN = os.getenv("TELEGRAM_BOT_TOKEN", "").strip()
MINIAPP_URL = os.getenv("TRECONTROL_MINIAPP_URL", "").strip()
MINIAPP_ORIGIN = os.getenv("TRECONTROL_MINIAPP_ORIGIN", "https://dark-art-6e5b.zhilin-makar0009.workers.dev").strip().rstrip("/")
MINIAPP_INITDATA_MAX_AGE = 600
DB_PATH = Path(os.getenv("TRECONTROL_DB", "./data/trecontrol.sqlite3")).expanduser()
API_HOST = os.getenv("TRECONTROL_API_HOST", "0.0.0.0")
API_PORT = int(os.getenv("TRECONTROL_API_PORT", "8765"))
ONLINE_TIMEOUT_SECONDS = int(os.getenv("TRECONTROL_ONLINE_TIMEOUT", "100"))
PAIR_CODE_TTL_SECONDS = int(os.getenv("TRECONTROL_PAIR_TTL", "600"))
PAIR_BOOTSTRAP_TTL_SECONDS = int(os.getenv("TRECONTROL_BOOTSTRAP_TTL", "1800"))
COMMAND_TIMEOUT_SECONDS = int(os.getenv("TRECONTROL_COMMAND_TIMEOUT", "180"))
MAX_PENDING_COMMANDS = int(os.getenv("TRECONTROL_MAX_PENDING", "15"))
MAX_SHELL_COMMAND_LENGTH = 3000
MAX_RESULT_LENGTH = 7_400_000
MAX_SCREENSHOT_BYTES = 8 * 1024 * 1024
DEVICE_PAGE_SIZE = 8
HISTORY_LIMIT = 15

logging.basicConfig(
    level=os.getenv("TRECONTROL_LOG_LEVEL", "INFO").upper(),
    format="%(asctime)s | %(levelname)s | %(name)s | %(message)s",
)
log = logging.getLogger("trecontrol")

BOT: Optional[Bot] = None
DP = Dispatcher()
API = FastAPI(title="TreControl API", version=APP_VERSION, docs_url=None, redoc_url=None)
HTTP_BEARER = HTTPBearer(auto_error=False)
PAIR_ALPHABET = "23456789ABCDEFGHJKLMNPQRSTUVWXYZ"  # excludes 0/O/1/I

# Non-Shell modules retain the original product defaults. Shell is explicitly
# opt-in and must be enabled from the local TreControl application.
DEFAULT_MODULES: Dict[str, bool] = {
    "screenshot": True,
    "messages": True,
    "input_control": False,
    "processes": True,
    "files": True,
    "settings": True,
    "shell": False,
}

MODULE_INFO: Dict[str, Tuple[str, str]] = {
    "screenshot": ("СНИМОК ЭКРАНА", "Снимок экрана"),
    "messages": ("ПОКАЗ СООБЩЕНИЙ", "Показ сообщений"),
    "input_control": ("ПЕРЕХВАТ УПРАВЛЕНИЯ", "Перехват управления"),
    "processes": ("ПРОЦЕССЫ", "Управление процессами"),
    "files": ("ФАЙЛЫ", "Управление файлами"),
    "settings": ("НАСТРОЙКИ", "Управление настройками"),
    "shell": ("SHELL", "Выполнение Shell"),
}

ACTION_TO_MODULE = {
    "screenshot": "screenshot",
    "messages": "messages",
    "control": "input_control",
    "processes": "processes",
    "files": "files",
    "settings": "settings",
    "shell": "shell",
}

ACTION_TO_COMMAND = {
    "screenshot": "take_screenshot",
    "messages": "get_messages",
    "control": "start_control_session",
    "processes": "list_processes",
    "files": "list_files",
    "settings": "open_settings_panel",
}

COMMAND_TO_MODULE = {
    "take_screenshot": "screenshot",
    "get_messages": "messages",
    "start_control_session": "input_control",
    "list_processes": "processes",
    "list_files": "files",
    "list_file_roots": "files",
    "open_settings_panel": "settings",
    "shell_exec": "shell",
    "kill_process": "processes",
    "file_read": "files",
    "file_write": "files",
    "file_mkdir": "files",
    "file_rename": "files",
    "file_delete": "files",
}

COMMAND_LABELS = {
    "take_screenshot": "Снимок экрана",
    "get_messages": "Показ сообщений",
    "start_control_session": "Начало сессии управления",
    "end_control_session": "Завершение сессии управления",
    "list_processes": "Список процессов",
    "list_files": "Список файлов",
    "list_file_roots": "Список дисков и точек монтирования",
    "open_settings_panel": "Открытие настроек",
    "shell_exec": "Shell",
    "kill_process": "Завершение процесса",
    "file_read": "Чтение файла",
    "file_write": "Сохранение файла",
    "file_mkdir": "Создание папки",
    "file_rename": "Переименование файла",
    "file_delete": "Удаление файла",
}


# =============================================================================
# Database
# =============================================================================

@contextmanager
def db_conn():
    DB_PATH.parent.mkdir(parents=True, exist_ok=True)
    conn = sqlite3.connect(str(DB_PATH), timeout=20)
    conn.row_factory = sqlite3.Row
    conn.execute("PRAGMA foreign_keys = ON")
    conn.execute("PRAGMA busy_timeout = 20000")
    try:
        yield conn
        conn.commit()
    except Exception:
        conn.rollback()
        raise
    finally:
        conn.close()


def _ensure_column(db: sqlite3.Connection, table: str, column: str, definition: str) -> None:
    columns = {row[1] for row in db.execute(f"PRAGMA table_info({table})").fetchall()}
    if column not in columns:
        db.execute(f"ALTER TABLE {table} ADD COLUMN {column} {definition}")


def init_db() -> None:
    with db_conn() as db:
        db.execute("PRAGMA journal_mode = WAL")
        db.execute("PRAGMA synchronous = NORMAL")
        db.executescript(
            """
            CREATE TABLE IF NOT EXISTS users (
                tg_id INTEGER PRIMARY KEY,
                username TEXT,
                first_name TEXT,
                created_at REAL NOT NULL
            );

            CREATE TABLE IF NOT EXISTS pairings (
                device_id TEXT PRIMARY KEY,
                pair_code_hash TEXT UNIQUE,
                bootstrap_hash TEXT,
                state TEXT NOT NULL DEFAULT 'pending',
                owner_tg_id INTEGER,
                expires_at REAL NOT NULL,
                bootstrap_expires_at REAL NOT NULL,
                created_at REAL NOT NULL,
                pc_name TEXT DEFAULT '',
                os_name TEXT DEFAULT '',
                os_version TEXT DEFAULT '',
                architecture TEXT DEFAULT '',
                app_version TEXT DEFAULT '',
                FOREIGN KEY(owner_tg_id) REFERENCES users(tg_id)
            );

            CREATE TABLE IF NOT EXISTS devices (
                device_id TEXT PRIMARY KEY,
                owner_tg_id INTEGER NOT NULL,
                pc_name TEXT NOT NULL,
                os_name TEXT NOT NULL,
                os_version TEXT DEFAULT '',
                architecture TEXT DEFAULT '',
                app_version TEXT DEFAULT '',
                modules_json TEXT NOT NULL,
                token_hash TEXT UNIQUE,
                status TEXT NOT NULL DEFAULT 'offline',
                last_seen REAL,
                created_at REAL NOT NULL,
                display_name TEXT DEFAULT '',
                FOREIGN KEY(owner_tg_id) REFERENCES users(tg_id)
            );

            CREATE TABLE IF NOT EXISTS commands (
                command_id TEXT PRIMARY KEY,
                device_id TEXT NOT NULL,
                owner_tg_id INTEGER NOT NULL,
                kind TEXT NOT NULL,
                payload_json TEXT NOT NULL,
                status TEXT NOT NULL DEFAULT 'queued',
                result_text TEXT DEFAULT '',
                created_at REAL NOT NULL,
                updated_at REAL NOT NULL,
                lease_until REAL,
                FOREIGN KEY(device_id) REFERENCES devices(device_id),
                FOREIGN KEY(owner_tg_id) REFERENCES users(tg_id)
            );

            CREATE TABLE IF NOT EXISTS audit_events (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                owner_tg_id INTEGER NOT NULL,
                device_id TEXT,
                event_type TEXT NOT NULL,
                detail TEXT DEFAULT '',
                created_at REAL NOT NULL,
                FOREIGN KEY(owner_tg_id) REFERENCES users(tg_id)
            );

            CREATE INDEX IF NOT EXISTS idx_devices_owner ON devices(owner_tg_id);
            CREATE INDEX IF NOT EXISTS idx_commands_device_status ON commands(device_id, status, created_at);
            CREATE INDEX IF NOT EXISTS idx_pairings_code ON pairings(pair_code_hash, state);
            CREATE INDEX IF NOT EXISTS idx_audit_owner_time ON audit_events(owner_tg_id, created_at);
            """
        )
        # Lightweight migrations for databases created by TreControl 0.1.x.
        _ensure_column(db, "pairings", "pc_name", "TEXT DEFAULT ''")
        _ensure_column(db, "pairings", "os_name", "TEXT DEFAULT ''")
        _ensure_column(db, "pairings", "os_version", "TEXT DEFAULT ''")
        _ensure_column(db, "pairings", "architecture", "TEXT DEFAULT ''")
        _ensure_column(db, "pairings", "app_version", "TEXT DEFAULT ''")
        _ensure_column(db, "devices", "display_name", "TEXT DEFAULT ''")
        db.execute(
            "DELETE FROM pairings WHERE state IN ('pending', 'cancelled') AND expires_at < ?",
            (time.time() - 86400,),
        )
        db.execute(
            "UPDATE commands SET status = 'error', result_text = 'Команда просрочена: устройство не ответило.', updated_at = ?, lease_until = NULL "
            "WHERE status = 'sent' AND lease_until IS NOT NULL AND lease_until < ?",
            (time.time(), time.time()),
        )


def sha256_text(value: str) -> str:
    return hashlib.sha256(value.encode("utf-8")).hexdigest()


def json_loads(value: Optional[str], fallback: Any) -> Any:
    try:
        return json.loads(value or "")
    except (TypeError, ValueError):
        return fallback


def audit(owner_tg_id: int, device_id: Optional[str], event_type: str, detail: str = "") -> None:
    with db_conn() as db:
        db.execute(
            "INSERT INTO audit_events(owner_tg_id, device_id, event_type, detail, created_at) VALUES (?, ?, ?, ?, ?)",
            (owner_tg_id, device_id, event_type[:64], detail[:1000], time.time()),
        )


def user_exists(tg_id: int) -> bool:
    with db_conn() as db:
        return db.execute("SELECT 1 FROM users WHERE tg_id = ?", (tg_id,)).fetchone() is not None


def get_owned_device(tg_id: int, device_id: str) -> Optional[sqlite3.Row]:
    if not device_id:
        return None
    with db_conn() as db:
        return db.execute(
            "SELECT * FROM devices WHERE device_id = ? AND owner_tg_id = ?",
            (device_id, tg_id),
        ).fetchone()


def device_is_online(device: sqlite3.Row) -> bool:
    last_seen = device["last_seen"]
    return bool(last_seen and (time.time() - float(last_seen)) <= ONLINE_TIMEOUT_SECONDS)


def device_title(device: sqlite3.Row) -> str:
    return (device["display_name"] or device["pc_name"] or "Компьютер").strip()[:64]


def get_modules(device: sqlite3.Row) -> Dict[str, bool]:
    raw = json_loads(device["modules_json"], {})
    modules = dict(DEFAULT_MODULES)
    if isinstance(raw, dict):
        for key in modules:
            if isinstance(raw.get(key), bool):
                modules[key] = raw[key]
    # Never allow an older/malformed database record to turn Shell on implicitly.
    if not isinstance(raw, dict) or not isinstance(raw.get("shell"), bool):
        modules["shell"] = False
    return modules


def module_disabled_text(module_key: str) -> str:
    label, menu_name = MODULE_INFO[module_key]
    return (
        f"Не удалось, модуль {label} отключен, включите его в "
        f"TreControl → Доступ → {menu_name} ❌"
    )


def module_snapshot(raw: Optional[Dict[str, bool]], current: Dict[str, bool]) -> Dict[str, bool]:
    updated = dict(current)
    if raw is not None:
        for key, enabled in raw.items():
            if key in updated and isinstance(enabled, bool):
                updated[key] = enabled
    return updated


def cancel_queued_for_module(db: sqlite3.Connection, device_id: str, module_key: str, now: float) -> int:
    kinds = [kind for kind, mapped in COMMAND_TO_MODULE.items() if mapped == module_key]
    if not kinds:
        return 0
    placeholders = ",".join("?" for _ in kinds)
    cursor = db.execute(
        f"UPDATE commands SET status = 'error', result_text = ?, updated_at = ?, lease_until = NULL "
        f"WHERE device_id = ? AND status = 'queued' AND kind IN ({placeholders})",
        (f"Модуль {module_key} отключён на устройстве.", now, device_id, *kinds),
    )
    return int(cursor.rowcount)


def enqueue_command(
    owner_tg_id: int,
    device_id: str,
    kind: str,
    payload: Optional[Dict[str, Any]] = None,
) -> str:
    command_id = str(uuid.uuid4())
    now = time.time()
    with db_conn() as db:
        pending = db.execute(
            "SELECT COUNT(*) AS n FROM commands WHERE device_id = ? AND status IN ('queued', 'sent')",
            (device_id,),
        ).fetchone()["n"]
        if int(pending) >= MAX_PENDING_COMMANDS:
            raise ValueError("Очередь команд для этого устройства заполнена. Дождитесь выполнения текущих запросов.")
        db.execute(
            "INSERT INTO commands(command_id, device_id, owner_tg_id, kind, payload_json, status, created_at, updated_at) "
            "VALUES (?, ?, ?, ?, ?, 'queued', ?, ?)",
            (command_id, device_id, owner_tg_id, kind, json.dumps(payload or {}, ensure_ascii=False), now, now),
        )
    audit(owner_tg_id, device_id, "command_queued", kind)
    return command_id


# =============================================================================
# Pydantic API models
# =============================================================================

class DeviceRegistration(BaseModel):
    pc_name: str = Field(..., min_length=1, max_length=128)
    os_name: str = Field(..., min_length=1, max_length=64)
    os_version: str = Field("", max_length=128)
    architecture: str = Field("", max_length=64)
    app_version: str = Field(APP_VERSION, max_length=32)


class PairStatusRequest(BaseModel):
    device_id: str = Field(..., min_length=30, max_length=40)
    bootstrap_token: str = Field(..., min_length=32, max_length=128)


class HeartbeatRequest(BaseModel):
    pc_name: Optional[str] = Field(None, max_length=128)
    os_name: Optional[str] = Field(None, max_length=64)
    os_version: Optional[str] = Field(None, max_length=128)
    architecture: Optional[str] = Field(None, max_length=64)
    app_version: Optional[str] = Field(None, max_length=32)
    modules: Optional[Dict[str, bool]] = None


class ModuleUpdateRequest(BaseModel):
    module: str = Field(..., min_length=1, max_length=32)
    enabled: bool


class CommandResultRequest(BaseModel):
    command_id: str = Field(..., min_length=30, max_length=40)
    status: str = Field(..., pattern="^(done|error)$")
    result_text: str = Field("", max_length=MAX_RESULT_LENGTH)


class MiniAppCommandRequest(BaseModel):
    action: str = Field(..., min_length=1, max_length=32)
    payload: Dict[str, Any] = Field(default_factory=dict)
    confirmed: bool = False


# =============================================================================
# API authentication and helpers
# =============================================================================

class RegistrationRateLimiter:
    """Simple process-local limiter for unauthenticated first-run requests."""
    def __init__(self) -> None:
        self.hits: Dict[str, List[float]] = {}

    def check(self, ip: str) -> None:
        now = time.time()
        recent = [stamp for stamp in self.hits.get(ip, []) if now - stamp < 600]
        if len(recent) >= 20:
            raise HTTPException(status_code=429, detail="Too many registration requests")
        recent.append(now)
        self.hits[ip] = recent
        if len(self.hits) > 2048:
            self.hits = {key: values for key, values in self.hits.items() if values and now - values[-1] < 600}


REGISTRATION_LIMITER = RegistrationRateLimiter()


class InputAgentPeer:
    """One locally-enabled Electron input channel for a single device."""
    def __init__(self, device_id: str, socket: WebSocket):
        self.device_id = device_id
        self.socket = socket
        self.controller: Optional[WebSocket] = None
        self.ready = asyncio.Event()
        self.send_lock = asyncio.Lock()

    async def send(self, payload: Dict[str, Any]) -> None:
        async with self.send_lock:
            if self.socket.client_state.name != "CONNECTED":
                raise RuntimeError("Device input socket is disconnected")
            await self.socket.send_json(payload)


INPUT_AGENTS: Dict[str, InputAgentPeer] = {}
INPUT_TICKETS: Dict[str, Dict[str, Any]] = {}
INPUT_TICKET_TTL_SECONDS = 20
INPUT_ALLOWED_KEYS = {
    *"abcdefghijklmnopqrstuvwxyz0123456789",
    "space", "enter", "tab", "escape", "backspace", "delete", "insert", "home", "end",
    "pageup", "pagedown", "up", "down", "left", "right", "capslock", "shift", "right_shift",
    "control", "left_control", "right_control", "alt", "right_alt", "command", "menu",
    *[f"f{i}" for i in range(1, 13)],
    "numpad_0", "numpad_1", "numpad_2", "numpad_3", "numpad_4", "numpad_5",
    "numpad_6", "numpad_7", "numpad_8", "numpad_9", "numpad_+", "numpad_-",
    "numpad_*", "numpad_/", "numpad_.", "numpad_lock",
}


def clean_input_tickets() -> None:
    now = time.time()
    for key, ticket in list(INPUT_TICKETS.items()):
        if float(ticket.get("expires_at", 0)) <= now:
            INPUT_TICKETS.pop(key, None)


def auth_device(
    credentials: Optional[HTTPAuthorizationCredentials] = Depends(HTTP_BEARER),
) -> sqlite3.Row:
    if not credentials or credentials.scheme.lower() != "bearer":
        raise HTTPException(status_code=401, detail="Missing device token")
    token_hash = sha256_text(credentials.credentials)
    with db_conn() as db:
        device = db.execute("SELECT * FROM devices WHERE token_hash = ?", (token_hash,)).fetchone()
    if device is None:
        raise HTTPException(status_code=401, detail="Invalid device token")
    return device


def verify_miniapp_init_data(raw: str) -> Dict[str, Any]:
    """Verify Telegram Mini App initData using the bot token; never trust client user IDs."""
    if not BOT_TOKEN:
        raise HTTPException(status_code=503, detail="Telegram bot is not configured")
    if not raw or len(raw) > 8192:
        raise HTTPException(status_code=401, detail="Telegram initData is missing or invalid")
    try:
        pairs = parse_qsl(raw, keep_blank_values=True, strict_parsing=True)
        values: Dict[str, str] = {}
        for key, value in pairs:
            if key in values:
                raise ValueError("duplicate initData field")
            values[key] = value
        received_hash = values.pop("hash", "")
        if not received_hash or not re.fullmatch(r"[0-9a-f]{64}", received_hash):
            raise ValueError("missing hash")
        data_check_string = "\n".join(f"{key}={value}" for key, value in sorted(values.items()))
        secret_key = hmac.new(b"WebAppData", BOT_TOKEN.encode("utf-8"), hashlib.sha256).digest()
        calculated = hmac.new(secret_key, data_check_string.encode("utf-8"), hashlib.sha256).hexdigest()
        if not hmac.compare_digest(calculated, received_hash):
            raise ValueError("bad signature")
        auth_date = int(values.get("auth_date", "0"))
        now = int(time.time())
        if auth_date <= 0 or auth_date > now + 60 or now - auth_date > MINIAPP_INITDATA_MAX_AGE:
            raise ValueError("expired auth_date")
        user = json.loads(values.get("user", "{}"))
        tg_id = int(user.get("id", 0))
        if tg_id <= 0:
            raise ValueError("missing Telegram user")
        return {"id": tg_id, "username": str(user.get("username", ""))[:64], "first_name": str(user.get("first_name", ""))[:64]}
    except HTTPException:
        raise
    except Exception as exc:
        raise HTTPException(status_code=401, detail="Telegram initData validation failed") from exc


def auth_miniapp(request: Request) -> Dict[str, Any]:
    return verify_miniapp_init_data(request.headers.get("X-Telegram-Init-Data", ""))


def miniapp_device_or_404(tg_id: int, device_id: str) -> sqlite3.Row:
    device = get_owned_device(tg_id, device_id)
    if device is None:
        raise HTTPException(status_code=404, detail="Device not found")
    return device


def clean_metadata(value: Optional[str], limit: int, fallback: str = "") -> str:
    if value is None:
        return fallback
    value = re.sub(r"[\x00-\x1f\x7f]", "", value).strip()
    return value[:limit] or fallback


async def notify_user(tg_id: int, text: str) -> None:
    if BOT is None:
        return
    try:
        await BOT.send_message(tg_id, text)
    except (TelegramForbiddenError, TelegramBadRequest):
        log.info("Telegram notification could not be delivered to user %s", tg_id)
    except Exception:
        log.exception("Telegram notification failed for user %s", tg_id)


async def send_long_message(chat_id: int, text: str) -> None:
    if BOT is None:
        return
    limit = 3900
    chunks: List[str] = []
    remaining = text
    while remaining:
        if len(remaining) <= limit:
            chunks.append(remaining)
            break
        split_at = remaining.rfind("\n", 0, limit)
        if split_at < 500:
            split_at = limit
        chunks.append(remaining[:split_at])
        remaining = remaining[split_at:].lstrip("\n")
    for chunk in chunks:
        await BOT.send_message(chat_id, chunk)


async def notify_command_timeout(owner_tg_id: int, device_name: str, kind: str) -> None:
    label = COMMAND_LABELS.get(kind, kind)
    await notify_user(owner_tg_id, f"TreControl · {device_name}\n⌛ Время ожидания истекло: {label}. Устройство не вернуло результат.")


# =============================================================================
# HTTP API — device registration, heartbeat, command queue
# =============================================================================

@API.get("/health")
def api_health() -> Dict[str, Any]:
    return {"service": APP_NAME, "version": APP_VERSION, "status": "ok", "time": int(time.time())}


# =============================================================================
# Telegram Mini App API — verified Telegram identity, read-only module flags
# =============================================================================

MINIAPP_ACTIONS: Dict[str, Tuple[str, str]] = {
    "screenshot": ("take_screenshot", "screenshot"),
    "processes": ("list_processes", "processes"),
    "process_kill": ("kill_process", "processes"),
    "files_roots": ("list_file_roots", "files"),
    "files_list": ("list_files", "files"),
    "files_read": ("file_read", "files"),
    "files_write": ("file_write", "files"),
    "files_mkdir": ("file_mkdir", "files"),
    "files_rename": ("file_rename", "files"),
    "files_delete": ("file_delete", "files"),
    "message": ("get_messages", "messages"),
    "shell": ("shell_exec", "shell"),
    "settings": ("open_settings_panel", "settings"),
}


def miniapp_device_payload(device: sqlite3.Row) -> Dict[str, Any]:
    last_seen = float(device["last_seen"]) if device["last_seen"] else None
    return {
        "id": device["device_id"],
        "name": device_title(device),
        "pc_name": device["pc_name"],
        "os": device["os_name"],
        "os_version": device["os_version"],
        "architecture": device["architecture"],
        "app_version": device["app_version"],
        "online": device_is_online(device),
        "last_seen": last_seen,
        "created_at": float(device["created_at"]),
        "modules": get_modules(device),
    }


@API.get("/v1/miniapp/bootstrap")
async def miniapp_bootstrap(request: Request) -> Dict[str, Any]:
    user = auth_miniapp(request)
    with db_conn() as db:
        rows = db.execute(
            "SELECT * FROM devices WHERE owner_tg_id = ? ORDER BY created_at DESC",
            (user["id"],),
        ).fetchall()
    devices = [miniapp_device_payload(row) for row in rows]
    return {"user": user, "devices": devices, "server_time": int(time.time())}


@API.get("/v1/miniapp/devices/{device_id}")
async def miniapp_device_detail(device_id: str, request: Request) -> Dict[str, Any]:
    user = auth_miniapp(request)
    device = miniapp_device_or_404(user["id"], device_id)
    return {"device": miniapp_device_payload(device)}


@API.post("/v1/miniapp/devices/{device_id}/input-ticket")
async def miniapp_input_ticket(device_id: str, request: Request) -> Dict[str, Any]:
    """Issue a one-use, short-lived ticket for a locally-enabled input session."""
    user = auth_miniapp(request)
    device = miniapp_device_or_404(user["id"], device_id)
    if not device_is_online(device):
        raise HTTPException(status_code=409, detail="Устройство не в сети.")
    if not get_modules(device).get("input_control", False):
        raise HTTPException(status_code=403, detail="Перехват управления выключен владельцем компьютера в TreControl.")
    peer = INPUT_AGENTS.get(device_id)
    if peer is None or peer.socket.client_state.name != "CONNECTED":
        raise HTTPException(status_code=409, detail="Клиент управления не подключён. Проверьте локальное разрешение и соединение TreControl.")
    if peer.controller is not None:
        raise HTTPException(status_code=409, detail="У этого компьютера уже есть активная сессия управления.")
    clean_input_tickets()
    ticket = secrets.token_urlsafe(32)
    INPUT_TICKETS[ticket] = {
        "device_id": device_id,
        "owner_tg_id": int(user["id"]),
        "expires_at": time.time() + INPUT_TICKET_TTL_SECONDS,
    }
    return {"ticket": ticket, "expires_in": INPUT_TICKET_TTL_SECONDS, "transport": "websocket"}


@API.post("/v1/miniapp/devices/{device_id}/commands")
async def miniapp_enqueue_command(device_id: str, body: MiniAppCommandRequest, request: Request) -> Dict[str, Any]:
    user = auth_miniapp(request)
    device = miniapp_device_or_404(user["id"], device_id)
    if not device_is_online(device):
        raise HTTPException(status_code=409, detail="Устройство не в сети.")
    mapping = MINIAPP_ACTIONS.get(body.action)
    if not mapping:
        raise HTTPException(status_code=400, detail="Unsupported action")
    kind, module_key = mapping
    modules = get_modules(device)
    if not modules.get(module_key, False):
        raise HTTPException(status_code=403, detail=module_disabled_text(module_key))
    payload = dict(body.payload or {})
    requires_confirmation = body.action in {"process_kill", "files_write", "files_mkdir", "files_rename", "files_delete", "shell"}
    if requires_confirmation and not body.confirmed:
        raise HTTPException(status_code=400, detail="Требуется подтверждение действия.")

    if body.action == "message":
        title = clean_metadata(str(payload.get("title", "TreControl")), 80, "TreControl")
        message = clean_metadata(str(payload.get("message", "")), 500)
        if not message:
            raise HTTPException(status_code=400, detail="Введите текст сообщения.")
        payload = {"title": title, "message": message}
    elif body.action == "shell":
        command = str(payload.get("command", "")).strip()
        if not command or len(command) > MAX_SHELL_COMMAND_LENGTH:
            raise HTTPException(status_code=400, detail="Shell-команда пустая или слишком длинная.")
        try:
            requested_timeout = int(payload.get("timeout_seconds", 30))
        except (TypeError, ValueError):
            requested_timeout = 30
        payload = {"command": command, "timeout_seconds": min(60, max(1, requested_timeout))}
    elif body.action == "process_kill":
        try:
            pid = int(payload.get("pid", 0))
        except (TypeError, ValueError):
            pid = 0
        if pid <= 1:
            raise HTTPException(status_code=400, detail="Некорректный PID.")
        payload = {"pid": pid}
    elif body.action == "files_roots":
        payload = {"format": "json"}
    elif body.action == "files_list":
        try:
            offset = max(0, min(10_000_000, int(payload.get("offset", 0))))
        except (TypeError, ValueError):
            offset = 0
        payload = {"path": str(payload.get("path", ""))[:4096], "format": "json", "offset": offset}
    elif body.action == "files_read":
        payload = {"path": str(payload.get("path", ""))[:4096], "format": "json"}
    elif body.action in {"files_write", "files_mkdir", "files_rename", "files_delete"}:
        safe_payload: Dict[str, Any] = {"path": str(payload.get("path", ""))[:4096]}
        if body.action == "files_write":
            content = str(payload.get("content", ""))
            if len(content.encode("utf-8")) > 5 * 1024 * 1024:
                raise HTTPException(status_code=413, detail="Текстовый файл больше 5 MiB.")
            safe_payload["content"] = content
        if body.action == "files_mkdir":
            safe_payload["name"] = clean_metadata(str(payload.get("name", "")), 240)
        if body.action == "files_rename":
            safe_payload["new_name"] = clean_metadata(str(payload.get("new_name", "")), 240)
        if body.action == "files_delete":
            safe_payload["recursive"] = True
        payload = safe_payload
        if body.action == "files_mkdir" and not payload.get("name"):
            raise HTTPException(status_code=400, detail="Имя папки не указано.")
        if body.action == "files_rename" and not payload.get("new_name"):
            raise HTTPException(status_code=400, detail="Новое имя не указано.")
    elif body.action == "processes":
        payload = {"format": "json"}

    payload["_trecontrol_source"] = "miniapp"
    try:
        command_id = enqueue_command(int(user["id"]), device_id, kind, payload)
    except ValueError as exc:
        raise HTTPException(status_code=429, detail=str(exc)) from exc
    return {"command_id": command_id, "status": "queued", "kind": kind}


@API.get("/v1/miniapp/commands/{command_id}")
async def miniapp_command_status(command_id: str, request: Request) -> Dict[str, Any]:
    user = auth_miniapp(request)
    with db_conn() as db:
        row = db.execute(
            "SELECT command_id, device_id, kind, status, result_text, created_at, updated_at "
            "FROM commands WHERE command_id = ? AND owner_tg_id = ?",
            (command_id, user["id"]),
        ).fetchone()
    if row is None:
        raise HTTPException(status_code=404, detail="Command not found")
    return {
        "command_id": row["command_id"], "device_id": row["device_id"], "kind": row["kind"],
        "status": row["status"], "result_text": row["result_text"] or "",
        "created_at": float(row["created_at"]), "updated_at": float(row["updated_at"]),
    }


def device_from_websocket_token(raw_token: str) -> Optional[sqlite3.Row]:
    if not raw_token or len(raw_token) > 256:
        return None
    token_hash = sha256_text(raw_token)
    with db_conn() as db:
        return db.execute("SELECT * FROM devices WHERE token_hash = ?", (token_hash,)).fetchone()


def validate_input_packet(raw: Any) -> Dict[str, Any]:
    if not isinstance(raw, dict):
        raise ValueError("Invalid input packet")
    kind = raw.get("type")
    if kind == "release_all":
        return {"type": "release_all"}
    if kind == "move":
        dx, dy = raw.get("dx"), raw.get("dy")
        if isinstance(dx, bool) or isinstance(dy, bool) or not isinstance(dx, (int, float)) or not isinstance(dy, (int, float)):
            raise ValueError("Invalid pointer delta")
        if not math.isfinite(float(dx)) or not math.isfinite(float(dy)):
            raise ValueError("Invalid pointer delta")
        return {"type": "move", "dx": max(-400.0, min(400.0, float(dx))), "dy": max(-400.0, min(400.0, float(dy)))}
    if kind == "scroll":
        dx, dy = raw.get("dx", 0), raw.get("dy", 0)
        if isinstance(dx, bool) or isinstance(dy, bool) or not isinstance(dx, (int, float)) or not isinstance(dy, (int, float)):
            raise ValueError("Invalid scroll delta")
        if not math.isfinite(float(dx)) or not math.isfinite(float(dy)):
            raise ValueError("Invalid scroll delta")
        return {"type": "scroll", "dx": max(-20.0, min(20.0, float(dx))), "dy": max(-20.0, min(20.0, float(dy)))}
    if kind == "button":
        button, state = raw.get("button"), raw.get("state")
        if button not in {"left", "middle", "right", "back", "forward"} or state not in {"down", "up", "click"}:
            raise ValueError("Invalid mouse button event")
        return {"type": "button", "button": button, "state": state}
    if kind == "key":
        key, action = raw.get("key"), raw.get("action")
        if not isinstance(key, str) or key.lower() not in INPUT_ALLOWED_KEYS or action not in {"down", "up", "tap"}:
            raise ValueError("Unsupported key event")
        return {"type": "key", "key": key.lower(), "action": action}
    raise ValueError("Unsupported input packet type")


@API.websocket("/v1/device/input")
async def device_input_socket(websocket: WebSocket) -> None:
    auth = websocket.headers.get("authorization", "")
    scheme, _, raw_token = auth.partition(" ")
    if scheme.lower() != "bearer":
        await websocket.close(code=4401, reason="Missing device token")
        return
    device = device_from_websocket_token(raw_token.strip())
    if device is None:
        await websocket.close(code=4401, reason="Invalid device token")
        return
    if not get_modules(device).get("input_control", False):
        await websocket.close(code=4403, reason="Input module is disabled locally")
        return

    await websocket.accept()
    device_id = str(device["device_id"])
    peer = InputAgentPeer(device_id, websocket)
    previous = INPUT_AGENTS.get(device_id)
    if previous is not None:
        try:
            if previous.controller is not None:
                await previous.controller.close(code=4001, reason="Device agent reconnected")
            await previous.socket.close(code=4001, reason="Device agent reconnected")
        except Exception:
            pass
    INPUT_AGENTS[device_id] = peer
    await websocket.send_json({"type": "agent_connected"})
    log.info("Input agent connected: device=%s", device_id)

    try:
        while True:
            message = await websocket.receive_json()
            if not isinstance(message, dict):
                continue
            kind = message.get("type")
            if kind == "ping":
                await peer.send({"type": "pong"})
            elif kind == "session_ready":
                peer.ready.set()
                if peer.controller is not None:
                    await peer.controller.send_json({"type": "session_ready"})
            elif kind == "agent_error":
                if peer.controller is not None:
                    await peer.controller.send_json({"type": "agent_error", "message": str(message.get("message", "Input backend error"))[:240]})
            elif kind == "pong":
                continue
    except WebSocketDisconnect:
        pass
    except Exception:
        log.exception("Input agent socket failed: device=%s", device_id)
    finally:
        if INPUT_AGENTS.get(device_id) is peer:
            INPUT_AGENTS.pop(device_id, None)
        controller = peer.controller
        peer.controller = None
        peer.ready.clear()
        if controller is not None:
            try:
                await controller.close(code=1011, reason="Device agent disconnected")
            except Exception:
                pass
        log.info("Input agent disconnected: device=%s", device_id)


@API.websocket("/v1/miniapp/input")
async def miniapp_input_socket(websocket: WebSocket) -> None:
    origin = websocket.headers.get("origin", "").rstrip("/")
    if not MINIAPP_ORIGIN or origin != MINIAPP_ORIGIN:
        await websocket.close(code=4403, reason="Origin forbidden")
        return
    ticket_value = websocket.query_params.get("ticket", "")
    ticket = INPUT_TICKETS.pop(ticket_value, None) if ticket_value else None
    if not ticket or float(ticket.get("expires_at", 0)) <= time.time():
        await websocket.close(code=4401, reason="Input ticket expired")
        return
    device_id = str(ticket.get("device_id", ""))
    with db_conn() as db:
        device = db.execute("SELECT * FROM devices WHERE device_id = ? AND owner_tg_id = ?", (device_id, int(ticket["owner_tg_id"]))).fetchone()
    if device is None or not device_is_online(device) or not get_modules(device).get("input_control", False):
        await websocket.close(code=4403, reason="Device or local input permission unavailable")
        return
    peer = INPUT_AGENTS.get(device_id)
    if peer is None or peer.socket.client_state.name != "CONNECTED":
        await websocket.close(code=4404, reason="Input agent is not connected")
        return
    if peer.controller is not None:
        await websocket.close(code=4409, reason="This device already has an active controller")
        return

    # Reserve the controller slot before yielding to the ASGI handshake so two
    # concurrent Mini App connections cannot both pass the single-controller check.
    peer.controller = websocket
    try:
        await websocket.accept()
    except Exception:
        if peer.controller is websocket:
            peer.controller = None
        raise
    peer.ready.clear()
    rate_started = time.monotonic()
    rate_count = 0
    try:
        await peer.send({"type": "session_start"})
        try:
            await asyncio.wait_for(peer.ready.wait(), timeout=6)
        except asyncio.TimeoutError:
            await websocket.send_json({"type": "agent_error", "message": "Electron не подтвердил готовность управления."})
            await websocket.close(code=1011, reason="Agent did not become ready")
            return
        await websocket.send_json({"type": "connected", "device_id": device_id})
        log.info("Remote input session started: device=%s owner=%s", device_id, ticket["owner_tg_id"])

        async def keepalive() -> None:
            while True:
                await asyncio.sleep(15)
                await websocket.send_json({"type": "ping"})

        keepalive_task = asyncio.create_task(keepalive())
        try:
            while True:
                raw_text = await websocket.receive_text()
                if len(raw_text) > 1024:
                    await websocket.close(code=1009, reason="Input packet too large")
                    break
                try:
                    raw_message = json.loads(raw_text)
                    if isinstance(raw_message, dict) and raw_message.get("type") == "pong":
                        continue
                    packet = validate_input_packet(raw_message)
                except (ValueError, json.JSONDecodeError) as exc:
                    await websocket.close(code=1008, reason=str(exc)[:120])
                    break
                now = time.monotonic()
                if now - rate_started >= 1:
                    rate_started = now
                    rate_count = 0
                rate_count += 1
                if rate_count > 90:
                    await websocket.close(code=1008, reason="Input rate limit exceeded")
                    break
                await peer.send(packet)
        finally:
            keepalive_task.cancel()
    except WebSocketDisconnect:
        pass
    except Exception:
        log.exception("Mini App input socket failed: device=%s", device_id)
        try:
            await websocket.close(code=1011, reason="Input transport failed")
        except Exception:
            pass
    finally:
        if peer.controller is websocket:
            peer.controller = None
            peer.ready.clear()
            try:
                await peer.send({"type": "session_stop"})
                await peer.send({"type": "release_all"})
            except Exception:
                pass
        log.info("Remote input session stopped: device=%s", device_id)


@API.post("/v1/device/register")
def api_register_device(body: DeviceRegistration, request: Request) -> Dict[str, Any]:
    """First-run Electron call. Returns an ephemeral pairing code and bootstrap token."""
    ip = request.client.host if request.client else "unknown"
    # When running behind a local reverse proxy, trust X-Real-IP only from
    # loopback. The proxy must overwrite this header with the actual peer IP.
    if ip in ("127.0.0.1", "::1"):
        forwarded_ip = request.headers.get("x-real-ip", "").strip()
        try:
            ipaddress.ip_address(forwarded_ip)
            ip = forwarded_ip
        except ValueError:
            pass
    REGISTRATION_LIMITER.check(ip)

    pc_name = clean_metadata(body.pc_name, 128, "Unknown PC")
    os_name = clean_metadata(body.os_name, 64, "Unknown OS")
    os_lower = os_name.lower()
    if "windows" not in os_lower and "linux" not in os_lower:
        raise HTTPException(status_code=400, detail="Only Windows and Linux devices are supported")

    device_id = str(uuid.uuid4())
    code = "".join(secrets.choice(PAIR_ALPHABET) for _ in range(10))
    bootstrap_token = secrets.token_urlsafe(36)
    now = time.time()

    with db_conn() as db:
        db.execute(
            "INSERT INTO pairings(device_id, pair_code_hash, bootstrap_hash, state, expires_at, bootstrap_expires_at, created_at, "
            "pc_name, os_name, os_version, architecture, app_version) "
            "VALUES (?, ?, ?, 'pending', ?, ?, ?, ?, ?, ?, ?, ?)",
            (
                device_id, sha256_text(code), sha256_text(bootstrap_token),
                now + PAIR_CODE_TTL_SECONDS, now + PAIR_BOOTSTRAP_TTL_SECONDS, now,
                pc_name, os_name, clean_metadata(body.os_version, 128),
                clean_metadata(body.architecture, 64), clean_metadata(body.app_version, 32, APP_VERSION),
            ),
        )

    log.info("Pairing request created: device=%s os=%s ip=%s", device_id, os_name, ip)
    return {
        "device_id": device_id,
        "pairing_code": f"{code[:5]}-{code[5:]}",
        "bootstrap_token": bootstrap_token,
        "expires_in": PAIR_CODE_TTL_SECONDS,
        "bootstrap_expires_in": PAIR_BOOTSTRAP_TTL_SECONDS,
        "poll_interval": 3,
        "api_version": APP_VERSION,
    }


@API.post("/v1/device/pair-status")
def api_pair_status(body: PairStatusRequest) -> Dict[str, Any]:
    """Electron polls with its bootstrap token until the owner accepts pairing."""
    bootstrap_hash = sha256_text(body.bootstrap_token)
    with db_conn() as db:
        pairing = db.execute(
            "SELECT * FROM pairings WHERE device_id = ? AND bootstrap_hash = ?",
            (body.device_id, bootstrap_hash),
        ).fetchone()
        if pairing is None:
            raise HTTPException(status_code=401, detail="Invalid pairing session")
        if float(pairing["bootstrap_expires_at"]) < time.time():
            raise HTTPException(status_code=410, detail="Pairing session expired")
        if pairing["state"] == "pending":
            return {"state": "pending"}
        if pairing["state"] == "cancelled":
            return {"state": "cancelled"}
        if pairing["state"] == "activated":
            return {"state": "activated"}
        if pairing["state"] != "paired":
            raise HTTPException(status_code=400, detail="Invalid pairing state")

        # Token rotation makes a lost response recoverable on the next poll.
        device_token = secrets.token_urlsafe(48)
        db.execute(
            "UPDATE devices SET token_hash = ? WHERE device_id = ?",
            (sha256_text(device_token), body.device_id),
        )
        return {"state": "paired", "device_token": device_token}


@API.post("/v1/device/activate")
def api_activate_device(device: sqlite3.Row = Depends(auth_device)) -> Dict[str, str]:
    now = time.time()
    with db_conn() as db:
        pairing = db.execute("SELECT state FROM pairings WHERE device_id = ?", (device["device_id"],)).fetchone()
        if pairing is None or pairing["state"] != "paired":
            raise HTTPException(status_code=409, detail="Device has not completed pairing")
        db.execute(
            "UPDATE pairings SET state = 'activated', bootstrap_hash = NULL WHERE device_id = ?",
            (device["device_id"],),
        )
        db.execute(
            "UPDATE devices SET status = 'online', last_seen = ? WHERE device_id = ?",
            (now, device["device_id"]),
        )
    audit(int(device["owner_tg_id"]), device["device_id"], "device_activated", "Agent activated")
    return {"state": "activated"}


@API.get("/v1/device/config")
def api_device_config(device: sqlite3.Row = Depends(auth_device)) -> Dict[str, Any]:
    """Returns server-side permission state so the Electron UI can display it."""
    return {
        "device_id": device["device_id"],
        "modules": get_modules(device),
        "online_timeout": ONLINE_TIMEOUT_SECONDS,
        "server_time": int(time.time()),
    }


@API.post("/v1/device/heartbeat")
async def api_heartbeat(body: HeartbeatRequest, device: sqlite3.Row = Depends(auth_device)) -> Dict[str, Any]:
    now = time.time()
    was_online = device_is_online(device)
    updates = {
        "pc_name": clean_metadata(body.pc_name, 128) if body.pc_name is not None else None,
        "os_name": clean_metadata(body.os_name, 64) if body.os_name is not None else None,
        "os_version": clean_metadata(body.os_version, 128) if body.os_version is not None else None,
        "architecture": clean_metadata(body.architecture, 64) if body.architecture is not None else None,
        "app_version": clean_metadata(body.app_version, 32) if body.app_version is not None else None,
    }
    fields = ["status = 'online'", "last_seen = ?"]
    values: List[Any] = [now]
    for key, value in updates.items():
        if value is not None:
            fields.append(f"{key} = ?")
            values.append(value)

    old_modules = get_modules(device)
    new_modules = module_snapshot(body.modules, old_modules)
    disabled_modules = [key for key, enabled in old_modules.items() if enabled and not new_modules[key]]
    if body.modules is not None:
        fields.append("modules_json = ?")
        values.append(json.dumps(new_modules, ensure_ascii=False))

    values.append(device["device_id"])
    with db_conn() as db:
        db.execute(f"UPDATE devices SET {', '.join(fields)} WHERE device_id = ?", tuple(values))
        for module_key in disabled_modules:
            cancelled = cancel_queued_for_module(db, device["device_id"], module_key, now)
            if cancelled:
                log.info("Cancelled %s queued commands after %s was disabled", cancelled, module_key)

    for module_key in disabled_modules:
        audit(int(device["owner_tg_id"]), device["device_id"], "module_disabled", module_key)
        await notify_user(
            int(device["owner_tg_id"]),
            f"TreControl · {device_title(device)}\n{MODULE_INFO[module_key][1]} выключен в приложении. Новые запросы этого типа недоступны.",
        )

    if not was_online:
        audit(int(device["owner_tg_id"]), device["device_id"], "device_online", "Heartbeat received")
        await notify_user(int(device["owner_tg_id"]), f"🟢 TreControl: устройство «{device_title(device)}» подключилось к сети.")

    return {"status": "ok", "server_time": int(now), "modules": new_modules}


@API.post("/v1/device/modules")
async def api_update_module(body: ModuleUpdateRequest, device: sqlite3.Row = Depends(auth_device)) -> Dict[str, Any]:
    if body.module not in MODULE_INFO:
        raise HTTPException(status_code=400, detail="Unknown module")
    modules = get_modules(device)
    previous = modules[body.module]
    modules[body.module] = body.enabled
    now = time.time()
    with db_conn() as db:
        db.execute(
            "UPDATE devices SET modules_json = ? WHERE device_id = ?",
            (json.dumps(modules, ensure_ascii=False), device["device_id"]),
        )
        cancelled = 0
        if previous and not body.enabled:
            cancelled = cancel_queued_for_module(db, device["device_id"], body.module, now)

    if previous != body.enabled:
        state_text = "включён" if body.enabled else "выключен"
        audit(int(device["owner_tg_id"]), device["device_id"], "module_changed", f"{body.module}={'on' if body.enabled else 'off'}")
        await notify_user(
            int(device["owner_tg_id"]),
            f"TreControl · {device_title(device)}\nМодуль «{MODULE_INFO[body.module][1]}» {state_text} в локальном приложении.",
        )
    return {"modules": modules, "cancelled_commands": cancelled}


@API.post("/v1/device/commands/next")
async def api_next_command(device: sqlite3.Row = Depends(auth_device)) -> Dict[str, Any]:
    """Long-polling may be added by the agent later; this endpoint is short-poll safe."""
    now = time.time()
    # Expired sent commands are failed, not re-delivered: this avoids duplicate
    # execution when an agent completed an operation but lost its response.
    expired: List[sqlite3.Row] = []
    rejected: Optional[sqlite3.Row] = None
    with db_conn() as db:
        expired = db.execute(
            "SELECT command_id, kind, owner_tg_id FROM commands WHERE device_id = ? AND status = 'sent' AND lease_until < ?",
            (device["device_id"], now),
        ).fetchall()
        db.execute(
            "UPDATE commands SET status = 'error', result_text = ?, updated_at = ?, lease_until = NULL "
            "WHERE device_id = ? AND status = 'sent' AND lease_until < ?",
            ("Время ожидания ответа устройства истекло.", now, device["device_id"], now),
        )
        row = db.execute(
            "SELECT * FROM commands WHERE device_id = ? AND status = 'queued' ORDER BY created_at LIMIT 1",
            (device["device_id"],),
        ).fetchone()
        if row is None:
            pass
        else:
            required_module = COMMAND_TO_MODULE.get(row["kind"])
            modules = get_modules(device)
            if required_module and not modules.get(required_module, False):
                rejected = row
                db.execute(
                    "UPDATE commands SET status = 'error', result_text = ?, updated_at = ?, lease_until = NULL WHERE command_id = ?",
                    (f"Module disabled: {required_module}", now, row["command_id"]),
                )
                row = None
            else:
                db.execute(
                    "UPDATE commands SET status = 'sent', lease_until = ?, updated_at = ? WHERE command_id = ? AND status = 'queued'",
                    (now + COMMAND_TIMEOUT_SECONDS, now, row["command_id"]),
                )
                row = dict(row)

    for item in expired:
        audit(int(item["owner_tg_id"]), device["device_id"], "command_timeout", item["kind"])
        await notify_command_timeout(int(item["owner_tg_id"]), device_title(device), item["kind"])

    if rejected is not None:
        required_module = COMMAND_TO_MODULE.get(rejected["kind"])
        if required_module:
            await notify_user(
                int(device["owner_tg_id"]),
                f"TreControl · {device_title(device)}\n{module_disabled_text(required_module)}",
            )
            audit(int(device["owner_tg_id"]), device["device_id"], "command_rejected", f"{rejected['kind']}: module disabled")

    if row is None:
        return {"command": None}
    return {
        "command": {
            "command_id": row["command_id"],
            "kind": row["kind"],
            "payload": json_loads(row["payload_json"], {}),
            "timeout_seconds": COMMAND_TIMEOUT_SECONDS,
        }
    }


@API.post("/v1/device/commands/result")
async def api_command_result(
    body: CommandResultRequest,
    device: sqlite3.Row = Depends(auth_device),
) -> Dict[str, str]:
    now = time.time()
    result_text = body.result_text[:MAX_RESULT_LENGTH]
    with db_conn() as db:
        command = db.execute(
            "SELECT * FROM commands WHERE command_id = ? AND device_id = ?",
            (body.command_id, device["device_id"]),
        ).fetchone()
        if command is None:
            raise HTTPException(status_code=404, detail="Command not found")
        if command["status"] in ("done", "error"):
            return {"status": "already_completed"}
        if command["status"] != "sent":
            raise HTTPException(status_code=409, detail="Command was not dispatched")
        db.execute(
            "UPDATE commands SET status = ?, result_text = ?, updated_at = ?, lease_until = NULL, "
            "payload_json = CASE WHEN kind = 'shell_exec' THEN '{}' ELSE payload_json END WHERE command_id = ?",
            (body.status, result_text, now, body.command_id),
        )

    audit(int(device["owner_tg_id"]), device["device_id"], "command_result", f"{command['kind']}:{body.status}")
    command_payload = json_loads(command["payload_json"], {})
    if command_payload.get("_trecontrol_source") != "miniapp":
        title = "Выполнение завершено ✅" if body.status == "done" else "Ошибка выполнения ❌"
        label = COMMAND_LABELS.get(command["kind"], command["kind"])
        content = result_text.strip() or "(Устройство не вернуло текстовый результат.)"
        await send_long_message(
            int(device["owner_tg_id"]),
            f"TreControl · {device_title(device)}\n{title}\nДействие: {label}\n\n{content}",
        )
    return {"status": "received"}


@API.post("/v1/device/screenshot")
async def api_screenshot(
    file: UploadFile = File(...),
    device: sqlite3.Row = Depends(auth_device),
) -> Dict[str, str]:
    """Agent uploads a PNG/JPEG screenshot; the bot forwards it to the owner."""
    modules = get_modules(device)
    if not modules.get("screenshot", False):
        raise HTTPException(status_code=403, detail="Screenshot module is disabled")
    content_type = (file.content_type or "").lower()
    if content_type not in ("image/png", "image/jpeg"):
        raise HTTPException(status_code=415, detail="Only PNG and JPEG screenshots are accepted")
    data = await file.read(MAX_SCREENSHOT_BYTES + 1)
    if not data or len(data) > MAX_SCREENSHOT_BYTES:
        raise HTTPException(status_code=413, detail="Screenshot is empty or too large")
    valid_png = data.startswith(b"\x89PNG\r\n\x1a\n")
    valid_jpeg = data.startswith(b"\xff\xd8\xff")
    if not (valid_png if content_type == "image/png" else valid_jpeg):
        raise HTTPException(status_code=415, detail="Image signature does not match content type")
    if BOT is None:
        raise HTTPException(status_code=503, detail="Telegram bot is not ready")

    filename = "screenshot.png" if content_type == "image/png" else "screenshot.jpg"
    # aiogram 3 requires an InputFile wrapper for in-memory uploads; a bare
    # BytesIO is not a supported upload type and can cause an HTTP 500 here.
    photo = BufferedInputFile(data, filename=filename)
    try:
        await BOT.send_photo(
            int(device["owner_tg_id"]),
            photo=photo,
            caption=f"TreControl · {device_title(device)}\nСнимок экрана",
        )
    except Exception as exc:
        log.exception(
            "Telegram screenshot delivery failed for device_id=%s owner_tg_id=%s",
            device["device_id"], device["owner_tg_id"],
        )
        # Return a useful gateway error to the agent while keeping internal
        # exception details in the VPS log, not in the public API response.
        raise HTTPException(
            status_code=502,
            detail="Telegram не смог доставить снимок. Проверьте токен бота, доступность Telegram и серверный журнал.",
        ) from exc
    audit(int(device["owner_tg_id"]), device["device_id"], "screenshot_sent", f"{len(data)} bytes")
    return {"status": "sent", "size": str(len(data))}


# =============================================================================
# Telegram UI state and keyboards
# =============================================================================

class NewDeviceState(StatesGroup):
    waiting_code = State()
    waiting_confirm = State()


class ShellState(StatesGroup):
    waiting_command = State()
    waiting_confirmation = State()


class DesktopMessageState(StatesGroup):
    waiting_text = State()


class RenameDeviceState(StatesGroup):
    waiting_name = State()


def main_menu() -> ReplyKeyboardMarkup:
    keyboard = []
    if MINIAPP_URL.startswith("https://"):
        keyboard.append([KeyboardButton(text="Открыть TreControl", web_app=WebAppInfo(url=MINIAPP_URL))])
    keyboard.extend([
        [KeyboardButton(text="Мои устройства"), KeyboardButton(text="Новое устройство")],
        [KeyboardButton(text="История"), KeyboardButton(text="Профиль")],
        [KeyboardButton(text="Помощь")],
    ])
    return ReplyKeyboardMarkup(
        keyboard=keyboard,
        resize_keyboard=True,
        input_field_placeholder="Выберите раздел TreControl",
    )


def registration_keyboard() -> InlineKeyboardMarkup:
    return InlineKeyboardMarkup(
        inline_keyboard=[[InlineKeyboardButton(text="Создать аккаунт", callback_data="register")]]
    )


def pair_confirmation_keyboard() -> InlineKeyboardMarkup:
    return InlineKeyboardMarkup(
        inline_keyboard=[
            [InlineKeyboardButton(text="✅ Подтвердить привязку", callback_data="pair:confirm")],
            [InlineKeyboardButton(text="Отмена", callback_data="pair:cancel")],
        ]
    )


def device_list_keyboard(devices: List[sqlite3.Row], page: int = 0) -> InlineKeyboardMarkup:
    start = page * DEVICE_PAGE_SIZE
    subset = devices[start:start + DEVICE_PAGE_SIZE]
    buttons = []
    for device in subset:
        online = device_is_online(device)
        status = "🟢" if online else "⚫"
        label = f"{status} {device_title(device)} · {device['os_name']}"
        buttons.append([InlineKeyboardButton(text=label[:64], callback_data=f"device:{device['device_id']}")])
    navigation = []
    if page > 0:
        navigation.append(InlineKeyboardButton(text="← Назад", callback_data=f"devices_page:{page - 1}"))
    if start + DEVICE_PAGE_SIZE < len(devices):
        navigation.append(InlineKeyboardButton(text="Далее →", callback_data=f"devices_page:{page + 1}"))
    if navigation:
        buttons.append(navigation)
    buttons.append([InlineKeyboardButton(text="↻ Обновить", callback_data=f"devices_page:{page}")])
    return InlineKeyboardMarkup(inline_keyboard=buttons)


def device_panel_keyboard(device_id: str) -> InlineKeyboardMarkup:
    return InlineKeyboardMarkup(
        inline_keyboard=[
            [
                InlineKeyboardButton(text="📸 Снимок экрана", callback_data=f"act:{device_id}:screenshot"),
                InlineKeyboardButton(text="🔔 Сообщения", callback_data=f"act:{device_id}:messages"),
            ],
            [
                InlineKeyboardButton(text="🖱 Управление", callback_data=f"act:{device_id}:control"),
                InlineKeyboardButton(text="⚙ Процессы", callback_data=f"act:{device_id}:processes"),
            ],
            [
                InlineKeyboardButton(text="📁 Файлы", callback_data=f"act:{device_id}:files"),
                InlineKeyboardButton(text="🛠 Настройки", callback_data=f"act:{device_id}:settings"),
            ],
            [InlineKeyboardButton(text="$ Выполнение Shell", callback_data=f"act:{device_id}:shell")],
            [InlineKeyboardButton(text="⏹ Завершить сессию управления", callback_data=f"act:{device_id}:end_session")],
            [
                InlineKeyboardButton(text="📜 История", callback_data=f"device_history:{device_id}"),
                InlineKeyboardButton(text="✏ Переименовать", callback_data=f"device_rename:{device_id}"),
            ],
            [InlineKeyboardButton(text="🗑 Удалить устройство", callback_data=f"device_remove:{device_id}")],
            [InlineKeyboardButton(text="↻ Обновить", callback_data=f"device:{device_id}")],
        ]
    )


def format_device_info(device: sqlite3.Row) -> str:
    online = device_is_online(device)
    modules = get_modules(device)
    status = "🟢 В сети" if online else "⚫ Не в сети"
    seen = "ещё не подключался"
    if device["last_seen"]:
        seen = datetime.fromtimestamp(float(device["last_seen"]), timezone.utc).strftime("%d.%m.%Y %H:%M:%S UTC")
    lines = [
        f"🖥 {device_title(device)}",
        f"Системное имя: {device['pc_name']}",
        f"ОС: {device['os_name']} {device['os_version'] or ''}".strip(),
        f"Архитектура: {device['architecture'] or 'неизвестно'}",
        f"Версия TreControl: {device['app_version'] or 'неизвестно'}",
        f"Состояние: {status}",
        f"Последняя связь: {seen}",
        "",
        "ДОСТУП НА ЭТОМ ПК",
    ]
    for key, (_, menu_name) in MODULE_INFO.items():
        state = "🟢 ВКЛ" if modules.get(key) else "🔴 ВЫКЛ"
        lines.append(f"{state} · {menu_name}")
    lines.append("\nShell изначально выключен и включается только в локальном приложении TreControl.")
    return "\n".join(lines)


def format_time(timestamp: float) -> str:
    return datetime.fromtimestamp(timestamp, timezone.utc).strftime("%d.%m %H:%M UTC")


async def require_registered(message: Message) -> bool:
    if not message.from_user or not user_exists(message.from_user.id):
        await message.answer("Сначала создайте аккаунт TreControl через /start.", reply_markup=registration_keyboard())
        return False
    return True


async def edit_or_answer(callback: CallbackQuery, text: str, reply_markup: Optional[InlineKeyboardMarkup] = None) -> None:
    if isinstance(callback.message, Message):
        try:
            await callback.message.edit_text(text, reply_markup=reply_markup)
            return
        except TelegramBadRequest:
            pass
        await callback.message.answer(text, reply_markup=reply_markup)


async def load_user_devices(tg_id: int) -> List[sqlite3.Row]:
    with db_conn() as db:
        return db.execute(
            "SELECT * FROM devices WHERE owner_tg_id = ? ORDER BY created_at DESC",
            (tg_id,),
        ).fetchall()


# =============================================================================
# Telegram commands and handlers
# =============================================================================

@DP.message(CommandStart())
async def cmd_start(message: Message, state: FSMContext) -> None:
    await state.clear()
    if not message.from_user:
        return
    if user_exists(message.from_user.id):
        await message.answer(
            "TreControl\n\nДобро пожаловать обратно. Выберите раздел:",
            reply_markup=main_menu(),
        )
    else:
        await message.answer(
            "TreControl\n\n"
            "Система управления вашими собственными компьютерами Windows и Linux.\n\n"
            "Создайте аккаунт, затем привяжите компьютер одноразовым кодом из приложения TreControl.",
            reply_markup=registration_keyboard(),
        )


@DP.callback_query(F.data == "register")
async def callback_register(callback: CallbackQuery) -> None:
    user = callback.from_user
    with db_conn() as db:
        db.execute(
            "INSERT INTO users(tg_id, username, first_name, created_at) VALUES (?, ?, ?, ?) "
            "ON CONFLICT(tg_id) DO UPDATE SET username = excluded.username, first_name = excluded.first_name",
            (user.id, user.username, user.first_name, time.time()),
        )
    await callback.answer("Аккаунт создан")
    await edit_or_answer(callback, "✅ Аккаунт TreControl создан. Теперь можно добавить компьютер.")
    if isinstance(callback.message, Message):
        await callback.message.answer("Главное меню:", reply_markup=main_menu())


@DP.message(Command("help"))
@DP.message(F.text == "Помощь")
async def cmd_help(message: Message) -> None:
    help_text = (
        "TreControl · справка\n\n"
        "Мои устройства — список привязанных ПК.\n"
        "Новое устройство — привязка через код из локального приложения.\n"
        "История — последние действия и результаты команд.\n\n"
        "Shell отключён по умолчанию. Владелец включает его в TreControl → Доступ → Выполнение Shell; "
        "каждая отправка команды отдельно подтверждается в Telegram.\n\n"
        "Для отмены текущего ввода отправьте /cancel.\n"
        "Команды: /start, /devices, /history, /profile, /help."
    )
    await message.answer(help_text, reply_markup=main_menu() if message.from_user and user_exists(message.from_user.id) else None)


@DP.message(Command("cancel"))
async def cmd_cancel(message: Message, state: FSMContext) -> None:
    data = await state.get_data()
    pairing_id = data.get("pairing_device_id")
    if pairing_id:
        with db_conn() as db:
            db.execute(
                "UPDATE pairings SET state = 'cancelled', pair_code_hash = NULL, bootstrap_hash = NULL "
                "WHERE device_id = ? AND state = 'pending'",
                (pairing_id,),
            )
    await state.clear()
    await message.answer("Текущее действие отменено.", reply_markup=main_menu() if message.from_user and user_exists(message.from_user.id) else None)


@DP.message(Command("devices"))
@DP.message(F.text == "Мои устройства")
async def my_devices(message: Message) -> None:
    if not await require_registered(message):
        return
    devices = await load_user_devices(message.from_user.id)
    if not devices:
        await message.answer("Пока нет привязанных компьютеров. Нажмите «Новое устройство».", reply_markup=main_menu())
        return
    online_count = sum(1 for device in devices if device_is_online(device))
    await message.answer(
        f"ВАШИ УСТРОЙСТВА · {len(devices)}\nВ сети: {online_count} · Не в сети: {len(devices) - online_count}\n\nВыберите компьютер:",
        reply_markup=device_list_keyboard(devices, 0),
    )


@DP.callback_query(F.data.startswith("devices_page:"))
async def callback_devices_page(callback: CallbackQuery) -> None:
    if not user_exists(callback.from_user.id):
        await callback.answer("Сначала зарегистрируйтесь.", show_alert=True)
        return
    try:
        page = max(0, int(callback.data.split(":", 1)[1]))
    except (TypeError, ValueError):
        await callback.answer("Некорректная страница.", show_alert=True)
        return
    devices = await load_user_devices(callback.from_user.id)
    if not devices:
        await callback.answer("Устройств пока нет.")
        await edit_or_answer(callback, "Устройств пока нет.")
        return
    max_page = max(0, (len(devices) - 1) // DEVICE_PAGE_SIZE)
    page = min(page, max_page)
    await callback.answer()
    await edit_or_answer(
        callback,
        f"ВАШИ УСТРОЙСТВА · {len(devices)}\nВыберите компьютер:",
        device_list_keyboard(devices, page),
    )


@DP.message(F.text == "Новое устройство")
async def new_device_start(message: Message, state: FSMContext) -> None:
    if not await require_registered(message):
        return
    await state.clear()
    await state.set_state(NewDeviceState.waiting_code)
    await message.answer(
        "ПРИВЯЗКА НОВОГО УСТРОЙСТВА\n\n"
        "1. Откройте TreControl на Windows или Linux.\n"
        "2. Нажмите «Подключить аккаунт».\n"
        "3. Приложение покажет одноразовый код.\n\n"
        "Отправьте код сюда. Он действует ограниченное время. Для отмены — /cancel."
    )


@DP.message(NewDeviceState.waiting_code)
async def new_device_code(message: Message, state: FSMContext) -> None:
    if not message.from_user or not message.text:
        return
    code = re.sub(r"[^A-Z0-9]", "", message.text.upper())
    if len(code) != 10 or any(char not in PAIR_ALPHABET for char in code):
        await message.answer("Неверный формат. Введите 10 символов кода из приложения TreControl.")
        return
    if not user_exists(message.from_user.id):
        await state.clear()
        await message.answer("Сначала зарегистрируйтесь через /start.")
        return

    with db_conn() as db:
        pairing = db.execute(
            "SELECT * FROM pairings WHERE pair_code_hash = ? AND state = 'pending' AND expires_at > ?",
            (sha256_text(code), time.time()),
        ).fetchone()
    if pairing is None:
        attempts = int((await state.get_data()).get("pair_attempts", 0)) + 1
        if attempts >= 5:
            await state.clear()
            await message.answer("Слишком много неверных кодов. Начните привязку заново через «Новое устройство».", reply_markup=main_menu())
        else:
            await state.update_data(pair_attempts=attempts)
            await message.answer(f"Код не найден, уже использован или истёк. Осталось попыток: {5 - attempts}.")
        return

    await state.update_data(pairing_device_id=pairing["device_id"], pair_attempts=0)
    await state.set_state(NewDeviceState.waiting_confirm)
    os_line = f"{pairing['os_name']} {pairing['os_version'] or ''}".strip()
    text = (
        "ПРОВЕРЬТЕ УСТРОЙСТВО ПЕРЕД ПРИВЯЗКОЙ\n\n"
        f"Имя ПК: {pairing['pc_name'] or 'Неизвестно'}\n"
        f"Операционная система: {os_line or 'Неизвестно'}\n"
        f"Архитектура: {pairing['architecture'] or 'Неизвестно'}\n"
        f"Версия TreControl: {pairing['app_version'] or 'Неизвестно'}\n\n"
        "Привязывайте устройство только в том случае, если эти данные соответствуют вашему компьютеру."
    )
    await message.answer(text, reply_markup=pair_confirmation_keyboard())


@DP.callback_query(NewDeviceState.waiting_confirm, F.data == "pair:confirm")
async def pair_confirm(callback: CallbackQuery, state: FSMContext) -> None:
    if not user_exists(callback.from_user.id):
        await state.clear()
        await callback.answer("Аккаунт не найден.", show_alert=True)
        return
    data = await state.get_data()
    device_id = data.get("pairing_device_id")
    if not device_id:
        await state.clear()
        await callback.answer("Запрос привязки истёк. Начните заново.", show_alert=True)
        return

    now = time.time()
    try:
        with db_conn() as db:
            db.execute("BEGIN IMMEDIATE")
            pairing = db.execute(
                "SELECT * FROM pairings WHERE device_id = ? AND state = 'pending' AND expires_at > ?",
                (device_id, now),
            ).fetchone()
            if pairing is None:
                raise ValueError("Запрос привязки уже использован или истёк.")
            cursor = db.execute(
                "UPDATE pairings SET state = 'paired', owner_tg_id = ?, pair_code_hash = NULL "
                "WHERE device_id = ? AND state = 'pending'",
                (callback.from_user.id, device_id),
            )
            if cursor.rowcount != 1:
                raise ValueError("Это устройство уже привязано.")
            db.execute(
                "INSERT INTO devices(device_id, owner_tg_id, pc_name, os_name, os_version, architecture, app_version, modules_json, status, created_at) "
                "VALUES (?, ?, ?, ?, ?, ?, ?, ?, 'offline', ?)",
                (
                    device_id, callback.from_user.id,
                    pairing["pc_name"] or "Новое устройство",
                    pairing["os_name"] or "Неизвестная ОС",
                    pairing["os_version"] or "", pairing["architecture"] or "",
                    pairing["app_version"] or APP_VERSION,
                    json.dumps(DEFAULT_MODULES, ensure_ascii=False), now,
                ),
            )
    except ValueError as exc:
        await state.clear()
        await callback.answer(str(exc), show_alert=True)
        await edit_or_answer(callback, f"❌ {exc}")
        return

    await state.clear()
    audit(callback.from_user.id, device_id, "device_paired", "Pairing confirmed in Telegram")
    await callback.answer("Устройство привязано")
    await edit_or_answer(
        callback,
        "✅ Устройство привязано к вашему аккаунту.\n\n"
        "Приложение завершит авторизацию и отправит первый heartbeat. После этого ПК появится в списке устройств.",
    )
    if isinstance(callback.message, Message):
        await callback.message.answer("Главное меню:", reply_markup=main_menu())


@DP.callback_query(NewDeviceState.waiting_confirm, F.data == "pair:cancel")
async def pair_cancel(callback: CallbackQuery, state: FSMContext) -> None:
    data = await state.get_data()
    device_id = data.get("pairing_device_id")
    if device_id:
        with db_conn() as db:
            db.execute(
                "UPDATE pairings SET state = 'cancelled', pair_code_hash = NULL, bootstrap_hash = NULL "
                "WHERE device_id = ? AND state = 'pending'",
                (device_id,),
            )
    await state.clear()
    await callback.answer("Привязка отменена")
    await edit_or_answer(callback, "Привязка устройства отменена.")


@DP.callback_query(F.data.startswith("device:"))
async def callback_device(callback: CallbackQuery) -> None:
    device_id = callback.data.split(":", 1)[1]
    device = get_owned_device(callback.from_user.id, device_id)
    if device is None:
        await callback.answer("Устройство не найдено или принадлежит другому аккаунту.", show_alert=True)
        return
    await callback.answer()
    await edit_or_answer(callback, format_device_info(device), device_panel_keyboard(device_id))


@DP.callback_query(F.data.startswith("act:"))
async def callback_device_action(callback: CallbackQuery, state: FSMContext) -> None:
    try:
        _, device_id, action = callback.data.split(":", 2)
    except ValueError:
        await callback.answer("Некорректное действие.", show_alert=True)
        return
    device = get_owned_device(callback.from_user.id, device_id)
    if device is None:
        await callback.answer("Устройство не найдено или принадлежит другому аккаунту.", show_alert=True)
        return

    if action == "end_session":
        if not device_is_online(device):
            await callback.answer("Устройство не в сети.", show_alert=True)
            return
        try:
            enqueue_command(callback.from_user.id, device_id, "end_control_session")
        except ValueError as exc:
            await callback.answer(str(exc), show_alert=True)
            return
        audit(callback.from_user.id, device_id, "control_session_end_requested", "Telegram request")
        await callback.answer("Запрос отправлен")
        await edit_or_answer(callback, "⏹ Запрос на завершение сессии управления поставлен в очередь.", device_panel_keyboard(device_id))
        return

    if action == "control":
        if not device_is_online(device):
            await callback.answer("Устройство не в сети.", show_alert=True)
            return
        if not get_modules(device).get("input_control", False):
            await callback.answer("Модуль выключен локальным владельцем.", show_alert=True)
            if isinstance(callback.message, Message):
                await callback.message.answer(module_disabled_text("input_control"))
            return
        if not MINIAPP_URL:
            await callback.answer("Mini App ещё не настроен.", show_alert=True)
            return
        await callback.answer("Откройте панель управления.")
        launch_keyboard = InlineKeyboardMarkup(
            inline_keyboard=[[InlineKeyboardButton(text="Открыть TreControl", web_app=WebAppInfo(url=MINIAPP_URL))]]
        )
        await edit_or_answer(
            callback,
            "🖱 Модуль ввода разрешён локально. Откройте Mini App и выберите это устройство — подключение тачпада и клавиатуры выполнится через отдельную WebSocket-сессию.",
            launch_keyboard,
        )
        return

    module_key = ACTION_TO_MODULE.get(action)
    if module_key is None:
        await callback.answer("Неизвестное действие.", show_alert=True)
        return
    modules = get_modules(device)
    if not modules.get(module_key, False):
        await callback.answer("Модуль отключён на компьютере.", show_alert=True)
        if isinstance(callback.message, Message):
            await callback.message.answer(module_disabled_text(module_key))
        return
    if not device_is_online(device):
        await callback.answer("Устройство не в сети.", show_alert=True)
        if isinstance(callback.message, Message):
            await callback.message.answer(f"Устройство «{device_title(device)}» сейчас не в сети. Последняя связь: {format_time(float(device['last_seen'])) if device['last_seen'] else 'неизвестно'}.")
        return

    if action == "shell":
        await state.clear()
        await state.set_state(ShellState.waiting_command)
        await state.update_data(device_id=device_id)
        await callback.answer()
        await edit_or_answer(
            callback,
            "SHELL · НОВАЯ КОМАНДА\n\n"
            "Введите команду для локального Shell устройства.\n"
            "Она не будет отправлена без следующего подтверждения.\n\n"
            "Для отмены отправьте /cancel.",
        )
        return

    if action == "messages":
        await state.clear()
        await state.set_state(DesktopMessageState.waiting_text)
        await state.update_data(device_id=device_id)
        await callback.answer()
        await edit_or_answer(
            callback,
            "УВЕДОМЛЕНИЕ НА КОМПЬЮТЕР\n\n"
            "Отправьте текст, который нужно показать на рабочем столе этого ПК.\n"
            "Лимит: 500 символов. Для отмены отправьте /cancel.",
        )
        return

    command_kind = ACTION_TO_COMMAND[action]
    try:
        command_id = enqueue_command(callback.from_user.id, device_id, command_kind)
    except ValueError as exc:
        await callback.answer(str(exc), show_alert=True)
        return
    await callback.answer("Запрос поставлен в очередь")
    await edit_or_answer(
        callback,
        f"✅ Запрос «{MODULE_INFO[module_key][1]}» отправлен устройству «{device_title(device)}».\nID: {command_id[:8]}",
        device_panel_keyboard(device_id),
    )


@DP.callback_query(F.data.startswith("device_history:"))
async def callback_device_history(callback: CallbackQuery) -> None:
    device_id = callback.data.split(":", 1)[1]
    device = get_owned_device(callback.from_user.id, device_id)
    if device is None:
        await callback.answer("Устройство не найдено.", show_alert=True)
        return
    with db_conn() as db:
        rows = db.execute(
            "SELECT kind, status, created_at, result_text FROM commands WHERE device_id = ? AND owner_tg_id = ? ORDER BY created_at DESC LIMIT ?",
            (device_id, callback.from_user.id, HISTORY_LIMIT),
        ).fetchall()
    if not rows:
        text = f"📜 История · {device_title(device)}\n\nКоманд пока нет."
    else:
        lines = [f"📜 История · {device_title(device)}", ""]
        for row in rows:
            status = {"queued": "⏳ очередь", "sent": "📤 отправлено", "done": "✅ выполнено", "error": "❌ ошибка"}.get(row["status"], row["status"])
            lines.append(f"{format_time(float(row['created_at']))} · {COMMAND_LABELS.get(row['kind'], row['kind'])} · {status}")
            if row["status"] in ("done", "error") and row["result_text"]:
                result = row["result_text"].replace("\n", " ").strip()
                lines.append(f"  {result[:140]}")
    await callback.answer()
    await edit_or_answer(callback, "\n".join(lines), device_panel_keyboard(device_id))


@DP.callback_query(F.data.startswith("device_rename:"))
async def callback_device_rename(callback: CallbackQuery, state: FSMContext) -> None:
    device_id = callback.data.split(":", 1)[1]
    device = get_owned_device(callback.from_user.id, device_id)
    if device is None:
        await callback.answer("Устройство не найдено.", show_alert=True)
        return
    await state.clear()
    await state.set_state(RenameDeviceState.waiting_name)
    await state.update_data(device_id=device_id)
    await callback.answer()
    await edit_or_answer(callback, f"Введите новое отображаемое имя для «{device_title(device)}».\nДо 40 символов. Отмена: /cancel.")


@DP.message(RenameDeviceState.waiting_name)
async def rename_device_input(message: Message, state: FSMContext) -> None:
    if not message.from_user or not message.text:
        return
    name = clean_metadata(message.text, 40)
    if not name or name.startswith("/"):
        await message.answer("Имя должно содержать от 1 до 40 символов. Попробуйте ещё раз или /cancel.")
        return
    data = await state.get_data()
    device_id = data.get("device_id")
    device = get_owned_device(message.from_user.id, device_id or "")
    if device is None:
        await state.clear()
        await message.answer("Устройство не найдено.", reply_markup=main_menu())
        return
    with db_conn() as db:
        db.execute("UPDATE devices SET display_name = ? WHERE device_id = ? AND owner_tg_id = ?", (name, device_id, message.from_user.id))
    await state.clear()
    audit(message.from_user.id, device_id, "device_renamed", name)
    updated = get_owned_device(message.from_user.id, device_id)
    await message.answer(f"✅ Устройство переименовано: {device_title(updated)}", reply_markup=main_menu())
    await message.answer(format_device_info(updated), reply_markup=device_panel_keyboard(device_id))


@DP.callback_query(F.data.startswith("device_remove:"))
async def callback_device_remove(callback: CallbackQuery) -> None:
    device_id = callback.data.split(":", 1)[1]
    device = get_owned_device(callback.from_user.id, device_id)
    if device is None:
        await callback.answer("Устройство не найдено.", show_alert=True)
        return
    keyboard = InlineKeyboardMarkup(inline_keyboard=[
        [InlineKeyboardButton(text="Да, удалить", callback_data=f"device_remove_confirm:{device_id}")],
        [InlineKeyboardButton(text="Отмена", callback_data=f"device:{device_id}")],
    ])
    await callback.answer()
    await edit_or_answer(
        callback,
        f"Удалить «{device_title(device)}» из аккаунта TreControl?\n\nЕго токен будет отозван, а ожидающие команды удалены. Для повторного подключения потребуется новая привязка.",
        keyboard,
    )


@DP.callback_query(F.data.startswith("device_remove_confirm:"))
async def callback_device_remove_confirm(callback: CallbackQuery) -> None:
    device_id = callback.data.split(":", 1)[1]
    device = get_owned_device(callback.from_user.id, device_id)
    if device is None:
        await callback.answer("Устройство уже удалено.", show_alert=True)
        return
    title = device_title(device)
    with db_conn() as db:
        db.execute("DELETE FROM commands WHERE device_id = ? AND owner_tg_id = ?", (device_id, callback.from_user.id))
        db.execute("DELETE FROM pairings WHERE device_id = ?", (device_id,))
        db.execute("DELETE FROM devices WHERE device_id = ? AND owner_tg_id = ?", (device_id, callback.from_user.id))
    audit(callback.from_user.id, None, "device_removed", f"{title} ({device_id})")
    await callback.answer("Устройство удалено")
    await edit_or_answer(callback, f"🗑 Устройство «{title}» удалено. Токен доступа отозван.")


# =============================================================================
# Shell flow — OFF by default, local opt-in + Telegram confirmation
# =============================================================================



@DP.message(DesktopMessageState.waiting_text)
async def desktop_message_input(message: Message, state: FSMContext) -> None:
    if not message.from_user or not message.text:
        return
    text = message.text.strip()
    if not text:
        await message.answer("Текст уведомления пуст. Введите сообщение или /cancel.")
        return
    if len(text) > 500:
        await message.answer("Слишком длинное сообщение. Максимум 500 символов.")
        return
    data = await state.get_data()
    device_id = data.get("device_id")
    device = get_owned_device(message.from_user.id, device_id or "")
    if device is None:
        await state.clear()
        await message.answer("Устройство не найдено. Повторите выбор компьютера.", reply_markup=main_menu())
        return
    if not device_is_online(device):
        await state.clear()
        await message.answer("Устройство не в сети. Уведомление не отправлено.")
        return
    if not get_modules(device).get("messages", False):
        await state.clear()
        await message.answer(module_disabled_text("messages"))
        return
    try:
        command_id = enqueue_command(
            message.from_user.id,
            device_id,
            "get_messages",
            {"title": "TreControl", "message": text},
        )
    except ValueError as exc:
        await state.clear()
        await message.answer(str(exc))
        return
    await state.clear()
    audit(message.from_user.id, device_id, "desktop_notification_queued", f"command_id={command_id}")
    await message.answer(
        f"✅ Уведомление отправлено в очередь для «{device_title(device)}».\n"
        "Оно появится на рабочем столе после получения команды клиентом.",
        reply_markup=main_menu(),
    )


@DP.message(ShellState.waiting_command)
async def shell_command_input(message: Message, state: FSMContext) -> None:
    if not message.from_user or not message.text:
        return
    command = message.text.strip()
    if not command:
        await message.answer("Пустая команда. Введите команду или /cancel.")
        return
    if len(command) > MAX_SHELL_COMMAND_LENGTH:
        await message.answer(f"Команда слишком длинная. Лимит: {MAX_SHELL_COMMAND_LENGTH} символов.")
        return
    data = await state.get_data()
    device_id = data.get("device_id")
    device = get_owned_device(message.from_user.id, device_id or "")
    if device is None:
        await state.clear()
        await message.answer("Устройство не найдено. Повторите выбор компьютера.", reply_markup=main_menu())
        return
    if not device_is_online(device):
        await state.clear()
        await message.answer("Устройство не в сети. Shell-команда не отправлена.", reply_markup=main_menu())
        return
    if not get_modules(device).get("shell", False):
        await state.clear()
        await message.answer(module_disabled_text("shell"))
        return

    await state.update_data(shell_command=command)
    await state.set_state(ShellState.waiting_confirmation)
    keyboard = InlineKeyboardMarkup(inline_keyboard=[
        [InlineKeyboardButton(text="✅ Подтвердить отправку", callback_data="shell:confirm")],
        [InlineKeyboardButton(text="Отмена", callback_data="shell:cancel")],
    ])
    preview = command if len(command) <= 1800 else command[:1800] + "\n…"
    await message.answer(
        "ПОДТВЕРЖДЕНИЕ SHELL\n\n"
        f"Устройство: {device_title(device)}\n"
        f"ОС: {device['os_name']}\n\n"
        f"Команда:\n{preview}\n\n"
        "Команда будет выполнена локальным агентом от имени пользователя, запустившего TreControl. "
        "Не подтверждайте незнакомые команды.",
        reply_markup=keyboard,
    )


@DP.callback_query(ShellState.waiting_confirmation, F.data == "shell:confirm")
async def shell_confirm(callback: CallbackQuery, state: FSMContext) -> None:
    data = await state.get_data()
    device_id = data.get("device_id")
    command = data.get("shell_command")
    if not device_id or not command:
        await state.clear()
        await callback.answer("Запрос Shell истёк. Начните заново.", show_alert=True)
        return
    device = get_owned_device(callback.from_user.id, device_id)
    if device is None:
        await state.clear()
        await callback.answer("Устройство недоступно.", show_alert=True)
        return
    if not device_is_online(device):
        await state.clear()
        await callback.answer("Устройство не в сети.", show_alert=True)
        await edit_or_answer(callback, "Устройство не в сети. Команда не отправлена.")
        return
    if not get_modules(device).get("shell", False):
        await state.clear()
        await callback.answer("Shell отключён на компьютере.", show_alert=True)
        await edit_or_answer(callback, module_disabled_text("shell"))
        return
    try:
        command_id = enqueue_command(
            callback.from_user.id,
            device_id,
            "shell_exec",
            {"command": command, "timeout_seconds": 60, "shell": "default"},
        )
    except ValueError as exc:
        await state.clear()
        await callback.answer(str(exc), show_alert=True)
        return
    audit(callback.from_user.id, device_id, "shell_confirmed", f"command_id={command_id}")
    await state.clear()
    await callback.answer("Команда отправлена")
    await edit_or_answer(
        callback,
        f"✅ Shell-команда поставлена в очередь для «{device_title(device)}».\nID: {command_id[:8]}\n\nРезультат придёт отдельным сообщением.",
    )


@DP.callback_query(F.data == "shell:cancel")
async def shell_cancel(callback: CallbackQuery, state: FSMContext) -> None:
    await state.clear()
    await callback.answer("Отменено")
    await edit_or_answer(callback, "Выполнение Shell отменено.")


# =============================================================================
# Profile, audit and command history
# =============================================================================

@DP.message(Command("profile"))
@DP.message(F.text == "Профиль")
async def profile(message: Message) -> None:
    if not await require_registered(message):
        return
    with db_conn() as db:
        user = db.execute("SELECT * FROM users WHERE tg_id = ?", (message.from_user.id,)).fetchone()
        count = db.execute("SELECT COUNT(*) AS n FROM devices WHERE owner_tg_id = ?", (message.from_user.id,)).fetchone()["n"]
        online = db.execute(
            "SELECT COUNT(*) AS n FROM devices WHERE owner_tg_id = ? AND last_seen IS NOT NULL AND last_seen >= ?",
            (message.from_user.id, time.time() - ONLINE_TIMEOUT_SECONDS),
        ).fetchone()["n"]
        commands = db.execute("SELECT COUNT(*) AS n FROM commands WHERE owner_tg_id = ?", (message.from_user.id,)).fetchone()["n"]
    username = f"@{message.from_user.username}" if message.from_user.username else "не указан"
    created = format_time(float(user["created_at"])) if user else "неизвестно"
    await message.answer(
        "АККАУНТ TRECONTROL\n\n"
        f"Имя: {message.from_user.full_name}\n"
        f"Username: {username}\n"
        f"Telegram ID: {message.from_user.id}\n"
        f"Дата регистрации: {created}\n\n"
        f"Устройств: {count}\nВ сети: {online}\nКоманд отправлено: {commands}",
        reply_markup=main_menu(),
    )


@DP.message(Command("history"))
@DP.message(F.text == "История")
async def history(message: Message) -> None:
    if not await require_registered(message):
        return
    with db_conn() as db:
        rows = db.execute(
            "SELECT c.kind, c.status, c.created_at, c.result_text, d.display_name, d.pc_name "
            "FROM commands c LEFT JOIN devices d ON d.device_id = c.device_id "
            "WHERE c.owner_tg_id = ? ORDER BY c.created_at DESC LIMIT ?",
            (message.from_user.id, HISTORY_LIMIT),
        ).fetchall()
        events = db.execute(
            "SELECT event_type, detail, created_at FROM audit_events WHERE owner_tg_id = ? ORDER BY created_at DESC LIMIT 8",
            (message.from_user.id,),
        ).fetchall()
    lines = ["📜 ИСТОРИЯ TRECONTROL", ""]
    if not rows:
        lines.append("Команд пока нет.")
    else:
        for row in rows:
            title = row["display_name"] or row["pc_name"] or "Удалённое устройство"
            status = {"queued": "⏳ очередь", "sent": "📤 отправлено", "done": "✅ выполнено", "error": "❌ ошибка"}.get(row["status"], row["status"])
            lines.append(f"{format_time(float(row['created_at']))} · {title} · {COMMAND_LABELS.get(row['kind'], row['kind'])} · {status}")
            if row["result_text"] and row["status"] in ("done", "error"):
                lines.append(f"  {row['result_text'].replace(chr(10), ' ')[:120]}")
    if events:
        lines.extend(["", "ПОСЛЕДНИЕ СОБЫТИЯ"])
        event_names = {
            "device_paired": "Устройство привязано",
            "device_activated": "Устройство активировано",
            "device_online": "Устройство подключилось",
            "device_removed": "Устройство удалено",
            "device_renamed": "Устройство переименовано",
            "module_changed": "Изменён доступ модуля",
            "module_disabled": "Модуль отключён",
            "shell_confirmed": "Shell подтверждён",
        }
        for event in events:
            detail = f" — {event['detail']}" if event["detail"] else ""
            lines.append(f"{format_time(float(event['created_at']))} · {event_names.get(event['event_type'], event['event_type'])}{detail[:100]}")
    await send_long_message(message.chat.id, "\n".join(lines))


@DP.message(F.text)
async def fallback_message(message: Message) -> None:
    if message.from_user and not user_exists(message.from_user.id):
        await message.answer("Для начала работы отправьте /start и создайте аккаунт.")
        return
    await message.answer("Не понял запрос. Используйте кнопки меню или /help.", reply_markup=main_menu())


# =============================================================================
# Startup / shutdown
# =============================================================================

async def run() -> None:
    global BOT
    if not BOT_TOKEN:
        raise SystemExit("Не задан TELEGRAM_BOT_TOKEN. Установите токен через переменную окружения.")

    init_db()
    BOT = Bot(token=BOT_TOKEN)
    server = uvicorn.Server(
        uvicorn.Config(
            API,
            host=API_HOST,
            port=API_PORT,
            log_level="warning",
            access_log=False,
            server_header=False,
            ws="websockets",
            ws_max_size=4096,
            ws_max_queue=16,
            workers=1,
        )
    )

    log.info("Starting %s %s | API %s:%s", APP_NAME, APP_VERSION, API_HOST, API_PORT)
    bot_task = asyncio.create_task(DP.start_polling(BOT, close_bot_session=False))
    api_task = asyncio.create_task(server.serve())
    try:
        await asyncio.gather(bot_task, api_task)
    finally:
        server.should_exit = True
        for task in (bot_task, api_task):
            if not task.done():
                task.cancel()
        await asyncio.gather(bot_task, api_task, return_exceptions=True)
        if BOT is not None:
            await BOT.session.close()
            BOT = None


def main() -> None:
    try:
        asyncio.run(run())
    except KeyboardInterrupt:
        log.info("TreControl stopped")


if __name__ == "__main__":
    main()
