#!/usr/bin/env python3
"""Lite is a lightweight desktop web browser built with wxPython and the operating system's WebView engine.

On Windows, Lite uses Microsoft Edge WebView2. It does not bundle a separate Chromium build.
Features include tabs, bookmarks, browsing history, ad blocking, themes, secure DNS,
site-data management, and resource monitoring.

Run:     python lite.py [URL]
Install: pip install wxPython

User data is stored in ~/.lite by default. Set LITE_DATA to use another folder, or run
python lite.py --where to print the active data locations.

Source layout:
  1. Shared constants and policies
  2. Common utilities
  3. User data and settings
  4. Themes, colors, and shortcuts
  5. Networking, ad blocking, and secure DNS
  6. Injected page scripts
  7. WebView2 profile, cookies, and site data
  8. System resource monitoring
  8b. Resource management and tab suspension
  9. Built-in pages (New Tab and History)
 10. Address-bar suggestions
 11. Favicons
 12. Main window controls
 13. Custom dialog controls
 14. Dialogs and settings
 15. Main browser window
 16. Application startup

The WebView engine is supplied by the operating system and is not packaged with Lite."""
import base64
import colorsys
import gc
import html
import hmac
import io
import json
import math
import os
import re
import random
import shutil
import struct
import sys
import threading
import time
import unicodedata
import zlib
from collections import deque, namedtuple
from datetime import date, datetime, timedelta
from functools import cache, lru_cache
from pathlib import Path
from string import Template
from urllib.parse import quote_plus, unquote, unquote_plus, unquote_to_bytes, urljoin, urlsplit

import wx
import wx.html2


# ======================================================================================================================
# 1. SHARED CONSTANTS

# ======================================================================================================================

HOME = Path.home() / ".lite"
POINTER = HOME / "location.json"
ENV_DATA = "LITE_DATA"
APP, APP_SOURCE = HOME, "default"
SEARCH = "https://www.google.com/search?q="
WEB = ("http://", "https://")

VIDEO_CDN = "*.googlevideo.com;*.ytimg.com;*.nflxvideo.net;*.ttvnw.net;*.fbcdn.net"
# --- Resource management modes (implemented in Section 8b) ---


RES_DEFAULT = "balanced"
RES_MODES = {
    "quality": {
        "label": 'Prioritize quality', "hint": 'Best compatibility and smoothness; uses more memory',
        "sleep_after": 0, "pressure": 92, "pressure_idle": 900, "max_awake": 0, "protect_live": True,
        "levels": (None, None), "own_after": 0, "trim_after": 0, "trim_load": 0,
        "flags": ("--disable-backgrounding-occluded-windows",), "off_features": ("CalculateNativeWinOcclusion",),
    },
    "balanced": {
        "label": 'Balanced', "hint": 'Recommended: moderate resource savings with minimal disruption',
        "sleep_after": 1800, "pressure": 82, "pressure_idle": 300, "max_awake": 12, "protect_live": True,
        "levels": ({"mem": 4}, {"mem": 3, "gpu": 1}), "own_after": 60, "trim_after": 0, "trim_load": 0,
        "flags": ("--disable-back-forward-cache",), "off_features": (),
    },
    "performance": {
        "label": 'Prioritize performance', "hint": 'Lowest resource usage; background tabs sleep sooner',
        "sleep_after": 300, "pressure": 72, "pressure_idle": 60, "max_awake": 4, "protect_live": False,
        "levels": ({"prio": "below", "mem": 3, "gpu": 1}, {"prio": "below", "mem": 2, "gpu": 0, "eco": True}),
        "own_after": 20, "trim_after": 120, "trim_load": 0,
        "flags": ("--disable-back-forward-cache", "--disable-smooth-scrolling", "--force-prefers-reduced-motion"), "off_features": (),
    },
}
RES_TICK_MS = 15000
POLICY_EVERY = 60
SLEEP_CAP_IDLE = 180
SLEEP_MIN_IDLE = 60
SLEEP_CRITICAL_LOAD = 96
SLEEP_PER_TICK, SLEEP_PER_TICK_PRESSED = 2, 5
BUSY_RECHECK = 120
PROBE_TIMEOUT = 30
MEDIA_WAIT_MS = 1500
MEDIA_HOLD = 120
WAKE_CHECK_MS = 12000
RELOAD_WATCH_MS = 4000
HEARTBEAT_MISS = 2
HUNG_REBUILD = 6
MONITOR_EVERY = 2.0
TAB_HOVER_DELAY_MS = 3000
TAB_METRIC_WINDOW = 0.65
SPEED_URL = "https://speed.cloudflare.com"
CREDIT = 'Created by Mèo Đi Mưa (@fie_cantlove), with AI assistance ❤'
GITHUB_URL = "https://github.com/lunavio/Lite-Browser"
HISTORY_SAVE_MS = 3000
HISTORY_RETRY_MS = (5000, 15000, 60000)
MAX_TIME = 32503680000
FAVICON_DEADLINE = 10.0
PAGE_KEY_GAP = 0.3
PAGE_KEY_GAP_FAST = 0.1
REPEAT_ACTIONS = frozenset(("vol_up", "vol_down", "next_tab", "prev_tab"))
_LOG_LOCK = threading.Lock()
LOG_MAX_BYTES = 2 * 1024 * 1024
LOG_BACKUPS = 3


# ======================================================================================================================
# 2. COMMON UTILITIES

# ======================================================================================================================

# --- JSON files and bundled resources ---
MAX_JSON_BYTES = 32 * 1024 * 1024


def load_json(path, default):

    try:
        with path.open("rb") as f:
            raw = f.read(MAX_JSON_BYTES + 1)
    except OSError:
        return default
    if len(raw) > MAX_JSON_BYTES:
        keep_corrupt(path)
        return default
    if not raw.strip():
        return default
    try:
        return json.loads(raw.decode("utf-8-sig"))
    except (ValueError, UnicodeError):
        keep_corrupt(path)
        return default


def keep_corrupt(path):

    try:
        path.replace(path.with_name("%s.corrupt-%s" % (path.name, time.strftime("%Y%m%d-%H%M%S"))))
        for extra in sorted(path.parent.glob(path.name + ".corrupt-*"))[:-3]:
            extra.unlink()
    except OSError:
        pass


def save_json(path, data):

    import tempfile
    path.parent.mkdir(parents=True, exist_ok=True)
    payload = json.dumps(data, ensure_ascii=False, indent=1).encode("utf-8", "replace")
    fd, tmp_name = tempfile.mkstemp(prefix=path.name + ".", suffix=".tmp", dir=str(path.parent))
    tmp = Path(tmp_name)
    try:
        with os.fdopen(fd, "wb") as f:
            f.write(payload)
            f.flush()
            try:
                os.fsync(f.fileno())
            except OSError:
                pass
        for attempt in range(4):
            try:
                tmp.replace(path)
                return
            except (PermissionError, OSError):
                if attempt == 3:
                    raise
                time.sleep(0.05 * (attempt + 1))
    except BaseException:
        try:
            os.close(fd)
        except OSError:
            pass
        try:
            tmp.unlink()
        except OSError:
            pass
        raise


def append_error_log(text):

    path = APP / "error.log"
    message = str(text)
    if len(message) > 100_000:
        message = '[log truncated]\n' + message[-100_000:]
    line = time.strftime("%Y-%m-%d %H:%M:%S\n") + message + "\n\n"
    try:
        APP.mkdir(parents=True, exist_ok=True)
        with _LOG_LOCK:
            try:
                if path.stat().st_size + len(line.encode("utf-8", "replace")) > LOG_MAX_BYTES:
                    oldest = path.with_name(path.name + ".%d" % LOG_BACKUPS)
                    try:
                        oldest.unlink()
                    except FileNotFoundError:
                        pass
                    for n in range(LOG_BACKUPS - 1, 0, -1):
                        src, dst = path.with_name(path.name + ".%d" % n), path.with_name(path.name + ".%d" % (n + 1))
                        if src.exists():
                            try:
                                os.replace(src, dst)
                            except OSError:
                                pass
                    try:
                        os.replace(path, path.with_name(path.name + ".1"))
                    except OSError:
                        pass
            except (FileNotFoundError, OSError):
                pass
            with open(path, "a", encoding="utf-8", errors="replace") as f:
                f.write(line)
    except OSError:
        pass


def log_error(text):

    append_error_log(text)


def resource(name):

    return Path(getattr(sys, "_MEIPASS", Path(__file__).resolve().parent)) / name


# --- URLs and text ---
IPV4 = re.compile(r"(?:(?:25[0-5]|2[0-4]\d|1\d\d|[1-9]?\d)\.){3}(?:25[0-5]|2[0-4]\d|1\d\d|[1-9]?\d)")


def to_url(text):

    t = text.strip()
    if not t:
        return ""

    scheme = re.match(r"[a-z][a-z0-9+.-]*:", t, re.I)
    host_port = re.match(r"^(?:\[[0-9a-f:.]+\]|[^:/?#]+):\d+(?:[/?#]|$)", t, re.I)
    if scheme and not host_port:
        try:
            parts = urlsplit(t)
            if parts.scheme.lower() in ("http", "https") and parts.hostname and not re.search(r"\s", t):
                _ = parts.port
                return t
            if parts.scheme.lower() == "about" and parts.path.lower() == "blank" and not parts.netloc:
                return "about:blank"
        except ValueError:
            pass
        return SEARCH + quote_plus(t)
    host = re.split(r"[/?#]", t, maxsplit=1)[0].rsplit("@", 1)[-1]
    name = re.sub(r":\d+$", "", host)
    v6 = re.fullmatch(r"\[[0-9a-f]*:[0-9a-f:.]*\]", name, re.I)  # [::1], [2001:db8::1]
    local = name.lower() == "localhost" or IPV4.fullmatch(name) or v6


    domain = has_known_suffix(name)
    if not re.search(r"\s", t) and (local or domain):
        return ("http://" if local else "https://") + t
    return SEARCH + quote_plus(t)


def web_parts(url):

    if not isinstance(url, str) or not url or len(url) > 16384 or any(ord(c) < 32 or ord(c) == 127 for c in url):
        return None
    try:
        parts = urlsplit(url)
        host = (parts.hostname or "").lower()
        _ = parts.port
    except ValueError:
        return None
    if parts.scheme.lower() not in ("http", "https") or not host or any(c.isspace() for c in host):
        return None
    return parts, host.removeprefix("www.")


def host_name(url):

    wp = web_parts(url)
    return wp[1] if wp else ""


def origin_of(url):

    try:
        u = urlsplit(url)
        port = u.port
    except ValueError:
        return ""
    scheme = u.scheme.lower()
    if scheme not in ("http", "https") or not u.hostname:
        return ""
    host = "[%s]" % u.hostname if ":" in u.hostname else u.hostname
    default = 443 if scheme == "https" else 80
    return "%s://%s%s" % (scheme, host, ":%d" % port if port and port != default else "")


NON_ASCII_ESCAPES = re.compile(r"(?:%[89A-Fa-f][0-9A-Fa-f])+")


def unescape_url(text):

    def decode(m):
        try:
            decoded = bytes.fromhex(m.group().replace("%", "")).decode("utf-8")
        except ValueError:
            return m.group()


        return "".join(quote_plus(c) if unicodedata.category(c)[0] in "CZ" else c for c in decoded)
    return NON_ASCII_ESCAPES.sub(decode, text)


def short_url(url):

    return unescape_url(re.sub(r"^https?://(www\.)?", "", url.split("#", 1)[0], flags=re.I).rstrip("/"))


@lru_cache(maxsize=4096)
def fold_char(ch):
    d = unicodedata.normalize("NFD", ch)
    if len(d) > 1 and ord(d[0]) < 0x250 and all(unicodedata.combining(c) for c in d[1:]):
        ch = d[0]
    ch = ch.lower()[:1]
    return "d" if ch == "đ" else ch


def fold(text):

    return text.lower() if text.isascii() else "".join(map(fold_char, text))


# --- Formatting ---
def fmt_size(n):
    if n is None:
        return "—"
    try:
        n = float(n)
        if not math.isfinite(n) or n < 0:
            return "0 B"
    except (ValueError, TypeError):
        return "—"
    for unit in ("B", "KB", "MB", "GB"):
        if n < 1024 or unit == "GB":
            return "%d B" % round(n) if unit == "B" else "%.1f %s" % (n, unit)
        n /= 1024


def short(text, n=60):

    t = " ".join(str(text).split())
    return t if len(t) <= n else t[: n - 1] + "…"


def label(b, n=60):

    t = " ".join((b.get("title") or b["url"]).split())
    if len(t) > n:
        t = t[: n - 1] + "…"
    return t.replace("&", "&&")


def clean_time(t):

    if isinstance(t, bool) or not isinstance(t, (int, float)):
        return 0
    if isinstance(t, float) and not math.isfinite(t):
        return 0
    try:
        return int(min(max(t, 0), MAX_TIME))
    except (OverflowError, ValueError):
        return 0


# ======================================================================================================================
# 3. USER DATA AND SETTINGS

# ======================================================================================================================

# --- Data locations ---


DATA_FILES = (("settings.json", 'Settings'), ("bookmarks.json", "Bookmark"), ("history.json", 'Browsing history'),
              ("error.log", 'Error log'), ("network-report.txt", 'Connection error report'), ("cpu-report.txt", 'CPU report'))
WALLPAPER_FILE = re.compile(r"wallpaper\.(jpe?g|png|gif|webp|bmp)")
PROFILE_ENV = "WEBVIEW2_USER_DATA_FOLDER"
WEB_SOURCE = "default"
Spot = namedtuple("Spot", "label path folder size")


def user_path(text, base=None):

    text = os.path.expandvars(os.path.expanduser(str(text or "").strip().strip('"')))
    if not text or "\x00" in text:
        return None
    path = Path(text)
    if not path.is_absolute() and base is not None:
        path = base / path
    return path if path.is_absolute() else None


def read_pointer():

    try:
        data = json.loads(POINTER.read_text(encoding="utf-8"))
    except (OSError, ValueError):
        return {}
    return data if isinstance(data, dict) else {}


def write_pointer(**changes):

    data = read_pointer()
    for key, value in changes.items():
        if value is None:
            data.pop(key, None)
        else:
            data[key] = value
    if data:
        save_json(POINTER, data)
    else:
        try:
            POINTER.unlink()
        except FileNotFoundError:
            pass


def locate_data():

    try:
        here = Path.cwd()
    except OSError:
        here = None
    path = user_path(os.environ.get(ENV_DATA), here)
    if path:
        return path, "env"
    path = user_path(read_pointer().get("data"))
    return (path, "custom") if path else (HOME, "default")


APP, APP_SOURCE = locate_data()


def norm(path):
    try:
        return os.path.normcase(os.path.realpath(path))
    except (OSError, ValueError):
        return os.path.normcase(os.path.abspath(path))


def same_path(a, b):
    return norm(a) == norm(b)


def inside(child, parent):

    a, b = norm(child), norm(parent)
    return a == b or a.startswith(b.rstrip("\\/") + os.sep)


def use_data_dir(path):

    global APP, APP_SOURCE
    APP, APP_SOURCE = path, "default" if same_path(path, HOME) else "custom"


def check_writable(folder):

    import tempfile
    folder.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(dir=folder, prefix=".lite-test-"):
        pass


def data_files(folder):

    try:
        found = {f.name: f for f in Path(folder).iterdir() if not f.is_symlink() and f.is_file()}
    except OSError:
        return []
    names = [n for n, _label in DATA_FILES] + sorted(n for n in found if WALLPAPER_FILE.fullmatch(n))
    return [found[n] for n in names if n in found]


def pick_target(chosen, is_ours):

    try:
        busy = chosen.is_dir() and any(chosen.iterdir())
    except OSError:
        busy = False
    return chosen / "Lite" if busy and not is_ours(chosen) else chosen


def folder_problem(new, current):

    if same_path(new, current):
        return 'This is the current location.'
    if inside(new, current):
        return 'The selected folder cannot be inside the current data folder.'
    try:
        if new.exists() and not new.is_dir():
            return '%s is a file, not a folder.' % new
    except OSError:
        pass
    return ""


def keep_backup(dst):

    stamp = datetime.now().strftime("%Y%m%d-%H%M%S")
    for n in range(1, 1000):
        bak = dst.with_name("%s.bak-%s%s" % (dst.name, stamp, "" if n == 1 else "-%d" % n))
        if os.path.lexists(bak):
            continue
        try:
            os.rename(dst, bak)
        except FileExistsError:
            continue
        return bak
    raise OSError('Could not find an available backup name for %s.' % dst.name)


def move_data(old, new):

    check_writable(new)
    files, made, saved = data_files(old), [], []
    try:
        for src in files:
            dst = new / src.name
            if dst.exists():
                bak = keep_backup(dst)
                saved.append((dst, bak))
            made.append(dst)
            shutil.copy2(src, dst)
            if dst.stat().st_size != src.stat().st_size:
                raise OSError('The copy of %s is incomplete.' % src.name)
        write_pointer(data=None if same_path(new, HOME) else str(new))
    except OSError:
        for dst in made:
            try:
                dst.unlink()
            except OSError:
                pass
        for dst, bak in saved:
            try:
                os.replace(bak, dst)
            except OSError:
                pass
        raise
    for src in files:
        try:
            src.unlink()
        except OSError:
            pass
    return len(files)


def dir_size(folder, limit=500_000):

    total, seen = 0, 0
    for root, _dirs, names in os.walk(folder):
        for name in names:
            try:
                total += os.lstat(os.path.join(root, name)).st_size
            except OSError:
                pass
            seen += 1
            if seen >= limit:
                return total
    return total


def storage_rows(measure=False):

    def item(label, path):
        try:
            return Spot(label, path, False, path.stat().st_size)
        except OSError:
            return Spot(label, path, False, None)
    names = dict(DATA_FILES)
    rows = [item(names[n], APP / n) for n in ("settings.json", "bookmarks.json", "history.json")]
    wall = [f for f in data_files(APP) if WALLPAPER_FILE.fullmatch(f.name)]
    rows.append(item('New Tab wallpaper', wall[0]) if wall else Spot('New Tab wallpaper', APP / "wallpaper.*", False, None))
    rows += [s for s in (item(names[n], APP / n) for n in ("error.log", "network-report.txt", "cpu-report.txt")) if s.size is not None]
    pointer = item('Custom location file', POINTER)
    if pointer.size is not None:
        rows.append(pointer)
    root = web_root() if sys.platform == "win32" else None
    if root is not None:
        folder = root / "EBWebView"
        size = None if not folder.is_dir() else dir_size(folder) if measure else -1
        rows.append(Spot('Cookies and site data', folder, True, size))
    return rows


def print_locations():

    if sys.stdout is None:
        return
    try:
        sys.stdout.reconfigure(errors="replace")
    except (AttributeError, ValueError):
        pass
    how = {"default": 'default', "custom": 'custom (stored in %s)' % POINTER, "env": 'set by the %s environment variable' % ENV_DATA}
    print('Lite data folder: %s (%s)' % (APP, how[APP_SOURCE]))
    for s in storage_rows(measure=True):
        print("  %-30s %s  [%s]" % (s.label, s.path, 'not available' if s.size is None else fmt_size(s.size)))


def ensure_data_dir():

    if same_path(APP, HOME):
        return ""
    try:
        check_writable(APP)
        return ""
    except OSError as err:
        bad = APP
        use_data_dir(HOME)
        return ('Cannot use data folder %s (%s).\nLite is temporarily using %s. The data in the original folder is safe. Reconnect the drive and restart Lite, or choose another location in Settings > Storage.' % (bad, err.strerror or err, HOME))


# --- Bookmarks, history, and settings ---
class Bookmarks:


    BAR, OTHER = "bar", "other"
    LIMIT = 10000
    MAX_TITLE = 4096
    MAX_URL = 8192
    MAX_ICON_TEXT = 100000

    def __init__(self, path):
        self.path = path
        data = load_json(path, [])
        self.items = []
        for b in data if isinstance(data, list) else []:
            if len(self.items) >= self.LIMIT:
                break
            url = b.get("url") if isinstance(b, dict) else None
            if isinstance(url, str) and len(url) <= self.MAX_URL and web_parts(url):
                title = str(b.get("title") or url)[:self.MAX_TITLE]
                item = {"title": title, "url": url}
                if b.get("folder") == self.OTHER:
                    item["folder"] = self.OTHER
                icon = b.get("icon")
                if isinstance(icon, str) and 0 < len(icon) <= self.MAX_ICON_TEXT:
                    item["icon"] = icon
                self.items.append(item)

    def get(self, url):
        return next((b for b in self.items if b["url"] == url), None)

    def has(self, url):
        return self.get(url) is not None

    @property
    def bar(self):

        return [b for b in self.items if b.get("folder") != self.OTHER]

    @property
    def other(self):

        return [b for b in self.items if b.get("folder") == self.OTHER]

    def add(self, url, title, folder=BAR):

        if not isinstance(url, str) or len(url) > self.MAX_URL or not web_parts(url):
            return None
        b = self.get(url)
        if b is None:
            if len(self.items) >= self.LIMIT:
                return None
            b = {"title": " ".join(str(title or "").split())[:self.MAX_TITLE] or url, "url": url}
            if folder == self.OTHER:
                b["folder"] = self.OTHER
            self.items.append(b)
            self.save()
        return b

    def update(self, url, title=None, folder=None):

        b = self.get(url)
        if b is None:
            return
        if title is not None:
            b["title"] = (" ".join(str(title).split()) or url)[:self.MAX_TITLE]
        if folder == self.OTHER:
            b["folder"] = self.OTHER
        elif folder == self.BAR:
            b.pop("folder", None)
        self.save()

    def remove(self, url):
        self.items = [b for b in self.items if b["url"] != url]
        self.save()

    def move(self, url, step):

        b = self.get(url)
        if b is None:
            return False
        group = self.other if b.get("folder") == self.OTHER else self.bar
        i = next(k for k, x in enumerate(group) if x is b) + step
        if not 0 <= i < len(group):
            return False
        a, c = next(k for k, x in enumerate(self.items) if x is b), next(k for k, x in enumerate(self.items) if x is group[i])
        self.items[a], self.items[c] = self.items[c], self.items[a]
        self.save()
        return True

    def has_host(self, host):

        return any(host_name(b["url"]) == host for b in self.items)

    def set_icon(self, host, icon):

        changed = False
        for b in self.items:
            if b.get("icon") != icon and host_name(b["url"]) == host:
                b["icon"] = icon
                changed = True
        return changed

    def save(self):
        save_json(self.path, self.items)


class History:


    LIMIT = 1000

    def __init__(self, path):
        self.path = path
        self.dirty = False
        data = load_json(path, [])
        self.items = []
        for h in data if isinstance(data, list) else []:
            if len(self.items) >= self.LIMIT:
                break
            url = h.get("url") if isinstance(h, dict) else None
            if isinstance(url, str) and len(url) <= 8192 and web_parts(url):
                self.items.append({
                    "url": url,
                    "title": str(h.get("title") or "")[:4096],
                    "t": clean_time(h.get("t")),
                })

    def visit(self, url):
        if not isinstance(url, str) or len(url) > 8192 or not web_parts(url):
            return
        now = int(time.time())
        if self.items and self.items[0]["url"] == url:
            self.items[0]["t"] = now
        else:
            self.items.insert(0, {"url": url, "title": "", "t": now})
            del self.items[self.LIMIT:]
        self.dirty = True

    def set_title(self, url, title):
        if not title:
            return
        title = str(title)[:4096]
        for h in self.items[:30]:
            if h["url"] == url:
                h["title"] = title
                self.dirty = True
                return

    def clear(self):

        self.items = []
        self.dirty = True
        self.save()

    def forget(self, kind, key, host):

        def gone(h):
            return host_name(h["url"]) == host if kind == "site" else classify(h["url"])[0] == key
        self.items = [h for h in self.items if not gone(h)]
        self.dirty = True
        self.save()

    def save(self):

        save_json(self.path, self.items)
        self.dirty = False


DEFAULTS = {


    "theme": "system", "color_preset": "classic", "colors": {}, "keys": {}, "bookmark_bar": True,


    "tabs": True, "tab_icons": True, "icon_clear_bg": True, "history": True, "addr_suggest": True, "adblock": True, "h264": True,
    "volume": 100,


    "newtab": True, "wallpaper": "", "wall_dim": 30, "wall_blur": 0, "suggest": True, "suggest_n": 8,


    "webdata": False, "webdata_ack": False, "clear_exit": False, "keep_sites": [],


    "secure_dns": True, "dns_provider": "auto", "dns_custom": "", "dns_fallback": False,


    "res_mode": RES_DEFAULT, "monitor": False,
}


class Settings(dict):


    def __init__(self, path):
        super().__init__(DEFAULTS)
        self.path = path
        data = load_json(path, {})
        for k, v in (data.items() if isinstance(data, dict) else []):
            if k in DEFAULTS and type(v) is type(DEFAULTS[k]):
                self[k] = v
        if isinstance(data, dict) and "res_mode" not in data and isinstance(data.get("ram_saver"), bool):
            self["res_mode"] = RES_DEFAULT if data["ram_saver"] else "quality"
        if self["res_mode"] not in RES_MODES:
            self["res_mode"] = RES_DEFAULT
        self["colors"] = clean_colors(self["colors"])
        self["keys"] = clean_keys(self["keys"])
        shared = []
        self["keep_sites"] = clean_sites(self["keep_sites"], shared)
        self.keep_dropped = sorted(set(shared))
        self["volume"] = max(0, min(100, self["volume"]))
        if not re.fullmatch(r"wallpaper\.(jpe?g|png|gif|webp|bmp)", self["wallpaper"]):
            self["wallpaper"] = ""
        self["wall_dim"] = max(0, min(80, self["wall_dim"]))
        self["wall_blur"] = max(0, min(20, self["wall_blur"]))
        if self["suggest_n"] not in SUGGEST_COUNTS:
            self["suggest_n"] = DEFAULTS["suggest_n"]
        if self["theme"] not in ("system", "light", "dark"):
            self["theme"] = "system"
        if self["color_preset"] not in COLOR_PRESETS and self["color_preset"] != "custom":
            self["color_preset"] = "classic"
        self["dns_custom"] = self["dns_custom"].strip()[:200]
        if self["dns_provider"] not in DNS_KEYS or (self["dns_provider"] == "custom" and not parse_doh(self["dns_custom"])):
            self["dns_provider"] = "auto"


        self.webdata_reset = bool(self["webdata"] and not self["webdata_ack"])
        if self.webdata_reset:
            self["webdata"] = False

    def save(self):
        save_json(self.path, dict(self))


# ======================================================================================================================
# 4. THEMES, COLORS, AND SHORTCUTS

# ======================================================================================================================

# --- Colors ---
PALETTE = {
    "light": {"bg": "#FBFBFA", "field": "#F0F0EC", "fg": "#1B1B1A", "muted": "#5C5C57", "hover": "#E4E4DF", "accent": "#C2410C"},
    "dark": {"bg": "#1C1C1A", "field": "#2B2B28", "fg": "#ECECE8", "muted": "#A3A39C", "hover": "#383835", "accent": "#FB923C"},
}


COLOR_PRESETS = {
    "classic": ('Classic', {
        "light": {"bg": "#FBFBFA", "field": "#F0F0EC", "fg": "#1B1B1A", "muted": "#5C5C57", "hover": "#E4E4DF", "accent": "#C2410C"},
        "dark": {"bg": "#1C1C1A", "field": "#2B2B28", "fg": "#ECECE8", "muted": "#A3A39C", "hover": "#383835", "accent": "#FB923C"},
    }),
    "ocean": ('Ocean', {
        "light": {"bg": "#F3F8FC", "field": "#E5F0F8", "fg": "#172B3D", "muted": "#526B80", "hover": "#D4E5F1", "accent": "#087EAF"},
        "dark": {"bg": "#101D2A", "field": "#1B3042", "fg": "#E8F4FC", "muted": "#9AB0C1", "hover": "#294257", "accent": "#42BDE8"},
    }),
    "forest": ('Forest', {
        "light": {"bg": "#F4F7F1", "field": "#E6EFE0", "fg": "#203020", "muted": "#5A6E57", "hover": "#D7E4D1", "accent": "#397A45"},
        "dark": {"bg": "#172219", "field": "#26372A", "fg": "#E8F2E5", "muted": "#A1B79E", "hover": "#354B39", "accent": "#8CCB72"},
    }),
    "lavender": ('Lavender', {
        "light": {"bg": "#F7F5FC", "field": "#ECE8F8", "fg": "#2B2440", "muted": "#716987", "hover": "#E0D9F0", "accent": "#7652C8"},
        "dark": {"bg": "#1D1929", "field": "#2B243B", "fg": "#F1ECFF", "muted": "#B7ACD0", "hover": "#3B3152", "accent": "#B69AFF"},
    }),
    "sunset": ('Sunset', {
        "light": {"bg": "#FFF8F3", "field": "#FBEADD", "fg": "#3D2A24", "muted": "#86675D", "hover": "#F3D8C8", "accent": "#D65A36"},
        "dark": {"bg": "#281B1A", "field": "#3D2925", "fg": "#FFF0E8", "muted": "#C9A89A", "hover": "#553832", "accent": "#FF956B"},
    }),
    "oled": ('OLED Black', {
        "light": {"bg": "#F7FAFC", "field": "#EAF1F6", "fg": "#152536", "muted": "#536779", "hover": "#D9E5ED", "accent": "#087FCA"},
        "dark": {"bg": "#05070B", "field": "#111722", "fg": "#F1F6FC", "muted": "#9EADBE", "hover": "#202B3A", "accent": "#38BDF8"},
    }),
}
COLOR_PRESET_KEYS = tuple(COLOR_PRESETS)
COLOR_PRESET_LABELS = [COLOR_PRESETS[k][0] for k in COLOR_PRESET_KEYS] + ['Custom']


COLORS = (
    ("bg", "Chung", 'Window and toolbar background', None),
    ("fg", "Chung", 'Primary text and icons', None),
    ("muted", "Chung", 'Secondary text and muted icons', None),
    ("field", "Chung", 'Address bar and active tab background', None),
    ("hover", "Chung", 'Subtle highlight background (hover and separators)', None),
    ("accent", "Chung", 'Accent color', None),
    ("title_bg", 'Window title bar', 'Title bar background (close and minimize buttons)', "bg"),
    ("title_fg", 'Window title bar', 'Title bar text', "fg"),
    ("tab_bg", "Thanh tab", 'Tab bar background', "bg"),
    ("tab_on", "Thanh tab", 'Active tab background', "field"),
    ("tab_pair", "Thanh tab", 'Inactive pane tab background in split view', "hover"),
    ("tab_fg", "Thanh tab", 'Active tab text', "fg"),
    ("tab_dim", "Thanh tab", 'Other tab text', "muted"),
    ("tool_fg", 'Toolbar', 'Button icons and bookmark bar text', "fg"),
    ("tool_off", 'Toolbar', 'Disabled button icons', "muted"),
    ("tool_on", 'Toolbar', 'Active button icons (★, split view)', "accent"),
    ("tool_hover", 'Toolbar', 'Button and bookmark hover background', "hover"),
    ("url_bg", 'Address bar', 'Address bar background', "field"),
    ("url_fg", 'Address bar', 'Address bar text', "fg"),
    ("progress", 'Page loading and split view', 'Page loading progress bar', "accent"),
    ("pane_on", 'Page loading and split view', 'Active pane indicator in split view', "muted"),
    ("pane_off", 'Page loading and split view', 'Inactive pane indicator in split view', "hover"),
    ("gap", 'Page loading and split view', 'Split view divider', "bg"),
    ("strip_bg", 'Resource monitor', 'Background', "bg"),
    ("strip_fg", 'Resource monitor', 'Text', "muted"),
    ("strip_line", 'Resource monitor', 'Top border', "hover"),
    ("strip_link", 'Resource monitor', '"Run network speed test" link', "accent"),
    ("page_bg", 'History page', 'Page background', "bg"),
    ("page_fg", 'History page', 'Text', "fg"),
    ("page_field", 'History page', 'Search field', "field"),
    ("page_muted", 'History page', 'Secondary text (date and address)', "muted"),
    ("page_hover", 'History page', 'Row hover background', "hover"),
    ("scroll_track", 'Scrollbar', 'Scrollbar track color', "bg"),
    ("scroll_thumb", 'Scrollbar', 'Scrollbar thumb color', "muted"),
    ("scroll_hover", 'Scrollbar', 'Scrollbar thumb hover color', "accent"),
    ("data_bg", 'Cookies and site data', 'Dialog background', "bg"),
    ("data_card", 'Cookies and site data', 'Table, frame, and input background', "field"),
    ("data_fg", 'Cookies and site data', 'Text', "fg"),
    ("data_muted", 'Cookies and site data', 'Secondary text', "muted"),
    ("data_line", 'Cookies and site data', 'Separators and borders', "hover"),
    ("data_accent", 'Cookies and site data', 'Accent color (primary buttons and selected rows)', "accent"),
)
COLOR_KEYS = frozenset(c[0] for c in COLORS)
HEX = re.compile(r"#?([0-9a-fA-F]{6}|[0-9a-fA-F]{3})")


def parse_hex(text):

    m = HEX.fullmatch(text.strip()) if isinstance(text, str) else None
    if not m:
        return None
    h = m.group(1).upper()
    return "#" + ("".join(ch * 2 for ch in h) if len(h) == 3 else h)


def clean_colors(data):

    out = {"light": {}, "dark": {}}
    for mode, mine in out.items():
        src = data.get(mode) if isinstance(data, dict) else None
        for key, value in (src.items() if isinstance(src, dict) else []):
            hexv = parse_hex(value)
            if key in COLOR_KEYS and hexv:
                mine[key] = hexv
    return out


def color_hexes(dark, custom=None):

    mode = "dark" if dark else "light"
    mine = (custom or {}).get(mode) or {}
    out = {}
    for key, _group, _label, parent in COLORS:
        out[key] = mine.get(key) or (PALETTE[mode][key] if parent is None else out[parent])
    return out


def luminance(h):

    def lin(i):
        c = int(h[i:i + 2], 16) / 255
        return c / 12.92 if c <= 0.03928 else ((c + 0.055) / 1.055) ** 2.4
    return 0.2126 * lin(1) + 0.7152 * lin(3) + 0.0722 * lin(5)


def contrast(a, b):

    hi, lo = sorted((luminance(a), luminance(b)), reverse=True)
    return (hi + 0.05) / (lo + 0.05)


def light_buttons(bg):

    return contrast(bg, "#FFFFFF") >= contrast(bg, "#000000")


READABLE = (
    ("title_fg", "title_bg", 'title bar text'),
    ("fg", "bg", 'primary text'), ("tab_fg", "tab_on", 'active tab text'), ("tab_fg", "tab_pair", 'inactive pane tab text'),
    ("tab_dim", "tab_bg", 'other tab text'), ("tool_fg", "bg", 'button icons and bookmark bar text'),
    ("tool_fg", "tool_hover", 'button icons and bookmark text on hover'), ("tool_off", "bg", 'muted button icons'),
    ("tool_on", "bg", 'active button icons'), ("url_fg", "url_bg", 'address bar text'),
    ("strip_fg", "strip_bg", 'resource monitor text'), ("strip_link", "strip_bg", 'resource monitor link'),
    ("page_fg", "page_bg", 'history page text'), ("page_muted", "page_bg", 'history page secondary text'),
    ("scroll_thumb", "scroll_track", 'scrollbar thumb and track'),
    ("scroll_hover", "scroll_track", 'scrollbar thumb on hover and track'),
    ("data_fg", "data_bg", 'cookie dialog text'), ("data_muted", "data_bg", 'cookie dialog secondary text'),
    ("data_fg", "data_card", 'cookie dialog table and input text'), ("data_muted", "data_card", 'cookie table secondary text'),
)


def hard_to_read(hexes, least=2.5):

    return [name for fg, bg, name in READABLE if contrast(hexes[fg], hexes[bg]) < least]


def palette(dark, custom=None):

    return {k: wx.Colour(v) for k, v in color_hexes(dark, custom).items()}


def hexstr(colour):

    return "#%02X%02X%02X" % (colour.Red(), colour.Green(), colour.Blue())


# --- System theme and Windows title bar ---
def system_dark():

    if sys.platform == "win32":
        try:
            import winreg
            key = r"Software\Microsoft\Windows\CurrentVersion\Themes\Personalize"
            with winreg.OpenKey(winreg.HKEY_CURRENT_USER, key) as k:
                return winreg.QueryValueEx(k, "AppsUseLightTheme")[0] == 0
        except OSError:
            return False
    try:
        return wx.SystemSettings.GetAppearance().IsDark()
    except Exception:
        return False


def redraw_frame(hwnd):

    import ctypes
    from ctypes import wintypes
    user32 = ctypes.WinDLL("user32")
    user32.SetWindowPos.argtypes = [wintypes.HWND, wintypes.HWND, ctypes.c_int, ctypes.c_int, ctypes.c_int,
                                    ctypes.c_int, wintypes.UINT]
    user32.RedrawWindow.argtypes = [wintypes.HWND, ctypes.c_void_p, ctypes.c_void_p, wintypes.UINT]

    user32.SetWindowPos(hwnd, None, 0, 0, 0, 0, 0x0001 | 0x0002 | 0x0004 | 0x0010 | 0x0020)

    user32.RedrawWindow(hwnd, None, None, 0x0001 | 0x0040 | 0x0100 | 0x0400)
    try:
        class WINDOWINFO(ctypes.Structure):
            _fields_ = [("cbSize", wintypes.DWORD), ("rcWindow", wintypes.RECT), ("rcClient", wintypes.RECT),
                        ("dwStyle", wintypes.DWORD), ("dwExStyle", wintypes.DWORD), ("dwWindowStatus", wintypes.DWORD),
                        ("cxWindowBorders", wintypes.UINT), ("cyWindowBorders", wintypes.UINT),
                        ("atomWindowType", wintypes.ATOM), ("wCreatorVersion", wintypes.WORD)]

        user32.GetWindowInfo.argtypes = [wintypes.HWND, ctypes.c_void_p]
        user32.SendMessageW.argtypes = [wintypes.HWND, wintypes.UINT, wintypes.WPARAM, wintypes.LPARAM]
        user32.SendMessageW.restype = ctypes.c_ssize_t
        info = WINDOWINFO()
        info.cbSize = ctypes.sizeof(info)
        if user32.GetWindowInfo(hwnd, ctypes.byref(info)):
            active = int(bool(info.dwWindowStatus & 0x0001))
            for state in (1 - active, active):
                user32.SendMessageW(hwnd, 0x0086, state, 0)  # WM_NCACTIVATE
    except Exception:
        pass


def paint_titlebar(frame, bg, fg, again=True):

    if sys.platform != "win32":
        return
    try:
        import ctypes
        from ctypes import wintypes
        hwnd = frame.GetHandle()
        dwm = ctypes.windll.dwmapi
        dwm.DwmSetWindowAttribute.argtypes = [wintypes.HWND, wintypes.DWORD, ctypes.c_void_p, wintypes.DWORD]
        dwm.DwmSetWindowAttribute.restype = ctypes.c_long

        def put(attr, value):
            v = wintypes.DWORD(value)
            return dwm.DwmSetWindowAttribute(hwnd, attr, ctypes.byref(v), ctypes.sizeof(v))

        def colorref(h):  # '#RRGGBB' -> 0x00BBGGRR
            return int(h[5:7], 16) << 16 | int(h[3:5], 16) << 8 | int(h[1:3], 16)

        white = int(light_buttons(bg))
        if put(20, white) != 0:
            put(19, white)
        put(35, colorref(bg))  # DWMWA_CAPTION_COLOR (Windows 11)
        put(36, colorref(fg))  # DWMWA_TEXT_COLOR (Windows 11)
        if frame.IsShown() and not frame.IsIconized():
            redraw_frame(hwnd)
            if again:
                wx.CallLater(150, paint_titlebar, frame, bg, fg, False)
    except Exception:
        pass


# --- Keyboard shortcuts ---


ACTIONS = (
    ("address", 'Focus address bar', ("Ctrl+L",), False),
    ("back", 'Back', ("Alt+Left", "Ctrl+["), False),
    ("forward", 'Forward', ("Alt+Right", "Ctrl+]"), False),
    ("reload", 'Reload', ("F5", "Ctrl+R"), False),
    ("restart_tab", 'Restart tab (if the page is unresponsive)', ("Ctrl+Shift+F5",), False),
    ("stop", 'Stop loading', ("Esc",), False),
    ("new_tab", 'Open new tab', ("Ctrl+T",), True),
    ("close_tab", 'Close tab', ("Ctrl+W",), True),
    ("next_tab", 'Next tab', ("Ctrl+Tab",), True),
    ("prev_tab", 'Previous tab', ("Ctrl+Shift+Tab",), True),
    ("split", 'Toggle split view', ("Ctrl+\\",), True),
    ("pane", 'Switch between split panes', ("F6",), True),
    ("bookmark", 'Add / edit bookmark for this page', ("Ctrl+D",), False),
    ("bookmarks", 'Show / hide bookmarks bar', ("Ctrl+Shift+B",), False),
    ("history", 'History', ("Ctrl+H",), False),
    ("vol_up", 'Increase browser volume by 10%', ("Ctrl+Shift+Up",), False),
    ("vol_down", 'Decrease browser volume by 10%', ("Ctrl+Shift+Down",), False),
    ("mute", 'Mute / unmute', ("Ctrl+Shift+M",), False),
    ("monitor", 'Show / hide resource monitor', ("Ctrl+Shift+P",), False),
    ("webdata", 'Cookies and site data', ("Ctrl+Shift+Delete",), False),
    ("settings", 'Settings', ("Ctrl+,",), False),
)
LABELS = {a[0]: a[1] for a in ACTIONS}
TAB_ACTIONS = frozenset(a[0] for a in ACTIONS if a[3])
MAX_KEYS = 3
FORCED = frozenset(("new_tab", "close_tab", "next_tab", "prev_tab"))


NATIVE = {"F5": "reload", "Ctrl+R": "reload", "Alt+Left": "back", "Alt+Right": "forward", "Esc": "stop"}

PUNCT = ",.;'[]\\-=/`"
KEY_NAMES = ([chr(c) for c in range(65, 91)] + [str(i) for i in range(10)] + ["F%d" % i for i in range(1, 13)] + list(PUNCT)
             + ["Tab", "Esc", "Enter", "Space", "Left", "Right", "Up", "Down", "Home", "End", "PgUp", "PgDn", "Insert",
                "Delete", "Backspace"])
KEY_LOOKUP = {k.lower(): k for k in KEY_NAMES}
KEY_LOOKUP.update({"escape": "Esc", "return": "Enter", "spacebar": "Space", "arrowleft": "Left", "arrowright": "Right",
                   "arrowup": "Up", "arrowdown": "Down", "pageup": "PgUp", "pagedown": "PgDn", "del": "Delete",
                   "ins": "Insert", "←": "Left", "→": "Right", "↑": "Up", "↓": "Down"})
MOD_LOOKUP = {"ctrl": "Ctrl", "control": "Ctrl", "cmd": "Ctrl", "command": "Ctrl", "alt": "Alt", "option": "Alt",
              "shift": "Shift"}
ARROWS = {"Left": "←", "Right": "→", "Up": "↑", "Down": "↓"}

RESERVED = frozenset(("Alt+F4", "Alt+Tab", "Alt+Esc", "Alt+Space", "Ctrl+Esc", "Ctrl+Alt+Delete",
                      "Ctrl+C", "Ctrl+V", "Ctrl+X", "Ctrl+A", "Ctrl+Z", "Ctrl+Y"))
WX_KEYS = {wx.WXK_LEFT: "Left", wx.WXK_RIGHT: "Right", wx.WXK_UP: "Up", wx.WXK_DOWN: "Down", wx.WXK_TAB: "Tab",
           wx.WXK_ESCAPE: "Esc", wx.WXK_RETURN: "Enter", wx.WXK_NUMPAD_ENTER: "Enter", wx.WXK_SPACE: "Space",
           wx.WXK_HOME: "Home", wx.WXK_END: "End", wx.WXK_PAGEUP: "PgUp", wx.WXK_PAGEDOWN: "PgDn",
           wx.WXK_INSERT: "Insert", wx.WXK_DELETE: "Delete", wx.WXK_BACK: "Backspace"}
WX_KEYS.update({getattr(wx, "WXK_F%d" % i): "F%d" % i for i in range(1, 13)})


def norm_combo(text):

    if not isinstance(text, str):
        return None
    mods, rest = set(), text.strip()
    while "+" in rest:
        head, _, tail = rest.partition("+")
        mod = MOD_LOOKUP.get(head.strip().lower())
        if mod is None or not tail.strip():
            break
        mods.add(mod)
        rest = tail.strip()
    key = KEY_LOOKUP.get(rest.strip().lower())
    if key is None:
        return None
    return "+".join([m for m in ("Ctrl", "Alt", "Shift") if m in mods] + [key])


def combo_error(combo):

    *mods, key = combo.split("+")
    if combo in RESERVED:
        return 'This shortcut is reserved by Windows or used for common actions such as copy, paste, and closing windows.'
    if not ({"Ctrl", "Alt"} & set(mods)) and not re.fullmatch(r"F\d+", key) and combo != "Esc":
        return 'Include Ctrl or Alt, or use an F1–F12 key. Otherwise, the shortcut may interfere with typing.'
    return ""


def combo_from_wx(code, ctrl, shift, alt):

    key = WX_KEYS.get(code)
    if key is None:
        if 97 <= code <= 122:
            code -= 32
        ch = chr(code) if 32 < code < 127 else ""
        key = ch if ch and (ch.isalnum() or ch in PUNCT) else None
    if key is None:
        return None
    return "+".join([m for m, on in (("Ctrl", ctrl), ("Alt", alt), ("Shift", shift)) if on] + [key])


def pretty(combo):

    return "+".join(ARROWS.get(p, p) for p in combo.split("+"))


def key_map(custom):

    out = {}
    for name, _label, _defaults, _tabs in ACTIONS:
        for combo in custom.get(name, ()):
            out.setdefault(combo, name)
    for name, _label, defaults, _tabs in ACTIONS:
        if name not in custom:
            for combo in defaults:
                out.setdefault(combo, name)
    return out


def bindings(custom):

    owner = key_map(custom)
    return {name: [c for c in custom.get(name, defaults) if owner.get(c) == name]
            for name, _label, defaults, _tabs in ACTIONS}


def custom_keys(table):

    return {name: list(table[name]) for name, _label, defaults, _tabs in ACTIONS if list(table[name]) != list(defaults)}


def clean_keys(data):

    out = {}
    for name, _label, defaults, _tabs in ACTIONS:
        raw = data.get(name) if isinstance(data, dict) else None
        if not isinstance(raw, list):
            continue
        combos = []
        for item in raw:
            combo = norm_combo(item)
            if combo and not combo_error(combo) and combo not in combos:
                combos.append(combo)
        combos = combos[:MAX_KEYS]
        if combos != list(defaults):
            out[name] = combos
    return out


def web_keys(keymap):

    return {"keys": sorted(c for c, a in keymap.items() if NATIVE.get(c) != a),
            "force": sorted(c for c, a in keymap.items() if a in FORCED),
            "block": sorted(c for c in NATIVE if c not in keymap and c != "Esc")}


# ======================================================================================================================
# 5. NETWORKING, AD BLOCKING, AND SECURE DNS

# ======================================================================================================================

# --- Ad blocking ---

AD_DOMAINS = frozenset("""
doubleclick.net googlesyndication.com googleadservices.com googletagservices.com 2mdn.net
fundingchoicesmessages.google.com
adnxs.com appnexus.com adsrvr.org amazon-adsystem.com criteo.com criteo.net
taboola.com taboolasyndication.com outbrain.com outbrainimg.com
rubiconproject.com pubmatic.com openx.net casalemedia.com indexww.com bidswitch.net
media.net adform.net advertising.com adtechus.com adsonar.com smartadserver.com serving-sys.com
moatads.com adsafeprotected.com doubleverify.com zedo.com yieldmo.com 33across.com
sharethrough.com teads.tv mgid.com revcontent.com adskeeper.com ads-twitter.com
pulsepoint.com contextweb.com lijit.com sovrn.com triplelift.com 3lift.com gumgum.com
spotxchange.com spotx.tv springserve.com tremorhub.com tremorvideo.com
inmobi.com mopub.com smaato.net ligatus.com plista.com zergnet.com nativo.com content.ad adblade.com
an.facebook.com ads.linkedin.com ads.tiktok.com analytics.tiktok.com ads.pinterest.com
popads.net popcash.net propellerads.com exoclick.com juicyads.com adsterra.com onclickads.net
adcash.com clickadu.com hilltopads.net monetag.com richads.com trafficjunky.net plugrush.com
a-ads.com coinzilla.com
quantserve.com scorecardresearch.com bluekai.com krxd.net demdex.net everesttech.net mathtag.com
rlcdn.com adsymptotic.com tapad.com liadm.com ml314.com
admicro.vn eclick.vn adtima.vn adtimaserver.vn ambientplatform.vn adsplay.net
""".split())


AD_CSS = (
    'ins.adsbygoogle,[id^="google_ads_"],[id^="aswift_"],[id^="div-gpt-ad"],[data-google-query-id],'
    '[data-ad-slot],[data-ad-client],iframe[src*="doubleclick.net"],iframe[src*="googlesyndication.com"],'
    'iframe[src*="admicro"],iframe[src*="eclick.vn"],iframe[src*="adtima"],iframe[src*="adsplay"],'
    '[id^="taboola-"],[class*="taboola"],[id^="outbrain"],.OUTBRAIN,'
    '.advertisement,.ad-banner,.ads-banner,.advert-banner{display:none!important}'
)


YT_AD_CSS = (
    "#masthead-ad,#player-ads,.video-ads,.ytp-ad-overlay-container,.ytp-ad-overlay-slot,.ytp-ad-image-overlay,"
    ".ytp-ad-text-overlay,ytd-ad-slot-renderer,ytd-in-feed-ad-layout-renderer,ytd-display-ad-renderer,"
    "ytd-promoted-sparkles-web-renderer,ytd-promoted-video-renderer,ytd-banner-promo-renderer,"
    "ytd-statement-banner-renderer,ytd-brand-video-singleton-renderer,ytd-brand-video-shelf-renderer,"
    "ytd-companion-slot-renderer,ytd-action-companion-ad-renderer,ytd-player-legacy-desktop-watch-ads-renderer,"
    "ad-slot-renderer,ytm-promoted-sparkles-web-renderer,ytm-companion-ad-renderer{display:none!important}"
    "ytd-rich-item-renderer:has(ytd-ad-slot-renderer){display:none!important}"
)

YT_LITE_CSS = "#cinematics,ytd-cinematics-container-renderer,ytd-video-preview{display:none!important}"


@lru_cache(maxsize=4096)
def blocked(host):

    host = host.lower().rstrip(".")
    if host.startswith("adservice.google."):
        return True
    parts = host.split(".")
    return any(".".join(parts[i:]) in AD_DOMAINS for i in range(len(parts) - 1))


RELAXED_SITES = ("youtube.com", "youtu.be", "youtube-nocookie.com", "spotify.com", "scdn.co", "roblox.com", "rbxcdn.com")


def is_relaxed(host):

    host = host.lower().rstrip(".")
    return any(host == d or host.endswith("." + d) for d in RELAXED_SITES)


# --- Secure DNS and local proxy ---


DNS_PROVIDERS = (
    ("cloudflare", "Cloudflare", 'Fast, privacy-focused, and widely used · 1.1.1.1',
     "cloudflare-dns.com", "/dns-query", ("1.1.1.1", "1.0.0.1", "2606:4700:4700::1111", "2606:4700:4700::1001"), False),
    ("google", "Google Public DNS", 'Reliable and widely available · 8.8.8.8',
     "dns.google", "/dns-query", ("8.8.8.8", "8.8.4.4", "2001:4860:4860::8888", "2001:4860:4860::8844"), False),
    ("quad9", "Quad9", 'Blocks known phishing and malware domains · 9.9.9.9',
     "dns.quad9.net", "/dns-query", ("9.9.9.9", "149.112.112.112", "2620:fe::fe", "2620:fe::9"), True),
    ("cloudflare_security", 'Cloudflare — Malware Blocking', 'Blocks malware and phishing domains · 1.1.1.2',
     "security.cloudflare-dns.com", "/dns-query", ("1.1.1.2", "1.0.0.2", "2606:4700:4700::1112", "2606:4700:4700::1002"), True),
    ("cloudflare_family", 'Cloudflare — Families', 'Blocks malware and adult content · 1.1.1.3',
     "family.cloudflare-dns.com", "/dns-query", ("1.1.1.3", "1.0.0.3", "2606:4700:4700::1113", "2606:4700:4700::1003"), True),
    ("adguard", "AdGuard DNS", 'Blocks ads and trackers at the DNS level · 94.140.14.14',
     "dns.adguard-dns.com", "/dns-query", ("94.140.14.14", "94.140.15.15", "2a10:50c0::ad1:ff", "2a10:50c0::ad2:ff"), True),
    ("opendns", "OpenDNS", 'Cisco service with malicious-site blocking · 208.67.222.222',
     "doh.opendns.com", "/dns-query", ("208.67.222.222", "208.67.220.220"), False),
)
DNS_ORDER = ["auto"] + [p[0] for p in DNS_PROVIDERS] + ["custom"]
DNS_KEYS = frozenset(DNS_ORDER)
DNS_PORT = 443
SINK = "0.0.0.0"
SINKS = frozenset((SINK, "::"))

LOCAL_SUFFIXES = (".local", ".localhost", ".localdomain", ".lan", ".home", ".home.arpa", ".internal", ".intranet", ".corp",
                  ".private", ".test")


def is_local_name(host):

    host = host.lower().rstrip(".")
    return "." not in host or host.endswith(LOCAL_SUFFIXES)


@lru_cache(maxsize=1)
def address_blocks():

    import ipaddress
    deny = ("0.0.0.0/8", "10.0.0.0/8", "100.64.0.0/10", "127.0.0.0/8", "169.254.0.0/16", "172.16.0.0/12", "192.0.0.0/24",
            "192.0.2.0/24", "192.88.99.0/24", "192.168.0.0/16", "198.18.0.0/15", "198.51.100.0/24", "203.0.113.0/24",
            "224.0.0.0/4", "240.0.0.0/4",
            "2001::/23", "2001:db8::/32", "2002::/16", "3fff::/20")
    return tuple(ipaddress.ip_network(n) for n in deny), ipaddress.ip_network("64:ff9b::/96")


def is_public_ip(text):

    import ipaddress
    try:
        ip = ipaddress.ip_address(text)
    except ValueError:
        return False
    deny, nat64 = address_blocks()
    if ip.version == 6:
        inner = ip.ipv4_mapped
        if inner is None and ip in nat64:
            inner = ipaddress.IPv4Address(int(ip) & 0xFFFFFFFF)
        if inner is not None:
            return is_public_ip(str(inner))
        if int(ip) >> 125 != 0b001:
            return False
    if (ip.is_private or ip.is_loopback or ip.is_link_local or ip.is_multicast or ip.is_reserved or ip.is_unspecified
            or getattr(ip, "is_site_local", False)):
        return False
    return not any(ip in net for net in deny)


def public_host(host):

    import ipaddress
    host = (host or "").strip("[]").lower().rstrip(".")
    if not host:
        return False
    try:
        ipaddress.ip_address(host)
    except ValueError:
        pass
    else:
        return is_public_ip(host)
    if re.fullmatch(r"\d+|0x[0-9a-f]*", host.rsplit(".", 1)[-1]):
        return False
    return not is_local_name(host)


def doh_host(host):

    if ":" in host:
        import ipaddress
        try:
            return "" if "%" in host else ipaddress.IPv6Address(host).compressed
        except ValueError:
            return ""
    return host if re.fullmatch(r"[a-z0-9]([a-z0-9.-]{0,251}[a-z0-9])?", host) else ""


def parse_doh(text):

    text = text.strip() if isinstance(text, str) else ""
    if not text:
        return None
    if "://" not in text:
        text = "https://" + text
    try:
        u = urlsplit(text)
        port = u.port
    except ValueError:
        return None
    host, path = doh_host((u.hostname or "").lower()), u.path or "/dns-query"
    if (u.scheme != "https" or port not in (None, 443) or u.username or u.password or u.query or u.fragment
            or not host or not re.fullmatch(r"/[A-Za-z0-9/_.~%-]*", path)):
        return None
    return host, path


def dns_servers(provider="auto", custom=""):

    if provider == "custom":
        got = parse_doh(custom)
        if got:
            return [(got[0], got[1], got[0])]
    by_key = {p[0]: p for p in DNS_PROVIDERS}
    named = provider in by_key
    out = []
    for key in ((provider,) if named else ("cloudflare", "google")):
        _key, _name, _desc, host, path, ips, _strict = by_key[key]
        pick = ips if named else [ips[0]] + [ip for ip in ips if ":" in ip][:1]
        out += [(ip, path, host) for ip in pick]
    return sorted(out, key=lambda s: ":" in s[0])


def dns_strict(provider):

    return any(p[0] == provider and p[6] for p in DNS_PROVIDERS)


def dns_query(name, qtype=1):

    if qtype not in (1, 28):
        raise ValueError('invalid DNS record type')
    try:
        bare = name.rstrip(".")
        labels = bare.encode("idna").lower().split(b".") if bare else []
    except (AttributeError, UnicodeError):
        raise ValueError('invalid domain name') from None
    valid_label = re.compile(rb"[a-z0-9](?:[a-z0-9-]{0,61}[a-z0-9])?\Z")
    if (not labels or any(not 0 < len(x) <= 63 or not valid_label.fullmatch(x) for x in labels)
            or 1 + sum(1 + len(x) for x in labels) > 255):
        raise ValueError('invalid domain name')
    return (struct.pack(">HHHHHH", 0, 0x0100, 1, 0, 0, 0)
            + b"".join(bytes((len(x),)) + x for x in labels) + b"\0" + struct.pack(">HH", qtype, 1))


def parse_dns(data):

    try:
        if not isinstance(data, (bytes, bytearray, memoryview)) or not 12 <= len(data) <= 65536:
            raise ValueError
        data = memoryview(data)
        _id, flags, qd, an, ns, ar = struct.unpack_from(">HHHHHH", data, 0)
        if not (flags & 0x8000) or flags & 0x7800 or flags & 0x0200 or qd != 1:
            raise ValueError
        if an > 4096 or ns > 4096 or ar > 4096:
            raise ValueError

        def skip(pos):

            steps, wire_len = 0, 1
            while True:
                if pos >= len(data):
                    raise ValueError
                n = data[pos]
                if n == 0:
                    return pos + 1
                if n & 0xC0 == 0xC0:
                    if pos + 1 >= len(data):
                        raise ValueError
                    target = ((n & 0x3F) << 8) | data[pos + 1]
                    if target >= pos or target < 12:
                        raise ValueError
                    return pos + 2
                if n & 0xC0 or n > 63 or pos + 1 + n > len(data):
                    raise ValueError
                wire_len += n + 1
                if wire_len > 255:
                    raise ValueError
                pos += n + 1
                steps += 1
                if steps > 127:
                    raise ValueError

        pos = skip(12)
        if pos + 4 > len(data):
            raise ValueError
        qtype, qclass = struct.unpack_from(">HH", data, pos)
        if qtype not in (1, 28) or qclass != 1:
            raise ValueError
        pos += 4
        out = []
        for _ in range(an):
            pos = skip(pos)
            if pos + 10 > len(data):
                raise ValueError
            kind, klass, ttl, size = struct.unpack_from(">HHIH", data, pos)
            pos += 10
            if pos + size > len(data):
                raise ValueError
            rdata = data[pos:pos + size]
            pos += size
            if klass == 1 and kind == 1 and size == 4:
                out.append({"type": 1, "TTL": ttl, "data": ".".join(str(b) for b in rdata)})
            elif klass == 1 and kind == 28 and size == 16:
                import ipaddress
                out.append({"type": 28, "TTL": ttl, "data": str(ipaddress.IPv6Address(bytes(rdata)))})
        return {"Status": flags & 0xF, "Answer": out}
    except (struct.error, IndexError, ValueError, TypeError):
        raise OSError('invalid DNS response') from None


def interleave(ips):

    ips = list(dict.fromkeys(ips))
    six, four = [ip for ip in ips if ":" in ip], [ip for ip in ips if ":" not in ip]
    out = []
    for i in range(max(len(six), len(four))):
        out += six[i:i + 1] + four[i:i + 1]
    return out


class DnsError(OSError):

    fallback = False


class DnsBlocked(DnsError):
    'Raised when the DNS filtering provider blocks a domain. Do not retry with system DNS.'


class DnsNoAddress(DnsError):
    'Raised when DNS reports that a domain does not exist or has no address.'


class DnsUnavailable(DnsError):
    'Raised when no configured DNS-over-HTTPS server can resolve a domain.'


Resolved = namedtuple("Resolved", "ips fallback")
Hit = namedtuple("Hit", "expires ips kind note")


class DnsState:

    __slots__ = ("bad", "cache", "fallback", "inflight", "servers", "strict")

    def __init__(self, servers, strict, fallback):
        self.servers = tuple(tuple(s) for s in servers)
        self.strict = bool(strict)
        self.fallback = bool(fallback)
        self.cache = {}
        self.bad = {}
        self.inflight = {}


class Resolver:


    CACHE_MAX = 2048
    NEGATIVE_TTL = 30
    PARTIAL_TTL = 30
    BUDGET = 10

    def __init__(self, fetch=None, servers=None, strict=False, fallback=False):
        from concurrent.futures import ThreadPoolExecutor
        self.ctx = None
        self.guard = threading.Lock()

        self.executor = ThreadPoolExecutor(max_workers=8, thread_name_prefix="LiteDNS")
        self.connection_local = threading.local()

        self.fetch = fetch or self.https_query
        self.state = DnsState((), False, False)
        self.configure(servers or dns_servers(), strict, fallback)

    def configure(self, servers, strict=False, fallback=False):

        self.state = DnsState(servers, strict, fallback)

    @staticmethod
    def fail(st, kind, note):
        err = kind(note)

        err.fallback = st.fallback and kind is DnsUnavailable
        return err

    def replay(self, st, hit):

        if hit.kind == "ok":
            return Resolved(list(hit.ips), st.fallback)
        raise self.fail(st, {"blocked": DnsBlocked, "none": DnsNoAddress}.get(hit.kind, DnsUnavailable), hit.note)

    def remember(self, st, host, hit):

        with self.guard:
            cache = st.cache
            if len(cache) >= self.CACHE_MAX and host not in cache:
                now = time.time()
                for key in [k for k, v in cache.items() if v.expires <= now]:
                    del cache[key]
                while len(cache) >= self.CACHE_MAX:
                    del cache[next(iter(cache))]
            cache[host] = hit

    def https_query(self, server, name, qtype=1):
        import http.client
        import socket
        import ssl
        with self.guard:
            if self.ctx is None:
                self.ctx = ssl.create_default_context()
            ctx = self.ctx
        addr, path, host = server
        query = base64.urlsafe_b64encode(dns_query(name, qtype)).rstrip(b"=").decode()
        key = (addr, path, host)
        cache = getattr(self.connection_local, "connections", None)
        if cache is None:
            cache = self.connection_local.connections = {}
        now = time.monotonic()
        for old_key, (old_conn, used) in list(cache.items()):
            if now - used > 60:
                old_conn.close()
                del cache[old_key]

        def request_timeout():
            deadline = getattr(self.connection_local, "deadline", None)
            remaining = 4.0 if deadline is None else deadline - time.monotonic()
            if remaining <= 0:
                raise TimeoutError('DNS-over-HTTPS time budget exceeded')
            return min(4.0, remaining)

        def new_connection(timeout):
            conn = http.client.HTTPSConnection(host, DNS_PORT, timeout=timeout, context=ctx)
            if addr != host:
                raw = socket.create_connection((addr, DNS_PORT), timeout=timeout)
                try:
                    conn.sock = ctx.wrap_socket(raw, server_hostname=host)
                except Exception:
                    raw.close()
                    raise
            return conn

        conn = cache.get(key, (None, 0))[0]
        if conn is not None and conn.sock is None:
            conn.close()
            cache.pop(key, None)
            conn = None
        for attempt in range(2):
            try:
                timeout = request_timeout()
                if conn is None:
                    conn = new_connection(timeout)
                else:
                    conn.timeout = timeout
                    conn.sock.settimeout(timeout)
                conn.request("GET", "%s?dns=%s" % (path, query),
                             headers={"accept": "application/dns-message", "user-agent": "Lite", "connection": "keep-alive"})
                response = conn.getresponse()
                status = response.status
                body = response.read(65537)
                response.close()
                if status != 200:
                    raise OSError('DoH server returned HTTP %d' % status)
                if len(body) > 65536:
                    raise OSError('DoH response is too large')
                cache[key] = (conn, time.monotonic())
                return parse_dns(body)
            except (OSError, http.client.HTTPException, ssl.SSLError, TimeoutError):
                if conn is not None:
                    conn.close()
                cache.pop(key, None)
                conn = None
                if attempt:
                    raise

    @staticmethod
    def addresses(data):

        answers = [a for a in (data or {}).get("Answer", []) if a.get("type") in (1, 28) and a.get("data")]
        return [a["data"] for a in answers], min([int(a.get("TTL", 60)) for a in answers] or [60])

    def query_both(self, server, host, budget=None):

        got = {}


        budget = self.BUDGET if budget is None else max(0.0, min(self.BUDGET, float(budget)))
        deadline = time.monotonic() + budget
        has_local = hasattr(self, "connection_local")
        if has_local:
            self.connection_local.deadline = deadline
        try:
            for kind in (1, 28):
                if time.monotonic() >= deadline:
                    got[kind] = TimeoutError('request timed out')
                    continue
                try:
                    reply = self.fetch(server, host, kind)
                    got[kind] = reply if isinstance(reply, dict) else OSError('DoH server did not respond')
                except Exception as err:
                    got[kind] = err
        finally:
            if has_local:
                try:
                    del self.connection_local.deadline
                except AttributeError:
                    pass
        replies = [got.get(1), got.get(28)]
        good = [r for r in replies if isinstance(r, dict)]
        if not good or (len(good) < 2 and not self.addresses(good[0])[0] and good[0].get("Status", 0) != 3):
            raise next((r for r in replies if isinstance(r, BaseException)), OSError('request timed out'))
        ips, ttls, codes = [], [], []
        for r in good:
            found, ttl = self.addresses(r)
            ips += found
            ttls.append(ttl)
            codes.append(r.get("Status", 0))
        return ips, min(ttls), (3 if 3 in codes else max(codes)), len(good) < 2

    def penalize(self, st, addr):

        with self.guard:
            fails = st.bad.get(addr, (0, 0))[1] + 1
            st.bad[addr] = (time.time() + min(120, 5 * 2 ** min(10, fails - 1)), fails)

    def close(self):
        try:
            self.executor.shutdown(wait=False, cancel_futures=True)
        except Exception:
            pass

    def lookup(self, host):

        st = self.state
        host = host.lower().rstrip(".")
        try:
            dns_query(host)
        except ValueError:
            raise self.fail(st, DnsNoAddress, 'invalid domain name') from None
        hit = st.cache.get(host)
        if hit and hit.expires > time.time():
            return self.replay(st, hit)
        with self.guard:
            hit = st.cache.get(host)
            if hit and hit.expires > time.time():
                return self.replay(st, hit)
            slot = st.inflight.get(host)
            owner = slot is None
            if owner:
                slot = st.inflight[host] = {"done": threading.Event(), "hit": None}
        if not owner:
            slot["done"].wait(self.BUDGET + 5)
            return self.replay(st, slot["hit"] or Hit(0, (), "down", 'Secure DNS request timed out'))
        try:
            hit = slot["hit"] = self.ask(st, host)
            if hit.kind != "down":
                self.remember(st, host, hit)
            return self.replay(st, hit)
        finally:
            with self.guard:
                if st.inflight.get(host) is slot:
                    del st.inflight[host]
            slot["done"].set()

    def ask(self, st, host):

        notes = []
        started = time.monotonic()
        for server in st.servers:
            now = time.time()
            remaining = self.BUDGET - (time.monotonic() - started)
            if remaining <= 0:
                notes.append('over %d seconds' % self.BUDGET)
                break
            until = st.bad.get(server[0], (0, 0))[0]
            if until > now:
                notes.append('%s is backing off for another %d seconds after a previous failure' % (server[2], int(until - now) + 1))
                continue
            try:
                ips, ttl, rcode, partial = self.query_both(server, host, remaining)
            except Exception as err:
                self.penalize(st, server[0])
                notes.append("%s: %s" % (server[2], str(err) or type(err).__name__))
                continue
            with self.guard:
                st.bad.pop(server[0], None)
            real = [ip for ip in ips if ip not in SINKS]
            if real:
                ttl = self.PARTIAL_TTL if partial else max(0, min(ttl, 3600))
                return Hit(time.time() + ttl, tuple(interleave(real)), "ok", "")
            if ips or (st.strict and rcode == 3):
                return Hit(time.time() + 60, (), "blocked", 'blocked by Secure DNS (or the domain does not exist)')
            if rcode in (0, 3):
                return Hit(time.time() + self.NEGATIVE_TTL, (), "none",
                           'Secure DNS reports that the domain does not exist or has no IP address (%s)' % server[2])
            notes.append('%s returned error code %d' % (server[2], rcode))
        return Hit(0, (), "down", 'all DoH servers failed: %s' % ("; ".join(notes) or 'no servers available'))

    def check(self, host="example.com"):

        last = 'no servers available'
        for server in self.state.servers:
            start = time.time()
            try:
                ips, _ttl, _rcode, _partial = self.query_both(server, host)
            except Exception as err:
                last = "%s: %s" % (server[2], str(err) or type(err).__name__)
                continue
            ips = [ip for ip in ips if ip not in SINKS]
            if ips:
                return int((time.time() - start) * 1000), interleave(ips), ""
            last = '%s responded but returned no address' % server[2]
        return 0, [], last


PUBLIC_ONLY_AUTH = "Basic " + base64.b64encode(b"lite:public-only").decode("ascii")


class PublicOnly(OSError):
    'Raised when a network request targets a non-public IP address.'


class Fresh:


    def __init__(self, read):
        self.read = read
        self.cond = threading.Condition()
        self.running = False
        self.done = 0
        self.value = self.error = None

    def get(self):
        with self.cond:
            need = self.done + (2 if self.running else 1)
            while self.done < need:
                if not self.running:
                    self.running = True
                    break
                self.cond.wait()
            else:
                return self.result()
        try:
            value, error = self.read(), None
        except Exception as err:
            value, error = None, err
        with self.cond:
            self.value, self.error = value, error
            self.done += 1
            self.running = False
            self.cond.notify_all()
            return self.result()

    def result(self):
        if self.error is not None:
            raise self.error
        return self.value


class AdProxy:


    MAX_CONNECTIONS = 128
    IDLE_TIMEOUT = 300.0
    PIPE_GRACE = 2.0

    def __init__(self):
        self.enabled = True
        self.secure = True
        self.port = 0
        self.resolver = Resolver()
        self.errors = deque(maxlen=100)
        self.fell = {}
        self.server = self.loop = self.slots = None
        self.start_error = ""


        self.owners, self.procs = Fresh(lambda: tcp_connection_owners()), Fresh(self.process_view)
        self.auth_pool = None

    def configure(self, cfg):

        self.resolver.configure(dns_servers(cfg["dns_provider"], cfg["dns_custom"]), dns_strict(cfg["dns_provider"]),
                                cfg["dns_fallback"])
        self.enabled, self.secure = cfg["adblock"], cfg["secure_dns"]

    def close(self):
        if self.resolver:
            self.resolver.close()
        if self.auth_pool:
            self.auth_pool.shutdown(wait=False, cancel_futures=True)
        if self.server:
            try:
                self.server.close()
            except Exception:
                pass

    def report(self, host, port, text):

        self.errors.append("%s  %s:%s  %s" % (time.strftime("%H:%M:%S"), host, port, text))

    def process_view(self):

        rows = proc_snapshot()
        if not rows:
            return frozenset(), {}
        return descendants(rows, os.getpid()), {process_id: str(exe).lower() for process_id, _ppid, exe in rows}

    def _allowed_pid(self, pid):
        if pid == os.getpid():
            return True
        mine, names = self.procs.get()
        return pid in mine and names.get(pid) == WEBVIEW_EXE

    def verify_peer(self, row_key):

        pid = None
        for _attempt in range(3):
            pid = self.owners.get().get(row_key)
            if pid is not None:
                break
            time.sleep(0.02)
        return pid is not None and self._allowed_pid(pid)

    async def client_allowed(self, writer):

        if sys.platform != "win32":
            return False
        peer = writer.get_extra_info("peername")
        local = writer.get_extra_info("sockname")
        if not peer or not local or peer[0] not in ("127.0.0.1", "::1"):
            return False

        row_key = (str(peer[0]), int(peer[1]), str(local[0]), int(local[1]))
        try:
            return bool(await self.loop.run_in_executor(self.auth_pool, self.verify_peer, row_key))
        except Exception:
            return False

    def start(self):

        global asyncio
        import asyncio
        from concurrent.futures import ThreadPoolExecutor
        self.auth_pool = ThreadPoolExecutor(max_workers=6, thread_name_prefix="Lite-auth")
        ready = threading.Event()

        def run():
            loop = asyncio.new_event_loop()
            self.loop = loop
            asyncio.set_event_loop(loop)
            try:
                self.slots = asyncio.Semaphore(self.MAX_CONNECTIONS)
                self.server = loop.run_until_complete(
                    asyncio.start_server(self.handle, "127.0.0.1", 0, backlog=128, limit=65536))
                self.port = self.server.sockets[0].getsockname()[1]
            except Exception as err:
                self.start_error = str(err)[:500]
                log_error('Could not start proxy: %s' % self.start_error)
                return
            finally:
                ready.set()
            loop.run_forever()

        threading.Thread(target=run, daemon=True).start()
        ready.wait(5)
        return self.port

    async def handle(self, r, w):
        uw = None
        tasks = []
        acquired = False
        host, port = "?", 0
        try:

            if self.slots.locked():
                w.write(b"HTTP/1.1 503 Service Unavailable\r\nContent-Length: 0\r\nConnection: close\r\n\r\n")
                await w.drain()
                return
            await self.slots.acquire()
            acquired = True
            if not await self.client_allowed(w):
                w.write(b"HTTP/1.1 403 Forbidden\r\nContent-Length: 0\r\nConnection: close\r\n\r\n")
                await w.drain()
                return
            head = await asyncio.wait_for(r.readuntil(b"\r\n\r\n"), 15)
            first, _, rest = head.partition(b"\r\n")
            method, target, version = first.decode("latin-1").split(" ", 2)
            if method == "CONNECT":
                host, _, raw_port = target.rpartition(":")
                host, port = host.strip("[]"), int(raw_port or 443)
            else:
                u = urlsplit(target)
                if u.scheme.lower() not in ("http", "https"):
                    raise ValueError('The proxy only accepts HTTP(S) URLs')
                host, port = u.hostname or "", u.port or (443 if u.scheme.lower() == "https" else 80)
            if not host or not 0 < port < 65536:
                w.write(b"HTTP/1.1 400 Bad Request\r\nContent-Length: 0\r\nConnection: close\r\n\r\n")
                await w.drain()
                return
            if self.enabled and not is_relaxed(host) and blocked(host):
                w.write(b"HTTP/1.1 403 Forbidden\r\nContent-Length: 0\r\nConnection: close\r\n\r\n")
                await w.drain()
                return
            auth = PUBLIC_ONLY_AUTH.encode("ascii")
            public = any(
                p[0].strip().lower() == b"proxy-authorization" and p[2].strip() == auth
                for p in (x.partition(b":") for x in rest.split(b"\r\n"))
                if p[1]
            )
            try:
                ur, uw = await self.connect(host, port, public)
            except (OSError, asyncio.TimeoutError) as err:
                refused = isinstance(err, PublicOnly)
                self.report(host, port, ('blocked because the destination is not a public address: ' if refused else "")
                            + (str(err) or type(err).__name__))
                w.write(b"HTTP/1.1 " + (b"403 Forbidden" if refused else b"502 Bad Gateway")
                        + b"\r\nContent-Length: 0\r\nConnection: close\r\n\r\n")
                await w.drain()
                return


            sock = uw.get_extra_info("socket")
            if sock is not None:
                import socket
                try:
                    sock.setsockopt(socket.SOL_SOCKET, socket.SO_KEEPALIVE, 1)
                    for opt, value in (("TCP_KEEPIDLE", 60), ("TCP_KEEPINTVL", 15), ("TCP_KEEPCNT", 4)):
                        if hasattr(socket, opt):
                            sock.setsockopt(socket.IPPROTO_TCP, getattr(socket, opt), value)
                except OSError:
                    pass

            if method == "CONNECT":
                w.write(b"HTTP/1.1 200 Connection Established\r\n\r\n")
                await w.drain()
            else:
                path = (u.path or "/") + ("?" + u.query if u.query else "")
                keep = [x for x in rest.split(b"\r\n")
                        if x and not x.lower().startswith((b"proxy-connection:", b"proxy-authorization:",
                                                           b"connection:", b"keep-alive:"))]
                uw.write(("%s %s %s\r\n" % (method, path, version)).encode("latin-1")
                         + b"\r\n".join(keep) + b"\r\nConnection: close\r\n\r\n")
                await uw.drain()

            tasks = [asyncio.create_task(self.pipe(r, uw)), asyncio.create_task(self.pipe(ur, w))]

            _done, pending = await asyncio.wait(tasks, return_when=asyncio.FIRST_COMPLETED)
            if pending:
                await asyncio.wait(pending, timeout=self.PIPE_GRACE)
        except (OSError, asyncio.TimeoutError, asyncio.IncompleteReadError, asyncio.LimitOverrunError, ValueError):
            pass
        finally:
            for task in tasks:
                if not task.done():
                    task.cancel()
            if tasks:
                await asyncio.gather(*tasks, return_exceptions=True)
            w.close()
            if uw is not None:
                uw.close()
            if acquired:
                self.slots.release()

    async def connect(self, host, port, public_only=False):

        import ipaddress
        if public_only and not public_host(host):
            raise PublicOnly('%s: localhost, an internal hostname, or a non-public IP address' % host)
        ips, fallback, why = [], False, ""
        if self.secure:
            try:
                ipaddress.ip_address(host)
            except ValueError:
                if not is_local_name(host):
                    try:
                        ips, fallback = await asyncio.get_running_loop().run_in_executor(
                            self.resolver.executor, self.resolver.lookup, host)
                    except DnsBlocked:
                        raise
                    except DnsError as err:
                        if not err.fallback:
                            raise type(err)("%s. %s" % (err, self.HINT)) from None
                        why = str(err)
        if public_only and ips:
            safe = [ip for ip in ips if is_public_ip(ip)]
            if not safe:
                raise PublicOnly('%s resolves to a non-public address (%s)' % (host, ips[0]))
            ips = safe
        if ips:
            try:
                return await self.race(ips[:6], port)
            except (OSError, asyncio.TimeoutError) as err:
                if not fallback:
                    raise
                why = 'Could not connect to the address returned by Secure DNS: %s' % (str(err) or type(err).__name__)
        if why:
            self.fell_back(host, port, why)
        if public_only:
            return await self.race(await self.public_ips(host, port), port)
        return await asyncio.wait_for(asyncio.open_connection(host, port, happy_eyeballs_delay=0.25), 12)

    @staticmethod
    async def public_ips(host, port):

        import socket
        infos = await asyncio.wait_for(asyncio.get_running_loop().getaddrinfo(host, port, type=socket.SOCK_STREAM), 12)
        found = interleave([info[4][0] for info in infos])
        ips = [ip for ip in found if is_public_ip(ip)]
        if not ips:
            raise PublicOnly('%s resolves to a non-public address (%s)' % (host, found[0] if found else 'no address available'))
        return ips[:6]

    HINT = ('To keep browsing when Secure DNS is blocked by a network, or when using internal domains or a VPN, enable “Use system DNS if Secure DNS fails” in Settings > Secure DNS.')

    def fell_back(self, host, port, why):

        now = time.time()
        if now - self.fell.get(host, 0) < 60:
            return
        if len(self.fell) > 500:
            self.fell.clear()
        self.fell[host] = now
        self.report(host, port, 'used system DNS instead of Secure DNS (%s)' % why)

    async def race(self, ips, port, stagger=0.25, limit=10):

        loop = asyncio.get_running_loop()
        end = loop.time() + limit
        todo, running, last = list(ips), set(), OSError('connection failed')
        order = {}
        try:
            while todo or running:
                if todo:
                    task = asyncio.ensure_future(asyncio.open_connection(todo.pop(0), port))
                    order[task] = len(order)
                    running.add(task)
                left = end - loop.time()
                if left <= 0:
                    last = OSError('connection timed out')
                    break
                wait = min(stagger, left) if todo else left
                done, running = await asyncio.wait(running, timeout=wait, return_when=asyncio.FIRST_COMPLETED)
                won = []
                for task in sorted(done, key=order.get):
                    try:
                        won.append(task.result())
                    except Exception as err:
                        last = err if isinstance(err, OSError) else OSError(str(err) or type(err).__name__)
                if won:
                    for _r, extra in won[1:]:
                        extra.close()
                    return won[0]
            raise last
        finally:
            await self.drop(running)

    @staticmethod
    async def drop(tasks):

        for task in tasks:
            task.cancel()
        for res in await asyncio.gather(*tasks, return_exceptions=True):
            if isinstance(res, tuple):
                res[1].close()

    @classmethod
    async def pipe(cls, r, w):
        try:
            while True:
                try:
                    data = await asyncio.wait_for(r.read(65536), cls.IDLE_TIMEOUT)
                except asyncio.TimeoutError:
                    break
                if not data:
                    break
                w.write(data)
                await asyncio.wait_for(w.drain(), cls.IDLE_TIMEOUT)
        except OSError:
            pass
        finally:
            try:
                w.write_eof() if w.can_write_eof() else w.close()
            except OSError:
                pass


# ======================================================================================================================
# 6. INJECTED PAGE SCRIPTS (JAVASCRIPT)

# ======================================================================================================================


PROBE_JS = r"""(() => {
  const v = document.querySelector("video");
  const q = v && v.getVideoPlaybackQuality ? v.getVideoPlaybackQuality() : {};
  let vp9 = null;
  try { vp9 = MediaSource.isTypeSupported('video/webm; codecs="vp09.00.40.08"'); } catch (_) {}
  return JSON.stringify({ host: location.hostname, lite: !!window.__lite, vp9: vp9,
    res: v ? v.videoWidth + "x" + v.videoHeight : "", rate: v ? v.playbackRate : 0,
    dropped: q.droppedVideoFrames, total: q.totalVideoFrames });
})()"""


PAGE_STORE_JS = r"""(() => {
  const R = __REQ__;
  const post = m => {
    try {
      if (window.lite && window.lite.postMessage) window.lite.postMessage(m);
      else if (window.chrome && chrome.webview) chrome.webview.postMessage(m);
    } catch (_) {}
  };
  (async () => {
    const out = { rid: R.rid, origin: location.origin, local: null, session: null, idb: null, caches: null,
                  workers: null, error: "", note: "" };
    const store = n => (n === "session" ? window.sessionStorage : window.localStorage);
    const want = k => R.what === "all" || R.what === k;
    try {
      if (R.expect && R.expect !== location.origin) throw new Error("The page has navigated to a different URL. Reload the list.");
      if (R.op === "set") {
        const s = store(R.area);
        s.setItem(R.key, R.value);
        if (typeof R.old === "string" && R.old !== R.key) s.removeItem(R.old);
      } else if (R.op === "del") {
        for (const k of R.keys) store(R.area).removeItem(k);
      } else if (R.op === "clear") {
        if (want("local")) localStorage.clear();
        if (want("session")) sessionStorage.clear();
        if (want("idb")) {
          let held = 0;
          for (const d of await indexedDB.databases()) {
            if (!d.name) continue;
            await new Promise(done => {
              const q = indexedDB.deleteDatabase(d.name);
              q.onsuccess = q.onerror = done;
              q.onblocked = () => { held++; done(); };
              setTimeout(done, 1500);
            });
          }
          if (held) out.note = "Some IndexedDB databases are in use and will be fully removed after the page reloads.";
        }
        if (want("cache")) for (const k of await caches.keys()) await caches.delete(k);
        if (want("worker")) for (const w of await navigator.serviceWorker.getRegistrations()) await w.unregister();
      }
    } catch (e) { out.error = String((e && e.message) || e); }
    let budget = 3000000;  // Maximum number of characters sent back. Truncated values are marked read-only in Lite.
    const dump = pick => {
      try {
        const s = pick(), rows = [];
        for (let i = 0; i < s.length && i < 3000; i++) {
          const k = s.key(i);
          let v = s.getItem(k) || "", cut = 0;
          if (v.length > budget) { v = v.slice(0, Math.max(0, budget)); cut = 1; }
          budget -= v.length;
          rows.push([k, v, cut]);
        }
        return rows;
      } catch (_) { return null; }
    };
    out.local = dump(() => window.localStorage);
    out.session = dump(() => window.sessionStorage);
    try { out.idb = (await indexedDB.databases()).map(d => [d.name || "", d.version || 0]); } catch (_) {}
    try {
      out.caches = [];
      for (const k of await caches.keys()) out.caches.push([k, (await (await caches.open(k)).keys()).length]);
    } catch (_) { out.caches = null; }
    try {
      out.workers = (await navigator.serviceWorker.getRegistrations()).map(
        w => [w.scope, (w.active || w.waiting || w.installing || {}).state || ""]);
    } catch (_) {}
    post("lite-store:" + JSON.stringify(out));
  })();
  return 0;
})()"""


FAVICON_JS = r"""(() => {
  try { if (window.top !== window) return 0; } catch (_) { return 0; }
  if (window.__liteIcon) { window.__liteIcon(true); return 0; }
  const post = m => {
    try {
      if (window.lite && window.lite.postMessage) window.lite.postMessage(m);
      else if (window.chrome && window.chrome.webview) window.chrome.webview.postMessage(m);
    } catch (_) {}
  };
  const collect = () => {
    const out = [];
    for (const l of document.querySelectorAll("link[rel][href]")) {
      const rel = (l.getAttribute("rel") || "").toLowerCase().split(/\s+/);
      const apple = rel.includes("apple-touch-icon") || rel.includes("apple-touch-icon-precomposed");
      const raw = (l.getAttribute("href") || "").trim();
      if ((!apple && !rel.includes("icon")) || !raw || l.href.length > 100000) continue;
      try { if (l.media && !matchMedia(l.media).matches) continue; } catch (_) {}
      out.push([l.href, l.getAttribute("sizes") || "", l.getAttribute("type") || "", apple ? 1 : 0]);
      if (out.length >= 16) break;
    }
    return out;
  };
  let last = null, timer = 0;
  const send = force => {
    const icons = collect(), key = JSON.stringify(icons);
    if (!force && key === last) return;
    last = key;
    post("lite-icon:" + JSON.stringify({ page: location.href, icons: icons }));
  };
  window.__liteIcon = send;
  const start = () => {
    send(false);
    try {
      new MutationObserver(() => { clearTimeout(timer); timer = setTimeout(() => send(false), 300); })
        .observe(document.head || document.documentElement,
                 { subtree: true, childList: true, attributes: true, attributeFilter: ["href", "rel", "media"] });
    } catch (_) {}
  };
  if (document.readyState === "loading") addEventListener("DOMContentLoaded", start, { once: true });
  else start();
  return 0;
})()"""


USER_JS = r"""
(() => {
  const AD = __AD__, YT_ADS = __YTADS__, YT_LITE = __YTLITE__;
  const PAGE_KEYS = __PAGE_KEYS__, KEY_TOKEN = __KEY_TOKEN__;
  // Create a bridge alias at document start so asynchronous registration order cannot expose the bridge.
  try {
    const bridge = (window.chrome && window.chrome.webview) ||
      (window.webkit && window.webkit.messageHandlers && window.webkit.messageHandlers.lite);
    if (bridge) window.lite = bridge;
  } catch (_) {}
  const ADS = new Set(__DOMAINS__);
  const adHost = h => {
    const p = String(h).toLowerCase().split(".");
    for (let i = 0; i < p.length - 1; i++) if (ADS.has(p.slice(i).join("."))) return true;
    return false;
  };
  const host = location.hostname;
  if (/(^|\.)(challenges\.cloudflare\.com|arkoselabs\.com|funcaptcha\.com|hcaptcha\.com|recaptcha\.net|captcha-delivery\.com|px-cdn\.net|perimeterx\.net)$/.test(host)
      || (host === "www.google.com" && location.pathname.startsWith("/recaptcha"))) return;  // CAPTCHA or "not a robot" verification frame: do not interfere.
  const trusted = /(^|\.)(spotify\.com|scdn\.co|roblox\.com|rbxcdn\.com)$/.test(host);  // Complex web applications: do not modify ad content.
  const yt = /(^|\.)(youtube\.com|youtube-nocookie\.com|youtu\.be)$/.test(host);
  const build = c => (c.ads && !trusted ? AD + (yt ? YT_ADS : "") : "") + (yt && c.h264 ? YT_LITE : "");
  if (window.__lite) { window.__lite(__CFG__); return; }
  let k = 1, cur = null, sheet = null, plain = null, h264 = false, adsOn = false, vol = null, want = null;
  let hot = new Set(), forced = new Set(), blocked = new Set();  // shortcuts routed to Lite / shortcuts reserved by Lite / browser shortcuts explicitly removed
  const patchVolume = () => {  // Modify media elements only when Lite volume is not 100%.
    if (vol) return;
    vol = Object.getOwnPropertyDescriptor(HTMLMediaElement.prototype, "volume");
    want = new WeakMap();
    Object.defineProperty(HTMLMediaElement.prototype, "volume", {
      configurable: true, enumerable: true,
      get() { return want.has(this) ? want.get(this) : vol.get.call(this); },
      set(v) { want.set(this, v); vol.set.call(this, Math.max(0, Math.min(1, v * k))); }
    });
    const play = HTMLMediaElement.prototype.play;
    HTMLMediaElement.prototype.play = function (...a) {
      if (!want.has(this)) this.volume = vol.get.call(this);
      return play.apply(this, a);
    };
    addEventListener("play", e => {
      const t = e.target;
      if (t instanceof HTMLMediaElement && !want.has(t)) t.volume = vol.get.call(t);
    }, true);
  };
  if (yt) {  // Similar to h264ify: report VP8/VP9/AV1 as unsupported so YouTube selects H.264, which can use hardware decoding and reduce CPU load.
    const no = t => h264 && /vp0?[89]|av01/i.test(String(t));
    if (window.MediaSource && MediaSource.isTypeSupported) {
      const ts = MediaSource.isTypeSupported.bind(MediaSource);
      MediaSource.isTypeSupported = t => !no(t) && ts(t);
    }
    const can = HTMLMediaElement.prototype.canPlayType;
    HTMLMediaElement.prototype.canPlayType = function (t) { return no(t) ? "" : can.call(this, t); };
    const mc = navigator.mediaCapabilities;
    if (mc && mc.decodingInfo) {
      const info = mc.decodingInfo.bind(mc);
      mc.decodingInfo = c => c && c.video && no(c.video.contentType)
        ? Promise.resolve({ supported: false, smooth: false, powerEfficient: false })
        : info(c);
    }
  }
  if (yt) {  // YouTube ads: remove ad metadata from player responses and skip the remaining ad segments.
    const KEYS = ["adPlacements", "playerAds", "adSlots", "adBreakHeartbeatParams"];
    const strip = o => {
      if (adsOn && o && typeof o === "object") {
        for (const key of KEYS) {
          delete o[key];
          if (o.playerResponse && typeof o.playerResponse === "object") delete o.playerResponse[key];
        }
      }
      return o;
    };
    const parse = JSON.parse;
    JSON.parse = function (...a) { return strip(parse.apply(this, a)); };
    const rj = Response.prototype.json;
    Response.prototype.json = function () { return rj.call(this).then(strip); };
    let first;
    Object.defineProperty(window, "ytInitialPlayerResponse", {
      configurable: true, enumerable: true, get() { return first; }, set(v) { first = strip(v); }
    });
    let saved = null;
    setInterval(() => {
      if (!adsOn) return;
      const p = document.getElementById("movie_player");
      const v = p && p.querySelector("video");
      if (p && v && (p.classList.contains("ad-showing") || p.classList.contains("ad-interrupting"))) {
        if (!saved) saved = { muted: v.muted, rate: v.playbackRate };
        v.muted = true;
        const skip = p.querySelector(".ytp-skip-ad-button,.ytp-ad-skip-button,.ytp-ad-skip-button-modern");
        if (skip) skip.click(); else v.playbackRate = 16;
      } else if (saved && v) {
        v.muted = saved.muted; v.playbackRate = saved.rate; saved = null;
      }
      const close = document.querySelector(".ytp-ad-overlay-close-button");
      if (close) close.click();
      const wall = document.querySelector("ytd-enforcement-message-view-model");
      if (wall) {  // Remove the "ad blocker violates terms" dialog and allow playback to continue.
        (wall.closest("tp-yt-paper-dialog") || wall).remove();
        document.querySelectorAll("tp-yt-iron-overlay-backdrop").forEach(b => b.remove());
        if (document.body) document.body.style.removeProperty("overflow");
        if (v && v.paused) v.play();
      }
      if (h264) { const c = document.getElementById("cinematics"); if (c) c.remove(); }
    }, 400);
  }
  if (!trusted) {  // Block pop-up ad windows without a user gesture or when the destination is an ad domain.
    const open = window.open;
    window.open = function (u, ...r) {
      if (adsOn) {
        let bad = false;
        try { bad = adHost(new URL(u, location.href).hostname); } catch (_) {}
        const act = navigator.userActivation;
        if (bad || (act && !act.isActive)) return null;
      }
      return open.call(this, u, ...r);
    };
  }
  const style = css => {
    try {
      if (!sheet) { sheet = new CSSStyleSheet(); document.adoptedStyleSheets = [...document.adoptedStyleSheets, sheet]; }
      sheet.replaceSync(css);
    } catch (_) {
      if (!plain) { plain = document.createElement("style"); (document.head || document.documentElement).appendChild(plain); }
      plain.textContent = css;
    }
  };
  const paint = () => { if (cur) style(document.querySelector("meta[name=lite-page]") ? "" : build(cur)); };
  const list = v => (Array.isArray(v) ? v.filter(x => typeof x === "string").slice(0, 64) : []);
  const set = c => {
    if (!c || typeof c !== "object") return;
    k = Number.isFinite(c.vol) ? Math.max(0, Math.min(1, c.vol)) : 1; h264 = !!c.h264; adsOn = !!c.ads; cur = c;
    hot = new Set(list(c.keys)); forced = new Set(list(c.force)); blocked = new Set(list(c.block));
    if (k < 1) patchVolume();
    if (vol) document.querySelectorAll("video,audio").forEach(e => {
      if (!want.has(e)) want.set(e, vol.get.call(e));
      e.volume = want.get(e);
    });
    paint();
  };
  const forward = c => {
    for (let i = 0; i < frames.length; i++) { try { frames[i].postMessage({ __lite: c }, "*"); } catch (_) {} }
  };
  addEventListener("message", e => {  // Accept configuration only from the parent frame; ignore messages from child frames and other pages.
    const m = e.data;
    if (m && m.__lite && window.parent !== window && e.source === window.parent) { set(m.__lite); forward(m.__lite); }
  });
  addEventListener("DOMContentLoaded", paint);
  window.__lite = c => { set(c); forward(c); };
  // Keep a reference to the bridge at document start, before page scripts can replace it.
  // Python rejects unsolicited bridge calls from page scripts because they do not have a capability token.
  const keyPost = PAGE_KEYS ? (() => {
    try {
      const bridge = window.lite || (window.chrome && window.chrome.webview) ||
        (window.webkit && window.webkit.messageHandlers && window.webkit.messageHandlers.lite);
      const send = bridge && bridge.postMessage;
      return typeof send === "function" ? send.bind(bridge) : null;
    } catch (_) { return null; }
  })() : null;
  const NAMES = {Comma: ",", Period: ".", Slash: "/", Semicolon: ";", Quote: "'", BracketLeft: "[", BracketRight: "]",
    Backslash: "\\", Minus: "-", Equal: "=", Backquote: "`", Tab: "Tab", Escape: "Esc", Enter: "Enter", NumpadEnter: "Enter",
    Space: "Space", ArrowLeft: "Left", ArrowRight: "Right", ArrowUp: "Up", ArrowDown: "Down", Home: "Home", End: "End",
    PageUp: "PgUp", PageDown: "PgDn", Insert: "Insert", Delete: "Delete", Backspace: "Backspace"};
  const combo = e => {  // Format shortcut names the same way as Lite (for example, "Ctrl+Shift+Tab"); return an empty string for unsupported keys.
    const c = e.code || "";
    const key = /^[a-z0-9]$/i.test(e.key) ? e.key.toUpperCase()
      : /^Key[A-Z]$/.test(c) ? c[3] : /^Digit\d$/.test(c) ? c[5] : /^F\d\d?$/.test(c) ? c : NAMES[c];
    return key ? (e.ctrlKey || e.metaKey ? "Ctrl+" : "") + (e.altKey ? "Alt+" : "") + (e.shiftKey ? "Shift+" : "") + key : "";
  };
  if (PAGE_KEYS && keyPost) addEventListener("keydown", e => {  // Only the listener installed at document start may send commands.
    if (!e.isTrusted) return;  // Ignore synthetic key events generated by page scripts.
    const c = combo(e);
    if (!c) return;
    if (blocked.has(c)) { e.preventDefault(); return; }  // A browser shortcut that the user explicitly removed from Lite.
    if (!hot.has(c) || (!forced.has(c) && e.defaultPrevented)) return;  // forced: shortcuts that the page cannot intercept
    e.preventDefault();
    e.stopPropagation();
    keyPost("lite-key:" + JSON.stringify({ c: c, t: KEY_TOKEN }));
  });
  // Report media playback to Lite. Lite’s probe sees only the main frame, while embedded media in iframes (YouTube, SoundCloud, etc.)
  // is visible only to this script, which runs in every frame. This prevents tabs playing embedded audio from being suspended. A listener captures the "playing" event
  // during capture because media events do not bubble, then reports playback every 20 seconds until it stops.
  const mediaPost = (() => {
    try {
      const bridge = window.lite || (window.chrome && window.chrome.webview);
      const send = bridge && bridge.postMessage;
      return typeof send === "function" ? send.bind(bridge) : null;
    } catch (_) { return null; }
  })();
  if (mediaPost) {
    let beat = null;
    const report = () => {
      let on = false;
      try { on = Array.prototype.some.call(document.querySelectorAll("video,audio"), m => !m.paused && !m.ended); } catch (_) {}
      if (!on) { clearInterval(beat); beat = null; return; }
      try { mediaPost("lite-media:1"); } catch (_) {}
    };
    addEventListener("playing", () => { if (beat === null) { report(); beat = setInterval(report, 20000); } }, true);
  }
  set(__CFG__);
})();
"""


def user_script(cfg, key_token=None, page_keys=False):

    return (USER_JS.replace("__AD__", json.dumps(AD_CSS)).replace("__YTADS__", json.dumps(YT_AD_CSS))
            .replace("__YTLITE__", json.dumps(YT_LITE_CSS)).replace("__DOMAINS__", json.dumps(sorted(AD_DOMAINS)))
            .replace("__PAGE_KEYS__", "true" if page_keys else "false")
            .replace("__KEY_TOKEN__", json.dumps(key_token if page_keys else None))
            .replace("__CFG__", json.dumps(cfg)))


_POST_JS = 'try { const b = window.lite || (window.chrome && window.chrome.webview); if (b && b.postMessage) b.postMessage("lite-probe:" + s); } catch (_) {}'


SLEEP_PROBE_JS = r"""(() => {
  const R = { k: "probe", tab: __UID__, busy: false, why: "", x: 0, y: 0, notify: false };
  try {
    const all = (sel, n) => Array.prototype.slice.call(document.querySelectorAll(sel), 0, n);
    const media = all("video,audio", 200).some(m => !m.paused && !m.ended)
      || !!(navigator.mediaSession && navigator.mediaSession.playbackState === "playing") || !!document.pictureInPictureElement;
    // Rich-text editors (Messenger, Notion, email, etc.) use contenteditable rather than input elements.
    const typed = all("textarea,input:not([type=hidden]):not([type=checkbox]):not([type=radio]):not([type=search])"
        + ":not([type=button]):not([type=submit])", 300).some(i => (i.value || "").trim() !== "")
      || document.designMode === "on"
      || all("[contenteditable]:not([contenteditable=false])", 60).some(e => (e.textContent || "").trim() !== "");
    R.busy = media || typed;
    R.why = media ? "media" : typed ? "input" : "";
    R.x = Math.round(window.scrollX || 0);
    R.y = Math.round(window.scrollY || 0);
    R.notify = typeof Notification !== "undefined" && Notification.permission === "granted";
  } catch (_) { R.busy = true; R.why = "error"; }
  const s = JSON.stringify(R);
  __POST__
  return s;
})()"""


MEDIA_PROBE_JS = r"""(() => {
  let playing = false;
  try {
    playing = Array.prototype.slice.call(document.querySelectorAll("video,audio"), 0, 200).some(m => !m.paused && !m.ended)
      || !!(navigator.mediaSession && navigator.mediaSession.playbackState === "playing") || !!document.pictureInPictureElement;
  } catch (_) { playing = true; }
  const s = JSON.stringify({ k: "media", tab: __UID__, playing: playing });
  __POST__
  return s;
})()"""


PING_JS = r"""(() => {
  const s = JSON.stringify({ k: "pong", tab: __UID__, n: __N__ });
  __POST__
  return s;
})()"""


SCROLL_JS = r"""(() => {
  const X = __X__, Y = __Y__;
  let tries = 0;
  const go = () => {
    if ((window.scrollY || 0) > 40 || tries++ > 16) return;
    if (document.documentElement.scrollHeight >= Y + window.innerHeight * 0.5) { window.scrollTo(X, Y); return; }
    setTimeout(go, 250);
  };
  go();
})()"""


def probe_script(template, uid, **extra):
    code = template.replace("__UID__", str(int(uid))).replace("__POST__", _POST_JS)
    for key, value in extra.items():
        code = code.replace("__%s__" % key.upper(), str(int(value)))
    return code


def sleep_probe(uid):

    return probe_script(SLEEP_PROBE_JS, uid)


def media_probe(uid):
    return probe_script(MEDIA_PROBE_JS, uid)


def ping_script(uid, n):
    return probe_script(PING_JS, uid, n=n)


def scroll_script(x, y):

    clamp = lambda v: max(0, min(50_000_000, int(v)))
    return SCROLL_JS.replace("__X__", str(clamp(x))).replace("__Y__", str(clamp(y)))


def script_json(text):

    for _ in range(2):
        try:
            value = json.loads(text)
        except (TypeError, ValueError):
            return None
        if isinstance(value, dict):
            return value
        if not isinstance(value, str):
            return None
        text = value
    return None


# ======================================================================================================================
# 7. WEBVIEW2 PROFILE, COOKIES, AND SITE DATA

# ======================================================================================================================

# --- Startup parameters ---
ARGS_ENV = "WEBVIEW2_ADDITIONAL_BROWSER_ARGUMENTS"

DEBUG_SWITCH = re.compile(
    r"""(?ix)(?<!\S)["']?[-/]{1,2}remote-(?:debugging-[\w-]+|allow-origins)(?:=(?:"[^"]*"|'[^']*'|[^\s"']+))?["']?"""
)
DEBUG_SWITCH_VALUE = re.compile(
    r"""(?ix)(?<!\S)["']?[-/]{1,2}remote-(?:debugging-port|allow-origins)["']?\s+(?:"[^"]*"|'[^']*'|[^\s]+)"""
)


FEATURES_SWITCH = re.compile(r"--(disable|enable)-features=(\S*)")


def merge_browser_args(inherited, args):

    text = inherited or ""

    text = DEBUG_SWITCH_VALUE.sub(" ", text)
    text = DEBUG_SWITCH.sub(" ", text)
    kept = re.sub(r"\s+", " ", text).strip()
    args = list(args)
    for kind in ("disable", "enable"):
        head = "--%s-features=" % kind
        mine = next((i for i, a in enumerate(args) if a.startswith(head)), None)
        theirs = [m for m in FEATURES_SWITCH.finditer(kept) if m.group(1) == kind]
        if mine is not None and theirs:
            names = [n for m in theirs for n in m.group(2).split(",") if n]
            names += [n for n in args[mine][len(head):].split(",") if n and n not in names]
            args[mine] = head + ",".join(dict.fromkeys(names))
            kept = re.sub(r"\s+", " ", FEATURES_SWITCH.sub(lambda m: " " if m.group(1) == kind else m.group(0), kept)).strip()
    return " ".join(x for x in [kept] + args if x)


def webview_args(cfg, port, debug=False):

    args = []
    if port:
        args += ["--proxy-server=127.0.0.1:%d" % port, "--proxy-bypass-list=%s" % VIDEO_CDN]
    if debug:


        args.append("--remote-debugging-port=0")
    args += chromium_args(cfg["res_mode"])
    return args


# --- Cookies and website storage: constants and helpers ---


DATA_KINDS = (
    ("cookies", "Cookie", ""),
    ("local", 'Local storage (localStorage, sessionStorage)', "local_storage"),
    ("indexeddb", "IndexedDB", "indexeddb"),
    ("cache", 'Cache Storage (offline site data)', "cache_storage"),
    ("worker", "Service Worker", "service_workers"),
    ("other", 'Other data (file system, WebSQL)', "file_systems,websql"),

    ("http_cache", 'HTTP cache (clears the entire profile, including starred sites)', ""),
)
SITE_KINDS = tuple(k for k, _label, kind in DATA_KINDS if kind)
USAGE_NAMES = {"local_storage": "localStorage", "indexeddb": "IndexedDB", "cache_storage": "Cache",
               "service_workers": "Service Worker", "file_systems": 'File', "websql": "WebSQL", "appcache": "AppCache",
               "shared_storage": "Shared Storage", "storage_buckets": "Bucket", "interest_groups": "Interest groups"}
SAMESITE = {"strict": "Strict", "lax": "Lax", "none": "None", "no_restriction": "None", "unspecified": ""}
MAX_IMPORT = 10_000_000


# --- Site identity based on the Public Suffix List ---


@lru_cache(maxsize=1)
def psl_rules():

    rules = zlib.decompress(base64.b64decode("".join(PSL_DATA.split()))).decode("ascii").split("\n")
    plain, star, exc = set(), set(), set()
    for rule in rules:
        if rule.startswith("!"):
            exc.add(rule[1:])
        elif rule.startswith("*."):
            star.add(rule[2:])
        elif rule:
            plain.add(rule)
    if len(plain) + len(star) + len(exc) != PSL_COUNT:
        raise ValueError('The Public Suffix List bundled with Lite is corrupted.')
    return frozenset(plain), frozenset(star), frozenset(exc)


def psl_suffix(labels):

    plain, star, exc = psl_rules()
    n, best = len(labels), 0
    for i in range(n):
        cand, k = ".".join(labels[i:]), n - i
        if cand in exc:
            return k - 1, True
        if k > best and (cand in plain or (i + 1 < n and ".".join(labels[i + 1:]) in star)):
            best = k
    return best or 1, best > 0


def host_labels(host):

    host = (host or "").lower().strip(".")
    if not host.isascii():
        try:
            host = host.encode("idna").decode("ascii")
        except UnicodeError:
            return host, None
    if not host or ":" in host or host == "localhost" or re.fullmatch(r"\d{1,3}(\.\d{1,3}){3}", host):
        return host, None
    labels = host.split(".")
    return host, (None if "" in labels else labels)


@lru_cache(maxsize=4096)
def site_of(host):

    host, labels = host_labels(host)
    if labels is None:
        return host
    n, _listed = psl_suffix(labels)
    return host if n >= len(labels) else ".".join(labels[-(n + 1):])


def is_public_suffix(host):

    _host, labels = host_labels(host)
    if labels is None:
        return False
    n, listed = psl_suffix(labels)
    return listed and n >= len(labels)


def has_known_suffix(host):

    _host, labels = host_labels(host)
    if labels is None or len(labels) < 2:
        return False
    if any(not re.fullmatch(r"[a-z0-9](?:[a-z0-9-]{0,61}[a-z0-9])?", part) for part in labels):
        return False
    _n, listed = psl_suffix(labels)
    return listed


def norm_site(text):

    t = text.strip().lower() if isinstance(text, str) else ""
    try:
        host = (urlsplit(t if "//" in t else "//" + t).hostname or "") if t else ""
    except ValueError:
        return ""
    if host and not host.isascii():
        try:
            host = host.encode("idna").decode("ascii")
        except UnicodeError:
            return ""
    return site_of(host) if re.fullmatch(r"[a-z0-9._:\-]+", host) else ""


def clean_sites(data, shared=None):

    out = set()
    for x in (data if isinstance(data, list) else []):
        site = norm_site(x)
        if site and is_public_suffix(site):
            if shared is not None:
                shared.append(site)
        else:
            out.add(site)
    return sorted(out - {""})[:200]


# --- Cookie -----------------------------------------------------------------------------------------------------------
def norm_cookie(raw):

    if not isinstance(raw, dict):
        return None
    name, domain = raw.get("name"), raw.get("domain")
    if not isinstance(name, str) or not name or not isinstance(domain, str) or not domain.strip(". \t"):
        return None
    value = raw.get("value")
    value = value if isinstance(value, str) else "" if value is None else str(value)
    path = raw.get("path") if isinstance(raw.get("path"), str) and raw["path"].startswith("/") else "/"
    domain = domain.strip()
    if raw.get("hostOnly") is False and not domain.startswith("."):
        domain = "." + domain
    exp = raw.get("expires")
    if not isinstance(exp, (int, float)) or isinstance(exp, bool):
        exp = raw.get("expirationDate")
    ok = isinstance(exp, (int, float)) and not isinstance(exp, bool) and 0 < exp < 253402300799
    expires = float(exp) if ok and not raw.get("session") else 0.0
    same = raw.get("sameSite")
    cookie = {"name": name, "value": value, "domain": domain, "path": path, "expires": expires,
              "secure": bool(raw.get("secure")), "httpOnly": bool(raw.get("httpOnly")),
              "sameSite": SAMESITE.get(same.lower(), "") if isinstance(same, str) else "",
              "size": len(name.encode("utf-8", "replace")) + len(value.encode("utf-8", "replace"))}
    if isinstance(raw.get("partitionKey"), (dict, str)) and raw["partitionKey"]:
        cookie["partitionKey"] = raw["partitionKey"]
    return cookie


def cookie_key(c):
    return c["domain"], c["path"], c["name"], json.dumps(c.get("partitionKey"), sort_keys=True)


def cookie_host(c):
    return c["domain"].lstrip(".").lower()


def cookie_applies_to_host(cookie, host):

    host = (host or "").lower().strip(".")
    raw_domain = str(cookie.get("domain") or "").lower().strip()
    domain = raw_domain.lstrip(".").strip(".")
    if not host or not domain:
        return False
    if raw_domain.startswith("."):
        return host == domain or host.endswith("." + domain)
    return host == domain


def cookie_match(c, text):
    t = text.strip().lower()
    return not t or t in c["domain"].lower() or t in c["name"].lower() or t in c["value"].lower()


def cookie_url(c):
    host = cookie_host(c)
    if ":" in host and not host.startswith("["):
        host = "[" + host + "]"
    return "%s://%s%s" % ("https" if c["secure"] else "http", host, c["path"])


def cookie_params(c):

    p = {"name": c["name"], "value": c["value"], "url": cookie_url(c), "path": c["path"],
         "secure": c["secure"], "httpOnly": c["httpOnly"]}
    if c["domain"].startswith("."):
        p["domain"] = c["domain"]
    if c["sameSite"]:
        p["sameSite"] = c["sameSite"]
    if c["expires"] > 0:
        p["expires"] = c["expires"]
    if c.get("partitionKey"):
        p["partitionKey"] = c["partitionKey"]
    return p


def fmt_expiry(c):
    if c["expires"] <= 0:
        return 'Session ended'
    try:
        return datetime.fromtimestamp(c["expires"]).strftime("%d/%m/%Y %H:%M")
    except (OverflowError, OSError, ValueError):
        return 'A long time'


def parse_expiry(text):

    t = text.strip()
    if not t:
        return 0.0
    for fmt in ("%d/%m/%Y %H:%M", "%d/%m/%Y"):
        try:
            return datetime.strptime(t, fmt).timestamp()
        except (ValueError, OverflowError, OSError):
            pass
    return None


def cookie_flags(c):
    f = [x for x, on in (("Secure", c["secure"]), ("HttpOnly", c["httpOnly"])) if on]
    if c["sameSite"]:
        f.append("SameSite=" + c["sameSite"])
    return ", ".join(f)


def cookie_row(c):
    return c["domain"], c["name"], short(c["value"]), fmt_expiry(c), cookie_flags(c)


def cookie_detail(c):
    return "\n".join(('Domain: %s' % c["domain"], 'Path: %s' % c["path"], 'Name: %s' % c["name"],
                      'Expires: %s' % fmt_expiry(c), 'Size: %d bytes' % c["size"],
                      'Flags: %s' % (cookie_flags(c) or '(none)'), 'Value: %s' % c["value"]))


def cookies_to_json(cookies):
    keys = ("domain", "name", "value", "path", "expires", "secure", "httpOnly", "sameSite")
    out = []
    for c in cookies:
        item = {k: c.get(k, "" if k != "expires" else 0.0) for k in keys}
        if c.get("partitionKey"):
            item["partitionKey"] = c["partitionKey"]
        out.append(item)
    return json.dumps(out, ensure_ascii=False, indent=1)


def cookies_to_netscape(cookies):

    lines = ["# Netscape HTTP Cookie File", '# Exported from Lite. This file contains login cookies. Keep it private.', ""]
    for c in cookies:
        if any(ch in str(c.get("name", "")) + str(c.get("value", "")) + str(c.get("domain", "")) + str(c.get("path", "")) for ch in "\t\r\n"):
            continue
        lines.append("%s%s\t%s\t%s\t%s\t%d\t%s\t%s" % (
            "#HttpOnly_" if c.get("httpOnly") else "", c.get("domain", ""),
            "TRUE" if str(c.get("domain", "")).startswith(".") else "FALSE",
            c.get("path", "/"), "TRUE" if c.get("secure") else "FALSE",
            int(c.get("expires", 0)), c.get("name", ""), c.get("value", "")))
    return "\n".join(lines) + "\n"


def parse_cookies(text):

    t = text.lstrip("\ufeff \t\r\n")
    out, bad = [], 0
    if t[:1] in ("[", "{"):
        data = json.loads(t)
        data = data.get("cookies") if isinstance(data, dict) else data
        if not isinstance(data, list):
            raise ValueError('No cookie list was found in the JSON file.')
        for raw in data:
            c = norm_cookie(raw)
            if c:
                out.append(c)
            else:
                bad += 1
        return out, bad
    for line in text.splitlines():
        http_only = line.startswith("#HttpOnly_")
        if http_only:
            line = line[len("#HttpOnly_"):]
        elif not line.strip() or line.startswith("#"):
            continue
        f = line.rstrip("\r\n").split("\t", 6)
        try:
            exp = int(float(f[4]))
            c = norm_cookie({"domain": f[0], "path": f[2], "secure": f[3].upper() == "TRUE", "expires": exp,
                             "session": exp <= 0, "name": f[5], "value": f[6] if len(f) > 6 else "",
                             "httpOnly": http_only,
                             "hostOnly": f[1].strip().upper() != "TRUE"}) if len(f) >= 6 else None
        except (ValueError, IndexError, OverflowError):
            c = None
        if c:
            out.append(c)
        else:
            bad += 1
    if not out:
        raise ValueError('The file contains no cookies (expected JSON or a Netscape cookies.txt file).')
    return out, bad


# --- WebView2 profile folder ---


IDB_DIR = re.compile(r"(https?)_(.+?)_(\d+)(?:@[^.]*)?(?:\.indexeddb\.(?:leveldb|blob))?")
LS_KEY = re.compile(rb"_(https?://[A-Za-z0-9._\-]+(?::\d+)?)\x00")
WIPE_NAMES = ("Local Storage", "LocalStorage", "LocalStorage-wal", "LocalStorage-shm", "LocalStorage-journal",
              "Session Storage", "SessionStorage", "SessionStorage-wal", "SessionStorage-shm", "SessionStorage-journal",
              "IndexedDB", "Service Worker", "File System", "databases", "blob_storage", "Storage", "WebStorage",
              "Cache", "Code Cache", "Network/Cookies", "Network/Cookies-journal", "Network/Cookies-wal",
              "Network/Cookies-shm", "Cookies", "Cookies-journal")
SQL_ORIGINS = (("WebStorage/QuotaManager", "SELECT DISTINCT storage_key FROM buckets"),
               ("LocalStorage", "SELECT DISTINCT storage_key FROM maps"))


def default_web_roots():

    roots = []
    try:
        roots.append(Path(wx.StandardPaths.Get().GetUserLocalDataDir()))
    except Exception:
        pass
    if getattr(sys, "frozen", False):
        roots.append(Path(sys.executable).with_name(Path(sys.executable).name + ".WebView2"))
    return roots


def web_roots():

    env = user_path(os.environ.get(PROFILE_ENV))
    return [env] if env else default_web_roots()


def default_web_root():

    roots = default_web_roots()
    return next((r for r in roots if (r / "EBWebView").is_dir()), roots[0] if roots else None)


def web_root():

    return user_path(os.environ.get(PROFILE_ENV)) or default_web_root()


def is_default_web(path):
    return any(same_path(path, r) for r in default_web_roots())


def profile_dir():

    return next((r / "EBWebView" / "Default" for r in web_roots() if (r / "EBWebView" / "Default").is_dir()), None)


def move_profile(old_root, new_root):

    src, dst = old_root / "EBWebView", new_root / "EBWebView"
    marker_name = ".lite-profile-move"

    def is_our_copy():
        marker = dst / marker_name
        try:
            return marker.is_file() and same_path(marker.read_text(encoding="utf-8"), src)
        except (OSError, UnicodeError):
            return False

    def finish_copy():

        try:
            if src.is_symlink():
                src.unlink()
            elif src.is_dir():
                shutil.rmtree(src)
            elif src.exists():
                src.unlink()
        except OSError:
            pass
        if still_there(src):
            return False

        try:
            (dst / marker_name).unlink()
        except OSError:
            pass
        return True

    if dst.exists():
        if is_our_copy():
            return finish_copy()
        if not still_there(src):
            return True
        raise OSError('%s already exists and is not a pending Lite migration copy.' % dst)
    if not src.is_dir():
        return True
    new_root.mkdir(parents=True, exist_ok=True)
    try:
        os.replace(src, dst)
        return True
    except OSError:
        pass

    tmp = new_root / "EBWebView.moving"
    if still_there(tmp):
        shutil.rmtree(tmp) if tmp.is_dir() and not tmp.is_symlink() else tmp.unlink()
    try:
        shutil.copytree(src, tmp)
        (tmp / marker_name).write_text(str(src), encoding="utf-8")
        os.replace(tmp, dst)
    except OSError:
        try:
            if still_there(tmp):
                shutil.rmtree(tmp) if tmp.is_dir() and not tmp.is_symlink() else tmp.unlink()
        except OSError:
            pass
        raise
    return finish_copy()


def check_profile_location():

    root = web_root()
    if WEB_SOURCE == "custom" and root is not None and not (root / "EBWebView").is_dir():
        wx.MessageBox('WebView2 has not created data in the selected folder:\n%s\n\nThis version of WebView2 or wxPython may not support the selected location. Website data may still be stored in the default folder. Check Settings > Storage, or click “Restore default” under Website data.' % root, "Lite", wx.ICON_WARNING)


def clear_move():

    try:
        write_pointer(profile_from=None, profile_move_state=None)
    except OSError:
        pass


def apply_profile_location():

    global WEB_SOURCE
    if user_path(os.environ.get(PROFILE_ENV)):
        WEB_SOURCE = "env"
        return ""
    ptr = read_pointer()
    want, old = user_path(ptr.get("profile")), user_path(ptr.get("profile_from"))
    use, note = want, ""
    if old is not None:
        goal = want or default_web_root()
        if goal is not None and not same_path(old, goal):
            busy = wx.BusyInfo('Moving website data to the new location…')
            try:
                complete = move_profile(old, goal)
            except OSError as err:
                note = ('Could not move website data to %s:\n%s\n\nLite will keep using the previous location (%s) and retry the move next time it starts.'
                        % (goal, err.strerror or err, old))
                use = None if is_default_web(old) else old
            else:
                if complete:
                    clear_move()
                else:

                    try:
                        write_pointer(profile_move_state="copied_cleanup_pending")
                    except OSError:
                        pass
                    use = None if want is None and is_default_web(goal) else goal
                    note = ('Status: COPIED, OLD DATA NOT REMOVED. Website data was copied to %s, but the old copy at %s could not be deleted. Lite is using the new copy.\n\nThe old copy may still contain cookies, login details, and private data. Keep the old drive available; Lite will retry cleanup next time it starts. Consider the migration complete only after the old copy has been removed.' % (goal, old))
            finally:
                del busy
        else:
            clear_move()
    if use is not None:
        try:
            check_writable(use)
        except OSError as err:
            note = note or 'Cannot use website data folder %s (%s).\nLite will temporarily use the default location.' % (use, err.strerror or err)
            use = None
    if use is not None:
        os.environ[PROFILE_ENV] = str(use)
        WEB_SOURCE = "custom"
    return note


def sqlite_rows(path, query):

    import shutil
    import sqlite3
    import tempfile
    path = Path(path)
    if not path.is_file() or path.stat().st_size > 200_000_000:
        return []
    try:
        with tempfile.TemporaryDirectory(prefix="lite-") as tmp:
            for suffix in ("", "-wal", "-shm"):
                src_file = Path(str(path) + suffix)
                if src_file.is_file():
                    try:
                        shutil.copyfile(str(src_file), str(Path(tmp) / (path.name + suffix)))
                    except OSError:
                        pass
            tmp_db = Path(tmp) / path.name
            if not tmp_db.is_file():
                return []


            con = sqlite3.connect(tmp_db.as_uri() + "?mode=ro", uri=True, timeout=1)
            try:
                return con.execute(query).fetchall()
            finally:
                con.close()
    except (OSError, sqlite3.Error):
        return []


def as_text(v):
    return v.decode("utf-8", "replace") if isinstance(v, bytes) else str(v)


def local_storage_sizes(profile):

    try:
        rows = sqlite_rows(Path(profile) / "LocalStorage", "SELECT storage_key, total_size FROM maps")
    except Exception:
        return {}
    out = {}
    for key, size in rows:
        o = origin_of(as_text(key))
        if o and isinstance(size, int) and size > 0:
            out[o] = out.get(o, 0) + size
    return out


def scan_profile_origins(profile):

    out, used, profile = set(), 0, Path(profile)
    try:
        for p in (profile / "IndexedDB").iterdir():
            m = IDB_DIR.fullmatch(p.name)
            if m:
                port = int(m.group(3))
                out.add("%s://%s%s" % (m.group(1), m.group(2), ":%d" % port if port else ""))
    except OSError:
        pass
    for name, query in SQL_ORIGINS:
        try:
            out.update(as_text(v) for (v,) in sqlite_rows(profile / name, query))
        except Exception:
            pass
    try:
        for f in (profile / "Local Storage" / "leveldb").iterdir():
            size = f.stat().st_size
            if f.suffix in (".ldb", ".log") and size < 32_000_000 and used + size < 200_000_000:
                used += size
                out.update(m.decode("ascii") for m in LS_KEY.findall(f.read_bytes()))
    except OSError:
        pass
    return {o for o in map(origin_of, out) if o}


def gather_origins(cookies, extra=(), profile=None):

    out = set(extra)
    for c in cookies:
        host = cookie_host(c)
        out.update(("https://" + host, "http://" + host))
    if profile:
        out |= scan_profile_origins(profile)
    return {o for o in map(origin_of, out) if o}


def still_there(path):

    try:
        return path.exists() or path.is_symlink()
    except OSError:
        return True


def wipe_profile(profile, tries=3, wait=0.6):

    import shutil
    base, removed, todo = Path(profile), 0, list(WIPE_NAMES)
    for attempt in range(max(1, tries)):
        left = []
        for name in todo:
            p = base / name
            try:
                if p.is_dir():
                    shutil.rmtree(p)
                    removed += 1
                elif p.exists():
                    p.unlink()
                    removed += 1
            except OSError:
                pass
            if still_there(p):
                left.append(name)
        todo = left
        if not todo or attempt + 1 >= tries:
            break
        time.sleep(wait)
    return removed, todo


def site_types(kinds):

    return ",".join(t for k, _label, t in DATA_KINDS if k in kinds and t)


# --- Clear-on-exit requirements and status ---
CLEAR_RECORD = "exit-clear.json"


def exit_clear_status(clear_exit, keep_n, webdata, running=None):

    if not clear_exit:
        return "off", ""
    if keep_n and not webdata:
        return "block", ('You have selected %d sites to keep (★). Keeping selected sites requires “Allow full management”. Nothing will be deleted until that option is enabled.' % keep_n)
    if keep_n and running is False:
        return "warn", ('“Allow full management” takes effect the next time Lite starts, so Lite cannot delete data during this close operation (%d sites are being kept).' % keep_n)
    if not webdata:
        return "warn", ('“Allow full management” is disabled. Lite will delete the data at the next startup, so it remains on disk between closing and reopening the app.')
    return "ok", ""


def clear_problem(res):

    out = []
    if res.get("error"):
        out.append('error: %s' % res["error"])
    if res.get("cookies_left"):
        out.append('%d cookies could not be deleted' % res["cookies_left"])
    if res.get("origins_failed"):
        out.append('Could not delete data for %d of %d site origins' % (res["origins_failed"], res.get("origins") or res["origins_failed"]))
    if res.get("cache_failed"):
        out.append('could not clear the cache')
    if res.get("cancelled"):
        out.append('deletion stopped before completion')
    elif res.get("aborted"):
        out.append('connection to WebView2 was lost, so the remaining sites were not cleared')
    return "; ".join(out)


def note_clear(problem, res=None, where="exit"):

    path = APP / CLEAR_RECORD
    try:
        if not problem:
            try:
                path.unlink()
            except FileNotFoundError:
                pass
            return
        res = res or {}
        save_json(path, {"time": time.strftime("%Y-%m-%d %H:%M:%S"), "where": where, "text": problem,
                         "cookies_left": res.get("cookies_left"), "origins": res.get("origins"),
                         "origins_failed": res.get("origins_failed"), "failed": list(res.get("failed") or [])[:50]})
    except OSError:
        pass


def last_clear_problem():

    rec = load_json(APP / CLEAR_RECORD, None)
    return rec if isinstance(rec, dict) and isinstance(rec.get("text"), str) and rec["text"] else None


# --- WebView2 communication (Chrome DevTools Protocol) ---
class CdpError(Exception):
    pass


class Cdp:


    GUID = "258EAFA5-E914-47DA-95CA-C5AB0DC85B11"
    MAX = 64 * 1024 * 1024
    SEND_CHUNK = 64 * 1024

    def __init__(self, port, path, timeout=6.0):
        import hashlib
        import socket
        self.timeout, self.count, self.buf = timeout, 0, bytearray()
        self.sock = socket.create_connection(("127.0.0.1", port), timeout)
        try:
            key = base64.b64encode(os.urandom(16)).decode("ascii")
            self.sock.sendall(("GET %s HTTP/1.1\r\nHost: 127.0.0.1:%d\r\nUpgrade: websocket\r\nConnection: Upgrade\r\n"
                               "Sec-WebSocket-Key: %s\r\nSec-WebSocket-Version: 13\r\n\r\n" % (path, port, key)).encode("latin-1"))
            while b"\r\n\r\n" not in self.buf:
                if len(self.buf) > 65536:
                    raise CdpError('Handshake response is too long')
                self.take_more()
            head, _, rest = bytes(self.buf).partition(b"\r\n\r\n")
            self.buf = bytearray(rest)
            lines = head.decode("latin-1").split("\r\n")
            want = base64.b64encode(hashlib.sha1((key + self.GUID).encode("ascii")).digest()).decode("ascii")
            got = {k.strip().lower(): v.strip() for k, _, v in (x.partition(":") for x in lines[1:])}
            if " 101 " not in lines[0] + " " or got.get("sec-websocket-accept") != want:
                raise CdpError('WebView2 rejected the debugging connection (%s)' % lines[0])
        except BaseException:
            self.sock.close()
            raise

    def __enter__(self):
        return self

    def __exit__(self, *exc):
        self.close()

    def close(self):
        try:
            self.sock.close()
        except OSError:
            pass

    def take_more(self):
        chunk = self.sock.recv(65536)
        if not chunk:
            raise CdpError('Debugging connection closed')
        self.buf += chunk

    def take(self, n):
        while len(self.buf) < n:
            self.take_more()
        data = bytes(self.buf[:n])
        del self.buf[:n]
        return data

    def send(self, op, payload):

        import struct
        from itertools import cycle
        from operator import xor
        view = memoryview(payload).cast("B")
        n = len(view)
        if n > self.MAX:
            raise CdpError('Outgoing payload is too large')

        head = bytearray([0x80 | op])
        if n < 126:
            head.append(0x80 | n)
        elif n < 65536:
            head += bytes([0x80 | 126]) + struct.pack(">H", n)
        else:
            head += bytes([0x80 | 127]) + struct.pack(">Q", n)

        mask = os.urandom(4)
        head += mask
        self.sock.sendall(head)


        for offset in range(0, n, self.SEND_CHUNK):
            end = min(offset + self.SEND_CHUNK, n)
            chunk_mask = mask[offset & 3:] + mask[:offset & 3]
            masked = bytearray(map(xor, view[offset:end], cycle(chunk_mask)))
            self.sock.sendall(masked)

    def receive(self):

        import struct
        data = bytearray()
        while True:
            b1, b2 = self.take(2)
            n = b2 & 0x7F
            if n == 126:
                n = struct.unpack(">H", self.take(2))[0]
            elif n == 127:
                n = struct.unpack(">Q", self.take(8))[0]
            if n > self.MAX:
                raise CdpError('Response is too large')
            mask = self.take(4) if b2 & 0x80 else b""
            payload = self.take(n)
            if mask:
                payload = bytes(b ^ mask[i & 3] for i, b in enumerate(payload))
            op = b1 & 0x0F
            if op == 0x9:
                self.send(0xA, payload)
            elif op == 0x8:
                raise CdpError('The browser closed the debugging connection')
            elif op in (0x0, 0x1, 0x2):
                data += payload
                if len(data) > self.MAX:
                    raise CdpError('Response is too large')
                if b1 & 0x80:
                    return data.decode("utf-8", "replace")

    def call(self, method, params=None, timeout=None):

        self.count += 1
        want = self.count
        self.send(0x1, json.dumps({"id": want, "method": method, "params": params or {}}).encode("utf-8"))
        end = time.time() + (timeout or self.timeout)
        while True:
            left = end - time.time()
            if left <= 0:
                raise CdpError('%s: timed out' % method)
            self.sock.settimeout(left)
            try:
                msg = json.loads(self.receive())
            except (OSError, ValueError):
                raise CdpError('%s: timed out or returned invalid CDP data' % method)
            if isinstance(msg, dict) and msg.get("id") == want:
                if "error" in msg:
                    err = msg["error"]
                    raise CdpError("%s: %s" % (method, err.get("message", err) if isinstance(err, dict) else err))
                return msg.get("result") or {}


def cdp_pages(port):

    import http.client
    conn = http.client.HTTPConnection("127.0.0.1", port, timeout=3)
    try:
        conn.request("GET", "/json/list")
        response = conn.getresponse()
        if response.status != 200:
            raise CdpError('Debugging port returned HTTP %s' % response.status)
        data = json.loads(response.read(4_000_000))
    except (http.client.HTTPException, ValueError, OSError) as err:
        raise CdpError('The debugging port returned an unexpected response: %s' % err)
    finally:
        conn.close()
    return [t for t in data if isinstance(t, dict) and t.get("type") == "page"
            and t.get("webSocketDebuggerUrl") and not str(t.get("url", "")).startswith("devtools://")]


def cdp_target(port):

    pages = cdp_pages(port)
    if not pages:
        raise CdpError('There are no tabs to connect to')
    return urlsplit(pages[0]["webSocketDebuggerUrl"]).path


# --- Locate and verify the WebView2 debugging port ---


LOOPBACK = b"\x7f\x00\x00\x01"
WEBVIEW_EXE = "msedgewebview2.exe"


def parse_tcp_listeners(buf):

    if len(buf) < 4:
        return []
    count = struct.unpack_from("<I", buf, 0)[0]
    out = []
    for i in range(min(count, (len(buf) - 4) // 24)):
        _state, addr, port, _raddr, _rport, pid = struct.unpack_from("<6I", buf, 4 + 24 * i)
        if addr.to_bytes(4, "little") == LOOPBACK:
            out.append((((port & 0xFF) << 8) | ((port >> 8) & 0xFF), pid))
    return out


def parse_tcp_connections(buf):

    import socket
    if len(buf) < 4:
        return {}
    count = struct.unpack_from("<I", buf, 0)[0]
    out = {}
    for i in range(min(count, (len(buf) - 4) // 24)):
        state, addr, port, raddr, rport, pid = struct.unpack_from("<6I", buf, 4 + 24 * i)
        if state != 5:  # MIB_TCP_STATE_ESTAB
            continue
        local = socket.inet_ntoa(addr.to_bytes(4, "little"))
        remote = socket.inet_ntoa(raddr.to_bytes(4, "little"))
        local_port = ((port & 0xFF) << 8) | ((port >> 8) & 0xFF)
        remote_port = ((rport & 0xFF) << 8) | ((rport >> 8) & 0xFF)
        out[(local, local_port, remote, remote_port)] = pid
    return out


def tcp_connection_owners():

    import ctypes
    from ctypes import wintypes
    fn = ctypes.WinDLL("iphlpapi").GetExtendedTcpTable
    fn.restype = wintypes.ULONG
    fn.argtypes = [ctypes.c_void_p, ctypes.POINTER(wintypes.ULONG), wintypes.BOOL, wintypes.ULONG, ctypes.c_int, wintypes.ULONG]
    size = wintypes.ULONG(0)
    err = fn(None, ctypes.byref(size), False, 2, 4, 0)  # AF_INET, TCP_TABLE_OWNER_PID_CONNECTIONS
    for _ in range(5):
        if err not in (0, 122):  # ERROR_INSUFFICIENT_BUFFER
            break
        buf = ctypes.create_string_buffer(size.value)
        err = fn(buf, ctypes.byref(size), False, 2, 4, 0)
        if err == 0:
            return parse_tcp_connections(buf.raw[:size.value])
    raise OSError(err, 'GetExtendedTcpTable (connections) failed with error %d' % err)


def tcp_listeners():

    import ctypes
    from ctypes import wintypes
    fn = ctypes.WinDLL("iphlpapi").GetExtendedTcpTable
    fn.restype = wintypes.ULONG
    fn.argtypes = [ctypes.c_void_p, ctypes.POINTER(wintypes.ULONG), wintypes.BOOL, wintypes.ULONG, ctypes.c_int, wintypes.ULONG]
    size = wintypes.ULONG(0)
    err = fn(None, ctypes.byref(size), False, 2, 3, 0)
    for _ in range(5):
        if err not in (0, 122):  # 122: ERROR_INSUFFICIENT_BUFFER
            break
        buf = ctypes.create_string_buffer(size.value)
        err = fn(buf, ctypes.byref(size), False, 2, 3, 0)
        if err == 0:
            return parse_tcp_listeners(buf.raw[:size.value])
    raise OSError(err, 'GetExtendedTcpTable failed with error %d' % err)


def pick_debug_ports(listeners, procs, root):

    mine = descendants(procs, root) - {root}
    names = {pid: str(exe).lower() for pid, _ppid, exe in procs}
    return sorted({port for port, pid in listeners if pid in mine and names.get(pid) == WEBVIEW_EXE})


def own_debug_ports():

    listeners = tcp_listeners()
    procs = proc_snapshot()
    if not procs:
        raise OSError('Could not enumerate processes')
    return pick_debug_ports(listeners, procs, os.getpid())


def debug_probe(port):

    import http.client
    conn = http.client.HTTPConnection("127.0.0.1", port, timeout=2)
    try:
        conn.request("GET", "/json/version")
        response = conn.getresponse()
        data = json.loads(response.read(100_000)) if response.status == 200 else None
    except (http.client.HTTPException, ValueError, OSError):
        return False
    finally:
        conn.close()
    return isinstance(data, dict) and isinstance(data.get("Browser"), str) and isinstance(data.get("webSocketDebuggerUrl"), str)


class WebData:


    def __init__(self):
        self.port, self.lock = 0, threading.Lock()
        self.tab_targets = {}
        self.timeout = 8.0

    def endpoint(self):

        try:
            ports = own_debug_ports()
        except (OSError, AttributeError) as err:
            raise CdpError('Could not verify the owner of the debugging port (%s).' % (err or type(err).__name__))
        for port in ports:
            if debug_probe(port):
                if port != self.port:
                    self.tab_targets.clear()
                self.port = port
                return port
        raise CdpError('The WebView2 debugging port opened by Lite was not found. Wait a few seconds and try again. If the problem persists, restart Lite.')

    def connect(self, port):

        pages = cdp_pages(port)
        if not pages:
            raise CdpError('There are no tabs to connect to')
        errors = []
        for page in pages:
            path = urlsplit(page.get("webSocketDebuggerUrl", "")).path
            if not path:
                continue
            try:
                return Cdp(port, path, self.timeout)
            except (CdpError, OSError) as err:
                errors.append(str(err) or type(err).__name__)
        raise CdpError('Could not connect to any WebView2 tab (%s).' % "; ".join(dict.fromkeys(errors))[:240])

    def run(self, fn):

        with self.lock:
            conn = None
            for attempt in (0, 1):
                try:
                    conn = self.connect(self.endpoint())
                    break
                except (CdpError, OSError) as err:
                    if attempt:
                        raise err if isinstance(err, CdpError) else CdpError(
                            'Could not connect to WebView2 (%s). Restart Lite.' % (err or type(err).__name__))
                    time.sleep(0.6)
            try:
                with conn:
                    return fn(conn)
            except OSError as err:
                raise CdpError('Could not connect to WebView2 (%s). Restart Lite.' % (err or type(err).__name__))

    def diagnose(self):

        out = []
        try:
            ports = own_debug_ports()
        except (OSError, AttributeError) as err:
            return ['1. Query open ports from the operating system: ERROR (%s).' % (err or type(err).__name__)]
        out.append('1. 127.0.0.1 port opened by Lite WebView2: %s.' % (", ".join(map(str, ports)) if ports else 'NONE'))
        if not ports:
            out.append('   WebView2 has not opened its debugging port. Make sure “Allow full management” is enabled and that you restarted Lite after enabling it.')
            return out
        good = [p for p in ports if debug_probe(p)]
        out.append('2. Port returned a valid Chromium response (/json/version): %s.' % (", ".join(map(str, good)) if good else 'NONE'))
        if not good:
            return out
        port = good[0]
        try:
            pages = cdp_pages(port)
        except CdpError as err:
            out.append('3. Tab list: ERROR (%s).' % err)
            return out
        out.append('3. Open tabs (page targets): %d.' % len(pages))
        if not pages:
            return out
        try:
            with self.lock:
                with self.connect(port) as conn:
                    count = len(self.read_cookies(conn))
            out.append('4. Read cookies through WebView2: %d cookies retrieved.' % count)
        except (CdpError, OSError) as err:
            out.append('4. Read cookies: ERROR (%s).' % (err or type(err).__name__))
        return out

    @staticmethod
    def read_cookies(c):
        try:
            res = c.call("Storage.getCookies")
        except CdpError:
            res = c.call("Network.getAllCookies")
        return [x for x in map(norm_cookie, res.get("cookies", [])) if x]

    @staticmethod
    def drop_cookies(c, cookies):
        n = 0
        for k in cookies:
            p = {"name": k["name"], "domain": k["domain"], "path": k["path"]}
            if k.get("partitionKey"):
                p["partitionKey"] = k["partitionKey"]
            try:
                c.call("Network.deleteCookies", p)
                n += 1
            except CdpError:
                pass
        return n

    @staticmethod
    def drop_verified(c, cookies):

        cookies = list(cookies)
        if not cookies:
            return 0
        done = WebData.drop_cookies(c, cookies)
        try:
            left = {cookie_key(k) for k in WebData.read_cookies(c)}
            stubborn = [k for k in cookies if cookie_key(k) in left]
            for k in stubborn:
                try:
                    c.call("Network.setCookie", dict(cookie_params(k), expires=1.0))
                except CdpError:
                    pass
            if stubborn:
                left = {cookie_key(k) for k in WebData.read_cookies(c)}
            return sum(1 for k in cookies if cookie_key(k) not in left)
        except CdpError:
            return done

    @staticmethod
    def drop_origin(c, origin, types):

        for t in (types, ",".join(x for x in types.split(",") if x != "websql")):
            if not t:
                break
            try:
                c.call("Storage.clearDataForOrigin", {"origin": origin, "storageTypes": t})
                return True
            except CdpError:
                continue
        return False

    def cookies(self):
        return self.run(self.read_cookies)

    def set_cookie(self, cookie, old=None):

        def go(c):
            res = c.call("Network.setCookie", cookie_params(cookie))
            if res.get("success") is False:
                raise CdpError('WebView2 rejected this cookie. Check the domain, path, and Secure / SameSite attributes (SameSite=None requires Secure).')
            if old and cookie_key(old) != cookie_key(cookie) and not self.drop_verified(c, [old]):
                raise CdpError('The new cookie was saved, but the old cookie could not be removed (its domain, path, or name may have changed). Delete the old cookie from the list.')
        return self.run(go)

    def set_cookies(self, cookies):

        def go(c):
            fails = 0
            for k in cookies:
                try:
                    fails += c.call("Network.setCookie", cookie_params(k)).get("success") is False
                except CdpError:
                    fails += 1
            return fails
        return self.run(go)

    def delete_cookies(self, cookies):

        return self.run(lambda c: self.drop_verified(c, cookies))

    def tab_metrics(self, tab_uid, url="", title=""):

        tab_uid = int(tab_uid)
        with self.lock:
            port = self.endpoint()
            pages = cdp_pages(port)
            active_ids = {target.get("id") for target in pages if target.get("id")}

            for uid, target_id in list(self.tab_targets.items()):
                if target_id not in active_ids:
                    self.tab_targets.pop(uid, None)
            if not pages:
                self.tab_targets.pop(tab_uid, None)
                return None
            cached = self.tab_targets.get(tab_uid)

            def rank(target):
                score = 0
                if url and target.get("url") == url:
                    score += 4
                if title and target.get("title") == title:
                    score += 2
                if target.get("id") == cached:
                    score += 100
                return score

            for target in sorted(pages, key=rank, reverse=True):
                ws = target.get("webSocketDebuggerUrl", "")
                path = urlsplit(ws).path
                if not path:
                    continue
                try:
                    with Cdp(port, path, timeout=1.8) as c:
                        marker = c.call("Runtime.evaluate", {
                            "expression": "window.__lite_tab_uid",
                            "returnByValue": True,
                        }, timeout=1.8)
                        value = marker.get("result", {}).get("value")
                        if not isinstance(value, (int, float)) or int(value) != tab_uid:
                            continue
                        target_id = target.get("id")
                        if target_id:
                            self.tab_targets[tab_uid] = target_id
                        try:
                            c.call("Performance.enable", timeout=1.8)
                        except CdpError:
                            pass
                        result = c.call("Performance.getMetrics", timeout=1.8)
                        metrics = {x.get("name"): x.get("value") for x in result.get("metrics", [])
                                   if isinstance(x, dict) and isinstance(x.get("name"), str)
                                   and isinstance(x.get("value"), (int, float))}
                        return {
                            "task": metrics.get("TaskDuration"),
                            "script": metrics.get("ScriptDuration"),
                            "heap": metrics.get("JSHeapUsedSize"),
                            "heap_total": metrics.get("JSHeapTotalSize"),
                            "nodes": metrics.get("Nodes"),
                            "documents": metrics.get("Documents"),
                            "listeners": metrics.get("JSEventListeners"),
                        }
                except CdpError:
                    if target.get("id") == cached:
                        self.tab_targets.pop(tab_uid, None)
                    continue
            self.tab_targets.pop(tab_uid, None)
            return None

    def usage(self, origins, limit=600):

        out = {}

        def go(c):
            for o in sorted(origins)[:limit]:
                try:
                    res = c.call("Storage.getUsageAndQuota", {"origin": o}, timeout=4)
                except CdpError:
                    continue
                parts = {x.get("storageType"): x.get("usage") for x in res.get("usageBreakdown", [])
                         if isinstance(x, dict) and isinstance(x.get("usage"), (int, float)) and x["usage"] > 0
                         and x.get("storageType") != "cookies"}
                if parts:
                    out[o] = (sum(parts.values()), parts)
            return out
        return self.run(go)

    def clear_origins(self, origins, types):

        return self.run(lambda c: sum(self.drop_origin(c, o, types) for o in sorted(origins)))

    def clear_cache(self):
        self.run(lambda c: c.call("Network.clearBrowserCache"))

    def clear_all(self, kinds, keep=(), extra=(), profile=None, progress=None, cancel=None):

        keep, kinds = set(keep), set(kinds)
        types = site_types(kinds)
        rep = {"cookies": 0, "cookies_left": 0, "origins": 0, "origins_failed": 0, "failed": [], "cancelled": False,
               "aborted": False, "cache_failed": False, "error": ""}

        def stopped():
            return cancel is not None and cancel.is_set()

        def doomed(cookies):
            return [x for x in cookies if site_of(cookie_host(x)) not in keep]

        def sweep(c, targets, total=0):

            failed, streak = [], 0
            for i, o in enumerate(targets):
                if stopped():
                    rep["cancelled"] = True
                    return failed + targets[i:]
                if streak >= 6:
                    rep["aborted"] = True
                    return failed + targets[i:]
                try:
                    ok = self.drop_origin(c, o, types)
                except OSError:
                    ok = False
                streak = 0 if ok else streak + 1
                if not ok:
                    failed.append(o)
                if progress and total:
                    progress(i + 1, total)
            return failed

        def go(c):
            try:
                cookies = self.read_cookies(c)
            except (CdpError, OSError) as err:
                rep["error"] = str(err) or type(err).__name__
                return rep
            if "cookies" in kinds:
                victims = doomed(cookies)
                try:
                    if keep:
                        self.drop_cookies(c, victims)
                    else:
                        c.call("Network.clearBrowserCookies")
                    left = doomed(self.read_cookies(c))
                    if left:
                        self.drop_cookies(c, left)
                        left = doomed(self.read_cookies(c))
                    rep["cookies"], rep["cookies_left"] = max(0, len(victims) - len(left)), len(left)
                except (CdpError, OSError) as err:
                    rep["error"] = str(err) or type(err).__name__
                    rep["cookies_left"] = len(victims)
            if types:
                targets = sorted(o for o in gather_origins(cookies, extra, profile)
                                 if site_of(urlsplit(o).hostname or "") not in keep)
                rep["origins"] = len(targets)
                failed = sweep(c, targets, len(targets))
                if failed and not (rep["cancelled"] or rep["aborted"]):
                    failed = sweep(c, failed)
                rep["origins_failed"], rep["failed"] = len(failed), failed[:20]
            if "http_cache" in kinds:
                try:

                    c.call("Network.clearBrowserCache")
                except (CdpError, OSError):
                    rep["cache_failed"] = True
            return rep
        return self.run(go)


# ======================================================================================================================
# 8. SYSTEM RESOURCES, CPU TESTING, AND NETWORK SPEED

# ======================================================================================================================

# --- CPU benchmark (menu ⋮ > CPU test) ---
def powershell_exe():

    if os.name == "nt":
        try:
            import ctypes
            kernel = ctypes.windll.kernel32
            for api, suffix in ((kernel.GetSystemDirectoryW, ("WindowsPowerShell", "v1.0", "powershell.exe")),
                                (kernel.GetWindowsDirectoryW, ("System32", "WindowsPowerShell", "v1.0", "powershell.exe"))):
                buf = ctypes.create_unicode_buffer(32768)
                size = api(buf, len(buf))
                if size and size < len(buf):
                    path = os.path.join(buf.value, *suffix)
                    if os.path.isfile(path):
                        return path
        except (AttributeError, OSError):
            pass
    raise FileNotFoundError('Windows PowerShell was not found in the system folder.')


def ps_rows():

    if os.name != "nt":
        return []
    import subprocess
    cmd = ("[Console]::OutputEncoding=[Text.Encoding]::UTF8;"
           "Get-CimInstance Win32_Process | Select-Object ProcessId,ParentProcessId,Name,CommandLine"
           " | ConvertTo-Json -Compress")

    kwargs = {"creationflags": 0x08000000} if sys.platform == "win32" else {}
    out = subprocess.run([powershell_exe(), "-NoProfile", "-NonInteractive", "-Command", cmd], stdin=subprocess.DEVNULL,
                         capture_output=True, timeout=40, check=True, **kwargs).stdout  # CREATE_NO_WINDOW
    rows = json.loads(out.decode("utf-8-sig", "replace") or "[]")
    if not isinstance(rows, list):
        rows = [rows] if rows is not None else []
    return [r for r in rows if isinstance(r, dict) and "ProcessId" in r]


def proc_label(row, is_root):

    if is_root:
        return "Lite"
    cl = row.get("CommandLine") or ""
    kind = re.search(r"--type=([\w-]+)", cl)
    if not kind:
        return "webview-browser" if "msedgewebview2" in (row.get("Name") or "").lower() else row.get("Name") or "?"
    if kind.group(1) == "utility":
        sub = re.search(r"--utility-sub-type=([\w.]+)", cl)
        return "utility:" + (sub.group(1).split(".")[0] if sub else "?")
    return kind.group(1)


def proc_tree(rows, root):

    info = {r["ProcessId"]: r for r in rows if isinstance(r, dict) and "ProcessId" in r}
    kids = {}
    for r in info.values():
        ppid = r.get("ParentProcessId")
        if ppid is not None:
            kids.setdefault(ppid, []).append(r["ProcessId"])
    out, todo = {}, [root]
    while todo:
        pid = todo.pop()
        if pid in out or pid not in info:
            continue
        out[pid] = proc_label(info[pid], pid == root)
        todo.extend(kids.get(pid, []))
    return out


def proc_times(pid):

    import ctypes
    from ctypes import wintypes
    k32 = ctypes.windll.kernel32
    k32.OpenProcess.restype = wintypes.HANDLE
    k32.GetProcessTimes.argtypes = [wintypes.HANDLE] + [ctypes.POINTER(wintypes.FILETIME)] * 4
    k32.CloseHandle.argtypes = [wintypes.HANDLE]
    handle = k32.OpenProcess(0x1000, False, pid)  # PROCESS_QUERY_LIMITED_INFORMATION
    if not handle:
        return None
    try:
        t = [wintypes.FILETIME() for _ in range(4)]
        if not k32.GetProcessTimes(handle, *[ctypes.byref(x) for x in t]):
            return None
        ticks = [f.dwHighDateTime << 32 | f.dwLowDateTime for f in t]
        return ticks[0], (ticks[2] + ticks[3]) / 1e7
    finally:
        k32.CloseHandle(handle)


def format_cpu(labels, used, capacity, seconds, ncpu):

    rows = sorted(((sec / capacity * 100, labels.get(pid, "?"), pid) for pid, sec in used.items()), reverse=True)
    lines = ['%d-second sample on a system with %d CPU threads:' % (round(seconds), ncpu)]
    lines += ["  %-18s %5.1f%%   (pid %d)" % (name, pct, pid) for pct, name, pid in rows]
    lines.append("  %-18s %5.1f%%" % ('Total', sum(r[0] for r in rows)))
    return "\n".join(lines)


def sample_cpu(root, seconds=5):
    read = table_reader(root)
    labels = proc_tree(ps_rows(), root)
    meter = CpuMeter()
    observe(meter, read, root)
    start = time.perf_counter()
    time.sleep(seconds)
    _, used, capacity = observe(meter, read, root)
    elapsed = time.perf_counter() - start
    if any(pid not in labels for pid in used):
        labels.update(proc_tree(ps_rows(), root))
    return format_cpu(labels, used, capacity, elapsed, meter.ncpu)


# --- Resource monitor (CPU, RAM, GPU, network) and memory trimming ---
def proc_snapshot():

    import ctypes
    from ctypes import wintypes

    class Entry(ctypes.Structure):
        _fields_ = [("size", wintypes.DWORD), ("usage", wintypes.DWORD), ("pid", wintypes.DWORD),
                    ("heap", ctypes.c_size_t), ("module", wintypes.DWORD), ("threads", wintypes.DWORD),
                    ("ppid", wintypes.DWORD), ("prio", ctypes.c_long), ("flags", wintypes.DWORD),
                    ("exe", ctypes.c_wchar * 260)]

    k32 = ctypes.windll.kernel32
    k32.CreateToolhelp32Snapshot.restype = wintypes.HANDLE
    k32.CreateToolhelp32Snapshot.argtypes = [wintypes.DWORD, wintypes.DWORD]
    k32.Process32FirstW.argtypes = k32.Process32NextW.argtypes = [wintypes.HANDLE, ctypes.POINTER(Entry)]
    k32.CloseHandle.argtypes = [wintypes.HANDLE]
    snap = k32.CreateToolhelp32Snapshot(2, 0)  # TH32CS_SNAPPROCESS
    if not snap or snap == ctypes.c_void_p(-1).value:
        return []
    rows = []
    try:
        entry = Entry()
        entry.size = ctypes.sizeof(Entry)
        ok = k32.Process32FirstW(snap, ctypes.byref(entry))
        while ok:
            rows.append((entry.pid, entry.ppid, entry.exe))
            ok = k32.Process32NextW(snap, ctypes.byref(entry))
    finally:
        k32.CloseHandle(snap)
    return rows


def descendants(rows, root):

    kids = {}
    for pid, ppid, _ in rows:
        kids.setdefault(ppid, []).append(pid)
    out, todo = set(), [root]
    while todo:
        pid = todo.pop()
        if pid not in out:
            out.add(pid)
            todo.extend(kids.get(pid, []))
    return out


def mem_bytes(pid):

    import ctypes
    from ctypes import wintypes

    class Counters(ctypes.Structure):  # PROCESS_MEMORY_COUNTERS
        _fields_ = [("cb", wintypes.DWORD), ("faults", wintypes.DWORD), ("peak", ctypes.c_size_t),
                    ("working", ctypes.c_size_t), ("a", ctypes.c_size_t), ("b", ctypes.c_size_t),
                    ("c", ctypes.c_size_t), ("d", ctypes.c_size_t), ("pagefile", ctypes.c_size_t),
                    ("peak_pagefile", ctypes.c_size_t)]

    k32 = ctypes.windll.kernel32
    k32.OpenProcess.restype = wintypes.HANDLE
    k32.K32GetProcessMemoryInfo.argtypes = [wintypes.HANDLE, ctypes.POINTER(Counters), wintypes.DWORD]
    k32.CloseHandle.argtypes = [wintypes.HANDLE]
    handle = k32.OpenProcess(0x1000, False, pid)  # PROCESS_QUERY_LIMITED_INFORMATION
    if not handle:
        return None
    try:
        c = Counters()
        c.cb = ctypes.sizeof(c)
        return c.working if k32.K32GetProcessMemoryInfo(handle, ctypes.byref(c), c.cb) else None
    finally:
        k32.CloseHandle(handle)


def exe_path(pid):

    import ctypes
    from ctypes import wintypes
    k32 = ctypes.windll.kernel32
    k32.OpenProcess.restype = wintypes.HANDLE
    k32.QueryFullProcessImageNameW.argtypes = [wintypes.HANDLE, wintypes.DWORD, wintypes.LPWSTR,
                                               ctypes.POINTER(wintypes.DWORD)]
    k32.CloseHandle.argtypes = [wintypes.HANDLE]
    handle = k32.OpenProcess(0x1000, False, pid)
    if not handle:
        return None
    try:
        buf, size = ctypes.create_unicode_buffer(1024), wintypes.DWORD(1024)
        return buf.value if k32.QueryFullProcessImageNameW(handle, 0, buf, ctypes.byref(size)) else None
    finally:
        k32.CloseHandle(handle)


def empty_working_set(pid):

    import ctypes
    from ctypes import wintypes
    k32 = ctypes.windll.kernel32
    k32.OpenProcess.restype = wintypes.HANDLE
    k32.K32EmptyWorkingSet.argtypes = [wintypes.HANDLE]
    k32.CloseHandle.argtypes = [wintypes.HANDLE]
    handle = k32.OpenProcess(0x0500, False, pid)  # PROCESS_QUERY_INFORMATION | PROCESS_SET_QUOTA
    if not handle:
        return False
    try:
        return bool(k32.K32EmptyWorkingSet(handle))
    finally:
        k32.CloseHandle(handle)


def trim_tree(root):

    return sum(1 for pid in descendants(proc_snapshot(), root) if empty_working_set(pid))


def webview_exes():

    import glob
    found = set()
    for base in (os.environ.get("ProgramFiles(x86)"), os.environ.get("ProgramFiles"), os.environ.get("LOCALAPPDATA")):
        if base:
            found.update(glob.glob(os.path.join(base, "Microsoft", "EdgeWebView", "Application", "*", "msedgewebview2.exe")))
    rows = proc_snapshot()
    for pid in descendants(rows, os.getpid()):
        if any(p == pid and exe.lower() == "msedgewebview2.exe" for p, _, exe in rows):
            path = exe_path(pid)
            if path:
                found.add(path)
    return sorted(found)


GPU_KEY = r"Software\Microsoft\DirectX\UserGpuPreferences"


def gpu_pref_get(path):

    import winreg
    try:
        with winreg.OpenKey(winreg.HKEY_CURRENT_USER, GPU_KEY) as key:
            data = winreg.QueryValueEx(key, path)[0]
    except OSError:
        return "auto"
    m = re.search(r"GpuPreference=(\d)", str(data))
    return {"1": "low", "2": "high"}.get(m.group(1) if m else "", "auto")


def gpu_pref_set(path, mode):

    import winreg
    if gpu_pref_get(path) == mode:
        return False
    with winreg.CreateKeyEx(winreg.HKEY_CURRENT_USER, GPU_KEY, 0, winreg.KEY_SET_VALUE) as key:
        if mode == "auto":
            try:
                winreg.DeleteValue(key, path)
            except OSError:
                pass
        else:
            winreg.SetValueEx(key, path, 0, winreg.REG_SZ, "GpuPreference=%d;" % (1 if mode == "low" else 2))
    return True


def reset_gpu_pref():

    for path in set(webview_exes()) | {sys.executable}:
        try:
            gpu_pref_set(path, "auto")
        except OSError:
            pass


def pdh_item_type():

    import ctypes
    from ctypes import wintypes

    class Value(ctypes.Union):
        _fields_ = [("l", ctypes.c_long), ("d", ctypes.c_double), ("q", ctypes.c_longlong), ("p", ctypes.c_void_p)]

    class Fmt(ctypes.Structure):
        _fields_ = [("status", wintypes.DWORD), ("v", Value)]

    class Item(ctypes.Structure):
        _fields_ = [("name", ctypes.c_wchar_p), ("fmt", Fmt)]

    return Item


def pdh_items(buf, count, item_type):

    import ctypes
    items = ctypes.cast(buf, ctypes.POINTER(item_type))
    return [(items[i].name, items[i].fmt.v.d) for i in range(count) if items[i].fmt.status in (0, 1)]


class Pdh:


    MORE_DATA = 0x800007D2

    def __init__(self, paths):
        import ctypes
        from ctypes import wintypes
        self.ct, self.Item, self.dll = ctypes, pdh_item_type(), ctypes.windll.pdh
        d, ptr = self.dll, ctypes.c_void_p
        d.PdhOpenQueryW.argtypes = [ctypes.c_wchar_p, ctypes.c_size_t, ctypes.POINTER(ptr)]
        d.PdhAddEnglishCounterW.argtypes = [ptr, ctypes.c_wchar_p, ctypes.c_size_t, ctypes.POINTER(ptr)]
        d.PdhCollectQueryData.argtypes = [ptr]
        d.PdhGetFormattedCounterArrayW.argtypes = [ptr, wintypes.DWORD, ctypes.POINTER(wintypes.DWORD),
                                                   ctypes.POINTER(wintypes.DWORD), ptr]
        d.PdhCloseQuery.argtypes = [ptr]
        self.query = ptr()
        if d.PdhOpenQueryW(None, 0, ctypes.byref(self.query)) != 0:
            raise OSError('could not open the performance counter')
        self.counters = {}
        for name, path in paths.items():
            handle = ptr()
            if d.PdhAddEnglishCounterW(self.query, path, 0, ctypes.byref(handle)) == 0:
                self.counters[name] = handle
        d.PdhCollectQueryData(self.query)

    def read(self):

        from ctypes import wintypes
        ct, d = self.ct, self.dll
        d.PdhCollectQueryData(self.query)
        out = {}
        for name, handle in self.counters.items():
            size, count = wintypes.DWORD(0), wintypes.DWORD(0)
            status = d.PdhGetFormattedCounterArrayW(handle, 0x200, ct.byref(size), ct.byref(count), None)  # 0x200 = double
            out[name] = []
            if status & 0xFFFFFFFF != self.MORE_DATA or not size.value:
                continue
            buf = ct.create_string_buffer(size.value)
            if d.PdhGetFormattedCounterArrayW(handle, 0x200, ct.byref(size), ct.byref(count), buf) == 0:
                out[name] = pdh_items(buf, count.value, self.Item)
        return out

    def close(self):
        self.dll.PdhCloseQuery(self.query)


VIRTUAL_NIC = re.compile(r"loopback|isatap|teredo|pseudo|virtual|vethernet|bluetooth|vmware|virtualbox|hyper-v|"
                         r"tap-windows|wintun|vpn", re.I)


def cpu_count():

    try:
        import ctypes
        count = ctypes.windll.kernel32.GetActiveProcessorCount(0xFFFF)  # ALL_PROCESSOR_GROUPS
        if count:
            return count
    except Exception:
        pass
    return os.cpu_count() or 1


def system_cpu_total():

    import ctypes
    from ctypes import wintypes
    k32 = ctypes.windll.kernel32
    k32.GetSystemTimes.argtypes = [ctypes.POINTER(wintypes.FILETIME)] * 3
    idle, kernel, user = (wintypes.FILETIME() for _ in range(3))
    if not k32.GetSystemTimes(ctypes.byref(idle), ctypes.byref(kernel), ctypes.byref(user)):
        raise OSError('GetSystemTimes failed')
    return sum((f.dwHighDateTime << 32 | f.dwLowDateTime) / 1e7 for f in (kernel, user))


def filetime_now():

    return int((time.time() + 11644473600) * 10_000_000)


def cpu_clocks():

    try:
        total = system_cpu_total()
    except Exception:
        total = None
    return filetime_now(), time.perf_counter(), total


Proc = namedtuple("Proc", "pid ppid created cpu private working")


@cache
def process_info_type():

    import ctypes

    class Name(ctypes.Structure):  # UNICODE_STRING
        _fields_ = [("length", ctypes.c_uint16), ("maximum", ctypes.c_uint16), ("buffer", ctypes.c_void_p)]

    class Info(ctypes.Structure):
        _fields_ = [("next", ctypes.c_uint32), ("threads", ctypes.c_uint32),
                    ("private", ctypes.c_int64),
                    ("faults", ctypes.c_uint32), ("peak_threads", ctypes.c_uint32), ("cycles", ctypes.c_uint64),
                    ("created", ctypes.c_int64), ("user", ctypes.c_int64), ("kernel", ctypes.c_int64),
                    ("name", Name), ("priority", ctypes.c_int32),
                    ("pid", ctypes.c_void_p), ("ppid", ctypes.c_void_p),
                    ("handles", ctypes.c_uint32), ("session", ctypes.c_uint32), ("key", ctypes.c_void_p),
                    ("peak_virtual", ctypes.c_size_t), ("virtual", ctypes.c_size_t), ("page_faults", ctypes.c_uint32),
                    ("peak_working", ctypes.c_size_t), ("working", ctypes.c_size_t)]

    return Info


def process_table():

    import ctypes
    info = process_info_type()
    nt = ctypes.windll.ntdll
    nt.NtQuerySystemInformation.argtypes = [ctypes.c_int, ctypes.c_void_p, ctypes.c_uint32, ctypes.POINTER(ctypes.c_uint32)]
    nt.NtQuerySystemInformation.restype = ctypes.c_int32
    size = 1 << 20
    for _ in range(10):
        buf, need = ctypes.create_string_buffer(size), ctypes.c_uint32(0)
        status = nt.NtQuerySystemInformation(5, buf, size, ctypes.byref(need))  # 5 = SystemProcessInformation
        if status >= 0:
            break
        if (status & 0xFFFFFFFF) != 0xC0000004:
            raise OSError('NtQuerySystemInformation failed with 0x%08X' % (status & 0xFFFFFFFF))
        size = max(size * 2, need.value + (1 << 16))
    else:
        raise OSError('NtQuerySystemInformation: buffer is too small')
    limit = min(size, need.value) if need.value else size
    base, offset, table = ctypes.addressof(buf), 0, {}
    while offset + ctypes.sizeof(info) <= limit:
        e = info.from_address(base + offset)
        pid = e.pid or 0
        table[pid] = Proc(pid, e.ppid or 0, e.created, (e.user + e.kernel) / 1e7, e.private, e.working)
        if not e.next:
            break
        offset += e.next
    return table


def process_table_basic(root=None):

    rows = proc_snapshot()
    if root is not None:
        wanted = descendants(rows, root)
        rows = [row for row in rows if row[0] in wanted]
    table = {}
    for pid, ppid, _ in rows:
        times = proc_times(pid)
        if times is not None:
            working = mem_bytes(pid) or 0
            table[pid] = Proc(pid, ppid, times[0], times[1], working, working)
    return table


def check_table(table, root):

    me = table.get(root)
    if me is None:
        raise ValueError('the process table does not contain Lite')
    times, working = proc_times(root), mem_bytes(root)
    if times is None or working is None:
        return
    if (abs(me.created - times[0]) > 10_000_000 or abs(me.cpu - times[1]) > 2.0
            or not 0.5 * working <= me.working <= 2 * working + (8 << 20)
            or not 0 <= me.private <= me.working * 1.1 + (1 << 20)):
        raise ValueError('process table totals do not match the per-process readings')


def table_reader(root):

    try:
        check_table(process_table(), root)
        return process_table
    except Exception:
        def read_lite_tree():
            return process_table_basic(root)
        read_lite_tree.exact = False
        return read_lite_tree


def tree_pids(table, root):

    kids = {}
    for p in table.values():
        kids.setdefault(p.ppid, []).append(p)
    out, todo = set(), [root]
    while todo:
        pid = todo.pop()
        if pid in out or pid not in table:
            continue
        out.add(pid)
        todo.extend(k.pid for k in kids.get(pid, []) if k.created >= table[pid].created)
    return out


class CpuMeter:


    def __init__(self, ncpu=None):
        self.ncpu, self.prev, self.last = ncpu or cpu_count(), {}, None

    def lap(self, procs, clocks):

        cur = {(pid, created): cpu for pid, (created, cpu) in procs.items()}
        prev, last, self.prev, self.last = self.prev, self.last, cur, clocks
        if last is None:
            return None, None
        used = {}
        for (pid, created), cpu in cur.items():
            if (pid, created) in prev:
                used[pid] = max(0.0, cpu - prev[(pid, created)])
            elif created >= last[0]:
                used[pid] = cpu
        _, wall, total = clocks
        if total is not None and last[2] is not None and total > last[2]:
            capacity = total - last[2]
        else:
            capacity = max(wall - last[1], 1e-6) * self.ncpu
        return used, capacity


def observe(meter, read, root):

    clocks = cpu_clocks()
    table = read()
    tree = {pid: table[pid] for pid in tree_pids(table, root)}
    used, capacity = meter.lap({pid: (p.created, p.cpu) for pid, p in tree.items()}, clocks)
    return tree, used, capacity


GPU_INSTANCE = re.compile(r"pid_(\d+)_(luid_0x[0-9a-f]+_0x[0-9a-f]+_phys_\d+_eng_\d+)", re.I)


def gpu_load(items, pids):

    if not items:
        return None
    engines = {}
    for name, value in items:
        m = GPU_INSTANCE.match(name)
        if m and int(m.group(1)) in pids:
            engines[m.group(2)] = engines.get(m.group(2), 0.0) + max(0.0, value)
    return min(100.0, max(engines.values(), default=0.0))


class Monitor:


    def __init__(self, root):
        self.root, self.meter, self.read = root, CpuMeter(), table_reader(root)
        self.exact = getattr(self.read, "exact", True)
        observe(self.meter, self.read, root)
        try:
            self.pdh = Pdh({"gpu": r"\GPU Engine(*)\Utilization Percentage",
                            "rx": r"\Network Interface(*)\Bytes Received/sec",
                            "tx": r"\Network Interface(*)\Bytes Sent/sec"})
        except Exception:
            self.pdh = None

    def sample(self):
        tree, used, capacity = observe(self.meter, self.read, self.root)
        cpu = None if used is None else min(100.0, sum(used.values()) / capacity * 100)
        out = {"cpu": cpu, "ram": sum(p.private for p in tree.values()), "procs": len(tree),
               "gpu": None, "rx": None, "tx": None, "exact": self.exact}
        if self.pdh:
            try:
                data = self.pdh.read()
                out["gpu"] = gpu_load(data.get("gpu", []), set(tree))
                for key in ("rx", "tx"):
                    items = data.get(key, [])
                    real = [v for n, v in items if not VIRTUAL_NIC.search(n)] or [v for n, v in items]
                    out[key] = sum(real) if items else None
            except Exception:

                self.close()
                self.pdh = None
        return out

    def close(self):
        if self.pdh:
            try:
                self.pdh.close()
            except Exception:
                pass


def fmt_rate(bps):
    if bps is None:
        return "—"
    if bps >= 1e6:
        return "%.1f MB/s" % (bps / 1e6)
    return "%d KB/s" % round(bps / 1e3) if bps >= 1e3 else "%d B/s" % round(bps)


def fmt_stats(s, tabs=None, extra=""):

    parts = ["CPU %s" % ("…" if s["cpu"] is None else "%.1f%%" % s["cpu"]),
             "RAM %s%d MB" % ("" if s.get("exact", True) else "≈ ", round(s["ram"] / 1048576)),
             "GPU %s" % ("—" if s["gpu"] is None else "%.0f%%" % s["gpu"]),
             'System network ↓ %s   ↑ %s' % (fmt_rate(s["rx"]), fmt_rate(s["tx"])),
             '%d processes' % s["procs"]]
    if tabs:
        parts.append("%d tab" % tabs)
    if extra:
        parts.append(extra)
    return "   ·   ".join(parts)


# --- Network speed test ---
def speed_test(base=SPEED_URL, down_bytes=25_000_000, up_bytes=8_000_000, seconds=10.0):

    import urllib.request
    headers = {"User-Agent": "Mozilla/5.0 Lite"}

    def get(url, **kw):
        return urllib.request.urlopen(urllib.request.Request(url, headers=headers, **kw), timeout=15)

    result, errors = {}, []
    try:
        times = []
        for _ in range(3):
            t = time.perf_counter()
            with get(base + "/__down?bytes=0") as r:
                r.read()
            times.append((time.perf_counter() - t) * 1000)
        result["ping"] = min(times)
    except Exception as err:
        errors.append("ping: %s" % err)
    try:
        t0, got = time.perf_counter(), 0
        with get("%s/__down?bytes=%d" % (base, down_bytes)) as r:
            while time.perf_counter() - t0 < seconds:
                chunk = r.read(65536)
                if not chunk:
                    break
                got += len(chunk)
        result["down"] = got * 8 / max(time.perf_counter() - t0, 1e-6) / 1e6
    except Exception as err:
        errors.append('download: %s' % err)
    try:
        t0 = time.perf_counter()
        with get(base + "/__up", data=bytes(up_bytes), method="POST") as r:
            r.read()
        result["up"] = up_bytes * 8 / max(time.perf_counter() - t0, 1e-6) / 1e6
    except Exception as err:
        errors.append('upload: %s' % err)
    if errors:
        result["error"] = "; ".join(errors)
    return result


def format_speed(r):
    def num(key, unit, digits=1):
        v = r.get(key)
        return "—" if v is None else "%.*f %s" % (digits, v, unit)
    text = 'Ping: %s\nDownload: %s\nUpload: %s' % (num("ping", "ms", 0), num("down", "Mbps"), num("up", "Mbps"))
    if r.get("error"):
        text += '\n\nError: %s' % r["error"]
    return text


# ======================================================================================================================
# 8b. RESOURCE MANAGEMENT (RAM, CPU, GPU)
# Defines resource-saving policies and Chromium flags. The Lite window calls these helpers.

#


# ======================================================================================================================


TabFact = namedtuple("TabFact", "uid idle awake shown pinned live blocked")


LIVE_HOSTS = ("messenger.com", "web.whatsapp.com", "web.telegram.org", "discord.com", "slack.com", "zalo.me", "chat.zalo.me",
              "teams.microsoft.com", "teams.live.com", "meet.google.com", "zoom.us", "mail.google.com", "outlook.live.com",
              "outlook.office.com", "outlook.office365.com", "music.youtube.com", "open.spotify.com", "soundcloud.com", "twitch.tv")


def is_live_host(host):

    host = (host or "").lower()
    return any(host == h or host.endswith("." + h) for h in LIVE_HOSTS)


def sleep_plan(facts, mode, load, limit=None):

    m = RES_MODES.get(mode) or RES_MODES[RES_DEFAULT]
    pool = sorted((f for f in facts if f.awake and not f.shown and not f.pinned and not f.blocked), key=lambda f: -f.idle)
    pressed = bool(m["pressure"]) and load is not None and load >= m["pressure"]
    critical = load is not None and load >= SLEEP_CRITICAL_LOAD
    surplus = max(0, len(pool) - m["max_awake"]) if m["max_awake"] else 0
    out = []
    for rank, f in enumerate(pool):
        guarded = m["protect_live"] and f.live
        due = bool(m["sleep_after"]) and f.idle >= m["sleep_after"] and not guarded
        due = due or (pressed and f.idle >= m["pressure_idle"] and (critical or not guarded))
        due = due or (rank < surplus and f.idle >= SLEEP_CAP_IDLE and not guarded)
        if due:
            out.append(f.uid)
    cap = limit if limit is not None else (SLEEP_PER_TICK_PRESSED if pressed else SLEEP_PER_TICK)
    return out[:cap]


def memory_load():

    try:
        if sys.platform == "win32":
            import ctypes

            class Status(ctypes.Structure):  # MEMORYSTATUSEX
                _fields_ = [("length", ctypes.c_uint32), ("load", ctypes.c_uint32), ("total", ctypes.c_uint64),
                            ("avail", ctypes.c_uint64), ("page_total", ctypes.c_uint64), ("page_avail", ctypes.c_uint64),
                            ("virt_total", ctypes.c_uint64), ("virt_avail", ctypes.c_uint64), ("ext", ctypes.c_uint64)]

            status = Status()
            status.length = ctypes.sizeof(status)
            return int(status.load) if ctypes.windll.kernel32.GlobalMemoryStatusEx(ctypes.byref(status)) else None
        with open("/proc/meminfo", encoding="ascii") as f:
            info = {line.split(":")[0]: int(line.split()[1]) for line in f if ":" in line and len(line.split()) > 1}
        total, avail = info["MemTotal"], info["MemAvailable"]
        return max(0, min(100, round(100 * (total - avail) / total))) if total else None
    except Exception:
        return None


def chromium_args(mode):

    m = RES_MODES.get(mode) or RES_MODES[RES_DEFAULT]
    args = list(m["flags"])
    if m["off_features"]:
        args.append("--disable-features=" + ",".join(m["off_features"]))
    return args


def fmt_minutes(seconds):
    return '%d seconds' % seconds if seconds < 60 else '%d minutes' % round(seconds / 60)


def res_summary(mode):

    m = RES_MODES[mode]
    low, away = m["levels"]
    levels = [s for s in (low, away) if s]
    up = lambda s: s[:1].upper() + s[1:]
    conds = []
    if m["pressure"]:
        conds.append('system memory usage is above %d%% (background tabs idle for at least %s)' % (m["pressure"], fmt_minutes(m["pressure_idle"])))
    if m["max_awake"]:
        conds.append('there are more than %d background tabs' % m["max_awake"])
    if m["sleep_after"]:
        tabs = 'Put background tabs to sleep after %s of inactivity' % fmt_minutes(m["sleep_after"])
        if conds:
            tabs += '; sleep sooner when ' + ' or '.join(conds)
    else:
        tabs = 'Do not put background tabs to sleep based on inactivity'
        if conds:
            tabs += '; only when ' + ' or '.join(conds) + ' before allowing it to sleep'
    tabs += '. Keep tabs awake while media is playing or text is being entered' + (', and online applications (chat, email, meetings, music)' if m["protect_live"] else "") + "."
    ram = []
    if any("mem" in s for s in levels):
        ram.append('lower WebView2 memory priority when the window is inactive so Windows can reclaim memory when needed')
    if m["own_after"]:
        ram.append('release Lite process memory after the window has been minimized for %s' % fmt_minutes(m["own_after"]))
    if m["trim_after"]:
        ram.append('trim WebView2 memory once after the window has been minimized for %s%s' % (
            fmt_minutes(m["trim_after"]), ' (when system memory usage exceeds %d%%)' % m["trim_load"] if m["trim_load"] else ""))
    if not ram:
        ram.append('do not trim memory or lower memory priority')
    ram.append('do not keep the back/forward cache' if "--disable-back-forward-cache" in m["flags"]
               else 'keep the back/forward cache (instant navigation)')
    cpu = []
    if any("prio" in s or "eco" in s for s in levels):
        cpu.append('lower CPU priority when the window is inactive or minimized (unless media is playing)')
    elif "--disable-backgrounding-occluded-windows" in m["flags"]:
        cpu.append('do not lower CPU priority; keep full speed when occluded (useful for screen recording)')
    else:
        cpu.append('use WebView2 built-in efficiency features')
    cpu.append('pause the resource monitor while minimized')
    if "--force-prefers-reduced-motion" in m["flags"]:
        cpu.append('reduce page animations')
    gpu = []
    if any("gpu" in s for s in levels):
        gpu.append('lower GPU priority when %s' % ('window is inactive or minimized' if low and "gpu" in low else 'the window is minimized'))
    else:
        gpu.append('keep normal GPU priority and animations')
    if "--disable-smooth-scrolling" in m["flags"]:
        gpu.append('disable smooth scrolling')
    return [('Background tab', tabs), ("RAM", up("; ".join(ram)) + "."), ("CPU", up("; ".join(cpu)) + "."), ("GPU", up("; ".join(gpu)) + ".")]


def clear_python_memory():

    import urllib.parse
    gc.collect()
    for fn in (getattr(urllib.parse, "clear_cache", None), re.purge):
        try:
            if fn is not None:
                fn()
        except Exception:
            pass


# --- WebView2 process priority management (Windows) ---
PRIO_CLASSES = {"idle": 0x40, "below": 0x4000, "normal": 0x20}
PROC_RIGHTS = 0x0200 | 0x1000  # PROCESS_SET_INFORMATION | PROCESS_QUERY_LIMITED_INFORMATION
GPU_NORMAL = 2  # D3DKMT_SCHEDULINGPRIORITYCLASS_NORMAL


@cache
def proc_api():

    if sys.platform != "win32":
        return None
    import ctypes
    from ctypes import wintypes
    k = ctypes.WinDLL("kernel32", use_last_error=True)
    k.OpenProcess.argtypes, k.OpenProcess.restype = [wintypes.DWORD, wintypes.BOOL, wintypes.DWORD], wintypes.HANDLE
    k.CloseHandle.argtypes, k.CloseHandle.restype = [wintypes.HANDLE], wintypes.BOOL
    k.GetPriorityClass.argtypes, k.GetPriorityClass.restype = [wintypes.HANDLE], wintypes.DWORD
    k.SetPriorityClass.argtypes, k.SetPriorityClass.restype = [wintypes.HANDLE, wintypes.DWORD], wintypes.BOOL
    api = {"open": k.OpenProcess, "close": k.CloseHandle, "get_prio": k.GetPriorityClass, "set_prio": k.SetPriorityClass}
    for name, key in (("GetProcessInformation", "get_info"), ("SetProcessInformation", "set_info")):
        fn = getattr(k, name, None)
        if fn is not None:
            fn.argtypes, fn.restype = [wintypes.HANDLE, ctypes.c_int, ctypes.c_void_p, wintypes.DWORD], wintypes.BOOL
        api[key] = fn
    try:
        fn = ctypes.WinDLL("gdi32").D3DKMTSetProcessSchedulingPriorityClass
        fn.argtypes, fn.restype = [wintypes.HANDLE, ctypes.c_int], ctypes.c_long
        api["gpu"] = fn
    except (OSError, AttributeError):
        api["gpu"] = None
    return api


@cache
def power_state_type():
    import ctypes

    class PowerState(ctypes.Structure):  # PROCESS_POWER_THROTTLING_STATE
        _fields_ = [("version", ctypes.c_uint32), ("control", ctypes.c_uint32), ("state", ctypes.c_uint32)]

    return PowerState


def proc_state_get(pid):

    api = proc_api()
    handle = api["open"](PROC_RIGHTS, False, pid) if api else None
    if not handle:
        return {}
    try:
        import ctypes
        out = {"prio": api["get_prio"](handle) or None, "mem": None, "eco": None}
        get = api["get_info"]
        if get is not None:
            mem = ctypes.c_uint32(0)
            if get(handle, 0, ctypes.byref(mem), 4):  # ProcessMemoryPriority
                out["mem"] = mem.value
            power = power_state_type()()
            power.version = 1
            if get(handle, 4, ctypes.byref(power), ctypes.sizeof(power)):  # ProcessPowerThrottling
                out["eco"] = (power.control, power.state)
        return out
    except Exception:
        return {}
    finally:
        api["close"](handle)


def proc_set(api, handle, key, value):

    import ctypes
    try:
        if key == "prio":
            return bool(api["set_prio"](handle, PRIO_CLASSES[value] if isinstance(value, str) else int(value)))
        if key == "gpu":
            return api["gpu"] is not None and api["gpu"](handle, int(value)) == 0
        setter = api["set_info"]
        if setter is None:
            return False
        if key == "mem":
            mem = ctypes.c_uint32(int(value))
            return bool(setter(handle, 0, ctypes.byref(mem), 4))
        if key == "eco":
            control, state = value if isinstance(value, tuple) else (1, 1 if value else 0)  # 1 = PROCESS_POWER_THROTTLING_EXECUTION_SPEED
            power = power_state_type()()
            power.version, power.control, power.state = 1, control, state
            return bool(setter(handle, 4, ctypes.byref(power), ctypes.sizeof(power)))
    except Exception:
        pass
    return False


def proc_apply(pid, want, saved):

    api = proc_api()
    handle = api["open"](PROC_RIGHTS, False, pid) if api else None
    if not handle:
        return False
    touched = saved.setdefault("touched", set())
    try:
        for key in ("prio", "mem", "eco", "gpu"):
            target = want.get(key)
            if target is not None:
                proc_set(api, handle, key, target)
                touched.add(key)
            elif key in touched:
                original = GPU_NORMAL if key == "gpu" else saved.get(key)
                if original is not None:
                    proc_set(api, handle, key, original)
                touched.discard(key)
        return True
    finally:
        api["close"](handle)


class Governor:


    def __init__(self, root=None):
        self.root = root or os.getpid()
        self.saved = {}
        self.lock = threading.Lock()

    def scan(self):

        rows = proc_snapshot()
        mine = descendants(rows, self.root)
        out = []
        for pid, _ppid, exe in rows:
            if pid in mine and pid != self.root and str(exe).lower() == WEBVIEW_EXE:
                times = proc_times(pid)
                if times:
                    out.append((pid, times[0]))
        return out

    def apply(self, want):

        with self.lock:
            procs = self.scan()
            alive = set(procs)
            for key in procs:
                if want:
                    state = self.saved.get(key)
                    if state is None:
                        state = self.saved[key] = proc_state_get(key[0])
                    proc_apply(key[0], want, state)
                else:
                    state = self.saved.pop(key, None)
                    if state:
                        proc_apply(key[0], {}, state)
            for key in [k for k in self.saved if k not in alive]:
                del self.saved[key]
            return len(procs)


# ======================================================================================================================
# 9. BUILT-IN PAGES: NEW TAB AND HISTORY

# ======================================================================================================================

# --- Wallpaper ---
WALL_TYPES = {".jpg": "image/jpeg", ".jpeg": "image/jpeg", ".png": "image/png", ".gif": "image/gif",
              ".webp": "image/webp", ".bmp": "image/bmp"}
WALL_MAX = 600_000

NEWTAB_MAX = 1_000_000
PAGE_GRACE = 5.0
PAGE_WAIT_MS = 4000
WALL_INPUT_MAX = 32 * 1024 * 1024


def looks_like_image(data):

    return (data[:3] == b"\xff\xd8\xff" or data[:8] == b"\x89PNG\r\n\x1a\n" or data[:4] == b"GIF8"
            or (data[:4] == b"RIFF" and data[8:12] == b"WEBP") or data[:2] == b"BM")


def prepare_wallpaper(path):

    path = Path(path)
    ext = path.suffix.lower()
    try:
        size = path.stat().st_size
        if not path.is_file() or size <= 0 or size > WALL_INPUT_MAX:
            raise ValueError('The image must be a regular, non-empty file no larger than %s.' % fmt_size(WALL_INPUT_MAX))
        data = path.read_bytes()
        if len(data) > WALL_INPUT_MAX:
            raise ValueError('The image exceeds the allowed size.')
    except OSError as err:
        raise ValueError('Could not read file: %s' % err)
    if ext in WALL_TYPES and len(data) <= WALL_MAX:
        if not looks_like_image(data):
            raise ValueError('This file is not a valid image or is corrupted.')
        return ext, data
    nolog = wx.LogNull()
    img = wx.Image(str(path))
    del nolog
    if not img.IsOk():
        raise ValueError('Could not read this image. Try a JPG or PNG file.')
    w, h = img.GetWidth(), img.GetHeight()
    if w <= 0 or h <= 0 or w * h > 40_000_000:
        raise ValueError('Image dimensions are too large (maximum 40 million pixels).')
    scale = min(1.0, 1920 / w, 1200 / h)
    if scale < 1:
        img.Rescale(max(1, int(w * scale)), max(1, int(h * scale)), wx.IMAGE_QUALITY_HIGH)
    tmp = APP / "wallpaper.tmp.jpg"
    try:
        APP.mkdir(parents=True, exist_ok=True)
        for quality in (88, 75, 60, 45):
            img.SetOption(wx.IMAGE_OPTION_QUALITY, quality)
            if not img.SaveFile(str(tmp), wx.BITMAP_TYPE_JPEG):
                raise ValueError('Could not compress this image.')
            data = tmp.read_bytes()
            if len(data) <= WALL_MAX:
                return ".jpg", data
            img.Rescale(max(1, int(img.GetWidth() * 0.8)), max(1, int(img.GetHeight() * 0.8)), wx.IMAGE_QUALITY_HIGH)
    except OSError as err:
        raise ValueError('Could not process image: %s' % err)
    finally:
        try:
            tmp.unlink()
        except OSError:
            pass
    raise ValueError('The image is too large to resize. Choose a smaller image.')


# --- Identify Lite internal pages by their data: URL ---


LITE_PAGE_RE = re.compile(r'\s*<!doctype html><meta charset="utf-8"><meta name="lite-page" content="(newtab|history)">', re.I)
LITE_PAGE_URL_MAX = 8 * 1024 * 1024


def lite_page_kind(url):

    if not isinstance(url, str) or url[:5].lower() != "data:" or len(url) > LITE_PAGE_URL_MAX:
        return ""
    comma = url.find(",", 5, 256)
    if comma < 0:
        return ""
    kinds = [x.strip().lower() for x in url[5:comma].split(";")]
    if kinds[0] != "text/html":
        return ""
    body = url[comma + 1:comma + 1025]
    try:
        if "base64" in kinds[1:]:
            part = body[:512]
            raw = base64.b64decode(part[:len(part) // 4 * 4], validate=True)
            text = raw.decode("utf-16-le" if raw[1:2] == b"\0" else "utf-8", "ignore")
        else:
            text = unquote(body)
    except ValueError:
        return ""
    found = LITE_PAGE_RE.match(text.lstrip("\ufeff"))
    return found.group(1).lower() if found else ""


# --- New Tab page: most-visited and recently visited sites ---
SUGGEST_COUNTS = (4, 6, 8, 12)
HALF_LIFE = 14

NEWTAB_PAGE = Template("""<!doctype html><meta charset="utf-8"><meta name="lite-page" content="newtab"><title>New Tab</title>
<style>
*{box-sizing:border-box}
:root{scrollbar-color:$scroll_thumb $scroll_track;scrollbar-width:thin}
*::-webkit-scrollbar{width:12px;height:12px}
*::-webkit-scrollbar-track{background:$scroll_track}
*::-webkit-scrollbar-thumb{background:$scroll_thumb;border:3px solid $scroll_track;border-radius:999px}
*::-webkit-scrollbar-thumb:hover{background:$scroll_hover}
*::-webkit-scrollbar-corner{background:$scroll_track}
html,body{width:100%;min-height:100%;margin:0;padding:0;border:0;outline:0}
html{overflow-x:hidden}
body{min-height:100vh;overflow-x:hidden;background:$bg;color:$fg;font:15px/1.4 system-ui,'Segoe UI',sans-serif}
.wall,.dim{position:fixed;inset:0}
.wall{background:$wall;filter:blur(${blur}px);transform:scale(1.06)}
.dim{background:rgba(0,0,0,$dim)}
main{position:relative;max-width:920px;margin:0 auto;padding:7vh 20px 48px}
h2{margin:30px 4px 10px;font-size:13px;font-weight:600;color:$muted;text-shadow:$shadow}
.g{display:grid;grid-template-columns:repeat(auto-fill,minmax(112px,1fr));gap:10px}
.g a{display:flex;flex-direction:column;align-items:center;gap:8px;min-width:0;padding:14px 8px;border-radius:12px;background:$tile;color:inherit;text-decoration:none;$glass}
.g a:hover,.l a:hover{background:$hover}
.fav{display:block;flex:none;object-fit:contain}
.g .fav{width:44px;height:44px;border-radius:50%}
.g i.fav{display:grid;place-items:center;color:#fff;font:600 20px system-ui,'Segoe UI',sans-serif}
.g span{max-width:100%;overflow:hidden;text-overflow:ellipsis;white-space:nowrap;font-size:13px}
.l{display:grid;gap:4px}
.l a{display:flex;align-items:center;justify-content:space-between;gap:16px;padding:10px 12px;border-radius:10px;background:$tile;color:inherit;text-decoration:none;$glass}
.l .fav{width:22px;height:22px;border-radius:5px}
.l i.fav{display:grid;place-items:center;color:#fff;font:600 11px system-ui,'Segoe UI',sans-serif}
.l b{flex:1;min-width:0;overflow:hidden;text-overflow:ellipsis;white-space:nowrap;font-weight:500}
.l small{color:$muted;white-space:nowrap;text-shadow:$shadow}
p{color:$muted;text-shadow:$shadow}
</style>
$layers<main>$body</main>""")


def top_sites(items, now, n):

    score, last = {}, {}
    for h in items:
        try:
            parts = urlsplit(h["url"])
            host = (parts.hostname or "").lower()
        except ValueError:
            continue
        if parts.scheme not in ("http", "https") or not host:
            continue
        host = host.removeprefix("www.")
        score[host] = score.get(host, 0.0) + 0.5 ** (max(0, now - h["t"]) / 86400 / HALF_LIFE)
        if host not in last or h["t"] > last[host][0]:
            last[host] = (h["t"], "%s://%s/" % (parts.scheme, parts.netloc.rsplit("@", 1)[-1]))
    ranked = sorted(score, key=lambda x: (-score[x], -last[x][0], x))
    return [(host, last[host][1]) for host in ranked[:n]]


def recent_pages(items, n):

    seen, out = set(), []
    for h in items:
        url = h["url"].split("#", 1)[0]
        if not url.startswith(WEB) or url in seen:
            continue
        seen.add(url)
        out.append(dict(h, url=url))
        if len(out) >= n:
            break
    return out


def bookmark_sites(marks, n):

    seen, out = set(), []
    for item in marks if isinstance(marks, (list, tuple)) else ():
        if not isinstance(item, dict):
            continue
        url = item.get("url", "")
        wp = web_parts(url)
        if not wp:
            continue
        host = wp[1]
        if host in seen:
            continue
        seen.add(host)
        out.append((host, url, str(item.get("title") or host)))
        if len(out) >= max(0, n):
            break
    return out


def tile_hue(host):

    h = 0
    for ch in host:
        h = (h * 31 + ord(ch)) % 360
    return h


def tile_color(host):

    return "hsl(%d,45%%,42%%)" % tile_hue(host)


def tile_colour(host):

    r, g, b = colorsys.hls_to_rgb(tile_hue(host) / 360, 0.42, 0.45)  # CSS hsl(h, 45%, 42%) = HLS (h, 0.42, 0.45)
    return wx.Colour(round(r * 255), round(g * 255), round(b * 255))


def newtab_page(items, p, wall, dim, blur, suggest, n, history_on, now=None, icons=None, bookmarks=None):

    now = time.time() if now is None else now
    esc, body, icons = html.escape, [], icons or {}

    def site_icon(host):
        data = icons.get(host)
        if isinstance(data, str) and data and re.fullmatch(r"[A-Za-z0-9+/=]+", data):
            return '<img class="fav" data-host="%s" src="data:image/png;base64,%s" alt="">' % (esc(host, quote=True), data)
        return '<i class="fav" data-host="%s" style="background:%s">%s</i>' % (
            esc(host, quote=True), tile_color(host), esc(host[:1].upper()))

    if suggest:
        sites = top_sites(items, now, n) if history_on else []
        pages = recent_pages(items, n) if history_on else []
        if sites:
            body.append('<h2>Most visited</h2><div class="g">')
            for host, url in sites:
                body.append('<a href="%s" title="%s">%s<span>%s</span></a>'
                            % (esc(url, quote=True), esc(host, quote=True), site_icon(host), esc(host)))
            body.append("</div>")
        if pages:
            body.append('<h2>Recently visited</h2><div class="l">')
            for h in pages:
                host = host_name(h["url"]) or (urlsplit(h["url"]).hostname or "")
                body.append('<a href="%s">%s<b>%s</b><small>%s</small></a>'
                            % (esc(h["url"], quote=True), site_icon(host), esc(h["title"] or h["url"]), esc(host)))
            body.append("</div>")
        if not sites and not pages:
            saved = bookmark_sites(bookmarks or (), n)
            if saved:
                body.append('<h2>Bookmark</h2><div class="g">')
                for host, url, title in saved:
                    body.append('<a href="%s" title="%s">%s<span>%s</span></a>'
                                % (esc(url, quote=True), esc(title, quote=True), site_icon(host), esc(title)))
                body.append("</div>")
                if not history_on:
                    body.append("<p>History is disabled; the tiles above show your saved bookmarks.</p>")
            elif not history_on:
                body.append("<p>History is disabled, so Lite cannot show your most-visited or recently visited sites. Enable History or add bookmarks to create shortcuts.</p>")
            else:
                body.append("<p>Your most-visited and recently visited sites will appear here after browsing history is available.</p>")
    if wall:
        wall_css = wall.replace('"', '%22').replace("'", "%27").replace(")", "%29")
        look = {
            "bg": p["bg"], "fg": "#ffffff", "muted": "rgba(255,255,255,.78)", "tile": "rgba(0,0,0,.34)",
            "hover": "rgba(255,255,255,.22)", "wall": 'url("%s") center/cover no-repeat' % wall_css,
            "shadow": "0 1px 3px rgba(0,0,0,.55)", "glass": "backdrop-filter:blur(12px)",
            "scroll_track": p["scroll_track"], "scroll_thumb": p["scroll_thumb"], "scroll_hover": p["scroll_hover"],
            "layers": '<div class="wall"></div><div class="dim"></div>',
        }
    else:
        look = {
            "bg": p["bg"], "fg": p["fg"], "muted": p["muted"], "tile": p["field"], "hover": p["hover"],
            "wall": "none", "shadow": "none", "glass": "",
            "scroll_track": p["scroll_track"], "scroll_thumb": p["scroll_thumb"], "scroll_hover": p["scroll_hover"],
            "layers": "",
        }
    return NEWTAB_PAGE.substitute(blur=blur, dim=round(dim / 100, 2), body="".join(body), **look)


# --- History page ---
HISTORY_PAGE = Template("""<!doctype html><meta charset="utf-8"><meta name="lite-page" content="history"><title>History</title>
<style>
:root{scrollbar-color:$scroll_thumb $scroll_track;scrollbar-width:thin}
*::-webkit-scrollbar{width:12px;height:12px}
*::-webkit-scrollbar-track{background:$scroll_track}
*::-webkit-scrollbar-thumb{background:$scroll_thumb;border:3px solid $scroll_track;border-radius:999px}
*::-webkit-scrollbar-thumb:hover{background:$scroll_hover}
*::-webkit-scrollbar-corner{background:$scroll_track}
body{margin:0;background:$bg;color:$fg;font:15px/1.4 system-ui,'Segoe UI',sans-serif}
main{max-width:720px;margin:0 auto;padding:24px 16px}
input{width:100%;box-sizing:border-box;padding:12px 14px;border:0;border-radius:10px;background:$field;color:$fg;font:inherit;outline:none}
h2{margin:28px 0 6px;font-size:13px;font-weight:600;color:$muted}
a{display:flex;justify-content:space-between;gap:16px;padding:10px 12px;border-radius:8px;color:inherit;text-decoration:none}
a:hover{background:$hover}
b{min-width:0;overflow:hidden;text-overflow:ellipsis;white-space:nowrap;font-weight:500}
small{color:$muted;white-space:nowrap}
.n{color:$muted}
[hidden]{display:none!important}
</style>
<main><input id="q" placeholder="Search history" autofocus>$body</main>
<script>
const f=s=>s.toLowerCase().normalize('NFD').replace(/[\\u0300-\\u036f]/g,'').replace(/đ/g,'d');
q.oninput=()=>{const v=f(q.value);
document.querySelectorAll('a').forEach(a=>a.hidden=!(a._t||(a._t=f(a.textContent))).includes(v));
document.querySelectorAll('section').forEach(s=>s.hidden=!s.querySelector('a:not([hidden])'))}
</script>""")


def history_page(items, p, enabled):

    today = date.today()

    def day_name(d):
        if d == today:
            return "Today"
        return "Yesterday" if d == today - timedelta(days=1) else d.strftime("%d/%m/%Y")

    out, cur = [], None
    for h in items:
        ts = datetime.fromtimestamp(h["t"])
        if ts.date() != cur:
            if cur is not None:
                out.append("</section>")
            cur = ts.date()
            out.append("<section><h2>%s</h2>" % day_name(cur))
        host = urlsplit(h["url"]).hostname or ""
        out.append('<a href="%s"><b>%s</b><small>%s · %s</small></a>' % (
            html.escape(h["url"]), html.escape(h["title"] or h["url"]), html.escape(host), ts.strftime("%H:%M")))
    if cur is not None:
        out.append("</section>")
    if not items:
        out.append('<p class="n">No history yet.</p>')
    if not enabled:
        out.insert(0, '<p class="n">History is disabled (enable it in Settings).</p>')
    return HISTORY_PAGE.substitute(body="".join(out), **{k: p[k] for k in (
        "bg", "fg", "field", "muted", "hover", "scroll_track", "scroll_thumb", "scroll_hover")})


# ======================================================================================================================
# 10. ADDRESS-BAR SUGGESTIONS

# ======================================================================================================================

ADDR_ROWS = 7
ADDR_PER_SITE = 3
BOOKMARK_BOOST = 2.0


def query_terms(text):

    q = re.sub(r"^[a-z][a-z0-9+.-]*://", "", text.strip(), flags=re.I)
    if q[:4].lower() == "www.":
        q = q[4:]
    return fold(q).split()


def classify(url):

    url = url.split("#", 1)[0]
    if url.startswith(SEARCH):
        query = " ".join(unquote_plus(url[len(SEARCH):].split("&", 1)[0]).split())
        if query:
            return "q:" + fold(query), "search", query, SEARCH + quote_plus(query)
    return url.rstrip("/"), "page", "", url


def candidates(history, marks, now):

    pages, sites = {}, {}

    def add(url, title, t=None, weight=0.0):
        if not isinstance(url, str):
            return None
        wp = web_parts(url)
        if wp is None:
            return None
        parts, host = wp
        key, kind, query, canon = classify(url)
        e = pages.get(key)
        if e is None:
            fill = query if query and to_url(query) == canon else canon
            where = "" if kind == "search" else fold(host + unescape_url(urlsplit(canon).path or "/"))
            title_text = query if (kind == "search" and query) else (" ".join(unicodedata.normalize("NFC", str(title)).split()) if title else "")
            e = pages[key] = {
                "kind": kind, "key": key, "url": canon, "fill": fill, "host": host, "title": title_text,
                "where": where, "folded_title": fold(title_text), "score": 0.0, "last": 0, "star": False, "hist": False,
            }
        elif title and not e["title"]:
            title_text = " ".join(unicodedata.normalize("NFC", str(title)).split())
            e["title"] = title_text
            e["folded_title"] = fold(title_text)
        if t is not None:
            e["hist"] = True
            e["score"] += weight
            e["last"] = max(e["last"], t)
            site = sites.setdefault(host, {"score": 0.0, "last": -1, "home": "", "keys": set()})
            site["score"] += weight
            site["keys"].add(key)
            if t > site["last"]:
                site["last"] = t
                site["home"] = "%s://%s/" % (parts.scheme, parts.netloc.rsplit("@", 1)[-1])
        return e

    for h in history:
        t = h.get("t", 0)
        add(h.get("url"), h.get("title"), t, 0.5 ** (max(0, now - t) / 86400 / HALF_LIFE))
    for host, site in sites.items():
        key = site["home"].rstrip("/")
        e = pages.get(key)
        if e is None:
            if len(site["keys"]) < 2:
                continue
            e = pages[key] = {
                "kind": "site", "key": key, "url": site["home"], "fill": site["home"], "host": host, "title": "",
                "where": fold(host + "/"), "folded_title": "", "score": 0.0, "last": site["last"], "star": False, "hist": True,
            }
        e["score"] = max(e["score"], site["score"])
    for b in marks:
        e = add(b.get("url"), b.get("title"))
        if e is not None:
            e["star"] = True
    for e in pages.values():
        if e["star"]:
            e["score"] += BOOKMARK_BOOST
    return list(pages.values())


def word_hit(s, t):

    i, best = s.find(t), 0
    while i >= 0:
        if i == 0 or not s[i - 1].isalnum():
            return 2
        best = 1
        i = s.find(t, i + 1)
    return best


URL_GAIN = (0.0, 0.4, 2.0)
TITLE_GAIN = (0.0, 0.5, 3.0)


def match_weight(terms, where, title):

    if not terms:
        return 1.0
    total = 0.0
    for t in terms:
        w = 4.0 if where.startswith(t) else max(URL_GAIN[word_hit(where, t)], TITLE_GAIN[word_hit(title, t)])
        if not w:
            return 0.0
        total += w
    return total / len(terms)


def address_suggestions(history, marks, text, now, n=ADDR_ROWS):

    terms = query_terms(text)
    ranked = []
    for e in candidates(history, marks, now):
        w = match_weight(terms, e["where"], e.get("folded_title", fold(e["title"])))
        if w:
            ranked.append((e["score"] * w, e))
    ranked.sort(key=lambda r: (-r[0], -r[1]["last"], r[1]["url"]))
    out, used = [], {}
    for _rank, e in ranked:
        group = "\0search" if e["kind"] == "search" else e["host"]
        if used.get(group, 0) >= ADDR_PER_SITE:
            continue
        used[group] = used.get(group, 0) + 1
        out.append(e)
        if len(out) >= n:
            break
    return out


def match_runs(text, terms):

    if not text:
        return []
    folded, hit = fold(text), [False] * len(text)
    for t in terms:
        i = folded.find(t)
        while t and i >= 0:
            hit[i:i + len(t)] = [True] * len(t)
            i = folded.find(t, i + len(t))
    runs, start = [], 0
    for k in range(1, len(text) + 1):
        if k == len(text) or hit[k] != hit[start]:
            runs.append((text[start:k], hit[start]))
            start = k
    return runs


# ======================================================================================================================
# 11. FAVICONS

# ======================================================================================================================


FAVICON_SIDE = 32
FAVICON_KEEP = 48
FAVICON_DIP = 16
FAVICON_MAX = 512 * 1024
FAVICON_REDIRECTS = 4


FAVICON_CROSS_ORIGIN = {}
FAVICON_RETRY = 600
FAVICON_CACHE = 80
PURE_PIXELS = 200 * 200
FAVICON_PIXELS = 2048 * 2048
FAVICON_SIDE_MAX = 4096
FAVICON_SVG_MAX = 64 * 1024
FAVICON_HEADER_STEPS = 4096
FAVICON_WX_KINDS = ("png", "gif", "jpeg", "bmp")
FAVICON_DECODE_LOCK = threading.Lock()
BG_TOL = 36
PNG_SIG = b"\x89PNG\r\n\x1a\n"
FAVICON_WORKERS = 3
FAVICON_GATE = threading.Semaphore(FAVICON_WORKERS)
FAVICON_QUEUE = 24
FAVICON_MSG_MAX = 512 * 1024
FAVICON_MSG_GAP = 1.0
FAVICON_JOB_BUDGET = 20.0
FAVICON_DATA_MAX = 128 * 1024
FAVICON_ACCEPT = "image/png,image/x-icon,image/vnd.microsoft.icon,image/svg+xml,image/gif,image/jpeg;q=0.9,*/*;q=0.1"
LUM_BINS = 16
SRGB_LINEAR = [(c / 255 / 12.92 if c / 255 <= 0.03928 else ((c / 255 + 0.055) / 1.055) ** 2.4) for c in range(256)]


Favicon = namedtuple("Favicon", "w h plain clear lums")


def favicon_kind(data):

    if not data:
        return None
    if data[:8] == PNG_SIG:
        return "png"
    if data[:4] in (b"\0\0\1\0", b"\0\0\2\0"):
        return "ico"
    if data[:4] == b"GIF8":
        return "gif"
    if data[:3] == b"\xff\xd8\xff":
        return "jpeg"
    if data[:2] == b"BM":
        return "bmp"
    head = data[:4096].lstrip(b"\xef\xbb\xbf \t\r\n").lower()
    if head.startswith(b"<svg") or (head.startswith((b"<?xml", b"<!--", b"<!doctype svg")) and b"<svg" in head):
        return "svg"
    return None


def png_size(data):

    if len(data) >= 24 and data[8:16] == b"\0\0\0\rIHDR":
        return struct.unpack(">II", data[16:24])
    return None


def jpeg_size(data):

    pos = 2
    for _ in range(FAVICON_HEADER_STEPS):
        if pos + 4 > len(data) or data[pos] != 0xFF:
            return None
        mark = data[pos + 1]
        if mark == 0xFF:
            pos += 1
        elif mark == 0x01 or 0xD0 <= mark <= 0xD8:
            pos += 2
        elif mark in (0x00, 0xD9, 0xDA):
            return None
        else:
            length = data[pos + 2] << 8 | data[pos + 3]
            if length < 2:
                return None
            if 0xC0 <= mark <= 0xCF and mark not in (0xC4, 0xC8, 0xCC):
                height, width = struct.unpack(">HH", data[pos + 5:pos + 9])
                return width, height
            pos += 2 + length
    return None


def gif_size(data):

    if len(data) < 13 or data[:6] not in (b"GIF87a", b"GIF89a"):
        return None
    w, h, flags = struct.unpack("<HHB", data[6:11])
    pos, total = 13 + (3 << ((flags & 7) + 1) if flags & 0x80 else 0), w * h
    for _ in range(FAVICON_HEADER_STEPS):
        if pos >= len(data) or data[pos] == 0x3B:
            return w, h, total
        if data[pos] == 0x2C:
            fw, fh, flags = struct.unpack("<HHB", data[pos + 5:pos + 10])
            pos += 11 + (3 << ((flags & 7) + 1) if flags & 0x80 else 0)
            w, h, total = max(w, fw), max(h, fh), total + fw * fh
        elif data[pos] == 0x21:
            pos += 2
        else:
            return None
        while pos < len(data) and data[pos]:
            pos += data[pos] + 1
        pos += 1
    return None


def bmp_size(data):

    if len(data) < 26 or data[:2] != b"BM":
        return None
    head = struct.unpack("<I", data[14:18])[0]
    if head == 12:
        return struct.unpack("<HH", data[18:22])
    if head in (16, 64) or head >= 40:
        w, h = struct.unpack("<ii", data[18:26])
        return abs(w), abs(h)
    return None


SVG_NUMBER = rb"[+-]?(?:\d+(?:\.\d*)?|\.\d+)(?:[eE][+-]?\d+)?"
SVG_UNITS = {b"": 1.0, b"px": 1.0, b"pt": 4 / 3, b"pc": 16.0, b"mm": 96 / 25.4, b"cm": 96 / 2.54, b"in": 96.0}


def svg_length(text):

    m = re.fullmatch(rb"\s*(" + SVG_NUMBER + rb")(px|pt|pc|mm|cm|in)?\s*", text, re.I) if len(text) <= 64 else None
    return float(m.group(1)) * SVG_UNITS[(m.group(2) or b"").lower()] if m else None


def svg_size(data):

    head, parts, pos = data[:4096], [], 0
    while True:
        start = head.find(b"<!--", pos)
        end = head.find(b"-->", start + 4) if start >= 0 else -1
        if end < 0:
            break
        parts.append(head[pos:start])
        pos = end + 3
    head = b"".join(parts) + head[pos:]
    tag = re.search(rb"<svg\b([^>]*)", head, re.I)
    if not tag:
        return None

    attrs = {k.lower(): v for k, _quote, v in re.findall(rb"""(?<![\w:.-])([\w:.-]+)\s*=\s*(["'])(.*?)\2""", tag.group(1), re.S)}
    box = [float(n) for n in re.findall(SVG_NUMBER, attrs.get(b"viewbox", b""))]
    w, h = svg_length(attrs.get(b"width", b"")), svg_length(attrs.get(b"height", b""))
    if len(box) == 4:
        w, h = (box[2] if w is None else w), (box[3] if h is None else h)
    return (w, h) if w is not None and h is not None else None


def favicon_size(data, kind):

    try:
        if kind == "gif":
            return gif_size(data)
        size = {"png": png_size, "jpeg": jpeg_size, "bmp": bmp_size, "svg": svg_size}[kind](data)
        return (size[0], size[1], size[0] * size[1]) if size else None
    except Exception:
        return None


def favicon_safe(data, kind):

    if not data or len(data) > FAVICON_MAX:
        return False
    if kind == "ico":
        return True
    if kind == "svg" and len(data) > FAVICON_SVG_MAX:
        return False
    size = favicon_size(data, kind)
    if size is None:
        return kind == "svg"
    w, h, pixels = size
    return 0 < w <= FAVICON_SIDE_MAX and 0 < h <= FAVICON_SIDE_MAX and pixels <= FAVICON_PIXELS


def favicon_needs_ui(data, kind):

    return kind == "svg" and favicon_safe(data, kind)


def favicon_side(sizes):

    found = [max(int(a), int(b)) for a, b in re.findall(r"(\d{1,4})\s*[xX×]\s*(\d{1,4})", sizes or "")]
    found = [s for s in found if s > 0]
    return min(found, key=lambda s: (s < FAVICON_SIDE, abs(s - FAVICON_SIDE))) if found else None


def favicon_parts(url):

    wp = web_parts(url)
    if wp is None:
        return None
    parts, host = wp
    try:
        port = parts.port
    except ValueError:
        return None
    if "@" in parts.netloc or re.search(r"[\s\x00-\x1f\x7f\\%]", host):
        return None
    return parts, host, port or (443 if parts.scheme == "https" else 80)


def same_origin(a, b):

    (pa, ha, na), (pb, hb, nb) = a, b
    if ha != hb:
        return False
    if pa.scheme == pb.scheme:
        return na == nb
    return pa.scheme == "http" and pb.scheme == "https" and na == 80 and nb == 443


def cross_listed(page_host, host):

    for site, allowed in FAVICON_CROSS_ORIGIN.items():
        site = site.lower()
        if (page_host == site or page_host.endswith("." + site)) and any(host == d.lower() or host.endswith("." + d.lower()) for d in allowed):
            return True
    return False


def favicon_allowed(page, url, local=False):

    p, u = favicon_parts(page), favicon_parts(url)
    if p is None or u is None:
        return False
    same = same_origin(p, u)
    if not same and not (u[0].scheme == "https" and cross_listed(p[1], u[1])):
        return False
    return public_host(u[1]) or (same and local)


def favicon_urls(page, icons):

    plain, apple = [], []
    for n, item in enumerate(icons[:16] if isinstance(icons, list) else []):
        if not (isinstance(item, list) and len(item) >= 4 and isinstance(item[0], str)):
            continue
        href, kind = item[0].strip(), str(item[2]).lower()
        low = href[:16].lower()
        if not (low.startswith(("https://", "http://", "data:image/"))) or len(href) > FAVICON_DATA_MAX:
            continue
        if not low.startswith("data:") and not favicon_allowed(page, href, True):
            continue
        try:
            path = urlsplit(href).path.lower()
        except ValueError:
            continue
        side = favicon_side(str(item[1]))
        svg = "svg" in kind or low.startswith("data:image/svg") or path.endswith(".svg")
        gap = 0.5 if side is None else abs(math.log2(side / FAVICON_SIDE)) + (0.4 if side < FAVICON_SIDE else 0)
        (apple if item[3] else plain).append((svg, gap, n, href))
    origin = origin_of(page)
    root = [origin + "/favicon.ico"] if origin and favicon_allowed(page, origin + "/favicon.ico", True) else []
    order = [row[3] for row in sorted(plain)] + root + [row[3] for row in sorted(apple)]
    out = []
    for url in order:
        if url not in out:
            out.append(url)
    return out[:5]


def data_uri_bytes(url):

    if not isinstance(url, str) or len(url) > 5 + FAVICON_MAX * 3 + 128:
        return None
    head, sep, body = url[5:].partition(",")
    if not sep or len(body) > FAVICON_MAX * 3:
        return None
    try:
        raw = unquote_to_bytes(body)
        if head.lower().endswith(";base64"):
            raw = base64.b64decode(raw + b"=" * (-len(raw) % 4), validate=True)
    except (ValueError, base64.binascii.Error):
        return None
    return raw if 0 < len(raw) <= FAVICON_MAX else None


def favicon_key(url):

    if url[:5].lower() != "data:":
        return url
    import hashlib
    return "data:" + hashlib.sha256(url.encode("utf-8", "surrogatepass")).hexdigest()[:32]


@lru_cache(maxsize=1)
def tls_context():

    import ssl
    return ssl.create_default_context()


@lru_cache(maxsize=1)
def public_connections():

    import http.client
    import socket

    def dial(host, port, timeout):
        found = interleave([info[4][0] for info in socket.getaddrinfo(host, port, type=socket.SOCK_STREAM)])
        ips = [ip for ip in found if is_public_ip(ip)]
        if not ips:
            raise PublicOnly('%s resolves to a non-public address (%s)' % (host, found[0] if found else 'no address available'))
        err = OSError('connection failed')
        for ip in ips[:6]:
            try:
                return socket.create_connection((ip, port), timeout)
            except OSError as exc:
                err = exc
        raise err

    class Plain(http.client.HTTPConnection):
        def connect(self):
            self.sock = dial(self.host, self.port, self.timeout)

    class Secure(http.client.HTTPSConnection):
        def __init__(self, host, port, timeout, context):
            super().__init__(host, port, timeout=timeout, context=context)
            self.tls = context

        def connect(self):
            self.sock = self.tls.wrap_socket(dial(self.host, self.port, self.timeout), server_hostname=self.host)

    return Plain, Secure


def system_proxy(scheme, host):

    import urllib.request
    try:
        raw = None if urllib.request.proxy_bypass(host) else urllib.request.getproxies().get(scheme)
        p = urlsplit(raw if "://" in raw else "http://" + raw) if raw else None
        port = (p.port or 80) if p else 0
    except Exception:
        return None
    if p is None or p.scheme != "http" or not p.hostname:
        return None
    auth = ""
    if p.username:
        auth = "Basic " + base64.b64encode(("%s:%s" % (unquote(p.username), unquote(p.password or ""))).encode("utf-8")).decode("ascii")
    return p.hostname, port, auth


def favicon_hop(url, port, local, deadline, alive=None):

    import http.client
    parts = urlsplit(url)
    host, https = parts.hostname, parts.scheme == "https"
    tport = parts.port or (443 if https else 80)
    path = (parts.path or "/") + ("?" + parts.query if parts.query else "")
    private = local and not public_host(host)
    left = deadline - time.monotonic()
    if left <= 0 or (alive is not None and not alive()):
        return None, None
    timeout = min(6.0, left)
    headers = {"User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) Lite", "Accept": FAVICON_ACCEPT, "Connection": "close"}


    proxy = ("127.0.0.1", port, "" if private else PUBLIC_ONLY_AUTH) if port else system_proxy(parts.scheme, host)
    conn = None
    try:
        if proxy:
            phost, pport, pauth = proxy
            if https:
                conn = http.client.HTTPSConnection(phost, pport, timeout=timeout, context=tls_context())
                conn.set_tunnel(host, tport, {"Proxy-Authorization": pauth} if pauth else None)
                target = path
            else:
                conn = http.client.HTTPConnection(phost, pport, timeout=timeout)
                target = parts._replace(fragment="").geturl()
                if pauth:
                    headers["Proxy-Authorization"] = pauth
        elif private:
            conn = (http.client.HTTPSConnection(host, tport, timeout=timeout, context=tls_context()) if https
                    else http.client.HTTPConnection(host, tport, timeout=timeout))
            target = path
        else:
            plain, secure = public_connections()
            conn = secure(host, tport, timeout, tls_context()) if https else plain(host, tport, timeout=timeout)
            target = path
        conn.request("GET", target, headers=headers)
        r = conn.getresponse()
        if r.status in (301, 302, 303, 307, 308):
            where = (r.getheader("Location") or "").strip()
            return None, (urljoin(url, where) if 0 < len(where) <= 4096 else None)
        if r.status != 200:
            return None, None
        length = (r.getheader("Content-Length") or "").strip()
        if length.isdigit() and int(length) > FAVICON_MAX:
            return None, None
        chunks, size = [], 0
        while size <= FAVICON_MAX:

            chunk = r.read1(min(16384, FAVICON_MAX + 1 - size))
            if not chunk:
                break
            chunks.append(chunk)
            size += len(chunk)
            if time.monotonic() > deadline or (alive is not None and not alive()):
                return None, None
        data = b"".join(chunks)
        return (data if 0 < len(data) <= FAVICON_MAX else None), None
    except Exception:
        return None, None
    finally:
        if conn is not None:
            conn.close()


def fetch_favicon(url, port=0, page=None, local=False, alive=None):

    if url[:5].lower() == "data:":
        return data_uri_bytes(url)
    page = page or url
    deadline = time.monotonic() + FAVICON_DEADLINE
    for _ in range(FAVICON_REDIRECTS + 1):
        if (alive is not None and not alive()) or not favicon_allowed(page, url, local):
            return None
        data, url = favicon_hop(url, port, local, deadline, alive)
        if url is None:
            return data
    return None


class FaviconJob:


    __slots__ = ("owner", "fn", "args", "cancelled")

    def __init__(self, owner, fn, args):
        self.owner, self.fn, self.args, self.cancelled = owner, fn, args, False

    def alive(self):
        return not self.cancelled

    def take_slot(self):

        while not self.cancelled:
            if FAVICON_GATE.acquire(timeout=0.25):
                if not self.cancelled:
                    return True
                FAVICON_GATE.release()
        return False


class FaviconPool:


    def __init__(self, workers=FAVICON_WORKERS, limit=FAVICON_QUEUE):
        self.workers, self.limit, self.spawned, self.closed = workers, limit, 0, False
        self.cv = threading.Condition()
        self.pending = {}
        self.running = {}

    def submit(self, owner, fn, *args):

        job = FaviconJob(owner, fn, args)
        with self.cv:
            if self.closed:
                return None
            old = self.pending.get(owner)
            if old is None and len(self.pending) >= self.limit:
                return None
            while self.spawned < self.workers:
                try:
                    threading.Thread(target=self.work, name="LiteFavicon%d" % self.spawned, daemon=True).start()
                except RuntimeError:
                    break
                self.spawned += 1
            if self.spawned == 0:
                return None
            if old is not None:
                old.cancelled = True
            self.pending[owner] = job
            running = self.running.get(owner)
            if running is not None:
                running.cancelled = True
            self.cv.notify_all()
        return job

    def cancel(self, owner):

        with self.cv:
            job = self.pending.pop(owner, None)
            if job is not None:
                job.cancelled = True
            job = self.running.get(owner)
            if job is not None:
                job.cancelled = True

    def close(self):

        with self.cv:
            self.closed = True
            for job in list(self.pending.values()) + list(self.running.values()):
                job.cancelled = True
            self.pending.clear()
            self.cv.notify_all()

    def take(self):

        for owner in self.pending:
            if owner not in self.running:
                job = self.running[owner] = self.pending.pop(owner)
                return job
        return None

    def work(self):
        while True:
            with self.cv:
                job = self.take()
                while job is None:
                    if self.closed:
                        return
                    self.cv.wait()
                    job = self.take()
            try:
                if not job.cancelled:
                    job.fn(job, *job.args)
            except Exception:
                pass
            finally:
                with self.cv:
                    if self.running.get(job.owner) is job:
                        del self.running[job.owner]
                    self.cv.notify_all()


FAVICON_POOL = FaviconPool()


def decode_png(data, limit=PURE_PIXELS):

    if data[:8] != PNG_SIG:
        return None
    head, plte, trns, idat, pos = None, b"", b"", [], 8
    while pos + 8 <= len(data):
        size, kind = struct.unpack(">I4s", data[pos:pos + 8])
        body = data[pos + 8:pos + 8 + size]
        pos += 12 + size
        if kind == b"IHDR" and len(body) >= 13:
            head = struct.unpack(">IIBBBBB", body[:13])
        elif kind == b"PLTE":
            plte = body
        elif kind == b"tRNS":
            trns = body
        elif kind == b"IDAT":
            idat.append(body)
        elif kind == b"IEND":
            break
    if head is None or not idat:
        return None
    w, h, depth, ctype, _method, _filter, interlace = head
    channels = {0: 1, 2: 3, 3: 1, 4: 2, 6: 4}.get(ctype)
    allowed = {0: (1, 2, 4, 8, 16), 2: (8, 16), 3: (1, 2, 4, 8), 4: (8, 16), 6: (8, 16)}.get(ctype, ())
    if channels is None or depth not in allowed or interlace or not (0 < w * h <= limit):
        return None
    bits = channels * depth
    stride, bpp = (w * bits + 7) // 8, max(1, bits // 8)
    try:
        raw = zlib.decompressobj().decompress(b"".join(idat), (stride + 1) * h)
    except zlib.error:
        return None
    if len(raw) < (stride + 1) * h:
        return None
    rows, prev = [], bytearray(stride)
    for y in range(h):
        kind, line = raw[y * (stride + 1)], bytearray(raw[y * (stride + 1) + 1:(y + 1) * (stride + 1)])
        if kind == 1:
            for i in range(bpp, stride):
                line[i] = (line[i] + line[i - bpp]) & 255
        elif kind == 2:
            for i in range(stride):
                line[i] = (line[i] + prev[i]) & 255
        elif kind == 3:
            for i in range(stride):
                line[i] = (line[i] + (((line[i - bpp] if i >= bpp else 0) + prev[i]) >> 1)) & 255
        elif kind == 4:
            for i in range(stride):
                a, b, c = (line[i - bpp], prev[i], prev[i - bpp]) if i >= bpp else (0, prev[i], 0)
                p = a + b - c
                pa, pb, pc = abs(p - a), abs(p - b), abs(p - c)
                line[i] = (line[i] + (a if pa <= pb and pa <= pc else b if pb <= pc else c)) & 255
        elif kind != 0:
            return None
        rows.append(line)
        prev = line
    n, out = w * h, bytearray(w * h * 4)
    if depth < 8:
        per, mask, flat = 8 // depth, (1 << depth) - 1, bytearray()
        for line in rows:
            flat += bytes((line[x // per] >> (8 - depth * (x % per + 1))) & mask for x in range(w))
        buf = bytes(flat)
    else:
        buf = b"".join(rows)
        if depth == 16:
            buf = buf[0::2]
    if ctype == 6:
        out[:] = buf
    elif ctype == 2:
        out[0::4], out[1::4], out[2::4] = buf[0::3], buf[1::3], buf[2::3]
        out[3::4] = b"\xff" * n
        if len(trns) >= 6 and depth == 8:
            key = bytes((trns[1], trns[3], trns[5]))
            for i in range(n):
                if buf[i * 3:i * 3 + 3] == key:
                    out[i * 4 + 3] = 0
    elif ctype == 0:
        top = (1 << depth) - 1 if depth < 8 else 255
        gray = buf.translate(bytes(min(255, v * 255 // top) for v in range(256))) if depth < 8 else buf
        out[0::4], out[1::4], out[2::4] = gray, gray, gray
        clear = trns[1] if len(trns) >= 2 and depth <= 8 else -1
        out[3::4] = buf.translate(bytes(0 if v == clear else 255 for v in range(256)))
    elif ctype == 4:
        gray = buf[0::2]
        out[0::4], out[1::4], out[2::4], out[3::4] = gray, gray, gray, buf[1::2]
    else:
        count = len(plte) // 3
        for k in range(3):
            out[k::4] = buf.translate(bytes(plte[i * 3 + k] if i < count else 0 for i in range(256)))
        out[3::4] = buf.translate(bytes(trns[i] if i < len(trns) else 255 for i in range(256)))
    return w, h, bytes(out)


def decode_dib(buf):

    if len(buf) < 40:
        return None
    size, w, h2, planes, bits, method, _n, _x, _y, used, _m = struct.unpack("<IiiHHIIiiII", buf[:40])
    h = h2 // 2
    if size < 40 or planes != 1 or method != 0 or bits not in (1, 4, 8, 24, 32) or not (0 < w <= 256 and 0 < h <= 256):
        return None
    colors = (used or (1 << bits)) if bits <= 8 else 0
    pal, pix = buf[size:size + colors * 4], size + colors * 4
    xor_stride, and_stride = (w * bits + 31) // 32 * 4, (w + 31) // 32 * 4
    mask_at = pix + xor_stride * h
    if len(buf) < mask_at:
        return None
    out = bytearray(w * h * 4)
    for y in range(h):
        row = buf[pix + (h - 1 - y) * xor_stride:pix + (h - y) * xor_stride]
        o = y * w * 4
        if bits == 32:
            out[o:o + w * 4:4], out[o + 1:o + w * 4:4] = row[2:w * 4:4], row[1:w * 4:4]
            out[o + 2:o + w * 4:4], out[o + 3:o + w * 4:4] = row[0:w * 4:4], row[3:w * 4:4]
        elif bits == 24:
            out[o:o + w * 4:4], out[o + 1:o + w * 4:4] = row[2:w * 3:3], row[1:w * 3:3]
            out[o + 2:o + w * 4:4], out[o + 3:o + w * 4:4] = row[0:w * 3:3], b"\xff" * w
        else:
            per, mask = 8 // bits, (1 << bits) - 1
            for x in range(w):
                i = ((row[x // per] >> (8 - bits * (x % per + 1))) & mask) * 4
                b, g, r = pal[i:i + 3] if len(pal) >= i + 3 else (0, 0, 0)
                out[o + x * 4:o + x * 4 + 4] = bytes((r, g, b, 255))
    if not (bits == 32 and any(out[3::4])):
        out[3::4] = b"\xff" * (w * h)
        for y in range(h):
            line = buf[mask_at + (h - 1 - y) * and_stride:mask_at + (h - y) * and_stride]
            for x in range(min(w, len(line) * 8)):
                if (line[x >> 3] >> (7 - (x & 7))) & 1:
                    out[(y * w + x) * 4 + 3] = 0
    return w, h, bytes(out)


def decode_ico(data, want=FAVICON_SIDE):

    if len(data) < 6 or data[:2] != b"\0\0" or data[2:4] not in (b"\x01\0", b"\x02\0"):
        return None
    items = []
    for n in range(min(struct.unpack("<H", data[4:6])[0], 64)):
        entry = data[6 + n * 16:22 + n * 16]
        if len(entry) < 16:
            break
        w, h, _c, _r, _p, bits, size, offset = struct.unpack("<BBBBHHII", entry)
        side = max(w or 256, h or 256)
        items.append((side < want, abs(side - want), -bits, offset, size))
    for _small, _gap, _bits, offset, size in sorted(items):
        chunk = data[offset:offset + size]
        got = decode_png(chunk, 256 * 256) if chunk[:8] == PNG_SIG else decode_dib(chunk)
        if got:
            return got
    return None


def read_favicon(data, kind):

    try:
        if not favicon_safe(data, kind):
            return None
        got = decode_png(data) if kind == "png" else decode_ico(data) if kind == "ico" else None
        if got is None and kind in FAVICON_WX_KINDS:
            if not FAVICON_DECODE_LOCK.acquire(timeout=FAVICON_DEADLINE):
                return None
            try:
                got = wx_favicon(data, kind)
            finally:
                FAVICON_DECODE_LOCK.release()
        return got
    except Exception:
        return None


def favicon_taps(src, dst):

    taps, scale = [], src / dst
    for i in range(dst):
        if scale > 1:
            a, b = i * scale, (i + 1) * scale
            row = [(j, (min(b, j + 1) - max(a, j)) / scale) for j in range(int(a), min(src, math.ceil(b - 1e-9)))]
            taps.append([t for t in row if t[1] > 1e-9])
        else:
            c = (i + 0.5) * scale - 0.5
            j = math.floor(c)
            lo, hi = min(max(j, 0), src - 1), min(max(j + 1, 0), src - 1)
            taps.append([(lo, 1 - (c - j)), (hi, c - j)] if lo != hi else [(lo, 1.0)])
    return taps


def resize_rgba(w, h, rgba, nw, nh):

    if (w, h) == (nw, nh):
        return bytes(rgba)
    xs, ys = favicon_taps(w, nw), favicon_taps(h, nh)
    rows = []
    for y in range(h):
        line = rgba[y * w * 4:(y + 1) * w * 4]
        a = list(line[3::4])
        planes = ([p * q for p, q in zip(line[0::4], a)], [p * q for p, q in zip(line[1::4], a)],
                  [p * q for p, q in zip(line[2::4], a)], a)
        rows.append([[sum(p[j] * k for j, k in t) for t in xs] for p in planes])
    out = bytearray(nw * nh * 4)
    for y, ty in enumerate(ys):
        red, green, blue, alpha = ([sum(rows[j][c][x] * k for j, k in ty) for x in range(nw)] for c in range(4))
        for x in range(nw):
            if alpha[x] > 0.5:
                o = (y * nw + x) * 4
                out[o:o + 4] = bytes((min(255, int(red[x] / alpha[x] + 0.5)), min(255, int(green[x] / alpha[x] + 0.5)),
                                      min(255, int(blue[x] / alpha[x] + 0.5)), min(255, int(alpha[x] + 0.5))))
    return bytes(out)


def unmatte(r, g, b, a, bg):

    alpha = 0.0
    for c, k in ((r, bg[0]), (g, bg[1]), (b, bg[2])):
        if c > k:
            alpha = max(alpha, (c - k) / (255 - k))
        elif c < k:
            alpha = max(alpha, (k - c) / k)
    if alpha < 0.02:
        return 0, 0, 0, 0
    def mix(c, k):
        return max(0, min(255, round(k + (c - k) / alpha)))
    return mix(r, bg[0]), mix(g, bg[1]), mix(b, bg[2]), round(alpha * a)


def strip_background(w, h, rgba):

    n = w * h
    if w < 4 or h < 4 or len(rgba) != n * 4:
        return None
    edge = list(range(w)) + list(range(n - w, n)) + [y * w for y in range(1, h - 1)] + [y * w + w - 1 for y in range(1, h - 1)]
    if sum(1 for i in edge if rgba[i * 4 + 3] < 200) * 50 > len(edge):
        return None
    votes = {}
    for i in edge:
        j = i * 4
        votes.setdefault((rgba[j] >> 4, rgba[j + 1] >> 4, rgba[j + 2] >> 4), []).append(j)
    best = max(votes.values(), key=len)
    bg = tuple(sum(rgba[j + k] for j in best) // len(best) for k in range(3))

    def near(i):
        j = i * 4
        return rgba[j + 3] < 200 or (abs(rgba[j] - bg[0]) <= BG_TOL and abs(rgba[j + 1] - bg[1]) <= BG_TOL
                                     and abs(rgba[j + 2] - bg[2]) <= BG_TOL)

    seeds = [i for i in edge if near(i)]
    if len(seeds) * 5 < len(edge) * 4:
        return None
    gone = bytearray(n)
    for i in seeds:
        gone[i] = 1
    front, depth = seeds, 0
    while front:
        grown = []
        for i in front:
            x = i % w
            for j in ((i - 1) if x else -1, (i + 1) if x < w - 1 else -1, i - w, i + w):
                if 0 <= j < n and not gone[j] and near(j):
                    gone[j] = 1
                    grown.append(j)
        depth += 1 if grown else 0
        front = grown
    total = sum(gone)
    if total * 25 < n or total * 25 > n * 24:
        return None
    if depth < max(2, round(min(w, h) / 12)):
        return None

    def touches(x, y):
        return any(gone[yy * w + xx] for yy in range(max(0, y - 1), min(h, y + 2)) for xx in range(max(0, x - 1), min(w, x + 2)))

    out, hist, seen = bytearray(rgba), [0] * LUM_BINS, 0
    for i in range(n):
        j = i * 4
        if gone[i]:
            out[j:j + 4] = b"\0\0\0\0"
            continue
        r, g, b, a = rgba[j], rgba[j + 1], rgba[j + 2], rgba[j + 3]
        if touches(i % w, i // w):
            r, g, b, a = unmatte(r, g, b, a, bg)
            out[j:j + 4] = bytes((r, g, b, a))
        y = 0.2126 * SRGB_LINEAR[r] + 0.7152 * SRGB_LINEAR[g] + 0.0722 * SRGB_LINEAR[b]
        hist[min(LUM_BINS - 1, int(y ** (1 / 2.4) * LUM_BINS))] += a
        seen += a
    if not seen:
        return None
    return bytes(out), tuple((((k + 0.5) / LUM_BINS) ** 2.4, n / seen) for k, n in enumerate(hist) if n)


def prepare_favicon(w, h, rgba):

    if not (0 < w <= FAVICON_SIDE_MAX and 0 < h <= FAVICON_SIDE_MAX) or len(rgba) != w * h * 4 or not any(rgba[3::4]):
        return None
    if max(w, h) > FAVICON_KEEP:
        k = FAVICON_KEEP / max(w, h)
        nw, nh = max(1, round(w * k)), max(1, round(h * k))
        rgba, w, h = resize_rgba(w, h, rgba, nw, nh), nw, nh
    cut = strip_background(w, h, rgba)
    return Favicon(w, h, bytes(rgba), cut[0] if cut else None, cut[1] if cut else ())


def readable_on(lums, back, least=1.8, need=0.55):

    other = luminance(hexstr(back))
    seen = sum(share for y, share in lums if (max(y, other) + 0.05) / (min(y, other) + 0.05) >= least)
    return seen >= need


def wx_favicon(data, kind):

    if not favicon_safe(data, kind):
        return None
    quiet = wx.LogNull()
    try:
        if kind == "svg":
            dims = svg_size(data)
            if dims and all(math.isfinite(v) and v > 0 for v in dims):
                scale = FAVICON_KEEP / max(dims)
                size = wx.Size(max(1, round(dims[0] * scale)), max(1, round(dims[1] * scale)))
            else:
                size = wx.Size(FAVICON_KEEP, FAVICON_KEEP)
            bundle = wx.BitmapBundle.FromSVG(bytes(bytearray(data)), size)
            img = bundle.GetBitmap(size).ConvertToImage() if bundle.IsOk() else wx.Image()
        else:
            try:
                img = wx.Image(io.BytesIO(data))
            except TypeError:
                img = wx.Image(wx.MemoryInputStream(data))
        if not img.IsOk():
            return None
        if not img.HasAlpha():
            img.InitAlpha()
        w, h = img.GetWidth(), img.GetHeight()
        if max(w, h) > 2 * FAVICON_KEEP:
            k = 2 * FAVICON_KEEP / max(w, h)
            w, h = max(1, round(w * k)), max(1, round(h * k))
            img.Rescale(w, h, wx.IMAGE_QUALITY_HIGH)
        rgb, alpha = bytes(img.GetData()), bytes(img.GetAlpha())
        rgba = bytearray(w * h * 4)
        rgba[0::4], rgba[1::4], rgba[2::4], rgba[3::4] = rgb[0::3], rgb[1::3], rgb[2::3], alpha
        return w, h, bytes(rgba)
    except Exception:
        return None
    finally:
        del quiet


def favicon_bitmap(icon, px, clear):

    if px <= 0 or icon.w <= 0 or icon.h <= 0:
        raise ValueError('Invalid favicon dimensions')
    k = px / max(icon.w, icon.h)
    nw, nh = max(1, round(icon.w * k)), max(1, round(icon.h * k))
    source = icon.clear if clear and icon.clear is not None else icon.plain
    pixels = resize_rgba(icon.w, icon.h, source, nw, nh)
    if (nw, nh) != (px, px):
        canvas = bytearray(px * px * 4)
        ox, oy = (px - nw) // 2, (px - nh) // 2
        for y in range(nh):
            o = ((oy + y) * px + ox) * 4
            canvas[o:o + nw * 4] = pixels[y * nw * 4:(y + 1) * nw * 4]
        pixels = bytes(canvas)
    return wx.Bitmap.FromBufferRGBA(px, px, pixels)


def encode_png(w, h, rgba):

    def chunk(kind, body):
        return struct.pack(">I", len(body)) + kind + body + struct.pack(">I", zlib.crc32(kind + body) & 0xFFFFFFFF)
    rows = b"".join(b"\0" + rgba[y * w * 4:(y + 1) * w * 4] for y in range(h))
    return (PNG_SIG + chunk(b"IHDR", struct.pack(">IIBBBBB", w, h, 8, 6, 0, 0, 0))
            + chunk(b"IDAT", zlib.compress(rows, 9)) + chunk(b"IEND", b""))


def icon_to_text(icon, side=FAVICON_SIDE):

    w, h, rgba = icon.w, icon.h, icon.plain
    if max(w, h) > side:
        k = side / max(w, h)
        nw, nh = max(1, round(w * k)), max(1, round(h * k))
        rgba, w, h = resize_rgba(w, h, rgba, nw, nh), nw, nh
    return base64.b64encode(encode_png(w, h, bytes(rgba))).decode("ascii")


def icon_from_text(text):

    if not isinstance(text, str) or not 0 < len(text) <= Bookmarks.MAX_ICON_TEXT:
        return None
    try:
        raw = decode_png(base64.b64decode(text, validate=True))
        return prepare_favicon(*raw) if raw else None
    except Exception:
        return None


# ======================================================================================================================
# 12. MAIN WINDOW UI COMPONENTS

# ======================================================================================================================

# --- Shared drawing utilities ---
ICON_CHARS = {"back": "←", "forward": "→", "star": "☆", "star_filled": "★", "more": "⋮",
              "close": "×", "new_tab": "+"}
_icon_base, _icon_cache = {}, {}


def icon_bitmap(name, size, colour):

    key = (name, size, colour.GetRGB())
    if key in _icon_cache:

        cached = _icon_cache.pop(key)
        _icon_cache[key] = cached
        return cached
    bmp = None
    try:
        if name not in _icon_base:
            path = resource("ui/icons") / (name + ".png")
            img = wx.Image(str(path), wx.BITMAP_TYPE_PNG) if path.exists() else wx.Image()
            _icon_base[name] = img if img.IsOk() and img.HasAlpha() else None
        base = _icon_base[name]
        if base is not None:
            img = base.Copy()
            img.Rescale(size, size, wx.IMAGE_QUALITY_HIGH)
            alpha = bytes(img.GetAlpha())
            rgba = bytearray(size * size * 4)
            rgba[0::4] = bytes((colour.Red(),)) * (size * size)
            rgba[1::4] = bytes((colour.Green(),)) * (size * size)
            rgba[2::4] = bytes((colour.Blue(),)) * (size * size)
            rgba[3::4] = alpha
            bmp = wx.Bitmap.FromBufferRGBA(size, size, bytes(rgba))
    except Exception:
        bmp = None
    _icon_cache[key] = bmp
    if len(_icon_cache) > 512:
        _icon_cache.pop(next(iter(_icon_cache)))
    return bmp


def fit(dc, text, width):

    if dc.GetTextExtent(text)[0] <= width:
        return text
    while text and dc.GetTextExtent(text + "…")[0] > width:
        text = text[:-1]
    return text + "…"


def draw_runs(dc, runs, x, y, limit, normal, strong):

    for text, bold in runs:
        dc.SetFont(strong if bold else normal)
        width = dc.GetTextExtent(text)[0]
        if x + width > limit:
            dc.DrawText(fit(dc, text, limit - x), x, y)
            return limit
        dc.DrawText(text, x, y)
        x += width
    return x


def mix(a, b, t):

    return wx.Colour(*(round(x + (y - x) * t)
                       for x, y in ((a.Red(), b.Red()), (a.Green(), b.Green()), (a.Blue(), b.Blue()))))


def text_width(win, text):

    try:
        dc = wx.ClientDC(win)
        dc.SetFont(win.GetFont())
        return dc.GetTextExtent(text)[0]
    except Exception:
        return len(text) * win.FromDIP(8)


def rule(parent, colour):

    line = wx.Panel(parent, size=wx.Size(1, 1))
    line.SetMinSize(wx.Size(1, 1))
    line.SetBackgroundColour(colour)
    return line


# --- Thanh tab --------------------------------------------------------------------------------------------------------
class Tab:


    count = 0

    def __init__(self, url=""):
        Tab.count += 1
        self.uid = Tab.count
        self.view = None
        self.page_key_token = None
        self.url, self.title = url, ""
        self.ready = self.scripts_ok = self.probing = False
        self.newtab = False
        self.internal_page = ""


        self.page_until, self.page_seq, self.page_ok = float("-inf"), 0, False
        self.page_lean = False
        self.loading, self.progress, self.started = False, 0.0, 0.0
        self.last = time.time()
        self.icon, self.icon_host = None, ""
        self.icon_key, self.icon_seq = None, 0
        self.icon_busy = self.icon_none = False
        self.icon_bmps = {}

        self.icon_msg_at, self.icon_pending, self.icon_timer = float("-inf"), None, None


        self.keep_awake = self.force = False
        self.probe_at = self.snooze = self.media_at = 0.0
        self.scroll, self.sleeps = None, 0


        self.waking, self.events, self.revives, self.nav_seq = False, 0, 0, 0
        self.ping_n, self.ping_open, self.misses, self.hung = 0, False, 0, False
        self.autos = []


class TabBar(wx.Panel):


    def __init__(self, parent):
        super().__init__(parent, size=parent.FromDIP(wx.Size(-1, 34)))
        self.SetBackgroundStyle(wx.BG_STYLE_PAINT)
        self.hover_timer = wx.Timer(self)
        self.hover_index, self.hover_token, self.resource_popup = None, 0, None
        self.Bind(wx.EVT_PAINT, self.on_paint)
        self.Bind(wx.EVT_LEFT_UP, self.on_click)
        self.Bind(wx.EVT_MIDDLE_UP, self.on_middle)
        self.Bind(wx.EVT_RIGHT_UP, self.on_context)
        self.Bind(wx.EVT_MOTION, self.on_motion)
        self.Bind(wx.EVT_ENTER_WINDOW, self.on_motion)
        self.Bind(wx.EVT_LEAVE_WINDOW, self.on_leave)
        self.Bind(wx.EVT_TIMER, self.on_hover_timer, self.hover_timer)
        self.Bind(wx.EVT_SIZE, lambda e: (self.Refresh(), e.Skip()))

    def close_resource_popup(self):
        popup, self.resource_popup = self.resource_popup, None
        if popup is not None:
            try:
                popup.Destroy()
            except RuntimeError:
                pass

    def cancel_hover(self):
        if self.hover_timer.IsRunning():
            self.hover_timer.Stop()
        self.hover_index = None
        self.hover_token += 1
        self.close_resource_popup()

    def on_motion(self, e):
        what, index = self.hit(e.GetX())
        index = index if what in ("tab", "close") else None
        if index != self.hover_index:
            self.cancel_hover()
            if index is not None:
                self.hover_index = index
                self.hover_timer.StartOnce(TAB_HOVER_DELAY_MS)
        e.Skip()

    def on_leave(self, e):
        self.cancel_hover()
        e.Skip()

    def on_hover_timer(self, _e):
        frame = self.GetTopLevelParent()
        index = self.hover_index
        if index is None or not 0 <= index < len(frame.tabs):
            return
        tab = frame.tabs[index]
        token = self.hover_token
        if tab.view is None:
            self.resource_ready(tab.uid, token, 'This tab is asleep; live metrics are unavailable.\nSelect the tab to wake it, then hover again.')
        elif not tab.ready:
            self.resource_ready(tab.uid, token, 'Initializing tab…')
        else:
            self.resource_ready(tab.uid, token, 'Measuring tab resources…')
            frame.request_tab_usage(tab, token)

    def resource_ready(self, uid, token, text):
        if token != self.hover_token or self.hover_index is None:
            return
        frame = self.GetTopLevelParent()
        if not 0 <= self.hover_index < len(frame.tabs) or frame.tabs[self.hover_index].uid != uid:
            return
        self.close_resource_popup()
        popup = wx.PopupWindow(self, wx.BORDER_SIMPLE)
        popup.SetBackgroundColour(frame.pal["field"])
        label = wx.StaticText(popup, label=text)
        label.SetForegroundColour(frame.pal["fg"])
        label.SetBackgroundColour(frame.pal["field"])
        label.Wrap(self.FromDIP(350))
        font = label.GetFont()
        font.SetPointSize(max(8, font.GetPointSize() - 1))
        label.SetFont(font)
        box = wx.BoxSizer(wx.VERTICAL)
        box.Add(label, 0, wx.ALL, self.FromDIP(9))
        popup.SetSizerAndFit(box)
        tabs, _plus = self.slots()
        x0, _w = tabs[self.hover_index]
        pos = self.ClientToScreen(wx.Point(x0 + self.FromDIP(8), self.GetClientSize()[1] + self.FromDIP(2)))
        try:
            display_index = wx.Display.GetFromPoint(pos)
            display = wx.Display(display_index) if display_index != wx.NOT_FOUND else wx.Display()
            if display.IsOk():
                area = display.GetClientArea()
                size = popup.GetSize()
                pos.x = max(area.x, min(pos.x, area.x + area.width - size.width))
                pos.y = max(area.y, min(pos.y, area.y + area.height - size.height))
        except Exception:
            pass
        popup.SetPosition(pos)
        popup.Show()
        self.resource_popup = popup

    def slots(self):

        n = len(self.GetTopLevelParent().tabs)
        plus = self.FromDIP(36)
        w = max(self.FromDIP(56), min(self.FromDIP(220), (self.GetClientSize()[0] - plus) // max(1, n)))
        return [(i * w, w) for i in range(n)], (n * w, plus)

    def hit(self, x):

        tabs, (px, pw) = self.slots()
        for i, (x0, w) in enumerate(tabs):
            if x0 <= x < x0 + w:
                return ("close" if x >= x0 + w - self.FromDIP(28) else "tab"), i
        return ("plus", None) if px <= x < px + pw else (None, None)

    def on_click(self, e):
        frame = self.GetTopLevelParent()
        what, i = self.hit(e.GetX())
        if what == "tab":
            frame.select(i)
        elif what == "close":
            frame.close_tab(i)
        elif what == "plus":
            frame.new_tab()

    def on_middle(self, e):
        _what, i = self.hit(e.GetX())
        if i is not None:
            self.GetTopLevelParent().close_tab(i)

    def on_context(self, e):

        what, i = self.hit(e.GetX())
        if what in ("tab", "close"):
            self.cancel_hover()
            self.GetTopLevelParent().tab_menu(i)

    def favicon(self, frame, tab, back):

        if not frame.cfg["tab_icons"]:
            return None, False
        icon = tab.icon
        if icon is None:
            return None, tab.url.startswith(WEB) and not tab.icon_none
        px = self.FromDIP(FAVICON_DIP)
        clear = bool(frame.cfg["icon_clear_bg"] and icon.clear is not None and readable_on(icon.lums, back))
        key = (clear, px)
        if key not in tab.icon_bmps:
            try:
                tab.icon_bmps[key] = favicon_bitmap(icon, px, clear)
            except Exception:
                tab.icon_bmps[key] = None
        pic = tab.icon_bmps[key]
        return pic, pic is not None

    def on_paint(self, _):
        frame = self.GetTopLevelParent()
        p = frame.pal
        dc = wx.AutoBufferedPaintDC(self)
        dc.SetBackground(wx.Brush(p["tab_bg"]))
        dc.Clear()
        h = self.GetClientSize()[1]
        tabs, (px, pw) = self.slots()
        awake, asleep = self.GetFont(), self.GetFont().Italic()
        for i, (x0, w) in enumerate(tabs):
            tab, on = frame.tabs[i], i == frame.cur
            partner = frame.split and not on and tab in frame.slots
            if on or partner:
                dc.SetBrush(wx.Brush(p["tab_on"] if on else p["tab_pair"]))
                dc.SetPen(wx.TRANSPARENT_PEN)
                dc.DrawRoundedRectangle(x0 + 2, 4, w - 4, h - 4, 8)
            dc.SetFont(awake if tab.view is not None else asleep)
            dc.SetTextForeground(p["tab_fg"] if on or partner else p["tab_dim"])
            title = tab.title or urlsplit(tab.url).hostname or 'New Tab'
            ty = (h - dc.GetTextExtent("Ag")[1]) // 2 + 1
            left, room = x0 + self.FromDIP(12), w - self.FromDIP(42)
            pic, reserve = self.favicon(frame, tab, p["tab_on"] if on else p["tab_pair"] if partner else p["tab_bg"])
            if reserve:
                if pic is not None:
                    dc.DrawBitmap(pic, left, (h - pic.GetHeight()) // 2 + 1, True)
                left += self.FromDIP(FAVICON_DIP + 6)
                room -= self.FromDIP(FAVICON_DIP + 6)
            if room >= self.FromDIP(14) or not reserve:
                dc.DrawText(fit(dc, title, room), left, ty)
            x_ico = icon_bitmap("close", self.FromDIP(12), p["tab_fg"] if on or partner else p["tab_dim"])
            if x_ico is not None:
                dc.DrawBitmap(x_ico, x0 + w - self.FromDIP(22), (h - x_ico.GetHeight()) // 2, True)
            else:
                dc.DrawText("×", x0 + w - self.FromDIP(22), ty)
        plus_ico = icon_bitmap("new_tab", self.FromDIP(16), p["tab_fg"])
        if plus_ico is not None:
            dc.DrawBitmap(plus_ico, px + (pw - plus_ico.GetWidth()) // 2, (h - plus_ico.GetHeight()) // 2, True)
        else:
            dc.SetFont(awake)
            dc.SetTextForeground(p["tab_fg"])
            tw, th = dc.GetTextExtent("+")
            dc.DrawText("+", px + (pw - tw) // 2, (h - th) // 2 + 1)


# --- Toolbar and address bar ---
class Tool(wx.Panel):


    def __init__(self, parent, glyph, tip, click, refuse=None):
        super().__init__(parent, size=parent.FromDIP(wx.Size(44, 36)))
        self.glyph, self.click, self.lit, self.over, self.enabled = glyph, click, False, False, True
        self.refuse = refuse
        self.SetBackgroundStyle(wx.BG_STYLE_PAINT)
        self.SetCursor(wx.Cursor(wx.CURSOR_HAND))
        self.SetToolTip(tip)
        self.Bind(wx.EVT_PAINT, self.on_paint)
        self.Bind(wx.EVT_LEFT_UP, self.on_click)
        self.Bind(wx.EVT_ENTER_WINDOW, lambda e: self.hover(True))
        self.Bind(wx.EVT_LEAVE_WINDOW, lambda e: self.hover(False))

    def on_click(self, _):
        if self.enabled:
            self.click()
        elif self.refuse is not None:
            self.refuse()

    def hover(self, on):
        self.over = on
        self.Refresh()

    def on_paint(self, _):
        frame = self.GetTopLevelParent()
        p = frame.pal
        dc = wx.AutoBufferedPaintDC(self)
        dc.SetBackground(wx.Brush(p["bg"]))
        dc.Clear()
        w, h = self.GetClientSize()
        if self.over and self.enabled:
            dc.SetBrush(wx.Brush(p["tool_hover"]))
            dc.SetPen(wx.TRANSPARENT_PEN)
            dc.DrawRoundedRectangle(2, 2, w - 4, h - 4, 8)
        color = p["tool_on"] if self.lit else (p["tool_fg"] if self.enabled else p["tool_off"])
        bmp = icon_bitmap(self.glyph, self.FromDIP(20), color)
        if bmp is not None:
            dc.DrawBitmap(bmp, (w - bmp.GetWidth()) // 2, (h - bmp.GetHeight()) // 2, True)
            return
        if self.glyph == "split":
            bw, bh = self.FromDIP(18), self.FromDIP(13)
            x, y = (w - bw) // 2, (h - bh) // 2
            dc.SetPen(wx.Pen(color, 2))
            dc.SetBrush(wx.TRANSPARENT_BRUSH)
            dc.DrawRoundedRectangle(x, y, bw, bh, 3)
            dc.DrawLine(x + bw // 2, y, x + bw // 2, y + bh)
            return
        char = ICON_CHARS.get(self.glyph, self.glyph)
        dc.SetFont(frame.icon_font)
        dc.SetTextForeground(color)
        tw, th = dc.GetTextExtent(char)
        dc.DrawText(char, (w - tw) // 2, (h - th) // 2)


class Field(wx.Panel):


    def __init__(self, parent):
        super().__init__(parent)
        self.SetBackgroundStyle(wx.BG_STYLE_PAINT)
        self.edit = wx.TextCtrl(self, style=wx.TE_PROCESS_ENTER | wx.BORDER_NONE)
        row = wx.BoxSizer(wx.HORIZONTAL)
        row.Add(self.edit, 1, wx.ALIGN_CENTER_VERTICAL | wx.LEFT | wx.RIGHT, self.FromDIP(12))
        self.SetSizer(row)
        self.Bind(wx.EVT_PAINT, self.on_paint)


        self.Bind(wx.EVT_SIZE, lambda e: (self.Refresh(), e.Skip()))

    def on_paint(self, _):
        p = self.GetTopLevelParent().pal
        dc = wx.AutoBufferedPaintDC(self)
        dc.SetBackground(wx.Brush(p["bg"]))
        dc.Clear()
        w, h = self.GetClientSize()
        dc.SetBrush(wx.Brush(p["url_bg"]))
        dc.SetPen(wx.TRANSPARENT_PEN)
        dc.DrawRoundedRectangle(0, 0, w, h, 10)


def star_points(cx, cy, r):

    pts = []
    for k in range(10):
        a, rad = -math.pi / 2 + k * math.pi / 5, (r if k % 2 == 0 else r * 0.42)
        pts.append(wx.Point(round(cx + rad * math.cos(a)), round(cy + rad * math.sin(a))))
    return pts


class AddressList(wx.PopupWindow):


    ROW = 34

    def __init__(self, frame, parent):


        super().__init__(parent, wx.BORDER_NONE)
        self.frame = frame
        self.rows, self.query, self.terms, self.typed = [], "", [], ""
        self.sel, self.hot, self.over_x = -1, -1, False
        self.icon_bitmaps = {}
        self.SetBackgroundStyle(wx.BG_STYLE_PAINT)
        self.SetCursor(wx.Cursor(wx.CURSOR_HAND))
        self.Bind(wx.EVT_PAINT, self.on_paint)
        self.Bind(wx.EVT_MOTION, self.on_motion)
        self.Bind(wx.EVT_LEAVE_WINDOW, self.on_leave)
        self.Bind(wx.EVT_LEFT_DOWN, self.on_click)

    def row_height(self):
        return self.FromDIP(self.ROW)

    def refresh_icons(self):

        self.icon_bitmaps.clear()
        if self.IsShown():
            self.Refresh()

    def icon_bitmap(self, icon, size):
        frame = self.frame
        if icon is None or not frame.cfg["tab_icons"]:
            return None
        clear = bool(frame.cfg["icon_clear_bg"] and icon.clear is not None and
                     readable_on(icon.lums, frame.pal["url_bg"]))
        key = (id(icon), clear, size)
        if key not in self.icon_bitmaps:
            try:
                self.icon_bitmaps[key] = favicon_bitmap(icon, size, clear)
            except Exception:
                self.icon_bitmaps[key] = None
        return self.icon_bitmaps[key]

    def show_rows(self, rows, query, typed=None):

        self.rows, self.query, self.terms = rows, query, query_terms(query)
        self.typed = query if typed is None else typed
        self.sel, self.hot, self.over_x = -1, -1, False
        field = self.frame.field
        w, h = field.GetSize()
        x, y = field.ClientToScreen(wx.Point(0, h))
        self.SetSize(x, y + self.FromDIP(2), w, len(rows) * self.row_height() + 2)
        if not self.IsShown():
            self.Show()
        self.Refresh()

    def hide(self):
        if self.IsShown():
            self.Hide()
            self.frame.field.Refresh()
        self.rows, self.sel, self.hot, self.over_x = [], -1, -1, False

    def move(self, delta):

        n = len(self.rows)
        i = self.sel + delta
        self.sel = n - 1 if i < -1 else (-1 if i >= n else i)
        self.frame.url.ChangeValue(self.typed if self.sel < 0 else self.rows[self.sel]["fill"])
        self.frame.url.SetInsertionPointEnd()
        self.Refresh()

    def cancel(self):

        if self.sel >= 0:
            self.frame.url.ChangeValue(self.typed)
            self.frame.url.SetInsertionPointEnd()
        self.hide()

    def hit(self, pos):

        i = (pos.y - 1) // self.row_height()
        if not 0 <= i < len(self.rows):
            return -1, False
        return i, pos.x >= self.GetClientSize()[0] - self.FromDIP(36)

    def on_motion(self, e):
        spot = self.hit(e.GetPosition())
        if spot != (self.hot, self.over_x):
            self.hot, self.over_x = spot
            self.Refresh()

    def on_leave(self, _):
        self.hot, self.over_x = -1, False
        self.Refresh()

    def on_click(self, e):
        i, cross = self.hit(e.GetPosition())
        if i < 0:
            return
        row = self.rows[i]
        if cross and row["hist"]:
            self.frame.forget_suggestion(row)
        else:
            self.frame.open_suggestion(row)

    @staticmethod
    def texts(row):

        if row["kind"] == "search":
            return row["title"], 'Search with ' + (host_name(SEARCH) or "web")
        shown = short_url(row["url"])
        return (row["title"], shown) if row["title"] else (shown, "")

    def on_paint(self, _):
        p = self.frame.pal
        dc = wx.AutoBufferedPaintDC(self)
        w, h = self.GetClientSize()
        dc.SetBackground(wx.Brush(p["url_bg"]))
        dc.Clear()
        normal = self.frame.url.GetFont()
        strong = normal.Bold()
        rh = self.row_height()
        for i, row in enumerate(self.rows):
            y, lit = 1 + i * rh, i in (self.sel, self.hot)
            if lit:
                dc.SetPen(wx.TRANSPARENT_PEN)
                dc.SetBrush(wx.Brush(p["tool_hover"] if i == self.sel else mix(p["url_bg"], p["tool_hover"], 0.6)))
                dc.DrawRectangle(1, y, w - 2, rh)
            self.paint_row(dc, row, y, rh, w, lit, i == self.hot and self.over_x, p, normal, strong)
        dc.SetPen(wx.Pen(p["hover"], 1))
        dc.SetBrush(wx.TRANSPARENT_BRUSH)
        dc.DrawRectangle(0, 0, w, h)

    def paint_row(self, dc, row, y, rh, w, lit, cross_hot, p, normal, strong):
        d = self.FromDIP
        cy, size, left = y + rh // 2, d(22), d(12)
        icon = self.frame.suggestion_icon(row["host"])
        bitmap = self.icon_bitmap(icon, size)
        if bitmap is not None:
            dc.DrawBitmap(bitmap, left, cy - size // 2, True)
        elif row["kind"] == "search":
            ox, oy, r = left + d(9), cy - d(2), d(6)
            k = int(r * 0.72) + 1
            dc.SetPen(wx.Pen(p["muted"], max(2, d(2))))
            dc.SetBrush(wx.TRANSPARENT_BRUSH)
            dc.DrawCircle(ox, oy, r)
            dc.DrawLine(ox + k, oy + k, ox + d(9), oy + d(9))
        else:
            dc.SetPen(wx.TRANSPARENT_PEN)
            dc.SetBrush(wx.Brush(tile_colour(row["host"])))
            dc.DrawRoundedRectangle(left, cy - size // 2, size, size, d(6))
            dc.SetFont(strong)
            dc.SetTextForeground(wx.Colour(255, 255, 255))
            letter = row["host"][:1].upper()
            lw, lh = dc.GetTextExtent(letter)
            dc.DrawText(letter, left + (size - lw) // 2, cy - lh // 2)
        right, cross = w - d(12), d(24)
        if lit and row["hist"]:
            cx = right - cross // 2
            if cross_hot:
                dc.SetPen(wx.TRANSPARENT_PEN)
                dc.SetBrush(wx.Brush(mix(p["tool_hover"], p["muted"], 0.3)))
                dc.DrawCircle(cx, cy, d(10))
            dc.SetPen(wx.Pen(p["muted"], 1))
            s = d(4)
            dc.DrawLine(cx - s, cy - s, cx + s + 1, cy + s + 1)
            dc.DrawLine(cx - s, cy + s, cx + s + 1, cy - s - 1)
        right -= cross
        if row["star"]:
            right -= d(16)
            dc.SetPen(wx.TRANSPARENT_PEN)
            dc.SetBrush(wx.Brush(p["accent"]))
            dc.DrawPolygon(star_points(right + d(8), cy, d(7)))
        dc.SetFont(normal)
        title, extra = self.texts(row)
        tx, limit = left + size + d(10), right - d(8)
        ty = cy - dc.GetTextExtent("Ag")[1] // 2
        dc.SetTextForeground(p["url_fg"])
        x = draw_runs(dc, match_runs(title, self.terms), tx, ty, tx + (limit - tx) * 7 // 10 if extra else limit, normal, strong)
        if extra and x + d(40) < limit:
            dc.SetTextForeground(p["muted"])
            draw_runs(dc, match_runs(extra, () if row["kind"] == "search" else self.terms), x + d(10), ty, limit, normal, strong)


# --- Thanh bookmark ---------------------------------------------------------------------------------------------------
class BookmarkBar(wx.Panel):


    HEIGHT = 32
    ICON = 16
    CELL_MIN, CELL_MAX = 56, 168
    MORE = 28
    OTHER = 'Other bookmarks'

    def __init__(self, parent):
        super().__init__(parent, size=parent.FromDIP(wx.Size(-1, self.HEIGHT)))
        self.cells, self.hidden = [], []
        self.more, self.other = None, None
        self.hot = (None, None)
        self.widths, self.bmps = {}, {}
        self.SetBackgroundStyle(wx.BG_STYLE_PAINT)
        self.Bind(wx.EVT_PAINT, self.on_paint)
        self.Bind(wx.EVT_SIZE, lambda e: (self.relayout(), e.Skip()))
        self.Bind(wx.EVT_MOTION, self.on_motion)
        self.Bind(wx.EVT_LEAVE_WINDOW, lambda e: self.calm())
        self.Bind(wx.EVT_LEFT_UP, self.on_click)
        self.Bind(wx.EVT_MIDDLE_UP, self.on_middle)
        self.Bind(wx.EVT_RIGHT_UP, self.on_context)

    def frame(self):
        return self.GetTopLevelParent()

    @staticmethod
    def label_of(b):

        return " ".join(b["title"].split()) or host_name(b["url"]) or b["url"]


    def text_px(self, text):
        key = (text, self.FromDIP(100))
        if key not in self.widths:
            self.widths[key] = text_width(self, text)
        return self.widths[key]

    def cell_px(self, b):

        d = self.FromDIP
        want = d(8) + d(self.ICON) + d(6) + self.text_px(self.label_of(b)) + d(10)
        return max(d(self.CELL_MIN), min(d(self.CELL_MAX), want))

    @staticmethod
    def fit_count(widths, room, gap, more):

        if sum(widths) + gap * max(0, len(widths) - 1) <= room:
            return len(widths)
        used, n = 0, 0
        for w in widths:
            after = used + w + (gap if n else 0)
            if after + gap + more > room:
                break
            used, n = after, n + 1
        return n

    def relayout(self):

        d, w = self.FromDIP, self.GetClientSize()[0]
        marks = self.frame().marks
        self.cells, self.hidden, self.more, self.other, self.hot = [], [], None, None, (None, None)
        gap, room = d(2), w - d(16)
        if marks.other:
            ow = d(8) + d(14) + d(6) + self.text_px(self.OTHER) + d(8)
            self.other = (w - d(8) - ow, ow)
            room -= ow + d(8)
        bar = marks.bar
        widths = [self.cell_px(b) for b in bar]
        shown = self.fit_count(widths, room, gap, d(self.MORE))
        x = d(8)
        for b, cw in zip(bar[:shown], widths):
            self.cells.append((x, cw, b))
            x += cw + gap
        self.hidden = bar[shown:]
        if self.hidden:
            self.more = (x, d(self.MORE))
        self.Refresh()

    def refresh_items(self):

        self.widths.clear()
        self.bmps.clear()
        self.relayout()


    def icon_of(self, b):

        return self.frame().mark_icons.get(host_name(b["url"]))

    def bitmap(self, icon, px=None):

        frame = self.frame()
        if icon is None or not frame.cfg["tab_icons"]:
            return None
        px = px or self.FromDIP(self.ICON)
        clear = bool(frame.cfg["icon_clear_bg"] and icon.clear is not None and readable_on(icon.lums, frame.pal["bg"]))
        key = (id(icon), clear, px)
        if key not in self.bmps:
            try:
                self.bmps[key] = favicon_bitmap(icon, px, clear)
            except Exception:
                self.bmps[key] = None
        return self.bmps[key]


    def on_paint(self, _):
        frame = self.frame()
        p, d = frame.pal, self.FromDIP
        dc = wx.AutoBufferedPaintDC(self)
        dc.SetBackground(wx.Brush(p["bg"]))
        dc.Clear()
        w, h = self.GetClientSize()
        dc.SetFont(self.GetFont())
        ty = (h - dc.GetTextExtent("Ag")[1]) // 2
        if not frame.marks.items:
            return
        for i, (x, cw, b) in enumerate(self.cells):
            self.paint_cell(dc, p, i, x, cw, b, h, ty)
        if self.more:
            self.paint_more(dc, p, h)
        if self.other:
            self.paint_other(dc, p, h, ty)

    def paint_lit(self, dc, p, kind, x, cw, h, i=None):

        if self.hot == (kind, i):
            dc.SetPen(wx.TRANSPARENT_PEN)
            dc.SetBrush(wx.Brush(p["tool_hover"]))
            dc.DrawRoundedRectangle(x, self.FromDIP(2), cw, h - self.FromDIP(4), self.FromDIP(7))

    def paint_cell(self, dc, p, i, x, cw, b, h, ty):
        d = self.FromDIP
        self.paint_lit(dc, p, "cell", x, cw, h, i)
        self.paint_icon(dc, p, b, x + d(8), (h - d(self.ICON)) // 2)
        left = x + d(8) + d(self.ICON) + d(6)
        dc.SetFont(self.GetFont())
        dc.SetTextForeground(p["tool_fg"])
        dc.DrawText(fit(dc, self.label_of(b), x + cw - d(8) - left), left, ty)

    def paint_icon(self, dc, p, b, x, y):

        d = self.FromDIP
        pic = self.bitmap(self.icon_of(b))
        if pic is not None:
            dc.DrawBitmap(pic, x, y, True)
            return
        side, host = d(self.ICON), host_name(b["url"])
        dc.SetPen(wx.TRANSPARENT_PEN)
        dc.SetBrush(wx.Brush(tile_colour(host or b["url"])))
        dc.DrawRoundedRectangle(x, y, side, side, d(4))
        dc.SetFont(self.GetFont().Bold())
        dc.SetTextForeground(wx.Colour(255, 255, 255))
        letter = (host or self.label_of(b))[:1].upper()
        lw, lh = dc.GetTextExtent(letter)
        dc.DrawText(letter, x + (side - lw) // 2, y + (side - lh) // 2)

    def paint_more(self, dc, p, h):

        d = self.FromDIP
        x, mw = self.more
        self.paint_lit(dc, p, "more", x, mw, h)
        cx, cy, s = x + mw // 2, h // 2, d(4)
        dc.SetPen(wx.Pen(p["tool_fg"], 2))
        for off in (-d(3), d(3)):
            dc.DrawLine(cx + off - s // 2, cy - s, cx + off + s // 2, cy)
            dc.DrawLine(cx + off + s // 2, cy, cx + off - s // 2, cy + s)

    def paint_other(self, dc, p, h, ty):

        d = self.FromDIP
        x, ow = self.other
        self.paint_lit(dc, p, "other", x, ow, h)
        ix, iy = x + d(8), (h - d(12)) // 2
        dc.SetPen(wx.TRANSPARENT_PEN)
        dc.SetBrush(wx.Brush(mix(p["bg"], p["tool_fg"], 0.55)))
        dc.DrawRoundedRectangle(ix, iy, d(6), d(4), d(1))
        dc.DrawRoundedRectangle(ix, iy + d(2), d(14), d(10), d(2))
        dc.SetFont(self.GetFont())
        dc.SetTextForeground(p["tool_fg"])
        dc.DrawText(self.OTHER, ix + d(14) + d(6), ty)


    def hit(self, pos):

        for i, (x, cw, _b) in enumerate(self.cells):
            if x <= pos.x < x + cw:
                return "cell", i
        for kind, spot in (("more", self.more), ("other", self.other)):
            if spot and spot[0] <= pos.x < spot[0] + spot[1]:
                return kind, None
        return None, None

    def on_motion(self, e):
        spot = self.hit(e.GetPosition())
        if spot == self.hot:
            return
        self.hot = spot
        kind, i = spot
        self.SetCursor(wx.Cursor(wx.CURSOR_HAND if kind else wx.CURSOR_ARROW))
        if kind == "cell":
            b = self.cells[i][2]
            self.SetToolTip("%s\n%s" % (self.label_of(b), short_url(b["url"])))
        elif kind == "more":
            self.SetToolTip('More bookmarks')
        else:
            self.UnsetToolTip()
        self.Refresh()

    def calm(self):

        if self.hot != (None, None):
            self.hot = (None, None)
            self.SetCursor(wx.Cursor(wx.CURSOR_ARROW))
            self.UnsetToolTip()
            self.Refresh()

    def popup(self, menu, pos):

        self.PopupMenu(menu, pos)
        menu.Destroy()
        self.calm()

    def on_click(self, e):
        kind, i = self.hit(e.GetPosition())
        frame, below = self.frame(), self.GetSize().height
        if kind == "cell":
            frame.open_bookmark(self.cells[i][2]["url"], e.CmdDown())
        elif kind == "more":
            frame.show_overflow_menu(self, wx.Point(self.more[0], below))
        elif kind == "other":
            frame.show_other_menu(self, wx.Point(self.other[0], below))

    def on_middle(self, e):
        kind, i = self.hit(e.GetPosition())
        if kind == "cell":
            self.frame().open_bookmark(self.cells[i][2]["url"], True)

    def on_context(self, e):
        pos = e.GetPosition()
        kind, i = self.hit(pos)
        if kind == "cell":
            self.frame().show_item_menu(self, self.cells[i][2], pos, self.cells[i][0])
        else:
            self.frame().show_bar_menu(self, pos)


# --- Progress bar and resource monitor ---
class ProgressBar(wx.Panel):


    def __init__(self, parent):
        super().__init__(parent, size=parent.FromDIP(wx.Size(-1, 3)))
        self.value = 0.0
        self.SetBackgroundStyle(wx.BG_STYLE_PAINT)
        self.Bind(wx.EVT_PAINT, self.on_paint)

    def set(self, value):
        self.value = value
        self.Refresh()

    def on_paint(self, _):
        frame = self.GetTopLevelParent()
        p = frame.pal
        dc = wx.AutoBufferedPaintDC(self)
        dc.SetBackground(wx.Brush(p["bg"]))
        dc.Clear()
        w, h = self.GetClientSize()
        x0, span = 0, w
        dc.SetPen(wx.TRANSPARENT_PEN)
        if frame.split:
            span = w // 2
            x0 = span * frame.active_slot
            dc.SetBrush(wx.Brush(p["pane_off"]))
            dc.DrawRectangle(0, 0, w, h)
            dc.SetBrush(wx.Brush(p["pane_on"]))
            dc.DrawRectangle(x0, 0, span, h)
        if self.value > 0:
            dc.SetBrush(wx.Brush(p["progress"]))
            dc.DrawRectangle(x0, 0, int(span * self.value), h)


class StatusStrip(wx.Panel):


    LINK = 'Network speed test'

    def __init__(self, parent):
        super().__init__(parent, size=parent.FromDIP(wx.Size(-1, 26)))
        self.text, self.link_x = 'Measuring…', 0
        self.SetBackgroundStyle(wx.BG_STYLE_PAINT)
        self.Bind(wx.EVT_PAINT, self.on_paint)
        self.Bind(wx.EVT_LEFT_UP, self.on_click)
        self.Bind(wx.EVT_SIZE, lambda e: (self.Refresh(), e.Skip()))

    def set_text(self, text):
        self.text = text
        self.Refresh()

    def on_paint(self, _):
        p = self.GetTopLevelParent().pal
        dc = wx.AutoBufferedPaintDC(self)
        dc.SetBackground(wx.Brush(p["strip_bg"]))
        dc.Clear()
        w, h = self.GetClientSize()
        dc.SetPen(wx.Pen(p["strip_line"]))
        dc.DrawLine(0, 0, w, 0)
        dc.SetFont(self.GetFont())
        tw, th = dc.GetTextExtent(self.LINK)
        self.link_x = w - tw - self.FromDIP(12)
        y = (h - th) // 2
        dc.SetTextForeground(p["strip_fg"])
        dc.DrawText(fit(dc, self.text, max(0, self.link_x - self.FromDIP(24))), self.FromDIP(12), y)
        dc.SetTextForeground(p["strip_link"])
        dc.DrawText(self.LINK, self.link_x, y)

    def on_click(self, e):
        if e.GetX() >= self.link_x:
            self.GetTopLevelParent().run_speed_test()


# ======================================================================================================================
# 13. CUSTOM-DRAWN DIALOG CONTROLS

# ======================================================================================================================

def dialog_palette(dark, custom=None, data=False):

    p = palette(dark, custom)
    if data:
        p.update(bg=p["data_bg"], field=p["data_card"], fg=p["data_fg"], muted=p["data_muted"], hover=p["data_line"], accent=p["data_accent"])
    accent = hexstr(p["accent"])
    p.update(side=mix(p["bg"], p["field"], 0.6), card=p["field"], off=mix(p["field"], p["muted"], 0.38),
             on_accent=wx.Colour("#FFFFFF" if contrast(accent, "#FFFFFF") >= contrast(accent, "#000000") else "#000000"),
             good=wx.Colour(95, 205, 140) if dark else wx.Colour(30, 130, 76),
             bad=wx.Colour(245, 125, 105) if dark else wx.Colour(190, 50, 30))
    return p


class Painted(wx.Control):


    def __init__(self, parent, size, back="card", wants_chars=False):
        super().__init__(parent, size=size, style=wx.BORDER_NONE | (wx.WANTS_CHARS if wants_chars else 0))
        self.back, self.focus, self.over, self.hot = back, False, False, -1
        self.SetMinSize(size)
        self.SetBackgroundStyle(wx.BG_STYLE_PAINT)
        self.Bind(wx.EVT_PAINT, self.on_paint)
        self.Bind(wx.EVT_ENTER_WINDOW, lambda e: self.hover(True))
        self.Bind(wx.EVT_LEAVE_WINDOW, lambda e: self.hover(False))
        self.Bind(wx.EVT_SET_FOCUS, lambda e: self.focused(True))
        self.Bind(wx.EVT_KILL_FOCUS, lambda e: self.focused(False))
        self.Bind(wx.EVT_KEY_DOWN, self.on_key)

    def AcceptsFocus(self):
        return self.IsEnabled() and self.IsShown()

    def AcceptsFocusFromKeyboard(self):
        return self.AcceptsFocus()

    def Enable(self, enable=True):
        done = super().Enable(enable)
        self.Refresh()
        return done

    def hover(self, on):
        self.over = on
        if not on:
            self.hot = -1
        self.Refresh()

    def focused(self, on):
        self.focus = on
        self.Refresh()

    def fire(self, kind, value=0):

        e = wx.CommandEvent(kind, self.GetId())
        e.SetEventObject(self)
        e.SetInt(value)
        self.GetEventHandler().ProcessEvent(e)

    def on_key(self, e):
        code = e.GetKeyCode()
        if code == wx.WXK_TAB:
            self.Navigate(wx.NavigationKeyEvent.IsBackward if e.ShiftDown() else wx.NavigationKeyEvent.IsForward)
        elif not (self.IsEnabled() and self.key(code)):
            e.Skip()

    def key(self, code):

        return False

    def ring(self, gc, x, y, w, h, r, p):
        gc.SetPen(wx.Pen(p["accent"], 2))
        gc.SetBrush(wx.TRANSPARENT_BRUSH)
        gc.DrawRoundedRectangle(x, y, w, h, r)

    def on_paint(self, _):
        p = self.GetTopLevelParent().pal
        dc = wx.AutoBufferedPaintDC(self)
        dc.SetBackground(wx.Brush(p[self.back]))
        dc.Clear()
        w, h = self.GetClientSize()
        gc = wx.GraphicsContext.Create(dc)
        if gc is not None and w > 2 and h > 2:
            self.draw(gc, w, h, p)

    def draw(self, gc, w, h, p):
        pass


class Switch(Painted):


    def __init__(self, parent, value=False, back="card"):
        super().__init__(parent, parent.FromDIP(wx.Size(44, 26)), back)
        self.on = bool(value)
        self.SetCursor(wx.Cursor(wx.CURSOR_HAND))
        self.Bind(wx.EVT_LEFT_UP, lambda e: self.flip())

    def GetValue(self):
        return self.on

    def SetValue(self, value):
        self.on = bool(value)
        self.Refresh()

    def flip(self):
        if self.IsEnabled():
            self.on = not self.on
            self.Refresh()
            self.fire(wx.wxEVT_CHECKBOX, int(self.on))

    def key(self, code):
        if code in (wx.WXK_SPACE, wx.WXK_RETURN, wx.WXK_NUMPAD_ENTER):
            self.flip()
            return True
        return False

    def draw(self, gc, w, h, p):
        d, ok = self.FromDIP, self.IsEnabled()
        track = p["accent"] if self.on else p["off"]
        knob = wx.Colour(255, 255, 255)
        if not ok:
            track, knob = mix(track, p[self.back], 0.55), mix(knob, p[self.back], 0.35)
        m = d(3)
        tw, th = w - 2 * m, h - 2 * m
        gc.SetPen(wx.TRANSPARENT_PEN)
        gc.SetBrush(wx.Brush(track))
        gc.DrawRoundedRectangle(m, m, tw, th, th / 2)
        k = th - d(6)
        gc.SetBrush(wx.Brush(knob))
        gc.DrawEllipse(m + tw - d(3) - k if self.on else m + d(3), m + d(3), k, k)
        if self.focus:
            self.ring(gc, 1, 1, w - 2, h - 2, (h - 2) / 2, p)


class Btn(Painted):


    def __init__(self, parent, text, kind="normal", back="card", small=False):
        d = parent.FromDIP
        size = wx.Size(text_width(parent, text) + d(24 if small else 32), d(28 if small else 34))
        super().__init__(parent, size, back)
        self.text, self.kind, self.down = text, kind, False
        self.SetCursor(wx.Cursor(wx.CURSOR_HAND))
        self.Bind(wx.EVT_LEFT_DOWN, self.on_down)
        self.Bind(wx.EVT_LEFT_UP, self.on_up)

    def hover(self, on):
        if not on:
            self.down = False
        super().hover(on)

    def on_down(self, e):
        self.down = self.IsEnabled()
        self.Refresh()

    def on_up(self, e):
        fire, self.down = self.down and self.IsEnabled(), False
        self.Refresh()
        if fire:
            self.fire(wx.wxEVT_BUTTON)

    def key(self, code):
        if code in (wx.WXK_SPACE, wx.WXK_RETURN, wx.WXK_NUMPAD_ENTER):
            self.fire(wx.wxEVT_BUTTON)
            return True
        return False

    def draw(self, gc, w, h, p):
        ok, lit = self.IsEnabled(), self.over and self.IsEnabled()
        if self.kind in ("primary", "alert"):
            fill = p["accent"] if self.kind == "primary" else p["bad"]
            ink = p["on_accent"] if self.kind == "primary" else wx.Colour(
                "#FFFFFF" if contrast(hexstr(fill), "#FFFFFF") >= contrast(hexstr(fill), "#000000") else "#000000")
            if self.down:
                fill = mix(fill, wx.BLACK, 0.25)
            elif lit:
                fill = mix(fill, wx.BLACK, 0.12)
            edge = fill
        else:
            fill = p["bg"] if self.back != "bg" else p["field"]
            edge, ink = p["hover"], p["fg"]
            if self.kind == "danger":
                edge, ink = mix(p["hover"], p["bad"], 0.55), p["bad"]
            if self.down:
                fill = mix(fill, p["fg"], 0.14)
            elif lit:
                fill = mix(fill, p["fg"], 0.07)
        if not ok:
            fill, ink = mix(fill, p[self.back], 0.5), mix(ink, p[self.back], 0.55)
            edge = mix(edge, p[self.back], 0.5)
        gc.SetPen(wx.Pen(edge, 1))
        gc.SetBrush(wx.Brush(fill))
        gc.DrawRoundedRectangle(0.5, 0.5, w - 1, h - 1, self.FromDIP(8))
        gc.SetFont(self.GetFont(), ink)
        tw, th = gc.GetTextExtent(self.text)[:2]
        gc.DrawText(self.text, (w - tw) / 2, (h - th) / 2)
        if self.focus:
            self.ring(gc, 1, 1, w - 2, h - 2, self.FromDIP(8), p)


class Segmented(Painted):


    def __init__(self, parent, choices, selection=0, back="card"):
        d = parent.FromDIP
        widths = [max(d(52), text_width(parent, c) + d(28)) for c in choices]
        super().__init__(parent, wx.Size(sum(widths) + d(6), d(34)), back, wants_chars=True)
        self.widths, self.choices, self.sel = widths, list(choices), selection
        self.SetCursor(wx.Cursor(wx.CURSOR_HAND))
        self.Bind(wx.EVT_LEFT_UP, self.on_click)
        self.Bind(wx.EVT_MOTION, self.on_move)

    def GetSelection(self):
        return self.sel

    def SetSelection(self, i):
        self.sel = i
        self.Refresh()

    def index_at(self, x):
        x -= self.FromDIP(3)
        for i, width in enumerate(self.widths):
            if x < width:
                return i if x >= 0 else -1
            x -= width
        return -1

    def on_move(self, e):
        hot = self.index_at(e.GetX())
        if hot != self.hot:
            self.hot = hot
            self.Refresh()

    def choose(self, i):
        if self.IsEnabled() and 0 <= i < len(self.choices) and i != self.sel:
            self.sel = i
            self.Refresh()
            self.fire(wx.wxEVT_CHOICE, i)

    def on_click(self, e):
        self.choose(self.index_at(e.GetX()))

    def key(self, code):
        if code in (wx.WXK_LEFT, wx.WXK_UP):
            self.choose(self.sel - 1)
        elif code in (wx.WXK_RIGHT, wx.WXK_DOWN):
            self.choose(self.sel + 1)
        else:
            return False
        return True

    def draw(self, gc, w, h, p):
        d, ok = self.FromDIP, self.IsEnabled()
        gc.SetPen(wx.Pen(p["hover"], 1))
        gc.SetBrush(wx.Brush(p["bg"]))
        gc.DrawRoundedRectangle(0.5, 0.5, w - 1, h - 1, d(9))
        x = d(3)
        for i, (label, width) in enumerate(zip(self.choices, self.widths)):
            sel = i == self.sel
            ink = p["on_accent"] if sel else p["fg"]
            if sel or (i == self.hot and ok):
                gc.SetPen(wx.TRANSPARENT_PEN)
                gc.SetBrush(wx.Brush(p["accent"] if sel else mix(p["bg"], p["fg"], 0.08)))
                gc.DrawRoundedRectangle(x, d(3), width, h - d(6), d(7))
            if not ok:
                ink = mix(ink, p["bg"], 0.55)
            gc.SetFont(self.GetFont(), ink)
            tw, th = gc.GetTextExtent(label)[:2]
            gc.DrawText(label, x + (width - tw) / 2, (h - th) / 2)
            x += width
        if self.focus:
            self.ring(gc, 1, 1, w - 2, h - 2, d(9), p)


class Slider(Painted):


    def __init__(self, parent, value, low, high, width=190, back="card"):
        super().__init__(parent, parent.FromDIP(wx.Size(width, 30)), back, wants_chars=True)
        self.low, self.high, self.value, self.drag = low, high, max(low, min(high, value)), False
        self.SetCursor(wx.Cursor(wx.CURSOR_HAND))
        self.Bind(wx.EVT_LEFT_DOWN, self.on_down)
        self.Bind(wx.EVT_LEFT_UP, self.on_up)
        self.Bind(wx.EVT_MOTION, self.on_move)
        self.Bind(wx.EVT_MOUSE_CAPTURE_LOST, lambda e: setattr(self, "drag", False))

    def GetValue(self):
        return self.value

    def SetValue(self, value):
        self.value = max(self.low, min(self.high, value))
        self.Refresh()

    def edge(self):
        return self.FromDIP(11)

    def set_from(self, x):
        m = self.edge()
        span = max(1, self.GetClientSize()[0] - 2 * m)
        self.move(self.low + round((x - m) / span * (self.high - self.low)))

    def move(self, value):
        value = max(self.low, min(self.high, value))
        if value != self.value:
            self.value = value
            self.Refresh()
            self.fire(wx.wxEVT_SLIDER, value)

    def on_down(self, e):
        if self.IsEnabled():
            self.drag = True
            self.CaptureMouse()
            self.set_from(e.GetX())

    def on_move(self, e):
        if self.drag and e.LeftIsDown():
            self.set_from(e.GetX())

    def on_up(self, e):
        if self.drag:
            self.drag = False
            if self.HasCapture():
                self.ReleaseMouse()

    def key(self, code):
        step = max(1, (self.high - self.low) // 10)
        moves = {wx.WXK_LEFT: -1, wx.WXK_DOWN: -1, wx.WXK_RIGHT: 1, wx.WXK_UP: 1, wx.WXK_PAGEUP: step,
                 wx.WXK_PAGEDOWN: -step}
        if code in moves:
            self.move(self.value + moves[code])
        elif code == wx.WXK_HOME:
            self.move(self.low)
        elif code == wx.WXK_END:
            self.move(self.high)
        else:
            return False
        return True

    def draw(self, gc, w, h, p):
        d, ok = self.FromDIP, self.IsEnabled()
        m, cy, th = self.edge(), h / 2, d(5)
        x = m + (w - 2 * m) * (self.value - self.low) / max(1, self.high - self.low)
        base = p["off"] if ok else mix(p["off"], p[self.back], 0.5)
        fill = p["accent"] if ok else base
        gc.SetPen(wx.TRANSPARENT_PEN)
        gc.SetBrush(wx.Brush(base))
        gc.DrawRoundedRectangle(m, cy - th / 2, w - 2 * m, th, th / 2)
        gc.SetBrush(wx.Brush(fill))
        gc.DrawRoundedRectangle(m, cy - th / 2, max(th, x - m), th, th / 2)
        r = d(8)
        if self.focus:
            gc.SetBrush(wx.Brush(mix(p[self.back], p["accent"], 0.3)))
            gc.DrawEllipse(x - r - d(3), cy - r - d(3), 2 * r + d(6), 2 * r + d(6))
        gc.SetPen(wx.Pen(fill, 2))
        gc.SetBrush(wx.Brush(wx.Colour(255, 255, 255) if ok else mix(wx.Colour(255, 255, 255), p[self.back], 0.4)))
        gc.DrawEllipse(x - r, cy - r, 2 * r, 2 * r)


class RadioList(Painted):


    def __init__(self, parent, items, selection=0, back="card", width=320):
        row = parent.FromDIP(58)
        super().__init__(parent, wx.Size(parent.FromDIP(width), row * len(items)), back, wants_chars=True)
        self.row, self.items, self.sel = row, list(items), selection
        self.SetCursor(wx.Cursor(wx.CURSOR_HAND))
        self.Bind(wx.EVT_LEFT_UP, lambda e: self.choose(e.GetY() // self.row))
        self.Bind(wx.EVT_MOTION, self.on_move)

    def GetSelection(self):
        return self.sel

    def SetSelection(self, i):
        self.sel = i
        self.Refresh()

    def on_move(self, e):
        hot = e.GetY() // self.row
        if hot != self.hot:
            self.hot = hot
            self.Refresh()

    def choose(self, i):
        if self.IsEnabled() and 0 <= i < len(self.items) and i != self.sel:
            self.sel = i
            self.Refresh()
            self.fire(wx.wxEVT_LISTBOX, i)

    def key(self, code):
        if code in (wx.WXK_UP, wx.WXK_LEFT):
            self.choose(self.sel - 1)
        elif code in (wx.WXK_DOWN, wx.WXK_RIGHT):
            self.choose(self.sel + 1)
        else:
            return False
        return True

    def draw(self, gc, w, h, p):
        d, ok = self.FromDIP, self.IsEnabled()
        bold = self.GetFont().Bold()
        room = w - d(52) - d(16)
        for i, (name, desc) in enumerate(self.items):
            y, sel = i * self.row, i == self.sel
            if sel or (i == self.hot and ok):
                gc.SetBrush(wx.Brush(mix(p["card"], p["accent"], 0.13) if sel else mix(p["card"], p["fg"], 0.05)))
                gc.SetPen(wx.Pen(mix(p["card"], p["accent"], 0.55), 1) if sel else wx.TRANSPARENT_PEN)
                gc.DrawRoundedRectangle(d(6), y + d(3), w - d(12), self.row - d(6), d(9))
            ink, dim, ring = p["fg"], p["muted"], p["accent"] if sel else p["muted"]
            if not ok:
                ink, dim, ring = (mix(c, p["card"], 0.55) for c in (ink, dim, ring))
            cy, r = y + self.row / 2, d(8)
            gc.SetPen(wx.Pen(ring, 2))
            gc.SetBrush(wx.TRANSPARENT_BRUSH)
            gc.DrawEllipse(d(28) - r, cy - r, 2 * r, 2 * r)
            if sel:
                gc.SetPen(wx.TRANSPARENT_PEN)
                gc.SetBrush(wx.Brush(ring))
                gc.DrawEllipse(d(28) - d(4), cy - d(4), d(8), d(8))
            gc.SetFont(self.GetFont(), dim)
            while len(desc) > 1 and gc.GetTextExtent(desc)[0] > room:
                desc = desc[:-2].rstrip() + "…"
            gc.SetFont(bold, ink)
            nh = gc.GetTextExtent(name)[1]
            gc.SetFont(self.GetFont(), dim)
            dh = gc.GetTextExtent(desc)[1]
            top = cy - (nh + dh + d(2)) / 2
            gc.SetFont(bold, ink)
            gc.DrawText(name, d(52), top)
            gc.SetFont(self.GetFont(), dim)
            gc.DrawText(desc, d(52), top + nh + d(2))
        if self.focus:
            self.ring(gc, 1, 1, w - 2, h - 2, d(10), p)


class SideNav(Painted):


    def __init__(self, parent, names, change):
        row = parent.FromDIP(42)
        super().__init__(parent, wx.Size(parent.FromDIP(200), row * len(names) + parent.FromDIP(8)),
                         "side", wants_chars=True)
        self.row, self.names, self.change, self.sel = row, list(names), change, 0
        self.SetCursor(wx.Cursor(wx.CURSOR_HAND))
        self.Bind(wx.EVT_LEFT_UP, lambda e: self.select(self.index_at(e.GetY())))
        self.Bind(wx.EVT_MOTION, self.on_move)

    def index_at(self, y):
        i = (y - self.FromDIP(4)) // self.row
        return i if 0 <= i < len(self.names) else -1

    def on_move(self, e):
        hot = self.index_at(e.GetY())
        if hot != self.hot:
            self.hot = hot
            self.Refresh()

    def select(self, i):
        if 0 <= i < len(self.names) and i != self.sel:
            self.sel = i
            self.Refresh()
            self.change(i)

    def key(self, code):
        if code in (wx.WXK_UP, wx.WXK_LEFT):
            self.select(self.sel - 1)
        elif code in (wx.WXK_DOWN, wx.WXK_RIGHT):
            self.select(self.sel + 1)
        else:
            return False
        return True

    def draw(self, gc, w, h, p):
        d = self.FromDIP
        bold = self.GetFont().Bold()
        for i, name in enumerate(self.names):
            y, sel = d(4) + i * self.row, i == self.sel
            if sel or i == self.hot:
                gc.SetPen(wx.TRANSPARENT_PEN)
                gc.SetBrush(wx.Brush(mix(p["side"], p["fg"], 0.09 if sel else 0.045)))
                gc.DrawRoundedRectangle(d(10), y, w - d(20), self.row - d(4), d(9))
            if sel:
                gc.SetBrush(wx.Brush(p["accent"]))
                gc.DrawRoundedRectangle(d(10), y + (self.row - d(4) - d(18)) / 2, d(4), d(18), d(2))
            gc.SetFont(bold if sel else self.GetFont(), p["fg"] if sel or i == self.hot else p["muted"])
            th = gc.GetTextExtent(name)[1]
            gc.DrawText(name, d(28), y + (self.row - d(4) - th) / 2)
        if self.focus:
            self.ring(gc, 3, 3, w - 6, h - 6, d(10), p)


class Card(wx.Panel):


    def __init__(self, parent):
        super().__init__(parent)
        self.SetBackgroundStyle(wx.BG_STYLE_PAINT)
        self.stack, self.count = wx.BoxSizer(wx.VERTICAL), 0
        self.SetSizer(self.stack)
        self.Bind(wx.EVT_PAINT, self.on_paint)

    def on_paint(self, _):
        p = self.GetTopLevelParent().pal
        dc = wx.AutoBufferedPaintDC(self)
        dc.SetBackground(wx.Brush(p["bg"]))
        dc.Clear()
        w, h = self.GetClientSize()
        gc = wx.GraphicsContext.Create(dc)
        if gc is not None:
            gc.SetPen(wx.Pen(p["hover"], 1))
            gc.SetBrush(wx.Brush(p["card"]))
            gc.DrawRoundedRectangle(0.5, 0.5, w - 1, h - 1, self.FromDIP(11))

    def add(self, item, pad=14, grow=0):

        d = self.FromDIP
        if self.count:
            self.stack.Add(rule(self, self.GetTopLevelParent().pal["hover"]), 0, wx.EXPAND | wx.LEFT | wx.RIGHT, d(16))
        self.stack.Add(item, grow, wx.EXPAND | (wx.ALL if pad else 0), d(pad))
        self.count += 1


# ======================================================================================================================
# 14. DIALOGS

# ======================================================================================================================

# --- Bookmark ---------------------------------------------------------------------------------------------------------
class BookmarkDialog(wx.Dialog):


    FOLDERS = ("Thanh bookmark", 'Other bookmarks')

    def __init__(self, parent, item, added, dark, colors):
        super().__init__(parent, title='Bookmark added' if added else 'Edit bookmark')
        d = self.FromDIP
        p = dialog_palette(dark, colors)
        self.pal, self.removed = p, False
        self.SetBackgroundColour(p["bg"])
        paint_titlebar(self, hexstr(p["title_bg"]), hexstr(p["title_fg"]))

        self.name = FieldBox(self, item["title"], enter=True)
        self.name.SetMinSize(wx.Size(d(300), self.name.GetMinSize().height))
        self.folder = Segmented(self, list(self.FOLDERS), 1 if item.get("folder") == Bookmarks.OTHER else 0, back="bg")
        done, remove = Btn(self, "Xong", "primary", back="bg"), Btn(self, 'Delete', back="bg")
        grid = wx.FlexGridSizer(2, d(12), d(12))
        grid.AddGrowableCol(1)
        grid.Add(self.caption('Name'), 0, wx.ALIGN_CENTER_VERTICAL)
        grid.Add(self.name, 1, wx.EXPAND)
        grid.Add(self.caption('Folder'), 0, wx.ALIGN_CENTER_VERTICAL)
        grid.Add(self.folder, 0)
        buttons = wx.BoxSizer(wx.HORIZONTAL)
        buttons.AddStretchSpacer()
        buttons.Add(remove, 0, wx.RIGHT, d(8))
        buttons.Add(done)
        col = wx.BoxSizer(wx.VERTICAL)
        col.Add(grid, 0, wx.EXPAND | wx.ALL, d(20))
        col.Add(buttons, 0, wx.EXPAND | wx.LEFT | wx.RIGHT | wx.BOTTOM, d(20))
        self.SetSizerAndFit(col)
        done.Bind(wx.EVT_BUTTON, lambda e: self.EndModal(wx.ID_OK))
        remove.Bind(wx.EVT_BUTTON, lambda e: self.drop())
        self.name.edit.Bind(wx.EVT_TEXT_ENTER, lambda e: self.EndModal(wx.ID_OK))
        self.Bind(wx.EVT_CHAR_HOOK, lambda e: self.EndModal(wx.ID_OK) if e.GetKeyCode() == wx.WXK_ESCAPE else e.Skip())
        self.name.SetFocus()
        self.name.SelectAll()

    def caption(self, text):
        t = wx.StaticText(self, label=text)
        t.SetForegroundColour(self.pal["muted"])
        t.SetBackgroundColour(self.pal["bg"])
        return t

    def drop(self):
        self.removed = True
        self.EndModal(wx.ID_OK)

    def title(self):

        return " ".join(self.name.GetValue().split())

    def folder_key(self):
        return Bookmarks.OTHER if self.folder.GetSelection() == 1 else Bookmarks.BAR

    def place_at(self, point):

        w, h = self.GetSize()
        area = wx.GetClientDisplayRect()
        self.SetPosition(wx.Point(max(area.x, min(point.x, area.x + area.width - w)),
                                  max(area.y, min(point.y, area.y + area.height - h))))


# --- Shortcut assignment ---
class KeyDialog(wx.Dialog):


    def __init__(self, parent, what):
        super().__init__(parent, title='Assign shortcut')
        self.combo = None
        intro = wx.StaticText(self, label='Press the key combination you want to assign to “%s”,\nfor example Ctrl+Shift+K, Alt+1, or F7.' % what)
        self.shown = wx.TextCtrl(self, style=wx.TE_READONLY | wx.TE_CENTRE, size=self.FromDIP(wx.Size(320, -1)))
        font = self.shown.GetFont()
        font.SetPointSize(font.GetPointSize() + 3)
        self.shown.SetFont(font)
        self.msg = wx.StaticText(self, label="", size=self.FromDIP(wx.Size(320, 36)), style=wx.ST_NO_AUTORESIZE)
        self.msg.SetForegroundColour(wx.Colour(190, 50, 30))
        self.ok = wx.Button(self, wx.ID_OK, 'Use this key')
        self.ok.SetDefault()
        self.ok.Enable(False)
        cancel = wx.Button(self, wx.ID_CANCEL, 'Cancel')
        row = wx.BoxSizer(wx.HORIZONTAL)
        row.AddStretchSpacer()
        row.Add(self.ok, 0, wx.RIGHT, self.FromDIP(6))
        row.Add(cancel)
        pad = self.FromDIP(12)
        col = wx.BoxSizer(wx.VERTICAL)
        col.Add(intro, 0, wx.ALL, pad)
        col.Add(self.shown, 0, wx.LEFT | wx.RIGHT | wx.EXPAND, pad)
        col.Add(self.msg, 0, wx.ALL, pad)
        col.Add(row, 0, wx.LEFT | wx.RIGHT | wx.BOTTOM | wx.EXPAND, pad)
        self.SetSizerAndFit(col)
        self.CentreOnParent()
        self.Bind(wx.EVT_CHAR_HOOK, self.on_key)
        self.shown.SetFocus()

    def on_key(self, e):
        code, ctrl, shift, alt = e.GetKeyCode(), e.CmdDown(), e.ShiftDown(), e.AltDown()
        combo = combo_from_wx(code, ctrl, shift, alt)
        nav = (wx.WXK_TAB, wx.WXK_RETURN, wx.WXK_NUMPAD_ENTER, wx.WXK_ESCAPE, wx.WXK_SPACE)
        if combo is None or (code in nav and not (ctrl or alt)):
            e.Skip()
            return
        why = combo_error(combo)
        self.shown.ChangeValue(pretty(combo))
        self.msg.SetLabel(why)
        self.msg.Wrap(self.FromDIP(320))
        self.combo = None if why else combo
        self.ok.Enable(not why)


# --- Settings ---
class ColorPreview(wx.Panel):


    def __init__(self, parent, size):
        super().__init__(parent, size=size)
        self.SetBackgroundStyle(wx.BG_STYLE_PAINT)
        self.c = {}
        base = self.GetFont()
        face = "Segoe UI Symbol" if sys.platform == "win32" else base.GetFaceName()
        self.icons = wx.Font(base.GetPointSize() + 2, wx.FONTFAMILY_DEFAULT, wx.FONTSTYLE_NORMAL, wx.FONTWEIGHT_NORMAL,
                             False, face)
        self.Bind(wx.EVT_PAINT, self.on_paint)

    def set_colors(self, hexes):
        self.c = {k: wx.Colour(v) for k, v in hexes.items()}
        self.Refresh()

    def on_paint(self, _):
        dc = wx.AutoBufferedPaintDC(self)
        c = self.c
        if not c:
            return
        w, h = self.GetClientSize()
        d, font = self.FromDIP, self.GetFont()

        def box(role, x, y, bw, bh, r=0):
            dc.SetBrush(wx.Brush(role if isinstance(role, wx.Colour) else c[role]))
            dc.SetPen(wx.TRANSPARENT_PEN)
            if r:
                dc.DrawRoundedRectangle(x, y, bw, bh, r)
            else:
                dc.DrawRectangle(x, y, bw, bh)

        def pic(role, name, x, y0, y1, size=16):
            colour = role if isinstance(role, wx.Colour) else c[role]
            bmp = icon_bitmap(name, d(size), colour)
            if bmp is None:
                return text(role, ICON_CHARS.get(name, "?"), x, y0, y1, True)
            dc.DrawBitmap(bmp, x, y0 + (y1 - y0 - bmp.GetHeight()) // 2, True)

        def text(role, s, x, y0, y1, icon=False):
            dc.SetFont(self.icons if icon else font)
            dc.SetTextForeground(role if isinstance(role, wx.Colour) else c[role])
            dc.DrawText(s, x, y0 + (y1 - y0 - dc.GetTextExtent(s)[1]) // 2)

        title_h, tab_h, bar_h, mark_h, line_h, strip_h = d(22), d(24), d(36), d(22), d(3), d(22)
        page_h = max(0, h - title_h - tab_h - bar_h - mark_h - line_h - strip_h)
        half, gap, y = w // 2, d(3), 0
        box("title_bg", 0, y, w, title_h)
        box(wx.Colour(0, 170, 190), d(7), y + d(6), d(10), d(10), d(3))
        text("title_fg", 'New Tab — Lite', d(24), y, y + title_h)

        dc.SetPen(wx.Pen(wx.Colour("#FFFFFF" if light_buttons(hexstr(c["title_bg"])) else "#000000"), 1))
        dc.SetBrush(wx.TRANSPARENT_BRUSH)
        cy, s = y + title_h // 2, d(4)
        dc.DrawLine(w - d(75) - s, cy, w - d(75) + s + 1, cy)
        dc.DrawRectangle(w - d(45) - s, cy - s, 2 * s + 1, 2 * s + 1)
        dc.DrawLine(w - d(15) - s, cy - s, w - d(15) + s + 1, cy + s + 1)
        dc.DrawLine(w - d(15) - s, cy + s, w - d(15) + s + 1, cy - s - 1)
        y += title_h
        box("tab_bg", 0, y, w, tab_h)
        box("tab_on", d(4), y + d(3), d(100), tab_h - d(3), d(7))
        text("tab_fg", 'Home', d(14), y, y + tab_h)
        pic("tab_fg", "close", d(86), y, y + tab_h, 10)
        box("tab_pair", d(108), y + d(3), d(100), tab_h - d(3), d(7))
        text("tab_fg", 'News', d(118), y, y + tab_h)
        pic("tab_fg", "close", d(190), y, y + tab_h, 10)
        text("tab_dim", "Video", d(222), y, y + tab_h)
        pic("tab_dim", "close", d(294), y, y + tab_h, 10)
        pic("tab_fg", "new_tab", d(322), y, y + tab_h, 14)
        y += tab_h
        box("bg", 0, y, w, bar_h)
        pic("tool_fg", "back", d(10), y, y + bar_h, 18)
        pic("tool_off", "forward", d(38), y, y + bar_h, 18)
        fx0, fx1 = d(66), w - d(82)
        box("url_bg", fx0, y + d(5), max(0, fx1 - fx0), bar_h - d(10), d(8))
        text("url_fg", "lite.example/trang-chu", fx0 + d(10), y, y + bar_h)
        pic("tool_on", "star_filled", w - d(74), y, y + bar_h, 18)
        box("tool_hover", w - d(42), y + d(3), d(30), bar_h - d(6), d(7))
        pic("tool_fg", "more", w - d(36), y, y + bar_h, 18)
        y += bar_h
        box("bg", 0, y, w, mark_h)
        mx = d(8)
        for k, (name, tint) in enumerate((('News', wx.Colour(0, 150, 170)), ("Video", wx.Colour(220, 80, 60)),
                                          ('Learning', wx.Colour(90, 160, 80)))):
            if k == 0:
                box("tool_hover", mx, y + d(2), d(72), mark_h - d(4), d(7))
            box(tint, mx + d(8), y + (mark_h - d(10)) // 2, d(10), d(10), d(3))
            text("tool_fg", name, mx + d(24), y, y + mark_h)
            mx += d(76)
        y += mark_h
        box("pane_off", 0, y, w, line_h)
        box("pane_on", 0, y, half, line_h)
        box("progress", 0, y, int(half * 0.55), line_h)
        y += line_h
        box("gap", 0, y, w, page_h)
        page = wx.Colour(255, 255, 255)
        pw = (w - gap) // 2
        box(page, 0, y, pw, page_h)
        box(page, pw + gap, y, w - pw - gap, page_h)
        for x0 in (0, pw + gap):
            text(wx.Colour(130, 130, 130), "Trang web", x0 + d(10), y, y + page_h)
        y += page_h
        box("strip_bg", 0, y, w, h - y)
        box("strip_line", 0, y, w, 1)
        text("strip_fg", "CPU 3.1%   ·   RAM 412 MB   ·   GPU 5%", d(10), y, h)
        link = 'Network speed test'
        dc.SetFont(font)
        text("strip_link", link, w - dc.GetTextExtent(link)[0] - d(10), y, h)


_logo_cache = {}


def logo_image(name, height):

    height = max(1, int(height))
    key = (name, height)
    if key not in _logo_cache:
        info = None
        try:
            image = wx.Image(str(resource("ui/logos") / name), wx.BITMAP_TYPE_PNG)
            if image.IsOk():
                if not image.HasAlpha():
                    image.InitAlpha()
                width = max(1, round(image.GetWidth() * height / image.GetHeight()))
                image = image.Rescale(width, height, wx.IMAGE_QUALITY_HIGH)
                info = (width, height, bytes(image.GetData()), bytes(image.GetAlpha()))
        except Exception as err:
            log_error('Could not load logo %s: %s' % (name, err))
        _logo_cache[key] = info
    return _logo_cache[key]


def logo_flatten(info, back, tint=None):

    width, height, rgb, alpha = info
    br, bg, bb = back.Red(), back.Green(), back.Blue()
    out = bytearray(len(rgb))
    if tint is not None:
        tr, tg, tb = tint.Red(), tint.Green(), tint.Blue()
    for i, a in enumerate(alpha):
        j = i * 3
        if tint is None:
            r, g, b = rgb[j], rgb[j + 1], rgb[j + 2]
        else:
            r, g, b = tr, tg, tb
        if a == 255:
            out[j], out[j + 1], out[j + 2] = r, g, b
        elif a == 0:
            out[j], out[j + 1], out[j + 2] = br, bg, bb
        else:
            out[j] = (r * a + br * (255 - a) + 127) // 255
            out[j + 1] = (g * a + bg * (255 - a) + 127) // 255
            out[j + 2] = (b * a + bb * (255 - a) + 127) // 255
    return wx.Bitmap(wx.Image(width, height, bytes(out)))


class LogoBadge(wx.Panel):


    def __init__(self, parent, info, tint=None):
        size = wx.Size(info[0], info[1])
        super().__init__(parent, size=size, style=wx.BORDER_NONE)
        self.info, self.tint, self.cache = info, tint, (None, None)
        self.SetBackgroundStyle(wx.BG_STYLE_PAINT)
        self.SetMinSize(size)
        self.Bind(wx.EVT_PAINT, self.on_paint)

    def colours(self):

        pal = getattr(self.GetTopLevelParent(), "pal", None) or {}
        back = self.GetParent().GetBackgroundColour()
        tint = None
        if self.tint:
            tint = pal.get(self.tint)
            if tint is None:
                tint = self.GetParent().GetForegroundColour()
        return back, tint

    def bitmap(self):
        back, tint = self.colours()
        key = (back.GetRGB(), tint.GetRGB() if tint is not None else None)
        if self.cache[0] != key:
            self.cache = (key, logo_flatten(self.info, back, tint))
        return self.cache[1]

    def on_paint(self, _event):
        dc = wx.AutoBufferedPaintDC(self)
        dc.SetBackground(wx.Brush(self.GetParent().GetBackgroundColour()))
        dc.Clear()
        w, h = self.GetClientSize()
        bmp = self.bitmap()
        bw, bh = bmp.GetSize()
        dc.DrawBitmap(bmp, (w - bw) // 2, (h - bh) // 2, False)


class ColorSwatch(wx.Panel):


    def __init__(self, parent, colour, on_pick):
        super().__init__(parent, size=parent.FromDIP(wx.Size(34, 25)))
        self.colour, self.on_pick = wx.Colour(colour), on_pick
        self.SetMinSize(parent.FromDIP(wx.Size(34, 25)))
        self.SetBackgroundStyle(wx.BG_STYLE_PAINT)
        self.SetCursor(wx.Cursor(wx.CURSOR_HAND))
        self.SetToolTip('Click to choose a color')
        self.Bind(wx.EVT_PAINT, self.on_paint)
        self.Bind(wx.EVT_LEFT_UP, lambda e: self.on_pick())

    def set_colour(self, value):
        self.colour = wx.Colour(value)
        self.Refresh()

    def on_paint(self, _):
        p = self.GetTopLevelParent().pal
        dc = wx.AutoBufferedPaintDC(self)
        dc.SetBackground(wx.Brush(p["card"]))
        dc.Clear()
        w, h = self.GetClientSize()
        dc.SetPen(wx.Pen(p["fg"], 1))
        dc.SetBrush(wx.Brush(self.colour))
        dc.DrawRoundedRectangle(2, 2, max(1, w - 4), max(1, h - 4), self.FromDIP(5))


class _ThemedScrollBar(wx.Panel):


    def __init__(self, parent):
        super().__init__(parent, style=wx.BORDER_NONE)
        self.SetBackgroundStyle(wx.BG_STYLE_PAINT)
        self.Bind(wx.EVT_PAINT, parent._paint_scrollbar)
        self.Bind(wx.EVT_ENTER_WINDOW, parent._scrollbar_enter)
        self.Bind(wx.EVT_LEAVE_WINDOW, parent._scrollbar_leave)
        self.Bind(wx.EVT_LEFT_DOWN, parent._scrollbar_down)
        self.Bind(wx.EVT_LEFT_UP, parent._scrollbar_up)
        self.Bind(wx.EVT_MOTION, parent._scrollbar_motion)
        self.Bind(wx.EVT_MOUSEWHEEL, parent._on_mousewheel)
        if hasattr(wx, "EVT_MOUSE_CAPTURE_LOST"):
            self.Bind(wx.EVT_MOUSE_CAPTURE_LOST, parent._scrollbar_capture_lost)
        self.SetCursor(wx.Cursor(wx.CURSOR_HAND))


class ThemedScrolledWindow(wx.Panel):


    def __init__(self, parent, style=0):
        super().__init__(parent, style=wx.BORDER_NONE | wx.WANTS_CHARS)
        self._bar_width = max(10, self.FromDIP(12))
        self._scroll_step = max(1, self.FromDIP(10))
        self._offset = 0
        self._virtual_height = 0
        self._viewport_height = 0
        self._dragging = False
        self._drag_y = 0
        self._drag_offset = 0
        self._bar_hover = False
        self._laying_out = False
        self._scroll_colors = {
            "scroll_track": wx.Colour("#202020"),
            "scroll_thumb": wx.Colour("#888888"),
            "scroll_hover": wx.Colour("#BBBBBB"),
        }

        self.content = wx.Panel(self, style=wx.BORDER_NONE)
        self.content.SetBackgroundColour(self.GetBackgroundColour())
        self.scrollbar = _ThemedScrollBar(self)
        self.scrollbar.Hide()
        self.Bind(wx.EVT_SIZE, self._on_size)
        self.Bind(wx.EVT_MOUSEWHEEL, self._on_mousewheel)
        self.Bind(wx.EVT_CHAR_HOOK, self._on_key)
        self.Bind(wx.EVT_WINDOW_DESTROY, self._on_destroy)

    def SetBackgroundColour(self, colour):
        result = super().SetBackgroundColour(colour)
        if hasattr(self, "content"):
            self.content.SetBackgroundColour(colour)
        return result

    def SetScrollRate(self, xstep, ystep):

        self._scroll_step = max(1, int(ystep or xstep or self.FromDIP(10)))

    def SetSizer(self, sizer, deleteOld=True):

        if sizer is None:
            return self.content.SetSizer(None, deleteOld)

        def reparent_items(current):
            for item in current.GetChildren():
                child = item.GetWindow()
                if child is not None:
                    try:
                        owned_here = child.GetParent() is self or child.GetParent() == self
                    except RuntimeError:
                        owned_here = False
                    if owned_here:
                        if child.Reparent(self.content):
                            self._bind_wheel_tree(child)
                nested = item.GetSizer()
                if nested is not None:
                    reparent_items(nested)

        reparent_items(sizer)
        self.content.SetSizer(sizer, deleteOld)
        self.Layout()

    def GetSizer(self):
        return self.content.GetSizer()

    def _bind_wheel_tree(self, window):

        if isinstance(window, (wx.ListCtrl, wx.ListBox, wx.ComboBox, ThemedScrolledWindow)):
            return
        if isinstance(window, wx.TextCtrl) and window.GetWindowStyleFlag() & wx.TE_MULTILINE:
            return
        try:
            window.Bind(wx.EVT_MOUSEWHEEL, self._on_mousewheel)
        except (AttributeError, RuntimeError):
            pass
        for child in window.GetChildren():
            self._bind_wheel_tree(child)

    def Layout(self):
        if self._laying_out or not hasattr(self, "content"):
            return True
        self._laying_out = True
        try:
            width, height = self.GetClientSize()
            self._viewport_height = max(0, int(height))
            content_width = max(0, int(width) - self._bar_width)
            sizer = self.content.GetSizer()
            if sizer is not None:
                try:
                    measured = sizer.CalcMin()
                    min_height = max(0, int(measured.height))
                except (RuntimeError, AttributeError):
                    min_height = 0
            else:
                min_height = 0
            self._virtual_height = max(self._viewport_height, min_height)
            max_offset = max(0, self._virtual_height - self._viewport_height)
            self._offset = min(max(0, self._offset), max_offset)
            self.content.SetSize(0, -self._offset, content_width, self._virtual_height)
            self.content.Layout()

            self.scrollbar.SetPosition((max(0, width - self._bar_width), 0))
            self.scrollbar.SetSize((min(self._bar_width, max(0, width)), max(0, height)))
            self.scrollbar.Show(max_offset > 0 and height > 0 and width > 0)
            self.scrollbar.Refresh()
            return True
        finally:
            self._laying_out = False

    def FitInside(self):

        self.Layout()

    def Scroll(self, x, y):

        self._scroll_to(int(y) * self._scroll_step)

    def GetViewStart(self):
        return (0, int(self._offset // max(1, self._scroll_step)))

    def _scroll_to(self, offset):
        maximum = max(0, self._virtual_height - self._viewport_height)
        offset = min(max(0, int(offset)), maximum)
        if offset == self._offset:
            return
        self._offset = offset
        self.content.SetPosition((0, -self._offset))
        self.scrollbar.Refresh()

    def _on_size(self, event):
        event.Skip()
        self.Layout()

    def _on_mousewheel(self, event):
        try:
            rotation = int(event.GetWheelRotation())
            delta = max(1, abs(int(event.GetWheelDelta())))
        except (AttributeError, TypeError, ValueError):
            event.Skip()
            return
        if rotation == 0 or self._virtual_height <= self._viewport_height:
            event.Skip()
            return
        amount = max(1, round(abs(rotation) / delta * self._scroll_step * 3))
        target = self._offset - amount if rotation > 0 else self._offset + amount
        if target == self._offset:
            event.Skip()
        else:
            self._scroll_to(target)

    def _on_key(self, event):
        focus = wx.Window.FindFocus()
        if isinstance(focus, (wx.TextCtrl, wx.Choice, wx.ComboBox, wx.ListCtrl, wx.ListBox, wx.Button)):
            event.Skip()
            return
        key = event.GetKeyCode()
        page = max(self._scroll_step, int(self._viewport_height * 0.85))
        if key == wx.WXK_PAGEUP:
            self._scroll_to(self._offset - page)
        elif key == wx.WXK_PAGEDOWN:
            self._scroll_to(self._offset + page)
        elif key == wx.WXK_HOME:
            self._scroll_to(0)
        elif key == wx.WXK_END:
            self._scroll_to(self._virtual_height)
        elif key == wx.WXK_UP:
            self._scroll_to(self._offset - self._scroll_step)
        elif key == wx.WXK_DOWN:
            self._scroll_to(self._offset + self._scroll_step)
        else:
            event.Skip()

    def set_scroll_colors(self, colors):
        for key in self._scroll_colors:
            value = colors.get(key) if isinstance(colors, dict) else None
            if isinstance(value, wx.Colour) and value.IsOk():
                self._scroll_colors[key] = wx.Colour(value)
        if hasattr(self, "scrollbar"):
            self.scrollbar.Refresh()

    def _thumb_rect(self):
        width, height = self.scrollbar.GetClientSize()
        if height <= 0 or self._virtual_height <= self._viewport_height:
            return None
        thumb_height = min(height, max(self.FromDIP(26), round(height * self._viewport_height / max(1, self._virtual_height))))
        travel = max(0, height - thumb_height)
        maximum = max(1, self._virtual_height - self._viewport_height)
        top = round(travel * self._offset / maximum)
        thumb_width = min(max(4, self.FromDIP(7 if self._bar_hover or self._dragging else 6)), max(4, width))
        left = max(0, (width - thumb_width) // 2)
        return wx.Rect(left, top, thumb_width, thumb_height)

    def _paint_scrollbar(self, _event):
        dc = wx.AutoBufferedPaintDC(self.scrollbar)
        track = self._scroll_colors["scroll_track"]
        dc.SetBackground(wx.Brush(track))
        dc.Clear()
        rect = self._thumb_rect()
        if rect is None:
            return
        thumb = self._scroll_colors["scroll_hover"] if self._bar_hover or self._dragging else self._scroll_colors["scroll_thumb"]
        dc.SetPen(wx.TRANSPARENT_PEN)
        dc.SetBrush(wx.Brush(thumb))
        dc.DrawRoundedRectangle(rect.x, rect.y, rect.width, rect.height, max(2, rect.width // 2))

    def _scrollbar_enter(self, _event):
        self._bar_hover = True
        self.scrollbar.Refresh()

    def _scrollbar_leave(self, _event):
        if not self._dragging:
            self._bar_hover = False
            self.scrollbar.Refresh()

    def _scrollbar_down(self, event):
        thumb = self._thumb_rect()
        if thumb is None:
            return
        y = event.GetY()
        if thumb.y <= y < thumb.y + thumb.height:
            self._dragging = True
            self._drag_y = y
            self._drag_offset = self._offset
            if not self.scrollbar.HasCapture():
                self.scrollbar.CaptureMouse()
            self.scrollbar.Refresh()
        else:
            step = max(self._scroll_step, round(self._viewport_height * 0.85))
            self._scroll_to(self._offset - step if y < thumb.y else self._offset + step)

    def _scrollbar_motion(self, event):
        if self._dragging and self.scrollbar.HasCapture():
            rect = self._thumb_rect()
            if rect is not None:
                travel = max(1, self.scrollbar.GetClientSize().height - rect.height)
                maximum = max(0, self._virtual_height - self._viewport_height)
                self._scroll_to(self._drag_offset + round((event.GetY() - self._drag_y) * maximum / travel))
        else:
            self._bar_hover = True
            self.scrollbar.Refresh()

    def _scrollbar_up(self, _event):
        self._dragging = False
        if self.scrollbar.HasCapture():
            self.scrollbar.ReleaseMouse()
        self.scrollbar.Refresh()

    def _scrollbar_capture_lost(self, event):
        self._dragging = False
        self._bar_hover = False
        self.scrollbar.Refresh()
        event.Skip()

    def _on_destroy(self, event):
        if event.GetEventObject() is self and hasattr(self, "scrollbar") and self.scrollbar.HasCapture():
            self.scrollbar.ReleaseMouse()
        event.Skip()


EXIT_CLEAR_INFO = ('Clear cookies and website data whenever Lite closes, except for sites marked to keep (★) in the manager. Clearing cookies will sign you out of most websites.\n\nRequirement: keeping selected sites (★) requires “Allow full management” below. If it is disabled, Lite can only clear the entire profile at the next startup, not on shutdown, and cannot preserve individual sites.')


class SettingsDialog(wx.Dialog):
    THEMES = ("system", "light", "dark")

    PAGES = ('Appearance', 'Colors', 'New Tab', 'Browsing', 'Shortcuts', 'Privacy', 'Secure DNS', 'Performance', 'Storage')
    WRAP = 330

    def __init__(self, parent, cfg, on_clear, on_save, dark=False, on_manage=None, on_locate=None, page=None, engine=None):
        super().__init__(parent, title='Settings')
        d, win = self.FromDIP, sys.platform == "win32"
        self.win, self.closed, self.ready = win, False, False


        self.engine, self.live_cfg = engine, cfg
        self.on_save, self.saved_timer = on_save, None

        p = dialog_palette(dark, cfg["colors"])
        self.pal, self.pad = p, d(22)
        self.color_preset = cfg.get("color_preset", "classic")
        self.SetBackgroundColour(p["bg"])

        paint_titlebar(self, hexstr(p["title_bg"]), hexstr(p["title_fg"]))
        self.draft, self.table, self.busy = clean_colors(cfg["colors"]), bindings(cfg["keys"]), False
        self.pages = []


        self.on_locate, self.storage_ready, self.storage_token, self.spot_rows = on_locate, None, 0, []

        side = wx.Panel(self)
        side._lite_back_role = "side"
        side.SetBackgroundColour(p["side"])
        self.side_panel = side
        self.book = wx.Simplebook(self)
        self.book._lite_back_role = "bg"
        self.book.SetBackgroundColour(p["bg"])
        self.nav = SideNav(side, self.PAGES, self.show_page)
        col = wx.BoxSizer(wx.VERTICAL)
        col.Add(self.text(side, 'Settings', "fg", True, 5, "side"), 0, wx.LEFT | wx.TOP | wx.BOTTOM, d(24))
        col.Add(self.nav, 0, wx.EXPAND)
        side.SetSizer(col)


        look, col = self.new_page('Appearance', 'Light/dark theme and window bars.')
        c = self.card(look, col)
        self.theme = Segmented(c, ['System', 'Light', 'Dark'], self.THEMES.index(cfg["theme"]))
        self.row(c, 'Light / dark mode', 'Choose the appearance mode. Individual colors can be adjusted on the Colors page.', self.theme)
        c = self.card(look, col, 'Theme preset')
        self.preset = wx.Choice(c, choices=COLOR_PRESET_LABELS)
        self.preset.SetSelection(COLOR_PRESET_KEYS.index(self.color_preset) if self.color_preset in COLOR_PRESET_KEYS
                                 else len(COLOR_PRESET_KEYS))
        self.row(c, 'Color palette', 'Choose a preset color scheme. You can still customize individual colors afterward.', self.preset)
        self.preset.Bind(wx.EVT_CHOICE, lambda e: self.apply_preset())
        c = self.card(look, col, "Thanh bookmark")
        self.markbar = Switch(c, cfg["bookmark_bar"])
        self.row(c, 'Show bookmarks bar', 'Show bookmarks with favicons below the address bar. Click the star to bookmark the current page. Overflow items are placed in the » menu.', self.markbar)
        self.seal(look, col)


        shades, shades_col = self.new_page('Colors', 'Customize individual interface colors and preview changes below.', False)


        home, col = self.new_page('New Tab', 'Content shown when opening a blank tab: wallpaper and frequently visited sites.')
        c = self.card(home, col)
        self.newtab = Switch(c, cfg["newtab"])
        self.row(c, 'Use the New Tab page', 'Show wallpaper and suggested sites. When disabled, new tabs are blank.', self.newtab)
        c = self.card(home, col, 'Wallpaper')
        self.wall, self.wall_new = cfg["wallpaper"], None
        wall_pick, wall_drop = Btn(c, 'Choose image…', small=True), Btn(c, 'Remove image', small=True)
        buttons = wx.BoxSizer(wx.HORIZONTAL)
        buttons.Add(wall_pick, 0, wx.RIGHT, d(8))
        buttons.Add(wall_drop)
        self.wall_label = self.row(c, 'Background image', "", buttons)
        self.dim, self.dim_text = Slider(c, cfg["wall_dim"], 0, 80), self.value_text(c, "%d%%" % cfg["wall_dim"])
        self.row(c, 'Dim background', 'Improves text readability.', self.slider_box(self.dim, self.dim_text))
        self.blur, self.blur_text = Slider(c, cfg["wall_blur"], 0, 20), self.value_text(c, "%d px" % cfg["wall_blur"])
        self.row(c, 'Blur background', 'Blur the wallpaper to make suggestion tiles stand out.', self.slider_box(self.blur, self.blur_text))
        c = self.card(home, col, 'Suggestions')
        self.suggest = Switch(c, cfg["suggest"])
        self.row(c, 'Show suggested sites', 'Frequently visited and recently visited sites, based on browsing history.', self.suggest)
        self.count = Segmented(c, [str(n) for n in SUGGEST_COUNTS], SUGGEST_COUNTS.index(cfg["suggest_n"]))
        self.row(c, 'Tiles per section', 'Number of sites shown in each suggestion group.', self.count)
        self.seal(home, col)
        self.dim.Bind(wx.EVT_SLIDER, lambda e: self.dim_text.SetLabel("%d%%" % self.dim.GetValue()))
        self.blur.Bind(wx.EVT_SLIDER, lambda e: self.blur_text.SetLabel("%d px" % self.blur.GetValue()))
        wall_pick.Bind(wx.EVT_BUTTON, lambda e: self.pick_wall())
        wall_drop.Bind(wx.EVT_BUTTON, lambda e: self.drop_wall())
        self.show_wall()


        web, col = self.new_page('Browsing', 'Tabs, history, ads, and audio.')
        c = self.card(web, col, "Tab")
        self.tabs = Switch(c, cfg["tabs"])
        self.row(c, 'Multiple tabs and split view', 'When disabled, Lite uses a single-tab layout.', self.tabs)
        self.ticons = Switch(c, cfg["tab_icons"])
        self.row(c, 'Site icons (favicons)', 'Show website favicons on tabs and the bookmarks bar.', self.ticons)
        self.iclear = Switch(c, cfg["icon_clear_bg"])
        self.row(c, 'Remove icon background', 'Remove solid favicon backgrounds (usually white) while preserving the icon itself.', self.iclear)
        c = self.card(web, col, 'History and address bar')
        self.history = Switch(c, cfg["history"])
        self.row(c, 'Save browsing history', 'Required for the History page and suggestions on the New Tab page and in the address bar.', self.history)
        clear = Btn(c, 'Clear history…', small=True)
        self.row(c, 'Clear history', 'Delete all saved browsing history.', clear)
        self.addr = Switch(c, cfg["addr_suggest"])
        self.row(c, 'Address bar suggestions', 'Show matching frequently visited sites, recent pages, and bookmarks as you type. Use ↑ / ↓ to select and Shift+Del to remove an item from history.', self.addr)
        c = self.card(web, col, 'Ads and video')
        self.ads = Switch(c, cfg["adblock"])
        self.row(c, 'Block ads', 'Includes YouTube ads. The loopback proxy only accepts connections from Lite and its own WebView2 processes.', self.ads)
        self.h264 = Switch(c, cfg["h264"])
        self.row(c, 'Reduce YouTube CPU usage', 'Use H.264, disable Ambient Mode, and limit resolution to 1080p.', self.h264)
        c = self.card(web, col, 'Audio')
        self.volume, self.vol_text = Slider(c, cfg["volume"], 0, 100), self.value_text(c, "%d%%" % cfg["volume"])
        self.row(c, 'Browser volume', 'Relative to system volume.', self.slider_box(self.volume, self.vol_text))
        self.seal(web, col)
        self.volume.Bind(wx.EVT_SLIDER, lambda e: self.vol_text.SetLabel("%d%%" % self.volume.GetValue()))
        clear.Bind(wx.EVT_BUTTON, lambda e: on_clear(self))


        keys, keys_col = self.new_page('Shortcuts', 'Select an action and click “Add shortcut…” (or double-click). Shortcuts must include Ctrl or Alt, or use an F1–F12 key.', False)


        privacy, col = self.new_page('Privacy', 'Cookies and data stored on your device by websites.')
        c = self.card(privacy, col)
        manage = Btn(c, 'Open…', "primary", small=True)
        self.row(c, 'Manage cookies and site data', 'View, search, edit, delete, export, and import cookies. Inspect each site’s storage usage and clear data for selected sites or all sites.', manage)
        self.clear_exit = Switch(c, cfg["clear_exit"])
        self.exit_note = self.row(c, 'Clear data when Lite closes', EXIT_CLEAR_INFO, self.clear_exit)
        c = self.card(privacy, col, 'Full management mode')
        self.webdata = Switch(c, cfg["webdata"])
        self.row(c, 'Allow full management', 'Provides access to HttpOnly cookies and data for all sites, including sites that are not open. Disabled by default because it opens a debugging port (see the warning below). Restart Lite for this setting to take effect.', self.webdata)
        tail = ('When enabled, WebView2 opens a local debugging port on 127.0.0.1 (a random port that remains open while Lite is running). This lets Lite access HttpOnly cookies and data for all sites. Websites cannot connect to the port, but any program on this computer can connect and read cookies or the contents of signed-in pages. Enable this only when necessary, then turn it off and restart Lite. Do not enable it on shared computers.')
        if not win:
            tail = 'This feature is available only on Windows (Edge WebView2). The manager can still view and edit storage for the currently open page.'
            for ctrl in (self.webdata, self.clear_exit):
                ctrl.Enable(False)
        col.Add(self.text(privacy, tail, "muted", back="bg", wrap=600), 0, wx.LEFT | wx.RIGHT, self.pad)
        col.AddSpacer(d(16))
        self.seal(privacy, col)
        manage.Bind(wx.EVT_BUTTON, lambda e: self.open_manage(on_manage))
        self.clear_exit.Bind(wx.EVT_CHECKBOX, lambda e: self.sync_exit_clear())
        self.webdata.Bind(wx.EVT_CHECKBOX, lambda e: self.sync_exit_clear())
        self.sync_exit_clear()


        dns, col = self.new_page('Secure DNS', 'Resolve domain names over an encrypted channel (DNS-over-HTTPS) instead of your ISP’s DNS.')
        c = self.card(dns, col)
        self.dns = Switch(c, cfg["secure_dns"])
        self.row(c, 'Use Secure DNS', 'May resolve sites that your ISP’s DNS cannot resolve or resolves incorrectly, while preventing your ISP from seeing your DNS queries.', self.dns)
        self.dns_fb = Switch(c, cfg["dns_fallback"])
        self.row(c, 'Use system DNS if Secure DNS fails',
                 'Disabled (recommended): if Secure DNS fails, pages will not load and Lite will not silently fall back to your ISP’s DNS. Enable this to keep browsing when a network blocks Secure DNS or when using internal domains or a VPN. Your ISP will be able to see those domain lookups, and the provider’s DNS filtering will not apply to them. Each fallback is recorded in “Connection errors…”.',
                 self.dns_fb)
        c = self.card(dns, col, 'DNS provider')
        names = {p_[0]: (p_[1], p_[2]) for p_ in DNS_PROVIDERS}
        names["auto"] = ('Automatic', 'Cloudflare, with Google as fallback · default')
        names["custom"] = ('Custom', 'Use a custom DNS-over-HTTPS server')
        key = cfg["dns_provider"] if cfg["dns_provider"] in DNS_KEYS else "auto"
        self.dns_list = RadioList(c, [names[k] for k in DNS_ORDER], DNS_ORDER.index(key))
        c.add(self.dns_list, pad=4)
        c = self.card(dns, col, 'Custom server')
        self.dns_url = wx.TextCtrl(c, value=cfg["dns_custom"])
        self.dns_url.SetBackgroundColour(p["bg"])
        self.dns_url.SetForegroundColour(p["fg"])
        self.dns_url.SetHint("https://dns.example.com/dns-query")
        self.row(c, 'DoH URL', 'Use the format https://hostname/path. The server must support RFC 8484. IP addresses are supported; enclose IPv6 addresses in square brackets.', self.dns_url, below=True)
        c = self.card(dns, col, 'Test')
        self.dns_test = Btn(c, 'Test connection', "primary", small=True)
        self.dns_state = self.row(c, 'Test selected provider', 'Not tested.', self.dns_test)
        tail = 'Secure DNS applies only to pages routed through Lite’s filter (Windows, Edge WebView2). Large video services such as YouTube and Netflix bypass the filter and continue to use system DNS.'
        if not win:
            tail = 'This feature is available only on Windows (Edge WebView2).'
            for ctrl in (self.dns, self.dns_fb, self.dns_test):
                ctrl.Enable(False)
        col.Add(self.text(dns, tail, "muted", back="bg", wrap=600), 0, wx.LEFT | wx.RIGHT, self.pad)
        col.AddSpacer(d(16))
        self.seal(dns, col)
        self.dns.Bind(wx.EVT_CHECKBOX, lambda e: self.sync_dns())
        self.dns_list.Bind(wx.EVT_LISTBOX, lambda e: self.sync_dns())
        self.dns_test.Bind(wx.EVT_BUTTON, lambda e: self.test_dns())
        self.sync_dns()


        perf, col = self.new_page('Performance', 'Manage the browser’s RAM, CPU, and GPU usage, and monitor current resource consumption.')
        c = self.card(perf, col, 'Resource efficiency')
        mode_keys = list(RES_MODES)
        mode_now = cfg["res_mode"] if cfg["res_mode"] in RES_MODES else RES_DEFAULT
        self.res_list = RadioList(c, [(RES_MODES[k]["label"], RES_MODES[k]["hint"]) for k in mode_keys], mode_keys.index(mode_now), width=520)
        c.add(self.res_list, pad=4)
        c = self.card(perf, col, 'How this mode works')
        self.res_notes = {title: self.row(c, title, text, below=True) for title, text in res_summary(mode_now)}
        tail = ('Right-click a tab to choose “Never put this tab to sleep” or “Put tab to sleep now”. A sleeping tab retains its URL and scroll position and is restored when selected. Tab suspension and process priorities take effect immediately. Some Chromium options (back/forward cache, smooth scrolling, reduced motion, and occluded windows) require a Lite restart.'
                + ("" if win else ' Lowering WebView2 CPU, memory, and GPU priority is available only on Windows.'))
        col.Add(self.text(perf, tail, "muted", back="bg", wrap=600), 0, wx.LEFT | wx.RIGHT, self.pad)
        col.AddSpacer(d(16))
        self.res_list.Bind(wx.EVT_LISTBOX, lambda e: self.sync_res())
        c = self.card(perf, col, 'Monitoring')
        self.monitor = Switch(c, cfg["monitor"])
        self.row(c, 'Show resource monitor', 'Show CPU, RAM, GPU, network activity, and network speed at the bottom of the window.'
                 + ("" if win else ' Available only on Windows.'), self.monitor)
        if not win:
            self.monitor.Enable(False)
        self.seal(perf, col)


        store, store_col = self.new_page('Storage', 'Where Lite stores bookmarks, history, settings, and website data on your device.')

        for page_, col, build in ((shades, shades_col, lambda c_: self.build_colors(shades, c_, dark)),
                                  (store, store_col, lambda c_: self.build_storage(store, c_)),
                                  (keys, keys_col, lambda c_: self.build_keys(keys, c_))):
            try:
                build(col)
            except Exception as err:
                col.Add(self.text(page_, 'Could not create this page (%s: %s).' % (type(err).__name__, err), "bad",
                                  back="bg"), 0, wx.ALL, self.pad)
            self.seal(page_, col)

        self.theme.Bind(wx.EVT_CHOICE, lambda e: self.theme_chosen())


        foot = wx.Panel(self)
        foot._lite_back_role = "bg"
        foot.SetBackgroundColour(p["bg"])
        self.footer_panel = foot
        cancel, ok = Btn(foot, 'Cancel', back="bg"), Btn(foot, 'Save', "primary", back="bg")
        bar = wx.BoxSizer(wx.HORIZONTAL)
        if random.choice((False, True)):

            credit = self.text(foot, CREDIT, "muted", back="bg", big=-1)
            discord = logo_image("discord.png", credit.GetCharHeight() + 2)
            if discord is not None:
                bar.Add(LogoBadge(foot, discord), 0, wx.ALIGN_CENTER_VERTICAL | wx.LEFT, d(22))
                bar.Add(credit, 0, wx.ALIGN_CENTER_VERTICAL | wx.LEFT, d(6))
            else:
                bar.Add(credit, 0, wx.ALIGN_CENTER_VERTICAL | wx.LEFT, d(22))
        else:

            link = self.text(foot, GITHUB_URL, "muted", back="bg", big=-1)
            github = logo_image("github.png", link.GetCharHeight() + 2)
            link.SetCursor(wx.Cursor(wx.CURSOR_HAND))
            link.SetToolTip('Open ' + GITHUB_URL + " trong Lite")
            link_font = link.GetFont()
            link_font.SetUnderlined(True)
            link.SetFont(link_font)

            def open_github(_event):
                try:
                    parent.open_url(GITHUB_URL)
                except Exception as err:
                    log_error('Could not open GitHub from the Settings footer: %s' % err)
                    wx.MessageBox('Could not open GitHub link:\n%s' % err, "Lite", wx.OK | wx.ICON_ERROR, self)
                    return
                self.EndModal(wx.ID_CANCEL)

            link.Bind(wx.EVT_LEFT_UP, open_github)
            if github is not None:
                bar.Add(LogoBadge(foot, github, tint="fg"), 0, wx.ALIGN_CENTER_VERTICAL | wx.LEFT, d(22))
                bar.Add(link, 0, wx.ALIGN_CENTER_VERTICAL | wx.LEFT, d(7))
            else:
                bar.Add(link, 0, wx.ALIGN_CENTER_VERTICAL | wx.LEFT, d(22))
        bar.AddStretchSpacer()
        self.saved = self.text(foot, 'Saved and applied', "good", True, back="bg")
        self.saved.Hide()
        bar.Add(self.saved, 0, wx.ALIGN_CENTER_VERTICAL | wx.RIGHT, d(16))
        bar.Add(cancel, 0, wx.ALIGN_CENTER_VERTICAL | wx.RIGHT, d(8))
        bar.Add(ok, 0, wx.ALIGN_CENTER_VERTICAL | wx.RIGHT, d(22))
        shell = wx.BoxSizer(wx.VERTICAL)
        shell.Add(bar, 0, wx.EXPAND | wx.TOP | wx.BOTTOM, d(12))
        foot.SetSizer(shell)
        cancel.Bind(wx.EVT_BUTTON, lambda e: self.EndModal(wx.ID_CANCEL))
        ok.Bind(wx.EVT_BUTTON, lambda e: self.save())
        self.Bind(wx.EVT_CHAR_HOOK, lambda e: self.EndModal(wx.ID_CANCEL) if e.GetKeyCode() == wx.WXK_ESCAPE else e.Skip())

        body = wx.BoxSizer(wx.HORIZONTAL)
        body.Add(side, 0, wx.EXPAND)
        body.Add(rule(self, p["hover"]), 0, wx.EXPAND)
        body.Add(self.book, 1, wx.EXPAND)
        top = wx.BoxSizer(wx.VERTICAL)
        top.Add(body, 1, wx.EXPAND)
        top.Add(rule(self, p["hover"]), 0, wx.EXPAND)
        top.Add(foot, 0, wx.EXPAND)
        self.SetSizer(top)
        area = wx.GetClientDisplayRect()
        self.SetClientSize(min(d(920), area.width - d(40)), min(d(660), area.height - d(80)))
        self.Layout()
        self.CentreOnParent()
        self.book.ChangeSelection(0)
        self.ready = True
        self.nav.SetFocus()
        if page in self.PAGES:
            self.nav.select(self.PAGES.index(page))


    def text(self, parent, label, role="fg", bold=False, big=0, back="card", wrap=0):

        t = wx.StaticText(parent, label=label)
        font = t.GetFont()
        if bold:
            font = font.Bold()
        if big:
            font.SetPointSize(max(7, font.GetPointSize() + big))
        t.SetFont(font)
        t.SetForegroundColour(self.pal[role])
        t.SetBackgroundColour(self.pal[back])
        t._lite_role, t._lite_back_role = role, back
        if wrap:
            t.Wrap(self.FromDIP(wrap))
        return t

    def value_text(self, parent, label):
        t = wx.StaticText(parent, label=label, size=self.FromDIP(wx.Size(48, -1)),
                          style=wx.ALIGN_RIGHT | wx.ST_NO_AUTORESIZE)
        t.SetForegroundColour(self.pal["muted"])
        t.SetBackgroundColour(self.pal["card"])
        t._lite_role, t._lite_back_role = "muted", "card"
        return t

    def slider_box(self, slider, value):
        box = wx.BoxSizer(wx.HORIZONTAL)
        box.Add(slider, 0, wx.ALIGN_CENTER_VERTICAL)
        box.Add(value, 0, wx.ALIGN_CENTER_VERTICAL | wx.LEFT, self.FromDIP(6))
        return box

    def new_page(self, title, sub, scroll=True):

        d = self.FromDIP
        if scroll:
            page = ThemedScrolledWindow(self.book)
            page.SetScrollRate(0, d(10))
            page.set_scroll_colors(self.pal)
        else:
            page = wx.Panel(self.book)
        page._lite_back_role = "bg"
        page.SetBackgroundColour(self.pal["bg"])
        col = wx.BoxSizer(wx.VERTICAL)
        col.AddSpacer(d(24))
        col.Add(self.text(page, title, "fg", True, 7, "bg"), 0, wx.LEFT | wx.RIGHT, self.pad)
        col.AddSpacer(d(4))
        col.Add(self.text(page, sub, "muted", back="bg", wrap=600), 0, wx.LEFT | wx.RIGHT, self.pad)
        col.AddSpacer(d(18))
        self.book.AddPage(page, title)
        self.pages.append(page)
        return page, col

    def seal(self, page, col):
        page.SetSizer(col)
        if isinstance(page, ThemedScrolledWindow):
            col.AddSpacer(self.FromDIP(8))
            page.FitInside()

    def card(self, page, col, heading=""):

        d = self.FromDIP
        if heading:
            col.Add(self.text(page, heading, "muted", True, 0, "bg"), 0, wx.LEFT | wx.RIGHT, self.pad + d(4))
            col.AddSpacer(d(6))
        card = Card(page)
        col.Add(card, 0, wx.EXPAND | wx.LEFT | wx.RIGHT, self.pad)
        col.AddSpacer(d(18))
        return card

    def row(self, card, title, desc=None, ctrl=None, below=False):

        d = self.FromDIP
        left = wx.BoxSizer(wx.VERTICAL)
        left.Add(self.text(card, title, "fg", True))
        note = None
        if desc is not None:
            note = self.text(card, desc, "muted", wrap=560 if below else self.WRAP)
            left.Add(note, 0, wx.TOP, d(2))
        if below and ctrl is not None:
            left.Add(ctrl, 0, wx.EXPAND | wx.TOP, d(10))
            card.add(left)
        else:
            line = wx.BoxSizer(wx.HORIZONTAL)
            line.Add(left, 1, wx.ALIGN_CENTER_VERTICAL | wx.RIGHT, d(16))
            if ctrl is not None:
                line.Add(ctrl, 0, wx.ALIGN_CENTER_VERTICAL)
            card.add(line)
        return note

    def set_note(self, label, text, role="muted", wrap=0):

        label.SetLabel(text)
        label.SetForegroundColour(self.pal[role])
        label.Wrap(self.FromDIP(wrap or self.WRAP))
        self.relayout()

    def relayout(self):
        if self.ready:
            page = self.book.GetCurrentPage()
            if page is not None:
                page.Layout()
                if isinstance(page, ThemedScrolledWindow):
                    page.FitInside()


    def show_page(self, i):
        self.book.ChangeSelection(i)
        self.relayout()
        if self.PAGES[i] == 'Storage' and self.storage_ready is False:
            self.storage_ready = True
            self.show_storage()

    def save(self):

        if self.dns.GetValue() and DNS_ORDER[self.dns_list.GetSelection()] == "custom" \
                and not parse_doh(self.dns_url.GetValue()):
            self.nav.select(self.PAGES.index('Secure DNS'))
            self.nav.Refresh()
            wx.MessageBox('The custom DoH URL is invalid.\nExample: https://dns.example.com/dns-query', "Lite",
                          wx.ICON_WARNING, self)
            self.dns_url.SetFocus()
            return
        self.on_save(self)
        self.apply_dialog_theme()
        self.flash_saved()

    def values(self):
        provider, url = DNS_ORDER[self.dns_list.GetSelection()], self.dns_url.GetValue().strip()
        if provider == "custom" and not parse_doh(url):
            provider = "auto"
        return {
            "theme": self.THEMES[self.theme.GetSelection()],
            "color_preset": self.color_preset,
            "volume": self.volume.GetValue(),
            "adblock": self.ads.GetValue(),
            "h264": self.h264.GetValue(),
            "secure_dns": self.dns.GetValue(),
            "dns_provider": provider,
            "dns_custom": url if parse_doh(url) else "",
            "dns_fallback": self.dns_fb.GetValue(),
            "history": self.history.GetValue(),
            "addr_suggest": self.addr.GetValue(),
            "tabs": self.tabs.GetValue(),
            "tab_icons": self.ticons.GetValue(),
            "icon_clear_bg": self.iclear.GetValue(),
            "res_mode": list(RES_MODES)[self.res_list.GetSelection()],
            "monitor": self.monitor.GetValue(),
            "colors": clean_colors(self.draft),
            "keys": custom_keys(self.table),
            "newtab": self.newtab.GetValue(),
            "wallpaper": self.wall,
            "wall_dim": self.dim.GetValue(),
            "wall_blur": self.blur.GetValue(),
            "suggest": self.suggest.GetValue(),
            "suggest_n": SUGGEST_COUNTS[self.count.GetSelection()],
            "webdata": self.webdata.GetValue(),
            "clear_exit": self.clear_exit.GetValue(),
            "bookmark_bar": self.markbar.GetValue(),
        }

    def apply_dialog_theme(self):

        dark = self.selected_dark()
        self.pal = dialog_palette(dark, self.draft)
        self.SetBackgroundColour(self.pal["bg"])
        self.book.SetBackgroundColour(self.pal["bg"])
        self.side_panel.SetBackgroundColour(self.pal["side"])
        self.footer_panel.SetBackgroundColour(self.pal["bg"])

        def visit(window):
            if isinstance(window, wx.StaticText):
                role = getattr(window, "_lite_role", "fg")
                back = getattr(window, "_lite_back_role", "bg")
                window.SetForegroundColour(self.pal.get(role, self.pal["fg"]))
                window.SetBackgroundColour(self.pal.get(back, self.pal["bg"]))
            elif isinstance(window, (Card, Painted, ColorSwatch, LogoBadge)):
                window.Refresh()
            elif isinstance(window, (wx.TextCtrl, wx.Choice, wx.ComboBox, wx.ListCtrl, wx.ListBox)):
                window.SetBackgroundColour(self.pal["card"])
                window.SetForegroundColour(self.pal["fg"])
            elif isinstance(window, ThemedScrolledWindow):
                role = getattr(window, "_lite_back_role", "bg")
                window.SetBackgroundColour(self.pal.get(role, self.pal["bg"]))
                window.set_scroll_colors(self.pal)
            elif isinstance(window, (wx.ScrolledWindow, wx.Panel)):
                role = getattr(window, "_lite_back_role", "bg")
                window.SetBackgroundColour(self.pal.get(role, self.pal["bg"]))
            else:
                role = getattr(window, "_lite_back_role", None)
                if role:
                    window.SetBackgroundColour(self.pal.get(role, self.pal["bg"]))
            for child in window.GetChildren():
                visit(child)
            if isinstance(window, wx.Window):
                window.Refresh()

        visit(self)
        paint_titlebar(self, hexstr(self.pal["title_bg"]), hexstr(self.pal["title_fg"]))
        self.Layout()
        self.book.Layout()
        self.relayout()

    def flash_saved(self):

        self.saved.Show()
        self.saved.GetParent().Layout()
        if self.saved_timer is not None:
            self.saved_timer.Stop()
        self.saved_timer = wx.CallLater(2500, self.hide_saved)

    def hide_saved(self):
        if not self.closed:
            self.saved.Hide()
            self.saved.GetParent().Layout()

    def Destroy(self):
        self.closed = True
        if self.saved_timer is not None:
            self.saved_timer.Stop()
        return super().Destroy()


    def selected_dark(self):

        theme = self.THEMES[self.theme.GetSelection()]
        return theme == "dark" or (theme == "system" and system_dark())

    def theme_chosen(self):

        if getattr(self, "colors_ready", False):
            self.mode.SetSelection(1 if self.selected_dark() else 0)
            self.refresh_colors()
        self.apply_dialog_theme()

    def mode_chosen(self):

        self.theme.SetSelection(2 if self.mode.GetSelection() == 1 else 1)
        self.refresh_colors()
        self.apply_dialog_theme()

    def mode_name(self):
        return "dark" if self.mode.GetSelection() == 1 else "light"

    def apply_preset(self):

        index = self.preset.GetSelection()
        if not 0 <= index < len(COLOR_PRESET_KEYS):
            self.color_preset = "custom"
            return
        self.color_preset = COLOR_PRESET_KEYS[index]
        variants = COLOR_PRESETS[self.color_preset][1]
        for mode in ("light", "dark"):
            self.draft[mode] = dict(variants[mode])
        if getattr(self, "colors_ready", False):
            self.refresh_colors()
        self.apply_dialog_theme()

    def choose_color(self, key):

        current = color_hexes(self.mode_name() == "dark", self.draft)[key]
        data = wx.ColourData()
        data.SetChooseFull(True)
        data.SetColour(wx.Colour(current))
        dlg = wx.ColourDialog(self, data)
        try:
            if dlg.ShowModal() == wx.ID_OK:
                self.set_color(key, hexstr(dlg.GetColourData().GetColour()))
        finally:
            dlg.Destroy()

    def build_colors(self, page, col, dark):

        d, p = self.FromDIP, self.pal
        self.mode = Segmented(page, ['Light', 'Dark'], 1 if dark else 0, back="bg")
        reset_all = Btn(page, 'Reset this color set', small=True, back="bg")
        bar = wx.BoxSizer(wx.HORIZONTAL)
        bar.Add(self.text(page, 'Color set being edited', "fg", True, back="bg"), 0, wx.ALIGN_CENTER_VERTICAL | wx.RIGHT, d(12))
        bar.Add(self.mode, 0, wx.ALIGN_CENTER_VERTICAL)
        bar.AddStretchSpacer()
        bar.Add(reset_all, 0, wx.ALIGN_CENTER_VERTICAL)
        col.Add(bar, 0, wx.EXPAND | wx.LEFT | wx.RIGHT, self.pad)
        col.AddSpacer(d(12))
        frame = Card(page)
        self.preview = ColorPreview(frame, d(wx.Size(-1, 148)))
        frame.add(self.preview, pad=8)
        col.Add(frame, 0, wx.EXPAND | wx.LEFT | wx.RIGHT, self.pad)
        col.AddSpacer(d(6))
        self.warn = wx.StaticText(page, label="", size=d(wx.Size(-1, 22)), style=wx.ST_NO_AUTORESIZE | wx.ST_ELLIPSIZE_END)
        self.warn.SetForegroundColour(p["bad"])
        self.warn.SetBackgroundColour(p["bg"])
        self.warn._lite_role, self.warn._lite_back_role = "bad", "bg"
        col.Add(self.warn, 0, wx.EXPAND | wx.LEFT | wx.RIGHT, self.pad)
        hint = self.text(page, 'Selecting Light or Dark above also sets the mode Lite will use when you click Save. Click a color swatch to open the picker, or enter a HEX value (for example, #087EAF) and press Enter. Detailed options follow the General group until customized individually. The Scrollbar group controls the track, thumb, and hover colors; by default, these colors are derived from the theme. The Cookies and site data group customizes the cookie manager dialog; until changed, it matches Settings. These colors apply to scrollable areas in Settings and the built-in New Tab and History pages. They do not affect external websites or native operating-system controls. The window title bar is fully themed only on Windows 11.', "muted", back="bg", wrap=600)
        col.Add(hint, 0, wx.LEFT | wx.RIGHT, self.pad)
        col.AddSpacer(d(10))
        scroll = ThemedScrolledWindow(page)
        scroll.SetBackgroundColour(p["bg"])
        scroll.set_scroll_colors(p)
        scroll.SetScrollRate(0, d(12))
        stack = wx.BoxSizer(wx.VERTICAL)
        self.rows, group, grid, card = {}, None, None, None
        for key, name, text, _parent in COLORS:
            if name != group:
                group = name
                stack.Add(self.text(scroll, name, "muted", True, 0, "bg"), 0, wx.LEFT, d(4))
                stack.AddSpacer(d(6))
                card = Card(scroll)
                grid = wx.FlexGridSizer(4, d(8), d(12))
                grid.AddGrowableCol(0)
                card.add(grid, pad=12)
                stack.Add(card, 0, wx.EXPAND | wx.RIGHT, d(4))
                stack.AddSpacer(d(16))
            pick = ColorSwatch(card, "#000000", lambda k=key: self.choose_color(k))
            box = wx.TextCtrl(card, style=wx.TE_PROCESS_ENTER, size=d(wx.Size(82, -1)))
            box.SetBackgroundColour(p["bg"])
            box.SetForegroundColour(p["fg"])
            reset = Btn(card, 'Default', small=True)
            grid.Add(self.text(card, text, "fg"), 0, wx.ALIGN_CENTER_VERTICAL)
            grid.Add(pick, 0, wx.ALIGN_CENTER_VERTICAL)
            grid.Add(box, 0, wx.ALIGN_CENTER_VERTICAL)
            grid.Add(reset, 0, wx.ALIGN_CENTER_VERTICAL)
            self.rows[key] = (pick, box, reset)
            box.Bind(wx.EVT_TEXT_ENTER, lambda e, k=key: self.hex_entered(k))
            box.Bind(wx.EVT_KILL_FOCUS, lambda e, k=key: (self.hex_entered(k), e.Skip()))
            reset.Bind(wx.EVT_BUTTON, lambda e, k=key: self.reset_color(k))
        scroll.SetSizer(stack)
        scroll.FitInside()
        col.Add(scroll, 1, wx.EXPAND | wx.LEFT | wx.RIGHT, self.pad)
        col.AddSpacer(d(8))
        self.mode.Bind(wx.EVT_CHOICE, lambda e: self.mode_chosen())
        reset_all.Bind(wx.EVT_BUTTON, lambda e: self.reset_colors())
        self.refresh_colors()
        self.colors_ready = True

    def refresh_colors(self):

        mode = self.mode_name()
        hexes = color_hexes(mode == "dark", self.draft)
        self.busy = True
        try:
            for key, (pick, box, reset) in self.rows.items():
                pick.set_colour(hexes[key])
                box.ChangeValue(hexes[key])
                reset.Enable(key in self.draft[mode])
        finally:
            self.busy = False
        self.preview.set_colors(hexes)
        bad = hard_to_read(hexes)
        self.warn.SetLabel('⚠ Low contrast: ' + ", ".join(bad[:3]) + ("…" if len(bad) > 3 else "") if bad else "")

    def set_color(self, key, value):
        value = parse_hex(value)
        if value and not self.busy:
            self.draft[self.mode_name()][key] = value
            self.color_preset = "custom"
            self.preset.SetSelection(len(COLOR_PRESET_KEYS))
            self.refresh_colors()
            self.apply_dialog_theme()

    def hex_entered(self, key):
        if self.busy:
            return
        mode = self.mode_name()
        value = parse_hex(self.rows[key][1].GetValue())
        if value and value != color_hexes(mode == "dark", self.draft)[key]:
            self.draft[mode][key] = value
            self.color_preset = "custom"
            self.preset.SetSelection(len(COLOR_PRESET_KEYS))
        self.refresh_colors()
        self.apply_dialog_theme()

    def reset_color(self, key):
        self.draft[self.mode_name()].pop(key, None)
        self.color_preset = "custom"
        self.preset.SetSelection(len(COLOR_PRESET_KEYS))
        self.refresh_colors()
        self.apply_dialog_theme()

    def reset_colors(self):
        self.draft[self.mode_name()].clear()
        self.color_preset = "custom"
        self.preset.SetSelection(len(COLOR_PRESET_KEYS))
        self.refresh_colors()
        self.apply_dialog_theme()


    def show_wall(self):
        if not self.wall:
            text = 'No image selected. The New Tab page will use the theme background.'
        elif self.wall_new:
            name = self.wall_new[2]
            text = '%s (will be saved when you click Save)' % (name if len(name) <= 36 else name[:33] + "…")
        else:
            text = 'Using saved image (%s)' % self.wall
        self.set_note(self.wall_label, text)

    def pick_wall(self):

        kinds = "*.jpg;*.jpeg;*.png;*.gif;*.webp;*.bmp"
        dlg = wx.FileDialog(self, 'Choose wallpaper', wildcard='Image|%s|All files|*.*' % kinds,
                            style=wx.FD_OPEN | wx.FD_FILE_MUST_EXIST)
        path = dlg.GetPath() if dlg.ShowModal() == wx.ID_OK else None
        dlg.Destroy()
        if not path:
            return
        try:
            ext, data = prepare_wallpaper(path)
        except ValueError as err:
            wx.MessageBox(str(err), "Lite", wx.ICON_WARNING, self)
            return
        self.wall, self.wall_new = "wallpaper" + ext, (ext, data, Path(path).name)
        self.show_wall()

    def drop_wall(self):
        self.wall, self.wall_new = "", None
        self.show_wall()


    def build_keys(self, page, col):

        d, p = self.FromDIP, self.pal
        self.names = [a[0] for a in ACTIONS]
        frame = Card(page)
        self.keylist = wx.ListCtrl(frame, style=wx.LC_REPORT | wx.LC_SINGLE_SEL | wx.LC_NO_HEADER | wx.BORDER_NONE)
        self.keylist.SetBackgroundColour(p["card"])
        self.keylist.SetTextColour(p["fg"])
        self.keylist.SetMinSize(d(wx.Size(-1, 160)))
        self.keylist.InsertColumn(0, 'Action', width=d(290))
        self.keylist.InsertColumn(1, 'Shortcuts', width=d(290))
        for i, a in enumerate(ACTIONS):
            self.keylist.InsertItem(i, a[1])
        for name in self.names:
            self.show_row(name)
        frame.add(self.keylist, pad=8, grow=1)
        col.Add(frame, 1, wx.EXPAND | wx.LEFT | wx.RIGHT, self.pad)
        col.AddSpacer(d(12))
        self.add_btn = Btn(page, 'Add shortcut…', "primary", small=True, back="bg")
        self.del_btn = Btn(page, 'Remove shortcut…', small=True, back="bg")
        self.def_btn = Btn(page, 'Default', small=True, back="bg")
        all_btn = Btn(page, 'Reset all', small=True, back="bg")
        buttons = wx.BoxSizer(wx.HORIZONTAL)
        for b in (self.add_btn, self.del_btn, self.def_btn):
            buttons.Add(b, 0, wx.RIGHT, d(8))
        buttons.AddStretchSpacer()
        buttons.Add(all_btn)
        col.Add(buttons, 0, wx.EXPAND | wx.LEFT | wx.RIGHT, self.pad)
        col.AddSpacer(d(8))
        self.key_note = wx.StaticText(page, label="", size=d(wx.Size(-1, 22)), style=wx.ST_NO_AUTORESIZE | wx.ST_ELLIPSIZE_END)
        self.key_note.SetForegroundColour(p["muted"])
        self.key_note.SetBackgroundColour(p["bg"])
        col.Add(self.key_note, 0, wx.EXPAND | wx.LEFT | wx.RIGHT, self.pad)
        col.AddSpacer(d(10))
        self.keylist.Bind(wx.EVT_LIST_ITEM_SELECTED, lambda e: self.sync_keys())
        self.keylist.Bind(wx.EVT_LIST_ITEM_DESELECTED, lambda e: self.sync_keys())
        self.keylist.Bind(wx.EVT_LIST_ITEM_ACTIVATED, lambda e: self.add_key())
        self.add_btn.Bind(wx.EVT_BUTTON, lambda e: self.add_key())
        self.del_btn.Bind(wx.EVT_BUTTON, lambda e: self.del_key())
        self.def_btn.Bind(wx.EVT_BUTTON, lambda e: self.default_key())
        all_btn.Bind(wx.EVT_BUTTON, lambda e: self.reset_keys())
        self.sync_keys()

    def show_row(self, name):
        keys = "   ·   ".join(pretty(c) for c in self.table[name])
        self.keylist.SetItem(self.names.index(name), 1, keys or '(unassigned)')

    def sync_keys(self):

        i = self.keylist.GetFirstSelected()
        have = self.table[self.names[i]] if i >= 0 else []
        self.add_btn.Enable(i >= 0)
        self.del_btn.Enable(bool(have))
        self.def_btn.Enable(i >= 0 and have != list(ACTIONS[i][2]))

    def key_done(self, name, note):
        self.show_row(name)
        self.key_note.SetLabel(note)
        self.sync_keys()

    def add_key(self):
        i = self.keylist.GetFirstSelected()
        if i < 0:
            return
        name, what = self.names[i], ACTIONS[i][1]
        if len(self.table[name]) >= MAX_KEYS:
            wx.MessageBox('Each action can have up to %d shortcuts. Remove a shortcut before adding another.' % MAX_KEYS, "Lite",
                          wx.ICON_INFORMATION, self)
            return
        dlg = KeyDialog(self, what)
        combo = dlg.combo if dlg.ShowModal() == wx.ID_OK else None
        dlg.Destroy()
        if combo is None:
            return
        if combo in self.table[name]:
            self.key_done(name, '%s is already assigned to “%s”.' % (pretty(combo), what))
            return
        owner = next((n for n, keys in self.table.items() if combo in keys), None)
        if owner is not None:
            ask = wx.MessageBox('%s is assigned to “%s”. Assign it to “%s” and remove it from the other action?'
                                % (pretty(combo), LABELS[owner], what), "Lite", wx.YES_NO | wx.ICON_QUESTION, self)
            if ask != wx.YES:
                return
            self.table[owner].remove(combo)
            self.show_row(owner)
        self.table[name].append(combo)
        self.key_done(name, 'Added %s to “%s”.' % (pretty(combo), what))

    def del_key(self):
        i = self.keylist.GetFirstSelected()
        have = self.table[self.names[i]] if i >= 0 else []
        if not have:
            return
        name, what = self.names[i], ACTIONS[i][1]
        gone = have[0]
        if len(have) > 1:
            dlg = wx.SingleChoiceDialog(self, 'Which shortcut should be removed from “%s”?' % what, 'Remove shortcut', [pretty(c) for c in have])
            gone = have[dlg.GetSelection()] if dlg.ShowModal() == wx.ID_OK else None
            dlg.Destroy()
        if gone is not None:
            have.remove(gone)
            self.key_done(name, 'Removed %s from “%s”.' % (pretty(gone), what))

    def default_key(self):

        i = self.keylist.GetFirstSelected()
        if i < 0:
            return
        name, what, defaults = self.names[i], ACTIONS[i][1], ACTIONS[i][2]
        taken = []
        for combo in defaults:
            for other, keys in self.table.items():
                if other != name and combo in keys:
                    keys.remove(combo)
                    taken.append('%s from “%s”' % (pretty(combo), LABELS[other]))
                    self.show_row(other)
        self.table[name] = list(defaults)
        note = 'Restored the default shortcut for “%s”.' % what
        self.key_done(name, note + (' Removed ' + ", ".join(taken) + "." if taken else ""))

    def reset_keys(self):
        ask = wx.MessageBox('Restore default shortcuts for all actions?', "Lite", wx.YES_NO | wx.ICON_QUESTION, self)
        if ask == wx.YES:
            self.table = bindings({})
            for name in self.names:
                self.show_row(name)
            self.key_note.SetLabel('All default shortcuts have been restored.')
            self.sync_keys()


    def sync_res(self):

        for title, text in res_summary(list(RES_MODES)[self.res_list.GetSelection()]):
            self.set_note(self.res_notes[title], text, wrap=560)

    def sync_dns(self):

        live = bool(self.dns.GetValue()) and self.win
        self.dns_list.Enable(live)
        self.dns_fb.Enable(live)
        self.dns_url.Enable(live and DNS_ORDER[self.dns_list.GetSelection()] == "custom")
        self.dns_test.Enable(live)

    def open_manage(self, on_manage):

        if on_manage:
            on_manage(self)
        self.sync_exit_clear()

    def sync_exit_clear(self):

        if not self.win:
            return
        level, why = exit_clear_status(self.clear_exit.GetValue(), len(self.live_cfg["keep_sites"]), self.webdata.GetValue(),
                                       self.engine)
        role = {"block": "bad", "warn": "accent"}.get(level, "muted")
        self.exit_note._lite_role = role
        self.set_note(self.exit_note, EXIT_CLEAR_INFO + ("\n\n" + why if why else ""), role)

    def test_dns(self):

        key, custom = DNS_ORDER[self.dns_list.GetSelection()], self.dns_url.GetValue()
        if key == "custom" and not parse_doh(custom):
            self.set_note(self.dns_state, 'Invalid DoH URL. Example: https://dns.example.com/dns-query', "bad")
            return
        self.dns_test.Enable(False)
        self.set_note(self.dns_state, 'Testing connection…')
        servers = dns_servers(key, custom)

        def work():
            try:
                result = Resolver(servers=servers).check("example.com")
            except Exception as err:
                result = (0, [], str(err) or type(err).__name__)
            wx.CallAfter(self.dns_tested, *result)

        threading.Thread(target=work, daemon=True).start()

    def dns_tested(self, ms, ips, err):
        if self.closed:
            return
        self.sync_dns()
        if err:
            self.set_note(self.dns_state, 'Connection failed: %s' % err, "bad")
        else:
            self.set_note(self.dns_state, 'Connected in %d ms (example.com → %s).' % (ms, ", ".join(ips[:2])), "good")


    def build_storage(self, page, col):

        d, p = self.FromDIP, self.pal
        col.Add(self.text(page, 'Data locations', "muted", True, 0, "bg"), 0, wx.LEFT | wx.RIGHT, self.pad + d(4))
        col.AddSpacer(d(6))
        frame = Card(page)
        self.spots = wx.ListCtrl(frame, style=wx.LC_REPORT | wx.LC_SINGLE_SEL | wx.BORDER_NONE)
        self.spots.SetBackgroundColour(p["card"])
        self.spots.SetTextColour(p["fg"])
        self.spots.SetMinSize(d(wx.Size(-1, 200)))
        self.spots.InsertColumn(0, 'Data', width=d(160))
        self.spots.InsertColumn(1, 'Path', width=d(320))
        self.spots.InsertColumn(2, 'Size', width=d(90))
        frame.add(self.spots, pad=8)
        col.Add(frame, 0, wx.EXPAND | wx.LEFT | wx.RIGHT, self.pad)
        col.AddSpacer(d(10))
        self.open_btn = Btn(page, 'Open folder', "primary", small=True, back="bg")
        self.copy_btn = Btn(page, 'Copy path', small=True, back="bg")
        again = Btn(page, 'Refresh', small=True, back="bg")
        buttons = wx.BoxSizer(wx.HORIZONTAL)
        for b in (self.open_btn, self.copy_btn, again):
            buttons.Add(b, 0, wx.RIGHT, d(8))
        col.Add(buttons, 0, wx.LEFT | wx.RIGHT, self.pad)
        col.AddSpacer(d(6))
        self.store_note = wx.StaticText(page, label="", size=d(wx.Size(-1, 22)), style=wx.ST_NO_AUTORESIZE | wx.ST_ELLIPSIZE_END)
        self.store_note.SetForegroundColour(p["muted"])
        self.store_note.SetBackgroundColour(p["bg"])
        col.Add(self.store_note, 0, wx.EXPAND | wx.LEFT | wx.RIGHT, self.pad)
        col.AddSpacer(d(12))
        c = self.card(page, col, 'Change storage location')
        self.data_box, self.data_note, self.data_pick, self.data_home = self.place(
            c, 'Lite data', 'Settings, bookmarks, history, and wallpaper. Changes take effect immediately and existing data is moved.')
        self.web_box, self.web_note, self.web_pick, self.web_home = self.place(
            c, 'Website data', 'Cookies, localStorage, IndexedDB, and cache managed by WebView2. Changes take effect the next time Lite starts.')
        tail = ('The custom location is stored in ~/.lite/location.json (this file always remains in ~/.lite so Lite can find the location). If the selected folder already contains other files, Lite uses a “Lite” subfolder. The LITE_DATA environment variable takes precedence over this setting.')
        if not self.win:
            tail = 'Website data storage is available only on Windows (Edge WebView2). ' + tail
        col.Add(self.text(page, tail, "muted", back="bg", wrap=600), 0, wx.LEFT | wx.RIGHT, self.pad)
        col.AddSpacer(d(16))
        self.spots.Bind(wx.EVT_LIST_ITEM_SELECTED, lambda e: self.sync_spots())
        self.spots.Bind(wx.EVT_LIST_ITEM_DESELECTED, lambda e: self.sync_spots())
        self.spots.Bind(wx.EVT_LIST_ITEM_ACTIVATED, lambda e: self.open_spot())
        self.open_btn.Bind(wx.EVT_BUTTON, lambda e: self.open_spot())
        self.copy_btn.Bind(wx.EVT_BUTTON, lambda e: self.copy_spot())
        again.Bind(wx.EVT_BUTTON, lambda e: self.show_storage())
        for what, pick, home in (("data", self.data_pick, self.data_home), ("web", self.web_pick, self.web_home)):
            pick.Bind(wx.EVT_BUTTON, lambda e, w=what: self.pick_place(w))
            home.Bind(wx.EVT_BUTTON, lambda e, w=what: self.reset_place(w))
        self.storage_ready = False

    def place(self, card, title, desc):

        d, p = self.FromDIP, self.pal
        box = wx.TextCtrl(card, style=wx.TE_READONLY)
        box.SetBackgroundColour(p["bg"])
        box.SetForegroundColour(p["fg"])
        pick, home = Btn(card, 'Change location…', "primary", small=True), Btn(card, 'Restore default', small=True)
        line = wx.BoxSizer(wx.HORIZONTAL)
        line.Add(pick, 0, wx.RIGHT, d(8))
        line.Add(home)
        stack = wx.BoxSizer(wx.VERTICAL)
        stack.Add(box, 0, wx.EXPAND)
        stack.Add(line, 0, wx.TOP, d(8))
        note = self.row(card, title, desc, stack, below=True)
        return box, note, pick, home

    @staticmethod
    def size_text(size):
        return 'not available' if size is None else 'calculating…' if size < 0 else fmt_size(size)

    def say(self, text, role="muted"):

        self.store_note.SetForegroundColour(self.pal[role])
        self.store_note.SetLabel(text)

    def show_storage(self):

        self.storage_token += 1
        token, self.spot_rows = self.storage_token, storage_rows()
        self.spots.DeleteAllItems()
        for i, s in enumerate(self.spot_rows):
            self.spots.InsertItem(i, s.label)
            self.spots.SetItem(i, 1, str(s.path))
            self.spots.SetItem(i, 2, self.size_text(s.size))
        if self.spot_rows:
            self.spots.Select(0)
        self.sync_spots()

        wanted = locate_data()[0]
        self.data_box.ChangeValue(str(APP))
        if APP_SOURCE == "env":
            text, role = ('The %s environment variable controls this location, so it cannot be changed here. Remove the variable and restart Lite to change it.'
                          % ENV_DATA), "muted"
        elif not same_path(wanted, APP):
            text, role = 'Lite will use %s the next time it starts.' % wanted, "accent"
        else:
            text, role = 'Using location %s.' % ('selected by you' if APP_SOURCE == "custom" else 'default'), "muted"
        self.set_note(self.data_note, text, role, 560)
        self.data_pick.Enable(APP_SOURCE != "env")
        self.data_home.Enable(APP_SOURCE != "env" and (APP_SOURCE == "custom" or not same_path(wanted, APP)))

        live, moving = False, False
        if self.win:
            root = web_root()
            want = user_path(read_pointer().get("profile")) or default_web_root() or root
            self.web_box.ChangeValue(str(root) if root is not None else "")
            moving = root is not None and not same_path(want, root)
            live = WEB_SOURCE != "env"
            if not live:
                text, role = 'The %s environment variable controls this location, so it cannot be changed here.' % PROFILE_ENV, "muted"
            elif moving:
                text, role = 'Lite will use %s the next time it starts.' % want, "accent"
            else:
                text, role = 'Using location %s.' % ('selected by you' if WEB_SOURCE == "custom" else 'default'), "muted"
        else:
            text, role = 'Available only on Windows (Edge WebView2).', "muted"
        self.set_note(self.web_note, text, role, 560)
        self.web_pick.Enable(live)
        self.web_home.Enable(live and (WEB_SOURCE == "custom" or moving))

        todo = [(i, s.path) for i, s in enumerate(self.spot_rows) if s.folder and s.size == -1]
        if todo:
            threading.Thread(target=self.measure_spots, args=(token, todo), daemon=True).start()

    def measure_spots(self, token, todo):
        for i, path in todo:
            wx.CallAfter(self.spot_sized, token, i, dir_size(path))

    def spot_sized(self, token, i, size):
        if self.closed or token != self.storage_token:
            return
        self.spots.SetItem(i, 2, fmt_size(size))

    def sync_spots(self):

        on = self.spots.GetFirstSelected() >= 0
        self.open_btn.Enable(on)
        self.copy_btn.Enable(on)

    def open_spot(self):

        i = self.spots.GetFirstSelected()
        if i < 0:
            return
        spot = self.spot_rows[i]
        folder = spot.path if spot.folder else spot.path.parent
        while not folder.is_dir() and folder != folder.parent:
            folder = folder.parent
        if wx.LaunchDefaultApplication(str(folder)):
            self.say('Opened %s' % folder)
        else:
            self.say('Could not open %s' % folder, "bad")

    def copy_spot(self):
        i = self.spots.GetFirstSelected()
        if i < 0:
            return
        done = False
        if wx.TheClipboard.Open():
            try:
                done = wx.TheClipboard.SetData(wx.TextDataObject(str(self.spot_rows[i].path)))
            finally:
                wx.TheClipboard.Close()
        self.say('Path copied.' if done else 'Could not copy to the clipboard.', "muted" if done else "bad")

    def pick_place(self, what):

        current = APP if what == "data" else web_root()
        title = 'Choose the folder for Lite data' if what == "data" else 'Choose the folder for website data'
        dlg = wx.DirDialog(self, title, defaultPath=str(current) if current is not None and current.is_dir() else "",
                           style=wx.DD_DEFAULT_STYLE)
        path = dlg.GetPath() if dlg.ShowModal() == wx.ID_OK else ""
        dlg.Destroy()
        if path and self.on_locate and self.on_locate(self, what, Path(path)):
            self.show_storage()

    def reset_place(self, what):

        if self.on_locate and self.on_locate(self, what, None):
            self.show_storage()


# --- Cookie and website data manager ---
NEED_ENGINE = ('Full management is disabled. Enable "Allow full management" in Settings > Privacy, then restart Lite.\n\nThe "Current page" tab remains available.')
NO_ENGINE = 'This feature is available only on Windows (Edge WebView2).\n\nThe "Current page" tab remains available.'
WEBDATA_WARNING = ('Enabling this option makes WebView2 open a debugging port on 127.0.0.1 for as long as Lite is running.\n\nWebsites cannot connect to this port, but ANY program on this computer (including programs running under other signed-in Windows accounts) can connect without a password. Such programs could read cookies, including HttpOnly cookies, access pages where you are signed in, or control those pages.\n\nEnable this only when you need to inspect or edit HttpOnly cookies or data for all sites. Turn it off and restart Lite when finished. Do not enable it on shared computers or when you do not trust all running software.\n\nEnable full management?')
PAGE_AREAS = (("local", "localStorage"), ("session", "sessionStorage"), ("idb", "IndexedDB"),
              ("cache", "Cache Storage"), ("worker", "Service Worker"))
PAGE_FIELDS = {"local": "local", "session": "session", "idb": "idb", "cache": "caches", "worker": "workers"}


def page_items(d, area):

    raw = d.get(PAGE_FIELDS[area]) if isinstance(d, dict) else None
    if not isinstance(raw, list):
        return None
    out = []
    for it in raw:
        if not isinstance(it, list) or len(it) < 2 or not isinstance(it[0], str):
            continue
        key, val = it[0], it[1]
        if area in ("local", "session"):
            if isinstance(val, str):
                cut = len(it) > 2 and bool(it[2])
                out.append({"cols": (short(key, 80), short(val, 160) + (' (truncated)' if cut else "")),
                            "key": key, "value": val, "cut": cut})
        elif isinstance(val, (int, float, str)):
            text = {"idb": 'version %s', "cache": '%s items'}.get(area, "%s") % val
            out.append({"cols": (short(key, 80), text), "key": key, "value": "", "cut": True})
    return out


# --- Cookie manager UI: shares the Settings palette and custom controls ---


def clamp(value, low, high):
    return max(low, min(high, value))


def grid_max_offset(n, row_h, view_h):

    return max(0, n * row_h - view_h)


def grid_row_at(y, offset, row_h, n):

    if y < 0 or row_h <= 0:
        return -1
    i = (y + offset) // row_h
    return i if 0 <= i < n else -1


def grid_col_at(x, widths):

    if x < 0:
        return -1
    for i, width in enumerate(widths):
        if x < width:
            return i
        x -= width
    return -1


def grid_border_at(x, widths, slop):

    edge = 0
    for i, width in enumerate(widths):
        edge += width
        if abs(x - edge) <= slop:
            return i
    return -1


def grid_reveal(i, offset, row_h, view_h):

    top, bottom = i * row_h, (i + 1) * row_h
    if top < offset:
        return top
    if bottom > offset + view_h:
        return bottom - view_h
    return offset


def scroll_thumb(total, view, offset, track, least):

    if total <= view or track <= 0:
        return 0, track
    height = clamp(round(track * view / total), min(least, track), track)
    return round((track - height) * offset / (total - view)), height


def offset_for_thumb(top, total, view, track, thumb):

    room = track - thumb
    if room <= 0 or total <= view:
        return 0
    return round(clamp(top, 0, room) / room * (total - view))


class GridModel:


    def __init__(self):
        self.rows, self.sel, self.anchor, self.cursor = [], set(), -1, -1

    def set_rows(self, rows, keep=False):

        old = self.sel
        self.rows = rows
        self.sel = {i for i in old if i < len(rows)} if keep else set()
        self.anchor = self.cursor = min(self.sel) if self.sel else -1

    def chosen(self):
        return sorted(self.sel)

    def click(self, i, ctrl=False, shift=False):

        if not 0 <= i < len(self.rows):
            return False
        before = set(self.sel)
        if shift and self.anchor >= 0:
            low, high = sorted((self.anchor, i))
            span = set(range(low, high + 1))
            self.sel = (self.sel | span) if ctrl else span
        elif ctrl:
            self.sel = self.sel ^ {i}
            self.anchor = i
        else:
            self.sel = {i}
            self.anchor = i
        self.cursor = i
        return self.sel != before

    def move(self, to, shift=False):

        if not self.rows:
            return False
        to = clamp(to, 0, len(self.rows) - 1)
        before = set(self.sel)
        if shift and self.anchor >= 0:
            low, high = sorted((self.anchor, to))
            self.sel = set(range(low, high + 1))
        else:
            self.sel = {to}
            self.anchor = to
        self.cursor = to
        return self.sel != before

    def select_all(self):
        before = set(self.sel)
        self.sel = set(range(len(self.rows)))
        self.anchor, self.cursor = (0, len(self.rows) - 1) if self.rows else (-1, -1)
        return self.sel != before


def fit_text(gc, text, width):

    if width <= 0:
        return ""
    if gc.GetTextExtent(text)[0] <= width:
        return text
    low, high = 0, len(text)
    while low < high:
        mid = (low + high + 1) // 2
        if gc.GetTextExtent(text[:mid] + "…")[0] <= width:
            low = mid
        else:
            high = mid - 1
    return text[:low] + "…"


class DataGrid(wx.Control):


    def __init__(self, parent, cols, empty=""):
        super().__init__(parent, style=wx.BORDER_NONE | wx.WANTS_CHARS)
        d = self.FromDIP
        self.model = GridModel()
        self.titles = [c[0] for c in cols]
        self.widths = [d(c[1]) for c in cols]
        self.muted = [len(c) > 2 and bool(c[2]) for c in cols]
        self.row_h, self.head_h, self.bar_w = d(30), d(34), d(14)
        self.offset, self.hot, self.focus, self.bar_hot = 0, -1, False, False
        self.sort, self.empty, self.drag = (-1, False), empty, None
        self.on_change = self.on_open = self.on_sort = self.on_delete = None
        self.SetBackgroundStyle(wx.BG_STYLE_PAINT)
        self.SetMinSize(wx.Size(d(240), d(140)))
        self.Bind(wx.EVT_PAINT, self.on_paint)
        self.Bind(wx.EVT_SIZE, self.on_size)
        self.Bind(wx.EVT_LEFT_DOWN, self.on_down)
        self.Bind(wx.EVT_LEFT_UP, self.on_up)
        self.Bind(wx.EVT_LEFT_DCLICK, self.on_dclick)
        self.Bind(wx.EVT_MOTION, self.on_move)
        self.Bind(wx.EVT_LEAVE_WINDOW, self.on_leave)
        self.Bind(wx.EVT_MOUSEWHEEL, self.on_wheel)
        self.Bind(wx.EVT_KEY_DOWN, self.on_key)
        self.Bind(wx.EVT_SET_FOCUS, lambda e: self.set_focus(True))
        self.Bind(wx.EVT_KILL_FOCUS, lambda e: self.set_focus(False))
        if hasattr(wx, "EVT_MOUSE_CAPTURE_LOST"):
            self.Bind(wx.EVT_MOUSE_CAPTURE_LOST, lambda e: self.end_drag())

    def AcceptsFocus(self):
        return self.IsEnabled() and self.IsShown()

    def AcceptsFocusFromKeyboard(self):
        return self.AcceptsFocus()


    def show(self, rows, keep=False):

        self.model.set_rows(rows, keep)
        self.hot = -1
        self.offset = self.offset if keep else 0
        self.clamp_offset()
        self.Refresh()

    def chosen(self):

        return self.model.chosen()

    def set_sort(self, col, desc):
        self.sort = (col, desc)
        self.Refresh()

    def set_empty(self, text):
        self.empty = text
        self.Refresh()


    def view_h(self):
        return max(0, self.GetClientSize().height - self.head_h - 2)

    def total_h(self):
        return len(self.model.rows) * self.row_h

    def has_bar(self):
        return self.total_h() > self.view_h()

    def clamp_offset(self):
        self.offset = clamp(self.offset, 0, grid_max_offset(len(self.model.rows), self.row_h, self.view_h()))

    def scroll_to(self, offset):
        old = self.offset
        self.offset = offset
        self.clamp_offset()
        if self.offset != old:
            self.Refresh()

    def track(self):

        d = self.FromDIP
        w = self.GetClientSize().width
        return w - self.bar_w + d(3), self.head_h + d(6), max(1, self.view_h() - d(10))

    def thumb(self):
        _x, y, track_h = self.track()
        top, height = scroll_thumb(self.total_h(), self.view_h(), self.offset, track_h, self.FromDIP(28))
        return y + top, height

    def area(self, x, y):

        w = self.GetClientSize().width
        if y < self.head_h:
            edge = grid_border_at(x, self.widths, self.FromDIP(4))
            if edge >= 0:
                return "border", edge
            col = grid_col_at(x, self.widths)
            return ("head", col) if col >= 0 else (None, None)
        if self.has_bar() and x >= w - self.bar_w:
            return "bar", None
        row = grid_row_at(y - self.head_h - 1, self.offset, self.row_h, len(self.model.rows))
        return ("row", row) if row >= 0 else (None, None)


    def on_paint(self, _):
        p = self.GetTopLevelParent().pal
        dc = wx.AutoBufferedPaintDC(self)
        dc.SetBackground(wx.Brush(p["bg"]))
        dc.Clear()
        w, h = self.GetClientSize()
        gc = wx.GraphicsContext.Create(dc)
        if gc is None or w < 16 or h < self.head_h + 4:
            return
        self.draw(gc, w, h, p)

    def draw(self, gc, w, h, p):
        d = self.FromDIP
        gc.SetPen(wx.Pen(p["hover"], 1))
        gc.SetBrush(wx.Brush(p["card"]))
        gc.DrawRoundedRectangle(0.5, 0.5, w - 1, h - 1, d(10))
        pad, font = d(12), self.GetFont()
        bold = font.Bold()

        gc.SetFont(bold, p["muted"])
        th = gc.GetTextExtent("Ag")[1]
        x = 0
        for i, (title, width) in enumerate(zip(self.titles, self.widths)):
            text = title + (" ▼" if self.sort[1] else " ▲") if i == self.sort[0] else title
            gc.SetFont(bold, p["fg"] if i == self.sort[0] else p["muted"])
            gc.Clip(x, 1, max(1, width - d(4)), self.head_h)
            gc.DrawText(fit_text(gc, text, width - 2 * pad), x + pad, (self.head_h - th) / 2)
            gc.ResetClip()
            x += width
        gc.SetPen(wx.Pen(p["hover"], 1))
        gc.StrokeLine(d(1), self.head_h, w - d(1), self.head_h)
        rows, n = self.model.rows, len(self.model.rows)
        top, body = self.head_h + 1, h - self.head_h - 2
        if not n:
            gc.SetFont(font, p["muted"])
            lines = (self.empty or "").split("\n")
            lh = gc.GetTextExtent("Ag")[1] + d(4)
            y = top + max(d(10), (body - lh * len(lines)) / 2)
            for line in lines:
                lw = gc.GetTextExtent(line)[0]
                gc.DrawText(line, max(pad, (w - lw) / 2), y)
                y += lh
            self.ring(gc, w, h, p)
            return
        gc.Clip(0, top, w, body)
        bar = self.has_bar()
        right = w - (self.bar_w if bar else 0)
        first = self.offset // self.row_h
        y = top - self.offset % self.row_h
        gc.SetFont(font, p["fg"])
        th = gc.GetTextExtent("Ag")[1]
        for i in range(first, n):
            if y >= h:
                break
            sel, hot = i in self.model.sel, i == self.hot
            if sel or hot:
                gc.SetPen(wx.TRANSPARENT_PEN)
                tint = mix(p["card"], p["accent"], 0.34 if self.focus else 0.22) if sel else mix(p["card"], p["fg"], 0.06)
                gc.SetBrush(wx.Brush(tint))
                gc.DrawRoundedRectangle(d(4), y + 1, right - d(8), self.row_h - 2, d(6))
            x = 0
            for j, width in enumerate(self.widths):
                cell = str(rows[i][j]) if j < len(rows[i]) else ""
                gc.SetFont(font, p["muted"] if self.muted[j] else p["fg"])
                gc.DrawText(fit_text(gc, cell.replace("\r", " ").replace("\n", " "), width - 2 * pad), x + pad, y + (self.row_h - th) / 2)
                x += width
            y += self.row_h
        gc.ResetClip()
        if bar:
            tx, ty, track_h = self.track()
            gc.SetPen(wx.TRANSPARENT_PEN)
            gc.SetBrush(wx.Brush(p["scroll_track"]))
            gc.DrawRoundedRectangle(tx, ty, d(8), track_h, d(4))
            top_y, height = self.thumb()
            lit = self.bar_hot or (self.drag is not None and self.drag[0] == "bar")
            gc.SetBrush(wx.Brush(p["scroll_hover"] if lit else p["scroll_thumb"]))
            gc.DrawRoundedRectangle(tx, top_y, d(8), height, d(4))
        self.ring(gc, w, h, p)

    def ring(self, gc, w, h, p):
        if self.focus:
            gc.SetPen(wx.Pen(p["accent"], 2))
            gc.SetBrush(wx.TRANSPARENT_BRUSH)
            gc.DrawRoundedRectangle(1, 1, w - 2, h - 2, self.FromDIP(10))


    def set_focus(self, on):
        self.focus = on
        self.Refresh()

    def changed(self):
        if self.on_change:
            self.on_change()

    def on_size(self, e):
        self.clamp_offset()
        self.Refresh()
        e.Skip()

    def on_leave(self, e):
        if self.drag is None and (self.hot != -1 or self.bar_hot):
            self.hot, self.bar_hot = -1, False
            self.Refresh()

    def on_wheel(self, e):
        rotation, delta = e.GetWheelRotation(), max(1, e.GetWheelDelta())
        self.scroll_to(self.offset - round(rotation / delta * self.row_h * 3))

    def on_down(self, e):
        self.SetFocus()
        x, y = e.GetX(), e.GetY()
        kind, i = self.area(x, y)
        if kind == "border":
            self.drag = ("col", i, x, self.widths[i])
        elif kind == "head":
            self.drag = ("head", i)
        elif kind == "bar":
            top, height = self.thumb()
            if top <= y <= top + height:
                self.drag = ("bar", y - top)
            else:
                self.scroll_to(self.offset + (self.view_h() if y > top else -self.view_h()))
        elif kind == "row":
            if self.model.click(i, e.CmdDown(), e.ShiftDown()):
                self.changed()
            self.Refresh()
        if self.drag is not None and not self.HasCapture():
            self.CaptureMouse()

    def end_drag(self):
        self.drag = None
        if self.HasCapture():
            self.ReleaseMouse()
        self.Refresh()

    def on_up(self, e):
        drag = self.drag
        self.end_drag()
        if drag and drag[0] == "head":
            kind, i = self.area(e.GetX(), e.GetY())
            if kind == "head" and i == drag[1] and self.on_sort:
                self.on_sort(i)

    def on_dclick(self, e):
        kind, i = self.area(e.GetX(), e.GetY())
        if kind == "row" and self.on_open:
            self.on_open()

    def on_move(self, e):
        x, y = e.GetX(), e.GetY()
        if self.drag is not None and self.drag[0] == "col":
            _kind, i, x0, w0 = self.drag
            self.widths[i] = max(self.FromDIP(48), w0 + x - x0)
            self.Refresh()
            return
        if self.drag is not None and self.drag[0] == "bar":
            _x, ty, track_h = self.track()
            _top, height = self.thumb()
            self.scroll_to(offset_for_thumb(y - self.drag[1] - ty, self.total_h(), self.view_h(), track_h, height))
            return
        if self.drag is not None:
            return
        kind, i = self.area(x, y)
        hot, bar = (i if kind == "row" else -1), kind == "bar"
        self.SetCursor(wx.Cursor(wx.CURSOR_SIZEWE if kind == "border" else wx.CURSOR_ARROW))
        if hot != self.hot or bar != self.bar_hot:
            self.hot, self.bar_hot = hot, bar
            self.Refresh()

    def go(self, to, shift=False):
        changed = self.model.move(to, shift)
        self.scroll_to(grid_reveal(self.model.cursor, self.offset, self.row_h, self.view_h()))
        self.Refresh()
        if changed:
            self.changed()

    def on_key(self, e):
        code, shift = e.GetKeyCode(), e.ShiftDown()
        page = max(1, self.view_h() // self.row_h)
        m = self.model
        if code == wx.WXK_TAB:
            self.Navigate(wx.NavigationKeyEvent.IsBackward if shift else wx.NavigationKeyEvent.IsForward)
        elif code == wx.WXK_UP:
            self.go(m.cursor - 1, shift)
        elif code == wx.WXK_DOWN:
            self.go(m.cursor + 1, shift)
        elif code == wx.WXK_PAGEUP:
            self.go(m.cursor - page, shift)
        elif code == wx.WXK_PAGEDOWN:
            self.go(m.cursor + page, shift)
        elif code == wx.WXK_HOME:
            self.go(0, shift)
        elif code == wx.WXK_END:
            self.go(len(m.rows) - 1, shift)
        elif e.CmdDown() and code in (ord("A"), ord("a")):
            if m.select_all():
                self.changed()
            self.Refresh()
        elif code in (wx.WXK_RETURN, wx.WXK_NUMPAD_ENTER) and self.on_open:
            self.on_open()
        elif code == wx.WXK_DELETE and self.on_delete:
            self.on_delete()
        else:
            e.Skip()


class FieldBox(wx.Panel):


    def __init__(self, parent, value="", hint="", multiline=False, rows=1, readonly=False, enter=False, back="bg"):
        super().__init__(parent, style=wx.BORDER_NONE)
        p, d = self.GetTopLevelParent().pal, self.FromDIP
        self.back, self.focus = back, False
        self.fill = p["card"] if back == "bg" else p["bg"]
        self.SetBackgroundStyle(wx.BG_STYLE_PAINT)
        style = wx.BORDER_NONE | (wx.TE_MULTILINE if multiline else (wx.TE_PROCESS_ENTER if enter else 0)) | (wx.TE_READONLY if readonly else 0)
        self.edit = wx.TextCtrl(self, value=value, style=style)
        self.edit.SetBackgroundColour(self.fill)
        self.edit.SetForegroundColour(p["fg"])
        if hint and not multiline:
            self.edit.SetHint(hint)
        row = wx.BoxSizer(wx.HORIZONTAL)
        if multiline:
            row.Add(self.edit, 1, wx.EXPAND | wx.ALL, d(9))
            self.SetMinSize(wx.Size(-1, rows * self.edit.GetCharHeight() + d(22)))
        else:
            row.Add(self.edit, 1, wx.ALIGN_CENTER_VERTICAL | wx.LEFT | wx.RIGHT, d(11))
            self.SetMinSize(wx.Size(-1, d(38)))
        self.SetSizer(row)
        self.Bind(wx.EVT_PAINT, self.on_paint)
        self.Bind(wx.EVT_SIZE, lambda e: (self.Refresh(), e.Skip()))
        self.edit.Bind(wx.EVT_SET_FOCUS, lambda e: (self.set_focus(True), e.Skip()))
        self.edit.Bind(wx.EVT_KILL_FOCUS, lambda e: (self.set_focus(False), e.Skip()))

    def set_focus(self, on):
        self.focus = on
        self.Refresh()

    def on_paint(self, _):
        p = self.GetTopLevelParent().pal
        dc = wx.AutoBufferedPaintDC(self)
        dc.SetBackground(wx.Brush(p[self.back]))
        dc.Clear()
        w, h = self.GetClientSize()
        gc = wx.GraphicsContext.Create(dc)
        if gc is None or w < 6 or h < 6:
            return
        gc.SetPen(wx.Pen(p["accent"] if self.focus else p["hover"], 2 if self.focus else 1))
        gc.SetBrush(wx.Brush(self.fill))
        gc.DrawRoundedRectangle(1, 1, w - 2, h - 2, self.FromDIP(9))

    def GetValue(self):
        return self.edit.GetValue()

    def SetValue(self, value):
        self.edit.SetValue(value)

    def ChangeValue(self, value):
        self.edit.ChangeValue(value)

    def SelectAll(self):
        self.edit.SelectAll()

    def SetFocus(self):
        self.edit.SetFocus()

    def Enable(self, enable=True):
        self.edit.Enable(enable)
        return super().Enable(enable)


class GlyphBadge(wx.Panel):


    def __init__(self, parent, glyph, role):
        super().__init__(parent, size=parent.FromDIP(wx.Size(40, 40)))
        self.glyph, self.role = glyph, role
        self.SetMinSize(parent.FromDIP(wx.Size(40, 40)))
        self.SetBackgroundStyle(wx.BG_STYLE_PAINT)
        self.Bind(wx.EVT_PAINT, self.on_paint)

    def on_paint(self, _):
        p = self.GetTopLevelParent().pal
        dc = wx.AutoBufferedPaintDC(self)
        dc.SetBackground(wx.Brush(p["bg"]))
        dc.Clear()
        w, h = self.GetClientSize()
        gc = wx.GraphicsContext.Create(dc)
        if gc is None:
            return
        tone = p[self.role]
        gc.SetPen(wx.TRANSPARENT_PEN)
        gc.SetBrush(wx.Brush(mix(p["bg"], tone, 0.2)))
        gc.DrawEllipse(0, 0, w, h)
        font = self.GetFont().Bold()
        font.SetPointSize(font.GetPointSize() + 4)
        gc.SetFont(font, tone)
        tw, th = gc.GetTextExtent(self.glyph)[:2]
        gc.DrawText(self.glyph, (w - tw) / 2, (h - th) / 2)


class Meter(wx.Panel):


    def __init__(self, parent):
        super().__init__(parent, size=parent.FromDIP(wx.Size(-1, 10)))
        self.SetMinSize(parent.FromDIP(wx.Size(360, 10)))
        self.value, self.phase, self.timer = None, 0.0, None
        self.SetBackgroundStyle(wx.BG_STYLE_PAINT)
        self.Bind(wx.EVT_PAINT, self.on_paint)
        self.Bind(wx.EVT_WINDOW_DESTROY, self.on_destroy)

    def on_destroy(self, e):
        if self.timer is not None:
            self.timer.Stop()
        e.Skip()

    def set_percent(self, value):
        self.value = clamp(value, 0, 100) / 100
        self.Refresh()

    def pulse(self):
        self.value = None
        if self.timer is None:
            self.timer = wx.Timer(self)
            self.Bind(wx.EVT_TIMER, self.on_tick, self.timer)
        self.timer.Start(40)

    def on_tick(self, _):
        self.phase = (self.phase + 0.02) % 1.0
        self.Refresh()

    def on_paint(self, _):
        p = self.GetTopLevelParent().pal
        dc = wx.AutoBufferedPaintDC(self)
        dc.SetBackground(wx.Brush(p["bg"]))
        dc.Clear()
        w, h = self.GetClientSize()
        gc = wx.GraphicsContext.Create(dc)
        if gc is None or w < 4 or h < 2:
            return
        gc.SetPen(wx.TRANSPARENT_PEN)
        gc.SetBrush(wx.Brush(p["card"]))
        gc.DrawRoundedRectangle(0, 0, w, h, h / 2)
        gc.SetBrush(wx.Brush(p["accent"]))
        if self.value is None:
            span = w * 0.3
            x = (w + span) * self.phase - span
            gc.Clip(0, 0, w, h)
            gc.DrawRoundedRectangle(x, 0, span, h, h / 2)
            gc.ResetClip()
        elif self.value > 0:
            gc.DrawRoundedRectangle(0, 0, max(h, w * self.value), h, h / 2)


def themed_text(win, parent, label, role="fg", bold=False, big=0, back="bg", wrap=0):

    t = wx.StaticText(parent, label=label)
    font = t.GetFont()
    if bold:
        font = font.Bold()
    if big:
        font.SetPointSize(max(7, font.GetPointSize() + big))
    t.SetFont(font)
    t.SetForegroundColour(win.pal[role])
    t.SetBackgroundColour(win.pal[back])
    t._lite_role, t._lite_back_role = role, back
    if wrap:
        t.Wrap(win.FromDIP(wrap))
    return t


class ThemedDialog(wx.Dialog):


    def __init__(self, parent, app, title, style=wx.DEFAULT_DIALOG_STYLE):
        super().__init__(parent, title=title, style=style)
        self.app = app
        self.pal = dialog_palette(app.dark, app.cfg["colors"], data=True)
        self.SetBackgroundColour(self.pal["bg"])
        paint_titlebar(self, hexstr(self.pal["title_bg"]), hexstr(self.pal["title_fg"]))

    def text(self, parent, label, role="fg", bold=False, big=0, back="bg", wrap=0):
        return themed_text(self, parent, label, role, bold, big, back, wrap)

    def toggle_row(self, card, title, note, ctrl):

        d = self.FromDIP
        left = wx.BoxSizer(wx.VERTICAL)
        left.Add(self.text(card, title, "fg", False, 0, "card"), 0)
        if note:
            left.Add(self.text(card, note, "muted", False, -1, "card", 380), 0, wx.TOP, d(2))
        row = wx.BoxSizer(wx.HORIZONTAL)
        row.Add(left, 1, wx.ALIGN_CENTER_VERTICAL | wx.RIGHT, d(16))
        row.Add(ctrl, 0, wx.ALIGN_CENTER_VERTICAL)
        return row


class MessageBox(ThemedDialog):

    KINDS = {"info": ("i", "accent"), "warn": ("!", "bad"), "danger": ("!", "bad"), "question": ("?", "accent"), "good": ("✓", "good")}

    def __init__(self, parent, app, text, buttons, title="Lite", kind="info", field=None):
        super().__init__(parent, app, title)
        d = self.FromDIP
        glyph, role = self.KINDS.get(kind, self.KINDS["info"])
        self.field, self.buttons, self.default = None, [], None
        body = wx.BoxSizer(wx.VERTICAL)
        body.Add(self.text(self, text, "fg", False, 0, "bg", 440), 0)
        if field is not None:
            self.field = FieldBox(self, field.get("value", ""), "", bool(field.get("multi")), 5 if field.get("multi") else 1, False, not field.get("multi"))
            self.field.SetMinSize(wx.Size(d(440), self.field.GetMinSize().height))
            body.Add(self.field, 0, wx.EXPAND | wx.TOP, d(14))
        top = wx.BoxSizer(wx.HORIZONTAL)
        top.Add(GlyphBadge(self, glyph, role), 0, wx.ALIGN_TOP | wx.RIGHT, d(18))
        top.Add(body, 1)
        row = wx.BoxSizer(wx.HORIZONTAL)
        row.AddStretchSpacer()
        for i, (label, style) in enumerate(buttons):
            btn = Btn(self, label, style, back="bg")
            btn.Bind(wx.EVT_BUTTON, lambda e, i=i: self.EndModal(i))
            row.Add(btn, 0, wx.LEFT, d(8))
            self.buttons.append(btn)
            if self.default is None and style == "primary":
                self.default = i
        col = wx.BoxSizer(wx.VERTICAL)
        col.Add(top, 0, wx.EXPAND | wx.LEFT | wx.RIGHT | wx.TOP, d(26))
        col.Add(row, 0, wx.EXPAND | wx.ALL, d(22))
        self.SetSizerAndFit(col)
        self.SetMinSize(wx.Size(d(420), -1))
        self.CentreOnParent()
        self.Bind(wx.EVT_CHAR_HOOK, self.on_key)
        (self.field if self.field is not None else (self.buttons[self.default] if self.default is not None else self.buttons[0])).SetFocus()

    def on_key(self, e):
        code = e.GetKeyCode()
        multi = self.field is not None and self.field.edit.GetWindowStyleFlag() & wx.TE_MULTILINE
        if code == wx.WXK_ESCAPE:
            self.EndModal(wx.ID_CANCEL)
        elif code in (wx.WXK_RETURN, wx.WXK_NUMPAD_ENTER) and self.default is not None and not multi and not isinstance(wx.Window.FindFocus(), Btn):
            self.EndModal(self.default)
        else:
            e.Skip()


def ask_yes(parent, app, text, yes='OK', no='Cancel', title="Lite", danger=False):

    dlg = MessageBox(parent, app, text, [(no, "normal"), (yes, "alert" if danger else "primary")], title, "danger" if danger else "question")
    ok = dlg.ShowModal() == 1
    dlg.Destroy()
    return ok


def tell(parent, app, text, title="Lite", kind="warn"):

    dlg = MessageBox(parent, app, text, [('Close', "primary")], title, kind)
    dlg.ShowModal()
    dlg.Destroy()


def prompt(parent, app, message, title, value="", multi=False):

    dlg = MessageBox(parent, app, message, [('Cancel', "normal"), ("OK", "primary")], title, "question", {"value": value, "multi": multi})
    text = dlg.field.GetValue() if dlg.ShowModal() == 1 else None
    dlg.Destroy()
    return text


SAME_SITES = ("", "Lax", "Strict", "None")


def build_cookie(domain, name, value, path, expires_text, secure, http_only, same_site, subdomains=False):

    expires = parse_expiry(expires_text)
    if expires is None:
        return None, 'The expiration date must use dd/mm/yyyy hh:mm format (leave blank for a session cookie).'
    domain, path = (domain or "").strip(), (path or "").strip() or "/"
    subdomains = bool(subdomains) or domain.startswith(".")
    host = domain.lstrip(".")
    if not host or re.search(r"[\s/;]", host):
        return None, 'Invalid domain (for example, example.com).'
    if not name or re.search(r"[=;\s\x00-\x1f]", name):
        return None, 'The cookie name cannot be empty or contain =, ;, spaces, or control characters.'
    if not path.startswith("/"):
        return None, 'The path must start with /.'
    if same_site == "None" and not secure:
        return None, 'SameSite=None requires Secure to be enabled.'
    if subdomains and ("." not in host or ":" in host or re.fullmatch(r"\d{1,3}(\.\d{1,3}){3}", host)):
        return None, 'A cookie shared with subdomains requires a dotted domain (such as example.com). Disable this option for IP addresses and hostnames such as localhost.'
    if name.startswith("__Host-") and not (secure and path == "/" and not subdomains):
        return None, 'Cookies with the __Host- prefix must use Secure, have the / path, and not be shared with subdomains.'
    if name.startswith("__Secure-") and not secure:
        return None, 'Cookies with the __Secure- prefix must use Secure.'
    cookie = norm_cookie({"name": name, "value": value, "domain": ("." + host) if subdomains else host, "path": path, "expires": expires,
                          "secure": bool(secure), "httpOnly": bool(http_only), "sameSite": same_site})
    return (cookie, "") if cookie else (None, 'Invalid cookie.')


class CookieEditor(ThemedDialog):


    def __init__(self, parent, app, cookie=None, host=""):
        super().__init__(parent, app, 'Edit cookie' if cookie else 'Add cookie')
        c = cookie or {"name": "", "value": "", "domain": host, "path": "/", "expires": 0.0, "secure": True, "httpOnly": False, "sameSite": ""}
        d = self.FromDIP
        self.cookie = None
        self.domain = FieldBox(self, c["domain"].lstrip("."), "example.com", enter=True)
        self.name = FieldBox(self, c["name"], enter=True)
        self.value = FieldBox(self, c["value"], multiline=True, rows=3)
        self.path = FieldBox(self, c["path"], enter=True)
        self.expires = FieldBox(self, "" if c["expires"] <= 0 else fmt_expiry(c), 'dd/mm/yyyy hh:mm (leave blank for a session cookie)', enter=True)
        same = c["sameSite"] if c["sameSite"] in SAME_SITES else ""
        self.same = Segmented(self, ['Default', "Lax", "Strict", "None"], SAME_SITES.index(same), back="bg")
        card = Card(self)
        self.subdomains = Switch(card, c["domain"].startswith("."))
        self.secure = Switch(card, c["secure"])
        self.http_only = Switch(card, c["httpOnly"])
        card.add(self.toggle_row(card, 'Include subdomains', 'Enabled: send to all subdomains (.example.com). Disabled: send only to this host.', self.subdomains), pad=12)
        card.add(self.toggle_row(card, "Secure", 'Send over HTTPS only.', self.secure), pad=12)
        card.add(self.toggle_row(card, "HttpOnly", 'This cookie cannot be read by page JavaScript.', self.http_only), pad=12)
        form = wx.FlexGridSizer(2, d(12), d(16))
        form.AddGrowableCol(1)
        for label, ctrl in (('Domain', self.domain), ('Name', self.name), ('Value', self.value), ('Path', self.path),
                            ('Expires', self.expires), ("SameSite", self.same)):
            multi = label == 'Value'
            form.Add(self.text(self, label, "muted"), 0, (wx.ALIGN_TOP | wx.TOP) if multi else wx.ALIGN_CENTER_VERTICAL, d(11) if multi else 0)
            form.Add(ctrl, 1, wx.EXPAND if label != "SameSite" else 0)
        self.err = self.text(self, "", "bad", wrap=520)
        cancel, save = Btn(self, 'Cancel', back="bg"), Btn(self, 'Save', "primary", back="bg")
        cancel.Bind(wx.EVT_BUTTON, lambda e: self.EndModal(wx.ID_CANCEL))
        save.Bind(wx.EVT_BUTTON, lambda e: self.on_ok())
        buttons = wx.BoxSizer(wx.HORIZONTAL)
        buttons.Add(self.err, 1, wx.ALIGN_CENTER_VERTICAL | wx.RIGHT, d(12))
        buttons.Add(cancel, 0, wx.RIGHT, d(8))
        buttons.Add(save, 0)
        top = wx.BoxSizer(wx.VERTICAL)
        top.Add(self.text(self, 'Edit cookie' if cookie else 'Add cookie', "fg", True, 3), 0, wx.LEFT | wx.RIGHT | wx.TOP, d(24))
        top.Add(form, 0, wx.EXPAND | wx.LEFT | wx.RIGHT | wx.TOP, d(24))
        top.Add(card, 0, wx.EXPAND | wx.LEFT | wx.RIGHT | wx.TOP, d(20))
        top.Add(buttons, 0, wx.EXPAND | wx.ALL, d(24))
        self.SetSizerAndFit(top)
        self.SetMinSize(wx.Size(d(580), -1))
        self.SetSize(wx.Size(max(d(580), self.GetSize().width), self.GetSize().height))
        self.CentreOnParent()
        self.Bind(wx.EVT_CHAR_HOOK, self.on_key)
        for box in (self.domain, self.name, self.path, self.expires):
            box.edit.Bind(wx.EVT_TEXT_ENTER, lambda e: self.on_ok())
        (self.name if cookie else self.domain if not c["domain"] else self.name).SetFocus()

    def on_key(self, e):
        if e.GetKeyCode() == wx.WXK_ESCAPE:
            self.EndModal(wx.ID_CANCEL)
        else:
            e.Skip()

    def build(self):

        return build_cookie(self.domain.GetValue(), self.name.GetValue(), self.value.GetValue(), self.path.GetValue(), self.expires.GetValue(),
                            self.secure.GetValue(), self.http_only.GetValue(), SAME_SITES[max(0, self.same.GetSelection())], self.subdomains.GetValue())

    def on_ok(self):
        cookie, err = self.build()
        if err:
            self.err.SetLabel(err)
            self.err.Wrap(self.FromDIP(330))
            self.Layout()
            return
        self.cookie = cookie
        self.EndModal(wx.ID_OK)


class ClearDialog(ThemedDialog):


    def __init__(self, parent, app, keep_count):
        super().__init__(parent, app, 'Clear browsing data')
        d = self.FromDIP
        self.boxes = {}
        card = Card(self)
        for key, text, _types in DATA_KINDS:
            box = Switch(card, True)
            self.boxes[key] = box
            card.add(self.toggle_row(card, text, "", box), pad=12)
        self.history = Switch(card, False)
        card.add(self.toggle_row(card, 'Browsing history', "", self.history), pad=12)
        self.keep = Switch(card, keep_count > 0)
        self.keep.Enable(keep_count > 0)
        card.add(self.toggle_row(card, 'Keep data for starred sites ★ (%d sites; HTTP cache is excluded)' % keep_count, "", self.keep), pad=12)
        cancel, ok = Btn(self, 'Cancel', back="bg"), Btn(self, 'Delete', "alert", back="bg")
        cancel.Bind(wx.EVT_BUTTON, lambda e: self.EndModal(wx.ID_CANCEL))
        ok.Bind(wx.EVT_BUTTON, lambda e: self.EndModal(wx.ID_OK))
        buttons = wx.BoxSizer(wx.HORIZONTAL)
        buttons.AddStretchSpacer()
        buttons.Add(cancel, 0, wx.RIGHT, d(8))
        buttons.Add(ok, 0)
        top = wx.BoxSizer(wx.VERTICAL)
        top.Add(self.text(self, 'Clear browsing data', "fg", True, 3), 0, wx.LEFT | wx.RIGHT | wx.TOP, d(24))
        top.Add(self.text(self, 'Choose which data to clear (applies to all sites). Clearing cookies will sign you out of most websites.', "muted", wrap=520),
                0, wx.LEFT | wx.RIGHT | wx.TOP, d(24) - d(18))
        top.Add(card, 0, wx.EXPAND | wx.LEFT | wx.RIGHT | wx.TOP, d(18))
        if keep_count:
            top.Add(self.text(self, 'Note: HTTP cache cannot be filtered by site. Selecting HTTP cache clears the entire profile cache, including data for starred sites (★).', "muted", wrap=520), 0, wx.LEFT | wx.RIGHT | wx.TOP, d(24))
        top.Add(buttons, 0, wx.EXPAND | wx.ALL, d(24))
        self.SetSizerAndFit(top)
        self.SetMinSize(wx.Size(d(600), -1))
        self.SetSize(wx.Size(max(d(600), self.GetSize().width), self.GetSize().height))
        self.CentreOnParent()
        self.Bind(wx.EVT_CHAR_HOOK, lambda e: self.EndModal(wx.ID_CANCEL) if e.GetKeyCode() == wx.WXK_ESCAPE else e.Skip())

    def kinds(self):
        return {k for k, box in self.boxes.items() if box.GetValue()}


class WebDataDialog(ThemedDialog):


    COOKIE_SORT = (lambda c: (cookie_host(c), c["name"]), lambda c: c["name"].lower(), lambda c: c["value"],
                   lambda c: (c["expires"] <= 0, c["expires"]), cookie_flags)

    def __init__(self, parent, app, page=0, wipe=False):
        super().__init__(parent, app, 'Cookies and site data', wx.DEFAULT_DIALOG_STYLE | wx.RESIZE_BORDER)
        self.busy, self.pending, self.pending_kind = False, "", "good"
        self.cookies, self.view, self.sort, self.cookies_ready = [], [], (0, False), False
        self.sites, self.sites_ready = [], False
        self.page_data, self.page_items, self.page_seq, self.page_got = None, [], 0, 0
        self.engine_btns, self.notices = [], []
        d, p = self.FromDIP, self.pal
        self.tabs = Segmented(self, ["Cookie", 'Per-site data', 'Current page'], page, back="bg")
        self.book = wx.Simplebook(self)
        self.book.SetBackgroundColour(p["bg"])
        pages = []
        for _ in range(3):
            panel = wx.Panel(self.book)
            panel.SetBackgroundColour(p["bg"])
            self.book.AddPage(panel, "")
            pages.append(panel)
        self.status = wx.StaticText(self, label="", style=wx.ST_ELLIPSIZE_END | wx.ST_NO_AUTORESIZE)
        self.status.SetForegroundColour(p["muted"])
        self.status.SetBackgroundColour(p["bg"])
        self.status.SetMinSize(wx.Size(d(240), d(24)))
        self.diag = Btn(self, 'Connection diagnostics', back="bg", small=True)
        close = Btn(self, 'Close', "primary", back="bg")
        self.build_cookies(pages[0])
        self.build_sites(pages[1])
        self.build_page(pages[2])
        foot = wx.BoxSizer(wx.HORIZONTAL)
        foot.Add(self.status, 1, wx.ALIGN_CENTER_VERTICAL | wx.RIGHT, d(12))
        foot.Add(self.diag, 0, wx.ALIGN_CENTER_VERTICAL | wx.RIGHT, d(8))
        foot.Add(close, 0, wx.ALIGN_CENTER_VERTICAL)
        top = wx.BoxSizer(wx.VERTICAL)
        top.Add(self.text(self, 'Cookies and site data', "fg", True, 4), 0, wx.LEFT | wx.RIGHT | wx.TOP, d(24))
        top.Add(self.text(self, 'View, edit, and delete cookies and stored data for all sites.', "muted"), 0, wx.LEFT | wx.RIGHT | wx.TOP, d(4))
        top.Add(self.tabs, 0, wx.LEFT | wx.TOP, d(24) - d(8) + d(8))
        top.Add(self.book, 1, wx.EXPAND | wx.LEFT | wx.RIGHT | wx.TOP, d(24))
        top.Add(foot, 0, wx.EXPAND | wx.ALL, d(20))
        self.SetSizer(top)
        self.SetSize(self.FromDIP(wx.Size(1060, 720)))
        self.SetMinSize(self.FromDIP(wx.Size(820, 560)))
        self.CentreOnParent()
        self.tabs.Bind(wx.EVT_CHOICE, self.on_tab)
        self.diag.Bind(wx.EVT_BUTTON, lambda e: self.run_diagnose())
        close.Bind(wx.EVT_BUTTON, lambda e: self.EndModal(wx.ID_CANCEL))
        self.Bind(wx.EVT_CHAR_HOOK, self.on_key)
        self.book.ChangeSelection(page)
        self.refresh_engine()
        if wipe:
            wx.CallAfter(self.wipe_all)
        else:
            self.enter(page)

    # --- khung chung ---
    def on_key(self, e):
        code = e.GetKeyCode()
        if code == wx.WXK_ESCAPE:
            self.EndModal(wx.ID_CANCEL)
        elif e.CmdDown() and code in (ord("F"), ord("f")) and self.tabs.GetSelection() == 0:
            self.find.SetFocus()
        else:
            e.Skip()

    def buttons(self, page, items, engine=True):

        row = wx.WrapSizer(wx.HORIZONTAL)
        for item in items:
            btn = Btn(page, item[0], item[2] if len(item) > 2 else "normal", back="bg", small=True)
            btn.Bind(wx.EVT_BUTTON, lambda e, f=item[1]: f())
            row.Add(btn, 0, wx.RIGHT | wx.BOTTOM, self.FromDIP(8))
            if engine:
                self.engine_btns.append(btn)
        return row

    def engine_notice(self, page):

        win = sys.platform == "win32"
        card = Card(page)
        card.add(self.text(card, 'Full management is required' if win else 'This feature is available only on Windows', "fg", True, 0, "card"), pad=12)
        body = self.text(card, 'To read, edit, and delete cookies for all sites, Lite must connect to WebView2 through a local debugging port (127.0.0.1). This mode is disabled for security reasons. Restart Lite after enabling it. The “Current page” tab remains available.' if win else
                         'Managing cookies for all sites requires Edge WebView2 and is available only on Windows. The “Current page” tab remains available.', "muted", False, 0, "card", 720)
        card.add(body, pad=12)
        card.body = body
        if win:
            button = Btn(card, 'Enable full management…', "primary")
            button.Bind(wx.EVT_BUTTON, lambda e: self.enable_engine(card, button))
            row = wx.BoxSizer(wx.HORIZONTAL)
            row.Add(button, 0)
            card.add(row, pad=12)
        self.notices.append(card)
        return card

    def enable_engine(self, card, button):

        if self.app.enable_webdata(self):
            button.Show(False)
            card.body.SetLabel('Enabled. Close and reopen Lite for this setting to take effect.')
            card.body.SetForegroundColour(self.pal["good"])
            self.say('Full management enabled. Restart Lite.', "good")
            self.Layout()

    def refresh_engine(self):

        off = self.engine(quiet=True) is None
        for card in self.notices:
            card.Show(off)
        for btn in self.engine_btns:
            btn.Enable(not off)
        self.diag.Show(not off)
        for i in range(self.book.GetPageCount()):
            self.book.GetPage(i).Layout()
        self.Layout()

    def alive(self):
        try:
            return bool(self)
        except RuntimeError:
            return False

    def engine(self, quiet=False):

        wd = self.app.webdata
        if wd is None and not quiet:
            self.alert(NEED_ENGINE if sys.platform == "win32" else NO_ENGINE, "info")
        return wd

    def go(self, job, done, note):

        if self.busy:
            self.say('Another operation is in progress. Wait for it to finish.', "bad")
            return False
        self.busy = True
        self.say(note)

        def run():
            try:
                box = (job(), None)
            except Exception as err:
                box = (None, err)
            wx.CallAfter(self.finish, done, *box)
        threading.Thread(target=run, daemon=True).start()
        return True

    def finish(self, done, result, err):
        if not self.alive():
            return
        self.busy = False
        self.say("")
        if err is not None:
            self.say('Operation failed: %s' % short(str(err), 120), "bad")
            hint = '\n\nClick “Connection diagnostics” to find which step failed.' if isinstance(err, CdpError) else ""
            self.alert('Operation failed:\n%s%s' % (err, hint))
            return
        done(result)

    def say(self, text, kind=""):

        self.status.SetForegroundColour(self.pal[kind if kind in ("good", "bad") else "muted"])
        self.status.SetLabel(text)
        self.status.Refresh()

    def ask(self, text, yes='OK', danger=False):
        return ask_yes(self, self.app, text, yes=yes, danger=danger)

    def alert(self, text, kind="warn"):
        tell(self, self.app, text, "Lite", kind)

    def ask_text(self, message, caption, value="", multi=False):
        return prompt(self, self.app, message, caption, value, multi)

    def on_tab(self, e):
        i = self.tabs.GetSelection()
        self.book.ChangeSelection(i)
        self.enter(i)

    def enter(self, i):

        if i == 0 and not self.cookies_ready:
            if self.engine(quiet=True) is None:
                self.count.SetLabel("")
                self.grid.set_empty('No data available. Enable full management first.')
            else:
                self.load_cookies()
        elif i == 1 and not self.sites_ready:
            if self.engine(quiet=True) is None:
                self.site_note.SetLabel("")
                self.site_grid.set_empty('No data available. Enable full management first.')
            else:
                self.load_sites()
        elif i == 2:
            self.page_reload()

    def run_diagnose(self):
        wd = self.engine()
        if wd:
            self.go(wd.diagnose, lambda lines: self.alert("\n".join(lines), "info"), 'Checking the connection to WebView2…')

    # --- tab Cookie ---
    def build_cookies(self, page):
        d = self.FromDIP
        self.find = FieldBox(page, hint='Search by domain, cookie name, or value')
        self.count = self.text(page, "", "muted")
        head = wx.BoxSizer(wx.HORIZONTAL)
        head.Add(self.find, 1, wx.ALIGN_CENTER_VERTICAL | wx.RIGHT, d(14))
        head.Add(self.count, 0, wx.ALIGN_CENTER_VERTICAL)
        self.grid = DataGrid(page, (('Domain', 190), ('Name', 150), ('Value', 250), ('Expires', 130, True), ('Flags', 190, True)), 'No cookies.')
        self.detail = FieldBox(page, multiline=True, rows=4, readonly=True)
        col = wx.BoxSizer(wx.VERTICAL)
        col.Add(self.engine_notice(page), 0, wx.EXPAND | wx.BOTTOM, d(12))
        col.Add(head, 0, wx.EXPAND | wx.BOTTOM, d(12))
        col.Add(self.grid, 1, wx.EXPAND | wx.BOTTOM, d(12))
        col.Add(self.detail, 0, wx.EXPAND | wx.BOTTOM, d(12))
        col.Add(self.buttons(page, (
            ('Refresh', self.load_cookies), ('Add…', self.add_cookie, "primary"), ('Edit…', self.edit_cookie),
            ('Delete selected items', self.delete_picked, "danger"), ('Delete current page cookies', self.delete_current_site, "danger"),
            ('Delete all visible items', self.delete_shown, "danger"), ('Clean tracking cookies', self.delete_trackers),
            ('Export…', self.export_cookies), ('Import…', self.import_cookies))), 0, wx.EXPAND)
        page.SetSizer(col)
        self.find.edit.Bind(wx.EVT_TEXT, lambda e: self.refilter())
        self.grid.on_change = self.show_detail
        self.grid.on_open = self.edit_cookie
        self.grid.on_sort = self.on_column
        self.grid.on_delete = self.delete_picked

    def load_cookies(self):
        wd = self.engine()
        if wd:
            self.go(wd.cookies, self.cookies_loaded, 'Reading cookies…')

    def cookies_loaded(self, cookies):
        self.cookies, self.cookies_ready = cookies, True
        self.refilter()
        if self.pending:
            self.say(self.pending, self.pending_kind)
            self.pending, self.pending_kind = "", "good"

    def on_column(self, col):
        self.sort = (col, not self.sort[1] if col == self.sort[0] else False)
        self.refilter()

    def refilter(self):
        col, rev = self.sort
        text = self.find.GetValue()
        self.view = sorted((c for c in self.cookies if cookie_match(c, text)), key=self.COOKIE_SORT[col], reverse=rev)
        self.grid.set_sort(col, rev)
        self.grid.set_empty('No cookies match the search.' if self.cookies else 'No cookies found.')
        self.grid.show([cookie_row(c) for c in self.view])
        self.count.SetLabel("%d / %d cookie" % (len(self.view), len(self.cookies)))
        self.show_detail()

    def picked(self):
        return [self.view[i] for i in self.grid.chosen() if i < len(self.view)]

    def show_detail(self):
        sel = self.picked()
        self.detail.SetValue(cookie_detail(sel[0]) if len(sel) == 1 else 'Selected %d cookies.' % len(sel) if sel else "")

    def remove_cookies(self, victims):
        wd = self.engine()
        if wd and victims:
            def done(n):
                left = len(victims) - n
                self.pending = 'Deleted %d cookies.' % n if not left else 'Deleted %d cookies; %d could not be deleted.' % (n, left)
                self.pending_kind = "good" if not left else "bad"
                self.load_cookies()
            self.go(lambda: wd.delete_cookies(victims), done, 'Deleting cookies…')

    def delete_picked(self):
        victims = self.picked()
        if not victims:
            self.say('No cookies selected.')
        elif len(victims) == 1 or self.ask('Delete %d selected cookies?' % len(victims), 'Delete', True):
            self.remove_cookies(victims)

    def delete_current_site(self):

        host = self.app.page_host()
        if not host:
            self.say('The current tab is not a website.')
            return
        victims = [c for c in self.cookies if cookie_applies_to_host(c, host)]
        if not victims:
            self.say('No cookies apply to %s.' % host)
            return
        if self.ask('Delete %d cookies for %s?\nThese cookies may contain login information.' % (len(victims), host), 'Delete', True):
            self.remove_cookies(victims)

    def delete_shown(self):
        if not self.view:
            self.say('No visible cookies.')
        elif self.ask('Delete the %d visible cookies (based on the search filter)?' % len(self.view), 'Delete', True):
            self.remove_cookies(list(self.view))

    def delete_trackers(self):
        victims = [c for c in self.cookies if blocked(cookie_host(c))]
        if not victims:
            self.say('No ad or tracking cookies found.')
        elif self.ask('Delete %d cookies from advertising and tracking domains?' % len(victims), 'Delete', True):
            self.remove_cookies(victims)

    def add_cookie(self):
        self.edit_dialog(None)

    def edit_cookie(self):
        sel = self.picked()
        if len(sel) != 1:
            self.say('Select exactly one cookie to edit.')
        else:
            self.edit_dialog(sel[0])

    def edit_dialog(self, old):
        wd = self.engine()
        if not wd:
            return
        dlg = CookieEditor(self, self.app, old, self.app.page_host())
        if dlg.ShowModal() == wx.ID_OK and dlg.cookie:
            cookie = dlg.cookie

            def done(_):
                self.pending = 'Cookie saved.'
                self.load_cookies()
            self.go(lambda: wd.set_cookie(cookie, old), done, 'Saving cookie…')
        dlg.Destroy()

    def export_cookies(self):
        rows = list(self.view)
        if not rows:
            self.say('No visible cookies to export.')
            return
        if not self.ask('The export file contains login cookies. Anyone with this file may be able to access your accounts. Store it securely and delete it when no longer needed.\n\nExport %d visible cookies?' % len(rows), 'Export'):
            return
        dlg = wx.FileDialog(self, 'Export cookies', defaultFile="cookies.json", style=wx.FD_SAVE | wx.FD_OVERWRITE_PROMPT,
                            wildcard="JSON (*.json)|*.json|Netscape cookies.txt (*.txt)|*.txt")
        if dlg.ShowModal() == wx.ID_OK:
            path = Path(dlg.GetPath())
            netscape = path.suffix.lower() == ".txt" or (path.suffix.lower() != ".json" and dlg.GetFilterIndex() == 1)
            try:
                path.write_text(cookies_to_netscape(rows) if netscape else cookies_to_json(rows), encoding="utf-8")
                self.say('Exported %d cookies to %s' % (len(rows), path.name), "good")
            except OSError as err:
                self.alert('Could not write file:\n%s' % err)
        dlg.Destroy()

    def import_cookies(self):
        wd = self.engine()
        if not wd:
            return
        dlg = wx.FileDialog(self, 'Import cookies', style=wx.FD_OPEN | wx.FD_FILE_MUST_EXIST,
                            wildcard='Cookie files (*.json;*.txt)|*.json;*.txt|All files|*.*')
        path = Path(dlg.GetPath()) if dlg.ShowModal() == wx.ID_OK else None
        dlg.Destroy()
        if path is None:
            return
        try:
            if path.stat().st_size > MAX_IMPORT:
                raise ValueError('File is too large (maximum %d MB).' % (MAX_IMPORT // 1_000_000))
            cookies, bad = parse_cookies(path.read_text(encoding="utf-8-sig", errors="replace"))
        except (OSError, ValueError) as err:
            self.alert('Could not read cookies from file:\n%s' % err)
            return
        if not self.ask('Import %d cookies into Lite%s?\nExisting cookies with the same domain, path, and name will be overwritten.' % (
                len(cookies), ' (%d invalid items skipped)' % bad if bad else ""), 'Import'):
            return

        def done(fails):
            self.pending = 'Imported %d cookies%s.' % (len(cookies) - fails, ', %d cookies rejected' % fails if fails else "")
            self.pending_kind = "bad" if fails else "good"
            self.load_cookies()
        self.go(lambda: wd.set_cookies(cookies), done, 'Importing cookies…')


    def build_sites(self, page):
        d = self.FromDIP
        self.site_note = self.text(page, "", "muted")
        self.site_grid = DataGrid(page, (("Trang", 230), ("Cookie", 80, True), ('Data', 100, True), ('Details', 420, True), ('Keep', 70)),
                                  'No data yet.')
        tip = self.text(page, 'Measured usage for IndexedDB, Cache Storage, and Service Workers (plus localStorage on recent WebView2 versions). ★ = retained when Lite clears data on exit or when browsing data is cleared.', "muted", wrap=740)
        col = wx.BoxSizer(wx.VERTICAL)
        col.Add(self.engine_notice(page), 0, wx.EXPAND | wx.BOTTOM, d(12))
        col.Add(tip, 0, wx.EXPAND | wx.BOTTOM, d(8))
        col.Add(self.site_note, 0, wx.EXPAND | wx.BOTTOM, d(10))
        col.Add(self.site_grid, 1, wx.EXPAND | wx.BOTTOM, d(12))
        col.Add(self.buttons(page, (
            ('Rescan', self.load_sites), ('Clear data for selected sites…', self.delete_sites, "danger"),
            ('Keep / stop keeping selected sites', self.toggle_keep), ('Add site to keep…', self.add_keep),
            ('Clear browsing data…', self.wipe_all, "danger"))), 0, wx.EXPAND)
        page.SetSizer(col)
        self.site_grid.on_open = self.toggle_keep

    def load_sites(self):
        wd = self.engine()
        if not wd:
            return
        extra, profile = self.app.known_origins(), profile_dir()

        def job():
            cookies = wd.cookies()
            origins = gather_origins(cookies, extra, profile)
            usage = wd.usage(origins)
            for o, n in (local_storage_sizes(profile) if profile else {}).items():
                total, parts = usage.get(o, (0, {}))
                usage[o] = (total + n, dict(parts, local_storage=n))
                origins.add(o)
            return cookies, origins, usage
        self.go(job, self.sites_loaded, 'Scanning site data…')

    def sites_loaded(self, result):
        cookies, origins, usage = result
        sites = {}

        def entry(site):
            return sites.setdefault(site, {"site": site, "cookies": 0, "usage": 0, "parts": {}, "origins": set()})
        for c in cookies:
            entry(site_of(cookie_host(c)))["cookies"] += 1
        for o in origins:
            e = entry(site_of(urlsplit(o).hostname or ""))
            e["origins"].add(o)
            total, parts = usage.get(o, (0, {}))
            e["usage"] += total
            for k, v in parts.items():
                e["parts"][k] = e["parts"].get(k, 0) + v
        self.sites = sorted((e for e in sites.values() if e["site"] and (e["cookies"] or e["usage"])),
                            key=lambda e: (-e["usage"], -e["cookies"], e["site"]))
        self.sites_ready = True
        self.site_note.SetLabel('%d sites contain cookies or stored data.' % len(self.sites))
        self.site_grid.set_empty('No sites with cookies or stored data were found.')
        self.render_sites()
        if self.pending:
            self.say(self.pending, self.pending_kind)
            self.pending, self.pending_kind = "", "good"

    def render_sites(self, keep_selection=False):
        keep = set(self.app.cfg["keep_sites"])
        rows = []
        for e in self.sites:
            detail = ", ".join("%s %s" % (USAGE_NAMES.get(k, k), fmt_size(v))
                               for k, v in sorted(e["parts"].items(), key=lambda kv: -kv[1]))
            rows.append((e["site"], str(e["cookies"]), fmt_size(e["usage"]) if e["usage"] else "—", detail,
                         "★" if e["site"] in keep else ""))
        self.site_grid.show(rows, keep_selection)

    def picked_sites(self):
        return [self.sites[i] for i in self.site_grid.chosen() if i < len(self.sites)]

    def delete_sites(self):
        chosen = self.picked_sites()
        wd = self.engine()
        if not chosen:
            self.say('No sites selected.')
            return
        if not wd or not self.ask('Delete cookies and all data for the %d selected sites?\nOpen tabs on these sites will be reloaded.' % len(chosen), 'Delete', True):
            return
        names = {e["site"] for e in chosen}
        origins = set().union(*(e["origins"] for e in chosen))

        def job():
            victims = [c for c in wd.cookies() if site_of(cookie_host(c)) in names]
            n = wd.delete_cookies(victims)
            wd.clear_origins(origins, site_types(SITE_KINDS))
            return n

        def done(n):
            self.app.after_clear(names)
            self.pending = 'Deleted %d cookies and data for %d sites.' % (n, len(names))
            self.load_sites()
        self.go(job, done, 'Clearing data…')

    def save_keep(self, keep):
        cfg = self.app.cfg
        shared = sorted(k for k in keep if is_public_suffix(k))
        if shared:
            self.alert('%s is a public suffix. Each subdomain (such as alice.github.io and bob.github.io) is a separate site, so the entire group cannot be kept with one entry.\n\nAdd the specific site you want to keep, for example alice.%s.'
                       % (", ".join(shared), shared[0]), "info")
            keep = set(keep) - set(shared)
        if sys.platform == "win32" and set(keep) - set(cfg["keep_sites"]):
            level, _why = exit_clear_status(cfg["clear_exit"], len(keep), bool(cfg["webdata"] and cfg["webdata_ack"]))
            if level == "block":
                self.alert('This site cannot be added to the keep list: “Clear data when Lite closes” is enabled, but full management is disabled. With a site on the keep list, Lite would not be able to clear any data on exit.\n\nEnable “Allow full management” in Settings > Privacy and restart Lite, or turn off “Clear data when Lite closes” first.')
                return
        cfg["keep_sites"] = sorted(keep)
        self.app.quiet(cfg.save)
        self.render_sites(True)

    def toggle_keep(self):
        names = {e["site"] for e in self.picked_sites()}
        if not names:
            self.say('No sites selected.')
            return
        keep = set(self.app.cfg["keep_sites"])
        self.save_keep(keep - names if names <= keep else keep | names)

    def add_keep(self):
        text = self.ask_text('Enter the domain to keep (for example, google.com):', 'Keep site')
        if text is None:
            return
        site = norm_site(text)
        if not site:
            self.alert('Invalid domain.')
            return
        self.save_keep(set(self.app.cfg["keep_sites"]) | {site})

    def wipe_all(self):

        dlg = ClearDialog(self, self.app, len(self.app.cfg["keep_sites"]))
        if dlg.ShowModal() != wx.ID_OK:
            dlg.Destroy()
            return
        kinds, history = dlg.kinds(), dlg.history.GetValue()
        keep = set(self.app.cfg["keep_sites"]) if dlg.keep.GetValue() else set()
        dlg.Destroy()
        if not kinds and not history:
            self.say('Nothing selected to clear.')
            return
        wd = self.engine() if kinds else None
        if kinds and wd is None:
            return
        extra, profile = self.app.known_origins(), profile_dir()

        def job():
            return wd.clear_all(kinds, keep, extra, profile) if kinds else {"cookies": 0}

        def done(res):
            history_kept = bool(history) and not self.app.write_history(self.app.hist.clear)
            self.app.after_clear(None, session="local" in kinds, skip=keep)
            problem = clear_problem(res)
            if history_kept:
                self.app.hist_told = True
                problem = "; ".join(p for p in (problem, 'could not remove history from disk (%s)' % self.app.hist_err) if p)
            if problem:
                self.pending, self.pending_kind = 'Some data could not be cleared: %s.' % problem, "bad"
                self.alert('Lite could not clear all browsing data:\n\n%s\n\nThe remaining data is still on this device. You can try clearing it again.' % problem)
            else:
                self.pending = 'Clearing completed%s.' % (" (%d cookie)" % res["cookies"] if "cookies" in kinds else "")
            self.cookies_ready = self.sites_ready = False
            self.enter(self.tabs.GetSelection())
        self.go(job, done, 'Clearing browsing data…')


    def build_page(self, page):
        d = self.FromDIP
        self.page_head = self.text(page, "", "fg", True)
        self.area = Segmented(page, [text for _key, text in PAGE_AREAS], 0, back="bg")
        self.page_grid = DataGrid(page, (('Key / name', 300), ('Value / details', 600, True)), 'No data yet.')
        self.page_note = self.text(page, "", "muted")
        head = wx.BoxSizer(wx.VERTICAL)
        head.Add(self.area, 0, wx.BOTTOM, d(10))
        head.Add(self.page_head, 0, wx.EXPAND)
        col = wx.BoxSizer(wx.VERTICAL)
        col.Add(head, 0, wx.EXPAND | wx.BOTTOM, d(10))
        col.Add(self.page_grid, 1, wx.EXPAND | wx.BOTTOM, d(10))
        col.Add(self.page_note, 0, wx.EXPAND | wx.BOTTOM, d(10))
        col.Add(self.buttons(page, (
            ('Reload', self.page_reload), ('Add key…', self.page_add, "primary"), ('Edit value…', self.page_edit),
            ('Delete selected items', self.page_delete, "danger"), ('Clear this entire category', self.page_clear_area, "danger"),
            ('Clear all data for this site…', self.page_clear_all, "danger")), engine=False), 0, wx.EXPAND)
        page.SetSizer(col)
        self.area.Bind(wx.EVT_CHOICE, lambda e: self.render_page())
        self.page_grid.on_open = self.page_edit
        self.page_grid.on_delete = self.page_delete

    def area_key(self):
        return PAGE_AREAS[max(0, self.area.GetSelection())][0]

    def page_reload(self):
        self.page_ask({"op": "list"})

    def page_ask(self, req):
        if self.page_data and "expect" not in req:
            req = dict(req, expect=self.page_data.get("origin"))
        if not self.app.page_store(req, self.on_page):
            self.page_data, self.page_items = None, []
            self.page_head.SetLabel('The current tab is not an HTTP or HTTPS page, so there is no data to display.')
            self.page_note.SetLabel("")
            self.page_grid.set_empty('No data to display.')
            self.page_grid.show([])
            return
        self.page_seq += 1
        self.page_note.SetLabel('Querying page…')
        wx.CallLater(5000, self.page_late, self.page_seq)

    def page_late(self, seq):
        if self.alive() and self.page_got < seq:
            self.page_note.SetLabel('The page did not respond (it may still be loading). Click Reload.')

    def on_page(self, d):
        if self.alive():
            self.page_got, self.page_data = self.page_seq, d
            self.render_page()

    def render_page(self):
        d = self.page_data
        if not isinstance(d, dict):
            return
        area = self.area_key()
        items = page_items(d, area)
        self.page_items = items or []
        origin = d.get("origin") if isinstance(d.get("origin"), str) else ""
        self.page_head.SetLabel("Trang: %s" % short(origin, 90))
        notes = [x for x in (d.get("error"), d.get("note")) if isinstance(x, str) and x]
        if items is None:
            notes.append('This site does not allow this data type to be read (unsupported or blocked).')
        elif not items:
            notes.append('Empty.')
        self.page_note.SetLabel(" ".join(short(x, 200) for x in notes))
        self.page_grid.set_empty('Empty.')
        self.page_grid.show([it["cols"] for it in self.page_items])

    def page_picked(self):
        return [self.page_items[i] for i in self.page_grid.chosen() if i < len(self.page_items)]

    def page_writable(self):
        if self.area_key() not in ("local", "session"):
            self.page_note.SetLabel('This data type can only be viewed and deleted; it cannot be added or edited.')
            return False
        return True

    def page_add(self):
        if not self.page_writable() or self.page_data is None:
            return
        key = self.ask_text('Key name:', 'Add key')
        if not key:
            return
        value = self.ask_text('Value for key "%s":' % short(key, 40), 'Add key', multi=True)
        if value is not None:
            self.page_ask({"op": "set", "area": self.area_key(), "key": key, "value": value})

    def page_edit(self):
        sel = self.page_picked()
        if not self.page_writable():
            return
        if len(sel) != 1:
            self.page_note.SetLabel('Select exactly one key to edit.')
        elif sel[0]["cut"]:
            self.page_note.SetLabel('This value is too long to display in full and cannot be edited here.')
        else:
            value = self.ask_text('New value for key "%s":' % short(sel[0]["key"], 40), 'Edit value', sel[0]["value"], True)
            if value is not None:
                self.page_ask({"op": "set", "area": self.area_key(), "key": sel[0]["key"], "value": value})

    def page_delete(self):
        sel = self.page_picked()
        if not sel:
            self.page_note.SetLabel('No item selected.')
        elif self.area_key() in ("local", "session"):
            self.page_ask({"op": "del", "area": self.area_key(), "keys": [it["key"] for it in sel]})
        else:
            self.page_note.SetLabel('For this data type, use “Clear this entire category”.')

    def page_clear_area(self):
        if self.page_data is not None and self.ask('Clear all %s for this site?' % PAGE_AREAS[self.area.GetSelection()][1], 'Delete', True):
            self.page_ask({"op": "clear", "what": self.area_key()})

    def page_clear_all(self):
        if self.page_data is not None and self.ask('Clear all stored data (localStorage, sessionStorage, IndexedDB, Cache, Service Worker) for this site?\nCookies are not affected.', 'Delete', True):
            self.page_ask({"op": "clear", "what": "all"})


class ExitClearDialog(ThemedDialog):


    def __init__(self, parent, app, job):

        super().__init__(parent, app, 'Lite — Clearing website data', wx.CAPTION)
        self.job, self.cancel = job, threading.Event()
        self.report, self.skipped, self.done, self.total = None, False, 0, 0
        d = self.FromDIP
        self.note = self.text(self, 'Clearing cookies and website data…\nLite will close automatically when the operation is complete.', "fg", False, 0, "bg", 400)
        self.bar = Meter(self)
        self.skip = Btn(self, 'Exit now (cancel clearing)', back="bg")
        col = wx.BoxSizer(wx.VERTICAL)
        col.Add(self.note, 0, wx.LEFT | wx.RIGHT | wx.TOP, d(24))
        col.Add(self.bar, 0, wx.EXPAND | wx.LEFT | wx.RIGHT | wx.TOP, d(24))
        col.Add(self.skip, 0, wx.ALL | wx.ALIGN_RIGHT, d(24))
        self.SetSizerAndFit(col)
        self.CentreOnParent()
        self.SetEscapeId(wx.ID_NONE)
        self.skip.Bind(wx.EVT_BUTTON, lambda e: self.give_up())
        self.Bind(wx.EVT_CLOSE, lambda e: e.Veto() if e.CanVeto() else self.give_up())
        self.bar.pulse()

    def work(self):
        try:
            report = self.job(lambda done, total: wx.CallAfter(self.step, done, total), self.cancel)
        except Exception as err:
            report = {"error": str(err) or type(err).__name__}
        wx.CallAfter(self.finish, report)

    def step(self, done, total):
        if self.skipped or self.report is not None:
            return
        self.done, self.total = done, total
        self.bar.set_percent(min(100, 100 * done // total) if total else 0)
        self.note.SetLabel('Clearing site data: %d / %d…\nLite will close automatically when complete.' % (done, total))
        self.Layout()

    def finish(self, report):
        if self.skipped or self.report is not None:
            return
        self.report = report
        self.EndModal(wx.ID_OK)

    def give_up(self):
        if self.report is None and not self.skipped:
            self.skipped = True
            self.cancel.set()
            self.EndModal(wx.ID_CANCEL)

    def run(self):

        threading.Thread(target=self.work, name="Lite-exit-clear", daemon=True).start()
        self.ShowModal()
        if self.skipped:
            return {"cancelled": True, "origins": self.total, "origins_failed": max(0, self.total - self.done)}, True
        return self.report, False


# ======================================================================================================================
# 15. MAIN WINDOW

# ======================================================================================================================

class Lite(wx.Frame):
    def __init__(self, start, cfg, proxy, debug=False):
        super().__init__(None, title="Lite", size=(1100, 760))
        self.cfg, self.proxy = cfg, proxy
        self.webdata = WebData() if debug else None
        self.seen = set()
        self.store_wait = None
        self.favicons, self.favicon_bad = {}, {}
        self.site_icons, self.site_icon_bad, self.site_icon_busy = {}, {}, set()
        self.handlers = {
            "address": self.focus_address, "new_tab": self.new_tab, "close_tab": lambda: self.close_tab(self.cur),
            "next_tab": lambda: self.cycle(1), "prev_tab": lambda: self.cycle(-1), "split": self.toggle_split,
            "pane": self.switch_pane, "back": self.go_back, "forward": self.go_forward, "reload": self.reload,
            "bookmark": self.bookmark_page, "bookmarks": self.toggle_markbar, "history": self.show_history,
            "settings": self.open_settings, "vol_up": lambda: self.change_volume(10),
            "vol_down": lambda: self.change_volume(-10), "mute": self.toggle_mute, "monitor": self.toggle_monitor,
            "webdata": self.open_webdata, "restart_tab": self.restart_tab,
        }
        self.rebuild_keys()
        self.marks = Bookmarks(APP / "bookmarks.json")

        self.mark_icons, self.mark_icon_bad, self.mark_busy = {}, {}, False
        self.hist = History(APP / "history.json")
        self.hist_job = None

        self.hist_fails, self.hist_told, self.hist_err = 0, False, ""
        self.page_key_at = {}
        self.actions = {}
        self.wall_cache = (None, "")
        self.probing, self.probe_text = False, ""
        self.tabs, self.cur, self.by_id = [], 0, {}  # by_id: id WebView -> tab
        self.split, self.slots, self.active_slot = False, [], 0
        self.issues = deque(maxlen=50)
        self.mon_stop, self.speed_running = None, False
        self.saved_volume = 100


        self.governor = Governor() if sys.platform == "win32" else None
        self.level, self.governed = 0, False
        self.govern_busy, self.govern_next, self.govern_job = False, None, None
        self.media_tokens, self.media_votes = {"govern": 0, "trim": 0}, {}
        self.last_policy, self.min_since, self.own_done, self.trim_done = 0.0, None, False, False
        self.beat_ok = False
        self.mon_pause = False
        self.dark = self.is_dark()
        self.pal = palette(self.dark, self.cfg["colors"])
        base = wx.SystemSettings.GetFont(wx.SYS_DEFAULT_GUI_FONT)
        face = "Segoe UI Symbol" if sys.platform == "win32" else base.GetFaceName()
        self.icon_font = wx.Font(base.GetPointSize() + 4, wx.FONTFAMILY_DEFAULT, wx.FONTSTYLE_NORMAL,
                                 wx.FONTWEIGHT_NORMAL, False, face)
        icon = resource("ui/icons/Lite.ico")
        if icon.exists():
            self.SetIcons(wx.IconBundle(str(icon), wx.BITMAP_TYPE_ICO))

        self.panel = wx.Panel(self)
        self.tabbar = TabBar(self.panel)
        self.back = Tool(self.panel, "back", 'Back', self.go_back)
        self.fwd = Tool(self.panel, "forward", 'Forward', self.go_forward)
        self.field = Field(self.panel)
        self.url = self.field.edit
        self.star = Tool(self.panel, "star", 'Add / edit bookmark', self.bookmark_page, refuse=self.bookmark_page)
        self.split_btn = Tool(self.panel, "split", 'Split view', self.toggle_split)
        self.more = Tool(self.panel, "more", 'Tabs, bookmarks, history, and settings', self.show_more)
        self.url.SetHint('Enter a URL or search term')
        self.addr_list = AddressList(self, self.panel)
        self.refresh_tips()
        self.markbar = BookmarkBar(self.panel)
        self.bar = ProgressBar(self.panel)
        self.holder = wx.Panel(self.panel)
        self.holder.SetSizer(wx.BoxSizer(wx.HORIZONTAL))
        self.strip = StatusStrip(self.panel)
        self.backend = wx.html2.WebViewBackendEdge if sys.platform == "win32" else wx.html2.WebViewBackendDefault

        pad = self.FromDIP(4)
        bar = wx.BoxSizer(wx.HORIZONTAL)
        bar.Add(self.back, 0, wx.EXPAND | wx.ALL, pad)
        bar.Add(self.fwd, 0, wx.EXPAND | wx.TOP | wx.BOTTOM, pad)
        bar.Add(self.field, 1, wx.EXPAND | wx.ALL, pad)
        bar.Add(self.star, 0, wx.EXPAND | wx.TOP | wx.BOTTOM, pad)
        bar.Add(self.split_btn, 0, wx.EXPAND | wx.TOP | wx.BOTTOM, pad)
        bar.Add(self.more, 0, wx.EXPAND | wx.ALL, pad)
        col = wx.BoxSizer(wx.VERTICAL)
        col.Add(self.tabbar, 0, wx.EXPAND)
        col.Add(bar, 0, wx.EXPAND)
        col.Add(self.markbar, 0, wx.EXPAND)
        col.Add(self.bar, 0, wx.EXPAND)
        col.Add(self.holder, 1, wx.EXPAND)
        col.Add(self.strip, 0, wx.EXPAND)
        self.panel.SetSizer(col)

        self.url.Bind(wx.EVT_TEXT_ENTER, self.on_enter)
        self.url.Bind(wx.EVT_TEXT, self.on_typed)
        self.url.Bind(wx.EVT_KILL_FOCUS, self.on_url_blur)
        self.Bind(wx.EVT_MOVE, self.on_frame_moved)
        self.Bind(wx.EVT_SIZE, self.on_frame_moved)
        self.Bind(wx.EVT_MENU, self.on_menu)
        self.Bind(wx.EVT_CHAR_HOOK, self.on_key)
        self.Bind(wx.EVT_ICONIZE, self.on_iconize)
        self.Bind(wx.EVT_ACTIVATE, self.on_activate)
        self.exit_ok = False
        self.exit_busy = False
        self.Bind(wx.EVT_CLOSE, self.on_close)
        self.timer = wx.Timer(self)
        self.Bind(wx.EVT_TIMER, lambda e: self.resource_tick(), self.timer)
        self.timer.Start(RES_TICK_MS)
        self.prog_timer = wx.Timer(self)
        self.Bind(wx.EVT_TIMER, lambda e: self.progress_tick(), self.prog_timer)

        self.apply_theme()
        self.show_parts()
        self.new_tab(to_url(start))
        self.load_mark_icons()
        if self.cfg["monitor"]:
            self.start_monitor()

    @property
    def web(self):

        return self.tabs[self.cur].view


    def quiet(self, fn, *args):
        try:
            fn(*args)
        except OSError:
            pass

    def save_history_soon(self):

        if self.hist.dirty and (self.hist_job is None or not self.hist_job.IsRunning()):
            self.hist_job = wx.CallLater(HISTORY_SAVE_MS, self.history_timer)

    def history_timer(self):

        self.hist_job = None
        if self.flush_history() or self.hist_told or self.exit_busy:
            return
        self.hist_told = True
        wx.MessageBox('Lite could not save browsing history:\n%s\n\nThe new history entries remain in memory and Lite will retry automatically. Check that the disk has enough free space and that the data folder is writable:\n%s\n\nIf Lite closes before the data can be saved, the new history entries will be lost.' % (self.hist_err, self.hist.path.parent),
                      "Lite", wx.ICON_WARNING)

    def flush_history(self):

        return not self.hist.dirty or self.write_history(self.hist.save)

    def write_history(self, fn, *args):

        try:
            fn(*args)
        except (OSError, ValueError) as err:
            self.hist_fails += 1
            self.hist_err = getattr(err, "strerror", None) or str(err)
            if self.hist_fails == 1:
                log_error('Could not save history to %s: %s' % (self.hist.path, err))
            if self.hist_job is None or not self.hist_job.IsRunning():
                self.hist_job = wx.CallLater(HISTORY_RETRY_MS[min(self.hist_fails, len(HISTORY_RETRY_MS)) - 1], self.history_timer)
            return False
        if self.hist_fails:
            log_error('History was saved successfully after %d failed attempts.' % self.hist_fails)
        self.hist_fails, self.hist_told, self.hist_err = 0, False, ""
        if self.hist_job is not None:
            self.hist_job.Stop()
            self.hist_job = None
        return True

    def page_key_allowed(self, tab, name):

        if not name or tab is None or tab not in self.visible() or not self.IsEnabled() or not self.IsActive():
            return False
        now = time.monotonic()
        if now - self.page_key_at.get(name, 0.0) < (PAGE_KEY_GAP_FAST if name in REPEAT_ACTIONS else PAGE_KEY_GAP):
            return False
        self.page_key_at[name] = now
        return True


    def is_dark(self):
        theme = self.cfg["theme"]
        return theme == "dark" or (theme == "system" and system_dark())

    def apply_theme(self):
        p = self.pal
        self.SetBackgroundColour(p["bg"])
        self.panel.SetBackgroundColour(p["bg"])
        self.url.SetBackgroundColour(p["url_bg"])
        self.url.SetForegroundColour(p["url_fg"])
        self.holder.SetBackgroundColour(p["gap"])
        for w in (self.panel, self.holder, self.tabbar, self.field, self.url, self.back, self.fwd, self.star,
                  self.split_btn, self.more, self.bar, self.strip):
            w.Refresh()
        self.markbar.refresh_items()
        self.apply_titlebar()

    def apply_titlebar(self):

        paint_titlebar(self, hexstr(self.pal["title_bg"]), hexstr(self.pal["title_fg"]))

    def show_parts(self):

        self.tabbar.Show(bool(self.cfg["tabs"]))
        self.split_btn.Show(bool(self.cfg["tabs"]))
        self.markbar.Show(bool(self.cfg["bookmark_bar"]))
        self.strip.Show(bool(self.cfg["monitor"]))
        self.panel.Layout()

    def flash(self, text):

        self.SetTitle("Lite — " + text)
        wx.CallLater(1500, self.sync_ui)


    def script(self, tab=None, page_keys=False):
        tab = tab or self.tabs[self.cur]
        token = tab.page_key_token if page_keys else None
        return user_script({"vol": self.cfg["volume"] / 100, "ads": self.cfg["adblock"], "h264": self.cfg["h264"],
                            **self.key_cfg}, key_token=token, page_keys=page_keys)


    def install_scripts(self, view):

        try:
            view.RemoveAllUserScripts()
            tab = self.by_id.get(view.GetId())
            if tab is not None:

                view.AddUserScript("try{Object.defineProperty(window,'__lite_tab_uid',{value:%d,configurable:true});}catch(e){window.__lite_tab_uid=%d;}" %
                                   (tab.uid, tab.uid))
            ok = bool(view.AddUserScript(self.script(tab, page_keys=tab is not None)))
        except Exception:
            return False
        if self.cfg["tab_icons"]:
            try:
                view.AddUserScript(FAVICON_JS)
            except Exception:
                pass
        return ok

    def live(self, view=None):

        try:
            target = view or self.web
            tab = self.by_id.get(target.GetId())
            target.RunScriptAsync(self.script(tab, page_keys=False))
        except Exception:
            pass

    def apply_scripts(self):

        for t in self.tabs:
            if t.view is not None and t.ready:
                t.scripts_ok = self.install_scripts(t.view)
                try:

                    t.view.RunScriptAsync("try{Object.defineProperty(window,'__lite_tab_uid',{value:%d,configurable:true});}catch(e){window.__lite_tab_uid=%d;}" %
                                          (t.uid, t.uid))
                except Exception:
                    pass
                self.live(t.view)


    def tab_of(self, e):
        return self.by_id.get(e.GetId())

    def visible(self):

        return list(self.slots) if self.split else [self.tabs[self.cur]]

    def new_tab(self, url=""):
        if self.tabs and not self.cfg["tabs"]:
            if url:
                tab = self.tabs[self.cur]
                tab.url, tab.internal_page = url, ""
                if tab.ready:
                    tab.view.LoadURL(url)
            return
        tab = Tab(url)
        self.tabs.append(tab)
        self.make_view(tab)
        self.select(len(self.tabs) - 1)
        if not url:
            wx.CallAfter(self.url.SetFocus)

    def make_view(self, tab):

        tab.page_key_token = os.urandom(32).hex()
        view = wx.html2.WebView.New(self.holder, backend=self.backend, style=wx.BORDER_NONE)
        tab.view, tab.ready, tab.scripts_ok = view, False, False
        tab.ping_open, tab.misses, tab.hung = False, 0, False
        self.by_id[view.GetId()] = tab
        for event, handler in ((wx.html2.EVT_WEBVIEW_NAVIGATING, self.on_navigating),
                               (wx.html2.EVT_WEBVIEW_NAVIGATED, self.on_navigated),
                               (wx.html2.EVT_WEBVIEW_LOADED, self.on_loaded),
                               (wx.html2.EVT_WEBVIEW_ERROR, self.on_error),
                               (wx.html2.EVT_WEBVIEW_TITLE_CHANGED, self.on_title),
                               (wx.html2.EVT_WEBVIEW_NEWWINDOW, self.on_newwindow),
                               (wx.EVT_SET_FOCUS, self.on_view_focus)):
            view.Bind(event, handler)
        if hasattr(wx.html2, "EVT_WEBVIEW_SCRIPT_RESULT"):
            view.Bind(wx.html2.EVT_WEBVIEW_SCRIPT_RESULT, self.on_script_result)
        if hasattr(wx.html2, "EVT_WEBVIEW_SCRIPT_MESSAGE_RECEIVED"):
            view.Bind(wx.html2.EVT_WEBVIEW_SCRIPT_MESSAGE_RECEIVED, self.on_script_message)
        self.holder.GetSizer().Add(view, 1, wx.EXPAND)
        tab.events, tab.waking = 0, tab.url.startswith(WEB)
        view.LoadURL("about:blank")
        wx.CallLater(2000, self.start_fallback, tab, view, 0)
        if tab.waking:
            wx.CallLater(WAKE_CHECK_MS, self.check_wake, tab, view)

    def start_tab(self, tab):

        if tab.ready or tab.view is None:
            return
        tab.ready = True
        try:
            tab.view.AddScriptMessageHandler("lite")
        except Exception:
            pass
        tab.scripts_ok = self.install_scripts(tab.view)
        if tab.url:
            tab.view.LoadURL(tab.url)
        elif tab.internal_page == "history":
            self.render_history_page(tab)
        elif self.cfg["newtab"]:
            self.show_newtab(tab)

    def apply_visibility(self):

        shown = self.visible()
        for t in shown:
            if t.view is None:
                self.make_view(t)
        sizer = self.holder.GetSizer()
        for t in self.tabs:
            if t.view is not None:
                sizer.Detach(t.view)
        for t in shown + [t for t in self.tabs if t not in shown]:
            if t.view is not None:
                gap = self.FromDIP(3) if self.split and t is shown[0] else 0
                sizer.Add(t.view, 1, wx.EXPAND | wx.RIGHT, gap)
        for t in self.tabs:
            if t.view is not None:
                t.view.Show(t in shown)
        self.holder.Layout()

    def select(self, i):
        if not 0 <= i < len(self.tabs):
            return
        now = time.time()
        self.tabs[self.cur].last = now
        tab = self.tabs[i]
        if self.split:
            if tab in self.slots:
                self.active_slot = self.slots.index(tab)
            else:
                self.slots[self.active_slot] = tab
        self.cur = i
        tab.last = now
        self.apply_visibility()
        self.sync_ui()
        if tab.url:
            wx.CallAfter(tab.view.SetFocus)

    def sync_ui(self):

        tab = self.tabs[self.cur]
        url = tab.url if tab.url.startswith(WEB) else ""
        self.set_address(url)
        self.refresh_star(url)
        title = tab.title + " — Lite" if tab.title else "Lite"
        self.SetTitle('Page is unresponsive (right-click the tab > Restart) · ' + title if tab.hung else title)
        self.tabbar.Refresh()
        self.split_btn.lit = self.split
        self.split_btn.Refresh()
        self.refresh_nav()
        self.sync_progress()

    def toggle_split(self):

        if not self.cfg["tabs"]:
            return
        if self.split:
            self.split, self.slots = False, []
            self.apply_visibility()
            self.sync_ui()
            return
        cur = self.tabs[self.cur]
        others = [t for t in self.tabs if t is not cur]
        if others:
            partner = max(others, key=lambda t: t.last)
            self.split, self.slots, self.active_slot = True, [cur, partner], 0
        else:
            partner = Tab()
            self.tabs.append(partner)
            self.make_view(partner)
            self.split, self.slots, self.active_slot = True, [cur, partner], 1
            self.cur = len(self.tabs) - 1
            wx.CallAfter(self.url.SetFocus)
        self.apply_visibility()
        self.sync_ui()

    def switch_pane(self):
        if self.split:
            self.select(self.tabs.index(self.slots[1 - self.active_slot]))

    def fix_split(self):

        if not self.split:
            return
        for i, t in enumerate(self.slots):
            if t not in self.tabs:
                spare = next((x for x in self.tabs if x not in self.slots), None)
                if spare is None:
                    self.split, self.slots = False, []
                    return
                self.slots[i] = spare
        self.cur = self.tabs.index(self.slots[self.active_slot])

    def on_view_focus(self, e):

        tab = self.tab_of(e)
        if self.split and tab is not None and tab in self.slots and tab is not self.tabs[self.cur]:
            self.select(self.tabs.index(tab))
        e.Skip()

    def destroy_view(self, tab):
        self.stop_icon_job(tab)
        self.clear_icon_message(tab)
        view, tab.view = tab.view, None
        if view is None:
            return
        self.by_id.pop(view.GetId(), None)
        view.Show(False)
        self.holder.GetSizer().Detach(view)
        wx.CallAfter(view.Destroy)

    def close_tab(self, i):
        if not 0 <= i < len(self.tabs):
            return
        self.tabbar.cancel_hover()
        self.destroy_view(self.tabs.pop(i))
        if not self.tabs:
            self.cur, self.split, self.slots = 0, False, []
            self.new_tab()
            return
        if i < self.cur:
            self.cur -= 1
        self.cur = min(self.cur, len(self.tabs) - 1)
        self.fix_split()
        self.select(self.cur)

    def cycle(self, step):
        self.select((self.cur + step) % len(self.tabs))

    def keep_only_current(self):
        self.tabbar.cancel_hover()
        keep = self.tabs[self.cur]
        for t in self.tabs:
            if t is not keep:
                self.destroy_view(t)
        self.tabs, self.cur, self.split, self.slots = [keep], 0, False, []
        self.tabbar.Refresh()


    def go_back(self):
        view = self.web
        if view is not None and view.CanGoBack():
            view.GoBack()

    def go_forward(self):
        view = self.web
        if view is not None and view.CanGoForward():
            view.GoForward()

    def reload(self):
        tab = self.tabs[self.cur]
        if tab.internal_page == "history":
            self.render_history_page(tab)
        elif tab.newtab:
            self.show_newtab(tab)
        elif self.web is not None:
            if tab.hung:
                self.rebuild_view(tab, count=False)
                return
            self.web.Reload()
            self.watch_reload(tab)

    def refresh_nav(self):

        view = self.web
        self.back.enabled = bool(view is not None and view.CanGoBack())
        self.fwd.enabled = bool(view is not None and view.CanGoForward())
        self.back.Refresh()
        self.fwd.Refresh()

    def current(self):
        tab = self.tabs[self.cur]
        url = tab.view.GetCurrentURL() if tab.view is not None and tab.ready else tab.url
        return url if url.startswith(WEB) else ""

    def go(self, text):

        url = to_url(text)
        if url:
            tab = self.tabs[self.cur]
            tab.url, tab.internal_page = url, ""
            if tab.ready:
                tab.view.LoadURL(url)
                tab.view.SetFocus()

    def open_url(self, url):

        tab = self.tabs[self.cur]
        tab.url, tab.internal_page = url, ""
        if tab.ready:
            tab.view.LoadURL(url)


    def on_navigating(self, e):
        url = e.GetURL()
        tab = self.tab_of(e)
        if tab is not None:
            tab.events += 1
            if tab.ready:
                tab.waking = False
        if not url or url[:5].lower() == "data:":


            safe = bool(lite_page_kind(url)) or (tab is not None and time.monotonic() < tab.page_until
                                                 and (not url or url[:14].lower() == "data:text/html"))
        else:
            try:
                parts = urlsplit(url)
                scheme = parts.scheme.lower()
                safe = scheme in ("http", "https") and bool(parts.hostname)
                if safe:
                    _ = parts.port
                elif scheme == "about" and parts.path.lower() == "blank" and not parts.netloc:
                    safe = True
            except ValueError:
                safe = False
        if not safe:
            self.issues.append('%s  %s  blocked: URL is not on the allowlist' % (time.strftime("%H:%M:%S"), url[:120]))
            e.Veto()
            return
        if tab is not None and tab.ready:
            tab.nav_seq += 1
            if url[:4].lower() == "http":
                tab.revives, tab.media_at = 0, 0.0
            self.load_start(tab)
        e.Skip()

    def on_navigated(self, e):
        tab = self.tab_of(e)
        if tab is not None:
            tab.events += 1
        if tab is None or not tab.ready:
            e.Skip()
            return
        url = e.GetURL()
        web = url.startswith(WEB)
        tab.page_ok = True
        tab.page_until = float("-inf")
        tab.url = url if web else ""
        host = host_name(url) if web else ""
        if host != tab.icon_host:
            self.drop_icon(tab)
            tab.icon_host = host
        if web:
            tab.newtab = False
            tab.internal_page = ""
            self.seen.add(origin_of(url))
        else:
            kind = lite_page_kind(url)
            if kind:
                tab.newtab, tab.internal_page = kind == "newtab", kind
        tab.progress = max(tab.progress, 0.6)
        if tab is self.tabs[self.cur]:
            self.set_address(tab.url)
            self.refresh_star(tab.url)
            self.refresh_nav()
        self.tabbar.Refresh()
        if web and self.cfg["history"]:
            self.hist.visit(url)
            self.save_history_soon()
        e.Skip()

    def on_title(self, e):
        tab = self.tab_of(e)
        title = e.GetString()
        if tab is not None and tab.ready:
            tab.title = title
            if tab is self.tabs[self.cur]:
                self.SetTitle(title + " — Lite" if title else "Lite")
            self.tabbar.Refresh()
            if title and tab.url and self.cfg["history"]:
                self.hist.set_title(tab.url, title)
                self.save_history_soon()
        e.Skip()

    def on_loaded(self, e):
        tab = self.tab_of(e)
        if tab is not None:
            tab.events += 1
            if not tab.ready:
                wx.CallAfter(self.start_tab, tab)
            else:
                tab.page_ok = True
                self.load_done(tab)
                if tab.scroll and tab.view is not None and e.GetURL().startswith(WEB):
                    x, y = tab.scroll
                    tab.scroll = None
                    try:
                        tab.view.RunScriptAsync(scroll_script(x, y))
                    except Exception:
                        pass
                if tab is self.tabs[self.cur]:
                    self.refresh_nav()
                if not tab.scripts_ok and tab.view is not None:
                    wx.CallAfter(self.live, tab.view)
                if tab.icon_key is None:
                    wx.CallAfter(self.poll_icon, tab)
        e.Skip()

    def on_error(self, e):

        tab = self.tab_of(e)
        self.issues.append('%s  %s  error: %s (%s)' % (time.strftime("%H:%M:%S"), e.GetURL()[:200], e.GetString(), e.GetInt()))
        if tab is not None:
            tab.events += 1
            self.load_done(tab)
        e.Skip()

    def on_newwindow(self, e):
        url = e.GetURL()
        try:
            parts = urlsplit(url)
            scheme = parts.scheme.lower()
            host = parts.hostname or ""
            if scheme in ("http", "https"):
                _ = parts.port
                if not host:
                    return
            elif not (scheme == "about" and parts.path.lower() == "blank" and not parts.netloc):
                return
        except (TypeError, ValueError):
            return
        if self.cfg["adblock"] and blocked(host):
            return
        if self.cfg["tabs"]:
            wx.CallAfter(self.new_tab, url)
        else:
            self.new_tab(url)

    def on_script_result(self, e):
        text = e.GetString()
        d = script_json(text)
        if d is not None and d.get("k") in ("probe", "media", "pong"):
            self.on_probe(d, self.tab_of(e))
        elif self.probing:
            self.probing, self.probe_text = False, text

    def on_script_message(self, e):

        msg = e.GetString()
        if msg.startswith("lite-key:"):
            if len(msg) > 200:
                return
            try:
                d = json.loads(msg[len("lite-key:"):])
            except (TypeError, ValueError):
                return
            tab = self.tab_of(e)
            if not isinstance(d, dict) or set(d) != {"c", "t"} or tab is None:
                return
            token = d.get("t")
            if (not isinstance(token, str) or re.fullmatch(r"[0-9a-f]{64}", token) is None
                    or not hmac.compare_digest(token, tab.page_key_token or "")):
                return
            combo = norm_combo(d.get("c"))
            if combo and self.page_key_allowed(tab, self.keymap.get(combo)):
                self.shortcut(combo)
        elif msg.startswith("lite-store:"):
            tab = self.tab_of(e) or next((t for t in self.tabs if t.view is not None and t.view is e.GetEventObject()), None)
            self.store_reply(tab, msg[len("lite-store:"):])
        elif msg.startswith("lite-icon:"):
            if len(msg) > FAVICON_MSG_MAX:
                return
            tab = self.tab_of(e) or next((t for t in self.tabs if t.view is not None and t.view is e.GetEventObject()), None)
            self.icon_message(tab, msg[len("lite-icon:"):])
        elif msg == "lite-media:1":
            sender = self.tab_of(e) or next((t for t in self.tabs if t.view is not None and t.view is e.GetEventObject()), None)
            if sender is not None:
                sender.media_at = time.time()
        elif msg.startswith("lite-probe:"):
            sender = self.tab_of(e) or next((t for t in self.tabs if t.view is not None and t.view is e.GetEventObject()), None)
            d = script_json(msg[len("lite-probe:"):]) if len(msg) <= 600 else None
            if sender is not None and d is not None and d.get("k") in ("probe", "media", "pong"):
                self.on_probe(d, sender)


    def load_start(self, tab):
        tab.loading, tab.started = True, time.time()
        tab.progress = max(tab.progress, 0.08)
        if tab is self.tabs[self.cur]:
            self.sync_progress()

    def load_done(self, tab):
        tab.loading, tab.progress = False, 0.0
        if tab is self.tabs[self.cur]:
            self.prog_timer.Stop()
            self.bar.set(1.0)
            wx.CallLater(250, self.clear_bar)

    def clear_bar(self):
        if not self.tabs[self.cur].loading:
            self.bar.set(0)

    def sync_progress(self):
        tab = self.tabs[self.cur]
        if tab.loading:
            self.bar.set(tab.progress)
            if not self.prog_timer.IsRunning():
                self.prog_timer.Start(80)
        else:
            self.prog_timer.Stop()
            self.bar.set(0)

    def progress_tick(self):

        tab = self.tabs[self.cur]
        if not tab.loading or time.time() - tab.started > 60:
            tab.loading = False
            self.prog_timer.Stop()
            self.bar.set(0)
            return
        tab.progress += (0.9 - tab.progress) * 0.06
        self.bar.set(tab.progress)


    def focus_address(self):
        self.url.SetFocus()
        self.url.SelectAll()

    def set_address(self, text):

        self.url.ChangeValue(text)
        self.addr_list.hide()

    def on_typed(self, e):
        e.Skip()
        self.show_addr_list(self.url.GetValue())

    def show_addr_list(self, text, force=False, typed=None):

        if not self.cfg["addr_suggest"] or not (force or text.strip()):
            self.addr_list.hide()
            return False
        pages = self.hist.items if self.cfg["history"] else []
        rows = address_suggestions(pages, self.marks.items, text, time.time())
        if not rows:
            self.addr_list.hide()
            return False
        self.addr_list.show_rows(rows, text, typed)
        self.ensure_suggestion_icons(rows)
        return True

    def addr_key(self, e):

        code, lst = e.GetKeyCode(), self.addr_list
        down, up = code in (wx.WXK_DOWN, wx.WXK_NUMPAD_DOWN), code in (wx.WXK_UP, wx.WXK_NUMPAD_UP)
        if e.CmdDown() or e.AltDown():
            return False
        if not lst.IsShown():
            if not down or e.ShiftDown():
                return False
            text = self.url.GetValue()
            return self.show_addr_list("" if text == self.tabs[self.cur].url else text, force=True, typed=text)
        if code == wx.WXK_TAB:
            lst.move(-1 if e.ShiftDown() else 1)
            return True
        if (down or up) and not e.ShiftDown():
            lst.move(1 if down else -1)
            return True
        if code == wx.WXK_ESCAPE:
            lst.cancel()
            return True
        if code in (wx.WXK_DELETE, wx.WXK_NUMPAD_DELETE) and e.ShiftDown() and lst.sel >= 0 and lst.rows[lst.sel]["hist"]:
            self.forget_suggestion(lst.rows[lst.sel])
            return True
        return False

    def open_suggestion(self, row):

        self.set_address(row["fill"])
        self.go(row["url"])

    def forget_suggestion(self, row):

        query, typed = self.addr_list.query, self.addr_list.typed
        saved = self.write_history(self.hist.forget, row["kind"], row["key"], row["host"])
        self.url.ChangeValue(typed)
        self.show_addr_list(query, force=True, typed=typed)
        if not saved:
            self.hist_told = True
            wx.MessageBox('The item was removed from Lite’s in-memory history but the change could not be saved to disk:\n%s\n\nThe item is still in the history file and may reappear the next time Lite starts if the change cannot be saved before exit. Lite will retry automatically.' % self.hist_err,
                          "Lite", wx.ICON_WARNING, self)

    def on_url_blur(self, e):
        e.Skip()
        if self.addr_list.IsShown():
            wx.CallLater(150, self.close_addr_list_if_blurred)

    def close_addr_list_if_blurred(self):
        try:
            if not self.url.HasFocus():
                self.addr_list.hide()
        except RuntimeError:
            pass

    def on_frame_moved(self, e):
        self.addr_list.hide()
        e.Skip()

    def on_enter(self, _):
        self.addr_list.hide()
        self.go(self.url.GetValue())


    def suggestion_icon(self, host):

        if not host or not self.cfg["tab_icons"]:
            return None
        return self.site_icons.get(host) or self.mark_icons.get(host)

    def refresh_suggestion_surfaces(self, host):

        if getattr(self, "addr_list", None) is not None and self.addr_list.IsShown() and any(row.get("host") == host for row in self.addr_list.rows):
            self.addr_list.refresh_icons()
        for tab in getattr(self, "tabs", ()):
            if tab.newtab and tab.ready and tab.view is not None:
                self.update_newtab_icons(tab, (host,))

    def update_newtab_icons(self, tab, hosts):

        if tab is None or not tab.newtab or tab.view is None or not self.cfg["tab_icons"]:
            return
        data = {}
        for host in hosts:
            icon = self.suggestion_icon(host)
            if icon is not None:
                try:
                    data[host] = "data:image/png;base64," + icon_to_text(icon)
                except Exception:
                    pass
        if not data:
            return
        script = ("(function(m){document.querySelectorAll('.fav[data-host]').forEach(function(el){"
                  "var src=m[el.getAttribute('data-host')];if(!src)return;"
                  "if(el.tagName==='IMG'){el.src=src;return;}"
                  "var img=document.createElement('img');img.className='fav';"
                  "img.setAttribute('data-host',el.getAttribute('data-host'));img.src=src;img.alt='';el.replaceWith(img);"
                  "});})(%s);" % json.dumps(data, ensure_ascii=True))
        try:
            tab.view.RunScriptAsync(script)
        except Exception:
            pass

    def ensure_suggestion_icons(self, entries):

        if not self.cfg["tab_icons"]:
            return
        now, todo = time.time(), []
        for entry in entries:
            if isinstance(entry, dict):
                host, url = entry.get("host") or host_name(entry.get("url", "")), entry.get("url", "")
            else:
                try:
                    host, url = entry
                except (TypeError, ValueError):
                    continue
            host = host or host_name(url)
            origin = origin_of(url)
            if (len(todo) < 30 and host and origin and self.suggestion_icon(host) is None and host not in self.site_icon_busy
                    and self.site_icon_bad.get(host, 0) < now - FAVICON_RETRY):
                self.site_icon_busy.add(host)
                todo.append((host, origin))
        if todo:
            port = self.proxy.port if self.proxy else 0
            threading.Thread(target=self.suggestion_icon_job, args=(todo[:30], port), daemon=True).start()

    def suggestion_icon_job(self, todo, port):

        for host, origin in todo:
            data, kind, icon = None, None, None
            try:
                with FAVICON_GATE:
                    data = fetch_favicon(origin + "/favicon.ico", port)
                kind = favicon_kind(data)
                if favicon_needs_ui(data, kind):
                    wx.CallAfter(self.suggestion_icon_wx, host, data, kind)
                    continue
                raw = read_favicon(data, kind)
                icon = prepare_favicon(*raw) if raw else None
            except Exception:
                icon = None
            wx.CallAfter(self.suggestion_icon_ready, host, icon)

    def suggestion_icon_wx(self, host, data, kind):

        try:
            raw = wx_favicon(data, kind)
            icon = prepare_favicon(*raw) if raw else None
        except Exception:
            icon = None
        self.suggestion_icon_ready(host, icon)

    def suggestion_icon_ready(self, host, icon):

        self.site_icon_busy.discard(host)
        if icon is None:
            self.site_icon_bad[host] = time.time()
        else:
            self.site_icon_bad.pop(host, None)
            self.site_icons[host] = icon
            while len(self.site_icons) > FAVICON_CACHE:
                self.site_icons.pop(next(iter(self.site_icons)))
            self.refresh_suggestion_surfaces(host)
        while len(self.site_icon_bad) > 4 * FAVICON_CACHE:
            self.site_icon_bad.pop(next(iter(self.site_icon_bad)))


    def poll_icon(self, tab):

        if self.cfg["tab_icons"] and tab.view is not None and tab.ready and tab.url.startswith(WEB):
            try:
                tab.view.RunScriptAsync(FAVICON_JS)
            except Exception:
                pass

    def stop_icon_job(self, tab):

        tab.icon_seq += 1
        tab.icon_busy = False
        FAVICON_POOL.cancel(("tab", tab.uid))

    def clear_icon_message(self, tab):

        tab.icon_pending = None
        if tab.icon_timer is not None:
            tab.icon_timer.Stop()
            tab.icon_timer = None

    def drop_icon(self, tab):

        self.stop_icon_job(tab)
        self.clear_icon_message(tab)
        tab.icon_msg_at = float("-inf")
        tab.icon, tab.icon_key, tab.icon_none, tab.icon_busy, tab.icon_bmps = None, None, False, False, {}

    def show_icon(self, tab, icon):

        tab.icon, tab.icon_none, tab.icon_busy, tab.icon_bmps = icon, icon is None, False, {}
        self.tabbar.Refresh()
        if icon is not None:
            host = host_name(tab.url)
            if host:
                self.site_icons[host] = icon
                while len(self.site_icons) > FAVICON_CACHE:
                    self.site_icons.pop(next(iter(self.site_icons)))
                self.refresh_suggestion_surfaces(host)
            self.note_site_icon(tab.url, icon)

    def icon_message(self, tab, text):

        if tab is None or tab.view is None or not self.cfg["tab_icons"] or len(text) > FAVICON_MSG_MAX:
            return
        now = time.monotonic()
        if tab.icon_timer is None and now - tab.icon_msg_at >= FAVICON_MSG_GAP:
            tab.icon_msg_at = now
            self.icons_found(tab, text)
            return
        tab.icon_pending = text
        if tab.icon_timer is None:
            wait = max(0.0, tab.icon_msg_at + FAVICON_MSG_GAP - now)
            tab.icon_timer = wx.CallLater(int(wait * 1000) + 1, self.icon_flush, tab)

    def icon_flush(self, tab):

        tab.icon_timer = None
        text, tab.icon_pending = tab.icon_pending, None
        if text is not None and tab in self.tabs:
            tab.icon_msg_at = time.monotonic()
            self.icons_found(tab, text)

    def icons_found(self, tab, text):

        if tab is None or tab.view is None or not self.cfg["tab_icons"] or len(text) > FAVICON_MSG_MAX:
            return
        try:
            d = json.loads(text)
            page, listed = d["page"], d["icons"]
        except (ValueError, KeyError, TypeError, RecursionError):
            return
        try:
            shown = tab.view.GetCurrentURL() or tab.url
        except Exception:
            shown = tab.url
        host = host_name(page) if isinstance(page, str) else ""
        if not host or host != host_name(shown):
            return


        try:
            urls = favicon_urls(shown, listed)
        except Exception:
            return
        if urls == tab.icon_key and (tab.icon is not None or tab.icon_none or tab.icon_busy):
            return
        tab.icon_key, tab.icon_host = urls, host
        self.stop_icon_job(tab)
        now = time.time()
        plan = [u for u in urls if self.favicon_bad.get(favicon_key(u), 0) < now - FAVICON_RETRY]
        if not plan:
            self.show_icon(tab, None)
        elif favicon_key(plan[0]) in self.favicons:
            self.show_icon(tab, self.favicons[favicon_key(plan[0])])
        else:
            self.icon_fetch(tab, tab.icon_seq, plan, [], shown)

    def icon_fetch(self, tab, seq, urls, failed, page):

        port = self.proxy.port if self.proxy else 0
        job = FAVICON_POOL.submit(("tab", tab.uid), self.icon_job, tab, seq, urls, port, list(failed), page)
        tab.icon_busy = job is not None
        if job is None and seq == tab.icon_seq:
            tab.icon_key = None

    def icon_job(self, job, tab, seq, urls, port, failed, page):

        used, icon = "", None
        stop = time.monotonic() + FAVICON_JOB_BUDGET
        for n, url in enumerate(urls):
            if job.cancelled or seq != tab.icon_seq:
                return
            if time.monotonic() > stop:
                break
            if not job.take_slot():
                return
            try:
                data = fetch_favicon(url, port, page, True, job.alive)
            except Exception:
                data = None
            finally:
                FAVICON_GATE.release()
            if job.cancelled or seq != tab.icon_seq:
                return
            kind = favicon_kind(data)
            if favicon_needs_ui(data, kind):
                wx.CallAfter(self.icon_wx, tab, seq, url, data, urls[n + 1:], failed, page)
                return
            raw = read_favicon(data, kind)
            try:
                icon = prepare_favicon(*raw) if raw else None
            except Exception:
                icon = None
            if icon is not None:
                used = url
                break
            failed.append(url)
        wx.CallAfter(self.icon_ready, tab, seq, failed, used, icon)

    def icon_wx(self, tab, seq, url, data, rest, failed, page):

        if tab not in self.tabs or seq != tab.icon_seq:
            return
        raw = wx_favicon(data, favicon_kind(data))
        icon = prepare_favicon(*raw) if raw else None
        if icon is None and rest:
            self.icon_fetch(tab, seq, rest, failed + [url], page)
        else:
            self.icon_ready(tab, seq, failed + ([] if icon else [url]), url if icon else "", icon)

    def icon_ready(self, tab, seq, failed, used, icon):

        now = time.time()
        for url in failed:
            self.favicon_bad[favicon_key(url)] = now
        if icon is not None:
            self.favicons[favicon_key(used)] = icon
        for c_dict, cap in ((self.favicons, FAVICON_CACHE), (self.favicon_bad, 4 * FAVICON_CACHE)):
            while len(c_dict) > cap:
                c_dict.pop(next(iter(c_dict)))
        if tab in self.tabs and seq == tab.icon_seq:
            self.show_icon(tab, icon)


    def note_site_icon(self, url, icon):

        host = host_name(url)
        if not host or self.mark_icons.get(host) is icon or not self.marks.has_host(host):
            return
        self.mark_icons[host] = icon
        try:
            if self.marks.set_icon(host, icon_to_text(icon)):
                self.quiet(self.marks.save)
        except Exception:
            pass
        self.markbar.refresh_items()
        self.refresh_suggestion_surfaces(host)

    def load_mark_icons(self):

        if not self.cfg["tab_icons"]:
            return
        saved = {}
        for b in self.marks.items:
            host = host_name(b["url"])
            if host and b.get("icon") and host not in saved:
                saved[host] = b["icon"]
        if saved:
            threading.Thread(target=self.mark_icons_worker, args=(saved,), daemon=True).start()
        else:
            self.fetch_mark_icons()

    def mark_icons_worker(self, saved):

        icons = {}
        for host, text in saved.items():
            icon = icon_from_text(text)
            if icon is not None:
                icons[host] = icon
        wx.CallAfter(self.mark_icons_loaded, icons)

    def mark_icons_loaded(self, icons):
        for host, icon in icons.items():
            self.mark_icons.setdefault(host, icon)
            self.refresh_suggestion_surfaces(host)
        self.markbar.refresh_items()
        self.fetch_mark_icons()

    def fetch_mark_icons(self):

        if self.mark_busy or not self.cfg["tab_icons"]:
            return
        now, todo = time.time(), []
        for b in self.marks.items:
            host, origin = host_name(b["url"]), origin_of(b["url"])
            if host and origin and host not in self.mark_icons and all(host != t[0] for t in todo) \
                    and self.mark_icon_bad.get(host, 0) < now - FAVICON_RETRY:
                todo.append((host, origin))
        if todo:
            self.mark_busy = True
            port = self.proxy.port if self.proxy else 0
            threading.Thread(target=self.mark_icon_job, args=(todo[:30], port), daemon=True).start()

    def mark_icon_job(self, todo, port):

        for host, origin in todo:
            icon, data, kind, ui = None, None, None, False
            try:
                with FAVICON_GATE:
                    data = fetch_favicon(origin + "/favicon.ico", port)
                kind = favicon_kind(data)
                ui = favicon_needs_ui(data, kind)
                if not ui:
                    raw = read_favicon(data, kind)
                    icon = prepare_favicon(*raw) if raw else None
            except Exception:
                icon = None
            if ui:
                wx.CallAfter(self.mark_icon_wx, host, data, kind)
            else:
                wx.CallAfter(self.mark_icon_ready, host, icon)
        wx.CallAfter(self.mark_icons_done)

    def mark_icon_wx(self, host, data, kind):

        try:
            raw = wx_favicon(data, kind)
            icon = prepare_favicon(*raw) if raw else None
        except Exception:
            icon = None
        self.mark_icon_ready(host, icon)

    def mark_icon_ready(self, host, icon):

        if icon is None:
            self.mark_icon_bad[host] = time.time()
            return
        self.note_site_icon("https://%s/" % host, icon)

    def mark_icons_done(self):
        self.mark_busy = False

    # --- Bookmark -----------------------------------------------------------------------------------------------------
    def refresh_star(self, url=None):
        url = self.current() if url is None else url
        saved = bool(url) and self.marks.has(url)
        self.star.glyph, self.star.lit = ("star_filled", True) if saved else ("star", False)
        self.star.enabled = bool(url)
        self.star.Refresh()

    def change(self, fn, *args):
        try:
            fn(*args)
        except OSError as err:
            tell(self, self, 'Could not save bookmark:\n%s' % err)
        self.refresh_star()
        self.markbar.refresh_items()

    def bookmark_page(self):

        url = self.current()
        if not url:
            self.flash('This page cannot be bookmarked (only HTTP and HTTPS pages can be saved).')
            return
        tab = self.tabs[self.cur]
        item, added = self.marks.get(url), False
        if item is None:
            title = tab.view.GetCurrentTitle() if tab.view is not None and tab.ready else tab.title
            self.change(self.marks.add, url, title)
            item, added = self.marks.get(url), True
            icon = tab.icon
            if icon is not None:
                self.note_site_icon(url, icon)
            else:
                wx.CallLater(4000, self.fetch_mark_icons)
        if item is not None:
            self.edit_bookmark(item, added)
        else:
            self.flash('Could not add bookmark: the URL is too long or the bookmark limit has been reached')

    def edit_bookmark(self, item, added=False, near=None, x=None):

        near = near or self.star
        dlg = None
        try:
            dlg = BookmarkDialog(self, item, added, self.dark, self.cfg["colors"])
            left = near.GetSize().width - dlg.GetSize().width if x is None else x
            dlg.place_at(near.ClientToScreen(wx.Point(left, near.GetSize().height)))
            dlg.ShowModal()
            removed, title, folder = dlg.removed, dlg.title(), dlg.folder_key()
        except Exception as err:
            import traceback
            log_error('Could not open the bookmark dialog:\n' + traceback.format_exc())
            wx.MessageBox('Could not open the bookmark dialog:\n%s: %s\n\nSee error.log in the Lite data folder for details.' %
                          (type(err).__name__, err), "Lite", wx.ICON_WARNING, self)
            return
        finally:
            if dlg is not None:
                dlg.Destroy()
        if removed:
            self.change(self.marks.remove, item["url"])
        else:
            self.change(self.marks.update, item["url"], title, folder)

    def open_bookmark(self, url, new_tab=False):

        (self.new_tab if new_tab else self.open_url)(url)

    def toggle_markbar(self):

        self.cfg["bookmark_bar"] = not self.cfg["bookmark_bar"]
        self.quiet(self.cfg.save)
        self.show_parts()
        self.flash("Thanh bookmark: %s" % ('show' if self.cfg["bookmark_bar"] else 'hide'))

    def mark_bitmap(self, b):

        return self.markbar.bitmap(self.markbar.icon_of(b), self.FromDIP(16))

    def fill_bookmark_menu(self, menu, items):

        if not items:
            menu.Append(wx.ID_ANY, 'No bookmarks yet').Enable(False)
            return
        for b in items:
            self.add(menu, label(b), lambda u=b["url"]: self.open_url(u), self.mark_bitmap(b))
        menu.AppendSeparator()
        sub = wx.Menu()
        for b in items:
            self.add(sub, label(b), lambda b=b: self.edit_bookmark(b))
        menu.AppendSubMenu(sub, 'Edit / delete bookmark')

    def pop_bookmarks(self, bar, items, pos):

        self.actions = {}
        menu = wx.Menu()
        self.fill_bookmark_menu(menu, items)
        bar.popup(menu, pos)

    def show_overflow_menu(self, bar, pos):

        self.pop_bookmarks(bar, bar.hidden, pos)

    def show_other_menu(self, bar, pos):

        self.pop_bookmarks(bar, self.marks.other, pos)

    def show_item_menu(self, bar, item, pos, x):

        url = item["url"]
        group = self.marks.other if item.get("folder") == Bookmarks.OTHER else self.marks.bar
        at = next((k for k, b in enumerate(group) if b is item), 0)
        self.actions = {}
        menu = wx.Menu()
        self.add(menu, 'Open', lambda: self.open_bookmark(url))
        if self.cfg["tabs"]:
            self.add(menu, 'Open in new tab', lambda: self.open_bookmark(url, True))
        menu.AppendSeparator()
        self.add(menu, 'Edit…', lambda: self.edit_bookmark(item, False, bar, x))
        self.add(menu, 'Delete', lambda: self.change(self.marks.remove, url))
        menu.AppendSeparator()
        self.add(menu, 'Move left', lambda: self.change(self.marks.move, url, -1)).Enable(at > 0)
        self.add(menu, 'Move right', lambda: self.change(self.marks.move, url, 1)).Enable(at < len(group) - 1)
        bar.popup(menu, pos)

    def show_bar_menu(self, bar, pos):

        self.actions = {}
        menu = wx.Menu()
        self.add(menu, 'Bookmark this page…' + self.accel("bookmark"), self.bookmark_page)
        self.add(menu, 'Hide bookmarks bar' + self.accel("bookmarks"), self.toggle_markbar)
        bar.popup(menu, pos)

    # --- Menu ⋮ -------------------------------------------------------------------------------------------------------
    def add(self, menu, text, fn, icon=None):

        item = wx.MenuItem(menu, wx.ID_ANY, text)
        if icon is not None:
            try:
                item.SetBitmap(icon)
            except Exception:
                pass
        menu.Append(item)
        self.actions[item.GetId()] = fn
        return item

    def on_menu(self, e):
        action = self.actions.get(e.GetId())
        if action:
            action()
        else:
            e.Skip()

    def show_more(self):

        self.actions = {}
        menu = wx.Menu()
        if self.cfg["tabs"]:
            self.add(menu, 'New Tab' + self.accel("new_tab"), self.new_tab)
            self.add(menu, 'Close tab' + self.accel("close_tab"), lambda: self.close_tab(self.cur))
            self.add(menu, 'Split view' + self.accel("split"), self.toggle_split)
            menu.AppendSeparator()
        self.add(menu, 'Restart tab (if the page is unresponsive)' + self.accel("restart_tab"), self.restart_tab)
        menu.AppendSeparator()
        marks = wx.Menu()
        self.add(marks, 'Add / edit bookmark for this page…' + self.accel("bookmark"), self.bookmark_page)
        self.add(marks, ('Hide' if self.cfg["bookmark_bar"] else 'Show') + " thanh bookmark" + self.accel("bookmarks"),
                 self.toggle_markbar)
        marks.AppendSeparator()
        if self.marks.bar or not self.marks.other:
            self.fill_bookmark_menu(marks, self.marks.bar)
        if self.marks.other:
            other = wx.Menu()
            self.fill_bookmark_menu(other, self.marks.other)
            marks.AppendSubMenu(other, 'Other bookmarks')
        menu.AppendSubMenu(marks, "Bookmark")
        sub = wx.Menu()
        recent = self.hist.items[:15]
        if not recent:
            sub.Append(wx.ID_ANY, 'No history yet').Enable(False)
        for h in recent:
            self.add(sub, label(h), lambda u=h["url"]: self.open_url(u))
        sub.AppendSeparator()
        self.add(sub, 'View all history' + self.accel("history"), self.show_history)
        self.add(sub, 'Clear history…', self.clear_history)
        menu.AppendSubMenu(sub, 'History')
        menu.AppendSeparator()
        self.add(menu, 'Cookies and site data…' + self.accel("webdata"), self.open_webdata)
        self.add(menu, 'Clear browsing data…', lambda: self.open_webdata(wipe=True))
        menu.AppendSeparator()
        self.add(menu, 'CPU test…', self.check_cpu)
        self.add(menu, 'Network speed test…', self.run_speed_test)
        self.add(menu, 'Connection errors…', self.show_network_issues)
        menu.AppendSeparator()
        self.add(menu, 'Settings…' + self.accel("settings"), self.open_settings)
        self.add(menu, 'Data storage location…', lambda: self.open_settings('Storage'))
        self.more.PopupMenu(menu, wx.Point(0, self.more.GetSize().height))
        menu.Destroy()


    def wall_uri(self):

        name = self.cfg["wallpaper"]
        if not name:
            return ""
        path = APP / name
        try:
            if path.is_symlink() or not path.is_file():
                return ""
            stat = path.stat()
            if stat.st_size <= 0:
                return ""
            stamp = (name, stat.st_mtime_ns, stat.st_size)
            if self.wall_cache[0] != stamp:
                uri = ""
                try:
                    if stat.st_size <= WALL_MAX:
                        ext, data = path.suffix.lower(), path.read_bytes()
                    else:
                        ext, data = prepare_wallpaper(path)
                    if 0 < len(data) <= WALL_MAX:
                        uri = "data:%s;base64,%s" % (WALL_TYPES.get(ext, "image/jpeg"), base64.b64encode(data).decode("ascii"))
                except ValueError as err:
                    log_error('Cannot use wallpaper %s: %s' % (name, err))
                self.wall_cache = (stamp, uri)
            return self.wall_cache[1]
        except OSError:
            return ""

    def load_internal(self, tab, page, kind):

        tab.page_until = time.monotonic() + PAGE_GRACE
        tab.page_ok = False
        tab.page_seq += 1
        tab.view.SetPage(page, "")
        wx.CallLater(PAGE_WAIT_MS, self.check_internal, tab, tab.page_seq, kind)

    def check_internal(self, tab, seq, kind):

        try:
            title = 'New Tab' if kind == "newtab" else 'History'
            if tab not in self.tabs or tab.view is None or tab.page_seq != seq or tab.page_ok or tab.internal_page != kind or tab.title == title:
                return
            note = 'Lite %s page did not load within %d seconds' % (title, PAGE_WAIT_MS // 1000)
            self.issues.append("%s  %s" % (time.strftime("%H:%M:%S"), note))
            log_error(note)
            if kind == "newtab" and not tab.page_lean:
                self.show_newtab(tab, lean=True)
        except RuntimeError:
            pass

    def show_newtab(self, tab, lean=False):

        if not tab.ready or tab.view is None:
            return
        p = {k: hexstr(self.pal["page_" + k]) for k in ("bg", "fg", "field", "muted", "hover")}
        p.update({k: hexstr(self.pal[k]) for k in ("scroll_track", "scroll_thumb", "scroll_hover")})
        icons, targets = {}, []
        if self.cfg["suggest"]:
            if self.cfg["history"]:
                targets.extend(top_sites(self.hist.items, time.time(), self.cfg["suggest_n"]))
                pages = recent_pages(self.hist.items, self.cfg["suggest_n"])
                targets.extend((host_name(h["url"]), h["url"]) for h in pages)
            if not targets:
                targets.extend((host, url) for host, url, _title in bookmark_sites(self.marks.items, self.cfg["suggest_n"]))
            for host, _url in ([] if lean else targets):
                icon = self.suggestion_icon(host)
                if icon is not None:
                    try:
                        icons[host] = icon_to_text(icon)
                    except Exception:
                        pass
        wall = "" if lean else self.wall_uri()
        args = (self.cfg["wall_dim"], self.cfg["wall_blur"], self.cfg["suggest"], self.cfg["suggest_n"], self.cfg["history"])
        try:
            page = newtab_page(self.hist.items, p, wall, *args, icons=icons, bookmarks=self.marks.items)
            if wall and len(page) > NEWTAB_MAX:
                self.issues.append('%s  New Tab page is too large (%d characters); wallpaper temporarily disabled' % (time.strftime("%H:%M:%S"), len(page)))
                page = newtab_page(self.hist.items, p, "", *args, icons=icons, bookmarks=self.marks.items)
        except Exception:
            import traceback
            log_error('Could not create the New Tab page:\n' + traceback.format_exc())
            page = newtab_page([], p, "", 0, 0, False, 0, False)
        tab.page_lean = lean
        self.load_internal(tab, page, "newtab")
        tab.url, tab.newtab, tab.internal_page = "", True, "newtab"
        if targets and not lean:
            self.ensure_suggestion_icons(targets)
        if tab is self.tabs[self.cur]:
            self.set_address("")
            self.refresh_star("")

    def store_wallpaper(self, dlg, old, new):

        try:
            if dlg.wall_new:
                APP.mkdir(parents=True, exist_ok=True)
                (APP / new).write_bytes(dlg.wall_new[1])
        except OSError as err:
            wx.MessageBox('Could not save wallpaper:\n%s' % err, "Lite", wx.ICON_WARNING, dlg)
            return old
        for f in APP.glob("wallpaper.*"):
            if f.name != new:
                self.quiet(f.unlink)
        self.wall_cache = (None, "")
        if dlg.wall_new:
            dlg.wall_new = None
            dlg.show_wall()
        return new

    def render_history_page(self, tab):

        if tab is None or not tab.ready or tab.view is None:
            return
        p = {k: hexstr(self.pal["page_" + k]) for k in ("bg", "fg", "field", "muted", "hover")}
        p.update({k: hexstr(self.pal[k]) for k in ("scroll_track", "scroll_thumb", "scroll_hover")})
        self.load_internal(tab, history_page(self.hist.items, p, self.cfg["history"]), "history")
        tab.url, tab.newtab, tab.internal_page = "", False, "history"

    def show_history(self):
        tab = self.tabs[self.cur]
        self.render_history_page(tab)
        self.set_address("")
        self.refresh_star("")

    def clear_history(self, parent=None):
        ask = wx.MessageBox('Clear all browsing history?', "Lite", wx.YES_NO | wx.ICON_QUESTION, parent or self)
        if ask == wx.YES and not self.write_history(self.hist.clear):
            self.hist_told = True
            wx.MessageBox('History was cleared in Lite, but the change could not be saved to disk:\n%s\n\nThe history file still contains the old entries, which may reappear the next time Lite starts if the change cannot be saved before exit. Lite will retry automatically. You can also clear history again after fixing the problem.' % self.hist_err, "Lite", wx.ICON_WARNING, parent or self)


    def known_origins(self):

        urls = [t.url for t in self.tabs] + ([h["url"] for h in self.hist.items] if self.cfg["history"] else [])
        return {o for o in map(origin_of, urls) if o} | {o for o in self.seen if o}

    def page_host(self):

        try:
            url = self.tabs[self.cur].url
            return (urlsplit(url).hostname or "") if url.startswith(WEB) else ""
        except ValueError:
            return ""

    def page_store(self, req, callback):

        tab = self.tabs[self.cur]
        origin = origin_of(tab.url) if tab.ready and tab.view is not None else ""
        if not origin:
            return False
        req = dict(req, rid=os.urandom(4).hex())
        req.setdefault("expect", origin)
        try:
            tab.view.RunScriptAsync(PAGE_STORE_JS.replace("__REQ__", json.dumps(req)))
        except Exception:
            return False
        self.store_wait = (tab.uid, req["rid"], callback)
        return True

    def store_reply(self, tab, text):

        wait = self.store_wait
        if wait is None or tab is None or tab.uid != wait[0]:
            return
        try:
            d = json.loads(text)
        except ValueError:
            return
        if isinstance(d, dict) and d.get("rid") == wait[1]:
            self.store_wait = None
            wait[2](d)

    def after_clear(self, sites=None, session=True, skip=()):

        for t in self.tabs:
            try:
                if t.view is None or not t.ready or not t.url.startswith(WEB):
                    continue
                site = site_of(urlsplit(t.url).hostname or "")
                if site in skip or (sites is not None and site not in sites):
                    continue
                if session:
                    t.view.RunScriptAsync("try{sessionStorage.clear()}catch(e){}")
                t.view.Reload()
            except Exception:
                pass

    def open_webdata(self, parent=None, wipe=False):

        dlg = WebDataDialog(parent or self, self, 1 if wipe else 0, wipe)
        dlg.ShowModal()
        dlg.Destroy()

    def enable_webdata(self, parent):

        if sys.platform != "win32":
            return False
        if not (self.cfg["webdata"] and self.cfg["webdata_ack"]):
            if not ask_yes(parent, self, WEBDATA_WARNING, 'Enable', 'Do not enable', 'Allow full management', True):
                return False
            self.cfg["webdata"], self.cfg["webdata_ack"] = True, True
            self.quiet(self.cfg.save)
        owner = parent.GetParent() if parent is not None else None
        if isinstance(owner, SettingsDialog):
            owner.webdata.SetValue(True)
            owner.sync_exit_clear()
        return True

    def exit_clear(self, can_veto=True):

        cfg = self.cfg
        if sys.platform != "win32" or not cfg["clear_exit"]:
            return True
        keep, wd = set(cfg["keep_sites"]), self.webdata
        if wd is None:
            if not keep:
                return True

            why = ('“Clear data when Lite closes” is enabled and %d sites are marked to be kept (★), but full management was not active during this session. Lite could not clear anything; cookies and website data remain on this device.' % len(keep))
            note_clear(why, None, "exit")
            if not can_veto:
                return True
            ask = MessageBox(self, self, why + '\n\nEnable “Allow full management” in Settings > Privacy and restart Lite, or remove the list of sites to keep.\n\nExit without clearing data?', [('Stay in Lite', "primary"), ('Exit anyway', "normal")], "Lite", "warn")
            answer = ask.ShowModal()
            ask.Destroy()
            return answer == 1
        kinds, extra, profile = {"cookies"} | set(SITE_KINDS), self.known_origins(), profile_dir()

        def job(progress=None, cancel=None):
            try:
                return wd.clear_all(kinds, keep, extra, profile, progress, cancel)
            except Exception as err:
                return {"error": str(err) or type(err).__name__}

        while True:
            if can_veto:
                dlg = ExitClearDialog(self, self, job)
                res, skipped = dlg.run()
                dlg.Destroy()
            else:
                res, skipped = self.exit_clear_quiet(job), False
            problem = clear_problem(res)
            note_clear(problem, res, "exit")
            if not problem or skipped or not can_veto:
                return True
            choice = self.exit_clear_choice(problem)
            if choice != "retry":
                return choice == "quit"

    @staticmethod
    def exit_clear_quiet(job, wait=5):

        box = {}
        worker = threading.Thread(target=lambda: box.update(res=job()), name="Lite-exit-clear", daemon=True)
        worker.start()
        worker.join(wait)
        return box.get("res") or {"cancelled": True, "error": 'timed out while the system was shutting down'}

    def exit_clear_choice(self, problem):

        box = MessageBox(self, self, 'Lite could not clear all cookies and website data:\n\n%s\n\nThe remaining data is still on this device. A report has been saved and will be shown the next time Lite starts.' % problem, [('Try again', "primary"), ('Exit anyway', "normal"), ('Stay in Lite', "normal")],
                         "Lite", "warn")
        answer = box.ShowModal()
        box.Destroy()
        return {0: "retry", 1: "quit"}.get(answer, "stay")


    def open_settings(self, page=None):
        dlg = SettingsDialog(self, self.cfg, self.clear_history, self.commit_settings, self.dark, self.open_webdata,
                             self.relocate, page, engine=self.webdata is not None)
        dlg.ShowModal()
        dlg.Destroy()

    def commit_settings(self, dlg):

        old = dict(self.cfg)
        new = dlg.values()
        new["wallpaper"] = self.store_wallpaper(dlg, old["wallpaper"], new["wallpaper"])
        if new["webdata"] and not old["webdata"] and sys.platform == "win32":
            if ask_yes(dlg, self, WEBDATA_WARNING, 'Enable', 'Do not enable', 'Allow full management', True):
                new["webdata_ack"] = True
            else:
                new["webdata"] = False
                dlg.webdata.SetValue(False)
        if sys.platform == "win32":
            confirmed = bool(new["webdata"] and (new.get("webdata_ack") or old["webdata_ack"]))
            level, why = exit_clear_status(new["clear_exit"], len(self.cfg["keep_sites"]), confirmed)
            if level == "block":
                new["clear_exit"] = False
                dlg.clear_exit.SetValue(False)
                tell(dlg, self, 'Lite has turned off “Clear data when Lite closes” because the current settings would not allow it to clear any data:\n\n%s\n\nTo use this feature, enable “Allow full management” (Settings > Privacy), or remove the starred sites (★) from the cookie manager’s keep list and enable the option again.' % why, "Lite", "warn")
            dlg.sync_exit_clear()
        if old["tabs"] and not new["tabs"] and len(self.tabs) > 1:
            ask = wx.MessageBox('Disabling multiple tabs will close all other tabs and keep only the current one. Continue?',
                                "Lite", wx.YES_NO | wx.ICON_QUESTION, dlg)
            if ask != wx.YES:
                new["tabs"] = True
                dlg.tabs.SetValue(True)
        self.cfg.update(new)
        self.apply_settings(old)
        if self.cfg["res_mode"] != old["res_mode"] and sys.platform == "win32" and chromium_args(self.cfg["res_mode"]) != chromium_args(old["res_mode"]):
            wx.MessageBox('Tab sleeping and the new memory, CPU, and GPU priorities take effect immediately.\n\nSome Chromium options (back/forward cache, smooth scrolling, reduced motion, and occluded windows) take effect only after restarting Lite.', "Lite", wx.ICON_INFORMATION, dlg)
        needs_proxy = (self.cfg["adblock"] and not old["adblock"]) or (self.cfg["secure_dns"] and not old["secure_dns"])
        if needs_proxy and self.proxy is None and sys.platform == "win32":
            wx.MessageBox('Restart Lite to fully enable ad blocking and Secure DNS. Ads have already been hidden on the current page.', "Lite", wx.ICON_INFORMATION, dlg)
        if self.cfg["webdata"] != old["webdata"] and sys.platform == "win32":
            if self.cfg["webdata"]:
                text = ('Full management takes effect after you restart Lite. The debugging port will remain open while Lite is running.\n\nWhen finished, turn this option off and restart Lite to close the port.')
            else:
                text = ('The debugging port will remain open until you exit Lite (WebView2 cannot close the port while running).\n\nRestart Lite to close it.')
            tell(dlg, self, text, "Lite", "info")

    def apply_settings(self, old):
        self.quiet(self.cfg.save)
        if self.cfg["res_mode"] != old["res_mode"]:
            self.last_policy = 0.0
            self.min_since, self.own_done, self.trim_done = None, False, False
            self.govern()
        self.dark = self.is_dark()
        self.pal = palette(self.dark, self.cfg["colors"])
        self.rebuild_keys()
        self.refresh_tips()
        self.apply_theme()
        if self.proxy:
            self.proxy.configure(self.cfg)
        self.apply_scripts()
        if self.cfg["tab_icons"] and not old["tab_icons"]:
            for t in self.tabs:
                self.poll_icon(t)
            self.load_mark_icons()
        if not self.cfg["tabs"] and len(self.tabs) > 1:
            self.keep_only_current()
        if not self.cfg["tabs"] and self.split:
            self.split, self.slots = False, []
            self.apply_visibility()
        self.show_parts()
        if self.cfg["monitor"]:
            self.start_monitor()
        else:
            self.stop_monitor()
        self.sync_ui()
        for t in self.tabs:
            if not t.ready or t.view is None:
                continue
            if t.internal_page == "history":
                self.render_history_page(t)
            elif t.newtab:
                if self.cfg["newtab"]:
                    self.show_newtab(t)
                else:
                    t.view.LoadURL("about:blank")
                    t.newtab, t.internal_page = False, ""

    def relocate(self, dlg, what, chosen):

        try:
            return (self.relocate_data if what == "data" else self.relocate_web)(dlg, chosen)
        except OSError as err:
            wx.MessageBox('Could not change location:\n%s' % (err.strerror or err), "Lite", wx.ICON_WARNING, dlg)
            return False

    def choose(self, dlg, text, yes, no):

        box = wx.MessageDialog(dlg, text, "Lite", wx.YES_NO | wx.CANCEL | wx.ICON_QUESTION)
        box.SetYesNoCancelLabels(yes, no, 'Cancel')
        answer = box.ShowModal()
        box.Destroy()
        return {wx.ID_YES: "yes", wx.ID_NO: "no"}.get(answer, "")

    def relocate_data(self, dlg, chosen):

        old = APP
        new = HOME if chosen is None else pick_target(chosen, lambda f: bool(data_files(f)))
        if same_path(new, old):
            if same_path(locate_data()[0], old):
                wx.MessageBox('This is the current location.', "Lite", wx.ICON_INFORMATION, dlg)
                return False
            write_pointer(data=None if same_path(new, HOME) else str(new))
            dlg.say('The pending location change has been canceled.')
            return True
        problem = folder_problem(new, old)
        if problem:
            wx.MessageBox(problem, "Lite", wx.ICON_INFORMATION, dlg)
            return False
        have = [f.name for f in data_files(new)]
        if have:
            answer = self.choose(
                dlg, 'Folder %s already contains Lite data (%s).\n\n• Use data in that folder: Lite will load it next time. The current data remains at %s.\n• Overwrite: copy the current data to that folder. Files with matching names will be preserved as timestamped backups (for example, settings.json.bak-20261116-174000); existing backups will not be overwritten.'
                     % (new, ", ".join(have[:4]) + ("…" if len(have) > 4 else ""), old), 'Use data in that folder', 'Overwrite')
            if not answer:
                return False
            if answer == "yes":
                write_pointer(data=None if same_path(new, HOME) else str(new))
                wx.MessageBox('Restart Lite to use the data in %s.' % new, "Lite", wx.ICON_INFORMATION, dlg)
                return True
        elif wx.MessageBox('Move Lite data to:\n%s\n\nBookmarks, history, settings, and wallpaper will be copied there and removed from %s. The change takes effect immediately; no restart is required. Continue?' % (new, old),
                           "Lite", wx.YES_NO | wx.ICON_QUESTION, dlg) != wx.YES:
            return False
        if not self.flush_history():
            self.hist_told = True
            wx.MessageBox('Data was not moved because Lite could not save the latest browsing history to %s:\n%s\n\nIf the data were moved now, the older history file would be copied to the new location and the current file would be deleted, causing the latest entries to be lost. All data remains at %s. Free up disk space or check write permissions for this folder, then try again.'
                          % (old, self.hist_err, old), "Lite", wx.ICON_WARNING, dlg)
            return False
        try:
            count = move_data(old, new)
        except OSError as err:
            wx.MessageBox('Could not move data:\n%s\n\nThe data remains in %s.' % (err.strerror or err, old),
                          "Lite", wx.ICON_WARNING, dlg)
            return False
        use_data_dir(new)
        self.marks.path, self.hist.path, self.cfg.path = new / "bookmarks.json", new / "history.json", new / "settings.json"
        self.wall_cache = (None, "")
        dlg.say('Moved %d files to %s.' % (count, new), "good")
        return True

    def relocate_web(self, dlg, chosen):

        if sys.platform != "win32":
            return False
        current, default = web_root(), default_web_root()
        if current is None or default is None:
            return False
        pending_old = user_path(read_pointer().get("profile_from"))
        if pending_old is not None:
            wx.MessageBox('The previous website data is still present at:\n%s\n\nThe previous migration copied data to the new location but could not confirm that the old copy was removed. Close and restart Lite so it can retry cleanup before changing locations again.' % pending_old,
                          "Lite", wx.ICON_WARNING, dlg)
            return False
        new = default if chosen is None else pick_target(chosen, lambda f: (f / "EBWebView").is_dir())
        scheduled = not same_path(user_path(read_pointer().get("profile")) or default, current)
        if same_path(new, current):
            if not scheduled:
                wx.MessageBox('This is the current location.', "Lite", wx.ICON_INFORMATION, dlg)
                return False
            write_pointer(profile=None if is_default_web(current) else str(current), profile_from=None, profile_move_state=None)
            dlg.say('The website data migration has been canceled.')
            return True
        problem = folder_problem(new, current)
        if problem:
            wx.MessageBox(problem, "Lite", wx.ICON_INFORMATION, dlg)
            return False
        move = False
        if (new / "EBWebView").exists():
            ask = wx.MessageBox('Folder %s already contains website data (cookies, localStorage, etc.).\n\nUse that data the next time Lite starts? The current data will remain at %s.' % (new, current), "Lite", wx.YES_NO | wx.ICON_QUESTION, dlg)
            if ask != wx.YES:
                return False
        else:
            answer = self.choose(
                dlg, 'Change the website data location to:\n%s\n\n• Move existing data: preserve cookies, localStorage, and cache. The migration will run the next time Lite starts (a few seconds to several minutes for large profiles).\n• Start with an empty profile: do not migrate data. You will be signed out of websites; the old data remains at %s.' % (new, current),
                'Move existing data', 'Start with an empty profile')
            if not answer:
                return False
            move = answer == "yes"
        write_pointer(profile=None if is_default_web(new) else str(new), profile_from=str(current) if move else None,
                      profile_move_state="pending" if move else None)
        wx.MessageBox('Saved. Close and restart Lite to %s.' % (
            'move website data to the new location' if move else 'use the new website data location'),
            "Lite", wx.ICON_INFORMATION, dlg)
        return True


    def rebuild_keys(self):

        tabs = self.cfg["tabs"]
        self.keymap = {c: a for c, a in key_map(self.cfg["keys"]).items() if tabs or a not in TAB_ACTIONS}
        self.key_cfg = web_keys(self.keymap)

    def first_key(self, name):

        return next((c for c, a in self.keymap.items() if a == name), "")

    def accel(self, name):

        key = self.first_key(name)
        return "\t" + pretty(key) if key else ""

    def refresh_tips(self):

        for tool, text, name in ((self.back, 'Back', "back"), (self.fwd, 'Forward', "forward"),
                                 (self.star, 'Add / edit bookmark', "bookmark"),
                                 (self.split_btn, 'Split view', "split")):
            key = self.first_key(name)
            tool.SetToolTip(text + (" (%s)" % pretty(key) if key else ""))

    def run_action(self, name):

        tab = self.tabs[self.cur]
        if name == "pane" and not self.split:
            return False
        if name == "stop":
            if not tab.loading or self.web is None:
                return False
            self.web.Stop()
            self.load_done(tab)
            return True
        fn = self.handlers.get(name)
        if fn is None:
            return False
        fn()
        return True

    def shortcut(self, combo):

        name = self.keymap.get(combo)
        return bool(name) and self.run_action(name)

    def on_key(self, e):
        if self.url.HasFocus() and self.addr_key(e):
            return
        combo = combo_from_wx(e.GetKeyCode(), e.CmdDown(), e.ShiftDown(), e.AltDown())
        if not (combo and self.shortcut(combo)):
            e.Skip()

    def change_volume(self, delta):
        self.cfg["volume"] = max(0, min(100, self.cfg["volume"] + delta))
        self.quiet(self.cfg.save)
        self.apply_scripts()
        self.flash('Volume %d%%' % self.cfg["volume"])

    def toggle_mute(self):
        if self.cfg["volume"] > 0:
            self.saved_volume, self.cfg["volume"] = self.cfg["volume"], 0
        else:
            self.cfg["volume"] = self.saved_volume or 50
        self.quiet(self.cfg.save)
        self.apply_scripts()
        self.flash('Muted' if self.cfg["volume"] == 0 else 'Volume %d%%' % self.cfg["volume"])


    def mode_spec(self):
        return RES_MODES.get(self.cfg["res_mode"]) or RES_MODES[RES_DEFAULT]

    def window_level(self):

        if self.IsIconized():
            return 2
        if sys.platform == "win32" and wx.GetActiveWindow() is None:
            return 1
        return 0

    def res_status(self):

        asleep = sum(1 for t in self.tabs if t.view is None and (t.url or t.internal_page))
        return 'Mode: %s%s' % (self.mode_spec()["label"], ' · %d sleeping tabs' % asleep if asleep else "")

    def resource_tick(self):

        try:
            now, level = time.time(), self.window_level()
            self.heartbeat(now, level)
            if now - self.last_policy >= POLICY_EVERY - 1:
                self.last_policy = now
                self.sleep_pass(now)
            if level != self.level or (level and self.governed):
                self.govern(level)
            self.maintain(now, level)
        except RuntimeError:
            pass


    def sleep_pass(self, now):

        shown = self.visible()
        for tab in self.tabs:
            if tab.probing and now - tab.probe_at > PROBE_TIMEOUT:
                tab.probing, tab.force, tab.snooze = False, False, now + BUSY_RECHECK
        facts = [TabFact(t.uid, now - t.last, t.view is not None and t.ready, t in shown, t.keep_awake,
                         t.url.startswith(WEB) and is_live_host(host_name(t.url)),
                         t.loading or t.probing or now < t.snooze or now - t.media_at < MEDIA_HOLD)
                 for t in self.tabs]
        for uid in sleep_plan(facts, self.cfg["res_mode"], memory_load()):
            tab = next((t for t in self.tabs if t.uid == uid), None)
            if tab is not None and tab.view is not None:
                self.probe_tab(tab, now)

    def probe_tab(self, tab, now):
        tab.probing, tab.probe_at = True, now
        try:
            tab.view.RunScriptAsync(sleep_probe(tab.uid))
        except Exception:
            tab.probing = False

    def on_probe(self, d, sender):

        tab = next((t for t in self.tabs if t.uid == d.get("tab")), None)
        if tab is None or (sender is not None and sender is not tab):
            return
        kind = d.get("k")
        if kind == "pong":
            if d.get("n") == tab.ping_n:
                tab.ping_open, tab.misses, self.beat_ok = False, 0, True
                if tab.hung:
                    tab.hung = False
                    self.sync_ui()
        elif kind == "media":
            self.media_votes[tab.uid] = bool(d.get("playing"))
        elif kind == "probe":
            self.sleep_verdict(tab, d)

    def sleep_verdict(self, tab, d):

        if not tab.probing:
            return
        now, force = time.time(), tab.force
        tab.probing = tab.force = False
        if tab.view is None or tab in self.visible():
            return
        if force:
            self.sleep_tab(tab, d)
            return
        if tab.keep_awake:
            return
        if d.get("busy") or now - tab.media_at < MEDIA_HOLD:
            tab.snooze = now + BUSY_RECHECK
            return
        load = memory_load()
        if d.get("notify") and self.mode_spec()["protect_live"] and not (load is not None and load >= SLEEP_CRITICAL_LOAD):
            tab.snooze = now + 10 * BUSY_RECHECK
            return
        if now - tab.last >= SLEEP_MIN_IDLE:
            self.sleep_tab(tab, d)

    def sleep_tab(self, tab, info=None):

        if tab in self.visible() or tab.view is None:
            return False
        url = tab.url
        try:
            url = tab.view.GetCurrentURL() if tab.ready else tab.url
        except Exception:
            pass
        if url.startswith(WEB):
            tab.url = url
        tab.scroll = None
        if isinstance(info, dict):
            try:
                x, y = max(0, int(info.get("x") or 0)), max(0, int(info.get("y") or 0))
                tab.scroll = (x, y) if x or y else None
            except (TypeError, ValueError, OverflowError):
                pass
        tab.sleeps += 1
        self.destroy_view(tab)
        self.tabbar.Refresh()
        return True

    def sleep_now(self, tab):

        if tab.view is None or tab in self.visible():
            return
        tab.force = True
        self.probe_tab(tab, time.time())
        if tab.probing:
            wx.CallLater(3000, self.force_sleep_fallback, tab)
        else:
            tab.force = False
            self.sleep_tab(tab)

    def force_sleep_fallback(self, tab):
        if tab.force and tab.probing and tab in self.tabs:
            tab.probing = tab.force = False
            self.sleep_tab(tab)

    def toggle_keep(self, tab):
        tab.keep_awake = not tab.keep_awake
        self.flash('This tab will not be put to sleep' if tab.keep_awake else 'This tab may be put to sleep')


    def start_fallback(self, tab, view, tries):

        try:
            if tab.view is not view or tab.ready:
                return
            if tab.events == 0 and tries < 4:
                wx.CallLater(1000, self.start_fallback, tab, view, tries + 1)
                return
            self.start_tab(tab)
        except RuntimeError:
            pass

    def check_wake(self, tab, view):

        try:
            if tab.view is not view or not tab.waking or tab not in self.tabs:
                return
            if tab.revives >= 2:
                tab.waking = False
                self.issues.append('%s  %s  WebView could not load the page after multiple attempts' % (time.strftime("%H:%M:%S"), tab.url[:120]))
                self.flash('The tab could not be opened. Try restarting it (right-click the tab).')
                return
            self.issues.append('%s  %s  WebView did not respond while opening the tab; rebuilding it' % (time.strftime("%H:%M:%S"), tab.url[:120]))
            self.rebuild_view(tab)
        except RuntimeError:
            pass

    def rebuild_view(self, tab, count=True):

        url = ""
        try:
            if tab.view is not None and tab.ready:
                url = tab.view.GetCurrentURL()
        except Exception:
            pass
        if url.startswith(WEB):
            tab.url = url
        if count:
            tab.revives += 1
        shown = tab in self.visible()
        self.destroy_view(tab)
        tab.loading, tab.progress, tab.hung, tab.misses, tab.ping_open, tab.waking = False, 0.0, False, 0, False, False
        if shown:
            self.apply_visibility()
            if tab is self.tabs[self.cur] and tab.view is not None:
                wx.CallAfter(tab.view.SetFocus)
        self.sync_ui()

    def reload_tab(self, tab):
        if tab is self.tabs[self.cur]:
            self.reload()
        elif tab.view is not None and tab.ready:
            tab.view.Reload()

    def restart_tab(self, tab=None):

        tab = tab or self.tabs[self.cur]
        if tab.view is None:
            self.flash('This tab is asleep and will be recreated when selected')
            return
        self.rebuild_view(tab, count=False)
        self.flash('Tab restarted')

    def watch_reload(self, tab):

        wx.CallLater(RELOAD_WATCH_MS, self.reload_check, tab, tab.view, tab.nav_seq, 1)

    def reload_check(self, tab, view, seq, stage):
        try:
            if view is None or tab.view is not view or tab.nav_seq != seq:
                return
            if stage == 1:
                tab.ping_n += 1
                tab.ping_open = True
                view.RunScriptAsync(ping_script(tab.uid, tab.ping_n))
                wx.CallLater(RELOAD_WATCH_MS, self.reload_check, tab, view, seq, 2)
            elif tab.ping_open and self.beat_ok:
                self.issues.append('%s  %s  reload failed; tab restarted' % (time.strftime("%H:%M:%S"), tab.url[:120]))
                self.rebuild_view(tab, count=False)
                self.flash('Unresponsive tab restarted')
        except RuntimeError:
            pass
        except Exception:
            pass

    def heartbeat(self, now, level):

        for tab in self.visible():
            if level != 0 or tab.view is None or not tab.ready or tab.loading or not tab.url.startswith(WEB):
                tab.ping_open, tab.misses = False, 0
                continue
            if tab.ping_open:
                tab.misses += 1
            if self.beat_ok and tab.misses >= HEARTBEAT_MISS:
                if not tab.hung:
                    tab.hung = True
                    self.sync_ui()
                tab.autos = [t for t in tab.autos if now - t < 600]
                if tab.misses >= HUNG_REBUILD and len(tab.autos) < 2:
                    tab.autos.append(now)
                    self.issues.append('%s  %s  page was unresponsive for more than %d seconds; tab restarted' % (
                        time.strftime("%H:%M:%S"), tab.url[:120], tab.misses * RES_TICK_MS // 1000))
                    self.rebuild_view(tab)
                    continue
            tab.ping_n += 1
            tab.ping_open = True
            try:
                tab.view.RunScriptAsync(ping_script(tab.uid, tab.ping_n))
            except Exception:
                tab.ping_open = False

    def tab_menu(self, i):

        if not 0 <= i < len(self.tabs):
            return
        tab = self.tabs[i]
        self.actions = {}
        menu = wx.Menu()
        self.add(menu, 'Reload tab', lambda: self.reload_tab(tab))
        self.add(menu, 'Restart tab (if the page is unresponsive)' + self.accel("restart_tab"), lambda: self.restart_tab(tab))
        menu.AppendSeparator()
        sleep = self.add(menu, 'Put tab to sleep now', lambda: self.sleep_now(tab))
        sleep.Enable(tab.view is not None and tab not in self.visible())
        keep = wx.MenuItem(menu, wx.ID_ANY, 'Never put this tab to sleep', kind=wx.ITEM_CHECK)
        menu.Append(keep)
        keep.Check(tab.keep_awake)
        self.actions[keep.GetId()] = lambda: self.toggle_keep(tab)
        if self.cfg["tabs"]:
            menu.AppendSeparator()
            self.add(menu, 'Close tab', lambda: self.close_tab(self.tabs.index(tab)) if tab in self.tabs else None)
        self.tabbar.PopupMenu(menu)
        menu.Destroy()


    def on_activate(self, e):
        e.Skip()
        if e.GetActive():
            self.mon_pause = False
            self.govern()
        else:
            self.govern_soon()

    def on_iconize(self, e):
        self.addr_list.hide()
        self.mon_pause = e.IsIconized()
        if e.IsIconized():
            self.govern_soon(500)
        else:
            self.govern()
        e.Skip()

    def govern_soon(self, delay=1500):

        if self.govern_job is not None:
            self.govern_job.Stop()
        self.govern_job = wx.CallLater(delay, self.govern)

    def govern(self, level=None):

        if sys.platform != "win32" or self.governor is None:
            return
        try:
            level = self.window_level() if level is None else level
        except RuntimeError:
            return
        self.level = level
        spec = self.mode_spec()["levels"][level - 1] if level else None
        if not spec:
            self.media_tokens["govern"] += 1
            if self.governed:
                self.governed = False
                self.govern_run(None)
            return
        self.governed = True
        if "prio" in spec or "eco" in spec:
            self.govern_run({k: v for k, v in spec.items() if k not in ("prio", "eco")})
            self.ask_media(lambda playing: self.govern_run({k: v for k, v in spec.items() if not (playing and k in ("prio", "eco"))}), level)
        else:
            self.govern_run(dict(spec))

    def govern_run(self, want):
        if self.govern_busy:
            self.govern_next = (want,)
            return
        self.govern_busy = True
        threading.Thread(target=self.govern_worker, args=(want,), name="Lite-governor", daemon=True).start()

    def govern_worker(self, want):
        try:
            self.governor.apply(want)
        except Exception:
            pass
        try:
            wx.CallAfter(self.govern_done)
        except RuntimeError:
            pass

    def govern_done(self):
        self.govern_busy = False
        queued, self.govern_next = self.govern_next, None
        if queued is not None:
            self.govern_run(queued[0])

    def ask_media(self, done, level, key="govern"):

        self.media_tokens[key] += 1
        token = self.media_tokens[key]
        self.media_votes = {}
        uids = []
        for tab in self.tabs:
            if tab.view is not None and tab.ready:
                uids.append(tab.uid)
                try:
                    tab.view.RunScriptAsync(media_probe(tab.uid))
                except Exception:
                    self.media_votes[tab.uid] = True
        wx.CallLater(MEDIA_WAIT_MS, self.media_decide, key, token, level, uids, done)

    def media_decide(self, key, token, level, uids, done):
        try:
            if token != self.media_tokens[key] or self.window_level() != level:
                return
            now = time.time()
            reported = any(now - tab.media_at < MEDIA_HOLD for tab in self.tabs)
            done(reported or any(self.media_votes.get(uid, True) for uid in uids))
        except RuntimeError:
            pass


    def maintain(self, now, level):

        if level != 2:
            self.min_since, self.own_done, self.trim_done = None, False, False
            return
        if self.min_since is None:
            self.min_since = now
        away, spec = now - self.min_since, self.mode_spec()
        if spec["own_after"] and away >= spec["own_after"] and not self.own_done:
            self.own_done = True
            clear_python_memory()
            if sys.platform == "win32":
                threading.Thread(target=empty_working_set, args=(os.getpid(),), name="Lite-trim-self", daemon=True).start()
        if spec["trim_after"] and away >= spec["trim_after"] and not self.trim_done and sys.platform == "win32":
            load = memory_load()
            if load is None or load >= spec["trim_load"]:
                self.trim_done = True
                self.ask_media(self.trim_webview, 2, "trim")

    def trim_webview(self, playing):
        if playing:
            self.trim_done = False
            return
        threading.Thread(target=self.trim_worker, name="Lite-trim", daemon=True).start()

    def trim_worker(self):
        try:
            trim_tree(os.getpid())
        except Exception:
            pass


    def request_tab_usage(self, tab, token):

        wd = self.webdata
        if wd is None:
            wx.CallAfter(self.tabbar.resource_ready, tab.uid, token,
                         'Per-tab metrics require full management, which is currently disabled because it opens a local debugging port.\nTo enable it, turn on “Allow full management” in Settings > Privacy (read the warning carefully), then restart Lite.')
            return
        uid, url, title = tab.uid, tab.url, tab.title

        def worker():
            try:
                first = wd.tab_metrics(uid, url, title)
                if first is None:
                    message = 'Could not retrieve metrics for this tab.\nThe page may still be loading, or WebView2 may not have emitted the measurement marker.'
                else:
                    started = time.perf_counter()
                    time.sleep(TAB_METRIC_WINDOW)
                    second = wd.tab_metrics(uid, url, title)
                    elapsed = max(time.perf_counter() - started, 0.001)
                    if second is None:
                        message = 'The tab navigated or closed during measurement.\nHover again to collect new metrics.'
                    else:
                        task_a, task_b = first.get("task"), second.get("task")
                        cpu = None
                        if isinstance(task_a, (int, float)) and isinstance(task_b, (int, float)):
                            cpu = min(100.0, max(0.0, task_b - task_a) / elapsed * 100.0)
                        heap, heap_total = second.get("heap"), second.get("heap_total")
                        ram = fmt_size(heap) if isinstance(heap, (int, float)) else 'not supported'
                        if isinstance(heap_total, (int, float)):
                            ram += " / %s" % fmt_size(heap_total)
                        nodes = second.get("nodes")
                        docs = second.get("documents")
                        cpu_text = "—" if cpu is None else "%.1f%%" % cpu
                        node_text = '%s DOM nodes · %s documents' % (
                            "%s" % int(nodes) if isinstance(nodes, (int, float)) else "—",
                            "%s" % int(docs) if isinstance(docs, (int, float)) else "—")
                        message = '%s\nPage CPU: %s (estimated, one core)\nJS memory: %s\nDOM: %s\n\nThese are per-page metrics. JS memory is not the total process or GPU memory.' % (
                                      short(title or url or "Tab", 52), cpu_text, ram, node_text)
            except Exception as err:
                message = 'Could not measure tab resources: %s' % short(err, 120)
            wx.CallAfter(self.tabbar.resource_ready, uid, token, message)

        threading.Thread(target=worker, name="Lite-tab-metrics", daemon=True).start()


    def start_monitor(self):
        if sys.platform != "win32":
            self.strip.set_text('The resource monitor is available only on Windows')
            return
        if self.mon_stop is not None and not self.mon_stop.is_set():
            return
        self.mon_stop = threading.Event()
        threading.Thread(target=self.monitor_loop, args=(self.mon_stop,), daemon=True).start()

    def stop_monitor(self):
        if self.mon_stop is not None:
            self.mon_stop.set()

    def monitor_loop(self, stop):
        try:
            mon = Monitor(os.getpid())
        except Exception as err:
            wx.CallAfter(self.strip.set_text, 'Could not measure resources: %s' % err)
            return
        failed = False
        while not stop.wait(MONITOR_EVERY):
            if self.mon_pause:
                continue
            try:
                stats = mon.sample()
            except Exception as err:
                if not failed:
                    failed = True
                    wx.CallAfter(self.strip.set_text, 'Could not measure resources: %s' % err)
                continue
            failed = False
            wx.CallAfter(self.show_stats, stats)
        mon.close()

    def show_stats(self, stats):
        if self.cfg["monitor"] and not self.speed_running:
            self.strip.set_text(fmt_stats(stats, len(self.tabs) if self.cfg["tabs"] else None, self.res_status()))

    def toggle_monitor(self):
        self.cfg["monitor"] = not self.cfg["monitor"]
        self.quiet(self.cfg.save)
        self.show_parts()
        if self.cfg["monitor"]:
            self.start_monitor()
        else:
            self.stop_monitor()
        self.flash('Resource monitor: %s' % ('enabled' if self.cfg["monitor"] else 'disabled'))

    def run_speed_test(self):
        if self.speed_running:
            return
        ask = wx.MessageBox('The network speed test will download up to approximately 25 MB and upload approximately 8 MB to Cloudflare’s test server. Continue?', "Lite", wx.YES_NO | wx.ICON_QUESTION, self)
        if ask != wx.YES:
            return
        self.speed_running = True
        self.strip.set_text('Testing network speed…')
        threading.Thread(target=self.speed_worker, daemon=True).start()

    def speed_worker(self):
        try:
            result = speed_test()
        except Exception as err:
            result = {"error": str(err)}
        wx.CallAfter(self.speed_done, result)

    def speed_done(self, result):
        self.speed_running = False
        wx.MessageBox(format_speed(result), 'Lite — Network Speed', wx.ICON_INFORMATION, self)

    def check_cpu(self):

        if sys.platform != "win32":
            wx.MessageBox('This feature is available only on Windows.', "Lite", wx.ICON_INFORMATION, self)
            return
        self.probing, self.probe_text = True, ""
        try:
            self.web.RunScriptAsync(PROBE_JS)
        except Exception:
            self.probing = False
        self.SetTitle('Lite — Measuring CPU (5 seconds)…')
        threading.Thread(target=self.measure, daemon=True).start()

    def measure(self):
        try:
            text = sample_cpu(os.getpid())
        except Exception as err:
            text = 'Measurement failed: %s' % err
        wx.CallAfter(self.show_cpu, text)

    def show_cpu(self, text):
        self.sync_ui()
        try:
            d = script_json(self.probe_text)
            text += ('\n\nPage: %s · Lite script: %s · VP9 hidden: %s · video %s · speed %sx · dropped frames %s/%s' % (
                d.get("host"), 'yes' if d.get("lite") else 'NO', 'yes' if d.get("vp9") is False else 'no',
                d.get("res") or "-", d.get("rate"), d.get("dropped"), d.get("total")))
        except (ValueError, AttributeError):
            pass
        path = APP / "cpu-report.txt"
        self.quiet(lambda: (APP.mkdir(parents=True, exist_ok=True), path.write_text(text, encoding="utf-8")))
        wx.MessageBox('%s\n\n(Saved to %s)' % (text, path), "Lite — CPU", wx.ICON_INFORMATION, self)

    def show_network_issues(self):

        lines = list(self.issues) + (list(self.proxy.errors) if self.proxy else [])
        path = APP / "network-report.txt"
        self.quiet(lambda: (APP.mkdir(parents=True, exist_ok=True), path.write_text("\n".join(lines), encoding="utf-8")))
        text = "\n".join(lines[-20:]) or 'No connection errors have been recorded.'
        wx.MessageBox('%s\n\n(Saved to %s)' % (text, path), 'Lite — Connection Errors', wx.ICON_INFORMATION, self)


    def close_history(self, can_veto=True):

        while not self.flush_history():
            if can_veto:
                box = wx.MessageDialog(self, 'Lite could not save browsing history:\n%s\n\nThe new history entries are not yet on disk and will be lost if you exit now.' % self.hist_err, "Lite", wx.YES_NO | wx.CANCEL | wx.ICON_WARNING)
                box.SetYesNoCancelLabels('Retry', 'Exit anyway', 'Stay in Lite')
                answer = box.ShowModal()
                box.Destroy()
                if answer == wx.ID_YES:
                    continue
                if answer != wx.ID_NO:
                    return False
            log_error('Exit Lite without saving browsing history: %s' % self.hist_err)
            return True
        return True

    def on_close(self, e):
        if not self.exit_ok:
            if self.exit_busy:
                if e.CanVeto():
                    e.Veto()
                return
            self.exit_busy = True
            try:
                self.stop_monitor()
                allowed = self.exit_clear(e.CanVeto())
            except Exception as err:
                sys.excepthook(*sys.exc_info())
                note_clear('Unexpected error while clearing data on exit (%s: %s).' % (type(err).__name__, err), None, "exit")
                allowed = True
            finally:
                self.exit_busy = False
            if not allowed:
                e.Veto()
                if self.cfg["monitor"]:
                    self.start_monitor()
                return
            self.exit_ok = True
        if self.exit_busy:
            if e.CanVeto():
                e.Veto()
            return
        self.exit_busy = True
        try:
            closing = self.close_history(e.CanVeto())
        except Exception:
            sys.excepthook(*sys.exc_info())
            closing = True
        finally:
            self.exit_busy = False
        if not closing:
            self.exit_ok = False
            e.Veto()
            if self.cfg["monitor"]:
                self.start_monitor()
            return
        if self.proxy:
            self.proxy.close()
        FAVICON_POOL.close()
        if self.hist_job is not None:
            self.hist_job.Stop()
            self.hist_job = None
        if self.govern_job is not None:
            self.govern_job.Stop()
        self.timer.Stop()
        self.prog_timer.Stop()
        e.Skip()


# ======================================================================================================================
# 16. APPLICATION STARTUP

# ======================================================================================================================

def log_errors():

    def hook(kind, value, tb):
        import traceback
        append_error_log("".join(traceback.format_exception(kind, value, tb)))
    sys.excepthook = hook
    if hasattr(threading, "excepthook"):
        def thread_hook(args):
            name = getattr(args.thread, "name", 'background thread')
            import traceback
            append_error_log('Unhandled exception in %s:\n%s' % (
                name, "".join(traceback.format_exception(args.exc_type, args.exc_value, args.exc_traceback))))
        threading.excepthook = thread_hook


def single_instance():

    import hashlib
    try:
        name = "Lite-%s" % hashlib.sha1(norm(APP).encode("utf-8", "replace")).hexdigest()[:16]
        checker = wx.SingleInstanceChecker(name)
        return checker, bool(checker.IsAnotherRunning())
    except Exception:
        return None, False


def main():
    if "--where" in sys.argv[1:]:
        app = wx.App()
        app.SetAppName("Lite")
        print_locations()
        return
    problem = ensure_data_dir()
    log_errors()
    app = wx.App()
    app.SetAppName("Lite")
    wx.Log.SetLogLevel(wx.LOG_Error)
    if problem:
        wx.MessageBox(problem, "Lite", wx.ICON_WARNING)
    _lock, running = single_instance()
    if running:
        wx.MessageBox('Lite is already running with this data folder:\n%s\n\nTwo Lite windows using the same data folder can overwrite each other’s bookmarks, history, and settings. Use the existing window.' % APP, "Lite", wx.ICON_INFORMATION)
        return
    win = sys.platform == "win32"
    if win and not wx.html2.WebView.IsBackendAvailable(wx.html2.WebViewBackendEdge):
        wx.MessageBox(
            'Lite requires the free Microsoft Edge WebView2 Runtime and wxPython 4.2 or later.\nDownload the runtime at: developer.microsoft.com/microsoft-edge/webview2',
            "Lite",
            wx.ICON_ERROR,
        )
        return
    if win:
        try:
            note = apply_profile_location()
        except Exception as err:
            note = 'Could not apply the website data location (%s: %s).' % (type(err).__name__, err)
        if note:
            wx.MessageBox(note, "Lite", wx.ICON_WARNING)
    cfg = Settings(APP / "settings.json")
    raw = load_json(APP / "settings.json", {})
    if win and isinstance(raw, dict) and raw.get("gpu") in ("low", "high"):
        try:
            reset_gpu_pref()
            cfg.save()
        except Exception:
            pass
    notes, alert = [], False
    prior = last_clear_problem() if win else None

    if win and cfg["clear_exit"] and not cfg["keep_sites"] and not cfg.keep_dropped:
        problem, left = "", []
        try:
            profile = profile_dir()
            if profile:
                left = wipe_profile(profile)[1]
        except Exception as err:
            problem = 'Lite could not clear website data at startup (%s: %s).' % (type(err).__name__, err)
        if left:
            problem = ('Lite could not clear all website data in the WebView2 profile: %d items remain (%s). Another program may be locking the files.' % (len(left), ", ".join(left[:5]) + (", …" if len(left) > 5 else "")))
        note_clear(problem, {"failed": left}, "startup")
        prior = None
        if problem:
            notes.append(problem + ' Cookies and website data remain on this device.')
            alert = True
    if prior:
        notes.append('During the previous shutdown (%s), Lite could not clear all cookies and website data: %s.' % (prior.get("time") or "?", prior["text"]))
        note_clear("")
        alert = True
    if win and cfg.webdata_reset:
        try:
            cfg.save()
        except Exception:
            pass
        notes.append('For improved security, Lite has disabled “Allow full management”.\n\nThis mode opens a debugging port on 127.0.0.1 that any program on the computer can use to access cookies. Starting with this version, Lite opens the port only after you enable and confirm the setting.\n\nTo inspect or edit HttpOnly cookies, data for all sites, or per-tab metrics, enable it again in Settings > Privacy.')
    if win and cfg.keep_dropped:
        try:
            cfg.save()
        except Exception:
            pass
        text = ('Lite removed %s from the keep list.\n\nThis is a public suffix: each subdomain (such as alice.github.io and bob.github.io) is a separate site, so one entry cannot preserve the entire group. The previous version treated them as one site and may have retained data for sites you did not intend to keep.\n\nData for these subdomains will no longer be preserved when Lite clears data automatically or when you clear browsing data. To keep a site, add that specific site under Cookies and site data (Ctrl+Shift+Delete) > Add site to keep.' % ", ".join(cfg.keep_dropped))
        if cfg["clear_exit"] and not cfg["keep_sites"]:
            text += ('\n\nThe keep list is empty. Lite has skipped startup cleanup this time so you can add sites to the list again. All data will be cleared on shutdown or the next startup.')
        notes.append(text)
        alert = True
    if win:
        level, why = exit_clear_status(cfg["clear_exit"], len(cfg["keep_sites"]), cfg["webdata"])
        if level == "block":
            notes.append('“Clear data when Lite closes” currently clears NOTHING: %s\n\nEnable “Allow full management” or remove the keep list in Settings > Privacy.' % why)
            alert = True
    if notes:
        wx.MessageBox("\n\n".join(notes), "Lite", wx.ICON_WARNING if alert else wx.ICON_INFORMATION)
    debug = bool(win and cfg["webdata"])
    proxy, port = None, 0
    if win and (cfg["adblock"] or cfg["secure_dns"]):
        p = AdProxy()
        p.configure(cfg)
        if p.start():
            proxy, port = p, p.port
        else:
            why = p.start_error or 'timed out or could not obtain the port'
            wx.MessageBox(
                'Lite could not start the local network proxy (%s).\n\nAd blocking and Secure DNS will be unavailable in this session. Check your firewall or security software and the error log, then restart Lite.' % why,
                'Lite — Network Warning', wx.ICON_WARNING)
    if win:
        inherited = os.environ.get(ARGS_ENV, "")
        value = merge_browser_args(inherited, webview_args(cfg, port, debug))
        if value != inherited:
            if value:
                os.environ[ARGS_ENV] = value
            else:
                os.environ.pop(ARGS_ENV, None)
    Lite(sys.argv[1] if len(sys.argv) > 1 else "", cfg, proxy, debug).Show()
    if win and WEB_SOURCE == "custom":
        wx.CallLater(15000, check_profile_location)
    app.MainLoop()


# ======================================================================================================================

# Bundled Public Suffix List used by site_of in Section 7.


# ======================================================================================================================


PSL_SOURCE = 'publicsuffix.org, version 2026-11-19_08-30-20_UTC (f779645), imported into Lite on 2026-11-19'
PSL_COUNT = 10467
PSL_DATA = """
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
bzj88AMOP/yIww8bOfxfsuznRqb7/DnTfW5mus9/xXSfP2a6z+1M9/kzpvv8AdN9bmW6zzdM9/kDpvv8EdN9bmS6zy3T6iZlRcyfy1G2TKfvtSf1z7Qn
9SbtSf1j7Un9I+1JvU17Um/XntQbtSf1Fu3JSiNtbZo1uhmnvtee/N956LCpww8/7vDDjzr8sK3DD9s7/LCxww9bOvyw0uGHjR1+2Nzhhw0dftg8Jf18
L/M62ma22rCX2Vy4LVEWufbHe5nVWK+5d9teZpX0BRdv3Mus0C5w88peZnOzvaNd5uwNe5nXdG84/PDvOPzwf+Lww0YOP/ycww+bOfzwrzj88GMOP2zn
8MPPOPzwAw4/bOXwwxsOP/yAww8/4vDDRg7f3sWf/6qLP3/cxZ/bu/jzZ138+YMu/tzaxZ9vuvjzB138+aMu/tzYxZ+bu/jXv+riXz/u4l/bu/jXz7r4
1w+6+NfWLv71pot//aCLf/2oi39t7OJf/6cV5PdmBvn9rxjk948Z5PfWrvn9pmt+/6BrFmgD2753pCu9+HtjL/7+P/XifzcLH/FR58+yXIkbCB4rVMti
x0qE2Mhxje6VfePWOPrY1NaIPyJeMLZ9TT8xuFwlnNparhJHZpYrlKGF5WrHbO+OH3bChqZfJ5mYX27qnB8w4ZJx5ioHboiwwFGvYm2nXGS8ReIZ172i
mrPcK8oJvy2Txcz2oh5b2/wnLf2ufVfCZ9z1rvlfkbww5h3xCzFmFroL29LYDGXjurAS6e26sBI3WBe2F+t9hGhIrtK9GJXrceYDZ4U+HjvrhJPhs04c
jqA1ymAQrTfZ9oZap4xHwLam/BedefgXnXn4YWcetnbm4SededjcmYdtnXlY7czD5s48/KAzD5s68/CTGWbxMsum+WU5Zjy7LNO8nFuWyafM+IrqNSsu
x5gx1kuyOVu9JJ0w1Qu6mKVeVntrZdfoZsz0kjJgpU39FjPSvzx0ehkzZqSfHFy+JJ8y0g8PLtdiLM5oWw4u18jmbLfp4PI1Xcx2Lxtpa9Os0c3Y7m3T
/f/AQ4dNHX74cYcfftThh20dftje4YeNHX7Y0uGHlQ4/bOzww+YOP2zo8MMW+XlRXl+dkRZjbGGmxYjxfLSlNG+op8z5sz3sSoRF1tywx1yhmjPmlj3m
S7KYLV+1zsY2WSEL9IUrVDPOfdew/54bD/+WGw/vufHwI248bOHGw0+58bCJwQ6bGeywjcEOGxjs8JrBDtsY7LCVdQ7vWefwY9b5/Les8/medT5/xDqf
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
1Ibpdvk/eNhvsg==
"""
# >>> PSL_DATA


if __name__ == "__main__":
    main()

