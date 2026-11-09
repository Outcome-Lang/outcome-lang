"""Spoltify's Spotify Web API adapter. One request on stdin, one JSON reply.

No third-party Python packages. Tokens and the Soloist key stay in a Windows
DPAPI envelope; neither the OL state nor the web view receives credentials.
"""
from __future__ import annotations

import base64
import ctypes
import hashlib
import http.server
import json
import os
from pathlib import Path
import re
import secrets
import sys
import time
import urllib.error
import urllib.parse
import urllib.request
import webbrowser

API = "https://api.spotify.com/v1"
TOKEN = "https://accounts.spotify.com/api/token"
REDIRECT = "http://127.0.0.1:18743/callback"
SCOPES = " ".join(("user-library-read", "user-library-modify", "playlist-read-private",
                   "playlist-read-collaborative", "playlist-modify-public",
                   "playlist-modify-private", "user-read-playback-state",
                   "user-modify-playback-state", "user-read-recently-played",
                   "user-follow-read"))
PAGE_SIZE = 50
MAX_RESPONSE = 2 * 1024 * 1024


class BridgeError(Exception):
    pass


def data_dir():
    override = os.environ.get("SPOLTIFY_DATA") or os.environ.get("CADENCE_DATA")
    if override:
        return Path(override)
    root = Path(os.environ.get("LOCALAPPDATA", Path.home()))
    current, legacy = root / "Spoltify", root / "Cadence"
    # Reuse the existing profile in place: tokens, UI state and Soloist's
    # paired session must survive a display-name change without copying keys.
    return legacy if not current.exists() and legacy.is_dir() else current


def protect(data: bytes, decrypt=False) -> bytes:
    if os.name != "nt":
        raise BridgeError("Credential storage currently requires Windows DPAPI.")
    from ctypes import wintypes

    class Blob(ctypes.Structure):
        _fields_ = [("size", wintypes.DWORD), ("data", ctypes.POINTER(ctypes.c_byte))]

    buf = ctypes.create_string_buffer(data)
    source = Blob(len(data), ctypes.cast(buf, ctypes.POINTER(ctypes.c_byte)))
    result = Blob()
    dll = ctypes.WinDLL("crypt32", use_last_error=True)
    fn = dll.CryptUnprotectData if decrypt else dll.CryptProtectData
    fn.argtypes = [ctypes.POINTER(Blob), ctypes.c_void_p, ctypes.c_void_p,
                   ctypes.c_void_p, ctypes.c_void_p, wintypes.DWORD, ctypes.POINTER(Blob)]
    fn.restype = wintypes.BOOL
    if not fn(ctypes.byref(source), None, None, None, None, 1, ctypes.byref(result)):
        raise BridgeError("Windows could not unlock the credentials. Sign in again with this Windows account.")
    try:
        return ctypes.string_at(result.data, result.size)
    finally:
        kernel = ctypes.WinDLL("kernel32", use_last_error=True)
        kernel.LocalFree.argtypes = [ctypes.c_void_p]
        kernel.LocalFree(ctypes.cast(result.data, ctypes.c_void_p))


def load_config():
    path = data_dir() / "credentials.bin"
    if not path.exists():
        return {}
    return json.loads(protect(path.read_bytes(), decrypt=True))


def save_config(config):
    directory = data_dir()
    directory.mkdir(parents=True, exist_ok=True)
    path = directory / "credentials.bin"
    temp = directory / ("credentials." + secrets.token_hex(8) + ".tmp")
    try:
        temp.write_bytes(protect(json.dumps(config).encode("utf-8")))
        os.replace(temp, path)
    finally:
        temp.unlink(missing_ok=True)


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None


def request_json(url, method="GET", body=None, headers=None, form=False):
    headers = dict(headers or {})
    if body is not None:
        if form:
            body = urllib.parse.urlencode(body).encode("ascii")
            headers["Content-Type"] = "application/x-www-form-urlencoded"
        else:
            body = json.dumps(body).encode("utf-8")
            headers["Content-Type"] = "application/json"
    req = urllib.request.Request(url, data=body, headers=headers, method=method)
    try:
        with urllib.request.build_opener(NoRedirect()).open(req, timeout=20) as response:
            raw = response.read(MAX_RESPONSE + 1)
            if len(raw) > MAX_RESPONSE:
                raise BridgeError("Spotify returned too much data. Try a smaller page.")
            return json.loads(raw) if raw else {}
    except urllib.error.HTTPError as error:
        if error.code == 429:
            wait = min(86400, max(1, int(error.headers.get("Retry-After", "30"))))
            data_dir().mkdir(parents=True, exist_ok=True)
            (data_dir() / "retry-after").write_text(str(time.time() + wait))
            raise BridgeError(f"Spotify rate limit reached. Try again in {wait} seconds.") from None
        raise
    except (urllib.error.URLError, TimeoutError):
        raise BridgeError("Cannot reach Spotify. Check your connection and try again.") from None


def store_tokens(config, tokens):
    if not isinstance(tokens.get("access_token"), str):
        raise BridgeError("Spotify did not return an access token. Sign in again.")
    config["access_token"] = tokens["access_token"]
    config["expires_at"] = time.time() + int(tokens.get("expires_in", 3600)) - 60
    if tokens.get("refresh_token"):
        config["refresh_token"] = tokens["refresh_token"]
    save_config(config)


def login(client_id):
    if not re.fullmatch(r"[a-fA-F0-9]{32}", client_id):
        raise BridgeError("Enter the 32-character Client ID from your Spotify developer app.")
    verifier = secrets.token_urlsafe(64)
    challenge = base64.urlsafe_b64encode(hashlib.sha256(verifier.encode()).digest()).rstrip(b"=").decode()
    state = secrets.token_urlsafe(32)
    result = {}

    class Callback(http.server.BaseHTTPRequestHandler):
        def log_message(self, *args):
            pass  # Authorization codes must never appear in logs.

        def do_GET(self):
            url = urllib.parse.urlsplit(self.path)
            query = urllib.parse.parse_qs(url.query)
            valid = (url.path == "/callback" and self.headers.get("Host") == "127.0.0.1:18743"
                     and secrets.compare_digest(query.get("state", [""])[0], state))
            if not valid:
                self.send_error(400, "Invalid login callback")
                return
            result.update(code=query.get("code", [""])[0], error=query.get("error", [""])[0])
            page = b"<!doctype html><title>Spoltify</title><h1>You can return to Spoltify.</h1>"
            self.send_response(200)
            self.send_header("Content-Type", "text/html; charset=utf-8")
            self.send_header("Cache-Control", "no-store")
            self.send_header("Content-Security-Policy", "default-src 'none'; frame-ancestors 'none'")
            self.send_header("Content-Length", str(len(page)))
            self.end_headers()
            self.wfile.write(page)

    try:
        server = http.server.HTTPServer(("127.0.0.1", 18743), Callback)
    except OSError:
        raise BridgeError("Login port 18743 is busy. Close the other login attempt and retry.") from None
    with server:
        server.timeout = 0.5
        params = dict(client_id=client_id, response_type="code", redirect_uri=REDIRECT,
                      code_challenge_method="S256", code_challenge=challenge, state=state, scope=SCOPES)
        webbrowser.open("https://accounts.spotify.com/authorize?" + urllib.parse.urlencode(params))
        deadline = time.monotonic() + 240
        while not result and time.monotonic() < deadline:
            server.handle_request()
    if not result.get("code") or result.get("error"):
        raise BridgeError("Sign-in was cancelled or timed out. Choose Sign in to try again.")
    tokens = request_json(TOKEN, "POST", dict(grant_type="authorization_code", code=result["code"],
                         redirect_uri=REDIRECT, client_id=client_id, code_verifier=verifier), form=True)
    config = load_config()
    config["client_id"] = client_id
    store_tokens(config, tokens)
    return {"kind": "account", "connected": True, "message": "Library connected. Choose a library section to browse."}


def api(path, method="GET", body=None):
    if not path.startswith("/") or path.startswith("//"):
        raise BridgeError("Invalid Spotify request.")
    cooldown = data_dir() / "retry-after"
    if cooldown.exists():
        remaining = int(float(cooldown.read_text()) - time.time())
        if remaining > 0:
            raise BridgeError(f"Spotify rate limit reached. Try again in {remaining} seconds.")
    config = load_config()
    if not config.get("refresh_token"):
        raise BridgeError("Connect your library in Settings first.")
    for attempt in range(2):
        if attempt or config.get("expires_at", 0) <= time.time():
            try:
                tokens = request_json(TOKEN, "POST", dict(grant_type="refresh_token",
                    refresh_token=config["refresh_token"], client_id=config["client_id"]), form=True)
                store_tokens(config, tokens)
            except urllib.error.HTTPError:
                raise BridgeError("Spotify sign-in expired. Reconnect your library in Settings.") from None
        try:
            return request_json(API + path, method, body, {"Authorization": "Bearer " + config["access_token"]})
        except urllib.error.HTTPError as error:
            if error.code == 401 and attempt == 0:
                continue
            messages = {401: "Reconnect your library in Settings.",
                        403: "Spotify denied this action. Check app access, scopes and playlist ownership. Some features are restricted in Development Mode.",
                        404: "Spotify could not find this item or an active playback device. Choose a device first."}
            raise BridgeError(messages.get(error.code, f"Spotify request failed (HTTP {error.code}). Try again.")) from None


def spotify_id(uri, kind=None):
    match = re.fullmatch(r"spotify:(track|album|artist|playlist|show|episode):([A-Za-z0-9]{22})", uri)
    if not match or (kind and match[1] != kind):
        raise BridgeError("Choose a supported Spotify item.")
    return match[2]


def image_url(images):
    candidates = [im for im in (images or []) if isinstance(im, dict) and
                  str(im.get("url", "")).startswith("https://")]
    candidates.sort(key=lambda im: abs((im.get("width") or 160) - 160))
    return candidates[0]["url"] if candidates else ""


def item_row(item, index):
    item = item or {}
    kind = item.get("type", "track")
    album = item.get("album") or {}
    artists = ", ".join(a.get("name", "") for a in (item.get("artists") or []))
    return dict(index=index, uri=item.get("uri", ""), name=str(item.get("name") or "Unavailable item")[:500],
                byline=str(artists or item.get("publisher") or (item.get("owner") or {}).get("display_name") or kind)[:500],
                album=str(album.get("name", ""))[:500], duration=max(0, int(item.get("duration_ms") or 0)),
                cover=image_url(item.get("images") or album.get("images")), kind=kind,
                url=(item.get("external_urls") or {}).get("spotify", ""))


def browse(kind, arg, offset):
    offset = max(0, min(10000, int(offset or 0)))
    paging = urllib.parse.urlencode(dict(limit=PAGE_SIZE, offset=offset))
    if kind == "search":
        # Development Mode search is capped at 10 per entity type.
        if not arg.strip():
            raise BridgeError("Enter a song, artist, album or playlist to search.")
        response = api("/search?" + urllib.parse.urlencode(dict(q=arg[:250], type="track,album,artist,playlist", limit=10, offset=offset)))
        groups = [response.get(k, {}) for k in ("tracks", "albums", "artists", "playlists")]
        items = [i for group in groups for i in group.get("items", []) if i]
        return dict(kind="page", title="Search: " + arg, items=[item_row(i, n) for n, i in enumerate(items[:50])],
                    more=any(g.get("next") for g in groups), step=10)
    paths = {"tracks": "/me/tracks", "albums": "/me/albums", "playlists": "/me/playlists", "shows": "/me/shows"}
    titles = {"tracks": "Liked songs", "albums": "Albums", "playlists": "Playlists", "shows": "Podcasts"}
    if kind in paths:
        response = api(paths[kind] + "?" + paging)
        unwrap = {"tracks": "track", "albums": "album", "shows": "show"}.get(kind)
        items = [(i.get(unwrap) if unwrap else i) for i in response.get("items", [])]
        title = titles[kind]
    elif kind in ("playlist", "album", "artist", "show"):
        ident = spotify_id(arg, kind)
        suffix = {"playlist": "items", "album": "tracks", "artist": "albums", "show": "episodes"}[kind]
        response = api(f"/{kind}s/{ident}/{suffix}?{paging}")
        items = response.get("items", [])
        if kind == "playlist":
            items = [i.get("item", i.get("track")) for i in items]
        title = {"playlist": "Playlist songs", "album": "Album songs", "artist": "Artist albums", "show": "Episodes"}[kind]
    else:
        raise BridgeError("Unknown library section.")
    return dict(kind="page", title=title, items=[item_row(i, n) for n, i in enumerate(items[:PAGE_SIZE]) if i],
                more=bool(response.get("next")), step=PAGE_SIZE)


def play_context(context, spec):
    """Start the full Spotify context, optionally at the clicked track.

    Soloist's local play command has no track-offset field. The Web API can
    target the Connect device with both context and offset, so pagination never
    truncates playback to the visible library rows.
    """
    kind, track, shuffle = spec.get("kind"), spec.get("track", ""), spec.get("shuffle", "keep")
    if kind not in ("tracks", "album", "playlist") or shuffle not in ("keep", "on"):
        raise BridgeError("Choose Liked songs, an album or a playlist to play.")
    if track:
        spotify_id(track, "track")
    if kind == "tracks":
        user = api("/me").get("id", "")
        if not isinstance(user, str) or not user or len(user) > 255:
            raise BridgeError("Spotify did not return your library identity. Sign in again in Settings.")
        context = "spotify:user:" + urllib.parse.quote(user, safe="") + ":collection"
    else:
        spotify_id(context, kind)
    devices = [d for d in api("/me/player/devices").get("devices", [])
               if d.get("name") == "Spoltify" and d.get("id") and not d.get("is_restricted")]
    if len(devices) != 1:
        raise BridgeError("Select this Spoltify player in Spotify Connect, then try playing the collection again.")
    query = "?device_id=" + urllib.parse.quote(devices[0]["id"], safe="")
    body = {"context_uri": context}
    if track:
        body["offset"] = {"uri": track}
    if shuffle == "on":
        api("/me/player/shuffle" + query + "&state=true", "PUT")
    api("/me/player/play" + query, "PUT", body)
    return dict(kind="message", message="Collection playback requested. Up next follows this collection.")


def dispatch(action, arg="", extra=""):
    if action == "play_context":
        return play_context(arg, json.loads(extra))
    if action == "status":
        config = load_config()
        status = "Library connected." if config.get("refresh_token") else "Connect your library in Settings to get started."
        manifest = data_dir() / "processes.json"
        if manifest.exists():
            player_status = json.loads(manifest.read_text(encoding="utf8")).get("player_status", "")
            if player_status and player_status != "starting":
                status += " " + player_status
        return dict(kind="account", connected=bool(config.get("refresh_token")),
                    message=status)
    if action == "login":
        return login(arg.strip())
    if action == "logout":
        config = load_config()
        for key in ("access_token", "refresh_token", "expires_at", "client_id"):
            config.pop(key, None)
        save_config(config)
        return dict(kind="account", connected=False, message="Library signed out. Local playback pairing is managed separately.")
    if action == "soloist":
        # Keep installer modules out of the long-lived launcher and ordinary
        # library requests. Setup runs in this short-lived adapter process.
        import soloist_install
        config = load_config()
        key = extra.strip() or config.get("soloist_key", "")
        if not key or len(key) > 4096:
            raise BridgeError("Enter your Soloist API key from Spotify for Developers.")
        if arg.strip():
            exe = Path(arg.strip().strip('"')).resolve()
            if not exe.is_file() or exe.suffix.lower() != ".exe":
                raise BridgeError("Choose the full path to the official soloist.exe download.")
        else:
            try:
                exe = soloist_install.install(data_dir())
            except soloist_install.InstallError as error:
                raise BridgeError(str(error)) from None
        config.update(soloist_exe=str(exe), soloist_key=key)
        save_config(config)
        return dict(kind="message", message="Player configured. It will start shortly; select Spoltify in Spotify Connect to pair once.")
    if action == "browse":
        spec = json.loads(extra)
        return browse(spec["kind"], arg, spec.get("offset", 0))
    if action == "playlist_choices":
        return browse("playlists", "", extra or 0)
    if action in ("save", "unsave"):
        spotify_id(arg)
        api("/me/library?" + urllib.parse.urlencode({"uris": arg}), "PUT" if action == "save" else "DELETE")
        return dict(kind="message", message="Saved to your library." if action == "save" else "Removed from your library.")
    if action == "create_playlist":
        if not arg.strip() or len(arg) > 100:
            raise BridgeError("Use a playlist name between 1 and 100 characters.")
        result = api("/me/playlists", "POST", {"name": arg.strip(), "public": False, "description": extra[:300]})
        return dict(kind="message", message="Created playlist: " + result.get("name", arg))
    if action == "rename_playlist":
        ident = spotify_id(arg, "playlist")
        if not extra.strip() or len(extra) > 100:
            raise BridgeError("Use a playlist name between 1 and 100 characters.")
        api(f"/playlists/{ident}", "PUT", {"name": extra.strip()})
        return dict(kind="message", message="Playlist renamed.")
    if action in ("add_playlist", "remove_playlist"):
        ident = spotify_id(extra, "playlist")
        spotify_id(arg, "track")
        body = {"uris": [arg]} if action == "add_playlist" else {"items": [{"uri": arg}]}
        api(f"/playlists/{ident}/items", "POST" if action == "add_playlist" else "DELETE", body)
        return dict(kind="message", message="Added to playlist." if action == "add_playlist" else "Removed matching song entries from playlist. Refresh to update the list.")
    if action == "devices":
        result = api("/me/player/devices")
        return dict(kind="devices", devices=[dict(id=d.get("id", ""), name=d.get("name", "Device"),
                    active=bool(d.get("is_active")), restricted=bool(d.get("is_restricted"))) for d in result.get("devices", [])][:50])
    if action == "transfer":
        if not re.fullmatch(r"[A-Za-z0-9_-]{1,200}", arg):
            raise BridgeError("Select a playback device.")
        api("/me/player", "PUT", {"device_ids": [arg], "play": False})
        return dict(kind="message", message="Playback transferred. The playback bar controls Spoltify on this PC; other devices can be controlled in Spotify.")
    raise BridgeError("Unknown operation.")


def main():
    try:
        raw = sys.stdin.buffer.read(16385)
        if len(raw) > 16384:
            raise BridgeError("Request too large.")
        request = json.loads(raw)
        result = dispatch(request["action"], request.get("arg", ""), request.get("extra", ""))
        print(json.dumps({"ok": True, **result}, ensure_ascii=True))
    except BridgeError as error:
        print(json.dumps({"ok": False, "message": str(error)}))
    except urllib.error.HTTPError as error:
        message = ("Spotify denied this action (403). For playlists, choose one you own or can edit."
                   if error.code == 403 else f"Spotify request failed (HTTP {error.code}). Check Settings and try again.")
        print(json.dumps({"ok": False, "message": message}))
    except Exception:
        # No tracebacks, request payloads, tokens or keys in desktop logs/state.
        print(json.dumps({"ok": False, "message": "The Spotify adapter could not complete this request. Check Settings and retry."}))


if __name__ == "__main__":
    main()
