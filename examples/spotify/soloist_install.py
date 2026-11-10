"""Install Soloist directly from Spotify on an explicit setup/update request.

Soloist is never included in Spoltify's distribution. Downloads and extraction
are streamed to disk; a complete, validated build is published atomically.
"""
from __future__ import annotations

import hashlib
import http.client
import os
from pathlib import Path
import platform
import struct
import tempfile
import time
import urllib.error
import urllib.request
import zipfile

URL = "https://soloist-builds.spotifycdn.com/soloist_release_windows_x86_64.zip"
MAX_DOWNLOAD = 128 * 1024 * 1024
MAX_EXTRACTED = 256 * 1024 * 1024
DOWNLOAD_SECONDS = 120
CHUNK = 64 * 1024
FILES = {"soloist.exe", "CHANGELOG.md", "THIRD_PARTY_LICENSES.txt"}


class InstallError(Exception):
    pass


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None


def download(destination):
    deadline = time.monotonic() + DOWNLOAD_SECONDS
    request = urllib.request.Request(URL, headers={"User-Agent": "Spoltify/1.0", "Accept-Encoding": "identity"})
    digest, total = hashlib.sha256(), 0
    try:
        with urllib.request.build_opener(NoRedirect()).open(request, timeout=15) as response:
            if response.geturl() != URL or response.status != 200:
                raise InstallError("Spotify's player download moved. Use the official downloads page in Settings.")
            expected = response.headers.get("Content-Length")
            expected = int(expected) if expected is not None else None
            if expected is not None and not 0 < expected <= MAX_DOWNLOAD:
                raise InstallError("The Soloist download exceeds the supported size.")
            with destination.open("wb") as output:
                while True:
                    if time.monotonic() > deadline:
                        raise InstallError("The player download took too long. Try setup again on a faster connection.")
                    chunk = response.read1(CHUNK)
                    if not chunk:
                        break
                    total += len(chunk)
                    if total > MAX_DOWNLOAD:
                        raise InstallError("The Soloist download exceeds the supported size.")
                    digest.update(chunk)
                    output.write(chunk)
            if expected is not None and total != expected:
                raise InstallError("The Soloist download was incomplete. Try setup again.")
    except (urllib.error.URLError, http.client.HTTPException, TimeoutError, ConnectionError, ValueError):
        raise InstallError("Could not download Soloist from Spotify. Check your connection and try setup again.") from None
    return digest.hexdigest()


def validate_executable(path):
    with path.open("rb") as source:
        header = source.read(64)
        if len(header) != 64 or header[:2] != b"MZ":
            raise InstallError("Spotify's archive did not contain a Windows player.")
        offset = struct.unpack_from("<I", header, 60)[0]
        if not 64 <= offset <= path.stat().st_size - 26:
            raise InstallError("The downloaded Windows player is incomplete.")
        source.seek(offset)
        pe = source.read(26)
        if pe[:4] != b"PE\0\0" or pe[4:6] != b"\x64\x86" or pe[24:26] != b"\x0b\x02":
            raise InstallError("Spotify's download is not a Windows x64 player.")


def extract(archive, destination):
    with zipfile.ZipFile(archive) as bundle:
        entries = bundle.infolist()
        names = [entry.filename for entry in entries]
        # Only the official flat payload is accepted: no paths, links, duplicate
        # names, unbounded expansion, DLL search-path injection, or extractall().
        if (not names or "soloist.exe" not in names or len(names) != len(set(names))
                or not set(names) <= FILES
                or sum(entry.file_size for entry in entries) > MAX_EXTRACTED):
            raise InstallError("Unexpected Soloist archive layout. Use Spotify's official downloads page.")
        total = 0
        for entry in entries:
            mode = (entry.external_attr >> 16) & 0o170000
            if mode not in (0, 0o100000) or entry.flag_bits & 1:
                raise InstallError("Unsupported file in the Soloist archive.")
            with bundle.open(entry) as source, (destination / entry.filename).open("xb") as output:
                while chunk := source.read(CHUNK):
                    total += len(chunk)
                    if total > MAX_EXTRACTED:
                        raise InstallError("The extracted player exceeds the supported size.")
                    output.write(chunk)
    validate_executable(destination / "soloist.exe")


def file_hash(path):
    with path.open("rb") as source:
        return hashlib.file_digest(source, "sha256").digest()


def install(profile):
    if os.name != "nt" or platform.machine().lower() not in ("amd64", "x86_64"):
        raise InstallError("Automatic Soloist setup currently supports Windows x64.")
    directory = Path(profile) / "soloist-runtime"
    try:
        directory.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(prefix=".install-", dir=directory) as work:
            work = Path(work)
            archive = work / "download.zip"
            digest = download(archive)
            staged = work / "ready"
            staged.mkdir()
            extract(archive, staged)
            target = directory / digest[:24]
            try:
                staged.rename(target)
            except FileExistsError:
                # Repeated installs of the same release reuse verified files.
                if any(not (target / f.name).is_file() or file_hash(target / f.name) != file_hash(f)
                       for f in staged.iterdir()):
                    raise InstallError("The installed player was modified. Choose a manual player in Settings.") from None
            return target / "soloist.exe"
    except InstallError:
        raise
    except (zipfile.BadZipFile, EOFError, RuntimeError):
        raise InstallError("Spotify's player archive was damaged. Try setup again.") from None
    except OSError:
        raise InstallError("Could not install the player. Check disk space and folder access, then retry.") from None
