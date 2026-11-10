"""Launch Spoltify and supervise only the Soloist process this app starts."""
from __future__ import annotations

import argparse
import ctypes
import hashlib
import json
import os
from pathlib import Path
import socket
import subprocess
import sys
import time

from bridge import data_dir, load_config


def message(text):
    if os.name == "nt":
        ctypes.windll.user32.MessageBoxW(None, text, "Spoltify", 0x10)
    else:
        print(text, file=sys.stderr)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--data", help="An isolated data folder, for development/verification")
    parser.add_argument("--no-player", action="store_true")
    args = parser.parse_args()
    if args.data:
        os.environ["SPOLTIFY_DATA"] = str(Path(args.data).resolve())
    directory = data_dir()
    directory.mkdir(parents=True, exist_ok=True)
    root = Path(__file__).resolve().parent
    from ctypes import wintypes
    kernel = ctypes.WinDLL("kernel32", use_last_error=True)
    kernel.CreateMutexW.argtypes = [ctypes.c_void_p, wintypes.BOOL, wintypes.LPCWSTR]
    kernel.CreateMutexW.restype = wintypes.HANDLE
    kernel.CloseHandle.argtypes = [wintypes.HANDLE]
    # Keep the original mutex namespace so an old launcher cannot open the
    # same legacy profile at the same time as the renamed app.
    mutex_name = "Local\\Cadence-" + hashlib.sha256(str(directory).encode()).hexdigest()[:20]
    mutex = kernel.CreateMutexW(None, False, mutex_name)
    if ctypes.get_last_error() == 183:
        kernel.CloseHandle(mutex)
        message("Spoltify is already running. Switch to its window.")
        return
    player = None
    stamp = None
    app = None
    try:
        app = subprocess.Popen([str(root / "Spoltify.exe"), "--data", str(directory / "ui")],
                               cwd=root, creationflags=subprocess.CREATE_NO_WINDOW)
        # Process ids are local diagnostics only, never command lines or keys.
        def manifest(status=""):
            (directory / "processes.json").write_text(json.dumps(dict(
                launcher=os.getpid(), app=app.pid, soloist=player.pid if player else None,
                player_status=status)), encoding="utf8")
        manifest()
        while app.poll() is None:
            credentials = directory / "credentials.bin"
            changed = credentials.stat().st_mtime_ns if credentials.exists() else 0
            if changed != stamp and not args.no_player:
                stamp = changed
                try:
                    config = load_config()
                    settings = (config.get("soloist_exe"), config.get("soloist_key"))
                    if all(settings) and (settings != getattr(main, "settings", None) or player is None):
                        if player and player.poll() is None:
                            player.terminate()
                            player.wait(timeout=5)
                        # Do not silently attach to an unrelated listener on this port.
                        with socket.socket() as probe:
                            probe.bind(("127.0.0.1", 18742))
                        player = subprocess.Popen([settings[0], "--device-name", "Spoltify", "--api-key", settings[1],
                            "--ws", "127.0.0.1:18742", "--data-dir", str(directory / "player"),
                            "--cache-dir", str(directory / "cache"), "--cache-size", "100"],
                            stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
                            creationflags=subprocess.CREATE_NO_WINDOW)
                        main.settings = settings
                        manifest("starting")
                except Exception:
                    manifest("Could not start the local player. Check the executable and whether port 18742 is in use.")
            if player and player.poll() is not None:
                code = player.returncode
                manifest("Soloist build expired. Choose Install / update player in Settings." if code == 10 else f"Soloist stopped (exit {code}). Check its path and API key.")
                player = None
            time.sleep(0.75)
    except Exception:
        message("Spoltify could not start. Rebuild it and check that Microsoft Edge WebView2 is installed.")
    finally:
        if player and player.poll() is None:
            player.terminate()
            try:
                player.wait(timeout=5)
            except subprocess.TimeoutExpired:
                player.kill()
                player.wait()
        if mutex:
            kernel.CloseHandle(mutex)
        (directory / "processes.json").unlink(missing_ok=True)


if __name__ == "__main__":
    main()
