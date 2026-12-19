"""Release server checks: --bind (IPv4 & IPv6), /_ol/healthz, native TLS (HTTPS + WSS),
and graceful SIGTERM shutdown with WAL persistence.

usage: server_release_checks.py OL_EXE
"""
import base64
import http.client
import os
from pathlib import Path
import shutil
import signal
import socket
import ssl
import subprocess
import sys
import tempfile
import time
import urllib.parse

ROOT = next(d for d in Path(__file__).resolve().parents if (d / "examples" / "todo" / "todo.ol").exists())
TODO = ROOT / "examples" / "todo" / "todo.ol"
OL = str(Path(sys.argv[1]).resolve())


def free_port(family=socket.AF_INET, host="127.0.0.1"):
    with socket.socket(family, socket.SOCK_STREAM) as s:
        s.bind((host, 0))
        return s.getsockname()[1]


def has_ipv6_loopback():
    try:
        with socket.socket(socket.AF_INET6, socket.SOCK_STREAM) as s:
            s.bind(("::1", 0))
        return True
    except OSError:
        return False


def http_req(host, port, method, path, body=None, use_tls=False, timeout=10):
    if use_tls:
        ctx = ssl.create_default_context()
        ctx.check_hostname = False
        ctx.verify_mode = ssl.CERT_NONE
        conn = http.client.HTTPSConnection(host, port, context=ctx, timeout=timeout)
    else:
        conn = http.client.HTTPConnection(host, port, timeout=timeout)
    try:
        headers = {}
        if body is not None:
            headers["Content-Type"] = "application/x-www-form-urlencoded"
        conn.request(method, path, body=body, headers=headers)
        resp = conn.getresponse()
        return resp.status, resp.read().decode("utf-8", errors="replace")
    finally:
        conn.close()


def wait_health(proc, log_path, host, port, use_tls=False, timeout=25):
    deadline = time.time() + timeout
    last = None
    while time.time() < deadline:
        if proc.poll() is not None:
            raise SystemExit(
                f"server exited early ({proc.returncode}):\n{log_path.read_text(errors='replace')}"
            )
        try:
            st, body = http_req(host, port, "GET", "/_ol/healthz", use_tls=use_tls, timeout=3)
            if st == 200 and "ok" in body:
                return
            last = (st, body)
        except Exception as e:
            last = e
        time.sleep(0.1)
    raise SystemExit(
        f"timed out waiting for healthz on {host}:{port} (last={last!r}):\n"
        f"{log_path.read_text(errors='replace')}"
    )


def stop_cleanly(proc, log_path):
    if os.name == "nt":
        proc.terminate()
    else:
        proc.send_signal(signal.SIGTERM)
    rc = proc.wait(timeout=15)
    if os.name != "nt":
        assert rc == 0, f"expected clean exit 0 on SIGTERM, got {rc}:\n{log_path.read_text(errors='replace')}"


def check_wss_handshake(host, port):
    ctx = ssl.create_default_context()
    ctx.check_hostname = False
    ctx.verify_mode = ssl.CERT_NONE
    key = base64.b64encode(os.urandom(16)).decode("ascii")
    raw = socket.create_connection((host, port), timeout=10)
    with ctx.wrap_socket(raw, server_hostname="localhost") as s:
        req = (
            "GET /ws HTTP/1.1\r\n"
            f"Host: localhost:{port}\r\n"
            "Upgrade: websocket\r\n"
            "Connection: Upgrade\r\n"
            f"Sec-WebSocket-Key: {key}\r\n"
            "Sec-WebSocket-Version: 13\r\n\r\n"
        )
        s.sendall(req.encode("ascii"))
        head = s.recv(4096).decode("latin1")
        assert head.startswith("HTTP/1.1 101"), f"expected 101 WSS upgrade, got: {head!r}"


def main():
    env = dict(os.environ, OL_NO_CACHE="1")
    with tempfile.TemporaryDirectory(prefix="ol-server-release-") as tmp:
        root = Path(tmp)
        db = root / "todo.sqlite"

        # 1. IPv4 --bind 127.0.0.1, /_ol/healthz, POST, graceful SIGTERM, restart persistence
        port = free_port(socket.AF_INET, "127.0.0.1")
        log1 = root / "v4.log"
        with open(log1, "wb") as lf:
            p = subprocess.Popen(
                [OL, "run", str(TODO), "--bind", "127.0.0.1", "--port", str(port), "--db", str(db)],
                env=env, cwd=ROOT, stdout=lf, stderr=subprocess.STDOUT,
            )
            try:
                wait_health(p, log1, "127.0.0.1", port)
                st, _ = http_req("127.0.0.1", port, "POST", "/add", urllib.parse.urlencode({"title": "release-persist-item"}).encode())
                assert st in (302, 303), f"expected redirect on POST /add, got {st}"
                st, body = http_req("127.0.0.1", port, "GET", "/")
                assert st == 200 and "release-persist-item" in body, "added todo missing"
                stop_cleanly(p, log1)
            finally:
                if p.poll() is None:
                    p.kill()
                    p.wait()

        # Reopen DB to verify WAL checkpoint & persistence
        port2 = free_port(socket.AF_INET, "127.0.0.1")
        log2 = root / "v4_reopen.log"
        with open(log2, "wb") as lf:
            p = subprocess.Popen(
                [OL, "run", str(TODO), "--bind", "127.0.0.1", "--port", str(port2), "--db", str(db)],
                env=env, cwd=ROOT, stdout=lf, stderr=subprocess.STDOUT,
            )
            try:
                wait_health(p, log2, "127.0.0.1", port2)
                st, body = http_req("127.0.0.1", port2, "GET", "/")
                assert st == 200 and "release-persist-item" in body, "todo lost after graceful shutdown"
                stop_cleanly(p, log2)
            finally:
                if p.poll() is None:
                    p.kill()
                    p.wait()

        # 2. IPv6 --bind ::1 (when loopback IPv6 is enabled in the environment)
        ipv6_ok = False
        if has_ipv6_loopback():
            port6 = free_port(socket.AF_INET6, "::1")
            log6 = root / "v6.log"
            with open(log6, "wb") as lf:
                p = subprocess.Popen(
                    [OL, "run", str(TODO), "--bind", "::1", "--port", str(port6), "--db", str(db)],
                    env=env, cwd=ROOT, stdout=lf, stderr=subprocess.STDOUT,
                )
                try:
                    wait_health(p, log6, "::1", port6)
                    st, body = http_req("::1", port6, "GET", "/")
                    assert st == 200 and "release-persist-item" in body, "IPv6 GET / failed"
                    stop_cleanly(p, log6)
                    ipv6_ok = True
                finally:
                    if p.poll() is None:
                        p.kill()
                        p.wait()

        # 3. Native TLS 1.2/1.3 (HTTPS + WSS) when openssl CLI is available
        tls_ok = False
        openssl = shutil.which("openssl")
        if openssl:
            cert, key = root / "cert.pem", root / "key.pem"
            subprocess.run(
                [openssl, "req", "-x509", "-newkey", "rsa:2048", "-nodes",
                 "-keyout", str(key), "-out", str(cert), "-days", "1", "-subj", "/CN=localhost"],
                check=True, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
            )
            port_tls = free_port(socket.AF_INET, "127.0.0.1")
            log_tls = root / "tls.log"
            with open(log_tls, "wb") as lf:
                p = subprocess.Popen(
                    [OL, "run", str(TODO), "--bind", "127.0.0.1", "--port", str(port_tls),
                     "--db", str(db), "--tls-cert", str(cert), "--tls-key", str(key)],
                    env=env, cwd=ROOT, stdout=lf, stderr=subprocess.STDOUT,
                )
                try:
                    wait_health(p, log_tls, "127.0.0.1", port_tls, use_tls=True)
                    st, _ = http_req("127.0.0.1", port_tls, "POST", "/add",
                                     urllib.parse.urlencode({"title": "tls-item"}).encode(), use_tls=True)
                    assert st in (302, 303), f"TLS POST /add returned {st}"
                    st, body = http_req("127.0.0.1", port_tls, "GET", "/", use_tls=True)
                    assert st == 200 and "tls-item" in body, "TLS GET / missing item"
                    stop_cleanly(p, log_tls)
                finally:
                    if p.poll() is None:
                        p.kill()
                        p.wait()
            # 3b. Native WSS (WebSocket over TLS) on a program with WebSocket messages
            ws_src = root / "ws_app.ol"
            ws_src.write_text(
                "input request(rid: int, method: str, path: str)\n"
                "output response(rid: int, status: int, ctype: str, body: str)\n"
                "response(rid, 200, \"text/plain\", \"ok\") :- request(rid, _, _).\n"
                "from client ping(n: int).\n"
                "to client pong(n: int).\n"
                "pong(rid, c, n) :- ping(rid, c, n).\n"
            )
            port_wss = free_port(socket.AF_INET, "127.0.0.1")
            log_wss = root / "wss.log"
            with open(log_wss, "wb") as lf:
                p = subprocess.Popen(
                    [OL, "run", str(ws_src), "--bind", "127.0.0.1", "--port", str(port_wss),
                     "--tls-cert", str(cert), "--tls-key", str(key)],
                    env=env, cwd=ROOT, stdout=lf, stderr=subprocess.STDOUT,
                )
                try:
                    wait_health(p, log_wss, "127.0.0.1", port_wss, use_tls=True)
                    check_wss_handshake("127.0.0.1", port_wss)
                    stop_cleanly(p, log_wss)
                    tls_ok = True
                finally:
                    if p.poll() is None:
                        p.kill()
                        p.wait()

        print(f"server release checks passed (ipv4+healthz+sigterm+wal=ok, ipv6={ipv6_ok}, tls+wss={tls_ok})")


if __name__ == "__main__":
    main()
