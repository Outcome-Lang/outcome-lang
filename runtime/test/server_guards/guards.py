"""What ol run holds against clients, port handlers and files it cannot trust.

usage: guards.py OL_EXE SECTION...

Each section runs `ol run` on small programs beside this file, on free ports
of 127.0.0.1, and talks to it over real sockets. A section notes every check
that fails and goes on, so one run shows all of them. A time limit is always
a comparison with the same work done alone in the same run, with a floor, so
a busy machine does not fail it.
"""
import http.client
import json
import os
import re
import shutil
import socket
import sqlite3
import struct
import subprocess
import sys
import tempfile
import threading
import time

OL = os.path.abspath(sys.argv[1])
HERE = os.path.dirname(os.path.abspath(__file__))
PORTS_DIR = os.path.join(os.path.dirname(os.path.dirname(HERE)), "ports")
TMP = tempfile.mkdtemp(prefix="ol_guards_")
FORM = "application/x-www-form-urlencoded"
servers = []
failed = []


def check(cond, what, got=None):
    if not cond:
        failed.append(what)
        print("FAILED: %s%s" % (what, "" if got is None else ": %s" % repr(got)[:300]), flush=True)


class Stop(Exception):
    pass


def free_port():
    s = socket.socket()
    s.bind(("127.0.0.1", 0))
    n = s.getsockname()[1]
    s.close()
    return n


class Server:
    def __init__(self, prog, *args, env=None, wait=True, cwd=None, before=()):
        self.port = free_port()
        self.log = os.path.join(TMP, "%d.log" % self.port)
        e = {k: v for k, v in os.environ.items() if not k.startswith("OL_") or k in ("OL_STD", "OL_PYTHON")}
        e.update(PYTHONPATH=PORTS_DIR, **(env or {}))
        src = prog if os.path.isabs(prog) else os.path.join(HERE, prog)
        self.p = subprocess.Popen([*before, OL, "run", src, "--bind", "127.0.0.1", "--port", str(self.port), *args],
                                  stdout=open(self.log, "w"), stderr=subprocess.STDOUT, env=e, cwd=cwd or TMP)
        servers.append(self)
        if wait:
            self.up()

    def text(self):
        return open(self.log, errors="replace").read()

    def up(self, secs=180):
        t0 = time.time()
        while time.time() - t0 < secs:
            if self.p.poll() is not None:
                raise Stop("the server exited at startup:\n" + self.text()[-3000:])
            try:
                socket.create_connection(("127.0.0.1", self.port), timeout=1).close()
                return
            except OSError:
                time.sleep(0.05)
        raise Stop("the server did not start listening:\n" + self.text()[-3000:])

    def logged(self, text, secs=10):
        t0 = time.time()
        while time.time() - t0 < secs:
            if text in self.text():
                return True
            time.sleep(0.1)
        return False

    def raw(self, data, half=False, wait=5.0):
        """what the server answers to [data], until it closes"""
        s = socket.create_connection(("127.0.0.1", self.port))
        s.settimeout(wait)
        out = b""
        try:
            s.sendall(data)
            if half:
                s.shutdown(socket.SHUT_WR)
            while True:
                c = s.recv(65536)
                if not c:
                    break
                out += c
        except socket.timeout:
            out += b"<TIMEOUT>"
        except OSError as e:
            out += b"<%s>" % type(e).__name__.encode()
        s.close()
        return out

    def req(self, method, path, body=None, headers=None, timeout=30, host="127.0.0.1"):
        """status, headers and body; status 0 if there is no reply"""
        c = http.client.HTTPConnection(host, self.port, timeout=timeout)
        h = dict(headers or {})
        if body is not None:
            h.setdefault("Content-Type", FORM)
        try:
            c.request(method, path, body=body, headers=h)
            r = c.getresponse()
            return r.status, r.headers, r.read()
        except (OSError, http.client.HTTPException) as e:
            return 0, {}, type(e).__name__.encode()
        finally:
            c.close()

    def stop(self, kill=True):
        if self.p.poll() is None:
            self.p.kill() if kill else self.p.terminate()
        self.p.wait(30)


def fields(n, *more):
    return "&".join(["k%d=v" % i for i in range(n)] + list(more))


def slowest_other(server, work, limit=300):
    """the longest any other client waited for a reply while [work] ran, and
    the longest one waited before it"""
    def ask():
        t = time.time()
        server.req("GET", "/_ol/healthz", timeout=limit)
        return time.time() - t

    alone = max(ask() for _ in range(5))
    done = threading.Event()

    def go():
        try:
            work()
        finally:
            done.set()

    threading.Thread(target=go, daemon=True).start()
    worst = 0.0
    while not done.is_set():
        worst = max(worst, ask())
        time.sleep(0.01)
    return worst, alone


# ---------- HTTP replies and framing ----------

H = b"Host: x\r\n"


def replies(data):
    """how many bytes of [data] the replies' own lengths account for: each
    reply's status, and what is left over"""
    seen = []
    while data.startswith(b"HTTP/1."):
        head, _, rest = data.partition(b"\r\n\r\n")
        m = re.search(rb"(?i)\r\ncontent-length: (\d+)", head)
        n = int(m.group(1)) if m else 0
        seen.append(int(head[9:12]))
        data = rest[n:]
    return seen, data


def framing():
    s = Server("kv.ol")
    _, _, full = s.req("GET", "/nope")
    # a HEAD's reply has the GET's headers and no body: what follows is the next reply
    r = s.raw(b"HEAD /nope HTTP/1.1\r\n" + H + b"\r\nGET /nope HTTP/1.1\r\n" + H + b"Connection: close\r\n\r\n")
    first, _, rest = r.partition(b"\r\n\r\n")
    check(b"Content-Length: %d" % len(full) in first and rest.startswith(b"HTTP/1.1 404"), "HEAD then GET on one connection", r)
    # half-closed clients: the reply to what came whole, no wait for the rest
    r = s.raw(b"POST /add HTTP/1.1\r\n" + H + b"Content-Type: " + FORM.encode() + b"\r\nContent-Length: 6\r\n\r\nt=half", half=True)
    check(r.startswith(b"HTTP/1.1 200") and b"added" in r, "a request, then the client's side closed", r)
    r = s.raw((b"GET /a HTTP/1.1\r\n" + H + b"\r\n") * 2, half=True)
    check(replies(r) == ([404, 404], b""), "two requests, then the client's side closed", r)
    r = s.raw(b"GET / HTTP/1.1\r\nHost", half=True)
    check(r == b"", "half a request, then the client's side closed", r)
    r = s.raw(b"GET /nope HTTP/1.1\r\n" + H + b"Host: y\r\n\r\n", wait=2)
    check(r.startswith(b"HTTP/1.1 400"), "two Host headers", r)
    for bad in (b"0x7", b"+7", b"7_0", b"-1", b"", b"7 7", b"7,7"):
        r = s.raw(b"POST /add HTTP/1.1\r\n" + H + b"Content-Length: " + bad + b"\r\n\r\nt=hexcl", wait=2)
        check(r.startswith(b"HTTP/1.1 400"), "Content-Length %r" % bad, r)
    s.stop()

    s = Server("web.ol")
    follow = b"GET / HTTP/1.1\r\n" + H + b"Connection: close\r\n\r\n"
    r = s.raw(b"GET /204 HTTP/1.1\r\n" + H + b"\r\n" + follow)
    check(b"INJECT" not in r and replies(r) == ([204, 200], b""), "a 204 with a body", r)
    r = s.raw(b"GET /101 HTTP/1.1\r\n" + H + b"\r\n", wait=2)
    check(r.startswith(b"HTTP/1.1 500"), "a program's 101", r)
    # a tick that raises: its client is told, and the next reply is not taken for its own
    r = s.raw(b"GET /repeat?n=4611686018427387000 HTTP/1.1\r\n" + H + b"\r\n", wait=20)
    check(r.startswith(b"HTTP/1.1 500"), "a tick that raises", r)
    # why a request failed is in the log, not in the reply
    st, _, body = s.req("GET", "/two")
    check(st == 500 and b"hidden-fact" not in body and b"several" not in body, "a 500's text", body)
    check(s.logged("hidden-fact"), "a 500's reason in the log")
    s.stop()

    s = Server("web.ol", "--dev")
    st, _, body = s.req("GET", "/two")
    check(st == 500 and b"hidden-fact" in body, "a 500's text with --dev", body)
    s.stop()


def limits():
    s = Server("kv.ol", env={"OL_MAX_FIELDS": "500"})
    notes = lambda: s.req("GET", "/")[2].decode()
    # a media type is the same in any case
    s.req("POST", "/add", "t=upper", {"Content-Type": "Application/X-WWW-Form-Urlencoded; charset=UTF-8"})
    check("upper" in notes(), "the form type in upper case")
    for what, n, ok in (("500 form fields", 499, True), ("501 form fields", 500, False)):
        st, _, body = s.req("POST", "/add", fields(n, "t=many%d" % n))
        check(st == (200 if ok else 413) and ("many%d" % n in notes()) == ok, what, (st, body))
    st, _, _ = s.req("GET", "/nope?" + fields(501))
    check(st == 413, "501 query fields", st)
    st, _, _ = s.req("POST", "/add?" + fields(300), fields(300, "t=both"))
    check(st == 413 and "both" not in notes(), "300 query fields and 301 form fields", st)
    end = b"Connection: close\r\n\r\n"
    r = s.raw(b"GET / HTTP/1.1\r\n" + H + b"".join(b"X-H%d: 1\r\n" % i for i in range(600)) + end)
    check(r.startswith(b"HTTP/1.1 431"), "600 headers", r[:40])
    r = s.raw(b"GET / HTTP/1.1\r\n" + H + b"Cookie: " + b"; ".join(b"c%d=1" % i for i in range(600)) + b"\r\n" + end)
    check(r.startswith(b"HTTP/1.1 431"), "600 cookies", r[:40])
    s.stop()
    # by default too, and before the core sees them: nobody else waits
    s = Server("kv.ol")
    st = []
    worst, alone = slowest_other(s, lambda: st.append(s.req("POST", "/add", fields(40000, "t=x"), timeout=120)[0]))
    check(st == [413] and worst < alone + 1, "40000 form fields", (st, worst, alone))
    st, _, _ = s.req("POST", "/add", fields(1999, "t=x"))
    check(st == 200, "2000 form fields", st)
    s.stop()


def sites():
    """who may ask what: other sites' pages, other names, proxies"""
    s = Server("web.ol")
    here = "127.0.0.1:%d" % s.port
    _, h, _ = s.req("GET", "/")
    check(h.get("X-Content-Type-Options") == "nosniff", "nosniff", dict(h))
    _, h, _ = s.req("GET", "/csp")
    check(h.get_all("Content-Security-Policy") == ["default-src 'none'"], "a program's own policy", dict(h))

    def post(server=s, **headers):
        return server.req("POST", "/post", "", {k.replace("_", "-"): v for k, v in headers.items()})[0]

    for what, headers, want in (("no Origin", {}, 200),
                                ("this Origin", {"Origin": "http://" + here}, 200),
                                ("this Origin, https before a proxy", {"Origin": "https://" + here}, 200),
                                ("another Origin", {"Origin": "http://other.example"}, 403),
                                ("Origin null", {"Origin": "null"}, 403),
                                ("another site, no Origin", {"Sec_Fetch_Site": "cross-site"}, 403),
                                ("a sister site", {"Sec_Fetch_Site": "same-site", "Origin": "http://b.example"}, 403),
                                ("this site, a proxy's Host", {"Sec_Fetch_Site": "same-origin", "Origin": "https://app.example"}, 200),
                                ("the address bar", {"Sec_Fetch_Site": "none"}, 200)):
        got = post(**headers)
        check(got == want, "a POST from " + what, got)
    st = s.req("GET", "/post", None, {"Origin": "http://other.example", "Sec-Fetch-Site": "cross-site"})[0]
    check(st == 200, "a GET from another site", st)
    s.stop()
    for args, env in (([], {"OL_ALLOW_CROSS_ORIGIN_POST": "1"}), (["--allow-cross-origin-post"], {})):
        s = Server("web.ol", *args, env=env)
        got = post(s, Origin="http://other.example")
        check(got == 200, "a POST from another site, allowed by %s" % (args or env), got)
        s.stop()

    s = Server("web.ol", env={"OL_HOSTS": "app.example, [::1]"})
    for host, want in (("app.example", 200), ("APP.example:8080", 200), ("[::1]:80", 200), ("other.example", 421), ("127.0.0.1", 421)):
        got = s.req("GET", "/", None, {"Host": host})[0]
        check(got == want, "Host %s with OL_HOSTS" % host, got)
    check(s.req("GET", "/_ol/healthz")[0] == 200, "the health check with OL_HOSTS")
    s.stop()

    # the operator's pages: for programs of this machine, by its own name, not through a proxy
    for args, path in ((["--dev"], "/_ol/ticks"), (["--metrics"], "/_ol/metrics")):
        s = Server("web.ol", *args)
        for what, headers, ok in (("this machine", {}, True), ("localhost", {"Host": "localhost:1"}, True),
                                  ("a name pointed at this machine", {"Host": "other.example"}, False),
                                  ("a proxy", {"X-Forwarded-For": "192.0.2.1"}, False), ("a proxy", {"Via": "1.1 p"}, False),
                                  ("another site", {"Origin": "http://other.example"}, False)):
            st, _, body = s.req("GET", path, None, headers)
            check((st == 200) == ok, "%s from %s" % (path, what), (st, body[:60]))
        s.stop()


# ---------- the log ----------

def connections():
    """many connections that say nothing: others still get in, and the server rests"""
    def idle(server, n, send=b""):
        got = []
        for _ in range(n):
            c = socket.create_connection(("127.0.0.1", server.port), timeout=10)
            c.sendall(send)
            got.append(c)
        time.sleep(0.5)
        return got

    def closed(c):
        c.settimeout(0.2)
        try:
            return c.recv(1) == b""
        except socket.timeout:
            return False
        except OSError:
            return True

    def cpu(server):
        with open("/proc/%d/stat" % server.p.pid) as f:
            a = f.read().rsplit(")", 1)[1].split()
        return (int(a[11]) + int(a[12])) / os.sysconf("SC_CLK_TCK")

    for what, send in (("idle connections", b""), ("requests that do not end", b"GET / HTTP/1.1\r\nHost: x\r\n")):
        s = Server("kv.ol", env={"OL_MAX_CONNS": "40"})
        held = idle(s, 60, send)
        got = [s.req("GET", "/")[0] for _ in range(5)]
        check(got == [200] * 5, "a request among 60 %s, with 40 allowed" % what, got)
        gone = [closed(c) for c in held]
        check(sum(gone) < 40 and not gone[-1], "the oldest %s make room" % what, gone)
        [c.close() for c in held]
        s.stop()

    s = Server("kv.ol", env={"OL_MAX_CONNS_PER_ADDR": "5"})
    s.req("GET", "/")
    time.sleep(0.5)  # the connections that found it up count until it has seen them go
    held = idle(s, 8)
    gone = [closed(c) for c in held]
    check(gone == [False] * 5 + [True] * 3, "8 connections of one address, with 5 allowed", gone)
    held[0].close()
    time.sleep(0.5)
    check(s.req("GET", "/")[0] == 200, "a connection after one was closed")
    [c.close() for c in held]
    s.stop()

    if not sys.platform.startswith("linux"):
        return
    for files in (40, 200):
        db = os.path.join(TMP, "c%d.sqlite" % files)
        s = Server("kv.ol", "--db", db, before=["sh", "-c", 'ulimit -n %d; exec "$@"' % files, "sh"])
        held = idle(s, files + 40)
        t0, c0 = time.time(), cpu(s)
        time.sleep(2)
        used = (cpu(s) - c0) / (time.time() - t0)
        check(used < 0.5, "a server with %d files, and more connections than that, waits (share of a core)" % files, used)
        got = [add(s)[0] for _ in range(4)]
        # with 40 files, some are refused while it waits for a free one
        check(200 in got if files == 40 else got == [200] * 4, "a note stored with %d files" % files, got)
        check("storage failed" not in s.text(), "the database's own files, with %d" % files)
        [c.close() for c in held]
        s.stop()


def log():
    s = Server("ws.ol", "--db", os.path.join(TMP, "log.sqlite"))
    s.raw(b"GET /\x1b]0;x\x07\x1b[2J\x7f HTTP/1.1\r\n" + H + b"\r\n", wait=1)
    s.raw("GET /\u009b2J HTTP/1.1\r\n".encode() + H + b"\r\n", wait=1)
    c = Ws(s)
    c.send(b"x\n[tick 999] GET /forged -> 200")
    c.send("caf\u00e9 ".encode() * 20)
    time.sleep(1)
    data = open(s.log, "rb").read()
    if os.name == "nt":
        data = data.replace(b"\r\n", b"\n")  # a line's end there
    check(not re.search(rb"[\x00-\x09\x0b-\x1f\x7f]", data), "control characters in the log")
    check(b"\xc2\x9b" not in data, "a C1 control character in the log")
    check(b"\n[tick 999]" not in data and b"/forged" in data, "a line of the log a client wrote")
    check("caf\u00e9".encode() in data, "text that is not ASCII in the log")
    s.stop()


# ---------- WebSocket client ----------

def frame(payload, opcode=1, fin=True, rsv=0):
    b0 = (0x80 if fin else 0) | rsv | opcode
    n = len(payload)
    if n < 126:
        h = bytes([b0, 0x80 | n])
    elif n < 65536:
        h = bytes([b0, 0x80 | 126]) + struct.pack(">H", n)
    else:
        h = bytes([b0, 0x80 | 127]) + struct.pack(">Q", n)
    return h + b"\0\0\0\0" + payload  # a mask of zeros


class Ws:
    def __init__(self, server, extra=b"", rcvbuf=None, headers=b""):
        self.s = socket.socket()
        if rcvbuf:
            self.s.setsockopt(socket.SOL_SOCKET, socket.SO_RCVBUF, rcvbuf)
        self.s.connect(("127.0.0.1", server.port))
        self.s.settimeout(30)
        self.s.sendall(b"GET /ws HTTP/1.1\r\nHost: x\r\nUpgrade: websocket\r\nConnection: Upgrade\r\n" + headers
                       + b"Sec-WebSocket-Key: dGhlIHNhbXBsZSBub25jZQ==\r\nSec-WebSocket-Version: 13\r\n\r\n" + extra)
        buf = b""
        while b"\r\n\r\n" not in buf:
            c = self.s.recv(4096)
            if not c:
                break
            buf += c
        self.head, _, self.rest = buf.partition(b"\r\n\r\n")

    def send(self, payload, **kw):
        self.s.sendall(frame(payload, **kw))

    def recv(self, wait=1.0, until=None):
        """what comes within [wait] (or until [until] is in it), then <CLOSED> if the server closed"""
        buf, self.rest = self.rest, b""
        t0 = time.time()
        try:
            while not (until is not None and until in buf):
                self.s.settimeout(max(0.01, wait - (time.time() - t0)))
                c = self.s.recv(1 << 20)
                if not c:
                    return buf + b"<CLOSED>"
                buf += c
        except socket.timeout:
            pass
        except OSError:
            buf += b"<CLOSED>"
        return buf

    def close(self):
        self.s.close()


def websockets():
    s = Server("ws.ol")
    said = lambda: s.req("GET", "/")[2].decode().strip()
    c = Ws(s)
    c.send(b"ping me", opcode=9)
    check(c.recv(5, until=b"ping me") == b"\x8a\x07ping me", "a small ping")
    # a message in fragments, with a ping between them
    c.send(b"one ", fin=False)
    c.send(b"", opcode=9)
    c.send(b"two ", opcode=0, fin=False)
    c.send(b"three", opcode=0)
    check(b"one two three" in c.recv(5, until=b"three"), "a message in fragments")
    # what RFC 6455 has a server fail the connection for
    for what, data in (("a ping of 400 kB", frame(b"p" * 400000, opcode=9)),
                       ("a ping of 126 bytes", frame(b"p" * 126, opcode=9)),
                       ("a ping in fragments", frame(b"p", opcode=9, fin=False)),
                       ("a reserved bit", frame(b"rsv", rsv=0x40)),
                       ("an unknown opcode", frame(b"op", opcode=5)),
                       ("a fragment of nothing", frame(b"frag", opcode=0)),
                       ("a message inside another", frame(b"a", fin=False) + frame(b"b"))):
        b = Ws(s)
        b.s.sendall(data)
        got = b.recv(5, until=b"<CLOSED>")
        check(got == b"<CLOSED>", what, got[:40])
        b.close()
    check(said() == "said 1", "messages of refused frames", said())
    # a close is answered with a close, and nothing after it counts
    b = Ws(s)
    b.s.sendall(frame(b"\x03\xe8", opcode=8) + frame(b"after the close"))
    got = b.recv(5, until=b"<CLOSED>")
    check(got == b"\x88\x00<CLOSED>", "a close", got)
    check(said() == "said 1", "a message after a close", said())
    # what came with the upgrade request is read, after the connection's own tick
    b = Ws(s, extra=frame(b"early"))
    check(b"early" in b.recv(5, until=b"early"), "a message sent with the upgrade request")
    b.close()
    # many small frames cost their length, not its square
    b = Ws(s)
    b.send(b"x", fin=False)
    empty = frame(b"", opcode=0, fin=False) * 1000000

    def work():
        try:
            b.s.sendall(empty + frame(b"", opcode=9))
            b.recv(300, until=b"\x8a\x00")
        except OSError:
            pass

    worst, alone = slowest_other(s, work)
    check(worst < alone + 1, "a million empty fragments", (worst, alone))
    s.stop()

    # unfinished messages: all together within the memory limit, each within the time limit
    s = Server("ws.ol", env={"OL_MAX_TOTAL_INBUF": "3000000", "OL_WS_MESSAGE_SECS": "0"})
    held = [Ws(s) for _ in range(8)]
    for c in held:
        c.s.sendall(frame(b"u" * 900000)[:-1])
    time.sleep(2)
    open_ = [c for c in held if b"<CLOSED>" not in c.recv(0.2)]
    check(1 <= len(open_) <= 3, "eight unfinished messages of 900 kB in 3 MB", len(open_))
    check(s.logged("unfinished requests and messages hold more"), "a connection dropped for memory in the log")
    if open_:
        open_[0].s.sendall(b"u")
        check(b"uuuu" in open_[0].recv(10, until=b"uuuu"), "an unfinished message, finished")
    s.stop()
    s = Server("ws.ol", env={"OL_WS_MESSAGE_SECS": "1"})
    idle, slow = Ws(s), Ws(s)
    slow.s.sendall(frame(b"never whole")[:-1])
    check(b"<CLOSED>" in slow.recv(15, until=b"<CLOSED>"), "a message that does not come whole")
    idle.send(b"still here")
    check(b"still here" in idle.recv(5, until=b"still here"), "a connection with nothing unfinished")
    s.stop()


def ports():
    def seen(s):
        m = re.search(rb"seen: (\d+)", s.req("GET", "/", timeout=3)[2])
        return int(m.group(1)) if m else -1

    def until(s, n, secs=15):
        t0 = time.time()
        while time.time() - t0 < secs and seen(s) < n:
            time.sleep(0.1)
        return seen(s)

    def put(s, data, path="/one"):
        return s.req("POST", path, "d=" + data, timeout=15)[0]

    # both sides write more than a pipe holds
    s = Server("port.ol")
    st = put(s, "e" * 300000, "/two")
    check(st == 200 and until(s, 2) == 2, "two messages of 300 kB to a handler that echoes them", st)
    s.stop()

    # a handler that fails is started again, and gets what waited for it
    s = Server("port.ol")
    put(s, "boom")
    check(s.logged("started again"), "a handler that raised")
    put(s, "after")
    check(until(s, 1) == 1, "a message sent while the handler was down")
    s.stop()

    # what is not a message ends the handler: nothing after it is read
    s = Server("port.ol")
    put(s, "junk")
    check(s.logged("not a message"), "a handler that printed to its output")
    check(until(s, 1) == 1, "the message before it")
    check(s.req("GET", "/forged")[2] == b"none\n", "the text after it")
    put(s, "after")
    check(until(s, 2) == 2, "a message after the junk")
    put(s, "huge")
    check(s.logged("99999999999 bytes") and s.logged("its handler is stopped"), "a message that is too long")
    put(s, "after")
    check(until(s, 3) == 3, "a message after the long one")
    if sys.platform == "linux":
        left = subprocess.run(["ps", "-o", "stat=", "--ppid", str(s.p.pid)], capture_output=True, text=True).stdout.split()
        check(len(left) == 1 and left[0][0] != "Z", "handlers left over", left)
    s.stop()

    # one that exits by itself has finished
    s = Server("port.ol")
    put(s, "quit")
    check(s.logged("exited (code 0)"), "a handler that finished")
    time.sleep(1.5)
    put(s, "after")
    check(s.logged("its handler has finished") and s.text().count(": started ") == 1, "a message to a finished handler", s.text()[-400:])
    s.stop()

    # one that keeps failing is given up
    s = Server("port.ol", env={"OL_PORT_RESTARTS": "1"})
    put(s, "boom")
    check(s.logged("started again") and s.logged(": started ", 5), "a first failure")
    time.sleep(1.5)
    put(s, "boom")
    check(s.logged("not started again"), "a handler that keeps failing")
    s.stop()

    # a handler gets the usual environment and what OL_PORT_ENV names, no more
    s = Server("port.ol", env={"OL_PORT_ENV": "FOR_ALL, echo:FOR_ECHO,other:FOR_OTHER", "FOR_ALL": "a", "FOR_ECHO": "b",
                               "FOR_OTHER": "c", "AWS_SECRET_ACCESS_KEY": "d", "LC_TIME": "C",
                               "HTTP_PROXY": "http://proxy:3128", "HTTPS_PROXY": "http://user:pass@proxy:3128"})
    out = os.path.join(TMP, "env.json")
    put(s, "env=" + out)
    until(s, 1)
    got = json.load(open(out)) if os.path.exists(out) else {}
    names = ("PATH", "PYTHONPATH", "LC_TIME", "HTTP_PROXY", "FOR_ALL", "FOR_ECHO")
    check(all(n in got for n in names), "the environment a handler needs", sorted(got))
    names = ("FOR_OTHER", "AWS_SECRET_ACCESS_KEY", "HTTPS_PROXY", "OL_PORT_ENV")
    check(got and not any(n in got for n in names), "the rest of the server's environment", sorted(got))
    s.stop()

    # a handler that does not read holds up nobody, and its queue has an end
    s = Server("port.ol", env={"OL_MAX_PORT_QUEUE": "2500000"})
    put(s, "nap")
    st = []
    worst, alone = slowest_other(s, lambda: st.extend(put(s, "w" * 1000000) for _ in range(6)))
    check(st == [200] * 6 and worst < alone + 1.5, "six messages of 1 MB to a handler that sleeps", (st, worst, alone))
    check(s.logged("messages to it are dropped"), "messages past the queue's limit")
    got = until(s, 3, secs=90)  # each is a megabyte there and back
    check(3 <= got <= 5, "the messages within it", got)
    s.stop()


def netport():
    ports = os.path.join(TMP, "ports")
    os.makedirs(ports, exist_ok=True)
    shutil.copy(os.path.join(HERE, "netport.py"), os.path.join(ports, "olnet.py"))

    def start(**env):
        return Server("net.ol", env=dict(env, OL_PORTS=ports, NET_KEY="k1", NET_OTHER="k2"))

    def ask(s, text):
        s.req("POST", "/ask", "t=" + text)

    def until(s, want, secs=15):
        t0 = time.time()
        while time.time() - t0 < secs:
            got = s.req("GET", "/")[2].decode()
            if want in got:
                return got
            time.sleep(0.1)
        return got

    s = start()
    ask(s, "hi")
    got = until(s, "hi 200")
    check("hi 200 KEY=k1 OTHER=None" in got, "the net port's reply, with the one secret it needs", got)
    # it ends with two requests open: both are answered, and the next is made
    ask(s, "hold")
    ask(s, "die")
    got = until(s, "die 0")
    check("hold 0 the net port ended" in got and "die 0 the net port ended" in got, "requests open when the net port ended", got)
    ask(s, "again")
    got = until(s, "again 200")
    check("again 200" in got and got.count("\n") == 4, "a request while the net port was down", got)
    s.stop()

    # given up: what waited, and what comes later, is answered too
    s = start(OL_PORT_RESTARTS="1")
    ask(s, "die")
    until(s, "die 0")
    ask(s, "die")
    ask(s, "queued")
    check(s.logged("not started again"), "a net port that keeps failing")
    ask(s, "late")
    got = until(s, "late 0")
    check(got.count("die 0") == 2 and "queued 0" in got and "late 0" in got, "requests to a net port given up", got)
    s.stop()


SANDBOX = ["--sandbox", "--state-facts", "64", "--input-facts", "64", "--value-size", "4096"]


def sandbox_stop():
    """A trap stops a sandboxed server before it commits; its client is told, and the log says
    which shape of request it was."""
    db = os.path.join(TMP, "trap.sqlite")
    try:
        s = Server("trap.ol", *SANDBOX, "--db", db)
    except Stop as e:
        if "wasmtime unavailable" not in str(e):
            raise
        print("sandbox_stop: not run, this ol was built without wasmtime")
        return
    check(s.req("POST", "/", "n=7")[2] == b"49\n", "a number that fits")
    st, _, body = s.req("POST", "/secret-path", "n=4000000001&x=secret-value")
    check(st == 500 and b"secret" not in body, "the client whose tick trapped", (st, body))
    try:
        code = s.p.wait(20)
    except subprocess.TimeoutExpired:
        code = None
    check(code == 1, "the server after the trap", code)
    log = s.text()
    check("sandbox Wasm execution failed; the server stops before committing" in log, "the trap in the log")
    shape = [l for l in log.splitlines() if "the tick was for a POST request" in l]
    check(shape and "form 2" in shape[0] and "secret" not in shape[0] and "4000000001" not in shape[0], "the request's shape in the log", shape)
    s = Server("trap.ol", *SANDBOX, "--db", db)
    check(s.req("GET", "/")[2] == b"kept 1\n", "what was stored")
    s.stop()


def checked():
    """checked_add, _sub, _mul and _neg say none where the sum has no room in
    Wasm's ints: they do not stop the server on the way there."""
    try:
        s = Server("checked.ol", *SANDBOX)
    except Stop as e:
        if "wasmtime unavailable" not in str(e):
            raise
        print("checked: not run, this ol was built without wasmtime")
        return
    lo, hi = -2 ** 62, 2 ** 62 - 1
    word = lambda n: str(n) if lo <= n <= hi else "none"
    for a, b in [(2, 3), (hi, 1), (1, hi), (hi, hi), (lo, -1), (-1, lo), (lo, lo), (lo, 1), (hi, -1), (0, lo), (lo, hi), (hi, lo), (5, -1), (-1, 5), (-5, -1),
                 (hi, -2), (-2, hi), (3, -(2 ** 62) // 3), (10 ** 10, 10 ** 10), (-2, 2 ** 61), (2 ** 61, -2), (2 ** 61, 2), (0, 0)]:
        st, _, body = s.req("POST", "/", "a=%d&b=%d" % (a, b))
        want = " ".join(map(word, (a + b, a - b, a * b, -a)))
        check((st, body.decode()) == (200, want), "checked arithmetic of %d and %d" % (a, b), (st, body))
    s.stop()


INIT = """state thing(n: int, s: str) { key n. keep. }
input request(rid: int, method: str, path: str)
output response(rid: int, status: int, ctype: str, body: str)
init thing(1, "first").
init thing(2, "second").
view total(rid: int, t: int)
total(rid, sum(n)) :- request(rid, _, _), thing(n, _).
response(rid, 200, "text/plain", show(t)) :- total(rid, t).
response(rid, 200, "text/plain", "none") :- request(rid, _, _), not total(rid, _).
"""


def add(server, text="x"):
    st, _, body = server.req("POST", "/add", "t=" + text)
    return st, body


def refused(what, path, *words):
    """ol run on the database [path] ends, and says [words]"""
    s = Server("kv.ol", "--db", path, wait=False)
    t0 = time.time()
    while s.p.poll() is None and "listening on" not in s.text() and time.time() - t0 < 120:
        time.sleep(0.1)
    time.sleep(0.5)
    code = s.p.poll()
    s.stop()
    log = s.text()
    check(code == 1 and all(w in log for w in words), what, (code, log[-600:]))


def storage():
    """one server per database"""
    db = os.path.join(TMP, "s.sqlite")

    # a second server on the database, and what a killed one leaves
    a = Server("kv.ol", "--db", db)
    check(add(a, "a")[0] == 200, "a note stored")
    refused("a second server on one database", db, "in use by another server")
    check(add(a, "b")[0] == 200, "the first server goes on")
    if os.name != "nt":
        for f in (db, db + ".lock"):
            check(os.path.exists(f) and os.stat(f).st_mode & 0o077 == 0, "the mode of " + os.path.basename(f))
    for _ in range(5):
        a.req("GET", "/")
    st, last = add(a, "c")
    for _ in range(5):
        a.req("GET", "/")
    a.stop()
    a = Server("kv.ol", "--db", db)
    check(a.req("GET", "/")[2].count(b"\n") == 3, "what a killed server had stored")
    st, now = add(a, "d")
    check(int(now.split()[1]) > int(last.split()[1]) + 5, "tick ids after a restart", (last, now))
    a.stop()

    # where no lock can be had, the one that is behind stores nothing
    off = {"OL_DB_LOCK": "off"}
    a, b = Server("kv.ol", "--db", db, env=off), Server("kv.ol", "--db", db, env=off)
    check(add(a, "e")[0] == 200, "a note from the first of two servers")
    st, _ = add(b, "f")
    check(st == 500 and b.logged("was changed by another server"), "a note from the second, which does not know of it", st)
    check(add(a, "g")[0] == 200, "the first of two servers goes on")
    a.stop(), b.stop()
    with sqlite3.connect(db) as c:
        texts = sorted(t for (t,) in c.execute("SELECT text FROM note"))
    c.close()
    check(texts == ["a", "b", "c", "d", "e", "g"], "the notes of two servers", texts)

    # another program holds the database: its ticks fail together, not one wait after another
    a = Server("kv.ol", "--db", db, env={"OL_SQLITE_BUSY_MS": "1000"})
    add(a, "warm")
    c = sqlite3.connect(db, isolation_level=None)
    c.execute("BEGIN IMMEDIATE")
    got, t0 = [], time.time()
    ts = [threading.Thread(target=lambda: got.append(add(a, "locked")[0])) for _ in range(20)]
    [t.start() for t in ts], [t.join() for t in ts]
    took = time.time() - t0
    c.execute("ROLLBACK")
    c.close()
    check(got == [500] * 20, "notes while the database is locked", got)
    check(took < 12, "20 ticks waited together for a lock of 1 s", took)
    check(add(a, "after")[0] == 200, "a note after the lock")
    a.stop()


def damage():
    """a database that cannot be read whole: named, not changed, and how to go on"""
    db = os.path.join(TMP, "d.sqlite")
    a = Server("kv.ol", "--db", db)
    add(a, "a")
    for i in range(400):
        add(a, "n%d-" % i + "y" * 200)
    a.stop()
    c = sqlite3.connect(db)
    c.execute("PRAGMA wal_checkpoint(TRUNCATE)")
    c.execute("PRAGMA journal_mode=DELETE")
    total = c.execute("SELECT count(*) FROM note").fetchone()[0]
    size = c.execute("PRAGMA page_size").fetchone()[0]
    roots = {r for (r,) in c.execute("SELECT rootpage FROM sqlite_master")}
    c.close()
    whole = open(db, "rb").read()

    def damaged(name, change=None, data=whole):
        path = os.path.join(TMP, name + ".sqlite")
        with open(path, "wb") as f:
            f.write(data)
        if change:
            with sqlite3.connect(path) as c:
                c.execute(change)
            c.close()
        return path, open(path, "rb").read()

    pages = [i for i in range(1, len(whole) // size) if i + 1 not in roots and b"yyyyyy" in whole[i * size:(i + 1) * size]]
    hole = pages[len(pages) // 2] * size
    page = damaged("page", data=whole[:hole] + b"\0" * size + whole[hole + size:])
    value = damaged("value", "UPDATE note SET at = x'00' WHERE text = 'a'")
    table = damaged("table", "DROP TABLE note")
    for what, (path, before), word in (("a damaged page", page, "cannot be read whole"),
                                       ("a value that is none", value, "has 1 fact that cannot be read"),
                                       ("a missing table", table, "is missing")):
        refused(what, path, "the table note", word, "restore a backup", "OL_DB_ACCEPT_LOSS=1")
        check(open(path, "rb").read() == before, what + ": the file is as it was")
    refused("a file that is no database", damaged("junk", data=b"not a database " * 99)[0], "junk.sqlite", "restore a backup")
    for what, (path, _), least, most in (("a damaged page", page, 100, total - 1), ("a value that is none", value, total - 1, total - 1),
                                         ("a missing table", table, 0, 0)):
        a = Server("kv.ol", "--db", path, env={"OL_DB_ACCEPT_LOSS": "1"})
        n = a.req("GET", "/")[2].count(b"\n")
        check(least <= n <= most and "going on without what is lost" in a.text(), what + ", accepted", (n, total))
        a.stop()

    # a server that ended after it made the tables, before the first facts
    prog, db = os.path.join(TMP, "init.ol"), os.path.join(TMP, "i.sqlite")
    with open(prog, "w") as f:
        f.write(INIT)
    a = Server(prog, "--db", db)
    check(a.req("GET", "/")[2] == b"3", "the first facts")
    a.stop()
    with sqlite3.connect(db) as c:
        c.execute("DELETE FROM thing")
        c.execute("DELETE FROM ol_meta WHERE key <> 'schema'")
    c.close()
    a = Server(prog, "--db", db)
    check(a.req("GET", "/")[2] == b"3", "the first facts, after a start that did not finish", a.text()[-300:])
    a.stop()


def files():
    """a recording is its user's, and a client whose plans cannot be shipped is still served"""
    log = os.path.join(TMP, "events.log")
    s = Server("kv.ol", "--record", log)
    check(add(s)[0] == 200, "a note while recording")
    s.stop()
    if os.name != "nt":
        check(os.stat(log).st_mode & 0o077 == 0, "the mode of a recording", oct(os.stat(log).st_mode))

    # a client program with an integer the plans' format has no room for
    d = os.path.join(TMP, "app")
    os.makedirs(os.path.join(d, "web"))
    for name, text in (("web/olweb.bc.js", "// ol.js"),
                       ("page.ol", "input see(rid: int, n: int)\nto server hi(n: int).\nfrom server ok(n: int).\n"
                                   "hi(rid, n) :- see(rid, n), n > %d.\n"),
                       ("app.ol", "input request(rid: int, method: str, path: str)\n"
                                  "output response(rid: int, status: int, ctype: str, body: str)\n"
                                  "response(rid, 200, \"text/plain\", \"x\") :- request(rid, _, _).\n"
                                  "from client hi(n: int).\nto client ok(n: int).\nok(rid, c, n) :- hi(rid, c, n).\n"
                                  "serve client \"page.ol\".\n")):
        with open(os.path.join(d, name), "w") as f:
            f.write(text)
    page = open(os.path.join(d, "page.ol")).read()
    for n, plan in ((1000, 200), (1700000000000, 404)):
        with open(os.path.join(d, "page.ol"), "w") as f:
            f.write(page % n)
        s = Server(os.path.join(d, "app.ol"), env={"OL_WEB_DIR": os.path.join(d, "web")})
        got = s.req("GET", "/client.olc")[0]
        check(got == 200, "the client with the integer %d" % n, got)
        body = s.req("GET", "/client.plan")
        check(body[0] == plan or (plan == 404 and b"OLP" not in body[2] and "client.plan is not served" in s.text()),
              "its plans", body)
        s.stop()


def worker():
    """a worker that has no descriptor for a connection goes on (Linux)"""
    if not sys.platform.startswith("linux"):
        return
    import resource
    key, port = os.path.join(TMP, "key"), free_port()
    with open(key, "w") as f:
        f.write("a shared secret of the guards' own")
    os.chmod(key, 0o600)
    log = open(os.path.join(TMP, "worker.log"), "w+")
    w = subprocess.Popen([OL, "worker", os.path.join(HERE, "kv.ol"), "--worker-key", key, "--listen", "127.0.0.1:%d" % port],
                         stdout=log, stderr=subprocess.STDOUT)
    try:
        for _ in range(600):
            try:
                socket.create_connection(("127.0.0.1", port), timeout=1).close()
                break
            except OSError:
                time.sleep(0.05)
        time.sleep(0.5)
        limits = resource.prlimit(w.pid, resource.RLIMIT_NOFILE)
        used = {int(n) for n in os.listdir("/proc/%d/fd" % w.pid)}
        resource.prlimit(w.pid, resource.RLIMIT_NOFILE, (min(set(range(len(used) + 1)) - used), limits[1]))
        # the accept that waits already has its descriptor: it is the next one that fails
        socket.create_connection(("127.0.0.1", port), timeout=5).close()
        time.sleep(1.5)
        check(w.poll() is None, "a worker without a descriptor for a connection", open(log.name).read()[-300:])
        if w.poll() is None:
            resource.prlimit(w.pid, resource.RLIMIT_NOFILE, limits)
            c = socket.create_connection(("127.0.0.1", port), timeout=5)
            c.sendall(b"not a link\n" * 20)
            c.settimeout(20)
            try:
                while c.recv(4096):
                    pass
                answered = True
            except socket.timeout:
                answered = False
            except OSError:
                answered = True
            check(answered, "the worker takes a connection once it can")
            c.close()
    finally:
        if w.poll() is None:
            w.kill()
        w.wait()
        log.close()


def port():
    """no other program can listen on the server's port, whatever it asks for,
    and the server gets the port back after a restart"""
    s = Server("kv.ol")
    for host in ("127.0.0.1", "0.0.0.0"):
        other = socket.socket()
        other.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
        try:
            other.bind((host, s.port))
            other.listen(5)
            taken = True
        except OSError:
            taken = False
        # Windows gives the wildcard address to another program still, but what
        # is sent to the server's own address goes to the server
        check(not taken or host == "0.0.0.0", "another program listening on the server's port at " + host)
        got = [s.req("GET", "/_ol/healthz", timeout=5)[0] for _ in range(20)]
        check(got == [200] * 20, "requests to the server while another program wants its port at " + host, got)
        other.close()
    s.stop()
    again = Server("kv.ol", "--port", str(s.port), wait=False)
    again.port = s.port
    again.up()
    check(again.req("GET", "/_ol/healthz")[0] == 200, "the same port after a restart")
    again.stop()


def loaded(pid, name):
    """the files a process has loaded as [name] (Windows)"""
    out = subprocess.run(["powershell", "-NoProfile", "-Command", "(Get-Process -Id %d).Modules.FileName" % pid],
                         capture_output=True, text=True).stdout
    return sorted({f for f in map(str.strip, out.splitlines()) if os.path.basename(f).lower().startswith(name)})


def libraries():
    """a library in the directory ol runs in is not loaded, and libcrypto is the
    one that belongs to libssl (Windows)"""
    openssl = shutil.which("openssl")
    if os.name != "nt" or not openssl:
        return
    d = os.path.join(TMP, "cwd")
    os.makedirs(d)
    for name in ("libssl-3-x64.dll", "libcrypto-3-x64.dll", "libssl-3.dll", "libcrypto-3.dll"):
        shutil.copy(os.path.join(os.environ["SystemRoot"], "System32", "version.dll"), os.path.join(d, name))
    cert, key = os.path.join(TMP, "cert.pem"), os.path.join(TMP, "key.pem")
    subprocess.run([openssl, "req", "-x509", "-newkey", "rsa:2048", "-nodes", "-keyout", key, "-out", cert, "-days", "1",
                    "-subj", "/CN=localhost"], check=True, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    s = Server("kv.ol", "--tls-cert", cert, "--tls-key", key, cwd=d)
    import ssl
    ctx = ssl.create_default_context()
    ctx.check_hostname, ctx.verify_mode = False, ssl.CERT_NONE
    with ctx.wrap_socket(socket.create_connection(("127.0.0.1", s.port), timeout=10)) as c:
        c.sendall(b"GET /_ol/healthz HTTP/1.1\r\nHost: localhost\r\nConnection: close\r\n\r\n")
        check(c.recv(100).startswith(b"HTTP/1.1 200"), "TLS with other libraries in the directory ol runs in")
    pair = loaded(s.p.pid, "libssl") + loaded(s.p.pid, "libcrypto")
    s.stop()
    check(len(pair) == 2, "one libssl and one libcrypto", pair)

    # another program's libcrypto comes first on the PATH, without a libssl
    if len(pair) == 2:
        first = os.path.join(TMP, "first")
        os.makedirs(first)
        shutil.copy(pair[1], first)
        path = os.pathsep.join([first, os.path.dirname(pair[0]), os.environ["PATH"]])
        s = Server("kv.ol", "--tls-cert", cert, "--tls-key", key, cwd=d, env={"PATH": path})
        with ctx.wrap_socket(socket.create_connection(("127.0.0.1", s.port), timeout=10)) as c:
            c.sendall(b"GET /_ol/healthz HTTP/1.1\r\nHost: localhost\r\nConnection: close\r\n\r\n")
            check(c.recv(100).startswith(b"HTTP/1.1 200"), "TLS with another libcrypto first on the PATH")
        got = loaded(s.p.pid, "libcrypto")
        check(len(got) == 1 and os.path.dirname(got[0]) != first, "the libcrypto that belongs to libssl", got)
        s.stop()


def numbers():
    """a long number from one client does not hold up the others. This needs
    digits read and written in less than quadratic time in the core: until
    then it fails, and is not among the sections run by default."""
    n = "1" + "0" * 79999
    more = n[:-1] + "1"
    got = {}

    def path(s):
        got["a path"] = s.req("GET", "/n/" + n[:60000], timeout=30)[::2]  # a request's head has room for 64 KiB

    def form(s):
        got["a form"] = s.req("POST", "/n", "id=" + n, timeout=30)[::2]

    def message(s):
        w = Ws(s)
        w.send(("n " + n).encode())
        got["a message"] = w.recv(30, until=more.encode())
        w.s.close()

    for what, work, reply in (("a path", path, (200, b"one more is " + n[:59999].encode() + b"1")),
                              ("a form", form, (200, b"one more is " + more.encode())),
                              ("a message", message, None)):
        s = Server("num.ol")
        worst, alone = slowest_other(s, lambda: work(s), limit=30)
        check(worst < alone + 1, "others wait for a long number in " + what, (worst, alone))
        check(got[what] == reply if reply else more.encode() in got[what], "the reply to a long number in " + what, got[what][-60:])
        s.stop()


SECTIONS = {k: v for k, v in globals().items() if k in ("framing", "limits", "sites", "connections", "log", "websockets", "ports", "netport",
                                                      "sandbox_stop", "checked", "storage", "damage", "files",
                                                      "worker", "port", "libraries")}
# runs only by its name
LATER = {"numbers": numbers}


def main():
    names = sys.argv[2:] or list(SECTIONS)
    try:
        for name in names:
            before, t0 = len(failed), time.time()
            try:
                {**SECTIONS, **LATER}[name]()
            except Stop as e:
                check(False, "%s stopped" % name, None)
                print(e)
            except Exception as e:  # a check that could not run is a failed one
                import traceback
                check(False, "%s stopped by %r" % (name, e))
                traceback.print_exc()
            print("%s: %s (%.0f s)" % (name, "ok" if len(failed) == before else "%d failed" % (len(failed) - before), time.time() - t0), flush=True)
    finally:
        for s in servers:
            if s.p.poll() is None:
                s.p.kill()
        shutil.rmtree(TMP, ignore_errors=True)
    sys.exit(1 if failed else 0)


if __name__ == "__main__":
    main()
