"""olnet: the platform's net port, which makes a program's `to net` requests.

Trusted, like the rest of the platform's I/O, and kept small. The runtime
starts it with every request's contract (method, URL, headers, fixed fields,
and the names of the fields the program fills in) as JSON in argv[1]. For each
request fact the program sends (its free fields only), it:

- builds the request from the contract alone: the program never supplies a
  URL, a header or a secret. Secrets (`secret NAME` in a header) are read from
  the environment variable NAME, here, and never enter the program.
- sends the fields, and the contract's fixed fields, as a JSON object (POST,
  PUT, PATCH) or as the query string (GET, DELETE).
- refuses redirects: a reply that points elsewhere is the reply, so a request
  (and its secret) only ever goes to the contract's URL.
- sends the reply back as the event NAME_reply(fields..., status, body), the
  fields exactly as the program sent them. Status 0 means no reply (the body
  says why). A body is cut at 1 MiB, and every exact copy of a secret in it
  is masked with asterisks first, so an endpoint that echoes its headers
  cannot hand a secret back to the program. An endpoint that sends it back
  encoded (base64, percent-encoding) can: only send secrets to endpoints you
  trust with them.

A contract with a streamed reply (`reply stream sse` or `reply stream lines`)
gets a 2xx reply piece by piece: each server-sent event's data, or each line,
comes back as NAME_chunk(fields..., seq, status, piece), seq counting from 0.
NAME_reply(fields..., status, "") then ends the stream (status 0 and the
reason, if it broke). A reply that is not 2xx is not streamed: it comes back
whole, as any other.

- One piece at a time: after sending a piece the port reads no more of that
  stream from the network until the runtime has run the piece's tick. The
  runtime says so with the message "%ack", one for every message the port
  sent, in order. So a fast or endless stream costs the port one piece of
  memory, and the service is slowed to the program's pace by TCP.
- A piece is at most the contract's `frame` bytes (the runtime's value size);
  a longer one is cut there, at a character boundary, and the rest dropped.
  Secrets are masked in every piece, before it is cut.
- NAME_stop(fields...) from the program closes the stream with those fields;
  NAME_reply follows. A request with the fields of a stream that is still
  open is not made. At most MAX_STREAMS streams are open at once, and a
  stream that sends nothing for STREAM_IDLE seconds is closed.

Messages use ol's wire format ("name field field ...": integers in decimal,
t/f, strings as <bytes>:<bytes>), each framed as its length, a newline, then
the message.
"""

import collections
import http.client
import ipaddress
import json
import re
import os
import socket
import sys
import threading
import time
import urllib.error
import urllib.parse
import urllib.request

MAX_BODY = 1 << 20
TIMEOUT = 30
MAX_STREAMS = 64
MAX_REQUESTS = 64
STREAM_IDLE = 60

req_slots = threading.BoundedSemaphore(MAX_REQUESTS)


def decode(data):
    """(name, fields) of a message: ints, bools, and strings as bytes."""
    i = data.find(b" ")
    if i < 0:
        return data.decode("utf-8", "replace"), []
    name, i = data[:i].decode("utf-8", "replace"), i + 1
    fields = []
    while i < len(data):
        j = i
        if data[j:j + 1] in (b"t", b"f") and (j + 1 == len(data) or data[j + 1:j + 2] == b" "):
            fields.append(data[j:j + 1] == b"t")
            i = j + 2
            continue
        k = j
        if data[k:k + 1] == b"-":
            k += 1
        while k < len(data) and 48 <= data[k] <= 57:
            k += 1
        if data[k:k + 1] == b":":
            n = int(data[j:k])
            fields.append(data[k + 1:k + 1 + n])
            i = k + 1 + n + 1
        else:
            fields.append(int(data[j:k]))
            i = k + 1
    return name, fields


def enc(v):
    if isinstance(v, bool):
        return b"t" if v else b"f"
    if isinstance(v, int):
        return str(v).encode()
    if isinstance(v, str):
        v = v.encode("utf-8")
    return str(len(v)).encode() + b":" + v


out_lock = threading.Lock()
# one for each message sent and not yet acknowledged, oldest first: set when
# the runtime has run the message's tick
unacked = collections.deque()


def send(name, fields):
    """Sends a message; the event it returns is set once its tick has run."""
    msg = name.encode() + b"".join(b" " + enc(f) for f in fields)
    done = threading.Event()
    with out_lock:
        unacked.append(done)
        sys.stdout.buffer.write(str(len(msg)).encode() + b"\n" + msg)
        sys.stdout.buffer.flush()
    return done


def acked():
    with out_lock:
        done = unacked.popleft() if unacked else None
    if done is not None:
        done.set()


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None


class SandboxSafeProxyHandler(urllib.request.ProxyHandler):
    """Never detour pinned sandbox requests through environment HTTP proxies."""
    def proxy_open(self, req, proxy, type):
        if getattr(req, "_ol_pinned_addrs", None) is not None:
            return None
        return super().proxy_open(req, proxy, type)


def _connect_pinned(pinned_addrs, timeout, source_address=None):
    if not pinned_addrs:
        raise OSError("no validated addresses available for request")
    last_err = None
    for family, socktype, proto, sockaddr in pinned_addrs:
        sock = None
        try:
            sock = socket.socket(family, socktype, proto)
            if timeout is not socket._GLOBAL_DEFAULT_TIMEOUT and timeout is not None:
                sock.settimeout(timeout)
            if source_address:
                sock.bind(source_address)
            sock.connect(sockaddr)
            return sock
        except OSError as exc:
            last_err = exc
            if sock is not None:
                try:
                    sock.close()
                except OSError:
                    pass
    raise last_err if last_err is not None else OSError("connection failed")


class PinnedHTTPConnection(http.client.HTTPConnection):
    def __init__(self, host, port=None, timeout=socket._GLOBAL_DEFAULT_TIMEOUT,
                 source_address=None, blocksize=8192, pinned_addrs=None):
        super().__init__(host, port=port, timeout=timeout,
                         source_address=source_address, blocksize=blocksize)
        self._pinned_addrs = pinned_addrs

    def connect(self):
        if self._pinned_addrs is None:
            return super().connect()
        self.sock = _connect_pinned(self._pinned_addrs, self.timeout, self.source_address)
        if self._tunnel_host:
            self._tunnel()


class PinnedHTTPSConnection(http.client.HTTPSConnection):
    def __init__(self, host, port=None, timeout=socket._GLOBAL_DEFAULT_TIMEOUT,
                 source_address=None, *, context=None, blocksize=8192, pinned_addrs=None):
        super().__init__(host, port=port, timeout=timeout,
                         source_address=source_address, context=context, blocksize=blocksize)
        self._pinned_addrs = pinned_addrs

    def connect(self):
        if self._pinned_addrs is None:
            return super().connect()
        sock = _connect_pinned(self._pinned_addrs, self.timeout, self.source_address)
        try:
            self.sock = sock
            if self._tunnel_host:
                self._tunnel()
                server_hostname = self._tunnel_host
            else:
                server_hostname = self.host
            self.sock = self._context.wrap_socket(sock, server_hostname=server_hostname)
        except Exception:
            try:
                sock.close()
            except OSError:
                pass
            self.sock = None
            raise


class PinnedHTTPHandler(urllib.request.HTTPHandler):
    def http_open(self, req):
        pinned = getattr(req, "_ol_pinned_addrs", None)
        return self.do_open(
            lambda host, **kw: PinnedHTTPConnection(host, pinned_addrs=pinned, **kw),
            req,
        )


class PinnedHTTPSHandler(urllib.request.HTTPSHandler):
    def https_open(self, req):
        pinned = getattr(req, "_ol_pinned_addrs", None)
        return self.do_open(
            lambda host, **kw: PinnedHTTPSConnection(host, pinned_addrs=pinned, **kw),
            req,
            context=self._context,
        )


opener = urllib.request.build_opener(
    SandboxSafeProxyHandler,
    NoRedirect,
    PinnedHTTPHandler,
    PinnedHTTPSHandler,
)


def parse_grants(text):
    """None means no sandbox; an explicit empty object grants no secrets."""
    grants = json.loads(text)
    if not isinstance(grants, dict) or any(
        not isinstance(k, str) or not k or not isinstance(v, str) or not v
        for k, v in grants.items()
    ):
        raise ValueError("secret grants must be an object of names and hosts")
    return {k: v.lower() for k, v in grants.items()}


def _is_disallowed_ip(addr, fail_closed=False):
    try:
        ip = ipaddress.ip_address(addr.split("%", 1)[0])
    except ValueError:
        return fail_closed
    mapped = getattr(ip, "ipv4_mapped", None)
    if mapped is not None:
        ip = mapped
    return (not ip.is_global or ip.is_private or ip.is_loopback or ip.is_link_local
            or ip.is_multicast or ip.is_reserved or ip.is_unspecified)


def _validate_url_syntax(url):
    target = urllib.parse.urlsplit(url)
    host = target.netloc.lower()
    if (target.scheme not in ("http", "https") or not host
            or target.username is not None or "\\" in url
            or any(ord(c) <= 32 or ord(c) == 127 for c in url)):
        raise PermissionError("disallowed request URL")
    return target, host


def check_url(url, grants, has_secret=False):
    target, host = _validate_url_syntax(url)
    pinned_addrs = None
    if grants is not None:
        if has_secret and target.scheme != "https" and os.environ.get("OL_NET_ALLOW_HTTP_SECRETS") != "1":
            raise PermissionError("secrets require an https:// URL in sandbox mode")
        allow_private = os.environ.get("OL_NET_ALLOW_PRIVATE") == "1"
        hostname = (target.hostname or "").lower()
        if not hostname:
            raise PermissionError("disallowed request URL")
        if not allow_private and (
            hostname == "localhost" or hostname.endswith(".localhost")
            or _is_disallowed_ip(hostname, fail_closed=False)
        ):
            raise PermissionError("private or loopback host refused in sandbox mode")
        port = target.port or (443 if target.scheme == "https" else 80)
        try:
            infos = socket.getaddrinfo(hostname, port, type=socket.SOCK_STREAM)
        except OSError as exc:
            raise PermissionError("host resolution failed in sandbox mode: %s" % exc) from exc
        if not infos:
            raise PermissionError("host resolution returned no addresses in sandbox mode")
        pinned_addrs = []
        for family, socktype, proto, _, sockaddr in infos:
            if not allow_private and _is_disallowed_ip(sockaddr[0], fail_closed=True):
                raise PermissionError("private or loopback host refused in sandbox mode")
            pinned_addrs.append((family, socktype, proto, sockaddr))
    return host, pinned_addrs


def check_secret_grant(name, url, grants):
    # Check before touching DNS or the environment. This is independent of the
    # compiler's check; argv[2] is supplied by the operator-facing runtime.
    if grants is not None:
        _, host = _validate_url_syntax(url)
        if grants.get(name) != host:
            raise PermissionError("the secret %s is not granted for this request's host" % name)


def secret(name, url, grants):
    check_secret_grant(name, url, grants)
    v = os.environ.get(name)
    if v is None:
        raise KeyError("the secret %s is not set (an environment variable of ol run)" % name)
    return v


def jsonable(v):
    return v.decode("utf-8", "replace") if isinstance(v, bytes) else v


def prepare(name, c, fields, grants, secrets):
    """The request of a contract and its fields; its secrets are added to secrets."""
    values = [(f, jsonable(v)) for f, v in zip(c["fields"], fields)] + [(f, v) for f, v in c["fixed"]]
    secret_names = [x for _, parts in c["headers"] for kind, x in parts if kind == "secret"]
    for sname in secret_names:
        check_secret_grant(sname, c["url"], grants)
    _, pinned_addrs = check_url(c["url"], grants, has_secret=bool(secret_names))
    headers = {}
    for h, parts in c["headers"]:
        text = ""
        for kind, x in parts:
            if kind == "secret":
                s = secret(x, c["url"], grants)
                secrets.append(s.encode("utf-8"))
                text += s
            else:
                text += x
        headers[h] = text
    url, data = c["url"], None
    if c.get("blob"):
        raise RuntimeError("the body of %s is a file of the blobs port, which ol run does not provide (ol build cloudflare does)" % name)
    template = c.get("body")
    if template is not None:
        # a template of the fields: each {{name}} is its value, JSON-encoded
        by_name = dict(values)
        data = re.sub(r"\{\{([A-Za-z_][A-Za-z0-9_]*)\}\}", lambda m: json.dumps(by_name[m.group(1)]), template).encode("utf-8")
        if not any(h.lower() == "content-type" for h in headers):
            headers["Content-Type"] = "application/json"
    elif c["method"] in ("GET", "DELETE"):
        query = urllib.parse.urlencode([(f, json.dumps(v) if isinstance(v, bool) else v) for f, v in values])
        if query:
            url += ("&" if "?" in url else "?") + query
    else:
        data = json.dumps(dict(values)).encode("utf-8")
        if not any(h.lower() == "content-type" for h in headers):
            headers["Content-Type"] = "application/json"
    req = urllib.request.Request(url, data=data, headers=headers, method=c["method"])
    req._ol_pinned_addrs = pinned_addrs
    return req


def request(name, c, fields, grants=None):
    secrets = []
    acquired = req_slots.acquire(blocking=False)
    if not acquired:
        send(name + "_reply", list(fields) + [0, ("too many concurrent requests (%d)" % MAX_REQUESTS).encode()])
        return
    try:
        req = prepare(name, c, fields, grants, secrets)
        # read a little past the cut, so a secret that starts before it is read whole
        extra = max((len(s) for s in secrets), default=0)
        try:
            with opener.open(req, timeout=TIMEOUT) as r:
                status, body = r.status, r.read(MAX_BODY + extra)
        except urllib.error.HTTPError as e:
            status, body = e.code, e.read(MAX_BODY + extra)
    except Exception as e:
        status, body = 0, str(e).encode("utf-8", "replace")
    finally:
        req_slots.release()
    # mask before cutting, with a mask of the same length: nothing shifts, so
    # every copy that starts before the cut is masked, and the rest is cut off
    for s in secrets:
        if s:
            body = body.replace(s, b"*" * len(s))
    send(name + "_reply", list(fields) + [status, body[:MAX_BODY]])


# ---------- streamed replies ----------

def lines_of(read, cap):
    """The lines of a body, as read(n) gives it (b"" at its end), without their
    line ends, each with whether a line end followed it (False only for what
    is left when the body ends). A line longer than cap bytes is cut there and
    the rest of it dropped, so no more than cap bytes and one read are held."""
    buf, skipping = b"", False
    while True:
        data = read(8192)
        if not data:
            if buf and not skipping:
                yield buf, False
            return
        buf += data
        while True:
            i = buf.find(b"\n")
            if i < 0:
                if skipping:
                    buf = b""
                elif len(buf) > cap:
                    yield buf[:cap], True
                    buf, skipping = b"", True
                break
            line, buf = buf[:i], buf[i + 1:]
            if skipping:
                skipping = False
                continue
            if line.endswith(b"\r"):
                line = line[:-1]
            yield line[:cap], True


def cut(piece, limit):
    """piece, at most limit bytes of it, not ending inside a UTF-8 character."""
    if len(piece) <= limit:
        return piece
    piece = piece[:limit + 1]
    i = len(piece) - 1
    while i > 0 and piece[i] & 0xC0 == 0x80:
        i -= 1
    return piece[:i]


def pieces(read, kind, limit, secrets=()):
    """The pieces of a streamed body: its non-empty lines ("lines"), or the
    data of its server-sent events ("sse": the data lines of each event,
    joined by newlines; an event ends at an empty line, and one the body ends
    inside is dropped). Each is masked, then cut to limit bytes."""
    # lines are held a little past the limit: a secret that starts before it is
    # masked whole, and the cut can find a character boundary
    extra = max((len(s) for s in secrets), default=0)

    def mask(b):
        for s in secrets:
            if s:
                b = b.replace(s, b"*" * len(s))
        return b

    if kind == "lines":
        for line, _ in lines_of(read, limit + extra + 4):
            if line:
                yield cut(mask(line), limit)
        return
    data, has = b"", False
    for line, ended in lines_of(read, limit + extra + 10):
        if not ended:
            return
        if not line:
            if has:
                yield cut(data, limit)
            data, has = b"", False
        elif line == b"data" or line.startswith(b"data:"):
            v = line[5:]
            if v.startswith(b" "):
                v = v[1:]
            v = mask(v)
            if len(data) <= limit:
                data = v if not has else data + b"\n" + v
            has = True


class Stream:
    def __init__(self):
        self.stopped = threading.Event()
        self.lock = threading.Lock()
        self.response = None

    def stop(self):
        self.stopped.set()
        with self.lock:
            r = self.response
        if r is not None:
            hang_up(r)


def hang_up(r):
    """Ends a reply being read, from another thread: the read returns."""
    try:
        r.fp.raw._sock.shutdown(socket.SHUT_RDWR)
    except Exception:
        try:
            r.close()
        except Exception:
            pass


streams = {}  # (request name, its fields) -> the open Stream
streams_lock = threading.Lock()


def open_stream(name, fields):
    """Registers a stream, or says why it cannot be opened (None: it already is)."""
    key = (name, tuple(fields))
    with streams_lock:
        if key in streams:
            return None, None
        if len(streams) >= MAX_STREAMS:
            return None, "too many open streams (%d)" % MAX_STREAMS
        st = streams[key] = Stream()
        return st, None


def stop_stream(name, fields):
    with streams_lock:
        st = streams.get((name, tuple(fields)))
    if st is not None:
        st.stop()


def stream(name, c, fields, st, grants=None):
    secrets = []
    status, body, r = 0, b"", None
    try:
        req = prepare(name, c, fields, grants, secrets)
        limit = max(1, min(int(c.get("frame") or MAX_BODY), MAX_BODY))
        try:
            r = opener.open(req, timeout=STREAM_IDLE)
        except urllib.error.HTTPError as e:
            # not streamed: the reply, whole
            extra = max((len(s) for s in secrets), default=0)
            status, body = e.code, e.read(MAX_BODY + extra)
            for s in secrets:
                if s:
                    body = body.replace(s, b"*" * len(s))
            body = body[:MAX_BODY]
            r = None
        if r is not None:
            with st.lock:
                st.response = r
            if st.stopped.is_set():
                hang_up(r)
            read = getattr(r, "read1", None) or r.read
            try:
                seq = 0
                for piece in pieces(read, c["stream"], limit, secrets):
                    if st.stopped.is_set():
                        break
                    done = send(name + "_chunk", list(fields) + [seq, r.status, piece])
                    seq += 1
                    # the next piece is read once this one's tick has run
                    done.wait()
                    if st.stopped.is_set():
                        break
                status = r.status
            except Exception as e:
                if st.stopped.is_set():
                    status = r.status
                else:
                    status, body = 0, ("the stream broke: " + str(e)).encode("utf-8", "replace")
    except Exception as e:
        status, body = 0, str(e).encode("utf-8", "replace")
    finally:
        if r is not None:
            try:
                r.close()
            except Exception:
                pass
        with streams_lock:
            streams.pop((name, tuple(fields)), None)
    send(name + "_reply", list(fields) + [status, body])


def main():
    contracts = json.loads(sys.argv[1])
    grants = parse_grants(sys.argv[2]) if len(sys.argv) > 2 else None
    inp = sys.stdin.buffer
    while True:
        head = inp.readline()
        if not head:
            return
        body = inp.read(int(head.strip() or 0))
        if body == b"%ack":
            acked()
            continue
        name, fields = decode(body)
        c = contracts.get(name)
        if c is None:
            base = name[:-5] if name.endswith("_stop") else None
            if base is not None and (contracts.get(base) or {}).get("stream"):
                stop_stream(base, fields)
            else:
                print("olnet: no contract for %s; dropped" % name, file=sys.stderr)
            continue
        if c.get("stream"):
            st, why = open_stream(name, fields)
            if st is not None:
                threading.Thread(target=stream, args=(name, c, fields, st, grants), daemon=True).start()
            elif why is not None:
                send(name + "_reply", list(fields) + [0, why.encode()])
            else:
                print("olnet: %s is already open with these fields; not sent again" % name, file=sys.stderr)
            continue
        threading.Thread(target=request, args=(name, c, fields, grants), daemon=True).start()


if __name__ == "__main__":
    main()
