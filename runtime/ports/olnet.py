"""olnet: the platform's net port, which makes a program's `to net` requests.

Trusted, like the rest of the platform's I/O, and kept small. The runtime
starts it with every request's contract (method, URL, headers, fixed fields,
and the names of the fields the program fills in) as JSON in argv[1]. For each
request fact the program sends (its free fields only), it:

- builds the request from the contract alone: the program never supplies a
  URL, a header or a secret. Secrets (`secret NAME` in a header) are read from
  the environment variable NAME, here, and never enter the program. A secret
  goes over https only (or to this machine, or to a host OL_NET_ALLOW_HTTP_SECRETS names; 1 is any).
  OL_NET_REWRITE, set by whoever runs ol, may rewrite contract URL prefixes as
  comma-separated `src=dst` pairs (e.g. to point staging or tests at a local mock)
  while preserving secret grants and URL validation.
- sets the headers that frame and route a request (Host, Content-Length, ...)
  itself, and refuses a contract that does.
- sends the fields, and the contract's fixed fields, as a JSON object (POST,
  PUT, PATCH) or as the query string (GET, DELETE).
- refuses redirects: a reply that points elsewhere is the reply, so a request
  (and its secret) only ever goes to the contract's URL.
- for a sandboxed program (argv[2] is there), goes only to public addresses,
  looked up once. OL_NET_ALLOW_PRIVATE, set by whoever runs ol, lets it reach
  others too: "1" for all of them, or the hosts (with their ports, as in the
  URL), separated by commas.
- gives up a request that has no whole reply DEADLINE seconds after it began,
  however the reply trickles in.
- sends the reply back as the event NAME_reply(fields..., status, body), the
  fields exactly as the program sent them. Status 0 means no reply (the body
  says why). A body is UTF-8 text (other bytes are replaced), cut at 1 MiB
  between characters, and every exact copy of a secret in it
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
  open is not made. At most MAX_STREAMS streams are open at once. A stream
  that sends nothing for STREAM_IDLE seconds, or no whole piece for PIECE_WAIT
  seconds while the port waits for one, is closed.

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
MAX_DIGITS = 4000  # of an integer in a request
TIMEOUT = 30  # one connect, or one read
DEADLINE = 60  # a whole request and its reply; of a stream, its status and headers
MAX_STREAMS = 64
MAX_REQUESTS = 64
STREAM_IDLE = 60
PIECE_WAIT = 300

req_slots = threading.BoundedSemaphore(MAX_REQUESTS)


class Digits(bytes):
    """An integer too long for a request, as the program sent it."""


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
            if n < 0 or k + 1 + n > len(data):
                raise ValueError("a string's length is wrong")
            fields.append(data[k + 1:k + 1 + n])
            i = k + 1 + n + 1
        elif data[k:k + 1] not in (b"", b" "):
            raise ValueError("neither a number nor a string")
        elif k - j > MAX_DIGITS:
            fields.append(Digits(data[j:k]))
            i = k + 1
        else:
            fields.append(int(data[j:k]))
            i = k + 1
    return name, fields


def enc(v):
    if isinstance(v, bool):
        return b"t" if v else b"f"
    if isinstance(v, int):
        return str(v).encode()
    if isinstance(v, Digits):
        return bytes(v)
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


# Sockets, and when each must be done. A connect or a read has its own timeout,
# but a peer that sends a byte now and then keeps within it for ever: one thread
# hangs up the late ones, which ends whatever is waiting for them.
due = {}
due_lock = threading.Lock()


def set_due(sock, when):
    """Hang sock up at when (on time.monotonic's clock); None: no more."""
    if sock is None:
        return
    with due_lock:
        due.pop(sock, None)
        if when is not None:
            due[sock] = when


def hang_up_late():
    now = time.monotonic()
    with due_lock:
        late = [s for s, when in due.items() if when <= now]
        for s in late:
            del due[s]
    for s in late:
        try:
            s.shutdown(socket.SHUT_RDWR)
        except OSError:
            pass


def watch_due():
    while True:
        time.sleep(0.25)
        hang_up_late()


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None


class SandboxSafeProxyHandler(urllib.request.ProxyHandler):
    """Never detour pinned sandbox requests through environment HTTP proxies."""
    def proxy_open(self, req, proxy, type):
        if getattr(req, "_ol_pinned_addrs", None) is not None:
            return None
        return super().proxy_open(req, proxy, type)


def _connect_pinned(pinned_addrs, timeout, source_address=None, deadline=None):
    if not pinned_addrs:
        raise OSError("no validated addresses available for request")
    last_err = None
    for family, socktype, proto, sockaddr in pinned_addrs:
        sock = None
        try:
            sock = socket.socket(family, socktype, proto)
            set_due(sock, deadline)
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


def _addresses(conn):
    """Where a connection goes: the addresses checked for it, or its host's."""
    if conn._pinned_addrs is not None:
        return conn._pinned_addrs
    return [(family, socktype, proto, sockaddr) for family, socktype, proto, _, sockaddr
            in socket.getaddrinfo(conn.host, conn.port, type=socket.SOCK_STREAM)]


class PinnedHTTPConnection(http.client.HTTPConnection):
    def __init__(self, host, port=None, timeout=socket._GLOBAL_DEFAULT_TIMEOUT,
                 source_address=None, blocksize=8192, pinned_addrs=None, deadline=None):
        super().__init__(host, port=port, timeout=timeout,
                         source_address=source_address, blocksize=blocksize)
        self._pinned_addrs = pinned_addrs
        self._deadline = deadline

    def connect(self):
        self.sock = _connect_pinned(_addresses(self), self.timeout, self.source_address, self._deadline)
        if self._tunnel_host:
            self._tunnel()


class PinnedHTTPSConnection(http.client.HTTPSConnection):
    def __init__(self, host, port=None, timeout=socket._GLOBAL_DEFAULT_TIMEOUT,
                 source_address=None, *, context=None, blocksize=8192, pinned_addrs=None, deadline=None):
        super().__init__(host, port=port, timeout=timeout,
                         source_address=source_address, context=context, blocksize=blocksize)
        self._pinned_addrs = pinned_addrs
        self._deadline = deadline

    def connect(self):
        sock = _connect_pinned(_addresses(self), self.timeout, self.source_address, self._deadline)
        try:
            self.sock = sock
            if self._tunnel_host:
                self._tunnel()
                server_hostname = self._tunnel_host
            else:
                server_hostname = self.host
            # the handshake too is within the deadline
            self.sock = self._context.wrap_socket(sock, server_hostname=server_hostname, do_handshake_on_connect=False)
            set_due(self.sock, self._deadline)
            self.sock.do_handshake()
        except Exception:
            try:
                sock.close()
            except OSError:
                pass
            self.sock = None
            raise


class PinnedHTTPHandler(urllib.request.HTTPHandler):
    def http_open(self, req):
        pinned, deadline = getattr(req, "_ol_pinned_addrs", None), getattr(req, "_ol_deadline", None)
        return self.do_open(
            lambda host, **kw: PinnedHTTPConnection(host, pinned_addrs=pinned, deadline=deadline, **kw),
            req,
        )


class PinnedHTTPSHandler(urllib.request.HTTPSHandler):
    def https_open(self, req):
        pinned, deadline = getattr(req, "_ol_pinned_addrs", None), getattr(req, "_ol_deadline", None)
        return self.do_open(
            lambda host, **kw: PinnedHTTPSConnection(host, pinned_addrs=pinned, deadline=deadline, **kw),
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


# Not the public network, whatever this Python says of them: a cloud host's own
# service (Azure's), and IPv6 and relay addresses that lead to an IPv4 one or to
# this site
NOT_PUBLIC = [ipaddress.ip_network(n) for n in (
    "168.63.129.16/32", "192.88.99.0/24", "fec0::/10",
    "64:ff9b::/96", "64:ff9b:1::/48", "2002::/16", "2001::/32")]


def _is_disallowed_ip(addr, fail_closed=False):
    try:
        ip = ipaddress.ip_address(addr.split("%", 1)[0])
    except ValueError:
        return fail_closed
    mapped = getattr(ip, "ipv4_mapped", None)
    if mapped is not None:
        ip = mapped
    return (any(ip in n for n in NOT_PUBLIC if n.version == ip.version) or not ip.is_global or ip.is_private or ip.is_loopback or ip.is_link_local
            or ip.is_multicast or ip.is_reserved or ip.is_unspecified)


def _validate_url_syntax(url):
    target = urllib.parse.urlsplit(url)
    host = target.netloc.lower()
    if (target.scheme not in ("http", "https") or not host
            or target.username is not None or "\\" in url
            or any(ord(c) <= 32 or ord(c) == 127 for c in url)):
        raise PermissionError("disallowed request URL")
    return target, host


def named(host, variable):
    """Whether the operator's VARIABLE names this host (as in a URL, with its port), or is 1: every host."""
    allowed = os.environ.get(variable, "")
    return allowed == "1" or host in [h.strip().lower() for h in allowed.split(",")]


def check_url(url, grants, has_secret=False):
    target, host = _validate_url_syntax(url)
    pinned_addrs = None
    hostname = (target.hostname or "").lower()
    if (has_secret and target.scheme != "https" and not named(host, "OL_NET_ALLOW_HTTP_SECRETS")
            and (grants is not None or hostname not in ("localhost", "127.0.0.1", "::1"))):
        raise PermissionError("secrets require an https:// URL (or OL_NET_ALLOW_HTTP_SECRETS with its host)")
    if grants is not None:
        allow_private = named(host, "OL_NET_ALLOW_PRIVATE")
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
    if not sendable(v):
        # said here, without the value: the HTTP library's error would quote it
        raise ValueError("the secret %s has a character no header can carry (a line end, perhaps)" % name)
    return v


def sendable(text):
    return all(32 <= ord(c) < 256 and ord(c) != 127 for c in text)


def jsonable(v):
    if isinstance(v, Digits):
        raise ValueError("a number of more than %d digits is not sent" % MAX_DIGITS)
    return v.decode("utf-8", "replace") if isinstance(v, bytes) else v


# headers that frame or route a request: this port and the HTTP library set them.
# With Host, a request (and its secret) would reach another site behind the same
# address. Some servers read a "_" in a name as a "-".
RESERVED = {"host", "content-length", "transfer-encoding", "connection", "keep-alive", "upgrade", "te",
            "trailer", "expect", "forwarded", "x-forwarded-for", "x-forwarded-host", "x-forwarded-proto",
            "x-real-ip"}


def reserved_header(name):
    name = name.lower().replace("_", "-")
    return name in RESERVED or name.startswith("proxy-")


def rewrite_url(url, spec=None):
    """Apply operator-configured OL_NET_REWRITE prefix rewrites (src=dst,...).
    Matches whole origins or path/query boundaries so https://a.com never
    rewrites https://a.com.evil.com."""
    if spec is None:
        spec = os.environ.get("OL_NET_REWRITE", "")
    if not spec:
        return url
    best_src, best_dst = None, None
    for entry in spec.split(","):
        entry = entry.strip()
        if not entry or "=" not in entry:
            continue
        src, dst = entry.split("=", 1)
        src, dst = src.strip(), dst.strip()
        if not src or not dst:
            continue
        if url == src or (url.startswith(src) and (src.endswith("/") or url[len(src)] in ("/", "?", "#"))):
            if best_src is None or len(src) > len(best_src):
                best_src, best_dst = src, dst
    if best_src is None:
        return url
    return best_dst + url[len(best_src):]


def prepare(name, c, fields, grants, secrets):
    """The request of a contract and its fields; its secrets are added to secrets."""
    values = [(f, jsonable(v)) for f, v in zip(c["fields"], fields)] + [(f, v) for f, v in c["fixed"]]
    secret_names = [x for _, parts in c["headers"] for kind, x in parts if kind == "secret"]
    contract_url = c["url"]
    for sname in secret_names:
        check_secret_grant(sname, contract_url, grants)
    eff_url = rewrite_url(contract_url)
    _, pinned_addrs = check_url(eff_url, grants, has_secret=bool(secret_names))
    headers = {}
    for h, parts in c["headers"]:
        if reserved_header(h):
            raise PermissionError("a request does not set the header %s" % h)
        text = ""
        for kind, x in parts:
            if kind == "secret":
                s = secret(x, contract_url, grants)
                # as a reply may repeat it: in UTF-8, or as the header has it
                secrets.extend({s.encode("utf-8"), s.encode("latin-1")})
                text += s
            else:
                text += x
        if not sendable(text):
            raise ValueError("the value of the header %s has a character no header can carry" % h)
        headers[h] = text
    url, data = eff_url, None
    if c.get("blob"):
        raise RuntimeError("the body of %s is a file of the blobs port, which ol run does not provide (ol build cloudflare does)" % name)
    template = c.get("body")
    if template is not None:
        # a template of the fields: each {{name}} is its value, JSON-encoded
        by_name = dict(values)

        def hole(m):
            if m.group(1) not in by_name:
                raise ValueError("the body template of %s has {{%s}}, which is not one of its fields" % (name, m.group(1)))
            return json.dumps(by_name[m.group(1)])

        data = re.sub(r"\{\{([A-Za-z_][A-Za-z0-9_]*)\}\}", hole, template).encode("utf-8")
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


def mask(body, secrets):
    """body with every exact copy of a secret masked, by a mask of the same
    length: nothing shifts, so a cut after it loses no masked copy. Copies are
    looked for before any is masked, since two may overlap."""
    copies = []
    for s in secrets:
        i = body.find(s) if s else -1
        while i >= 0:
            copies.append((i, i + len(s)))
            i = body.find(s, i + 1)
    if not copies:
        return body
    out = bytearray(body)
    for i, j in copies:
        out[i:j] = b"*" * (j - i)
    return bytes(out)


def text_of(body, limit):
    """body as UTF-8 text of at most limit bytes, cut between characters."""
    try:
        body.decode("utf-8")
    except UnicodeDecodeError:
        body = body.decode("utf-8", "replace").encode("utf-8")
    return cut(body, limit)


def why(e, secrets):
    """What went wrong, for a reply with status 0."""
    text = str(e.args[0]) if isinstance(e, KeyError) and e.args else str(e) or type(e).__name__
    return mask(text.encode("utf-8", "replace"), secrets)


def in_time(when, late):
    """A connection hung up for being late can look like a reply that ended."""
    if time.monotonic() >= when:
        raise TimeoutError(late)


def read_reply(r, limit, deadline):
    """The first limit bytes of a reply's body, if they come before the deadline."""
    read = getattr(r, "read1", None) or r.read
    parts, n = [], 0
    while n < limit:
        data = read(min(65536, limit - n))
        in_time(deadline, "no whole reply within %d seconds" % DEADLINE)
        if not data:
            break
        parts.append(data)
        n += len(data)
    return b"".join(parts)


def request(name, c, fields, grants=None):
    secrets = []
    deadline = time.monotonic() + DEADLINE
    acquired = req_slots.acquire(blocking=False)
    if not acquired:
        send(name + "_reply", list(fields) + [0, ("too many concurrent requests (%d)" % MAX_REQUESTS).encode()])
        return
    try:
        req = prepare(name, c, fields, grants, secrets)
        req._ol_deadline = deadline
        # read a little past the cut, so a secret that starts before it is read whole
        extra = max((len(s) for s in secrets), default=0)
        try:
            with opener.open(req, timeout=TIMEOUT) as r:
                status, body = r.status, read_reply(r, MAX_BODY + extra, deadline)
        except urllib.error.HTTPError as e:
            status, body = e.code, read_reply(e, MAX_BODY + extra, deadline)
        # mask before cutting: every copy that starts before the cut is masked
        body = mask(body, secrets)
    except Exception as e:
        late = time.monotonic() >= deadline
        status, body = 0, b"no whole reply within %d seconds" % DEADLINE if late else why(e, secrets)
    finally:
        req_slots.release()
    send(name + "_reply", list(fields) + [status, text_of(body, MAX_BODY)])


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
    if kind == "lines":
        for line, _ in lines_of(read, limit + extra + 4):
            if line:
                yield text_of(mask(line, secrets), limit)
        return
    data, has = b"", False
    for line, ended in lines_of(read, limit + extra + 10):
        if not ended:
            return
        if not line:
            if has:
                yield text_of(data, limit)
            data, has = b"", False
        elif line == b"data" or line.startswith(b"data:"):
            v = line[5:]
            if v.startswith(b" "):
                v = v[1:]
            v = mask(v, secrets)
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


def socket_of(r):
    try:
        return r.fp.raw._sock
    except AttributeError:
        return None


def hang_up(r):
    """Ends a reply being read, from another thread: the read returns."""
    try:
        socket_of(r).shutdown(socket.SHUT_RDWR)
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
    deadline = time.monotonic() + DEADLINE
    try:
        req = prepare(name, c, fields, grants, secrets)
        req._ol_deadline = deadline
        limit = max(1, min(int(c.get("frame") or MAX_BODY), MAX_BODY))
        try:
            r = opener.open(req, timeout=STREAM_IDLE)
            in_time(deadline, "no reply within %d seconds" % DEADLINE)
        except urllib.error.HTTPError as e:
            # not streamed: the reply, whole
            extra = max((len(s) for s in secrets), default=0)
            status, body = e.code, mask(read_reply(e, MAX_BODY + extra, deadline), secrets)
            r = None
        if r is not None:
            with st.lock:
                st.response = r
            if st.stopped.is_set():
                hang_up(r)
            read = getattr(r, "read1", None) or r.read
            sock = socket_of(r)
            wait = time.monotonic() + PIECE_WAIT
            try:
                seq = 0
                set_due(sock, wait)
                for piece in pieces(read, c["stream"], limit, secrets):
                    set_due(sock, None)
                    if st.stopped.is_set():
                        break
                    in_time(wait, "no whole piece within %d seconds" % PIECE_WAIT)
                    done = send(name + "_chunk", list(fields) + [seq, r.status, piece])
                    seq += 1
                    # the next piece is read once this one's tick has run
                    done.wait()
                    if st.stopped.is_set():
                        break
                    wait = time.monotonic() + PIECE_WAIT
                    set_due(sock, wait)
                if not st.stopped.is_set():
                    in_time(wait, "no whole piece within %d seconds" % PIECE_WAIT)
                status = r.status
            except Exception as e:
                if st.stopped.is_set():
                    status = r.status
                else:
                    status, body = 0, b"the stream broke: " + why(e, secrets)
    except Exception as e:
        status, body = 0, why(e, secrets)
    finally:
        if r is not None:
            set_due(socket_of(r), None)
            try:
                r.close()
            except Exception:
                pass
        with streams_lock:
            streams.pop((name, tuple(fields)), None)
    send(name + "_reply", list(fields) + [status, text_of(body, MAX_BODY)])


def start(target, name, *args):
    """Runs target on a thread of its own. With none to be had, the request is
    answered, and the port goes on."""
    try:
        threading.Thread(target=target, args=(name,) + args, daemon=True).start()
    except RuntimeError:
        fields = args[1]
        with streams_lock:
            streams.pop((name, tuple(fields)), None)
        send(name + "_reply", list(fields) + [0, b"the net port has no thread for this request"])


def main():
    contracts = json.loads(sys.argv[1])
    grants = parse_grants(sys.argv[2]) if len(sys.argv) > 2 else None
    inp = sys.stdin.buffer
    threading.Thread(target=watch_due, daemon=True).start()
    while True:
        head = inp.readline()
        if not head:
            return
        if not re.fullmatch(rb"[0-9]{0,18}\s*", head):
            # where the next message starts is lost, so nothing after this can be read
            sys.exit("olnet: a message without its length; stopping")
        body = inp.read(int(head.strip() or 0))
        if body == b"%ack":
            acked()
            continue
        try:
            name, fields = decode(body)
        except ValueError:
            print("olnet: a message that cannot be read; dropped", file=sys.stderr)
            continue
        c = contracts.get(name)
        if c is None:
            base = name[:-5] if name.endswith("_stop") else None
            if base is not None and (contracts.get(base) or {}).get("stream"):
                stop_stream(base, fields)
            else:
                print("olnet: no contract for %s; dropped" % name, file=sys.stderr)
            continue
        if c.get("stream"):
            st, refused = open_stream(name, fields)
            if st is not None:
                start(stream, name, c, fields, st, grants)
            elif refused is not None:
                send(name + "_reply", list(fields) + [0, refused.encode()])
            else:
                print("olnet: %s is already open with these fields; not sent again" % name, file=sys.stderr)
            continue
        start(request, name, c, fields, grants)


if __name__ == "__main__":
    main()
