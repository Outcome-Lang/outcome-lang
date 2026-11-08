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

Messages use ol's wire format ("name field field ...": integers in decimal,
t/f, strings as <bytes>:<bytes>), each framed as its length, a newline, then
the message.
"""

import json
import re
import os
import sys
import threading
import urllib.error
import urllib.parse
import urllib.request

MAX_BODY = 1 << 20
TIMEOUT = 30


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


def send(name, fields):
    msg = name.encode() + b"".join(b" " + enc(f) for f in fields)
    with out_lock:
        sys.stdout.buffer.write(str(len(msg)).encode() + b"\n" + msg)
        sys.stdout.buffer.flush()


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None


opener = urllib.request.build_opener(NoRedirect)


def parse_grants(text):
    """None means no sandbox; an explicit empty object grants no secrets."""
    grants = json.loads(text)
    if not isinstance(grants, dict) or any(
        not isinstance(k, str) or not k or not isinstance(v, str) or not v
        for k, v in grants.items()
    ):
        raise ValueError("secret grants must be an object of names and hosts")
    return {k: v.lower() for k, v in grants.items()}


def secret(name, url, grants):
    # Check before touching the environment. This is independent of the
    # compiler's check; argv[2] is supplied by the operator-facing runtime.
    if grants is not None:
        target = urllib.parse.urlsplit(url)
        host = target.netloc.lower()
        if (target.scheme not in ("http", "https") or not host
                or target.username is not None or "\\" in url
                or any(ord(c) <= 32 or ord(c) == 127 for c in url)
                or grants.get(name) != host):
            raise PermissionError("the secret %s is not granted for this request's host" % name)
    v = os.environ.get(name)
    if v is None:
        raise KeyError("the secret %s is not set (an environment variable of ol run)" % name)
    return v


def jsonable(v):
    return v.decode("utf-8", "replace") if isinstance(v, bytes) else v


def request(name, c, fields, grants=None):
    secrets = []
    try:
        values = [(f, jsonable(v)) for f, v in zip(c["fields"], fields)] + [(f, v) for f, v in c["fixed"]]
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
        # read a little past the cut, so a secret that starts before it is read whole
        extra = max((len(s) for s in secrets), default=0)
        try:
            with opener.open(req, timeout=TIMEOUT) as r:
                status, body = r.status, r.read(MAX_BODY + extra)
        except urllib.error.HTTPError as e:
            status, body = e.code, e.read(MAX_BODY + extra)
    except Exception as e:
        status, body = 0, str(e).encode("utf-8", "replace")
    # mask before cutting, with a mask of the same length: nothing shifts, so
    # every copy that starts before the cut is masked, and the rest is cut off
    for s in secrets:
        if s:
            body = body.replace(s, b"*" * len(s))
    send(name + "_reply", list(fields) + [status, body[:MAX_BODY]])


def main():
    contracts = json.loads(sys.argv[1])
    grants = parse_grants(sys.argv[2]) if len(sys.argv) > 2 else None
    inp = sys.stdin.buffer
    while True:
        head = inp.readline()
        if not head:
            return
        body = inp.read(int(head.strip() or 0))
        name, fields = decode(body)
        c = contracts.get(name)
        if c is None:
            print("olnet: no contract for %s; dropped" % name, file=sys.stderr)
            continue
        threading.Thread(target=request, args=(name, c, fields, grants), daemon=True).start()


if __name__ == "__main__":
    main()
