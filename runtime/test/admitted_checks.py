"""An admission artifact holds what the verified checker said of each proof while the
program was admitted (Admitted, runtime/bin/admitted.ml). Admits a program, runs it from the
artifact with nothing proved again, and refuses an artifact another version of ol wrote,
with a message that says what to do. A proof file beside the program, even one signed with
this user's key, has no part in what is admitted.

Usage: python3 admitted_checks.py OL"""
import hashlib
import hmac
import os
import re
import socket
import subprocess
import sys
import tempfile
import time
import urllib.request
from pathlib import Path

OL = str(Path(sys.argv[1]).resolve())
KEY = "k" * 40
ENV = dict(os.environ, OL_PROOF_WORKERS="1", OL_CACHE_KEY=KEY)
ENV.pop("OL_NO_CACHE", None)
LIMITS = ["--input-facts", "64", "--state-facts", "32", "--value-size", "4096", "--int-max", "9007199254740991"]
SOURCE = """input request(rid: int, method: str, path: str)
output response(rid: int, status: int, ctype: str, body: str)
key response(rid).
answers request(rid) by response(rid).
response(rid, 200, "text/plain", "ok") :- request(rid, _, _).
"""


def require(value, message):
    if not value:
        raise AssertionError(message)


def ol(*args, expect=0):
    r = subprocess.run([OL, *map(str, args)], env=ENV, capture_output=True, text=True, timeout=60)
    out = r.stdout + r.stderr
    require(r.returncode == expect, f"ol {' '.join(map(str, args))}: exit {r.returncode}, expected {expect}:\n{out}")
    return out


with tempfile.TemporaryDirectory(prefix="ol-admitted-") as temp:
    root = Path(temp)
    source, artifact = root / "main.ol", root / "artifact"
    admitted = artifact / "program.admitted"
    source.write_text(SOURCE)
    admit = ["check", source, "--sandbox", "--strict", *LIMITS, "--emit-admitted"]
    run = ["run", source, "--bind", "127.0.0.1", "--sandbox", "--strict", *LIMITS, "--admitted", artifact]

    out = ol(*admit, artifact)
    if not admitted.exists():
        sys.exit("no artifact written:\n" + out)
    data = admitted.read_bytes()
    require(not re.search(rb"(?<![0-9a-f])[0-9a-f]{32}(?![0-9a-f])", data), "the artifact has MD5 proof keys")

    # a round trip: the program runs from the artifact, every proof answered by it
    with socket.socket() as s:
        s.bind(("127.0.0.1", 0))
        port = s.getsockname()[1]
    log = open(root / "log", "w+")
    server = subprocess.Popen([OL, *map(str, run), "--port", str(port)], env=ENV, stdout=log, stderr=log)
    try:
        body = None
        for _ in range(100):
            try:
                body = urllib.request.urlopen(f"http://127.0.0.1:{port}/", timeout=5).read()
                break
            except OSError:
                if server.poll() is not None:
                    break
                time.sleep(0.1)
        log.seek(0)
        require(body == b"ok", f"the admitted program does not answer: {body!r}\n{log.read()}")
    finally:
        server.terminate()
        server.wait(10)
    log.close()

    # an artifact of another version of ol: what to do, not a decode error
    admitted.chmod(0o644)
    for old in (b"OL-ADMITTED-3\n", b"OL-ADMITTED-1\n", b"OL-ADMITTED-"):
        admitted.write_bytes(old + data[data.index(b"\n") + 1:])
        out = ol(*run, expect=2)
        require("admit the program again" in out and "Exception" not in out, "an old artifact: " + out)
    admitted.write_bytes(data)

    # The artifact stands for proofs, so it is not read from, or written to, a place
    # someone else can write, unless the operator answers for that.
    def shared(value):
        ENV.pop("OL_WASM_CACHE_SHARED", None)
        if value:
            ENV["OL_WASM_CACHE_SHARED"] = "1"
    if os.name == "posix":
        open_dir = root / "open"
        open_dir.mkdir()
        for target in (artifact, admitted, open_dir):
            before = target.stat().st_mode & 0o777
            target.chmod(0o777 if target.is_dir() else 0o666)
            for answered in (False, True):
                shared(answered)
                if target is open_dir:
                    out = ol(*admit, open_dir, expect=0 if answered else 1)
                    require((open_dir / "program.admitted").exists() == answered, "an artifact in a directory anyone can write:\n" + out)
                else:
                    # a tick limit the artifact was not made for: refused only once it is read
                    out = ol(*run, "--tick-limit", "5", expect=2)
                    require(("sandbox limits changed" in out) == answered, "an artifact anyone can write:\n" + out)
                require(answered or "writable by no one else" in out, "no reason given:\n" + out)
            target.chmod(before)
        shared(False)
        link = root / "link"
        link.symlink_to(artifact)
        out = ol("run", source, "--bind", "127.0.0.1", "--sandbox", "--strict", *LIMITS, "--admitted", link, expect=2)
        require("not a directory" in out, "a linked artifact directory:\n" + out)

    # A program that makes outbound requests: loading refuses it, so admission says so
    # and writes nothing, whichever other flags are given.
    asks = root / "asks.ol"
    asks.write_text('''input request(rid: int, method: str, path: str)
input tick(rid: int) { answers rid by response(rid). }
output response(rid: int, status: int, ctype: str, body: str) { key rid. }
response(rid, 200, "text/plain", "ok") :- tick(rid).
to net ping(note: str)
  post "https://example.com/ping"
  note from "hello"
  when tick, request[path = "/ping"], "ok", "text/plain".
ping(rid, "hello") :- request(rid, _, "/ping").
''')
    out = ol("check", asks, *admit[2:], root / "asks-artifact", expect=1)
    require("cannot make outbound requests" in out, "an artifact for a program that makes requests:\n" + out)
    require(not (root / "asks-artifact" / "program.admitted").exists(), "an artifact that cannot be loaded was written")

    # A program with an outcome that does not hold, and a proof file that says every
    # obligation does, signed with the user's own key: not admitted.
    bad = root / "bad.ol"
    rules = 'view two(rid: int, n: int)\ntwo(rid, 1) :- request(rid, _, _).\ntwo(rid, 2) :- request(rid, _, _).\n'
    bad.write_text(SOURCE + rules + "checked key two(rid).\n")
    ol("check", bad)
    proofs = root / ".ol-cache" / "bad.ol.proofs"
    header, *entries = [l for l in proofs.read_text().splitlines() if not l.startswith("mac ")]
    require(any(" " in l for l in entries), "the proof file has no failed proof")
    text = "\n".join([header] + [l.split(" ")[0] for l in entries]) + "\n"
    proofs.write_text(text + "mac " + hmac.new(KEY.encode(), text.encode(), hashlib.sha256).hexdigest() + "\n")
    bad.write_text(SOURCE + rules + "key two(rid).\n")
    ol("check", bad)  # believed outside a sandbox: whoever holds the key can sign
    out = ol("check", bad, *admit[2:], root / "bad-artifact", expect=1)
    require("cannot prove key two" in out, "refused for another reason:\n" + out)
    require(not (root / "bad-artifact" / "program.admitted").exists(), "an unproved program was admitted")
print("admitted: an artifact round trip, old artifacts refused with what to do, proof files never admitted")
