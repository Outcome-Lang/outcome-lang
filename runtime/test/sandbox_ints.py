"""int(s) in a sandbox. Its Wasm holds the integers from -2^62 to 2^62 - 1 and stops the
server at any other, and anyone can put any digits in a URL: a text past those limits is
no integer there, in a route's path as in int(s), and every one inside them still is.

Usage: python3 sandbox_ints.py OL"""
import random
import socket
import subprocess
import sys
import tempfile
import time
import urllib.error
import urllib.parse
import urllib.request
from pathlib import Path

OL = str(Path(sys.argv[1]).resolve())
LIMITS = ["--input-facts", "64", "--state-facts", "32", "--value-size", "4096"]
LOW, HIGH = -(2 ** 62), 2 ** 62 - 1
PROGRAMS = {
    "a route": """input request(rid: int, method: str, path: str)
input segment(rid: int, pos: int, seg: str)
output response(rid: int, status: int, ctype: str, body: str)
key response(rid).
route GET "/{id: int}" as item {
  response(rid, 200, "text/plain", show(id)).
  bad: response(rid, 200, "text/plain", "none").
}
otherwise {
  response(rid, 200, "text/plain", "home").
}
""",
    "int(s)": """input request(rid: int, method: str, path: str)
input segment(rid: int, pos: int, seg: str)
output response(rid: int, status: int, ctype: str, body: str)
fn say(s: str) = match int(s) with some(n) => show(n) | none => "none".
view n(rid: int, i: int)
n(rid, i) :- segment(rid, 0, s), some(i) = int(s).
response(rid, 200, "text/plain", show(i)) :- request(rid, _, _), segment(rid, 0, s), n(rid, i), say(s) == show(i).
response(rid, 200, "text/plain", "none") :- request(rid, _, _), segment(rid, 0, s), not n(rid, _), say(s) == "none".
response(rid, 200, "text/plain", "home") :- request(rid, _, _), not segment(rid, 0, _).
""",
}


def texts():
    near = [0, 10 ** 18, 10 ** 19, 4611686018 * 10 ** 9, 4611686019 * 10 ** 9, 2 ** 62, 2 ** 63, 2 ** 64]
    out = [str(sign * n + d) for n in near for sign in (1, -1) for d in range(-2, 3)]
    out += ["", "-", "--5", "-0", "007", "+5", "12x", "x12", "9" * 300, "-" + "9" * 300, "0" * 40 + "5",
            "461168601842738790x", "4611686018427387904x", "4611686018x27387904", "-4611686018-27387904"]
    rng = random.Random(62)
    for _ in range(60):
        digits = "".join(rng.choice("0123456789") for _ in range(rng.choice([1, 5, 17, 18, 19, 19, 19, 20, 21])))
        out.append(rng.choice(["", "-"]) + digits)
    return out


def meant(text):
    """What int(text) is: the integer whose decimal text it is, if the sandbox holds it."""
    try:
        n = int(text)
    except ValueError:
        return "none"
    return text if str(n) == text and LOW <= n <= HIGH else "none"


for name, source in PROGRAMS.items():
    with tempfile.TemporaryDirectory(prefix="ol-ints-") as temp, open(Path(temp) / "log", "w+") as log:
        program = Path(temp) / "main.ol"
        program.write_text(source)
        with socket.socket() as s:
            s.bind(("127.0.0.1", 0))
            port = s.getsockname()[1]
        server = subprocess.Popen([OL, "run", str(program), "--sandbox", "--strict", *LIMITS, "--port", str(port), "--bind", "127.0.0.1"],
                                  stdout=log, stderr=log)

        def get(path):
            try:
                return urllib.request.urlopen("http://127.0.0.1:%d/%s" % (port, path), timeout=10).read().decode()
            except (OSError, urllib.error.URLError) as e:
                return repr(e)

        def fail(message):
            log.seek(0)
            sys.exit("%s: %s\n%s" % (name, message, log.read()[-1500:]))

        try:
            for _ in range(200):
                if get("") == "home" or server.poll() is not None:
                    break
                time.sleep(0.1)
            for text in texts():
                if text == "":
                    continue
                got = get(urllib.parse.quote(text, safe=""))
                if got != meant(text):
                    fail("%r is %s, but should be %s" % (text, got, meant(text)))
            if get("") != "home":
                fail("the server no longer answers")
        finally:
            server.kill()
            server.wait()
print("sandbox ints: a text past 2^62 is no integer, every one within is, and the server goes on")
