#!/usr/bin/env python3
"""The time limit of a check: a program whose proof does not end is refused when the
time is up (also without --sandbox when asked for), and admits, writes and starts nothing."""
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time

OL = os.path.abspath(sys.argv[1])
ENV = {k: v for k, v in os.environ.items() if k != "OL_CHECK_SECS"}
HEAD = '''input request(rid: int, method: str, path: str)
output response(rid: int, status: int, ctype: str, body: str)
key response(rid).
answers request(rid) by response(rid).
response(rid, 200, "text/plain", "ok") :- request(rid, _, _).
'''


def require(ok, message):
    if not ok:
        raise AssertionError(message)


def ol(*args, env=None, timeout=60):
    start = time.monotonic()
    p = subprocess.run([OL, *map(str, args)], env={**ENV, **(env or {})}, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT, text=True, timeout=timeout)
    return p.returncode, p.stdout, time.monotonic() - start


with tempfile.TemporaryDirectory(prefix="ol-deadline-") as tmp:
    root = Path(tmp)
    # each let doubles the last, so the property speaks of 2^40 terms
    endless = root / "endless.ol"
    lets = ", ".join(["x0 = rid"] + [f"x{i} = x{i-1} + x{i-1}" for i in range(1, 41)])
    endless.write_text(HEAD + f"view big(rid: int, n: int)\nbig(rid, x40) :- request(rid, _, _), {lets}.\n"
                       "always big(rid, n) => n >= rid || rid < 0.\n")
    sandbox = ["--sandbox", "--strict", "--fresh"]
    out_dir = root / "artifact"
    for what, args, env in [
        ("check --sandbox", ["check", endless, *sandbox, "--check-secs", "3"], None),
        ("OL_CHECK_SECS", ["check", endless, *sandbox], {"OL_CHECK_SECS": "3"}),
        ("no sandbox", ["check", endless, "--fresh", "--check-secs", "3"], None),
        ("admission", ["check", endless, *sandbox, "--admission", "--check-secs", "3", "--emit-admitted", out_dir], None),
        ("run", ["run", endless, *sandbox, "--check-secs", "3", "--port", "0", "--bind", "127.0.0.1"], None),
        ("gen wasm", ["gen", "wasm", endless, root / "out.wasm", "--strict", "--sandbox", "--check-secs", "3"], None),
    ]:
        code, out, took = ol(*args, env=env)
        require(code == 1 and "refused: checking it took more than 3 s" in out, f"{what}: exit {code}\n{out}")
        require("proved:" not in out and "listening" not in out, f"{what}: something was proved or started\n{out}")
        require(took < 20, f"{what}: ended after {took:.0f} s")
    require(not (out_dir / "program.admitted").exists() and not (root / "out.wasm").exists(), "an artifact was written")

    quick = root / "quick.ol"
    quick.write_text(HEAD)
    code, out, _ = ol("check", quick, *sandbox, "--check-secs", "30")
    require(code == 0 and "proved:" in out, "a check that ends in time:\n" + out)
    for bad in ("soon", "-1", "nan"):
        code, out, _ = ol("check", quick, "--check-secs", bad)
        require(code == 2 and "takes a number of seconds" in out, f"--check-secs {bad}: exit {code}\n{out}")

    # the limit is the check's, not the server's: it answers after the time is up
    server = subprocess.Popen([OL, "run", str(quick), *sandbox, "--check-secs", "4", "--port", "0", "--bind", "127.0.0.1"],
                              env=ENV, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    try:
        time.sleep(6)
        require(server.poll() is None, "a started server was stopped by the limit of its check")
    finally:
        server.terminate()
        server.wait(10)
print("check deadline: endless proofs refused in time; checks and servers that are done go on")
