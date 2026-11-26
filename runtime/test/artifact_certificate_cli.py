"""Exercise real production/verification commands across a hostile boundary."""
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ol, verify = map(lambda p: str(Path(p).resolve()), sys.argv[1:3])
env = dict(os.environ, OL_PROOF_WORKERS="1", OL_NO_CACHE="1")


def run(args, *, ok=True, why=None, extra_env=None, timeout=40):
    p = subprocess.run(args, env=dict(env, **(extra_env or {})), cwd=folder,
                       text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                       timeout=timeout)
    assert (p.returncode == 0) == ok, (args, p.returncode, p.stdout)
    if why:
        assert why in p.stdout, (why, p.stdout)
    return p.stdout


with tempfile.TemporaryDirectory(prefix="ol-certificate-") as folder:
    root = Path(folder)
    src, wasm = root / "hello.ol", root / "hello.wasm"
    src.write_text('''input request(rid: int, method: str, path: str)
output response(rid: int, status: int, ctype: str, body: str)
key response(rid).
answers request(rid) by response(rid).
response(rid, 200, "text/plain", "hello") :- request(rid, _, _).
''')
    out = run([ol, "gen", "wasm", str(src), str(wasm), "--sandbox", "--strict"])
    cert = Path(str(wasm) + ".olcert")
    original, original_cert = wasm.read_bytes(), cert.read_bytes()
    if shutil.which("wasm-tools"):
        run(["wasm-tools", "validate", str(wasm)])
    pin = next(line.split()[1] for line in out.splitlines() if line.startswith("program/contract "))
    # Files are portable data: no source, imports, local policies or cache needed.
    src.unlink()
    run([verify, str(wasm), "--expect-contract", pin], why="verified WASM artifact")
    run([ol, "verify", str(wasm)], why="verified WASM artifact")
    run([verify, str(wasm), "--expect-contract", "0" * 64], ok=False, why="contract mismatch")
    # The same artifact verifies regardless of the runtime's experimental flags.
    run([verify, str(wasm)], extra_env={"OL_WASM_LIB": "bench", "OL_WASM_VARIANT": "a",
                                      "OL_WASM_FUSE_EXP": "1"})
    # Valid custom section; then repair the publicly computable digest too.
    smuggled = original + b"\x00\x04\x01xhi"
    wasm.write_bytes(smuggled)
    if shutil.which("wasm-tools"):
        run(["wasm-tools", "validate", str(wasm)])
    run([verify, str(wasm)], ok=False, why="hash mismatch")
    cert.write_bytes(original_cert.replace(hashlib.sha256(original).hexdigest().encode(),
                                          hashlib.sha256(smuggled).hexdigest().encode()))
    run([verify, str(wasm)], ok=False, why="certified module")
    wasm.write_bytes(original)
    cert.write_bytes(original_cert + b"\n(extra executable)")
    run([verify, str(wasm)], ok=False, why="trailing certificate data")
    cert.write_bytes(original_cert)
    run([verify, str(wasm), "--timeout", "nan"], ok=False, why="timeout")
    run([verify, str(wasm), "--timeout", "0.000001"], ok=False, why="deadline")
    run([verify, str(wasm), "--check-budget", "10000001"], ok=False, why="budget")
    # Issued with --sandbox: the budget is checked against the VERIFIER's limits.
    claim = run([ol, "verify", str(wasm), "--sandbox"], why="sandbox budget checked")
    assert "deployment claim: contract=" + pin in claim, claim
    run([verify, str(wasm), "--sandbox"], why="deployment claim: contract=" + pin)
    run([verify, str(wasm), "--sandbox", "--tick-limit", "1"], ok=False, why="exceeds the admission tick limit")
    run([ol, "verify", str(wasm), "--sandbox", "--state-facts", "9"], ok=False, why="limits differ")
    run([verify, str(wasm), "--sandbox", "--memory-limit-mib", "64"], ok=False, why="exceeds the admission memory limit")
    run([ol, "verify", str(wasm), "--unknown"], ok=False, why="usage:")
    # Determinism and default sidecar naming, with old successes beside source.
    src.write_text('''input request(rid: int, method: str, path: str)
output response(rid: int, status: int, ctype: str, body: str)
key response(rid).
answers request(rid) by response(rid).
response(rid, 200, "text/plain", "hello") :- request(rid, _, _).
''')
    run([ol, "gen", "wasm", str(src), "--sandbox", "--strict"])
    assert wasm.read_bytes() == original
    assert cert.read_bytes() == original_cert
    # The certified module ignores the runtime's experimental settings; a
    # certificate without a budget is a different certificate for the same bytes.
    run([ol, "gen", "wasm", str(src)], extra_env={"OL_WASM_LIB": "bench", "OL_WASM_VARIANT": "a"})
    assert wasm.read_bytes() == original
    assert cert.read_bytes() != original_cert
    run([verify, str(wasm), "--sandbox"], ok=False, why="no sandbox budget")
    # Unproved declared outcomes must not acquire a reassuring certificate.
    bad = root / "bad.ol"
    bad.write_text('''input request(rid: int)
view two(rid: int, n: int)
two(rid, 1) :- request(rid).
two(rid, 2) :- request(rid).
checked key two(rid).
''')
    run([ol, "gen", "wasm", str(bad)], ok=False, why="every declared outcome")
    assert not (root / "bad.wasm").exists()
    assert not (root / "bad.wasm.olcert").exists()
    # Carry an actual searched liveness derivation and a next-state property.
    live = root / "deadline.ol"
    live.write_text('''input tick(rid: int)
input time(rid: int, ms: int)
input clock(rid: int)
state waiting(id: int, since: int)
state done(id: int)
view late(id: int)
late(id) :- waiting(id, s), clock(r), time(r, t), t >= s + 10.
next waiting(id, s) :- waiting(id, s), not late(id).
next done(id) :- late(id).
next done(id) :- done(id).
always next waiting(id, s) => waiting(id, s).
eventually waiting(id, s) => done(id) by s + 10 on clock.
''')
    live_wasm = root / "deadline.wasm"
    run([ol, "gen", "wasm", str(live)], why="1 liveness certificates")
    # No --sandbox at issuance: no budget, so no sandbox admission by certificate.
    run([verify, str(live_wasm), "--sandbox"], ok=False, why="no sandbox budget")
    run([ol, "gen", "wasm", str(live), "--sandbox", "--strict"], ok=False, why="outside the HTTP sandbox profile")
    live.unlink()
    run([verify, str(live_wasm)], why="1 next properties")
    kernel = root / "kernel.ol"
    kernel.write_text('''input request(rid:int, method:str, path:str)
output response(rid:int, status:int, ctype:str, body:str)
answers request(rid) by response(rid).
fn advance(n:int) = bounded_iter(3, 0, i, i >= n, i + 1).
fn saved(n:int) = stack s[4] { s[n] = n. return s[n]. }.
response(rid, 200, "text/plain", show(u8_at([0, 127, 128, 255], saved(advance(rid))))) :- request(rid, _, _).
''')
    kw = root / "kernel.wasm"
    run([ol, "gen", "wasm", str(kernel), str(kw), "--sandbox", "--strict", "--memory-mib", "16"])
    run([verify, str(kw), "--sandbox", "--memory-limit-mib", "16"], why="tick_cost=")
    run([verify, str(kw), "--sandbox", "--memory-limit-mib", "8"], ok=False, why="exceeds the admission memory limit")
    run([verify, str(kw), "--sandbox", "--tick-limit", "1"], ok=False, why="exceeds the admission tick limit")
    # A dynamic index feeds subsequent writes. Expanding every prior symbolic
    # value into the output-key proof exhausted the prover on this program.
    histogram = root / "histogram.ol"
    source = '''input request(rid:int, method:str, path:str)
output response(rid:int, status:int, ctype:str, body:str)
key response(rid).
answers request(rid) by response(rid).
fn votes(s:str, target:int) = stack bins[10] {
  for i in VOTES { let d = byte(s, i) - 65. bins[d] = bins[d] + 1. }
  return bins[target].
}.
response(rid, 200, "text/plain", show(votes(path, 1))) :- request(rid, _, path).
'''
    hw = root / "histogram.wasm"
    bounds = ["--input-facts", "1", "--state-facts", "1", "--value-size", "64", "--int-max", "1114112"]
    for votes in (8, 16):
        histogram.write_text(source.replace("VOTES", str(votes)))
        run([ol, "gen", "wasm", str(histogram), str(hw), "--sandbox", "--strict", "--memory-mib", "16", *bounds],
            timeout=120)
        run([verify, str(hw), "--sandbox", "--memory-limit-mib", "16", *bounds], why="1 keys, 1 answers")
print("artifact certificate CLI: portable verification, tampering, recomputed hashes and deterministic issuance checked")
