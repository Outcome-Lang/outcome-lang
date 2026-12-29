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
    # What was verified, not only how much of it; and premises that contradict each
    # other, which make every claim about an input true of nothing.
    for tool in ([verify], [ol, "verify"]):
        shown = run([*tool, str(wasm), "--show-contract"], why="contract " + pin)
        assert "answers request(#0) by response(#0)" in shown and "key response(#0)" in shown, shown
        assert "egress:\n  none (zero Wasm host imports" in shown, shown
        assert "Wasm peak linear memory (GirWasmBound)" in shown, shown
        assert "Wasm instruction budget (GirWasmBound)" in shown, shown
        assert "WARNING" not in shown, shown
    # Certified egress + Flow.flow_check + Wasm memory/instruction limits
    net_src = root / "netapp.ol"
    net_wasm = root / "netapp.wasm"
    net_src.write_text('''input request(rid: int, method: str, path: str)
input tick(rid: int) {
  answers rid by response(rid).
}
input form(rid: int, key: str, value: str)
output response(rid: int, status: int, ctype: str, body: str) { key rid. }
state secret_note(note: str) { key (). keep. limit 1. init ("top-secret"). always len(note) <= 32. }
to net notify(id: int, msg: str)
  post "https://api.example.com/v1/notify"
  header "Authorization" = "Bearer " ++ secret NOTIFY_KEY
  id from request.rid
  msg from form.value[key = "m"]
  when tick, request[path = "/notify"], request.method[path = "/notify"],
       form[key = "m"], form.value[key = "m"],
       "POST", "text/plain", "sent", "not found"
  reply json(ok: bool).
view notify_ok(rid: int, m: str)
notify_ok(rid, m) :- request(rid, "POST", "/notify"), form(rid, "m", m), len(m) <= 64.
notify(rid, rid, m) :- notify_ok(rid, m).
response(rid, 200, "text/plain", "sent") :- notify_ok(rid, _).
response(rid, 404, "text/plain", "not found") :- tick(rid), not notify_ok(rid, _).
''')
    net_bounds = ["--input-facts", "16", "--state-facts", "16", "--value-size", "256", "--int-max", "1000000"]
    run([ol, "gen", "wasm", str(net_src), str(net_wasm), "--sandbox", "--strict", *net_bounds],
        ok=False, why="--allow-egress")
    run([ol, "gen", "wasm", str(net_src), str(net_wasm), "--sandbox", "--strict",
         "--allow-egress", "api.example.com", *net_bounds],
        ok=False, why="--allow-secret")
    run([ol, "gen", "wasm", str(net_src), str(net_wasm), "--sandbox", "--strict",
         "--allow-egress", "api.example.com", "--allow-secret", "NOTIFY_KEY=api.example.com",
         "--wasm-instr-limit", "1", *net_bounds],
        ok=False, why="--wasm-instr-limit")
    net_out = run([ol, "gen", "wasm", str(net_src), str(net_wasm), "--sandbox", "--strict",
                   "--allow-egress", "api.example.com", "--allow-secret", "NOTIFY_KEY=api.example.com",
                   "--wasm-instr-limit", "1000000000", "--memory-mib", "16", *net_bounds],
                  why="1 egress declarations")
    net_pin = next(line.split()[1] for line in net_out.splitlines() if line.startswith("program/contract "))
    net_src.unlink()
    for tool in ([verify], [ol, "verify"]):
        shown_net = run([*tool, str(net_wasm), "--show-contract"], why="POST https://api.example.com/v1/notify")
        assert "secrets: NOTIFY_KEY" in shown_net, shown_net
        assert "information-flow bounds, proved (Flow.flow_check)" in shown_net, shown_net
        assert "notify(" in shown_net, shown_net
        assert "secret_note" not in shown_net.split("information-flow bounds")[1].split("keys of the inputs")[0], shown_net
        run([*tool, str(net_wasm), "--sandbox", "--memory-limit-mib", "16", *net_bounds],
            ok=False, why="not permitted by verifier policy")
        run([*tool, str(net_wasm), "--sandbox", "--allow-egress", "api.example.com",
             "--memory-limit-mib", "16", *net_bounds],
            ok=False, why="secret NOTIFY_KEY")
        run([*tool, str(net_wasm), "--sandbox", "--allow-egress", "api.example.com",
             "--allow-secret", "NOTIFY_KEY=api.example.com", "--wasm-instr-limit", "1",
             "--memory-limit-mib", "16", *net_bounds],
            ok=False, why="exceeds the admission instruction limit")
        run([*tool, str(net_wasm), "--sandbox", "--expect-contract", net_pin,
             "--allow-egress", "api.example.com", "--allow-secret", "NOTIFY_KEY=api.example.com",
             "--wasm-instr-limit", "1000000000", "--memory-limit-mib", "16", *net_bounds],
            why="deployment claim: contract=" + net_pin)
    counted = """input request(rid: int, method: str, path: str)
state acct(id: int, bal: int) { key id. keep. init (1, 5). always bal >= 0. }
output response(rid: int, status: int, ctype: str, body: str) { key rid. }
answers request(rid) by response(rid).
%s
upsert acct(1, rid) :- request(rid, _, _), acct(1, _).
response(rid, 200, "text/plain", "ok") :- request(rid, _, _).
"""
    odd, odd_wasm = root / "odd.ol", root / "odd.wasm"
    for premise, impossible in (("checked request(rid, _, _) => rid > 0 && rid < 0.", True),
                                ("checked request(rid, _, _) => rid > 0.", False)):
        odd.write_text(counted % premise)
        made = run([ol, "gen", "wasm", str(odd), str(odd_wasm)])
        shown = run([verify, str(odd_wasm), "--show-contract"], why="assumed of the inputs, not proved")
        assert "always request(" in shown.split("assumed of the inputs")[1].split("proved of every tick")[0], shown
        for text in (made, shown, run([ol, "verify", str(odd_wasm)])):
            assert ("WARNING: no request fact satisfies" in text) == impossible, (premise, text)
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

    # Cross-tick carried certificate (the single certificate profile) + ol run --cert
    import socket, time, urllib.request, signal
    counter_src = '''input request(rid: int, method: str, path: str)
state counter(n: int) { key (). init (0). }
output response(rid: int, status: int, ctype: str, body: str) { key rid. }
always counter(n) => n >= 0 && n <= 1000.
always next counter(n) => counter(n) || request(_, "POST", "/inc").
answers request(rid) by response(rid).
next counter(n + 1) :- counter(n), request(_, "POST", "/inc"), n < 1000.
next counter(n) :- counter(n), not request(_, "POST", "/inc").
next counter(n) :- counter(n), request(_, "POST", "/inc"), n >= 1000.
response(rid, 200, "text/plain", show(n)) :- request(rid, _, _), counter(n).
response(rid, 200, "text/plain", "0") :- request(rid, _, _), not counter(_).
'''
    c_src, c_wasm = root / "counter.ol", root / "counter.wasm"
    c_src.write_text(counter_src)
    run([ol, "gen", "wasm", str(c_src), str(c_wasm), "--carried"], ok=False, why="unknown option")
    cout = run([ol, "gen", "wasm", str(c_src), str(c_wasm), "--sandbox", "--strict"])
    assert "ol-carried-proved-v1" in cout, cout
    if shutil.which("wasm-tools"):
        run(["wasm-tools", "validate", str(c_wasm)])
    cpin = next(line.split()[1] for line in cout.splitlines() if line.startswith("program/contract "))
    c_src.unlink()
    run([verify, str(c_wasm), "--sandbox", "--expect-contract", cpin], why="ol-carried-proved-v1")
    run([ol, "verify", str(c_wasm), "--sandbox", "--expect-contract", cpin], why="ol-carried-proved-v1")
    # Also verify that `ol check --admission` computes the exact same contract hash!
    c_src.write_text(counter_src)
    run([ol, "check", str(c_src), "--sandbox", "--strict", "--admission", "--expect-contract", cpin],
        why="admission contract: " + cpin)
    with socket.socket(socket.AF_INET, socket.SOCK_STREAM) as s:
        s.bind(("127.0.0.1", 0))
        cport = s.getsockname()[1]
    cdb = root / "counter.sqlite"
    clog = root / "counter_run.log"
    with open(clog, "wb") as lf:
        proc = subprocess.Popen(
            [ol, "run", str(c_src), "--sandbox", "--strict", "--cert", str(c_wasm),
             "--bind", "127.0.0.1", "--port", str(cport), "--db", str(cdb)],
            env=env, cwd=folder, stdout=lf, stderr=subprocess.STDOUT,
        )
        try:
            deadline = time.time() + 20
            ready = False
            while time.time() < deadline:
                if proc.poll() is not None:
                    log_txt = clog.read_text(errors="replace")
                    if "wasmtime" in log_txt.lower():
                        ready = False
                        break
                    raise AssertionError(f"ol run --cert failed unexpectedly ({proc.returncode}): {log_txt}")
                try:
                    with urllib.request.urlopen(f"http://127.0.0.1:{cport}/_ol/healthz", timeout=2) as r:
                        if r.status == 200:
                            ready = True
                            break
                except OSError:
                    time.sleep(0.1)
            if ready:
                def req(method, path):
                    r = urllib.request.Request(f"http://127.0.0.1:{cport}{path}", method=method)
                    with urllib.request.urlopen(r, timeout=5) as resp:
                        return resp.read().decode("utf-8").strip()
                assert req("GET", "/") == "0", "initial counter != 0"
                assert req("POST", "/inc") == "0", "tick 1 sees pre-state 0"
                assert req("POST", "/inc") == "1", "tick 2 sees carried state 1"
                assert req("GET", "/") == "2", "tick 3 sees carried state 2"
                if os.name == "nt":
                    proc.terminate()
                else:
                    proc.send_signal(signal.SIGTERM)
                proc.wait(timeout=10)
        finally:
            if proc.poll() is None:
                proc.kill()
                proc.wait()
print("artifact certificate CLI: portable verification, carried cross-tick execution, tampering, recomputed hashes and deterministic issuance checked")
