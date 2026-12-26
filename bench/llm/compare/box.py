"""The tools a test model gets, the same for both languages; every call is logged and
counted. The run directory is $EVAL_RUN (run.json: arm, port, budget).

  box check               ol check app.ol --strict   |  tsc --strict on work/*.ts
  box start               (re)start the server on a fresh empty state
  box http METHOD PATH [key=value ...]
  box batch FILE          many requests: one `METHOD PATH [key=value ...]` a line
  box script FILE.ts      (TypeScript only) run a script of your own, e.g. tests
"""
import json, os, shlex, shutil, socket, subprocess, sys, time, urllib.error, urllib.parse, urllib.request
import psutil

HOME = os.environ.get("EVAL_HOME") or os.path.join(os.path.expanduser("~"), ".cache", "ol-ts-compare")
OL = os.path.join(HOME, "ol", "outcome-lang-0.1.0-windows-x86_64", "bin", "ol.exe")
TSC = os.path.join(HOME, "tsenv", "node_modules", "typescript", "bin", "tsc")
TYPES = os.path.join(HOME, "tsenv", "node_modules", "@types")
QUIET = {"creationflags": getattr(subprocess, "CREATE_NO_WINDOW", 0), "stdin": subprocess.DEVNULL}

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, *a, **k): return None
OPENER = urllib.request.build_opener(urllib.request.ProxyHandler({}), NoRedirect)

def request(port, method, path, form=None, timeout=20):
    """-> status, headers, body; status -1 when there is no answer"""
    data = urllib.parse.urlencode(form or {}).encode() if form is not None or method == "POST" else None
    rq = urllib.request.Request(f"http://127.0.0.1:{port}{path}", data=data, method=method)
    if data is not None: rq.add_header("Content-Type", "application/x-www-form-urlencoded")
    try:
        with OPENER.open(rq, timeout=timeout) as r: return r.status, dict(r.headers), r.read().decode("utf-8", "replace")
    except urllib.error.HTTPError as e: return e.code, dict(e.headers), e.read().decode("utf-8", "replace")
    except Exception as e: return -1, {}, repr(e)

def node(work, *args):
    return ["node", "--permission", f"--allow-fs-read={work}", f"--allow-fs-write={work}",
            "--experimental-transform-types", "--disable-warning=ExperimentalWarning", *args]

def check(arm, work, app_only=False):
    if arm == "ol":
        cmd = [OL, "check", "app.ol", "--strict"]
    else:
        cfg = {"compilerOptions": {"strict": True, "noEmit": True, "target": "es2024", "module": "nodenext", "moduleResolution": "nodenext",
               "allowImportingTsExtensions": True, "typeRoots": [TYPES], "types": ["node"], "skipLibCheck": True}, **({"files": ["app.ts"]} if app_only else {"include": ["*.ts"]})}
        with open(os.path.join(work, "tsconfig.json"), "w") as f: json.dump(cfg, f)
        cmd = ["node", TSC, "-p", "tsconfig.json"]
    try: r = subprocess.run(cmd, cwd=work, capture_output=True, text=True, encoding="utf-8", errors="replace", timeout=240, **QUIET)
    except subprocess.TimeoutExpired: return 124, "check took more than 240 s"
    return r.returncode, (r.stdout + r.stderr) or "ok\n"

def serve(arm, work, port, log, dev=False):
    """Start the server on a fresh state; -> (process, is it up)."""
    env = {**os.environ, "PORT": str(port)}
    if arm == "ol":
        db = log + ".sqlite"
        for x in ("", "-wal", "-shm", "-journal"):
            if os.path.exists(db + x): os.remove(db + x)
        cmd = [OL, "run", "app.ol", "--port", str(port), "--db", db] + (["--dev"] if dev else [])
    else: cmd = node(work, "app.ts")
    p = subprocess.Popen(cmd, cwd=work, env=env, stdout=open(log, "w"), stderr=subprocess.STDOUT, **QUIET)
    t0 = time.time()
    while time.time() - t0 < 60 and p.poll() is None:
        try: socket.create_connection(("127.0.0.1", port), 0.5).close(); return p, True
        except OSError: time.sleep(0.05)
    return p, False

def stop(run):
    """Stop the server this run started, and only it (pid and start time both match)."""
    f = os.path.join(run, "server.json")
    if not os.path.exists(f): return
    s = json.load(open(f)); os.remove(f)
    try:
        p = psutil.Process(s["pid"])
        if abs(p.create_time() - s["born"]) < 1: p.kill(); p.wait(10)
    except psutil.Error: pass

def main():
    run = os.environ["EVAL_RUN"]; cfg = json.load(open(os.path.join(run, "run.json")))
    arm, port, work, events = cfg["arm"], cfg["port"], os.path.join(run, "work"), os.path.join(run, "events.jsonl")
    used = sum(1 for _ in open(events, encoding="utf-8")) if os.path.exists(events) else 0
    if used >= cfg["budget"]: sys.exit(f"budget spent: {used} calls")
    cmd, args = (sys.argv[1] if len(sys.argv) > 1 else "help"), sys.argv[2:]
    def show(st, h, b): return f"status {st}  {h.get('Content-Type', '')}  {'location ' + h['Location'] if 'Location' in h else ''}\n{b}"
    def one(words):
        st, h, b = request(port, words[0].upper(), words[1], dict(w.split("=", 1) for w in words[2:]) or None)
        return show(st, h, b)
    if cmd == "check":
        code, out = check(arm, work); out = f"exit code {code}\n{out}"
    elif cmd == "start":
        stop(run); log = os.path.join(run, "server.log")
        p, up = serve(arm, work, port, log)
        if up: json.dump({"pid": p.pid, "born": psutil.Process(p.pid).create_time()}, open(os.path.join(run, "server.json"), "w"))
        elif p.poll() is None: p.kill()
        out = ("server is up\n" if up else "server is not running:\n") + open(log, encoding="utf-8", errors="replace").read()[-6000:]
    elif cmd == "http" and len(args) >= 2: out = one(args)
    elif cmd == "batch" and args:
        lines = [l for l in open(os.path.join(work, os.path.basename(args[0])), encoding="utf-8").read().splitlines() if l.strip()][:200]
        out = "\n".join(f"> {l}\n{one(shlex.split(l))}" for l in lines)
    elif cmd == "script" and args and arm == "ts":
        try:
            r = subprocess.run(node(work, os.path.basename(args[0])), cwd=work, capture_output=True, text=True, encoding="utf-8", errors="replace",
                               timeout=60, env={**os.environ, "PORT": str(port + 1), "SERVER": f"http://127.0.0.1:{port}"}, **QUIET)
            out = f"exit code {r.returncode}\n{r.stdout}{r.stderr}"
        except subprocess.TimeoutExpired: out = "stopped after 60 s"
    else: sys.exit(__doc__)
    out = out[:20000]
    with open(events, "a", encoding="utf-8") as f: f.write(json.dumps({"turn": used, "tool": cmd, "args": args, "result": out}) + "\n")
    sys.stdout.reconfigure(encoding="utf-8", errors="replace"); print(out); print(f"[{used + 1} of {cfg['budget']} calls used]")

if __name__ == "__main__": main()
