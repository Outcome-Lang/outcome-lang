"""The ol tools for a Claude Code subagent doing an eval task, logged like the fal harness's.

  python olbox.py RUN_DIR check                 ol check app.ol --strict
  python olbox.py RUN_DIR start                 (re)start ol run app.ol on a fresh database
  python olbox.py RUN_DIR http METHOD PATH [key=value ...]
  python olbox.py RUN_DIR stop

RUN_DIR holds work/app.ol (the program) and run.json ({"image": ..., "port": ...}).
Every call appends to RUN_DIR/events.jsonl with the tool names agent.py uses, so
analyze.py measures a subagent run the same way (one call = one turn).
"""
import json, os, socket, subprocess, sys, time, urllib.error, urllib.parse, urllib.request

run_dir, cmd, args = os.path.abspath(sys.argv[1]), sys.argv[2], sys.argv[3:]
cfg = json.load(open(os.path.join(run_dir, "run.json")))
work = os.path.join(run_dir, "work")
name = "olbox-" + cfg["id"]
env = {**os.environ, "MSYS_NO_PATHCONV": "1"}

def log(tool, a, result):
    path = os.path.join(run_dir, "events.jsonl")
    turn = sum(1 for _ in open(path)) if os.path.exists(path) else 0
    with open(path, "a", encoding="utf-8") as f:
        f.write(json.dumps({"turn": turn, "tool": tool, "args": json.dumps(a), "result": result[:20000]}) + "\n")
    print(result)

def docker(*a, **kw):
    return subprocess.run(["docker", *a], capture_output=True, text=True, env=env, **kw)

if cmd == "check":
    r = docker("run", "--rm", "-v", f"{work}:/work", cfg["image"], "ol", "check", "/work/app.ol", "--strict", timeout=900)
    log("ol_check", {"path": "app.ol"}, f"exit code {r.returncode}\n{r.stdout}{r.stderr}")
elif cmd == "start":
    docker("rm", "-f", name)
    docker("run", "-d", "--name", name, "-p", f"{cfg['port']}:8080", "-v", f"{work}:/work", cfg["image"],
           "ol", "run", "/work/app.ol", "--port", "8080", "--db", "/tmp/app.sqlite")
    t0, up = time.time(), False
    while time.time() - t0 < 300:
        if docker("inspect", "-f", "{{.State.Running}}", name).stdout.strip() != "true": break
        try:
            urllib.request.urlopen(f"http://127.0.0.1:{cfg['port']}/", timeout=2); up = True; break
        except urllib.error.HTTPError: up = True; break
        except Exception: time.sleep(0.5)
    logs = docker("logs", name).stdout + docker("logs", name).stderr
    log("start_server", {"path": "app.ol"}, ("server listening\n" if up else "server is not running:\n") + logs[-8000:])
elif cmd == "http":
    method, path = args[0].upper(), args[1]
    form = dict(kv.split("=", 1) for kv in args[2:])
    data = urllib.parse.urlencode(form).encode() if form or method == "POST" else None
    class NoRedirect(urllib.request.HTTPRedirectHandler):
        def redirect_request(self, *a, **k): return None
    req = urllib.request.Request(f"http://127.0.0.1:{cfg['port']}{path}", data=data, method=method)
    if data is not None: req.add_header("Content-Type", "application/x-www-form-urlencoded")
    try:
        r = urllib.request.build_opener(NoRedirect).open(req, timeout=30)
        status, headers, body = r.status, r.headers, r.read()
    except urllib.error.HTTPError as e:
        status, headers, body = e.code, e.headers, e.read()
    except Exception as e:
        log("http", {"method": method, "path": path, "form": form}, f"request failed: {e}"); sys.exit()
    h = {k: v for k, v in headers.items() if k.lower() in ("content-type", "location")}
    log("http", {"method": method, "path": path, "form": form},
        f"status {status}\nheaders {json.dumps(h)}\n\n{body.decode('utf-8', 'replace')}")
elif cmd == "stop":
    docker("rm", "-f", name)
    print("stopped")
else:
    sys.exit(f"unknown command {cmd}")
