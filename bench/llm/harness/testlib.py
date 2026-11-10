"""Shared pieces of the hidden acceptance tests: check the program, start it, send requests,
record results. A task's test.py defines `run(t)` and calls `main(run)`."""
import json, os, re, socket, subprocess, sys, time, urllib.request, urllib.parse, urllib.error

OL, PORT = "/usr/local/bin/ol", 8090

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, *a, **k): return None
_opener = urllib.request.build_opener(NoRedirect)

class T:
    def __init__(self, app):
        self.app, self.results, self.src = app, [], open(app, encoding="utf-8").read()

    def rec(self, name, ok, detail=""):
        self.results.append({"test": name, "ok": bool(ok), "detail": str(detail)[:500]})
        return bool(ok)

    def req(self, method, path, form=None):
        data = urllib.parse.urlencode(form).encode() if form is not None else None
        q = urllib.request.Request(f"http://127.0.0.1:{PORT}{path}", data=data, method=method)
        if data is not None: q.add_header("Content-Type", "application/x-www-form-urlencoded")
        try:
            r = _opener.open(q, timeout=30)
            return r.status, dict(r.headers), r.read().decode("utf-8", "replace")
        except urllib.error.HTTPError as e:
            return e.code, dict(e.headers), e.read().decode("utf-8", "replace")
        except Exception as e:
            return -1, {}, str(e)

def main(run, total):
    """total: how many results a complete run records (the score's denominator)."""
    app, out = sys.argv[1], sys.argv[2]
    if not os.path.exists(app):
        res = {"passed": 0, "total": total, "proved": False, "results": [{"test": "exists", "ok": False, "detail": ""}]}
        json.dump(res, open(f"{out}/hidden_test.json", "w"), indent=2); print("hidden test: no app.ol"); return
    t = T(app)
    r = subprocess.run([OL, "check", app, "--strict"], capture_output=True, text=True, timeout=900,
                       cwd=os.path.dirname(app))
    check_out = r.stdout + r.stderr
    proved = r.returncode == 0
    t.rec("check_strict", proved, check_out[-500:])
    # A program that does not prove is still run (in dev mode, which serves without proving)
    # so its behaviour scores; one that does not compile at all cannot start.
    db = "/tmp/hidden.sqlite"
    for ext in ("", "-journal"):
        if os.path.exists(db + ext): os.remove(db + ext)
    args = [OL, "run", app, "--port", str(PORT), "--db", db] + ([] if proved else ["--dev"])
    srv = subprocess.Popen(args, stdout=open("/tmp/hidden_server.log", "w"), stderr=subprocess.STDOUT,
                           cwd=os.path.dirname(app))
    t0, up = time.time(), False
    while time.time() - t0 < 300 and srv.poll() is None:
        try: socket.create_connection(("127.0.0.1", PORT), 0.5).close(); up = True; break
        except OSError: time.sleep(0.3)
    t.rec("server_starts", up, open("/tmp/hidden_server.log").read()[-500:])
    if up:
        try: run(t)
        except Exception as e: t.rec("test_crashed", False, repr(e))
    srv.terminate()
    passed = sum(x["ok"] for x in t.results)
    json.dump({"passed": passed, "total": max(total, len(t.results)), "proved": proved, "compiled": up or proved,
               "results": t.results, "check_output": check_out[-4000:]},
              open(f"{out}/hidden_test.json", "w"), indent=2)
    print(f"hidden test: {passed}/{max(total, len(t.results))}")
    for x in t.results:
        if not x["ok"]: print("  FAIL", x["test"], x["detail"][:160].replace("\n", " "))
