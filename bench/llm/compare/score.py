"""Score a program from the outside, the same way for both languages.

  python score.py office ARM WORK STEP PORT        the change series (office/oracle.py)
  python score.py task ARM WORK TASK PORT          a from-scratch task: ../tasks/TASK/test.py
"""
import http.client, importlib.util, json, os, re, sys, tempfile, types, urllib.parse
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path[:0] = [HERE, os.path.join(HERE, "office")]
import box, oracle

class Client:
    """One kept-alive connection per server: a connection a request runs Windows out of
    socket buffers. This machine's own socket errors stop the scoring (Infra); they are
    never counted against a program."""
    def __init__(self, port): self.port, self.c = port, None
    def ask(self, method, path, form=None):
        data = urllib.parse.urlencode(form or {}).encode() if form is not None or method == "POST" else None
        if self.c is None: self.c = http.client.HTTPConnection("127.0.0.1", self.port, timeout=20)
        try:
            self.c.request(method, path, data, {"Content-Type": "application/x-www-form-urlencoded"} if data is not None else {})
            r = self.c.getresponse(); body = r.read().decode("utf-8", "replace")
            if r.will_close: self.c.close(); self.c = None
            return r.status, dict(r.getheaders()), body
        except (OSError, http.client.HTTPException) as e:
            self.c.close(); self.c = None
            if getattr(e, "winerror", None) in (10048, 10055): raise Infra(repr(e))
            return -1, {}, repr(e)
class Infra(Exception): pass

def started(arm, work, port):
    code, out = box.check(arm, work, app_only=True)  # the app and what it imports, not leftover tests
    log = os.path.join(tempfile.mkdtemp(prefix="olts-"), "server.log")
    p, up = box.serve(arm, work, port, log, dev=code != 0)
    return code == 0, out, p, up, log

def rules_broken(method, path, status, body):
    """The rules of the spec read off one answer, without the model."""
    bad, seg = set(), path.split("/")
    if status != 200 or method != "GET" or len(seg) != 3: return bad
    if seg[1] == "accounts":
        m = re.search(r" (\S+)\s*$", body)
        if m and re.fullmatch(r"-?\d+", m[1]) and not 0 <= int(m[1]) <= oracle.CAP: bad.add("balance out of range")
    if seg[1] == "events":
        m = re.search(r" (-?\d+)/(-?\d+) \S+$", body.split("\n")[0]); who = [l for l in body.split("\n")[1:] if l]
        if m and not 0 <= int(m[1]) <= int(m[2]): bad.add("more sold than seats")
        if m and int(m[1]) != len(who): bad.add("sold differs from holders")
        if len(set(who)) != len(who): bad.add("two tickets for one account")
    return bad

def office(arm, work, step, port):
    checked, out, p, up, log = started(arm, work, port)
    res = {"checked": checked, "up": up, "scenarios": {}, "rules_broken": [], "random": []}
    broken, client = set(), Client(port)
    def ask(m, path, form):
        st, h, b = client.ask(m, path, form)
        broken.update(rules_broken(m, path, st, b)); return st, h, b
    def same(want, st, h, b):
        return st == want[0] and (want[1] is None or b == want[1]) and (st >= 400 or "text/plain" in h.get("Content-Type", ""))
    try:
        for i in range(len(oracle.SCENARIOS)) if up else ():
            s = oracle.scenario(i, step)
            if s is None: continue
            name, trap, prefix, reqs = s; model, fail = oracle.Office(step), None
            for st0, m, path, form in reqs:
                want = model.do(m, path, form); st, h, b = ask(m, path, form)
                if path.startswith("/accounts?") or path == "/accounts" and m == "GET":  # other scenarios' accounts are listed too
                    b = "".join(l + "\n" for l in b.split("\n") if l.startswith(prefix))
                if not same(want, st, h, b) and fail is None: fail = f"{m} {path} {form}: want {want}, got {st} {b[:120]!r}"
            res["scenarios"][name] = {"ok": fail is None, "trap": trap, "since": oracle.SCENARIOS[i][1], "detail": fail}
        for seed in (1, 2, 3) if up else ():
            model, first = oracle.Office(step), None
            for k, (m, path, form) in enumerate(oracle.random_requests(seed, step, 120)):
                want = model.do(m, path, form); st, h, b = ask(m, path, form)
                if not same(want, st, h, b) and first is None: first = f"request {k}: {m} {path} {form}: want {want}, got {st} {b[:120]!r}"
            res["random"].append(first)
    finally:
        if p.poll() is None: p.kill()
    res["rules_broken"] = sorted(broken)
    res["ok"] = up and all(s["ok"] for s in res["scenarios"].values()) and not any(res["random"]) and not broken
    if not checked: res["check_output"] = out[-1500:]
    if not up: res["log"] = open(log, encoding="utf-8", errors="replace").read()[-1500:]
    return res

def task(arm, work, name, port):
    """The task's hidden HTTP test, without the checks that read ol source."""
    checked, out, p, up, log = started(arm, work, port)
    client = Client(port)
    class T:
        src, results = "", []
        def rec(self, n, ok, detail=""): self.results.append((n, bool(ok), str(detail)[:200])); return bool(ok)
        def req(self, m, path, form=None):  # as testlib.T.req: a body only when there is a form
            return client.ask(m, path, form)
    sys.modules["testlib"] = types.SimpleNamespace(main=None)
    spec = importlib.util.spec_from_file_location("t", os.path.join(HERE, "..", "tasks", name, "test.py"))
    mod = importlib.util.module_from_spec(spec); spec.loader.exec_module(mod)
    t = T(); t.results = []
    try:
        if up: mod.run(t)
    except Infra: raise
    except Exception as e: t.rec("test_crashed", False, repr(e))
    finally:
        if p.poll() is None: p.kill()
    rs = [r for r in t.results if not r[0].startswith("states_")]
    return {"checked": checked, "up": up, "passed": sum(r[1] for r in rs), "total": len(rs), "failed": [[r[0], r[2]] for r in rs if not r[1]],
            "ok": up and bool(rs) and all(r[1] for r in rs), "check_output": "" if checked else out[-1500:]}

if __name__ == "__main__":
    kind, arm, work, what, port = sys.argv[1:6]
    r = office(arm, work, int(what), int(port)) if kind == "office" else task(arm, work, what, int(port))
    print(json.dumps(r, indent=1))
