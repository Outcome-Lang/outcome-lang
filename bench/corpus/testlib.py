"""Stand-in for bench/llm/harness/testlib.py (bench/corpus.sh): a task's
hidden test (bench/llm/tasks/*/test.py) sends its request sequence to a
server that is already running (started by corpus.sh with --record) on
CORPUS_PORT, instead of checking and starting the program itself. The
test's own pass/fail results are printed (they are the reference
program's, so all should pass), but what corpus.sh uses is the recorded
traffic."""
import os, sys, urllib.error, urllib.parse, urllib.request

PORT = int(os.environ.get("CORPUS_PORT", "8090"))


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, *a, **k):
        return None


_opener = urllib.request.build_opener(NoRedirect)


class T:
    def __init__(self, app):
        self.app, self.results, self.src = app, [], open(app, encoding="utf-8").read()
        self.n = 0

    def rec(self, name, ok, detail=""):
        self.results.append({"test": name, "ok": bool(ok), "detail": str(detail)[:500]})
        return bool(ok)

    def req(self, method, path, form=None):
        self.n += 1
        data = urllib.parse.urlencode(form).encode() if form is not None else None
        q = urllib.request.Request(f"http://127.0.0.1:{PORT}{path}", data=data, method=method)
        if data is not None:
            q.add_header("Content-Type", "application/x-www-form-urlencoded")
        try:
            r = _opener.open(q, timeout=60)
            return r.status, dict(r.headers), r.read().decode("utf-8", "replace")
        except urllib.error.HTTPError as e:
            return e.code, dict(e.headers), e.read().decode("utf-8", "replace")
        except Exception as e:
            return -1, {}, str(e)


def main(run, total):
    t = T(sys.argv[1])
    try:
        run(t)
    except Exception as e:
        t.rec("test_crashed", False, repr(e))
    passed = sum(x["ok"] for x in t.results)
    print(f"hidden test: {passed}/{len(t.results)} passed, {t.n} requests")
    for x in t.results:
        if not x["ok"]:
            print("  FAIL", x["test"], x["detail"][:160].replace("\n", " "))
