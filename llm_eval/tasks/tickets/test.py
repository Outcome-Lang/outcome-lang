"""Hidden acceptance test for the tickets task (held out: its transcripts are not read
when choosing changes). Usage: test.py APP.ol OUTDIR"""
import re, sys
sys.path.insert(0, "/eval/harness")
from testlib import main

def run(t):
    src = t.src
    t.rec("states_key", re.search(r"^\s*key\s+\w+\s*\(", src, re.M) is not None)
    t.rec("states_answers", "answers request" in src or re.search(r"^\s*route\s", src, re.M) is not None)  # routes declare (and prove) their answers
    t.rec("states_always_next", re.search(r"always\s+next\s+\w+", src) is not None)

    def ok(name, got, status, body=None):
        s, h, b = got
        good = s == status and (body is None or b == body) and "text/plain" in h.get("Content-Type", "")
        return t.rec(name, good, f"{s} {b[:200]!r}")

    ok("list_empty", t.req("GET", "/tickets"), 200, "")
    ids = []
    for title in ["Write the spec", "Prove <it>", "Ship"]:
        s, h, b = t.req("POST", "/tickets", {"title": title})
        good = s == 201 and b.strip().isdigit()
        t.rec(f"create {title}", good, f"{s} {b[:100]!r}")
        ids.append(int(b.strip()) if good else -1)
    t.rec("ids_distinct", len(set(ids)) == 3 and -1 not in ids, str(ids))
    for name, form in [("bad_empty", {"title": ""}), ("bad_long", {"title": "t" * 101}), ("bad_missing", {})]:
        ok(name, t.req("POST", "/tickets", form), 400, "invalid ticket")
    ok("create_boundary", t.req("POST", "/tickets", {"title": "t" * 100}), 201)
    a, b2, c = ids
    lines = sorted([(a, "Write the spec"), (b2, "Prove <it>"), (c, "Ship")])

    ok("get_one", t.req("GET", f"/tickets/{a}"), 200, f"{a} open Write the spec")
    ok("get_missing", t.req("GET", "/tickets/12345"), 404)
    ok("finish_open", t.req("POST", f"/tickets/{a}/finish"), 409, "cannot finish")
    ok("reopen_open", t.req("POST", f"/tickets/{a}/reopen"), 409, "cannot reopen")
    ok("start", t.req("POST", f"/tickets/{a}/start"), 200, "doing")
    ok("start_doing", t.req("POST", f"/tickets/{a}/start"), 409, "cannot start")
    ok("finish", t.req("POST", f"/tickets/{a}/finish"), 200, "done")
    ok("start_b", t.req("POST", f"/tickets/{b2}/start"), 200, "doing")
    ok("get_done", t.req("GET", f"/tickets/{a}"), 200, f"{a} done Write the spec")
    ok("start_missing", t.req("POST", "/tickets/12345/start"), 404)
    ok("bad_action", t.req("POST", f"/tickets/{a}/explode"), 404)

    s, h, body = t.req("GET", "/tickets")
    status = {a: "done", b2: "doing", c: "open"}
    want = "".join(f"{i} {status[i]} {ti}\n" for i, ti in lines if i in status)
    got = "".join(l + "\n" for l in body.split("\n") if l and not l.endswith("t" * 100))
    t.rec("list", s == 200 and got == want, f"{s} {body[:300]!r}")
    for st in ["open", "doing", "done"]:
        want = "".join(f"{i} {status[i]} {ti}\n" for i, ti in lines if status[i] == st)
        s, h, body = t.req("GET", f"/tickets?status={st}")
        got = "".join(l + "\n" for l in body.split("\n") if l and not l.endswith("t" * 100))
        t.rec(f"filter_{st}", s == 200 and got == want, f"{s} {body[:300]!r}")
    ok("reopen", t.req("POST", f"/tickets/{a}/reopen"), 200, "open")
    ok("get_reopened", t.req("GET", f"/tickets/{a}"), 200, f"{a} open Write the spec")

    s, h, b = t.req("GET", "/nope"); t.rec("get_404", s == 404, f"{s}")
    s, h, b = t.req("POST", "/nope", {}); t.rec("post_404", s == 404, f"{s}")
    s, h, b = t.req("DELETE", f"/tickets/{a}"); t.rec("delete_405", s == 405, f"{s}")

if __name__ == "__main__":
    main(run, total=34)
