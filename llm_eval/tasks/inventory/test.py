"""Hidden acceptance test for the inventory task (held out: its transcripts are not read
when choosing changes). Usage: test.py APP.ol OUTDIR"""
import re, sys
sys.path.insert(0, "/eval/harness")
from testlib import main

def run(t):
    src = t.src
    t.rec("states_key", re.search(r"^\s*key\s+\w+\s*\(", src, re.M) is not None)
    t.rec("states_answers", "answers request" in src or re.search(r"^\s*route\s", src, re.M) is not None)  # routes declare (and prove) their answers
    t.rec("states_qty_prop", re.search(r"always(?:(?!\.\s).)*1000000", src, re.S) is not None)

    def ok(name, got, status, body=None):
        s, h, b = got
        good = s == status and (body is None or b.strip() == body) and "text/plain" in h.get("Content-Type", "")
        return t.rec(name, good, f"{s} {b[:200]!r}")

    ok("list_empty", t.req("GET", "/items"), 200, "")
    ok("create", t.req("POST", "/items", {"name": "red apple", "qty": "10"}), 201, "created")
    ok("create2", t.req("POST", "/items", {"name": "banana", "qty": "0"}), 201, "created")
    ok("create_max", t.req("POST", "/items", {"name": "cherry", "qty": "1000000"}), 201, "created")
    ok("create_exists", t.req("POST", "/items", {"name": "banana", "qty": "3"}), 409, "exists")
    for name, form in [("bad_empty_name", {"name": "", "qty": "1"}), ("bad_long_name", {"name": "n" * 41, "qty": "1"}),
                       ("bad_neg", {"name": "x", "qty": "-3"}), ("bad_plus", {"name": "x", "qty": "+3"}),
                       ("bad_lead_zero", {"name": "x", "qty": "07"}), ("bad_junk", {"name": "x", "qty": "3x"}),
                       ("bad_empty_qty", {"name": "x", "qty": ""}), ("bad_big", {"name": "x", "qty": "1000001"}),
                       ("bad_missing", {"name": "x"})]:
        ok(name, t.req("POST", "/items", form), 400, "invalid item")
    ok("list", t.req("GET", "/items"), 200, "banana 0\ncherry 1000000\nred apple 10")
    ok("get", t.req("GET", "/items/red%20apple"), 200, "red apple 10")
    ok("get_missing", t.req("GET", "/items/durian"), 404)

    ok("add", t.req("POST", "/items/red%20apple/add/5"), 200, "15")
    ok("add_too_many", t.req("POST", "/items/cherry/add/1"), 409, "too many")
    ok("add_zero", t.req("POST", "/items/banana/add/0"), 400, "invalid amount")
    ok("add_junk", t.req("POST", "/items/banana/add/x1"), 400, "invalid amount")
    ok("add_missing", t.req("POST", "/items/durian/add/1"), 404)
    ok("take", t.req("POST", "/items/red%20apple/take/15"), 200, "0")
    ok("take_not_enough", t.req("POST", "/items/red%20apple/take/1"), 409, "not enough")
    ok("take_missing", t.req("POST", "/items/durian/take/1"), 404)
    ok("unchanged_after_409", t.req("GET", "/items/cherry"), 200, "cherry 1000000")
    ok("delete", t.req("POST", "/items/banana/delete"), 200, "deleted")
    ok("delete_missing", t.req("POST", "/items/banana/delete"), 404)
    ok("list_after", t.req("GET", "/items"), 200, "cherry 1000000\nred apple 0")

    s, h, b = t.req("GET", "/nope"); t.rec("get_404", s == 404, f"{s}")
    s, h, b = t.req("POST", "/items/cherry/frobnicate/1"); t.rec("post_404", s == 404, f"{s}")
    s, h, b = t.req("PUT", "/items"); t.rec("put_405", s == 405, f"{s}")

if __name__ == "__main__":
    main(run, total=37)
