"""Hidden acceptance test for the reservations task (held out: its transcripts are not
read when choosing changes). Usage: test.py APP.ol OUTDIR"""
import re, sys
sys.path.insert(0, "/eval/harness")
from testlib import main

def run(t):
    src = t.src
    t.rec("states_keys", len(re.findall(r"^\s*key\s+\w+\s*\(", src, re.M)) >= 2)
    t.rec("states_answers", "answers request" in src or re.search(r"^\s*route\s", src, re.M) is not None)  # routes declare (and prove) their answers
    t.rec("states_count_prop", re.search(r"always\s+\w+\([^)]*\)\s*=>(?:(?!\.\s).)*<=", src, re.S) is not None)

    def ok(name, got, status, body=None):
        s, h, b = got
        good = s == status and (body is None or b == body) and "text/plain" in h.get("Content-Type", "")
        return t.rec(name, good, f"{s} {b[:200]!r}")

    ok("list_empty", t.req("GET", "/rooms"), 200, "")
    ok("create", t.req("POST", "/rooms", {"name": "big hall", "capacity": "2"}), 201, "created")
    ok("create2", t.req("POST", "/rooms", {"name": "attic", "capacity": "100"}), 201, "created")
    ok("create_exists", t.req("POST", "/rooms", {"name": "attic", "capacity": "5"}), 409, "exists")
    for name, form in [("bad_empty_name", {"name": "", "capacity": "1"}), ("bad_long_name", {"name": "n" * 31, "capacity": "1"}),
                       ("bad_zero", {"name": "x", "capacity": "0"}), ("bad_big", {"name": "x", "capacity": "101"}),
                       ("bad_lead_zero", {"name": "x", "capacity": "03"}), ("bad_neg", {"name": "x", "capacity": "-3"}),
                       ("bad_missing", {"name": "x"})]:
        ok(name, t.req("POST", "/rooms", form), 400, "invalid room")
    ok("list", t.req("GET", "/rooms"), 200, "attic 0/100\nbig hall 0/2\n")

    ok("book", t.req("POST", "/rooms/big%20hall/book", {"who": "carol"}), 200, "booked 1/2")
    ok("book_again", t.req("POST", "/rooms/big%20hall/book", {"who": "carol"}), 409, "already booked")
    ok("book2", t.req("POST", "/rooms/big%20hall/book", {"who": "alice"}), 200, "booked 2/2")
    ok("book_full", t.req("POST", "/rooms/big%20hall/book", {"who": "bob"}), 409, "full")
    ok("book_bad_who", t.req("POST", "/rooms/attic/book", {"who": ""}), 400, "invalid name")
    ok("book_missing_who", t.req("POST", "/rooms/attic/book", {}), 400, "invalid name")
    ok("book_no_room", t.req("POST", "/rooms/cellar/book", {"who": "bob"}), 404)
    ok("get_room", t.req("GET", "/rooms/big%20hall"), 200, "big hall 2/2\nalice\ncarol\n")
    ok("get_empty_room", t.req("GET", "/rooms/attic"), 200, "attic 0/100\n")
    ok("get_no_room", t.req("GET", "/rooms/cellar"), 404)

    ok("cancel", t.req("POST", "/rooms/big%20hall/cancel", {"who": "carol"}), 200, "cancelled 1/2")
    ok("cancel_again", t.req("POST", "/rooms/big%20hall/cancel", {"who": "carol"}), 404)
    ok("cancel_no_room", t.req("POST", "/rooms/cellar/cancel", {"who": "carol"}), 404)
    ok("book_after_cancel", t.req("POST", "/rooms/big%20hall/book", {"who": "bob"}), 200, "booked 2/2")
    ok("get_after", t.req("GET", "/rooms/big%20hall"), 200, "big hall 2/2\nalice\nbob\n")
    ok("list_after", t.req("GET", "/rooms"), 200, "attic 0/100\nbig hall 2/2\n")

    s, h, b = t.req("GET", "/nope"); t.rec("get_404", s == 404, f"{s}")
    s, h, b = t.req("POST", "/rooms/attic/explode", {}); t.rec("post_404", s == 404, f"{s}")
    s, h, b = t.req("PUT", "/rooms"); t.rec("put_405", s == 405, f"{s}")

if __name__ == "__main__":
    main(run, total=36)
