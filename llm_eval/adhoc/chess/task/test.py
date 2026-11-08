"""Smoke test for the ad hoc chess task (not an eval task): proved? does it play?"""
import sys, re
sys.path.insert(0, "/eval/harness")
from testlib import *

def run(t):
    s, h, b = t.req("GET", "/")
    t.rec("index 200", s == 200, s)
    s, h, b = t.req("POST", "/new", {"mode": "human"})
    t.rec("new human 303", s == 303, (s, h.get("Location")))
    loc = h.get("Location", "")
    m = re.search(r"/game/(\d+)/white", loc)
    gid = m.group(1) if m else "1"
    s, h, b = t.req("GET", f"/game/{gid}/white")
    t.rec("board page", s == 200 and ("♔" in b or "♙" in b), s)
    s, h, b = t.req("POST", f"/game/{gid}/move/white", {"from": "e2", "to": "e4"})
    t.rec("e2e4", s == 303, s)
    s, h, b = t.req("POST", f"/game/{gid}/move/white", {"from": "d2", "to": "d4"})
    t.rec("not white's turn 400", s == 400, s)
    s, h, b = t.req("POST", f"/game/{gid}/move/black", {"from": "e7", "to": "e4"})
    t.rec("illegal pawn 400", s == 400, s)
    for side, f, to in [("black", "f7", "f6"), ("white", "d2", "d4"), ("black", "g7", "g5")]:
        s, h, b = t.req("POST", f"/game/{gid}/move/{side}", {"from": f, "to": to})
    t.rec("opening moves", s == 303, s)
    s, h, b = t.req("POST", f"/game/{gid}/move/white", {"from": "d1", "to": "h5"})
    s, h, b = t.req("GET", f"/game/{gid}/white")
    t.rec("checkmate shown", "white wins" in b, b[:300])
    s, h, b = t.req("POST", f"/game/{gid}/move/black", {"from": "a7", "to": "a6"})
    t.rec("move after mate 400", s == 400, s)
    s, h, b = t.req("POST", "/new", {"mode": "bot"})
    m = re.search(r"/game/(\d+)/white", h.get("Location", ""))
    bid = m.group(1) if m else "2"
    s, h, b = t.req("POST", f"/game/{bid}/move/white", {"from": "e2", "to": "e4"})
    s2, h2, b2 = t.req("POST", f"/game/{bid}/move/white", {"from": "d2", "to": "d4"})
    t.rec("bot replied", s == 303 and s2 == 303, (s, s2))
    s, h, b = t.req("GET", "/game/999/white")
    t.rec("missing game 404", s == 404, s)

main(run, 14)
