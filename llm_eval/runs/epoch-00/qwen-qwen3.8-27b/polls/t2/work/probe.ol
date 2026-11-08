input request(rid: int, method: str, path: str)
input segment(rid: int, pos: int, seg: str)

view a(rid: int, s: str)
a(rid, s) :- request(rid, "POST", p), p != "x", segment(rid, 0, "poll"), segment(rid, 1, s).

view b(rid: int)
b(rid) :- a(rid, s).
always b(rid) => segment(rid, 0, "poll") && segment(rid, 1, _).
