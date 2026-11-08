input request(rid: int, method: str, path: str)
output response(rid: int, status: int, ctype: str, body: str)
key response(rid).
state piece(g: int, c: int, k: int, f: int, r: int)
key piece(g, f, r).
keep piece.
type row = (c: int, k: int, f: int, r: int).
view pieces(g: int, rows: list<row>)
pieces(g, collect((c: c, k: k, f: f, r: r))) :- piece(g, c, k, f, r).
key pieces(g).
route GET "/" => home.
response(rid, 200, "text/plain", "ok") :- home(rid).
