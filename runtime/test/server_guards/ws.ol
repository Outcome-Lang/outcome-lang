input  request(rid: int, method: str, path: str)
input  ws_open(rid: int, conn: int)
input  ws_msg(rid: int, conn: int, text: str)
input  ws_close(rid: int, conn: int)
output ws_send(rid: int, conn: int, text: str)
output response(rid: int, status: int, ctype: str, body: str) {
  key rid.
}
state member(conn: int) {
  key conn.
  keep.
}
state said(id: int, conn: int, text: str) {
  key id.
  keep.
}
add member(c) :- ws_open(_, c).
delete member(conn: c) :- ws_close(_, c).
add said(rid, c, t) :- ws_msg(rid, c, t).
ws_send(rid, c, t) :- ws_msg(rid, _, t), member(c).
view cnt(rid: int, n: int)
cnt(rid, count()) :- request(rid, _, _), said(_, _, _).
view mem(rid: int, n: int)
mem(rid, count()) :- request(rid, _, _), member(_).
response(rid, 200, "text/plain", "said " ++ show(n) ++ "\n") :- request(rid, _, "/"), cnt(rid, n).
response(rid, 200, "text/plain", "said 0\n") :- request(rid, _, "/"), not cnt(rid, _).
response(rid, 200, "text/plain", "members " ++ show(n) ++ "\n") :- request(rid, _, "/m"), mem(rid, n).
response(rid, 200, "text/plain", "members 0\n") :- request(rid, _, "/m"), not mem(rid, _).
response(rid, 404, "text/plain", "nf\n") :- request(rid, _, p), p != "/", p != "/m".
