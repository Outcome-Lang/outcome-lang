input  request(rid: int, method: str, path: str)
input  segment(rid: int, pos: int, seg: str)
input  form(rid: int, key: str, value: str)
input  tick(rid: int)
output response(rid: int, status: int, ctype: str, body: str)

state ticket(id: int, title: str, status: str)
view good(rid: int, t: str)
view mvreq(rid: int, id: int, verb: str)
view bad(rid: int, verb: str)
view okmove(rid: int, id: int, verb: str)
view changed(id: int)
view getone(rid: int, body: str)
view line(rid: int, id: int, text: str)
view rows(rid: int, ls: list<(int, str)>)

fn from_of(v: str) = if v == "start" then "open" else if v == "finish" then "doing" else "done".
fn to_of(v: str) = if v == "start" then "doing" else if v == "finish" then "done" else "open".

always ticket(id, t, st) => (st == "open" || st == "doing" || st == "done") && len(t) >= 1 && len(t) <= 100.
key ticket(id).
key good().
key okmove().
key bad().
key getone().
key mvreq().
key response(rid).
always next ticket(id, t, st) => ticket(id, t, _) || form(id, "title", t).
answers request(rid) by response(rid).

good(rid, t) :- tick(rid), request(rid, "POST", "/tickets"), form(rid, "title", t), len(t) >= 1, len(t) <= 100.

next ticket(rid, t, "open") :- good(rid, t), form(rid, "title", t).
next ticket(id, t, st) :- ticket(id, t, st), not changed(id), not good(id, _).
next ticket(id, t, to_of(v)) :- ticket(id, t, _), okmove(_, id, v), not good(id, _).
changed(id) :- okmove(_, id, _).

mvreq(rid, id, v) :- tick(rid), request(rid, "POST", p), segment(rid, 1, s), segment(rid, 2, v), id = int(s), s == show(id),
  p == "/tickets/" ++ s ++ "/" ++ v, v == "start".
mvreq(rid, id, v) :- tick(rid), request(rid, "POST", p), segment(rid, 1, s), segment(rid, 2, v), id = int(s), s == show(id),
  p == "/tickets/" ++ s ++ "/" ++ v, v == "finish".
mvreq(rid, id, v) :- tick(rid), request(rid, "POST", p), segment(rid, 1, s), segment(rid, 2, v), id = int(s), s == show(id),
  p == "/tickets/" ++ s ++ "/" ++ v, v == "reopen".

bad(rid, v) :- tick(rid), mvreq(rid, id, v), ticket(id, _, st), st != from_of(v).
okmove(rid, id, v) :- tick(rid), mvreq(rid, id, v), ticket(id, _, st), st == from_of(v).

response(rid, 201, "text/plain; charset=utf-8", show(rid)) :- request(rid, "POST", "/tickets"), good(rid, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid ticket") :- request(rid, "POST", "/tickets"), not good(rid, _).
response(rid, 200, "text/plain; charset=utf-8", to_of(v)) :- request(rid, "POST", p), p != "/tickets", okmove(rid, _, v).
response(rid, 409, "text/plain; charset=utf-8", "cannot " ++ v) :- request(rid, "POST", p), p != "/tickets", bad(rid, v), not okmove(rid, _, _).
response(rid, 404, "text/plain; charset=utf-8", "not found") :- request(rid, "POST", p), p != "/tickets", not okmove(rid, _, _), not bad(rid, _).

getone(rid, show(id) ++ " " ++ st ++ " " ++ t) :- tick(rid), request(rid, "GET", p), segment(rid, 1, s), id = int(s), ticket(id, t, st), p == "/tickets/" ++ s, s == show(id).
response(rid, 200, "text/plain; charset=utf-8", b) :- request(rid, "GET", p), p != "/tickets", getone(rid, b).
response(rid, 404, "text/plain; charset=utf-8", "not found") :- request(rid, "GET", p), p != "/tickets", not getone(rid, _).

line(rid, id, show(id) ++ " " ++ st ++ " " ++ t ++ "\n") :- tick(rid), request(rid, "GET", "/tickets"), not form(rid, "status", _), ticket(id, t, st).
line(rid, id, show(id) ++ " " ++ st ++ " " ++ t ++ "\n") :- tick(rid), request(rid, "GET", "/tickets"), form(rid, "status", f), ticket(id, t, st), st == f.
rows(rid, collect((id, l))) :- line(rid, id, l).
response(rid, 200, "text/plain; charset=utf-8", fold ls from "" with (r, acc) => r.1 ++ acc) :- request(rid, "GET", "/tickets"), rows(rid, ls).
response(rid, 200, "text/plain; charset=utf-8", "") :- request(rid, "GET", "/tickets"), not rows(rid, _).

response(rid, 405, "text/plain; charset=utf-8", "method not allowed") :- request(rid, m, _), m != "GET", m != "POST".
