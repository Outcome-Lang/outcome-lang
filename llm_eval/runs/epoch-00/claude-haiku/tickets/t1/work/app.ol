// Ticket tracker over HTTP.

input request(rid: int, method: str, path: str)
input segment(rid: int, pos: int, seg: str)
input form(rid: int, key: str, value: str)

state ticket(id: int, title: str, status: str)

view verb(rid: int, id: int, v: str)
view verb_ref(rid: int, id: int, v: str)
key verb_ref(rid).
view move(rid: int, id: int, to: str)
key move(rid).
view gid(rid: int, id: int)
view gt(rid: int, id: int, t: str, st: str)
view shown(rid: int, id: int, t: str, s: str)
view listing(rid: int, rows: list<(int, str)>)

output response(rid: int, status: int, ctype: str, body: str)

key ticket(id).
key response(rid).
answers request(rid) by response(rid).

always ticket(id, t, s) => len(t) >= 1 && len(t) <= 100 && (s == "open" || s == "doing" || s == "done").
always next ticket(id, t, s) => ticket(id, t, _) || form(id, "title", t).

// creating
view tv(rid: int, ok: bool)
key tv(rid).
tv(rid, len(t) >= 1 && len(t) <= 100) :- request(rid, "POST", "/tickets"), form(rid, "title", t).
next ticket(rid, t, "open") :- tv(rid, true), form(rid, "title", t), len(t) >= 1, len(t) <= 100, not ticket(rid, _, _).

// moves
verb(rid, int(s), v) :- request(rid, "POST", p), p != "/tickets",
  segment(rid, 0, "tickets"), segment(rid, 1, s), segment(rid, 2, v), not segment(rid, 3, _),
  v == "start" || v == "finish" || v == "reopen".
verb_ref(rid, id, v) :- verb(rid, id, v), ticket(id, _, _).
move(rid, id, "doing") :- verb_ref(rid, id, "start"), ticket(id, _, "open").
move(rid, id, "done") :- verb_ref(rid, id, "finish"), ticket(id, _, "doing").
move(rid, id, "open") :- verb_ref(rid, id, "reopen"), ticket(id, _, "done").
next ticket(id, t, "doing") :- ticket(id, t, "open"), move(_, id, "doing").
next ticket(id, t, "done") :- ticket(id, t, "doing"), move(_, id, "done").
next ticket(id, t, "open") :- ticket(id, t, "done"), move(_, id, "open").
next ticket(id, t, s) :- ticket(id, t, s), not move(_, id, _).

// single ticket
gid(rid, int(s)) :- request(rid, "GET", p), p != "/tickets", segment(rid, 0, "tickets"), segment(rid, 1, s),
  not segment(rid, 2, _).
gt(rid, id, t, st) :- gid(rid, id), ticket(id, t, st).

// listing
shown(rid, id, t, s) :- request(rid, "GET", "/tickets"), not form(rid, "status", _), ticket(id, t, s).
shown(rid, id, t, s) :- request(rid, "GET", "/tickets"), form(rid, "status", s), ticket(id, t, s).
listing(rid, collect((id, show(id) ++ " " ++ s ++ " " ++ t ++ "\n"))) :- shown(rid, id, t, s).

// responses
response(rid, 201, "text/plain; charset=utf-8", show(rid)) :- tv(rid, true), request(rid, "POST", "/tickets").
response(rid, 400, "text/plain; charset=utf-8", "invalid ticket") :- request(rid, "POST", "/tickets"), not tv(rid, true).
response(rid, 200, "text/plain; charset=utf-8", to) :- move(rid, _, to), request(rid, "POST", p), p != "/tickets".
response(rid, 409, "text/plain; charset=utf-8", "cannot " ++ v) :- verb_ref(rid, _, v), not move(rid, _, _), request(rid, "POST", p), p != "/tickets".
response(rid, 404, "text/plain; charset=utf-8", "not found") :- request(rid, "POST", p), p != "/tickets", not verb_ref(rid, _, _), not move(rid, _, _).

response(rid, 200, "text/plain; charset=utf-8", join(fold rows from nil<str> with (r, acc) => r.1 :: acc)) :- listing(rid, rows), request(rid, "GET", "/tickets").
response(rid, 200, "text/plain; charset=utf-8", "") :- request(rid, "GET", "/tickets"), not listing(rid, _).

response(rid, 200, "text/plain; charset=utf-8", show(id) ++ " " ++ st ++ " " ++ t) :- gt(rid, id, t, st), request(rid, "GET", p), p != "/tickets".
response(rid, 404, "text/plain; charset=utf-8", "not found") :- gid(rid, _), not gt(rid, _, _, _), request(rid, "GET", p), p != "/tickets".
response(rid, 404, "text/plain; charset=utf-8", "not found") :- request(rid, "GET", p), p != "/tickets", not gid(rid, _), not gt(rid, _, _, _).

response(rid, 405, "text/plain; charset=utf-8", "method not allowed") :- request(rid, m, _), m != "GET", m != "POST".
