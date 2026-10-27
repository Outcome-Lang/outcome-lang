// Ticket tracker API.

state ticket(id: int, title: str, status: str).
input request(rid: int, method: str, path: str).
input segment(rid: int, pos: int, seg: str).
input form(rid: int, key: str, value: str).
output response(rid: int, status: int, ctype: str, body: str).

key ticket(id).
key response(rid).
key moved(rid).
key act(rid).

always ticket(id, t, s) => (s == "open" || s == "doing" || s == "done") && len(t) >= 1 && len(t) <= 100.
always next ticket(id, t, s) => ticket(id, t, _) || create(id, t).

answers request(rid) by response(rid) else response(rid, 404, "text/plain; charset=utf-8", "not found").

// POST /tickets
view create_try(rid: int)
create_try(rid) :- request(rid, "POST", _), segment(rid, 0, "tickets"), not segment(rid, 1, _).

view create(rid: int, t: str)
create(rid, t) :- create_try(rid), not ticket(rid, _, _), form(rid, "title", t), len(t) >= 1, len(t) <= 100.

next ticket(rid, t, "open") :- create(rid, t).

// POST /tickets/ID/ACTION
view act(rid: int, id: int, a: str)
act(rid, int(s), a) :- request(rid, "POST", _), segment(rid, 0, "tickets"), segment(rid, 1, s), segment(rid, 2, a), not segment(rid, 3, _), (a == "start" || a == "finish" || a == "reopen").

view moved(rid: int, id: int, to: str)
moved(rid, id, "doing") :- act(rid, id, "start"), ticket(id, _, "open").
moved(rid, id, "done") :- act(rid, id, "finish"), ticket(id, _, "doing").
moved(rid, id, "open") :- act(rid, id, "reopen"), ticket(id, _, "done").

next ticket(id, t, s) :- ticket(id, t, s), not moved(_, id, _), not create(id, _).
next ticket(id, t, to) :- request(rid, "POST", _), ticket(id, t, _), moved(rid, id, to), not create(id, _).

// GET /tickets and GET /tickets?status=S
view list_req(rid: int)
list_req(rid) :- request(rid, "GET", _), segment(rid, 0, "tickets"), not segment(rid, 1, _).

view shown(rid: int, id: int, line: str)
shown(rid, id, show(id) ++ " " ++ s ++ " " ++ t ++ "\n") :- list_req(rid), ticket(id, t, s), not form(rid, "status", _).
shown(rid, id, show(id) ++ " " ++ s ++ " " ++ t ++ "\n") :- list_req(rid), ticket(id, t, s), form(rid, "status", s).

view listing(rid: int, rows: list<(int, str)>)
listing(rid, collect((id, line))) :- shown(rid, id, line).

// GET /tickets/ID
view detail_req(rid: int, id: int)
detail_req(rid, int(s)) :- request(rid, "GET", _), segment(rid, 0, "tickets"), segment(rid, 1, s), not segment(rid, 2, _).

// Responses.
response(rid, 201, "text/plain; charset=utf-8", show(rid)) :- request(rid, "POST", _), segment(rid, 0, "tickets"), not segment(rid, 1, _), create(rid, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid ticket") :- request(rid, "POST", _), segment(rid, 0, "tickets"), not segment(rid, 1, _), not create(rid, _).

response(rid, 200, "text/plain; charset=utf-8", to) :- request(rid, "POST", _), segment(rid, 1, _), moved(rid, _, to).
response(rid, 409, "text/plain; charset=utf-8", "cannot " ++ a) :- request(rid, "POST", _), segment(rid, 1, _), act(rid, id, a), ticket(id, _, _), not moved(rid, _, _).

response(rid, 200, "text/plain; charset=utf-8", join(fold rows from nil<str> with (r, acc) => r.1 :: acc)) :- request(rid, "GET", _), segment(rid, 0, "tickets"), not segment(rid, 1, _), listing(rid, rows).
response(rid, 200, "text/plain; charset=utf-8", "") :- request(rid, "GET", _), segment(rid, 0, "tickets"), not segment(rid, 1, _), list_req(rid), not listing(rid, _).

response(rid, 200, "text/plain; charset=utf-8", show(id) ++ " " ++ s ++ " " ++ t) :- request(rid, "GET", _), segment(rid, 0, "tickets"), segment(rid, 1, _), not segment(rid, 2, _), detail_req(rid, id), ticket(id, t, s).

response(rid, 405, "text/plain; charset=utf-8", "method not allowed") :- request(rid, m, _), m != "GET", m != "POST".
