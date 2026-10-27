input  request(rid: int, method: str, path: str)
input  segment(rid: int, pos: int, seg: str)
input  form(rid: int, key: str, value: str)
output response(rid: int, status: int, ctype: str, body: str)
key response(rid).

refine Title = str where length(value) >= 1 && length(value) <= 100.
state ticket(id: int, title: Title, status: str)
key ticket(id).
keep ticket.

always ticket(id, t, s) => s == "open" || s == "doing" || s == "done".
always next ticket(id, t, s) => ticket(id, t, _) || create(id, t).

route POST "/tickets" form(title: Title) => create.
route GET "/tickets" => listing.
route GET "/tickets/{id: int}" => one.
route POST "/tickets/{id: int}/start" => start.
route POST "/tickets/{id: int}/finish" => finish.
route POST "/tickets/{id: int}/reopen" => reopen.

// POST /tickets
add ticket(rid, t, "open") :- create(rid, t).
response(rid, 201, "text/plain; charset=utf-8", show(rid)) :- create(rid, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid ticket") :- create#bad(rid).

// GET /tickets and GET /tickets?status=S
view shown(rid: int, id: int, line: str)
shown(rid, id, line) :- listing(rid), not form(rid, "status", _), ticket(id, t, s),
  line = show(id) ++ " " ++ s ++ " " ++ t.value ++ "\n".
shown(rid, id, line) :- listing(rid), form(rid, "status", s), ticket(id, t, s),
  line = show(id) ++ " " ++ s ++ " " ++ t.value ++ "\n".
view rows(rid: int, rows: list<(int, str)>)
rows(rid, collect((id, line))) :- shown(rid, id, line).
response(rid, 200, "text/plain; charset=utf-8", join(fold rs from nil<str> with (r, acc) => r.1 :: acc)) :- listing(rid), rows(rid, rs).
response(rid, 200, "text/plain; charset=utf-8", "") :- listing(rid), not rows(rid, _).

// GET /tickets/ID
response(rid, 200, "text/plain; charset=utf-8", show(id) ++ " " ++ s ++ " " ++ t.value) :- one(rid, id), ticket(id, t, s).
response(rid, 404, "text/plain; charset=utf-8", "no such ticket") :- one(rid, id), not ticket(id, _, _).
response(rid, 404, "text/plain; charset=utf-8", "no such ticket") :- one#bad(rid).

// POST /tickets/ID/start: open -> doing
update ticket(id, t, "doing") :- start(rid, id), ticket(id, t, "open").
response(rid, 200, "text/plain; charset=utf-8", "doing") :- start(rid, id), ticket(id, _, "open").
response(rid, 409, "text/plain; charset=utf-8", "cannot start") :- start(rid, id), ticket(id, _, _), not ticket(id, _, "open").
response(rid, 404, "text/plain; charset=utf-8", "no such ticket") :- start(rid, id), not ticket(id, _, _).
response(rid, 404, "text/plain; charset=utf-8", "no such ticket") :- start#bad(rid).

// POST /tickets/ID/finish: doing -> done
update ticket(id, t, "done") :- finish(rid, id), ticket(id, t, "doing").
response(rid, 200, "text/plain; charset=utf-8", "done") :- finish(rid, id), ticket(id, _, "doing").
response(rid, 409, "text/plain; charset=utf-8", "cannot finish") :- finish(rid, id), ticket(id, _, _), not ticket(id, _, "doing").
response(rid, 404, "text/plain; charset=utf-8", "no such ticket") :- finish(rid, id), not ticket(id, _, _).
response(rid, 404, "text/plain; charset=utf-8", "no such ticket") :- finish#bad(rid).

// POST /tickets/ID/reopen: done -> open
update ticket(id, t, "open") :- reopen(rid, id), ticket(id, t, "done").
response(rid, 200, "text/plain; charset=utf-8", "open") :- reopen(rid, id), ticket(id, _, "done").
response(rid, 409, "text/plain; charset=utf-8", "cannot reopen") :- reopen(rid, id), ticket(id, _, _), not ticket(id, _, "done").
response(rid, 404, "text/plain; charset=utf-8", "no such ticket") :- reopen(rid, id), not ticket(id, _, _).
response(rid, 404, "text/plain; charset=utf-8", "no such ticket") :- reopen#bad(rid).

// Anything else: 404, or 405 for a method no route uses
view odd_method(rid: int)
odd_method(rid) :- request(rid, m, _), m != "GET", m != "POST".
response(rid, 404, "text/plain; charset=utf-8", "not found") :- unrouted(rid), not odd_method(rid).
response(rid, 405, "text/plain; charset=utf-8", "method not allowed") :- unrouted(rid), odd_method(rid).
