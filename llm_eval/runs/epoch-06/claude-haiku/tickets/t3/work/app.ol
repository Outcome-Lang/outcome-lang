input  request(rid: int, method: str, path: str)
input  segment(rid: int, pos: int, seg: str)
input  form(rid: int, key: str, value: str)
output response(rid: int, status: int, ctype: str, body: str)
key response(rid).

refine Title = str where length(value) > 0 && length(value) <= 100.
enum phase = Open | Doing | Done.
state ticket(id: int, title: Title, st: phase)
key ticket(id).
keep ticket.
always ticket(id, t, s) => s == Open || s == Doing || s == Done.
always ticket(id, t, s) => length(t.value) >= 1 && length(t.value) <= 100.
always next ticket(id, t, _) => ticket(id, t, _) || create(id, t).

fn phase_name(s: phase) = match s with Open => "open" | Doing => "doing" | Done => "done".

route POST "/tickets" form(title: Title) => create.
route GET "/tickets" => listing.
route GET "/tickets/{id: int}" => detail.
route POST "/tickets/{id: int}/start" => start.
route POST "/tickets/{id: int}/finish" => finish.
route POST "/tickets/{id: int}/reopen" => reopen.

// POST /tickets
add ticket(rid, t, Open) :- create(rid, t).
response(rid, 201, "text/plain; charset=utf-8", show(rid)) :- create(rid, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid ticket") :- create#bad(rid).

// GET /tickets, optionally ?status=S
view matching(rid: int, id: int, line: str)
matching(rid, id, line) :- listing(rid), ticket(id, t, s), not form(rid, "status", _),
  line = show(id) ++ " " ++ phase_name(s) ++ " " ++ t.value ++ "\n".
matching(rid, id, line) :- listing(rid), form(rid, "status", f), ticket(id, t, s), phase_name(s) == f,
  line = show(id) ++ " " ++ phase_name(s) ++ " " ++ t.value ++ "\n".
view rows(rid: int, rs: list<(int, str)>)
rows(rid, collect((id, line))) :- matching(rid, id, line).
response(rid, 200, "text/plain; charset=utf-8", join(fold rs from nil<str> with (r, acc) => r.1 :: acc)) :- listing(rid), rows(rid, rs).
response(rid, 200, "text/plain; charset=utf-8", "") :- listing(rid), not rows(rid, _).

// GET /tickets/ID
response(rid, 200, "text/plain; charset=utf-8", show(id) ++ " " ++ phase_name(s) ++ " " ++ t.value) :- detail(rid, id), ticket(id, t, s).
response(rid, 404, "text/plain; charset=utf-8", "no such ticket") :- detail(rid, id), not ticket(id, _, _).
response(rid, 404, "text/plain; charset=utf-8", "no such ticket") :- detail#bad(rid).

// POST /tickets/ID/start: open -> doing
update ticket(id, t, Doing) :- start(_, id), ticket(id, t, Open).
response(rid, 200, "text/plain; charset=utf-8", "doing") :- start(rid, id), ticket(id, _, Open).
response(rid, 409, "text/plain; charset=utf-8", "cannot start") :- start(rid, id), ticket(id, _, _), not ticket(id, _, Open).
response(rid, 404, "text/plain; charset=utf-8", "no such ticket") :- start(rid, id), not ticket(id, _, _).
response(rid, 404, "text/plain; charset=utf-8", "no such ticket") :- start#bad(rid).

// POST /tickets/ID/finish: doing -> done
update ticket(id, t, Done) :- finish(_, id), ticket(id, t, Doing).
response(rid, 200, "text/plain; charset=utf-8", "done") :- finish(rid, id), ticket(id, _, Doing).
response(rid, 409, "text/plain; charset=utf-8", "cannot finish") :- finish(rid, id), ticket(id, _, _), not ticket(id, _, Doing).
response(rid, 404, "text/plain; charset=utf-8", "no such ticket") :- finish(rid, id), not ticket(id, _, _).
response(rid, 404, "text/plain; charset=utf-8", "no such ticket") :- finish#bad(rid).

// POST /tickets/ID/reopen: done -> open
update ticket(id, t, Open) :- reopen(_, id), ticket(id, t, Done).
response(rid, 200, "text/plain; charset=utf-8", "open") :- reopen(rid, id), ticket(id, _, Done).
response(rid, 409, "text/plain; charset=utf-8", "cannot reopen") :- reopen(rid, id), ticket(id, _, _), not ticket(id, _, Done).
response(rid, 404, "text/plain; charset=utf-8", "no such ticket") :- reopen(rid, id), not ticket(id, _, _).
response(rid, 404, "text/plain; charset=utf-8", "no such ticket") :- reopen#bad(rid).

// Anything else: 404, or 405 for a method no route uses.
view odd_method(rid: int)
odd_method(rid) :- request(rid, m, _), m != "GET", m != "POST".
response(rid, 404, "text/plain; charset=utf-8", "not found") :- unrouted(rid), not odd_method(rid).
response(rid, 405, "text/plain; charset=utf-8", "method not allowed") :- unrouted(rid), odd_method(rid).
