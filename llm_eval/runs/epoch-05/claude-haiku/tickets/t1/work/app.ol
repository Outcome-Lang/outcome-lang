input  request(rid: int, method: str, path: str)
input  segment(rid: int, pos: int, seg: str)
input  form(rid: int, key: str, value: str)
output response(rid: int, status: int, ctype: str, body: str)
key response(rid).

refine Title = str where length(value) >= 1 && length(value) <= 100.

enum phase = Open | Doing | Done.

state ticket(id: int, title: Title, status: phase)
key ticket(id).
keep ticket.

fn label(s: phase) = match s with Open => "open" | Doing => "doing" | Done => "done".

always ticket(id, t, s) => length(t.value) >= 1 && length(t.value) <= 100.
always ticket(id, t, s) => s == Open || s == Doing || s == Done.
always next ticket(id, t, s) => ticket(id, t, _) || new_ticket(id, t).

route POST "/tickets" form(title: Title) => new_ticket.
route POST "/tickets/{id: int}/start" => start.
route POST "/tickets/{id: int}/finish" => finish.
route POST "/tickets/{id: int}/reopen" => reopen.
route GET "/tickets" => all_tickets.
route GET "/tickets/{id: int}" => one_ticket.

// POST /tickets
add ticket(rid, t, Open) :- new_ticket(rid, t).
response(rid, 201, "text/plain; charset=utf-8", show(rid)) :- new_ticket(rid, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid ticket") :- new_ticket#bad(rid).

// POST /tickets/ID/start, finish, reopen
update ticket(id, t, Doing) :- start(_, id), ticket(id, t, Open).
response(rid, 200, "text/plain; charset=utf-8", "doing") :- start(rid, id), ticket(id, _, Open).
response(rid, 409, "text/plain; charset=utf-8", "cannot start") :- start(rid, id), ticket(id, _, _), not ticket(id, _, Open).
response(rid, 404, "text/plain; charset=utf-8", "not found") :- start(rid, id), not ticket(id, _, _).
response(rid, 404, "text/plain; charset=utf-8", "not found") :- start#bad(rid).

update ticket(id, t, Done) :- finish(_, id), ticket(id, t, Doing).
response(rid, 200, "text/plain; charset=utf-8", "done") :- finish(rid, id), ticket(id, _, Doing).
response(rid, 409, "text/plain; charset=utf-8", "cannot finish") :- finish(rid, id), ticket(id, _, _), not ticket(id, _, Doing).
response(rid, 404, "text/plain; charset=utf-8", "not found") :- finish(rid, id), not ticket(id, _, _).
response(rid, 404, "text/plain; charset=utf-8", "not found") :- finish#bad(rid).

update ticket(id, t, Open) :- reopen(_, id), ticket(id, t, Done).
response(rid, 200, "text/plain; charset=utf-8", "open") :- reopen(rid, id), ticket(id, _, Done).
response(rid, 409, "text/plain; charset=utf-8", "cannot reopen") :- reopen(rid, id), ticket(id, _, _), not ticket(id, _, Done).
response(rid, 404, "text/plain; charset=utf-8", "not found") :- reopen(rid, id), not ticket(id, _, _).
response(rid, 404, "text/plain; charset=utf-8", "not found") :- reopen#bad(rid).

// GET /tickets and GET /tickets?status=S
view line(rid: int, id: int, text: str)
line(rid, id, show(id) ++ " " ++ label(st) ++ " " ++ t.value ++ "\n") :- all_tickets(rid), ticket(id, t, st), not form(rid, "status", _).
line(rid, id, show(id) ++ " " ++ label(st) ++ " " ++ t.value ++ "\n") :- all_tickets(rid), form(rid, "status", s), ticket(id, t, st), label(st) == s.

view listing(rid: int, rows: list<(int, str)>)
listing(rid, collect((id, text))) :- line(rid, id, text).

response(rid, 200, "text/plain; charset=utf-8", join(fold rows from nil<str> with (r, acc) => r.1 :: acc)) :- all_tickets(rid), listing(rid, rows).
response(rid, 200, "text/plain; charset=utf-8", "") :- all_tickets(rid), not listing(rid, _).

// GET /tickets/ID
response(rid, 200, "text/plain; charset=utf-8", show(id) ++ " " ++ label(st) ++ " " ++ t.value) :- one_ticket(rid, id), ticket(id, t, st).
response(rid, 404, "text/plain; charset=utf-8", "not found") :- one_ticket(rid, id), not ticket(id, _, _).
response(rid, 404, "text/plain; charset=utf-8", "not found") :- one_ticket#bad(rid).

// anything else: 404, or 405 for a method no route uses
view odd_method(rid: int)
odd_method(rid) :- request(rid, m, _), m != "GET", m != "POST".
response(rid, 404, "text/plain; charset=utf-8", "not found") :- unrouted(rid), not odd_method(rid).
response(rid, 405, "text/plain; charset=utf-8", "method not allowed") :- unrouted(rid), odd_method(rid).
