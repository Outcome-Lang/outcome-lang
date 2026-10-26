input  request(rid: int, method: str, path: str)
input  segment(rid: int, pos: int, seg: str)
input  form(rid: int, key: str, value: str)
output response(rid: int, status: int, ctype: str, body: str)
key response(rid).

enum Status = Open | Doing | Done.

refine Title = str where length(value) >= 1 && length(value) <= 100.
state ticket(id: int, title: Title, status: Status)
key ticket(id).
keep ticket.

fn label(s: Status) = match s with Open => "open" | Doing => "doing" | Done => "done".
fn text_of(id: int, s: Status, t: str) = show(id) ++ " " ++ label(s) ++ " " ++ t.
fn line_of(id: int, s: Status, t: str) = text_of(id, s, t) ++ "\n".

always ticket(id, t, s) => s == Open || s == Doing || s == Done.
always ticket(id, t, s) => length(t.value) >= 1 && length(t.value) <= 100.
always next ticket(id, t, s) => ticket(id, t, _) || create(id, t).

route POST "/tickets" form(title: Title) => create.
route GET "/tickets" => all_tickets.
route GET "/tickets/{id: int}" => ticket_get.
route POST "/tickets/{id: int}/start" => start.
route POST "/tickets/{id: int}/finish" => finish.
route POST "/tickets/{id: int}/reopen" => reopen.

// POST /tickets
add ticket(rid, title, Open) :- create(rid, title).
response(rid, 201, "text/plain; charset=utf-8", show(rid)) :- create(rid, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid ticket") :- create#bad(rid).

// GET /tickets, optionally ?status=S
view want(rid: int, s: Status)
want(rid, Open) :- all_tickets(rid), form(rid, "status", "open").
want(rid, Doing) :- all_tickets(rid), form(rid, "status", "doing").
want(rid, Done) :- all_tickets(rid), form(rid, "status", "done").

view shown(rid: int, id: int, line: str)
shown(rid, id, line_of(id, s, t.value)) :- all_tickets(rid), ticket(id, t, s), not form(rid, "status", _).
shown(rid, id, line_of(id, s, t.value)) :- want(rid, s), ticket(id, t, s).

view listing(rid: int, rows: list<(int, str)>)
listing(rid, collect((id, line))) :- shown(rid, id, line).
response(rid, 200, "text/plain; charset=utf-8", join(fold rows from nil<str> with (r, acc) => r.1 :: acc)) :- all_tickets(rid), listing(rid, rows).
response(rid, 200, "text/plain; charset=utf-8", "") :- all_tickets(rid), not listing(rid, _).

// GET /tickets/ID
response(rid, 200, "text/plain; charset=utf-8", text_of(id, s, t.value)) :- ticket_get(rid, id), ticket(id, t, s).
response(rid, 404, "text/plain; charset=utf-8", "no such ticket") :- ticket_get(rid, id), not ticket(id, _, _).
response(rid, 404, "text/plain; charset=utf-8", "no such ticket") :- ticket_get#bad(rid).

// POST /tickets/ID/start, /finish, /reopen
update ticket(id, t, Doing) :- start(rid, id), ticket(id, t, Open).
response(rid, 200, "text/plain; charset=utf-8", "doing") :- start(rid, id), ticket(id, _, Open).
response(rid, 409, "text/plain; charset=utf-8", "cannot start") :- start(rid, id), ticket(id, _, _), not ticket(id, _, Open).
response(rid, 404, "text/plain; charset=utf-8", "no such ticket") :- start(rid, id), not ticket(id, _, _).
response(rid, 404, "text/plain; charset=utf-8", "no such ticket") :- start#bad(rid).

update ticket(id, t, Done) :- finish(rid, id), ticket(id, t, Doing).
response(rid, 200, "text/plain; charset=utf-8", "done") :- finish(rid, id), ticket(id, _, Doing).
response(rid, 409, "text/plain; charset=utf-8", "cannot finish") :- finish(rid, id), ticket(id, _, _), not ticket(id, _, Doing).
response(rid, 404, "text/plain; charset=utf-8", "no such ticket") :- finish(rid, id), not ticket(id, _, _).
response(rid, 404, "text/plain; charset=utf-8", "no such ticket") :- finish#bad(rid).

update ticket(id, t, Open) :- reopen(rid, id), ticket(id, t, Done).
response(rid, 200, "text/plain; charset=utf-8", "open") :- reopen(rid, id), ticket(id, _, Done).
response(rid, 409, "text/plain; charset=utf-8", "cannot reopen") :- reopen(rid, id), ticket(id, _, _), not ticket(id, _, Done).
response(rid, 404, "text/plain; charset=utf-8", "no such ticket") :- reopen(rid, id), not ticket(id, _, _).
response(rid, 404, "text/plain; charset=utf-8", "no such ticket") :- reopen#bad(rid).

// Anything else: 404, or 405 for a method no route uses.
view odd_method(rid: int)
odd_method(rid) :- request(rid, m, _), m != "GET", m != "POST".
response(rid, 404, "text/plain; charset=utf-8", "not found") :- unrouted(rid), not odd_method(rid).
response(rid, 405, "text/plain; charset=utf-8", "method not allowed") :- unrouted(rid), odd_method(rid).
