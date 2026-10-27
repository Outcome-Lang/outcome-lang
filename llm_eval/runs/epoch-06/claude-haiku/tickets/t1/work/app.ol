input  request(rid: int, method: str, path: str)
input  segment(rid: int, pos: int, seg: str)
input  form(rid: int, key: str, value: str)
output response(rid: int, status: int, ctype: str, body: str)
key response(rid).

enum Status = Open | Doing | Done.

refine Title = str where length(value) >= 1 && length(value) <= 100.

state ticket(id: int, title: Title, st: Status)
key ticket(id).
keep ticket.

fn status_name(s: Status) = match s with Open => "open" | Doing => "doing" | Done => "done".

fn render(rows: list<(int, str)>) = join(fold rows from nil<str> with (r, acc) => (r.1 ++ "\n") :: acc).

route POST "/tickets" form(title: Title) => new_ticket.
route GET "/tickets" => all_tickets.
route GET "/tickets/{id: int}" => one_ticket.
route POST "/tickets/{id: int}/start" => start.
route POST "/tickets/{id: int}/finish" => finish.
route POST "/tickets/{id: int}/reopen" => reopen.

// POST /tickets
add ticket(rid, t, Open) :- new_ticket(rid, t).
response(rid, 201, "text/plain; charset=utf-8", show(rid)) :- new_ticket(rid, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid ticket") :- new_ticket#bad(rid).

// GET /tickets and GET /tickets?status=S
view line(rid: int, id: int, text: str)
line(rid, id, show(id) ++ " " ++ status_name(st) ++ " " ++ t.value) :-
  all_tickets(rid), ticket(id, t, st), not form(rid, "status", _).
line(rid, id, show(id) ++ " " ++ status_name(st) ++ " " ++ t.value) :-
  all_tickets(rid), ticket(id, t, st), form(rid, "status", s), s == status_name(st).

view listing(rid: int, rows: list<(int, str)>)
listing(rid, collect((id, text))) :- line(rid, id, text).

response(rid, 200, "text/plain; charset=utf-8", render(rs)) :- all_tickets(rid), listing(rid, rs).
response(rid, 200, "text/plain; charset=utf-8", "") :- all_tickets(rid), not listing(rid, _).

// GET /tickets/ID
response(rid, 200, "text/plain; charset=utf-8", show(id) ++ " " ++ status_name(st) ++ " " ++ t.value) :-
  one_ticket(rid, id), ticket(id, t, st).
response(rid, 404, "text/plain; charset=utf-8", "no such ticket") :- one_ticket(rid, id), not ticket(id, _, _).
response(rid, 404, "text/plain; charset=utf-8", "no such ticket") :- one_ticket#bad(rid).

// POST /tickets/ID/start: Open -> Doing
update ticket(id, t, Doing) :- start(_, id), ticket(id, t, Open).
response(rid, 200, "text/plain; charset=utf-8", "doing") :- start(rid, id), ticket(id, _, Open).
response(rid, 404, "text/plain; charset=utf-8", "no such ticket") :- start(rid, id), not ticket(id, _, _).
response(rid, 409, "text/plain; charset=utf-8", "cannot start") :- start(rid, id), ticket(id, _, _), not ticket(id, _, Open).
response(rid, 404, "text/plain; charset=utf-8", "no such ticket") :- start#bad(rid).

// POST /tickets/ID/finish: Doing -> Done
update ticket(id, t, Done) :- finish(_, id), ticket(id, t, Doing).
response(rid, 200, "text/plain; charset=utf-8", "done") :- finish(rid, id), ticket(id, _, Doing).
response(rid, 404, "text/plain; charset=utf-8", "no such ticket") :- finish(rid, id), not ticket(id, _, _).
response(rid, 409, "text/plain; charset=utf-8", "cannot finish") :- finish(rid, id), ticket(id, _, _), not ticket(id, _, Doing).
response(rid, 404, "text/plain; charset=utf-8", "no such ticket") :- finish#bad(rid).

// POST /tickets/ID/reopen: Done -> Open
update ticket(id, t, Open) :- reopen(_, id), ticket(id, t, Done).
response(rid, 200, "text/plain; charset=utf-8", "open") :- reopen(rid, id), ticket(id, _, Done).
response(rid, 404, "text/plain; charset=utf-8", "no such ticket") :- reopen(rid, id), not ticket(id, _, _).
response(rid, 409, "text/plain; charset=utf-8", "cannot reopen") :- reopen(rid, id), ticket(id, _, _), not ticket(id, _, Done).
response(rid, 404, "text/plain; charset=utf-8", "no such ticket") :- reopen#bad(rid).

// Anything else: 404, or 405 for a method no route uses.
view odd_method(rid: int)
odd_method(rid) :- request(rid, m, _), m != "GET", m != "POST".
response(rid, 404, "text/plain; charset=utf-8", "not found") :- unrouted(rid), not odd_method(rid).
response(rid, 405, "text/plain; charset=utf-8", "method not allowed") :- unrouted(rid), odd_method(rid).

always ticket(id, t, s) => s == Open || s == Doing || s == Done.
always ticket(id, t, s) => length(t.value) >= 1 && length(t.value) <= 100.
always next ticket(id, t, s) => ticket(id, t, _) || new_ticket(id, t).
