input  request(rid: int, method: str, path: str)
input  segment(rid: int, pos: int, seg: str)
input  form(rid: int, key: str, value: str)
output response(rid: int, status: int, ctype: str, body: str)
key response(rid).

refine Title = str where length(value) >= 1 && length(value) <= 100.
enum tstate = Open | Doing | Done.

state ticket(id: int, title: Title, status: tstate)
key ticket(id).
keep ticket.

always ticket(id, t, s) => s == Open || s == Doing || s == Done.
always ticket(id, t, s) => length(t.value) >= 1 && length(t.value) <= 100.
always next ticket(id, t, s) => ticket(id, t, _) || create(id, t).

route POST "/tickets" form(title: Title) => create.
route GET "/tickets" => listing.
route GET "/tickets/{id: int}" => detail.
route POST "/tickets/{id: int}/start" => go_start.
route POST "/tickets/{id: int}/finish" => go_finish.
route POST "/tickets/{id: int}/reopen" => go_reopen.

fn st(s: tstate) = match s with Open => "open" | Doing => "doing" | Done => "done".
fn line_of(id: int, s: tstate, t: Title) = show(id) ++ " " ++ st(s) ++ " " ++ t.value.

// POST /tickets
add ticket(rid, t, Open) :- create(rid, t).
response(rid, 201, "text/plain; charset=utf-8", show(rid)) :- create(rid, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid ticket") :- create#bad(rid).

// POST /tickets/ID/start, finish, reopen
update ticket(id, t, Doing) :- go_start(_, id), ticket(id, t, Open).
response(rid, 200, "text/plain; charset=utf-8", "doing") :- go_start(rid, id), ticket(id, _, Open).
response(rid, 409, "text/plain; charset=utf-8", "cannot start") :- go_start(rid, id), ticket(id, _, _), not ticket(id, _, Open).
response(rid, 404, "text/plain; charset=utf-8", "not found") :- go_start(rid, id), not ticket(id, _, _).
response(rid, 404, "text/plain; charset=utf-8", "not found") :- go_start#bad(rid).

update ticket(id, t, Done) :- go_finish(_, id), ticket(id, t, Doing).
response(rid, 200, "text/plain; charset=utf-8", "done") :- go_finish(rid, id), ticket(id, _, Doing).
response(rid, 409, "text/plain; charset=utf-8", "cannot finish") :- go_finish(rid, id), ticket(id, _, _), not ticket(id, _, Doing).
response(rid, 404, "text/plain; charset=utf-8", "not found") :- go_finish(rid, id), not ticket(id, _, _).
response(rid, 404, "text/plain; charset=utf-8", "not found") :- go_finish#bad(rid).

update ticket(id, t, Open) :- go_reopen(_, id), ticket(id, t, Done).
response(rid, 200, "text/plain; charset=utf-8", "open") :- go_reopen(rid, id), ticket(id, _, Done).
response(rid, 409, "text/plain; charset=utf-8", "cannot reopen") :- go_reopen(rid, id), ticket(id, _, _), not ticket(id, _, Done).
response(rid, 404, "text/plain; charset=utf-8", "not found") :- go_reopen(rid, id), not ticket(id, _, _).
response(rid, 404, "text/plain; charset=utf-8", "not found") :- go_reopen#bad(rid).

// GET /tickets/ID
response(rid, 200, "text/plain; charset=utf-8", line_of(id, s, t)) :- detail(rid, id), ticket(id, t, s).
response(rid, 404, "text/plain; charset=utf-8", "not found") :- detail(rid, id), not ticket(id, _, _).
response(rid, 404, "text/plain; charset=utf-8", "not found") :- detail#bad(rid).

// GET /tickets, optionally ?status=S
view shown(rid: int, id: int, line: str)
shown(rid, id, ln) :- listing(rid), ticket(id, t, s), not form(rid, "status", _), ln = line_of(id, s, t) ++ "\n".
shown(rid, id, ln) :- listing(rid), form(rid, "status", f), ticket(id, t, s), st(s) == f, ln = line_of(id, s, t) ++ "\n".
view rows(rid: int, rows: list<(int, str)>)
rows(rid, collect((id, ln))) :- shown(rid, id, ln).
response(rid, 200, "text/plain; charset=utf-8", join(fold rs from nil<str> with (r, acc) => r.1 :: acc)) :- listing(rid), rows(rid, rs).
response(rid, 200, "text/plain; charset=utf-8", "") :- listing(rid), not rows(rid, _).

// anything else: 404, or 405 for a method no route uses
view odd_method(rid: int)
odd_method(rid) :- request(rid, m, _), m != "GET", m != "POST".
response(rid, 404, "text/plain; charset=utf-8", "not found") :- unrouted(rid), not odd_method(rid).
response(rid, 405, "text/plain; charset=utf-8", "method not allowed") :- unrouted(rid), odd_method(rid).
