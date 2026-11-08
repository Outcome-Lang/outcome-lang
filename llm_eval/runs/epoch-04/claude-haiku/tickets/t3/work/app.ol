input  request(rid: int, method: str, path: str)
input  segment(rid: int, pos: int, seg: str)
input  form(rid: int, key: str, value: str)
output response(rid: int, status: int, ctype: str, body: str)
key response(rid).

enum phase = Open | Doing | Done.

refine Title = str where length(value) >= 1 && length(value) <= 100.
state ticket(id: int, title: Title, status: phase)
key ticket(id).
keep ticket.
always ticket(id, t, s) => length(t.value) >= 1 && length(t.value) <= 100.
always ticket(id, t, s) => s == Open || s == Doing || s == Done.
always next ticket(id, t, s) => ticket(id, t, _) || create(id, t).

route POST "/tickets" form(title: Title) => create.
route POST "/tickets/{id: int}/start" => start.
route POST "/tickets/{id: int}/finish" => finish.
route POST "/tickets/{id: int}/reopen" => reopen.
route GET "/tickets" => browse.
route GET "/tickets/{id: int}" => detail.

fn status_name(s: phase) = match s with Open => "open" | Doing => "doing" | Done => "done".
fn summary(id: int, t: str, s: phase) = show(id) ++ " " ++ status_name(s) ++ " " ++ t.
fn row(id: int, t: str, s: phase) = summary(id, t, s) ++ "\n".
fn lines_of(rs: list<(int, str)>) = join(fold rs from nil<str> with (r, acc) => r.1 :: acc).

// POST /tickets
add ticket(rid, t, Open) :- create(rid, t).
response(rid, 201, "text/plain; charset=utf-8", show(rid)) :- create(rid, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid ticket") :- create#bad(rid).

// POST /tickets/ID/start
update ticket(id, t, Doing) :- start(_, id), ticket(id, t, Open).
response(rid, 200, "text/plain; charset=utf-8", "doing") :- start(rid, id), ticket(id, _, Open).
response(rid, 409, "text/plain; charset=utf-8", "cannot start") :- start(rid, id), ticket(id, _, _), not ticket(id, _, Open).
response(rid, 404, "text/plain; charset=utf-8", "no such ticket") :- start(rid, id), not ticket(id, _, _).
response(rid, 404, "text/plain; charset=utf-8", "no such ticket") :- start#bad(rid).

// POST /tickets/ID/finish
update ticket(id, t, Done) :- finish(_, id), ticket(id, t, Doing).
response(rid, 200, "text/plain; charset=utf-8", "done") :- finish(rid, id), ticket(id, _, Doing).
response(rid, 409, "text/plain; charset=utf-8", "cannot finish") :- finish(rid, id), ticket(id, _, _), not ticket(id, _, Doing).
response(rid, 404, "text/plain; charset=utf-8", "no such ticket") :- finish(rid, id), not ticket(id, _, _).
response(rid, 404, "text/plain; charset=utf-8", "no such ticket") :- finish#bad(rid).

// POST /tickets/ID/reopen
update ticket(id, t, Open) :- reopen(_, id), ticket(id, t, Done).
response(rid, 200, "text/plain; charset=utf-8", "open") :- reopen(rid, id), ticket(id, _, Done).
response(rid, 409, "text/plain; charset=utf-8", "cannot reopen") :- reopen(rid, id), ticket(id, _, _), not ticket(id, _, Done).
response(rid, 404, "text/plain; charset=utf-8", "no such ticket") :- reopen(rid, id), not ticket(id, _, _).
response(rid, 404, "text/plain; charset=utf-8", "no such ticket") :- reopen#bad(rid).

// GET /tickets, optionally ?status=S
view wanted(rid: int, s: phase)
wanted(rid, Open) :- browse(rid), form(rid, "status", "open").
wanted(rid, Doing) :- browse(rid), form(rid, "status", "doing").
wanted(rid, Done) :- browse(rid), form(rid, "status", "done").
view filtered(rid: int)
filtered(rid) :- wanted(rid, _).
view shown(rid: int, id: int, ln: str)
shown(rid, id, row(id, t.value, s)) :- browse(rid), ticket(id, t, s), not filtered(rid).
shown(rid, id, row(id, t.value, s)) :- browse(rid), ticket(id, t, s), wanted(rid, s).
view listing(rid: int, rs: list<(int, str)>)
listing(rid, collect((id, ln))) :- shown(rid, id, ln).
response(rid, 200, "text/plain; charset=utf-8", lines_of(rs)) :- browse(rid), listing(rid, rs).
response(rid, 200, "text/plain; charset=utf-8", "") :- browse(rid), not listing(rid, _).

// GET /tickets/ID
response(rid, 200, "text/plain; charset=utf-8", summary(id, t.value, s)) :- detail(rid, id), ticket(id, t, s).
response(rid, 404, "text/plain; charset=utf-8", "no such ticket") :- detail(rid, id), not ticket(id, _, _).
response(rid, 404, "text/plain; charset=utf-8", "no such ticket") :- detail#bad(rid).

// anything else: 404, or 405 for a method no route uses
view odd_method(rid: int)
odd_method(rid) :- request(rid, m, _), m != "GET", m != "POST".
response(rid, 404, "text/plain; charset=utf-8", "not found") :- unrouted(rid), not odd_method(rid).
response(rid, 405, "text/plain; charset=utf-8", "method not allowed") :- unrouted(rid), odd_method(rid).
