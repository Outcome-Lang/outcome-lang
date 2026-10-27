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
always next ticket(id, t, s) => ticket(id, t, _) || make(id, t).

fn name(s: tstate) = match s with Open => "open" | Doing => "doing" | Done => "done".
fn line(id: int, s: tstate, t: str) = show(id) ++ " " ++ name(s) ++ " " ++ t ++ "\n".
fn lines_of(rs: list<(int, str)>) = join(fold rs from nil<str> with (r, acc) => r.1 :: acc).

route POST "/tickets" form(title: Title) => make.
route POST "/tickets/{id: int}/start" => start.
route POST "/tickets/{id: int}/finish" => finish.
route POST "/tickets/{id: int}/reopen" => reopen.
route GET "/tickets" => listing.
route GET "/tickets/{id: int}" => one.

// POST /tickets
add ticket(rid, t, Open) :- make(rid, t).
response(rid, 201, "text/plain; charset=utf-8", show(rid)) :- make(rid, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid ticket") :- make#bad(rid).

// transitions
update ticket(id, t, Doing) :- start(_, id), ticket(id, t, Open).
update ticket(id, t, Done) :- finish(_, id), ticket(id, t, Doing).
update ticket(id, t, Open) :- reopen(_, id), ticket(id, t, Done).

response(rid, 200, "text/plain; charset=utf-8", "doing") :- start(rid, id), ticket(id, _, s), s == Open.
response(rid, 409, "text/plain; charset=utf-8", "cannot start") :- start(rid, id), ticket(id, _, s), s != Open.
response(rid, 404, "text/plain; charset=utf-8", "no such ticket") :- start(rid, id), not ticket(id, _, _).
response(rid, 404, "text/plain; charset=utf-8", "no such ticket") :- start#bad(rid).

response(rid, 200, "text/plain; charset=utf-8", "done") :- finish(rid, id), ticket(id, _, s), s == Doing.
response(rid, 409, "text/plain; charset=utf-8", "cannot finish") :- finish(rid, id), ticket(id, _, s), s != Doing.
response(rid, 404, "text/plain; charset=utf-8", "no such ticket") :- finish(rid, id), not ticket(id, _, _).
response(rid, 404, "text/plain; charset=utf-8", "no such ticket") :- finish#bad(rid).

response(rid, 200, "text/plain; charset=utf-8", "open") :- reopen(rid, id), ticket(id, _, s), s == Done.
response(rid, 409, "text/plain; charset=utf-8", "cannot reopen") :- reopen(rid, id), ticket(id, _, s), s != Done.
response(rid, 404, "text/plain; charset=utf-8", "no such ticket") :- reopen(rid, id), not ticket(id, _, _).
response(rid, 404, "text/plain; charset=utf-8", "no such ticket") :- reopen#bad(rid).

// GET /tickets, optionally ?status=S
view rows_all(rid: int, rows: list<(int, str)>)
rows_all(rid, collect((id, line(id, s, t.value)))) :- listing(rid), not form(rid, "status", _), ticket(id, t, s).

view rows_some(rid: int, rows: list<(int, str)>)
rows_some(rid, collect((id, line(id, s, t.value)))) :- listing(rid), form(rid, "status", v), ticket(id, t, s), name(s) == v.

response(rid, 200, "text/plain; charset=utf-8", lines_of(rs)) :- listing(rid), not form(rid, "status", _), rows_all(rid, rs).
response(rid, 200, "text/plain; charset=utf-8", "") :- listing(rid), not form(rid, "status", _), not rows_all(rid, _).
response(rid, 200, "text/plain; charset=utf-8", lines_of(rs)) :- listing(rid), form(rid, "status", _), rows_some(rid, rs).
response(rid, 200, "text/plain; charset=utf-8", "") :- listing(rid), form(rid, "status", _), not rows_some(rid, _).

// GET /tickets/ID
response(rid, 200, "text/plain; charset=utf-8", show(id) ++ " " ++ name(s) ++ " " ++ t.value) :- one(rid, id), ticket(id, t, s).
response(rid, 404, "text/plain; charset=utf-8", "no such ticket") :- one(rid, id), not ticket(id, _, _).
response(rid, 404, "text/plain; charset=utf-8", "no such ticket") :- one#bad(rid).

// anything else: 404, or 405 for a method no route uses
view odd_method(rid: int)
odd_method(rid) :- request(rid, m, _), m != "GET", m != "POST".
response(rid, 404, "text/plain; charset=utf-8", "not found") :- unrouted(rid), not odd_method(rid).
response(rid, 405, "text/plain; charset=utf-8", "method not allowed") :- unrouted(rid), odd_method(rid).
