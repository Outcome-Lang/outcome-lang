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

fn sname(p: phase) = match p with Open => "open" | Doing => "doing" | Done => "done".

route POST "/tickets" form(title: Title) => create.
route POST "/tickets/{id: int}/start" => start_t.
route POST "/tickets/{id: int}/finish" => finish_t.
route POST "/tickets/{id: int}/reopen" => reopen_t.
route GET "/tickets" => listing.
route GET "/tickets/{id: int}" => single.

always ticket(id, t, s) => s == Open || s == Doing || s == Done.
always ticket(id, t, s) => length(t.value) >= 1 && length(t.value) <= 100.
always next ticket(id, t, s) => ticket(id, t, _) || create(id, t).

// Creating a ticket.
add ticket(rid, t, Open) :- create(rid, t).
response(rid, 201, "text/plain; charset=utf-8", show(rid)) :- create(rid, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid ticket") :- create#bad(rid).

// Moving a ticket along its cycle.
update ticket(id, t, Doing) :- start_t(_, id), ticket(id, t, Open).
update ticket(id, t, Done) :- finish_t(_, id), ticket(id, t, Doing).
update ticket(id, t, Open) :- reopen_t(_, id), ticket(id, t, Done).

response(rid, 200, "text/plain; charset=utf-8", "doing") :- start_t(rid, id), ticket(id, _, s), s == Open.
response(rid, 409, "text/plain; charset=utf-8", "cannot start") :- start_t(rid, id), ticket(id, _, s), s != Open.
response(rid, 404, "text/plain; charset=utf-8", "not found") :- start_t(rid, id), not ticket(id, _, _).
response(rid, 404, "text/plain; charset=utf-8", "not found") :- start_t#bad(rid).

response(rid, 200, "text/plain; charset=utf-8", "done") :- finish_t(rid, id), ticket(id, _, s), s == Doing.
response(rid, 409, "text/plain; charset=utf-8", "cannot finish") :- finish_t(rid, id), ticket(id, _, s), s != Doing.
response(rid, 404, "text/plain; charset=utf-8", "not found") :- finish_t(rid, id), not ticket(id, _, _).
response(rid, 404, "text/plain; charset=utf-8", "not found") :- finish_t#bad(rid).

response(rid, 200, "text/plain; charset=utf-8", "open") :- reopen_t(rid, id), ticket(id, _, s), s == Done.
response(rid, 409, "text/plain; charset=utf-8", "cannot reopen") :- reopen_t(rid, id), ticket(id, _, s), s != Done.
response(rid, 404, "text/plain; charset=utf-8", "not found") :- reopen_t(rid, id), not ticket(id, _, _).
response(rid, 404, "text/plain; charset=utf-8", "not found") :- reopen_t#bad(rid).

// GET /tickets, optionally filtered by ?status=S.
view listed(rid: int, id: int, ln: str)
listed(rid, id, ln) :- listing(rid), ticket(id, t, s), not form(rid, "status", _),
  ln = show(id) ++ " " ++ sname(s) ++ " " ++ t.value ++ "\n".
listed(rid, id, ln) :- listing(rid), form(rid, "status", q), ticket(id, t, s), sname(s) == q,
  ln = show(id) ++ " " ++ sname(s) ++ " " ++ t.value ++ "\n".

view board(rid: int, rows: list<(int, str)>)
board(rid, collect((id, ln))) :- listed(rid, id, ln).
response(rid, 200, "text/plain; charset=utf-8", join(fold rs from nil<str> with (r, acc) => r.1 :: acc)) :- listing(rid), board(rid, rs).
response(rid, 200, "text/plain; charset=utf-8", "") :- listing(rid), not board(rid, _).

// GET /tickets/ID.
response(rid, 200, "text/plain; charset=utf-8", show(id) ++ " " ++ sname(s) ++ " " ++ t.value) :- single(rid, id), ticket(id, t, s).
response(rid, 404, "text/plain; charset=utf-8", "not found") :- single(rid, id), not ticket(id, _, _).
response(rid, 404, "text/plain; charset=utf-8", "not found") :- single#bad(rid).

// Anything else: 404, or 405 for a method no route uses.
view odd_method(rid: int)
odd_method(rid) :- request(rid, m, _), m != "GET", m != "POST".
response(rid, 404, "text/plain; charset=utf-8", "not found") :- unrouted(rid), not odd_method(rid).
response(rid, 405, "text/plain; charset=utf-8", "method not allowed") :- unrouted(rid), odd_method(rid).
