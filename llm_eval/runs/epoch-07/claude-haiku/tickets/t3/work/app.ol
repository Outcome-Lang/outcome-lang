input  request(rid: int, method: str, path: str)
input  segment(rid: int, pos: int, seg: str)
input  form(rid: int, key: str, value: str)
output response(rid: int, status: int, ctype: str, body: str)
key response(rid).

refine Title = str where length(value) > 0 && length(value) <= 100.
enum tstate = Open | Doing | Done.
state ticket(id: int, title: Title, status: tstate).
key ticket(id).
keep ticket.

route POST "/tickets" form(title: Title) => create.
route POST "/tickets/{id: int}/start" => do_start.
route POST "/tickets/{id: int}/finish" => do_finish.
route POST "/tickets/{id: int}/reopen" => do_reopen.
route GET "/tickets" => index_req.
route GET "/tickets/{id: int}" => get_req.

fn status_name(s: tstate) = match s with Open => "open" | Doing => "doing" | Done => "done".
fn line_of(id: int, s: tstate, t: str) = show(id) ++ " " ++ status_name(s) ++ " " ++ t ++ "\n".

always ticket(id, t, s) => s == Open || s == Doing || s == Done.
always ticket(id, t, s) => length(t.value) > 0 && length(t.value) <= 100.
always next ticket(id, t, _) => ticket(id, t, _) || create(id, t).

// POST /tickets
add ticket(rid, t, Open) :- create(rid, t).
response(rid, 201, "text/plain; charset=utf-8", show(rid)) :- create(rid, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid ticket") :- create#bad(rid).

// transitions
update ticket(id, t, Doing) :- do_start(_, id), ticket(id, t, Open).
update ticket(id, t, Done) :- do_finish(_, id), ticket(id, t, Doing).
update ticket(id, t, Open) :- do_reopen(_, id), ticket(id, t, Done).

response(rid, 200, "text/plain; charset=utf-8", "doing") :- do_start(rid, id), ticket(id, _, s), s == Open.
response(rid, 409, "text/plain; charset=utf-8", "cannot start") :- do_start(rid, id), ticket(id, _, s), s != Open.
response(rid, 404, "text/plain; charset=utf-8", "no such ticket") :- do_start(rid, id), not ticket(id, _, _).

response(rid, 200, "text/plain; charset=utf-8", "done") :- do_finish(rid, id), ticket(id, _, s), s == Doing.
response(rid, 409, "text/plain; charset=utf-8", "cannot finish") :- do_finish(rid, id), ticket(id, _, s), s != Doing.
response(rid, 404, "text/plain; charset=utf-8", "no such ticket") :- do_finish(rid, id), not ticket(id, _, _).

response(rid, 200, "text/plain; charset=utf-8", "open") :- do_reopen(rid, id), ticket(id, _, s), s == Done.
response(rid, 409, "text/plain; charset=utf-8", "cannot reopen") :- do_reopen(rid, id), ticket(id, _, s), s != Done.
response(rid, 404, "text/plain; charset=utf-8", "no such ticket") :- do_reopen(rid, id), not ticket(id, _, _).

// GET /tickets, optionally ?status=S
view wanted(rid: int, id: int, line: str)
wanted(rid, id, line) :- index_req(rid), not form(rid, "status", _), ticket(id, t, s), line = line_of(id, s, t.value).
wanted(rid, id, line) :- index_req(rid), form(rid, "status", f), ticket(id, t, s), status_name(s) == f, line = line_of(id, s, t.value).

view listed(rid: int, rows: list<(int, str)>)
listed(rid, collect((id, line))) :- wanted(rid, id, line).
response(rid, 200, "text/plain; charset=utf-8", join(fold rows from nil<str> with (r, acc) => r.1 :: acc)) :- index_req(rid), listed(rid, rows).
response(rid, 200, "text/plain; charset=utf-8", "") :- index_req(rid), not listed(rid, _).

// GET /tickets/ID
response(rid, 200, "text/plain; charset=utf-8", show(id) ++ " " ++ status_name(s) ++ " " ++ t.value) :- get_req(rid, id), ticket(id, t, s).
response(rid, 404, "text/plain; charset=utf-8", "no such ticket") :- get_req(rid, id), not ticket(id, _, _).
response(rid, 404, "text/plain; charset=utf-8", "no such ticket") :- get_req#bad(rid).
response(rid, 404, "text/plain; charset=utf-8", "no such ticket") :- do_start#bad(rid).
response(rid, 404, "text/plain; charset=utf-8", "no such ticket") :- do_finish#bad(rid).
response(rid, 404, "text/plain; charset=utf-8", "no such ticket") :- do_reopen#bad(rid).

// anything else
view odd_method(rid: int)
odd_method(rid) :- request(rid, m, _), m != "GET", m != "POST".
response(rid, 404, "text/plain; charset=utf-8", "not found") :- unrouted(rid), not odd_method(rid).
response(rid, 405, "text/plain; charset=utf-8", "method not allowed") :- unrouted(rid), odd_method(rid).
