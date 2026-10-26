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
route POST "/tickets/{id: int}/start" => to_doing.
route POST "/tickets/{id: int}/finish" => to_done.
route POST "/tickets/{id: int}/reopen" => to_open.
route GET "/tickets" => listed.
route GET "/tickets/{id: int}" => one.

// POST /tickets
add ticket(rid, t, "open") :- create(rid, t).
response(rid, 201, "text/plain; charset=utf-8", show(rid)) :- create(rid, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid ticket") :- create#bad(rid).

// POST /tickets/ID/start, finish, reopen
update ticket(id, t, "doing") :- to_doing(_, id), ticket(id, t, "open").
update ticket(id, t, "done") :- to_done(_, id), ticket(id, t, "doing").
update ticket(id, t, "open") :- to_open(_, id), ticket(id, t, "done").
response(rid, (if s == "open" then 200 else 409), "text/plain; charset=utf-8", (if s == "open" then "doing" else "cannot start")) :- to_doing(rid, id), ticket(id, _, s).
response(rid, (if s == "doing" then 200 else 409), "text/plain; charset=utf-8", (if s == "doing" then "done" else "cannot finish")) :- to_done(rid, id), ticket(id, _, s).
response(rid, (if s == "done" then 200 else 409), "text/plain; charset=utf-8", (if s == "done" then "open" else "cannot reopen")) :- to_open(rid, id), ticket(id, _, s).

response(rid, 404, "text/plain; charset=utf-8", "no such ticket") :- to_doing(rid, id), not ticket(id, _, _).
response(rid, 404, "text/plain; charset=utf-8", "no such ticket") :- to_doing#bad(rid).

response(rid, 404, "text/plain; charset=utf-8", "no such ticket") :- to_done(rid, id), not ticket(id, _, _).
response(rid, 404, "text/plain; charset=utf-8", "no such ticket") :- to_done#bad(rid).

response(rid, 404, "text/plain; charset=utf-8", "no such ticket") :- to_open(rid, id), not ticket(id, _, _).
response(rid, 404, "text/plain; charset=utf-8", "no such ticket") :- to_open#bad(rid).

// GET /tickets, optionally ?status=S
view want(rid: int, s: str)
want(rid, s) :- listed(rid), form(rid, "status", s).

view row(rid: int, id: int, text: str)
row(rid, id, show(id) ++ " " ++ s ++ " " ++ t.value ++ "\n") :- listed(rid), ticket(id, t, s), not want(rid, _).
row(rid, id, show(id) ++ " " ++ s ++ " " ++ t.value ++ "\n") :- listed(rid), ticket(id, t, s), want(rid, s).

view rows(rid: int, rs: list<(int, str)>)
rows(rid, collect((id, text))) :- row(rid, id, text).

response(rid, 200, "text/plain; charset=utf-8", join(fold rs from nil<str> with (r, acc) => r.1 :: acc)) :- listed(rid), rows(rid, rs).
response(rid, 200, "text/plain; charset=utf-8", "") :- listed(rid), not rows(rid, _).

// GET /tickets/ID
response(rid, 200, "text/plain; charset=utf-8", show(id) ++ " " ++ s ++ " " ++ t.value) :- one(rid, id), ticket(id, t, s).
response(rid, 404, "text/plain; charset=utf-8", "no such ticket") :- one(rid, id), not ticket(id, _, _).
response(rid, 404, "text/plain; charset=utf-8", "no such ticket") :- one#bad(rid).

// Anything else: 404, or 405 for a method no route uses.
view odd_method(rid: int)
odd_method(rid) :- request(rid, m, _), m != "GET", m != "POST".
response(rid, 404, "text/plain; charset=utf-8", "not found") :- unrouted(rid), not odd_method(rid).
response(rid, 405, "text/plain; charset=utf-8", "method not allowed") :- unrouted(rid), odd_method(rid).
