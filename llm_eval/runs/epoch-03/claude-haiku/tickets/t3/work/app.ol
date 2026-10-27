// Ticket tracker API

input request(rid: int, method: str, path: str).
input segment(rid: int, pos: int, seg: str).
input form(rid: int, key: str, value: str).
output response(rid: int, status: int, ctype: str, body: str).

state ticket(id: int, title: str, status: str).
key ticket(id).

view created(id: int, t: str)
view move(rid: int, id: int, act: str)
view change(rid: int, id: int, s: str)
view listreq(rid: int)
view filt(rid: int, id: int, s: str, t: str)
view listing(rid: int, rows: list<(int, str)>)
view single(rid: int, id: int)

// one request makes at most one change in a tick
key change().

// POST /tickets with a title of 1 to 100 characters
created(rid, t) :- request(rid, "POST", _), segment(rid, 0, "tickets"), not segment(rid, 1, _),
  form(rid, "title", t), length(t) >= 1, length(t) <= 100.

// POST /tickets/ID/start|finish|reopen
move(rid, id, "start") :- request(rid, "POST", _), segment(rid, 0, "tickets"), segment(rid, 1, sid),
  segment(rid, 2, "start"), not segment(rid, 3, _), some(id) = int(sid).
move(rid, id, "finish") :- request(rid, "POST", _), segment(rid, 0, "tickets"), segment(rid, 1, sid),
  segment(rid, 2, "finish"), not segment(rid, 3, _), some(id) = int(sid).
move(rid, id, "reopen") :- request(rid, "POST", _), segment(rid, 0, "tickets"), segment(rid, 1, sid),
  segment(rid, 2, "reopen"), not segment(rid, 3, _), some(id) = int(sid).

change(rid, id, "doing") :- move(rid, id, "start"), ticket(id, _, "open").
change(rid, id, "done") :- move(rid, id, "finish"), ticket(id, _, "doing").
change(rid, id, "open") :- move(rid, id, "reopen"), ticket(id, _, "done").

// GET /tickets, optionally ?status=S
listreq(rid) :- request(rid, "GET", _), segment(rid, 0, "tickets"), not segment(rid, 1, _).
filt(rid, id, s, t) :- listreq(rid), ticket(id, t, s), not form(rid, "status", _).
filt(rid, id, s, t) :- listreq(rid), form(rid, "status", s), ticket(id, t, s).
listing(rid, collect((id, show(id) ++ " " ++ s ++ " " ++ t ++ "\n"))) :- filt(rid, id, s, t).

// GET /tickets/ID
single(rid, id) :- request(rid, "GET", _), segment(rid, 0, "tickets"), segment(rid, 1, sid),
  not segment(rid, 2, _), some(id) = int(sid).

// the state
add ticket(id, t, "open") :- created(id, t).
update ticket(id, t, s) :- ticket(id, t, _), change(_, id, s).
keep ticket.

always ticket(id, t, s) => s == "open" || s == "doing" || s == "done".
always ticket(id, t, s) => length(t) >= 1 && length(t) <= 100.
always next ticket(id, t, s) => ticket(id, t, _) || created(id, t).

// the replies
response(rid, 201, "text/plain; charset=utf-8", show(rid)) :- created(rid, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid ticket") :- request(rid, "POST", _),
  segment(rid, 0, "tickets"), not segment(rid, 1, _), not created(rid, _).

response(rid, 200, "text/plain; charset=utf-8", "doing") :- move(rid, id, "start"), ticket(id, _, "open").
response(rid, 200, "text/plain; charset=utf-8", "done") :- move(rid, id, "finish"), ticket(id, _, "doing").
response(rid, 200, "text/plain; charset=utf-8", "open") :- move(rid, id, "reopen"), ticket(id, _, "done").
response(rid, 409, "text/plain; charset=utf-8", "cannot start") :- move(rid, id, "start"),
  ticket(id, _, s), s != "open".
response(rid, 409, "text/plain; charset=utf-8", "cannot finish") :- move(rid, id, "finish"),
  ticket(id, _, s), s != "doing".
response(rid, 409, "text/plain; charset=utf-8", "cannot reopen") :- move(rid, id, "reopen"),
  ticket(id, _, s), s != "done".
response(rid, 404, "text/plain; charset=utf-8", "not found") :- move(rid, id, _), not ticket(id, _, _).

response(rid, 200, "text/plain; charset=utf-8", join(fold rows from nil<str> with (r, acc) => r.1 :: acc)) :-
  listing(rid, rows).
response(rid, 200, "text/plain; charset=utf-8", "") :- listreq(rid), not listing(rid, _).

response(rid, 200, "text/plain; charset=utf-8", show(id) ++ " " ++ s ++ " " ++ t) :-
  single(rid, id), ticket(id, t, s).
response(rid, 404, "text/plain; charset=utf-8", "not found") :- single(rid, id), not ticket(id, _, _).

response(rid, 405, "text/plain; charset=utf-8", "method not allowed") :- request(rid, m, _),
  m != "GET", m != "POST".

answers request(rid) by response(rid) else response(rid, 404, "text/plain; charset=utf-8", "not found").
