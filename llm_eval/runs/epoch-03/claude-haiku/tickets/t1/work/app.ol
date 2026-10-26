// Ticket tracker over HTTP.

input request(rid: int, method: str, path: str)
input segment(rid: int, pos: int, seg: str)
input form(rid: int, key: str, value: str)

output response(rid: int, status: int, ctype: str, body: str)
key response(rid).

state ticket(id: int, title: str, status: str)
key ticket(id).

view newt(rid: int, t: str)
view act(rid: int, id: int, a: str)
view moved(rid: int, id: int, s: str)
view pick(rid: int, id: int, t: str, s: str)
view lines(rid: int, rows: list<(int, str)>)
view one(rid: int, id: int)
key newt(rid).
key act(rid).
key moved(rid).
key one(rid).

// POST /tickets with a valid title
newt(rid, t) :- request(rid, "POST", "/tickets"), not segment(rid, 1, _), form(rid, "title", t),
  length(t) >= 1, length(t) <= 100.

// POST /tickets/ID/(start|finish|reopen)
act(rid, id, a) :- request(rid, "POST", _), segment(rid, 0, "tickets"),
  segment(rid, 1, s), some(id) = int(s), segment(rid, 2, a), not segment(rid, 3, _),
  a == "start" || a == "finish" || a == "reopen".

moved(rid, id, "doing") :- act(rid, id, "start"), ticket(id, _, "open").
moved(rid, id, "done") :- act(rid, id, "finish"), ticket(id, _, "doing").
moved(rid, id, "open") :- act(rid, id, "reopen"), ticket(id, _, "done").

// GET /tickets, optionally filtered by ?status=S
pick(rid, id, t, s) :- request(rid, "GET", "/tickets"), not segment(rid, 1, _),
  ticket(id, t, s), not form(rid, "status", _).
pick(rid, id, t, s) :- request(rid, "GET", "/tickets"), not segment(rid, 1, _),
  form(rid, "status", s), ticket(id, t, s).

lines(rid, collect((id, show(id) ++ " " ++ s ++ " " ++ t ++ "\n"))) :- pick(rid, id, t, s).

// GET /tickets/ID
one(rid, id) :- request(rid, "GET", _), segment(rid, 0, "tickets"),
  segment(rid, 1, s), some(id) = int(s), not segment(rid, 2, _).

// state
add ticket(rid, t, "open") :- newt(rid, t).
update ticket(id, t, s) :- moved(rid, id, s), request(rid, _, _), ticket(id, t, _).
keep ticket.

// replies
response(rid, 201, "text/plain; charset=utf-8", show(rid)) :- newt(rid, _), not act(rid, _, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid ticket") :-
  request(rid, "POST", "/tickets"), not segment(rid, 1, _), not newt(rid, _), not act(rid, _, _).

response(rid, 404, "text/plain; charset=utf-8", "not found") :- act(rid, id, _), request(rid, "POST", _), not ticket(id, _, _).
response(rid, 200, "text/plain; charset=utf-8", s) :- moved(rid, _, s), request(rid, "POST", _).
response(rid, 409, "text/plain; charset=utf-8", "cannot " ++ a) :-
  act(rid, id, a), request(rid, "POST", _), ticket(id, _, _), not moved(rid, _, _).

response(rid, 200, "text/plain; charset=utf-8", join(fold rows from nil<str> with (r, acc) => (r.1 :: acc))) :-
  lines(rid, rows), request(rid, "GET", "/tickets"), not segment(rid, 1, _).
response(rid, 200, "text/plain; charset=utf-8", "") :-
  request(rid, "GET", "/tickets"), not segment(rid, 1, _), not lines(rid, _).

response(rid, 200, "text/plain; charset=utf-8", show(id) ++ " " ++ s ++ " " ++ t) :-
  one(rid, id), ticket(id, t, s).
response(rid, 404, "text/plain; charset=utf-8", "not found") :- one(rid, id), not ticket(id, _, _).

response(rid, 405, "text/plain; charset=utf-8", "method not allowed") :-
  request(rid, m, _), m != "GET", m != "POST".

answers request(rid) by response(rid)
  else response(rid, 404, "text/plain; charset=utf-8", "not found").

// properties
always ticket(id, t, s) => s == "open" || s == "doing" || s == "done".
always ticket(id, t, s) => length(t) >= 1 && length(t) <= 100.
always next ticket(id, t, s) => ticket(id, t, _) || newt(id, t).
