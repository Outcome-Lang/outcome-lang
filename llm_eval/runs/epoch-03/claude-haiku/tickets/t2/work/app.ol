input request(rid: int, method: str, path: str).
input segment(rid: int, pos: int, seg: str).
input form(rid: int, key: str, value: str).

state ticket(id: int, title: str, status: str).
key ticket(id).
always ticket(id, t, s) => length(t) >= 1 && length(t) <= 100.
always ticket(id, t, s) => s == "open" || s == "doing" || s == "done".
always next ticket(id, t, s) => ticket(id, t, _) || create(id, t).

output response(rid: int, status: int, ctype: str, body: str).
key response(rid).
answers request(rid) by response(rid)
  else response(rid, 404, "text/plain; charset=utf-8", "not found").

view create(rid: int, t: str)
create(rid, t) :- request(rid, "POST", _), segment(rid, 0, "tickets"), not segment(rid, 1, _),
  not act(rid, _, _), form(rid, "title", t), length(t) >= 1, length(t) <= 100.

view act(rid: int, a: str, id: int)
act(rid, "start", id) :- request(rid, "POST", _), segment(rid, 0, "tickets"), segment(rid, 1, s),
  segment(rid, 2, "start"), not segment(rid, 3, _), some(id) = int(s).
act(rid, "finish", id) :- request(rid, "POST", _), segment(rid, 0, "tickets"), segment(rid, 1, s),
  segment(rid, 2, "finish"), not segment(rid, 3, _), some(id) = int(s).
act(rid, "reopen", id) :- request(rid, "POST", _), segment(rid, 0, "tickets"), segment(rid, 1, s),
  segment(rid, 2, "reopen"), not segment(rid, 3, _), some(id) = int(s).

key act(rid).
always act(rid, a, id) => segment(rid, 1, _).

view move(rid: int, id: int, next_status: str)
key move(rid).
move(rid, id, "doing") :- act(rid, "start", id), ticket(id, _, "open").
move(rid, id, "done") :- act(rid, "finish", id), ticket(id, _, "doing").
move(rid, id, "open") :- act(rid, "reopen", id), ticket(id, _, "done").

view list_req(rid: int)
list_req(rid) :- request(rid, "GET", _), segment(rid, 0, "tickets"), not segment(rid, 1, _),
  not act(rid, _, _).

view shown(rid: int, id: int, line: str)
shown(rid, id, line) :- list_req(rid), ticket(id, t, st), form(rid, "status", st),
  line = show(id) ++ " " ++ st ++ " " ++ t ++ "\n".
shown(rid, id, line) :- list_req(rid), ticket(id, t, st), not form(rid, "status", _),
  line = show(id) ++ " " ++ st ++ " " ++ t ++ "\n".

view listing(rid: int, rows: list<(int, str)>)
listing(rid, collect((id, line))) :- shown(rid, id, line).

view one(rid: int, id: int)
one(rid, id) :- request(rid, "GET", _), segment(rid, 0, "tickets"), segment(rid, 1, s),
  not segment(rid, 2, _), not act(rid, _, _), some(id) = int(s).

add ticket(rid, t, "open") :- create(rid, t).
update ticket(id, t, "doing") :- request(rid, "POST", _), segment(rid, 0, "tickets"),
  segment(rid, 1, s), segment(rid, 2, "start"), not segment(rid, 3, _), some(id) = int(s),
  ticket(id, t, "open").
update ticket(id, t, "done") :- request(rid, "POST", _), segment(rid, 0, "tickets"),
  segment(rid, 1, s), segment(rid, 2, "finish"), not segment(rid, 3, _), some(id) = int(s),
  ticket(id, t, "doing").
update ticket(id, t, "open") :- request(rid, "POST", _), segment(rid, 0, "tickets"),
  segment(rid, 1, s), segment(rid, 2, "reopen"), not segment(rid, 3, _), some(id) = int(s),
  ticket(id, t, "done").
keep ticket.

response(rid, 201, "text/plain; charset=utf-8", show(rid)) :- create(rid, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid ticket") :- request(rid, "POST", _),
  segment(rid, 0, "tickets"), not segment(rid, 1, _), not create(rid, _), not act(rid, _, _).

response(rid, 200, "text/plain; charset=utf-8", next_status) :- move(rid, _, next_status).
response(rid, 409, "text/plain; charset=utf-8", "cannot start") :- act(rid, "start", id),
  ticket(id, _, s), s != "open".
response(rid, 409, "text/plain; charset=utf-8", "cannot finish") :- act(rid, "finish", id),
  ticket(id, _, s), s != "doing".
response(rid, 409, "text/plain; charset=utf-8", "cannot reopen") :- act(rid, "reopen", id),
  ticket(id, _, s), s != "done".
response(rid, 404, "text/plain; charset=utf-8", "not found") :- act(rid, _, id), not ticket(id, _, _).

response(rid, 200, "text/plain; charset=utf-8", body) :- list_req(rid), not act(rid, _, _), listing(rid, rows),
  body = join(fold rows from nil<str> with (r, acc) => r.1 :: acc).
response(rid, 200, "text/plain; charset=utf-8", "") :- list_req(rid), not listing(rid, _).

response(rid, 200, "text/plain; charset=utf-8", show(id) ++ " " ++ st ++ " " ++ t) :- one(rid, id),
  ticket(id, t, st).
response(rid, 404, "text/plain; charset=utf-8", "not found") :- one(rid, id), not ticket(id, _, _).

response(rid, 405, "text/plain; charset=utf-8", "method not allowed") :- request(rid, m, _),
  m != "GET", m != "POST", not act(rid, _, _).
