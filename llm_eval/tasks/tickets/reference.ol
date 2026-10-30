input  request(rid: int, method: str, path: str)
input  segment(rid: int, pos: int, seg: str)
input  form(rid: int, key: str, value: str)
output response(rid: int, status: int, ctype: str, body: str)

state ticket(id: int, title: str, status: str)

key ticket(id).
key response(rid).
answers request(rid) by response(rid).

always ticket(id, t, s) => (s == "open" || s == "doing" || s == "done") && t != "" && len(t) <= 100.
always next ticket(id, t, s) => ticket(id, t, _) || form(id, "title", t).

view reply(rid: int, status: int, body: str)
key reply(rid).
response(rid, s, "text/plain; charset=utf-8", b) :- reply(rid, s, b).
response(rid, 404, "text/plain; charset=utf-8", "not found") :- request(rid, _, _), not reply(rid, _, _).

reply(rid, 405, "method not allowed") :- request(rid, m, _), m != "GET", m != "POST".

fn line(id: int, t: str, s: str) = show(id) ++ " " ++ s ++ " " ++ t.
fn lines(ls: list<(int, str)>) = join(fold ls from nil<str> with (l, acc) => (l.1 ++ "\n") :: acc).

// ---------- GET /tickets[?status=S] ----------

view all(rid: int, ls: list<(int, str)>)
all(rid, collect((id, line(id, t, s)))) :-
  request(rid, "GET", _), segment(rid, 0, "tickets"), not segment(rid, 1, _), not form(rid, "status", _),
  ticket(id, t, s).
view some(rid: int, ls: list<(int, str)>)
some(rid, collect((id, line(id, t, s)))) :-
  request(rid, "GET", _), segment(rid, 0, "tickets"), not segment(rid, 1, _), form(rid, "status", s),
  ticket(id, t, s).

reply(rid, 200, lines(ls)) :-
  request(rid, "GET", _), segment(rid, 0, "tickets"), not segment(rid, 1, _), not form(rid, "status", _), all(rid, ls).
reply(rid, 200, "") :-
  request(rid, "GET", _), segment(rid, 0, "tickets"), not segment(rid, 1, _), not form(rid, "status", _), not all(rid, _).
reply(rid, 200, lines(ls)) :-
  request(rid, "GET", _), segment(rid, 0, "tickets"), not segment(rid, 1, _), form(rid, "status", _), some(rid, ls).
reply(rid, 200, "") :-
  request(rid, "GET", _), segment(rid, 0, "tickets"), not segment(rid, 1, _), form(rid, "status", _), not some(rid, _).

// ---------- GET /tickets/ID ----------

reply(rid, 200, line(id, t, s)) :-
  request(rid, "GET", _), segment(rid, 0, "tickets"), segment(rid, 1, x), not segment(rid, 2, _),
  some(id) = int(x), ticket(id, t, s).

// ---------- POST /tickets ----------

reply(rid, 201, show(rid)) :-
  request(rid, "POST", _), segment(rid, 0, "tickets"), not segment(rid, 1, _),
  form(rid, "title", t), t != "", len(t) <= 100, not ticket(rid, _, _).
reply(rid, 400, "invalid ticket") :-
  request(rid, "POST", _), segment(rid, 0, "tickets"), not segment(rid, 1, _), not form(rid, "title", _).
reply(rid, 400, "invalid ticket") :-
  request(rid, "POST", _), segment(rid, 0, "tickets"), not segment(rid, 1, _),
  form(rid, "title", t), !(t != "" && len(t) <= 100).

next ticket(rid, t, "open") :-
  request(rid, "POST", _), segment(rid, 0, "tickets"), not segment(rid, 1, _),
  form(rid, "title", t), t != "", len(t) <= 100, not ticket(rid, _, _).

// ---------- POST /tickets/ID/(start|finish|reopen) ----------

// The move a request makes: (action, from, to).
view moved(id: int, s: str)
key moved(id).
moved(id, "doing") :-
  request(rid, "POST", _), segment(rid, 0, "tickets"), segment(rid, 1, x), segment(rid, 2, "start"), not segment(rid, 3, _),
  some(id) = int(x), ticket(id, _, "open").
moved(id, "done") :-
  request(rid, "POST", _), segment(rid, 0, "tickets"), segment(rid, 1, x), segment(rid, 2, "finish"), not segment(rid, 3, _),
  some(id) = int(x), ticket(id, _, "doing").
moved(id, "open") :-
  request(rid, "POST", _), segment(rid, 0, "tickets"), segment(rid, 1, x), segment(rid, 2, "reopen"), not segment(rid, 3, _),
  some(id) = int(x), ticket(id, _, "done").

reply(rid, 200, "doing") :-
  request(rid, "POST", _), segment(rid, 0, "tickets"), segment(rid, 1, x), segment(rid, 2, "start"), not segment(rid, 3, _),
  some(id) = int(x), ticket(id, _, "open").
reply(rid, 200, "done") :-
  request(rid, "POST", _), segment(rid, 0, "tickets"), segment(rid, 1, x), segment(rid, 2, "finish"), not segment(rid, 3, _),
  some(id) = int(x), ticket(id, _, "doing").
reply(rid, 200, "open") :-
  request(rid, "POST", _), segment(rid, 0, "tickets"), segment(rid, 1, x), segment(rid, 2, "reopen"), not segment(rid, 3, _),
  some(id) = int(x), ticket(id, _, "done").
reply(rid, 409, "cannot start") :-
  request(rid, "POST", _), segment(rid, 0, "tickets"), segment(rid, 1, x), segment(rid, 2, "start"), not segment(rid, 3, _),
  some(id) = int(x), ticket(id, _, s), s != "open".
reply(rid, 409, "cannot finish") :-
  request(rid, "POST", _), segment(rid, 0, "tickets"), segment(rid, 1, x), segment(rid, 2, "finish"), not segment(rid, 3, _),
  some(id) = int(x), ticket(id, _, s), s != "doing".
reply(rid, 409, "cannot reopen") :-
  request(rid, "POST", _), segment(rid, 0, "tickets"), segment(rid, 1, x), segment(rid, 2, "reopen"), not segment(rid, 3, _),
  some(id) = int(x), ticket(id, _, s), s != "done".

next ticket(id, t, s) :- ticket(id, t, _), moved(id, s).
next ticket(id, t, s) :- ticket(id, t, s), not moved(id, _).
