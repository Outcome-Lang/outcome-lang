input  request(rid: int, method: str, path: str)
input  segment(rid: int, pos: int, seg: str)
input  form(rid: int, key: str, value: str)
output response(rid: int, status: int, ctype: str, body: str)

state room(name: str, cap: int, n: int)
state booking(room: str, who: str)

key room(name).
key booking(room, who).
key response(rid).
answers request(rid) by response(rid).

always room(nm, c, n) => c >= 1 && c <= 100 && n >= 0 && n <= c.

view reply(rid: int, status: int, body: str)
key reply(rid).
response(rid, s, "text/plain; charset=utf-8", b) :- reply(rid, s, b).
response(rid, 404, "text/plain; charset=utf-8", "not found") :- request(rid, _, _), not reply(rid, _, _).

reply(rid, 405, "method not allowed") :- request(rid, m, _), m != "GET", m != "POST".

fn count(n: int, c: int) = show(n) ++ "/" ++ show(c).

// ---------- GET /rooms, GET /rooms/NAME ----------

view lines(rid: int, ls: list<(str, str)>)
lines(rid, collect((nm, nm ++ " " ++ count(n, c) ++ "\n"))) :-
  request(rid, "GET", _), segment(rid, 0, "rooms"), not segment(rid, 1, _), room(nm, c, n).

fn body(ls: list<(str, str)>) = join(fold ls from nil<str> with (l, acc) => l.1 :: acc).

reply(rid, 200, body(ls)) :- request(rid, "GET", _), segment(rid, 0, "rooms"), not segment(rid, 1, _), lines(rid, ls).
reply(rid, 200, "") :- request(rid, "GET", _), segment(rid, 0, "rooms"), not segment(rid, 1, _), not lines(rid, _).

view people(rid: int, ls: list<(str, str)>)
people(rid, collect((w, w ++ "\n"))) :-
  request(rid, "GET", _), segment(rid, 0, "rooms"), segment(rid, 1, nm), not segment(rid, 2, _), booking(nm, w).

reply(rid, 200, nm ++ " " ++ count(n, c) ++ "\n" ++ body(ls)) :-
  request(rid, "GET", _), segment(rid, 0, "rooms"), segment(rid, 1, nm), not segment(rid, 2, _),
  room(nm, c, n), people(rid, ls).
reply(rid, 200, nm ++ " " ++ count(n, c) ++ "\n") :-
  request(rid, "GET", _), segment(rid, 0, "rooms"), segment(rid, 1, nm), not segment(rid, 2, _),
  room(nm, c, n), not people(rid, _).

// ---------- POST /rooms ----------

view create(rid: int, nm: str, c: int)
create(rid, nm, c) :-
  request(rid, "POST", _), segment(rid, 0, "rooms"), not segment(rid, 1, _),
  form(rid, "name", nm), form(rid, "capacity", s), nm != "", len(nm) <= 30,
  some(c) = int(s), show(c) == s, c >= 1, c <= 100.

reply(rid, 400, "invalid room") :-
  request(rid, "POST", _), segment(rid, 0, "rooms"), not segment(rid, 1, _), not create(rid, _, _).
reply(rid, 409, "exists") :-
  request(rid, "POST", _), segment(rid, 0, "rooms"), not segment(rid, 1, _), create(rid, nm, _), room(nm, _, _).
reply(rid, 201, "created") :-
  request(rid, "POST", _), segment(rid, 0, "rooms"), not segment(rid, 1, _), create(rid, nm, _), not room(nm, _, _).

// ---------- POST /rooms/NAME/book ----------

view who(rid: int, w: str)
key who(rid).
who(rid, w) :- form(rid, "who", w), w != "", len(w) <= 30.

reply(rid, 400, "invalid name") :-
  request(rid, "POST", _), segment(rid, 0, "rooms"), segment(rid, 1, nm), segment(rid, 2, "book"), not segment(rid, 3, _),
  room(nm, _, _), not who(rid, _).
reply(rid, 409, "already booked") :-
  request(rid, "POST", _), segment(rid, 0, "rooms"), segment(rid, 1, nm), segment(rid, 2, "book"), not segment(rid, 3, _),
  room(nm, _, _), who(rid, w), booking(nm, w).
reply(rid, 409, "full") :-
  request(rid, "POST", _), segment(rid, 0, "rooms"), segment(rid, 1, nm), segment(rid, 2, "book"), not segment(rid, 3, _),
  room(nm, c, n), who(rid, w), not booking(nm, w), n >= c.
reply(rid, 200, "booked " ++ count(n + 1, c)) :-
  request(rid, "POST", _), segment(rid, 0, "rooms"), segment(rid, 1, nm), segment(rid, 2, "book"), not segment(rid, 3, _),
  room(nm, c, n), who(rid, w), not booking(nm, w), n < c.

// ---------- POST /rooms/NAME/cancel ----------

reply(rid, 200, "cancelled " ++ count(n - 1, c)) :-
  request(rid, "POST", _), segment(rid, 0, "rooms"), segment(rid, 1, nm), segment(rid, 2, "cancel"), not segment(rid, 3, _),
  room(nm, c, n), form(rid, "who", w), booking(nm, w).
reply(rid, 404, "not found") :-
  request(rid, "POST", _), segment(rid, 0, "rooms"), segment(rid, 1, nm), segment(rid, 2, "cancel"), not segment(rid, 3, _),
  room(nm, _, _), form(rid, "who", w), not booking(nm, w).

// ---------- the next state ----------

next room(nm, c, 0) :- create(_, nm, c), not room(nm, _, _).

// The room's new count after a booking or a cancellation.
view newn(nm: str, c: int, n: int)
key newn(nm).
always newn(nm, c, n) => c >= 1 && c <= 100 && n >= 0 && n <= c.
newn(nm, c, n + 1) :-
  request(rid, "POST", _), segment(rid, 0, "rooms"), segment(rid, 1, nm), segment(rid, 2, "book"), not segment(rid, 3, _),
  room(nm, c, n), who(rid, w), not booking(nm, w), n < c.
newn(nm, c, n - 1) :-
  request(rid, "POST", _), segment(rid, 0, "rooms"), segment(rid, 1, nm), segment(rid, 2, "cancel"), not segment(rid, 3, _),
  room(nm, c, n), form(rid, "who", w), booking(nm, w), n >= 1.

next room(nm, c, n) :- room(nm, _, _), newn(nm, c, n).
next room(nm, c, n) :- room(nm, c, n), not newn(nm, _, _).

view booked(nm: str, w: str)
booked(nm, w) :-
  request(rid, "POST", _), segment(rid, 0, "rooms"), segment(rid, 1, nm), segment(rid, 2, "book"), not segment(rid, 3, _),
  room(nm, c, n), who(rid, w), not booking(nm, w), n < c.
view cancelled(nm: str, w: str)
cancelled(nm, w) :-
  request(rid, "POST", _), segment(rid, 0, "rooms"), segment(rid, 1, nm), segment(rid, 2, "cancel"), not segment(rid, 3, _),
  room(nm, _, _), form(rid, "who", w), booking(nm, w).

next booking(nm, w) :- booked(nm, w).
next booking(nm, w) :- booking(nm, w), not cancelled(nm, w).
