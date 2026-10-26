input  request(rid: int, method: str, path: str)
input  segment(rid: int, pos: int, seg: str)
input  form(rid: int, key: str, value: str)
output response(rid: int, status: int, ctype: str, body: str)
key response(rid).

answers request(rid) by response(rid)
  else response(rid, 404, "text/plain; charset=utf-8", "not found").

state room(rname: str, cap: int, booked: int)
key room(rname).
keep room.

state booking(rname: str, who: str)
key booking(rname, who).
keep booking.

always room(n, c, k) => c >= 1 && c <= 100 && k >= 0 && k <= c.

// decoded form values (each rule that uses them also states its request's shape)
view who_ok(rid: int, w: str)
who_ok(rid, w) :- form(rid, "who", w), length(w) >= 1, length(w) <= 30.

view room_ok(rid: int, n: str, cap: int)
room_ok(rid, n, cap) :- request(rid, "POST", _), segment(rid, 0, "rooms"), not segment(rid, 1, _),
  form(rid, "name", n), form(rid, "capacity", c), some(cap) = int(c),
  length(n) >= 1, length(n) <= 30, cap >= 1, cap <= 100.

// POST /rooms
add room(n, cap, 0) :- request(rid, "POST", _), segment(rid, 0, "rooms"), not segment(rid, 1, _),
  room_ok(rid, n, cap).
response(rid, 201, "text/plain; charset=utf-8", "created") :- request(rid, "POST", _),
  segment(rid, 0, "rooms"), not segment(rid, 1, _), room_ok(rid, n, _), not room(n, _, _).
response(rid, 409, "text/plain; charset=utf-8", "exists") :- request(rid, "POST", _),
  segment(rid, 0, "rooms"), not segment(rid, 1, _), room_ok(rid, n, _), room(n, _, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid room") :- request(rid, "POST", _),
  segment(rid, 0, "rooms"), not segment(rid, 1, _), not room_ok(rid, _, _).

// POST /rooms/NAME/book
response(rid, 400, "text/plain; charset=utf-8", "invalid name") :- request(rid, "POST", _),
  segment(rid, 0, "rooms"), segment(rid, 1, n), segment(rid, 2, "book"), not segment(rid, 3, _),
  room(n, _, _), not who_ok(rid, _).
response(rid, 409, "text/plain; charset=utf-8", "already booked") :- request(rid, "POST", _),
  segment(rid, 0, "rooms"), segment(rid, 1, n), segment(rid, 2, "book"), not segment(rid, 3, _),
  room(n, c, k), who_ok(rid, w), booking(n, w).
response(rid, 409, "text/plain; charset=utf-8", "full") :- request(rid, "POST", _),
  segment(rid, 0, "rooms"), segment(rid, 1, n), segment(rid, 2, "book"), not segment(rid, 3, _),
  room(n, c, k), who_ok(rid, w), not booking(n, w), k >= c.
response(rid, 200, "text/plain; charset=utf-8", "booked " ++ show(k + 1) ++ "/" ++ show(c)) :-
  request(rid, "POST", _), segment(rid, 0, "rooms"), segment(rid, 1, n), segment(rid, 2, "book"),
  not segment(rid, 3, _), room(n, c, k), who_ok(rid, w), not booking(n, w), k < c.
update room(n, c, k + 1) :- request(rid, "POST", _), segment(rid, 0, "rooms"), segment(rid, 1, n),
  segment(rid, 2, "book"), not segment(rid, 3, _), room(n, c, k), who_ok(rid, w), not booking(n, w), k < c.
add booking(n, w) :- request(rid, "POST", _), segment(rid, 0, "rooms"), segment(rid, 1, n),
  segment(rid, 2, "book"), not segment(rid, 3, _), room(n, c, k), who_ok(rid, w), not booking(n, w), k < c.

// POST /rooms/NAME/cancel (a missing room, booking or who is the default 404)
response(rid, 200, "text/plain; charset=utf-8", "cancelled " ++ show(k - 1) ++ "/" ++ show(c)) :-
  request(rid, "POST", _), segment(rid, 0, "rooms"), segment(rid, 1, n), segment(rid, 2, "cancel"),
  not segment(rid, 3, _), room(n, c, k), k >= 1, who_ok(rid, w), booking(n, w).
update room(n, c, k - 1) :- request(rid, "POST", _), segment(rid, 0, "rooms"), segment(rid, 1, n),
  segment(rid, 2, "cancel"), not segment(rid, 3, _), room(n, c, k), k >= 1, who_ok(rid, w), booking(n, w).
delete booking(n, w) :- request(rid, "POST", _), segment(rid, 0, "rooms"), segment(rid, 1, n),
  segment(rid, 2, "cancel"), not segment(rid, 3, _), room(n, c, k), k >= 1, who_ok(rid, w), booking(n, w).

// GET /rooms
view listing(rid: int, rows: list<(str, str)>)
listing(rid, collect((n, n ++ " " ++ show(k) ++ "/" ++ show(c) ++ "\n"))) :- request(rid, "GET", _),
  segment(rid, 0, "rooms"), not segment(rid, 1, _), room(n, c, k).
response(rid, 200, "text/plain; charset=utf-8", join(fold rs from nil<str> with (r, acc) => r.1 :: acc)) :-
  request(rid, "GET", _), segment(rid, 0, "rooms"), not segment(rid, 1, _), listing(rid, rs).
response(rid, 200, "text/plain; charset=utf-8", "") :- request(rid, "GET", _),
  segment(rid, 0, "rooms"), not segment(rid, 1, _), not listing(rid, _).

// GET /rooms/NAME
view people(rid: int, rows: list<(str, str)>)
people(rid, collect((w, w ++ "\n"))) :- request(rid, "GET", _), segment(rid, 0, "rooms"),
  segment(rid, 1, n), not segment(rid, 2, _), booking(n, w).
response(rid, 200, "text/plain; charset=utf-8", n ++ " " ++ show(k) ++ "/" ++ show(c) ++ "\n"
  ++ join(fold rs from nil<str> with (r, acc) => r.1 :: acc)) :- request(rid, "GET", _),
  segment(rid, 0, "rooms"), segment(rid, 1, n), not segment(rid, 2, _), room(n, c, k), people(rid, rs).
response(rid, 200, "text/plain; charset=utf-8", n ++ " " ++ show(k) ++ "/" ++ show(c) ++ "\n") :-
  request(rid, "GET", _), segment(rid, 0, "rooms"), segment(rid, 1, n), not segment(rid, 2, _),
  room(n, c, k), not people(rid, _).

// any other method: 405 (other paths and methods fall through to the default 404)
response(rid, 405, "text/plain; charset=utf-8", "method not allowed") :- request(rid, m, _),
  m != "GET", m != "POST".
