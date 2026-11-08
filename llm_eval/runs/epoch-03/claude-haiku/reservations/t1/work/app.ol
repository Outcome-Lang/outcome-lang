input request(rid: int, method: str, path: str).
input segment(rid: int, pos: int, seg: str).
input form(rid: int, key: str, value: str).
output response(rid: int, status: int, ctype: str, body: str).

state room(name: str, cap: int, used: int).
state booking(rn: str, who: str).
key room(name).
key booking(rn, who).
key response(rid).
keep room.
keep booking.

always room(n, c, u) => c >= 1 && c <= 100 && u >= 0 && u <= c.

answers request(rid) by response(rid) else response(rid, 404, "text/plain; charset=utf-8", "not found").

// POST /rooms
view creq(rid: int, n: str, c: int).
creq(rid, n, c) :- request(rid, "POST", _), segment(rid, 0, "rooms"), not segment(rid, 1, _),
  form(rid, "name", n), length(n) >= 1, length(n) <= 30,
  form(rid, "capacity", cs), some(c) = int(cs), c >= 1, c <= 100.

add room(n, c, 0) :- request(rid, "POST", _), segment(rid, 0, "rooms"), not segment(rid, 1, _), creq(rid, n, c).

response(rid, 400, "text/plain; charset=utf-8", "invalid room") :- request(rid, "POST", _), segment(rid, 0, "rooms"), not segment(rid, 1, _), not creq(rid, _, _).
response(rid, 409, "text/plain; charset=utf-8", "exists") :- request(rid, "POST", _), segment(rid, 0, "rooms"), not segment(rid, 1, _), creq(rid, n, _), room(n, _, _).
response(rid, 201, "text/plain; charset=utf-8", "created") :- request(rid, "POST", _), segment(rid, 0, "rooms"), not segment(rid, 1, _), creq(rid, n, _), not room(n, _, _).

// POST /rooms/NAME/book
response(rid, 404, "text/plain; charset=utf-8", "no such room") :- request(rid, "POST", _), segment(rid, 0, "rooms"), segment(rid, 1, name), segment(rid, 2, "book"), not segment(rid, 3, _), not room(name, _, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid name") :- request(rid, "POST", _), segment(rid, 0, "rooms"), segment(rid, 1, name), segment(rid, 2, "book"), not segment(rid, 3, _), room(name, _, _), not form(rid, "who", _).
response(rid, 400, "text/plain; charset=utf-8", "invalid name") :- request(rid, "POST", _), segment(rid, 0, "rooms"), segment(rid, 1, name), segment(rid, 2, "book"), not segment(rid, 3, _), room(name, _, _), form(rid, "who", w), length(w) < 1.
response(rid, 400, "text/plain; charset=utf-8", "invalid name") :- request(rid, "POST", _), segment(rid, 0, "rooms"), segment(rid, 1, name), segment(rid, 2, "book"), not segment(rid, 3, _), room(name, _, _), form(rid, "who", w), length(w) > 30.
response(rid, 409, "text/plain; charset=utf-8", "already booked") :- request(rid, "POST", _), segment(rid, 0, "rooms"), segment(rid, 1, name), segment(rid, 2, "book"), not segment(rid, 3, _), form(rid, "who", w), length(w) >= 1, length(w) <= 30, room(name, _, _), booking(name, w).
response(rid, 409, "text/plain; charset=utf-8", "full") :- request(rid, "POST", _), segment(rid, 0, "rooms"), segment(rid, 1, name), segment(rid, 2, "book"), not segment(rid, 3, _), form(rid, "who", w), length(w) >= 1, length(w) <= 30, room(name, c, u), u >= c, not booking(name, w).
response(rid, 200, "text/plain; charset=utf-8", "booked " ++ show(u + 1) ++ "/" ++ show(c)) :- request(rid, "POST", _), segment(rid, 0, "rooms"), segment(rid, 1, name), segment(rid, 2, "book"), not segment(rid, 3, _), form(rid, "who", w), length(w) >= 1, length(w) <= 30, room(name, c, u), u < c, not booking(name, w).

update room(n, c, u + 1) :- request(rid, "POST", _), segment(rid, 0, "rooms"), segment(rid, 1, n), segment(rid, 2, "book"), not segment(rid, 3, _), form(rid, "who", w), length(w) >= 1, length(w) <= 30, room(n, c, u), u < c, not booking(n, w).
add booking(n, w) :- request(rid, "POST", _), segment(rid, 0, "rooms"), segment(rid, 1, n), segment(rid, 2, "book"), not segment(rid, 3, _), form(rid, "who", w), length(w) >= 1, length(w) <= 30, room(n, c, u), u < c, not booking(n, w).

// POST /rooms/NAME/cancel
response(rid, 404, "text/plain; charset=utf-8", "no such room") :- request(rid, "POST", _), segment(rid, 0, "rooms"), segment(rid, 1, name), segment(rid, 2, "cancel"), not segment(rid, 3, _), not room(name, _, _).
response(rid, 404, "text/plain; charset=utf-8", "no such booking") :- request(rid, "POST", _), segment(rid, 0, "rooms"), segment(rid, 1, name), segment(rid, 2, "cancel"), not segment(rid, 3, _), room(name, _, _), not form(rid, "who", _).
response(rid, 404, "text/plain; charset=utf-8", "no such booking") :- request(rid, "POST", _), segment(rid, 0, "rooms"), segment(rid, 1, name), segment(rid, 2, "cancel"), not segment(rid, 3, _), form(rid, "who", w), room(name, _, _), not booking(name, w).
response(rid, 404, "text/plain; charset=utf-8", "no such booking") :- request(rid, "POST", _), segment(rid, 0, "rooms"), segment(rid, 1, name), segment(rid, 2, "cancel"), not segment(rid, 3, _), form(rid, "who", w), room(name, _, u), u < 1, booking(name, w).
response(rid, 200, "text/plain; charset=utf-8", "cancelled " ++ show(u - 1) ++ "/" ++ show(c)) :- request(rid, "POST", _), segment(rid, 0, "rooms"), segment(rid, 1, name), segment(rid, 2, "cancel"), not segment(rid, 3, _), form(rid, "who", w), room(name, c, u), u >= 1, booking(name, w).

update room(n, c, u - 1) :- request(rid, "POST", _), segment(rid, 0, "rooms"), segment(rid, 1, n), segment(rid, 2, "cancel"), not segment(rid, 3, _), form(rid, "who", w), room(n, c, u), u >= 1, booking(n, w).
delete booking(n, w) :- request(rid, "POST", _), segment(rid, 0, "rooms"), segment(rid, 1, n), segment(rid, 2, "cancel"), not segment(rid, 3, _), form(rid, "who", w), room(n, _, u), u >= 1, booking(n, w).

// GET /rooms
view listing(rid: int, rows: list<(str, str)>).
listing(rid, collect((n, line))) :- request(rid, "GET", _), segment(rid, 0, "rooms"), not segment(rid, 1, _), room(n, c, u), line = n ++ " " ++ show(u) ++ "/" ++ show(c) ++ "\n".

response(rid, 200, "text/plain; charset=utf-8", join(fold rows from nil<str> with (r, acc) => r.1 :: acc)) :- request(rid, "GET", _), segment(rid, 0, "rooms"), not segment(rid, 1, _), listing(rid, rows).
response(rid, 200, "text/plain; charset=utf-8", "") :- request(rid, "GET", _), segment(rid, 0, "rooms"), not segment(rid, 1, _), not listing(rid, _).

// GET /rooms/NAME
view people(rid: int, ws: list<str>).
people(rid, collect(w)) :- request(rid, "GET", _), segment(rid, 0, "rooms"), segment(rid, 1, name), not segment(rid, 2, _), booking(name, w).

response(rid, 404, "text/plain; charset=utf-8", "no such room") :- request(rid, "GET", _), segment(rid, 0, "rooms"), segment(rid, 1, name), not segment(rid, 2, _), not room(name, _, _).
response(rid, 200, "text/plain; charset=utf-8", txt) :- request(rid, "GET", _), segment(rid, 0, "rooms"), segment(rid, 1, name), not segment(rid, 2, _), room(name, c, u), people(rid, ws),
  txt = name ++ " " ++ show(u) ++ "/" ++ show(c) ++ "\n" ++ join(fold ws from nil<str> with (w, acc) => (w ++ "\n") :: acc).
response(rid, 200, "text/plain; charset=utf-8", txt) :- request(rid, "GET", _), segment(rid, 0, "rooms"), segment(rid, 1, name), not segment(rid, 2, _), room(name, c, u), not people(rid, _),
  txt = name ++ " " ++ show(u) ++ "/" ++ show(c) ++ "\n".

// other methods
response(rid, 405, "text/plain; charset=utf-8", "method not allowed") :- request(rid, m, _), m != "GET", m != "POST".
