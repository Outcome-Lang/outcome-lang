input  request(rid: int, method: str, path: str)
input  segment(rid: int, pos: int, seg: str)
input  form(rid: int, key: str, value: str)
output response(rid: int, status: int, ctype: str, body: str)
key response(rid).
answers request(rid) by response(rid) else response(rid, 404, "text/plain; charset=utf-8", "not found").

state room(name: str, cap: int, n: int)
key room(name).
keep room.

state booking(name: str, who: str)
key booking(name, who).
keep booking.

always room(nm, c, k) => length(nm) >= 1 && length(nm) <= 30 && c >= 1 && c <= 100 && k >= 0 && k <= c.
always booking(nm, w) => length(w) >= 1 && length(w) <= 30.
always one(rid, nm) => segment(rid, 1, nm).
always book_shape(rid, nm) => segment(rid, 1, nm).
always cancel_shape(rid, nm) => segment(rid, 1, nm).

fn render(rs: list<(str, str)>) = join(fold rs from nil<str> with (r, acc) => r.1 :: acc).

// POST /rooms
view new_room(rid: int, nm: str, c: int).
new_room(rid, nm, c) :- request(rid, "POST", "/rooms"), not segment(rid, 1, _), not book_shape(rid, _), not cancel_shape(rid, _), form(rid, "name", nm), form(rid, "capacity", cs), some(c) = int(cs), c >= 1, c <= 100, length(nm) >= 1, length(nm) <= 30.
add room(nm, c, 0) :- new_room(_, nm, c), not room(nm, _, _).
response(rid, 201, "text/plain; charset=utf-8", "created") :- new_room(rid, nm, _), not room(nm, _, _).
response(rid, 409, "text/plain; charset=utf-8", "exists") :- new_room(rid, nm, _), room(nm, _, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid room") :- request(rid, "POST", "/rooms"), not segment(rid, 1, _), not book_shape(rid, _), not cancel_shape(rid, _), not new_room(rid, _, _).

// GET /rooms
view listing(rid: int, rows: list<(str, str)>).
listing(rid, collect((nm, nm ++ " " ++ show(k) ++ "/" ++ show(c) ++ "\n"))) :- request(rid, "GET", "/rooms"), not segment(rid, 1, _), room(nm, c, k).
response(rid, 200, "text/plain; charset=utf-8", render(rs)) :- request(rid, "GET", "/rooms"), not segment(rid, 1, _), listing(rid, rs).
response(rid, 200, "text/plain; charset=utf-8", "") :- request(rid, "GET", "/rooms"), not segment(rid, 1, _), not listing(rid, _).

// GET /rooms/NAME
view one(rid: int, nm: str).
one(rid, nm) :- request(rid, "GET", _), segment(rid, 0, "rooms"), segment(rid, 1, nm), not segment(rid, 2, _).
view people(rid: int, rows: list<(str, str)>).
people(rid, collect((w, w ++ "\n"))) :- one(rid, nm), booking(nm, w).
response(rid, 404, "text/plain; charset=utf-8", "not found") :- request(rid, "GET", _), one(rid, nm), not room(nm, _, _).
response(rid, 200, "text/plain; charset=utf-8", nm ++ " " ++ show(k) ++ "/" ++ show(c) ++ "\n" ++ render(rs)) :- request(rid, "GET", _), one(rid, nm), room(nm, c, k), people(rid, rs).
response(rid, 200, "text/plain; charset=utf-8", nm ++ " " ++ show(k) ++ "/" ++ show(c) ++ "\n") :- request(rid, "GET", _), one(rid, nm), room(nm, c, k), not people(rid, _).

// POST /rooms/NAME/book
view book_shape(rid: int, nm: str).
book_shape(rid, nm) :- request(rid, "POST", _), segment(rid, 0, "rooms"), segment(rid, 1, nm), segment(rid, 2, "book"), not segment(rid, 3, _).
view book_ok(rid: int, nm: str, w: str).
book_ok(rid, nm, w) :- book_shape(rid, nm), room(nm, _, _), form(rid, "who", w), length(w) >= 1, length(w) <= 30.
view bookable(rid: int, nm: str, w: str, c: int, k: int).
bookable(rid, nm, w, c, k) :- request(rid, "POST", _), book_ok(rid, nm, w), room(nm, c, k), k < c, not booking(nm, w).
response(rid, 404, "text/plain; charset=utf-8", "no such room") :- request(rid, "POST", _), book_shape(rid, nm), segment(rid, 2, "book"), not room(nm, _, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid name") :- request(rid, "POST", _), book_shape(rid, nm), segment(rid, 2, "book"), room(nm, _, _), not book_ok(rid, _, _).
response(rid, 409, "text/plain; charset=utf-8", "already booked") :- request(rid, "POST", _), book_ok(rid, nm, w), segment(rid, 2, "book"), booking(nm, w).
response(rid, 409, "text/plain; charset=utf-8", "full") :- request(rid, "POST", _), book_ok(rid, nm, w), segment(rid, 2, "book"), room(nm, c, k), k >= c, not booking(nm, w).
response(rid, 200, "text/plain; charset=utf-8", "booked " ++ show(k + 1) ++ "/" ++ show(c)) :- bookable(rid, _, _, c, k), segment(rid, 2, "book").
update room(nm, c, k + 1) :- bookable(_, nm, _, c, k).
add booking(nm, w) :- bookable(_, nm, w, _, _).

// POST /rooms/NAME/cancel
view cancel_shape(rid: int, nm: str).
cancel_shape(rid, nm) :- request(rid, "POST", _), segment(rid, 0, "rooms"), segment(rid, 1, nm), segment(rid, 2, "cancel"), not segment(rid, 3, _).
view cancellable(rid: int, nm: str, w: str, c: int, k: int).
cancellable(rid, nm, w, c, k) :- cancel_shape(rid, nm), form(rid, "who", w), booking(nm, w), room(nm, c, k), k >= 1, not book_ok(_, nm, _).
response(rid, 200, "text/plain; charset=utf-8", "cancelled " ++ show(k - 1) ++ "/" ++ show(c)) :- request(rid, "POST", _), segment(rid, 2, "cancel"), cancellable(rid, _, _, c, k).
response(rid, 404, "text/plain; charset=utf-8", "no such booking") :- request(rid, "POST", _), cancel_shape(rid, _), segment(rid, 2, "cancel"), not cancellable(rid, _, _, _, _).
update room(nm, c, k - 1) :- cancellable(_, nm, _, c, k), not book_ok(_, nm, _).
delete booking(nm, w) :- cancellable(_, nm, w, _, _).

// Any other method: 405 (other paths and methods get the default 404)
response(rid, 405, "text/plain; charset=utf-8", "method not allowed") :- request(rid, m, _), m != "GET", m != "POST".
