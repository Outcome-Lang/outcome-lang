input  request(rid: int, method: str, path: str)
input  segment(rid: int, pos: int, seg: str)
input  form(rid: int, key: str, value: str)
output response(rid: int, status: int, ctype: str, body: str)
key response(rid).

// free: the seats not yet taken (0 to cap); the bookings are cap - free.
state room(name: str, cap: int, free: int)
key room(name).
keep room.
always room(n, c, f) => c >= 1 && c <= 100 && f >= 0 && f <= c.

state booking(name: str, who: str)
key booking(name, who).
keep booking.

fn lines_of(rows: list<(str, str)>) = join(fold rows from nil<str> with (r, acc) => r.1 :: acc).

// Request shapes, read from the path segments and the form fields.
view c_req(rid: int, n: str, c: int)
c_req(rid, n, c) :- request(rid, "POST", _), segment(rid, 0, "rooms"), not segment(rid, 1, _), form(rid, "name", n), form(rid, "capacity", cs), some(c) = int(cs).
view b_req(rid: int, n: str, w: str)
b_req(rid, n, w) :- request(rid, "POST", _), segment(rid, 0, "rooms"), segment(rid, 1, n), segment(rid, 2, "book"), not segment(rid, 3, _), form(rid, "who", w).
view k_req(rid: int, n: str, w: str)
k_req(rid, n, w) :- request(rid, "POST", _), segment(rid, 0, "rooms"), segment(rid, 1, n), segment(rid, 2, "cancel"), not segment(rid, 3, _), form(rid, "who", w).
view a_req(rid: int)
a_req(rid) :- request(rid, "GET", _), segment(rid, 0, "rooms"), not segment(rid, 1, _).
view o_req(rid: int, n: str)
o_req(rid, n) :- request(rid, "GET", _), segment(rid, 0, "rooms"), segment(rid, 1, n), not segment(rid, 2, _).
view odd_method(rid: int)
odd_method(rid) :- request(rid, m, _), m != "GET", m != "POST".

// POST /rooms
add room(n, c, c) :- tick(rid), c_req(rid, n, c), len(n) >= 1, len(n) <= 30, c >= 1, c <= 100, not room(n, _, _).
response(rid, 201, "text/plain; charset=utf-8", "created") :- c_req(rid, n, c), len(n) >= 1, len(n) <= 30, c >= 1, c <= 100, not room(n, _, _).
response(rid, 409, "text/plain; charset=utf-8", "exists") :- c_req(rid, n, c), len(n) >= 1, len(n) <= 30, c >= 1, c <= 100, room(n, _, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid room") :- c_req(rid, n, _), len(n) < 1.
response(rid, 400, "text/plain; charset=utf-8", "invalid room") :- c_req(rid, n, _), len(n) > 30.
response(rid, 400, "text/plain; charset=utf-8", "invalid room") :- c_req(rid, _, c), c < 1.
response(rid, 400, "text/plain; charset=utf-8", "invalid room") :- c_req(rid, _, c), c > 100.
response(rid, 400, "text/plain; charset=utf-8", "invalid room") :- request(rid, "POST", _), segment(rid, 0, "rooms"), not segment(rid, 1, _), not c_req(rid, _, _).

// POST /rooms/NAME/book
response(rid, 404, "text/plain; charset=utf-8", "no such room") :- request(rid, "POST", _), segment(rid, 0, "rooms"), segment(rid, 1, n), segment(rid, 2, "book"), not segment(rid, 3, _), not room(n, _, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid name") :- request(rid, "POST", _), segment(rid, 0, "rooms"), segment(rid, 1, n), segment(rid, 2, "book"), not segment(rid, 3, _), room(n, _, _), not form(rid, "who", _).
response(rid, 400, "text/plain; charset=utf-8", "invalid name") :- b_req(rid, n, w), room(n, _, _), len(w) < 1.
response(rid, 400, "text/plain; charset=utf-8", "invalid name") :- b_req(rid, n, w), room(n, _, _), len(w) > 30.
response(rid, 409, "text/plain; charset=utf-8", "already booked") :- b_req(rid, n, w), len(w) >= 1, len(w) <= 30, room(n, _, _), booking(n, w).
response(rid, 409, "text/plain; charset=utf-8", "full") :- b_req(rid, n, w), len(w) >= 1, len(w) <= 30, room(n, c, f), f < 1, not booking(n, w).
response(rid, 200, "text/plain; charset=utf-8", "booked " ++ show(c - f + 1) ++ "/" ++ show(c)) :- b_req(rid, n, w), len(w) >= 1, len(w) <= 30, room(n, c, f), f >= 1, not booking(n, w).
add booking(n, w) :- tick(rid), b_req(rid, n, w), len(w) >= 1, len(w) <= 30, room(n, _, f), f >= 1, not booking(n, w).
update room(n, c, f - 1) :- tick(rid), b_req(rid, n, w), len(w) >= 1, len(w) <= 30, room(n, c, f), f >= 1, not booking(n, w).

// POST /rooms/NAME/cancel
response(rid, 404, "text/plain; charset=utf-8", "no such booking") :- request(rid, "POST", _), segment(rid, 0, "rooms"), segment(rid, 1, n), segment(rid, 2, "cancel"), not segment(rid, 3, _), not room(n, _, _).
response(rid, 404, "text/plain; charset=utf-8", "no such booking") :- request(rid, "POST", _), segment(rid, 0, "rooms"), segment(rid, 1, n), segment(rid, 2, "cancel"), not segment(rid, 3, _), room(n, _, _), not form(rid, "who", _).
response(rid, 404, "text/plain; charset=utf-8", "no such booking") :- k_req(rid, n, w), room(n, _, _), not booking(n, w).
response(rid, 200, "text/plain; charset=utf-8", "cancelled " ++ show(c - (if f < c then f + 1 else c)) ++ "/" ++ show(c)) :- k_req(rid, n, w), room(n, c, f), booking(n, w).
update room(n, c, (if f < c then f + 1 else c)) :- tick(rid), k_req(rid, n, w), room(n, c, f), booking(n, w).
delete booking(n, w) :- tick(rid), k_req(rid, n, w), room(n, _, _), booking(n, w).

// GET /rooms
view listing(rid: int, rows: list<(str, str)>)
listing(rid, collect((n, n ++ " " ++ show(c - f) ++ "/" ++ show(c) ++ "\n"))) :- a_req(rid), room(n, c, f).
response(rid, 200, "text/plain; charset=utf-8", lines_of(rs)) :- a_req(rid), listing(rid, rs).
response(rid, 200, "text/plain; charset=utf-8", "") :- a_req(rid), not listing(rid, _).

// GET /rooms/NAME
view members(rid: int, rows: list<(str, str)>)
members(rid, collect((w, w ++ "\n"))) :- o_req(rid, n), booking(n, w).
response(rid, 404, "text/plain; charset=utf-8", "no such room") :- o_req(rid, n), not room(n, _, _).
response(rid, 200, "text/plain; charset=utf-8", n ++ " " ++ show(c - f) ++ "/" ++ show(c) ++ "\n" ++ lines_of(ms)) :- o_req(rid, n), room(n, c, f), members(rid, ms).
response(rid, 200, "text/plain; charset=utf-8", n ++ " " ++ show(c - f) ++ "/" ++ show(c) ++ "\n") :- o_req(rid, n), room(n, c, f), not members(rid, _).

// any other method
response(rid, 405, "text/plain; charset=utf-8", "method not allowed") :- odd_method(rid).

// every other request: 404
answers request(rid) by response(rid) else response(rid, 404, "text/plain; charset=utf-8", "not found").
