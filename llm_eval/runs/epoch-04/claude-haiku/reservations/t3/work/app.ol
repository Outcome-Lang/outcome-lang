input  request(rid: int, method: str, path: str)
input  segment(rid: int, pos: int, seg: str)
input  form(rid: int, key: str, value: str)
output response(rid: int, status: int, ctype: str, body: str)
key response(rid).

state room(name: str, cap: int, n: int)
key room(name).
keep room.

state booking(name: str, who: str)
key booking(name, who).
keep booking.

always room(nm, c, n) => c >= 1 && c <= 100 && n >= 0 && n <= c.
always booking(nm, w) => length(w) >= 1 && length(w) <= 30.

fn room_line(nm: str, n: int, c: int) = nm ++ " " ++ show(n) ++ "/" ++ show(c) ++ "\n".
fn each_line(xs: list<str>) = join(fold xs from nil<str> with (x, acc) => (x ++ "\n") :: acc).

// Each request is classified once: one route fact per request, keyed by rid.
view route(rid: int, op: str, nm: str)
key route(rid).
route(rid, "create", "") :- request(rid, "POST", _), segment(rid, 0, "rooms"), not segment(rid, 1, _).
route(rid, "book", nm) :- request(rid, "POST", _), segment(rid, 0, "rooms"), segment(rid, 1, nm),
  segment(rid, 2, "book"), not segment(rid, 3, _).
route(rid, "cancel", nm) :- request(rid, "POST", _), segment(rid, 0, "rooms"), segment(rid, 1, nm),
  segment(rid, 2, "cancel"), not segment(rid, 3, _).
route(rid, "list", "") :- request(rid, "GET", _), segment(rid, 0, "rooms"), not segment(rid, 1, _).
route(rid, "detail", nm) :- request(rid, "GET", _), segment(rid, 0, "rooms"), segment(rid, 1, nm),
  not segment(rid, 2, _).

// POST /rooms
view room_input(rid: int, nm: str, c: int)
room_input(rid, nm, c) :- route(rid, "create", _), form(rid, "name", nm), form(rid, "capacity", cs),
  some(c) = int(cs), c >= 1, c <= 100, length(nm) >= 1, length(nm) <= 30.

add room(nm, c, 0) :- room_input(rid, nm, c), not room(nm, _, _).
response(rid, 201, "text/plain; charset=utf-8", "created") :- route(rid, "create", _), room_input(rid, nm, _), not room(nm, _, _).
response(rid, 409, "text/plain; charset=utf-8", "exists") :- route(rid, "create", _), room_input(rid, nm, _), room(nm, _, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid room") :- route(rid, "create", _), not room_input(rid, _, _).

// POST /rooms/NAME/book
view book_try(rid: int, nm: str, who: str)
book_try(rid, nm, w) :- route(rid, "book", nm), room(nm, _, _), form(rid, "who", w),
  length(w) >= 1, length(w) <= 30.

view book_ok(rid: int, nm: str, w: str, c: int, n: int)
book_ok(rid, nm, w, c, n) :- book_try(rid, nm, w), not booking(nm, w), room(nm, c, n), n < c.

response(rid, 404, "text/plain; charset=utf-8", "no such room") :- route(rid, "book", nm), not room(nm, _, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid name") :- route(rid, "book", nm), room(nm, _, _), not book_try(rid, nm, _).
response(rid, 409, "text/plain; charset=utf-8", "already booked") :- route(rid, "book", nm), room(nm, _, _), book_try(rid, nm, w), booking(nm, w).
response(rid, 409, "text/plain; charset=utf-8", "full") :- route(rid, "book", nm), book_try(rid, nm, w), not booking(nm, w), room(nm, c, n), n >= c.
response(rid, 200, "text/plain; charset=utf-8", "booked " ++ show(n + 1) ++ "/" ++ show(c)) :- route(rid, "book", nm), book_ok(rid, nm, _, c, n).
update room(nm, c, n + 1) :- book_ok(_, nm, _, c, n).
add booking(nm, w) :- book_ok(_, nm, w, _, _).

// POST /rooms/NAME/cancel
view cancel_ok(rid: int, nm: str, w: str, c: int, n: int)
cancel_ok(rid, nm, w, c, n) :- route(rid, "cancel", nm), form(rid, "who", w), booking(nm, w), room(nm, c, n), n >= 1.

response(rid, 404, "text/plain; charset=utf-8", "no such room or booking") :- route(rid, "cancel", nm), not cancel_ok(rid, nm, _, _, _).
response(rid, 200, "text/plain; charset=utf-8", "cancelled " ++ show(n - 1) ++ "/" ++ show(c)) :- route(rid, "cancel", nm), cancel_ok(rid, nm, _, c, n).
update room(nm, c, n - 1) :- cancel_ok(_, nm, _, c, n), not book_try(_, nm, _).
delete booking(nm, w) :- cancel_ok(_, nm, w, _, _).

// GET /rooms
view listing(rid: int, rows: list<(str, str)>)
listing(rid, collect((nm, room_line(nm, n, c)))) :- route(rid, "list", _), room(nm, c, n).

response(rid, 200, "text/plain; charset=utf-8", join(fold rows from nil<str> with (r, acc) => r.1 :: acc)) :- route(rid, "list", _), listing(rid, rows).
response(rid, 200, "text/plain; charset=utf-8", "") :- route(rid, "list", _), not listing(rid, _).

// GET /rooms/NAME
view detail_people(rid: int, nm: str, names: list<str>)
detail_people(rid, nm, collect(who)) :- route(rid, "detail", nm), booking(nm, who).

response(rid, 404, "text/plain; charset=utf-8", "no such room") :- route(rid, "detail", nm), not room(nm, _, _).
response(rid, 200, "text/plain; charset=utf-8", room_line(nm, n, c) ++ each_line(names)) :- route(rid, "detail", nm), detail_people(rid, nm, names), room(nm, c, n).
response(rid, 200, "text/plain; charset=utf-8", room_line(nm, n, c)) :- route(rid, "detail", nm), room(nm, c, n), not detail_people(rid, nm, _).

// Anything else: 405 for another method, otherwise 404.
response(rid, 405, "text/plain; charset=utf-8", "method not allowed") :- request(rid, m, _), m != "GET", m != "POST".

answers request(rid) by response(rid) else response(rid, 404, "text/plain; charset=utf-8", "not found").
