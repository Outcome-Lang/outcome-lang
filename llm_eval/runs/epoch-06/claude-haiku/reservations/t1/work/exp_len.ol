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

always room(name, cap, n) =>
  length(name) >= 1 && length(name) <= 30 && cap >= 1 && cap <= 100 && n >= 0 && n <= cap.
always booking(name, who) => length(who) >= 1 && length(who) <= 30.

// Routes without form decoding: the fields are read from form facts by rules,
// so every reply rule reads the route's view directly.
route POST "/rooms" => create.
route POST "/rooms/{name: str}/book" => book.
route POST "/rooms/{name: str}/cancel" => cancel.
route GET "/rooms" => all_rooms.
route GET "/rooms/{name: str}" => detail.

fn room_line(name: str, n: int, cap: int) = name ++ " " ++ show(n) ++ "/" ++ show(cap) ++ "\n".
fn texts(rs: list<(str, str)>) = join(fold rs from nil<str> with (r, acc) => r.1 :: acc).

// POST /rooms
view create_in(rid: int, name: str, cap: int)
create_in(rid, name, cap) :- create(rid), form(rid, "name", name), form(rid, "capacity", c), some(cap) = int(c),
  length(name) >= 1, length(name) <= 30, cap >= 1, cap <= 100.

add room(name, cap, 0) :- create_in(rid, name, cap), not room(name, _, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid room") :- create(rid), not create_in(rid, _, _).
response(rid, 409, "text/plain; charset=utf-8", "exists") :- create_in(rid, name, _), room(name, _, _).
response(rid, 201, "text/plain; charset=utf-8", "created") :- create_in(rid, name, _), not room(name, _, _).

// POST /rooms/NAME/book
view book_in(rid: int, name: str, who: str)
book_in(rid, name, who) :- book(rid, name), form(rid, "who", who), length(who) >= 1, length(who) <= 30.
view bk_ok(rid: int, name: str, who: str, cap: int, n: int)
bk_ok(rid, name, who, cap, n) :- book_in(rid, name, who), room(name, cap, n), not booking(name, who), n < cap.

response(rid, 404, "text/plain; charset=utf-8", "no such room") :- book(rid, name), not room(name, _, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid name") :- book(rid, name), room(name, _, _), not book_in(rid, _, _).
response(rid, 409, "text/plain; charset=utf-8", "already booked") :- book_in(rid, name, who), room(name, _, _), booking(name, who).
response(rid, 409, "text/plain; charset=utf-8", "full") :- book_in(rid, name, who), room(name, cap, n), not booking(name, who), n >= cap.
response(rid, 200, "text/plain; charset=utf-8", "booked " ++ show(n + 1) ++ "/" ++ show(cap)) :- bk_ok(rid, _, _, cap, n).
add booking(name, who) :- bk_ok(_, name, who, _, _).
update room(name, cap, n + 1) :- bk_ok(_, name, _, cap, n).

// POST /rooms/NAME/cancel
view cx_ok(rid: int, name: str, who: str, cap: int, n: int)
cx_ok(rid, name, who, cap, n) :- cancel(rid, name), form(rid, "who", who), room(name, cap, n), booking(name, who), n >= 1.

response(rid, 404, "text/plain; charset=utf-8", "no such booking") :- cancel(rid, _), not cx_ok(rid, _, _, _, _).
response(rid, 200, "text/plain; charset=utf-8", "cancelled " ++ show(n - 1) ++ "/" ++ show(cap)) :- cx_ok(rid, _, _, cap, n).
delete booking(name, who) :- cx_ok(_, name, who, _, _).
update room(name, cap, n - 1) :- cx_ok(_, name, _, cap, n), not bk_ok(_, name, _, _, _).

// GET /rooms
view listing(rid: int, rs: list<(str, str)>)
listing(rid, collect((name, room_line(name, n, cap)))) :- all_rooms(rid), room(name, cap, n).
response(rid, 200, "text/plain; charset=utf-8", texts(rs)) :- all_rooms(rid), listing(rid, rs).
response(rid, 200, "text/plain; charset=utf-8", "") :- all_rooms(rid), not listing(rid, _).

// GET /rooms/NAME
view det(rid: int, name: str, cap: int, n: int)
det(rid, name, cap, n) :- detail(rid, name), room(name, cap, n).
view members(rid: int, ps: list<str>)
members(rid, collect(who ++ "\n")) :- det(rid, name, _, _), booking(name, who).
response(rid, 200, "text/plain; charset=utf-8", room_line(name, n, cap) ++ join(ps)) :- det(rid, name, cap, n), members(rid, ps).
response(rid, 200, "text/plain; charset=utf-8", room_line(name, n, cap)) :- det(rid, name, cap, n), not members(rid, _).
response(rid, 404, "text/plain; charset=utf-8", "no such room") :- detail(rid, name), not room(name, _, _).

// Anything else
view odd_method(rid: int)
odd_method(rid) :- request(rid, m, _), m != "GET", m != "POST".
response(rid, 404, "text/plain; charset=utf-8", "not found") :- unrouted(rid), not odd_method(rid).
response(rid, 405, "text/plain; charset=utf-8", "method not allowed") :- unrouted(rid), odd_method(rid).
