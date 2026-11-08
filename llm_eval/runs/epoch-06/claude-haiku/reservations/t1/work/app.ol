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

always room(name, cap, n) =>
  len(name) >= 1 && len(name) <= 30 && cap >= 1 && cap <= 100 && n >= 0 && n <= cap.
always booking(name, who) => len(who) >= 1 && len(who) <= 30.

fn room_line(name: str, n: int, cap: int) = name ++ " " ++ show(n) ++ "/" ++ show(cap) ++ "\n".
fn texts(rs: list<(str, str)>) = join(fold rs from nil<str> with (r, acc) => r.1 :: acc).

// Request shapes, read from the path segments (no routes: the segments are explicit).
view req_create(rid: int)
req_create(rid) :- request(rid, "POST", _), segment(rid, 0, "rooms"), not segment(rid, 1, _).
view req_book(rid: int, name: str)
req_book(rid, name) :- request(rid, "POST", _), segment(rid, 0, "rooms"), segment(rid, 1, name), segment(rid, 2, "book"), not segment(rid, 3, _).
view req_cancel(rid: int, name: str)
req_cancel(rid, name) :- request(rid, "POST", _), segment(rid, 0, "rooms"), segment(rid, 1, name), segment(rid, 2, "cancel"), not segment(rid, 3, _).
view req_list(rid: int)
req_list(rid) :- request(rid, "GET", _), segment(rid, 0, "rooms"), not segment(rid, 1, _).
view req_detail(rid: int, name: str)
req_detail(rid, name) :- request(rid, "GET", _), segment(rid, 0, "rooms"), segment(rid, 1, name), not segment(rid, 2, _).

// POST /rooms
view create_in(rid: int, name: str, cap: int)
create_in(rid, name, cap) :- req_create(rid), form(rid, "name", name), form(rid, "capacity", c), some(cap) = int(c),
  len(name) >= 1, len(name) <= 30, cap >= 1, cap <= 100.

add room(name, cap, 0) :- create_in(rid, name, cap), not room(name, _, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid room") :- req_create(rid), not create_in(rid, _, _).
response(rid, 409, "text/plain; charset=utf-8", "exists") :- create_in(rid, name, _), room(name, _, _).
response(rid, 201, "text/plain; charset=utf-8", "created") :- create_in(rid, name, _), not room(name, _, _).

// POST /rooms/NAME/book
view book_in(rid: int, name: str, who: str)
book_in(rid, name, who) :- req_book(rid, name), form(rid, "who", who), len(who) >= 1, len(who) <= 30.
view bk_ok(rid: int, name: str, who: str, cap: int, n: int)
bk_ok(rid, name, who, cap, n) :- book_in(rid, name, who), room(name, cap, n), not booking(name, who), n < cap.

response(rid, 404, "text/plain; charset=utf-8", "no such room") :- req_book(rid, name), not room(name, _, _), not create_in(rid, _, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid name") :- req_book(rid, name), room(name, _, _), not form(rid, "who", _), not create_in(rid, _, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid name") :- req_book(rid, name), room(name, _, _), form(rid, "who", who), len(who) == 0, not create_in(rid, _, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid name") :- req_book(rid, name), room(name, _, _), form(rid, "who", who), len(who) > 30, not create_in(rid, _, _).
response(rid, 409, "text/plain; charset=utf-8", "already booked") :- req_book(rid, name), form(rid, "who", who), len(who) >= 1, len(who) <= 30, room(name, _, _), booking(name, who), not create_in(rid, _, _).
response(rid, 409, "text/plain; charset=utf-8", "full") :- req_book(rid, name), form(rid, "who", who), len(who) >= 1, len(who) <= 30, room(name, cap, n), not booking(name, who), n >= cap, not create_in(rid, _, _).
response(rid, 200, "text/plain; charset=utf-8", "booked " ++ show(n + 1) ++ "/" ++ show(cap)) :- req_book(rid, name), form(rid, "who", who), len(who) >= 1, len(who) <= 30, room(name, cap, n), not booking(name, who), n < cap, not create_in(rid, _, _).
add booking(name, who) :- bk_ok(_, name, who, _, _).
update room(name, cap, n + 1) :- bk_ok(_, name, _, cap, n).

// POST /rooms/NAME/cancel
view cx_ok(rid: int, name: str, who: str, cap: int, n: int)
cx_ok(rid, name, who, cap, n) :- req_cancel(rid, name), form(rid, "who", who), room(name, cap, n), booking(name, who), n >= 1.

response(rid, 404, "text/plain; charset=utf-8", "no such booking") :- req_cancel(rid, name), not room(name, _, _), not create_in(rid, _, _).
response(rid, 404, "text/plain; charset=utf-8", "no such booking") :- req_cancel(rid, name), room(name, _, _), not form(rid, "who", _), not create_in(rid, _, _).
response(rid, 404, "text/plain; charset=utf-8", "no such booking") :- req_cancel(rid, name), form(rid, "who", who), room(name, _, _), not booking(name, who), not create_in(rid, _, _).
response(rid, 404, "text/plain; charset=utf-8", "no such booking") :- req_cancel(rid, name), form(rid, "who", who), room(name, _, 0), booking(name, who), not create_in(rid, _, _).
response(rid, 200, "text/plain; charset=utf-8", "cancelled " ++ show(n - 1) ++ "/" ++ show(cap)) :- req_cancel(rid, name), form(rid, "who", who), room(name, cap, n), booking(name, who), n >= 1, not create_in(rid, _, _).
delete booking(name, who) :- cx_ok(_, name, who, _, _).
update room(name, cap, n - 1) :- cx_ok(_, name, _, cap, n), not bk_ok(_, name, _, _, _).

// GET /rooms
view listing(rid: int, rs: list<(str, str)>)
listing(rid, collect((name, room_line(name, n, cap)))) :- req_list(rid), room(name, cap, n).
response(rid, 200, "text/plain; charset=utf-8", texts(rs)) :- req_list(rid), listing(rid, rs), not create_in(rid, _, _).
response(rid, 200, "text/plain; charset=utf-8", "") :- req_list(rid), not listing(rid, _), not create_in(rid, _, _).

// GET /rooms/NAME
view det(rid: int, name: str, cap: int, n: int)
det(rid, name, cap, n) :- req_detail(rid, name), room(name, cap, n).
view members(rid: int, ps: list<str>)
members(rid, collect(who ++ "\n")) :- det(rid, name, _, _), booking(name, who).
response(rid, 200, "text/plain; charset=utf-8", room_line(name, n, cap) ++ join(ps)) :- req_detail(rid, name), det(rid, name, cap, n), members(rid, ps), not create_in(rid, _, _).
response(rid, 200, "text/plain; charset=utf-8", room_line(name, n, cap)) :- req_detail(rid, name), det(rid, name, cap, n), not members(rid, _), not create_in(rid, _, _).
response(rid, 404, "text/plain; charset=utf-8", "no such room") :- req_detail(rid, name), not room(name, _, _), not create_in(rid, _, _).

// Any other method: 405.
response(rid, 405, "text/plain; charset=utf-8", "method not allowed") :- request(rid, m, _), m != "GET", m != "POST", not create_in(rid, _, _).
