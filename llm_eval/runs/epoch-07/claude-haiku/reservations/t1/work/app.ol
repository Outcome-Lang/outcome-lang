input request(rid: int, method: str, path: str)
input segment(rid: int, pos: int, seg: str)
input form(rid: int, key: str, value: str)
output response(rid: int, status: int, ctype: str, body: str)
key response(rid).

refine Cap = int where value >= 1 && value <= 100.
refine Who = str where length(value) >= 1 && length(value) <= 30.

state room(name: str, cap: int, n: int)
key room(name).
keep room.
always room(name, cap, n) => cap >= 1 && cap <= 100 && n >= 0 && n <= cap.

state booking(name: str, who: Who)
key booking(name, who).
keep booking.

route POST "/rooms" form(name: str, capacity: Cap) => make.
route GET "/rooms" => all_rooms.
route GET "/rooms/{name: str}" => one_room.
route POST "/rooms/{name: str}/book" form(who: Who) => book.
route POST "/rooms/{name: str}/cancel" form(who: Who) => unbook.

// POST /rooms
add room(name, cap.value, 0) :- make(_, name, cap), length(name) >= 1, length(name) <= 30, not room(name, _, _).
response(rid, 201, "text/plain; charset=utf-8", "created") :- make(rid, name, _), length(name) >= 1, length(name) <= 30, not room(name, _, _).
response(rid, 409, "text/plain; charset=utf-8", "exists") :- make(rid, name, _), length(name) >= 1, length(name) <= 30, room(name, _, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid room") :- make(rid, name, _), length(name) < 1.
response(rid, 400, "text/plain; charset=utf-8", "invalid room") :- make(rid, name, _), length(name) > 30.
response(rid, 400, "text/plain; charset=utf-8", "invalid room") :- make#bad(rid).

// GET /rooms
view listing(rid: int, rows: list<(str, str)>)
listing(rid, collect((name, name ++ " " ++ show(n) ++ "/" ++ show(cap) ++ "\n"))) :- all_rooms(rid), room(name, cap, n).
response(rid, 200, "text/plain; charset=utf-8", join(fold rows from nil<str> with (r, acc) => r.1 :: acc)) :- all_rooms(rid), listing(rid, rows).
response(rid, 200, "text/plain; charset=utf-8", "") :- all_rooms(rid), not listing(rid, _).

// GET /rooms/NAME
view members(rid: int, rows: list<str>)
members(rid, collect(who.value ++ "\n")) :- one_room(rid, name), booking(name, who).
response(rid, 200, "text/plain; charset=utf-8", name ++ " " ++ show(n) ++ "/" ++ show(cap) ++ "\n" ++ join(fold rows from nil<str> with (w, acc) => w :: acc)) :- one_room(rid, name), room(name, cap, n), members(rid, rows).
response(rid, 200, "text/plain; charset=utf-8", name ++ " " ++ show(n) ++ "/" ++ show(cap) ++ "\n") :- one_room(rid, name), room(name, cap, n), not members(rid, _).
response(rid, 404, "text/plain; charset=utf-8", "no such room") :- one_room(rid, name), not room(name, _, _).

// POST /rooms/NAME/book
add booking(name, who) :- book(_, name, who), room(name, cap, n), n < cap, not booking(name, who).
update room(name, cap, n + 1) :- book(_, name, who), room(name, cap, n), n < cap, not booking(name, who).
response(rid, 404, "text/plain; charset=utf-8", "no such room") :- book(rid, name, _), not room(name, _, _).
response(rid, 404, "text/plain; charset=utf-8", "no such room") :- book#bad(rid, name), not room(name, _, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid name") :- book#bad(rid, name), room(name, _, _).
response(rid, 409, "text/plain; charset=utf-8", "already booked") :- book(rid, name, who), room(name, _, _), booking(name, who).
response(rid, 409, "text/plain; charset=utf-8", "full") :- book(rid, name, who), room(name, cap, n), n >= cap, not booking(name, who).
response(rid, 200, "text/plain; charset=utf-8", "booked " ++ show(n + 1) ++ "/" ++ show(cap)) :- book(rid, name, who), room(name, cap, n), n < cap, not booking(name, who).

// POST /rooms/NAME/cancel
delete booking(name, who) :- unbook(_, name, who), booking(name, who).
update room(name, cap, n - 1) :- unbook(_, name, who), room(name, cap, n), booking(name, who), n > 0, not book(_, name, _).
response(rid, 404, "text/plain; charset=utf-8", "no such room") :- unbook(rid, name, _), not room(name, _, _).
response(rid, 404, "text/plain; charset=utf-8", "no such booking") :- unbook(rid, name, who), room(name, _, _), not booking(name, who).
response(rid, 200, "text/plain; charset=utf-8", "cancelled " ++ show(n - 1) ++ "/" ++ show(cap)) :- unbook(rid, name, who), room(name, cap, n), booking(name, who).
response(rid, 404, "text/plain; charset=utf-8", "no such room") :- unbook#bad(rid, name), not room(name, _, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid name") :- unbook#bad(rid, name), room(name, _, _).

// Anything else: 404, or 405 for a method no route uses.
view odd_method(rid: int)
odd_method(rid) :- request(rid, m, _), m != "GET", m != "POST".
response(rid, 404, "text/plain; charset=utf-8", "not found") :- unrouted(rid), not odd_method(rid).
response(rid, 405, "text/plain; charset=utf-8", "method not allowed") :- unrouted(rid), odd_method(rid).
