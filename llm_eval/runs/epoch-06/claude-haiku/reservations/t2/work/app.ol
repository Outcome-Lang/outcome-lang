input  request(rid: int, method: str, path: str)
input  segment(rid: int, pos: int, seg: str)
input  form(rid: int, key: str, value: str)
output response(rid: int, status: int, ctype: str, body: str)
key response(rid).

// A room: its capacity and its count of bookings. A booking is a person in a room.
state room(name: str, cap: int, n: int)
key room(name).
keep room.

state booking(name: str, who: str)
key booking(name, who).
keep booking.

always room(name, cap, n) => cap >= 1 && cap <= 100 && n >= 0 && n <= cap.

route POST "/rooms" form(name: str, capacity: int) => new_room.
route GET "/rooms" => list_rooms.
route GET "/rooms/{name: str}" => get_room.
route POST "/rooms/{name: str}/book" form(who: str) => book.
route POST "/rooms/{name: str}/cancel" form(who: str) => cancel.

// POST /rooms
add room(name, cap, 0) :- new_room(rid, name, cap), length(name) >= 1, length(name) <= 30, cap >= 1, cap <= 100, not room(name, _, _).
response(rid, 201, "text/plain; charset=utf-8", "created") :- new_room(rid, name, cap), length(name) >= 1, length(name) <= 30, cap >= 1, cap <= 100, not room(name, _, _).
response(rid, 409, "text/plain; charset=utf-8", "exists") :- new_room(rid, name, cap), length(name) >= 1, length(name) <= 30, cap >= 1, cap <= 100, room(name, _, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid room") :- new_room(rid, name, cap), (length(name) < 1 || length(name) > 30 || cap < 1 || cap > 100).
response(rid, 400, "text/plain; charset=utf-8", "invalid room") :- new_room#bad(rid).

// GET /rooms
view listing(rid: int, rows: list<(str, str)>)
listing(rid, collect((name, line))) :- list_rooms(rid), room(name, cap, n), line = name ++ " " ++ show(n) ++ "/" ++ show(cap) ++ "\n".
response(rid, 200, "text/plain; charset=utf-8", join(fold rows from nil<str> with (r, acc) => r.1 :: acc)) :- list_rooms(rid), listing(rid, rows).
response(rid, 200, "text/plain; charset=utf-8", "") :- list_rooms(rid), not listing(rid, _).

// GET /rooms/NAME
view room_people(rid: int, names: list<str>)
room_people(rid, collect(who)) :- get_room(rid, name), booking(name, who).
response(rid, 200, "text/plain; charset=utf-8", hdr ++ join(fold names from nil<str> with (w, acc) => (w ++ "\n") :: acc)) :- get_room(rid, name), room(name, cap, n), hdr = name ++ " " ++ show(n) ++ "/" ++ show(cap) ++ "\n", room_people(rid, names).
response(rid, 200, "text/plain; charset=utf-8", hdr) :- get_room(rid, name), room(name, cap, n), hdr = name ++ " " ++ show(n) ++ "/" ++ show(cap) ++ "\n", not room_people(rid, _).
response(rid, 404, "text/plain; charset=utf-8", "no such room") :- get_room(rid, name), not room(name, _, _).

// POST /rooms/NAME/book
response(rid, 404, "text/plain; charset=utf-8", "no such room") :- book(rid, name, _), not room(name, _, _).
response(rid, 404, "text/plain; charset=utf-8", "no such room") :- book#bad(rid, name), not room(name, _, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid name") :- book#bad(rid, name), room(name, _, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid name") :- book(rid, name, who), room(name, _, _), (length(who) < 1 || length(who) > 30).
response(rid, 409, "text/plain; charset=utf-8", "already booked") :- book(rid, name, who), length(who) >= 1, length(who) <= 30, room(name, _, _), booking(name, who).
response(rid, (if n < cap then 200 else 409), "text/plain; charset=utf-8", (if n < cap then "booked " ++ show(n + 1) ++ "/" ++ show(cap) else "full")) :- book(rid, name, who), length(who) >= 1, length(who) <= 30, room(name, cap, n), not booking(name, who).
add booking(name, who) :- book(rid, name, who), length(who) >= 1, length(who) <= 30, room(name, cap, n), n < cap, not booking(name, who).
update room(name, cap, n + 1) :- book(rid, name, who), length(who) >= 1, length(who) <= 30, room(name, cap, n), n < cap, not booking(name, who).

// POST /rooms/NAME/cancel
response(rid, 404, "text/plain; charset=utf-8", "no such room") :- cancel(rid, name, _), not room(name, _, _).
response(rid, 404, "text/plain; charset=utf-8", "no such room") :- cancel#bad(rid, name), not room(name, _, _).
response(rid, 404, "text/plain; charset=utf-8", "no such booking") :- cancel#bad(rid, name), room(name, _, _).
response(rid, 404, "text/plain; charset=utf-8", "no such booking") :- cancel(rid, name, who), room(name, _, _), not booking(name, who).
response(rid, (if n >= 1 then 200 else 404), "text/plain; charset=utf-8", (if n >= 1 then "cancelled " ++ show(n - 1) ++ "/" ++ show(cap) else "no such booking")) :- cancel(rid, name, who), room(name, cap, n), booking(name, who).
delete booking(name, who) :- cancel(rid, name, who), booking(name, who).
update room(name, cap, n - 1) :- cancel(rid, name, who), room(name, cap, n), booking(name, who), n >= 1, not book(_, name, _).

// Anything else: 404, or 405 for a method other than GET and POST.
view odd_method(rid: int)
odd_method(rid) :- request(rid, m, _), m != "GET", m != "POST".
response(rid, 404, "text/plain; charset=utf-8", "not found") :- unrouted(rid), not odd_method(rid).
response(rid, 405, "text/plain; charset=utf-8", "method not allowed") :- unrouted(rid), odd_method(rid).
