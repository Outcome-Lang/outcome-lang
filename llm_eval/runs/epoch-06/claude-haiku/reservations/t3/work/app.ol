input  request(rid: int, method: str, path: str)
input  segment(rid: int, pos: int, seg: str)
input  form(rid: int, key: str, value: str)
output response(rid: int, status: int, ctype: str, body: str)
key response(rid).

state room(name: str, cap: int, n: int)
key room(name).
keep room.

state booking(room: str, who: str)
key booking(room, who).
keep booking.

always room(name, cap, n) => cap >= 1 && cap <= 100 && n >= 0 && n <= cap.

route POST "/rooms" form(name: str, capacity: int) => make_room.
route POST "/rooms/{name: str}/book" form(who: str) => book.
route POST "/rooms/{name: str}/cancel" form(who: str) => cancel.
route GET "/rooms" => list_rooms.
route GET "/rooms/{name: str}" => show_room.

// POST /rooms
add room(name, cap, 0) :- make_room(rid, name, cap), length(name) >= 1, length(name) <= 30, cap >= 1, cap <= 100, not room(name, _, _).
response(rid, 201, "text/plain; charset=utf-8", "created") :- make_room(rid, name, cap), length(name) >= 1, length(name) <= 30, cap >= 1, cap <= 100, not room(name, _, _), not cancel(rid, _, _).
response(rid, 409, "text/plain; charset=utf-8", "exists") :- make_room(rid, name, cap), length(name) >= 1, length(name) <= 30, cap >= 1, cap <= 100, room(name, _, _), not cancel(rid, _, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid room") :- make_room(rid, name, _), length(name) < 1, not cancel(rid, _, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid room") :- make_room(rid, name, _), length(name) > 30, not cancel(rid, _, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid room") :- make_room(rid, _, cap), cap < 1, not cancel(rid, _, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid room") :- make_room(rid, _, cap), cap > 100, not cancel(rid, _, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid room") :- make_room#bad(rid), not cancel(rid, _, _).

// POST /rooms/NAME/book
view bookreq(rid: int, name: str, who: str)
bookreq(rid, name, who) :- book(rid, name, who), length(who) >= 1, length(who) <= 30.
add booking(name, who) :- bookreq(_, name, who), room(name, cap, n), n < cap, not booking(name, who).
update room(name, cap, n + 1) :- bookreq(_, name, who), room(name, cap, n), n < cap, not booking(name, who).
response(rid, 404, "text/plain; charset=utf-8", "no such room") :- book(rid, name, who), not room(name, _, _), not booking(name, who), not cancel(rid, _, _), not cancel#bad(rid, _).
response(rid, 404, "text/plain; charset=utf-8", "no such room") :- book#bad(rid, name), not room(name, _, _), not cancel(rid, _, _), not cancel#bad(rid, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid name") :- book#bad(rid, name), room(name, _, _), not cancel(rid, _, _), not cancel#bad(rid, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid name") :- book(rid, name, who), room(name, _, _), not booking(name, who), length(who) < 1, not cancel(rid, _, _), not cancel#bad(rid, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid name") :- book(rid, name, who), room(name, _, _), not booking(name, who), length(who) > 30, not cancel(rid, _, _), not cancel#bad(rid, _).
response(rid, 409, "text/plain; charset=utf-8", "already booked") :- book(rid, name, who), booking(name, who), not cancel(rid, _, _), not cancel#bad(rid, _).
response(rid, (if n < cap then 200 else 409), "text/plain; charset=utf-8", (if n < cap then "booked " ++ show(n + 1) ++ "/" ++ show(cap) else "full")) :- book(rid, name, who), room(name, cap, n), not booking(name, who), length(who) >= 1, length(who) <= 30, not cancel(rid, _, _), not cancel#bad(rid, _).

// POST /rooms/NAME/cancel
view cfound(rid: int, cap: int, n: int)
cfound(rid, cap, n) :- cancel(rid, name, who), room(name, cap, n), booking(name, who), n >= 1.
delete booking(name, who) :- cancel(_, name, who), booking(name, who), room(name, _, _).
update room(name, cap, n - 1) :- cancel(_, name, who), room(name, cap, n), booking(name, who), n >= 1, not bookreq(_, name, _).
response(rid, 200, "text/plain; charset=utf-8", "cancelled " ++ show(n - 1) ++ "/" ++ show(cap)) :- cfound(rid, cap, n), cancel(rid, name, who), not cancel#bad(rid, _).
response(rid, 404, "text/plain; charset=utf-8", "no such booking") :- cancel(rid, name, who), not cfound(rid, _, _).
response(rid, 404, "text/plain; charset=utf-8", "no such booking") :- cancel#bad(rid, _).

// GET /rooms
view listing(rid: int, rows: list<(str, str)>)
listing(rid, collect((name, name ++ " " ++ show(n) ++ "/" ++ show(cap) ++ "\n"))) :- list_rooms(rid), room(name, cap, n).
response(rid, 200, "text/plain; charset=utf-8", join(fold rows from nil<str> with (r, acc) => r.1 :: acc)) :- list_rooms(rid), listing(rid, rows), not cancel(rid, _, _), not cancel#bad(rid, _).
response(rid, 200, "text/plain; charset=utf-8", "") :- list_rooms(rid), not listing(rid, _), not cancel(rid, _, _), not cancel#bad(rid, _).

// GET /rooms/NAME
view roster(rid: int, ws: list<str>)
roster(rid, collect(w)) :- show_room(rid, name), booking(name, w).
response(rid, 404, "text/plain; charset=utf-8", "no such room") :- show_room(rid, name), not room(name, _, _), not cancel(rid, _, _), not cancel#bad(rid, _).
response(rid, 200, "text/plain; charset=utf-8", name ++ " " ++ show(n) ++ "/" ++ show(cap) ++ "\n" ++ join(fold ws from nil<str> with (w, acc) => (w ++ "\n") :: acc)) :- show_room(rid, name), room(name, cap, n), roster(rid, ws), not cancel(rid, _, _), not cancel#bad(rid, _).
response(rid, 200, "text/plain; charset=utf-8", name ++ " " ++ show(n) ++ "/" ++ show(cap) ++ "\n") :- show_room(rid, name), room(name, cap, n), not roster(rid, _), not cancel(rid, _, _), not cancel#bad(rid, _).

// anything else
view odd_method(rid: int)
odd_method(rid) :- request(rid, m, _), m != "GET", m != "POST".
response(rid, 404, "text/plain; charset=utf-8", "not found") :- unrouted(rid), not odd_method(rid), not cancel(rid, _, _), not cancel#bad(rid, _).
response(rid, 405, "text/plain; charset=utf-8", "method not allowed") :- unrouted(rid), odd_method(rid), not cancel(rid, _, _), not cancel#bad(rid, _).
