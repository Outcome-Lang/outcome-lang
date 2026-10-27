input  request(rid: int, method: str, path: str)
input  segment(rid: int, pos: int, seg: str)
input  form(rid: int, key: str, value: str)
output response(rid: int, status: int, ctype: str, body: str)
key response(rid).

state room(name: str, cap: int, n: int)
key room(name).
keep room.
always room(name, cap, n) => cap >= 1 && cap <= 100 && n >= 0 && n <= cap.

state booking(name: str, who: str)
key booking(name, who).
keep booking.

route POST "/rooms" form(name: str, capacity: int) => create.
route GET "/rooms" => list_rooms.
route GET "/rooms/{name: str}" => show_room.
route POST "/rooms/{name: str}/book" form(who: str) => book.
route POST "/rooms/{name: str}/cancel" form(who: str) => cancel.

fn rows_text(rs: list<(str, str)>) = fold rs from "" with (r, acc) => r.1 ++ acc.
fn people_text(ws: list<str>) = fold ws from "" with (w, acc) => w ++ "\n" ++ acc.
fn line_of(name: str, n: int, cap: int) = name ++ " " ++ show(n) ++ "/" ++ show(cap) ++ "\n".

// POST /rooms
add room(name, cap, 0) :- create(rid, name, cap), length(name) >= 1, length(name) <= 30, cap >= 1, cap <= 100, not room(name, _, _), not create#bad(rid).
response(rid, 201, "text/plain; charset=utf-8", "created") :- create(rid, name, cap), length(name) >= 1, length(name) <= 30, cap >= 1, cap <= 100, not room(name, _, _), not create#bad(rid).
response(rid, 409, "text/plain; charset=utf-8", "exists") :- create(rid, name, cap), length(name) >= 1, length(name) <= 30, cap >= 1, cap <= 100, room(name, _, _), not create#bad(rid).
response(rid, 400, "text/plain; charset=utf-8", "invalid room") :- create#bad(rid).
response(rid, 400, "text/plain; charset=utf-8", "invalid room") :- create(rid, name, _), length(name) < 1.
response(rid, 400, "text/plain; charset=utf-8", "invalid room") :- create(rid, name, _), length(name) > 30.
response(rid, 400, "text/plain; charset=utf-8", "invalid room") :- create(rid, _, cap), cap < 1.
response(rid, 400, "text/plain; charset=utf-8", "invalid room") :- create(rid, _, cap), cap > 100.

// GET /rooms
view listing(rid: int, rows: list<(str, str)>)
listing(rid, collect((name, line_of(name, n, cap)))) :- list_rooms(rid), room(name, cap, n).
response(rid, 200, "text/plain; charset=utf-8", rows_text(rs)) :- list_rooms(rid), listing(rid, rs).
response(rid, 200, "text/plain; charset=utf-8", "") :- list_rooms(rid), not listing(rid, _).

// GET /rooms/NAME
view roster(rid: int, ws: list<str>)
roster(rid, collect(who)) :- show_room(rid, name), booking(name, who).
response(rid, 404, "text/plain; charset=utf-8", "no such room") :- show_room(rid, name), not room(name, _, _).
response(rid, 200, "text/plain; charset=utf-8", line_of(name, n, cap) ++ people_text(ws)) :- show_room(rid, name), room(name, cap, n), roster(rid, ws).
response(rid, 200, "text/plain; charset=utf-8", line_of(name, n, cap)) :- show_room(rid, name), room(name, cap, n), not roster(rid, _).

// POST /rooms/NAME/book
update room(name, cap, n + 1) :- book(rid, name, who), room(name, cap, n), n < cap, not booking(name, who), length(who) >= 1, length(who) <= 30.
add booking(name, who) :- book(rid, name, who), room(name, cap, n), n < cap, not booking(name, who), length(who) >= 1, length(who) <= 30.
response(rid, 404, "text/plain; charset=utf-8", "no such room") :- book(rid, name, _), not room(name, _, _).
response(rid, 404, "text/plain; charset=utf-8", "no such room") :- book#bad(rid, name), not room(name, _, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid name") :- book#bad(rid, name), room(name, _, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid name") :- book(rid, name, who), room(name, _, _), length(who) < 1.
response(rid, 400, "text/plain; charset=utf-8", "invalid name") :- book(rid, name, who), room(name, _, _), length(who) > 30.
response(rid, 409, "text/plain; charset=utf-8", "already booked") :- book(rid, name, who), room(name, _, _), booking(name, who), length(who) >= 1, length(who) <= 30.
response(rid, 409, "text/plain; charset=utf-8", "full") :- book(rid, name, who), room(name, cap, n), n >= cap, not booking(name, who), length(who) >= 1, length(who) <= 30.
response(rid, 200, "text/plain; charset=utf-8", "booked " ++ show(n + 1) ++ "/" ++ show(cap)) :- book(rid, name, who), room(name, cap, n), n < cap, not booking(name, who), length(who) >= 1, length(who) <= 30.

// POST /rooms/NAME/cancel
update room(name, cap, n - 1) :- cancel(_, name, who), room(name, cap, n), booking(name, who), n >= 1, not book(_, name, _).
delete booking(name, who) :- cancel(_, name, who), booking(name, who).
response(rid, 404, "text/plain; charset=utf-8", "no such room") :- cancel(rid, name, _), not room(name, _, _).
response(rid, 404, "text/plain; charset=utf-8", "no such room") :- cancel#bad(rid, name), not room(name, _, _).
response(rid, 404, "text/plain; charset=utf-8", "no such booking") :- cancel(rid, name, who), room(name, _, _), not booking(name, who).
response(rid, 404, "text/plain; charset=utf-8", "no such booking") :- cancel#bad(rid, name), room(name, _, _).
response(rid, 200, "text/plain; charset=utf-8", "cancelled " ++ show(n - 1) ++ "/" ++ show(cap)) :- cancel(rid, name, who), room(name, cap, n), booking(name, who), n >= 1.
response(rid, 500, "text/plain; charset=utf-8", "inconsistent") :- cancel(rid, name, who), room(name, cap, n), booking(name, who), n < 1.

// anything else
view odd_method(rid: int)
odd_method(rid) :- request(rid, m, _), m != "GET", m != "POST".
response(rid, 404, "text/plain; charset=utf-8", "not found") :- unrouted(rid), not odd_method(rid).
response(rid, 405, "text/plain; charset=utf-8", "method not allowed") :- unrouted(rid), odd_method(rid).
