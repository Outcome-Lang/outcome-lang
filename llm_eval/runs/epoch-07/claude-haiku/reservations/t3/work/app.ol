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

route POST "/rooms" form(name: str, capacity: int) => new_room.
route POST "/rooms/{name: str}/book" form(who: str) => book.
route POST "/rooms/{name: str}/cancel" form(who: str) => cancel.
route GET "/rooms" => all_rooms.
route GET "/rooms/{name: str}" => detail.

fn heading(name: str, cap: int, n: int) = name ++ " " ++ show(n) ++ "/" ++ show(cap) ++ "\n".
fn people_text(ws: list<str>) = join(fold ws from nil<str> with (w, acc) => (w ++ "\n") :: acc).
fn lines_of(rs: list<(str, str)>) = join(fold rs from nil<str> with (r, acc) => r.1 :: acc).

// POST /rooms
add room(name, cap, 0) :- new_room(_, name, cap), length(name) >= 1, length(name) <= 30, cap >= 1, cap <= 100, not room(name, _, _).
response(rid, 201, "text/plain; charset=utf-8", "created") :- new_room(rid, name, cap), length(name) >= 1, length(name) <= 30, cap >= 1, cap <= 100, not room(name, _, _).
response(rid, 409, "text/plain; charset=utf-8", "exists") :- new_room(rid, name, cap), length(name) >= 1, length(name) <= 30, cap >= 1, cap <= 100, room(name, _, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid room") :- new_room#bad(rid).
response(rid, 400, "text/plain; charset=utf-8", "invalid room") :- new_room(rid, name, _), length(name) < 1.
response(rid, 400, "text/plain; charset=utf-8", "invalid room") :- new_room(rid, name, _), length(name) > 30.
response(rid, 400, "text/plain; charset=utf-8", "invalid room") :- new_room(rid, _, cap), cap < 1.
response(rid, 400, "text/plain; charset=utf-8", "invalid room") :- new_room(rid, _, cap), cap > 100.

// POST /rooms/NAME/book
add booking(name, who) :- book(rid, name, who), length(who) >= 1, length(who) <= 30, room(name, cap, n), n < cap, not booking(name, who).
update room(name, cap, n + 1) :- book(rid, name, who), length(who) >= 1, length(who) <= 30, room(name, cap, n), n < cap, not booking(name, who).
response(rid, 404, "text/plain; charset=utf-8", "no such room") :- book(rid, name, _), not room(name, _, _).
response(rid, 404, "text/plain; charset=utf-8", "no such room") :- book#bad(rid, name), not room(name, _, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid name") :- book#bad(rid, name), room(name, _, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid name") :- book(rid, name, who), length(who) < 1, room(name, _, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid name") :- book(rid, name, who), length(who) > 30, room(name, _, _).
response(rid, 409, "text/plain; charset=utf-8", "already booked") :- book(rid, name, who), length(who) >= 1, length(who) <= 30, room(name, _, _), booking(name, who).
response(rid, 409, "text/plain; charset=utf-8", "full") :- book(rid, name, who), length(who) >= 1, length(who) <= 30, room(name, cap, n), n >= cap, not booking(name, who).
response(rid, 200, "text/plain; charset=utf-8", "booked " ++ show(n + 1) ++ "/" ++ show(cap)) :- book(rid, name, who), length(who) >= 1, length(who) <= 30, room(name, cap, n), n < cap, not booking(name, who).

// POST /rooms/NAME/cancel
delete booking(name, who) :- cancel(rid, name, who), booking(name, who).
update room(name, cap, if n >= 1 then n - 1 else 0) :- cancel(rid, name, who), booking(name, who), room(name, cap, n), not book(_, name, _).
response(rid, 404, "text/plain; charset=utf-8", "no such room") :- cancel(rid, name, _), not room(name, _, _).
response(rid, 404, "text/plain; charset=utf-8", "no such booking") :- cancel(rid, name, who), room(name, _, _), not booking(name, who).
response(rid, 200, "text/plain; charset=utf-8", "cancelled " ++ show(n - 1) ++ "/" ++ show(cap)) :- cancel(rid, name, who), room(name, cap, n), booking(name, who).
response(rid, 404, "text/plain; charset=utf-8", "no such room") :- cancel#bad(rid, name), not room(name, _, _).
response(rid, 404, "text/plain; charset=utf-8", "no such booking") :- cancel#bad(rid, name), room(name, _, _).

// GET /rooms
view listing(rid: int, rows: list<(str, str)>)
listing(rid, collect((name, name ++ " " ++ show(n) ++ "/" ++ show(cap) ++ "\n"))) :- all_rooms(rid), room(name, cap, n).
response(rid, 200, "text/plain; charset=utf-8", lines_of(rs)) :- listing(rid, rs), all_rooms(rid).
response(rid, 200, "text/plain; charset=utf-8", "") :- all_rooms(rid), not listing(rid, _).

// GET /rooms/NAME
view people(rid: int, name: str, whos: list<str>)
people(rid, name, collect(who)) :- detail(rid, name), booking(name, who).
response(rid, 200, "text/plain; charset=utf-8", heading(name, cap, n) ++ people_text(ws)) :- detail(rid, name), room(name, cap, n), people(rid, name, ws).
response(rid, 200, "text/plain; charset=utf-8", heading(name, cap, n)) :- detail(rid, name), room(name, cap, n), not people(rid, name, _).
response(rid, 404, "text/plain; charset=utf-8", "no such room") :- detail(rid, name), not room(name, _, _).

// anything else
view odd_method(rid: int)
odd_method(rid) :- request(rid, m, _), m != "GET", m != "POST".
response(rid, 404, "text/plain; charset=utf-8", "not found") :- unrouted(rid), not odd_method(rid).
response(rid, 405, "text/plain; charset=utf-8", "method not allowed") :- unrouted(rid), odd_method(rid).
