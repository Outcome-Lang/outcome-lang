input  request(rid: int, method: str, path: str)
input  segment(rid: int, pos: int, seg: str)
input  form(rid: int, key: str, value: str)
output response(rid: int, status: int, ctype: str, body: str)
key response(rid).

refine Name = str where length(value) >= 1 && length(value) <= 30.
refine Cap = int where value >= 1 && value <= 100.

state room(name: Name, cap: int, n: int)
key room(name).
keep room.

state booking(name: Name, who: str)
key booking(name, who).
keep booking.
always booking(name, who) => length(who) >= 1 && length(who) <= 30.
always room(name, cap, n) => cap >= 1 && cap <= 100 && n >= 0 && n <= cap.

route POST "/rooms" form(name: Name, capacity: Cap) => create_room.
route GET "/rooms" => list_rooms.
route GET "/rooms/{name: Name}" => show_room.
route POST "/rooms/{name: Name}/book" => book.
route POST "/rooms/{name: Name}/cancel" => cancel.

// What each route's views say of the request they decode.
always create_room(rid, name, cap) => request(rid, "POST", _) && segment(rid, 0, "rooms").
always list_rooms(rid) => request(rid, "GET", _) && segment(rid, 0, "rooms").
always show_room(rid, name) => request(rid, "GET", _) && segment(rid, 0, "rooms").
always book(rid, name) => request(rid, "POST", _) && segment(rid, 0, "rooms") && segment(rid, 2, "book").
always cancel(rid, name) => request(rid, "POST", _) && segment(rid, 0, "rooms") && segment(rid, 2, "cancel").

// Views keyed by the request's rid, so the replies below are decided per request.

// POST /rooms: the name is taken.
view taken(rid: int)
taken(rid) :- create_room(rid, name, _), room(name, _, _).
key taken(rid).

// POST /rooms/NAME/book: the room, the who field, and whether the who already has a booking.
view bk(rid: int, cap: int, n: int)
bk(rid, cap, n) :- book(rid, name), room(name, cap, n).
key bk(rid).

view wok(rid: int)
wok(rid) :- form(rid, "who", w), length(w) >= 1, length(w) <= 30.
key wok(rid).

view bdup(rid: int)
bdup(rid) :- bk(rid, _, _), book(rid, name), form(rid, "who", w), booking(name, w).
always bdup(rid) => bk(rid, _, _).
always bk(rid, cap, n) => book(rid, _).
always taken(rid) => create_room(rid, _, _).
key bdup(rid).

// The room is full: its count has reached its capacity.
view bfull(rid: int)
bfull(rid) :- bk(rid, cap, n), n >= cap.
always bfull(rid) => bk(rid, _, _).
key bfull(rid).

// POST /rooms/NAME/cancel: the room, and a booking of the who in it.
view cr(rid: int, name: Name, cap: int, n: int)
cr(rid, name, cap, n) :- cancel(rid, name), room(name, cap, n).
always cr(rid, name, cap, n) => cancel(rid, name).
key cr(rid).

view cb(rid: int, cap: int, n: int)
cb(rid, cap, n) :- cr(rid, name, cap, n), form(rid, "who", w), booking(name, w).
always cb(rid, cap, n) => form(rid, "who", _).
key cb(rid).
always cb(rid, cap, n) => cr(rid, _, _, _).

// A cancel whose booking is in a room with no bookings counted (impossible, but answered).
view cz(rid: int)
cz(rid) :- cr(rid, name, _, n), form(rid, "who", w), booking(name, w), n < 1.
key cz(rid).

// The rooms, one line each, sorted by name.
view listing(rid: int, rows: list<(str, str)>)
listing(rid, collect((name.value, name.value ++ " " ++ show(n) ++ "/" ++ show(cap) ++ "\n"))) :- list_rooms(rid), room(name, cap, n).
always listing(rid, rows) => list_rooms(rid).

// A room shown by GET /rooms/NAME, and the people booked in it, sorted by name.
view sr(rid: int, name: Name, cap: int, n: int)
sr(rid, name, cap, n) :- show_room(rid, name), room(name, cap, n).
always sr(rid, name, cap, n) => show_room(rid, name).
key sr(rid).

view detail(rid: int, ws: list<str>)
detail(rid, collect(w)) :- show_room(rid, name), booking(name, w).
always detail(rid, ws) => show_room(rid, _).

// POST /rooms
add room(name, cap.value, 0) :- create_room(rid, name, cap), request(rid, _, _), not taken(rid).
response(rid, 201, "text/plain; charset=utf-8", "created") :- create_room(rid, _, _), not taken(rid).
response(rid, 409, "text/plain; charset=utf-8", "exists") :- create_room(rid, _, _), taken(rid).
response(rid, 400, "text/plain; charset=utf-8", "invalid room") :- create_room#bad(rid).

// POST /rooms/NAME/book
response(rid, 404, "text/plain; charset=utf-8", "no such room") :- book#bad(rid).
response(rid, 404, "text/plain; charset=utf-8", "no such room") :- book(rid, _), not bk(rid, _, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid name") :- book(rid, _), bk(rid, _, _), not wok(rid), not bdup(rid).
response(rid, 409, "text/plain; charset=utf-8", "already booked") :- book(rid, _), bk(rid, _, _), bdup(rid).
response(rid, 409, "text/plain; charset=utf-8", "full") :- book(rid, _), bk(rid, _, _), bfull(rid), wok(rid), not bdup(rid).
response(rid, 200, "text/plain; charset=utf-8", "booked " ++ show(n + 1) ++ "/" ++ show(cap)) :- book(rid, _), bk(rid, cap, n), wok(rid), not bfull(rid), not bdup(rid).
update room(name, cap, n + 1) :- book(rid, name), request(rid, _, _), form(rid, "who", w), length(w) >= 1, length(w) <= 30, room(name, cap, n), n < cap, not bdup(rid).
add booking(name, w) :- book(rid, name), request(rid, _, _), form(rid, "who", w), length(w) >= 1, length(w) <= 30, room(name, cap, n), n < cap, not booking(name, w).

// POST /rooms/NAME/cancel
response(rid, 404, "text/plain; charset=utf-8", "no such booking") :- cancel#bad(rid).
response(rid, 404, "text/plain; charset=utf-8", "no such booking") :- cancel(rid, _), not cr(rid, _, _, _).
response(rid, 404, "text/plain; charset=utf-8", "no such booking") :- cancel(rid, _), cr(rid, _, _, _), not form(rid, "who", _).
response(rid, 404, "text/plain; charset=utf-8", "no such booking") :- cancel(rid, _), cr(rid, _, _, _), form(rid, "who", _), not cb(rid, _, _).
response(rid, 404, "text/plain; charset=utf-8", "no such booking") :- cancel(rid, _), cz(rid).
response(rid, 200, "text/plain; charset=utf-8", "cancelled " ++ show(n - 1) ++ "/" ++ show(cap)) :- cancel(rid, _), cr(rid, _, _, _), form(rid, "who", _), cb(rid, cap, n), not cz(rid).
update room(name, cap, n - 1) :- cancel(rid, name), request(rid, _, _), form(rid, "who", w), booking(name, w), room(name, cap, n), n >= 1, not book(rid, _).
delete booking(name, w) :- cancel(rid, name), request(rid, _, _), form(rid, "who", w), booking(name, w), room(name, _, n), n >= 1, not book(rid, _).

// GET /rooms
response(rid, 200, "text/plain; charset=utf-8", join(fold rows from nil<str> with (r, acc) => r.1 :: acc)) :- listing(rid, rows), list_rooms(rid).
response(rid, 200, "text/plain; charset=utf-8", "") :- list_rooms(rid), not listing(rid, _).

// GET /rooms/NAME
response(rid, 404, "text/plain; charset=utf-8", "no such room") :- show_room#bad(rid).
response(rid, 404, "text/plain; charset=utf-8", "no such room") :- show_room(rid, _), not sr(rid, _, _, _).
response(rid, 200, "text/plain; charset=utf-8", name.value ++ " " ++ show(n) ++ "/" ++ show(cap) ++ "\n" ++ join(fold ws from nil<str> with (w, acc) => (w ++ "\n") :: acc)) :- show_room(rid, _), sr(rid, name, cap, n), detail(rid, ws).
response(rid, 200, "text/plain; charset=utf-8", name.value ++ " " ++ show(n) ++ "/" ++ show(cap) ++ "\n") :- show_room(rid, _), sr(rid, name, cap, n), not detail(rid, _).

// Anything else: 404, or 405 for a method no route uses.
view odd_method(rid: int)
odd_method(rid) :- request(rid, m, _), m != "GET", m != "POST".
response(rid, 404, "text/plain; charset=utf-8", "not found") :- unrouted(rid), not odd_method(rid).
response(rid, 405, "text/plain; charset=utf-8", "method not allowed") :- unrouted(rid), odd_method(rid).

