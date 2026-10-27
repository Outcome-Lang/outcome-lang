input  request(rid: int, method: str, path: str)
input  segment(rid: int, pos: int, seg: str)
input  form(rid: int, key: str, value: str)
output response(rid: int, status: int, ctype: str, body: str)
key response(rid).

state room(name: str, cap: int, n: int)
key room(name).
keep room.

state booking(rm: str, who: str)
key booking(rm, who).
keep booking.

always room(name, cap, n) => cap >= 1 && cap <= 100 && n >= 0 && n <= cap.

// Every reply rule restates its request shape with literal atoms, so the checker can
// see that two routes never answer one request.
answers request(rid) by response(rid) else response(rid, 404, "text/plain; charset=utf-8", "not found").

fn room_line(name: str, n: int, cap: int) = name ++ " " ++ show(n) ++ "/" ++ show(cap) ++ "\n".

// POST /rooms
view new_room(rid: int, name: str, cap: int)
new_room(rid, name, cap) :- request(rid, "POST", _), segment(rid, 0, "rooms"), not segment(rid, 1, _), form(rid, "name", name), form(rid, "capacity", c), some(cap) = int(c), length(name) >= 1, length(name) <= 30, cap >= 1, cap <= 100.
key new_room(rid).

response(rid, 400, "text/plain; charset=utf-8", "invalid room") :- request(rid, "POST", _), segment(rid, 0, "rooms"), not segment(rid, 1, _), not new_room(rid, _, _).
response(rid, 409, "text/plain; charset=utf-8", "exists") :- request(rid, "POST", _), segment(rid, 0, "rooms"), not segment(rid, 1, _), new_room(rid, name, _), room(name, _, _).
response(rid, 201, "text/plain; charset=utf-8", "created") :- request(rid, "POST", _), segment(rid, 0, "rooms"), not segment(rid, 1, _), new_room(rid, name, cap), not room(name, _, _).
add room(name, cap, 0) :- request(rid, "POST", _), new_room(rid, name, cap), not room(name, _, _).

// POST /rooms/NAME/book
view who_ok(rid: int, who: str)
who_ok(rid, who) :- request(rid, "POST", _), form(rid, "who", who), length(who) >= 1, length(who) <= 30.
key who_ok(rid).

response(rid, 404, "text/plain; charset=utf-8", "no such room") :- request(rid, "POST", _), segment(rid, 0, "rooms"), segment(rid, 1, name), segment(rid, 2, "book"), not segment(rid, 3, _), not room(name, _, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid name") :- request(rid, "POST", _), segment(rid, 0, "rooms"), segment(rid, 1, name), segment(rid, 2, "book"), not segment(rid, 3, _), room(name, _, _), not who_ok(rid, _).
response(rid, 409, "text/plain; charset=utf-8", "already booked") :- request(rid, "POST", _), segment(rid, 0, "rooms"), segment(rid, 1, name), segment(rid, 2, "book"), not segment(rid, 3, _), who_ok(rid, who), room(name, _, _), booking(name, who).
response(rid, 409, "text/plain; charset=utf-8", "full") :- request(rid, "POST", _), segment(rid, 0, "rooms"), segment(rid, 1, name), segment(rid, 2, "book"), not segment(rid, 3, _), who_ok(rid, who), room(name, cap, n), n >= cap, not booking(name, who).
response(rid, 200, "text/plain; charset=utf-8", "booked " ++ show(n + 1) ++ "/" ++ show(cap)) :- request(rid, "POST", _), segment(rid, 0, "rooms"), segment(rid, 1, name), segment(rid, 2, "book"), not segment(rid, 3, _), who_ok(rid, who), room(name, cap, n), n < cap, not booking(name, who).
update room(name, cap, n + 1) :- request(rid, "POST", _), segment(rid, 0, "rooms"), segment(rid, 1, name), segment(rid, 2, "book"), not segment(rid, 3, _), who_ok(rid, who), room(name, cap, n), n < cap, not booking(name, who).
add booking(name, who) :- request(rid, "POST", _), segment(rid, 0, "rooms"), segment(rid, 1, name), segment(rid, 2, "book"), not segment(rid, 3, _), who_ok(rid, who), room(name, cap, n), n < cap, not booking(name, who).

// POST /rooms/NAME/cancel
view cancel_ok(rid: int, name: str, who: str, cap: int, n: int)
cancel_ok(rid, name, who, cap, n) :- request(rid, "POST", _), segment(rid, 0, "rooms"), segment(rid, 1, name), segment(rid, 2, "cancel"), not segment(rid, 3, _), form(rid, "who", who), booking(name, who), room(name, cap, n).
key cancel_ok(rid).

response(rid, 404, "text/plain; charset=utf-8", "no such booking") :- request(rid, "POST", _), segment(rid, 0, "rooms"), segment(rid, 1, _), segment(rid, 2, "cancel"), not segment(rid, 3, _), not cancel_ok(rid, _, _, _, _).
response(rid, 200, "text/plain; charset=utf-8", "cancelled " ++ show(nn) ++ "/" ++ show(cap)) :- request(rid, "POST", _), segment(rid, 0, "rooms"), segment(rid, 1, _), segment(rid, 2, "cancel"), not segment(rid, 3, _), cancel_ok(rid, _, _, cap, n), nn = (if n > 0 then n - 1 else 0).
delete booking(name, who) :- request(rid, "POST", _), segment(rid, 0, "rooms"), segment(rid, 1, name), segment(rid, 2, "cancel"), not segment(rid, 3, _), cancel_ok(rid, name, who, _, _).
update room(name, cap, nn) :- request(rid, "POST", _), segment(rid, 0, "rooms"), segment(rid, 1, name), segment(rid, 2, "cancel"), not segment(rid, 3, _), cancel_ok(rid, name, _, cap, n), nn = (if n > 0 then n - 1 else 0).

// GET /rooms
view all_rooms(rid: int, rows: list<(str, str)>)
all_rooms(rid, collect((name, room_line(name, n, cap)))) :- request(rid, "GET", _), segment(rid, 0, "rooms"), not segment(rid, 1, _), room(name, cap, n).
response(rid, 200, "text/plain; charset=utf-8", join(fold rows from nil<str> with (r, acc) => r.1 :: acc)) :- request(rid, "GET", _), segment(rid, 0, "rooms"), not segment(rid, 1, _), all_rooms(rid, rows).
response(rid, 200, "text/plain; charset=utf-8", "") :- request(rid, "GET", _), segment(rid, 0, "rooms"), not segment(rid, 1, _), not all_rooms(rid, _).

// GET /rooms/NAME
view who_list(rid: int, rows: list<(str, str)>)
who_list(rid, collect((who, who ++ "\n"))) :- request(rid, "GET", _), segment(rid, 0, "rooms"), segment(rid, 1, name), not segment(rid, 2, _), booking(name, who).
response(rid, 200, "text/plain; charset=utf-8", room_line(name, n, cap) ++ join(fold rows from nil<str> with (r, acc) => r.1 :: acc)) :- request(rid, "GET", _), segment(rid, 0, "rooms"), segment(rid, 1, name), not segment(rid, 2, _), room(name, cap, n), who_list(rid, rows).
response(rid, 200, "text/plain; charset=utf-8", room_line(name, n, cap)) :- request(rid, "GET", _), segment(rid, 0, "rooms"), segment(rid, 1, name), not segment(rid, 2, _), room(name, cap, n), not who_list(rid, _).
response(rid, 404, "text/plain; charset=utf-8", "no such room") :- request(rid, "GET", _), segment(rid, 0, "rooms"), segment(rid, 1, name), not segment(rid, 2, _), not room(name, _, _).

// any other method
response(rid, 405, "text/plain; charset=utf-8", "method not allowed") :- request(rid, m, _), m != "GET", m != "POST".
