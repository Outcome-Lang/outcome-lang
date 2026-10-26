input request(rid: int, method: str, path: str)
input segment(rid: int, pos: int, seg: str)
input form(rid: int, key: str, value: str)

state room(name: str, capacity: int, count: int)
state booking(room: str, person: str)

output response(rid: int, status: int, ctype: str, body: str)

// Keys
key room(name).
key booking(room, person).
key response(rid).
answers request(rid) by response(rid).

// Properties
always room(name, cap, cnt) => cap >= 1 && cap <= 100 && cnt >= 0 && cnt <= cap.
always next room(name, cap, cnt) => room(name, cap, cnt) || new_room(name, cap).
always next booking(room, who) => booking(room, who) || book_success(room, who, _, _, _).
always valid_room_request(rid, name, raw_cap) => int(raw_cap) >= 1 && int(raw_cap) <= 100.

// --- Views for POST /rooms ---

view valid_room_request(rid: int, name: str, capacity: str)
valid_room_request(rid, name, raw_cap) :-
    request(rid, "POST", "/rooms"),
    form(rid, "name", name),
    form(rid, "capacity", raw_cap),
    len(name) >= 1 && len(name) <= 30,
    int(raw_cap) >= 1 && int(raw_cap) <= 100.

view new_room(name: str, capacity: int)
new_room(name, int(raw_cap)) :- valid_room_request(rid, name, raw_cap), not room(name, _, _).

// State transition for rooms
next room(name, cap, 0) :- new_room(name, cap).
next room(name, cap, cnt) :- room(name, cap, cnt), not new_room(name, _).

// --- Views for POST /rooms/NAME/book ---

view book_request(room: str, who: str, rid: int)
book_request(room, who, rid) :-
    request(rid, "POST", p),
    segment(rid, 0, "rooms"),
    segment(rid, 1, room),
    segment(rid, 2, "book"),
    form(rid, "who", who).

view book_name_valid(room: str, who: str, rid: int)
book_name_valid(room, who, rid) :-
    book_request(room, who, rid),
    len(who) >= 1 && len(who) <= 30.

view book_name_invalid(room: str, who: str, rid: int)
book_name_invalid(room, who, rid) :-
    book_request(room, who, rid),
    not book_name_valid(room, who, rid).

view book_already_booked(room: str, who: str, rid: int)
book_already_booked(room, who, rid) :-
    book_request(room, who, rid),
    book_name_valid(room, who, rid),
    booking(room, who).

view book_not_booked(room: str, who: str, rid: int)
book_not_booked(room, who, rid) :-
    book_request(room, who, rid),
    book_name_valid(room, who, rid),
    not booking(room, who).

view book_full(room: str, who: str, rid: int)
book_full(room, who, rid) :-
    book_not_booked(room, who, rid),
    room(room, cap, cnt),
    cnt >= cap.

view book_success(room: str, who: str, rid: int, new_count: int, capacity: int)
book_success(room, who, rid, new_count, cap) :-
    book_not_booked(room, who, rid),
    room(room, cap, cnt),
    cnt < cap,
    new_count = cnt + 1.

// State transition for bookings
next booking(room, who) :- book_success(room, who, _, _, _).
next booking(room, who) :- booking(room, who), not book_already_booked(room, who, _).

// --- Views for POST /rooms/NAME/cancel ---

view cancel_request(room: str, who: str, rid: int)
cancel_request(room, who, rid) :-
    request(rid, "POST", p),
    segment(rid, 0, "rooms"),
    segment(rid, 1, room),
    segment(rid, 2, "cancel"),
    form(rid, "who", who).

view cancel_valid(room: str, who: str, rid: int)
cancel_valid(room, who, rid) :-
    cancel_request(room, who, rid),
    room(room, _, _),
    booking(room, who).

view cancel_invalid(room: str, who: str, rid: int)
cancel_invalid(room, who, rid) :-
    cancel_request(room, who, rid),
    not cancel_valid(room, who, rid).

// State transition for cancel: keep bookings that aren't cancelled
view cancelled(room: str, who: str)
cancelled(room, who) :- cancel_request(room, who, rid), room(room, _, _), booking(room, who).

next booking(room, who) :- booking(room, who), not cancelled(room, who).

// --- Views for GET /rooms ---

view room_lines(rows: list<str>)
room_lines(collect(name ++ " " ++ show(cap) ++ "/" ++ show(cnt))) :- room(name, cap, cnt).

// --- Views for GET /rooms/NAME ---

view room_with_bookings(name: str, count: int, capacity: int, persons: list<str>)
room_with_bookings(name, cnt, cap, collect(person)) :-
    room(name, cap, cnt),
    booking(name, person).

view room_without_bookings(name: str, count: int, capacity: int)
room_without_bookings(name, cnt, cap) :-
    room(name, cap, cnt),
    not room_with_bookings(name, _, _, _).

// --- Response rules: POST /rooms ---

response(rid, 201, "text/plain; charset=utf-8", "created") :-
    valid_room_request(rid, name, raw_cap),
    not room(name, _, _).

response(rid, 409, "text/plain; charset=utf-8", "exists") :-
    valid_room_request(rid, name, raw_cap),
    room(name, _, _).

response(rid, 400, "text/plain; charset=utf-8", "invalid room") :-
    request(rid, "POST", "/rooms"),
    not valid_room_request(rid, _, _).

// --- Response rules: POST /rooms/NAME/book ---

response(rid, 404, "text/plain; charset=utf-8", "not found") :-
    book_request(room, who, rid),
    not room(room, _, _).

response(rid, 400, "text/plain; charset=utf-8", "invalid name") :-
    book_name_invalid(room, who, rid).

response(rid, 409, "text/plain; charset=utf-8", "already booked") :-
    book_already_booked(room, who, rid).

response(rid, 409, "text/plain; charset=utf-8", "full") :-
    book_full(room, who, rid).

response(rid, 200, "text/plain; charset=utf-8", body) :-
    book_success(room, who, rid, new_count, cap),
    body = "booked " ++ show(new_count) ++ "/" ++ show(cap).

// --- Response rules: POST /rooms/NAME/cancel ---

response(rid, 200, "text/plain; charset=utf-8", body) :-
    cancel_request(room, who, rid),
    cancel_valid(room, who, rid),
    room(room, cap, cnt),
    new_cnt = cnt - 1,
    body = "cancelled " ++ show(new_cnt) ++ "/" ++ show(cap).

response(rid, 404, "text/plain; charset=utf-8", "not found") :-
    cancel_request(room, who, rid),
    cancel_invalid(room, who, rid).

// --- Response rules: GET /rooms ---

response(rid, 200, "text/plain; charset=utf-8", body) :-
    request(rid, "GET", "/rooms"),
    room_lines(rows),
    body = join(rows).

response(rid, 200, "text/plain; charset=utf-8", "") :-
    request(rid, "GET", "/rooms"),
    not room_lines(_).

// --- Response rules: GET /rooms/NAME ---

response(rid, 200, "text/plain; charset=utf-8", body) :-
    request(rid, "GET", p),
    segment(rid, 0, "rooms"),
    segment(rid, 1, name),
    room_with_bookings(name, cnt, cap, persons),
    body = name ++ " " ++ show(cnt) ++ "/" ++ show(cap) ++ "\n" ++ join(persons).

response(rid, 200, "text/plain; charset=utf-8", body) :-
    request(rid, "GET", p),
    segment(rid, 0, "rooms"),
    segment(rid, 1, name),
    room_without_bookings(name, cnt, cap),
    body = name ++ " " ++ show(cnt) ++ "/" ++ show(cap) ++ "\n".

response(rid, 404, "text/plain; charset=utf-8", "not found") :-
    request(rid, "GET", p),
    segment(rid, 0, "rooms"),
    segment(rid, 1, name),
    not room(name, _, _).

// --- Response rules: 404 for other GET/POST paths ---

response(rid, 404, "text/plain; charset=utf-8", "not found") :-
    request(rid, "GET", p),
    p != "/rooms",
    !starts_with(p, "/rooms/").

response(rid, 404, "text/plain; charset=utf-8", "not found") :-
    request(rid, "POST", p),
    p != "/rooms",
    !starts_with(p, "/rooms/").

// --- Response rules: 405 for other methods ---

response(rid, 405, "text/plain; charset=utf-8", "not found") :-
    request(rid, m, p),
    m != "GET",
    m != "POST".
