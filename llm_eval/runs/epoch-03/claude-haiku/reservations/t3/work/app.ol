// Room reservations API.

input request(rid: int, method: str, path: str)
input segment(rid: int, pos: int, seg: str)
input form(rid: int, key: str, value: str)
output response(rid: int, status: int, ctype: str, body: str)

state room(name: str, cap: int, n: int)
state booking(name: str, who: str)

key room(name).
key booking(name, who).
keep room.
keep booking.
add room(nm, cap, 0) :- nr(_, nm, cap).
update room(nm, c, n + 1) :- request(rid, "POST", _), segment(rid, 1, nm), segment(rid, 2, "book"), bok(rid, nm, _, c, n).
update room(nm, c, n - 1) :- request(rid, "POST", _), segment(rid, 1, nm), segment(rid, 2, "cancel"), cdo(rid, nm, _, c, n).
add booking(nm, who) :- request(rid, "POST", _), segment(rid, 1, nm), segment(rid, 2, "book"), bok(rid, nm, who, _, _).
delete booking(nm, who) :- request(rid, "POST", _), segment(rid, 1, nm), segment(rid, 2, "cancel"), cdo(rid, nm, who, _, _).

always room(nm, cap, n) => cap >= 1 && cap <= 100 && n >= 0 && n <= cap.

key response(rid).
answers request(rid) by response(rid) else response(rid, 404, "text/plain; charset=utf-8", "not found").

view nr(rid: int, nm: str, cap: int)
nr(rid, nm, cap) :- request(rid, "POST", _), segment(rid, 0, "rooms"), not segment(rid, 1, _), form(rid, "name", nm), length(nm) >= 1, length(nm) <= 30, form(rid, "capacity", cs), some(cap) = int(cs), cap >= 1, cap <= 100.

view bwho(rid: int, who: str)
bwho(rid, who) :- form(rid, "who", who), length(who) >= 1, length(who) <= 30.

view bok(rid: int, nm: str, who: str, c: int, n: int)
bok(rid, nm, who, c, n) :- request(rid, "POST", _), segment(rid, 0, "rooms"), segment(rid, 1, nm), segment(rid, 2, "book"), not segment(rid, 3, _), bwho(rid, who), room(nm, c, n), n < c, not booking(nm, who).

view cdo(rid: int, nm: str, who: str, c: int, n: int)
cdo(rid, nm, who, c, n) :- request(rid, "POST", _), segment(rid, 0, "rooms"), segment(rid, 1, nm), segment(rid, 2, "cancel"), not segment(rid, 3, _), form(rid, "who", who), room(nm, c, n), n >= 1, booking(nm, who).

view listing(rid: int, rows: list<(str, str)>)
listing(rid, collect((nm, line))) :- request(rid, "GET", _), segment(rid, 0, "rooms"), not segment(rid, 1, _), room(nm, c, n), line = nm ++ " " ++ show(n) ++ "/" ++ show(c) ++ "\n".

view gpeople(rid: int, rows: list<(str, str)>)
gpeople(rid, collect((who, line))) :- request(rid, "GET", _), segment(rid, 0, "rooms"), segment(rid, 1, nm), not segment(rid, 2, _), booking(nm, who), line = who ++ "\n".

// POST /rooms
response(rid, 400, "text/plain; charset=utf-8", "invalid room") :- request(rid, "POST", _), segment(rid, 0, "rooms"), not segment(rid, 1, _), not nr(rid, _, _).
response(rid, 409, "text/plain; charset=utf-8", "exists") :- request(rid, "POST", _), segment(rid, 0, "rooms"), not segment(rid, 1, _), nr(rid, nm, _), room(nm, _, _).
response(rid, 201, "text/plain; charset=utf-8", "created") :- request(rid, "POST", _), segment(rid, 0, "rooms"), not segment(rid, 1, _), nr(rid, nm, _), not room(nm, _, _).

// POST /rooms/NAME/book
response(rid, 404, "text/plain; charset=utf-8", "no such room") :- request(rid, "POST", _), segment(rid, 0, "rooms"), segment(rid, 1, nm), segment(rid, 2, "book"), not segment(rid, 3, _), not room(nm, _, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid name") :- request(rid, "POST", _), segment(rid, 0, "rooms"), segment(rid, 1, nm), segment(rid, 2, "book"), not segment(rid, 3, _), room(nm, _, _), not bwho(rid, _).
response(rid, 409, "text/plain; charset=utf-8", "already booked") :- request(rid, "POST", _), segment(rid, 0, "rooms"), segment(rid, 1, nm), segment(rid, 2, "book"), not segment(rid, 3, _), bwho(rid, who), room(nm, _, _), booking(nm, who).
response(rid, 409, "text/plain; charset=utf-8", "full") :- request(rid, "POST", _), segment(rid, 0, "rooms"), segment(rid, 1, nm), segment(rid, 2, "book"), not segment(rid, 3, _), bwho(rid, who), room(nm, c, n), n >= c, not booking(nm, who).
response(rid, 200, "text/plain; charset=utf-8", "booked " ++ show(n + 1) ++ "/" ++ show(c)) :- request(rid, "POST", _), segment(rid, 0, "rooms"), segment(rid, 1, nm), segment(rid, 2, "book"), not segment(rid, 3, _), bok(rid, nm, _, c, n).

// POST /rooms/NAME/cancel
response(rid, 404, "text/plain; charset=utf-8", "not found") :- request(rid, "POST", _), segment(rid, 0, "rooms"), segment(rid, 1, _), segment(rid, 2, "cancel"), not segment(rid, 3, _), not cdo(rid, _, _, _, _).
response(rid, 200, "text/plain; charset=utf-8", "cancelled " ++ show(n - 1) ++ "/" ++ show(c)) :- request(rid, "POST", _), segment(rid, 0, "rooms"), segment(rid, 1, nm), segment(rid, 2, "cancel"), not segment(rid, 3, _), cdo(rid, nm, _, c, n).

// GET /rooms
response(rid, 200, "text/plain; charset=utf-8", join(fold rows from nil<str> with (r, acc) => r.1 :: acc)) :- request(rid, "GET", _), segment(rid, 0, "rooms"), not segment(rid, 1, _), listing(rid, rows).
response(rid, 200, "text/plain; charset=utf-8", "") :- request(rid, "GET", _), segment(rid, 0, "rooms"), not segment(rid, 1, _), not listing(rid, _).

// GET /rooms/NAME
response(rid, 404, "text/plain; charset=utf-8", "no such room") :- request(rid, "GET", _), segment(rid, 0, "rooms"), segment(rid, 1, nm), not segment(rid, 2, _), not room(nm, _, _).
response(rid, 200, "text/plain; charset=utf-8", hdr ++ join(fold rows from nil<str> with (r, acc) => r.1 :: acc)) :- request(rid, "GET", _), segment(rid, 0, "rooms"), segment(rid, 1, nm), not segment(rid, 2, _), room(nm, c, n), hdr = nm ++ " " ++ show(n) ++ "/" ++ show(c) ++ "\n", gpeople(rid, rows).
response(rid, 200, "text/plain; charset=utf-8", hdr) :- request(rid, "GET", _), segment(rid, 0, "rooms"), segment(rid, 1, nm), not segment(rid, 2, _), room(nm, c, n), hdr = nm ++ " " ++ show(n) ++ "/" ++ show(c) ++ "\n", not gpeople(rid, _).

// any other method
response(rid, 405, "text/plain; charset=utf-8", "method not allowed") :- request(rid, m, _), m != "GET", m != "POST".
