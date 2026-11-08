// Room reservations API
input request(rid: int, method: str, path: str)
input form(rid: int, key: str, value: str)
output response(rid: int, status: int, ctype: str, body: str)

state room(name: str, cap: int, cnt: int)
state booking(room: str, who: str)

always room(n, c, k) => c >= 1 && c <= 100 && k >= 0 && k <= c.
always booking(r, w) => r != "" && len(r) <= 30 && w != "" && len(w) <= 30.

key room(name).
key booking(room, who).

answers request(rid) by response(rid), redirect(rid).

view new_room(name: str, cap: int)
new_room(name, cap) :- request(rid, "POST", "/rooms"), form(rid, "name", name), form(rid, "capacity", cap), name != "" && len(name) <= 30 && cap >= 1 && cap <= 100.
next room(name, cap, 0) :- new_room(name, cap), not room(name, _, _).

response(rid, 400, "text/plain; charset=utf-8", "invalid room") :- request(rid, "POST", "/rooms"), form(rid, "name", n), form(rid, "capacity", c), n == "" || len(n) > 30 || c < 1 || c > 100.
response(rid, 409, "text/plain; charset=utf-8", "exists") :- request(rid, "POST", "/rooms"), form(rid, "name", n), room(n, _, _).

view can_book(room: str, who: str, cap: int)
can_book(room, who, cap) :- request(rid, "POST", "/rooms/{room}/book"), form(rid, "who", who), room(room, cap, cnt), who != "" && len(who) <= 30 && cnt < cap.
response(rid, 404, "text/plain; charset=utf-8", "not found") :- request(rid, "POST", "/rooms/{room}/book"), room(r, _, _), r != room.
response(rid, 400, "text/plain; charset=utf-8", "invalid name") :- request(rid, "POST", "/rooms/{room}/book"), form(rid, "who", w), w == "" || len(w) > 30.
response(rid, 409, "text/plain; charset=utf-8", "already booked") :- request(rid, "POST", "/rooms/{room}/book"), form(rid, "who", who), booking(room, who).
response(rid, 409, "text/plain; charset=utf-8", "full") :- request(rid, "POST", "/rooms/{room}/book"), room(room, cap, cnt), cnt == cap.
next booking(room, who) :- can_book(room, who, _), not booking(room, who).

view can_cancel(room: str, who: str)
can_cancel(room, who) :- request(rid, "POST", "/rooms/{room}/cancel"), form(rid, "who", who), booking(room, who), room(room, _, _).
response(rid, 404, "text/plain; charset=utf-8", "not found") :- request(rid, "POST", "/rooms/{room}/cancel"), room(r, _, _), r != room.
response(rid, 404, "text/plain; charset=utf-8", "not found") :- request(rid, "POST", "/rooms/{room}/cancel"), form(rid, "who", who), not booking(room, who).
next booking(_, _) :- not can_cancel(_, _).

view all_rooms(rows: list<(str, int, int)>)
all_rooms(rows) :- request(rid, "GET", "/rooms"), collect((name, cap, cnt)).
response(rid, 200, "text/plain; charset=utf-8", body) :- request(rid, "GET", "/rooms"), all_rooms(rows), fold rows from "" with (r, s) => s ++ r.1.0 ++ "\n" ++ s, body = body.
response(rid, 200, "text/plain; charset=utf-8", "") :- request(rid, "GET", "/rooms"), not all_rooms(_).

view room_info(name: str, cap: int, cnt: int)
room_info(name, cap, cnt) :- request(rid, "GET", "/rooms/{name}"), room(name, cap, cnt).
response(rid, 404, "text/plain; charset=utf-8", "not found") :- request(rid, "GET", "/rooms/{name}"), room(r, _, _), r != name.
view people(rows: list<(str, int, int)>)
people(rows) :- request(rid, "GET", "/rooms/{name}"), room(name, _, _), collect((who, _, _)).
response(rid, 200, "text/plain; charset=utf-8", body) :- request(rid, "GET", "/rooms/{name}"), room_info(name, cap, cnt), people(rows), fold rows from "" with (r, s) => s ++ r.1.0 ++ "\n" ++ s ++ name ++ " " ++ show(cap) ++ "/" ++ show(cnt) ++ "\n", body = body.

response(rid, 404, "text/plain; charset=utf-8", "not found") :- request(rid, m, p), m == "GET" || m == "POST", p != "/rooms" && p != "/rooms/{name}" && p != "/rooms/{name}/book" && p != "/rooms/{name}/cancel".
response(rid, 405, "text/plain; charset=utf-8", "method not allowed") :- request(rid, m, _), m != "GET" && m != "POST".