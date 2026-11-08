state room(name: str, cap: int, count: int)
state booking(room: str, who: str)

always room(n, c, cnt) => 1 <= c && c <= 100 && 0 <= cnt && cnt <= c.
always room(n, c, cnt) => n != "" && len(n) <= 30.

key room(name).
key booking(room, who).

view new_room(name: str, cap: int) :- request(rid, "POST", "/rooms"), form(rid, "name", name), form(rid, "capacity", s), cap = int(s), name != "" && len(name) <= 30 && 1 <= cap && cap <= 100.
next room(name, cap, 0) :- new_room(name, cap).

response(rid, 400, "text/plain; charset=utf-8", "invalid room") :- request(rid, "POST", "/rooms"), (form(rid, "name", _) == nil || form(rid, "name", name), name == "" || len(name) > 30 || form(rid, "capacity", _) == nil || form(rid, "capacity", s), s == "" || is_invalid_int(s)).
response(rid, 409, "text/plain; charset=utf-8", "exists") :- request(rid, "POST", "/rooms"), form(rid, "name", name), room(name, _, _).

view book_request(room: str, who: str) :- request(rid, "POST", "/rooms/{room}/book"), form(rid, "who", who), room != "" && who != "" && len(who) <= 30.

view already_booked(who: str, room: str) :- booking(room, who).
view room_full(cap: int, count: int) :- count >= cap.

next booking(room, who) :- book_request(room, who), room(room, _, _), not already_booked(who, room), not room_full(capacity(room, room), count(room, room)).
response(rid, 200, "text/plain; charset=utf-8", "booked {count + 1}/{cap}") :- book_request(room, who), room(room, cap, count), not already_booked(who, room), not room_full(cap, count), count + 1 <= cap.

response(rid, 409, "text/plain; charset=utf-8", "already booked") :- book_request(room, who), already_booked(who, room).
response(rid, 409, "text/plain; charset=utf-8", "full") :- book_request(room, who), room(room, cap, count), already_booked(who, room) || room_full(cap, count).
response(rid, 400, "text/plain; charset=utf-8", "invalid name") :- request(rid, "POST", "/rooms/{room}/book"), (form(rid, "who", _) == nil || form(rid, "who", who), who == "" || len(who) > 30).

view cancel_request(room: str, who: str) :- request(rid, "POST", "/rooms/{room}/cancel"), form(rid, "who", who), room != "" && who != "" && len(who) <= 30.

view count(room: str, room: str) :- room(room, _, count), count.
view capacity(room: str, room: str) :- room(room, cap, _), cap.

next booking(_, _) :- cancel_request(room, who), booking(room, who), room(room, _, _).
response(rid, 200, "text/plain; charset=utf-8", "cancelled N/C") :- cancel_request(room, who), booking(room, who), room(room, cap, count), count - 1.

response(rid, 404, "text/plain; charset=utf-8", "not found") :- cancel_request(room, who), not room(room, _, _) || not already_booked(who, room).

view all_rooms(rows: list<(str, int, int)>) :- collect((name, cap, count)) :- request(rid, "GET", "/rooms"), room(name, cap, count), order by name.
response(rid, 200, "text/plain; charset=utf-8", join(all_lines)) :- request(rid, "GET", "/rooms"), all_rooms(rows), all_lines = map_rows(rows).

view all_lines(list<(str, int, int)>): list<str> :- fold rows from nil<str> with (r, acc) => line(r) ++ acc.
line((name, cap, count)) => name ++ " " ++ show(cap) ++ "/" ++ show(count) ++ "\n".

view room_details(room: str, people: list<str>) :- request(rid, "GET", "/rooms/{room}"), room(room, _, count), people = collect(who) :- booking(room, who), order by who.
response(rid, 200, "text/plain; charset=utf-8", lines) :- request(rid, "GET", "/rooms/{room}"), room_details(room, people), lines = room_lines(room, people).

view room_lines(room: str, people: list<str>): list<str> :- fold people from nil<str> with (p, acc) => room_line(room, p) ++ acc.
room_line(room, who) => room ++ " " ++ show(count(room, room)) ++ "/" ++ show(capacity(room, room)) ++ "\n" ++ who ++ "\n".

is_invalid_int(s) => s == "" || has_alpha(s) || starts_with(s, "-") || starts_with(s, "+") || starts_with(s, "0") && len(s) > 1.
has_alpha(s) => any(c => is_alpha(c), chars(s)).
any(pred, list<char>) => fold list from false with (c, acc) => pred(c) || acc.

response(rid, 404, "text/plain; charset=utf-8", "not found") :- request(rid, m, p), m == "GET" || m == "POST", p != "/rooms" && p != "/rooms/" && not starts_with(p, "/rooms/") && not ends_with(p, "/book") && not ends_with(p, "/cancel").
response(rid, 405, "text/plain; charset=utf-8", "method not allowed") :- request(rid, m, p), m != "GET" && m != "POST".

answers request(rid) by response(rid).

starts_with(p, pre) => let i = len(pre) in p[i..] == nil || p[0..i] == pre.
ends_with(p, suf) => let i = len(suf) in p[len(p)-i..] == suf.