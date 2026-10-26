input request(rid: int, method: str, path: str).
input segment(rid: int, pos: int, seg: str).
input form(rid: int, key: str, value: str).
output response(rid: int, status: int, ctype: str, body: str).

state room(name: str, cap: int, cnt: int).
state booking(rname: str, who: str).
key room(name).
key booking(rname, who).
keep room.
keep booking.

always room(name, cap, cnt) => cap >= 1 && cap <= 100 && cnt >= 0 && cnt <= cap.

answers request(rid) by response(rid)
  else response(rid, 404, "text/plain; charset=utf-8", "not found").

fn rooms_text(rows: list<(str, str)>) = join(fold rows from nil<str> with (r, acc) => r.1 :: acc).
fn names_text(ps: list<str>) = join(fold ps from nil<str> with (w, acc) => (w ++ "\n") :: acc).

view create_try(rid: int, name: str, cap: int)
create_try(rid, name, cap) :- request(rid, "POST", "/rooms"), form(rid, "name", name), form(rid, "capacity", cs), some(cap) = int(cs), length(name) >= 1, length(name) <= 30, cap >= 1, cap <= 100.

view book_path(rid: int, name: str)
book_path(rid, name) :- request(rid, "POST", _), segment(rid, 0, "rooms"), segment(rid, 1, name), segment(rid, 2, "book"), not segment(rid, 3, _).

view book_try(rid: int, name: str, who: str)
book_try(rid, name, who) :- book_path(rid, name), room(name, _, _), form(rid, "who", who), length(who) >= 1, length(who) <= 30.

view book_ok(rid: int, name: str, who: str, cap: int, cnt: int)
book_ok(rid, name, who, cap, cnt) :- book_try(rid, name, who), room(name, cap, cnt), cnt < cap, not booking(name, who).

view cancel_path(rid: int, name: str)
cancel_path(rid, name) :- request(rid, "POST", _), segment(rid, 0, "rooms"), segment(rid, 1, name), segment(rid, 2, "cancel"), not segment(rid, 3, _).

view cancel_ok(rid: int, name: str, who: str, cap: int, cnt: int)
cancel_ok(rid, name, who, cap, cnt) :- cancel_path(rid, name), form(rid, "who", who), room(name, cap, cnt), cnt >= 1, booking(name, who), not book_try(_, name, _).

view rooms_out(rid: int, rows: list<(str, str)>)
rooms_out(rid, collect((name, ln))) :- request(rid, "GET", "/rooms"), room(name, cap, cnt), ln = name ++ " " ++ show(cnt) ++ "/" ++ show(cap) ++ "\n".

view room_head(rid: int, hd: str)
room_head(rid, hd) :- request(rid, "GET", _), segment(rid, 0, "rooms"), segment(rid, 1, name), not segment(rid, 2, _), room(name, cap, cnt), hd = name ++ " " ++ show(cnt) ++ "/" ++ show(cap) ++ "\n".

view room_people(rid: int, people: list<str>)
room_people(rid, collect(who)) :- request(rid, "GET", _), segment(rid, 0, "rooms"), segment(rid, 1, name), not segment(rid, 2, _), booking(name, who).

add room(name, cap, 0) :- create_try(rid, name, cap), not room(name, _, _).
update room(name, cap, cnt + 1) :- book_ok(_, name, _, cap, cnt).
update room(name, cap, cnt - 1) :- cancel_ok(_, name, _, cap, cnt), not book_try(_, name, _).
add booking(rname, who) :- book_ok(_, rname, who, _, _).
delete booking(rname, who) :- cancel_ok(_, rname, who, _, _).

response(rid, 201, "text/plain; charset=utf-8", "created") :- create_try(rid, name, _), not room(name, _, _).
response(rid, 409, "text/plain; charset=utf-8", "exists") :- create_try(rid, name, _), room(name, _, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid room") :- request(rid, "POST", "/rooms"), not create_try(rid, _, _).

response(rid, 404, "text/plain; charset=utf-8", "not found") :- book_path(rid, name), not room(name, _, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid name") :- book_path(rid, name), room(name, _, _), not book_try(rid, _, _).
response(rid, 409, "text/plain; charset=utf-8", "already booked") :- book_try(rid, name, who), booking(name, who).
response(rid, 409, "text/plain; charset=utf-8", "full") :- book_try(rid, name, who), room(name, cap, cnt), cnt >= cap, not booking(name, who).
response(rid, 200, "text/plain; charset=utf-8", "booked " ++ show(cnt + 1) ++ "/" ++ show(cap)) :- book_ok(rid, _, _, cap, cnt).

response(rid, 200, "text/plain; charset=utf-8", "cancelled " ++ show(cnt - 1) ++ "/" ++ show(cap)) :- cancel_ok(rid, _, _, cap, cnt).
response(rid, 404, "text/plain; charset=utf-8", "not found") :- cancel_path(rid, _), not cancel_ok(rid, _, _, _, _).

response(rid, 200, "text/plain; charset=utf-8", rooms_text(rows)) :- rooms_out(rid, rows).
response(rid, 200, "text/plain; charset=utf-8", "") :- request(rid, "GET", "/rooms"), not rooms_out(rid, _).

response(rid, 200, "text/plain; charset=utf-8", hd ++ names_text(people)) :- room_head(rid, hd), room_people(rid, people).
response(rid, 200, "text/plain; charset=utf-8", hd) :- room_head(rid, hd), not room_people(rid, _).

response(rid, 405, "text/plain; charset=utf-8", "method not allowed") :- request(rid, m, _), m != "GET", m != "POST".
