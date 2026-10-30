input tick(rid: int)
input request(rid: int, method: str, path: str)
input segment(rid: int, pos: int, seg: str)
input form(rid: int, key: str, value: str)
output response(rid: int, status: int, ctype: str, body: str)

state room(name: str, cap: int, n: int)
state booking(room: str, who: str)

view outcome(rid: int, status: int, body: str)
view route(rid: int, kind: str, name: str)
view chg(name: str, d: int)
view delb(room: str, who: str)
view rooms(rid: int, rows: list<(str, str)>)
view people(rid: int, ws: list<str>)

fn okname(s: str) = len(s) >= 1 && len(s) <= 30.
fn good(nm: str, c: str) = okname(nm) && int(c) >= 1 && int(c) <= 100 && show(int(c)) == c.

key room(name).
key booking(room, who).
key response(rid).
key outcome(rid).
key route().
key chg(name).

always room(name, cap, n) => cap >= 1 && cap <= 100 && n >= 0 && n <= cap.
always route(rid, kind, name) => kind == "create" || kind == "book" || kind == "cancel" || kind == "list" || kind == "show".

answers request(rid) by response(rid).

response(rid, s, "text/plain; charset=utf-8", b) :- outcome(rid, s, b).
response(rid, 404, "text/plain; charset=utf-8", "not found") :- request(rid, _, _), not outcome(rid, _, _).

// routing
route(rid, "create", "") :- tick(rid), request(rid, "POST", _), segment(rid, 0, "rooms"), not segment(rid, 1, _).
route(rid, "book", nm) :- tick(rid), request(rid, "POST", _), segment(rid, 0, "rooms"), segment(rid, 1, nm), segment(rid, 2, "book"), not segment(rid, 3, _).
route(rid, "cancel", nm) :- tick(rid), request(rid, "POST", _), segment(rid, 0, "rooms"), segment(rid, 1, nm), segment(rid, 2, "cancel"), not segment(rid, 3, _).
route(rid, "list", "") :- tick(rid), request(rid, "GET", _), segment(rid, 0, "rooms"), not segment(rid, 1, _).
route(rid, "show", nm) :- tick(rid), request(rid, "GET", _), segment(rid, 0, "rooms"), segment(rid, 1, nm), not segment(rid, 2, _).

// state changes
chg(nm, 1) :- route(rid, "book", nm), room(nm, c, n), form(rid, "who", w), okname(w), not booking(nm, w), n < c.
chg(nm, -1) :- route(rid, "cancel", nm), room(nm, c, n), form(rid, "who", w), booking(nm, w), n > 0.
delb(nm, w) :- route(rid, "cancel", nm), room(nm, c, n), form(rid, "who", w), booking(nm, w), n > 0.

next room(nm, c, n) :- room(nm, c, n), not chg(nm, _).
next room(nm, c, n + d) :- room(nm, c, n), chg(nm, d), n + d >= 0, n + d <= c.
next room(nm, cap, 0) :- route(rid, "create", _), form(rid, "name", nm), form(rid, "capacity", c), cap = int(c), good(nm, c), not room(nm, _, _).

next booking(nm, w) :- booking(nm, w), not delb(nm, w).
next booking(nm, w) :- route(rid, "book", nm), room(nm, c, n), form(rid, "who", w), okname(w), not booking(nm, w), n < c.

// create
outcome(rid, 400, "invalid room") :- route(rid, "create", _), not form(rid, "name", _).
outcome(rid, 400, "invalid room") :- route(rid, "create", _), form(rid, "name", _), not form(rid, "capacity", _).
outcome(rid, 400, "invalid room") :- route(rid, "create", _), form(rid, "name", nm), form(rid, "capacity", c), !good(nm, c).
outcome(rid, 409, "exists") :- route(rid, "create", _), form(rid, "name", nm), form(rid, "capacity", c), good(nm, c), room(nm, _, _).
outcome(rid, 201, "created") :- route(rid, "create", _), form(rid, "name", nm), form(rid, "capacity", c), good(nm, c), not room(nm, _, _).

// book
outcome(rid, 404, "no such room") :- route(rid, "book", nm), not room(nm, _, _).
outcome(rid, 400, "invalid name") :- route(rid, "book", nm), room(nm, _, _), not form(rid, "who", _).
outcome(rid, 400, "invalid name") :- route(rid, "book", nm), room(nm, _, _), form(rid, "who", w), !okname(w).
outcome(rid, 409, "already booked") :- route(rid, "book", nm), room(nm, _, _), form(rid, "who", w), okname(w), booking(nm, w).
outcome(rid, 409, "full") :- route(rid, "book", nm), room(nm, c, n), form(rid, "who", w), okname(w), not booking(nm, w), n >= c.
outcome(rid, 200, "booked " ++ show(n + 1) ++ "/" ++ show(c)) :- route(rid, "book", nm), room(nm, c, n), form(rid, "who", w), okname(w), not booking(nm, w), n < c.

// cancel
outcome(rid, 404, "no such room") :- route(rid, "cancel", nm), not room(nm, _, _).
outcome(rid, 404, "no such booking") :- route(rid, "cancel", nm), room(nm, _, _), not form(rid, "who", _).
outcome(rid, 404, "no such booking") :- route(rid, "cancel", nm), room(nm, _, _), form(rid, "who", w), not booking(nm, w).
outcome(rid, 404, "no such booking") :- route(rid, "cancel", nm), room(nm, _, n), form(rid, "who", w), booking(nm, w), n <= 0.
outcome(rid, 200, "cancelled " ++ show(n - 1) ++ "/" ++ show(c)) :- route(rid, "cancel", nm), room(nm, c, n), form(rid, "who", w), booking(nm, w), n > 0.

// list
rooms(rid, collect((nm, nm ++ " " ++ show(n) ++ "/" ++ show(c) ++ "\n"))) :- route(rid, "list", _), room(nm, c, n).
outcome(rid, 200, join(fold rs from nil<str> with (r, acc) => r.1 :: acc)) :- route(rid, "list", _), rooms(rid, rs).
outcome(rid, 200, "") :- route(rid, "list", _), not rooms(rid, _).

// show
people(rid, collect(w)) :- route(rid, "show", nm), booking(nm, w).
outcome(rid, 404, "no such room") :- route(rid, "show", nm), not room(nm, _, _).
outcome(rid, 200, nm ++ " " ++ show(n) ++ "/" ++ show(c) ++ "\n" ++ join(fold ws from nil<str> with (w, acc) => (w ++ "\n") :: acc)) :- route(rid, "show", nm), room(nm, c, n), people(rid, ws).
outcome(rid, 200, nm ++ " " ++ show(n) ++ "/" ++ show(c) ++ "\n") :- route(rid, "show", nm), room(nm, c, n), not people(rid, _).

// other methods
outcome(rid, 405, "method not allowed") :- tick(rid), request(rid, m, _), m != "GET", m != "POST", not route(rid, _, _).
