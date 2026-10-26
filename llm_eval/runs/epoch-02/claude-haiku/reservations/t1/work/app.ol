input request(rid: int, method: str, path: str).
input segment(rid: int, pos: int, seg: str).
input form(rid: int, key: str, value: str).
output response(rid: int, status: int, ctype: str, body: str).

state room(nm: str, c: int, n: int).
state booking(nm: str, who: str).
key room(nm).
key booking(nm, who).
key response(rid).

always room(nm, c, n) => len(nm) >= 1 && len(nm) <= 30 && c >= 1 && c <= 100 && n >= 0 && n <= c.
always booking(nm, w) => len(w) >= 1 && len(w) <= 30.

answers request(rid) by response(rid)
  else response(rid, 404, "text/plain; charset=utf-8", "not found").

// ---- create a room ----
view newroom(rid: int, nm: str, c: int)
newroom(rid, nm, c) :- request(rid, "POST", _), segment(rid, 0, "rooms"), not segment(rid, 1, _),
  form(rid, "name", nm), form(rid, "capacity", cs),
  c = int(cs), show(c) == cs, c >= 1, c <= 100, len(nm) >= 1, len(nm) <= 30.

next room(nm, c, 0) :- newroom(_, nm, c), not room(nm, _, _).

response(rid, 400, "text/plain; charset=utf-8", "invalid room") :- request(rid, "POST", _), segment(rid, 0, "rooms"), not segment(rid, 1, _), not newroom(rid, _, _).
response(rid, 409, "text/plain; charset=utf-8", "exists") :- request(rid, "POST", _), segment(rid, 0, "rooms"), not segment(rid, 1, _), newroom(rid, nm, _), room(nm, _, _).
response(rid, 201, "text/plain; charset=utf-8", "created") :- request(rid, "POST", _), segment(rid, 0, "rooms"), not segment(rid, 1, _), newroom(rid, nm, _), not room(nm, _, _).

// ---- book ----
view validwho(rid: int, w: str)
validwho(rid, w) :- form(rid, "who", w), len(w) >= 1, len(w) <= 30.

view bookok(rid: int, nm: str, w: str, c: int, n2: int)
bookok(rid, nm, w, c, n2) :- request(rid, "POST", _), segment(rid, 0, "rooms"), segment(rid, 1, nm),
  segment(rid, 2, "book"), not segment(rid, 3, _),
  validwho(rid, w), room(nm, c, n), not booking(nm, w), n < c, n2 = n + 1, n2 <= c, n2 >= 1.

next room(nm, c, n2) :- bookok(_, nm, _, c, n2), not newroom(_, nm, _).
next booking(nm, w) :- bookok(_, nm, w, _, _).

response(rid, 404, "text/plain; charset=utf-8", "not found") :- request(rid, "POST", _), segment(rid, 0, "rooms"), segment(rid, 1, nm), segment(rid, 2, "book"), not segment(rid, 3, _), not room(nm, _, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid name") :- request(rid, "POST", _), segment(rid, 0, "rooms"), segment(rid, 1, nm), segment(rid, 2, "book"), not segment(rid, 3, _), room(nm, _, _), not validwho(rid, _).
response(rid, 409, "text/plain; charset=utf-8", "already booked") :- request(rid, "POST", _), segment(rid, 0, "rooms"), segment(rid, 1, nm), segment(rid, 2, "book"), not segment(rid, 3, _), room(nm, _, _), validwho(rid, w), booking(nm, w).
response(rid, 409, "text/plain; charset=utf-8", "full") :- request(rid, "POST", _), segment(rid, 0, "rooms"), segment(rid, 1, nm), segment(rid, 2, "book"), not segment(rid, 3, _), validwho(rid, w), room(nm, c, n), not booking(nm, w), n >= c.
response(rid, 200, "text/plain; charset=utf-8", "booked " ++ show(n2) ++ "/" ++ show(c)) :- request(rid, "POST", _), segment(rid, 0, "rooms"), segment(rid, 1, nm), segment(rid, 2, "book"), not segment(rid, 3, _), room(nm, c, n), validwho(rid, w), not booking(nm, w), n < c, n2 = n + 1.

// ---- cancel ----
view cancelok(rid: int, nm: str, w: str, c: int, n2: int)
cancelok(rid, nm, w, c, n2) :- request(rid, "POST", _), segment(rid, 0, "rooms"), segment(rid, 1, nm),
  segment(rid, 2, "cancel"), not segment(rid, 3, _),
  form(rid, "who", w), room(nm, c, n), booking(nm, w), n >= 1, n2 = n - 1, n2 >= 0, n2 < c.

next room(nm, c, n2) :- cancelok(_, nm, _, c, n2), not newroom(_, nm, _), not bookok(_, nm, _, _, _).
next booking(nm, w) :- booking(nm, w), not cancelok(_, nm, w, _, _).
next room(nm, c, n) :- room(nm, c, n), not bookok(_, nm, _, _, _), not cancelok(_, nm, _, _, _).

response(rid, 200, "text/plain; charset=utf-8", "cancelled " ++ show(n2) ++ "/" ++ show(c)) :- request(rid, "POST", _), segment(rid, 0, "rooms"), segment(rid, 1, nm), segment(rid, 2, "cancel"), not segment(rid, 3, _), cancelok(rid, nm, _, c, n2).
response(rid, 404, "text/plain; charset=utf-8", "not found") :- request(rid, "POST", _), segment(rid, 0, "rooms"), segment(rid, 1, nm), segment(rid, 2, "cancel"), not segment(rid, 3, _), not cancelok(rid, _, _, _, _).

// ---- list rooms ----
view roomlist(rid: int, rows: list<(str, str)>)
roomlist(rid, collect((nm, line))) :- request(rid, "GET", _), segment(rid, 0, "rooms"), not segment(rid, 1, _),
  room(nm, c, n), line = nm ++ " " ++ show(n) ++ "/" ++ show(c) ++ "\n".

response(rid, 200, "text/plain; charset=utf-8", join(fold rows from nil<str> with (r, acc) => r.1 :: acc)) :- request(rid, "GET", _), not request(rid, "POST", _), segment(rid, 0, "rooms"), not segment(rid, 1, _), roomlist(rid, rows).
response(rid, 200, "text/plain; charset=utf-8", "") :- request(rid, "GET", _), not request(rid, "POST", _), segment(rid, 0, "rooms"), not segment(rid, 1, _), not roomlist(rid, _).

// ---- one room ----
view bookers(rid: int, nm: str, names: list<str>)
bookers(rid, nm, collect(w)) :- request(rid, "GET", _), segment(rid, 0, "rooms"), segment(rid, 1, nm),
  not segment(rid, 2, _), booking(nm, w).

response(rid, 404, "text/plain; charset=utf-8", "not found") :- request(rid, "GET", _), not request(rid, "POST", _), segment(rid, 0, "rooms"), segment(rid, 1, nm), not segment(rid, 2, _), not room(nm, _, _).
response(rid, 200, "text/plain; charset=utf-8", head ++ body) :- request(rid, "GET", _), not request(rid, "POST", _), segment(rid, 0, "rooms"), segment(rid, 1, nm), not segment(rid, 2, _),
  room(nm, c, n), bookers(rid, nm, names),
  head = nm ++ " " ++ show(n) ++ "/" ++ show(c) ++ "\n",
  body = join(fold names from nil<str> with (w, acc) => (w ++ "\n") :: acc).
response(rid, 200, "text/plain; charset=utf-8", nm ++ " " ++ show(n) ++ "/" ++ show(c) ++ "\n") :- request(rid, "GET", _), not request(rid, "POST", _), segment(rid, 0, "rooms"), segment(rid, 1, nm), not segment(rid, 2, _), room(nm, c, n), not bookers(rid, nm, _).

// ---- other methods ----
response(rid, 405, "text/plain; charset=utf-8", "method not allowed") :- request(rid, m, _), m != "GET", m != "POST", not request(rid, "GET", _), not request(rid, "POST", _).
