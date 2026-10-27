input request(rid: int, method: str, path: str)
input segment(rid: int, pos: int, seg: str)
input form(rid: int, key: str, value: str)
input tick(rid: int)
output response(rid: int, status: int, ctype: str, body: str)

state room(rname: str, cap: int, cnt: int)
state booking(rname: str, who: str)

key room(rname).
view cur(rid: int)
cur(rid) :- tick(rid).
key cur().
key booking(rname, who).
key response(rid).
answers request(rid) by response(rid).
always room(n, c, m) => c >= 1 && c <= 100 && m >= 0 && m <= c.

fn is_digit(ch: str) = ch == "0" || ch == "1" || ch == "2" || ch == "3" || ch == "4" || ch == "5" || ch == "6" || ch == "7" || ch == "8" || ch == "9".
fn digits_only(s: str) = fold chars(s) from true with (ch, acc) => acc && is_digit(ch).
fn numstr(s: str) = len(s) >= 1 && digits_only(s) && (!starts_with(s, "0") || len(s) == 1).

view route(rid: int, kind: str)
route(rid, "create") :- tick(rid), request(rid, "POST", _), segment(rid, 0, "rooms"), not segment(rid, 1, _).
route(rid, "book") :- tick(rid), request(rid, "POST", _), segment(rid, 0, "rooms"), segment(rid, 1, _), segment(rid, 2, "book"), not segment(rid, 3, _).
route(rid, "cancel") :- tick(rid), request(rid, "POST", _), segment(rid, 0, "rooms"), segment(rid, 1, _), segment(rid, 2, "cancel"), not segment(rid, 3, _).
route(rid, "list") :- tick(rid), request(rid, "GET", _), segment(rid, 0, "rooms"), not segment(rid, 1, _).
route(rid, "detail") :- tick(rid), request(rid, "GET", _), segment(rid, 0, "rooms"), segment(rid, 1, _), not segment(rid, 2, _).
key route(rid).

view who_ok(rid: int, w: str)
who_ok(rid, w) :- form(rid, "who", w), len(w) >= 1, len(w) <= 30.
key who_ok(rid).

view create_valid(rid: int, n: str, k: int)
create_valid(rid, n, k) :- route(rid, "create"), form(rid, "name", n), len(n) >= 1, len(n) <= 30, form(rid, "capacity", c), numstr(c), k = int(c), k >= 1, k <= 100.
key create_valid(rid).

view book_ok(rid: int, n: str, w: str, c: int, m: int)
book_ok(rid, n, w, c, m) :- route(rid, "book"), segment(rid, 1, n), who_ok(rid, w), room(n, c, m), m < c, not booking(n, w).
key book_ok(rid).

view cancel_ok(rid: int, n: str, w: str, c: int, m: int)
cancel_ok(rid, n, w, c, m) :- route(rid, "cancel"), segment(rid, 1, n), who_ok(rid, w), booking(n, w), room(n, c, m), m >= 1.
key cancel_ok(rid).

view touched(n: str)
touched(n) :- book_ok(_, n, _, _, _).
touched(n) :- cancel_ok(_, n, _, _, _).

view rooms_list(rid: int, rows: list<(str, int, int)>)
rooms_list(rid, collect((n, c, m))) :- route(rid, "list"), room(n, c, m).

view bookers(rid: int, names: list<str>)
bookers(rid, collect(w)) :- route(rid, "detail"), segment(rid, 1, n), booking(n, w).

view outcome(rid: int, status: int, body: str)
key outcome(rid).
outcome(rid, 400, "invalid room") :- route(rid, "create"), not create_valid(rid, _, _).
outcome(rid, 409, "exists") :- route(rid, "create"), create_valid(rid, n, _), room(n, _, _).
outcome(rid, 201, "created") :- route(rid, "create"), create_valid(rid, n, _), not room(n, _, _).

outcome(rid, 404, "not found") :- route(rid, "book"), segment(rid, 1, n), not room(n, _, _), not book_ok(rid, _, _, _, _).
outcome(rid, 400, "invalid name") :- route(rid, "book"), segment(rid, 1, n), room(n, _, _), not who_ok(rid, _), not book_ok(rid, _, _, _, _).
outcome(rid, 409, "already booked") :- route(rid, "book"), segment(rid, 1, n), room(n, _, _), who_ok(rid, w), booking(n, w).
outcome(rid, 409, "full") :- route(rid, "book"), segment(rid, 1, n), room(n, c, m), m >= c, who_ok(rid, w), not booking(n, w).
outcome(rid, 200, body) :- route(rid, "book"), segment(rid, 1, n), who_ok(rid, w), room(n, c, m), m < c, not booking(n, w), body = "booked " ++ show(m + 1) ++ "/" ++ show(c).

outcome(rid, 200, body) :- route(rid, "cancel"), cancel_ok(rid, _, _, c, m), body = "cancelled " ++ show(m - 1) ++ "/" ++ show(c).
outcome(rid, 404, "not found") :- route(rid, "cancel"), not cancel_ok(rid, _, _, _, _).

outcome(rid, 200, body) :- route(rid, "list"), rooms_list(rid, rows), body = join(fold rows from nil<str> with (r, acc) => (r.0 ++ " " ++ show(r.1.1) ++ "/" ++ show(r.1.0) ++ "\n") :: acc).
outcome(rid, 200, "") :- route(rid, "list"), not rooms_list(rid, _).

outcome(rid, 404, "not found") :- route(rid, "detail"), segment(rid, 1, n), not room(n, _, _).
outcome(rid, 200, body) :- route(rid, "detail"), segment(rid, 1, n), room(n, c, m), bookers(rid, ws), body = n ++ " " ++ show(m) ++ "/" ++ show(c) ++ "\n" ++ join(fold ws from nil<str> with (w, acc) => (w ++ "\n") :: acc).
outcome(rid, 200, body) :- route(rid, "detail"), segment(rid, 1, n), room(n, c, m), not bookers(rid, _), body = n ++ " " ++ show(m) ++ "/" ++ show(c) ++ "\n".

next room(n, k, 0) :- cur(rid), route(rid, "create"), form(rid, "name", n), len(n) >= 1, len(n) <= 30, form(rid, "capacity", c), numstr(c), k = int(c), k >= 1, k <= 100, not room(n, _, _).
next room(n, c, m + 1) :- cur(rid), route(rid, "book"), segment(rid, 1, n), who_ok(rid, w), room(n, c, m), m < c, not booking(n, w), touched(n).
next room(n, c, m - 1) :- cur(rid), route(rid, "cancel"), segment(rid, 1, n), who_ok(rid, w), booking(n, w), room(n, c, m), m >= 1, touched(n).
next room(n, c, m) :- room(n, c, m), not touched(n).

next booking(n, w) :- cur(rid), route(rid, "book"), segment(rid, 1, n), who_ok(rid, w), room(n, c, m), m < c, not booking(n, w).
next booking(n, w) :- booking(n, w), not cancel_ok(_, n, w, _, _).

response(rid, s, "text/plain; charset=utf-8", b) :- outcome(rid, s, b).
response(rid, 405, "text/plain; charset=utf-8", "method not allowed") :- request(rid, m, _), m != "GET", m != "POST", not outcome(rid, _, _).
response(rid, 404, "text/plain; charset=utf-8", "not found") :- request(rid, m, _), m == "GET" || m == "POST", not outcome(rid, _, _).
