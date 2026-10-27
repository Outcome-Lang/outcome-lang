input  request(rid: int, method: str, path: str)
input  segment(rid: int, pos: int, seg: str)
input  form(rid: int, key: str, value: str)
input  tick(rid: int)
output response(rid: int, status: int, ctype: str, body: str)
key response(rid).

state item(name: str, qty: int)
key item(name).
keep item.
prefer delete item.
always item(n, q) => q >= 0 && q <= 1000000.
always item(n, q) => length(n) > 0 && length(n) <= 40.

fn line(r: (str, int)) = r.0 ++ " " ++ show(r.1) ++ "\n".
fn listing_body(rs: list<(str, int)>) = join(fold rs from nil<str> with (r, acc) => line(r) :: acc).

// GET /items
view list_req(rid: int)
list_req(rid) :- request(rid, "GET", _), segment(rid, 0, "items"), not segment(rid, 1, _).
view listing(rid: int, rs: list<(str, int)>)
listing(rid, collect((n, q))) :- list_req(rid), item(n, q).
response(rid, 200, "text/plain; charset=utf-8", listing_body(rs)) :- list_req(rid), listing(rid, rs).
response(rid, 200, "text/plain; charset=utf-8", "") :- list_req(rid), not listing(rid, _).

// GET /items/NAME
view get_req(rid: int, n: str)
get_req(rid, n) :- request(rid, "GET", _), segment(rid, 0, "items"), segment(rid, 1, n), not segment(rid, 2, _).
response(rid, 200, "text/plain; charset=utf-8", n ++ " " ++ show(q)) :- get_req(rid, n), item(n, q).
response(rid, 404, "text/plain; charset=utf-8", "no such item") :- get_req(rid, n), not item(n, _).

// POST /items
view create_req(rid: int, n: str, q: int)
create_req(rid, n, q) :- request(rid, "POST", _), segment(rid, 0, "items"), not segment(rid, 1, _), form(rid, "name", n), form(rid, "qty", s), some(q) = int(s), length(n) > 0, length(n) <= 40, q >= 0, q <= 1000000.
view create_bad(rid: int)
create_bad(rid) :- request(rid, "POST", _), segment(rid, 0, "items"), not segment(rid, 1, _), not create_req(rid, _, _).
add item(n, q) :- create_req(rid, n, q), tick(rid).
response(rid, 201, "text/plain; charset=utf-8", "created") :- request(rid, "POST", _), segment(rid, 0, "items"), not segment(rid, 1, _), create_req(rid, n, _), not item(n, _).
response(rid, 409, "text/plain; charset=utf-8", "exists") :- request(rid, "POST", _), segment(rid, 0, "items"), not segment(rid, 1, _), create_req(rid, n, _), item(n, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid item") :- create_bad(rid).

// POST /items/NAME/add/N and /items/NAME/take/N
view add_seg(rid: int, n: str, s: str)
add_seg(rid, n, s) :- request(rid, "POST", _), segment(rid, 0, "items"), segment(rid, 1, n), segment(rid, 2, "add"), segment(rid, 3, s), not segment(rid, 4, _).
view add_req(rid: int, n: str, k: int)
add_req(rid, n, k) :- add_seg(rid, n, s), some(k) = int(s), k >= 1, k <= 1000000.
key add_req(rid).
view added(rid: int, n: str, q2: int)
added(rid, n, q2) :- add_req(rid, n, k), item(n, q), q2 = q + k, q2 <= 1000000.
key added(rid).
update item(n, q2) :- added(rid, n, q2), tick(rid), q2 >= 0, q2 <= 1000000.
response(rid, 200, "text/plain; charset=utf-8", show(q2)) :- added(rid, n, q2), add_seg(rid, n, _).
response(rid, 409, "text/plain; charset=utf-8", "too many") :- add_req(rid, n, _), add_seg(rid, n, _), item(n, _), not added(rid, n, _).
response(rid, 404, "text/plain; charset=utf-8", "no such item") :- add_seg(rid, n, _), not item(n, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid amount") :- add_seg(rid, n, _), item(n, _), not add_req(rid, n, _).

view take_seg(rid: int, n: str, s: str)
take_seg(rid, n, s) :- request(rid, "POST", _), segment(rid, 0, "items"), segment(rid, 1, n), segment(rid, 2, "take"), segment(rid, 3, s), not segment(rid, 4, _).
view take_req(rid: int, n: str, k: int)
take_req(rid, n, k) :- take_seg(rid, n, s), some(k) = int(s), k >= 1, k <= 1000000.
key take_req(rid).
view taken(rid: int, n: str, q2: int)
taken(rid, n, q2) :- take_req(rid, n, k), item(n, q), k <= q, q2 = q - k.
key taken(rid).
update item(n, q2) :- taken(rid, n, q2), not added(rid, _, _), tick(rid), q2 >= 0, q2 <= 1000000.
response(rid, 200, "text/plain; charset=utf-8", show(q2)) :- taken(rid, n, q2), take_seg(rid, n, _).
response(rid, 409, "text/plain; charset=utf-8", "not enough") :- take_req(rid, n, _), take_seg(rid, n, _), item(n, _), not taken(rid, n, _).
response(rid, 404, "text/plain; charset=utf-8", "no such item") :- take_seg(rid, n, _), not item(n, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid amount") :- take_seg(rid, n, _), item(n, _), not take_req(rid, n, _).

// POST /items/NAME/delete
view del_req(rid: int, n: str)
del_req(rid, n) :- request(rid, "POST", _), segment(rid, 0, "items"), segment(rid, 1, n), segment(rid, 2, "delete"), not segment(rid, 3, _).
delete item(n, _) :- del_req(rid, n), tick(rid).
response(rid, 200, "text/plain; charset=utf-8", "deleted") :- del_req(rid, n), item(n, _).
response(rid, 404, "text/plain; charset=utf-8", "no such item") :- del_req(rid, n), not item(n, _).

// 405 for a method no route uses; every other request gets the default 404
response(rid, 405, "text/plain; charset=utf-8", "method not allowed") :- request(rid, m, _), m != "GET", m != "POST".

answers request(rid) by response(rid) else response(rid, 404, "text/plain; charset=utf-8", "not found").
