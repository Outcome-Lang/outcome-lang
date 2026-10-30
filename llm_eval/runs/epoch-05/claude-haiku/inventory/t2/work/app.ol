input  request(rid: int, method: str, path: str)
input  segment(rid: int, pos: int, seg: str)
input  form(rid: int, key: str, value: str)
input  tick(rid: int)
output response(rid: int, status: int, ctype: str, body: str)
key response(rid).
answers request(rid) by response(rid) else response(rid, 404, "text/plain; charset=utf-8", "not found").

state item(name: str, qty: int)
key item(name).
keep item.
always item(n, q) => length(n) > 0 && length(n) <= 40.
always item(n, q) => q >= 0 && q <= 1000000.

fn listing(rs: list<(str, str)>) = join(fold rs from nil<str> with (r, acc) => r.1 :: acc).

view listing_all(rs: list<(str, str)>)
listing_all(collect((n, n ++ " " ++ show(q) ++ "\n"))) :- item(n, q).

// GET /items
response(rid, 200, "text/plain; charset=utf-8", listing(rs)) :- request(rid, "GET", _), segment(rid, 0, "items"), not segment(rid, 1, _), listing_all(rs).
response(rid, 200, "text/plain; charset=utf-8", "") :- request(rid, "GET", _), segment(rid, 0, "items"), not segment(rid, 1, _), not listing_all(_).

// GET /items/NAME
response(rid, 200, "text/plain; charset=utf-8", n ++ " " ++ show(q)) :- request(rid, "GET", _), segment(rid, 0, "items"), segment(rid, 1, n), not segment(rid, 2, _), item(n, q).
response(rid, 404, "text/plain; charset=utf-8", "no such item") :- request(rid, "GET", _), segment(rid, 0, "items"), segment(rid, 1, n), not segment(rid, 2, _), not item(n, _).

// POST /items with fields name and qty
view create_ok(rid: int)
create_ok(rid) :- request(rid, "POST", _), segment(rid, 0, "items"), not segment(rid, 1, _), form(rid, "name", nm), form(rid, "qty", qs), length(nm) > 0, length(nm) <= 40, some(q) = int(qs), q >= 0, q <= 1000000.
add item(nm, q) :- request(rid, "POST", _), segment(rid, 0, "items"), not segment(rid, 1, _), tick(rid), form(rid, "name", nm), form(rid, "qty", qs), length(nm) > 0, length(nm) <= 40, some(q) = int(qs), q >= 0, q <= 1000000, not item(nm, _).
response(rid, 201, "text/plain; charset=utf-8", "created") :- request(rid, "POST", _), segment(rid, 0, "items"), not segment(rid, 1, _), form(rid, "name", nm), create_ok(rid), not item(nm, _).
response(rid, 409, "text/plain; charset=utf-8", "exists") :- request(rid, "POST", _), segment(rid, 0, "items"), not segment(rid, 1, _), form(rid, "name", nm), create_ok(rid), item(nm, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid item") :- request(rid, "POST", _), segment(rid, 0, "items"), not segment(rid, 1, _), not create_ok(rid).

// POST /items/NAME/add/N
view add_amt(rid: int, k: int)
key add_amt(rid).
add_amt(rid, k) :- request(rid, "POST", _), segment(rid, 0, "items"), segment(rid, 2, "add"), segment(rid, 3, s), not segment(rid, 4, _), some(k) = int(s), k >= 1.
response(rid, 404, "text/plain; charset=utf-8", "no such item") :- request(rid, "POST", _), segment(rid, 0, "items"), segment(rid, 1, nm), segment(rid, 2, "add"), segment(rid, 3, _), not segment(rid, 4, _), not item(nm, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid amount") :- request(rid, "POST", _), segment(rid, 0, "items"), segment(rid, 1, nm), segment(rid, 2, "add"), segment(rid, 3, _), not segment(rid, 4, _), item(nm, _), not add_amt(rid, _).
response(rid, 409, "text/plain; charset=utf-8", "too many") :- request(rid, "POST", _), segment(rid, 0, "items"), segment(rid, 1, nm), segment(rid, 2, "add"), segment(rid, 3, _), not segment(rid, 4, _), add_amt(rid, k), item(nm, q), q + k > 1000000.
response(rid, 200, "text/plain; charset=utf-8", show(q + k)) :- request(rid, "POST", _), segment(rid, 0, "items"), segment(rid, 1, nm), segment(rid, 2, "add"), segment(rid, 3, _), not segment(rid, 4, _), add_amt(rid, k), item(nm, q), q + k <= 1000000.
update item(nm, q + k) :- request(rid, "POST", _), segment(rid, 0, "items"), segment(rid, 1, nm), segment(rid, 2, "add"), segment(rid, 3, _), not segment(rid, 4, _), tick(rid), add_amt(rid, k), item(nm, q), q + k <= 1000000.

// POST /items/NAME/take/N
view take_amt(rid: int, k: int)
key take_amt(rid).
take_amt(rid, k) :- request(rid, "POST", _), segment(rid, 0, "items"), segment(rid, 2, "take"), segment(rid, 3, s), not segment(rid, 4, _), some(k) = int(s), k >= 1.
response(rid, 404, "text/plain; charset=utf-8", "no such item") :- request(rid, "POST", _), segment(rid, 0, "items"), segment(rid, 1, nm), segment(rid, 2, "take"), segment(rid, 3, _), not segment(rid, 4, _), not item(nm, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid amount") :- request(rid, "POST", _), segment(rid, 0, "items"), segment(rid, 1, nm), segment(rid, 2, "take"), segment(rid, 3, _), not segment(rid, 4, _), item(nm, _), not take_amt(rid, _).
response(rid, 409, "text/plain; charset=utf-8", "not enough") :- request(rid, "POST", _), segment(rid, 0, "items"), segment(rid, 1, nm), segment(rid, 2, "take"), segment(rid, 3, _), not segment(rid, 4, _), take_amt(rid, k), item(nm, q), k > q.
response(rid, 200, "text/plain; charset=utf-8", show(q - k)) :- request(rid, "POST", _), segment(rid, 0, "items"), segment(rid, 1, nm), segment(rid, 2, "take"), segment(rid, 3, _), not segment(rid, 4, _), take_amt(rid, k), item(nm, q), k <= q.
update item(nm, q - k) :- request(rid, "POST", _), segment(rid, 0, "items"), segment(rid, 1, nm), segment(rid, 2, "take"), segment(rid, 3, _), not segment(rid, 4, _), tick(rid), take_amt(rid, k), item(nm, q), k <= q.

// POST /items/NAME/delete
delete item(nm, _) :- request(rid, "POST", _), segment(rid, 0, "items"), segment(rid, 1, nm), segment(rid, 2, "delete"), not segment(rid, 3, _), tick(rid).
prefer delete item.
response(rid, 200, "text/plain; charset=utf-8", "deleted") :- request(rid, "POST", _), segment(rid, 0, "items"), segment(rid, 1, nm), segment(rid, 2, "delete"), not segment(rid, 3, _), item(nm, _).
response(rid, 404, "text/plain; charset=utf-8", "no such item") :- request(rid, "POST", _), segment(rid, 0, "items"), segment(rid, 1, nm), segment(rid, 2, "delete"), not segment(rid, 3, _), not item(nm, _).

// Any other method: 405
response(rid, 405, "text/plain; charset=utf-8", "method not allowed") :- request(rid, m, _), m != "GET", m != "POST".
