input  request(rid: int, method: str, path: str)
input  segment(rid: int, pos: int, seg: str)
input  form(rid: int, key: str, value: str)
output response(rid: int, status: int, ctype: str, body: str)
key response(rid).

state item(name: str, qty: int)
key item(name).
keep item.
prefer delete item.

always item(n, q) => length(n) > 0 && length(n) <= 40 && q >= 0 && q <= 1000000.

route GET "/items" => list_items.
route GET "/items/{name: str}" => get_item.
route POST "/items" form(name: str, qty: int) => create.
route POST "/items/{name: str}/add/{n: int}" => add_amt.
route POST "/items/{name: str}/take/{n: int}" => take_amt.
route POST "/items/{name: str}/delete" => del_item.

// GET /items
view listing(rid: int, rows: list<(str, int)>)
listing(rid, collect((n, q))) :- list_items(rid), item(n, q).
response(rid, 200, "text/plain; charset=utf-8", join(fold rows from nil<str> with (r, acc) => (r.0 ++ " " ++ show(r.1) ++ "\n") :: acc)) :- list_items(rid), listing(rid, rows).
response(rid, 200, "text/plain; charset=utf-8", "") :- list_items(rid), not listing(rid, _).

// GET /items/NAME
response(rid, 200, "text/plain; charset=utf-8", n ++ " " ++ show(q)) :- get_item(rid, n), item(n, q).
response(rid, 404, "text/plain; charset=utf-8", "no such item") :- get_item(rid, n), not item(n, _).

// POST /items
add item(n, q) :- create(_, n, q), q >= 0, q <= 1000000, length(n) > 0, length(n) <= 40, not item(n, _).
response(rid, 201, "text/plain; charset=utf-8", "created") :- create(rid, n, q), q >= 0, q <= 1000000, length(n) > 0, length(n) <= 40, not item(n, _).
response(rid, 409, "text/plain; charset=utf-8", "exists") :- create(rid, n, q), q >= 0, q <= 1000000, length(n) > 0, length(n) <= 40, item(n, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid item") :- create#bad(rid).
response(rid, 400, "text/plain; charset=utf-8", "invalid item") :- create(rid, _, q), q < 0.
response(rid, 400, "text/plain; charset=utf-8", "invalid item") :- create(rid, _, q), q > 1000000.
response(rid, 400, "text/plain; charset=utf-8", "invalid item") :- create(rid, n, _), length(n) < 1.
response(rid, 400, "text/plain; charset=utf-8", "invalid item") :- create(rid, n, _), length(n) > 40.

// POST /items/NAME/add/N
response(rid, 404, "text/plain; charset=utf-8", "no such item") :- add_amt(rid, n, _), not item(n, _).
response(rid, 404, "text/plain; charset=utf-8", "no such item") :- add_amt#bad(rid, n), not item(n, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid amount") :- add_amt(rid, n, k), k < 1, item(n, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid amount") :- add_amt#bad(rid, n), item(n, _).
response(rid, 409, "text/plain; charset=utf-8", "too many") :- add_amt(rid, n, k), k >= 1, item(n, q), q + k > 1000000.
response(rid, 200, "text/plain; charset=utf-8", show(q + k)) :- add_amt(rid, n, k), k >= 1, item(n, q), q + k <= 1000000.
update item(n, q + k) :- add_amt(rid, n, k), k >= 1, item(n, q), q + k <= 1000000.

// POST /items/NAME/take/N
response(rid, 404, "text/plain; charset=utf-8", "no such item") :- take_amt(rid, n, _), not item(n, _).
response(rid, 404, "text/plain; charset=utf-8", "no such item") :- take_amt#bad(rid, n), not item(n, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid amount") :- take_amt(rid, n, k), k < 1, item(n, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid amount") :- take_amt#bad(rid, n), item(n, _).
response(rid, 409, "text/plain; charset=utf-8", "not enough") :- take_amt(rid, n, k), k >= 1, item(n, q), k > q.
response(rid, 200, "text/plain; charset=utf-8", show(q - k)) :- take_amt(rid, n, k), k >= 1, item(n, q), k <= q.
update item(n, q - k) :- take_amt(rid, n, k), not add_amt(_, n, _), k >= 1, item(n, q), k <= q.

// POST /items/NAME/delete
response(rid, 200, "text/plain; charset=utf-8", "deleted") :- del_item(rid, n), item(n, _).
response(rid, 404, "text/plain; charset=utf-8", "no such item") :- del_item(rid, n), not item(n, _).
delete item(n, q) :- del_item(_, n), item(n, q).

// Anything else: 404, or 405 for a method no route uses.
view odd_method(rid: int)
odd_method(rid) :- request(rid, m, _), m != "GET", m != "POST".
response(rid, 404, "text/plain; charset=utf-8", "not found") :- unrouted(rid), not odd_method(rid).
response(rid, 405, "text/plain; charset=utf-8", "method not allowed") :- unrouted(rid), odd_method(rid).
