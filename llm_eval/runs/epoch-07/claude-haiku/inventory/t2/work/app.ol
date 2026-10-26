input  request(rid: int, method: str, path: str)
input  segment(rid: int, pos: int, seg: str)
input  form(rid: int, key: str, value: str)
output response(rid: int, status: int, ctype: str, body: str)
key response(rid).

state item(name: str, qty: int)
key item(name).
keep item.
prefer delete item.

always item(name, q) => length(name) > 0 && length(name) <= 40 && q >= 0 && q <= 1000000.

route GET "/items" => list_items.
route GET "/items/{name: str}" => get_item.
route POST "/items" form(name: str, qty: int) => new_item.
route POST "/items/{name: str}/add/{n: int}" => add_qty.
route POST "/items/{name: str}/take/{n: int}" => take_qty.
route POST "/items/{name: str}/delete" => remove_item.

fn body_of(rs: list<(str, str)>) = join(fold rs from nil<str> with (r, acc) => r.1 :: acc).

// GET /items
view listing(rid: int, rows: list<(str, str)>)
listing(rid, collect((name, name ++ " " ++ show(q) ++ "\n"))) :- list_items(rid), item(name, q).
response(rid, 200, "text/plain; charset=utf-8", body_of(rs)) :- list_items(rid), listing(rid, rs).
response(rid, 200, "text/plain; charset=utf-8", "") :- list_items(rid), not listing(rid, _).

// GET /items/NAME
response(rid, 200, "text/plain; charset=utf-8", name ++ " " ++ show(q)) :- get_item(rid, name), item(name, q).
response(rid, 404, "text/plain; charset=utf-8", "no such item") :- get_item(rid, name), not item(name, _).

// POST /items
add item(name, qty) :- new_item(rid, name, qty), length(name) > 0, length(name) <= 40, qty >= 0, qty <= 1000000, not item(name, _).
response(rid, 201, "text/plain; charset=utf-8", "created") :- new_item(rid, name, qty), length(name) > 0, length(name) <= 40, qty >= 0, qty <= 1000000, not item(name, _).
response(rid, 409, "text/plain; charset=utf-8", "exists") :- new_item(rid, name, qty), length(name) > 0, length(name) <= 40, qty >= 0, qty <= 1000000, item(name, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid item") :- new_item#bad(rid).
response(rid, 400, "text/plain; charset=utf-8", "invalid item") :- new_item(rid, name, _), length(name) < 1.
response(rid, 400, "text/plain; charset=utf-8", "invalid item") :- new_item(rid, name, _), length(name) > 40.
response(rid, 400, "text/plain; charset=utf-8", "invalid item") :- new_item(rid, _, qty), qty < 0.
response(rid, 400, "text/plain; charset=utf-8", "invalid item") :- new_item(rid, _, qty), qty > 1000000.

// POST /items/NAME/add/N
response(rid, 404, "text/plain; charset=utf-8", "no such item") :- add_qty#bad(rid, name), not item(name, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid amount") :- add_qty#bad(rid, name), item(name, _).
response(rid, 404, "text/plain; charset=utf-8", "no such item") :- add_qty(rid, name, _), not item(name, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid amount") :- add_qty(rid, name, n), item(name, _), n < 1.
response(rid, 409, "text/plain; charset=utf-8", "too many") :- add_qty(rid, name, n), item(name, q), n >= 1, q + n > 1000000.
response(rid, 200, "text/plain; charset=utf-8", show(q + n)) :- add_qty(rid, name, n), item(name, q), n >= 1, q + n <= 1000000.
update item(name, q + n) :- add_qty(rid, name, n), item(name, q), n >= 1, q + n <= 1000000.

// POST /items/NAME/take/N
response(rid, 404, "text/plain; charset=utf-8", "no such item") :- take_qty#bad(rid, name), not item(name, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid amount") :- take_qty#bad(rid, name), item(name, _).
response(rid, 404, "text/plain; charset=utf-8", "no such item") :- take_qty(rid, name, _), not item(name, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid amount") :- take_qty(rid, name, n), item(name, _), n < 1.
response(rid, 409, "text/plain; charset=utf-8", "not enough") :- take_qty(rid, name, n), item(name, q), n >= 1, n > q.
response(rid, 200, "text/plain; charset=utf-8", show(q - n)) :- take_qty(rid, name, n), item(name, q), n >= 1, n <= q.
update item(name, q - n) :- take_qty(rid, name, n), item(name, q), n >= 1, n <= q, not add_qty(_, name, _).

// POST /items/NAME/delete
delete item(name, q) :- remove_item(_, name), item(name, q).
response(rid, 200, "text/plain; charset=utf-8", "deleted") :- remove_item(rid, name), item(name, _).
response(rid, 404, "text/plain; charset=utf-8", "no such item") :- remove_item(rid, name), not item(name, _).

// Anything else: 404, or 405 for a method no route uses.
view odd_method(rid: int)
odd_method(rid) :- request(rid, m, _), m != "GET", m != "POST".
response(rid, 404, "text/plain; charset=utf-8", "not found") :- unrouted(rid), not odd_method(rid).
response(rid, 405, "text/plain; charset=utf-8", "method not allowed") :- unrouted(rid), odd_method(rid).
