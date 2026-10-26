input  request(rid: int, method: str, path: str)
input  segment(rid: int, pos: int, seg: str)
input  form(rid: int, key: str, value: str)
output response(rid: int, status: int, ctype: str, body: str)
key response(rid).

// An item: its name (non-empty, at most 40 characters) and its quantity (0 to 1000000).
state item(name: str, qty: int)
key item(name).
keep item.
always item(name, qty) => length(name) > 0 && length(name) <= 40 && qty >= 0 && qty <= 1000000.

route GET "/items" => list_items.
route GET "/items/{name: str}" => get_item.
route POST "/items" form(name: str, qty: int) => create_item.
route POST "/items/{name: str}/add/{n: int}" => add_item.
route POST "/items/{name: str}/take/{n: int}" => take_item.
route POST "/items/{name: str}/delete" => remove_item.

// POST /items: a missing field or a qty that is not an int is create_item#bad (400).
add item(name, q) :- create_item(rid, name, q), length(name) > 0, length(name) <= 40, q >= 0, q <= 1000000, not item(name, _).
response(rid, 201, "text/plain; charset=utf-8", "created") :- create_item(rid, name, q), length(name) > 0, length(name) <= 40, q >= 0, q <= 1000000, not item(name, _).
response(rid, 409, "text/plain; charset=utf-8", "exists") :- create_item(rid, name, q), length(name) > 0, length(name) <= 40, q >= 0, q <= 1000000, item(name, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid item") :- create_item#bad(rid).
response(rid, 400, "text/plain; charset=utf-8", "invalid item") :- create_item(rid, name, _), length(name) < 1.
response(rid, 400, "text/plain; charset=utf-8", "invalid item") :- create_item(rid, name, _), length(name) > 40.
response(rid, 400, "text/plain; charset=utf-8", "invalid item") :- create_item(rid, _, q), q < 0.
response(rid, 400, "text/plain; charset=utf-8", "invalid item") :- create_item(rid, _, q), q > 1000000.

// GET /items
view listing(rid: int, rows: list<(str, int)>)
listing(rid, collect((name, qty))) :- list_items(rid), item(name, qty).
response(rid, 200, "text/plain; charset=utf-8", join(fold rows from nil<str> with (r, acc) => (r.0 ++ " " ++ show(r.1) ++ "\n") :: acc)) :- list_items(rid), listing(rid, rows).
response(rid, 200, "text/plain; charset=utf-8", "") :- list_items(rid), not listing(rid, _).

// GET /items/NAME
response(rid, 200, "text/plain; charset=utf-8", name ++ " " ++ show(q)) :- get_item(rid, name), item(name, q).
response(rid, 404, "text/plain; charset=utf-8", "no such item") :- get_item(rid, name), not item(name, _).

// POST /items/NAME/add/N
response(rid, 404, "text/plain; charset=utf-8", "no such item") :- add_item#bad(rid, name), not item(name, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid amount") :- add_item#bad(rid, name), item(name, _).
response(rid, 404, "text/plain; charset=utf-8", "no such item") :- add_item(rid, name, _), not item(name, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid amount") :- add_item(rid, name, n), n < 1, item(name, _).
response(rid, 409, "text/plain; charset=utf-8", "too many") :- add_item(rid, name, n), item(name, q), n >= 1, q + n > 1000000.
response(rid, 200, "text/plain; charset=utf-8", show(q + n)) :- add_item(rid, name, n), item(name, q), n >= 1, q + n <= 1000000.
update item(name, q + n) :- add_item(_, name, n), item(name, q), n >= 1, q + n <= 1000000.

// POST /items/NAME/take/N
response(rid, 404, "text/plain; charset=utf-8", "no such item") :- take_item#bad(rid, name), not item(name, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid amount") :- take_item#bad(rid, name), item(name, _).
response(rid, 404, "text/plain; charset=utf-8", "no such item") :- take_item(rid, name, _), not item(name, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid amount") :- take_item(rid, name, n), n < 1, item(name, _).
response(rid, 409, "text/plain; charset=utf-8", "not enough") :- take_item(rid, name, n), item(name, q), n >= 1, n > q.
response(rid, 200, "text/plain; charset=utf-8", show(q - n)) :- take_item(rid, name, n), item(name, q), n >= 1, n <= q.
update item(name, q - n) :- take_item(_, name, n), item(name, q), n >= 1, n <= q, not add_item(_, name, _).

// POST /items/NAME/delete
response(rid, 200, "text/plain; charset=utf-8", "deleted") :- remove_item(rid, name), item(name, _).
response(rid, 404, "text/plain; charset=utf-8", "no such item") :- remove_item(rid, name), not item(name, _).
delete item(name, _) :- remove_item(_, name).
prefer delete item.

// Anything else: 404, or 405 for a method no route uses.
view odd_method(rid: int)
odd_method(rid) :- request(rid, m, _), m != "GET", m != "POST".
response(rid, 404, "text/plain; charset=utf-8", "not found") :- unrouted(rid), not odd_method(rid).
response(rid, 405, "text/plain; charset=utf-8", "method not allowed") :- unrouted(rid), odd_method(rid).
