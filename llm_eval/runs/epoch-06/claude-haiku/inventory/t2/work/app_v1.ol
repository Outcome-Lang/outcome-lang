input  request(rid: int, method: str, path: str)
input  segment(rid: int, pos: int, seg: str)
input  form(rid: int, key: str, value: str)
output response(rid: int, status: int, ctype: str, body: str)
key response(rid).
answers request(rid) by response(rid) else response(rid, 404, "text/plain; charset=utf-8", "not found").

state item(name: str, qty: int)
key item(name).
keep item.
prefer delete item.

always item(name, q) => length(name) > 0 && length(name) <= 40 && q >= 0 && q <= 1000000.

route GET "/items" => list_items.
route GET "/items/{name: str}" => get_item.
route POST "/items" form(name: str, qty: str) => create_item.
route POST "/items/{name: str}/add/{amt: str}" => add_qty.
route POST "/items/{name: str}/take/{amt: str}" => take_qty.
route POST "/items/{name: str}/delete" => delete_item.

// GET /items
view listing(rid: int, rows: list<(str, str)>)
listing(rid, collect((name, name ++ " " ++ show(q) ++ "\n"))) :- list_items(rid), item(name, q).
response(rid, 200, "text/plain; charset=utf-8", join(fold rs from nil<str> with (r, acc) => r.1 :: acc)) :- list_items(rid), listing(rid, rs).
response(rid, 200, "text/plain; charset=utf-8", "") :- list_items(rid), not listing(rid, _).

// GET /items/NAME
response(rid, 200, "text/plain; charset=utf-8", name ++ " " ++ show(q)) :- get_item(rid, name), item(name, q).
response(rid, 404, "text/plain; charset=utf-8", "not found") :- get_item(rid, name), not item(name, _).

// POST /items
view new_item(rid: int, name: str, q: int)
new_item(rid, name, q) :- create_item(rid, name, qs), some(q) = int(qs), q >= 0, q <= 1000000, length(name) > 0, length(name) <= 40.
add item(name, q) :- new_item(_, name, q), not item(name, _).
response(rid, 201, "text/plain; charset=utf-8", "created") :- new_item(rid, name, _), not item(name, _).
response(rid, 409, "text/plain; charset=utf-8", "exists") :- new_item(rid, name, _), item(name, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid item") :- create_item(rid, _, _), not new_item(rid, _, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid item") :- create_item#bad(rid).

// POST /items/NAME/add/N
view add_ok(rid: int, name: str, n: int)
add_ok(rid, name, n) :- add_qty(rid, name, amt), some(n) = int(amt), n >= 1.
response(rid, 404, "text/plain; charset=utf-8", "no such item") :- add_qty(rid, name, _), not item(name, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid amount") :- add_qty(rid, name, _), item(name, _), not add_ok(rid, _, _).
response(rid, (if q + n <= 1000000 then 200 else 409), "text/plain; charset=utf-8", (if q + n <= 1000000 then show(q + n) else "too many")) :- add_ok(rid, name, n), item(name, q).
update item(name, q + n) :- add_ok(rid, name, n), item(name, q), q + n <= 1000000.

// POST /items/NAME/take/N
view take_ok(rid: int, name: str, n: int)
take_ok(rid, name, n) :- take_qty(rid, name, amt), some(n) = int(amt), n >= 1.
response(rid, 404, "text/plain; charset=utf-8", "no such item") :- take_qty(rid, name, _), not item(name, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid amount") :- take_qty(rid, name, _), item(name, _), not take_ok(rid, _, _).
response(rid, (if n <= q then 200 else 409), "text/plain; charset=utf-8", (if n <= q then show(q - n) else "not enough")) :- take_ok(rid, name, n), item(name, q).
update item(name, q - n) :- take_ok(rid, name, n), item(name, q), n <= q, not add_ok(_, name, _).

// POST /items/NAME/delete
delete item(name, q) :- delete_item(_, name), item(name, q).
response(rid, 200, "text/plain; charset=utf-8", "deleted") :- delete_item(rid, name), item(name, _).
response(rid, 404, "text/plain; charset=utf-8", "no such item") :- delete_item(rid, name), not item(name, _).

// Anything else: 404, or 405 for a method no route uses.
view odd_method(rid: int)
odd_method(rid) :- request(rid, m, _), m != "GET", m != "POST".
response(rid, 404, "text/plain; charset=utf-8", "not found") :- unrouted(rid), not odd_method(rid).
response(rid, 405, "text/plain; charset=utf-8", "method not allowed") :- unrouted(rid), odd_method(rid).
