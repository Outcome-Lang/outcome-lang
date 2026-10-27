input  request(rid: int, method: str, path: str)
input  segment(rid: int, pos: int, seg: str)
input  form(rid: int, key: str, value: str)
input  tick(rid: int)
output response(rid: int, status: int, ctype: str, body: str)
key response(rid).
key tick().
key create_ok(rid).
key add_amount(rid).
key take_amount(rid).

state item(name: str, qty: int)
key item(name).
keep item.
prefer delete item.
always item(n, q) => q >= 0 && q <= 1000000.
always item(n, q) => length(n) > 0 && length(n) <= 40.

route GET "/items" => list_items.
route POST "/items" form(name: str, qty: str) => create_item.
route GET "/items/{name: str}" => show_item.
route POST "/items/{name: str}/add/{amount: str}" => add_req.
route POST "/items/{name: str}/take/{amount: str}" => take_req.
route POST "/items/{name: str}/delete" => remove_item.

always list_items(rid) => request(rid, "GET", _).
always show_item(rid, n) => request(rid, "GET", _).
always create_item(rid, n, qs) => request(rid, "POST", _).
always add_req(rid, n, a) => request(rid, "POST", _).
always take_req(rid, n, a) => request(rid, "POST", _).
always remove_item(rid, n) => request(rid, "POST", _).
always unrouted(rid) => request(rid, _, _).

// GET /items
view listing(rid: int, rows: list<(str, int)>)
listing(rid, collect((n, q))) :- list_items(rid), item(n, q).
response(rid, 200, "text/plain; charset=utf-8", join(fold rs from nil<str> with (r, acc) => (r.0 ++ " " ++ show(r.1) ++ "\n") :: acc)) :- request(rid, "GET", _), list_items(rid), not segment(rid, 1, _), listing(rid, rs).
response(rid, 200, "text/plain; charset=utf-8", "") :- request(rid, "GET", _), list_items(rid), not segment(rid, 1, _), not listing(rid, _).

// POST /items
view create_ok(rid: int, n: str, q: int)
create_ok(rid, n, q) :- tick(rid), create_item(rid, n, qs), some(q) = int(qs), q >= 0, q <= 1000000, length(n) > 0, length(n) <= 40.
add item(n, q) :- create_ok(_, n, q).
response(rid, 201, "text/plain; charset=utf-8", "created") :- request(rid, "POST", _), create_ok(rid, n, _), not segment(rid, 1, _), not item(n, _).
response(rid, 409, "text/plain; charset=utf-8", "exists") :- request(rid, "POST", _), create_ok(rid, n, _), not segment(rid, 1, _), item(n, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid item") :- create_item(rid, _, _), not create_ok(rid, _, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid item") :- create_item#bad(rid).

// GET /items/NAME
response(rid, 200, "text/plain; charset=utf-8", n ++ " " ++ show(q)) :- request(rid, "GET", _), show_item(rid, n), segment(rid, 1, _), item(n, q).
response(rid, 404, "text/plain; charset=utf-8", "no such item") :- request(rid, "GET", _), show_item(rid, n), segment(rid, 1, _), not item(n, _).

// POST /items/NAME/add/N
view add_amount(rid: int, name: str, k: int)
add_amount(rid, name, k) :- tick(rid), add_req(rid, name, a), segment(rid, 2, "add"), some(k) = int(a), k >= 1.
response(rid, 404, "text/plain; charset=utf-8", "no such item") :- request(rid, "POST", _), add_req(rid, name, _), segment(rid, 2, "add"), not item(name, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid amount") :- request(rid, "POST", _), add_req(rid, name, _), segment(rid, 2, "add"), item(name, _), not add_amount(rid, _, _).
response(rid, 409, "text/plain; charset=utf-8", "too many") :- add_amount(rid, name, k), item(name, q), q + k > 1000000.
response(rid, 200, "text/plain; charset=utf-8", show(q + k)) :- add_amount(rid, name, k), item(name, q), q + k <= 1000000.
update item(name, q + k) :- add_amount(rid, name, k), item(name, q), q + k <= 1000000.

// POST /items/NAME/take/N
view take_amount(rid: int, name: str, k: int)
take_amount(rid, name, k) :- tick(rid), take_req(rid, name, a), segment(rid, 2, "take"), some(k) = int(a), k >= 1.
response(rid, 404, "text/plain; charset=utf-8", "no such item") :- request(rid, "POST", _), take_req(rid, name, _), segment(rid, 2, "take"), not item(name, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid amount") :- request(rid, "POST", _), take_req(rid, name, _), segment(rid, 2, "take"), item(name, _), not take_amount(rid, _, _).
response(rid, 409, "text/plain; charset=utf-8", "not enough") :- take_amount(rid, name, k), item(name, q), k > q.
response(rid, 200, "text/plain; charset=utf-8", show(q - k)) :- take_amount(rid, name, k), item(name, q), k <= q.
update item(name, q - k) :- take_amount(rid, name, k), item(name, q), k <= q.

// POST /items/NAME/delete
response(rid, 200, "text/plain; charset=utf-8", "deleted") :- request(rid, "POST", _), remove_item(rid, n), segment(rid, 2, "delete"), item(n, _).
response(rid, 404, "text/plain; charset=utf-8", "no such item") :- request(rid, "POST", _), remove_item(rid, n), segment(rid, 2, "delete"), not item(n, _).
delete item(n, _) :- remove_item(_, n).

// Anything else: 404, or 405 for a method other than GET and POST
view odd_method(rid: int)
odd_method(rid) :- request(rid, m, _), m != "GET", m != "POST".
response(rid, 404, "text/plain; charset=utf-8", "not found") :- unrouted(rid), not odd_method(rid).
response(rid, 405, "text/plain; charset=utf-8", "method not allowed") :- unrouted(rid), odd_method(rid).

answers request(rid) by response(rid).
