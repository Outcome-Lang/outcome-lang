input request(rid: int, method: str, path: str)
input segment(rid: int, pos: int, seg: str)
input form(rid: int, key: str, value: str)
output response(rid: int, status: int, ctype: str, body: str)
key response(rid).

state item(name: str, qty: int)
key item(name).
keep item.
always item(n, q) => length(n) > 0 && length(n) <= 40 && q >= 0 && q <= 1000000.

prefer delete item.

answers request(rid) by response(rid)
  else response(rid, 404, "text/plain; charset=utf-8", "not found").

fn listing_text(rows: list<(str, int)>) =
  join(fold rows from nil<str> with (r, acc) => (r.0 ++ " " ++ show(r.1) ++ "\n") :: acc).

// Request shapes, each a view of one request (keyed by rid by construction).
view list_req(rid: int)
list_req(rid) :- request(rid, "GET", _), segment(rid, 0, "items"), not segment(rid, 1, _).

view get_req(rid: int, name: str)
get_req(rid, n) :- request(rid, "GET", _), segment(rid, 0, "items"), segment(rid, 1, n), not segment(rid, 2, _).

view create_req(rid: int)
create_req(rid) :- request(rid, "POST", _), segment(rid, 0, "items"), not segment(rid, 1, _).

view add_req(rid: int, name: str, s: str)
add_req(rid, n, s) :- request(rid, "POST", _), segment(rid, 0, "items"), segment(rid, 1, n),
  segment(rid, 2, "add"), segment(rid, 3, s), not segment(rid, 4, _).

view take_req(rid: int, name: str, s: str)
take_req(rid, n, s) :- request(rid, "POST", _), segment(rid, 0, "items"), segment(rid, 1, n),
  segment(rid, 2, "take"), segment(rid, 3, s), not segment(rid, 4, _).

view del_req(rid: int, name: str)
del_req(rid, n) :- request(rid, "POST", _), segment(rid, 0, "items"), segment(rid, 1, n),
  segment(rid, 2, "delete"), not segment(rid, 3, _).

view add_ok(rid: int, name: str, k: int)
add_ok(rid, n, k) :- add_req(rid, n, s), some(k) = int(s), k >= 1.

view take_ok(rid: int, name: str, k: int)
take_ok(rid, n, k) :- take_req(rid, n, s), some(k) = int(s), k >= 1.

// GET /items
view listing(rid: int, rows: list<(str, int)>)
listing(rid, collect((n, q))) :- list_req(rid), item(n, q).
always listing(rid, rows) => list_req(rid).
response(rid, 200, "text/plain; charset=utf-8", listing_text(rows)) :- list_req(rid), listing(rid, rows).
response(rid, 200, "text/plain; charset=utf-8", "") :- list_req(rid), not listing(rid, _).

// GET /items/NAME
response(rid, 200, "text/plain; charset=utf-8", n ++ " " ++ show(q)) :- get_req(rid, n), item(n, q).
response(rid, 404, "text/plain; charset=utf-8", "no such item") :- get_req(rid, n), not item(n, _).

// POST /items
view new_item(rid: int, name: str, qty: int)
new_item(rid, n, q) :- tick(rid), create_req(rid), form(rid, "name", n), form(rid, "qty", qs), some(q) = int(qs),
  length(n) > 0, length(n) <= 40, q >= 0, q <= 1000000.
key new_item(rid).
add item(n, q) :- tick(rid), new_item(rid, n, q).
response(rid, 201, "text/plain; charset=utf-8", "created") :- create_req(rid), new_item(rid, n, _), not item(n, _).
response(rid, 409, "text/plain; charset=utf-8", "exists") :- create_req(rid), new_item(rid, n, _), item(n, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid item") :- create_req(rid), not new_item(rid, _, _).

// POST /items/NAME/add/N
response(rid, 404, "text/plain; charset=utf-8", "no such item") :- add_req(rid, n, _), not item(n, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid amount") :- add_req(rid, n, _), item(n, _), not add_ok(rid, _, _).
response(rid, 409, "text/plain; charset=utf-8", "too many") :- add_req(rid, n, _), add_ok(rid, n, k), item(n, q), q + k > 1000000.
response(rid, 200, "text/plain; charset=utf-8", show(q + k)) :- add_req(rid, n, _), add_ok(rid, n, k), item(n, q), q + k <= 1000000.
update item(n, q + k) :- tick(rid), add_req(rid, n, _), add_ok(rid, n, k), item(n, q), q + k <= 1000000.

// POST /items/NAME/take/N
response(rid, 404, "text/plain; charset=utf-8", "no such item") :- take_req(rid, n, _), not item(n, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid amount") :- take_req(rid, n, _), item(n, _), not take_ok(rid, _, _).
response(rid, 409, "text/plain; charset=utf-8", "not enough") :- take_req(rid, n, _), take_ok(rid, n, k), item(n, q), k > q.
response(rid, 200, "text/plain; charset=utf-8", show(q - k)) :- take_req(rid, n, _), take_ok(rid, n, k), item(n, q), k <= q.
update item(n, q - k) :- tick(rid), take_req(rid, n, _), take_ok(rid, n, k), item(n, q), k <= q.

// POST /items/NAME/delete
delete item(n, _) :- tick(rid), del_req(rid, n).
response(rid, 200, "text/plain; charset=utf-8", "deleted") :- del_req(rid, n), item(n, _).
response(rid, 404, "text/plain; charset=utf-8", "no such item") :- del_req(rid, n), not item(n, _).

// A method no route uses.
response(rid, 405, "text/plain; charset=utf-8", "method not allowed") :- request(rid, m, _), m != "GET", m != "POST".
