input  request(rid: int, method: str, path: str)
input  segment(rid: int, pos: int, seg: str)
input  form(rid: int, key: str, value: str)
output response(rid: int, status: int, ctype: str, body: str)
key response(rid).

refine Name = str where length(value) > 0 && length(value) <= 40.
refine Qty = int where value >= 0 && value <= 1000000.

state item(name: str, qty: int)
key item(name).
keep item.
prefer delete item.

always item(name, qty) => length(name) > 0 && length(name) <= 40.
always item(name, qty) => qty >= 0 && qty <= 1000000.

route GET "/items" => list_all.
route GET "/items/{name: str}" => show_one.
route POST "/items" form(name: str, qty: int) => create_one.
route POST "/items/{name: str}/add/{n: int}" => add_qty.
route POST "/items/{name: str}/take/{n: int}" => take_qty.
route POST "/items/{name: str}/delete" => delete_one.

fn render(rows: list<(str, int)>) =
  join(fold rows from nil<str> with (r, acc) => ((r.0 ++ " " ++ show(r.1) ++ "\n") :: acc)).

view listing(rid: int, rows: list<(str, int)>)
listing(rid, collect((name, qty))) :- request(rid, "GET", "/items"), item(name, qty).
response(rid, 200, "text/plain; charset=utf-8", render(rows)) :- list_all(rid), listing(rid, rows).
response(rid, 200, "text/plain; charset=utf-8", "") :- list_all(rid), not listing(rid, _).

response(rid, 200, "text/plain; charset=utf-8", name ++ " " ++ show(qty)) :- show_one(rid, name), item(name, qty).
response(rid, 404, "text/plain; charset=utf-8", "not found") :- show_one(rid, name), not item(name, _).

add item(name, qty) :- create_one(_, name, qty), length(name) > 0, length(name) <= 40, qty >= 0, qty <= 1000000.
response(rid, 201, "text/plain; charset=utf-8", "created") :- create_one(rid, name, qty), length(name) > 0, length(name) <= 40, qty >= 0, qty <= 1000000, not item(name, _).
response(rid, 409, "text/plain; charset=utf-8", "exists") :- create_one(rid, name, qty), length(name) > 0, length(name) <= 40, qty >= 0, qty <= 1000000, item(name, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid item") :- create_one(rid, name, _), length(name) < 1.
response(rid, 400, "text/plain; charset=utf-8", "invalid item") :- create_one(rid, name, _), length(name) > 40.
response(rid, 400, "text/plain; charset=utf-8", "invalid item") :- create_one(rid, _, qty), qty < 0.
response(rid, 400, "text/plain; charset=utf-8", "invalid item") :- create_one(rid, _, qty), qty > 1000000.
response(rid, 400, "text/plain; charset=utf-8", "invalid item") :- create_one#bad(rid).

delete item(name, _) :- delete_one(_, name).
response(rid, 200, "text/plain; charset=utf-8", "deleted") :- delete_one(rid, name), item(name, _).
response(rid, 404, "text/plain; charset=utf-8", "not found") :- delete_one(rid, name), not item(name, _).

response(rid, 404, "text/plain; charset=utf-8", "not found") :- add_qty(rid, name, _), not item(name, _).
response(rid, (if n < 1 then 400 else if q + n > 1000000 then 409 else 200), "text/plain; charset=utf-8",
  (if n < 1 then "invalid amount" else if q + n > 1000000 then "too many" else show(q + n)))
  :- add_qty(rid, name, n), item(name, q).
update item(name, q + n) :- add_qty(rid, name, n), item(name, q), n >= 1, q + n <= 1000000.
response(rid, 404, "text/plain; charset=utf-8", "not found") :- add_qty#bad(rid, name), not item(name, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid amount") :- add_qty#bad(rid, name), item(name, _).

response(rid, 404, "text/plain; charset=utf-8", "not found") :- take_qty(rid, name, _), not item(name, _).
response(rid, (if n < 1 then 400 else if n > q then 409 else 200), "text/plain; charset=utf-8",
  (if n < 1 then "invalid amount" else if n > q then "not enough" else show(q - n)))
  :- take_qty(rid, name, n), item(name, q).
update item(name, q - n) :- take_qty(rid, name, n), item(name, q), n >= 1, n <= q, not add_qty(_, name, _).
response(rid, 404, "text/plain; charset=utf-8", "not found") :- take_qty#bad(rid, name), not item(name, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid amount") :- take_qty#bad(rid, name), item(name, _).

view odd_method(rid: int)
odd_method(rid) :- request(rid, m, _), m != "GET", m != "POST".
response(rid, 404, "text/plain; charset=utf-8", "not found") :- unrouted(rid), not odd_method(rid).
response(rid, 405, "text/plain; charset=utf-8", "method not allowed") :- unrouted(rid), odd_method(rid).
