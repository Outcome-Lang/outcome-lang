input  request(rid: int, method: str, path: str)
input  segment(rid: int, pos: int, seg: str)
input  form(rid: int, key: str, value: str)
output response(rid: int, status: int, ctype: str, body: str)
key response(rid).
answers request(rid) by response(rid) else response(rid, 404, "text/plain; charset=utf-8", "not found").

state item(name: str, qty: int)
key item(name).
keep item.
always item(n, q) => length(n) > 0 && length(n) <= 40 && q >= 0 && q <= 1000000.

route GET "/items" => listing.
route GET "/items/{name: str}" => fetch.
route POST "/items" form(name: str, qty: str) => make.
route POST "/items/{name: str}/add/{n: int}" => incr.
route POST "/items/{name: str}/take/{n: int}" => decr.
route POST "/items/{name: str}/delete" => removal.

// GET /items
view rows(rid: int, rows: list<(str, str)>)
rows(rid, collect((n, n ++ " " ++ show(q) ++ "\n"))) :- listing(rid), item(n, q).
response(rid, 200, "text/plain; charset=utf-8", join(fold rs from nil<str> with (r, acc) => r.1 :: acc)) :- listing(rid), rows(rid, rs).
response(rid, 200, "text/plain; charset=utf-8", "") :- listing(rid), not rows(rid, _).

// GET /items/NAME
response(rid, 200, "text/plain; charset=utf-8", name ++ " " ++ show(q)) :- fetch(rid, name), item(name, q).
response(rid, 404, "text/plain; charset=utf-8", "not found") :- fetch(rid, name), not item(name, _).

// POST /items
fn okq(name: str, qt: str) = length(name) > 0 && length(name) <= 40 && (match int(qt) with none => false | some(q) => q >= 0 && q <= 1000000).
add item(name, q) :- make(rid, name, qt), some(q) = int(qt), q >= 0, q <= 1000000, length(name) > 0, length(name) <= 40, not item(name, _).
response(rid, (if okq(name, qt) then 201 else 400), "text/plain; charset=utf-8", (if okq(name, qt) then "created" else "invalid item")) :- make(rid, name, qt), not item(name, _).
response(rid, (if okq(name, qt) then 409 else 400), "text/plain; charset=utf-8", (if okq(name, qt) then "exists" else "invalid item")) :- make(rid, name, qt), item(name, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid item") :- make#bad(rid).

// POST /items/NAME/add/N
response(rid, 404, "text/plain; charset=utf-8", "not found") :- incr(rid, name, _), not item(name, _).
response(rid, 404, "text/plain; charset=utf-8", "not found") :- incr#bad(rid, name), not item(name, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid amount") :- incr#bad(rid, name), item(name, _).
response(rid, (if n < 1 then 400 else (if q + n <= 1000000 then 200 else 409)), "text/plain; charset=utf-8", (if n < 1 then "invalid amount" else (if q + n <= 1000000 then show(q + n) else "too many"))) :- incr(rid, name, n), item(name, q).
update item(name, q + n) :- incr(_, name, n), item(name, q), n >= 1, q + n <= 1000000.

// POST /items/NAME/take/N
response(rid, 404, "text/plain; charset=utf-8", "not found") :- decr(rid, name, _), not item(name, _).
response(rid, 404, "text/plain; charset=utf-8", "not found") :- decr#bad(rid, name), not item(name, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid amount") :- decr#bad(rid, name), item(name, _).
response(rid, (if n < 1 then 400 else (if n <= q then 200 else 409)), "text/plain; charset=utf-8", (if n < 1 then "invalid amount" else (if n <= q then show(q - n) else "not enough"))) :- decr(rid, name, n), item(name, q).
update item(name, q - n) :- decr(_, name, n), item(name, q), n >= 1, n <= q, not incr(_, name, _).

// POST /items/NAME/delete
response(rid, 200, "text/plain; charset=utf-8", "deleted") :- removal(rid, name), item(name, _).
response(rid, 404, "text/plain; charset=utf-8", "not found") :- removal(rid, name), not item(name, _).
delete item(name, _) :- removal(_, name).
prefer delete item.

// anything else
view odd_method(rid: int)
odd_method(rid) :- request(rid, m, _), m != "GET", m != "POST".
response(rid, 404, "text/plain; charset=utf-8", "not found") :- unrouted(rid), not odd_method(rid).
response(rid, 405, "text/plain; charset=utf-8", "method not allowed") :- unrouted(rid), odd_method(rid).
