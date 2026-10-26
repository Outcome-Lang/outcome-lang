input  request(rid: int, method: str, path: str)
input  segment(rid: int, pos: int, seg: str)
input  form(rid: int, key: str, value: str)
output response(rid: int, status: int, ctype: str, body: str)
key response(rid).
answers request(rid) by response(rid)
  else response(rid, 404, "text/plain; charset=utf-8", "not found").

state item(name: str, qty: int)
key item(name).
keep item.
always item(n, q) => length(n) > 0 && length(n) <= 40 && q >= 0 && q <= 1000000.

fn lines_of(rows: list<(str, str)>) = join(fold rows from nil<str> with (r, acc) => (r.1 ++ "\n") :: acc).

// GET /items
view list_req(rid: int)
list_req(rid) :- request(rid, "GET", _), segment(rid, 0, "items"), not segment(rid, 1, _).
view listing(rid: int, rows: list<(str, str)>)
listing(rid, collect((n, n ++ " " ++ show(q)))) :- list_req(rid), item(n, q).
response(rid, 200, "text/plain; charset=utf-8", lines_of(rows)) :- listing(rid, rows), request(rid, "GET", _), not get_req(rid, _).
response(rid, 200, "text/plain; charset=utf-8", "") :- list_req(rid), request(rid, "GET", _), not listing(rid, _), not get_req(rid, _).

// GET /items/NAME
view get_req(rid: int, n: str)
key get_req(rid).
get_req(rid, n) :- request(rid, "GET", _), segment(rid, 0, "items"), segment(rid, 1, n), not segment(rid, 2, _).
response(rid, 200, "text/plain; charset=utf-8", n ++ " " ++ show(q)) :- get_req(rid, n), item(n, q).
response(rid, 404, "text/plain; charset=utf-8", "not found") :- get_req(rid, n), not item(n, _).

// POST /items
view create_req(rid: int)
create_req(rid) :- request(rid, "POST", _), segment(rid, 0, "items"), not segment(rid, 1, _).
view create_ok(rid: int, n: str, q: int)
key create_ok(rid).
create_ok(rid, n, q) :- create_req(rid), form(rid, "name", n), form(rid, "qty", v), some(q) = int(v),
  q >= 0, q <= 1000000, length(n) > 0, length(n) <= 40.
add item(n, q) :- create_ok(rid, n, q), request(rid, "POST", _), not item(n, _).
response(rid, 201, "text/plain; charset=utf-8", "created") :- create_ok(rid, n, _), not item(n, _), request(rid, "POST", _), not segment(rid, 1, _), not segment(rid, 2, _).
response(rid, 409, "text/plain; charset=utf-8", "exists") :- create_ok(rid, n, _), item(n, _), request(rid, "POST", _), not segment(rid, 1, _), not segment(rid, 2, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid item") :- create_req(rid), not create_ok(rid, _, _), request(rid, "POST", _), not segment(rid, 1, _), not segment(rid, 2, _).

// POST /items/NAME/add/N and /take/N
view add_req(rid: int, n: str, a: str)
add_req(rid, n, a) :- request(rid, "POST", _), segment(rid, 0, "items"), segment(rid, 1, n),
  segment(rid, 2, "add"), segment(rid, 3, a), not segment(rid, 4, _).
view take_req(rid: int, n: str, a: str)
take_req(rid, n, a) :- request(rid, "POST", _), segment(rid, 0, "items"), segment(rid, 1, n),
  segment(rid, 2, "take"), segment(rid, 3, a), not segment(rid, 4, _).
view add_amt(rid: int, n: str, k: int)
key add_amt(rid).
add_amt(rid, n, k) :- add_req(rid, n, a), some(k) = int(a), k >= 1.
view take_amt(rid: int, n: str, k: int)
key take_amt(rid).
take_amt(rid, n, k) :- take_req(rid, n, a), some(k) = int(a), k >= 1.

response(rid, 404, "text/plain; charset=utf-8", "not found") :- add_req(rid, n, _), not item(n, _), segment(rid, 2, "add"), request(rid, "POST", _).
response(rid, 400, "text/plain; charset=utf-8", "invalid amount") :- add_req(rid, n, _), item(n, _), not add_amt(rid, n, _), segment(rid, 2, "add"), request(rid, "POST", _).
response(rid, 409, "text/plain; charset=utf-8", "too many") :- add_amt(rid, n, k), add_req(rid, n, a), item(n, q), q + k > 1000000, segment(rid, 2, "add"), request(rid, "POST", _).
response(rid, 200, "text/plain; charset=utf-8", show(q + k)) :- add_amt(rid, n, k), add_req(rid, n, a), item(n, q), q + k <= 1000000, segment(rid, 2, "add"), request(rid, "POST", _).
update item(n, q + k) :- add_amt(rid, n, k), item(n, q), q + k <= 1000000, segment(rid, 2, "add").

response(rid, 404, "text/plain; charset=utf-8", "not found") :- take_req(rid, n, _), not item(n, _), segment(rid, 2, "take"), request(rid, "POST", _).
response(rid, 400, "text/plain; charset=utf-8", "invalid amount") :- take_req(rid, n, _), item(n, _), not take_amt(rid, n, _), segment(rid, 2, "take"), request(rid, "POST", _).
response(rid, 409, "text/plain; charset=utf-8", "not enough") :- take_amt(rid, n, k), take_req(rid, n, a), item(n, q), k > q, segment(rid, 2, "take"), request(rid, "POST", _).
response(rid, 200, "text/plain; charset=utf-8", show(q - k)) :- take_amt(rid, n, k), take_req(rid, n, a), item(n, q), k <= q, segment(rid, 2, "take"), request(rid, "POST", _).
update item(n, q - k) :- take_amt(rid, n, k), item(n, q), k <= q, segment(rid, 2, "take").

// POST /items/NAME/delete
view del_req(rid: int, n: str)
del_req(rid, n) :- request(rid, "POST", _), segment(rid, 0, "items"), segment(rid, 1, n),
  segment(rid, 2, "delete"), not segment(rid, 3, _).
response(rid, 200, "text/plain; charset=utf-8", "deleted") :- del_req(rid, n), item(n, _), segment(rid, 2, "delete"), request(rid, "POST", _).
response(rid, 404, "text/plain; charset=utf-8", "not found") :- del_req(rid, n), not item(n, _), segment(rid, 2, "delete"), request(rid, "POST", _).
delete item(n, _) :- del_req(rid, n), item(n, _), segment(rid, 2, "delete").

// other methods: 405
view odd_method(rid: int)
odd_method(rid) :- request(rid, m, _), m != "GET", m != "POST".
response(rid, 405, "text/plain; charset=utf-8", "method not allowed") :- odd_method(rid).
