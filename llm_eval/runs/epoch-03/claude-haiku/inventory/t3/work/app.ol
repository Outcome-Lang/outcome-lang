input request(rid: int, method: str, path: str).
input segment(rid: int, pos: int, seg: str).
input form(rid: int, key: str, value: str).
output response(rid: int, status: int, ctype: str, body: str).

state item(name: str, qty: int).
key item(name).
keep item.

always item(n, q) => q >= 0 && q <= 1000000.
always item(n, q) => length(n) > 0 && length(n) <= 40.

view create_ok(rid: int, name: str, qty: int).
create_ok(rid, n, k) :- request(rid, "POST", _), segment(rid, 0, "items"), not segment(rid, 1, _),
  form(rid, "name", n), length(n) > 0, length(n) <= 40,
  form(rid, "qty", qs), some(k) = int(qs), k >= 0, k <= 1000000.

view add_req(rid: int, name: str, n: str).
add_req(rid, name, n) :- request(rid, "POST", _), segment(rid, 0, "items"), segment(rid, 1, name),
  segment(rid, 2, "add"), segment(rid, 3, n), not segment(rid, 4, _).

view take_req(rid: int, name: str, n: str).
take_req(rid, name, n) :- request(rid, "POST", _), segment(rid, 0, "items"), segment(rid, 1, name),
  segment(rid, 2, "take"), segment(rid, 3, n), not segment(rid, 4, _).

view del_req(rid: int, name: str).
del_req(rid, name) :- request(rid, "POST", _), segment(rid, 0, "items"), segment(rid, 1, name),
  segment(rid, 2, "delete"), not segment(rid, 3, _).

view add_amt(rid: int, k: int).
add_amt(rid, k) :- add_req(rid, _, n), some(k) = int(n), k > 0.

view take_amt(rid: int, k: int).
take_amt(rid, k) :- take_req(rid, _, n), some(k) = int(n), k > 0.

view listing(rid: int, rows: list<(str, int)>).
listing(rid, collect((n, q))) :- request(rid, "GET", _), segment(rid, 0, "items"), not segment(rid, 1, _), item(n, q).

add item(n, k) :- create_ok(rid, n, k), not item(n, _).
response(rid, 201, "text/plain; charset=utf-8", "created") :- create_ok(rid, n, _), not item(n, _).
response(rid, 409, "text/plain; charset=utf-8", "exists") :- create_ok(rid, n, _), item(n, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid item") :- request(rid, "POST", _), segment(rid, 0, "items"), not segment(rid, 1, _), not create_ok(rid, _, _).

response(rid, 200, "text/plain; charset=utf-8", body) :- request(rid, "GET", _), segment(rid, 0, "items"), not segment(rid, 1, _), listing(rid, rows),
  body = (fold rows from "" with (r, s) => r.0 ++ " " ++ show(r.1) ++ "\n" ++ s).
response(rid, 200, "text/plain; charset=utf-8", "") :- request(rid, "GET", _), segment(rid, 0, "items"), not segment(rid, 1, _), not listing(rid, _).

response(rid, 200, "text/plain; charset=utf-8", text) :- request(rid, "GET", _), segment(rid, 0, "items"), segment(rid, 1, n), not segment(rid, 2, _), item(n, q), text = n ++ " " ++ show(q).
response(rid, 404, "text/plain; charset=utf-8", "no such item") :- request(rid, "GET", _), segment(rid, 0, "items"), segment(rid, 1, n), not segment(rid, 2, _), not item(n, _).

response(rid, 404, "text/plain; charset=utf-8", "no such item") :- add_req(rid, name, _), not item(name, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid amount") :- add_req(rid, name, _), item(name, _), not add_amt(rid, _).
response(rid, 409, "text/plain; charset=utf-8", "too many") :- add_amt(rid, k), add_req(rid, name, _), item(name, q), q + k > 1000000.
response(rid, 200, "text/plain; charset=utf-8", show(q + k)) :- add_amt(rid, k), add_req(rid, name, _), item(name, q), q + k <= 1000000.
update item(name, q + k) :- add_amt(rid, k), add_req(rid, name, _), item(name, q), q + k <= 1000000.

response(rid, 404, "text/plain; charset=utf-8", "no such item") :- take_req(rid, name, _), not item(name, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid amount") :- take_req(rid, name, _), item(name, _), not take_amt(rid, _).
response(rid, 409, "text/plain; charset=utf-8", "not enough") :- take_amt(rid, k), take_req(rid, name, _), item(name, q), k > q.
response(rid, 200, "text/plain; charset=utf-8", show(q - k)) :- take_amt(rid, k), take_req(rid, name, _), item(name, q), k <= q.
update item(name, q - k) :- take_amt(rid, k), take_req(rid, name, _), item(name, q), k <= q.

response(rid, 404, "text/plain; charset=utf-8", "no such item") :- del_req(rid, name), not item(name, _).
response(rid, 200, "text/plain; charset=utf-8", "deleted") :- del_req(rid, name), item(name, _).
delete item(name, _) :- del_req(rid, name), item(name, _).
prefer delete item.

response(rid, 405, "text/plain; charset=utf-8", "method not allowed") :- request(rid, m, _), m != "GET", m != "POST".

key response(rid).
answers request(rid) by response(rid) else response(rid, 404, "text/plain; charset=utf-8", "not found").
