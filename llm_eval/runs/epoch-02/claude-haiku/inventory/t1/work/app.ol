input request(rid: int, method: str, path: str).
input segment(rid: int, pos: int, seg: str).
input form(rid: int, key: str, value: str).
output response(rid: int, status: int, ctype: str, body: str).

state item(nm: str, qty: int).

key item(nm).
key response(rid).
key op().
key newq().

always item(nm, qty) => len(nm) >= 1 && len(nm) <= 40 && qty >= 0 && qty <= 1000000.

answers request(rid) by response(rid)
  else response(rid, 404, "text/plain; charset=utf-8", "not found").

view sub(rid: int)
sub(rid) :- segment(rid, 1, _).

view listing(rid: int, rows: list<(str, int)>)
listing(rid, collect((nm, qty))) :- request(rid, "GET", "/items"), not sub(rid), item(nm, qty).

view valid_new(rid: int, nm: str, qty: int)
valid_new(rid, nm, q) :- request(rid, "POST", "/items"), not sub(rid), form(rid, "name", nm), form(rid, "qty", s), len(nm) >= 1, len(nm) <= 40, q = int(s), show(q) == s, q >= 0, q <= 1000000.

view op(rid: int, nm: str, verb: str, a: str)
op(rid, nm, "add", a) :- request(rid, "POST", _), segment(rid, 0, "items"), segment(rid, 1, nm), segment(rid, 2, "add"), segment(rid, 3, a), not segment(rid, 4, _).
op(rid, nm, "take", a) :- request(rid, "POST", _), segment(rid, 0, "items"), segment(rid, 1, nm), segment(rid, 2, "take"), segment(rid, 3, a), not segment(rid, 4, _).
op(rid, nm, "delete", "") :- request(rid, "POST", _), segment(rid, 0, "items"), segment(rid, 1, nm), segment(rid, 2, "delete"), not segment(rid, 3, _).

view amt(rid: int, k: int)
amt(rid, k) :- request(rid, "POST", _), op(rid, _, _, a), k = int(a), show(k) == a, k >= 1.

view newq(rid: int, nm: str, qty: int)
newq(rid, nm, qty + k) :- request(rid, "POST", _), op(rid, nm, "add", _), item(nm, qty), amt(rid, k), k >= 1, qty >= 0, qty + k <= 1000000.
newq(rid, nm, qty - k) :- request(rid, "POST", _), op(rid, nm, "take", _), item(nm, qty), amt(rid, k), k >= 1, qty >= 0, k <= qty, qty <= 1000000.

view changed(nm: str)
changed(nm) :- newq(_, nm, _).
changed(nm) :- op(_, nm, "delete", _).

response(rid, 200, "text/plain; charset=utf-8", body) :- listing(rid, rows), request(rid, "GET", "/items"), body = (join(fold rows from nil<str> with (r, acc) => (r.0 ++ " " ++ show(r.1) ++ "\n") :: acc)).
response(rid, 200, "text/plain; charset=utf-8", "") :- request(rid, "GET", "/items"), not sub(rid), not listing(rid, _).

response(rid, 200, "text/plain; charset=utf-8", nm ++ " " ++ show(qty)) :- request(rid, "GET", _), sub(rid), segment(rid, 0, "items"), segment(rid, 1, nm), not segment(rid, 2, _), item(nm, qty), not listing(rid, _).
response(rid, 404, "text/plain; charset=utf-8", "not found") :- request(rid, "GET", _), sub(rid), segment(rid, 0, "items"), segment(rid, 1, nm), not segment(rid, 2, _), not item(nm, _), not listing(rid, _).

response(rid, 400, "text/plain; charset=utf-8", "invalid item") :- request(rid, "POST", "/items"), not sub(rid), not valid_new(rid, _, _).
response(rid, 409, "text/plain; charset=utf-8", "exists") :- request(rid, "POST", "/items"), not sub(rid), valid_new(rid, nm, _), item(nm, _).
response(rid, 201, "text/plain; charset=utf-8", "created") :- request(rid, "POST", "/items"), not sub(rid), valid_new(rid, nm, _), not item(nm, _).

response(rid, 404, "text/plain; charset=utf-8", "not found") :- request(rid, "POST", _), op(rid, nm, _, _), sub(rid), not item(nm, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid amount") :- request(rid, "POST", _), op(rid, nm, v, _), sub(rid), item(nm, _), v != "delete", not amt(rid, _).
response(rid, 409, "text/plain; charset=utf-8", "too many") :- request(rid, "POST", _), op(rid, nm, "add", _), sub(rid), item(nm, qty), amt(rid, k), qty + k > 1000000.
response(rid, 409, "text/plain; charset=utf-8", "not enough") :- request(rid, "POST", _), op(rid, nm, "take", _), sub(rid), item(nm, qty), amt(rid, k), k > qty.
response(rid, 200, "text/plain; charset=utf-8", show(qty + k)) :- request(rid, "POST", _), op(rid, nm, "add", _), sub(rid), item(nm, qty), amt(rid, k), qty + k <= 1000000.
response(rid, 200, "text/plain; charset=utf-8", show(qty - k)) :- request(rid, "POST", _), op(rid, nm, "take", _), sub(rid), item(nm, qty), amt(rid, k), k <= qty.
response(rid, 200, "text/plain; charset=utf-8", "deleted") :- request(rid, "POST", _), op(rid, nm, "delete", _), sub(rid), item(nm, _).

response(rid, 405, "text/plain; charset=utf-8", "method not allowed") :- request(rid, m, _), m != "GET", m != "POST".

next item(nm, qty) :- newq(_, nm, qty), len(nm) >= 1, len(nm) <= 40, qty >= 0, qty <= 1000000.
next item(nm, qty) :- valid_new(_, nm, qty), not item(nm, _), not newq(_, nm, _).
next item(nm, qty) :- item(nm, qty), not changed(nm).
