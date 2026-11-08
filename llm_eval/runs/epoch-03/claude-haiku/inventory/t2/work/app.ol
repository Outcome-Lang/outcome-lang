input request(rid: int, method: str, path: str)
input segment(rid: int, pos: int, seg: str)
input form(rid: int, key: str, value: str)

output response(rid: int, status: int, ctype: str, body: str)

state item(name: str, qty: int)
key item(name).
keep item.
always item(n, q) => q >= 0 && q <= 1000000.
always item(n, q) => length(n) > 0 && length(n) <= 40.

key response(rid).
answers request(rid) by response(rid) else response(rid, 404, "text/plain; charset=utf-8", "not found").

view get_all(rid: int)
get_all(rid) :- request(rid, "GET", _), segment(rid, 0, "items"), not segment(rid, 1, _).

view rows(rid: int, lines: list<(str, int)>)
rows(rid, collect((n, q))) :- get_all(rid), item(n, q).

view get_one(rid: int, name: str)
get_one(rid, n) :- request(rid, "GET", _), segment(rid, 0, "items"), segment(rid, 1, n), not segment(rid, 2, _).

view post_items(rid: int)
post_items(rid) :- request(rid, "POST", _), segment(rid, 0, "items"), not segment(rid, 1, _).

view new_item(rid: int, name: str, qty: int)
new_item(rid, n, q) :- post_items(rid), form(rid, "name", n), form(rid, "qty", qs), some(q) = int(qs), length(n) > 0, length(n) <= 40, q >= 0, q <= 1000000.

view cmd(rid: int, name: str, act: str)
key cmd().
cmd(rid, n, "add") :- request(rid, "POST", _), segment(rid, 0, "items"), segment(rid, 1, n), segment(rid, 2, "add"), segment(rid, 3, _), not segment(rid, 4, _).
cmd(rid, n, "take") :- request(rid, "POST", _), segment(rid, 0, "items"), segment(rid, 1, n), segment(rid, 2, "take"), segment(rid, 3, _), not segment(rid, 4, _).
cmd(rid, n, "delete") :- request(rid, "POST", _), segment(rid, 0, "items"), segment(rid, 1, n), segment(rid, 2, "delete"), not segment(rid, 3, _).

view amt(rid: int, k: int)
key amt().
amt(rid, k) :- request(rid, "POST", _), segment(rid, 3, s), some(k) = int(s), k >= 1.

response(rid, 200, "text/plain; charset=utf-8", body) :- rows(rid, lines), get_all(rid), body = join(fold lines from nil<str> with (r, acc) => (r.0 ++ " " ++ show(r.1) ++ "\n") :: acc).
response(rid, 200, "text/plain; charset=utf-8", "") :- get_all(rid), not rows(rid, _).

response(rid, 200, "text/plain; charset=utf-8", n ++ " " ++ show(q)) :- get_one(rid, n), item(n, q).
response(rid, 404, "text/plain; charset=utf-8", "not found") :- get_one(rid, n), not item(n, _).

response(rid, 400, "text/plain; charset=utf-8", "invalid item") :- post_items(rid), not new_item(rid, _, _).
response(rid, 409, "text/plain; charset=utf-8", "exists") :- post_items(rid), new_item(rid, n, _), item(n, _).
response(rid, 201, "text/plain; charset=utf-8", "created") :- post_items(rid), new_item(rid, n, _), not item(n, _).
add item(n, q) :- new_item(rid, n, q).

response(rid, 404, "text/plain; charset=utf-8", "not found") :- cmd(rid, n, _), not item(n, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid amount") :- cmd(rid, n, "add"), item(n, _), not amt(rid, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid amount") :- cmd(rid, n, "take"), item(n, _), not amt(rid, _).
response(rid, 409, "text/plain; charset=utf-8", "too many") :- cmd(rid, n, "add"), amt(rid, k), item(n, q), q + k > 1000000.
response(rid, 200, "text/plain; charset=utf-8", show(q + k)) :- cmd(rid, n, "add"), amt(rid, k), item(n, q), q + k <= 1000000.
update item(n, q + k) :- cmd(rid, n, "add"), amt(rid, k), item(n, q), q + k <= 1000000.
response(rid, 409, "text/plain; charset=utf-8", "not enough") :- cmd(rid, n, "take"), amt(rid, k), item(n, q), k > q.
response(rid, 200, "text/plain; charset=utf-8", show(q - k)) :- cmd(rid, n, "take"), amt(rid, k), item(n, q), k <= q.
update item(n, q - k) :- cmd(rid, n, "take"), amt(rid, k), item(n, q), k <= q.
response(rid, 200, "text/plain; charset=utf-8", "deleted") :- cmd(rid, n, "delete"), item(n, _).
delete item(n, _) :- cmd(rid, n, "delete"), item(n, _).

response(rid, 405, "text/plain; charset=utf-8", "method not allowed") :- request(rid, m, _), m != "GET", m != "POST".
