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

// GET /items
view listing(rid: int, rows: list<(str, str)>)
listing(rid, collect((name, name ++ " " ++ show(q) ++ "\n"))) :- request(rid, "GET", _), segment(rid, 0, "items"), not segment(rid, 1, _), item(name, q).
response(rid, 200, "text/plain; charset=utf-8", join(fold rs from nil<str> with (r, acc) => r.1 :: acc)) :- request(rid, "GET", _), segment(rid, 0, "items"), not segment(rid, 1, _), listing(rid, rs).
response(rid, 200, "text/plain; charset=utf-8", "") :- request(rid, "GET", _), segment(rid, 0, "items"), not segment(rid, 1, _), not listing(rid, _).

// GET /items/NAME
response(rid, 200, "text/plain; charset=utf-8", name ++ " " ++ show(q)) :- request(rid, "GET", _), segment(rid, 0, "items"), segment(rid, 1, name), not segment(rid, 2, _), item(name, q).
response(rid, 404, "text/plain; charset=utf-8", "not found") :- request(rid, "GET", _), segment(rid, 0, "items"), segment(rid, 1, name), not segment(rid, 2, _), not item(name, _).

// POST /items with fields name and qty
view new_item(rid: int, name: str, q: int)
new_item(rid, name, q) :- request(rid, "POST", _), segment(rid, 0, "items"), not segment(rid, 1, _), form(rid, "name", name), form(rid, "qty", qs), some(q) = int(qs), q >= 0, q <= 1000000, length(name) > 0, length(name) <= 40.
add item(name, q) :- new_item(_, name, q), not item(name, _).
response(rid, 201, "text/plain; charset=utf-8", "created") :- new_item(rid, name, _), not item(name, _).
response(rid, 409, "text/plain; charset=utf-8", "exists") :- new_item(rid, name, _), item(name, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid item") :- request(rid, "POST", _), segment(rid, 0, "items"), not segment(rid, 1, _), not new_item(rid, _, _).

// POST /items/NAME/add/N
response(rid, 404, "text/plain; charset=utf-8", "no such item") :- request(rid, "POST", _), segment(rid, 0, "items"), segment(rid, 1, name), segment(rid, 2, "add"), segment(rid, 3, _), not segment(rid, 4, _), not item(name, _).
response(rid, (match int(amt) with none => 400 | some(n) => (if n < 1 then 400 else if q + n <= 1000000 then 200 else 409)), "text/plain; charset=utf-8", (match int(amt) with none => "invalid amount" | some(n) => (if n < 1 then "invalid amount" else if q + n <= 1000000 then show(q + n) else "too many"))) :- request(rid, "POST", _), segment(rid, 0, "items"), segment(rid, 1, name), segment(rid, 2, "add"), segment(rid, 3, amt), not segment(rid, 4, _), item(name, q).
update item(name, q + n) :- request(rid, "POST", _), segment(rid, 0, "items"), segment(rid, 1, name), segment(rid, 2, "add"), segment(rid, 3, amt), not segment(rid, 4, _), some(n) = int(amt), n >= 1, item(name, q), q + n <= 1000000.

// POST /items/NAME/take/N
response(rid, 404, "text/plain; charset=utf-8", "no such item") :- request(rid, "POST", _), segment(rid, 0, "items"), segment(rid, 1, name), segment(rid, 2, "take"), segment(rid, 3, _), not segment(rid, 4, _), not item(name, _).
response(rid, (match int(amt) with none => 400 | some(n) => (if n < 1 then 400 else if n <= q then 200 else 409)), "text/plain; charset=utf-8", (match int(amt) with none => "invalid amount" | some(n) => (if n < 1 then "invalid amount" else if n <= q then show(q - n) else "not enough"))) :- request(rid, "POST", _), segment(rid, 0, "items"), segment(rid, 1, name), segment(rid, 2, "take"), segment(rid, 3, amt), not segment(rid, 4, _), item(name, q).
update item(name, q - n) :- request(rid, "POST", _), segment(rid, 0, "items"), segment(rid, 1, name), segment(rid, 2, "take"), segment(rid, 3, amt), not segment(rid, 4, _), some(n) = int(amt), n >= 1, item(name, q), n <= q.

// POST /items/NAME/delete
delete item(name, q) :- request(rid, "POST", _), segment(rid, 0, "items"), segment(rid, 1, name), segment(rid, 2, "delete"), not segment(rid, 3, _), item(name, q).
response(rid, 200, "text/plain; charset=utf-8", "deleted") :- request(rid, "POST", _), segment(rid, 0, "items"), segment(rid, 1, name), segment(rid, 2, "delete"), not segment(rid, 3, _), item(name, _).
response(rid, 404, "text/plain; charset=utf-8", "no such item") :- request(rid, "POST", _), segment(rid, 0, "items"), segment(rid, 1, name), segment(rid, 2, "delete"), not segment(rid, 3, _), not item(name, _).

// Any other method: 405 (other paths get the default 404).
response(rid, 405, "text/plain; charset=utf-8", "method not allowed") :- request(rid, m, _), m != "GET", m != "POST".
