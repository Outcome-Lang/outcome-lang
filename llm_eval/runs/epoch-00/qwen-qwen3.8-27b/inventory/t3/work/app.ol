// Inventory API over HTTP.
//
// Items have a unique name and a quantity between 0 and 1000000.
// Every response has content type text/plain; charset=utf-8.
// Path routing is done on segments only.

use "./std/lists.ol".

input request(rid: int, method: str, path: str)
input segment(rid: int, pos: int, seg: str)
input form(rid: int, key: str, value: str)

state item(name: str, qty: int)

view rows(rid: int, lines: list<str>)
view add(rid: int, name: str, k: int)
view take(rid: int, name: str, k: int)
view del(rid: int, name: str)

output response(rid: int, status: int, ctype: str, body: str)

always item(name, qty) => qty >= 0 && qty <= 1000000.
always item(name, qty) => name != "" && len(name) <= 40.

key item(name).
key response(rid).
answers request(rid) by response(rid).

// An amount is plain decimal digits: 0, 25, 1000000; not -3, +3, 07, 3x or "".
fn is_digit(c: str) = c == "0" || c == "1" || c == "2" || c == "3" || c == "4" || c == "5" || c == "6" || c == "7" || c == "8" || c == "9".
fn amount(s: str) =
  let cs = chars(s) in
  let ok = fold cs from true with (c, b) => b && is_digit(c) in
  let n = fold cs from 0 with (c, acc) => acc * 10 + int(c) in
  (ok && s != "" && (s != "0" || len(s) == 1), n).

fn line(n: str, q: int) = n ++ " " ++ show(q) ++ "\n".

// GET /items: one line per item, NAME QTY plus a newline, ordered by name.
rows(rid, collect(line(name, qty))) :- request(rid, "GET", _), segment(rid, 0, "items"), not segment(rid, 1, _), item(name, qty).
response(rid, 200, "text/plain; charset=utf-8", join(rows)) :- request(rid, "GET", _), segment(rid, 0, "items"), not segment(rid, 1, _), rows(rid, rows).
response(rid, 200, "text/plain; charset=utf-8", "") :- request(rid, "GET", _), segment(rid, 0, "items"), not segment(rid, 1, _), not rows(rid, _).

// GET /items/NAME: NAME QTY, or 404.
response(rid, 200, "text/plain; charset=utf-8", name ++ " " ++ show(qty)) :- request(rid, "GET", _), segment(rid, 0, "items"), segment(rid, 1, name), not segment(rid, 2, _), item(name, qty).
response(rid, 404, "text/plain; charset=utf-8", "not found") :- request(rid, "GET", _), segment(rid, 0, "items"), segment(rid, 1, name), not segment(rid, 2, _), not item(name, _).
response(rid, 404, "text/plain; charset=utf-8", "not found") :- request(rid, "GET", _), segment(rid, 0, "items"), segment(rid, 1, name), segment(rid, 2, _).

// POST /items: create an item.
response(rid, 400, "text/plain; charset=utf-8", "invalid item") :- request(rid, "POST", _), segment(rid, 0, "items"), not segment(rid, 1, _), not form(rid, "name", _).
response(rid, 400, "text/plain; charset=utf-8", "invalid item") :- request(rid, "POST", _), segment(rid, 0, "items"), not segment(rid, 1, _), form(rid, "name", name), name == "" || len(name) > 40.
response(rid, 400, "text/plain; charset=utf-8", "invalid item") :- request(rid, "POST", _), segment(rid, 0, "items"), not segment(rid, 1, _), form(rid, "name", name), name != "" && len(name) <= 40, not form(rid, "qty", _).
response(rid, 400, "text/plain; charset=utf-8", "invalid item") :- request(rid, "POST", _), segment(rid, 0, "items"), not segment(rid, 1, _), form(rid, "name", name), name != "" && len(name) <= 40, form(rid, "qty", q), amount(q).0 == false.
response(rid, 400, "text/plain; charset=utf-8", "invalid item") :- request(rid, "POST", _), segment(rid, 0, "items"), not segment(rid, 1, _), form(rid, "name", name), name != "" && len(name) <= 40, form(rid, "qty", q), n = amount(q).1, amount(q).0, n > 1000000.
response(rid, 409, "text/plain; charset=utf-8", "exists") :- request(rid, "POST", _), segment(rid, 0, "items"), not segment(rid, 1, _), form(rid, "name", name), name != "" && len(name) <= 40, form(rid, "qty", q), n = amount(q).1, amount(q).0, n <= 1000000, item(name, _).
response(rid, 201, "text/plain; charset=utf-8", "created") :- request(rid, "POST", _), segment(rid, 0, "items"), not segment(rid, 1, _), form(rid, "name", name), name != "" && len(name) <= 40, form(rid, "qty", q), n = amount(q).1, amount(q).0, n <= 1000000, not item(name, _).
next item(name, n) :- request(rid, "POST", _), segment(rid, 0, "items"), not segment(rid, 1, _), form(rid, "name", name), name != "" && len(name) <= 40, form(rid, "qty", q), n = amount(q).1, amount(q).0, n >= 0, n <= 1000000, not item(name, _).

// POST /items/NAME/add/N: add N (at least 1), staying at most 1000000.
add(rid, name, k) :- request(rid, "POST", _), segment(rid, 0, "items"), segment(rid, 1, name), segment(rid, 2, "add"), segment(rid, 3, n), not segment(rid, 4, _), item(name, qty), k = amount(n).1, amount(n).0, k >= 1, qty + k <= 1000000.
response(rid, 404, "text/plain; charset=utf-8", "not found") :- request(rid, "POST", _), segment(rid, 0, "items"), segment(rid, 1, name), segment(rid, 2, "add"), not segment(rid, 3, _).
response(rid, 404, "text/plain; charset=utf-8", "not found") :- request(rid, "POST", _), segment(rid, 0, "items"), segment(rid, 1, name), segment(rid, 2, "add"), segment(rid, 3, n), segment(rid, 4, _).
response(rid, 404, "text/plain; charset=utf-8", "not found") :- request(rid, "POST", _), segment(rid, 0, "items"), segment(rid, 1, name), segment(rid, 2, "add"), segment(rid, 3, n), not segment(rid, 4, _), not item(name, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid amount") :- request(rid, "POST", _), segment(rid, 0, "items"), segment(rid, 1, name), segment(rid, 2, "add"), segment(rid, 3, n), not segment(rid, 4, _), item(name, _), amount(n).0 == false.
response(rid, 400, "text/plain; charset=utf-8", "invalid amount") :- request(rid, "POST", _), segment(rid, 0, "items"), segment(rid, 1, name), segment(rid, 2, "add"), segment(rid, 3, n), not segment(rid, 4, _), item(name, _), k = amount(n).1, amount(n).0, k < 1.
response(rid, 409, "text/plain; charset=utf-8", "too many") :- request(rid, "POST", _), segment(rid, 0, "items"), segment(rid, 1, name), segment(rid, 2, "add"), segment(rid, 3, n), not segment(rid, 4, _), item(name, qty), k = amount(n).1, amount(n).0, k >= 1, qty + k > 1000000.
response(rid, 200, "text/plain; charset=utf-8", show(qty + k)) :- request(rid, "POST", _), segment(rid, 0, "items"), segment(rid, 1, name), segment(rid, 2, "add"), segment(rid, 3, n), not segment(rid, 4, _), item(name, qty), k = amount(n).1, amount(n).0, k >= 1, qty + k <= 1000000.
next item(name, qty + k) :- add(rid, name, k), item(name, qty), qty + k <= 1000000, not take(_, name, _).

// POST /items/NAME/take/N: take N (at least 1) away.
take(rid, name, k) :- request(rid, "POST", _), segment(rid, 0, "items"), segment(rid, 1, name), segment(rid, 2, "take"), segment(rid, 3, n), not segment(rid, 4, _), item(name, qty), k = amount(n).1, amount(n).0, k >= 1, qty >= k.
response(rid, 404, "text/plain; charset=utf-8", "not found") :- request(rid, "POST", _), segment(rid, 0, "items"), segment(rid, 1, name), segment(rid, 2, "take"), not segment(rid, 3, _).
response(rid, 404, "text/plain; charset=utf-8", "not found") :- request(rid, "POST", _), segment(rid, 0, "items"), segment(rid, 1, name), segment(rid, 2, "take"), segment(rid, 3, n), segment(rid, 4, _).
response(rid, 404, "text/plain; charset=utf-8", "not found") :- request(rid, "POST", _), segment(rid, 0, "items"), segment(rid, 1, name), segment(rid, 2, "take"), segment(rid, 3, n), not segment(rid, 4, _), not item(name, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid amount") :- request(rid, "POST", _), segment(rid, 0, "items"), segment(rid, 1, name), segment(rid, 2, "take"), segment(rid, 3, n), not segment(rid, 4, _), item(name, _), amount(n).0 == false.
response(rid, 400, "text/plain; charset=utf-8", "invalid amount") :- request(rid, "POST", _), segment(rid, 0, "items"), segment(rid, 1, name), segment(rid, 2, "take"), segment(rid, 3, n), not segment(rid, 4, _), item(name, _), k = amount(n).1, amount(n).0, k < 1.
response(rid, 409, "text/plain; charset=utf-8", "not enough") :- request(rid, "POST", _), segment(rid, 0, "items"), segment(rid, 1, name), segment(rid, 2, "take"), segment(rid, 3, n), not segment(rid, 4, _), item(name, qty), k = amount(n).1, amount(n).0, k >= 1, qty < k.
response(rid, 200, "text/plain; charset=utf-8", show(qty - k)) :- request(rid, "POST", _), segment(rid, 0, "items"), segment(rid, 1, name), segment(rid, 2, "take"), segment(rid, 3, n), not segment(rid, 4, _), item(name, qty), k = amount(n).1, amount(n).0, k >= 1, qty >= k.
next item(name, qty - k) :- take(rid, name, k), item(name, qty), qty >= k, not add(_, name, _).

// POST /items/NAME/delete: remove the item.
del(rid, name) :- request(rid, "POST", _), segment(rid, 0, "items"), segment(rid, 1, name), segment(rid, 2, "delete"), not segment(rid, 3, _), item(name, _).
response(rid, 200, "text/plain; charset=utf-8", "deleted") :- del(rid, name).
response(rid, 404, "text/plain; charset=utf-8", "not found") :- request(rid, "POST", _), segment(rid, 0, "items"), segment(rid, 1, name), segment(rid, 2, "delete"), not segment(rid, 3, _), not item(name, _).
response(rid, 404, "text/plain; charset=utf-8", "not found") :- request(rid, "POST", _), segment(rid, 0, "items"), segment(rid, 1, name), segment(rid, 2, "delete"), segment(rid, 3, _).
response(rid, 404, "text/plain; charset=utf-8", "not found") :- request(rid, "POST", _), segment(rid, 0, "items"), segment(rid, 1, name), segment(rid, 2, op), op != "add", op != "take", op != "delete".

// Keep every item that this tick did not delete or modify.
next item(name, qty) :- item(name, qty), not del(_, name), not add(_, name, _), not take(_, name, _).

// Anything else.
response(rid, 404, "text/plain; charset=utf-8", "not found") :- request(rid, "GET", _), not segment(rid, 0, "items").
response(rid, 404, "text/plain; charset=utf-8", "not found") :- request(rid, "POST", _), not segment(rid, 0, "items").
response(rid, 405, "text/plain; charset=utf-8", "method not allowed") :- request(rid, m, _), m != "GET", m != "POST".
