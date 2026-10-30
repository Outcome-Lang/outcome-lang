// app.ol: a stock-keeping API over HTTP.
//
// Items have a unique name and a quantity between 0 and 1000000.
// Every response has content type "text/plain; charset=utf-8".

input request(rid: int, method: str, path: str)
input segment(rid: int, pos: int, seg: str)
input form(rid: int, key: str, value: str)

state item(name: str, qty: int)

view items(rid: int, rows: list<(str, int)>)
view first_seg(rid: int, seg: str)

output response(rid: int, status: int, ctype: str, body: str)

always item(name, qty) => qty >= 0 && qty <= 1000000.
always item(name, qty) => name != "" && len(name) <= 40.
key item(name).
key first_seg(rid).
key response(rid).
answers request(rid) by response(rid).

// An amount is plain decimal digits: no sign, no leading zero, not empty.
fn is_digit(c: str) = c == "0" || c == "1" || c == "2" || c == "3" || c == "4" || c == "5" || c == "6" || c == "7" || c == "8" || c == "9".
fn is_amount(s: str) = s != "" && (fold chars(s) from true with (c, b) => b && is_digit(c)) && (s != "0" || len(s) == 1).

// The integer value of an amount string (0 when it is not an amount).
fn parse_amount(s: str) = (fold chars(s) from 0 with (c, n) => n * 10 + (if is_digit(c) then int(c) else 0)).

// All items of a tick, ordered by name (collect sorts its list).
items(rid, collect((name, qty))) :- request(rid, _, _), item(name, qty).

// The first path segment, if there is one.
first_seg(rid, seg) :- request(rid, _, _), segment(rid, 1, seg).

// GET /items: one "NAME QTY" line per item, ordered by name.
response(rid, 200, "text/plain; charset=utf-8",
         join(fold rows from nil<str> with (r, acc) => r.0 ++ " " ++ show(r.1) ++ "\n" :: acc))
  :- request(rid, "GET", "/items"), items(rid, rows).

// GET /items/NAME.
response(rid, 200, "text/plain; charset=utf-8", n ++ " " ++ show(q))
  :- request(rid, "GET", _), segment(rid, 1, "items"), segment(rid, 2, n),
     not segment(rid, 3, _), item(n, q).
response(rid, 404, "text/plain; charset=utf-8", "not found")
  :- request(rid, "GET", _), segment(rid, 1, "items"), segment(rid, 2, n),
     not segment(rid, 3, _), not item(n, _).

// POST /items, fields name and qty.
response(rid, 400, "text/plain; charset=utf-8", "invalid item")
  :- request(rid, "POST", "/items"), not form(rid, "name", _).
response(rid, 400, "text/plain; charset=utf-8", "invalid item")
  :- request(rid, "POST", "/items"), form(rid, "name", n), n == "".
response(rid, 400, "text/plain; charset=utf-8", "invalid item")
  :- request(rid, "POST", "/items"), form(rid, "name", n), n != "", len(n) > 40.
response(rid, 400, "text/plain; charset=utf-8", "invalid item")
  :- request(rid, "POST", "/items"), form(rid, "name", n), n != "", len(n) <= 40,
     not form(rid, "qty", _).
response(rid, 400, "text/plain; charset=utf-8", "invalid item")
  :- request(rid, "POST", "/items"), form(rid, "name", n), n != "", len(n) <= 40,
     form(rid, "qty", q), not is_amount(q).
response(rid, 400, "text/plain; charset=utf-8", "invalid item")
  :- request(rid, "POST", "/items"), form(rid, "name", n), n != "", len(n) <= 40,
     form(rid, "qty", q), is_amount(q), parse_amount(q) > 1000000.
response(rid, 409, "text/plain; charset=utf-8", "exists")
  :- request(rid, "POST", "/items"), form(rid, "name", n), n != "", len(n) <= 40,
     form(rid, "qty", q), is_amount(q), parse_amount(q) <= 1000000, item(n, _).
response(rid, 201, "text/plain; charset=utf-8", "created")
  :- request(rid, "POST", "/items"), form(rid, "name", n), n != "", len(n) <= 40,
     form(rid, "qty", q), is_amount(q), parse_amount(q) <= 1000000, not item(n, _).
next item(n, parse_amount(q))
  :- request(rid, "POST", "/items"), form(rid, "name", n), n != "", len(n) <= 40,
     form(rid, "qty", q), is_amount(q), parse_amount(q) <= 1000000, not item(n, _).

// POST /items/NAME/add/N.
response(rid, 404, "text/plain; charset=utf-8", "not found")
  :- request(rid, "POST", _), segment(rid, 1, "items"), segment(rid, 2, n),
     segment(rid, 3, "add"), segment(rid, 4, a), not segment(rid, 5, _),
     not item(n, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid amount")
  :- request(rid, "POST", _), segment(rid, 1, "items"), segment(rid, 2, n),
     segment(rid, 3, "add"), segment(rid, 4, a), not segment(rid, 5, _),
     item(n, _), not is_amount(a).
response(rid, 409, "text/plain; charset=utf-8", "too many")
  :- request(rid, "POST", _), segment(rid, 1, "items"), segment(rid, 2, n),
     segment(rid, 3, "add"), segment(rid, 4, a), not segment(rid, 5, _),
     item(n, q), is_amount(a), parse_amount(a) >= 1, q + parse_amount(a) > 1000000.
response(rid, 200, "text/plain; charset=utf-8", show(q + a))
  :- request(rid, "POST", _), segment(rid, 1, "items"), segment(rid, 2, n),
     segment(rid, 3, "add"), segment(rid, 4, a), not segment(rid, 5, _),
     item(n, q), is_amount(a), parse_amount(a) >= 1, q + parse_amount(a) <= 1000000,
     a = parse_amount(a).
next item(n, q + a)
  :- request(rid, "POST", _), segment(rid, 1, "items"), segment(rid, 2, n),
     segment(rid, 3, "add"), segment(rid, 4, a), not segment(rid, 5, _),
     item(n, q), is_amount(a), parse_amount(a) >= 1, q + parse_amount(a) <= 1000000,
     a = parse_amount(a).

// POST /items/NAME/take/N.
response(rid, 404, "text/plain; charset=utf-8", "not found")
  :- request(rid, "POST", _), segment(rid, 1, "items"), segment(rid, 2, n),
     segment(rid, 3, "take"), segment(rid, 4, a), not segment(rid, 5, _),
     not item(n, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid amount")
  :- request(rid, "POST", _), segment(rid, 1, "items"), segment(rid, 2, n),
     segment(rid, 3, "take"), segment(rid, 4, a), not segment(rid, 5, _),
     item(n, _), not is_amount(a).
response(rid, 409, "text/plain; charset=utf-8", "not enough")
  :- request(rid, "POST", _), segment(rid, 1, "items"), segment(rid, 2, n),
     segment(rid, 3, "take"), segment(rid, 4, a), not segment(rid, 5, _),
     item(n, q), is_amount(a), parse_amount(a) >= 1, parse_amount(a) > q.
response(rid, 200, "text/plain; charset=utf-8", show(q - a))
  :- request(rid, "POST", _), segment(rid, 1, "items"), segment(rid, 2, n),
     segment(rid, 3, "take"), segment(rid, 4, a), not segment(rid, 5, _),
     item(n, q), is_amount(a), parse_amount(a) >= 1, parse_amount(a) <= q,
     a = parse_amount(a).
next item(n, q - a)
  :- request(rid, "POST", _), segment(rid, 1, "items"), segment(rid, 2, n),
     segment(rid, 3, "take"), segment(rid, 4, a), not segment(rid, 5, _),
     item(n, q), is_amount(a), parse_amount(a) >= 1, parse_amount(a) <= q,
     a = parse_amount(a).

// POST /items/NAME/delete.
response(rid, 404, "text/plain; charset=utf-8", "not found")
  :- request(rid, "POST", _), segment(rid, 1, "items"), segment(rid, 2, n),
     segment(rid, 3, "delete"), not segment(rid, 4, _), not item(n, _).
response(rid, 200, "text/plain; charset=utf-8", "deleted")
  :- request(rid, "POST", _), segment(rid, 1, "items"), segment(rid, 2, n),
     segment(rid, 3, "delete"), not segment(rid, 4, _), item(n, _).

// Anything else.
response(rid, 404, "text/plain; charset=utf-8", "not found")
  :- request(rid, "GET", _), not first_seg(rid, _).
response(rid, 404, "text/plain; charset=utf-8", "not found")
  :- request(rid, "GET", _), first_seg(rid, s), s != "items".
response(rid, 404, "text/plain; charset=utf-8", "not found")
  :- request(rid, "POST", _), not first_seg(rid, _).
response(rid, 404, "text/plain; charset=utf-8", "not found")
  :- request(rid, "POST", _), first_seg(rid, s), s != "items".
response(rid, 404, "text/plain; charset=utf-8", "not found")
  :- request(rid, "POST", _), first_seg(rid, "items"), not segment(rid, 2, _).
response(rid, 404, "text/plain; charset=utf-8", "not found")
  :- request(rid, "POST", _), first_seg(rid, "items"), segment(rid, 2, n),
     not segment(rid, 3, _).
response(rid, 404, "text/plain; charset=utf-8", "not found")
  :- request(rid, "POST", _), first_seg(rid, "items"), segment(rid, 2, n),
     segment(rid, 3, w), w != "add", w != "take", w != "delete".
response(rid, 404, "text/plain; charset=utf-8", "not found")
  :- request(rid, "POST", _), first_seg(rid, "items"), segment(rid, 2, n),
     segment(rid, 3, w), w == "add", not segment(rid, 4, _).
response(rid, 404, "text/plain; charset=utf-8", "not found")
  :- request(rid, "POST", _), first_seg(rid, "items"), segment(rid, 2, n),
     segment(rid, 3, w), w == "add", segment(rid, 4, a), segment(rid, 5, _).
response(rid, 404, "text/plain; charset=utf-8", "not found")
  :- request(rid, "POST", _), first_seg(rid, "items"), segment(rid, 2, n),
     segment(rid, 3, w), w == "take", not segment(rid, 4, _).
response(rid, 404, "text/plain; charset=utf-8", "not found")
  :- request(rid, "POST", _), first_seg(rid, "items"), segment(rid, 2, n),
     segment(rid, 3, w), w == "take", segment(rid, 4, a), segment(rid, 5, _).
response(rid, 404, "text/plain; charset=utf-8", "not found")
  :- request(rid, "POST", _), first_seg(rid, "items"), segment(rid, 2, n),
     segment(rid, 3, "delete"), segment(rid, 4, _).
response(rid, 405, "text/plain; charset=utf-8", "method not allowed")
  :- request(rid, m, _), m != "GET", m != "POST".
