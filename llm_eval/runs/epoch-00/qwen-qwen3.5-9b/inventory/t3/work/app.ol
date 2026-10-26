// Inventory API - stock keeping unit
input request(rid: int, method: str, path: str)
state  item(name: str, qty: int)
view   items(rows: list<(str, int)>)
output response(rid: int, status: int, ctype: str, body: str)
output redirect(rid: int, location: str)

always item(name, qty) => len(name) >= 1 && len(name) <= 40 && qty >= 0 && qty <= 1000000
key item(name).
answers request(rid) by response(rid), redirect(rid).

view items(rows: list<(str, int)>)
items(rows, collect((name, qty))) :- request(rid, "GET", "/items"), item(name, qty), not touched(rid, _).

response(rid, 200, """text/plain; charset=utf-8""", join(fold rows from nil<str> with (r, s) => r ++ "\n" ++ show(r.0) ++ " " ++ show(r.1) ++ s)) :- items(rows, _).

view item_get(name: str, qty: int)
item_get(n, q) :- request(rid, "GET", "/items/" ++ n), item(n, q), not touched(rid, _).

response(rid, 200, """text/plain; charset=utf-8""", show(item_get.0) ++ " " ++ show(item_get.1)) :- request(rid, "GET", "/items/" ++ n), item_get(n, q), not touched(rid, _).
response(rid, 404, """text/plain; charset=utf-8""", "not found") :- request(rid, "GET", "/items/" ++ n), not item_get(n, _), not touched(rid, _).

view post_item(name: str, qty: int, exists: bool)
post_item(n, q, false) :- request(rid, "POST", "/items"), form(rid, "name", n), form(rid, "qty", q), not item(n, _), not touched(rid, _).
post_item(n, q, true) :- request(rid, "POST", "/items"), form(rid, "name", n), form(rid, "qty", q), item(n, _), not touched(rid, _).

response(rid, 400, """text/plain; charset=utf-8""", "invalid item") :- request(rid, "POST", "/items"), form(rid, "name", n), len(n) == 0, not touched(rid, _).
response(rid, 400, """text/plain; charset=utf-8""", "invalid item") :- request(rid, "POST", "/items"), form(rid, "name", n), len(n) > 40, not touched(rid, _).
response(rid, 400, """text/plain; charset=utf-8""", "invalid item") :- request(rid, "POST", "/items"), form(rid, "name", n), form(rid, "qty", q), not amount(n, q), not touched(rid, _).
response(rid, 409, """text/plain; charset=utf-8""", "exists") :- request(rid, "POST", "/items"), form(rid, "name", n), form(rid, "qty", q), item(n, _), not touched(rid, _).
next item(n, q) :- request(rid, "POST", "/items"), form(rid, "name", n), form(rid, "qty", q), not item(n, _), amount(n, q), q <= 1000000.
response(rid, 201, """text/plain; charset=utf-8""", "created") :- request(rid, "POST", "/items"), form(rid, "name", n), form(rid, "qty", q), not item(n, _), amount(n, q), q <= 1000000, not touched(rid, _).

fn is_amount(s: str) = starts_with(s, "0") || len(s) > 1 && s.0 != '0' && s.0 >= '0' && s.0 < '9'.
fn amount(v: str, i: int) = is_amount(v) && i >= 0.

view add_item(name: str, old_qty: int, new_qty: int, ok: bool)
add_item(n, o, o + v, true) :- request(rid, "POST", "/items/" ++ n ++ "/add/" ++ v), item(n, o), amount(v, v), v >= 1, o + v <= 1000000, not touched(rid, _).
add_item(n, o, _, false) :- request(rid, "POST", "/items/" ++ n ++ "/add/" ++ v), item(n, o), amount(v, v), v >= 1, o + v > 1000000, not touched(rid, _).
add_item(n, o, _, false) :- request(rid, "POST", "/items/" ++ n ++ "/add/" ++ v), not item(n, _), not touched(rid, _).
add_item(n, o, _, false) :- request(rid, "POST", "/items/" ++ n ++ "/add/" ++ v), not amount(v, _), not touched(rid, _).

response(rid, 404, """text/plain; charset=utf-8""", "not found") :- request(rid, "POST", "/items/" ++ n ++ "/add/" ++ v), not item(n, _), not touched(rid, _).
response(rid, 400, """text/plain; charset=utf-8""", "invalid amount") :- request(rid, "POST", "/items/" ++ n ++ "/add/" ++ v), not amount(v, _), not touched(rid, _).
response(rid, 400, """text/plain; charset=utf-8""", "invalid amount") :- request(rid, "POST", "/items/" ++ n ++ "/add/" ++ v), amount(v, v), v == 0, not touched(rid, _).
response(rid, 409, """text/plain; charset=utf-8""", "too many") :- request(rid, "POST", "/items/" ++ n ++ "/add/" ++ v), item(n, o), amount(v, v), v >= 1, o + v > 1000000, not touched(rid, _).
next item(n, o + v) :- request(rid, "POST", "/items/" ++ n ++ "/add/" ++ v), item(n, o), amount(v, v), v >= 1, o + v <= 1000000, not touched(rid, _).
response(rid, 200, """text/plain; charset=utf-8""", show(o + v)) :- request(rid, "POST", "/items/" ++ n ++ "/add/" ++ v), item(n, o), amount(v, v), v >= 1, o + v <= 1000000, not touched(rid, _).

view take_item(name: str, old_qty: int, new_qty: int, ok: bool)
take_item(n, o, o - v, true) :- request(rid, "POST", "/items/" ++ n ++ "/take/" ++ v), item(n, o), amount(v, v), v >= 1, o - v >= 0, not touched(rid, _).
take_item(n, o, _, false) :- request(rid, "POST", "/items/" ++ n ++ "/take/" ++ v), item(n, o), amount(v, v), v >= 1, o - v < 0, not touched(rid, _).
take_item(n, o, _, false) :- request(rid, "POST", "/items/" ++ n ++ "/take/" ++ v), not item(n, _), not touched(rid, _).
take_item(n, o, _, false) :- request(rid, "POST", "/items/" ++ n ++ "/take/" ++ v), not amount(v, _), not touched(rid, _).

response(rid, 404, """text/plain; charset=utf-8""", "not found") :- request(rid, "POST", "/items/" ++ n ++ "/take/" ++ v), not item(n, _), not touched(rid, _).
response(rid, 400, """text/plain; charset=utf-8""", "invalid amount") :- request(rid, "POST", "/items/" ++ n ++ "/take/" ++ v), not amount(v, _), not touched(rid, _).
response(rid, 400, """text/plain; charset=utf-8""", "invalid amount") :- request(rid, "POST", "/items/" ++ n ++ "/take/" ++ v), amount(v, v), v == 0, not touched(rid, _).
response(rid, 409, """text/plain; charset=utf-8""", "not enough") :- request(rid, "POST", "/items/" ++ n ++ "/take/" ++ v), item(n, o), amount(v, v), v >= 1, o - v < 0, not touched(rid, _).
next item(n, o - v) :- request(rid, "POST", "/items/" ++ n ++ "/take/" ++ v), item(n, o), amount(v, v), v >= 1, o - v >= 0, not touched(rid, _).
response(rid, 200, """text/plain; charset=utf-8""", show(o - v)) :- request(rid, "POST", "/items/" ++ n ++ "/take/" ++ v), item(n, o), amount(v, v), v >= 1, o - v >= 0, not touched(rid, _).

view del_item(name: str, exists: bool)
del_item(n, true) :- request(rid, "POST", "/items/" ++ n ++ "/delete"), item(n, _), not touched(rid, _).
del_item(n, false) :- request(rid, "POST", "/items/" ++ n ++ "/delete"), not item(n, _), not touched(rid, _).

response(rid, 404, """text/plain; charset=utf-8""", "not found") :- request(rid, "POST", "/items/" ++ n ++ "/delete"), not item(n, _), not touched(rid, _).
response(rid, 200, """text/plain; charset=utf-8""", "deleted") :- request(rid, "POST", "/items/" ++ n ++ "/delete"), item(n, _), not touched(rid, _).

response(rid, 404, """text/plain; charset=utf-8""", "not found") :- request(rid, m, p), m == "GET", p != "/items" && p != "/items/" ++ _, not touched(rid, _).
response(rid, 405, """text/plain; charset=utf-8""", "method not allowed") :- request(rid, m, p), m != "GET" && m != "POST", not touched(rid, _).
