// Inventory API - stock-keeping system
// All responses are text/plain; charset=utf-8

input request(rid: int, method: str, path: str)
state item(name: str, qty: int)
view items_view(rows: list<(str, int)>)
output response(rid: int, status: int, ctype: str, body: str)
output redirect(rid: int, location: str)

// Properties
always item(name, qty) => name != "" && len(name) <= 40 && qty >= 0 && qty <= 1000000.
key item(name).
answers request(rid) by response(rid), redirect(rid).

// GET /items - list all items ordered by name
items_view(collect((name, qty))) :- request(rid, "GET", "/items"), item(name, qty).
next response(rid, 200, "text/plain; charset=utf-8", join(fold rows from nil<str> with (r, s) => r ++ "\n" ++ show(r.0) ++ " " ++ show(r.1) ++ s)) :- form(rid, "items_view", _), items_view(_, rows), not empty(rows).
next response(rid, 200, "text/plain; charset=utf-8", "") :- request(rid, "GET", "/items"), items_view(_, rows), empty(rows).

// GET /items/NAME - get single item
item_view(n, q) :- request(rid, "GET", "/items/" ++ n), item(n, q).
next response(rid, 200, "text/plain; charset=utf-8", n ++ " " ++ show(q)) :- request(rid, "GET", "/items/" ++ n), item(n, q).
next response(rid, 404, "text/plain; charset=utf-8", "not found") :- request(rid, "GET", "/items/" ++ n), not touched(n).

// POST /items - create new item
parse_qty(qty) :- request(rid, "POST", "/items"), form(rid, "name", name), form(rid, "qty", int(qty)), name != "" && len(name) <= 40 && qty >= 0 && qty <= 1000000.
next response(rid, 409, "text/plain; charset=utf-8", "exists") :- request(rid, "POST", "/items"), form(rid, "name", name), item(name, _).
next response(rid, 400, "text/plain; charset=utf-8", "invalid item") :- request(rid, "POST", "/items"), form(rid, "name", name), form(rid, "qty", _), name == "" || len(name) > 40.
next response(rid, 201, "text/plain; charset=utf-8", "created") :- request(rid, "POST", "/items"), form(rid, "name", name), form(rid, "qty", int(qty)), name != "" && len(name) <= 40 && qty >= 0 && qty <= 1000000, not touched(name).
next item(name, qty) :- request(rid, "POST", "/items"), form(rid, "name", name), form(rid, "qty", int(qty)), name != "" && len(name) <= 40 && qty >= 0 && qty <= 1000000, not touched(name).

// POST /items/NAME/add/N - add amount to item
add_amount(name, n) :- request(rid, "POST", "/items/" ++ name ++ "/add/" ++ n), item(name, old_q), int(new_q) = old_q + int(n), new_q <= 1000000.
next response(rid, 404, "text/plain; charset=utf-8", "not found") :- request(rid, "POST", "/items/" ++ name ++ "/add/" ++ n), not touched(name).
next response(rid, 400, "text/plain; charset=utf-8", "invalid amount") :- request(rid, "POST", "/items/" ++ name ++ "/add/" ++ n), not touched(name), int(n) < 1 || int(n) == 0.
next response(rid, 409, "text/plain; charset=utf-8", "too many") :- request(rid, "POST", "/items/" ++ name ++ "/add/" ++ n), item(name, old_q), int(new_q) = old_q + int(n), new_q > 1000000.
next response(rid, 200, "text/plain; charset=utf-8", show(new_q)) :- request(rid, "POST", "/items/" ++ name ++ "/add/" ++ n), item(name, old_q), int(new_q) = old_q + int(n), new_q <= 1000000, not touched(name).
next item(name, new_q) :- request(rid, "POST", "/items/" ++ name ++ "/add/" ++ n), item(name, old_q), int(new_q) = old_q + int(n), new_q <= 1000000, not touched(name).

// POST /items/NAME/take/N - take amount from item
take_amount(name, n) :- request(rid, "POST", "/items/" ++ name ++ "/take/" ++ n), item(name, old_q), int(new_q) = old_q - int(n), new_q >= 0.
next response(rid, 404, "text/plain; charset=utf-8", "not found") :- request(rid, "POST", "/items/" ++ name ++ "/take/" ++ n), not touched(name).
next response(rid, 400, "text/plain; charset=utf-8", "invalid amount") :- request(rid, "POST", "/items/" ++ name ++ "/take/" ++ n), not touched(name), int(n) < 1 || int(n) == 0.
next response(rid, 409, "text/plain; charset=utf-8", "not enough") :- request(rid, "POST", "/items/" ++ name ++ "/take/" ++ n), item(name, old_q), int(new_q) = old_q - int(n), new_q < 0.
next response(rid, 200, "text/plain; charset=utf-8", show(new_q)) :- request(rid, "POST", "/items/" ++ name ++ "/take/" ++ n), item(name, old_q), int(new_q) = old_q - int(n), new_q >= 0, not touched(name).
next item(name, new_q) :- request(rid, "POST", "/items/" ++ name ++ "/take/" ++ n), item(name, old_q), int(new_q) = old_q - int(n), new_q >= 0, not touched(name).

// POST /items/NAME/delete - delete item
next response(rid, 404, "text/plain; charset=utf-8", "not found") :- request(rid, "POST", "/items/" ++ name ++ "/delete"), not touched(name).
next response(rid, 200, "text/plain; charset=utf-8", "deleted") :- request(rid, "POST", "/items/" ++ name ++ "/delete"), item(name, _), not touched(name).

// Catch-all for other paths
next response(rid, 404, "text/plain; charset=utf-8", "not found") :- request(rid, m, p), m == "GET" || m == "POST", p != "/items" && p != "/items/" ++ _ ++ "/add/" ++ _ && p != "/items/" ++ _ ++ "/take/" ++ _ && p != "/items/" ++ _ ++ "/delete".
next response(rid, 405, "text/plain; charset=utf-8", "method not allowed") :- request(rid, m, p), m != "GET" && m != "POST".