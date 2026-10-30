input request(rid: int, method: str, path: str)
state item(name: str, qty: int)
view items(rid: int, rows: list<(str, int)>)
view item_by_name(nm: str, row: (str, int))
output response(rid: int, status: int, ctype: str, body: str)

// All items ordered by name
items(rid, collect((name, qty))) :- request(rid, "GET", "/items"), item(name, qty).

// Find item by name
item_by_name(nm, (nm, q)) :- item(nm, q).

// GET /items
response(rid, 200, "text/plain; charset=utf-8", join(fold rows from nil<str> with (r, s) => s ++ show(r.0) ++ " " ++ show(r.1) ++ "\n"))
:- request(rid, "GET", "/items"), items(rid, rows).

// GET /items/NAME - success
response(rid, 200, "text/plain; charset=utf-8", nm ++ " " ++ show(q))
:- request(rid, "GET", "/items/" ++ nm), item_by_name(nm, (nm, q)).

// GET /items/NAME - not found
response(rid, 404, "text/plain; charset=utf-8", "not found")
:- request(rid, "GET", "/items/" ++ nm), not item_by_name(nm, _).

// POST /items - invalid (bad name)
response(rid, 400, "text/plain; charset=utf-8", "invalid item")
:- request(rid, "POST", "/items"), form(rid, "name", n), len(n) == 0,
   form(rid, "qty", _).

// POST /items - invalid (name too long)
response(rid, 400, "text/plain; charset=utf-8", "invalid item")
:- request(rid, "POST", "/items"), form(rid, "name", n), len(n) > 40,
   form(rid, "qty", _).

// POST /items - invalid (not an amount)
response(rid, 400, "text/plain; charset=utf-8", "invalid item")
:- request(rid, "POST", "/items"), form(rid, "name", n), len(n) > 0 && len(n) <= 40,
   form(rid, "qty", q), not is_amount(q).

// POST /items - invalid (qty too large)
response(rid, 400, "text/plain; charset=utf-8", "invalid item")
:- request(rid, "POST", "/items"), form(rid, "name", n), len(n) > 0 && len(n) <= 40,
   form(rid, "qty", q), is_amount(q), int(q) > 1000000.

// POST /items - exists
response(rid, 409, "text/plain; charset=utf-8", "exists")
:- request(rid, "POST", "/items"), form(rid, "name", nm), item(nm, _).

// POST /items - create
next item(nm, q) :- request(rid, "POST", "/items"), form(rid, "name", nm), form(rid, "qty", q),
                   not item(nm, _), is_amount(q), int(q) <= 1000000.
response(rid, 201, "text/plain; charset=utf-8", "created")
:- request(rid, "POST", "/items"), form(rid, "name", nm), form(rid, "qty", q),
   not item(nm, _), is_amount(q), int(q) <= 1000000.

// POST /items/NAME/add/N
response(rid, 404, "text/plain; charset=utf-8", "not found")
:- request(rid, "POST", "/items/" ++ nm ++ "/add/" ++ a), not item_by_name(nm, _).

response(rid, 400, "text/plain; charset=utf-8", "invalid amount")
:- request(rid, "POST", "/items/" ++ nm ++ "/add/" ++ a), not is_amount(a).

response(rid, 400, "text/plain; charset=utf-8", "invalid amount")
:- request(rid, "POST", "/items/" ++ nm ++ "/add/" ++ a), is_amount(a), int(a) == 0.

response(rid, 409, "text/plain; charset=utf-8", "too many")
:- request(rid, "POST", "/items/" ++ nm ++ "/add/" ++ a), item(nm, q),
   is_amount(a), int(a) > 0, q + int(a) > 1000000.

next item(nm, q + a) :- request(rid, "POST", "/items/" ++ nm ++ "/add/" ++ a), item(nm, q),
                       is_amount(a), int(a) > 0, q + int(a) <= 1000000.
response(rid, 200, "text/plain; charset=utf-8", show(q + a))
:- request(rid, "POST", "/items/" ++ nm ++ "/add/" ++ a), item(nm, q),
   is_amount(a), int(a) > 0, q + int(a) <= 1000000.

// POST /items/NAME/take/N
response(rid, 404, "text/plain; charset=utf-8", "not found")
:- request(rid, "POST", "/items/" ++ nm ++ "/take/" ++ a), not item_by_name(nm, _).

response(rid, 400, "text/plain; charset=utf-8", "invalid amount")
:- request(rid, "POST", "/items/" ++ nm ++ "/take/" ++ a), not is_amount(a).

response(rid, 400, "text/plain; charset=utf-8", "invalid amount")
:- request(rid, "POST", "/items/" ++ nm ++ "/take/" ++ a), is_amount(a), int(a) == 0.

response(rid, 409, "text/plain; charset=utf-8", "not enough")
:- request(rid, "POST", "/items/" ++ nm ++ "/take/" ++ a), item(nm, q),
   is_amount(a), int(a) > 0, int(a) > q.

next item(nm, q - a) :- request(rid, "POST", "/items/" ++ nm ++ "/take/" ++ a), item(nm, q),
                       is_amount(a), int(a) > 0, int(a) <= q.
response(rid, 200, "text/plain; charset=utf-8", show(q - a))
:- request(rid, "POST", "/items/" ++ nm ++ "/take/" ++ a), item(nm, q),
   is_amount(a), int(a) > 0, int(a) <= q.

// POST /items/NAME/delete
response(rid, 404, "text/plain; charset=utf-8", "not found")
:- request(rid, "POST", "/items/" ++ nm ++ "/delete"), not item_by_name(nm, _).

next item(nm, _) :- request(rid, "POST", "/items/" ++ nm ++ "/delete"), item(nm, _).
response(rid, 200, "text/plain; charset=utf-8", "deleted")
:- request(rid, "POST", "/items/" ++ nm ++ "/delete"), item(nm, _).

// Any other GET path
response(rid, 404, "text/plain; charset=utf-8", "not found")
:- request(rid, "GET", p), p != "/items", p != "/items/" ++ _, p != "/items/" ++ _ ++ "/add/" ++ _,
   p != "/items/" ++ _ ++ "/take/" ++ _, p != "/items/" ++ _ ++ "/delete".

// Any other POST path
response(rid, 404, "text/plain; charset=utf-8", "not found")
:- request(rid, "POST", p), p != "/items", p != "/items/" ++ _, p != "/items/" ++ _ ++ "/add/" ++ _,
   p != "/items/" ++ _ ++ "/take/" ++ _, p != "/items/" ++ _ ++ "/delete".

// Any other method
response(rid, 405, "text/plain; charset=utf-8", "method not allowed")
:- request(rid, m, p), m != "GET", m != "POST".

// Properties
always item(name, qty) => qty >= 0 && qty <= 1000000.
always item(name, qty) => len(name) > 0 && len(name) <= 40.

key item(name).

answers request(rid) by response(rid), redirect(rid).
