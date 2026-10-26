state item(name: str, qty: int)

output response(rid: int, status: int, ctype: str, body: str)

always item(name, qty) => qty >= 0 && qty <= 1000000.
always item(name, qty) => name != "" && len(name) <= 40.
key item(name).
key response(rid).
answers request(rid) by response(rid).

// ---- POST /items validation ----

view post_items(rid: int)
post_items(rid) :- request(rid, "POST", "/items").

view post_items_fields(rid: int, name: str, qty_str: str)
post_items_fields(rid, name, qty_str) :-
    post_items(rid),
    form(rid, "name", name),
    form(rid, "qty", qty_str).

view valid_item(rid: int, name: str, qty: int)
valid_item(rid, name, qty) :-
    post_items_fields(rid, name, qty_str),
    name != "",
    len(name) <= 40,
    qty = int(qty_str),
    qty >= 0 && qty <= 1000000,
    qty_str == show(qty).

view creating(name: str)
creating(name) :- valid_item(rid, name, _).

// ---- Add ----

view add_req(rid: int, name: str, n: int)
add_req(rid, name, n) :-
    request(rid, "POST", p),
    starts_with(p, "/items/"),
    segment(rid, 1, name),
    segment(rid, 2, "add"),
    segment(rid, 3, n_str),
    not segment(rid, 4, _),
    n = int(n_str),
    n >= 1,
    n_str == show(n).

view add_ok(rid: int, name: str, new_qty: int)
add_ok(rid, name, new_qty) :-
    add_req(rid, name, n),
    item(name, qty),
    new_qty = qty + n,
    new_qty <= 1000000.

view add_too_many(rid: int, name: str)
add_too_many(rid, name) :-
    add_req(rid, name, n),
    item(name, qty),
    new_qty = qty + n,
    new_qty > 1000000.

view adding(name: str)
adding(name) :- add_ok(rid, name, _).

// ---- Take ----

view take_req(rid: int, name: str, n: int)
take_req(rid, name, n) :-
    request(rid, "POST", p),
    starts_with(p, "/items/"),
    segment(rid, 1, name),
    segment(rid, 2, "take"),
    segment(rid, 3, n_str),
    not segment(rid, 4, _),
    n = int(n_str),
    n >= 1,
    n_str == show(n).

view take_ok(rid: int, name: str, new_qty: int)
take_ok(rid, name, new_qty) :-
    take_req(rid, name, n),
    item(name, qty),
    new_qty = qty - n,
    new_qty >= 0.

view take_not_enough(rid: int, name: str)
take_not_enough(rid, name) :-
    take_req(rid, name, n),
    item(name, qty),
    new_qty = qty - n,
    new_qty < 0.

view taking(name: str)
taking(name) :- take_ok(rid, name, _).

// ---- Delete ----

view to_delete(rid: int, name: str)
to_delete(rid, name) :-
    request(rid, "POST", p),
    starts_with(p, "/items/"),
    segment(rid, 1, name),
    segment(rid, 2, "delete"),
    not segment(rid, 3, _).

view deleting(name: str)
deleting(name) :- to_delete(rid, name).

// ---- State updates ----

next item(name, qty) :- valid_item(rid, name, qty), not item(name, _).
next item(name, new_qty) :- add_ok(rid, name, new_qty).
next item(name, new_qty) :- take_ok(rid, name, new_qty).
next item(name, qty) :-
    item(name, qty),
    not creating(name),
    not adding(name),
    not taking(name),
    not deleting(name).

// ---- GET /items ----

view item_rows(rid: int, rows: list<(str, int)>)
item_rows(rid, collect((name, qty))) :-
    request(rid, "GET", "/items"),
    item(name, qty).

response(rid, 200, "text/plain; charset=utf-8", body) :-
    item_rows(rid, rows),
    body = join(fold rows from nil<str> with (r, acc) => (r.0 ++ " " ++ show(r.1) ++ "\n") :: acc).

response(rid, 200, "text/plain; charset=utf-8", "") :-
    request(rid, "GET", "/items"),
    not item_rows(rid, _).

// ---- GET /items/NAME ----

response(rid, 200, "text/plain; charset=utf-8", name ++ " " ++ show(qty)) :-
    request(rid, "GET", p),
    starts_with(p, "/items/"),
    segment(rid, 1, name),
    not segment(rid, 2, _),
    item(name, qty).

response(rid, 404, "text/plain; charset=utf-8", "not found") :-
    request(rid, "GET", p),
    starts_with(p, "/items/"),
    segment(rid, 1, name),
    not segment(rid, 2, _),
    not item(name, _).

// ---- POST /items ----

response(rid, 201, "text/plain; charset=utf-8", "created") :-
    valid_item(rid, name, qty), not item(name, _).

response(rid, 409, "text/plain; charset=utf-8", "exists") :-
    valid_item(rid, name, _), item(name, _).

response(rid, 400, "text/plain; charset=utf-8", "invalid item") :-
    post_items(rid), not post_items_fields(rid, _, _).

response(rid, 400, "text/plain; charset=utf-8", "invalid item") :-
    post_items_fields(rid, name, qty_str), not valid_item(rid, _, _).

// ---- POST /items/NAME/add/N ----

response(rid, 200, "text/plain; charset=utf-8", show(new_qty)) :-
    add_ok(rid, name, new_qty).

response(rid, 409, "text/plain; charset=utf-8", "too many") :-
    add_too_many(rid, name).

response(rid, 404, "text/plain; charset=utf-8", "not found") :-
    add_req(rid, name, n), not item(name, _).

response(rid, 400, "text/plain; charset=utf-8", "invalid amount") :-
    request(rid, "POST", p),
    starts_with(p, "/items/"),
    segment(rid, 1, name),
    segment(rid, 2, "add"),
    segment(rid, 3, n_str),
    not segment(rid, 4, _),
    n = int(n_str),
    n < 1.

response(rid, 400, "text/plain; charset=utf-8", "invalid amount") :-
    request(rid, "POST", p),
    starts_with(p, "/items/"),
    segment(rid, 1, name),
    segment(rid, 2, "add"),
    segment(rid, 3, n_str),
    not segment(rid, 4, _),
    n = int(n_str),
    n >= 1,
    n_str != show(n).

// ---- POST /items/NAME/take/N ----

response(rid, 200, "text/plain; charset=utf-8", show(new_qty)) :-
    take_ok(rid, name, new_qty).

response(rid, 409, "text/plain; charset=utf-8", "not enough") :-
    take_not_enough(rid, name).

response(rid, 404, "text/plain; charset=utf-8", "not found") :-
    take_req(rid, name, n), not item(name, _).

response(rid, 400, "text/plain; charset=utf-8", "invalid amount") :-
    request(rid, "POST", p),
    starts_with(p, "/items/"),
    segment(rid, 1, name),
    segment(rid, 2, "take"),
    segment(rid, 3, n_str),
    not segment(rid, 4, _),
    n = int(n_str),
    n < 1.

response(rid, 400, "text/plain; charset=utf-8", "invalid amount") :-
    request(rid, "POST", p),
    starts_with(p, "/items/"),
    segment(rid, 1, name),
    segment(rid, 2, "take"),
    segment(rid, 3, n_str),
    not segment(rid, 4, _),
    n = int(n_str),
    n >= 1,
    n_str != show(n).

// ---- POST /items/NAME/delete ----

response(rid, 200, "text/plain; charset=utf-8", "deleted") :-
    to_delete(rid, name), item(name, _).

response(rid, 404, "text/plain; charset=utf-8", "not found") :-
    to_delete(rid, name), not item(name, _).

// ---- 404 for unmatched paths ----

// GET /items/NAME/add (no N)
response(rid, 404, "text/plain; charset=utf-8", "not found") :-
    request(rid, "GET", p),
    starts_with(p, "/items/"),
    segment(rid, 1, name),
    segment(rid, 2, "add"),
    not segment(rid, 3, _).

// GET /items/NAME/take (no N)
response(rid, 404, "text/plain; charset=utf-8", "not found") :-
    request(rid, "GET", p),
    starts_with(p, "/items/"),
    segment(rid, 1, name),
    segment(rid, 2, "take"),
    not segment(rid, 3, _).

// GET /items/NAME/delete/N (extra segment)
response(rid, 404, "text/plain; charset=utf-8", "not found") :-
    request(rid, "GET", p),
    starts_with(p, "/items/"),
    segment(rid, 1, name),
    segment(rid, 2, "delete"),
    segment(rid, 3, _).

// GET /items/NAME/add/N/extra
response(rid, 404, "text/plain; charset=utf-8", "not found") :-
    request(rid, "GET", p),
    starts_with(p, "/items/"),
    segment(rid, 1, name),
    segment(rid, 2, "add"),
    segment(rid, 3, n_str),
    segment(rid, 4, _).

// GET /items/NAME/take/N/extra
response(rid, 404, "text/plain; charset=utf-8", "not found") :-
    request(rid, "GET", p),
    starts_with(p, "/items/"),
    segment(rid, 1, name),
    segment(rid, 2, "take"),
    segment(rid, 3, n_str),
    segment(rid, 4, _).

// GET /items/NAME/something_else
response(rid, 404, "text/plain; charset=utf-8", "not found") :-
    request(rid, "GET", p),
    starts_with(p, "/items/"),
    segment(rid, 1, name),
    segment(rid, 2, other),
    !(other == "add" || other == "take" || other == "delete").

// GET /items/something_not_an_action
response(rid, 404, "text/plain; charset=utf-8", "not found") :-
    request(rid, "GET", p),
    starts_with(p, "/items/"),
    segment(rid, 1, name),
    not segment(rid, 2, _).

// POST /items/NAME/something_else
response(rid, 404, "text/plain; charset=utf-8", "not found") :-
    request(rid, "POST", p),
    starts_with(p, "/items/"),
    segment(rid, 1, name),
    segment(rid, 2, other),
    !(other == "add" || other == "take" || other == "delete").

// POST /items/NAME/add (no N)
response(rid, 404, "text/plain; charset=utf-8", "not found") :-
    request(rid, "POST", p),
    starts_with(p, "/items/"),
    segment(rid, 1, name),
    segment(rid, 2, "add"),
    not segment(rid, 3, _).

// POST /items/NAME/add/N/extra
response(rid, 404, "text/plain; charset=utf-8", "not found") :-
    request(rid, "POST", p),
    starts_with(p, "/items/"),
    segment(rid, 1, name),
    segment(rid, 2, "add"),
    segment(rid, 3, n_str),
    segment(rid, 4, _).

// POST /items/NAME/take (no N)
response(rid, 404, "text/plain; charset=utf-8", "not found") :-
    request(rid, "POST", p),
    starts_with(p, "/items/"),
    segment(rid, 1, name),
    segment(rid, 2, "take"),
    not segment(rid, 3, _).

// POST /items/NAME/take/N/extra
response(rid, 404, "text/plain; charset=utf-8", "not found") :-
    request(rid, "POST", p),
    starts_with(p, "/items/"),
    segment(rid, 1, name),
    segment(rid, 2, "take"),
    segment(rid, 3, n_str),
    segment(rid, 4, _).

// POST /items/NAME/delete/N
response(rid, 404, "text/plain; charset=utf-8", "not found") :-
    request(rid, "POST", p),
    starts_with(p, "/items/"),
    segment(rid, 1, name),
    segment(rid, 2, "delete"),
    segment(rid, 3, _).

// GET other (not /items and not /items/...)
view get_other(rid: int, p: str)
get_other(rid, p) :- request(rid, "GET", p), p != "/items".

response(rid, 404, "text/plain; charset=utf-8", "not found") :-
    get_other(rid, p),
    not starts_with(p, "/items/").

// POST other (not /items and not /items/...)
view post_other(rid: int, p: str)
post_other(rid, p) :- request(rid, "POST", p), p != "/items".

response(rid, 404, "text/plain; charset=utf-8", "not found") :-
    post_other(rid, p),
    not starts_with(p, "/items/").

// ---- 405 for other methods ----

response(rid, 405, "text/plain; charset=utf-8", "method not allowed") :-
    request(rid, m, _),
    m != "GET",
    m != "POST".
