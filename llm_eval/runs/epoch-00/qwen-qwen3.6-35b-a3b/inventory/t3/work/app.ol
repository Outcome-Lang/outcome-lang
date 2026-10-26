input request(rid: int, method: str, path: str)
input segment(rid: int, pos: int, seg: str)
input form(rid: int, key: str, value: str)

// State: items with name and quantity
state item(name: str, qty: int)

// Properties of state
always item(name, qty) =>
  name != "" && len(name) <= 40 && qty >= 0 && qty <= 1000000.

// Key: at most one item per name
key item(name).

// Answers: every request gets a response
answers request(rid) by response(rid).

// Output
output response(rid: int, status: int, ctype: str, body: str)

// ============================================================
// Views for matching request paths
// ============================================================

// Match GET /items
view get_items(rid: int)
get_items(rid) :-
  request(rid, "GET", "/items").

// Match GET /items/NAME
view get_item(rid: int, name: str)
get_item(rid, name) :-
  request(rid, "GET", p),
  segment(rid, 0, "items"),
  segment(rid, 1, name).

// Match POST /items
view post_items(rid: int)
post_items(rid) :-
  request(rid, "POST", "/items").

// Match POST /items/NAME/add/N (valid amount)
view add_request(rid: int, name: str, n: int)
add_request(rid, name, n) :-
  request(rid, "POST", p),
  segment(rid, 0, "items"),
  segment(rid, 1, name),
  segment(rid, 2, "add"),
  segment(rid, 3, n_str),
  len(n_str) > 0,
  int(n_str) >= 0,
  show(int(n_str)) == n_str,
  n = int(n_str),
  n >= 1.

// Match POST /items/NAME/add/N (invalid amount)
view add_bad_amount(rid: int, name: str, n_str: str)
add_bad_amount(rid, name, n_str) :-
  request(rid, "POST", p),
  segment(rid, 0, "items"),
  segment(rid, 1, name),
  segment(rid, 2, "add"),
  segment(rid, 3, n_str),
  len(n_str) == 0 || int(n_str) < 0 || show(int(n_str)) != n_str || int(n_str) == 0.

// Match POST /items/NAME/take/N (valid amount)
view take_request(rid: int, name: str, n: int)
take_request(rid, name, n) :-
  request(rid, "POST", p),
  segment(rid, 0, "items"),
  segment(rid, 1, name),
  segment(rid, 2, "take"),
  segment(rid, 3, n_str),
  len(n_str) > 0,
  int(n_str) >= 0,
  show(int(n_str)) == n_str,
  n = int(n_str),
  n >= 1.

// Match POST /items/NAME/take/N (invalid amount)
view take_bad_amount(rid: int, name: str, n_str: str)
take_bad_amount(rid, name, n_str) :-
  request(rid, "POST", p),
  segment(rid, 0, "items"),
  segment(rid, 1, name),
  segment(rid, 2, "take"),
  segment(rid, 3, n_str),
  len(n_str) == 0 || int(n_str) < 0 || show(int(n_str)) != n_str || int(n_str) == 0.

// Match POST /items/NAME/delete
view delete_request(rid: int, name: str)
delete_request(rid, name) :-
  request(rid, "POST", p),
  segment(rid, 0, "items"),
  segment(rid, 1, name),
  segment(rid, 2, "delete").

// Match any POST /items/NAME/add/N (including invalid amount)
view add_path(rid: int, name: str, n_str: str)
add_path(rid, name, n_str) :-
  request(rid, "POST", p),
  segment(rid, 0, "items"),
  segment(rid, 1, name),
  segment(rid, 2, "add"),
  segment(rid, 3, n_str).

// Match any POST /items/NAME/take/N (including invalid amount)
view take_path(rid: int, name: str, n_str: str)
take_path(rid, name, n_str) :-
  request(rid, "POST", p),
  segment(rid, 0, "items"),
  segment(rid, 1, name),
  segment(rid, 2, "take"),
  segment(rid, 3, n_str).

// Match POST /items/NAME/delete
view delete_path(rid: int, name: str)
delete_path(rid, name) :-
  request(rid, "POST", p),
  segment(rid, 0, "items"),
  segment(rid, 1, name),
  segment(rid, 2, "delete").

// Match GET /items/NAME (any name)
view get_item_path(rid: int, name: str)
get_item_path(rid, name) :-
  request(rid, "GET", p),
  segment(rid, 0, "items"),
  segment(rid, 1, name).

// ============================================================
// POST /items validation views
// ============================================================

view post_items_valid(rid: int, name: str, qty: int)
post_items_valid(rid, name, qty) :-
  request(rid, "POST", "/items"),
  form(rid, "name", name),
  form(rid, "qty", qty_str),
  name != "",
  len(name) <= 40,
  len(qty_str) > 0,
  int(qty_str) >= 0,
  show(int(qty_str)) == qty_str,
  qty = int(qty_str),
  qty <= 1000000.

view post_items_invalid(rid: int)
post_items_invalid(rid) :-
  request(rid, "POST", "/items"),
  form(rid, "name", name),
  form(rid, "qty", qty_str),
  name == "" || len(name) > 40 || len(qty_str) == 0 || int(qty_str) < 0 || show(int(qty_str)) != qty_str || int(qty_str) > 1000000.

// ============================================================
// GET /items
// ============================================================

// List all items ordered by name
view items_list(rid: int, rows: list<(str, int)>)
items_list(rid, collect((name, qty))) :-
  get_items(rid), item(name, qty).

// GET /items: list all items
response(rid, 200, "text/plain; charset=utf-8", body) :-
  get_items(rid),
  items_list(rid, rows),
  body = fold rows from "" with (r, acc) => acc ++ r.0 ++ " " ++ show(r.1) ++ "\n".

// GET /items: no items
response(rid, 200, "text/plain; charset=utf-8", "") :-
  get_items(rid), not items_list(rid, _).

// ============================================================
// GET /items/NAME
// ============================================================

// Item exists
response(rid, 200, "text/plain; charset=utf-8", body) :-
  get_item(rid, name),
  item(name, qty),
  body = name ++ " " ++ show(qty).

// Item not found
response(rid, 404, "text/plain; charset=utf-8", "not found") :-
  get_item(rid, name), not item(name, _).

// ============================================================
// POST /items
// ============================================================

// Invalid item
response(rid, 400, "text/plain; charset=utf-8", "invalid item") :-
  post_items_invalid(rid).

// Item exists -> 409
response(rid, 409, "text/plain; charset=utf-8", "exists") :-
  post_items_valid(rid, name, qty),
  item(name, _).

// Create new item -> 201
next item(name, qty) :-
  post_items_valid(rid, name, qty),
  not item(name, _).

response(rid, 201, "text/plain; charset=utf-8", "created") :-
  post_items_valid(rid, name, qty),
  not item(name, _).

// ============================================================
// POST /items/NAME/add/N
// ============================================================

// Item not found
response(rid, 404, "text/plain; charset=utf-8", "not found") :-
  add_path(rid, name, n_str),
  not get_item(rid, name).

// Invalid amount
response(rid, 400, "text/plain; charset=utf-8", "invalid amount") :-
  add_bad_amount(rid, name, n_str).

// Too many
response(rid, 409, "text/plain; charset=utf-8", "too many") :-
  add_request(rid, name, n),
  item(name, qty),
  qty + n > 1000000.

// Success: add
next item(name, qty + n) :-
  add_request(rid, name, n),
  item(name, qty).

response(rid, 200, "text/plain; charset=utf-8", body) :-
  add_request(rid, name, n),
  item(name, qty),
  qty + n <= 1000000,
  body = show(qty + n).

// ============================================================
// POST /items/NAME/take/N
// ============================================================

// Item not found
response(rid, 404, "text/plain; charset=utf-8", "not found") :-
  take_path(rid, name, n_str),
  not get_item(rid, name).

// Invalid amount
response(rid, 400, "text/plain; charset=utf-8", "invalid amount") :-
  take_bad_amount(rid, name, n_str).

// Not enough
response(rid, 409, "text/plain; charset=utf-8", "not enough") :-
  take_request(rid, name, n),
  item(name, qty),
  n > qty.

// Success: take
next item(name, qty - n) :-
  take_request(rid, name, n),
  item(name, qty).

response(rid, 200, "text/plain; charset=utf-8", body) :-
  take_request(rid, name, n),
  item(name, qty),
  n <= qty,
  body = show(qty - n).

// ============================================================
// POST /items/NAME/delete
// ============================================================

// Item not found
response(rid, 404, "text/plain; charset=utf-8", "not found") :-
  delete_path(rid, name),
  not item(name, _).

// Success: delete
response(rid, 200, "text/plain; charset=utf-8", "deleted") :-
  delete_request(rid, name),
  item(name, _).

// ============================================================
// Catch-all: 404 for unmatched GET/POST paths
// ============================================================

// View for any GET request
view any_get(rid: int, path: str)
any_get(rid, path) :-
  request(rid, "GET", path).

// View for any POST request
view any_post(rid: int, path: str)
any_post(rid, path) :-
  request(rid, "POST", path).

// Catch-all 404 for GET
response(rid, 404, "text/plain; charset=utf-8", "not found") :-
  any_get(rid, path),
  path != "/items",
  not get_item_path(rid, _).

// Catch-all 404 for POST
response(rid, 404, "text/plain; charset=utf-8", "not found") :-
  any_post(rid, path),
  path != "/items",
  not add_path(rid, _, _),
  not take_path(rid, _, _),
  not delete_path(rid, _).

// ============================================================
// 405 for other methods
// ============================================================

response(rid, 405, "text/plain; charset=utf-8", "method not allowed") :-
  request(rid, m, _),
  m != "GET",
  m != "POST".

// ============================================================
// State transitions: keep items not deleted or replaced
// ============================================================

// Items deleted by delete_request are removed
view deleted_names(rid: int, name: str)
deleted_names(rid, name) :-
  delete_request(rid, name).

// Items touched by add/take are replaced
view touched_names(rid: int, name: str)
touched_names(rid, name) :-
  add_request(rid, name, _).

touched_names(rid, name) :-
  take_request(rid, name, _).

// Keep existing items that are not deleted and not replaced
next item(name, qty) :-
  item(name, qty),
  not deleted_names(_, name),
  not touched_names(_, name).
