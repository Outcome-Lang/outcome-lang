// Inventory API - stock keeping over HTTP

// State: items with name and quantity
state item(name: str, qty: int)

// Properties
always item(name, qty) =>
  name != "" && len(name) <= 40 && qty >= 0 && qty <= 1000000.

// At most one item per name
key item(name).

// Every request is answered
answers request(rid) by response(rid), redirect(rid).

// ===== Amount validation =====
fn is_digit(c: str) =
  c == "0" || c == "1" || c == "2" || c == "3" || c == "4" ||
  c == "5" || c == "6" || c == "7" || c == "8" || c == "9".

// A string has a non-digit character
view has_bad_char(s: str, c: str)
has_bad_char(s, c) :-
  chars(s),
  !is_digit(c).

// A string is all digits (no bad chars)
view is_all_digits(s: str)
is_all_digits(s) :-
  len(s) > 0,
  not has_bad_char(s, _).

// Valid amount: all digits, non-empty, no leading zeros (except "0" itself)
view is_valid_amount(s: str)
is_valid_amount(s) :-
  is_all_digits(s),
  not starts_with(s, "0").

// ===== GET /items =====
view items_list(name: str, qty: int)
items_list(name, qty) :- item(name, qty).

response(rid, 200, "text/plain; charset=utf-8", body) :-
  request(rid, "GET", "/items"),
  items_list(name, qty),
  body = fold items_list(name, qty) from "" with (it, acc) => acc ++ it.0 ++ " " ++ show(it.1) ++ "\n".

response(rid, 200, "text/plain; charset=utf-8", "") :-
  request(rid, "GET", "/items"),
  not items_list(_, _).

// ===== GET /items/NAME =====
response(rid, 200, "text/plain; charset=utf-8", name ++ " " ++ show(qty)) :-
  request(rid, "GET", p),
  segment(rid, 0, "items"),
  segment(rid, 1, name),
  item(name, qty).

response(rid, 404, "text/plain; charset=utf-8", "not found") :-
  request(rid, "GET", p),
  segment(rid, 0, "items"),
  segment(rid, 1, name),
  not item(name, _).

// ===== POST /items =====
// Invalid item: bad name or qty (split into separate rules for ||)
response(rid, 400, "text/plain; charset=utf-8", "invalid item") :-
  request(rid, "POST", "/items"),
  form(rid, "name", name),
  form(rid, "qty", qty_str),
  name == "".

response(rid, 400, "text/plain; charset=utf-8", "invalid item") :-
  request(rid, "POST", "/items"),
  form(rid, "name", name),
  form(rid, "qty", qty_str),
  name != "",
  len(name) > 40.

response(rid, 400, "text/plain; charset=utf-8", "invalid item") :-
  request(rid, "POST", "/items"),
  form(rid, "name", name),
  form(rid, "qty", qty_str),
  name != "",
  len(name) <= 40,
  !is_valid_amount(qty_str),
  qty_str != "0".

response(rid, 400, "text/plain; charset=utf-8", "invalid item") :-
  request(rid, "POST", "/items"),
  form(rid, "name", name),
  form(rid, "qty", qty_str),
  name != "",
  len(name) <= 40,
  qty_str == "0",
  !is_all_digits(qty_str).

// Item exists (409)
response(rid, 409, "text/plain; charset=utf-8", "exists") :-
  request(rid, "POST", "/items"),
  form(rid, "name", name),
  form(rid, "qty", qty_str),
  name != "",
  len(name) <= 40,
  is_valid_amount(qty_str),
  qty_val <= 1000000,
  qty_val = int(qty_str),
  item(name, _).

response(rid, 409, "text/plain; charset=utf-8", "exists") :-
  request(rid, "POST", "/items"),
  form(rid, "name", name),
  form(rid, "qty", qty_str),
  name != "",
  len(name) <= 40,
  qty_str == "0",
  is_all_digits(qty_str),
  item(name, _).

// Created (201) + create the item
response(rid, 201, "text/plain; charset=utf-8", "created") :-
  request(rid, "POST", "/items"),
  form(rid, "name", name),
  form(rid, "qty", qty_str),
  name != "",
  len(name) <= 40,
  is_valid_amount(qty_str),
  qty_val <= 1000000,
  qty_val = int(qty_str),
  not item(name, _).

response(rid, 201, "text/plain; charset=utf-8", "created") :-
  request(rid, "POST", "/items"),
  form(rid, "name", name),
  form(rid, "qty", qty_str),
  name != "",
  len(name) <= 40,
  qty_str == "0",
  is_all_digits(qty_str),
  not item(name, _).

next item(name, 0) :-
  request(rid, "POST", "/items"),
  form(rid, "name", name),
  form(rid, "qty", qty_str),
  name != "",
  len(name) <= 40,
  qty_str == "0",
  is_all_digits(qty_str),
  not item(name, _).

next item(name, qty_val) :-
  request(rid, "POST", "/items"),
  form(rid, "name", name),
  form(rid, "qty", qty_str),
  name != "",
  len(name) <= 40,
  is_valid_amount(qty_str),
  qty_val <= 1000000,
  qty_val = int(qty_str),
  not item(name, _).

// ===== POST /items/NAME/add/N =====
view add_request(rid: int, name: str, n_str: str)
add_request(rid, name, n_str) :-
  request(rid, "POST", p),
  segment(rid, 0, "items"),
  segment(rid, 1, name),
  segment(rid, 2, "add"),
  segment(rid, 3, n_str).

// Item not found for add
response(rid, 404, "text/plain; charset=utf-8", "not found") :-
  add_request(rid, name, n_str),
  not item(name, _).

// Invalid amount for add (split into separate rules)
response(rid, 400, "text/plain; charset=utf-8", "invalid amount") :-
  add_request(rid, name, n_str),
  !is_valid_amount(n_str),
  n_str != "0".

response(rid, 400, "text/plain; charset=utf-8", "invalid amount") :-
  add_request(rid, name, n_str),
  n_str == "0",
  !is_all_digits(n_str).

response(rid, 400, "text/plain; charset=utf-8", "invalid amount") :-
  add_request(rid, name, n_str),
  is_valid_amount(n_str),
  n_val == 0,
  n_val = int(n_str).

response(rid, 400, "text/plain; charset=utf-8", "invalid amount") :-
  add_request(rid, name, n_str),
  n_str == "0",
  is_all_digits(n_str).

// Too many for add
response(rid, 409, "text/plain; charset=utf-8", "too many") :-
  add_request(rid, name, n_str),
  is_valid_amount(n_str),
  n_val >= 1,
  n_val = int(n_str),
  item(name, qty),
  new_qty > 1000000,
  new_qty = qty + n_val.

// Successful add
next item(name, new_qty) :-
  add_request(rid, name, n_str),
  is_valid_amount(n_str),
  n_val >= 1,
  n_val = int(n_str),
  item(name, qty),
  new_qty <= 1000000,
  new_qty = qty + n_val.

response(rid, 200, "text/plain; charset=utf-8", show(new_qty)) :-
  add_request(rid, name, n_str),
  is_valid_amount(n_str),
  n_val >= 1,
  n_val = int(n_str),
  item(name, qty),
  new_qty <= 1000000,
  new_qty = qty + n_val.

// ===== POST /items/NAME/take/N =====
view take_request(rid: int, name: str, n_str: str)
take_request(rid, name, n_str) :-
  request(rid, "POST", p),
  segment(rid, 0, "items"),
  segment(rid, 1, name),
  segment(rid, 2, "take"),
  segment(rid, 3, n_str).

// Item not found for take
response(rid, 404, "text/plain; charset=utf-8", "not found") :-
  take_request(rid, name, n_str),
  not item(name, _).

// Invalid amount for take (split into separate rules)
response(rid, 400, "text/plain; charset=utf-8", "invalid amount") :-
  take_request(rid, name, n_str),
  !is_valid_amount(n_str),
  n_str != "0".

response(rid, 400, "text/plain; charset=utf-8", "invalid amount") :-
  take_request(rid, name, n_str),
  n_str == "0",
  !is_all_digits(n_str).

response(rid, 400, "text/plain; charset=utf-8", "invalid amount") :-
  take_request(rid, name, n_str),
  is_valid_amount(n_str),
  n_val == 0,
  n_val = int(n_str).

response(rid, 400, "text/plain; charset=utf-8", "invalid amount") :-
  take_request(rid, name, n_str),
  n_str == "0",
  is_all_digits(n_str).

// Not enough for take
response(rid, 409, "text/plain; charset=utf-8", "not enough") :-
  take_request(rid, name, n_str),
  is_valid_amount(n_str),
  n_val >= 1,
  n_val = int(n_str),
  item(name, qty),
  new_qty < 0,
  new_qty = qty - n_val.

// Successful take
next item(name, new_qty) :-
  take_request(rid, name, n_str),
  is_valid_amount(n_str),
  n_val >= 1,
  n_val = int(n_str),
  item(name, qty),
  new_qty >= 0,
  new_qty = qty - n_val.

response(rid, 200, "text/plain; charset=utf-8", show(new_qty)) :-
  take_request(rid, name, n_str),
  is_valid_amount(n_str),
  n_val >= 1,
  n_val = int(n_str),
  item(name, qty),
  new_qty >= 0,
  new_qty = qty - n_val.

// ===== POST /items/NAME/delete =====
view delete_request(rid: int, name: str)
delete_request(rid, name) :-
  request(rid, "POST", p),
  segment(rid, 0, "items"),
  segment(rid, 1, name),
  segment(rid, 2, "delete").

// Item not found for delete
response(rid, 404, "text/plain; charset=utf-8", "not found") :-
  delete_request(rid, name),
  not item(name, _).

// Successful delete
response(rid, 200, "text/plain; charset=utf-8", "deleted") :-
  delete_request(rid, name),
  item(name, _).

// ===== Keep existing items =====
next item(name, qty) :-
  item(name, qty),
  not touched_item(name).

// ===== Mark items being modified =====
view touched_item(name: str)
touched_item(name) :-
  request(rid, "POST", "/items"),
  form(rid, "name", name),
  form(rid, "qty", qty_str),
  name != "",
  len(name) <= 40,
  is_valid_amount(qty_str),
  qty_val <= 1000000,
  qty_val = int(qty_str).

touched_item(name) :-
  request(rid, "POST", "/items"),
  form(rid, "name", name),
  form(rid, "qty", qty_str),
  name != "",
  len(name) <= 40,
  qty_str == "0",
  is_all_digits(qty_str).

touched_item(name) :-
  add_request(rid, name, n_str),
  is_valid_amount(n_str),
  n_val >= 1,
  n_val = int(n_str),
  item(name, qty),
  new_qty <= 1000000,
  new_qty = qty + n_val.

touched_item(name) :-
  take_request(rid, name, n_str),
  is_valid_amount(n_str),
  n_val >= 1,
  n_val = int(n_str),
  item(name, qty),
  new_qty >= 0,
  new_qty = qty - n_val.

touched_item(name) :-
  delete_request(rid, name),
  item(name, _).

// ===== 404 for unknown paths =====
response(rid, 404, "text/plain; charset=utf-8", "not found") :-
  request(rid, "GET", p),
  p != "/items",
  not starts_with(p, "/items/").

response(rid, 404, "text/plain; charset=utf-8", "not found") :-
  request(rid, "POST", p),
  p != "/items",
  not starts_with(p, "/items/").

// ===== 405 for unsupported methods =====
response(rid, 405, "text/plain; charset=utf-8", "method not allowed") :-
  request(rid, m, "/items"),
  m != "GET",
  m != "POST".

response(rid, 405, "text/plain; charset=utf-8", "method not allowed") :-
  request(rid, m, p),
  starts_with(p, "/items/"),
  m != "GET",
  m != "POST".
