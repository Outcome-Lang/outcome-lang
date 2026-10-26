// Inventory API over HTTP.
//
//   GET  /items              list "NAME QTY" lines, sorted by name
//   GET  /items/NAME         "NAME QTY" or 404
//   POST /items              fields name, qty -> 201 created / 400 / 409
//   POST /items/NAME/add/N   add N (>= 1) -> 200 new qty / 400 / 404 / 409
//   POST /items/NAME/take/N  take N (>= 1) -> 200 new qty / 400 / 404 / 409
//   POST /items/NAME/delete  remove -> 200 deleted / 404
//   anything else            404 (GET/POST) or 405 (other methods)

input request(rid: int, method: str, path: str)
input segment(rid: int, pos: int, seg: str)
input form(rid: int, key: str, value: str)
output response(rid: int, status: int, ctype: str, body: str)

state item(name: str, qty: int)

always item(name, qty) => qty >= 0 && qty <= 1000000 && name != "" && len(name) <= 40.
key item(name).
answers request(rid) by response(rid).

// ---- amounts: plain decimal digits, no sign, no leading zero ----

view amount(s: str, n: int)
amount(s, 0) :- s == "0".
amount(s, n) :-
  s != "0",
  starts_with(s, "0") == false,
  len(s) >= 1,
  len(s) <= 7,
  n = digits(s),
  n >= 1.

fn digits(s: str) =
  fold chars(s) from 0 with (c, acc) =>
    if c >= "0" && c <= "9" then acc * 10 + (int(c) - int("0")) else -1.

key amount().

// ---- GET /items: one "NAME QTY" line per item, sorted by name ----

view rows(rid: int, lines: list<str>)
rows(rid, collect(name ++ " " ++ show(qty))) :- request(rid, "GET", "/items"), item(name, qty).

response(rid, 200, "text/plain; charset=utf-8", join(fold rows(rid, ls) from nil<str> with (l, acc) => l ++ "\n" :: acc)) :- rows(rid, ls).
response(rid, 200, "text/plain; charset=utf-8", "") :- request(rid, "GET", "/items"), not rows(rid, _).

// ---- GET /items/NAME ----

response(rid, 200, "text/plain; charset=utf-8", name ++ " " ++ show(qty)) :-
  request(rid, "GET", "/items/" ++ name), segment(rid, 1, name), item(name, qty).
response(rid, 404, "text/plain; charset=utf-8", "no item") :-
  request(rid, "GET", "/items/" ++ name), segment(rid, 1, name), not item(name, _).

// ---- POST /items ----

view new_item(rid: int, name: str, qty: int)
new_item(rid, name, qty) :-
  request(rid, "POST", "/items"),
  form(rid, "name", name),
  form(rid, "qty", q),
  name != "",
  len(name) <= 40,
  amount(q, qty),
  qty <= 1000000.

response(rid, 201, "text/plain; charset=utf-8", "created") :- new_item(rid, name, _), not item(name, _).
next item(name, qty) :- new_item(rid, name, qty), not item(name, _).
response(rid, 409, "text/plain; charset=utf-8", "exists") :- new_item(rid, name, _), item(name, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid item") :-
  request(rid, "POST", "/items"), not new_item(rid, _, _).

// ---- POST /items/NAME/add/N ----

view add_req(rid: int, name: str, n: int)
add_req(rid, name, n) :-
  request(rid, "POST", "/items/" ++ name ++ "/add/" ++ s),
  segment(rid, 1, name),
  segment(rid, 3, s),
  amount(s, n),
  n >= 1.

response(rid, 200, "text/plain; charset=utf-8", show(qty + n)) :-
  add_req(rid, name, n), item(name, qty), qty + n <= 1000000.
next item(name, qty + n) :- add_req(rid, name, n), item(name, qty), qty + n <= 1000000.
response(rid, 409, "text/plain; charset=utf-8", "too many") :-
  add_req(rid, name, n), item(name, qty), qty + n > 1000000.
response(rid, 404, "text/plain; charset=utf-8", "no item") :-
  request(rid, "POST", "/items/" ++ name ++ "/add/" ++ s),
  segment(rid, 1, name), segment(rid, 3, s), not item(name, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid amount") :-
  request(rid, "POST", "/items/" ++ name ++ "/add/" ++ s),
  segment(rid, 1, name), segment(rid, 3, s), item(name, _), not amount(s, _).

// ---- POST /items/NAME/take/N ----

view take_req(rid: int, name: str, n: int)
take_req(rid, name, n) :-
  request(rid, "POST", "/items/" ++ name ++ "/take/" ++ s),
  segment(rid, 1, name),
  segment(rid, 3, s),
  amount(s, n),
  n >= 1.

response(rid, 200, "text/plain; charset=utf-8", show(qty - n)) :-
  take_req(rid, name, n), item(name, qty), n <= qty.
next item(name, qty - n) :- take_req(rid, name, n), item(name, qty), n <= qty.
response(rid, 409, "text/plain; charset=utf-8", "not enough") :-
  take_req(rid, name, n), item(name, qty), n > qty.
response(rid, 404, "text/plain; charset=utf-8", "no item") :-
  request(rid, "POST", "/items/" ++ name ++ "/take/" ++ s),
  segment(rid, 1, name), segment(rid, 3, s), not item(name, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid amount") :-
  request(rid, "POST", "/items/" ++ name ++ "/take/" ++ s),
  segment(rid, 1, name), segment(rid, 3, s), item(name, _), not amount(s, _).

// ---- POST /items/NAME/delete ----

response(rid, 200, "text/plain; charset=utf-8", "deleted") :-
  request(rid, "POST", "/items/" ++ name ++ "/delete"), segment(rid, 1, name), item(name, _).
response(rid, 404, "text/plain; charset=utf-8", "no item") :-
  request(rid, "POST", "/items/" ++ name ++ "/delete"), segment(rid, 1, name), not item(name, _).

// ---- everything else ----

response(rid, 404, "text/plain; charset=utf-8", "not found") :-
  request(rid, "GET", p),
  p != "/", p != "/items",
  starts_with(p, "/items/") == false,
  not request(rid, "GET", "/items/" ++ _).
response(rid, 404, "text/plain; charset=utf-8", "not found") :-
  request(rid, "POST", p),
  p != "/items",
  starts_with(p, "/items/") == false,
  not request(rid, "POST", "/items/" ++ _).
response(rid, 405, "text/plain; charset=utf-8", "method not allowed") :-
  request(rid, m, _), m != "GET", m != "POST".

// ---- carry state over ----

next item(name, qty) :- item(name, qty),
  not request(_, "POST", _).
