// Prices without hand-rolled scaling: amounts are whole cents (std/money.ol).
//
// GET /quote?price=12.50&qty=3&tax=825 answers 37.50 + 3.09 tax = 40.59
// (tax in basis points: 825 is 8.25%). A price that is not an amount, or is
// negative, gets a 400 that says so.
//
// POST /add with item=tea&price=2.50 puts a line in the cart; GET /cart sums
// it. Two lines of the same price are both counted: sum(...) adds up every
// line that matches, not the set of distinct prices.

use "std/money.ol".

input  request(rid: int, method: str, path: str)
input  segment(rid: int, pos: int, seg: str)
input  form(rid: int, key: str, value: str)
output response(rid: int, status: int, ctype: str, body: str) {
  key rid.
}

state  line(id: int, item: str, price: int) {
  key id.
  always price >= 0 && item != "".
  keep.
}

view quote(rid: int, sub: int, tax: int, total: int) {
  // the total is what was added up, whatever the amounts
  always total == sub + tax.
}
quote(rid, sub, tax, sub + tax) :-
  quote_input(rid, price_text, qty, bp), some(price) = cents(price_text),
  price >= 0, qty >= 1, qty <= 1000, bp >= 0, bp <= 10000,
  sub = times(price, qty), tax = percent(sub, bp).

// Routes decode ordinary integers; cents handles decimal money separately.
// Each endpoint accounts for both valid and invalid input in one place.
route GET "/quote" form(price: str, qty: int, tax: int) as quote_input {
  response(rid, 200, "text/plain; charset=utf-8",
    money(sub) ++ " + " ++ money(tax_cents) ++ " tax = " ++ money(total) ++ "\n") :- quote(rid, sub, tax_cents, total).
  response(rid, 400, "text/plain; charset=utf-8", "give price (an amount, like 12.50), qty (1 to 1000) and tax (basis points)\n") :-
    not quote(rid, _, _, _).
  bad: response(rid, 400, "text/plain; charset=utf-8", "give price (an amount, like 12.50), qty (1 to 1000) and tax (basis points)\n").
}

// the cart
view adding(rid: int, item: str, price: int)
adding(rid, item, price) :-
  add_input(rid, item, ps),
  some(price) = cents(ps), price >= 0, item != "".
add line(rid, item, price) :- adding(rid, item, price).

// every line counts, also two of the same price
view total(rid: int, t: int)
total(rid, sum(price)) :- cart(rid), line(price: price, ..).

route GET "/cart" as cart {
  response(rid, 200, "text/plain; charset=utf-8", "total " ++ money(amount) ++ "\n") :- total(rid, amount).
  // No group exists for an empty cart, so it needs a separate reply.
  response(rid, 200, "text/plain; charset=utf-8", "the cart is empty\n") :- not total(rid, _).
}

route POST "/add" form(item: str, price: str) as add_input {
  response(rid, 200, "text/plain; charset=utf-8", "added\n") :- adding(rid, _, _).
  response(rid, 400, "text/plain; charset=utf-8", "give item and price (an amount)\n") :- not adding(rid, _, _).
  bad: response(rid, 400, "text/plain; charset=utf-8", "give item and price (an amount)\n").
}

view wrong_method(rid: int)
wrong_method(rid) :- request(rid, method, path),
  ((path == "/quote" || path == "/cart") && method != "GET") || (path == "/add" && method != "POST").
otherwise {
  response(rid, 405, "text/plain; charset=utf-8", "GET /quote, POST /add, GET /cart\n") :- wrong_method(rid).
  response(rid, 404, "text/plain; charset=utf-8", "try /quote?price=12.50&qty=3&tax=825\n") :- not wrong_method(rid).
}
