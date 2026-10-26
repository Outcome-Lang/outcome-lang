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
input  form(rid: int, key: str, value: str)
output response(rid: int, status: int, ctype: str, body: str)

state  line(id: int, item: str, price: int)

key line(id).
key response(rid).
answers request(rid) by response(rid).

always line(id, item, price) => price >= 0 && item != "".

view quote(rid: int, sub: int, tax: int, total: int)
quote(rid, sub, tax, sub + tax) :-
  request(rid, "GET", "/quote"),
  form(rid, "price", ps), form(rid, "qty", qs), form(rid, "tax", ts),
  some(price) = cents(ps), some(qty) = int(qs), some(bp) = int(ts),
  price >= 0, qty >= 1, qty <= 1000, bp >= 0, bp <= 10000,
  sub = times(price, qty), tax = percent(sub, bp).

// the total is what was added up, whatever the amounts
always quote(rid, sub, tax, total) => total == sub + tax.

response(rid, 200, "text/plain; charset=utf-8", money(sub) ++ " + " ++ money(tax) ++ " tax = " ++ money(total) ++ "\n") :-
  request(rid, "GET", "/quote"), quote(rid, sub, tax, total).
response(rid, 400, "text/plain; charset=utf-8", "give price (an amount, like 12.50), qty (1 to 1000) and tax (basis points)\n") :-
  request(rid, "GET", "/quote"), not quote(rid, _, _, _).
response(rid, 404, "text/plain; charset=utf-8", "try /quote?price=12.50&qty=3&tax=825\n") :-
  request(rid, m, p), p != "/quote", p != "/add", p != "/cart".
response(rid, 405, "text/plain; charset=utf-8", "GET only\n") :-
  request(rid, m, "/quote"), m != "GET".

// the cart
view adding(rid: int, item: str, price: int)
adding(rid, item, price) :-
  request(rid, "POST", "/add"), form(rid, "item", item), form(rid, "price", ps),
  some(price) = cents(ps), price >= 0, item != "".
add line(rid, item, price) :- adding(rid, item, price).
keep line.

// every line counts, also two of the same price
view total(rid: int, t: int)
total(rid, sum(price)) :- request(rid, "GET", "/cart"), line(_, _, price).

response(rid, 200, "text/plain; charset=utf-8", "total " ++ money(t) ++ "\n") :-
  request(rid, "GET", "/cart"), total(rid, t).
response(rid, 200, "text/plain; charset=utf-8", "the cart is empty\n") :-
  request(rid, "GET", "/cart"), not total(rid, _).
response(rid, 200, "text/plain; charset=utf-8", "added\n") :- request(rid, "POST", "/add"), adding(rid, _, _).
response(rid, 400, "text/plain; charset=utf-8", "give item and price (an amount)\n") :-
  request(rid, "POST", "/add"), not adding(rid, _, _).
response(rid, 405, "text/plain; charset=utf-8", "POST /add, GET /cart\n") :-
  request(rid, m, "/add"), m != "POST".
response(rid, 405, "text/plain; charset=utf-8", "POST /add, GET /cart\n") :-
  request(rid, m, "/cart"), m != "GET".
