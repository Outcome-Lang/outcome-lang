// Prices without hand-rolled scaling: amounts are whole cents (std/money.ol).
//
// GET /quote?price=12.50&qty=3&tax=825 answers 37.50 + 3.09 tax = 40.59
// (tax in basis points: 825 is 8.25%). A price that is not an amount, or is
// negative, gets a 400 that says so.

use "std/money.ol".

input  request(rid: int, method: str, path: str)
input  form(rid: int, key: str, value: str)
output response(rid: int, status: int, ctype: str, body: str)

key response(rid).
answers request(rid) by response(rid).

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
  request(rid, m, p), p != "/quote".
response(rid, 405, "text/plain; charset=utf-8", "GET only\n") :-
  request(rid, m, "/quote"), m != "GET".
