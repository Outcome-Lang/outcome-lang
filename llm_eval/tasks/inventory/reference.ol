input  request(rid: int, method: str, path: str)
input  segment(rid: int, pos: int, seg: str)
input  form(rid: int, key: str, value: str)
output response(rid: int, status: int, ctype: str, body: str)

state item(name: str, qty: int)

key item(name).
key response(rid).
answers request(rid) by response(rid).

always item(n, q) => n != "" && len(n) <= 40 && q >= 0 && q <= 1000000.

// Every reply goes through one view; requests it does not cover get a 404.
// Each reply rule names its route with request and segment facts: a rule that reads a
// view sees only the view's columns, so the route must be visible in the rule itself.
view reply(rid: int, status: int, body: str)
key reply(rid).
response(rid, s, "text/plain; charset=utf-8", b) :- reply(rid, s, b).
response(rid, 404, "text/plain; charset=utf-8", "not found") :- request(rid, _, _), not reply(rid, _, _).

reply(rid, 405, "method not allowed") :- request(rid, m, _), m != "GET", m != "POST".

// ---------- GET /items and GET /items/NAME ----------

view lines(rid: int, ls: list<(str, str)>)
lines(rid, collect((n, n ++ " " ++ show(q) ++ "\n"))) :-
  request(rid, "GET", _), segment(rid, 0, "items"), not segment(rid, 1, _), item(n, q).

reply(rid, 200, join(fold ls from nil<str> with (l, acc) => l.1 :: acc)) :-
  request(rid, "GET", _), segment(rid, 0, "items"), not segment(rid, 1, _), lines(rid, ls).
reply(rid, 200, "") :-
  request(rid, "GET", _), segment(rid, 0, "items"), not segment(rid, 1, _), not lines(rid, _).

reply(rid, 200, n ++ " " ++ show(q)) :-
  request(rid, "GET", _), segment(rid, 0, "items"), segment(rid, 1, n), not segment(rid, 2, _), item(n, q).
reply(rid, 404, "not found") :-
  request(rid, "GET", _), segment(rid, 0, "items"), segment(rid, 1, n), not segment(rid, 2, _), not item(n, _).

// ---------- POST /items ----------

view create(rid: int, n: str, q: int)
create(rid, n, q) :-
  request(rid, "POST", _), segment(rid, 0, "items"), not segment(rid, 1, _),
  form(rid, "name", n), form(rid, "qty", s),
  n != "", len(n) <= 40, some(q) = int(s), show(q) == s, q >= 0, q <= 1000000.

reply(rid, 400, "invalid item") :-
  request(rid, "POST", _), segment(rid, 0, "items"), not segment(rid, 1, _), not create(rid, _, _).
reply(rid, 409, "exists") :-
  request(rid, "POST", _), segment(rid, 0, "items"), not segment(rid, 1, _), create(rid, n, _), item(n, _).
reply(rid, 201, "created") :-
  request(rid, "POST", _), segment(rid, 0, "items"), not segment(rid, 1, _), create(rid, n, _), not item(n, _).

// ---------- POST /items/NAME/(add|take)/N ----------

reply(rid, 404, "not found") :-
  request(rid, "POST", _), segment(rid, 0, "items"), segment(rid, 1, n), segment(rid, 2, a), segment(rid, 3, _),
  not segment(rid, 4, _), a == "add" || a == "take", not item(n, _).
// The amount of an add or take, when it is a whole number >= 1.
view amount(rid: int, k: int)
amount(rid, k) :- request(rid, "POST", _), segment(rid, 3, s), some(k) = int(s), k >= 1.
reply(rid, 400, "invalid amount") :-
  request(rid, "POST", _), segment(rid, 0, "items"), segment(rid, 1, n), segment(rid, 2, a), segment(rid, 3, _),
  not segment(rid, 4, _), a == "add" || a == "take", item(n, _), not amount(rid, _).

reply(rid, 200, show(q + k)) :-
  request(rid, "POST", _), segment(rid, 0, "items"), segment(rid, 1, n), segment(rid, 2, "add"), segment(rid, 3, _),
  not segment(rid, 4, _), item(n, q), amount(rid, k), q + k <= 1000000.
reply(rid, 409, "too many") :-
  request(rid, "POST", _), segment(rid, 0, "items"), segment(rid, 1, n), segment(rid, 2, "add"), segment(rid, 3, _),
  not segment(rid, 4, _), item(n, q), amount(rid, k), q + k > 1000000.
reply(rid, 200, show(q - k)) :-
  request(rid, "POST", _), segment(rid, 0, "items"), segment(rid, 1, n), segment(rid, 2, "take"), segment(rid, 3, _),
  not segment(rid, 4, _), item(n, q), amount(rid, k), k <= q.
reply(rid, 409, "not enough") :-
  request(rid, "POST", _), segment(rid, 0, "items"), segment(rid, 1, n), segment(rid, 2, "take"), segment(rid, 3, _),
  not segment(rid, 4, _), item(n, q), amount(rid, k), k > q.

// ---------- POST /items/NAME/delete ----------

reply(rid, 200, "deleted") :-
  request(rid, "POST", _), segment(rid, 0, "items"), segment(rid, 1, n), segment(rid, 2, "delete"),
  not segment(rid, 3, _), item(n, _).
reply(rid, 404, "not found") :-
  request(rid, "POST", _), segment(rid, 0, "items"), segment(rid, 1, n), segment(rid, 2, "delete"),
  not segment(rid, 3, _), not item(n, _).

// ---------- the next state ----------

// The new quantity of an item an add or take changes, and the items deleted.
view newq(n: str, q: int)
key newq(n).
always newq(n, q) => q >= 0 && q <= 1000000.
newq(n, q + k) :-
  request(rid, "POST", _), segment(rid, 0, "items"), segment(rid, 1, n), segment(rid, 2, "add"), segment(rid, 3, _),
  not segment(rid, 4, _), item(n, q), amount(rid, k), q + k <= 1000000.
newq(n, q - k) :-
  request(rid, "POST", _), segment(rid, 0, "items"), segment(rid, 1, n), segment(rid, 2, "take"), segment(rid, 3, _),
  not segment(rid, 4, _), item(n, q), amount(rid, k), k <= q.

view gone(n: str)
gone(n) :- request(rid, "POST", _), segment(rid, 0, "items"), segment(rid, 1, n), segment(rid, 2, "delete"),
  not segment(rid, 3, _).

next item(n, q) :- create(_, n, q), not item(n, _).
next item(n, q) :- item(n, _), newq(n, q).
next item(n, q) :- item(n, q), not newq(n, _), not gone(n).
