input  request(rid: int, method: str, path: str)
input  segment(rid: int, pos: int, seg: str)
input  form(rid: int, key: str, value: str)
output response(rid: int, status: int, ctype: str, body: str)
state  item(name: str, qty: int)

view act(rid: int, kind: str, name: str, arg: str)
view new_item(rid: int, name: str, qty: int)
view amt_ok(rid: int, name: str, k: int)
view take_ok(rid: int, name: str, k: int)
view upd(name: str, qty: int)
view outcome(rid: int, status: int, body: str)
view lines(rid: int, rows: list<(str, int)>)

fn digit(c: str) = c == "0" || c == "1" || c == "2" || c == "3" || c == "4"
  || c == "5" || c == "6" || c == "7" || c == "8" || c == "9".

fn all_digits(s: str) = fold chars(s) from true with (c, acc) => acc && digit(c).

fn valid_amt(s: str) =
  len(s) >= 1 && len(s) <= 7 && (s == "0" || !starts_with(s, "0")) && all_digits(s)
  && int(s) >= 0 && int(s) <= 1000000.

// classification of the request
act(rid, "list", "", "") :- request(rid, "GET", _), segment(rid, 0, "items"), not segment(rid, 1, _).
act(rid, "get", n, "") :- request(rid, "GET", _), segment(rid, 0, "items"), segment(rid, 1, n), not segment(rid, 2, _).
act(rid, "create", "", "") :- request(rid, "POST", _), segment(rid, 0, "items"), not segment(rid, 1, _).
act(rid, "add", n, a) :- request(rid, "POST", _), segment(rid, 0, "items"), segment(rid, 1, n), segment(rid, 2, "add"), segment(rid, 3, a), not segment(rid, 4, _).
act(rid, "take", n, a) :- request(rid, "POST", _), segment(rid, 0, "items"), segment(rid, 1, n), segment(rid, 2, "take"), segment(rid, 3, a), not segment(rid, 4, _).
act(rid, "del", n, "") :- request(rid, "POST", _), segment(rid, 0, "items"), segment(rid, 1, n), segment(rid, 2, "delete"), not segment(rid, 3, _).
key act().

always act(rid, kind, name, arg) =>
  kind == "list" || kind == "get" || kind == "create" || kind == "add" || kind == "take" || kind == "del".

new_item(rid, n, q) :- act(rid, "create", _, _), form(rid, "name", n), form(rid, "qty", s),
  len(n) >= 1, len(n) <= 40, valid_amt(s), q = int(s), q >= 0, q <= 1000000.
key new_item().

amt_ok(rid, n, k) :- act(rid, "add", n, a), valid_amt(a), k = int(a), k >= 1, k <= 1000000.
key amt_ok().
take_ok(rid, n, k) :- act(rid, "take", n, a), valid_amt(a), k = int(a), k >= 1, k <= 1000000.
key take_ok().

upd(n, q + k) :- act(_, "add", n, _), amt_ok(_, n, k), item(n, q), q + k <= 1000000.
upd(n, q - k) :- act(_, "take", n, _), take_ok(_, n, k), item(n, q), k <= q.
key upd().
always upd(n, q) => q >= 0 && q <= 1000000 && len(n) >= 1 && len(n) <= 40.

lines(rid, collect((n, q))) :- act(rid, "list", _, _), item(n, q).

// state
next item(n, q) :- act(_, "create", _, _), new_item(_, n, q), not item(n, _).
next item(n, q) :- upd(n, q), not new_item(_, n, _).
next item(n, q) :- item(n, q), not upd(n, _), not act(_, "del", n, _).

always item(name, qty) => qty >= 0 && qty <= 1000000 && len(name) >= 1 && len(name) <= 40.
key item(name).

outcome(rid, 200, join(fold rows from nil<str> with (r, acc) => (r.0 ++ " " ++ show(r.1) ++ "
") :: acc)) :- act(rid, "list", _, _), lines(rid, rows).
outcome(rid, 200, "") :- act(rid, "list", _, _), not lines(rid, _).

outcome(rid, 200, n ++ " " ++ show(q)) :- act(rid, "get", n, _), item(n, q).
outcome(rid, 404, "not found") :- act(rid, "get", n, _), not item(n, _).

outcome(rid, 400, "invalid item") :- act(rid, "create", _, _), not new_item(rid, _, _).
outcome(rid, 409, "exists") :- act(rid, "create", _, _), new_item(rid, n, _), item(n, _).
outcome(rid, 201, "created") :- act(rid, "create", _, _), new_item(rid, n, _), not item(n, _).

outcome(rid, 404, "not found") :- act(rid, "add", n, _), not item(n, _).
outcome(rid, 400, "invalid amount") :- act(rid, "add", n, _), item(n, _), not amt_ok(rid, _, _).
outcome(rid, 409, "too many") :- act(rid, "add", n, _), amt_ok(rid, n, k), item(n, q), q + k > 1000000.
outcome(rid, 200, show(q + k)) :- act(rid, "add", n, _), amt_ok(rid, n, k), item(n, q), q + k <= 1000000.

outcome(rid, 404, "not found") :- act(rid, "take", n, _), not item(n, _).
outcome(rid, 400, "invalid amount") :- act(rid, "take", n, _), item(n, _), not take_ok(rid, _, _).
outcome(rid, 409, "not enough") :- act(rid, "take", n, _), take_ok(rid, n, k), item(n, q), k > q.
outcome(rid, 200, show(q - k)) :- act(rid, "take", n, _), take_ok(rid, n, k), item(n, q), k <= q.

outcome(rid, 200, "deleted") :- act(rid, "del", n, _), item(n, _).
outcome(rid, 404, "not found") :- act(rid, "del", n, _), not item(n, _).
key outcome(rid).

response(rid, st, "text/plain; charset=utf-8", b) :- outcome(rid, st, b).
response(rid, 404, "text/plain; charset=utf-8", "not found") :- request(rid, "GET", _), not outcome(rid, _, _).
response(rid, 404, "text/plain; charset=utf-8", "not found") :- request(rid, "POST", _), not outcome(rid, _, _).
response(rid, 405, "text/plain; charset=utf-8", "method not allowed") :- request(rid, m, _), m != "GET", m != "POST", not outcome(rid, _, _).

key response(rid).
answers request(rid) by response(rid).
