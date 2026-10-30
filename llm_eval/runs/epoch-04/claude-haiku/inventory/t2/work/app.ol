input  request(rid: int, method: str, path: str)
input  segment(rid: int, pos: int, seg: str)
input  form(rid: int, key: str, value: str)
output response(rid: int, status: int, ctype: str, body: str)
key response(rid).

state item(name: str, qty: int)
key item(name).
keep item.

always item(n, q) => length(n) > 0 && length(n) <= 40.
always item(n, q) => q >= 0 && q <= 1000000.

// Decoded amounts. Every rule that reads one also spells out the request's shape,
// so the checker sees which route it belongs to.
view create_ok(rid: int, n: str, q: int)
create_ok(rid, n, q) :- request(rid, "POST", _), segment(rid, 0, "items"), not segment(rid, 1, _),
  form(rid, "name", n), form(rid, "qty", qs), some(q) = int(qs),
  length(n) > 0, length(n) <= 40, q >= 0, q <= 1000000.

view add_amt(rid: int, n: str, q: int)
add_amt(rid, n, q) :- request(rid, "POST", _), segment(rid, 0, "items"), segment(rid, 1, n),
  segment(rid, 2, "add"), segment(rid, 3, s), not segment(rid, 4, _), some(q) = int(s), q >= 1.

view take_amt(rid: int, n: str, q: int)
take_amt(rid, n, q) :- request(rid, "POST", _), segment(rid, 0, "items"), segment(rid, 1, n),
  segment(rid, 2, "take"), segment(rid, 3, s), not segment(rid, 4, _), some(q) = int(s), q >= 1.

// Listing.
view rows(rid: int, rs: list<(str, int)>)
rows(rid, collect((n, q))) :- item(n, q), request(rid, "GET", _), segment(rid, 0, "items"), not segment(rid, 1, _).

fn listing(rs: list<(str, int)>) = join(fold rs from nil<str> with (r, acc) => ((r.0 ++ " " ++ show(r.1) ++ "\n") :: acc)).

response(rid, 200, "text/plain; charset=utf-8", listing(rs)) :- rows(rid, rs), request(rid, "GET", _), segment(rid, 0, "items"), not segment(rid, 1, _).
response(rid, 200, "text/plain; charset=utf-8", "") :- request(rid, "GET", _), segment(rid, 0, "items"), not segment(rid, 1, _), not rows(rid, _).
response(rid, 200, "text/plain; charset=utf-8", n ++ " " ++ show(q)) :- request(rid, "GET", _), segment(rid, 0, "items"), segment(rid, 1, n), not segment(rid, 2, _), item(n, q).

// Create.
response(rid, 201, "text/plain; charset=utf-8", "created") :- request(rid, "POST", _), segment(rid, 0, "items"), not segment(rid, 1, _), create_ok(rid, n, _), not item(n, _).
response(rid, 409, "text/plain; charset=utf-8", "exists") :- request(rid, "POST", _), segment(rid, 0, "items"), not segment(rid, 1, _), create_ok(rid, n, _), item(n, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid item") :- request(rid, "POST", _), segment(rid, 0, "items"), not segment(rid, 1, _), not create_ok(rid, _, _).
add item(n, q) :- request(rid, "POST", _), segment(rid, 0, "items"), not segment(rid, 1, _), create_ok(rid, n, q), not item(n, _).

// Add.
response(rid, 400, "text/plain; charset=utf-8", "invalid amount") :- request(rid, "POST", _), segment(rid, 0, "items"), segment(rid, 1, n), segment(rid, 2, "add"), segment(rid, 3, _), not segment(rid, 4, _), item(n, _), not add_amt(rid, n, _).
response(rid, 409, "text/plain; charset=utf-8", "too many") :- request(rid, "POST", _), segment(rid, 0, "items"), segment(rid, 1, n), segment(rid, 2, "add"), segment(rid, 3, _), not segment(rid, 4, _), add_amt(rid, n, q), item(n, c), c + q > 1000000.
response(rid, 200, "text/plain; charset=utf-8", show(c + q)) :- request(rid, "POST", _), segment(rid, 0, "items"), segment(rid, 1, n), segment(rid, 2, "add"), segment(rid, 3, _), not segment(rid, 4, _), add_amt(rid, n, q), item(n, c), c + q <= 1000000.
update item(n, c + q) :- request(rid, "POST", _), segment(rid, 0, "items"), segment(rid, 1, n), segment(rid, 2, "add"), segment(rid, 3, _), not segment(rid, 4, _), add_amt(rid, n, q), item(n, c), q >= 1, c + q <= 1000000.

// Take.
response(rid, 400, "text/plain; charset=utf-8", "invalid amount") :- request(rid, "POST", _), segment(rid, 0, "items"), segment(rid, 1, n), segment(rid, 2, "take"), segment(rid, 3, _), not segment(rid, 4, _), item(n, _), not take_amt(rid, n, _).
response(rid, 409, "text/plain; charset=utf-8", "not enough") :- request(rid, "POST", _), segment(rid, 0, "items"), segment(rid, 1, n), segment(rid, 2, "take"), segment(rid, 3, _), not segment(rid, 4, _), take_amt(rid, n, q), item(n, c), q > c.
response(rid, 200, "text/plain; charset=utf-8", show(c - q)) :- request(rid, "POST", _), segment(rid, 0, "items"), segment(rid, 1, n), segment(rid, 2, "take"), segment(rid, 3, _), not segment(rid, 4, _), take_amt(rid, n, q), item(n, c), q <= c.
update item(n, c - q) :- request(rid, "POST", _), segment(rid, 0, "items"), segment(rid, 1, n), segment(rid, 2, "take"), segment(rid, 3, _), not segment(rid, 4, _), take_amt(rid, n, q), item(n, c), q >= 1, q <= c.

// Delete.
response(rid, 200, "text/plain; charset=utf-8", "deleted") :- request(rid, "POST", _), segment(rid, 0, "items"), segment(rid, 1, n), segment(rid, 2, "delete"), not segment(rid, 3, _), item(n, _).
delete item(n, _) :- request(rid, "POST", _), segment(rid, 0, "items"), segment(rid, 1, n), segment(rid, 2, "delete"), not segment(rid, 3, _).

// Other methods: 405. Any other GET or POST: 404 by default.
response(rid, 405, "text/plain; charset=utf-8", "method not allowed") :- request(rid, m, _), m != "GET", m != "POST".

answers request(rid) by response(rid) else response(rid, 404, "text/plain; charset=utf-8", "not found").
