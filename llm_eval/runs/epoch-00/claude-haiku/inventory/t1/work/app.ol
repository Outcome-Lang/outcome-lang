// Stock-keeping API.

input request(rid: int, method: str, path: str)
input segment(rid: int, pos: int, seg: str)
input form(rid: int, key: str, value: str)
input tick(rid: int)
output response(rid: int, status: int, ctype: str, body: str)

state items(name: str, qty: int)
key items(name).
always items(name, qty) => qty >= 0 && qty <= 1000000 && name != "" && len(name) <= 40.

fn is_digit(c: str) = c == "0" || c == "1" || c == "2" || c == "3" || c == "4" || c == "5" || c == "6" || c == "7" || c == "8" || c == "9".

// A plain decimal amount: digits only, no leading zero unless it is "0".
fn amount_str(s: str) = s != "" && (s == "0" || !starts_with(s, "0")) && (fold chars(s) from true with (c, acc) => acc && is_digit(c)).

view num(s: str, v: int)
key num(s).
num(s, v) :- segment(_, _, s), amount_str(s), v = int(s), v >= 0.
num(s, v) :- form(_, _, s), amount_str(s), v = int(s), v >= 0.

view amt(s: str, v: int)
key amt(s).
amt(s, v) :- num(s, v), v >= 1.

// Routes. Each request is in at most one of the route families below.
view get_all(rid: int)
get_all(rid) :- request(rid, "GET", _), segment(rid, 0, "items"), not segment(rid, 1, _).

view get_one(rid: int, name: str)
get_one(rid, n) :- request(rid, "GET", _), segment(rid, 0, "items"), segment(rid, 1, n), not segment(rid, 2, _).

view post_create(rid: int)
post_create(rid) :- request(rid, "POST", _), segment(rid, 0, "items"), not segment(rid, 1, _).

view add_req(rid: int, name: str, a: str)
key add_req(rid).
add_req(rid, n, a) :- request(rid, "POST", _), segment(rid, 0, "items"), segment(rid, 1, n), segment(rid, 2, "add"), segment(rid, 3, a), not segment(rid, 4, _).
add_req(rid, n, "") :- request(rid, "POST", _), segment(rid, 0, "items"), segment(rid, 1, n), segment(rid, 2, "add"), not segment(rid, 3, _).

view take_req(rid: int, name: str, a: str)
key take_req(rid).
take_req(rid, n, a) :- request(rid, "POST", _), segment(rid, 0, "items"), segment(rid, 1, n), segment(rid, 2, "take"), segment(rid, 3, a), not segment(rid, 4, _).
take_req(rid, n, "") :- request(rid, "POST", _), segment(rid, 0, "items"), segment(rid, 1, n), segment(rid, 2, "take"), not segment(rid, 3, _).

view post_delete(rid: int, name: str)
post_delete(rid, n) :- request(rid, "POST", _), segment(rid, 0, "items"), segment(rid, 1, n), segment(rid, 2, "delete"), not segment(rid, 3, _).

// Create.
view cr(rid: int, n: str, v: int)
key cr(rid).
cr(rid, n, v) :- post_create(rid), form(rid, "name", n), n != "", len(n) <= 40, form(rid, "qty", s), num(s, v), v <= 1000000.

view dup(rid: int)
dup(rid) :- cr(rid, n, _), items(n, _).

// Add and take: the request's item and amount, one rid-keyed fact at a time.
view add_ctx(rid: int, n: str, q: int, a: str)
key add_ctx(rid).
add_ctx(rid, n, q, a) :- add_req(rid, n, a), items(n, q).
always add_ctx(rid, n, q, a) => add_req(rid, n, a) && items(n, q).

view add_amt(rid: int, n: str, q: int, v: int)
key add_amt(rid).
add_amt(rid, n, q, v) :- add_ctx(rid, n, q, a), amt(a, v), items(n, q).
always add_amt(rid, n, q, v) => add_ctx(rid, n, q, _) && items(n, q).

view add_fin(rid: int, nq: int)
key add_fin(rid).
add_fin(rid, nq) :- add_amt(rid, _, q, v), q >= 0, v >= 0, nq = q + v, nq >= 0, nq <= 1000000.

view take_ctx(rid: int, n: str, q: int, a: str)
key take_ctx(rid).
take_ctx(rid, n, q, a) :- take_req(rid, n, a), items(n, q).
always take_ctx(rid, n, q, a) => take_req(rid, n, a) && items(n, q).

view take_amt(rid: int, n: str, q: int, v: int)
key take_amt(rid).
take_amt(rid, n, q, v) :- take_ctx(rid, n, q, a), amt(a, v), items(n, q).
always take_amt(rid, n, q, v) => take_ctx(rid, n, q, _) && items(n, q).

view take_fin(rid: int, nq: int)
key take_fin(rid).
take_fin(rid, nq) :- take_amt(rid, _, q, v), q >= 0, v >= 0, v <= q, nq = q - v, nq >= 0, nq <= 1000000.

view del_ok(rid: int)
del_ok(rid) :- post_delete(rid, n), items(n, _).

view dele(n: str)
dele(n) :- post_delete(_, n), items(n, _).

// State changes. Each names the tick's own request, so one tick changes one name.
next items(n, nq) :- add_amt(rid, n, _, _), items(n, _), add_fin(rid, nq), tick(rid), add_req(rid, _, _), not take_req(_, _, _), n != "", len(n) <= 40.
next items(n, nq) :- take_amt(rid, n, _, _), items(n, _), take_fin(rid, nq), tick(rid), take_req(rid, _, _), not add_req(_, _, _), n != "", len(n) <= 40.
next items(n, q) :- items(n, q), not add_amt(_, n, _, _), not take_amt(_, n, _, _), not dele(n).
next items(n, q) :- add_amt(rid, n, q, _), add_req(rid, _, _), items(n, q), not add_fin(rid, _), tick(rid).
next items(n, q) :- take_amt(rid, n, q, _), take_req(rid, _, _), items(n, q), not take_fin(rid, _), tick(rid).
next items(n, q) :- cr(rid, n, q), tick(rid), not items(n, _), q >= 0, q <= 1000000, n != "", len(n) <= 40.

// Listing.
view rows(rid: int, rs: list<(str, int)>)
rows(rid, collect((n, q))) :- get_all(rid), items(n, q).

view got(rid: int, n: str, q: int)
key got(rid).
got(rid, n, q) :- get_one(rid, n), items(n, q).

// GET /items
response(rid, 200, "text/plain; charset=utf-8", join(fold rs from nil<str> with (r, acc) => (r.0 ++ " " ++ show(r.1) ++ "\n") :: acc)) :- request(rid, "GET", _), get_all(rid), not get_one(rid, _), rows(rid, rs).
response(rid, 200, "text/plain; charset=utf-8", "") :- request(rid, "GET", _), get_all(rid), not get_one(rid, _), not rows(rid, _).

// GET /items/NAME
response(rid, 200, "text/plain; charset=utf-8", n ++ " " ++ show(q)) :- request(rid, "GET", _), get_one(rid, _), got(rid, n, q).
response(rid, 404, "text/plain; charset=utf-8", "no such item") :- request(rid, "GET", _), get_one(rid, _), not got(rid, _, _).

// POST /items
response(rid, 400, "text/plain; charset=utf-8", "invalid item") :- request(rid, "POST", _), post_create(rid), not add_req(rid, _, _), not take_req(rid, _, _), not post_delete(rid, _), not cr(rid, _, _).
response(rid, 409, "text/plain; charset=utf-8", "exists") :- request(rid, "POST", _), post_create(rid), not add_req(rid, _, _), not take_req(rid, _, _), not post_delete(rid, _), cr(rid, _, _), dup(rid).
response(rid, 201, "text/plain; charset=utf-8", "created") :- request(rid, "POST", _), post_create(rid), not add_req(rid, _, _), not take_req(rid, _, _), not post_delete(rid, _), cr(rid, _, _), not dup(rid).

// POST /items/NAME/add/N
response(rid, 404, "text/plain; charset=utf-8", "no such item") :- request(rid, "POST", _), add_req(rid, _, _), not add_ctx(rid, _, _, _), not add_amt(rid, _, _, _), not add_fin(rid, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid amount") :- request(rid, "POST", _), add_req(rid, _, _), add_ctx(rid, _, _, _), not add_amt(rid, _, _, _), not add_fin(rid, _).
response(rid, 409, "text/plain; charset=utf-8", "too many") :- request(rid, "POST", _), add_req(rid, _, _), add_amt(rid, _, _, _), not add_fin(rid, _).
response(rid, 200, "text/plain; charset=utf-8", show(nq)) :- request(rid, "POST", _), add_req(rid, _, _), add_fin(rid, nq).

// POST /items/NAME/take/N
response(rid, 404, "text/plain; charset=utf-8", "no such item") :- request(rid, "POST", _), take_req(rid, _, _), not add_req(rid, _, _), not take_ctx(rid, _, _, _), not take_amt(rid, _, _, _), not take_fin(rid, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid amount") :- request(rid, "POST", _), take_req(rid, _, _), not add_req(rid, _, _), take_ctx(rid, _, _, _), not take_amt(rid, _, _, _), not take_fin(rid, _).
response(rid, 409, "text/plain; charset=utf-8", "not enough") :- request(rid, "POST", _), take_req(rid, _, _), not add_req(rid, _, _), take_amt(rid, _, _, _), not take_fin(rid, _).
response(rid, 200, "text/plain; charset=utf-8", show(nq)) :- request(rid, "POST", _), take_req(rid, _, _), not add_req(rid, _, _), take_fin(rid, nq).

// POST /items/NAME/delete
response(rid, 200, "text/plain; charset=utf-8", "deleted") :- request(rid, "POST", _), post_delete(rid, _), not add_req(rid, _, _), not take_req(rid, _, _), del_ok(rid).
response(rid, 404, "text/plain; charset=utf-8", "no such item") :- request(rid, "POST", _), post_delete(rid, _), not add_req(rid, _, _), not take_req(rid, _, _), not del_ok(rid).

// Other paths and methods.
response(rid, 404, "text/plain; charset=utf-8", "not found") :- request(rid, "GET", _), not get_all(rid), not get_one(rid, _).
response(rid, 404, "text/plain; charset=utf-8", "not found") :- request(rid, "POST", _), not post_create(rid), not add_req(rid, _, _), not take_req(rid, _, _), not post_delete(rid, _).
response(rid, 405, "text/plain; charset=utf-8", "method not allowed") :- request(rid, m, _), m != "GET", m != "POST".

key response(rid).
answers request(rid) by response(rid).
