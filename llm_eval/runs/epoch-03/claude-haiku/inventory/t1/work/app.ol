input request(rid: int, method: str, path: str).
input segment(rid: int, pos: int, seg: str).
input form(rid: int, key: str, value: str).
output response(rid: int, status: int, ctype: str, body: str).

state item(nm: str, qty: int).
key item(nm).
always item(nm, qty) => nm != "" && length(nm) <= 40.
always item(nm, qty) => qty >= 0 && qty <= 1000000.

view list_shape(rid: int).
list_shape(rid) :- request(rid, "GET", _), segment(rid, 0, "items"), not segment(rid, 1, _).

view all_rows(rid: int, rows: list<(str, int)>).
all_rows(rid, collect((nm, qty))) :- list_shape(rid), item(nm, qty).

view get_one(rid: int, nm: str).
key get_one(rid).
get_one(rid, nm) :- request(rid, "GET", _), segment(rid, 0, "items"), segment(rid, 1, nm), not segment(rid, 2, _).

view post_new(rid: int).
post_new(rid) :- request(rid, "POST", _), segment(rid, 0, "items"), not segment(rid, 1, _).

view new_item(rid: int, nm: str, qty: int).
new_item(rid, nm, q) :- post_new(rid), form(rid, "name", nm), nm != "", length(nm) <= 40,
  form(rid, "qty", s), some(q) = int(s), q >= 0, q <= 1000000.

view add_shape(rid: int, nm: str, amt: str).
add_shape(rid, nm, a) :- request(rid, "POST", _), segment(rid, 0, "items"), segment(rid, 1, nm),
  segment(rid, 2, "add"), segment(rid, 3, a), not segment(rid, 4, _).

view take_shape(rid: int, nm: str, amt: str).
take_shape(rid, nm, a) :- request(rid, "POST", _), segment(rid, 0, "items"), segment(rid, 1, nm),
  segment(rid, 2, "take"), segment(rid, 3, a), not segment(rid, 4, _).

view del_shape(rid: int, nm: str).
del_shape(rid, nm) :- request(rid, "POST", _), segment(rid, 0, "items"), segment(rid, 1, nm),
  segment(rid, 2, "delete"), not segment(rid, 3, _).

view pos_amt(rid: int, n: int).
key pos_amt(rid).
pos_amt(rid, n) :- segment(rid, 3, s), some(n) = int(s), n >= 1.

// listing
response(rid, 200, "text/plain; charset=utf-8", "") :- list_shape(rid), not all_rows(rid, _).
response(rid, 200, "text/plain; charset=utf-8", join(fold rows from nil<str> with (r, acc) => (r.0 ++ " " ++ show(r.1) ++ "\n") :: acc)) :- list_shape(rid), all_rows(rid, rows).

// one item
response(rid, 200, "text/plain; charset=utf-8", nm ++ " " ++ show(qty)) :- get_one(rid, nm), item(nm, qty).
response(rid, 404, "text/plain; charset=utf-8", "not found") :- get_one(rid, nm), not item(nm, _).

// create
response(rid, 201, "text/plain; charset=utf-8", "created") :- post_new(rid), new_item(rid, nm, _), not item(nm, _).
response(rid, 409, "text/plain; charset=utf-8", "exists") :- post_new(rid), new_item(rid, nm, _), item(nm, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid item") :- post_new(rid), not new_item(rid, _, _).
add item(nm, q) :- new_item(_, nm, q).

// add
response(rid, 404, "text/plain; charset=utf-8", "not found") :- add_shape(rid, nm, _), not item(nm, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid amount") :- add_shape(rid, nm, _), item(nm, _), not pos_amt(rid, _).
response(rid, 409, "text/plain; charset=utf-8", "too many") :- add_shape(rid, nm, _), item(nm, q), pos_amt(rid, n), q + n > 1000000.
response(rid, 200, "text/plain; charset=utf-8", show(q + n)) :- add_shape(rid, nm, _), item(nm, q), pos_amt(rid, n), q + n <= 1000000.
update item(nm, q + n) :- add_shape(rid, nm, _), item(nm, q), pos_amt(rid, n), q + n <= 1000000.

// take
response(rid, 404, "text/plain; charset=utf-8", "not found") :- take_shape(rid, nm, _), not item(nm, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid amount") :- take_shape(rid, nm, _), item(nm, _), not pos_amt(rid, _).
response(rid, 409, "text/plain; charset=utf-8", "not enough") :- take_shape(rid, nm, _), item(nm, q), pos_amt(rid, n), n > q.
response(rid, 200, "text/plain; charset=utf-8", show(q - n)) :- take_shape(rid, nm, _), item(nm, q), pos_amt(rid, n), n <= q.
update item(nm, q - n) :- take_shape(rid, nm, _), item(nm, q), pos_amt(rid, n), n <= q.

// delete
response(rid, 200, "text/plain; charset=utf-8", "deleted") :- del_shape(rid, nm), item(nm, _).
response(rid, 404, "text/plain; charset=utf-8", "not found") :- del_shape(rid, nm), not item(nm, _).
delete item(nm, _) :- del_shape(_, nm).

// other methods
response(rid, 405, "text/plain; charset=utf-8", "method not allowed") :- request(rid, m, _), m != "GET", m != "POST".

keep item.
prefer delete item.
key response(rid).
answers request(rid) by response(rid) else response(rid, 404, "text/plain; charset=utf-8", "not found").
