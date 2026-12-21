// Suite benchmark: a join plus aggregation with many groups (totals per customer).
input  request(rid: int, method: str, path: str)
output response(rid: int, status: int, ctype: str, body: str)
state  customer(cid: int, name: str)
key customer(cid).
state  order(oid: int, cid: int, amount: int)
key order(oid).
// measured with no next rules (report_kept.ol is the program that keeps its tables)
rebuild customer.
rebuild order.

view spent(cid: int, amounts: list<(int, int)>)
spent(c, collect((o, a))) :- request(_, "GET", "/report"), order(o, c, a).

view line(cid: int, text: str)
line(c, name ++ " " ++ show(fold xs from 0 with (x, t) => t + x.1) ++ "\n") :-
  spent(c, xs), customer(c, name).

view lines(rid: int, ls: list<(int, str)>)
lines(rid, collect((c, t))) :- request(rid, "GET", "/report"), line(c, t).

response(rid, 200, "text/plain", join(fold ls from nil<str> with (l, acc) => l.1 :: acc)) :-
  lines(rid, ls).
