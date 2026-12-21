// Suite benchmark: report.ol's join plus aggregation (totals per customer),
// from a program that keeps its tables: the two next rules below are the only
// difference from report.ol, whose state is gone after one tick (rebuild: no
// next rules), so that every request there pays for deleting 1,800 facts and
// loading them again. The Rust, JavaScript and Python versions keep their
// tables between requests, as this program does. Same response, same hash.
input  request(rid: int, method: str, path: str)
output response(rid: int, status: int, ctype: str, body: str)
state  customer(cid: int, name: str)
key customer(cid).
state  order(oid: int, cid: int, amount: int)
key order(oid).

view spent(cid: int, amounts: list<(int, int)>)
spent(c, collect((o, a))) :- request(_, "GET", "/report"), order(o, c, a).

view line(cid: int, text: str)
line(c, name ++ " " ++ show(fold xs from 0 with (x, t) => t + x.1) ++ "\n") :-
  spent(c, xs), customer(c, name).

view lines(rid: int, ls: list<(int, str)>)
lines(rid, collect((c, t))) :- request(rid, "GET", "/report"), line(c, t).

response(rid, 200, "text/plain", join(fold ls from nil<str> with (l, acc) => l.1 :: acc)) :-
  lines(rid, ls).

next customer(c, n) :- customer(c, n).
next order(o, c, a) :- order(o, c, a).
