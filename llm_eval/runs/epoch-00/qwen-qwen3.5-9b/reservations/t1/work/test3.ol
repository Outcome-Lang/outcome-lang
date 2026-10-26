state x(a: str)
state y(a: str)
always x(n) => true.
key x(a).
view v(n: str)
v(n) :- x(n).
next y(n) :- v(n).
response(rid, 200, "ok", "done") :- request(rid, "GET", "/"), v(n).
answers request(rid) by response(rid).