state x(a: int)
view v()
v() :- request(1, "GET", "/").
next x(1) :- v().
