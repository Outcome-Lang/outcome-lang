input request(rid: int, method: str, path: str)
input form(rid: int, key: str, value: str)
output response(rid: int, status: int, ctype: str, body: str)

state x(a: int)
view v()
v() :- request(1, "GET", "/").
next x(1) :- v().