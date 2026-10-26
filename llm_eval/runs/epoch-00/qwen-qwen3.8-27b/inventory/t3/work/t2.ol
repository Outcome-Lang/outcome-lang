input request(rid: int, method: str, path: str)
input form(rid: int, key: str, value: str)
state s(name: str, v: int)
output response(rid: int, status: int, ctype: str, body: str)
key s(name).
key response(rid).
answers request(rid) by response(rid).
fn f(s: str) = (len(s) > 0, len(s) * 2).
next s(name, n) :- request(rid, "POST", _), form(rid, "name", name), form(rid, "q", q), f(q).0, n = f(q).1, not s(name, _).
next s(name, v) :- request(rid, _, _), s(name, v), not form(rid, "name", name).
response(rid, 200, "t", "x") :- request(rid, _, _).
