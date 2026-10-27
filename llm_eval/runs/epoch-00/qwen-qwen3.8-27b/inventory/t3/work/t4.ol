input request(rid: int, method: str, path: str)
input form(rid: int, key: str, value: str)
state s(name: str, v: int)
output response(rid: int, status: int, ctype: str, body: str)
key s(name).
key response(rid).
answers request(rid) by response(rid).
next s(name, len(q) * 2) :- request(rid, "POST", _), form(rid, "name", name), form(rid, "q", q), not s(name, _).
next s(name, v) :- request(rid, _, _), s(name, v), not form(rid, "name", name).
response(rid, 200, "t", "x") :- request(rid, _, _).
