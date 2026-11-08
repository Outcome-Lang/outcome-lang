input request(rid: int, method: str, path: str)
input segment(rid: int, pos: int, seg: str)
input form(rid: int, key: str, value: str)
state item(name: str, qty: int)

output response(rid: int, status: int, ctype: str, body: str)
answers request(rid) by response(rid).

view items(rid: int, rows: list<(str, int)>)
items(rid, collect((name, qty))) :- request(rid, _, _), item(name, qty).

response(rid, 200, "text/plain; charset=utf-8", "x") :- request(rid, "GET", "/items").
