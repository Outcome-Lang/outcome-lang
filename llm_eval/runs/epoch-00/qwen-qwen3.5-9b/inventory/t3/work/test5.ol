input request(rid: int, method: str, path: str)
state item(name: str, qty: int)
view items(rows: list<(str, int)>)
output response(rid: int, status: int, ctype: str, body: str)

items(rows, collect((name, qty))) :- request(rid, "GET", "/items"), item(name, qty).
response(rid, 200, "text/plain; charset=utf-8", show(items.0)) :- items(rows, _).
