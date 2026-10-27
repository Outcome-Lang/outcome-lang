input request(rid: int, method: str, path: str)
state item(name: str, qty: int)
output response(rid: int, status: int, ctype: str, body: str)

response(rid, 200, "text/plain; charset=utf-8", "hello") :- request(rid, "GET", "/items").
