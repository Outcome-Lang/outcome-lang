input request(rid: int, method: str, path: str)
input segment(rid: int, pos: int, seg: str)
input form(rid: int, key: str, value: str)

state item(name: str, qty: int)
always item(name, qty) => name != "".
key item(name).
answers request(rid) by response(rid).
output response(rid: int, status: int, ctype: str, body: str)
response(rid, 200, "text/plain", "hello") :- request(rid, "GET", "/").
