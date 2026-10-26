input request(rid: int, method: str, path: str)
input form(rid: int, key: str, value: str)
output response(rid: int, status: int, ctype: str, body: str)
output redirect(rid: int, location: str)

view pp(rid: int, p: int)
pp(rid, p) :- request(rid, "GET", path), path == "/poll/" ++ show(p).
key pp(rid).

response(rid, 200, "text/plain", "home") :- request(rid, "GET", "/").
response(rid, 200, "text/plain", "poll " ++ show(p)) :- request(rid, "GET", _), pp(rid, p).
response(rid, 404, "text/plain", "nf") :- request(rid, "GET", p), p != "/", not pp(rid, _).
response(rid, 404, "text/plain", "nf") :- request(rid, "POST", _).
response(rid, 405, "text/plain", "na") :- request(rid, m, _), m != "GET", m != "POST".
key response(rid).
answers request(rid) by response(rid), redirect(rid).
