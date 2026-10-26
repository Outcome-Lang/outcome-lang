// probe: routing by starts_with, is answers provable?

input request(rid: int, method: str, path: str)
input form(rid: int, key: str, value: str)
output response(rid: int, status: int, ctype: str, body: str)
output redirect(rid: int, location: str)

response(rid, 200, "text/plain; charset=utf-8", "hi") :- request(rid, "GET", "/").
response(rid, 404, "text/plain; charset=utf-8", "nf") :- request(rid, "GET", p), p != "/".
redirect(rid, "/") :- request(rid, "POST", "/add").
response(rid, 303, "text/plain; charset=utf-8", "st") :- request(rid, "POST", p), starts_with(p, "/star/").
response(rid, 303, "text/plain; charset=utf-8", "dl") :- request(rid, "POST", p), starts_with(p, "/delete/").
response(rid, 404, "text/plain; charset=utf-8", "nf2") :- request(rid, "POST", p), p != "/add", not starts_with(p, "/star/"), not starts_with(p, "/delete/").
response(rid, 405, "text/plain; charset=utf-8", "nm") :- request(rid, m, _), m != "GET", m != "POST".
key response(rid).
answers request(rid) by response(rid), redirect(rid).
