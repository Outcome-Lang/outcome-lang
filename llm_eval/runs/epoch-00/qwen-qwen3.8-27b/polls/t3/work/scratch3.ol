input request(rid: int, method: str, path: str)
input form(rid: int, key: str, value: str)
output response(rid: int, status: int, ctype: str, body: str)
output redirect(rid: int, location: str)

key response(rid).
key redirect(rid).
answers request(rid) by response(rid), redirect(rid).

response(rid, 400, "text/plain", "no name") :- request(rid, "POST", "/t"), not form(rid, "name", _).
response(rid, 400, "text/plain", "bad") :- request(rid, "POST", "/t"), form(rid, "name", n), n == "".
redirect(rid, "/x") :- request(rid, "POST", "/t"), form(rid, "name", n), n != "".
response(rid, 200, "text/html", "ok") :- request(rid, "GET", _).
response(rid, 404, "text/plain", "nf") :- request(rid, "POST", p), p != "/t".
response(rid, 405, "text/plain", "na") :- request(rid, m, _), m != "GET", m != "POST".
