input request(rid: int, method: str, path: str)
output response(rid: int, status: int, ctype: str, body: str)

response(rid, 404, "text/plain", "nf") :- request(rid, "GET", p), starts_with(p, "/poll/").
