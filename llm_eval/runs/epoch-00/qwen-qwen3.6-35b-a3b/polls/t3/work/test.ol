output response(rid: int, status: int, ctype: str, body: str)
key response(rid).
answers request(rid) by response(rid).
response(rid, 200, "text/html; charset=utf-8", "<html></html>") :- request(rid, "GET", "/").