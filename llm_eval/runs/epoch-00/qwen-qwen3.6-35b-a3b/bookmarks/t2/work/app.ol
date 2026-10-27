input request(rid: int, method: str, path: str)
output response(rid: int, status: int, ctype: str, body: str)

response(rid, 200, "text/html; charset=utf-8", "hello") :-
  request(rid, "GET", "/").
