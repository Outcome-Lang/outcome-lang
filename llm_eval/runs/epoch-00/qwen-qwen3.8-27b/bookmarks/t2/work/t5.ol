input request(rid: int, method: str, path: str)
output response(rid: int, status: int, ctype: str, body: str)

fn g(s: str) = let r = fold chars(s) from 0 with (c, n) => n + 1 in r.

response(rid, 200, "text/plain; charset=utf-8", "x") :- request(rid, "GET", "/").
