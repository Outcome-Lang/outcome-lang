input request(rid: int, method: str, path: str)

output response(rid: int, status: int, ctype: str, body: str)
key response(rid).
answers request(rid) by response(rid).

response(rid, 200, "text/plain; charset=utf-8", "ok") :-
    request(rid, "GET", "/").

response(rid, 404, "text/plain; charset=utf-8", "not found") :-
    request(rid, m, p),
    m != "GET" || p != "/".
