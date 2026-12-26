// replies a program can get wrong, and headers it may set
input  request(rid: int, method: str, path: str)
input  form(rid: int, key: str, value: str)
input  cookie(rid: int, name: str, value: str)
output response(rid: int, status: int, ctype: str, body: str)
output response_header(rid: int, name: str, value: str)

state posted(rid: int) { key rid. keep. }
add posted(rid) :- request(rid, "POST", "/post").

response(rid, 200, "text/plain", "ok\n") :- request(rid, _, "/").
response(rid, 200, "text/plain", "posted\n") :- request(rid, "POST", "/post").
response(rid, 200, "text/plain", "get\n") :- request(rid, "GET", "/post").
response(rid, 204, "text/plain", "HTTP/1.1 200 OK\r\nContent-Length: 6\r\n\r\nINJECT") :- request(rid, _, "/204").
response(rid, 101, "text/plain", "x") :- request(rid, _, "/101").
response(rid, 200, "text/plain", repeat("ab", n) ++ "!") :- request(rid, _, "/repeat"), form(rid, "n", v), some(n) = int(v).
// two replies: the platform's account of it names both facts
response(rid, 200, "text/plain", "first") :- request(rid, _, "/two").
response(rid, 200, "text/plain", "hidden-fact") :- request(rid, _, "/two").
response(rid, 200, "text/html", "<script>1</script>") :- request(rid, _, "/csp").
response_header(rid, "Content-Security-Policy", "default-src 'none'") :- request(rid, _, "/csp").
view cookies(rid: int, n: int)
cookies(rid, count()) :- cookie(rid, _, _).
response(rid, 200, "text/plain", "cookies " ++ show(n) ++ "\n") :- request(rid, _, "/cookies"), cookies(rid, n).
