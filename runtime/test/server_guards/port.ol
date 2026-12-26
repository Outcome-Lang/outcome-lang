extern echo = "python3 echo.py".
output put(rid: int, id: int, data: str) to echo
input  got(rid: int, id: int, data: str) from echo
input  request(rid: int, method: str, path: str)
input  form(rid: int, key: str, value: str)
output response(rid: int, status: int, ctype: str, body: str)

state seen(rid: int, id: int, n: int) { key rid. keep. }
add seen(rid, id, len(d)) :- got(rid, id, d).
state forged(rid: int) { key rid. keep. }
add forged(rid) :- got(rid, _, "forged").

put(rid, 1, d) :- request(rid, "POST", "/one"), form(rid, "d", d).
put(rid, 1, d) :- request(rid, "POST", "/two"), form(rid, "d", d).
put(rid, 2, d) :- request(rid, "POST", "/two"), form(rid, "d", d).
response(rid, 200, "text/plain", "sent\n") :- request(rid, "POST", _).
view n(c: int)
n(count()) :- seen(_, _, _).
response(rid, 200, "text/plain", "replies seen: " ++ show(c) ++ "\n") :- request(rid, "GET", "/"), n(c).
response(rid, 200, "text/plain", "replies seen: 0\n") :- request(rid, "GET", "/"), not n(_).
response(rid, 200, "text/plain", "forged\n") :- request(rid, "GET", "/forged"), forged(_).
response(rid, 200, "text/plain", "none\n") :- request(rid, "GET", "/forged"), not forged(_).
