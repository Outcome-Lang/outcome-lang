// a sandboxed program whose arithmetic can leave what the sandbox's integers hold
input  request(rid: int, method: str, path: str)
input  form(rid: int, key: str, value: str)
output response(rid: int, status: int, ctype: str, body: str)

state kept(id: int, n: int) { key id. keep. limit 20. }
view num(rid: int, n: int)
num(rid, n) :- request(rid, "POST", _), form(rid, "n", v), some(n) = int(v).
add kept(rid, n * n) :- num(rid, n).
response(rid, 200, "text/plain", show(n * n) ++ "\n") :- num(rid, n).
response(rid, 400, "text/plain", "no number\n") :- request(rid, "POST", _), not num(rid, _).
view many(rid: int, k: int)
many(rid, count()) :- request(rid, "GET", _), kept(_, _).
response(rid, 200, "text/plain", "kept " ++ show(k) ++ "\n") :- request(rid, "GET", _), many(rid, k).
response(rid, 200, "text/plain", "kept 0\n") :- request(rid, "GET", _), not many(rid, _).
