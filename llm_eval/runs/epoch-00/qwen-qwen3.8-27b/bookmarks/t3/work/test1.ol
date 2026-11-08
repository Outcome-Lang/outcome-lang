input request(rid: int, method: str, path: str)
input form(rid: int, key: str, value: str)
output response(rid: int, status: int, ctype: str, body: str)
state todo(id: int, title: str)
key todo(id).
key response(rid).
answers request(rid) by response(rid).
next todo(id, t) :- request(rid, _, _), todo(id, t), rid != id.
next todo(rid, t) :- request(rid, "POST", "/add"), form(rid, "title", t).
response(rid, 200, "t", "ok") :- request(rid, "GET", "/").
response(rid, 303, "t", "ok") :- request(rid, "POST", "/add").
response(rid, 404, "t", "nf") :- request(rid, "GET", p), p != "/".
response(rid, 404, "t", "nf") :- request(rid, "POST", p), p != "/add".
response(rid, 405, "t", "ok") :- request(rid, m, _), m != "GET" && m != "POST".
