input  request(rid: int, method: str, path: str)
input  form(rid: int, key: str, value: str)
output response(rid: int, status: int, ctype: str, body: str)
state  todo(id: int, title: str)

view items(rid: int, rows: list<(int, str)>)
items(rid, collect((id, t))) :- request(rid, "GET", "/"), todo(id, t).
response(rid, 200, "text/html", join(fold rows from nil<str> with (r, acc) => (show(r.0) ++ ":" ++ r.1 ++ ";") :: acc)) :- items(rid, rows).
response(rid, 200, "text/html", "empty") :- request(rid, "GET", "/"), not items(rid, _).
// past the native range: the Wasm step traps (a bail), after it may have inserted in place
response(rid, 200, "text/plain", show(rid * rid * rid)) :- request(rid, "POST", "/big").

next todo(id, t) :- todo(id, t).
next todo(rid, t) :- request(rid, "POST", _), form(rid, "title", t).
