input  request(rid: int, method: str, path: str)
input  form(rid: int, key: str, value: str)
output response(rid: int, status: int, ctype: str, body: str)
output redirect(rid: int, location: str)
state  todo(id: int, title: str)
state  slot(n: int, title: str)

checked key slot(n).

fn row(id: int, title: str) = "<li id=\"t" ++ show(id) ++ "\">" ++ escape(title) ++ "</li>".

view items(rid: int, rows: list<(int, str)>)
items(rid, collect((id, row(id, t)))) :- request(rid, "GET", "/"), todo(id, t).
view slots(rid: int, rows: list<str>)
slots(rid, collect(show(n) ++ "=" ++ t)) :- request(rid, "GET", "/"), slot(n, t).

fn page(rows: list<(int, str)>) = "<ul>" ++ join(fold rows from nil<str> with (r, acc) => r.1 :: acc) ++ "</ul>".

response(rid, 200, "text/html", page(rows) ++ join(ss)) :- items(rid, rows), slots(rid, ss).
response(rid, 200, "text/html", page(rows)) :- items(rid, rows), not slots(rid, _).
response(rid, 200, "text/html", join(ss)) :- request(rid, "GET", "/"), not items(rid, _), slots(rid, ss).
response(rid, 200, "text/html", "empty") :- request(rid, "GET", "/"), not items(rid, _), not slots(rid, _).
response(rid, 404, "text/plain", "no") :- request(rid, "GET", p), p != "/".

next todo(id, t) :- todo(id, t).
next todo(rid, t) :- request(rid, "POST", "/add"), form(rid, "title", t).
// a second title for slot 1 breaks its key: the tick is rolled back
next slot(n, t) :- slot(n, t).
next slot(1, t) :- request(rid, "POST", "/slot"), form(rid, "title", t).
redirect(rid, "/") :- request(rid, "POST", _).
