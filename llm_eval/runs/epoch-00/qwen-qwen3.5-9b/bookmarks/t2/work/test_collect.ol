state todo(id: int, title: str, done: bool)

todo(0, "test", false) :- false.

view items(rid: int, rows: list<(int, str)>)
items(rid, collect((id, title))) :- todo(id, title, _).

output response(rid: int, status: int, ctype: str, body: str)
response(rid, 200, "text/html", "ok") :- request(rid, "GET", "/"), items(rid, _).