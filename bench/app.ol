// Benchmark app: a todo list with a rendered index and an add endpoint.
// The C, Rust and OCaml versions in this folder produce byte-identical output.

input  request(rid: int, method: str, path: str)
input  form(rid: int, key: str, value: str)
output response(rid: int, status: int, ctype: str, body: str)
output redirect(rid: int, location: str)
state  todo(id: int, title: str, done: bool)
key todo(id).

fn row(id: int, title: str, done: bool) =
  "<li id=\"t" ++ show(id) ++ "\" class=\"" ++ (if done then "done" else "open") ++ "\">"
  ++ escape(title) ++ "</li>".

view items(rid: int, rows: list<(int, str)>)
items(rid, collect((id, row(id, t, d)))) :- request(rid, "GET", "/"), todo(id, t, d).

fn page(rows: list<(int, str)>) =
  "<ul>" ++ join(fold rows from nil<str> with (r, acc) => r.1 :: acc) ++ "</ul>".

response(rid, 200, "text/html", page(rows)) :- items(rid, rows).
response(rid, 200, "text/html", page(nil<(int, str)>)) :-
  request(rid, "GET", "/"), not items(rid, _).

next todo(id, t, d) :- todo(id, t, d).
next todo(rid, t, false) :- request(rid, "POST", "/add"), form(rid, "title", t), not todo(rid, _, _).
redirect(rid, "/") :- request(rid, "POST", _).
