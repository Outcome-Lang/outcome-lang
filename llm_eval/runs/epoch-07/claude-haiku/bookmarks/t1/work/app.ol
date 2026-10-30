input  request(rid: int, method: str, path: str)
input  segment(rid: int, pos: int, seg: str)
input  form(rid: int, key: str, value: str)
output response(rid: int, status: int, ctype: str, body: str)
output redirect(rid: int, location: str)
key response(rid).

refine Title = str where length(value) > 0 && length(value) <= 100.
refine Url = str where (starts_with(value, "http://") || starts_with(value, "https://")) && length(value) <= 500.

state bookmark(id: int, title: Title, url: Url, starred: bool)
key bookmark(id).
keep bookmark.

always bookmark(id, t, u, s) => t.value != "" && length(t.value) <= 100.
always bookmark(id, t, u, s) => starts_with(u.value, "http://") || starts_with(u.value, "https://").

route GET "/" => home.
route GET "/starred" => starred.
route POST "/add" form(title: Title, url: Url) => create.
route POST "/star/{id: int}" => toggle.
route POST "/delete/{id: int}" => remove.

fn row(id: int, t: str, u: str, s: bool) = '<li><a href="' ++ escape(u) ++ '">' ++ escape(t) ++ '</a> <form method="post" action="/star/' ++ show(id) ++ '"><button>' ++ (if s then "unstar" else "star") ++ '</button></form> <form method="post" action="/delete/' ++ show(id) ++ '"><button>delete</button></form></li>'.

fn page(heading: str, rs: list<(int, str)>) =
  "<!doctype html><title>bookmarks</title><h1>" ++ heading ++ "</h1><p>" ++ show((fold rs from 0 with (r, n) => n + 1)) ++ " bookmarks</p><ul>"
  ++ join(fold rs from nil<str> with (r, acc) => r.1 :: acc) ++ "</ul>"
  ++ '<form method="post" action="/add"><input name="title"><input name="url"><button>add</button></form>'.

view rows(rid: int, rows: list<(int, str)>)
rows(rid, collect((id, row(id, t.value, u.value, s)))) :- home(rid), bookmark(id, t, u, s).

view srows(rid: int, rows: list<(int, str)>)
srows(rid, collect((id, row(id, t.value, u.value, true)))) :- starred(rid), bookmark(id, t, u, true).

response(rid, 200, "text/html; charset=utf-8", page("bookmarks", rs)) :- home(rid), rows(rid, rs).
response(rid, 200, "text/html; charset=utf-8", page("bookmarks", nil<(int, str)>)) :- home(rid), not rows(rid, _).
response(rid, 200, "text/html; charset=utf-8", page("starred", rs)) :- starred(rid), srows(rid, rs).
response(rid, 200, "text/html; charset=utf-8", page("starred", nil<(int, str)>)) :- starred(rid), not srows(rid, _).

add bookmark(rid, t, u, false) :- create(rid, t, u).
redirect(rid, "/") :- create(rid, _, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid bookmark") :- create#bad(rid).

update bookmark(id, t, u, !s) :- toggle(_, id), bookmark(id, t, u, s).
redirect(rid, "/") :- toggle(rid, id), bookmark(id, _, _, _).
response(rid, 404, "text/plain; charset=utf-8", "no such bookmark") :- toggle(rid, id), not bookmark(id, _, _, _).
response(rid, 404, "text/plain; charset=utf-8", "no such bookmark") :- toggle#bad(rid).

delete bookmark(id, _, _, _) :- remove(_, id).
redirect(rid, "/") :- remove(rid, id), bookmark(id, _, _, _).
response(rid, 404, "text/plain; charset=utf-8", "no such bookmark") :- remove(rid, id), not bookmark(id, _, _, _).
response(rid, 404, "text/plain; charset=utf-8", "no such bookmark") :- remove#bad(rid).

view odd_method(rid: int)
odd_method(rid) :- request(rid, m, _), m != "GET", m != "POST".
response(rid, 404, "text/plain; charset=utf-8", "not found") :- unrouted(rid), not odd_method(rid).
response(rid, 405, "text/plain; charset=utf-8", "method not allowed") :- unrouted(rid), odd_method(rid).
