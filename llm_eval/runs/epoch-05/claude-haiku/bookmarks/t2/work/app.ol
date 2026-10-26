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
prefer delete bookmark.

always bookmark(id, t, u, s) => length(t.value) > 0 && length(t.value) <= 100.
always bookmark(id, t, u, s) => starts_with(u.value, "http://") || starts_with(u.value, "https://").

route GET "/" => home.
route GET "/starred" => starred_list.
route POST "/add" form(title: Title, url: Url) => make.
route POST "/star/{id: int}" => star.
route POST "/delete/{id: int}" => remove.

fn row(id: int, t: str, u: str, s: bool) =
  '<li><a href="' ++ escape(u) ++ '">' ++ escape(t) ++ '</a> <form method="post" action="/star/' ++ show(id) ++ '"><button>' ++ (if s then "unstar" else "star") ++ '</button></form> <form method="post" action="/delete/' ++ show(id) ++ '"><button>delete</button></form></li>'.

fn total(rs: list<(int, str)>) = fold rs from 0 with (r, acc) => acc + 1.

fn page(heading: str, rs: list<(int, str)>) =
  "<!doctype html><title>bookmarks</title><h1>" ++ heading ++ "</h1><p>" ++ show(total(rs)) ++ " bookmarks</p><ul>"
  ++ join(fold rs from nil<str> with (r, acc) => r.1 :: acc) ++ "</ul>"
  ++ '<form method="post" action="/add"><input name="title"><input name="url"><button>add</button></form>'.

view listing(rid: int, rows: list<(int, str)>)
listing(rid, collect((id, row(id, t.value, u.value, s)))) :- home(rid), bookmark(id, t, u, s).
response(rid, 200, "text/html; charset=utf-8", page("bookmarks", rs)) :- home(rid), listing(rid, rs).
response(rid, 200, "text/html; charset=utf-8", page("bookmarks", nil<(int, str)>)) :- home(rid), not listing(rid, _).

view starred_listing(rid: int, rows: list<(int, str)>)
starred_listing(rid, collect((id, row(id, t.value, u.value, true)))) :- starred_list(rid), bookmark(id, t, u, true).
response(rid, 200, "text/html; charset=utf-8", page("starred bookmarks", rs)) :- starred_list(rid), starred_listing(rid, rs).
response(rid, 200, "text/html; charset=utf-8", page("starred bookmarks", nil<(int, str)>)) :- starred_list(rid), not starred_listing(rid, _).

add bookmark(rid, t, u, false) :- make(rid, t, u).
redirect(rid, "/") :- make(rid, _, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid bookmark") :- make#bad(rid).

update bookmark(id, t, u, !s) :- star(_, id), bookmark(id, t, u, s).
redirect(rid, "/") :- star(rid, id), bookmark(id, _, _, _).
response(rid, 404, "text/plain; charset=utf-8", "no such bookmark") :- star(rid, id), not bookmark(id, _, _, _).
response(rid, 404, "text/plain; charset=utf-8", "no such bookmark") :- star#bad(rid).

delete bookmark(id, _, _, _) :- remove(_, id).
redirect(rid, "/") :- remove(rid, id), bookmark(id, _, _, _).
response(rid, 404, "text/plain; charset=utf-8", "no such bookmark") :- remove(rid, id), not bookmark(id, _, _, _).
response(rid, 404, "text/plain; charset=utf-8", "no such bookmark") :- remove#bad(rid).

view odd_method(rid: int)
odd_method(rid) :- request(rid, m, _), m != "GET", m != "POST".
response(rid, 404, "text/plain; charset=utf-8", "not found") :- unrouted(rid), not odd_method(rid).
response(rid, 405, "text/plain; charset=utf-8", "method not allowed") :- unrouted(rid), odd_method(rid).
