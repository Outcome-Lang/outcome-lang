input  request(rid: int, method: str, path: str)
input  segment(rid: int, pos: int, seg: str)
input  form(rid: int, key: str, value: str)
output response(rid: int, status: int, ctype: str, body: str)
output redirect(rid: int, location: str)
key response(rid).

refine Title = str where length(value) > 0 && length(value) <= 100.
refine Url = str where length(value) <= 500 && (starts_with(value, "http://") || starts_with(value, "https://")).

state bookmark(id: int, title: Title, url: Url, starred: bool)
key bookmark(id).
keep bookmark.

always bookmark(id, t, u, s) => length(t.value) > 0 && length(t.value) <= 100.
always bookmark(id, t, u, s) => starts_with(u.value, "http://") || starts_with(u.value, "https://").

route GET "/" => home.
route GET "/starred" => starred_page.
route POST "/add" form(title: Title, url: Url) => add.
route POST "/star/{id: int}" => star.
route POST "/delete/{id: int}" => remove.

fn row(id: int, t: str, u: str, s: bool) =
  '<li><a href="' ++ escape(u) ++ '">' ++ escape(t) ++ '</a> '
  ++ '<form method="post" action="/star/' ++ show(id) ++ '"><button>' ++ (if s then "unstar" else "star") ++ '</button></form> '
  ++ '<form method="post" action="/delete/' ++ show(id) ++ '"><button>delete</button></form></li>'.

fn page(rs: list<(int, str)>) =
  '<!doctype html><title>bookmarks</title><h1>bookmarks</h1><p><a href="/">all</a> <a href="/starred">starred</a></p><ul>'
  ++ join((fold rs from nil<str> with (r, acc) => r.1 :: acc))
  ++ '</ul><p>' ++ show((fold rs from 0 with (r, n) => n + 1)) ++ ' bookmarks</p>'
  ++ '<form method="post" action="/add"><input name="title"><input name="url"><button>add</button></form>'.

view rows(rid: int, rs: list<(int, str)>)
rows(rid, collect((id, row(id, t.value, u.value, s)))) :- home(rid), bookmark(id, t, u, s).
response(rid, 200, "text/html; charset=utf-8", page(rs)) :- home(rid), rows(rid, rs).
response(rid, 200, "text/html; charset=utf-8", page(nil<(int, str)>)) :- home(rid), not rows(rid, _).

view starred_rows(rid: int, rs: list<(int, str)>)
starred_rows(rid, collect((id, row(id, t.value, u.value, true)))) :- starred_page(rid), bookmark(id, t, u, true).
response(rid, 200, "text/html; charset=utf-8", page(rs)) :- starred_page(rid), starred_rows(rid, rs).
response(rid, 200, "text/html; charset=utf-8", page(nil<(int, str)>)) :- starred_page(rid), not starred_rows(rid, _).

add bookmark(rid, t, u, false) :- add(rid, t, u).
redirect(rid, "/") :- add(rid, _, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid bookmark") :- add#bad(rid).

update bookmark(id, t, u, !s) :- star(_, id), bookmark(id, t, u, s).
redirect(rid, "/") :- star(rid, id), bookmark(id, _, _, _).
response(rid, 404, "text/plain; charset=utf-8", "no such bookmark") :- star(rid, id), not bookmark(id, _, _, _).
response(rid, 404, "text/plain; charset=utf-8", "not found") :- star#bad(rid).

delete bookmark(id, _, _, _) :- remove(_, id).
redirect(rid, "/") :- remove(rid, id), bookmark(id, _, _, _).
response(rid, 404, "text/plain; charset=utf-8", "no such bookmark") :- remove(rid, id), not bookmark(id, _, _, _).
response(rid, 404, "text/plain; charset=utf-8", "not found") :- remove#bad(rid).

view odd_method(rid: int)
odd_method(rid) :- request(rid, m, _), m != "GET", m != "POST".
response(rid, 404, "text/plain; charset=utf-8", "not found") :- unrouted(rid), not odd_method(rid).
response(rid, 405, "text/plain; charset=utf-8", "method not allowed") :- unrouted(rid), odd_method(rid).
