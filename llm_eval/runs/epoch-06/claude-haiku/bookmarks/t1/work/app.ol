input  request(rid: int, method: str, path: str)
input  segment(rid: int, pos: int, seg: str)
input  form(rid: int, key: str, value: str)
output response(rid: int, status: int, ctype: str, body: html)
output redirect(rid: int, location: str)
key response(rid).

refine Title = str where length(value) > 0 && length(value) <= 100.
refine Url = str where (starts_with(value, "http://") || starts_with(value, "https://")) && length(value) <= 500.

state bookmark(id: int, title: Title, url: Url, starred: bool)
key bookmark(id).
keep bookmark.

route GET "/" => home.
route GET "/starred" => starred_list.
route POST "/add" form(title: Title, url: Url) => create.
route POST "/star/{id: int}" => flip.
route POST "/delete/{id: int}" => drop.

fn row(id: int, t: str, u: str, s: bool) =
  '<li><a href="' ++ text(u) ++ '">' ++ text(t) ++ '</a> '
  ++ '<form method="post" action="/star/' ++ text(show(id)) ++ '"><button>' ++ (if s then 'unstar' else 'star') ++ '</button></form> '
  ++ '<form method="post" action="/delete/' ++ text(show(id)) ++ '"><button>delete</button></form></li>'.

fn page(heading: str, rows: list<(int, html)>) =
  '<!doctype html><title>bookmarks</title><h1>' ++ text(heading) ++ '</h1><p>'
  ++ text(show((fold rows from 0 with (r, n) => n + 1))) ++ ' bookmarks</p><ul>'
  ++ join((fold rows from nil<html> with (r, acc) => r.1 :: acc)) ++ '</ul>'
  ++ '<form method="post" action="/add"><input name="title"><input name="url"><button>add</button></form>'
  ++ ' <a href="/starred">starred</a>'.

view home_rows(rid: int, rows: list<(int, html)>)
home_rows(rid, collect((id, row(id, t.value, u.value, s)))) :- home(rid), bookmark(id, t, u, s).
response(rid, 200, "text/html; charset=utf-8", page("bookmarks", rs)) :- home(rid), home_rows(rid, rs).
response(rid, 200, "text/html; charset=utf-8", page("bookmarks", nil<(int, html)>)) :- home(rid), not home_rows(rid, _).

view starred_rows(rid: int, rows: list<(int, html)>)
starred_rows(rid, collect((id, row(id, t.value, u.value, true)))) :- starred_list(rid), bookmark(id, t, u, true).
response(rid, 200, "text/html; charset=utf-8", page("starred", rs)) :- starred_list(rid), starred_rows(rid, rs).
response(rid, 200, "text/html; charset=utf-8", page("starred", nil<(int, html)>)) :- starred_list(rid), not starred_rows(rid, _).

add bookmark(rid, title, url, false) :- create(rid, title, url).
redirect(rid, "/") :- create(rid, _, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid bookmark") :- create#bad(rid).

update bookmark(id, t, u, !s) :- flip(_, id), bookmark(id, t, u, s).
redirect(rid, "/") :- flip(rid, id), bookmark(id, _, _, _).
response(rid, 404, "text/plain; charset=utf-8", "no such bookmark") :- flip(rid, id), not bookmark(id, _, _, _).
response(rid, 404, "text/plain; charset=utf-8", "no such bookmark") :- flip#bad(rid).

delete bookmark(id, _, _, _) :- drop(_, id).
redirect(rid, "/") :- drop(rid, id), bookmark(id, _, _, _).
response(rid, 404, "text/plain; charset=utf-8", "no such bookmark") :- drop(rid, id), not bookmark(id, _, _, _).
response(rid, 404, "text/plain; charset=utf-8", "no such bookmark") :- drop#bad(rid).

view odd_method(rid: int)
odd_method(rid) :- request(rid, m, _), m != "GET", m != "POST".
response(rid, 404, "text/plain; charset=utf-8", "not found") :- unrouted(rid), not odd_method(rid).
response(rid, 405, "text/plain; charset=utf-8", "method not allowed") :- unrouted(rid), odd_method(rid).
