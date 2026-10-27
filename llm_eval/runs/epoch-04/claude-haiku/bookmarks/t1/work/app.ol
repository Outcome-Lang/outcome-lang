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
always bookmark(id, t, u, s) => length(t.value) > 0 && length(t.value) <= 100.
always bookmark(id, t, u, s) => starts_with(u.value, "http://") || starts_with(u.value, "https://").
keep bookmark.

route GET "/" => home.
route GET "/starred" => only_starred.
route POST "/add" form(title: Title, url: Url) => new_bm.
route POST "/star/{id: int}" => star.
route POST "/delete/{id: int}" => remove.

fn row(id: int, t: str, u: str, s: bool) =
  '<li><a href="' ++ escape(u) ++ '">' ++ escape(t) ++ '</a> '
  ++ '<form method="post" action="/star/' ++ show(id) ++ '"><button>' ++ (if s then "unstar" else "star") ++ '</button></form> '
  ++ '<form method="post" action="/delete/' ++ show(id) ++ '"><button>delete</button></form></li>'.

fn count_text(rs: list<(int, str)>) =
  (let n = (fold rs from 0 with (r, k) => k + 1) in (if n == 1 then "1 bookmark" else show(n) ++ " bookmarks")).

fn page(heading: str, rs: list<(int, str)>) =
  "<!doctype html><meta charset=\"utf-8\"><title>bookmarks</title><h1>" ++ heading ++ "</h1>"
  ++ '<p>' ++ count_text(rs) ++ '</p> <a href="/">all</a> <a href="/starred">starred</a><ul>'
  ++ join(fold rs from nil<str> with (r, acc) => r.1 :: acc)
  ++ "</ul>"
  ++ '<form method="post" action="/add"><input name="title"><input name="url"><button>add</button></form>'.

view home_rows(rid: int, rows: list<(int, str)>)
home_rows(rid, collect((id, row(id, t.value, u.value, s)))) :- home(rid), bookmark(id, t, u, s).
response(rid, 200, "text/html; charset=utf-8", page("bookmarks", rs)) :- home(rid), home_rows(rid, rs).
response(rid, 200, "text/html; charset=utf-8", page("bookmarks", nil<(int, str)>)) :- home(rid), not home_rows(rid, _).

view starred_rows(rid: int, rows: list<(int, str)>)
starred_rows(rid, collect((id, row(id, t.value, u.value, true)))) :- only_starred(rid), bookmark(id, t, u, true).
response(rid, 200, "text/html; charset=utf-8", page("starred", rs)) :- only_starred(rid), starred_rows(rid, rs).
response(rid, 200, "text/html; charset=utf-8", page("starred", nil<(int, str)>)) :- only_starred(rid), not starred_rows(rid, _).

add bookmark(rid, t, u, false) :- new_bm(rid, t, u).
redirect(rid, "/") :- new_bm(rid, _, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid bookmark") :- new_bm#bad(rid).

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
