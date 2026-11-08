// A bookmarks server.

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


route GET "/" => home.
route GET "/starred" => only_starred.
route POST "/add" form(title: Title, url: Url) => create.
route POST "/star/{id: int}" => toggle_star.
route POST "/delete/{id: int}" => drop_bm.

fn row(id: int, t: str, u: str, s: bool) =
  '<li><a href="' ++ escape(u) ++ '">' ++ escape(t) ++ '</a> <form method="post" action="/star/' ++ show(id) ++ '"><button>' ++ (if s then "unstar" else "star") ++ '</button></form> <form method="post" action="/delete/' ++ show(id) ++ '"><button>delete</button></form></li>'.

fn count_of(rs: list<(int, str)>) = fold rs from 0 with (r, n) => n + 1.

fn items(rs: list<(int, str)>) = join(fold rs from nil<str> with (r, acc) => r.1 :: acc).

fn page(n: int, rs: list<(int, str)>) =
  "<!doctype html><title>bookmarks</title><h1>bookmarks</h1><p><a href=\"/\">all</a> <a href=\"/starred\">starred</a></p><p>" ++ show(n) ++ " bookmarks</p><ul>" ++ items(rs) ++ "</ul>"
  ++ '<form method="post" action="/add"><input name="title"><input name="url"><button>add</button></form>'.

view row_list(rid: int, rows: list<(int, str)>)
row_list(rid, collect((id, row(id, t.value, u.value, s)))) :- home(rid), bookmark(id, t, u, s).

view starred_list(rid: int, rows: list<(int, str)>)
starred_list(rid, collect((id, row(id, t.value, u.value, true)))) :- only_starred(rid), bookmark(id, t, u, true).

response(rid, 200, "text/html; charset=utf-8", page(count_of(rs), rs)) :- home(rid), row_list(rid, rs).
response(rid, 200, "text/html; charset=utf-8", page(0, nil<(int, str)>)) :- home(rid), not row_list(rid, _).
response(rid, 200, "text/html; charset=utf-8", page(count_of(rs), rs)) :- only_starred(rid), starred_list(rid, rs).
response(rid, 200, "text/html; charset=utf-8", page(0, nil<(int, str)>)) :- only_starred(rid), not starred_list(rid, _).

add bookmark(rid, t, u, false) :- create(rid, t, u).
redirect(rid, "/") :- create(rid, _, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid bookmark") :- create#bad(rid).

update bookmark(id, t, u, !s) :- toggle_star(_, id), bookmark(id, t, u, s).
redirect(rid, "/") :- toggle_star(rid, id), bookmark(id, _, _, _).
response(rid, 404, "text/plain; charset=utf-8", "no such bookmark") :- toggle_star(rid, id), not bookmark(id, _, _, _).
response(rid, 404, "text/plain; charset=utf-8", "no such bookmark") :- toggle_star#bad(rid).

delete bookmark(id, _, _, _) :- drop_bm(_, id).
redirect(rid, "/") :- drop_bm(rid, id), bookmark(id, _, _, _).
response(rid, 404, "text/plain; charset=utf-8", "no such bookmark") :- drop_bm(rid, id), not bookmark(id, _, _, _).
response(rid, 404, "text/plain; charset=utf-8", "no such bookmark") :- drop_bm#bad(rid).

view odd_method(rid: int)
odd_method(rid) :- request(rid, m, _), m != "GET", m != "POST".
response(rid, 404, "text/plain; charset=utf-8", "not found") :- unrouted(rid), not odd_method(rid).
response(rid, 405, "text/plain; charset=utf-8", "method not allowed") :- unrouted(rid), odd_method(rid).
