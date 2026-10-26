input request(rid: int, method: str, path: str).
input form(rid: int, key: str, value: str).
input segment(rid: int, pos: int, seg: str).

state bookmark(id: int, title: str, url: str, starred: bool).
key bookmark(id).
keep bookmark.
prefer delete bookmark.

view add_valid(rid: int, t: str, u: str)
view star_req(rid: int, id: int)
view del_req(rid: int, id: int)
view listed(rid: int, rows: list<(int, str, str, bool)>)
view starred_listed(rid: int, rows: list<(int, str, str, bool)>)

output response(rid: int, status: int, ctype: str, body: html).
output redirect(rid: int, location: str).
key response(rid).

always bookmark(id, t, u, s) => length(t) > 0 && length(t) <= 100.
always bookmark(id, t, u, s) => starts_with(u, "http://") || starts_with(u, "https://").

fn ok_title(t: str) = length(t) > 0 && length(t) <= 100.
fn ok_url(u: str) = length(u) <= 500 && (starts_with(u, "http://") || starts_with(u, "https://")).

fn row_html(id: int, t: str, u: str, s: bool) = '<li><a href="' ++ text(u) ++ '">' ++ text(t) ++ '</a> <form method="post" action="/star/' ++ text(show(id)) ++ '"><button>' ++ (if s then "unstar" else "star") ++ '</button></form> <form method="post" action="/delete/' ++ text(show(id)) ++ '"><button>delete</button></form></li>'.

fn rows_html(rows: list<(int, str, str, bool)>) = (fold rows from text("") with (r, acc) => row_html(r.0, r.1.0, r.1.1.0, r.1.1.1) ++ acc).

fn count_rows(rows: list<(int, str, str, bool)>) = fold rows from 0 with (r, n) => n + 1.

fn index_page(rows: list<(int, str, str, bool)>) = '<!doctype html><html><body><ul>' ++ rows_html(rows) ++ '</ul><p>' ++ text(show(count_rows(rows))) ++ ' bookmarks</p><form method="post" action="/add"><input name="title"><input name="url"><button>add</button></form></body></html>'.

add_valid(rid, t, u) :- request(rid, "POST", _), segment(rid, 0, "add"), not segment(rid, 1, _), form(rid, "title", t), form(rid, "url", u), ok_title(t), ok_url(u).

star_req(rid, id) :- request(rid, "POST", _), segment(rid, 0, "star"), segment(rid, 1, s), not segment(rid, 2, _), some(id) = int(s).
del_req(rid, id) :- request(rid, "POST", _), segment(rid, 0, "delete"), segment(rid, 1, s), not segment(rid, 2, _), some(id) = int(s).

listed(rid, collect((id, t, u, s))) :- request(rid, "GET", "/"), bookmark(id, t, u, s).
starred_listed(rid, collect((id, t, u, true))) :- request(rid, "GET", "/starred"), bookmark(id, t, u, true).

add bookmark(rid, t, u, false) :- add_valid(rid, t, u).
update bookmark(id, t, u, !s) :- star_req(rid, id), bookmark(id, t, u, s).
delete bookmark(id, _, _, _) :- del_req(rid, id).

redirect(rid, "/") :- add_valid(rid, _, _).
redirect(rid, "/") :- star_req(rid, id), bookmark(id, _, _, _).
redirect(rid, "/") :- del_req(rid, id), bookmark(id, _, _, _).

response(rid, 400, "text/plain; charset=utf-8", "invalid bookmark") :- request(rid, "POST", _), segment(rid, 0, "add"), not segment(rid, 1, _), not add_valid(rid, _, _).
response(rid, 404, "text/plain; charset=utf-8", "not found") :- star_req(rid, id), not bookmark(id, _, _, _).
response(rid, 404, "text/plain; charset=utf-8", "not found") :- del_req(rid, id), not bookmark(id, _, _, _).
response(rid, 405, "text/plain; charset=utf-8", "method not allowed") :- request(rid, m, _), m != "GET", m != "POST".
response(rid, 200, "text/html; charset=utf-8", index_page(rows)) :- listed(rid, rows), request(rid, "GET", "/").
response(rid, 200, "text/html; charset=utf-8", index_page(nil<(int, str, str, bool)>)) :- request(rid, "GET", "/"), not listed(rid, _).
response(rid, 200, "text/html; charset=utf-8", index_page(rows)) :- starred_listed(rid, rows), request(rid, "GET", "/starred").
response(rid, 200, "text/html; charset=utf-8", index_page(nil<(int, str, str, bool)>)) :- request(rid, "GET", "/starred"), not starred_listed(rid, _).

answers request(rid) by response(rid), redirect(rid)
  else response(rid, 404, "text/plain; charset=utf-8", "not found").
