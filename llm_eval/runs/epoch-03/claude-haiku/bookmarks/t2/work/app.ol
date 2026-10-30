// Bookmarks server.

state bookmark(id: int, title: str, url: str, starred: bool)
key bookmark(id).
keep bookmark.
prefer delete bookmark.

always bookmark(id, t, u, s) => t != "" && length(t) <= 100.
always bookmark(id, t, u, s) => starts_with(u, "http://") || starts_with(u, "https://").

input request(rid: int, method: str, path: str)
input segment(rid: int, pos: int, seg: str)
input form(rid: int, key: str, value: str)
output response(rid: int, status: int, ctype: str, body: html)
output redirect(rid: int, location: str)

answers request(rid) by response(rid), redirect(rid)
  else response(rid, 404, "text/plain; charset=utf-8", "not found").

// add

view add_ok(rid: int, t: str, u: str)
add_ok(rid, t, u) :- request(rid, "POST", "/add"), form(rid, "title", t), form(rid, "url", u),
  t != "", length(t) <= 100, length(u) <= 500,
  starts_with(u, "http://") || starts_with(u, "https://").
key add_ok(rid).

add bookmark(rid, t, u, false) :- add_ok(rid, t, u).
redirect(rid, "/") :- add_ok(rid, _, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid bookmark") :-
  request(rid, "POST", "/add"), not add_ok(rid, _, _).

// star and delete

view star_req(rid: int, id: int)
star_req(rid, id) :- request(rid, "POST", _), segment(rid, 0, "star"), segment(rid, 1, s),
  some(id) = int(s), not segment(rid, 2, _).
key star_req(rid).

view delete_req(rid: int, id: int)
delete_req(rid, id) :- request(rid, "POST", _), segment(rid, 0, "delete"), segment(rid, 1, s),
  some(id) = int(s), not segment(rid, 2, _).
key delete_req(rid).

update bookmark(id, t, u, !s) :- star_req(rid, id), bookmark(id, t, u, s).
delete bookmark(id, _, _, _) :- delete_req(rid, id).

redirect(rid, "/") :- star_req(rid, id), bookmark(id, _, _, _).
redirect(rid, "/") :- delete_req(rid, id), bookmark(id, _, _, _).
response(rid, 404, "text/plain; charset=utf-8", "no such bookmark") :-
  star_req(rid, id), not bookmark(id, _, _, _).
response(rid, 404, "text/plain; charset=utf-8", "no such bookmark") :-
  delete_req(rid, id), not bookmark(id, _, _, _).

// pages

view total(n: int)
total(count()) :- bookmark(_, _, _, _).

view row(id: int, starred: bool, h: html)
row(id, s, h) :- bookmark(id, t, u, s),
  h = '<li><a href="' ++ text(u) ++ '">' ++ text(t) ++ '</a> '
    ++ '<form method="post" action="/star/' ++ text(show(id)) ++ '"><button>'
    ++ (if s then "unstar" else "star") ++ '</button></form> '
    ++ '<form method="post" action="/delete/' ++ text(show(id)) ++ '"><button>delete</button></form></li>'.
key row(id).

view listed(rid: int, rows: list<(int, html)>)
listed(rid, collect((id, h))) :- request(rid, "GET", p), p == "/" || p == "/starred",
  row(id, s, h), (p == "/" || s).

fn page(title: html, n: int, rows: html) =
  '<!doctype html><html><head><meta charset="utf-8"><title>' ++ title ++ '</title></head><body><h1>'
  ++ title ++ '</h1><p>' ++ text(show(n)) ++ ' bookmarks</p><ul>' ++ rows
  ++ '</ul><p><a href="/">all</a> <a href="/starred">starred</a></p>'
  ++ '<form method="post" action="/add"><input name="title"><input name="url"><button>add</button></form>'
  ++ '</body></html>'.

response(rid, 200, "text/html; charset=utf-8", h) :- request(rid, "GET", p),
  p == "/" || p == "/starred", listed(rid, rs), total(n),
  h = page(if p == "/" then "bookmarks" else "starred", n,
           join(fold rs from nil<html> with (r, acc) => r.1 :: acc)).

response(rid, 200, "text/html; charset=utf-8", h) :- request(rid, "GET", p),
  p == "/" || p == "/starred", not listed(rid, _), total(n),
  h = page(if p == "/" then "bookmarks" else "starred", n, "").

// other methods and paths

response(rid, 405, "text/plain; charset=utf-8", "method not allowed") :-
  request(rid, m, _), m != "GET", m != "POST".
