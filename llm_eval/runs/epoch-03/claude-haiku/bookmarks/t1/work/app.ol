// A bookmarks server.

input request(rid: int, method: str, path: str).
input segment(rid: int, pos: int, seg: str).
input form(rid: int, key: str, value: str).

output response(rid: int, status: int, ctype: str, body: html).
output redirect(rid: int, location: str).
key response(rid).
key redirect(rid).

state bm(id: int, title: str, url: str, starred: bool).
key bm(id).
keep bm.
prefer delete bm.

always bm(id, t, u, s) => t != "" && length(t) <= 100.
always bm(id, t, u, s) => (starts_with(u, "http://") || starts_with(u, "https://")) && length(u) <= 500.

// Rendering.

fn row(id: int, t: str, u: str, s: bool) =
  '<li><a href="' ++ text(u) ++ '">' ++ text(t) ++ '</a> '
  ++ '<form method="post" action="/star/' ++ text(show(id)) ++ '"><button>'
  ++ (if s then "unstar" else "star") ++ '</button></form> '
  ++ '<form method="post" action="/delete/' ++ text(show(id)) ++ '"><button>delete</button></form></li>'.

fn items(rows: list<(int, str, str, bool)>) =
  join(fold rows from nil<html> with (r, acc) => row(r.0, r.1.0, r.1.1.0, r.1.1.1) :: acc).

fn nbooks(rows: list<(int, str, str, bool)>) = fold rows from 0 with (r, n) => n + 1.

fn page(heading: str, rows: list<(int, str, str, bool)>) =
  '<!doctype html><html><head><meta charset="utf-8"><title>' ++ text(heading)
  ++ '</title></head><body><h1>' ++ text(heading) ++ '</h1><ul>'
  ++ items(rows) ++ '</ul><p>' ++ text(show(nbooks(rows))) ++ ' bookmarks</p>'
  ++ '<form method="post" action="/add"><input name="title" maxlength="100">'
  ++ '<input name="url" maxlength="500"><button>add</button></form></body></html>'.

// Adding.

view add_ok(rid: int, t: str, u: str).
add_ok(rid, t, u) :- request(rid, "POST", "/add"), form(rid, "title", t), form(rid, "url", u),
  t != "", length(t) <= 100, length(u) <= 500,
  (starts_with(u, "http://") || starts_with(u, "https://")).

add bm(rid, t, u, false) :- add_ok(rid, t, u).

// Starring and deleting.

view star_req(rid: int, id: int).
star_req(rid, id) :- request(rid, "POST", p), p != "/add", segment(rid, 0, "star"), segment(rid, 1, s),
  not segment(rid, 2, _), some(id) = int(s).

view del_req(rid: int, id: int).
del_req(rid, id) :- request(rid, "POST", p), p != "/add", segment(rid, 0, "delete"), segment(rid, 1, s),
  not segment(rid, 2, _), some(id) = int(s).

update bm(id, t, u, !s) :- bm(id, t, u, s), star_req(_, id).
delete bm(id, t, u, s) :- bm(id, t, u, s), del_req(_, id).

// Listings.

view listing(rid: int, rows: list<(int, str, str, bool)>).
listing(rid, collect((id, t, u, s))) :- request(rid, "GET", "/"), bm(id, t, u, s).

view starred(rid: int, rows: list<(int, str, str, bool)>).
starred(rid, collect((id, t, u, s))) :- request(rid, "GET", "/starred"), bm(id, t, u, s), s == true.

// Replies.

response(rid, 200, "text/html; charset=utf-8", page("Bookmarks", rows)) :-
  listing(rid, rows), request(rid, "GET", "/").
response(rid, 200, "text/html; charset=utf-8", page("Bookmarks", nil<(int, str, str, bool)>)) :-
  request(rid, "GET", "/"), not listing(rid, _).
response(rid, 200, "text/html; charset=utf-8", page("Starred", rows)) :-
  starred(rid, rows), request(rid, "GET", "/starred").
response(rid, 200, "text/html; charset=utf-8", page("Starred", nil<(int, str, str, bool)>)) :-
  request(rid, "GET", "/starred"), not starred(rid, _).

response(rid, 400, "text/plain; charset=utf-8", "invalid bookmark") :-
  request(rid, "POST", "/add"), not add_ok(rid, _, _).
redirect(rid, "/") :- add_ok(rid, _, _).

response(rid, 404, "text/plain; charset=utf-8", "not found") :- star_req(rid, id), not bm(id, _, _, _).
redirect(rid, "/") :- star_req(rid, id), bm(id, _, _, _).

response(rid, 404, "text/plain; charset=utf-8", "not found") :- del_req(rid, id), not bm(id, _, _, _).
redirect(rid, "/") :- del_req(rid, id), bm(id, _, _, _).

response(rid, 405, "text/plain; charset=utf-8", "method not allowed") :-
  request(rid, m, _), m != "GET", m != "POST".

answers request(rid) by response(rid), redirect(rid)
  else response(rid, 404, "text/plain; charset=utf-8", "not found").
