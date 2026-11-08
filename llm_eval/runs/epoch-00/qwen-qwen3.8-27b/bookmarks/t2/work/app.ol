// Bookmarks: a small server that stores bookmarks (id, title, url, starred).

state bookmark(id: int, title: str, url: str, starred: bool)
view   touched(id: int)
view   rows(rid: int, rs: list<(int, str, str, bool)>)
output response(rid: int, status: int, ctype: str, body: str)
output redirect(rid: int, location: str)

// ---- what a bookmark may be ---------------------------------------------

always bookmark(id, title, url, starred) =>
  id >= 0 && title != "" && len(title) <= 100 &&
  (starts_with(url, "http://") || starts_with(url, "https://")) && len(url) <= 500.

key bookmark(id).
key response(rid).
answers request(rid) by response(rid), redirect(rid).

// every new bookmark is one that already existed, or the one this request added
always next bookmark(id, title, url, _) =>
  bookmark(id, title, _, _) || (id == rid && form(rid, "title", title)).

// ---- helpers ------------------------------------------------------------

fn ok_title(t: str) = t != "" && len(t) <= 100.
fn ok_url(u: str) = (starts_with(u, "http://") || starts_with(u, "https://")) && len(u) <= 500.
fn is_star(p: str) = starts_with(p, "/star/").
fn is_delete(p: str) = starts_with(p, "/delete/").
fn path_id(p: str) = int(p).

fn row_html(b: (int, str, str, bool)) =
  let id = b.0 in
  let t = b.1.0 in
  let u = b.1.1.0 in
  let d = b.1.1.1 in
  "<li><a href=\"" ++ escape(u) ++ "\">" ++ escape(t) ++ "</a> " ++
  "<form method=\"post\" action=\"/star/" ++ show(id) ++ "\">" ++
  "<button>" ++ (if d then "unstar" else "star") ++ "</button></form> " ++
  "<form method=\"post\" action=\"/delete/" ++ show(id) ++ "\">" ++
  "<button>delete</button></form></li>".

fn bsize(bs: list<(int, str, str, bool)>) = fold bs from 0 with (b, n) => n + 1.

fn page(bs: list<(int, str, str, bool)>, h: str) =
  let rows = join(fold bs from nil<str> with (b, acc) => row_html(b) :: acc) in
  "<!DOCTYPE html><html><head><meta charset=\"utf-8\"><title>bookmarks</title></head><body>" ++
  "<h1>" ++ h ++ "</h1>" ++
  "<p>" ++ show(bsize(bs)) ++ " bookmarks</p>" ++
  "<form method=\"post\" action=\"/add\">" ++
  "<input name=\"title\" maxlength=\"100\"> " ++
  "<input name=\"url\" maxlength=\"500\"> " ++
  "<button>add</button></form>" ++
  "<ul>" ++ rows ++ "</ul>" ++
  "</body></html>".

// ---- state --------------------------------------------------------------

// a bookmark is touched when this tick stars or deletes it
touched(i) :- request(rid, "POST", p), is_star(p), i == path_id(p).
touched(i) :- request(rid, "POST", p), is_delete(p), i == path_id(p).

next bookmark(id, title, url, starred) :- bookmark(id, title, url, starred), not touched(id).
next bookmark(id, title, url, !starred) :- bookmark(id, title, url, starred), touched(id), request(rid, "POST", p), is_star(p), id == path_id(p).
next bookmark(rid, title, url, false) :- request(rid, "POST", "/add"), form(rid, "title", title), form(rid, "url", url), ok_title(title), ok_url(url).

// ---- views --------------------------------------------------------------

rows(rid, collect((id, title, url, starred))) :- request(rid, "GET", "/"), bookmark(id, title, url, starred).
rows(rid, collect((id, title, url, starred))) :- request(rid, "GET", "/starred"), bookmark(id, title, url, starred), starred.

// ---- responses ----------------------------------------------------------

response(rid, 200, "text/html; charset=utf-8", page(rows, "bookmarks")) :-
  request(rid, "GET", "/"), rows(rid, rows).

response(rid, 200, "text/html; charset=utf-8", page(rows, "starred")) :-
  request(rid, "GET", "/starred"), rows(rid, rows).

response(rid, 200, "text/html; charset=utf-8", page(nil, "bookmarks")) :-
  request(rid, "GET", "/"), not rows(rid, _).

response(rid, 200, "text/html; charset=utf-8", page(nil, "starred")) :-
  request(rid, "GET", "/starred"), not rows(rid, _).

redirect(rid, "/") :-
  request(rid, "POST", "/add"), form(rid, "title", t), form(rid, "url", u), ok_title(t), ok_url(u).

response(rid, 400, "text/plain; charset=utf-8", "invalid bookmark") :-
  request(rid, "POST", "/add"),
  !(form(rid, "title", t) && form(rid, "url", u) && ok_title(t) && ok_url(u)).

redirect(rid, "/") :-
  request(rid, "POST", p), is_star(p), bookmark(path_id(p), _, _, _).

response(rid, 404, "text/plain; charset=utf-8", "not found") :-
  request(rid, "POST", p), is_star(p), not bookmark(path_id(p), _, _, _).

redirect(rid, "/") :-
  request(rid, "POST", p), is_delete(p), bookmark(path_id(p), _, _, _).

response(rid, 404, "text/plain; charset=utf-8", "not found") :-
  request(rid, "POST", p), is_delete(p), not bookmark(path_id(p), _, _, _).

response(rid, 404, "text/plain; charset=utf-8", "not found") :-
  request(rid, "GET", p),
  p != "/", p != "/starred", p != "/add", !is_star(p), !is_delete(p).

response(rid, 404, "text/plain; charset=utf-8", "not found") :-
  request(rid, "POST", p),
  p != "/add", !is_star(p), !is_delete(p).

response(rid, 405, "text/plain; charset=utf-8", "method not allowed") :-
  request(rid, m, _), m != "GET", m != "POST".
