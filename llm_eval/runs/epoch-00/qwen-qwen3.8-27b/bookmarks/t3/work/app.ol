// Bookmarks: a small server that stores bookmarks (id, title, url, starred).

input request(rid: int, method: str, path: str)
input segment(rid: int, pos: int, seg: str)
input form(rid: int, key: str, value: str)
output response(rid: int, status: int, ctype: str, body: str)
output redirect(rid: int, location: str)

state bookmark(id: int, title: str, url: str, starred: bool)

always bookmark(id, title, url, starred) =>
  title != "" && len(title) <= 100 &&
  (starts_with(url, "http://") || starts_with(url, "https://")) && len(url) <= 500.

key bookmark(id).
key response(rid).
key redirect(rid).
answers request(rid) by response(rid), redirect(rid).

// ---------------------------------------------------------------- views

fn size_rows(rs: list<(int, str)>) = fold rs from 0 with (x, n) => n + 1.

fn row_html(id: int, t: str, u: str, s: bool) =
  "<li><a href=\"" ++ escape(u) ++ "\">" ++ escape(t) ++ "</a> "
  ++ "<form method=\"post\" action=\"/star/" ++ show(id) ++ "\">"
  ++ "<button>" ++ (if s then "unstar" else "star") ++ "</button></form> "
  ++ "<form method=\"post\" action=\"/delete/" ++ show(id) ++ "\">"
  ++ "<button>delete</button></form></li>".

fn page_head() = """<!doctype html>
<html><head><meta charset="utf-8"><title>bookmarks</title></head>
<body>
<h1>bookmarks</h1>
<form method="post" action="/add">
<input name="title" maxlength="100">
<input name="url" maxlength="500">
<button>add</button>
</form>
<ul>""".

fn page_tail(count: int) =
  """</ul>
<p>""" ++ show(count) ++ """ bookmarks</p>
</body></html>""".

fn page_of(rs: list<(int, str)>) =
  page_head() ++ join(fold rs from nil<str> with (x, acc) => x.1 :: acc) ++ page_tail(size_rows(rs)).

fn starred_head() = """<!doctype html>
<html><head><meta charset="utf-8"><title>starred bookmarks</title></head>
<body>
<h1>starred bookmarks</h1>
<ul>""".

fn starred_tail() = """</ul>
</body></html>""".

fn starred_page_of(rs: list<(int, str)>) =
  starred_head() ++ join(fold rs from nil<str> with (x, acc) => x.1 :: acc) ++ starred_tail().

// The bookmark id a POST /star/ID or /delete/ID names this tick (one request per tick,
// so no rid column: rules can use not star_target(id) to contradict star_target(id)).
view star_target(id: int)
star_target(id) :- request(rid, "POST", _), segment(rid, 0, "star"), segment(rid, 1, s), id = int(s).

view delete_target(id: int)
delete_target(id) :- request(rid, "POST", _), segment(rid, 0, "delete"), segment(rid, 1, s), id = int(s).

view valid_add(rid: int)
valid_add(rid) :-
  form(rid, "title", t), form(rid, "url", u),
  t != "" && len(t) <= 100,
  (starts_with(u, "http://") || starts_with(u, "https://")) && len(u) <= 500.

view rows(rid: int, html: list<(int, str)>)
rows(rid, collect((id, row_html(id, t, u, s)))) :-
  request(rid, "GET", "/"), bookmark(id, t, u, s).

view starred_rows(rid: int, html: list<(int, str)>)
starred_rows(rid, collect((id, row_html(id, t, u, true)))) :-
  request(rid, "GET", "/starred"), bookmark(id, t, u, true).

// ---------------------------------------------------------------- responses

response(rid, 200, "text/html; charset=utf-8", page_of(r)) :-
  request(rid, "GET", "/"), rows(rid, r).
response(rid, 200, "text/html; charset=utf-8", page_of(nil<(int, str)>)) :-
  request(rid, "GET", "/"), not rows(rid, _).
response(rid, 200, "text/html; charset=utf-8", starred_page_of(r)) :-
  request(rid, "GET", "/starred"), starred_rows(rid, r).
response(rid, 200, "text/html; charset=utf-8", starred_page_of(nil<(int, str)>)) :-
  request(rid, "GET", "/starred"), not starred_rows(rid, _).

redirect(rid, "/") :- request(rid, "POST", "/add"), valid_add(rid).
response(rid, 400, "text/plain; charset=utf-8", "invalid bookmark") :-
  request(rid, "POST", "/add"), not valid_add(rid).

redirect(rid, "/") :-
  request(rid, "POST", p), segment(rid, 0, "star"), segment(rid, 1, s),
  id = int(s), bookmark(id, _, _, _).
response(rid, 404, "text/plain; charset=utf-8", "not found") :-
  request(rid, "POST", p), segment(rid, 0, "star"), segment(rid, 1, s),
  not bookmark(int(s), _, _, _).
response(rid, 404, "text/plain; charset=utf-8", "not found") :-
  request(rid, "POST", p), segment(rid, 0, "star"), not segment(rid, 1, _).

redirect(rid, "/") :-
  request(rid, "POST", p), segment(rid, 0, "delete"), segment(rid, 1, s),
  id = int(s), bookmark(id, _, _, _).
response(rid, 404, "text/plain; charset=utf-8", "not found") :-
  request(rid, "POST", p), segment(rid, 0, "delete"), segment(rid, 1, s),
  not bookmark(int(s), _, _, _).
response(rid, 404, "text/plain; charset=utf-8", "not found") :-
  request(rid, "POST", p), segment(rid, 0, "delete"), not segment(rid, 1, _).

response(rid, 404, "text/plain; charset=utf-8", "not found") :-
  request(rid, "GET", p), p != "/" && p != "/starred".

response(rid, 404, "text/plain; charset=utf-8", "not found") :-
  request(rid, "POST", p), p != "/add",
  not segment(rid, 0, "star"), not segment(rid, 0, "delete").

response(rid, 405, "text/plain; charset=utf-8", "method not allowed") :-
  request(rid, m, _), m != "GET" && m != "POST".

// ---------------------------------------------------------------- state

next bookmark(id, t, u, s) :-
  request(rid, _, _), bookmark(id, t, u, s), rid != id,
  not star_target(id), not delete_target(id).

next bookmark(rid, t, u, false) :-
  request(rid, "POST", "/add"), valid_add(rid),
  form(rid, "title", t), form(rid, "url", u).

next bookmark(id, t, u, !s) :-
  request(rid, "POST", _), star_target(id), rid != id,
  bookmark(id, t, u, s).

// deleted: no rule carries the bookmark over

always next bookmark(id, title, url, starred) =>
  bookmark(id, title, url, _) || form(id, "title", title).
