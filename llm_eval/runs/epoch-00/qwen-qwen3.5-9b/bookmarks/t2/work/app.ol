use "std/ws.ol".

// State: bookmarks with id, title, url, starred flag
state bookmark(id: int, title: str, url: str, starred: bool)

// View for collecting all bookmarks
view all_bookmarks(rid: int, rows: list<(int, str, str, bool)>)
all_bookmarks(rid, collect((i, t, u, s))) :- bookmark(i, t, u, s).

// View for collecting starred bookmarks only
view starred_bookmarks(rid: int, rows: list<(int, str, str)>)
starred_bookmarks(rid, collect((i, t, u))) :- bookmark(i, t, u, true).

// Page template (derived from facts)
output page(html: str)

// Output relations for HTTP responses
output response(rid: int, status: int, ctype: str, body: str)
output redirect(rid: int, location: str)

// Input relations (declared but not used - WebSocket support)
input  ws_msg(rid: int, conn: int, text: str)

// Typed messages (none needed for this app)

// Properties of state
always bookmark(id, title, url, starred) =>
  title != "" && len(title) <= 100 &&
  starts_with(url, "http://") || starts_with(url, "https://") &&
  len(url) <= 500.

// Key: at most one bookmark per id
key bookmark(id).

// ==================== INIT FACTS ====================
init bookmark(0, "", "", false) :- false.

// ==================== RULES ====================

// GET / - list all bookmarks
page(html) :- request(rid, "GET", "/"), all_bookmarks(rid, rows),
  h = "<html><body><h1>Bookmarks</h1><p>" ++ show(len(rows)) ++ " bookmarks</p><ul>" ++
    (fold rows from "" with (r, acc) => r.2 ++ acc) ++
    "</ul></body></html>".

response(rid, 200, "text/html; charset=utf-8", page(rid)) :- request(rid, "GET", "/"), page(rid).

// GET /starred - list starred bookmarks only
page_starred(html) :- request(rid, "GET", "/starred"), starred_bookmarks(rid, rows),
  n = len(rows),
  b = if n == 0 then "no starred bookmarks" else show(n) ++ " starred bookmarks",
  h = "<html><body><h1>Starred Bookmarks</h1><p>" ++ b ++ "</p><ul>" ++
    (fold rows from "" with (r, acc) => r.2 ++ acc) ++
    "</ul></body></html>".

response(rid, 200, "text/html; charset=utf-8", page_starred(rid)) :- request(rid, "GET", "/starred"), page_starred(rid).

// POST /add - add a new bookmark
next bookmark(rid, title, url, false) :- request(rid, "POST", "/add"),
  form(rid, "title", title), form(rid, "url", url),
  title != "" && len(title) <= 100 &&
  (starts_with(url, "http://") || starts_with(url, "https://")) &&
  len(url) <= 500.

response(rid, 303, "text/html; charset=utf-8", "Redirecting..."), redirect(rid, "/") :-
  request(rid, "POST", "/add"), form(rid, "title", title), form(rid, "url", url),
  title != "" && len(title) <= 100 &&
  (starts_with(url, "http://") || starts_with(url, "https://")) &&
  len(url) <= 500.

response(rid, 400, "text/plain; charset=utf-8", "invalid bookmark") :-
  request(rid, "POST", "/add"),
  (not form(rid, "title", _) || not form(rid, "url", _)) ||
  (form(rid, "title", t), t == "" || len(t) > 100) ||
  (form(rid, "url", u), not (starts_with(u, "http://") || starts_with(u, "https://"))) ||
  (form(rid, "url", u), len(u) > 500).

// POST /star/ID - toggle starred
next bookmark(rid, title, url, !s) :- bookmark(rid, title, url, s), target("star", rid).

response(rid, 303, "text/html; charset=utf-8", "Redirecting..."), redirect(rid, "/") :-
  request(rid, "POST", "/star/" ++ show(rid)), bookmark(rid, _, _, _).

response(rid, 404, "text/plain; charset=utf-8", "not found") :-
  request(rid, "POST", "/star/" ++ show(rid)), not bookmark(rid, _, _, _).

// POST /delete/ID - delete bookmark
response(rid, 303, "text/html; charset=utf-8", "Redirecting..."), redirect(rid, "/") :-
  request(rid, "POST", "/delete/" ++ show(rid)), bookmark(rid, _, _, _).

response(rid, 404, "text/plain; charset=utf-8", "not found") :-
  request(rid, "POST", "/delete/" ++ show(rid)), not bookmark(rid, _, _, _).

// Keep existing bookmarks that weren't deleted
next bookmark(id, title, url, starred) :- bookmark(id, title, url, starred), not target("delete", id).

// 404 for unknown paths
response(rid, 404, "text/plain; charset=utf-8", "not found") :-
  request(rid, m, p), m == "GET", p != "/" && p != "/starred" && p != "/add" &&
  (not (p == "/star/" ++ show(_) || p == "/delete/" ++ show(_))).

response(rid, 404, "text/plain; charset=utf-8", "not found") :-
  request(rid, m, p), m == "POST", p != "/add" && p != "/star/" ++ show(_) && p != "/delete/" ++ show(_).

// 405 for unsupported methods
response(rid, 405, "text/plain; charset=utf-8", "method not allowed") :-
  request(rid, m, _), m != "GET" && m != "POST".

// ==================== OUTCOMES ====================

// Every bookmark satisfies its properties
always bookmark(id, title, url, starred) =>
  title != "" && len(title) <= 100 &&
  (starts_with(url, "http://") || starts_with(url, "https://")) &&
  len(url) <= 500.

// At most one bookmark per id
key bookmark(id).

// Every request is answered
answers request(rid) by response(rid), redirect(rid).
