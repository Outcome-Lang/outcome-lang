// app.ol: a bookmarks web app over plain HTTP.

input request(rid: int, method: str, path: str)
input form(rid: int, key: str, value: str)
output response(rid: int, status: int, ctype: str, body: str)
output redirect(rid: int, location: str)

state bm(id: int, title: str, url: str, star: bool)

view rows(rid: int, xs: list<(int, str, str, bool)>)
view srows(rid: int, xs: list<(int, str, str, bool)>)
view srow(rid: int, kind: str, id: int, title: str, url: str, star: bool)
view add_ok(rid: int, title: str, url: str)

// ---- helpers ----

// (a, b, c, d) nests to the right: (a, (b, (c, d))).
// id = .0, title = .1.0, url = .1.1.0, star = .1.1.1

fn nrows(xs: list<(int, str, str, bool)>) = fold xs from 0 with (x, n) => n + 1.

fn row_html(b: (int, str, str, bool)) =
  "<li id=\"bm" ++ show(b.0) ++ "\">"
  ++ "<a href=\"" ++ escape(b.1.1.0) ++ "\">" ++ escape(b.1.0) ++ "</a>"
  ++ "<form method=\"post\" action=\"/star/" ++ show(b.0) ++ "\"><button>" ++ (if b.1.1.1 then "unstar" else "star") ++ "</button></form>"
  ++ "<form method=\"post\" action=\"/delete/" ++ show(b.0) ++ "\"><button>delete</button></form>"
  ++ "</li>".

fn list_html(xs: list<(int, str, str, bool)>) =
  "<ul>" ++ join(fold xs from nil<str> with (b, acc) => row_html(b) :: acc) ++ "</ul>".

fn page(title: str, count: str, rows: list<(int, str, str, bool)>) =
  "<!doctype html><html><head><meta charset=\"utf-8\"><title>" ++ title ++ "</title></head><body>"
  ++ "<h1>bookmarks</h1>"
  ++ "<form method=\"post\" action=\"/add\"><input name=\"title\" maxlength=\"100\"><input name=\"url\" maxlength=\"500\"><button>add</button></form>"
  ++ "<p>" ++ count ++ "</p>"
  ++ list_html(rows)
  ++ "</body></html>".

// ---- state transitions: everything is kept unless touched ----

next bm(id, t, u, s) :- bm(id, t, u, s),
  not srow(_, "star", id, _, _, _), not srow(_, "delete", id, _, _, _), not add_ok(_, t, u).

next bm(id, t, u, !s) :- bm(id, t, u, s), srow(_, "star", id, _, _, _).

// deleted bookmark: no rule carries it over.
// new bookmark: named by the id of the request that created it.
next bm(rid, t, u, false) :- add_ok(rid, t, u), not bm(rid, _, _, _).

// ---- views ----

rows(rid, collect((id, title, url, star))) :- request(rid, "GET", "/"), bm(id, title, url, star).
srows(rid, collect((id, title, url, star))) :- request(rid, "GET", "/starred"), bm(id, title, url, star), star.

// The bookmark named by /star/ID or /delete/ID, if it exists.
srow(rid, "star", id, title, url, star) :- request(rid, "POST", p), bm(id, title, url, star), p == "/star/" ++ show(id).
srow(rid, "delete", id, title, url, star) :- request(rid, "POST", p), bm(id, title, url, star), p == "/delete/" ++ show(id).

// A /add request is valid when both fields are there and well-formed.
add_ok(rid, t, u) :- request(rid, "POST", "/add"), form(rid, "title", t), form(rid, "url", u),
  t != "", len(t) <= 100,
  (starts_with(u, "http://") || starts_with(u, "https://")), len(u) <= 500.

// ---- responses ----

response(rid, 200, "text/html; charset=utf-8", page("bookmarks", show(nrows(xs)) ++ " bookmarks", xs))
  :- request(rid, "GET", "/"), rows(rid, xs).

response(rid, 200, "text/html; charset=utf-8", page("bookmarks", "0 bookmarks", nil<(int, str, str, bool)>))
  :- request(rid, "GET", "/"), not rows(rid, _).

response(rid, 200, "text/html; charset=utf-8", page("starred", show(nrows(xs)) ++ " starred bookmarks", xs))
  :- request(rid, "GET", "/starred"), srows(rid, xs).

response(rid, 200, "text/html; charset=utf-8", page("starred", "0 starred bookmarks", nil<(int, str, str, bool)>))
  :- request(rid, "GET", "/starred"), not srows(rid, _).

response(rid, 400, "text/plain; charset=utf-8", "invalid bookmark")
  :- request(rid, "POST", "/add"), not add_ok(rid, _, _).

redirect(rid, "/") :- srow(rid, "star", _, _, _, _).
redirect(rid, "/") :- srow(rid, "delete", _, _, _, _).
redirect(rid, "/") :- add_ok(rid, _, _).

response(rid, 404, "text/plain; charset=utf-8", "not found")
  :- request(rid, "GET", p), p != "/", p != "/starred".
response(rid, 404, "text/plain; charset=utf-8", "not found")
  :- request(rid, "POST", p), p != "/add",
     not srow(rid, "star", _, _, _, _), not srow(rid, "delete", _, _, _, _).
response(rid, 405, "text/plain; charset=utf-8", "method not allowed")
  :- request(rid, m, _), m != "GET", m != "POST".

// ---- proved properties and outcomes ----

always bm(id, title, url, star) => title != "" && len(title) <= 100.
always bm(id, title, url, star) => starts_with(url, "http://") || starts_with(url, "https://").
always bm(id, title, url, star) => len(url) <= 500.
always srow(rid, kind, id, title, url, star) => kind == "star" || kind == "delete".
always next bm(id, title, url, star) => bm(id, title, url, _) || add_ok(_, title, url).

key bm(id).
key response(rid).
key redirect(rid).
answers request(rid) by response(rid), redirect(rid).
