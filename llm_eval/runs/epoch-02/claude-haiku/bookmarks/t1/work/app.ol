// Bookmarks server.

state bm(id: int, title: str, url: str, starred: bool).
key bm(id).

input request(rid: int, method: str, path: str).
input segment(rid: int, pos: int, seg: str).
input form(rid: int, key: str, value: str).

output response(rid: int, status: int, ctype: str, body: str).
output redirect(rid: int, location: str).

always bm(id, t, u, s) => t != "" && len(t) <= 100.
always bm(id, t, u, s) => starts_with(u, "http://") || starts_with(u, "https://").

fn row_html(id: int, t: str, u: str, s: bool) =
  '<li><a href="' ++ escape(u) ++ '">' ++ escape(t) ++ '</a> <form method="post" action="/star/' ++ show(id) ++ '"><button>' ++ (if s then "unstar" else "star") ++ '</button></form> <form method="post" action="/delete/' ++ show(id) ++ '"><button>delete</button></form></li>'.

fn items_html(rows: list<(int, str)>) = join(fold rows from nil<str> with (r, acc) => r.1 :: acc).

fn count_of(rows: list<(int, str)>) = fold rows from 0 with (r, n) => n + 1.

fn plural(n: int) = if n == 1 then "1 bookmark" else show(n) ++ " bookmarks".

fn page_html(count: str, items: str, extra: str) =
  '<!doctype html><html><head><meta charset="utf-8"><title>Bookmarks</title></head><body><h1>Bookmarks</h1><p>' ++ count ++ '</p><ul>' ++ items ++ '</ul>' ++ extra ++ '</body></html>'.

fn add_form() = '<form method="post" action="/add"><input name="title"><input name="url"><button>add</button></form>'.

fn back_link() = '<p><a href="/">all bookmarks</a></p>'.

view shown(rid: int, id: int, row: str).
shown(rid, id, row_html(id, t, u, s)) :- request(rid, "GET", "/"), bm(id, t, u, s).
shown(rid, id, row_html(id, t, u, true)) :- request(rid, "GET", "/starred"), bm(id, t, u, true).

view listing(rid: int, rows: list<(int, str)>).
listing(rid, collect((id, row))) :- shown(rid, id, row).

// POST /star/ID and POST /delete/ID for an existing bookmark.
view star_req(rid: int, id: int).
star_req(rid, id) :- request(rid, "POST", _), segment(rid, 0, "star"), segment(rid, 1, ids), not segment(rid, 2, _), bm(id, _, _, _), show(id) == ids.

view del_req(rid: int, id: int).
del_req(rid, id) :- request(rid, "POST", _), segment(rid, 0, "delete"), segment(rid, 1, ids), not segment(rid, 2, _), bm(id, _, _, _), show(id) == ids.

// POST /add with a valid title and url.
view add_ok(rid: int, t: str, u: str).
add_ok(rid, t, u) :- request(rid, "POST", "/add"), segment(rid, 0, "add"), form(rid, "title", t), form(rid, "url", u), t != "", len(t) <= 100, len(u) <= 500, starts_with(u, "http://") || starts_with(u, "https://"), not bm(rid, _, _, _).

next bm(id, t, u, s) :- bm(id, t, u, s), not star_req(_, id), not del_req(_, id).
next bm(id, t, u, !s) :- bm(id, t, u, s), star_req(_, id).
next bm(rid, t, u, false) :- add_ok(rid, t, u), not bm(rid, _, _, _).

response(rid, 200, "text/html; charset=utf-8", page_html(plural(count_of(rows)), items_html(rows), add_form())) :- request(rid, "GET", "/"), listing(rid, rows).
response(rid, 200, "text/html; charset=utf-8", page_html(plural(0), "", add_form())) :- request(rid, "GET", "/"), not listing(rid, _).
response(rid, 200, "text/html; charset=utf-8", page_html(plural(count_of(rows)), items_html(rows), back_link())) :- request(rid, "GET", "/starred"), listing(rid, rows).
response(rid, 200, "text/html; charset=utf-8", page_html(plural(0), "", back_link())) :- request(rid, "GET", "/starred"), not listing(rid, _).

response(rid, 400, "text/plain; charset=utf-8", "invalid bookmark") :- request(rid, "POST", "/add"), segment(rid, 0, "add"), not add_ok(rid, _, _).

redirect(rid, "/") :- add_ok(rid, _, _).
redirect(rid, "/") :- star_req(rid, _).
redirect(rid, "/") :- del_req(rid, _).

response(rid, 405, "text/plain; charset=utf-8", "method not allowed") :- request(rid, m, _), m != "GET", m != "POST".

key response(rid).
key redirect(rid).
answers request(rid) by response(rid), redirect(rid)
  else response(rid, 404, "text/plain; charset=utf-8", "not found").
