// Bookmarks server.

input  request(rid: int, method: str, path: str)
input  segment(rid: int, pos: int, seg: str)
input  form(rid: int, key: str, value: str)
output response(rid: int, status: int, ctype: str, body: str)
output redirect(rid: int, location: str)

state bm(id: int, title: str, url: str, starred: bool)

key bm(id).
key response(rid).
answers request(rid) by response(rid), redirect(rid).

always bm(id, t, u, s) => t != "" && len(t) <= 100.
always bm(id, t, u, s) => len(u) <= 500.
always bm(id, t, u, s) => (starts_with(u, "http://") || starts_with(u, "https://")).

fn page(title: str, extra: str, rows: str, n: int) = "<!doctype html><html><head><meta charset=\"utf-8\"><title>" ++ title ++ "</title></head><body><h1>" ++ title ++ "</h1>" ++ extra ++ "<ul>" ++ rows ++ "</ul><p>" ++ show(n) ++ " bookmarks</p></body></html>".

// A valid add request.
view addreq(rid: int, t: str, u: str)
addreq(rid, t, u) :- request(rid, "POST", "/add"), form(rid, "title", t), form(rid, "url", u), t != "", len(t) <= 100, len(u) <= 500, (starts_with(u, "http://") || starts_with(u, "https://")).

// The ids of the bookmarks, as the text a url would carry them in.
view has(s: str)
has(show(id)) :- bm(id, _, _, _).

// A star or delete request for a bookmark id.
view creq(rid: int, kind: str, id: int)
creq(rid, "star", int(s)) :- request(rid, "POST", _), segment(rid, 0, "star"), segment(rid, 1, s), not segment(rid, 2, _).
creq(rid, "delete", int(s)) :- request(rid, "POST", _), segment(rid, 0, "delete"), segment(rid, 1, s), not segment(rid, 2, _).

next bm(rid, t, u, false) :- addreq(rid, t, u), not bm(rid, _, _, _).
next bm(id, t, u, s) :- bm(id, t, u, s), not creq(_, "star", id), not creq(_, "delete", id).
next bm(id, t, u, !s) :- bm(id, t, u, s), creq(_, "star", id).

view row(id: int, starred: bool, h: str)
row(id, s, h) :- bm(id, t, u, s), h = "<li><a href=\"" ++ escape(u) ++ "\">" ++ escape(t) ++ "</a> <form method=\"post\" action=\"/star/" ++ show(id) ++ "\"><button>" ++ (if s then "unstar" else "star") ++ "</button></form> <form method=\"post\" action=\"/delete/" ++ show(id) ++ "\"><button>delete</button></form></li>".

view allrows(rid: int, rows: list<(int, str)>)
allrows(rid, collect((id, h))) :- request(rid, "GET", "/"), row(id, _, h).

view starrows(rid: int, rows: list<(int, str)>)
starrows(rid, collect((id, h))) :- request(rid, "GET", "/starred"), row(id, true, h).

// GET /
response(rid, 200, "text/html; charset=utf-8", page("Bookmarks", """<form method="post" action="/add"><input name="title" maxlength="100"> <input name="url" maxlength="500"> <button>add</button></form>""", join(fold rows from nil<str> with (r, acc) => r.1 :: acc), fold rows from 0 with (r, a) => a + 1)) :- allrows(rid, rows), request(rid, "GET", "/").
response(rid, 200, "text/html; charset=utf-8", page("Bookmarks", """<form method="post" action="/add"><input name="title" maxlength="100"> <input name="url" maxlength="500"> <button>add</button></form>""", "", 0)) :- request(rid, "GET", "/"), not allrows(rid, _).

// GET /starred
response(rid, 200, "text/html; charset=utf-8", page("Starred", "", join(fold rows from nil<str> with (r, acc) => r.1 :: acc), fold rows from 0 with (r, a) => a + 1)) :- starrows(rid, rows), request(rid, "GET", "/starred").
response(rid, 200, "text/html; charset=utf-8", page("Starred", "", "", 0)) :- request(rid, "GET", "/starred"), not starrows(rid, _).

// POST /add
redirect(rid, "/") :- addreq(rid, _, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid bookmark") :- request(rid, "POST", "/add"), not addreq(rid, _, _).

// POST /star/ID and POST /delete/ID: read the segments directly, so each
// rule's conditions are about the request's own facts.
// sfound(rid): a star or delete (exactly two segments) of an existing bookmark.
view sfound(rid: int)
sfound(rid) :- request(rid, "POST", p), p != "/add", segment(rid, 0, "star"), segment(rid, 1, s), not segment(rid, 2, _), has(s).
sfound(rid) :- request(rid, "POST", p), p != "/add", segment(rid, 0, "delete"), segment(rid, 1, s), not segment(rid, 2, _), has(s).
redirect(rid, "/") :- sfound(rid), request(rid, "POST", _).
response(rid, 404, "text/plain; charset=utf-8", "not found") :- request(rid, "POST", p), p != "/add", segment(rid, 0, "star"), segment(rid, 1, _), not segment(rid, 2, _), not sfound(rid).
response(rid, 404, "text/plain; charset=utf-8", "not found") :- request(rid, "POST", p), p != "/add", segment(rid, 0, "delete"), segment(rid, 1, _), not segment(rid, 2, _), not sfound(rid).
response(rid, 404, "text/plain; charset=utf-8", "not found") :- request(rid, "POST", p), p != "/add", segment(rid, 0, "star"), segment(rid, 1, _), segment(rid, 2, _).
response(rid, 404, "text/plain; charset=utf-8", "not found") :- request(rid, "POST", p), p != "/add", segment(rid, 0, "delete"), segment(rid, 1, _), segment(rid, 2, _).
response(rid, 404, "text/plain; charset=utf-8", "not found") :- request(rid, "POST", p), p != "/add", segment(rid, 0, "star"), not segment(rid, 1, _).
response(rid, 404, "text/plain; charset=utf-8", "not found") :- request(rid, "POST", p), p != "/add", segment(rid, 0, "delete"), not segment(rid, 1, _).

// Other POST paths
response(rid, 404, "text/plain; charset=utf-8", "not found") :- request(rid, "POST", p), p != "/add", not segment(rid, 0, "star"), not segment(rid, 0, "delete").

// Other GET paths and other methods
response(rid, 404, "text/plain; charset=utf-8", "not found") :- request(rid, "GET", p), p != "/", p != "/starred".
response(rid, 405, "text/plain; charset=utf-8", "method not allowed") :- request(rid, m, _), m != "GET", m != "POST".
