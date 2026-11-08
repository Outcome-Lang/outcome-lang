use "std/text.ol".

// State: bookmarks
state  bookmark(id: int, title: str, url: str, starred: bool)

// View: list of all bookmarks (id, title) ordered by id
view   items(rid: int, rows: list<(int, str)>)

// View: list of starred bookmarks
view   starred_items(rid: int, rows: list<(int, str)>)

// Output relations for the platform
output response(rid: int, status: int, ctype: str, body: str)
output redirect(rid: int, location: str)

// Properties
always bookmark(id, t, u, s) => t != "" && len(t) <= 100 && (starts_with(u, "http://") || starts_with(u, "https://")).
always bookmark(id, t, u, s) => len(u) <= 500.
key bookmark(id). 
answers request(rid) by response(rid), redirect(rid).

// ===== Rules =====

// GET /
row(rid, html_row(i, t, u, s)) :- request(rid, "GET", "/"), bookmark(i, t, u, s), not touched(i).
html_row(i, t, u, s, row_html(s, btn_text(s))) :- true.
row_html(false, btn_text(false), "<li><a href=" ++ u ++ ">" ++ escape(t) ++ "</a> <form method=\"post\" action=\"/star/\" + show(i) + \"><button class=\"btn\">" ++ btn_text(false) ++ "</button></form> <form method=\"post\" action=\"/delete/\" + show(i) + \"><button class=\"btn\">delete</button></form></li>") :- true.
row_html(true, btn_text(true), "<li><a href=" ++ u ++ ">" ++ escape(t) ++ "</a> <form method=\"post\" action=\"/star/\" + show(i) + \"><button class=\"btn\">" ++ btn_text(true) ++ "</button></form> <form method=\"post\" action=\"/delete/\" + show(i) + \"><button class=\"btn\">delete</button></form></li>") :- true.
btn_text(false, "unstar") :- true.
btn_text(true, "star") :- true.
items(rid, collect((i, t))) :- request(rid, "GET", "/"), bookmark(i, t, _, _).
starred_items(rid, collect((i, t))) :- request(rid, "GET", "/starred"), bookmark(i, t, _, true).

response(rid, 200, "text/html; charset=utf-8", "<!doctype html><html><head><title>Bookmarks</title></head><body><h1>Bookmarks</h1><ul>" ++ join(fold items(rid, rows) from nil<str> with (r, acc) => r.1 :: acc) ++ "</ul><p>" ++ show(len(items(rid, rows))) ++ " bookmarks</p><form method=\"post\" action=\"/add\"><input name=\"title\" placeholder=\"Title\"><input name=\"url\" placeholder=\"URL\"><button>Add</button></form></body></html>") :- request(rid, "GET", "/").

response(rid, 200, "text/html; charset=utf-8", "<!doctype html><html><head><title>Starred Bookmarks</title></head><body><h1>Starred Bookmarks</h1><ul>" ++ join(fold starred_items(rid, rows) from nil<str> with (r, acc) => r.1 :: acc) ++ "</ul><p>" ++ show(len(starred_items(rid, rows))) ++ " starred</p></body></html>") :- request(rid, "GET", "/starred").

// POST /add
next bookmark(rid, t, u, false) :- request(rid, "POST", "/add"), form(rid, "title", t), form(rid, "url", u), t != "", len(t) <= 100, (starts_with(u, "http://") || starts_with(u, "https://")), len(u) <= 500.

response(rid, 303, "text/html; charset=utf-8", "Redirecting..." , "location=/") :- request(rid, "POST", "/add"), form(rid, "title", t), form(rid, "url", u), t != "", len(t) <= 100, (starts_with(u, "http://") || starts_with(u, "https://")), len(u) <= 500.

response(rid, 400, "text/plain; charset=utf-8", "invalid bookmark") :- request(rid, "POST", "/add"), not (form(rid, "title", _) && form(rid, "url", _)).
response(rid, 400, "text/plain; charset=utf-8", "invalid bookmark") :- request(rid, "POST", "/add"), form(rid, "title", t), t == "".
response(rid, 400, "text/plain; charset=utf-8", "invalid bookmark") :- request(rid, "POST", "/add"), form(rid, "title", t), len(t) > 100.
response(rid, 400, "text/plain; charset=utf-8", "invalid bookmark") :- request(rid, "POST", "/add"), form(rid, "url", u), not ((starts_with(u, "http://") || starts_with(u, "https://"))).
response(rid, 400, "text/plain; charset=utf-8", "invalid bookmark") :- request(rid, "POST", "/add"), form(rid, "url", u), len(u) > 500.

// POST /star/ID and /delete/ID
next bookmark(id, t, u, !s) :- bookmark(id, t, u, s), target("star", id). 
next bookmark(id, t, u, s) :- bookmark(id, t, u, s), not target("star", id), not target("delete", id).

response(rid, 303, "text/html; charset=utf-8", "Redirecting..." , "location=/") :- request(rid, "POST", p), p = "/star/" ++ show(id), bookmark(id, _, _, _).
response(rid, 303, "text/html; charset=utf-8", "Redirecting..." , "location=/") :- request(rid, "POST", p), p = "/delete/" ++ show(id), bookmark(id, _, _, _).

response(rid, 404, "text/plain; charset=utf-8", "not found") :- request(rid, "POST", p), p = "/star/" ++ show(id), not bookmark(id, _, _, _).
response(rid, 404, "text/plain; charset=utf-8", "not found") :- request(rid, "POST", p), p = "/delete/" ++ show(id), not bookmark(id, _, _, _).

// Default responses
response(rid, 404, "text/plain; charset=utf-8", "not found") :- request(rid, m, p), m = "GET", m != "GET", m != "POST".
response(rid, 404, "text/plain; charset=utf-8", "not found") :- request(rid, m, p), m = "POST", m != "POST".
response(rid, 405, "text/plain; charset=utf-8", "method not allowed") :- request(rid, m, p), m = "GET", m != "GET", m != "POST".
response(rid, 405, "text/plain; charset=utf-8", "method not allowed") :- request(rid, m, p), m = "POST", m != "POST".