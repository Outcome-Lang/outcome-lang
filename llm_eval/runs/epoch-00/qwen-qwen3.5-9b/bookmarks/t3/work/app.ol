input request(rid: int, method: str, path: str)
state  bookmark(id: int, title: str, url: str, starred: bool)
output response(rid: int, status: int, ctype: str, body: str)

// Properties of state
always bookmark(id, t, u, s) => t != "" && len(t) <= 100 && (starts_with(u, "http://") || starts_with(u, "https://")).

// Key: at most one bookmark per id
key bookmark(id).

// Answers: every request is answered
answers request(rid) by response(rid), redirect(rid).

// Helper to generate HTML for a single bookmark row
fn mk_row_html(id: int, title: str, url: str, starred: bool) =
  "<li class=\"bookmark\"><a href=\"" ++ escape(url) ++ ">" ++ escape(title) ++ "</a>"
  ++ "<form method=\"post\" action=\"/star/" ++ show(id) ++ "\"><button class=\"toggle\">" ++ (if starred then "unstar" else "star") ++ "</button></form>"
  ++ "<form method=\"post\" action=\"/delete/" ++ show(id) ++ "\"><button class=\"del\">delete</button></form></li>".

// GET / handler - list all bookmarks sorted by id
response(rid, 200, "text/html; charset=utf-8", html) :- request(rid, "GET", "/"), build_page(rid, html).

// GET /starred handler - list only starred bookmarks sorted by id
response(rid, 200, "text/html; charset=utf-8", html) :- request(rid, "GET", "/starred"), build_starred_page(rid, html).

// POST /add handler - add a new bookmark
response(rid, 303, "text/html; charset=utf-8", "") :- request(rid, "POST", "/"), form(rid, "title", t), form(rid, "url", u), t != "" && len(t) <= 100 && (starts_with(u, "http://") || starts_with(u, "https://")) && len(u) <= 500, not bookmark(rid, _, _, _), next bookmark(rid, t, u, false), redirect(rid, "/").

response(rid, 400, "text/plain; charset=utf-8", "invalid bookmark") :- request(rid, "POST", "/"), form(rid, "title", t), form(rid, "url", u), t == "" || len(t) > 100 || !(starts_with(u, "http://") || starts_with(u, "https://")) || len(u) > 500.

response(rid, 400, "text/plain; charset=utf-8", "invalid bookmark") :- request(rid, "POST", "/"), not form(rid, "title", _), not form(rid, "url", _).

// Star toggle using parsed route
response(rid, 303, "text/html; charset=utf-8", "") :- request(rid, "POST", p), parse_route(p, "star", id), bookmark(id, _, _, d), next bookmark(id, _, _, !d), redirect(rid, "/").

response(rid, 404, "text/plain; charset=utf-8", "not found") :- request(rid, "POST", p), parse_route(p, "star", id), not bookmark(id, _, _, _).

// Delete using parsed route
response(rid, 303, "text/html; charset=utf-8", "") :- request(rid, "POST", p), parse_route(p, "delete", id), bookmark(id, _, _, _), not touched(id), next bookmark(id, _, _, _), redirect(rid, "/").

response(rid, 404, "text/plain; charset=utf-8", "not found") :- request(rid, "POST", p), parse_route(p, "delete", id), not bookmark(id, _, _, _).

// 404 for other paths
response(rid, 404, "text/plain; charset=utf-8", "not found") :- request(rid, m, p), m != "GET", m != "POST".

// Build page HTML - collect and sort bookmarks
build_page(rid, html) :- request(rid, _, _), collect_all(rid, data), sort_by_id(data, sorted), mk_base(html), append_rows(sorted, html_tail), concat(html, html_tail, html_full).

collect_all(rid, data) :- request(rid, "GET", "/"), collect((id, title, url, starred)), result = collect_data(rid), append(result, nil<(int, str, str, bool)>, data).

mk_base(html) :- html = "<html><head><title>Bookmarks</title></head><body><h1>Bookmarks</h1><form method=\"post\" action=\"/add\"><input name=\"title\" placeholder=\"Title\"><input name=\"url\" placeholder=\"URL\"><button>Add</button></form><ul>".

append_rows([], html) :- html = "</ul><p>0 bookmarks</p></body></html>".
append_rows([(id, title, url, starred)] :: rest, html) :- mk_row_html(id, title, url, starred, row_html), append_rows(rest, tail), concat(html, tail, new_html), append(new_html, "</ul><p>" ++ show(len([(id, title, url, starred)] :: rest)) ++ " bookmarks</p></body></html>", html).

// Build starred page HTML
build_starred_page(rid, html) :- request(rid, _, _), collect_starred(rid, data), sort_by_id(data, sorted), mk_base(html), append_rows(sorted, html_tail), concat(html, html_tail, html_full).

collect_starred(rid, data) :- request(rid, "GET", "/starred"), collect_starred_list(rid, nil<(int, str, str, bool)>, data).

// Split path into segments
split_path(path, segs) :- path = "/" ++ rest, split_rest(rest, [], segs).
split_path("/", segs) :- segs = ["/"]
split_rest("/" ++ rest, acc, ["/"] ++ rest_acc) :- split_rest(rest, acc ++ ["/"], rest_acc).
split_rest(rest, acc, rest_acc) :- rest = "/" ++ seg, split_rest(rest, acc ++ [seg], rest_acc).

// Parse ID from path like /star/123 or /delete/456
parse_route(path, kind, id) :- path = "/star/" ++ id_str, int(id_str, id), kind = "star".
parse_route(path, kind, id) :- path = "/delete/" ++ id_str, int(id_str, id), kind = "delete".

num(rid, pos, id) :- segment(rid, pos, id_str), int(id_str, id). // This won't work properly

// Sort by id helper
sort_by_id(list, sorted) :- list = nil<list>, sorted = nil<(int, str, str, bool)>.
sort_by_id(list, sorted) :- list = [(id, title, url, starred)] :: rest, insert_sorted((id, title, url, starred), rest, sorted).
insert_sorted(item, nil, [item]).
insert_sorted(item, [(other_id, _, _, _)] :: rest, item :: [(other_id, _, _, _)] :: rest) :- item.0 < other_id.
insert_sorted(item, [(other_id, _, _, _)] :: rest, [(other_id, _, _, _)] :: sorted) :- item.0 >= other_id, insert_sorted(item, rest, sorted).
