input  request(rid: int, method: str, path: str)
input  segment(rid: int, pos: int, seg: str)
input  form(rid: int, key: str, value: str)
output response(rid: int, status: int, ctype: str, body: str)
output redirect(rid: int, location: str)

state bm(id: int, title: str, url: str, starred: bool)

view homev(rid: int, rows: list<(int, str)>)
view starv(rid: int, rows: list<(int, str)>)
view good_add(rid: int, t: str, u: str)
view star_req(rid: int, id: int)
view del_req(rid: int, id: int)
view tstar(rid: int, id: int)
view tdel(rid: int, id: int)

key bm(id).
answers request(rid) by response(rid), redirect(rid).

always bm(id, t, u, s) =>
  t != "" && len(t) <= 100 && (starts_with(u, "http://") || starts_with(u, "https://")) && len(u) <= 500.

fn row(id: int, t: str, u: str, s: bool) =
  "<li><a href=\"" ++ escape(u) ++ "\">" ++ escape(t) ++ "</a> <form method=\"post\" action=\"/star/" ++ show(id) ++ "\"><button>" ++ (if s then "unstar" else "star") ++ "</button></form> <form method=\"post\" action=\"/delete/" ++ show(id) ++ "\"><button>delete</button></form></li>".

fn count(rows: list<(int, str)>) = fold rows from 0 with (r, n) => n + 1.

fn page(rows: list<(int, str)>) =
  "<html><body><h1>Bookmarks</h1><nav><a href=\"/\">all</a> <a href=\"/starred\">starred</a></nav><ul>"
  ++ join(fold rows from nil<str> with (r, acc) => r.1 :: acc)
  ++ "</ul><p>" ++ show(count(rows)) ++ " bookmarks</p>"
  ++ "<form method=\"post\" action=\"/add\"><input name=\"title\"><input name=\"url\"><button>add</button></form></body></html>".

homev(rid, collect((id, h))) :- request(rid, "GET", "/"), bm(id, t, u, s), h = row(id, t, u, s).
starv(rid, collect((id, h))) :- request(rid, "GET", "/starred"), bm(id, t, u, true), h = row(id, t, u, true).

good_add(rid, t, u) :- request(rid, "POST", "/add"), form(rid, "title", t), form(rid, "url", u),
  t != "", len(t) <= 100, len(u) <= 500, starts_with(u, "http://") || starts_with(u, "https://").

star_req(rid, int(s)) :- request(rid, "POST", _), segment(rid, 0, "star"), segment(rid, 1, s), not segment(rid, 2, _).
del_req(rid, int(s)) :- request(rid, "POST", _), segment(rid, 0, "delete"), segment(rid, 1, s), not segment(rid, 2, _).

tstar(rid, id) :- star_req(rid, id), bm(id, _, _, _).
tdel(rid, id) :- del_req(rid, id), bm(id, _, _, _).

next bm(id, t, u, s) :- bm(id, t, u, s), not tstar(_, id), not tdel(_, id).
next bm(id, t, u, !s) :- bm(id, t, u, s), tstar(_, id), not tdel(_, id).
next bm(rid, t, u, false) :- good_add(rid, t, u), not bm(rid, _, _, _).

response(rid, 200, "text/html; charset=utf-8", page(rows)) :- homev(rid, rows).
response(rid, 200, "text/html; charset=utf-8", page(nil<(int, str)>)) :- request(rid, "GET", "/"), not homev(rid, _).
response(rid, 200, "text/html; charset=utf-8", page(rows)) :- starv(rid, rows).
response(rid, 200, "text/html; charset=utf-8", page(nil<(int, str)>)) :- request(rid, "GET", "/starred"), not starv(rid, _).

response(rid, 400, "text/plain; charset=utf-8", "invalid bookmark") :- request(rid, "POST", "/add"), not good_add(rid, _, _).
redirect(rid, "/") :- good_add(rid, _, _).
redirect(rid, "/") :- tstar(rid, _).
redirect(rid, "/") :- tdel(rid, _).

response(rid, 404, "text/plain; charset=utf-8", "not found") :- star_req(rid, _), not tstar(rid, _).
response(rid, 404, "text/plain; charset=utf-8", "not found") :- del_req(rid, _), not tdel(rid, _).
response(rid, 404, "text/plain; charset=utf-8", "not found") :- request(rid, "GET", p), p != "/", p != "/starred".
response(rid, 404, "text/plain; charset=utf-8", "not found") :- request(rid, "POST", p), p != "/add", not star_req(rid, _), not del_req(rid, _).
response(rid, 405, "text/plain; charset=utf-8", "method not allowed") :- request(rid, m, _), m != "GET", m != "POST".
