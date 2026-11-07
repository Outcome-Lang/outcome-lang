input  request(rid: int, method: str, path: str)
input  segment(rid: int, pos: int, seg: str)
input  form(rid: int, key: str, value: str)
output response(rid: int, status: int, ctype: str, body: str)
output redirect(rid: int, location: str)

state bookmark(id: int, title: str, url: str, starred: bool)

key bookmark(id).
key response(rid).
answers request(rid) by response(rid) || redirect(rid).

fn ok_url(u: str) = (starts_with(u, "http://") || starts_with(u, "https://")) && len(u) <= 500.

always bookmark(id, t, u, s) =>
  t != "" && len(t) <= 100 && (starts_with(u, "http://") || starts_with(u, "https://")) && len(u) <= 500.

// ---------- reading ----------

fn row(id: int, t: str, u: str, s: bool) =
  "<li><a href=\"" ++ escape(u) ++ "\">" ++ escape(t) ++ "</a>"
  ++ "<form method=\"post\" action=\"/star/" ++ show(id) ++ "\"><button>"
  ++ (if s then "unstar" else "star") ++ "</button></form>"
  ++ "<form method=\"post\" action=\"/delete/" ++ show(id) ++ "\"><button>delete</button></form></li>".

view all_rows(rid: int, rs: list<(int, str)>)
all_rows(rid, collect((id, row(id, t, u, s)))) :- request(rid, "GET", "/"), bookmark(id, t, u, s).

view starred_rows(rid: int, rs: list<(int, str)>)
starred_rows(rid, collect((id, row(id, t, u, true)))) :- request(rid, "GET", "/starred"), bookmark(id, t, u, true).

fn page(rs: list<(int, str)>) =
  let n = fold rs from 0 with (r, k) => k + 1 in
  "<!doctype html><html><head><meta charset=\"utf-8\"><title>bookmarks</title></head><body>"
  ++ "<h1>bookmarks</h1><p>" ++ show(n) ++ " bookmarks</p>"
  ++ "<form method=\"post\" action=\"/add\"><input name=\"title\"><input name=\"url\"><button>add</button></form>"
  ++ "<ul>" ++ join(fold rs from nil<str> with (r, acc) => r.1 :: acc) ++ "</ul></body></html>".

response(rid, 200, "text/html; charset=utf-8", page(rs)) :- request(rid, "GET", "/"), all_rows(rid, rs).
response(rid, 200, "text/html; charset=utf-8", page(nil<(int, str)>)) :- request(rid, "GET", "/"), not all_rows(rid, _).
response(rid, 200, "text/html; charset=utf-8", page(rs)) :- request(rid, "GET", "/starred"), starred_rows(rid, rs).
response(rid, 200, "text/html; charset=utf-8", page(nil<(int, str)>)) :- request(rid, "GET", "/starred"), not starred_rows(rid, _).

response(rid, 404, "text/plain; charset=utf-8", "not found") :-
  request(rid, "GET", p), p != "/", p != "/starred".

response(rid, 405, "text/plain; charset=utf-8", "method not allowed") :-
  request(rid, m, _), m != "GET", m != "POST".

// ---------- writing ----------

view valid(rid: int, t: str, u: str)
valid(rid, t, u) :-
  request(rid, "POST", "/add"), form(rid, "title", t), form(rid, "url", u),
  t != "", len(t) <= 100, ok_url(u).

next bookmark(rid, t, u, false) :- valid(rid, t, u), not bookmark(rid, _, _, _).
redirect(rid, "/") :- valid(rid, _, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid bookmark") :-
  request(rid, "POST", "/add"), not valid(rid, _, _).

// POST /star/ID and /delete/ID
view action(rid: int, a: str, id: int)
action(rid, a, id) :-
  request(rid, "POST", _), segment(rid, 0, a), segment(rid, 1, s), bookmark(id, _, _, _), s == show(id),
  not segment(rid, 2, _).

view acted(rid: int)
acted(rid) :- action(rid, "star", _).
acted(rid) :- action(rid, "delete", _).

redirect(rid, "/") :- acted(rid).
response(rid, 404, "text/plain; charset=utf-8", "not found") :-
  request(rid, "POST", p), p != "/add", not acted(rid).

view touched(id: int)
touched(id) :- action(_, "star", id).
touched(id) :- action(_, "delete", id).

next bookmark(id, t, u, s)  :- bookmark(id, t, u, s), not touched(id).
next bookmark(id, t, u, !s) :- bookmark(id, t, u, s), action(_, "star", id).
