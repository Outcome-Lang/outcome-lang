input  request(rid: int, method: str, path: str)
input  segment(rid: int, pos: int, seg: str)
input  form(rid: int, key: str, value: str)
output response(rid: int, status: int, ctype: str, body: str)
output redirect(rid: int, location: str)

state poll(id: int, question: str)
state option(id: int, poll: int, label: str, votes: int)

view new_poll(rid: int, q: str)
view plist(rid: int, rows: list<(int, str)>)
view pg(rid: int, pid: int, q: str)
view olist(rid: int, rows: list<(int, (str, int))>)
view optpoll(rid: int, pid: int)
view newopt(rid: int, pid: int, label: str)
view vote(rid: int, pid: int, oid: int)

always poll(id, q) => q != "" && len(q) <= 200.
always option(id, p, l, v) => l != "" && len(l) <= 50 && v >= 0.
key poll(id).
key option(id).
key response(rid).
answers request(rid) by response(rid), redirect(rid).

fn page(body: str) = "<!doctype html><html><body>" ++ body ++ "</body></html>".

fn poll_rows(rows: list<(int, str)>) =
  join(fold rows from nil<str> with (r, acc) =>
    ("<li><a href=\"/poll/" ++ show(r.0) ++ "\">" ++ escape(r.1) ++ "</a></li>") :: acc).

fn home(rows: list<(int, str)>) =
  page("<h1>Polls</h1><ul>" ++ poll_rows(rows) ++ "</ul><form method=\"post\" action=\"/polls\"><input name=\"question\"><button>create</button></form>").

fn opt_rows(pid: int, rows: list<(int, (str, int))>) =
  join(fold rows from nil<str> with (r, acc) =>
    ("<li>" ++ escape(r.1.0) ++ ": " ++ show(r.1.1) ++ " votes <form method=\"post\" action=\"/poll/" ++ show(pid) ++ "/vote/" ++ show(r.0) ++ "\"><button>vote</button></form></li>") :: acc).

fn poll_page(pid: int, q: str, rows: list<(int, (str, int))>) =
  page("<h1>" ++ escape(q) ++ "</h1><ul>" ++ opt_rows(pid, rows) ++ "</ul><form method=\"post\" action=\"/poll/" ++ show(pid) ++ "/options\"><input name=\"label\"><button>add</button></form>").

// ---- views
new_poll(rid, q) :- request(rid, "POST", "/polls"), form(rid, "question", q), q != "", len(q) <= 200.

plist(rid, collect((id, q))) :- request(rid, "GET", "/"), poll(id, q).

pg(rid, pid, q) :- request(rid, "GET", _), segment(rid, 0, "poll"), segment(rid, 1, s), not segment(rid, 2, _), pid = int(s), poll(pid, q).

olist(rid, collect((oid, (l, v)))) :- pg(rid, pid, _), option(oid, pid, l, v).

optpoll(rid, pid) :- request(rid, "POST", _), segment(rid, 0, "poll"), segment(rid, 1, s), segment(rid, 2, "options"), not segment(rid, 3, _), pid = int(s), poll(pid, _).

newopt(rid, pid, l) :- optpoll(rid, pid), form(rid, "label", l), l != "", len(l) <= 50.

vote(rid, pid, oid) :- request(rid, "POST", _), segment(rid, 0, "poll"), segment(rid, 1, s), segment(rid, 2, "vote"), segment(rid, 3, o), not segment(rid, 4, _), pid = int(s), oid = int(o), option(oid, pid, _, _).

// ---- state
next poll(id, q) :- poll(id, q).
next poll(rid, q) :- new_poll(rid, q), not poll(rid, _).

next option(o, p, l, v) :- option(o, p, l, v), not vote(_, _, o).
next option(o, p, l, v + 1) :- vote(_, p, o), option(o, p, l, v).
next option(rid, p, l, 0) :- newopt(rid, p, l), not option(rid, _, _, _).

// ---- responses
response(rid, 200, "text/html; charset=utf-8", home(rows)) :- request(rid, "GET", "/"), plist(rid, rows).
response(rid, 200, "text/html; charset=utf-8", home(nil<(int, str)>)) :- request(rid, "GET", "/"), not plist(rid, _).

redirect(rid, "/poll/" ++ show(rid)) :- new_poll(rid, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid poll") :- request(rid, "POST", "/polls"), not new_poll(rid, _).

response(rid, 200, "text/html; charset=utf-8", poll_page(pid, q, rows)) :- request(rid, "GET", p), p != "/", pg(rid, pid, q), olist(rid, rows).
response(rid, 200, "text/html; charset=utf-8", poll_page(pid, q, nil<(int, (str, int))>)) :- request(rid, "GET", p), p != "/", pg(rid, pid, q), not olist(rid, _).

redirect(rid, "/poll/" ++ show(pid)) :- newopt(rid, pid, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid option") :- request(rid, "POST", p), p != "/polls", optpoll(rid, _), not newopt(rid, _, _).

redirect(rid, "/poll/" ++ show(pid)) :- vote(rid, pid, _).

response(rid, 404, "text/plain; charset=utf-8", "not found") :- request(rid, "GET", p), p != "/", not pg(rid, _, _).
response(rid, 404, "text/plain; charset=utf-8", "not found") :- request(rid, "POST", p), p != "/polls", not optpoll(rid, _), not vote(rid, _, _).
response(rid, 405, "text/plain; charset=utf-8", "method not allowed") :- request(rid, m, _), m != "GET", m != "POST".
