input  request(rid: int, method: str, path: str)
input  segment(rid: int, pos: int, seg: str)
input  form(rid: int, key: str, value: str)
output response(rid: int, status: int, ctype: str, body: str)
output redirect(rid: int, location: str)

state poll(id: int, question: str)
state option(oid: int, pid: int, label: str, votes: int)

key poll(id).
key option(oid).
key response(rid).
answers request(rid) by response(rid) || redirect(rid).

always poll(id, q) => q != "" && len(q) <= 200.
always option(oid, pid, l, v) => l != "" && len(l) <= 50 && v >= 0.

// Replies go through two views: a page or error (reply), or a redirect (go). Requests
// neither covers get a 404. Each rule names its route with request and segment facts,
// since a rule that reads a view sees only the view's columns.
view reply(rid: int, status: int, body: str)
key reply(rid).
view go(rid: int, location: str)
key go(rid).

fn ctype(status: int) = if status == 200 then "text/html; charset=utf-8" else "text/plain; charset=utf-8".
response(rid, s, ctype(s), b) :- reply(rid, s, b), not go(rid, _).
redirect(rid, l) :- go(rid, l).
response(rid, 404, "text/plain; charset=utf-8", "not found") :- request(rid, _, _), not reply(rid, _, _), not go(rid, _).

reply(rid, 405, "method not allowed") :- request(rid, m, _), m != "GET", m != "POST".

fn html(title: str, body: str) =
  "<!doctype html><html><head><meta charset=\"utf-8\"><title>" ++ title ++ "</title></head><body>"
  ++ body ++ "</body></html>".

fn lines(rs: list<(int, str)>) = join(fold rs from nil<str> with (r, acc) => r.1 :: acc).

// ---------- GET / ----------

view poll_rows(rid: int, rs: list<(int, str)>)
poll_rows(rid, collect((id, "<li><a href=\"/poll/" ++ show(id) ++ "\">" ++ escape(q) ++ "</a></li>"))) :-
  request(rid, "GET", _), not segment(rid, 0, _), poll(id, q).

fn home(rs: list<(int, str)>) =
  html("polls", "<h1>polls</h1><ul>" ++ lines(rs) ++ "</ul>"
    ++ "<form method=\"post\" action=\"/polls\"><input name=\"question\"><button>create</button></form>").

reply(rid, 200, home(rs)) :- request(rid, "GET", _), not segment(rid, 0, _), poll_rows(rid, rs).
reply(rid, 200, home(nil<(int, str)>)) :- request(rid, "GET", _), not segment(rid, 0, _), not poll_rows(rid, _).

// ---------- GET /poll/ID ----------

view option_rows(rid: int, rs: list<(int, str)>)
option_rows(rid, collect((oid, row))) :-
  request(rid, "GET", _), segment(rid, 0, "poll"), segment(rid, 1, s), not segment(rid, 2, _),
  some(pid) = int(s), option(oid, pid, l, v),
  row = "<li>" ++ escape(l) ++ ": " ++ show(v) ++ " votes <form method=\"post\" action=\"/poll/"
    ++ show(pid) ++ "/vote/" ++ show(oid) ++ "\"><button>vote</button></form></li>".

fn poll_page(id: int, q: str, rs: list<(int, str)>) =
  html("poll", "<h1>" ++ escape(q) ++ "</h1><ul>" ++ lines(rs) ++ "</ul>"
    ++ "<form method=\"post\" action=\"/poll/" ++ show(id) ++ "/options\"><input name=\"label\"><button>add</button></form>").

reply(rid, 200, poll_page(id, q, rs)) :-
  request(rid, "GET", _), segment(rid, 0, "poll"), segment(rid, 1, s), not segment(rid, 2, _),
  some(id) = int(s), poll(id, q), option_rows(rid, rs).
reply(rid, 200, poll_page(id, q, nil<(int, str)>)) :-
  request(rid, "GET", _), segment(rid, 0, "poll"), segment(rid, 1, s), not segment(rid, 2, _),
  some(id) = int(s), poll(id, q), not option_rows(rid, _).

// ---------- POST /polls ----------

view new_poll(rid: int, q: str)
new_poll(rid, q) :-
  request(rid, "POST", _), segment(rid, 0, "polls"), not segment(rid, 1, _),
  form(rid, "question", q), q != "", len(q) <= 200.

next poll(rid, q) :- new_poll(rid, q), not poll(rid, _).
next poll(id, q) :- poll(id, q).
go(rid, "/poll/" ++ show(rid)) :-
  request(rid, "POST", _), segment(rid, 0, "polls"), not segment(rid, 1, _), new_poll(rid, _).
reply(rid, 400, "invalid poll") :-
  request(rid, "POST", _), segment(rid, 0, "polls"), not segment(rid, 1, _), not new_poll(rid, _).

// ---------- POST /poll/ID/options ----------

view new_option(rid: int, pid: int, l: str)
new_option(rid, pid, l) :-
  request(rid, "POST", _), segment(rid, 0, "poll"), segment(rid, 1, s), segment(rid, 2, "options"),
  not segment(rid, 3, _), some(pid) = int(s), poll(pid, _), form(rid, "label", l), l != "", len(l) <= 50.

next option(rid, pid, l, 0) :- new_option(rid, pid, l), not option(rid, _, _, _).
go(rid, "/poll/" ++ s) :-
  request(rid, "POST", _), segment(rid, 0, "poll"), segment(rid, 1, s), segment(rid, 2, "options"),
  not segment(rid, 3, _), new_option(rid, _, _).
reply(rid, 400, "invalid option") :-
  request(rid, "POST", _), segment(rid, 0, "poll"), segment(rid, 1, s), segment(rid, 2, "options"),
  not segment(rid, 3, _), some(pid) = int(s), poll(pid, _), not new_option(rid, _, _).

// ---------- POST /poll/ID/vote/OID ----------

view vote(pid: int, oid: int)
vote(pid, oid) :-
  request(rid, "POST", _), segment(rid, 0, "poll"), segment(rid, 1, s), segment(rid, 2, "vote"),
  segment(rid, 3, o), not segment(rid, 4, _), some(pid) = int(s), some(oid) = int(o), option(oid, pid, _, _).

next option(oid, pid, l, v + 1) :- option(oid, pid, l, v), vote(pid, oid).
next option(oid, pid, l, v) :- option(oid, pid, l, v), not vote(_, oid).
go(rid, "/poll/" ++ s) :-
  request(rid, "POST", _), segment(rid, 0, "poll"), segment(rid, 1, s), segment(rid, 2, "vote"),
  segment(rid, 3, o), not segment(rid, 4, _), some(pid) = int(s), some(oid) = int(o), option(oid, pid, _, _).
