// polls: a small polling web app.

input request(rid: int, method: str, path: str)
input segment(rid: int, pos: int, seg: str)
input form(rid: int, key: str, value: str)

state poll(id: int, question: str)
state option(id: int, poll: int, label: str, votes: int)

view poll_rows(rows: list<(int, str)>)
view page_links(rid: int, html: str)
view got_poll(rid: int, pid: int, q: str)
view opt_rows(pid: int, rows: list<(int, (int, (str, int)))>)
view page_opts(rid: int, pid: int, html: str)
view opt_shape(rid: int, s: str)
view opt_poll(rid: int, pid: int)
view vote_shape(rid: int, s: str, t: str)
view vote_ok(rid: int, pid: int, oid: int)
view voted(oid: int)

output response(rid: int, status: int, ctype: str, body: str)
output redirect(rid: int, location: str)

key poll(id).
key option(id).
key response(rid).
key redirect(rid).
answers request(rid) by response(rid), redirect(rid).

always poll(id, question) => question != "" && len(question) <= 200.
always option(id, p, label, votes) => label != "" && len(label) <= 50 && votes >= 0.

// view properties that expose the routing conditions to the key/answers checkers
always got_poll(rid, pid, q) => segment(rid, 0, "poll") && segment(rid, 1, _).
always opt_shape(rid, s) => segment(rid, 0, "poll") && segment(rid, 2, "options").
always opt_poll(rid, pid) => segment(rid, 0, "poll") && segment(rid, 2, "options").
always vote_shape(rid, s, t) => segment(rid, 0, "poll") && segment(rid, 2, "vote").
always vote_ok(rid, pid, oid) => segment(rid, 0, "poll") && segment(rid, 2, "vote").

// ---------------------------------------------------------------- GET /

poll_rows(collect((id, question))) :- poll(id, question).

page_links(rid, join(fold rows from nil<str> with (r, acc) => poll_link(r.0, r.1) :: acc))
  :- request(rid, "GET", "/"), poll_rows(rows).

fn poll_link(id: int, q: str) =
  "<li><a href=\"/poll/" ++ show(id) ++ "\">" ++ escape(q) ++ "</a></li>".

fn index_page(links: str) =
  """<!DOCTYPE html>
<html>
<head><meta charset="utf-8"><title>polls</title></head>
<body>
<h1>polls</h1>
<ul>
""" ++ links ++ """</ul>
<form method="post" action="/polls">
<input name="question" maxlength="200">
<button>new poll</button>
</form>
</body>
</html>""".

response(rid, 200, "text/html; charset=utf-8", index_page(links))
  :- request(rid, "GET", "/"), page_links(rid, links).
response(rid, 200, "text/html; charset=utf-8", index_page(""))
  :- request(rid, "GET", "/"), not page_links(rid, _).

// ------------------------------------------------------------- POST /polls

next poll(id, q) :- poll(id, q).
next poll(rid, q) :- request(rid, "POST", "/polls"), form(rid, "question", q), q != "", len(q) <= 200.
redirect(rid, "/poll/" ++ show(rid)) :- request(rid, "POST", "/polls"), form(rid, "question", q), q != "", len(q) <= 200.
response(rid, 400, "text/plain; charset=utf-8", "invalid poll")
  :- request(rid, "POST", "/polls"), not form(rid, "question", _).
response(rid, 400, "text/plain; charset=utf-8", "invalid poll")
  :- request(rid, "POST", "/polls"), form(rid, "question", q), q == "" || len(q) > 200.

// ------------------------------------------------------------ GET /poll/ID

got_poll(rid, pid, q) :- request(rid, "GET", p), p != "/", segment(rid, 0, "poll"), segment(rid, 1, s), poll(pid, q), s == show(pid), not segment(rid, 2, _).

opt_rows(pid, collect((pid, id, label, votes))) :- got_poll(rid, pid, _), option(id, pid, label, votes).

page_opts(rid, pid, join(fold rows from nil<str> with (r, acc) => opt_li(r.0, r.1.0, r.1.1.0, r.1.1.1) :: acc))
  :- got_poll(rid, pid, _), opt_rows(pid, rows).

fn opt_li(pid: int, oid: int, label: str, votes: int) =
  "<li>" ++ escape(label) ++ ": " ++ show(votes) ++ " votes <form method=\"post\" action=\"/poll/" ++ show(pid) ++ "/vote/" ++ show(oid) ++ "\"><button>vote</button></form></li>".

fn poll_page(pid: int, q: str, opts: str) =
  """<!DOCTYPE html>
<html>
<head><meta charset="utf-8"><title>poll</title></head>
<body>
<h1>""" ++ escape(q) ++ """</h1>
<ul>
""" ++ opts ++ """</ul>
<form method="post" action="/poll/""" ++ show(pid) ++ """/options">
<input name="label" maxlength="50">
<button>add option</button>
</form>
</body>
</html>""".

response(rid, 200, "text/html; charset=utf-8", poll_page(pid, q, opts))
  :- got_poll(rid, pid, q), not segment(rid, 2, _), page_opts(rid, pid, opts).
response(rid, 200, "text/html; charset=utf-8", poll_page(pid, q, ""))
  :- got_poll(rid, pid, q), not segment(rid, 2, _), not page_opts(rid, pid, _).
response(rid, 404, "text/plain; charset=utf-8", "not found")
  :- request(rid, "GET", p), p != "/", not segment(rid, 0, "poll").
response(rid, 404, "text/plain; charset=utf-8", "not found")
  :- request(rid, "GET", p), p != "/", segment(rid, 0, "poll"), not segment(rid, 1, _).
response(rid, 404, "text/plain; charset=utf-8", "no such poll")
  :- request(rid, "GET", p), p != "/", segment(rid, 0, "poll"), segment(rid, 1, _), not got_poll(rid, _, _).
response(rid, 404, "text/plain; charset=utf-8", "not found")
  :- request(rid, "GET", p), p != "/", got_poll(rid, _, _), segment(rid, 2, _).

// ----------------------------------------------- POST /poll/ID/options

opt_shape(rid, s) :- request(rid, "POST", p), p != "/polls", segment(rid, 0, "poll"), segment(rid, 1, s), segment(rid, 2, "options"), not segment(rid, 3, _).
opt_poll(rid, pid) :- opt_shape(rid, s), pid = int(s), poll(pid, _).

next option(rid, pid, l, 0) :- opt_poll(rid, pid), form(rid, "label", l), l != "", len(l) <= 50.
redirect(rid, "/poll/" ++ show(pid)) :- opt_poll(rid, pid), form(rid, "label", l), l != "", len(l) <= 50.
response(rid, 400, "text/plain; charset=utf-8", "invalid option")
  :- opt_poll(rid, pid), not form(rid, "label", _).
response(rid, 400, "text/plain; charset=utf-8", "invalid option")
  :- opt_poll(rid, pid), form(rid, "label", l), l == "" || len(l) > 50.
response(rid, 404, "text/plain; charset=utf-8", "no such poll")
  :- opt_shape(rid, s), not opt_poll(rid, _).

// ------------------------------------------------ POST /poll/ID/vote/OID

vote_shape(rid, s, t) :- request(rid, "POST", p), p != "/polls", segment(rid, 0, "poll"), segment(rid, 1, s), segment(rid, 2, "vote"), segment(rid, 3, t), not segment(rid, 4, _).
vote_ok(rid, pid, oid) :- vote_shape(rid, s, t), pid = int(s), oid = int(t), poll(pid, _), option(oid, pid, _, _).
voted(oid) :- vote_ok(_, _, oid).

next option(oid, p, l, votes + 1) :- voted(oid), option(oid, p, l, votes).
next option(oid, p, l, votes) :- option(oid, p, l, votes), not voted(oid).
redirect(rid, "/poll/" ++ show(pid)) :- vote_ok(rid, pid, oid).
response(rid, 404, "text/plain; charset=utf-8", "no such option")
  :- vote_shape(rid, s, t), not vote_ok(rid, _, _).

// ------------------------------------------------------------- catch-alls

response(rid, 404, "text/plain; charset=utf-8", "not found")
  :- request(rid, "POST", p), p != "/polls", not opt_shape(rid, _), not vote_shape(rid, _, _).
response(rid, 405, "text/plain; charset=utf-8", "method not allowed")
  :- request(rid, m, _), m != "GET", m != "POST".
