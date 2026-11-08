// A polls server.

input request(rid: int, method: str, path: str)
input segment(rid: int, pos: int, seg: str)
input form(rid: int, key: str, value: str)

output response(rid: int, status: int, ctype: str, body: html)
output redirect(rid: int, location: str)

state poll(id: int, question: str).
state opt(id: int, pid: int, label: str, votes: int).

key poll(id).
key opt(id).
key response(rid).
key redirect(rid).

keep poll.
keep opt.

always poll(id, q) => q != "" && len(q) <= 200.
always opt(id, pid, label, votes) => label != "" && len(label) <= 50 && votes >= 0.

fn home(rows: html) = '<!doctype html><html><head><meta charset="utf-8"><title>polls</title></head><body><h1>polls</h1><ul>' ++ rows ++ '</ul><form method="post" action="/polls"><input name="question" maxlength="200"><button>create poll</button></form></body></html>'.

fn poll_page(pid: int, q: str, rows: html) = '<!doctype html><html><head><meta charset="utf-8"><title>poll</title></head><body><h1>' ++ text(q) ++ '</h1><ul>' ++ rows ++ '</ul><form method="post" action="/poll/' ++ text(show(pid)) ++ '/options"><input name="label" maxlength="50"><button>add option</button></form><p><a href="/">all polls</a></p></body></html>'.

// GET /: the list of polls (each response rule states its request shape itself)
view poll_list(rid: int, ps: list<(int, str)>)
poll_list(rid, collect((id, q))) :- request(rid, "GET", _), not segment(rid, 0, _), poll(id, q).

response(rid, 200, "text/html; charset=utf-8", b) :- request(rid, "GET", _), not segment(rid, 0, _), poll_list(rid, ps), b = home(join((fold ps from nil<html> with (p, acc) => ('<li><a href="/poll/' ++ text(show(p.0)) ++ '">' ++ text(p.1) ++ '</a></li>') :: acc))).
response(rid, 200, "text/html; charset=utf-8", b) :- request(rid, "GET", _), not segment(rid, 0, _), not poll_list(rid, _), b = home(text("")).

// POST /polls
view poll_input(rid: int, q: str)
poll_input(rid, q) :- request(rid, "POST", _), segment(rid, 0, "polls"), not segment(rid, 1, _), form(rid, "question", q), q != "", len(q) <= 200.

add poll(rid, q) :- poll_input(rid, q).
redirect(rid, "/poll/" ++ show(rid)) :- request(rid, "POST", _), segment(rid, 0, "polls"), not segment(rid, 1, _), form(rid, "question", q), q != "", len(q) <= 200.
response(rid, 400, "text/plain; charset=utf-8", "invalid poll") :- request(rid, "POST", _), segment(rid, 0, "polls"), not segment(rid, 1, _), not poll_input(rid, _).

// GET /poll/ID
view poll_items(rid: int, items: list<(int, (str, int))>)
poll_items(rid, collect((oid, (label, votes)))) :- request(rid, "GET", _), segment(rid, 0, "poll"), segment(rid, 1, s), not segment(rid, 2, _), some(pid) = int(s), opt(oid, pid, label, votes).

response(rid, 200, "text/html; charset=utf-8", b) :- request(rid, "GET", _), segment(rid, 0, "poll"), segment(rid, 1, s), not segment(rid, 2, _), some(pid) = int(s), poll(pid, q), poll_items(rid, items), b = poll_page(pid, q, join((fold items from nil<html> with (it, acc) => ('<li>' ++ text(it.1.0) ++ ': ' ++ text(show(it.1.1)) ++ ' votes <form method="post" action="/poll/' ++ text(show(pid)) ++ '/vote/' ++ text(show(it.0)) ++ '"><button>vote</button></form></li>') :: acc))).
response(rid, 200, "text/html; charset=utf-8", b) :- request(rid, "GET", _), segment(rid, 0, "poll"), segment(rid, 1, s), not segment(rid, 2, _), some(pid) = int(s), poll(pid, q), not poll_items(rid, _), b = poll_page(pid, q, text("")).

// POST /poll/ID/options
view option_input(rid: int, pid: int, label: str)
option_input(rid, pid, l) :- request(rid, "POST", _), segment(rid, 0, "poll"), segment(rid, 1, s), segment(rid, 2, "options"), not segment(rid, 3, _), some(pid) = int(s), form(rid, "label", l), l != "", len(l) <= 50.

add opt(rid, pid, l, 0) :- option_input(rid, pid, l), poll(pid, _).
redirect(rid, "/poll/" ++ show(pid)) :- request(rid, "POST", _), segment(rid, 0, "poll"), segment(rid, 1, s), segment(rid, 2, "options"), not segment(rid, 3, _), some(pid) = int(s), form(rid, "label", l), l != "", len(l) <= 50, poll(pid, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid option") :- request(rid, "POST", _), segment(rid, 0, "poll"), segment(rid, 1, s), segment(rid, 2, "options"), not segment(rid, 3, _), some(pid) = int(s), poll(pid, _), not option_input(rid, pid, _).

// POST /poll/ID/vote/OID
view voted(rid: int, pid: int, oid: int)
voted(rid, pid, oid) :- request(rid, "POST", _), segment(rid, 0, "poll"), segment(rid, 1, s), segment(rid, 2, "vote"), segment(rid, 3, os), not segment(rid, 4, _), some(pid) = int(s), some(oid) = int(os), opt(oid, pid, _, _).

update opt(oid, pid, l, v + 1) :- voted(rid, pid, oid), opt(oid, pid, l, v).
redirect(rid, "/poll/" ++ show(pid)) :- request(rid, "POST", _), segment(rid, 0, "poll"), segment(rid, 1, s), segment(rid, 2, "vote"), segment(rid, 3, os), not segment(rid, 4, _), some(pid) = int(s), some(oid) = int(os), opt(oid, pid, _, _).

// other methods
response(rid, 405, "text/plain; charset=utf-8", "method not allowed") :- request(rid, m, _), m != "GET", m != "POST".

answers request(rid) by response(rid), redirect(rid)
  else response(rid, 404, "text/plain; charset=utf-8", "not found").
