// A polls server.

input request(rid: int, method: str, path: str).
input segment(rid: int, pos: int, seg: str).
input form(rid: int, key: str, value: str).

output response(rid: int, status: int, ctype: str, body: str).
output redirect(rid: int, location: str).

state poll(id: int, question: str).
state choice(id: int, poll: int, label: str, votes: int).

key poll(id).
key choice(id).
keep poll.
keep choice.
key response(rid).
key redirect(rid).

always poll(id, q) => length(q) > 0 && length(q) <= 200.
always choice(id, p, l, v) => length(l) > 0 && length(l) <= 50 && v >= 0.

answers request(rid) by response(rid), redirect(rid)
  else response(rid, 404, "text/plain; charset=utf-8", "not found").

fn poll_row(id: int, q: str) =
  '<li><a href="/poll/' ++ show(id) ++ '">' ++ escape(q) ++ '</a></li>'.

fn home_page(rows: list<(int, str)>) =
  '<!doctype html><html><head><meta charset="utf-8"><title>Polls</title></head><body><h1>Polls</h1><ul>'
  ++ join((fold rows from nil<str> with (r, acc) => poll_row(r.0, r.1) :: acc))
  ++ '</ul><form method="post" action="/polls"><input name="question" maxlength="200"><button>Create poll</button></form></body></html>'.

fn choice_row(pid: int, oid: int, l: str, v: int) =
  '<li>' ++ escape(l) ++ ': ' ++ show(v) ++ ' votes <form method="post" action="/poll/' ++ show(pid) ++ '/vote/' ++ show(oid) ++ '"><button>vote</button></form></li>'.

fn poll_page(pid: int, q: str, rows: list<(int, str, int)>) =
  '<!doctype html><html><head><meta charset="utf-8"><title>' ++ escape(q) ++ '</title></head><body><h1>' ++ escape(q) ++ '</h1><ul>'
  ++ join((fold rows from nil<str> with (r, acc) => choice_row(pid, r.0, r.1.0, r.1.1) :: acc))
  ++ '</ul><form method="post" action="/poll/' ++ show(pid) ++ '/options"><input name="label" maxlength="50"><button>Add option</button></form></body></html>'.

// GET /
view polls_list(rid: int, rows: list<(int, str)>)
polls_list(rid, collect((id, q))) :- request(rid, "GET", _), not segment(rid, 0, _), poll(id, q).
response(rid, 200, "text/html; charset=utf-8", home_page(rows)) :-
  request(rid, "GET", _), not segment(rid, 0, _), polls_list(rid, rows).
response(rid, 200, "text/html; charset=utf-8", home_page(nil<(int, str)>)) :-
  request(rid, "GET", _), not segment(rid, 0, _), not polls_list(rid, _).

// POST /polls
add poll(rid, q) :-
  request(rid, "POST", _), segment(rid, 0, "polls"), not segment(rid, 1, _),
  form(rid, "question", q), length(q) > 0, length(q) <= 200.
redirect(rid, "/poll/" ++ show(rid)) :-
  request(rid, "POST", _), segment(rid, 0, "polls"), not segment(rid, 1, _),
  form(rid, "question", q), length(q) > 0, length(q) <= 200.
response(rid, 400, "text/plain; charset=utf-8", "invalid poll") :-
  request(rid, "POST", _), segment(rid, 0, "polls"), not segment(rid, 1, _),
  not form(rid, "question", _).
response(rid, 400, "text/plain; charset=utf-8", "invalid poll") :-
  request(rid, "POST", _), segment(rid, 0, "polls"), not segment(rid, 1, _),
  form(rid, "question", q), length(q) == 0.
response(rid, 400, "text/plain; charset=utf-8", "invalid poll") :-
  request(rid, "POST", _), segment(rid, 0, "polls"), not segment(rid, 1, _),
  form(rid, "question", q), length(q) > 200.

// GET /poll/ID
view poll_opts(rid: int, pid: int, rows: list<(int, str, int)>)
poll_opts(rid, pid, collect((oid, l, v))) :-
  request(rid, "GET", _), segment(rid, 0, "poll"), segment(rid, 1, ps), some(pid) = int(ps),
  not segment(rid, 2, _), choice(oid, pid, l, v).
response(rid, 200, "text/html; charset=utf-8", poll_page(pid, q, rows)) :-
  request(rid, "GET", _), segment(rid, 0, "poll"), segment(rid, 1, ps), some(pid) = int(ps),
  not segment(rid, 2, _), poll(pid, q), poll_opts(rid, pid, rows).
response(rid, 200, "text/html; charset=utf-8", poll_page(pid, q, nil<(int, str, int)>)) :-
  request(rid, "GET", _), segment(rid, 0, "poll"), segment(rid, 1, ps), some(pid) = int(ps),
  not segment(rid, 2, _), poll(pid, q), not poll_opts(rid, pid, _).

// POST /poll/ID/options
add choice(rid, pid, l, 0) :-
  request(rid, "POST", _), segment(rid, 0, "poll"), segment(rid, 1, ps), some(pid) = int(ps),
  segment(rid, 2, "options"), not segment(rid, 3, _),
  form(rid, "label", l), length(l) > 0, length(l) <= 50, poll(pid, _).
redirect(rid, "/poll/" ++ show(pid)) :-
  request(rid, "POST", _), segment(rid, 0, "poll"), segment(rid, 1, ps), some(pid) = int(ps),
  segment(rid, 2, "options"), not segment(rid, 3, _),
  form(rid, "label", l), length(l) > 0, length(l) <= 50, poll(pid, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid option") :-
  request(rid, "POST", _), segment(rid, 0, "poll"), segment(rid, 1, ps), some(pid) = int(ps),
  segment(rid, 2, "options"), not segment(rid, 3, _), not form(rid, "label", _).
response(rid, 400, "text/plain; charset=utf-8", "invalid option") :-
  request(rid, "POST", _), segment(rid, 0, "poll"), segment(rid, 1, ps), some(pid) = int(ps),
  segment(rid, 2, "options"), not segment(rid, 3, _),
  form(rid, "label", l), length(l) == 0.
response(rid, 400, "text/plain; charset=utf-8", "invalid option") :-
  request(rid, "POST", _), segment(rid, 0, "poll"), segment(rid, 1, ps), some(pid) = int(ps),
  segment(rid, 2, "options"), not segment(rid, 3, _),
  form(rid, "label", l), length(l) > 50.

// POST /poll/ID/vote/OID
update choice(oid, pid, l, v + 1) :-
  request(rid, "POST", _), segment(rid, 0, "poll"), segment(rid, 1, ps), some(pid) = int(ps),
  segment(rid, 2, "vote"), segment(rid, 3, os), some(oid) = int(os), not segment(rid, 4, _),
  choice(oid, pid, l, v).
redirect(rid, "/poll/" ++ show(pid)) :-
  request(rid, "POST", _), segment(rid, 0, "poll"), segment(rid, 1, ps), some(pid) = int(ps),
  segment(rid, 2, "vote"), segment(rid, 3, os), some(oid) = int(os), not segment(rid, 4, _),
  choice(oid, pid, _, _).

// Any other method
response(rid, 405, "text/plain; charset=utf-8", "method not allowed") :-
  request(rid, m, _), m != "GET", m != "POST".
