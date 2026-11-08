input  request(rid: int, method: str, path: str)
input  segment(rid: int, pos: int, seg: str)
input  form(rid: int, key: str, value: str)
output response(rid: int, status: int, ctype: str, body: str)
output redirect(rid: int, location: str)
key response(rid).

refine Question = str where length(value) > 0 && length(value) <= 200.
refine Label = str where length(value) > 0 && length(value) <= 50.

state poll(id: int, question: Question)
key poll(id).
keep poll.
always poll(id, q) => length(q.value) > 0 && length(q.value) <= 200.

state opt(id: int, poll: int, label: Label, votes: int)
key opt(id).
keep opt.
always opt(id, p, l, v) => v >= 0.

route GET "/" => home.
route POST "/polls" form(question: Question) => newpoll.
route GET "/poll/{id: int}" => openp.
route POST "/poll/{id: int}/options" form(label: Label) => addopt.
route POST "/poll/{id: int}/vote/{oid: int}" => vote.

fn home_page(rows: list<(int, str)>) =
  "<!doctype html><title>polls</title><h1>polls</h1><ul>" ++ join(fold rows from nil<str> with (r, acc) => r.1 :: acc) ++ "</ul>"
  ++ '<form method="post" action="/polls"><input name="question"><button>create</button></form>'.

fn poll_page(id: int, q: str, rows: list<(int, str)>) =
  "<!doctype html><title>poll</title><h1>" ++ escape(q) ++ "</h1><ul>" ++ join(fold rows from nil<str> with (r, acc) => r.1 :: acc) ++ "</ul>"
  ++ '<form method="post" action="/poll/' ++ show(id) ++ '/options"><input name="label"><button>add option</button></form>'.

// GET /
view polls_list(rid: int, rows: list<(int, str)>)
polls_list(rid, collect((id, '<li><a href="/poll/' ++ show(id) ++ '">' ++ escape(q.value) ++ '</a></li>'))) :-
  home(rid), poll(id, q).
response(rid, 200, "text/html; charset=utf-8", home_page(rs)) :- home(rid), polls_list(rid, rs).
response(rid, 200, "text/html; charset=utf-8", home_page(nil<(int, str)>)) :- home(rid), not polls_list(rid, _).

// POST /polls
add poll(rid, q) :- newpoll(rid, q).
redirect(rid, '/poll/' ++ show(rid)) :- newpoll(rid, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid poll") :- newpoll#bad(rid).

// GET /poll/ID
view option_rows(rid: int, rows: list<(int, str)>)
option_rows(rid, collect((oid, '<li>' ++ escape(l.value) ++ ': ' ++ show(v) ++ ' votes <form method="post" action="/poll/' ++ show(id) ++ '/vote/' ++ show(oid) ++ '"><button>vote</button></form></li>'))) :-
  openp(rid, id), opt(oid, id, l, v).
response(rid, 200, "text/html; charset=utf-8", poll_page(id, q.value, rs)) :- openp(rid, id), poll(id, q), option_rows(rid, rs).
response(rid, 200, "text/html; charset=utf-8", poll_page(id, q.value, nil<(int, str)>)) :- openp(rid, id), poll(id, q), not option_rows(rid, _).
response(rid, 404, "text/plain; charset=utf-8", "no such poll") :- openp(rid, id), not poll(id, _).
response(rid, 404, "text/plain; charset=utf-8", "no such poll") :- openp#bad(rid).

// POST /poll/ID/options
add opt(rid, id, label, 0) :- addopt(rid, id, label), poll(id, _).
redirect(rid, '/poll/' ++ show(id)) :- addopt(rid, id, _), poll(id, _).
response(rid, 404, "text/plain; charset=utf-8", "no such poll") :- addopt(rid, id, _), not poll(id, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid option") :- addopt#bad(rid).

// POST /poll/ID/vote/OID
update opt(oid, id, l, v + 1) :- vote(_, id, oid), opt(oid, id, l, v).
redirect(rid, '/poll/' ++ show(id)) :- vote(rid, id, oid), opt(oid, id, _, _).
response(rid, 404, "text/plain; charset=utf-8", "no such option") :- vote(rid, id, oid), not opt(oid, id, _, _).
response(rid, 404, "text/plain; charset=utf-8", "no such option") :- vote#bad(rid).

// Anything else: 404, or 405 for a method no route uses.
view odd_method(rid: int)
odd_method(rid) :- request(rid, m, _), m != "GET", m != "POST".
response(rid, 404, "text/plain; charset=utf-8", "not found") :- unrouted(rid), not odd_method(rid).
response(rid, 405, "text/plain; charset=utf-8", "method not allowed") :- unrouted(rid), odd_method(rid).
