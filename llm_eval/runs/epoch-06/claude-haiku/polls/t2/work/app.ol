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

state option(id: int, pid: int, label: Label, votes: int)
key option(id).
keep option.
always option(id, p, l, v) => v >= 0.

route GET "/" => home.
route POST "/polls" form(question: Question) => newpoll.
route GET "/poll/{id: int}" => showpoll.
route POST "/poll/{id: str}/options" form(label: Label) => addopt.
route POST "/poll/{id: int}/vote/{oid: int}" => vote.

// GET /
view rows(rid: int, rows: list<(int, str)>)
rows(rid, collect((id, '<li><a href="/poll/' ++ show(id) ++ '">' ++ escape(q.value) ++ '</a></li>'))) :-
  home(rid), poll(id, q).

fn home_page(items: list<(int, str)>) =
  '<!doctype html><title>polls</title><h1>polls</h1><ul>' ++ join(fold items from nil<str> with (r, acc) => r.1 :: acc) ++ '</ul>'
  ++ '<form method="post" action="/polls"><input name="question"><button>create</button></form>'.

response(rid, 200, "text/html; charset=utf-8", home_page(rs)) :- home(rid), rows(rid, rs).
response(rid, 200, "text/html; charset=utf-8", home_page(nil<(int, str)>)) :- home(rid), not rows(rid, _).

// POST /polls
add poll(rid, q) :- newpoll(rid, q).
redirect(rid, "/poll/" ++ show(rid)) :- newpoll(rid, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid poll") :- newpoll#bad(rid).

// GET /poll/ID
view opts(pid: int, items: list<(int, str)>)
opts(pid, collect((oid, '<li>' ++ escape(l.value) ++ ': ' ++ show(v) ++ ' votes <form method="post" action="/poll/' ++ show(pid) ++ '/vote/' ++ show(oid) ++ '"><button>vote</button></form></li>'))) :-
  option(oid, pid, l, v).

fn poll_page(id: int, question: str, items: list<(int, str)>) =
  '<!doctype html><title>poll</title><h1>' ++ escape(question) ++ '</h1><ul>' ++ join(fold items from nil<str> with (r, acc) => r.1 :: acc) ++ '</ul>'
  ++ '<form method="post" action="/poll/' ++ show(id) ++ '/options"><input name="label"><button>add</button></form>'.

response(rid, 200, "text/html; charset=utf-8", poll_page(id, q.value, items)) :- showpoll(rid, id), poll(id, q), opts(id, items).
response(rid, 200, "text/html; charset=utf-8", poll_page(id, q.value, nil<(int, str)>)) :- showpoll(rid, id), poll(id, q), not opts(id, _).
response(rid, 404, "text/plain; charset=utf-8", "no such poll") :- showpoll(rid, id), not poll(id, _).
response(rid, 404, "text/plain; charset=utf-8", "no such poll") :- showpoll#bad(rid).

// POST /poll/ID/options
view pollok(rid: int)
pollok(rid) :- addopt(rid, ids, _), some(pid) = int(ids), poll(pid, _).
pollok(rid) :- addopt#bad(rid, ids), some(pid) = int(ids), poll(pid, _).

add option(rid, pid, label, 0) :- addopt(rid, ids, label), some(pid) = int(ids), poll(pid, _).
redirect(rid, "/poll/" ++ ids) :- addopt(rid, ids, _), pollok(rid).
response(rid, 404, "text/plain; charset=utf-8", "no such poll") :- addopt(rid, _, _), not pollok(rid).
response(rid, 400, "text/plain; charset=utf-8", "invalid option") :- addopt#bad(rid, _), pollok(rid).
response(rid, 404, "text/plain; charset=utf-8", "no such poll") :- addopt#bad(rid, _), not pollok(rid).

// POST /poll/ID/vote/OID
update option(oid, pid, l, v + 1) :- vote(_, pid, oid), option(oid, pid, l, v).
redirect(rid, "/poll/" ++ show(pid)) :- vote(rid, pid, oid), option(oid, pid, _, _).
response(rid, 404, "text/plain; charset=utf-8", "no such option") :- vote(rid, pid, oid), not option(oid, pid, _, _).
response(rid, 404, "text/plain; charset=utf-8", "no such option") :- vote#bad(rid).

// Anything else: 404, or 405 for a method no route uses.
view odd_method(rid: int)
odd_method(rid) :- request(rid, m, _), m != "GET", m != "POST".
response(rid, 404, "text/plain; charset=utf-8", "not found") :- unrouted(rid), not odd_method(rid).
response(rid, 405, "text/plain; charset=utf-8", "method not allowed") :- unrouted(rid), odd_method(rid).
