input  request(rid: int, method: str, path: str)
input  segment(rid: int, pos: int, seg: str)
input  form(rid: int, key: str, value: str)
output response(rid: int, status: int, ctype: str, body: str)
output redirect(rid: int, location: str)
key response(rid).

refine Question = str where length(value) > 0 && length(value) <= 200.
refine OptLabel = str where length(value) > 0 && length(value) <= 50.

state poll(id: int, question: Question)
key poll(id).
keep poll.

state choice(id: int, poll: int, label: OptLabel, votes: int)
key choice(id).
keep choice.
always choice(id, p, l, v) => v >= 0.

fn home_page(rs: list<(int, str)>) =
  "<!doctype html><title>polls</title><h1>polls</h1><ul>" ++ join(fold rs from nil<str> with (r, acc) => r.1 :: acc) ++ "</ul>"
  ++ '<form method="post" action="/polls"><input name="question"><button>create</button></form>'.

fn poll_page(q: Question, p: int, rs: list<(int, str)>) =
  "<!doctype html><title>poll</title><h1>" ++ escape(q.value) ++ "</h1><ul>" ++ join(fold rs from nil<str> with (r, acc) => r.1 :: acc) ++ "</ul>"
  ++ '<form method="post" action="/poll/' ++ show(p) ++ '/options"><input name="label"><button>add option</button></form>'.

route GET "/" => home.
route POST "/polls" form(question: Question) => create.
route GET "/poll/{id: int}" => view_poll.
route POST "/poll/{id: int}/options" form(label: OptLabel) => add_opt.
route POST "/poll/{id: int}/vote/{oid: int}" => vote.

view rows(rid: int, rs: list<(int, str)>)
rows(rid, collect((id, '<li><a href="/poll/' ++ show(id) ++ '">' ++ escape(q.value) ++ '</a></li>'))) :-
  home(rid), poll(id, q).
response(rid, 200, "text/html; charset=utf-8", home_page(rs)) :- home(rid), rows(rid, rs).
response(rid, 200, "text/html; charset=utf-8", home_page(nil<(int, str)>)) :- home(rid), not rows(rid, _).

add poll(rid, q) :- create(rid, q).
redirect(rid, "/poll/" ++ show(rid)) :- create(rid, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid poll") :- create#bad(rid).

view opts(rid: int, rs: list<(int, str)>)
opts(rid, collect((oid, "<li>" ++ escape(l.value) ++ ": " ++ show(v) ++ ' votes <form method="post" action="/poll/' ++ show(p) ++ '/vote/' ++ show(oid) ++ '"><button>vote</button></form></li>'))) :-
  view_poll(rid, p), choice(oid, p, l, v).
response(rid, 200, "text/html; charset=utf-8", poll_page(q, p, rs)) :- view_poll(rid, p), poll(p, q), opts(rid, rs).
response(rid, 200, "text/html; charset=utf-8", poll_page(q, p, nil<(int, str)>)) :- view_poll(rid, p), poll(p, q), not opts(rid, _).
response(rid, 404, "text/plain; charset=utf-8", "not found") :- view_poll(rid, p), not poll(p, _).
response(rid, 404, "text/plain; charset=utf-8", "not found") :- view_poll#bad(rid).

add choice(rid, p, lbl, 0) :- add_opt(rid, p, lbl), poll(p, _).
redirect(rid, "/poll/" ++ show(p)) :- add_opt(rid, p, _), poll(p, _).
response(rid, 404, "text/plain; charset=utf-8", "not found") :- add_opt(rid, p, _), not poll(p, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid option") :- add_opt#bad(rid).

update choice(oid, p, l, v + 1) :- vote(rid, p, oid), choice(oid, p, l, v).
redirect(rid, "/poll/" ++ show(p)) :- vote(rid, p, oid), choice(oid, p, _, _).
response(rid, 404, "text/plain; charset=utf-8", "not found") :- vote(rid, p, oid), not choice(oid, p, _, _).
response(rid, 404, "text/plain; charset=utf-8", "not found") :- vote#bad(rid).

view odd_method(rid: int)
odd_method(rid) :- request(rid, m, _), m != "GET", m != "POST".
response(rid, 404, "text/plain; charset=utf-8", "not found") :- unrouted(rid), not odd_method(rid).
response(rid, 405, "text/plain; charset=utf-8", "method not allowed") :- unrouted(rid), odd_method(rid).
