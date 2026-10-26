input  request(rid: int, method: str, path: str)
input  segment(rid: int, pos: int, seg: str)
input  form(rid: int, key: str, value: str)
output response(rid: int, status: int, ctype: str, body: str)
output redirect(rid: int, location: str)
key response(rid).
key redirect(rid).

refine Question = str where length(value) > 0 && length(value) <= 200.
refine Label = str where length(value) > 0 && length(value) <= 50.

state poll(id: int, question: Question)
key poll(id).
keep poll.
always poll(id, q) => length(q.value) > 0 && length(q.value) <= 200.

state choice(id: int, poll: int, label: Label, votes: int)
key choice(id).
keep choice.
always choice(id, p, l, v) => length(l.value) > 0 && length(l.value) <= 50 && v >= 0.

route GET "/" => home.
route POST "/polls" form(question: Question) => create_poll.
route GET "/poll/{id: int}" => show_poll.
route POST "/poll/{id: int}/options" form(label: Label) => add_option.
route POST "/poll/{id: int}/vote/{oid: int}" => cast.

fn home_page(rs: list<(int, str)>) =
  '<!doctype html><title>polls</title><h1>polls</h1><ul>'
  ++ join(fold rs from nil<str> with (r, acc) => r.1 :: acc) ++ '</ul>'
  ++ '<form method="post" action="/polls"><input name="question"><button>create</button></form>'.

fn poll_page(id: int, q: str, rs: list<(int, str)>) =
  '<!doctype html><title>poll</title><h1>' ++ escape(q) ++ '</h1><ul>'
  ++ join(fold rs from nil<str> with (r, acc) => r.1 :: acc) ++ '</ul>'
  ++ '<form method="post" action="/poll/' ++ show(id) ++ '/options"><input name="label"><button>add option</button></form>'.

// GET /
view rows(rid: int, rows: list<(int, str)>)
rows(rid, collect((id, '<li><a href="/poll/' ++ show(id) ++ '">' ++ escape(q.value) ++ '</a></li>'))) :-
  home(rid), poll(id, q).
response(rid, 200, "text/html; charset=utf-8", home_page(rs)) :- home(rid), rows(rid, rs).
response(rid, 200, "text/html; charset=utf-8", home_page(nil<(int, str)>)) :- home(rid), not rows(rid, _).

// POST /polls
add poll(rid, q) :- create_poll(rid, q).
redirect(rid, "/poll/" ++ show(rid)) :- create_poll(rid, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid poll") :- create_poll#bad(rid).

// GET /poll/ID
view opts(rid: int, rows: list<(int, str)>)
opts(rid, collect((oid, '<li>' ++ escape(l.value) ++ ': ' ++ show(v) ++ ' votes <form method="post" action="/poll/'
  ++ show(p) ++ '/vote/' ++ show(oid) ++ '"><button>vote</button></form></li>'))) :-
  show_poll(rid, p), choice(oid, p, l, v).
response(rid, 200, "text/html; charset=utf-8", poll_page(p, q.value, rs)) :- show_poll(rid, p), poll(p, q), opts(rid, rs).
response(rid, 200, "text/html; charset=utf-8", poll_page(p, q.value, nil<(int, str)>)) :-
  show_poll(rid, p), poll(p, q), not opts(rid, _).
response(rid, 404, "text/plain; charset=utf-8", "no such poll") :- show_poll(rid, p), not poll(p, _).
response(rid, 404, "text/plain; charset=utf-8", "no such poll") :- show_poll#bad(rid).

// POST /poll/ID/options
add choice(rid, p, l, 0) :- add_option(rid, p, l), poll(p, _).
redirect(rid, "/poll/" ++ show(p)) :- add_option(rid, p, _), poll(p, _).
response(rid, 404, "text/plain; charset=utf-8", "no such poll") :- add_option(rid, p, _), not poll(p, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid option") :- add_option#bad(rid).

// POST /poll/ID/vote/OID
update choice(oid, p, l, v + 1) :- cast(_, p, oid), choice(oid, p, l, v).
redirect(rid, "/poll/" ++ show(p)) :- cast(rid, p, oid), choice(oid, p, _, _).
response(rid, 404, "text/plain; charset=utf-8", "no such option") :- cast(rid, p, oid), not choice(oid, p, _, _).
response(rid, 404, "text/plain; charset=utf-8", "no such option") :- cast#bad(rid).

// Other methods: 405. Any other request takes the default answer below.
view odd_method(rid: int)
odd_method(rid) :- request(rid, m, _), m != "GET", m != "POST".
response(rid, 405, "text/plain; charset=utf-8", "method not allowed") :- unrouted(rid), odd_method(rid).

response(rid, 404, "text/plain; charset=utf-8", "not found") :- unrouted(rid), not odd_method(rid).
