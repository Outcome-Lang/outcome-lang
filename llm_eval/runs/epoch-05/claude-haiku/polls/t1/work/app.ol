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

state opt(id: int, pid: int, label: Label, votes: int)
key opt(id).
keep opt.
always opt(id, p, l, v) => v >= 0.
always opt(id, p, l, v) => length(l.value) > 0 && length(l.value) <= 50.

route GET "/" => home.
route POST "/polls" form(question: Question) => create_poll.
route GET "/poll/{id: int}" => show_poll.
route POST "/poll/{id: int}/options" form(label: Label) => add_option.
route POST "/poll/{id: int}/vote/{oid: int}" => vote.

fn items(rs: list<(int, str)>) = join(fold rs from nil<str> with (r, acc) => r.1 :: acc).

fn page(rs: list<(int, str)>) =
  "<!doctype html><title>polls</title><ul>" ++ items(rs) ++ "</ul>"
  ++ '<form method="post" action="/polls"><input name="question"><button>create</button></form>'.

fn poll_page(pid: int, q: str, rs: list<(int, str)>) =
  "<!doctype html><title>poll</title><h1>" ++ escape(q) ++ "</h1><ul>" ++ items(rs) ++ "</ul>"
  ++ '<form method="post" action="/poll/' ++ show(pid) ++ '/options"><input name="label"><button>add option</button></form>'
  ++ '<p><a href="/">all polls</a></p>'.

// GET /
view home_list(rid: int, rows: list<(int, str)>)
home_list(rid, collect((id, '<li><a href="/poll/' ++ show(id) ++ '">' ++ escape(q.value) ++ '</a></li>'))) :-
  home(rid), poll(id, q).
response(rid, 200, "text/html; charset=utf-8", page(rs)) :- home(rid), home_list(rid, rs).
response(rid, 200, "text/html; charset=utf-8", page(nil<(int, str)>)) :- home(rid), not home_list(rid, _).

// POST /polls
add poll(rid, q) :- create_poll(rid, q).
redirect(rid, "/poll/" ++ show(rid)) :- create_poll(rid, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid poll") :- create_poll#bad(rid).

// GET /poll/ID
view opts_of(rid: int, rows: list<(int, str)>)
opts_of(rid, collect((oid, '<li>' ++ escape(l.value) ++ ': ' ++ show(v) ++ ' votes <form method="post" action="/poll/' ++ show(pid) ++ '/vote/' ++ show(oid) ++ '"><button>vote</button></form></li>'))) :-
  show_poll(rid, pid), opt(oid, pid, l, v).
response(rid, 200, "text/html; charset=utf-8", poll_page(pid, q.value, rs)) :-
  show_poll(rid, pid), poll(pid, q), opts_of(rid, rs).
response(rid, 200, "text/html; charset=utf-8", poll_page(pid, q.value, nil<(int, str)>)) :-
  show_poll(rid, pid), poll(pid, q), not opts_of(rid, _).
response(rid, 404, "text/plain; charset=utf-8", "no such poll") :- show_poll(rid, pid), not poll(pid, _).
response(rid, 404, "text/plain; charset=utf-8", "not found") :- show_poll#bad(rid).

// POST /poll/ID/options
add opt(rid, pid, l, 0) :- add_option(rid, pid, l), poll(pid, _).
redirect(rid, "/poll/" ++ show(pid)) :- add_option(rid, pid, _), poll(pid, _).
response(rid, 404, "text/plain; charset=utf-8", "no such poll") :- add_option(rid, pid, _), not poll(pid, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid option") :- add_option#bad(rid).

// POST /poll/ID/vote/OID
update opt(oid, pid, l, v + 1) :- vote(_, pid, oid), opt(oid, pid, l, v).
redirect(rid, "/poll/" ++ show(pid)) :- vote(rid, pid, oid), opt(oid, pid, _, _).
response(rid, 404, "text/plain; charset=utf-8", "no such option") :- vote(rid, pid, oid), not opt(oid, pid, _, _).
response(rid, 404, "text/plain; charset=utf-8", "no such option") :- vote#bad(rid).

// anything else
view odd_method(rid: int)
odd_method(rid) :- request(rid, m, _), m != "GET", m != "POST".
response(rid, 404, "text/plain; charset=utf-8", "not found") :- unrouted(rid), not odd_method(rid).
response(rid, 405, "text/plain; charset=utf-8", "method not allowed") :- unrouted(rid), odd_method(rid).

