input  request(rid: int, method: str, path: str)
input  segment(rid: int, pos: int, seg: str)
input  form(rid: int, key: str, value: str)
output response(rid: int, status: int, ctype: str, body: str)
output redirect(rid: int, location: str)
key response(rid).

refine Question = str where length(value) > 0 && length(value) <= 200.
refine Label = str where length(value) > 0 && length(value) <= 50.
refine Votes = int where value >= 0.

state poll(id: int, question: Question)
key poll(id).
keep poll.

state opt(id: int, pid: int, label: Label, votes: Votes)
key opt(id).
keep opt.

always poll(id, q) => length(q.value) > 0 && length(q.value) <= 200.
always opt(id, pid, l, v) => length(l.value) > 0 && length(l.value) <= 50 && v.value >= 0.

route GET "/" => home.
route POST "/polls" form(question: Question) => create_poll.
route GET "/poll/{pid: int}" => show_poll.
route POST "/poll/{pid: int}/options" form(label: Label) => add_opt.
route POST "/poll/{pid: int}/vote/{oid: int}" => vote.

fn page(rows: list<(int, str)>) =
  "<!doctype html><title>polls</title><ul>" ++ join(fold rows from nil<str> with (r, acc) => r.1 :: acc) ++ "</ul>"
  ++ '<form method="post" action="/polls"><input name="question"><button>create</button></form>'.

fn detail(pid: int, q: str, rows: list<(int, str)>) =
  "<!doctype html><title>poll</title><h1>" ++ escape(q) ++ "</h1><ul>"
  ++ join(fold rows from nil<str> with (r, acc) => r.1 :: acc) ++ "</ul>"
  ++ '<form method="post" action="/poll/' ++ show(pid) ++ '/options"><input name="label"><button>add option</button></form>'.

view polls_rows(rid: int, rows: list<(int, str)>)
polls_rows(rid, collect((id, '<li><a href="/poll/' ++ show(id) ++ '">' ++ escape(q.value) ++ '</a></li>'))) :- home(rid), poll(id, q).
response(rid, 200, "text/html; charset=utf-8", page(rs)) :- home(rid), polls_rows(rid, rs).
response(rid, 200, "text/html; charset=utf-8", page(nil<(int, str)>)) :- home(rid), not polls_rows(rid, _).

add poll(rid, q) :- create_poll(rid, q).
redirect(rid, '/poll/' ++ show(rid)) :- create_poll(rid, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid poll") :- create_poll#bad(rid).

view poll_opts(rid: int, rows: list<(int, str)>)
poll_opts(rid, collect((oid, '<li>' ++ escape(l.value) ++ ': ' ++ show(v.value) ++ ' votes <form method="post" action="/poll/' ++ show(pid) ++ '/vote/' ++ show(oid) ++ '"><button>vote</button></form></li>'))) :- show_poll(rid, pid), opt(oid, pid, l, v).
response(rid, 200, "text/html; charset=utf-8", detail(pid, q.value, rs)) :- show_poll(rid, pid), poll(pid, q), poll_opts(rid, rs).
response(rid, 200, "text/html; charset=utf-8", detail(pid, q.value, nil<(int, str)>)) :- show_poll(rid, pid), poll(pid, q), not poll_opts(rid, _).
response(rid, 404, "text/plain; charset=utf-8", "no such poll") :- show_poll(rid, pid), not poll(pid, _).
response(rid, 404, "text/plain; charset=utf-8", "no such poll") :- show_poll#bad(rid).

add opt(rid, pid, label, Votes(0)) :- add_opt(rid, pid, label), poll(pid, _).
redirect(rid, '/poll/' ++ show(pid)) :- add_opt(rid, pid, _), poll(pid, _).
response(rid, 404, "text/plain; charset=utf-8", "no such poll") :- add_opt(rid, pid, _), not poll(pid, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid option") :- add_opt#bad(rid).

update opt(oid, pid, l, Votes(v.value + 1)) :- vote(_, pid, oid), opt(oid, pid, l, v).
redirect(rid, '/poll/' ++ show(pid)) :- vote(rid, pid, oid), opt(oid, pid, _, _).
response(rid, 404, "text/plain; charset=utf-8", "no such option") :- vote(rid, pid, oid), not opt(oid, pid, _, _).
response(rid, 404, "text/plain; charset=utf-8", "no such option") :- vote#bad(rid).

view odd_method(rid: int)
odd_method(rid) :- request(rid, m, _), m != "GET", m != "POST".
response(rid, 404, "text/plain; charset=utf-8", "not found") :- unrouted(rid), not odd_method(rid).
response(rid, 405, "text/plain; charset=utf-8", "method not allowed") :- unrouted(rid), odd_method(rid).
