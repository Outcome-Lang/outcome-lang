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

state choice(id: int, pid: int, label: Label, votes: int)
key choice(id).
keep choice.
always choice(id, p, l, v) => length(l.value) > 0 && length(l.value) <= 50 && v >= 0.

route GET "/" => home.
route POST "/polls" form(question: Question) => new_poll.
route GET "/poll/{id: int}" => poll_page.
route POST "/poll/{id: int}/options" form(label: Label) => add_option.
route POST "/poll/{id: int}/vote/{oid: int}" => vote.

fn home_page(rows: list<(int, str)>) =
  "<!doctype html><title>polls</title><h1>polls</h1><ul>" ++ join(fold rows from nil<str> with (r, acc) => r.1 :: acc) ++ "</ul>"
  ++ '<form method="post" action="/polls"><input name="question"><button>create</button></form>'.

view polls_rows(rid: int, rows: list<(int, str)>)
polls_rows(rid, collect((id, '<li><a href="/poll/' ++ show(id) ++ '">' ++ escape(q.value) ++ "</a></li>"))) :-
  home(rid), poll(id, q).
response(rid, 200, "text/html; charset=utf-8", home_page(rs)) :- home(rid), polls_rows(rid, rs).
response(rid, 200, "text/html; charset=utf-8", home_page(nil<(int, str)>)) :- home(rid), not polls_rows(rid, _).

add poll(rid, q) :- new_poll(rid, q).
redirect(rid, "/poll/" ++ show(rid)) :- new_poll(rid, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid poll") :- new_poll#bad(rid).

fn poll_html(question: str, rows: list<(int, str)>, pid: int) =
  "<!doctype html><title>poll</title><h1>" ++ escape(question) ++ "</h1><ul>" ++ join(fold rows from nil<str> with (r, acc) => r.1 :: acc) ++ "</ul>"
  ++ '<form method="post" action="/poll/' ++ show(pid) ++ '/options"><input name="label"><button>add option</button></form>'.

view option_rows(rid: int, rows: list<(int, str)>)
option_rows(rid, collect((oid, "<li>" ++ escape(l.value) ++ ": " ++ show(v) ++ ' votes <form method="post" action="/poll/' ++ show(pid) ++ '/vote/' ++ show(oid) ++ '"><button>vote</button></form></li>'))) :-
  poll_page(rid, pid), choice(oid, pid, l, v).
response(rid, 200, "text/html; charset=utf-8", poll_html(q.value, rs, pid)) :- poll_page(rid, pid), poll(pid, q), option_rows(rid, rs).
response(rid, 200, "text/html; charset=utf-8", poll_html(q.value, nil<(int, str)>, pid)) :- poll_page(rid, pid), poll(pid, q), not option_rows(rid, _).
response(rid, 404, "text/plain; charset=utf-8", "no such poll") :- poll_page(rid, pid), not poll(pid, _).
response(rid, 404, "text/plain; charset=utf-8", "no such poll") :- poll_page#bad(rid).

add choice(rid, pid, label, 0) :- add_option(rid, pid, label), poll(pid, _).
redirect(rid, "/poll/" ++ show(pid)) :- add_option(rid, pid, _), poll(pid, _).
response(rid, 404, "text/plain; charset=utf-8", "no such poll") :- add_option(rid, pid, _), not poll(pid, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid option") :- add_option#bad(rid).

update choice(oid, pid, l, v + 1) :- vote(_, pid, oid), choice(oid, pid, l, v).
redirect(rid, "/poll/" ++ show(pid)) :- vote(rid, pid, oid), choice(oid, pid, _, _).
response(rid, 404, "text/plain; charset=utf-8", "no such option") :- vote(rid, pid, oid), not choice(oid, pid, _, _).
response(rid, 404, "text/plain; charset=utf-8", "no such option") :- vote#bad(rid).

view odd_method(rid: int)
odd_method(rid) :- request(rid, m, _), m != "GET", m != "POST".
response(rid, 404, "text/plain; charset=utf-8", "not found") :- unrouted(rid), not odd_method(rid).
response(rid, 405, "text/plain; charset=utf-8", "method not allowed") :- unrouted(rid), odd_method(rid).

