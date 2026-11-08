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

state opt(id: int, pid: int, label: Label, votes: int)
key opt(id).
keep opt.

always poll(id, q) => length(q.value) > 0 && length(q.value) <= 200.
always opt(id, pid, lb, v) => length(lb.value) > 0 && length(lb.value) <= 50 && v >= 0.

route GET "/" => home.
route POST "/polls" form(question: Question) => create_poll.
route GET "/poll/{id: int}" => poll_page.
route POST "/poll/{id: int}/options" form(label: Label) => add_option.
route POST "/poll/{id: int}/vote/{oid: int}" => vote.

fn items(rows: list<(int, str)>) = join(fold rows from nil<str> with (r, acc) => r.1 :: acc).

fn home_page(body: str) = "<!doctype html><title>polls</title><h1>polls</h1><ul>" ++ body ++ "</ul>"
  ++ '<form method="post" action="/polls"><input name="question"><button>create</button></form>'.

fn poll_html(pid: int, q: str, body: str) = "<!doctype html><title>poll</title><h1>" ++ escape(q) ++ "</h1><ul>" ++ body ++ "</ul>"
  ++ '<form method="post" action="/poll/' ++ show(pid) ++ '/options"><input name="label"><button>add option</button></form>'.

// GET /
view home_rows(rid: int, rows: list<(int, str)>)
home_rows(rid, collect((id, '<li><a href="/poll/' ++ show(id) ++ '">' ++ escape(q.value) ++ '</a></li>'))) :- home(rid), poll(id, q).
response(rid, 200, "text/html; charset=utf-8", home_page(items(rs))) :- home(rid), home_rows(rid, rs).
response(rid, 200, "text/html; charset=utf-8", home_page("")) :- home(rid), not home_rows(rid, _).

// POST /polls
add poll(rid, question) :- create_poll(rid, question).
redirect(rid, "/poll/" ++ show(rid)) :- create_poll(rid, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid poll") :- create_poll#bad(rid).

// GET /poll/ID
view poll_opts(rid: int, rows: list<(int, str)>)
poll_opts(rid, collect((oid, "<li>" ++ escape(lb.value) ++ ": " ++ show(v) ++ ' votes <form method="post" action="/poll/' ++ show(pid) ++ '/vote/' ++ show(oid) ++ '"><button>vote</button></form></li>'))) :- poll_page(rid, pid), opt(oid, pid, lb, v).
response(rid, 200, "text/html; charset=utf-8", poll_html(pid, q.value, items(rs))) :- poll_page(rid, pid), poll(pid, q), poll_opts(rid, rs).
response(rid, 200, "text/html; charset=utf-8", poll_html(pid, q.value, "")) :- poll_page(rid, pid), poll(pid, q), not poll_opts(rid, _).
response(rid, 404, "text/plain; charset=utf-8", "no such poll") :- poll_page(rid, pid), not poll(pid, _).
response(rid, 404, "text/plain; charset=utf-8", "no such poll") :- poll_page#bad(rid).

// POST /poll/ID/options
add opt(rid, pid, lb, 0) :- add_option(rid, pid, lb), poll(pid, _).
redirect(rid, "/poll/" ++ show(pid)) :- add_option(rid, pid, _), poll(pid, _).
response(rid, 404, "text/plain; charset=utf-8", "no such poll") :- add_option(rid, pid, _), not poll(pid, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid option") :- add_option#bad(rid).

// POST /poll/ID/vote/OID
update opt(oid, pid, lb, v + 1) :- vote(_, pid, oid), opt(oid, pid, lb, v).
redirect(rid, "/poll/" ++ show(pid)) :- vote(rid, pid, oid), opt(oid, pid, _, _).
response(rid, 404, "text/plain; charset=utf-8", "no such option") :- vote(rid, pid, oid), not opt(oid, pid, _, _).
response(rid, 404, "text/plain; charset=utf-8", "no such option") :- vote#bad(rid).

// Anything else: 404, or 405 for a method no route uses.
view odd_method(rid: int)
odd_method(rid) :- request(rid, m, _), m != "GET", m != "POST".
response(rid, 404, "text/plain; charset=utf-8", "not found") :- unrouted(rid), not odd_method(rid).
response(rid, 405, "text/plain; charset=utf-8", "method not allowed") :- unrouted(rid), odd_method(rid).
