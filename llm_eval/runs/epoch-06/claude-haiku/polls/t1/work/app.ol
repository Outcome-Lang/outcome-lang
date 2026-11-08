// A polls server.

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

state choice(id: int, pid: int, label: Label, votes: int)
key choice(id).
keep choice.

always choice(id, pid, l, v) => v >= 0.

route GET "/" => home.
route POST "/polls" form(question: Question) => create.
route GET "/poll/{id: int}" => showpoll.
route POST "/poll/{id: int}/options" form(label: Label) => addopt.
route POST "/poll/{id: int}/vote/{oid: int}" => vote.

fn items_html(rows: list<(int, str)>) = join(fold rows from nil<str> with (r, acc) => r.1 :: acc).

fn page(body: str) = "<!doctype html><title>polls</title>" ++ body.

// GET /
view listing(rid: int, rows: list<(int, str)>)
listing(rid, collect((id, '<li><a href="/poll/' ++ show(id) ++ '">' ++ escape(q.value) ++ '</a></li>'))) :- home(rid), poll(id, q).
response(rid, 200, "text/html; charset=utf-8", page("<h1>polls</h1><ul>" ++ items_html(rs) ++ "</ul>" ++ '<form method="post" action="/polls"><input name="question"><button>create</button></form>')) :- home(rid), listing(rid, rs).
response(rid, 200, "text/html; charset=utf-8", page("<h1>polls</h1><ul></ul>" ++ '<form method="post" action="/polls"><input name="question"><button>create</button></form>')) :- home(rid), not listing(rid, _).

// POST /polls
add poll(rid, q) :- create(rid, q).
redirect(rid, "/poll/" ++ show(rid)) :- create(rid, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid poll") :- create#bad(rid).

// GET /poll/ID
view opts(rid: int, rows: list<(int, str)>)
opts(rid, collect((oid, "<li>" ++ escape(l.value) ++ ": " ++ show(v) ++ " votes " ++ '<form method="post" action="/poll/' ++ show(pid) ++ '/vote/' ++ show(oid) ++ '"><button>vote</button></form></li>'))) :- showpoll(rid, pid), choice(oid, pid, l, v).
response(rid, 200, "text/html; charset=utf-8", page("<h1>" ++ escape(q.value) ++ "</h1><ul>" ++ items_html(rs) ++ "</ul>" ++ '<form method="post" action="/poll/' ++ show(pid) ++ '/options"><input name="label"><button>add option</button></form>')) :- showpoll(rid, pid), poll(pid, q), opts(rid, rs).
response(rid, 200, "text/html; charset=utf-8", page("<h1>" ++ escape(q.value) ++ "</h1><ul></ul>" ++ '<form method="post" action="/poll/' ++ show(pid) ++ '/options"><input name="label"><button>add option</button></form>')) :- showpoll(rid, pid), poll(pid, q), not opts(rid, _).
response(rid, 404, "text/plain; charset=utf-8", "no such poll") :- showpoll(rid, pid), not poll(pid, _).
response(rid, 404, "text/plain; charset=utf-8", "no such poll") :- showpoll#bad(rid).

// POST /poll/ID/options
add choice(rid, id, label, 0) :- addopt(rid, id, label), poll(id, _).
redirect(rid, "/poll/" ++ show(id)) :- addopt(rid, id, _), poll(id, _).
response(rid, 404, "text/plain; charset=utf-8", "no such poll") :- addopt(rid, id, _), not poll(id, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid option") :- addopt#bad(rid).

// POST /poll/ID/vote/OID
update choice(oid, pid, l, v + 1) :- vote(_, pid, oid), choice(oid, pid, l, v).
redirect(rid, "/poll/" ++ show(pid)) :- vote(rid, pid, oid), choice(oid, pid, _, _).
response(rid, 404, "text/plain; charset=utf-8", "no such option") :- vote(rid, pid, oid), not choice(oid, pid, _, _).
response(rid, 404, "text/plain; charset=utf-8", "no such option") :- vote#bad(rid).

// Anything else: 404, or 405 for a method no route uses.
view odd_method(rid: int)
odd_method(rid) :- request(rid, m, _), m != "GET", m != "POST".
response(rid, 404, "text/plain; charset=utf-8", "not found") :- unrouted(rid), not odd_method(rid).
response(rid, 405, "text/plain; charset=utf-8", "method not allowed") :- unrouted(rid), odd_method(rid).
