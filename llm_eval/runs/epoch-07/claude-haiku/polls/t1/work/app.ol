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

always opt(id, pid, label, votes) => votes >= 0.

route GET "/" => home.
route POST "/polls" form(question: Question) => create.
route GET "/poll/{id: int}" => poll_page.
route POST "/poll/{p: str}/options" form(label: Label) => addopt.
route POST "/poll/{id: int}/vote/{oid: int}" => vote.

fn list_html(rows: list<(int, str)>) = join(fold rows from nil<str> with (r, acc) => r.1 :: acc).

fn index_page(rows: list<(int, str)>) =
  "<!doctype html><title>polls</title><ul>" ++ list_html(rows) ++ "</ul>"
  ++ '<form method="post" action="/polls"><input name="question"><button>create</button></form>'.

fn poll_page_html(id: int, q: str, rows: list<(int, str)>) =
  "<!doctype html><title>poll</title><h1>" ++ escape(q) ++ "</h1><ul>" ++ list_html(rows) ++ "</ul>"
  ++ '<form method="post" action="/poll/' ++ show(id) ++ '/options"><input name="label"><button>add option</button></form>'.

// GET /
view rows(rid: int, rows: list<(int, str)>)
rows(rid, collect((id, '<li><a href="/poll/' ++ show(id) ++ '">' ++ escape(q.value) ++ "</a></li>"))) :-
  home(rid), poll(id, q).
response(rid, 200, "text/html; charset=utf-8", index_page(rs)) :- home(rid), rows(rid, rs).
response(rid, 200, "text/html; charset=utf-8", index_page(nil<(int, str)>)) :- home(rid), not rows(rid, _).

// POST /polls
add poll(rid, question) :- create(rid, question).
redirect(rid, "/poll/" ++ show(rid)) :- create(rid, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid poll") :- create#bad(rid).

// GET /poll/ID
view pitems(rid: int, rows: list<(int, str)>)
pitems(rid, collect((oid, "<li>" ++ escape(l.value) ++ ": " ++ show(v) ++ ' votes <form method="post" action="/poll/' ++ show(id) ++ '/vote/' ++ show(oid) ++ '"><button>vote</button></form></li>'))) :-
  poll_page(rid, id), opt(oid, id, l, v).
response(rid, 200, "text/html; charset=utf-8", poll_page_html(id, q.value, rs)) :- poll_page(rid, id), poll(id, q), pitems(rid, rs).
response(rid, 200, "text/html; charset=utf-8", poll_page_html(id, q.value, nil<(int, str)>)) :- poll_page(rid, id), poll(id, q), not pitems(rid, _).
response(rid, 404, "text/plain; charset=utf-8", "no such poll") :- poll_page(rid, id), not poll(id, _).
response(rid, 404, "text/plain; charset=utf-8", "not found") :- poll_page#bad(rid).

// POST /poll/ID/options (the path is read as text, then as an id)
view addopt_ok(rid: int, id: int)
addopt_ok(rid, id) :- addopt(rid, p, _), some(id) = int(p), poll(id, _).
add opt(rid, id, label, 0) :- addopt(rid, _, label), addopt_ok(rid, id).
redirect(rid, "/poll/" ++ show(id)) :- addopt_ok(rid, id).
response(rid, 404, "text/plain; charset=utf-8", "no such poll") :- addopt(rid, _, _), not addopt_ok(rid, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid option") :- addopt#bad(rid, _).

// POST /poll/ID/vote/OID
update opt(oid, id, l, v + 1) :- vote(_, id, oid), opt(oid, id, l, v).
redirect(rid, "/poll/" ++ show(id)) :- vote(rid, id, oid), opt(oid, id, _, _).
response(rid, 404, "text/plain; charset=utf-8", "no such option") :- vote(rid, id, oid), not opt(oid, id, _, _).
response(rid, 404, "text/plain; charset=utf-8", "not found") :- vote#bad(rid).

// Anything else: 404, or 405 for a method no route uses.
view odd_method(rid: int)
odd_method(rid) :- request(rid, m, _), m != "GET", m != "POST".
response(rid, 404, "text/plain; charset=utf-8", "not found") :- unrouted(rid), not odd_method(rid).
response(rid, 405, "text/plain; charset=utf-8", "method not allowed") :- unrouted(rid), odd_method(rid).
