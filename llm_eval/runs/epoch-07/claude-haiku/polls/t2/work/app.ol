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

state choice(id: int, pid: int, label: Label, votes: int)
key choice(id).
keep choice.
always choice(id, p, l, v) => v >= 0.

route GET "/" => home.
route POST "/polls" form(question: Question) => create_poll.
route GET "/poll/{id: int}" => show_poll.
route POST "/poll/{pid: str}/options" form(label: Label) => add_option.
route POST "/poll/{pid: int}/vote/{oid: int}" => cast_vote.

fn home_page(rs: list<(int, str)>) =
  "<!doctype html><title>polls</title><h1>polls</h1><ul>" ++ join(fold rs from nil<str> with (r, acc) => r.1 :: acc) ++ "</ul>"
  ++ '<form method="post" action="/polls"><input name="question"><button>create</button></form>'.

fn poll_page(id: int, q: str, rs: list<(int, str)>) =
  "<!doctype html><title>poll</title><h1>" ++ escape(q) ++ "</h1><ul>" ++ join(fold rs from nil<str> with (r, acc) => r.1 :: acc) ++ "</ul>"
  ++ '<form method="post" action="/poll/' ++ show(id) ++ '/options"><input name="label"><button>add</button></form>'.

// GET /
view listing(rid: int, rs: list<(int, str)>)
listing(rid, collect((id, '<li><a href="/poll/' ++ show(id) ++ '">' ++ escape(q.value) ++ "</a></li>"))) :- home(rid), poll(id, q).
response(rid, 200, "text/html; charset=utf-8", home_page(rs)) :- home(rid), listing(rid, rs).
response(rid, 200, "text/html; charset=utf-8", home_page(nil<(int, str)>)) :- home(rid), not listing(rid, _).

// POST /polls
add poll(rid, q) :- create_poll(rid, q).
redirect(rid, "/poll/" ++ show(rid)) :- create_poll(rid, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid poll") :- create_poll#bad(rid).

// GET /poll/ID
view poll_rows(rid: int, id: int, rs: list<(int, str)>)
poll_rows(rid, id, collect((oid, "<li>" ++ escape(l.value) ++ ": " ++ show(v) ++ ' votes <form method="post" action="/poll/' ++ show(id) ++ '/vote/' ++ show(oid) ++ '"><button>vote</button></form></li>'))) :- show_poll(rid, id), choice(oid, id, l, v).
response(rid, 200, "text/html; charset=utf-8", poll_page(id, q.value, rs)) :- show_poll(rid, id), poll(id, q), poll_rows(rid, id, rs).
response(rid, 200, "text/html; charset=utf-8", poll_page(id, q.value, nil<(int, str)>)) :- show_poll(rid, id), poll(id, q), not poll_rows(rid, id, _).
response(rid, 404, "text/plain; charset=utf-8", "no such poll") :- show_poll(rid, id), not poll(id, _).
response(rid, 404, "text/plain; charset=utf-8", "no such poll") :- show_poll#bad(rid).

// POST /poll/ID/options
view good_opt(rid: int, p: int)
good_opt(rid, p) :- add_option(rid, s, _), some(p) = int(s), poll(p, _).
view bad_opt(rid: int, p: int)
bad_opt(rid, p) :- add_option#bad(rid, s), some(p) = int(s), poll(p, _).

add choice(rid, p, label, 0) :- good_opt(rid, p), add_option(rid, _, label).
redirect(rid, "/poll/" ++ show(p)) :- good_opt(rid, p).
response(rid, 404, "text/plain; charset=utf-8", "no such poll") :- add_option(rid, _, _), not good_opt(rid, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid option") :- add_option#bad(rid, _), bad_opt(rid, _).
response(rid, 404, "text/plain; charset=utf-8", "no such poll") :- add_option#bad(rid, _), not bad_opt(rid, _).

// POST /poll/ID/vote/OID
update choice(oid, pid, l, v + 1) :- cast_vote(_, pid, oid), choice(oid, pid, l, v).
redirect(rid, "/poll/" ++ show(pid)) :- cast_vote(rid, pid, oid), choice(oid, pid, _, _).
response(rid, 404, "text/plain; charset=utf-8", "no such option") :- cast_vote(rid, pid, oid), not choice(oid, pid, _, _).
response(rid, 404, "text/plain; charset=utf-8", "no such option") :- cast_vote#bad(rid).

// anything else: 404, or 405 for a method no route uses
view odd_method(rid: int)
odd_method(rid) :- request(rid, m, _), m != "GET", m != "POST".
response(rid, 404, "text/plain; charset=utf-8", "not found") :- unrouted(rid), not odd_method(rid).
response(rid, 405, "text/plain; charset=utf-8", "method not allowed") :- unrouted(rid), odd_method(rid).
