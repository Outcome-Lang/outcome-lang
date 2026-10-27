input  request(rid: int, method: str, path: str)
input  segment(rid: int, pos: int, seg: str)
input  form(rid: int, key: str, value: str)
output response(rid: int, status: int, ctype: str, body: str)
output redirect(rid: int, location: str)

refine Question = str where len(value) > 0 && len(value) <= 200.
refine Label = str where len(value) > 0 && len(value) <= 50.

state poll(id: int, question: Question)
state option(oid: int, pid: int, label: Label, votes: int)
key poll(id).
key option(oid).
key response(rid).
keep poll.
keep option.

always option(oid, pid, l, v) => v >= 0.

route GET "/" => home.
route POST "/polls" form(question: Question) => create.
route GET "/poll/{id: int}" => show_poll.
route POST "/poll/{id: int}/options" form(label: Label) => add_option.
route POST "/poll/{id: int}/vote/{oid: int}" => vote.

fn html(title: str, body: str) =
  "<!doctype html><html><head><meta charset=\"utf-8\"><title>" ++ title ++ "</title></head><body>"
  ++ body ++ "</body></html>".
fn lines(rs: list<(int, str)>) = join(fold rs from nil<str> with (r, acc) => r.1 :: acc).

// ---------- GET / ----------
view poll_rows(rid: int, rs: list<(int, str)>)
poll_rows(rid, collect((id, '<li><a href="/poll/' ++ show(id) ++ '">' ++ escape(q.value) ++ '</a></li>'))) :-
  home(rid), poll(id, q).
fn home_page(rs: list<(int, str)>) =
  html("polls", "<h1>polls</h1><ul>" ++ lines(rs) ++ "</ul>"
    ++ '<form method="post" action="/polls"><input name="question"><button>create</button></form>').
response(rid, 200, "text/html; charset=utf-8", home_page(rs)) :- home(rid), poll_rows(rid, rs).
response(rid, 200, "text/html; charset=utf-8", home_page(nil<(int, str)>)) :- home(rid), not poll_rows(rid, _).

// ---------- POST /polls ----------
add poll(rid, q) :- create(rid, q).
redirect(rid, "/poll/" ++ show(rid)) :- create(rid, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid poll") :- create#bad(rid).

// ---------- GET /poll/ID ----------
view option_rows(rid: int, rs: list<(int, str)>)
option_rows(rid, collect((oid, row))) :-
  show_poll(rid, pid), option(oid, pid, l, v),
  row = "<li>" ++ escape(l.value) ++ ": " ++ show(v) ++ ' votes <form method="post" action="/poll/'
    ++ show(pid) ++ "/vote/" ++ show(oid) ++ '"><button>vote</button></form></li>'.
fn poll_page(id: int, q: str, rs: list<(int, str)>) =
  html("poll", "<h1>" ++ escape(q) ++ "</h1><ul>" ++ lines(rs) ++ "</ul>"
    ++ '<form method="post" action="/poll/' ++ show(id) ++ '/options"><input name="label"><button>add</button></form>').
response(rid, 200, "text/html; charset=utf-8", poll_page(id, q.value, rs)) :- show_poll(rid, id), poll(id, q), option_rows(rid, rs).
response(rid, 200, "text/html; charset=utf-8", poll_page(id, q.value, nil<(int, str)>)) :- show_poll(rid, id), poll(id, q), not option_rows(rid, _).
response(rid, 404, "text/plain; charset=utf-8", "not found") :- show_poll(rid, id), not poll(id, _).
response(rid, 400, "text/plain; charset=utf-8", "bad request") :- show_poll#bad(rid).

// ---------- POST /poll/ID/options ----------
add option(rid, id, l, 0) :- add_option(rid, id, l), poll(id, _).
redirect(rid, "/poll/" ++ show(id)) :- add_option(rid, id, _), poll(id, _).
response(rid, 404, "text/plain; charset=utf-8", "not found") :- add_option(rid, id, _), not poll(id, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid option") :- add_option#bad(rid).

// ---------- POST /poll/ID/vote/OID ----------
update option(oid, id, l, v + 1) :- vote(rid, id, oid), option(oid, id, l, v).
redirect(rid, "/poll/" ++ show(id)) :- vote(rid, id, oid), option(oid, id, _, _).
response(rid, 404, "text/plain; charset=utf-8", "not found") :- vote(rid, id, oid), not option(oid, id, _, _).
response(rid, 404, "text/plain; charset=utf-8", "not found") :- vote#bad(rid).

// ---------- anything else ----------
view odd_method(rid: int)
odd_method(rid) :- request(rid, m, _), m != "GET", m != "POST".
response(rid, 404, "text/plain; charset=utf-8", "not found") :- unrouted(rid), not odd_method(rid).
response(rid, 405, "text/plain; charset=utf-8", "method not allowed") :- unrouted(rid), odd_method(rid).
