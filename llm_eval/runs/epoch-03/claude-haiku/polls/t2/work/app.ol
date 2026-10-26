input request(rid: int, method: str, path: str)
input segment(rid: int, pos: int, seg: str)
input form(rid: int, key: str, value: str)

output response(rid: int, status: int, ctype: str, body: html)
output redirect(rid: int, location: str)

state poll(id: int, question: str)
state opt(id: int, poll: int, label: str, votes: int)

key poll(id).
key opt(id).
key response(rid).
key redirect(rid).

always poll(id, q) => q != "" && length(q) <= 200.
always opt(id, p, l, v) => l != "" && length(l) <= 50 && v >= 0.

answers request(rid) by response(rid), redirect(rid)
  else response(rid, 404, "text/plain; charset=utf-8", "not found").

fn home_page(rows: list<(int, str)>) =
  raw('<!doctype html><title>polls</title><h1>polls</h1><ul>')
  ++ (fold rows from raw("") with (r, acc) => raw('<li><a href="/poll/' ++ show(r.0) ++ '">') ++ text(r.1) ++ raw('</a></li>') ++ acc)
  ++ raw('</ul><form method="post" action="/polls"><input name="question" maxlength="200"><button>create poll</button></form>').

fn poll_html(pid: int, q: str, rows: list<(int, str, int)>) =
  raw('<!doctype html><title>poll</title><h1>') ++ text(q) ++ raw('</h1><ul>')
  ++ (fold rows from raw("") with (r, acc) => raw('<li>') ++ text(r.1.0) ++ raw(': ' ++ show(r.1.1) ++ ' votes <form method="post" action="/poll/' ++ show(pid) ++ '/vote/' ++ show(r.0) ++ '"><button>vote</button></form></li>') ++ acc)
  ++ raw('</ul><form method="post" action="/poll/' ++ show(pid) ++ '/options"><input name="label" maxlength="50"><button>add option</button></form>').

view new_poll(rid: int, q: str)
new_poll(rid, q) :- request(rid, "POST", "/polls"), form(rid, "question", q), q != "", length(q) <= 200.

view opt_path(rid: int, pid: int)
opt_path(rid, pid) :- request(rid, "POST", p), p != "/polls", segment(rid, 0, "poll"), segment(rid, 1, ps),
  segment(rid, 2, "options"), not segment(rid, 3, _), some(pid) = int(ps).

view good_label(rid: int, l: str)
good_label(rid, l) :- form(rid, "label", l), l != "", length(l) <= 50.

view vote_req(rid: int, pid: int, oid: int)
vote_req(rid, pid, oid) :- request(rid, "POST", p), p != "/polls", segment(rid, 0, "poll"), segment(rid, 1, ps),
  segment(rid, 2, "vote"), segment(rid, 3, os), not segment(rid, 4, _), some(pid) = int(ps), some(oid) = int(os).

view home(rid: int, rows: list<(int, str)>)
home(rid, collect((id, q))) :- request(rid, "GET", "/"), poll(id, q).

view poll_page(rid: int, pid: int)
poll_page(rid, pid) :- request(rid, "GET", _), segment(rid, 0, "poll"), segment(rid, 1, ps),
  not segment(rid, 2, _), some(pid) = int(ps).

view poll_opts(rid: int, pid: int, rows: list<(int, str, int)>)
poll_opts(rid, pid, collect((oid, l, v))) :- poll_page(rid, pid), opt(oid, pid, l, v).

add poll(rid, q) :- new_poll(rid, q).
add opt(rid, pid, l, 0) :- opt_path(rid, pid), poll(pid, _), good_label(rid, l).
update opt(oid, p, l, v + 1) :- vote_req(rid, pid, oid), opt(oid, p, l, v), p == pid.
keep poll.
keep opt.

redirect(rid, "/poll/" ++ show(rid)) :- new_poll(rid, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid poll") :- request(rid, "POST", "/polls"), not new_poll(rid, _).

response(rid, 200, "text/html; charset=utf-8", home_page(rows)) :- home(rid, rows), request(rid, "GET", "/").
response(rid, 200, "text/html; charset=utf-8", home_page(nil<(int, str)>)) :- request(rid, "GET", "/"), not home(rid, _).

response(rid, 200, "text/html; charset=utf-8", poll_html(pid, q, rows)) :- poll_page(rid, pid), poll_opts(rid, pid, rows), poll(pid, q), request(rid, "GET", p), p != "/".
response(rid, 200, "text/html; charset=utf-8", poll_html(pid, q, nil<(int, str, int)>)) :- poll_page(rid, pid), poll(pid, q), not poll_opts(rid, pid, _), request(rid, "GET", p), p != "/".

redirect(rid, "/poll/" ++ show(pid)) :- opt_path(rid, pid), poll(pid, _), good_label(rid, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid option") :- opt_path(rid, pid), poll(pid, _), not good_label(rid, _).

redirect(rid, "/poll/" ++ show(pid)) :- vote_req(rid, pid, oid), opt(oid, pid, _, _).

response(rid, 405, "text/plain; charset=utf-8", "method not allowed") :- request(rid, m, _), m != "GET", m != "POST".
