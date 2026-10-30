input request(rid: int, method: str, path: str)
input segment(rid: int, pos: int, seg: str)
input form(rid: int, key: str, value: str)
output response(rid: int, status: int, ctype: str, body: str)
output redirect(rid: int, location: str)

state poll(id: int, question: str)
state opt(id: int, pid: int, label: str, votes: int)

key poll(id).
key opt(id).

always poll(id, q) => q != "" && len(q) <= 200.
always opt(id, pid, l, v) => l != "" && len(l) <= 50 && v >= 0.

answers request(rid) by response(rid), redirect(rid).

fn page(title: str, body: str) = "<!doctype html><html><head><meta charset=\"utf-8\"><title>" ++ title ++ "</title></head><body>" ++ body ++ "</body></html>".

fn index_page(rows: str) = page("Polls", "<h1>Polls</h1><ul>" ++ rows ++ "</ul><form method=\"post\" action=\"/polls\"><input name=\"question\" maxlength=\"200\"><button>Create poll</button></form>").

fn poll_page(pid: int, q: str, rows: str) = page(escape(q), "<h1>" ++ escape(q) ++ "</h1><ul>" ++ rows ++ "</ul><form method=\"post\" action=\"/poll/" ++ show(pid) ++ "/options\"><input name=\"label\" maxlength=\"50\"><button>Add option</button></form>").

fn rows_html(rows: list<(int, str)>) = fold rows from "" with (r, s) => r.1 ++ s.

view post_polls(rid: int)
post_polls(rid) :- request(rid, "POST", "/polls").

view valid_poll(rid: int, q: str)
valid_poll(rid, q) :- post_polls(rid), form(rid, "question", q), q != "", len(q) <= 200.

view poll_row(id: int, h: str)
poll_row(id, "<li><a href=\"/poll/" ++ show(id) ++ "\">" ++ escape(q) ++ "</a></li>") :- poll(id, q).

view poll_s(id: int, s: str)
poll_s(id, show(id)) :- poll(id, _).

view listed(rid: int, rows: list<(int, str)>)
listed(rid, collect((id, h))) :- request(rid, "GET", "/"), poll_row(id, h).

view opt_html(id: int, pid: int, h: str)
opt_html(id, pid, "<li>" ++ escape(l) ++ ": " ++ show(v) ++ " votes <form method=\"post\" action=\"/poll/" ++ show(pid) ++ "/vote/" ++ show(id) ++ "\"><button>vote</button></form></li>") :- opt(id, pid, l, v).

view get_pid(rid: int, pid: int, q: str)
get_pid(rid, pid, q) :- request(rid, "GET", _), segment(rid, 0, "poll"), segment(rid, 1, ps), not segment(rid, 2, _), poll_s(pid, ps), poll(pid, q).

view showing_rows(rid: int, rows: list<(int, str)>)
showing_rows(rid, collect((id, h))) :- get_pid(rid, pid, _), opt_html(id, pid, h).

view opt_target(rid: int, pid: int)
opt_target(rid, pid) :- request(rid, "POST", _), segment(rid, 0, "poll"), segment(rid, 1, ps), segment(rid, 2, "options"), not segment(rid, 3, _), poll(pid, _), pid == int(ps).

view opt_ok(rid: int, pid: int, l: str)
opt_ok(rid, pid, l) :- opt_target(rid, pid), form(rid, "label", l), l != "", len(l) <= 50.

view vote_req(rid: int, pid: int, oid: int)
vote_req(rid, pid, oid) :- request(rid, "POST", _), segment(rid, 0, "poll"), segment(rid, 1, ps), segment(rid, 2, "vote"), segment(rid, 3, os), not segment(rid, 4, _), poll(pid, _), pid == int(ps), opt(oid, pid, _, _), oid == int(os).

next poll(id, q) :- poll(id, q).
next poll(rid, q) :- valid_poll(rid, q), not poll(rid, _).
redirect(rid, "/poll/" ++ show(rid)) :- valid_poll(rid, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid poll") :- post_polls(rid), not valid_poll(rid, _).

next opt(id, pid, l, v) :- opt(id, pid, l, v), not vote_req(_, _, id).
next opt(rid, pid, l, 0) :- opt_ok(rid, pid, l), not opt(rid, _, _, _).
next opt(oid, pid, l, v + 1) :- vote_req(rid, pid, oid), opt(oid, pid, l, v).
redirect(rid, "/poll/" ++ show(pid)) :- opt_ok(rid, pid, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid option") :- opt_target(rid, _), not opt_ok(rid, _, _).
redirect(rid, "/poll/" ++ show(pid)) :- vote_req(rid, pid, _).

response(rid, 200, "text/html; charset=utf-8", index_page(rows_html(rows))) :- listed(rid, rows).
response(rid, 200, "text/html; charset=utf-8", index_page("")) :- request(rid, "GET", "/"), not listed(rid, _).
response(rid, 200, "text/html; charset=utf-8", poll_page(pid, q, rows_html(rows))) :- get_pid(rid, pid, q), showing_rows(rid, rows).
response(rid, 200, "text/html; charset=utf-8", poll_page(pid, q, "")) :- get_pid(rid, pid, q), not showing_rows(rid, _).

response(rid, 404, "text/plain; charset=utf-8", "not found") :- request(rid, "GET", p), p != "/", not get_pid(rid, _, _).
response(rid, 404, "text/plain; charset=utf-8", "not found") :- request(rid, "POST", _), not post_polls(rid), not opt_target(rid, _), not vote_req(rid, _, _).
response(rid, 405, "text/plain; charset=utf-8", "method not allowed") :- request(rid, m, _), m != "GET", m != "POST".
