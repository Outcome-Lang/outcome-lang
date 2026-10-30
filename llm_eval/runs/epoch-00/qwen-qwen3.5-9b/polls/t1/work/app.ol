use "std/ws.ol".

state poll(id: int, question: str)
state option(id: int, poll_id: int, label: str, votes: int)

// Properties of state
always poll(id, q) => q != "" && len(q) <= 200.
always option(id, pid, l, v) => l != "" && len(l) <= 50 && v >= 0.

key poll(id).
key option(id).

view poll_list(rows: list<(int, str)>)
poll_list(rid, collect((id, question))) :- request(rid, "GET", "/"), poll(id, question).

view poll_options(rid, rows: list<(int, int, str)>)
poll_options(rid, collect((oid, oid + 10000 * pid, label))) :- request(rid, "GET", "/poll/" ++ show(pid)), poll(pid, _), option(oid, pid, _, _).

view poll_exists(pid).
poll_exists(pid) :- poll(pid, _).

view option_in_poll(oid, pid).
option_in_poll(oid, pid) :- option(oid, pid, _, _).

output response(rid: int, status: int, ctype: str, body: str)
output redirect(rid: int, location: str)

// GET /
response(rid, 200, "text/html; charset=utf-8", page_main(poll_list(rid, _))) :- request(rid, "GET", "/"), poll_list(rid, _).

// POST /polls
next poll(new_id, question) :- request(rid, "POST", "/polls"), form(rid, "question", question), not touched(new_id), question != "" && len(question) <= 200.

response(rid, 400, "text/plain; charset=utf-8", "invalid poll") :- request(rid, "POST", "/polls"), form(rid, "question", _), form(rid, "question", q), q == "" || len(q) > 200.

redirect(rid, "/poll/" ++ show(new_id)) :- request(rid, "POST", "/polls"), form(rid, "question", question), not touched(new_id), question != "" && len(question) <= 200, next poll(new_id, question).

// GET /poll/ID
response(rid, 404, "text/plain; charset=utf-8", "not found") :- request(rid, "GET", "/poll/" ++ show(pid)), not poll_exists(pid).

response(rid, 200, "text/html; charset=utf-8", page_poll(pid, poll_options(rid, _))) :- request(rid, "GET", "/poll/" ++ show(pid)), poll_exists(pid), poll_options(rid, _).

// POST /poll/ID/options
next option(new_oid, pid, label, 0) :- request(rid, "POST", "/poll/" ++ show(pid) ++ "/options"), poll_exists(pid), form(rid, "label", label), not touched(new_oid), label != "" && len(label) <= 50.

response(rid, 404, "text/plain; charset=utf-8", "not found") :- request(rid, "POST", "/poll/" ++ show(pid) ++ "/options"), not poll_exists(pid).

response(rid, 400, "text/plain; charset=utf-8", "invalid option") :- request(rid, "POST", "/poll/" ++ show(pid) ++ "/options"), poll_exists(pid), form(rid, "label", _), form(rid, "label", l), l == "" || len(l) > 50.

redirect(rid, "/poll/" ++ show(pid)) :- request(rid, "POST", "/poll/" ++ show(pid) ++ "/options"), poll_exists(pid), form(rid, "label", label), not touched(new_oid), label != "" && len(label) <= 50, next option(new_oid, pid, label, 0).

// POST /poll/ID/vote/OID
next option(oid, pid, label, votes + 1) :- request(rid, "POST", "/poll/" ++ show(pid) ++ "/vote/" ++ show(oid)), poll_exists(pid), option_in_poll(oid, pid), option(oid, pid, label, votes), not touched(oid).

response(rid, 404, "text/plain; charset=utf-8", "not found") :- request(rid, "POST", "/poll/" ++ show(pid) ++ "/vote/" ++ show(oid)), not poll_exists(pid) || not option_in_poll(oid, pid).

redirect(rid, "/poll/" ++ show(pid)) :- request(rid, "POST", "/poll/" ++ show(pid) ++ "/vote/" ++ show(oid)), poll_exists(pid), option_in_poll(oid, pid).

// Default responses for other paths/methods
response(rid, 404, "text/plain; charset=utf-8", "not found") :- request(rid, method, path), method == "GET", path != "/" && path != "/polls" && path != "/poll/" ++ show(_) && path != "/poll/" ++ show(_) ++ "/options" && path != "/poll/" ++ show(_) ++ "/vote/" ++ show(_).

response(rid, 405, "text/plain; charset=utf-8", "method not allowed") :- request(rid, method, _), method != "GET" && method != "POST".

// Page templates
fn page_main(rows: list<(int, str)>) =
  if len(rows) == 0 then
    "<html><body><h1>Polls</h1><form action='/polls' method='post'><input name='question'></form></body></html>"
  else
    let links = fold rows from nil<str> with (r, acc) => r.1 :: acc in
    "<html><body><h1>Polls</h1>" ++ join(links) ++ "</body></html>".

fn page_poll(pid: int, rows: list<(int, int, str)>) =
  let opts = fold rows from nil<str> with (r, acc) => r.1 :: acc in
  "<html><body><h1>" ++ escape(r.2) ++ "</h1>" ++ join(opts) ++ "</body></html>".

fn link(q: str) =
  "<a href='/poll/" ++ show(0) ++ "'>" ++ escape(q) ++ "</a>".

fn opt_li(oid: int, pid: int, label: str, votes: int) =
  "<li>" ++ escape(label) ++ ": " ++ show(votes) ++ " votes <form method='post' action='/poll/" ++ show(pid) ++ "/vote/" ++ show(oid) ++ "'><button>vote</button></form></li>".

// Answers checker
answers request(rid) by response(rid), redirect(rid).
