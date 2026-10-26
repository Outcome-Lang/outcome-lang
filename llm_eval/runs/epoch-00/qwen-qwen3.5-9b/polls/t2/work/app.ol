state poll(id: int, question: str)
state option(id: int, poll_id: int, label: str, votes: int)

// Properties of state
always poll(id, q) => q != "" && len(q) <= 200.
always option(id, pid, l, v) => l != "" && len(l) <= 50 && v >= 0.

// Keys for uniqueness
key poll(id).
key option(id).

view polls(rid: int, rows: list<(int, str)>)
polls(rid, collect((id, question))) :- request(rid, "GET", "/"), poll(id, question).

view poll_items(rid: int, id: int, rows: list<(int, str, int)>)
poll_items(rid, p, collect((oid, label, votes))) :- request(rid, "GET", "/poll/" ++ show(p)), poll(p, _), option(oid, p, label, votes).

view valid_poll_create(rid: int, valid: bool)
valid_poll_create(rid, true) :- request(rid, "POST", "/polls"), form(rid, "question", q), q != "" && len(q) <= 200.
valid_poll_create(rid, false) :- request(rid, "POST", "/polls"), not form(rid, "question", _).
valid_poll_create(rid, false) :- request(rid, "POST", "/polls"), form(rid, "question", q), q == "" || len(q) > 200.

view valid_option_create(rid: int, pid: int, valid: bool)
valid_option_create(rid, p, true) :- request(rid, "POST", "/poll/" ++ show(p) ++ "/options"), form(rid, "label", l), l != "" && len(l) <= 50.
valid_option_create(rid, p, false) :- request(rid, "POST", "/poll/" ++ show(p) ++ "/options"), not form(rid, "label", _).
valid_option_create(rid, p, false) :- request(rid, "POST", "/poll/" ++ show(p) ++ "/options"), form(rid, "label", l), l == "" || len(l) > 50.

view valid_vote(rid: int, pid: int, oid: int, valid: bool)
valid_vote(rid, p, o, true) :- request(rid, "POST", "/poll/" ++ show(p) ++ "/vote/" ++ show(o)), poll(p, _), option(o, p, _, _).
valid_vote(rid, p, o, false) :- request(rid, "POST", "/poll/" ++ show(p) ++ "/vote/" ++ show(o)), poll(p, _), not option(o, p, _, _).
valid_vote(rid, p, o, false) :- request(rid, "POST", "/poll/" ++ show(p) ++ "/vote/" ++ show(o)), not poll(p, _).

view method_ok(rid: int, ok: bool)
method_ok(rid, true) :- request(rid, m, _), m == "GET" || m == "POST".
method_ok(rid, false) :- request(rid, m, _), m != "GET" && m != "POST".

output response(rid, 200, "text/html; charset=utf-8", html) :- request(rid, "GET", "/"), polls(rid, rows), html = "<html><body>{for (id, q) in rows}<a href=/poll/" ++ show(id) +">" ++ escape(q) + "</a></body></html>".
output response(rid, 200, "text/html; charset=utf-8", html) :- request(rid, "GET", "/poll/" ++ show(p)), poll_items(rid, p, rows), poll(p, q), html = "<html><h1>" ++ escape(q) + "</h1><ul>{for (oid, l, v) in rows}<li>" ++ escape(l) + ": " ++ show(v) + " votes <form method=\"post\" action=/poll/" ++ show(p) + "/vote/" ++ show(oid) + ""><button>vote</button></form></li></ul></html>".
output response(rid, 404, "text/plain; charset=utf-8", "not found") :- request(rid, "GET", p), p != "/" && p != "/polls" && !starts_with(p, "/poll/").
output response(rid, 405, "text/plain; charset=utf-8", "method not allowed") :- request(rid, m, _), m != "GET" && m != "POST".

next poll(new_id, q) :- request(rid, "POST", "/polls"), valid_poll_create(rid, true), form(rid, "question", q), not poll(new_id, _).

next option(new_id, pid, l, 0) :- request(rid, "POST", "/poll/" ++ show(pid) ++ "/options"), valid_option_create(rid, pid, true), form(rid, "label", l), not option(new_id, pid, _, _).

next option(oid, pid, l, v + 1) :- request(rid, "POST", "/poll/" ++ show(pid) ++ "/vote/" ++ show(oid)), valid_vote(rid, pid, oid, true), option(oid, pid, l, v), not option(oid, pid, _, v + 1).

next option(oid, pid, l, v) :- option(oid, pid, l, v), not valid_vote(rid, pid, oid, _).

next poll(id, q) :- poll(id, q), not valid_poll_create(rid, _).
next option(id, pid, l, v) :- option(id, pid, l, v), not valid_vote(rid, pid, oid, _) && not valid_option_create(rid, pid, _).

output redirect(rid, "/poll/" ++ show(new_id)) :- request(rid, "POST", "/polls"), valid_poll_create(rid, true), form(rid, "question", q), next poll(new_id, q), not poll(rid, _).

output redirect(rid, "/poll/" ++ show(pid)) :- request(rid, "POST", "/poll/" ++ show(pid) ++ "/options"), valid_option_create(rid, pid, true), form(rid, "label", l), next option(_, pid, l, 0), not option(_, pid, _, _).

output redirect(rid, "/poll/" ++ show(pid)) :- request(rid, "POST", "/poll/" ++ show(pid) ++ "/vote/" ++ show(oid)), valid_vote(rid, pid, oid, true), next option(oid, pid, _, v + 1), not option(oid, pid, _, v + 1).

answers request(rid) by response(rid), redirect(rid).