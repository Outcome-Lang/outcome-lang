// Ticket tracker API
// State: tickets with id, title, status
state ticket(id: int, title: str, status: str)

// Input facts from platform
input request(rid: int, method: str, path: str)
input tick(rid: int)
input clock(rid: int)
input form(rid: int, key: str, value: str)  // url-encoded body/query fields

// Output relations
output response(rid: int, status: int, ctype: str, body: str)

// View for listing tickets
view items(rid: int, rows: list<(int, str, str)>)
items(rid, collect((id, title, status))) :- request(rid, "GET", "/tickets"), ticket(id, title, status).
items(rid, collect((id, title, status))) :- request(rid, "GET", "/tickets"), form(rid, "status", s), ticket(id, title, status), status == s.

// Helper view to check if a ticket exists
view exists(id: int)
exists(id) :- ticket(id, _, _).

// Status transitions
next ticket(id, t, "doing") :- ticket(id, t, "open"), target("start", id).
next ticket(id, t, "done") :- ticket(id, t, "doing"), target("finish", id).
next ticket(id, t, "open") :- ticket(id, t, "done"), target("reopen", id).
next ticket(id, t, s) :- ticket(id, t, s), not target("start", id), not target("finish", id), not target("reopen", id).

// New ticket creation - use request rid as the ticket id
next ticket(rid, t, "open") :- request(rid, "POST", "/tickets"), form(rid, "title", t), len(t) >= 1 && len(t) <= 100.

// Target matching based on path - extract id from path segments
view target(path: str, id: int)
target("start", id) :- request(rid, "POST", p), p == "/tickets/" ++ show(id) ++ "/start".
target("finish", id) :- request(rid, "POST", p), p == "/tickets/" ++ show(id) ++ "/finish".
target("reopen", id) :- request(rid, "POST", p), p == "/tickets/" ++ show(id) ++ "/reopen".

// GET /tickets/ID
get_one(rid, id, s, t) :- request(rid, "GET", p), p == "/tickets/" ++ show(id), exists(id), ticket(id, t, s).
response(rid, 200, "text/plain; charset=utf-8", show(id) ++ " " ++ s ++ " " ++ t) :- get_one(rid, id, s, t).
response(rid, 404, "text/plain; charset=utf-8", "not found") :- request(rid, "GET", p), p == "/tickets/" ++ show(id), not exists(id).

// POST /tickets/ID/start
post_start(rid, id, s) :- request(rid, "POST", p), p == "/tickets/" ++ show(id) ++ "/start", exists(id), ticket(id, _, s), s == "open".
response(rid, 200, "text/plain; charset=utf-8", "doing") :- post_start(rid, id, _).
response(rid, 409, "text/plain; charset=utf-8", "cannot start") :- request(rid, "POST", p), p == "/tickets/" ++ show(id) ++ "/start", exists(id), ticket(id, _, s), s != "open".
response(rid, 404, "text/plain; charset=utf-8", "not found") :- request(rid, "POST", p), p == "/tickets/" ++ show(id) ++ "/start", not exists(id).

// POST /tickets/ID/finish
post_finish(rid, id, s) :- request(rid, "POST", p), p == "/tickets/" ++ show(id) ++ "/finish", exists(id), ticket(id, _, s), s == "doing".
response(rid, 200, "text/plain; charset=utf-8", "done") :- post_finish(rid, id, _).
response(rid, 409, "text/plain; charset=utf-8", "cannot finish") :- request(rid, "POST", p), p == "/tickets/" ++ show(id) ++ "/finish", exists(id), ticket(id, _, s), s != "doing".
response(rid, 404, "text/plain; charset=utf-8", "not found") :- request(rid, "POST", p), p == "/tickets/" ++ show(id) ++ "/finish", not exists(id).

// POST /tickets/ID/reopen
post_reopen(rid, id, s) :- request(rid, "POST", p), p == "/tickets/" ++ show(id) ++ "/reopen", exists(id), ticket(id, _, s), s == "done".
response(rid, 200, "text/plain; charset=utf-8", "open") :- post_reopen(rid, id, _).
response(rid, 409, "text/plain; charset=utf-8", "cannot reopen") :- request(rid, "POST", p), p == "/tickets/" ++ show(id) ++ "/reopen", exists(id), ticket(id, _, s), s != "done".
response(rid, 404, "text/plain; charset=utf-8", "not found") :- request(rid, "POST", p), p == "/tickets/" ++ show(id) ++ "/reopen", not exists(id).

// Any other method or path - 405 for wrong methods
response(rid, 405, "text/plain; charset=utf-8", "method not allowed") :- request(rid, m, p), m != "GET", m != "POST", m != "PUT", m != "DELETE", m != "PATCH", m != "HEAD", m != "OPTIONS".

// 404 for unknown paths
response(rid, 404, "text/plain; charset=utf-8", "not found") :- request(rid, m, p), m == "GET", p != "/tickets", not (p == "/tickets/" ++ show(_)).
response(rid, 404, "text/plain; charset=utf-8", "not found") :- request(rid, m, p), m == "POST", p != "/tickets", not (p == "/tickets/" ++ show(_) ++ "/start" || p == "/tickets/" ++ show(_) ++ "/finish" || p == "/tickets/" ++ show(_) ++ "/reopen").

// Properties
always ticket(id, title, status) => status == "open" || status == "doing" || status == "done".
always ticket(id, title, status) => len(title) >= 1 && len(title) <= 100.
always next ticket(id, title, status) => ticket(id, title, _).
key ticket(id).
answers request(rid) by response(rid).