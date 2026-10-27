// Ticket Tracker API
state ticket(id: int, title: str, status: str)
view item(id: int, html: str)
always ticket(id, t, s) => s == "open" || s == "doing" || s == "done"
always ticket(id, t, s) => len(t) >= 1 && len(t) <= 100
key ticket(id).
always next ticket(id, t, s) => ticket(id, t, _).
answers request(rid) by response(rid), redirect(rid).
item(rid, "<form method=\"post\" action=\"/tickets\"><input name=\"title\"></form>") :- request(rid, "GET", "/tickets").
item(rid, "<form method=\"post\" action=\"/tickets/ID/start\">Start</form>") :- request(rid, "GET", "/tickets/ID/start").
item(rid, "<form method=\"post\" action=\"/tickets/ID/finish\">Finish</form>") :- request(rid, "GET", "/tickets/ID/finish").
item(rid, "<form method=\"post\" action=\"/tickets/ID/reopen\">Reopen</form>") :- request(rid, "GET", "/tickets/ID/reopen").
item(rid, "<form method=\"post\" action=\"/tickets/ID\">Ticket ID</form>") :- request(rid, "GET", "/tickets/ID").
new_ticket(int(n)) :- request(rid, "POST", "/tickets"), form(rid, "title", t), t != "" && len(t) <= 100.
next ticket(n, t, "open") :- new_ticket(n).
response(rid, 201, "text/plain; charset=utf-8", show(n)) :- new_ticket(n), not ticket(n, _, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid ticket") :- request(rid, "POST", "/tickets"), form(rid, "title", t), t == "" || len(t) > 100.
start_ticket(int(n)) :- request(rid, "POST", "/tickets/ID/start"), ticket(n, _, "open").
next ticket(n, t, "doing") :- start_ticket(n).
response(rid, 200, "text/plain; charset=utf-8", "doing") :- start_ticket(n).
not_start_ticket(int(n)) :- request(rid, "POST", "/tickets/ID/start"), not ticket(n, _, _).
response(rid, 404, "text/plain; charset=utf-8", "not found") :- not_start_ticket(n).
cannot_start(int(n)) :- request(rid, "POST", "/tickets/ID/start"), ticket(n, _, "doing"), not ticket(n, _, "open").
response(rid, 409, "text/plain; charset=utf-8", "cannot start") :- cannot_start(n).
cannot_start_done(int(n)) :- request(rid, "POST", "/tickets/ID/start"), ticket(n, _, "done").
response(rid, 409, "text/plain; charset=utf-8", "cannot start") :- cannot_start_done(n).
finish_ticket(int(n)) :- request(rid, "POST", "/tickets/ID/finish"), ticket(n, _, "doing").
next ticket(n, t, "done") :- finish_ticket(n).
response(rid, 200, "text/plain; charset=utf-8", "done") :- finish_ticket(n).
not_finish_ticket(int(n)) :- request(rid, "POST", "/tickets/ID/finish"), not ticket(n, _, _).
response(rid, 404, "text/plain; charset=utf-8", "not found") :- not_finish_ticket(n).
cannot_finish_open(int(n)) :- request(rid, "POST", "/tickets/ID/finish"), ticket(n, _, "open").
response(rid, 409, "text/plain; charset=utf-8", "cannot finish") :- cannot_finish_open(n).
cannot_finish_done(int(n)) :- request(rid, "POST", "/tickets/ID/finish"), ticket(n, _, "done").
response(rid, 409, "text/plain; charset=utf-8", "cannot finish") :- cannot_finish_done(n).
reopen_ticket(int(n)) :- request(rid, "POST", "/tickets/ID/reopen"), ticket(n, _, "done").
next ticket(n, t, "open") :- reopen_ticket(n).
response(rid, 200, "text/plain; charset=utf-8", "open") :- reopen_ticket(n).
not_reopen_ticket(int(n)) :- request(rid, "POST", "/tickets/ID/reopen"), not ticket(n, _, _).
response(rid, 404, "text/plain; charset=utf-8", "not found") :- not_reopen_ticket(n).
cannot_reopen_doing(int(n)) :- request(rid, "POST", "/tickets/ID/reopen"), ticket(n, _, "doing").
response(rid, 409, "text/plain; charset=utf-8", "cannot reopen") :- cannot_reopen_doing(n).
cannot_reopen_open(int(n)) :- request(rid, "POST", "/tickets/ID/reopen"), ticket(n, _, "open").
response(rid, 409, "text/plain; charset=utf-8", "cannot reopen") :- cannot_reopen_open(n).
all_tickets(collect((id, status, title))) :- request(rid, "GET", "/tickets"), ticket(id, title, status).
lines(str) :- request(rid, "GET", "/tickets"), fold all_tickets from nil<str> with (r, acc) => r.title ++ " " ++ r.status ++ "\n" ++ acc, join(lines).
response(rid, 200, "text/plain; charset=utf-8", join(fold all_tickets from nil<str> with (r, acc) => r.title ++ " " ++ r.status ++ "\n" ++ acc)) :- request(rid, "GET", "/tickets").
get_single_line(show(id) ++ " " ++ show(status) ++ " " ++ title) :- request(rid, "GET", "/tickets/ID"), ticket(id, title, status).
response(rid, 200, "text/plain; charset=utf-8", show(id) ++ " " ++ show(status) ++ " " ++ title) :- request(rid, "GET", "/tickets/ID"), ticket(id, title, status).
no_ticket_get(int(n)) :- request(rid, "GET", "/tickets/ID"), not ticket(n, _, _).
response(rid, 404, "text/plain; charset=utf-8", "not found") :- no_ticket_get(n).
other_path(str(p)) :- request(rid, m, p), m == "GET" || m == "POST", p != "/tickets" && p != "/tickets?status=" && p != "/tickets/ID" && p != "/tickets/ID/start" && p != "/tickets/ID/finish" && p != "/tickets/ID/reopen".
response(rid, 404, "text/plain; charset=utf-8", "not found") :- other_path(p).
wrong_method(str(m)) :- request(rid, m, p), m != "GET" && m != "POST", p == "/tickets" || p == "/tickets?status=" || p == "/tickets/ID" || p == "/tickets/ID/start" || p == "/tickets/ID/finish" || p == "/tickets/ID/reopen".
response(rid, 405, "text/plain; charset=utf-8", "method not allowed") :- wrong_method(m).
