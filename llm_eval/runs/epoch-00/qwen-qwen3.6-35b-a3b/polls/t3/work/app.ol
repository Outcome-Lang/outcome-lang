state poll(id: int, question: str)
state option(id: int, poll_id: int, label: str, votes: int)

output response(rid: int, status: int, ctype: str, body: str)
output redirect(rid: int, location: str)

key poll(id).
key option(id).
key response(rid).
answers request(rid) by response(rid), redirect(rid).

always poll(id, question) => question != "" && len(question) <= 200.
always option(id, poll_id, label, votes) => label != "" && len(label) <= 50 && votes >= 0.

view polls(rows: list<(int, str)>)
polls(collect((id, question))) :- poll(id, question).

view options(pid: int, opts: list<(int, str, int)>)
options(pid, collect((oid, label, votes))) :- option(oid, pid, label, votes).

next poll(id, question) :- poll(id, question), not new_poll(id).
next option(id, poll_id, label, votes) :- option(id, poll_id, label, votes), not new_option(id).

view new_poll(id: int)
new_poll(rid) :- request(rid, "POST", "/polls"), form(rid, "question", question), question != "", len(question) <= 200, not poll(rid, _).

view new_option(id: int)
new_option(rid) :- request(rid, "POST", p), segment(rid, 0, "poll"), segment(rid, 1, pid_s), segment(rid, 2, "options"), poll(int(pid_s), _), form(rid, "label", label), label != "", len(label) <= 50.

next poll(rid, question) :-
    request(rid, "POST", "/polls"),
    form(rid, "question", question),
    question != "",
    len(question) <= 200,
    not poll(rid, _).

next option(id, poll_id, label, votes + 1) :-
    option(id, poll_id, label, votes),
    request(rid, "POST", p),
    segment(rid, 0, "poll"),
    segment(rid, 1, pid_s),
    segment(rid, 2, "vote"),
    segment(rid, 3, oid_s),
    pid_s == show(poll_id),
    oid_s == show(id).

view home_html(html: str)
home_html("<!DOCTYPE html><html><head><title>Polls</title></head><body><h1>Polls</h1>" ++ join(fold rows from nil<str> with (r, acc) => "<a href=\"/poll/" ++ show(r.0) ++ "\">" ++ escape(r.1) ++ "</a><br/>" :: acc)) :- polls(rows).

home_html("<!DOCTYPE html><html><head><title>Polls</title></head><body><h1>Polls</h1>") :- not polls(_).

view poll_html(pid: int, html: str)
poll_html(pid, "<!DOCTYPE html><html><head><title>Poll</title></head><body><h1>" ++ escape(q) ++ "</h1>" ++ join(fold opts from nil<str> with (o, acc) => "<li>" ++ escape(o.1) ++ ": " ++ show(o.2) ++ " votes <form method=\"post\" action=\"/poll/" ++ show(pid) ++ "/vote/" ++ show(o.0) ++ "\"><button>vote</button></form></li>" :: acc)) :- poll(pid, q), options(pid, opts).

poll_html(pid, "<!DOCTYPE html><html><head><title>Poll</title></head><body><h1>" ++ escape(q) ++ "</h1>") :- poll(pid, q), not options(pid, _).

response(rid, 200, "text/html; charset=utf-8", body) :-
    request(rid, "GET", "/"),
    home_html(body).

response(rid, 200, "text/html; charset=utf-8", body) :-
    request(rid, "GET", p),
    segment(rid, 0, "poll"),
    segment(rid, 1, pid_s),
    poll(int(pid_s), _),
    poll_html(int(pid_s), body).

redirect(rid, "/poll/" ++ show(rid)) :-
    request(rid, "POST", "/polls"),
    form(rid, "question", question),
    question != "",
    len(question) <= 200,
    not poll(rid, _).

response(rid, 400, "text/plain; charset=utf-8", "invalid poll") :-
    request(rid, "POST", "/polls"),
    not form(rid, "question", _).

response(rid, 400, "text/plain; charset=utf-8", "invalid poll") :-
    request(rid, "POST", "/polls"),
    form(rid, "question", question),
    question == "".

response(rid, 400, "text/plain; charset=utf-8", "invalid poll") :-
    request(rid, "POST", "/polls"),
    form(rid, "question", question),
    len(question) > 200.

redirect(rid, "/poll/" ++ show(pid)) :-
    request(rid, "POST", p),
    segment(rid, 0, "poll"),
    segment(rid, 1, pid_s),
    segment(rid, 2, "options"),
    poll(int(pid_s), _),
    form(rid, "label", label),
    label != "",
    len(label) <= 50.

response(rid, 400, "text/plain; charset=utf-8", "invalid option") :-
    request(rid, "POST", p),
    segment(rid, 0, "poll"),
    segment(rid, 1, pid_s),
    segment(rid, 2, "options"),
    poll(int(pid_s), _),
    not form(rid, "label", _).

response(rid, 400, "text/plain; charset=utf-8", "invalid option") :-
    request(rid, "POST", p),
    segment(rid, 0, "poll"),
    segment(rid, 1, pid_s),
    segment(rid, 2, "options"),
    poll(int(pid_s), _),
    form(rid, "label", label),
    label == "".

response(rid, 400, "text/plain; charset=utf-8", "invalid option") :-
    request(rid, "POST", p),
    segment(rid, 0, "poll"),
    segment(rid, 1, pid_s),
    segment(rid, 2, "options"),
    poll(int(pid_s), _),
    form(rid, "label", label),
    len(label) > 50.

response(rid, 404, "text/html; charset=utf-8", "not found") :-
    request(rid, "POST", p),
    segment(rid, 0, "poll"),
    segment(rid, 1, pid_s),
    segment(rid, 2, "options"),
    not poll(int(pid_s), _).

redirect(rid, "/poll/" ++ show(pid)) :-
    request(rid, "POST", p),
    segment(rid, 0, "poll"),
    segment(rid, 1, pid_s),
    segment(rid, 2, "vote"),
    segment(rid, 3, oid_s),
    poll(int(pid_s), _),
    option(int(oid_s), int(pid_s), _, _).

response(rid, 404, "text/html; charset=utf-8", "not found") :-
    request(rid, "POST", p),
    segment(rid, 0, "poll"),
    segment(rid, 1, pid_s),
    segment(rid, 2, "vote"),
    segment(rid, 3, oid_s),
    not poll(int(pid_s), _).

response(rid, 404, "text/html; charset=utf-8", "not found") :-
    request(rid, "POST", p),
    segment(rid, 0, "poll"),
    segment(rid, 1, pid_s),
    segment(rid, 2, "vote"),
    segment(rid, 3, oid_s),
    poll(int(pid_s), _),
    not option(int(oid_s), int(pid_s), _, _).

response(rid, 404, "text/html; charset=utf-8", "not found") :-
    request(rid, "GET", p),
    segment(rid, 0, "poll"),
    segment(rid, 1, pid_s),
    not poll(int(pid_s), _).

response(rid, 404, "text/html; charset=utf-8", "not found") :-
    request(rid, "GET", p),
    p != "/",
    not starts_with(p, "/poll/").

response(rid, 404, "text/html; charset=utf-8", "not found") :-
    request(rid, "POST", p),
    p != "/polls",
    not starts_with(p, "/poll/").

response(rid, 405, "text/html; charset=utf-8", "method not allowed") :-
    request(rid, m, "/polls"),
    m != "GET",
    m != "POST".

response(rid, 405, "text/html; charset=utf-8", "method not allowed") :-
    request(rid, m, p),
    segment(rid, 0, "poll"),
    segment(rid, 1, _),
    m != "GET",
    m != "POST".