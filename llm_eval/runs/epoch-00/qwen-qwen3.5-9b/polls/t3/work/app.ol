state poll(id: int, q: str)
state option(id: int, poll: int, label: str, votes: int)
view poll_list(rows: list<int>)
poll_list(collect(id)) :- poll(id, _).
view poll_q(rid: int, id: int, q: str)
poll_q(rid, id, q) :- request(rid, "GET", "/poll/" ++ show(id)), poll(id, q, _).
view poll_opts(rid: int, id: int, rows: list<(int, int, str)>)
poll_opts(rid, id, collect((oid, votes, label))) :- request(rid, "GET", "/poll/" ++ show(id)), option(oid, id, label, votes).
view poll_exists_id(rid: int, id: int)
poll_exists_id(rid, id) :- request(rid, "GET", "/poll/" ++ show(id)), poll(id, _).

key poll(id).
key option(id).
key poll_list().
key poll_q(rid).
key poll_opts(rid).
key poll_exists_id(rid, id).

always poll(id, q) => q != "" && len(q) <= 200.
always option(id, pid, label, votes) => label != "" && len(label) <= 50 && votes >= 0.
always next poll(id, q) => poll(id, q) || form(r, "question", q), request(r, "POST", "/polls").
always next option(id, pid, label, votes) => option(id, pid, _, _) || form(r, "label", label), request(r, "POST", "/poll/" ++ show(pid) ++ "/options").
always next option(id, pid, label, votes) => option(id, pid, _, votes + 1), request(r, "POST", "/poll/" ++ show(pid) ++ "/vote/" ++ show(oid)), option(oid, pid, label, _).

response(rid, 200, "text/html; charset=utf-8", html)
  :- request(rid, "GET", "/"), poll_list(pids),
     html = "<html><body><h1>polls</h1><form method='post' action='/polls'><input name='question'><button>create</button></form>"
         ++ join(fold pids from nil<str> with (p, s) => s ++ "<li><a href='/poll/" ++ show(p) ++ "'>" ++ show(p) ++ "</a></li>") ++ "</ul></body></html>",
     pids = collect((id, p)) :- poll(id, q).

response(rid, 200, "text/html; charset=utf-8", html)
  :- request(rid, "GET", "/poll/" ++ show(id)), poll_exists_id(rid, id),
     poll_q(rid, id, q),
     poll_opts(rid, id, opts),
     html = "<html><body><h1>" ++ escape(q) ++ "</h1><ul>"
         ++ join(fold opts from nil<str> with (o, s) => s ++ "<li>" ++ escape(label) ++ ": " ++ show(v) ++ " votes <form method='post' action='/poll/" ++ show(pid) ++ "/vote/" ++ show(oid) ++ "'>" ++ "<button>vote</button></form></li>") ++ "</ul></body></html>",
     opts = collect((oid, v, label)) :- option(oid, id, label, v).

response(rid, 303, "text/html; charset=utf-8", "")
  :- request(rid, "POST", "/polls"), form(rid, "question", q), q != "" && len(q) <= 200,
     next poll(rid, q).

response(rid, 400, "text/plain; charset=utf-8", "invalid poll")
  :- request(rid, "POST", "/polls"), form(rid, "question", q), q == "" || len(q) > 200.

response(rid, 200, "text/html; charset=utf-8", html)
  :- request(rid, "GET", "/poll/" ++ show(id)), poll_exists_id(rid, id),
     poll_q(rid, id, q),
     poll_opts(rid, id, opts),
     html = "<html><body><h1>" ++ escape(q) ++ "</h1><ul>"
         ++ join(fold opts from nil<str> with (o, s) => s ++ "<li>" ++ escape(label) ++ ": " ++ show(v) ++ " votes <form method='post' action='/poll/" ++ show(pid) ++ "/vote/" ++ show(oid) ++ "'>" ++ "<button>vote</button></form></li>") ++ "</ul></body></html>",
     opts = collect((oid, v, label)) :- option(oid, id, label, v).

response(rid, 303, "text/html; charset=utf-8", "")
  :- request(rid, "POST", "/poll/" ++ show(pid) ++ "/options"), form(rid, "label", label), label != "" && len(label) <= 50,
     next option(rid, pid, label, 0).

response(rid, 400, "text/plain; charset=utf-8", "invalid option")
  :- request(rid, "POST", "/poll/" ++ show(pid) ++ "/options"), form(rid, "label", label), label == "" || len(label) > 50.

response(rid, 404, "text/plain; charset=utf-8", "not found")
  :- request(rid, "GET", "/poll/" ++ show(id)), not poll_exists_id(rid, id).

response(rid, 404, "text/plain; charset=utf-8", "not found")
  :- request(rid, "POST", "/poll/" ++ show(pid) ++ "/options"), not poll_exists_id(rid, pid).

response(rid, 404, "text/plain; charset=utf-8", "not found")
  :- request(rid, "POST", "/poll/" ++ show(pid) ++ "/vote/" ++ show(oid)), not poll_exists_id(rid, pid).

response(rid, 404, "text/plain; charset=utf-8", "not found")
  :- request(rid, "POST", "/poll/" ++ show(pid) ++ "/vote/" ++ show(oid)), poll_exists_id(rid, pid), not poll_opts(rid, pid, _).

redirect(rid, "/poll/" ++ show(id))
  :- request(rid, "POST", "/polls"), form(rid, "question", q), q != "" && len(q) <= 200,
     next poll(rid, q).

redirect(rid, "/poll/" ++ show(pid))
  :- request(rid, "POST", "/poll/" ++ show(pid) ++ "/options"), form(rid, "label", label), label != "" && len(label) <= 50,
     next option(rid, pid, label, 0).

redirect(rid, "/poll/" ++ show(pid))
  :- request(rid, "POST", "/poll/" ++ show(pid) ++ "/vote/" ++ show(oid)), poll_exists_id(rid, pid),
     poll_opts(rid, pid, rows), (oid, _, _) = rows[0], oid = oid,
     option(oid, pid, _, _),
     next option(oid, pid, _, votes + 1).

response(rid, 405, "text/plain; charset=utf-8", "method not allowed")
  :- request(rid, m, _), m != "GET", m != "POST".

answers request(rid) by response(rid).