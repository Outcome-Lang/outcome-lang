input request(rid: int, method: str, path: str)
input form(rid: int, key: str, value: str)
output response(rid: int, status: int, ctype: str, body: str)
output redirect(rid: int, location: str)

state poll(id: int, question: str)
always poll(id, question) => question != "" && len(question) <= 200.
key poll(id).
key response(rid).
key redirect(rid).
answers request(rid) by response(rid), redirect(rid).

view new_poll(rid: int, q: str)
new_poll(rid, q) :- request(rid, "POST", "/polls"), form(rid, "question", q), q != "", len(q) <= 200.
key new_poll(rid).

view opt_path(rid: int, p: int)
opt_path(rid, p) :- request(rid, "POST", "/poll/" ++ show(p) ++ "/options"), poll(p, _).
key opt_path(rid).

view vote_path(rid: int, p: int, o: int)
vote_path(rid, p, o) :- request(rid, "POST", "/poll/" ++ show(p) ++ "/vote/" ++ show(o)), option(o, p, _, _).
key vote_path(rid).

state option(id: int, poll_id: int, label: str, votes: int)
always option(id, poll_id, label, votes) => label != "" && len(label) <= 50 && votes >= 0 && poll(poll_id, _).
key option(id).

view new_opt(rid: int, p: int, l: str)
new_opt(rid, p, l) :- opt_path(rid, p), form(rid, "label", l), l != "", len(l) <= 50.
key new_opt(rid).

response(rid, 400, "text/plain; charset=utf-8", "invalid poll") :- request(rid, "POST", "/polls"), not new_poll(rid, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid option") :- opt_path(rid, p), not new_opt(rid, _).
response(rid, 404, "text/plain; charset=utf-8", "not found") :- request(rid, "POST", p), p != "/polls", not opt_path(rid, _), not vote_path(rid, _).
response(rid, 405, "text/plain; charset=utf-8", "method not allowed") :- request(rid, m, _), m != "GET", m != "POST".
response(rid, 200, "text/html; charset=utf-8", "ok") :- request(rid, "GET", _).

redirect(rid, "/poll/" ++ show(rid)) :- new_poll(rid, q).
redirect(rid, "/poll/" ++ show(p)) :- new_opt(rid, p, l).
redirect(rid, "/poll/" ++ show(p)) :- vote_path(rid, p, o).

next poll(id, question) :- poll(id, question).
next poll(rid, q) :- new_poll(rid, q), not poll(rid, _).
next option(id, poll_id, label, votes) :- option(id, poll_id, label, votes), not request(rid, "POST", "/poll/" ++ show(poll_id) ++ "/vote/" ++ show(id)).
next option(id, poll_id, label, votes + 1) :- option(id, poll_id, label, votes), request(rid, "POST", "/poll/" ++ show(poll_id) ++ "/vote/" ++ show(id)).
next option(rid, p, l, 0) :- new_opt(rid, p, l), not option(rid, _, _, _).
