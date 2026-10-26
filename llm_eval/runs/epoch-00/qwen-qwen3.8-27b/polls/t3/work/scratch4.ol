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

// is this GET request's path a poll page?
view poll_path(rid: int, p: int)
poll_path(rid, p) :- request(rid, "GET", "/poll/" ++ show(p)).
key poll_path(rid, p).

view home_html(rid: int, html: str)
home_html(rid, "HOME") :- request(rid, "GET", "/").

view poll_html(rid: int, p: int, html: str)
poll_html(rid, p, "PAGE" ++ show(p)) :- request(rid, "GET", "/poll/" ++ show(p)), poll(p, _).

// responses
response(rid, 200, "text/html; charset=utf-8", h) :- request(rid, "GET", "/"), home_html(rid, h).
response(rid, 200, "text/html; charset=utf-8", h) :- request(rid, "GET", "/poll/" ++ show(p)), poll_html(rid, p, h).
response(rid, 404, "text/plain; charset=utf-8", "not found") :- request(rid, "GET", "/poll/" ++ show(p)), not poll(p, _).
response(rid, 404, "text/plain; charset=utf-8", "not found") :- request(rid, "GET", p), p != "/", not poll_path(rid, _).
response(rid, 405, "text/plain; charset=utf-8", "method not allowed") :- request(rid, m, _), m != "GET", m != "POST".

// POST /polls
view new_poll(rid: int, q: str)
new_poll(rid, q) :- request(rid, "POST", "/polls"), form(rid, "question", q), q != "", len(q) <= 200.
key new_poll(rid).

response(rid, 400, "text/plain; charset=utf-8", "invalid poll") :- request(rid, "POST", "/polls"), not new_poll(rid, _).
redirect(rid, "/poll/" ++ show(rid)) :- new_poll(rid, _).

// next state
next poll(id, question) :- poll(id, question).
next poll(rid, q) :- new_poll(rid, q), not poll(rid, _).
