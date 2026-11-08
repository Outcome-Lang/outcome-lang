// app.ol: a small polling web app.

input request(rid: int, method: str, path: str)
input segment(rid: int, pos: int, seg: str)
input form(rid: int, key: str, value: str)

state poll(id: int, question: str)
state option(id: int, poll_id: int, label: str, votes: int)

view poll_id(rid: int, p: int)
view opt_id(rid: int, o: int)
view poll_exists(rid: int)
view poll_rows(rid: int, rows: list<(int, str)>)
view options(rid: int, p: int, rows: list<(int, str, int)>)
view poll_page(rid: int, html: str)
view new_poll(rid: int, q: str)
view new_option(rid: int, p: int, l: str)
view vote_of(rid: int, p: int, o: int)

output response(rid: int, status: int, ctype: str, body: str)
output redirect(rid: int, location: str)

always poll(id, question) => question != "" && len(question) <= 200.
always option(id, poll_id, label, votes) => label != "" && len(label) <= 50 && votes >= 0.

key poll(id).
key option(id).
key poll_id(rid).
key opt_id(rid).
key poll_exists(rid).
key poll_rows(rid).
key options(rid, p).
key poll_page(rid).
key new_poll(rid).
key new_option(rid).
key vote_of(rid).
key response(rid).
key redirect(rid).
answers request(rid) by response(rid), redirect(rid).

// --- views

poll_id(rid, p) :- segment(rid, 1, ps), p = int(ps).
opt_id(rid, o) :- segment(rid, 3, os), o = int(os).
poll_exists(rid) :- poll_id(rid, p), poll(p, _).
poll_rows(rid, collect((id, question))) :- request(rid, "GET", "/"), poll(id, question).
options(rid, p, collect((id, label, votes))) :- request(rid, "GET", "/poll"), poll_id(rid, p), poll(p, _), option(id, p, label, votes).
poll_page(rid, html) :- request(rid, "GET", "/poll"), poll_id(rid, p), poll(p, q), options(rid, p, rows), html = poll_html(p, q, rows).
poll_page(rid, html) :- request(rid, "GET", "/poll"), poll_id(rid, p), poll(p, q), not options(rid, p, _), html = poll_html(p, q, nil<(int, str, int)>).
new_poll(rid, q) :- request(rid, "POST", "/polls"), form(rid, "question", q), q != "", len(q) <= 200.
new_option(rid, p, l) :- request(rid, "POST", "/poll"), poll_id(rid, p), segment(rid, 2, "options"), poll(p, _), form(rid, "label", l), l != "", len(l) <= 50.
vote_of(rid, p, o) :- request(rid, "POST", "/poll"), poll_id(rid, p), segment(rid, 2, "vote"), opt_id(rid, o), poll(p, _), option(o, p, _, _).

// --- responses

response(rid, 200, "text/html; charset=utf-8", home_html(rows)) :- request(rid, "GET", "/"), poll_rows(rid, rows).
response(rid, 200, "text/html; charset=utf-8", home_html(nil<(int, str)>)) :- request(rid, "GET", "/"), not poll_rows(rid, _).
response(rid, 200, "text/html; charset=utf-8", h) :- request(rid, "GET", "/poll"), poll_page(rid, h).
response(rid, 404, "text/plain; charset=utf-8", "no such poll") :- request(rid, "GET", "/poll"), not poll_page(rid, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid poll") :- request(rid, "POST", "/polls"), not new_poll(rid, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid option") :- request(rid, "POST", "/poll"), poll_exists(rid), segment(rid, 2, "options"), not new_option(rid, _, _), not vote_of(rid, _, _).
response(rid, 404, "text/plain; charset=utf-8", "no such poll") :- request(rid, "POST", "/poll"), segment(rid, 2, "options"), not poll_exists(rid), not new_option(rid, _, _), not vote_of(rid, _, _).
response(rid, 404, "text/plain; charset=utf-8", "no such poll") :- request(rid, "POST", "/poll"), segment(rid, 2, "vote"), not vote_of(rid, _, _), not new_option(rid, _, _).
response(rid, 404, "text/plain; charset=utf-8", "not found") :- request(rid, "POST", "/poll"), segment(rid, 2, _), not segment(rid, 2, "options"), not segment(rid, 2, "vote"), not new_option(rid, _, _), not vote_of(rid, _, _).
response(rid, 404, "text/plain; charset=utf-8", "not found") :- request(rid, "POST", "/poll"), not segment(rid, 2, _), not new_option(rid, _, _), not vote_of(rid, _, _).
response(rid, 404, "text/plain; charset=utf-8", "not found") :- request(rid, "GET", p), p != "/", p != "/poll".
response(rid, 404, "text/plain; charset=utf-8", "not found") :- request(rid, "POST", p), p != "/polls", p != "/poll".
response(rid, 405, "text/plain; charset=utf-8", "method not allowed") :- request(rid, m, _), m != "GET", m != "POST".

// --- redirects

redirect(rid, "/poll/" ++ show(rid)) :- new_poll(rid, _).
redirect(rid, "/poll/" ++ show(p)) :- new_option(rid, p, _), not new_poll(rid, _).
redirect(rid, "/poll/" ++ show(p)) :- vote_of(rid, p, _), not new_poll(rid, _), not new_option(rid, _, _).

// --- state

next poll(id, question) :- poll(id, question).
next poll(rid, question) :- new_poll(rid, question), not poll(rid, _).
next option(id, p, label, votes) :- option(id, p, label, votes), not vote_of(_, p, id).
next option(id, p, label, votes + 1) :- option(id, p, label, votes), vote_of(_, p, id).
next option(rid, p, label, 0) :- new_option(rid, p, label), not option(rid, _, _, _).

// --- pages

fn link_row(r: (int, str)) =
  "<li><a href=\"/poll/" ++ show(r.0) ++ "\">" ++ escape(r.1) ++ "</a></li>".

fn home_list(rows: list<(int, str)>) =
  join(fold rows from nil<str> with (r, acc) => link_row(r) :: acc).

fn home_html(rows: list<(int, str)>) =
  "<!doctype html><html><head><meta charset=\"utf-8\"><title>polls</title></head><body>"
  ++ "<h1>polls</h1>"
  ++ "<form method=\"post\" action=\"/polls\"><input name=\"question\" maxlength=\"200\"><button>new poll</button></form>"
  ++ "<ul>" ++ home_list(rows) ++ "</ul>"
  ++ "</body></html>".

fn option_row(p: int, o: (int, str, int)) =
  "<li>" ++ escape(o.1.0) ++ ": " ++ show(o.1.1) ++ " votes <form method=\"post\" action=\"/poll/"
  ++ show(p) ++ "/vote/" ++ show(o.0) ++ "\"><button>vote</button></form></li>".

fn options_list(p: int, rows: list<(int, str, int)>) =
  join(fold rows from nil<str> with (o, acc) => option_row(p, o) :: acc).

fn poll_html(p: int, q: str, rows: list<(int, str, int)>) =
  "<!doctype html><html><head><meta charset=\"utf-8\"><title>" ++ escape(q) ++ "</title></head><body>"
  ++ "<h1>" ++ escape(q) ++ "</h1>"
  ++ "<ul>" ++ options_list(p, rows) ++ "</ul>"
  ++ "<form method=\"post\" action=\"/poll/" ++ show(p) ++ "/options\"><input name=\"label\" maxlength=\"50\"><button>add option</button></form>"
  ++ "</body></html>".
