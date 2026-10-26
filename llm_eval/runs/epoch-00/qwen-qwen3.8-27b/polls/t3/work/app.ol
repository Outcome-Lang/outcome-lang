// A small polling app over HTTP.

input request(rid: int, method: str, path: str)
input segment(rid: int, pos: int, seg: str)
input form(rid: int, key: str, value: str)
output response(rid: int, status: int, ctype: str, body: str)
output redirect(rid: int, location: str)

state poll(id: int, question: str)
state option(id: int, poll_id: int, label: str, votes: int)

always poll(id, question) => question != "" && len(question) <= 200.
always option(id, poll_id, label, votes) => label != "" && len(label) <= 50 && votes >= 0 && poll(poll_id, _).

key poll(id).
key option(id).
key response(rid).
key redirect(rid).
answers request(rid) by response(rid), redirect(rid).

// ---------------------------------------------------------------- path views

// The GET request is the page of poll p.
view poll_match(rid: int, p: int)
poll_match(rid, p) :- poll(p, _), request(rid, "GET", "/poll/" ++ show(p)).
key poll_match(rid).

// The POST request adds an option to poll p.
view opt_path(rid: int, p: int)
opt_path(rid, p) :- poll(p, _), request(rid, "POST", "/poll/" ++ show(p) ++ "/options").
key opt_path(rid).

// The POST request votes for option o of poll p.
view vote_path(rid: int, p: int, o: int)
vote_path(rid, p, o) :- option(o, p, _, _), request(rid, "POST", "/poll/" ++ show(p) ++ "/vote/" ++ show(o)).
key vote_path(rid).

// The POST request creates a poll with question q.
view new_poll(rid: int, q: str)
new_poll(rid, q) :- request(rid, "POST", "/polls"), form(rid, "question", q), q != "", len(q) <= 200.
key new_poll(rid).

// The POST request adds option l to poll p.
view new_opt(rid: int, p: int, l: str)
new_opt(rid, p, l) :- opt_path(rid, p), form(rid, "label", l), l != "", len(l) <= 50.
key new_opt(rid).

// Option id was voted for in this tick.
view voted(id: int)
voted(id) :- option(id, p, _, _), request(rid, "POST", "/poll/" ++ show(p) ++ "/vote/" ++ show(id)).
key voted(id).

// ---------------------------------------------------------------- page views

view home_rows(rid: int, rows: list<(int, str)>)
home_rows(rid, collect((id, question))) :- request(rid, "GET", "/"), poll(id, question).

view home_html(rid: int, html: str)
home_html(rid, page_home(nil<(int, str)>)) :- request(rid, "GET", "/"), not home_rows(rid, _).
home_html(rid, page_home(rows)) :- home_rows(rid, rows).

view opt_rows(p: int, rows: list<(int, str, int)>)
opt_rows(p, collect((id, label, votes))) :- option(id, p, label, votes).

view poll_html(rid: int, p: int, html: str)
poll_html(rid, p, page_poll(p, q, nil<(int, str, int)>)) :- poll_match(rid, p), poll(p, q), not opt_rows(p, _).
poll_html(rid, p, page_poll(p, q, rows)) :- poll_match(rid, p), poll(p, q), opt_rows(p, rows).

// ---------------------------------------------------------------- responses

response(rid, 200, "text/html; charset=utf-8", h) :- request(rid, "GET", "/"), home_html(rid, h).
response(rid, 200, "text/html; charset=utf-8", h) :- poll_match(rid, p), poll_html(rid, p, h).
response(rid, 404, "text/plain; charset=utf-8", "not found") :- request(rid, "GET", p), p != "/", not poll_match(rid, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid poll") :- request(rid, "POST", "/polls"), not new_poll(rid, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid option") :- opt_path(rid, p), not new_opt(rid, _).
response(rid, 404, "text/plain; charset=utf-8", "not found") :- request(rid, "POST", p), p != "/polls", not opt_path(rid, _), not vote_path(rid, _).
response(rid, 405, "text/plain; charset=utf-8", "method not allowed") :- request(rid, m, _), m != "GET", m != "POST".

redirect(rid, "/poll/" ++ show(rid)) :- new_poll(rid, q).
redirect(rid, "/poll/" ++ show(p)) :- new_opt(rid, p, l).
redirect(rid, "/poll/" ++ show(p)) :- vote_path(rid, p, o).

// ---------------------------------------------------------------- next state

next poll(id, question) :- poll(id, question).
next poll(rid, q) :- new_poll(rid, q), not poll(rid, _).
next option(id, poll_id, label, votes) :- option(id, poll_id, label, votes), not voted(id).
next option(id, poll_id, label, votes + 1) :- option(id, poll_id, label, votes), voted(id).
next option(rid, p, l, 0) :- new_opt(rid, p, l), not option(rid, _, _, _).

// ---------------------------------------------------------------- page builders

fn li_row(i: int, label: str, votes: int, pid: int) =
  "<li>" ++ escape(label) ++ ": " ++ show(votes) ++ " votes "
  ++ "<form method=\"post\" action=\"/poll/" ++ show(pid) ++ "/vote/" ++ show(i) ++ "\"><button>vote</button></form></li>".

fn page_home(rows: list<(int, str)>) =
  "<!doctype html><html><head><meta charset=\"utf-8\"><title>polls</title></head><body>"
  ++ "<h1>polls</h1>"
  ++ "<ul>"
  ++ join(fold rows from nil<str> with (r, acc) =>
       "<li><a href=\"/poll/" ++ show(r.0) ++ "\">" ++ escape(r.1) ++ "</a></li>" :: acc)
  ++ "</ul>"
  ++ "<form method=\"post\" action=\"/polls\"><input name=\"question\" maxlength=\"200\"><button>new poll</button></form>"
  ++ "</body></html>".

fn page_poll(p: int, q: str, rows: list<(int, str, int)>) =
  "<!doctype html><html><head><meta charset=\"utf-8\"><title>poll</title></head><body>"
  ++ "<h1>" ++ escape(q) ++ "</h1>"
  ++ "<ul>"
  ++ join(fold rows from nil<str> with (r, acc) =>
       li_row(r.0, r.1.0, r.1.1, p) :: acc)
  ++ "</ul>"
  ++ "<form method=\"post\" action=\"/poll/" ++ show(p) ++ "/options\"><input name=\"label\" maxlength=\"50\"><button>add option</button></form>"
  ++ "</body></html>".
