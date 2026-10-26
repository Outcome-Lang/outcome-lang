// Poll state
state poll(id: int, question: str)
state option(id: int, poll_id: int, label: str, votes: int)

// Properties
always poll(id, q) => q != "" && len(q) <= 200.
always option(id, poll_id, label, votes) => label != "" && len(label) <= 50 && votes >= 0.

// Keys
key poll(id).
key option(id).

// Answers
answers request(rid) by response(rid), redirect(rid).

// Views for collecting data
view all_polls(rows: list<(int, str)>)
all_polls(collect((id, question))) :- poll(id, question).

view poll_detail(poll_id: int, question: str, options: list<(int, str, int)>)
poll_detail(poll_id, question, collect((oid, label, votes))) :- poll(poll_id, question), option(oid, poll_id, label, votes).

// New poll view
view new_poll_id(rid: int)
new_poll_id(rid) :- request(rid, "POST", "/polls"), form(rid, "question", question), question != "", len(question) <= 200.

// New option view
view new_option_id(rid: int)
new_option_id(rid) :- request(rid, "POST", _), segment(rid, 0, "poll"), segment(rid, 1, poll_id_str), segment(rid, 2, "options"), form(rid, "label", label), label != "", len(label) <= 50, poll(int(poll_id_str), _).

// Voting option view
view voting_option(option_id: int, poll_id: int)
voting_option(option_id, poll_id) :- request(rid, "POST", _), segment(rid, 0, "poll"), segment(rid, 1, poll_id_str), segment(rid, 2, "vote"), segment(rid, 3, option_id_str), poll_id = int(poll_id_str), option_id = int(option_id_str), poll(poll_id, _), option(option_id, poll_id, _, _).

// Keep existing polls
next poll(id, question) :- poll(id, question), not new_poll_id(id).

// Create new poll
next poll(rid, question) :- request(rid, "POST", "/polls"), form(rid, "question", question), question != "", len(question) <= 200.

// Keep existing options
next option(id, poll_id, label, votes) :- option(id, poll_id, label, votes), not new_option_id(id), not voting_option(id, _).

// Create new option
next option(rid, poll_id, label, 0) :- request(rid, "POST", _), segment(rid, 0, "poll"), segment(rid, 1, poll_id_str), segment(rid, 2, "options"), form(rid, "label", label), label != "", len(label) <= 50, poll(int(poll_id_str), _).

// Update vote
next option(id, poll_id, label, votes + 1) :- voting_option(id, poll_id), option(id, poll_id, label, votes).

// Redirects
redirect(rid, "/poll/" ++ show(rid)) :- new_poll_id(rid).
redirect(rid, "/poll/" ++ poll_id_str) :- request(rid, "POST", _), segment(rid, 0, "poll"), segment(rid, 1, poll_id_str), segment(rid, 2, "options"), form(rid, "label", label), label != "", len(label) <= 50, poll(int(poll_id_str), _).
redirect(rid, "/poll/" ++ poll_id_str) :- voting_option(_, poll_id), segment(rid, 0, "poll"), segment(rid, 1, poll_id_str), segment(rid, 2, "vote"), segment(rid, 3, _).

// Helper: build poll list links
view poll_links(html: str)
poll_links(html) :- all_polls(rows),
  html = join(fold rows from nil<str> with (r, acc) => "<a href=\"/poll/" ++ show(r.0) ++ "\">" ++ escape(r.1) ++ "</a>" :: acc).

// Helper: build option list items using raw string for single quotes
view option_items(poll_id_str: str, items: str)
option_items(poll_id_str, items) :- poll_detail(_, _, opts),
  items = join(fold opts from nil<str> with (o, acc) => "<li>" ++ escape(o.1) ++ ": " ++ show(o.2) ++ " votes <form method=\"post\" action=\"/poll/" ++ poll_id_str ++ "/vote/" ++ show(o.0) ++ '\'><button>vote</button></form></li>' :: acc).

// Home page
view home_html(rid: int, html: str)
home_html(rid, html) :- request(rid, "GET", "/"), poll_links(links), links != "",
  html = "<!DOCTYPE html><html><head><meta charset=\"utf-8\"></head><body><h1>Polls</h1><form method=\"post\" action=\"/polls\"><input name=\"question\" placeholder=\"New poll question\"><button>Create</button></form>" ++ links ++ "</body></html>".

home_html(rid, html) :- request(rid, "GET", "/"), not poll_links(_),
  html = "<!DOCTYPE html><html><head><meta charset=\"utf-8\"></head><body><h1>Polls</h1><form method=\"post\" action=\"/polls\"><input name=\"question\" placeholder=\"New poll question\"><button>Create</button></form><p>No polls yet.</p></body></html>".

response(rid, 200, "text/html; charset=utf-8", html) :- home_html(rid, html).

// Poll detail page using raw string for single quotes
view poll_html(rid: int, html: str)
poll_html(rid, html) :- request(rid, "GET", p), segment(rid, 0, "poll"), segment(rid, 1, poll_id_str), poll(int(poll_id_str), question), poll_detail(int(poll_id_str), question, options),
  let items = join(fold options from nil<str> with (o, acc) => "<li>" ++ escape(o.1) ++ ": " ++ show(o.2) ++ " votes <form method=\"post\" action=\"/poll/" ++ poll_id_str ++ "/vote/" ++ show(o.0) ++ '\'><button>vote</button></form></li>' :: acc),
  html = "<!DOCTYPE html><html><head><meta charset=\"utf-8\"></head><body><h1>" ++ escape(question) ++ "</h1><ul>" ++ items ++ "</ul><form method=\"post\" action=\"/poll/" ++ poll_id_str ++ "/options\"><input name=\"label\" placeholder=\"New option\"><button>Add</button></form></body></html>".

response(rid, 200, "text/html; charset=utf-8", html) :- poll_html(rid, html).

// 404 for unknown poll GET
response(rid, 404, "text/plain; charset=utf-8", "not found") :- request(rid, "GET", p), starts_with(p, "/poll/"), segment(rid, 0, "poll"), segment(rid, 1, poll_id_str), not poll(int(poll_id_str), _).

// 400 for invalid poll creation
response(rid, 400, "text/plain; charset=utf-8", "invalid poll") :- request(rid, "POST", "/polls"), not form(rid, "question", _).
response(rid, 400, "text/plain; charset=utf-8", "invalid poll") :- request(rid, "POST", "/polls"), form(rid, "question", question), question = "".
response(rid, 400, "text/plain; charset=utf-8", "invalid poll") :- request(rid, "POST", "/polls"), form(rid, "question", question), len(question) > 200.

// 400 for invalid option creation
response(rid, 400, "text/plain; charset=utf-8", "invalid option") :- request(rid, "POST", _), segment(rid, 0, "poll"), segment(rid, 1, _), segment(rid, 2, "options"), not form(rid, "label", _).
response(rid, 400, "text/plain; charset=utf-8", "invalid option") :- request(rid, "POST", _), segment(rid, 0, "poll"), segment(rid, 1, _), segment(rid, 2, "options"), form(rid, "label", label), label = "".
response(rid, 400, "text/plain; charset=utf-8", "invalid option") :- request(rid, "POST", _), segment(rid, 0, "poll"), segment(rid, 1, _), segment(rid, 2, "options"), form(rid, "label", label), len(label) > 50.

// 404 for poll not found when adding option
response(rid, 404, "text/plain; charset=utf-8", "not found") :- request(rid, "POST", _), segment(rid, 0, "poll"), segment(rid, 1, poll_id_str), segment(rid, 2, "options"), not poll(int(poll_id_str), _).

// 404 for invalid option vote
response(rid, 404, "text/plain; charset=utf-8", "not found") :- request(rid, "POST", _), segment(rid, 0, "poll"), segment(rid, 1, _), segment(rid, 2, "vote"), segment(rid, 3, _), not voting_option(_, _).

// 404 for unknown paths
response(rid, 404, "text/plain; charset=utf-8", "not found") :- request(rid, "GET", p), p != "/", p != "/polls", not starts_with(p, "/poll/").
response(rid, 404, "text/plain; charset=utf-8", "not found") :- request(rid, "POST", p), p != "/polls", not starts_with(p, "/poll/").

// 405 for non-GET/POST methods
response(rid, 405, "text/plain; charset=utf-8", "method not allowed") :- request(rid, m, _), m != "GET", m != "POST".