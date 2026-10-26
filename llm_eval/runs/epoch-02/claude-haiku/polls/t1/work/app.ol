// A polls server: polls with options and votes.

state poll(id: int, question: str).
state opt(id: int, poll: int, label: str, votes: int).

input request(rid: int, method: str, path: str).
input segment(rid: int, pos: int, seg: str).
input form(rid: int, key: str, value: str).

output response(rid: int, status: int, ctype: str, body: str).
output redirect(rid: int, location: str).

key poll(id).
key opt(id).

always poll(id, q) => q != "" && len(q) <= 200.
always opt(id, p, l, v) => l != "" && len(l) <= 50 && v >= 0.

fn page(body: str) = '<!doctype html><html><head><meta charset="utf-8"><title>polls</title></head><body>' ++ body ++ '</body></html>'.

fn link_item(r: (int, str)) = '<li><a href="/poll/' ++ show(r.0) ++ '">' ++ escape(r.1) ++ '</a></li>'.

fn link_items(rows: list<(int, str)>) = join(fold rows from nil<str> with (r, acc) => link_item(r) :: acc).

fn index_body(items: str) = '<h1>polls</h1><ul>' ++ items ++ '</ul><form method="post" action="/polls"><input name="question" maxlength="200"><button>create poll</button></form>'.

fn opt_item(pid: int, r: (int, (str, int))) = '<li>' ++ escape(r.1.0) ++ ': ' ++ show(r.1.1) ++ ' votes <form method="post" action="/poll/' ++ show(pid) ++ '/vote/' ++ show(r.0) ++ '"><button>vote</button></form></li>'.

fn opt_items(pid: int, rows: list<(int, (str, int))>) = join(fold rows from nil<str> with (r, acc) => opt_item(pid, r) :: acc).

fn poll_body(pid: int, q: str, items: str) = '<h1>' ++ escape(q) ++ '</h1><ul>' ++ items ++ '</ul><form method="post" action="/poll/' ++ show(pid) ++ '/options"><input name="label" maxlength="50"><button>add option</button></form>'.

// listing
view index_rows(rid: int, rows: list<(int, str)>)
index_rows(rid, collect((id, q))) :- request(rid, "GET", "/"), poll(id, q).

response(rid, 200, "text/html; charset=utf-8", page(index_body(link_items(rows)))) :- request(rid, "GET", "/"), index_rows(rid, rows).
response(rid, 200, "text/html; charset=utf-8", page(index_body(""))) :- request(rid, "GET", "/"), not index_rows(rid, _).

// poll page
view showpoll(rid: int, pid: int)
showpoll(rid, int(p)) :- request(rid, "GET", pth), pth != "/", segment(rid, 0, "poll"), segment(rid, 1, p), not segment(rid, 2, _).

view popts(pid: int, rows: list<(int, (str, int))>)
popts(p, collect((id, (l, v)))) :- opt(id, p, l, v).

response(rid, 200, "text/html; charset=utf-8", page(poll_body(pid, q, opt_items(pid, rows)))) :- request(rid, "GET", pth), pth != "/", showpoll(rid, pid), poll(pid, q), popts(pid, rows).
response(rid, 200, "text/html; charset=utf-8", page(poll_body(pid, q, ""))) :- request(rid, "GET", pth), pth != "/", showpoll(rid, pid), poll(pid, q), not popts(pid, _).
response(rid, 404, "text/plain; charset=utf-8", "not found") :- request(rid, "GET", pth), pth != "/", showpoll(rid, pid), not poll(pid, _).

// create a poll
view validpoll(rid: int, q: str)
validpoll(rid, q) :- request(rid, "POST", "/polls"), form(rid, "question", q), q != "", len(q) <= 200.

response(rid, 400, "text/plain; charset=utf-8", "invalid poll") :- request(rid, "POST", "/polls"), not validpoll(rid, _).
redirect(rid, "/poll/" ++ show(rid)) :- request(rid, "POST", "/polls"), validpoll(rid, _).
next poll(rid, q) :- validpoll(rid, q), not poll(rid, _).
next poll(id, q) :- poll(id, q).

// add an option
view optreq(rid: int, pid: int)
optreq(rid, int(p)) :- request(rid, "POST", pth), pth != "/polls", segment(rid, 0, "poll"), segment(rid, 1, p), segment(rid, 2, "options"), not segment(rid, 3, _).

view newopt(rid: int, pid: int, label: str)
newopt(rid, pid, l) :- optreq(rid, pid), form(rid, "label", l), l != "", len(l) <= 50, poll(pid, _).

response(rid, 404, "text/plain; charset=utf-8", "not found") :- request(rid, "POST", pth), pth != "/polls", segment(rid, 2, "options"), optreq(rid, pid), not poll(pid, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid option") :- request(rid, "POST", pth), pth != "/polls", segment(rid, 2, "options"), optreq(rid, pid), poll(pid, _), not newopt(rid, _, _).
redirect(rid, "/poll/" ++ show(pid)) :- request(rid, "POST", pth), pth != "/polls", segment(rid, 2, "options"), newopt(rid, pid, _).
next opt(rid, pid, l, 0) :- newopt(rid, pid, l), not opt(rid, _, _, _).
next opt(id, p, l, v) :- opt(id, p, l, v), not votereq(_, p, id).

// vote
view votereq(rid: int, pid: int, oid: int)
votereq(rid, int(p), int(o)) :- request(rid, "POST", pth), pth != "/polls", segment(rid, 0, "poll"), segment(rid, 1, p), segment(rid, 2, "vote"), segment(rid, 3, o), not segment(rid, 4, _).

response(rid, 404, "text/plain; charset=utf-8", "not found") :- request(rid, "POST", pth), pth != "/polls", segment(rid, 2, "vote"), votereq(rid, pid, oid), not opt(oid, pid, _, _).
redirect(rid, "/poll/" ++ show(pid)) :- request(rid, "POST", pth), pth != "/polls", segment(rid, 2, "vote"), votereq(rid, pid, oid), opt(oid, pid, _, _).
next opt(id, p, l, v + 1) :- votereq(rid, p, id), opt(id, p, l, v).

// other methods
response(rid, 405, "text/plain; charset=utf-8", "method not allowed") :- request(rid, m, _), m != "GET", m != "POST".

key response(rid).
key redirect(rid).

answers request(rid) by response(rid), redirect(rid)
  else response(rid, 404, "text/plain; charset=utf-8", "not found").
