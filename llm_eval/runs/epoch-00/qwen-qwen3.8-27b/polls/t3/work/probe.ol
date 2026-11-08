// scratch: try answers with a big budget
input  request(rid: int, method: str, path: str)
input  segment(rid: int, pos: int, seg: str)
input  form(rid: int, key: str, value: str)
output response(rid: int, status: int, ctype: str, body: str)
output redirect(rid: int, location: str)

state poll(id: int, question: str)
state option(id: int, poll_id: int, label: str, votes: int)

view pollhit(rid: int, pid: int, q: str)
pollhit(rid, pid, q) :- segment(rid, 1, s), pid = int(s), poll(pid, q).

view goodq(rid: int, q: str)
goodq(rid, q) :- form(rid, "question", q), q != "", len(q) <= 200.

view votehit(rid: int, oid: int)
votehit(rid, oid) :- segment(rid, 1, s), pid = int(s), segment(rid, 3, t), oid = int(t), option(oid, pid, _, _).

response(rid, 200, "text/html; charset=utf-8", "A") :- request(rid, "GET", "/").
response(rid, 200, "text/html; charset=utf-8", "B") :- request(rid, "GET", p), p != "/", segment(rid, 0, "poll"), segment(rid, 1, s), pollhit(rid, pid, q), not segment(rid, 2, _).
response(rid, 404, "text/plain; charset=utf-8", "C") :- request(rid, "GET", p), p != "/", segment(rid, 0, "poll"), segment(rid, 1, s), not pollhit(rid, _, _), not segment(rid, 2, _).
response(rid, 404, "text/plain; charset=utf-8", "C") :- request(rid, "GET", p), p != "/", segment(rid, 0, "poll"), segment(rid, 1, _), segment(rid, 2, _).
response(rid, 404, "text/plain; charset=utf-8", "C") :- request(rid, "GET", p), p != "/", segment(rid, 0, "poll"), not segment(rid, 1, _).
response(rid, 404, "text/plain; charset=utf-8", "C") :- request(rid, "GET", p), p != "/", not segment(rid, 0, "poll").
redirect(rid, "/poll/" ++ s) :- request(rid, "POST", p), p != "/polls", segment(rid, 0, "poll"), segment(rid, 1, s), segment(rid, 2, "options"), pollhit(rid, pid, _).
response(rid, 404, "text/plain; charset=utf-8", "C") :- request(rid, "POST", p), p != "/polls", segment(rid, 0, "poll"), segment(rid, 1, s), segment(rid, 2, "options"), not pollhit(rid, _, _).
redirect(rid, "/poll/" ++ s) :- request(rid, "POST", p), p != "/polls", segment(rid, 0, "poll"), segment(rid, 1, s), segment(rid, 2, "vote"), segment(rid, 3, t), votehit(rid, oid).
response(rid, 404, "text/plain; charset=utf-8", "C") :- request(rid, "POST", p), p != "/polls", segment(rid, 0, "poll"), segment(rid, 1, s), segment(rid, 2, "vote"), segment(rid, 3, t), not votehit(rid, _).
response(rid, 404, "text/plain; charset=utf-8", "C") :- request(rid, "POST", p), p != "/polls", segment(rid, 0, "poll"), segment(rid, 1, s), segment(rid, 2, "vote"), not segment(rid, 3, _).
response(rid, 404, "text/plain; charset=utf-8", "C") :- request(rid, "POST", p), p != "/polls", not segment(rid, 0, "poll").
response(rid, 404, "text/plain; charset=utf-8", "C") :- request(rid, "POST", p), p != "/polls", segment(rid, 0, "poll"), not segment(rid, 1, _).
response(rid, 404, "text/plain; charset=utf-8", "C") :- request(rid, "POST", p), p != "/polls", segment(rid, 0, "poll"), segment(rid, 1, _), not segment(rid, 2, _).
response(rid, 404, "text/plain; charset=utf-8", "C") :- request(rid, "POST", p), p != "/polls", segment(rid, 0, "poll"), segment(rid, 1, _), not segment(rid, 2, "options"), not segment(rid, 2, "vote").
response(rid, 405, "text/plain; charset=utf-8", "D") :- request(rid, m, _), m != "GET", m != "POST".

key response(rid).
key redirect(rid).
answers request(rid) by response(rid), redirect(rid).
