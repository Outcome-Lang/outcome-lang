state poll(id: int, question: str)

view poll_list(rid: int, items: list<int>)
poll_list(rid, collect(id)) :-
  request(rid, "GET", "/"), poll(id, question).

output response(rid: int, status: int, ctype: str, body: str)
key poll(id).
answers request(rid) by response(rid), redirect(rid).

always poll(id, question) => question != "" && len(question) <= 200.

next poll(id, question) :- poll(id, question), not touched(id).

response(rid, 200, "text/html; charset=utf-8", body) :-
  poll_list(rid, items),
  body = "hello".