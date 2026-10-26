// Aggregates in a rule head (count, sum, min, max), and a to net request
// whose reply carries JSON fields (NAME_data): the built-in checker accepts
// them (test/run.ts checks every .ol file in the checkout).

input  request(rid: int, method: str, path: str)
input  form(rid: int, key: str, value: str)
output response(rid: int, status: int, ctype: str, body: str)

state  line(id: int, item: str, price: int)
state  todo(id: int, title: str, done: bool)
state  asked(id: int, q: str)
state  answered(id: int, text: str)

next line(id, i, p) :- line(id, i, p).
next todo(id, t, d) :- todo(id, t, d).

// one number for everything, and one per item
view open(n: int)
open(count()) :- todo(_, _, false).
view spent(item: str, total: int)
spent(i, sum(p)) :- line(_, i, p).
view cheapest(item: str, p: int)
cheapest(i, min(p)) :- line(_, i, p).
view dearest(p: int)
dearest(max(p)) :- line(_, _, p).

to net answer(id: int, question: str, model = "small")
  post "http://localhost:8799/v1/answer"
  question from form.value[key = "q"]
  id from request.rid
  when form[key = "q"], request[path = "/ask"], request.method[path = "/ask"], "POST", "q"
  reply json(answer: str, tokens: int).

answer(rid, rid, q) :- request(rid, "POST", "/ask"), form(rid, "q", q).
next asked(rid, q) :- request(rid, "POST", "/ask"), form(rid, "q", q).
next asked(id, q) :- asked(id, q).
next answered(id, a) :- answer_data(_, id, _, a, n), n >= 0, asked(id, _), not answered(id, _).
next answered(id, "(failed)") :- answer_reply(_, id, _, _, _), not answer_data(_, id, _, _, _), not answered(id, _).
next answered(id, t) :- answered(id, t).

response(rid, 200, "text/plain", show(n) ++ " open") :- request(rid, "GET", "/"), open(n).
response(rid, 200, "text/plain", show(p)) :- request(rid, "GET", "/max"), dearest(p).
