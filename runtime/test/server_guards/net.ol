// requests through the net port, and what came of them
input  request(rid: int, method: str, path: str)
input  form(rid: int, key: str, value: str)
output response(rid: int, status: int, ctype: str, body: str)

to net ask(id: int, q: str)
  post "https://api.example/ask"
  header "Authorization" = secret NET_KEY
  id from request.rid[path = "/ask"]
  q from form.value[key = "t"]
  when request[path = "/ask"], form[key = "t"], request.method[path = "/ask"], "POST".

state asked(id: int, text: str) { key id. keep. }
state got(id: int, text: str, status: int, body: str) { key id. keep. }
ask(rid, rid, t) :- request(rid, "POST", "/ask"), form(rid, "t", t).
add asked(rid, t) :- request(rid, "POST", "/ask"), form(rid, "t", t).
add got(id, t, s, b) :- ask_reply(_, id, t, s, b).

response(rid, 200, "text/plain", "sent\n") :- request(rid, "POST", "/ask").
view line(rid: int, id: int, l: str)
line(rid, id, t ++ " " ++ show(s) ++ " " ++ b ++ "\n") :- request(rid, "GET", _), got(id, t, s, b).
type Row = (id: int, body: str).
view rows(rid: int, items: list<Row>)
rows(rid, collect((id: id, body: l))) :- line(rid, id, l).
response(rid, 200, "text/plain", join(fold items from nil<str> with (x, acc) => x.body :: acc)) :- rows(rid, items).
response(rid, 200, "text/plain", "none\n") :- request(rid, "GET", _), not rows(rid, _).
