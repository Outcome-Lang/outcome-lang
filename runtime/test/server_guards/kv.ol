input  request(rid: int, method: str, path: str)
input  segment(rid: int, pos: int, seg: str)
input  form(rid: int, key: str, value: str)
input  time(rid: int, ms: int)
output response(rid: int, status: int, ctype: str, body: str) {
  key rid.
}

state note(id: int, text: str, at: int) {
  key id.
  keep.
}

view adding(rid: int, t: str)
adding(rid, t) :- request(rid, "POST", "/add"), form(rid, "t", t).
view adding_at(rid: int, t: str, ms: int)
adding_at(rid, t, ms) :- adding(rid, t), time(rid, ms).

on adding_at(rid, t, ms) {
  add note(rid, t, ms).
}

response(rid, 200, "text/plain; charset=utf-8", "added " ++ show(rid) ++ "\n") :- adding(rid, _).
response(rid, 400, "text/plain", "no t\n") :- request(rid, "POST", "/add"), not adding(rid, _).

view line(rid: int, id: int, l: str)
line(rid, id, show(id) ++ "=" ++ t ++ "@" ++ show(at) ++ "\n") :- request(rid, "GET", "/"), note(id, t, at).
type Row = (id: int, body: str).
view rows(rid: int, items: list<Row>)
rows(rid, collect((id: id, body: l))) :- line(rid, id, l).
fn page(items: list<Row>) = join(fold items from nil<str> with (x, acc) => x.body :: acc).
response(rid, 200, "text/plain; charset=utf-8", page(items)) :- request(rid, "GET", "/"), rows(rid, items).
response(rid, 200, "text/plain; charset=utf-8", "") :- request(rid, "GET", "/"), not rows(rid, _).
response(rid, 404, "text/plain", "not found\n") :- request(rid, m, p), p != "/", p != "/add".
response(rid, 405, "text/plain", "method not allowed\n") :- request(rid, m, "/"), m != "GET".
response(rid, 405, "text/plain", "method not allowed\n") :- request(rid, m, "/add"), m != "POST".
