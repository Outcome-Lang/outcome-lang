// integers from a path, a form and a message
input  request(rid: int, method: str, path: str)
input  segment(rid: int, pos: int, seg: str)
input  form(rid: int, key: str, value: str)
output response(rid: int, status: int, ctype: str, body: str) {
  key rid.
}

route GET "/n/{id: int}" {
  response(rid, 200, "text/plain", "one more is " ++ show(id + 1)).
  bad: response(rid, 400, "text/plain", "no number").
}

route POST "/n" form(id: int) {
  response(rid, 200, "text/plain", "one more is " ++ show(id + 1)).
  bad: response(rid, 400, "text/plain", "no number").
}

otherwise {
  response(rid, 404, "text/plain", "not found").
}

from client n(id: int).
to client more(id: int).
more(rid, c, id + 1) :- n(rid, c, id).
