input request(rid: int, method: str, path: str)
input segment(rid: int, pos: int, seg: str)
input form(rid: int, key: str, value: str)
output response(rid: int, status: int, ctype: str, body: str) { key rid. }

route POST "/x" form(`from`: from_s, `to`: to_s) {
  response(rid, 200, "text/plain", from_s ++ to_s).
  bad: response(rid, 400, "text/plain", "bad").
}
otherwise {
  response(rid, 404, "text/plain", "no").
}
