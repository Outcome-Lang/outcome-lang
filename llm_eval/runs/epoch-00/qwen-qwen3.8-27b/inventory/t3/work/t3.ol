input request(rid: int, method: str, path: str)
input form(rid: int, key: str, value: str)
state s(name: str, v: int)
output response(rid: int, status: int, ctype: str, body: str)
key s(name).
key response(rid).
answers request(rid) by response(rid).
fn is_digit(c: str) = c == "0" || c == "1" || c == "2" || c == "3" || c == "4" || c == "5" || c == "6" || c == "7" || c == "8" || c == "9".
fn amount(s: str) =
  let cs = chars(s) in
  let ok = fold cs from true with (c, b) => b && is_digit(c) in
  let n = fold cs from 0 with (c, acc) => acc * 10 + int(c) in
  (ok && s != "" && (s != "0" || len(s) == 1), n).
next s(name, n) :- request(rid, "POST", _), form(rid, "name", name), form(rid, "q", q), n = amount(q).1, amount(q).0, not s(name, _).
next s(name, v) :- request(rid, _, _), s(name, v), not form(rid, "name", name).
response(rid, 200, "t", "x") :- request(rid, _, _).
