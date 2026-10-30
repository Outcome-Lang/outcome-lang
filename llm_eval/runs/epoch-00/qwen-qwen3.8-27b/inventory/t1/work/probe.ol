input request(rid: int, method: str, path: str)
output response(rid: int, status: int, ctype: str, body: str)

fn digits(s: str) =
  fold chars(s) from 0 with (c, acc) =>
    if c >= "0" && c <= "9" then acc * 10 + (int(c) - int("0")) else -1.

response(rid, 200, "text/plain; charset=utf-8", show(int("5"))) :- request(rid, "GET", _).
