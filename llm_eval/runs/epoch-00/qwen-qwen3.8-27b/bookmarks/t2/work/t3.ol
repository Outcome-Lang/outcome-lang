input request(rid: int, method: str, path: str)
output response(rid: int, status: int, ctype: str, body: str)

fn is_digits(s: str) = s != "" && fold chars(s) from true with (c, b) => b && c >= "0" && c <= "9".

view hit(id: int)
hit(id) :- request(rid, "POST", _), segment(rid, 0, "star"), segment(rid, 1, s), is_digits(s), id == int(s), not segment(rid, 2, _).

response(rid, 200, "text/plain; charset=utf-8",
  "s0=" ++ s0 ++ "|s1=" ++ s1 ++ "|int=" ++ show(int(s1)) ++ "|dig=" ++ show(if is_digits(s1) then 1 else 0)
) :- request(rid, "GET", "/x/y"), segment(rid, 0, s0), segment(rid, 1, s1).

response(rid, 200, "text/plain; charset=utf-8", "hit=" ++ show(id)) :- request(rid, "POST", _), hit(id).
response(rid, 200, "text/plain; charset=utf-8", "nohit") :- request(rid, "POST", _), not hit(_).
