input request(rid: int, method: str, path: str)
output response(rid: int, status: int, ctype: str, body: str)

fn is_digit(c: str) = c == "0" || c == "1" || c == "2" || c == "3" || c == "4" || c == "5" || c == "6" || c == "7" || c == "8" || c == "9".
fn is_digits(s: str) = s != "" && fold chars(s) from true with (c, b) => b && is_digit(c).
fn f(x: str) = if is_digits(x) then 1 else 0.

response(rid, 200, "text/plain; charset=utf-8", show(f("123"))) :- request(rid, "GET", "/").
