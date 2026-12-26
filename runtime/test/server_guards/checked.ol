// what checked_* answers at the ends of the range Wasm has for an int
input  request(rid: int, method: str, path: str)
input  form(rid: int, key: str, value: str)
output response(rid: int, status: int, ctype: str, body: str) { key rid. }

view pair(rid: int, a: int, b: int)
pair(rid, a, b) :- form(rid, "a", s), some(a) = int(s), form(rid, "b", t), some(b) = int(t).

fn word(r: option<int>) = match r with none => "none" | some(n) => show(n).

response(rid, 200, "text/plain",
  word(checked_add(a, b)) ++ " " ++ word(checked_sub(a, b)) ++ " " ++ word(checked_mul(a, b)) ++ " " ++ word(checked_neg(a))) :-
  pair(rid, a, b).
response(rid, 400, "text/plain", "two numbers") :- request(rid, _, _), not pair(rid, _, _).
