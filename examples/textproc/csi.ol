// Text processing with the byte-string built-ins: a terminal's cursor
// sequences and a line-oriented form field, parsed in the program itself.
//
//   POST /move  seq="\e[12;34H"      moves the cursor (row 12, column 34)
//   POST /rows  text="a,b\nc,d\n..."  splits lines and takes fields
//
// `ol check` proves the properties below: the cursor stays on an 80x24
// screen whatever the sequence says, every reply is 200 or 400, and every
// request is answered exactly once. (The checker treats the string
// operations as opaque: it proves these from the rules' conditions.)

input  request(rid: int, method: str, path: str)
input  form(rid: int, key: str, value: str)
output response(rid: int, status: int, ctype: str, body: str)

key response(rid).
answers request(rid) by response(rid).

fn clamp(v: int, lo: int, hi: int) = if v < lo then lo else if v > hi then hi else v.

// ESC [ row ; col H, 1-based, clamped to the screen. byte(s, i) is -1 past
// the end, so a short string fails the tests instead of going wrong.
view move(rid: int, row: int, col: int)
move(rid, row, col) :-
  request(rid, "POST", "/move"), form(rid, "seq", s),
  byte(s, 0) == 27, byte(s, 1) == 91, byte(s, len(s) - 1) == 72,
  body = slice(s, 2, len(s) - 3),
  semi = find(body, ";"), semi >= 0,
  some(r) = int(slice(body, 0, semi)),
  some(c) = int(slice(body, semi + 1, len(body))),
  row = clamp(r, 1, 24), col = clamp(c, 1, 80).

always move(rid, row, col) => row >= 1 && row <= 24 && col >= 1 && col <= 80.

// One screen line with an X in the cursor's column: padding by repeat, and
// the rest of the line cut with slice, so it is always 80 bytes.
fn line(col: int) = slice(repeat(" ", col - 1) ++ "X" ++ repeat(" ", 80), 0, 80).

// The second field of each line of a comma-separated text, numbered from 1.
// Numbering needs state carried from the first line on, so the fold (which
// takes a list from its last element) runs over rev(lines); its list then
// comes out last line first, and rev puts it back in order.
fn second(l: str) =
  let c = find(l, ",") in
  if c < 0 then "" else slice(l, c + 1, len(l)).

fn seconds(text: str) =
  let r = fold rev(split(text, "\n")) from (1, nil<str>)
          with (l, acc) => (acc.0 + 1, (show(acc.0) ++ ": " ++ second(l) ++ "\n") :: acc.1) in
  join(rev(r.1)).

view rows_req(rid: int, text: str)
rows_req(rid, t) :- request(rid, "POST", "/rows"), form(rid, "text", t).

response(rid, 200, "text/plain", line(col)) :- move(rid, _, col).
response(rid, 200, "text/plain", seconds(t)) :-
  rows_req(rid, t), not move(rid, _, _).
response(rid, 400, "text/plain", "bad request") :-
  request(rid, _, _), not move(rid, _, _), not rows_req(rid, _).

always response(rid, status, ctype, body) => status == 200 || status == 400.
