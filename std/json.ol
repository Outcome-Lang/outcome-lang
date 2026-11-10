// Bounded callers use join rather than repeated growing concatenations.
fn json_hex(n: int) = slice("0123456789abcdef", n, 1).
fn json_char(c: str) =
  let n = byte(c, 0) in
  if n == 34 then "\\\""
  else if n == 92 then "\\\\"
  else if n >= 0 && n < 32 then "\\u00" ++ json_hex(n / 16) ++ json_hex(n % 16)
  else c.
// Scan for each of the 34 escaped bytes. Ordinary text allocates no list
// per character; only matching delimiters split a string into chunks.
fn json_replace(s: str, old: str, replacement: str) =
  if find(s, old) < 0 then s else
  let p = fold split(s, old) from (nil<str>, true) with (part, acc) =>
    (part :: (if acc.1 then acc.0 else replacement :: acc.0), false) in join(p.0).
fn json_string_chunks(s: str) =
  let quoted = json_replace(json_replace(s, "\\", "\\\\"), "\"", "\\\"") in
  let escaped = fold [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,
                      16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31]
    from quoted with (n, acc) => json_replace(acc, from_byte(n), "\\u00" ++ json_hex(n / 16) ++ json_hex(n % 16)) in
  "\"" ++ escaped ++ "\"".
fn json_string_bytes(s: str) = "\"" ++ join(fold chars(s) from nil<str> with (c, acc) => json_char(c) :: acc) ++ "\"".
fn json_string(s: str) = json_string_chunks(s).
fn json_bool(b: bool) = if b then "true" else "false".
fn json_array(xs: list<str>) =
  let p = fold xs from (nil<str>, true) with (x, acc) =>
    (x :: (if acc.1 then acc.0 else "," :: acc.0), false) in
  "[" ++ join(p.0) ++ "]".
fn json_member(name: str, value: str) = json_string(name) ++ ":" ++ value.
fn json_object(xs: list<str>) = let a = json_array(xs) in "{" ++ slice(a, 1, len(a) - 2) ++ "}".
