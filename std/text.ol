// std/text.ol: strings: white space, names, short codes, plurals, hashing.
//
//   use "std/text.ol".

fn is_space(c: str) = c == " " || c == "\t" || c == "\n".

// White space runs become one space; the ends are trimmed.
fn squash(s: str) =
  join((fold chars(s) from (nil<str>, false) with (c, acc) =>
          if is_space(c) then (acc.0, true)
          else (c :: (if acc.1 && acc.0 != nil<str> then " " :: acc.0 else acc.0), false)).0).

// How many characters are not white space.
fn visible(s: str) = fold chars(s) from 0 with (c, n) => if is_space(c) then n else n + 1.

// "1 player", "2 players".
fn plural(n: int, word: str) = show(n) ++ " " ++ word ++ (if n == 1 then "" else "s").

// A deterministic scramble of two numbers (for codes and shuffling): the
// same inputs always give the same number, from 0 to 1000000006.
fn mix(a: int, b: int) =
  let x = (a * 2862933555777941757 + b * 3202034522624059733 + 1013904223) % 4611686018427387847 in
  let y = (x * 3935559000370003845 + 2691343689449507681) % 4611686018427387847 in
  (y / 7) % 1000000007.

fn alphabet() = "ABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789".

// The i-th character of alphabet() (i from 0 to 35).
fn letter(i: int) =
  (fold chars(alphabet()) from (35, "") with (c, acc) => (acc.0 - 1, if acc.0 == i then c else acc.1)).1.

// A five-character code (letters and digits) from a number, as a room code.
fn code_of(x: int) =
  letter(x % 36) ++ letter((x / 36) % 36) ++ letter((x / 1296) % 36)
  ++ letter((x / 46656) % 36) ++ letter((x / 1679616) % 36).

// The lines of s, split at "\n" (a last "\n" does not start another line):
// lines("a\nb\n") is ["a", "b"], lines("a\n\nb") is ["a", "", "b"]. With
// x in lines(s) in a rule's body, the rule fires once per line, and
// (k, x) in enumerate(lines(s)) gives each line's number too.
fn lines(s: str) =
  if s == "" then nil<str>
  else
    let body = if slice(s, len(s) - 1, 1) == "\n" then slice(s, 0, len(s) - 1) else s in
    split(body, "\n").

// Remove leading and trailing ASCII white space (" ", "\t", "\n", "\r").
fn is_ws(c: str) = c == " " || c == "\t" || c == "\n" || c == "\r".
fn trim(s: str) =
  let left =
    (foldl chars(s) from (true, nil<str>) with (c, acc) =>
      if acc.0 && is_ws(c) then acc else (false, c :: acc.1)).1 in
  let both =
    (foldl left from (true, nil<str>) with (c, acc) =>
      if acc.0 && is_ws(c) then acc else (false, c :: acc.1)).1 in
  join(both).

// Pad s on the left with ch until its byte length is at least width.
fn pad_left(s: str, width: int, ch: str) =
  let missing = width - len(s) in
  if missing <= 0 then s else repeat(ch, missing) ++ s.

// Lenient decimal integer parser: trims whitespace and accepts leading zeros
// (e.g. "07" -> some(7), " -0042 " -> some(-42), "-0" -> some(0)).
fn strip_leading_zeros(s: str) =
  let p =
    foldl chars(s) from (true, nil<str>) with (c, acc) =>
      if acc.0 && c == "0" then acc else (false, c :: acc.1) in
  if p.0 then "0" else join(rev(p.1)).

fn int_lenient(s: str) =
  let t = trim(s) in
  if t == "" then none<int>
  else if starts_with(t, "-") then
    let rest = slice(t, 1, len(t) - 1) in
    if rest == "" then none<int>
    else
      let norm = strip_leading_zeros(rest) in
      if norm == "0" then some(0) else int("-" ++ norm)
  else
    int(strip_leading_zeros(t)).

// Format Unix epoch milliseconds as UTC ISO-8601 date ("YYYY-MM-DD") or
// timestamp ("YYYY-MM-DDTHH:MM:SSZ") using Howard Hinnant's civil-from-days algorithm.
fn pad2(n: int) = pad_left(show(n), 2, "0").
fn pad4(n: int) = pad_left(show(n), 4, "0").

fn utc_date(ms: int) =
  let sec = ms / 1000 in
  let z = (sec / 86400) + 719468 in
  let era = (if z >= 0 then z else z - 146096) / 146097 in
  let doe = z - era * 146097 in
  let yoe = (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365 in
  let y0 = yoe + era * 400 in
  let doy = doe - (365 * yoe + yoe / 4 - yoe / 100) in
  let mp = (5 * doy + 2) / 153 in
  let d = doy - (153 * mp + 2) / 5 + 1 in
  let m = mp + (if mp < 10 then 3 else -9) in
  let y = y0 + (if m <= 2 then 1 else 0) in
  pad4(y) ++ "-" ++ pad2(m) ++ "-" ++ pad2(d).

fn utc_datetime(ms: int) =
  let sec = ms / 1000 in
  let tod = ((sec % 86400) + 86400) % 86400 in
  let hh = tod / 3600 in
  let mm = (tod % 3600) / 60 in
  let ss = tod % 60 in
  utc_date(ms) ++ "T" ++ pad2(hh) ++ ":" ++ pad2(mm) ++ ":" ++ pad2(ss) ++ "Z".
