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
  // from the end: the line so far, the lines after it, and whether this is
  // still the end of s (where a "\n" ends the last line instead of starting one)
  let parts = fold chars(s) from ("", nil<str>, true) with (c, acc) =>
    if c == "\n" then ("", (if acc.1.1 then acc.1.0 else acc.0 :: acc.1.0), false)
    else (c ++ acc.0, acc.1.0, false) in
  if s == "" then nil<str> else parts.0 :: parts.1.0.
