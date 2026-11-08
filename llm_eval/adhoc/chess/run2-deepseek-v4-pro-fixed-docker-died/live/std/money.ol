// std/money.ol: amounts of money as whole cents (an int), exact.
//
//   use "std/money.ol".
//
// cents(s): the amount "12.34" (or "12.3", "12", "-0.50") as some(1234), and
//   none for anything else ("12.345", "1,000", "", ".", "12."): like int(s), it
//   does not make up an amount from part of the text.
// money(c): 1234 as "12.34" (and -50 as "-0.50").
// percent(c, bp): bp basis points (hundredths of a percent) of c, rounded to
//   the nearest cent, halves away from zero: percent(1999, 825) is 165, 8.25%.
// times(c, n): n of something that costs c.
//
// Cents are ints, so sums and comparisons are exact, and the checker reasons
// with them (linear arithmetic): a property like `total >= 0` is proved.

// The text, read from its end (fold takes a list from its last element): the
// digits since the end or the point, their place and number, the cents once a
// point is met, and whether it is still an amount.
fn cents_step(ch: str, st: (acc: int, place: int, count: int, frac: int, digits: int, point: bool, neg: bool, ok: bool)) =
  let d = match int(ch) with none => -1 | some(n) => n in
  if !st.ok || st.neg then
    // nothing may come before the sign
    (acc: st.acc, place: st.place, count: st.count, frac: st.frac, digits: st.digits, point: st.point, neg: st.neg, ok: false)
  else if d >= 0 then
    (acc: st.acc + d * st.place, place: st.place * 10, count: st.count + 1, frac: st.frac, digits: st.digits, point: st.point, neg: false, ok: true)
  else if ch == "." && !st.point then
    (acc: 0, place: 1, count: 0, frac: st.acc, digits: st.count, point: true, neg: false, ok: true)
  else if ch == "-" then
    (acc: st.acc, place: st.place, count: st.count, frac: st.frac, digits: st.digits, point: st.point, neg: true, ok: true)
  else
    (acc: st.acc, place: st.place, count: st.count, frac: st.frac, digits: st.digits, point: st.point, neg: st.neg, ok: false).

fn cents(s: str) =
  let st = fold chars(s) from (acc: 0, place: 1, count: 0, frac: 0, digits: 0, point: false, neg: false, ok: true)
    with (ch, st) => cents_step(ch, st) in
  let whole_ok = st.ok && st.count >= 1 in
  let point_ok = !st.point || (st.digits >= 1 && st.digits <= 2) in
  let c = st.acc * 100 + (if !st.point then 0 else if st.digits == 1 then st.frac * 10 else st.frac) in
  if whole_ok && point_ok then some(if st.neg then -c else c) else none<int>.

fn two(n: int) = if n < 10 then "0" ++ show(n) else show(n).

fn money(c: int) =
  let a = if c < 0 then -c else c in
  (if c < 0 then "-" else "") ++ show(a / 100) ++ "." ++ two(a % 100).

fn percent(c: int, bp: int) =
  let p = c * bp in
  if p >= 0 then (p + 5000) / 10000 else -((-p + 5000) / 10000).

fn times(c: int, n: int) = c * n.
