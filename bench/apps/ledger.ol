// Per-account count, total, smallest and largest amount over a large table,
// kept for every account; one amount changes at a time.
input stats(rid: int, account: int)
input set_amount(rid: int, oid: int, amount: int) { checked key oid. }
output figures(rid: int, n: int, total: int, lo: int, hi: int)
output acknowledged(rid: int, ok: bool)
state line(oid: int, account: int, amount: int) { key oid. }

view lines(account: int, n: int)
lines(c, count()) :- line(_, c, _).
view total(account: int, t: int)
total(c, sum(a)) :- line(_, c, a).
view lowest(account: int, a: int)
lowest(c, min(a)) :- line(_, c, a).
view highest(account: int, a: int)
highest(c, max(a)) :- line(_, c, a).
figures(r, n, t, lo, hi) :- stats(r, c), lines(c, n), total(c, t), lowest(c, lo), highest(c, hi).
view revised(oid: int, amount: int) { key oid. }
revised(o, a) :- set_amount(_, o, a), a >= 0, line(o, _, _).
next line(o, c, a) :- line(o, c, a), not revised(o, _).
next line(o, c, a) :- line(o, c, _), revised(o, a).
acknowledged(r, true) :- set_amount(r, o, _), revised(o, _).
acknowledged(r, false) :- set_amount(r, o, _), not revised(o, _).
