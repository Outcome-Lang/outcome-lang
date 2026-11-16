// A global count and total over a large table; one line opens or closes at a time.
// count() and sum() run as a collect of one tuple per line, then a fold.
input tally(rid: int)
input set_closed(rid: int, oid: int, closed: bool) { checked key oid. }
output counted(rid: int, open: int, total: int)
output acknowledged(rid: int, ok: bool)
state line(oid: int, account: int, amount: int) { key oid. keep. }
state closed(oid: int) { key oid. }

view open_lines(n: int)
open_lines(count()) :- line(o, _, _), not closed(o).
view open_total(t: int)
open_total(sum(a)) :- line(o, _, a), not closed(o).
counted(r, n, t) :- tally(r), open_lines(n), open_total(t).
view changed(oid: int)
changed(o) :- set_closed(_, o, _), line(o, _, _).
next closed(o) :- closed(o), not changed(o).
next closed(o) :- set_closed(_, o, true), line(o, _, _).
acknowledged(r, true) :- set_closed(r, o, _), changed(o).
acknowledged(r, false) :- set_closed(r, o, _), not changed(o).
