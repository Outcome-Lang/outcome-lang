// One guarded stock mutation; most rows should be irrelevant to each tick.
input adjust(rid: int, sku: int, delta: int) { checked key sku. }
output adjusted(rid: int, ok: bool, qty: int)
state stock(sku: int, qty: int) { key sku. }

view accepted(sku: int, qty: int) { key sku. }
accepted(s, q + d) :- adjust(_, s, d), stock(s, q), q + d >= 0.
next stock(s, q) :- stock(s, q), not accepted(s, _).
next stock(s, q) :- accepted(s, q).
adjusted(r, true, q) :- adjust(r, s, _), accepted(s, q).
adjusted(r, false, q) :- adjust(r, s, _), stock(s, q), not accepted(s, _).
adjusted(r, false, -1) :- adjust(r, s, _), not stock(s, _).
