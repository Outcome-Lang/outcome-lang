// Dashboard for one account; order ID is the primary key, account is not.
input sales(rid: int, account: int)
input set_price(rid: int, oid: int, amount: int) { checked key oid. }
output total(rid: int, status: int, amount: int)
output acknowledged(rid: int, ok: bool)
state purchase(oid: int, account: int, status: int, amount: int) { key oid. }

view amounts(rid: int, status: int, rows: list<(int, int)>)
amounts(r, s, collect((o, a))) :- sales(r, c), purchase(o, c, s, a).
// Include order ID in the collection: equal amounts still count separately.
total(r, s, fold xs from 0 with (x, acc) => acc + x.1) :- amounts(r, s, xs).
view revised(oid: int, amount: int) { key oid. }
revised(o, a) :- set_price(_, o, a), a >= 0, purchase(o, _, _, _).
next purchase(o, c, s, a) :- purchase(o, c, s, a), not revised(o, _).
next purchase(o, c, s, a) :- purchase(o, c, s, _), revised(o, a).
acknowledged(r, true) :- set_price(r, o, _), revised(o, _).
acknowledged(r, false) :- set_price(r, o, _), not revised(o, _).
