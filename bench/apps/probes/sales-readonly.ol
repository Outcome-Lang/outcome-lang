// Diagnostic ablation ONLY: sales-read with no mutation rules.
// Same seeded purchase rows and read outputs; not a sales-change replacement.
input sales(rid: int, account: int)
output total(rid: int, status: int, amount: int)
state purchase(oid: int, account: int, status: int, amount: int) { key oid. keep. }
view amounts(rid: int, status: int, rows: list<(int, int)>)
amounts(r, s, collect((o, a))) :- sales(r, c), purchase(o, c, s, a).
total(r, s, fold xs from 0 with (x, acc) => acc + x.1) :- amounts(r, s, xs).
