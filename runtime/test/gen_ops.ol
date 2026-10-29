// gen_agrees: every primitive the generated code calls (runtime/gen/rt.ml)
// and every shape the generator emits (joins, negation, aggregates,
// recursion, next state), on random inputs including edge-case integers.
input  n(a: int, b: int)
input  s(x: str, y: str)
state  e(a: int, b: int)
state  kept(a: int, b: str, c: int)
output r(op: str, v: int)
output t(op: str, v: str)
output l(op: str, v: list<str>)
output q(op: str, v: bool)
output gc(k: int, c: int)
output glo(k: int, v: int)
output ghi(k: int, v: int)
output gxs(k: int, xs: list<(int, int)>)

r("add", a + b) :- n(a, b).
r("sub", a - b) :- n(a, b).
r("mul", a * b) :- n(a, b).
r("div", a / b) :- n(a, b).
r("mod", a % b) :- n(a, b).
r("half", a / 2) :- n(a, _).
// fused arithmetic (PArith): intermediate values past 63 bits, results in range
r("hash", (a * 2862933555777941757 + b * 3202034522624059733 + 1013904223) % 4611686018427387847) :- n(a, b).
r("wide", (a * b * 3 - b) / 7 + (a - b) % 5) :- n(a, b).
r("neg", -a) :- n(a, _).
q("lt", a < b) :- n(a, b).
q("le", a <= b) :- n(a, b).
q("eq", a == b) :- n(a, b).
q("and", a < b && b < 3) :- n(a, b).
q("or", a < b || b < 3) :- n(a, b).
t("show", show(a)) :- n(a, _).
t("fromb", from_byte(a)) :- n(a, _).
r("byte", byte(x, a)) :- s(x, _), n(a, _).
t("slice", slice(x, a, b)) :- s(x, _), n(a, b).
t("slicec", slice_chars(x, a, b)) :- s(x, _), n(a, b).
r("find", find(x, y, a)) :- s(x, y), n(a, _).
r("find2", find(x, y)) :- s(x, y).
l("split", split(x, y)) :- s(x, y).
t("repeat", repeat(x, a % 7)) :- s(x, _), n(a, _).
t("cat", x ++ y) :- s(x, y).
t("chain", "<" ++ x ++ "&" ++ escape(y) ++ x ++ show(a)) :- s(x, y), n(a, _).
q("pre", starts_with(x, y)) :- s(x, y).
q("seq", x == y) :- s(x, y).
r("len", len(x)) :- s(x, _).
r("clen", length(x)) :- s(x, _).
t("esc", escape(x)) :- s(x, _).
t("low", lower(x)) :- s(x, _).
t("up", upper(x)) :- s(x, _).
l("chars", chars(x)) :- s(x, _).
l("rev", rev(chars(x))) :- s(x, _).
t("join", join(split(x, y))) :- s(x, y).
r("int", v) :- s(x, _), some(v) = int(x).

// negation and a join on the first column
r("only", a) :- n(a, _), not e(a, _).
r("both", c) :- n(a, b), e(a, c), c != b.

// aggregates over groups
gc(k, count()) :- e(k, v), n(v, w).
glo(k, min(v)) :- e(k, v), n(v, w).
ghi(k, max(w)) :- e(k, v), n(v, w).
gxs(k, collect((v, w))) :- e(k, v), n(v, w).

// recursion: what e reaches, through n's pairs too
view reach(a: int, b: int)
reach(a, b) :- e(a, b).
reach(a, b) :- n(a, b).
reach(a, c) :- reach(a, b), e(b, c).
reach(a, c) :- reach(a, b), reach(b, c).
r("reach", a * 100 + b) :- reach(a, b).

next e(a, b) :- e(a, b), not n(a, b).
next e(b, a) :- n(a, b), a < 4.

// a copy rule: the in-place next table (GirGen.genh), with rows it already has
next kept(a, b, c) :- kept(a, b, c).
next kept(a, x, c) :- n(a, c), s(x, _).
r("kept", a + c) :- kept(a, _, c).
