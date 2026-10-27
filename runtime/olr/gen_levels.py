"""Writes the level-by-level layout rules into olr.ol.

ol rejects recursion through computed values, so the layout passes cannot
recurse over the box tree; instead each pass has one relation per depth of
the tree, from 0 (the root element) to LEVELS - 1. Boxes deeper than that
are not laid out (their deepest ancestor within the levels is laid out as
if it had no children).

Each level reads relations of its own (the boxes at that depth, their
items, their parents): those of a level deeper than the page stay empty,
so nothing of that level is evaluated again when the page changes. Every
rule starts with an atom indexed by what it binds first, so that an
incremental tick (IvmTick) rechecks a candidate by lookups.

    python gen_levels.py          rewrites the marked region of olr.ol
"""

import pathlib

LEVELS = 24

HERE = pathlib.Path(__file__).parent
BEGIN = "// ---- levels (written by gen_levels.py: edit it, not this) ----\n"
END = "// ---- end of levels ----\n"

KIDS3 = "list<((int, (int, int)), (str, (int, item3_t)))>"
KIDSB = "list<((int, (int, int)), (str, (int, (item3_t, int))))>"
NOKIDS = "nil<((int, (int, int)), (str, (int, (item3_t, int))))>"
RES = "(h: int, out: out_t)"


def levels() -> str:
    lines = []

    def w(s: str) -> None:
        lines.append(s)

    n = LEVELS

    w("// the boxes of each level, their items, and their parents")
    for l in range(n):
        w(f"view atd{l}(b: str, y: int)")
        w(f"atd{l}(b, y) :- atd({l}, b, y).")
        w(f"view kidp{l}(p: str, py: int, b: str, y: int)")
        w(f"kidp{l}(p, py, b, y) :- atd{l}(b, y), bpar(b, y, p, py).")
        w(f"view par{l}(b: str, y: int, p: str, py: int)")
        w(f"par{l}(b, y, p, py) :- kidp{l}(p, py, b, y).")
        w(f"view it2_{l}(b: str, y: int, x: item2_t)")
        w(f"it2_{l}(b, y, x) :- atd{l}(b, y), it2(b, y, x).")
        w(f"view it3_{l}(b: str, y: int, x: item3_t)")
        w(f"it3_{l}(b, y, x) :- atd{l}(b, y), it3(b, y, x).")

    w("")
    w("// pass 1, going down: inherited text properties")
    for l in range(n):
        w(f"view fnt{l}(b: str, y: int, h: inh_t)")
        if l == 0:
            w("fnt0(b, y, inherit(r, root_inh())) :- atd0(b, y), blr(b, y, r).")
        else:
            w(f"fnt{l}(b, y, inherit(r, h)) :- par{l}(b, y, p, py), fnt{l-1}(p, py, h), blr(b, y, r).")
    w("view fnt(b: str, y: int, h: inh_t)")
    for l in range(n):
        w(f"fnt(b, y, h) :- fnt{l}(b, y, h).")

    w("")
    w("// pass 2, going up: a box's own sizes from what its children add")
    for l in reversed(range(n)):
        w(f"view isz{l}(b: str, y: int, s: (int, (int, int)), k: kagg_t)")
        if l < n - 1:
            w(f"isz{l}(p, py, own_sizes(x, k), k) :- it2_{l}(p, py, x), kidsum{l+1}(p, py, ks), k = sum_kids(ks).")
            w(f"isz{l}(b, y, own_sizes(x, no_kids()), no_kids()) :- it2_{l}(b, y, x), not haskid(b, y).")
        else:
            w(f"isz{l}(b, y, own_sizes(x, no_kids()), no_kids()) :- it2_{l}(b, y, x).")
        if l > 0:
            w(f"view kidsum{l}(p: str, py: int, l: list<(str, (int, kagg_t))>)")
            w(f"kidsum{l}(p, py, collect((b, (y, add_kid(no_kids(), x, s))))) :- kidp{l}(p, py, b, y), "
              f"isz{l}(b, y, s, _), it2_{l}(b, y, x).")
    w("view isz(b: str, y: int, s: (int, (int, int)), k: kagg_t)")
    for l in range(n):
        w(f"isz(b, y, s, k) :- isz{l}(b, y, s, k).")

    w("")
    w("// pass 3, going down: each box's frame, from its parent's run")
    w(f"view kidsa0(l: {KIDS3})")
    w("kidsa0(collect((k, (b, (y, it))))) :- it3_0(b, y, it), dkey(b, y, k).")
    w("view frg0(g: list<(str, int, frame_t)>)")
    w("frg0(arun(root_frame(w, h), l)) :- kidsa0(l), vp(w, h).")
    w("view fr0(b: str, y: int, f: frame_t)")
    w("fr0(z.0, z.1.0, z.1.1) :- frg0(g), z in g.")
    for l in range(1, n):
        w(f"view kidsa{l}(p: str, py: int, l: {KIDS3})")
        w(f"kidsa{l}(p, py, collect((k, (b, (y, it))))) :- kidp{l}(p, py, b, y), it3_{l}(b, y, it), dkey(b, y, k).")
        w(f"view frg{l}(p: str, py: int, g: list<(str, int, frame_t)>)")
        w(f"frg{l}(p, py, arun(f, l)) :- fr{l-1}(p, py, f), kidsa{l}(p, py, l).")
        w(f"view fr{l}(b: str, y: int, f: frame_t)")
        w(f"fr{l}(b, y, z.1.1) :- par{l}(b, y, p, py), frg{l}(p, py, g), z in g, z.0 == b, z.1.0 == y.")

    w("")
    w("// pass 3, going up: each box closed (its height, its children's places)")
    for l in reversed(range(n)):
        w(f"view hb{l}(b: str, y: int, r: {RES})")
        if l < n - 1:
            w(f"hb{l}(b, y, brun(f, l)) :- fr{l}(b, y, f), kidsb{l+1}(b, y, l).")
            w(f"hb{l}(b, y, brun(f, {NOKIDS})) :- fr{l}(b, y, f), not haskid(b, y).")
        else:
            w(f"hb{l}(b, y, brun(f, {NOKIDS})) :- fr{l}(b, y, f).")
        if l > 0:
            w(f"view kidsb{l}(p: str, py: int, l: {KIDSB})")
            w(f"kidsb{l}(p, py, collect((k, (b, (y, (it, r.h)))))) :- kidp{l}(p, py, b, y), hb{l}(b, y, r), "
              f"it3_{l}(b, y, it), dkey(b, y, k).")
    w(f"view kidsb0(l: {KIDSB})")
    w("kidsb0(collect((k, (b, (y, (it, r.h)))))) :- hb0(b, y, r), it3_0(b, y, it), dkey(b, y, k).")
    w(f"view hbroot(r: {RES})")
    w("hbroot(brun(root_frame(w, h), l)) :- kidsb0(l), vp(w, h).")
    w(f"view hbr(b: str, y: int, r: {RES})")
    for l in range(n):
        w(f"hbr(b, y, r) :- hb{l}(b, y, r).")

    w("")
    w("// pass 4, going down: where each box is against the window, from where its")
    w("// parent is (the offsets of the box and every box above it that has one)")
    for l in range(n):
        w(f"view axl{l}(b: str, y: int, x: int, yy: int)")
        if l == 0:
            w("axl0(b, y, x, yy) :- atd0(b, y), rel(b, y, x, yy, _, _).")
            w("axl0(b, y, 0, 0) :- atd0(b, y), not rel(b, y, _, _, _, _).")
        else:
            w(f"axl{l}(b, y, px + x, pyy + yy) :- par{l}(b, y, p, py), axl{l-1}(p, py, px, pyy), rel(b, y, x, yy, _, _).")
            w(f"axl{l}(b, y, px, pyy) :- par{l}(b, y, p, py), axl{l-1}(p, py, px, pyy), not rel(b, y, _, _, _, _).")
    w("view axl(b: str, y: int, x: int, yy: int)")
    for l in range(n):
        w(f"axl(b, y, x, yy) :- axl{l}(b, y, x, yy).")
    return "\n".join(lines) + "\n"


def main() -> None:
    path = HERE / "olr.ol"
    src = path.read_text(encoding="utf-8")
    i = src.index(BEGIN) + len(BEGIN)
    j = src.index(END)
    path.write_text(src[:i] + levels() + src[j:], encoding="utf-8", newline="\n")
    print(f"olr.ol: {LEVELS} levels")


if __name__ == "__main__":
    main()
