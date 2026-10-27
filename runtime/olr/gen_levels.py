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
ELEVELS = 33  # the elements reach the root within 32 steps of its children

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

    def down(name: str, cols: str, vars_: str, root: list, step: list) -> None:
        """a relation going down the levels: its root rules (level 0) and its
        rules from the parent's (pvars: the parent's columns; {l}, {m} the
        level and the one above)"""
        for l in range(n):
            w(f"view {name}{l}(b: str, y: int, {cols})")
            for r in (root if l == 0 else step):
                w(r.format(l=l, m=l - 1))
        w(f"view {name}(b: str, y: int, {cols})")
        for l in range(n):
            w(f"{name}(b, y, {vars_}) :- {name}{l}(b, y, {vars_}).")

    w("")
    w("// translate() offsets of the box and those above it")
    down("tsl", "dx: int, dy: int", "dx, dy",
         ["tsl0(b, y, dx, dy) :- atd0(b, y), tr(b, y, dx, dy).",
          "tsl0(b, y, 0, 0) :- atd0(b, y), not tr(b, y, _, _)."],
         ["tsl{l}(b, y, px + dx, py2 + dy) :- par{l}(b, y, p, py), tsl{m}(p, py, px, py2), tr(b, y, dx, dy).",
          "tsl{l}(b, y, px, py2) :- par{l}(b, y, p, py), tsl{m}(p, py, px, py2), not tr(b, y, _, _)."])

    w("")
    w("// how many of the box and those above it are positioned (lifted over the rest)")
    down("lfl", "n: int", "n",
         ["lfl0(b, y, 1) :- atd0(b, y), posd(b, y).",
          "lfl0(b, y, 0) :- atd0(b, y), not posd(b, y)."],
         ["lfl{l}(b, y, k + 1) :- par{l}(b, y, p, py), lfl{m}(p, py, k), posd(b, y).",
          "lfl{l}(b, y, k) :- par{l}(b, y, p, py), lfl{m}(p, py, k), not posd(b, y)."])

    w("")
    w("// the least opacity of the box and those above it (nop(): none declared)")
    down("opl", "o: int", "o",
         ["opl0(b, y, o) :- atd0(b, y), opv(b, y, o).",
          "opl0(b, y, nop()) :- atd0(b, y), not opv(b, y, _)."],
         ["opl{l}(b, y, min2(k, o)) :- par{l}(b, y, p, py), opl{m}(p, py, k), opv(b, y, o).",
          "opl{l}(b, y, k) :- par{l}(b, y, p, py), opl{m}(p, py, k), not opv(b, y, _)."])

    w("")
    w("// how far the boxes above it are scrolled")
    down("sfl", "s: int", "s",
         ["sfl0(b, y, 0) :- atd0(b, y)."],
         ["sfl{l}(b, y, k + o) :- par{l}(b, y, p, py), sfl{m}(p, py, k), scv(p, py, o)."])

    w("")
    w("// the nearest value above (or on) the box of an inherited paint property")
    down("ivl", "p: str, v: str", "p, v",
         ["ivl0(b, y, p, v) :- atd0(b, y), ownip(b, y, p, v)."],
         ["ivl{l}(b, y, p, v) :- atd{l}(b, y), ownip(b, y, p, v).",
          "ivl{l}(b, y, q, v) :- par{l}(b, y, p, py), ivl{m}(p, py, q, v), not ownipp(b, y, q)."])

    w("")
    w("// the layer the box is in: its nearest scrolling box above, and that box's depth")
    down("lyl", "lk: str, ly: int, d: int", "lk, ly, d",
         ["lyl0(b, y, \"\", 0, -1) :- atd0(b, y)."],
         ["lyl{l}(b, y, p, py, d) :- par{l}(b, y, p, py), scroller(p, py), bdepth(p, py, d).",
          "lyl{l}(b, y, lk, ly, d) :- par{l}(b, y, p, py), lyl{m}(p, py, lk, ly, d), not scroller(p, py)."])

    w("")
    w("// the clips of the boxes above it in its layer (and the window's, in the")
    w("// window's layer): within a scrolling box, its own clips start again")
    down("cll", "x0: int, y0: int, x1: int, y1: int", "x0, y0, x1, y1",
         ["cll0(b, y, 0, 0, w, h) :- atd0(b, y), vp(w, h)."],
         ["cll{l}(b, y, 0, 0, far(), far()) :- par{l}(b, y, p, py), scroller(p, py).",
          "cll{l}(b, y, max2(a0, c0), max2(a1, c1), min2(a2, c2), min2(a3, c3)) :- par{l}(b, y, p, py), "
          "cll{m}(p, py, a0, a1, a2, a3), not scroller(p, py), clipper(p, py, c0, c1, c2, c3).",
          "cll{l}(b, y, a0, a1, a2, a3) :- par{l}(b, y, p, py), cll{m}(p, py, a0, a1, a2, a3), not scroller(p, py), "
          "not clipper(p, py, _, _, _, _)."])

    w("")
    w("// the elements by their depth in the app's tree (0: the app div's children),")
    w("// to 32 steps below them, and each one's ancestors there (the parent's, and")
    w("// the parent): the elements whose parents lead to the root, their")
    w("// ancestors, their depth (below the shell's three)")
    for l in range(ELEVELS):
        w(f"view erl{l}(k: str, y: int)")
        if l == 0:
            w('erl0(k, y) :- pn(k, y, "root", _, _, _).')
        else:
            w(f'erl{l}(k, y) :- pn(k, y, p, py, _, _), p != "root", erl{l-1}(p, py).')
            w(f"view ancl{l}(k: str, y: int, a: str, ay: int)")
            w(f'ancl{l}(k, y, p, py) :- erl{l}(k, y), pn(k, y, p, py, _, _).')
            if l > 1:
                w(f'ancl{l}(k, y, a, ay) :- erl{l}(k, y), pn(k, y, p, py, _, _), ancl{l-1}(p, py, a, ay).')
    for l in range(ELEVELS):
        w(f"reach(k, y) :- erl{l}(k, y).")
    for l in range(1, ELEVELS):
        w(f"anc(k, y, a, ay) :- ancl{l}(k, y, a, ay).")
    for l in range(ELEVELS):
        w(f"depth(k, y, {l + 3}) :- erl{l}(k, y).")

    w("")
    w("// document order: each box's path of keys from the root, the deepest first")
    down("bcl", "l: list<(int, (int, int, str, int))>", "l",
         ["bcl0(b, y, (d, key) :: nil<(int, (int, int, str, int))>) :- atd0(b, y), bdepth(b, y, d), bkey(b, y, key)."],
         ["bcl{l}(b, y, (d, key) :: k) :- par{l}(b, y, p, py), bcl{m}(p, py, k), bdepth(b, y, d), bkey(b, y, key)."])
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
