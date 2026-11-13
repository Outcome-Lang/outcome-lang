// olr.ol: draws a page given as facts (node, text, attr: what ol-dom.js would
// make a DOM of) with the page shell's stylesheet: the CSS cascade, layout,
// paint and hit tests, as one ol program. runtime/olr/README.md says how.
//
// Its host (ol-desktop --native) gives it, every tick, one window's page
// (the app's node, text and attr facts, as pnode, ptext and pattr),
// that window's size and the glyph widths it asked for, and at most one event;
// it draws what this derives, and hands the app the events this reports.

use "css.ol".
use "values.ol".
use "style.ol".
use "layout.ol".

// ---------- the shapes of things ----------

type len_t = (int, int).
type lrec_t = (disp: int, pos: int, dir: int, wrap: bool, grow: int, shrink: int, basis: len_t, ai: int, aself: int,
  jc: int, ji: int, jself: int, rgap: len_t, cgap: len_t, w: len_t, h: len_t, minw: len_t, minh: len_t, maxw: len_t,
  maxh: len_t, mt: len_t, mr: len_t, mb: len_t, ml: len_t, pt: len_t, pr: len_t, pb: len_t, pl: len_t, bt: int,
  br: int, bb: int, bl: int, bbox: bool, ovx: int, ovy: int, it: len_t, ir: len_t, ib: len_t, il: len_t,
  gcols: list<len_t>, grows: list<len_t>, gcs: int, gce: int, grs: int, gre: int, fs: (bool, len_t),
  lh: (bool, (len_t, len_t)), mono: (bool, bool), wt: (bool, int), ital: (bool, bool), ws: (bool, int), ta: (bool, int),
  tt: (bool, int), ls: (bool, len_t), sbw: int, sball: bool).
type inh_t = (fs: int, lhk: (int, int), mono: bool, wt: int, ital: bool, ws: int, ta: int, tt: int, ls: int).
type item1_t = (b: str, y: int, d: int, r: lrec_t).
type kagg_t = (n: int, smax: int, mmax: int, mmin: int, smin: int, sih: int, mih: int, inl: int, blk: int, rb: int,
  cb: int, g: int, srb: int, scb: int, ninl: int, nmb: int, nam: int).
type txt_t = (rwords: list<(str, int)>, total: int, min: int, space: int, lh: int).
type intrinsic_text_t = (total: int, min: int, lh: int).
type item2_t = (b: str, y: int, d: int, r: lrec_t, fs: int, txt: intrinsic_text_t).
type item3_t = (b: str, y: int, d: int, r: lrec_t, fs: int, inh: inh_t, sz: (int, int, int), k: kagg_t, txt: txt_t,
  tag: str).
type entry_t = (b: str, y: int, x: int, w: int, h: int, align: int, autoh: bool, mt: int, mb: int, bl: int).
type absent_t = (b: str, y: int, w: int, h: int, ins: (int, int, int, int), ml: int, mt: int, autoh: bool).
type fixed_t = (d: int, b: str, y: int, mode: int, role: int, x: int, yy: int, w: int, hdef: int, cl: int, ct: int,
  cw: int, pbv: int, ml: int, mr: int, mt: int, mb: int, minh: int, maxh: int, align: int, autoh: bool, ai: int,
  ji: int, ta: int, rgap: int, cgap: int, free: int, sgrow: int, sshrink: int, jgap: int, ins: (int, int, int, int),
  bl: int, br: int, bt: int, bb: int, scroll: bool, vcenter: bool, soft: bool, jc: int, nam: int, nmb: int).
type cur_t = (cx: int, cy: int, lineh: int, line: list<entry_t>, n: int, gcol: int, grow: int, rowy: int, rowh: int,
  abs: list<absent_t>, pm: int, fb: int).
type frame_t = (f: fixed_t, c: cur_t, cols: list<(int, int)>, rows: list<(int, int)>).
type closed_t = (b: str, y: int, role: int, w: int, h: int, ml: int, mr: int, mt: int, mb: int, align: int,
  autoh: bool, ins: (int, int, int, int), bl: int).
type out_t = (lays: list<(str, int, int, int, int, int)>, shifts: list<(str, int, int, int)>, fixes: list<(str, int, int)>,
  lines: list<(str, int, int, int, int, str, int)>, ext: list<(str, int, int, int)>).

// ---------- what the host gives ----------

input sheet(rid: int, css: str)                     // the page shell's stylesheet (when it changes)
input pnode(rid: int, kind: str, key: int, parent: str, pkey: int, pos: int, tag: str)
input ptext(rid: int, kind: str, key: int, value: str)
input pattr(rid: int, kind: str, key: int, name: str, value: str)

// ---------- the stylesheet ----------

// the user agent's stylesheet, before the page's
fn ua() = """
html, body, div, main, header, footer, section, nav, aside, article, form, ul, ol, li, p, h1, h2, h3, h4, h5, h6,
pre, blockquote, dl, dt, dd, fieldset, figure, figcaption, hr, address, details, summary, menu, legend,
dialog, center { display: block }
table { display: table }
thead { display: table-header-group } tbody { display: table-row-group } tfoot { display: table-footer-group }
tr { display: table-row }
td, th { display: table-cell; padding: 1px }
th { font-weight: bold; text-align: center }
td[colspan="2"], th[colspan="2"] { grid-column: span 2 } td[colspan="3"], th[colspan="3"] { grid-column: span 3 }
td[colspan="4"], th[colspan="4"] { grid-column: span 4 } td[colspan="5"], th[colspan="5"] { grid-column: span 5 }
td[colspan="6"], th[colspan="6"] { grid-column: span 6 }
head, script, style, template, title, meta, link, datalist, noscript { display: none }
[hidden] { display: none }
body { margin: 8px }
p, dl, pre, blockquote, figure { margin: 1em 0 }
ul, ol, menu { margin: 1em 0; padding-left: 40px }
dd { margin-left: 40px }
h1 { font-size: 2em; margin: 0.67em 0; font-weight: bold }
h2 { font-size: 1.5em; margin: 0.83em 0; font-weight: bold }
h3 { font-size: 1.17em; margin: 1em 0; font-weight: bold }
h4 { margin: 1.33em 0; font-weight: bold }
h5 { font-size: 0.83em; margin: 1.67em 0; font-weight: bold }
h6 { font-size: 0.67em; margin: 2.33em 0; font-weight: bold }
b, strong, th, dt { font-weight: bold }
i, em, cite, var, dfn { font-style: italic }
small, sub, sup { font-size: smaller }
code, kbd, pre, samp, tt { font-family: monospace }
pre, textarea { white-space: pre-wrap }
a { color: #0000ee; cursor: pointer }
hr { border: 1px solid #808080; margin: 0.5em 0 }
center { text-align: center }
button, input, select, textarea { display: inline-block; font-size: 13.33px; font-family: sans-serif; font-weight: normal;
  line-height: normal; color: #000; letter-spacing: normal; text-transform: none }
button { padding: 1px 6px; border: 2px solid #767676; background-color: #efefef; text-align: center; cursor: default }
input, select { padding: 1px 2px; border: 2px solid #767676; background-color: #fff; width: 150px; white-space: pre }
textarea { padding: 2px; border: 1px solid #767676; background-color: #fff; width: 180px }
input[type=checkbox], input[type=radio] { width: 13px; height: 13px; padding: 0; margin: 3px 3px 3px 4px }
option { display: none }
img { display: inline-block }
"""
.

// the current sheet: the one this tick brings, else the last one
view cur_sheet(css: str)
cur_sheet(css) :- sheet(_, css).
cur_sheet(css) :- st_sheet(css), not sheet(_, _).
state st_sheet(css: str)
next st_sheet(css) :- cur_sheet(css).

view sheet_blocks(l: list<(str, str)>)
sheet_blocks(blocks(uncomment(ua() ++ css))) :- cur_sheet(css).

view pblock(ri: int, pre: str, body: str)
pblock(ri, x.0, x.1) :- sheet_blocks(l), (ri, x) in enumerate(l), !starts_with(x.0, "@").

view psel(ri: int, si: int, s: str)
psel(ri, si, s1) :- pblock(ri, pre, _), (si, s) in enumerate(split_top(pre, ",")), s1 = trim(s), s1 != "".

view pselp(ri: int, si: int,
           p: (conds: list<(int, str, str, str)>, combs: list<(int, str)>, n: int, spec: int, pe: str))
// (selectors of pseudo-elements olr does not draw, as ::-webkit-scrollbar-thumb
// or ::placeholder, are left out: they would only be matched and ranked)
pselp(ri, si, p) :- psel(ri, si, s), p = selector(s), p.pe == "" || p.pe == "before" || p.pe == "after".

view pdecl(ri: int, di: int, prop: str, value: str, imp: bool)
pdecl(ri, di, d.0, d.1.0, d.1.1) :- pblock(ri, _, body), (di, s) in enumerate(split_top(body, ";")), d = decl(s), d.0 != "".

// The sheet compiled: a selector (si) of a rule (ri), its compounds'
// conditions and combinators, and the rule's declarations as longhands, in
// the order they were written.
view crule(ri: int, si: int, spec: int, pe: str, n: int)
view ccond(ri: int, si: int, ci: int, j: int, ty: str, a: str, b: str)
view ccomb(ri: int, si: int, ci: int, c: str)
view cdecl(ri: int, order: int, prop: str, value: str, imp: bool)

crule(ri, si, p.spec, p.pe, p.n) :- pselp(ri, si, p).
ccond(ri, si, x.0, j, x.1.0, x.1.1.0, x.1.1.1) :- pselp(ri, si, p), (j, x) in enumerate(p.conds).
ccomb(ri, si, x.0, x.1) :- pselp(ri, si, p), x in p.combs.
cdecl(ri, di * 100 + j, x.0, x.1, imp) :- pdecl(ri, di, prop, value, imp), (j, x) in enumerate(longhands(prop, value)).

// Selectors with :hover, :active, :focus or :focus-within (dynamic ones)
// are matched apart from the others: what the pointer does then never makes
// the core match the static ones again.
view cdyn(ri: int, si: int)
cdyn(ri, si) :- pselp(ri, si, p), x in p.conds, dyn_cond(x.1.0, x.1.1.0, x.1.1.1).
fn dyn_name(n: str) = n == "hover" || n == "active" || n == "focus" || n == "focus-within".
fn dyn_cond(ty: str, a: str, b: str) =
  (ty == "pseudo" && dyn_name(a)) || (ty == "not" && a == "pseudo" && dyn_name(take(b, max_i(index_of(b, "\n"), 0)))).
fn max_i(a: int, b: int) = if a > b then a else b.

// compound ci's next compound (left of it), as a fact (recursion through
// ci + 1 would compute a value)
view cnext(ri: int, si: int, ci: int, cj: int)
cnext(ri, si, x.0, x.0 + 1) :- pselp(ri, si, p), x in p.combs.

// ---------- the elements ----------

// The page's elements are under the shell's: html, body and its div#app
// (elements under "root" are the app div's children). Only elements whose
// parents lead to the root are drawn.
fn shell() = [("#html", "html", "", 0), ("#body", "body", "#html", 0), ("#app", "div", "#body", 0)].

// The elements whose parents lead to the root (within 32 steps of its
// children), their ancestors in the app's tree and their depth: by levels
// of the tree (erl, ancl: the levels, below).
view reach(k: str, y: int)

view el(k: str, y: int)
el(x.0, 0) :- x in shell().
el(k, y) :- reach(k, y).

view etag(k: str, y: int, tag: str)
etag(x.0, 0, x.1.0) :- x in shell().
etag(k, y, lower(t)) :- pn(k, y, _, _, _, t), reach(k, y).

view par(k: str, y: int, pk: str, py: int)
par(x.0, 0, x.1.1.0, 0) :- x in shell(), x.1.1.0 != "".
par(k, y, "#app", 0) :- pn(k, y, "root", _, _, _).
par(k, y, p, py) :- pn(k, y, p, py, _, _), p != "root", reach(k, y).

view epos(k: str, y: int, pos: int)
epos(k, y, pos) :- pn(k, y, _, _, pos, _), reach(k, y).

// ancestors: in the app's tree, then the shell's
fn shell_up() = [("#body", "#html"), ("#app", "#body"), ("#app", "#html")].
view anc(k: str, y: int, ak: str, ay: int)
anc(x.0, 0, x.1, 0) :- x in shell_up().
anc(k, y, x, 0) :- reach(k, y), x in ["#app", "#body", "#html"].

view depth(k: str, y: int, d: int)
depth("#html", 0, 0) :- el("#html", 0).
depth("#body", 0, 1) :- el("#body", 0).
depth("#app", 0, 2) :- el("#app", 0).

view eattr(k: str, y: int, name: str, value: str)
eattr(x.0, 0, "id", "app") :- x in shell(), x.0 == "#app".
eattr(k, y, n, v) :- pa(k, y, n, v), reach(k, y).
// where a dragged element would land on a drop target, for its CSS
eattr(k, y, "data-drop-at", a) :- drop_hover(k, y, a), reach(k, y).

view ecls(k: str, y: int, c: str)
ecls(k, y, c) :- eattr(k, y, "class", v), c in words(v).
// a frameless window that is maximized: its root element has the class ol-maximized
ecls(x.0, 0, "ol-maximized") :- maximized(_), x in shell(), x.0 == "#html".
// what is being dragged, and the page while it is
ecls(k, y, "ol-dragging") :- dragging(1), drag(k, y, _, _), reach(k, y).
ecls(x.0, 0, "ol-drag-active") :- dragging(1), x in shell(), x.0 == "#html".

view etext(k: str, y: int, s: str)
etext(k, y, s) :- pt(k, y, s), reach(k, y), s != "".

// Presence, independently of the text's value: changing nonempty text must
// not invalidate selectors or the box tree that only ask whether it exists.
view has_text(k: str, y: int)
has_text(k, y) :- etext(k, y, _).

// siblings, in order: (pos, kind, key)
view kids(pk: str, py: int, l: list<(int, str, int)>)
kids(pk, py, collect((pos, k, y))) :- par(k, y, pk, py), epos(k, y, pos).

fn nkids(l: list<(int, str, int)>) = fold l from 0 with (x, n) => n + 1.

view sib(k: str, y: int, i: int, n: int, pk: str, py: int)
sib(x.1.0, x.1.1, i, nkids(l), pk, py) :- kids(pk, py, l), (i, x) in enumerate(l).

view sibat(pk: str, py: int, i: int, k: str, y: int)
sibat(pk, py, i, k, y) :- sib(k, y, i, _, pk, py).

// ---------- selectors ----------

// each compound's key condition (the most selective), whose elements are
// the only ones the compound is tried on
fn prio(ty: str) =
  if ty == "id" then 4 else if ty == "class" then 3 else if ty == "tag" then 2 else if starts_with(ty, "attr") then 1 else 0.

view cprio(ri: int, si: int, ci: int, p: int)
cprio(ri, si, ci, max(p)) :- ccond(ri, si, ci, _, ty, _, _), p = prio(ty).

view kc(ri: int, si: int, ci: int, ty: str, a: str)
kc(ri, si, ci, ty, a) :- ccond(ri, si, ci, _, ty, a, _), cprio(ri, si, ci, p), prio(ty) == p.

// (the static ones by their key condition's kind and value, so an element
// finds the compounds its id, classes, tag and attributes key)
view kca(ty: str, a: str, ri: int, si: int, ci: int)
kca(ty, a, ri, si, ci) :- kc(ri, si, ci, ty, a), not cdyn(ri, si).
view kcat(a: str, ri: int, si: int, ci: int)
kcat(a, ri, si, ci) :- kc(ri, si, ci, ty, a), starts_with(ty, "attr"), not cdyn(ri, si).
view kcu(ri: int, si: int, ci: int)
kcu(ri, si, ci) :- kc(ri, si, ci, ty, _), prio(ty) == 0, not cdyn(ri, si).
view cand(k: str, y: int, ri: int, si: int, ci: int)
cand(k, y, ri, si, ci) :- eattr(k, y, "id", a), kca("id", a, ri, si, ci).
cand(k, y, ri, si, ci) :- ecls(k, y, a), kca("class", a, ri, si, ci).
cand(k, y, ri, si, ci) :- etag(k, y, a), kca("tag", a, ri, si, ci).
cand(k, y, ri, si, ci) :- eattr(k, y, a, _), kcat(a, ri, si, ci).
cand(k, y, ri, si, ci) :- el(k, y), kcu(ri, si, ci).

// a compound of one condition that its candidates already meet (an id, a
// class, a tag, an attribute that is there): its candidates match
view ncond(ri: int, si: int, ci: int, n: int)
ncond(ri, si, ci, count()) :- ccond(ri, si, ci, _, _, _, _).
view onecond(ri: int, si: int, ci: int)
onecond(ri, si, ci) :- ncond(ri, si, ci, 1), kc(ri, si, ci, ty, _), ty == "id" || ty == "class" || ty == "tag" || ty == "attr".
// the others are tried condition by condition
view tcand(k: str, y: int, ri: int, si: int, ci: int)
tcand(k, y, ri, si, ci) :- cand(k, y, ri, si, ci), not onecond(ri, si, ci).

fn attr_match(op: str, have: str, want: str) =
  if op == "attr=" then have == want
  else if op == "attr~=" then fold words(have) from false with (w, b) => b || w == want
  else if op == "attr^=" then starts_with(have, want)
  else if op == "attr*=" then contains(have, want)
  else if op == "attr$=" then ends_with(have, want)
  else if op == "attr|=" then have == want || starts_with(have, want ++ "-")
  else false.

// the inner condition of :not(...): type, then a and b on two lines
fn line1(s: str) = let i = index_of(s, "\n") in if i < 0 then s else take(s, i).
fn line2(s: str) = let i = index_of(s, "\n") in if i < 0 then "" else rest_after(s, i + 1).

// a condition's type, a and b: as written, or the one inside a :not
view cc(ri: int, si: int, ci: int, j: int, neg: bool, ty: str, a: str, b: str)
cc(ri, si, ci, j, false, ty, a, b) :- ccond(ri, si, ci, j, ty, a, b), ty != "not".
cc(ri, si, ci, j, true, ity, line1(ab), line2(ab)) :- ccond(ri, si, ci, j, "not", ity, ab).

// :nth-child(An+B): A and B (odd, even, B alone, -n+B, ...); whether the
// p-th child is one of them
fn nth_ab(s0: str) =
  // (folds see the last character first)
  let s = fold chars(lower(s0)) from "" with (c, acc) => if is_ws(c) then acc else c ++ acc in
  if s == "odd" then (2, 1) else if s == "even" then (2, 0)
  else
    let i = index_of(s, "n") in
    if i < 0 then (0, number(s, 0) / 100)
    else
      let a = take(s, i) in
      let b = rest_after(s, i + 1) in
      (if a == "" || a == "+" then 1 else if a == "-" then -1 else number(a, 0) / 100, if b == "" then 0 else number(b, 0) / 100).
fn nth_ok(s: str, p: int) =
  let ab = nth_ab(s) in
  if ab.0 == 0 then p == ab.1 else (p - ab.1) % ab.0 == 0 && (p - ab.1) / ab.0 >= 0.

// an element a compound is tried on meets its condition j (before a :not)
view meets(k: str, y: int, ri: int, si: int, ci: int, j: int)
meets(k, y, ri, si, ci, j) :- tcand(k, y, ri, si, ci), cc(ri, si, ci, j, _, "id", a, _), eattr(k, y, "id", a).
meets(k, y, ri, si, ci, j) :- tcand(k, y, ri, si, ci), cc(ri, si, ci, j, _, "class", a, _), ecls(k, y, a).
meets(k, y, ri, si, ci, j) :- tcand(k, y, ri, si, ci), cc(ri, si, ci, j, _, "tag", a, _), etag(k, y, a).
meets(k, y, ri, si, ci, j) :- tcand(k, y, ri, si, ci), cc(ri, si, ci, j, _, "attr", a, _), eattr(k, y, a, _).
meets(k, y, ri, si, ci, j) :- tcand(k, y, ri, si, ci), cc(ri, si, ci, j, _, ty, a, b), starts_with(ty, "attr"), ty != "attr",
  eattr(k, y, a, v), attr_match(ty, v, b).
meets(k, y, ri, si, ci, j) :- tcand(k, y, ri, si, ci), cc(ri, si, ci, j, _, "any", _, _).
meets(k, y, ri, si, ci, j) :- tcand(k, y, ri, si, ci), cc(ri, si, ci, j, _, "has", ty, ab), hasd(k, y, ty, line1(ab), line2(ab)).
meets(k, y, ri, si, ci, j) :- tcand(k, y, ri, si, ci), cc(ri, si, ci, j, _, "pseudo", "first-child", _), sib(k, y, 0, _, _, _).
meets(k, y, ri, si, ci, j) :- tcand(k, y, ri, si, ci), cc(ri, si, ci, j, _, "pseudo", "last-child", _), sib(k, y, i, n, _, _),
  i == n - 1.
meets(k, y, ri, si, ci, j) :- tcand(k, y, ri, si, ci), cc(ri, si, ci, j, _, "pseudo", "only-child", _), sib(k, y, _, 1, _, _).
meets(k, y, ri, si, ci, j) :- tcand(k, y, ri, si, ci), cc(ri, si, ci, j, _, "pseudo", nm, _), starts_with(nm, "nth-child("),
  sib(k, y, i, _, _, _), nth_ok(inside(nm), i + 1).
meets(k, y, ri, si, ci, j) :- tcand(k, y, ri, si, ci), cc(ri, si, ci, j, _, "pseudo", nm, _), starts_with(nm, "nth-last-child("),
  sib(k, y, i, n, _, _), nth_ok(inside(nm), n - i).
meets(k, y, ri, si, ci, j) :- tcand(k, y, ri, si, ci), cc(ri, si, ci, j, _, "pseudo", "root", _), k == "#html".
meets(k, y, ri, si, ci, j) :- tcand(k, y, ri, si, ci), cc(ri, si, ci, j, _, "pseudo", "checked", _), eattr(k, y, "checked", v),
  v != "false".
meets(k, y, ri, si, ci, j) :- tcand(k, y, ri, si, ci), cc(ri, si, ci, j, _, "pseudo", "disabled", _), eattr(k, y, "disabled", _).
meets(k, y, ri, si, ci, j) :- tcand(k, y, ri, si, ci), cc(ri, si, ci, j, _, "pseudo", "empty", _), not kids(k, y, _),
  not has_text(k, y), not skip(k, y).

// :has(one simple selector): the elements with a descendant it matches (of
// the selectors the sheet has)
view hneed(ty: str, a: str, b: str)
hneed(ty, line1(ab), line2(ab)) :- cc(_, _, _, _, _, "has", ty, ab).
view hasd(k: str, y: int, ty: str, a: str, b: str)
hasd(k, y, "class", a, b) :- hneed("class", a, b), ecls(d, dy, a), anc(d, dy, k, y).
hasd(k, y, "tag", a, b) :- hneed("tag", a, b), etag(d, dy, a), anc(d, dy, k, y).
hasd(k, y, "id", a, b) :- hneed("id", a, b), eattr(d, dy, "id", a), anc(d, dy, k, y).
hasd(k, y, "attr", a, b) :- hneed("attr", a, b), eattr(d, dy, a, _), anc(d, dy, k, y).

view holds(k: str, y: int, ri: int, si: int, ci: int, j: int)
holds(k, y, ri, si, ci, j) :- tcand(k, y, ri, si, ci), cc(ri, si, ci, j, false, _, _, _), meets(k, y, ri, si, ci, j).
holds(k, y, ri, si, ci, j) :- tcand(k, y, ri, si, ci), cc(ri, si, ci, j, true, _, _, _), not meets(k, y, ri, si, ci, j).

view fails(k: str, y: int, ri: int, si: int, ci: int)
fails(k, y, ri, si, ci) :- tcand(k, y, ri, si, ci), ccond(ri, si, ci, j, _, _, _), not holds(k, y, ri, si, ci, j).

// (by element first: a selector's compounds are checked against an element's ancestors)
view good(k: str, y: int, ri: int, si: int, ci: int)
good(k, y, ri, si, ci) :- cand(k, y, ri, si, ci), onecond(ri, si, ci).
good(k, y, ri, si, ci) :- tcand(k, y, ri, si, ci), not fails(k, y, ri, si, ci).

// compounds 0..i of selector (ri, si) match with (sk, sy) as the subject,
// compound i at (k, y): one relation per compound (selectors of more than
// six compounds never match)
// Sibling pairs are only used by these selector combinators. In particular,
// do not build the quadratic earlier-sibling relation for sheets without ~.
view sibling_comb(c: str)
sibling_comb(c) :- ccomb(_, _, _, c), c == "+" || c == "~".
view prevsib(k: str, y: int, ak: str, ay: int)
prevsib(k, y, ak, ay) :- sibling_comb("+"), sib(k, y, i, _, pk, py), sibat(pk, py, i - 1, ak, ay).
view earlier(k: str, y: int, ak: str, ay: int)
earlier(k, y, ak, ay) :- sibling_comb("~"), sib(k, y, i, _, pk, py), sibat(pk, py, i2, ak, ay), i2 < i.

// (each chain step joins, by its combinator, par: ">", anc: " ",
// prevsib: "+", earlier: "~")

// the elements a compound matches, by selector (the next compound of a
// chain is looked up among them, then checked against the combinator)
view goodr(ri: int, si: int, ci: int, k: str, y: int)
goodr(ri, si, ci, k, y) :- good(k, y, ri, si, ci), ci > 0.
view chain0(ri: int, si: int, sk: str, sy: int, k: str, y: int)
chain0(ri, si, k, y, k, y) :- good(k, y, ri, si, 0).
view chain1(ri: int, si: int, sk: str, sy: int, k: str, y: int)
chain1(ri, si, sk, sy, ak, ay) :- chain0(ri, si, sk, sy, k, y), ccomb(ri, si, 0, ">"),
  goodr(ri, si, 1, ak, ay), par(k, y, ak, ay).
chain1(ri, si, sk, sy, ak, ay) :- chain0(ri, si, sk, sy, k, y), ccomb(ri, si, 0, " "),
  goodr(ri, si, 1, ak, ay), anc(k, y, ak, ay).
chain1(ri, si, sk, sy, ak, ay) :- chain0(ri, si, sk, sy, k, y), ccomb(ri, si, 0, "+"),
  goodr(ri, si, 1, ak, ay), prevsib(k, y, ak, ay).
chain1(ri, si, sk, sy, ak, ay) :- chain0(ri, si, sk, sy, k, y), ccomb(ri, si, 0, "~"),
  goodr(ri, si, 1, ak, ay), earlier(k, y, ak, ay).
view chain2(ri: int, si: int, sk: str, sy: int, k: str, y: int)
chain2(ri, si, sk, sy, ak, ay) :- chain1(ri, si, sk, sy, k, y), ccomb(ri, si, 1, ">"),
  goodr(ri, si, 2, ak, ay), par(k, y, ak, ay).
chain2(ri, si, sk, sy, ak, ay) :- chain1(ri, si, sk, sy, k, y), ccomb(ri, si, 1, " "),
  goodr(ri, si, 2, ak, ay), anc(k, y, ak, ay).
chain2(ri, si, sk, sy, ak, ay) :- chain1(ri, si, sk, sy, k, y), ccomb(ri, si, 1, "+"),
  goodr(ri, si, 2, ak, ay), prevsib(k, y, ak, ay).
chain2(ri, si, sk, sy, ak, ay) :- chain1(ri, si, sk, sy, k, y), ccomb(ri, si, 1, "~"),
  goodr(ri, si, 2, ak, ay), earlier(k, y, ak, ay).
view chain3(ri: int, si: int, sk: str, sy: int, k: str, y: int)
chain3(ri, si, sk, sy, ak, ay) :- chain2(ri, si, sk, sy, k, y), ccomb(ri, si, 2, ">"),
  goodr(ri, si, 3, ak, ay), par(k, y, ak, ay).
chain3(ri, si, sk, sy, ak, ay) :- chain2(ri, si, sk, sy, k, y), ccomb(ri, si, 2, " "),
  goodr(ri, si, 3, ak, ay), anc(k, y, ak, ay).
chain3(ri, si, sk, sy, ak, ay) :- chain2(ri, si, sk, sy, k, y), ccomb(ri, si, 2, "+"),
  goodr(ri, si, 3, ak, ay), prevsib(k, y, ak, ay).
chain3(ri, si, sk, sy, ak, ay) :- chain2(ri, si, sk, sy, k, y), ccomb(ri, si, 2, "~"),
  goodr(ri, si, 3, ak, ay), earlier(k, y, ak, ay).
view chain4(ri: int, si: int, sk: str, sy: int, k: str, y: int)
chain4(ri, si, sk, sy, ak, ay) :- chain3(ri, si, sk, sy, k, y), ccomb(ri, si, 3, ">"),
  goodr(ri, si, 4, ak, ay), par(k, y, ak, ay).
chain4(ri, si, sk, sy, ak, ay) :- chain3(ri, si, sk, sy, k, y), ccomb(ri, si, 3, " "),
  goodr(ri, si, 4, ak, ay), anc(k, y, ak, ay).
chain4(ri, si, sk, sy, ak, ay) :- chain3(ri, si, sk, sy, k, y), ccomb(ri, si, 3, "+"),
  goodr(ri, si, 4, ak, ay), prevsib(k, y, ak, ay).
chain4(ri, si, sk, sy, ak, ay) :- chain3(ri, si, sk, sy, k, y), ccomb(ri, si, 3, "~"),
  goodr(ri, si, 4, ak, ay), earlier(k, y, ak, ay).
view chain5(ri: int, si: int, sk: str, sy: int, k: str, y: int)
chain5(ri, si, sk, sy, ak, ay) :- chain4(ri, si, sk, sy, k, y), ccomb(ri, si, 4, ">"),
  goodr(ri, si, 5, ak, ay), par(k, y, ak, ay).
chain5(ri, si, sk, sy, ak, ay) :- chain4(ri, si, sk, sy, k, y), ccomb(ri, si, 4, " "),
  goodr(ri, si, 5, ak, ay), anc(k, y, ak, ay).
chain5(ri, si, sk, sy, ak, ay) :- chain4(ri, si, sk, sy, k, y), ccomb(ri, si, 4, "+"),
  goodr(ri, si, 5, ak, ay), prevsib(k, y, ak, ay).
chain5(ri, si, sk, sy, ak, ay) :- chain4(ri, si, sk, sy, k, y), ccomb(ri, si, 4, "~"),
  goodr(ri, si, 5, ak, ay), earlier(k, y, ak, ay).

view matched(k: str, y: int, ri: int, si: int)
matched(k, y, ri, si) :- crule(ri, si, _, _, 1), chain0(ri, si, k, y, _, _).
matched(k, y, ri, si) :- crule(ri, si, _, _, 2), chain1(ri, si, k, y, _, _).
matched(k, y, ri, si) :- crule(ri, si, _, _, 3), chain2(ri, si, k, y, _, _).
matched(k, y, ri, si) :- crule(ri, si, _, _, 4), chain3(ri, si, k, y, _, _).
matched(k, y, ri, si) :- crule(ri, si, _, _, 5), chain4(ri, si, k, y, _, _).
matched(k, y, ri, si) :- crule(ri, si, _, _, 6), chain5(ri, si, k, y, _, _).

// the dynamic selectors, matched the same way (with the pointer and the focus)
view dcand(k: str, y: int, ri: int, si: int, ci: int)
dcand(k, y, ri, si, ci) :- cdyn(ri, si), kc(ri, si, ci, "id", a), eattr(k, y, "id", a).
dcand(k, y, ri, si, ci) :- cdyn(ri, si), kc(ri, si, ci, "class", a), ecls(k, y, a).
dcand(k, y, ri, si, ci) :- cdyn(ri, si), kc(ri, si, ci, "tag", a), etag(k, y, a).
dcand(k, y, ri, si, ci) :- cdyn(ri, si), kc(ri, si, ci, ty, a), starts_with(ty, "attr"), eattr(k, y, a, _).
dcand(k, y, ri, si, ci) :- cdyn(ri, si), kc(ri, si, ci, ty, _), prio(ty) == 0, el(k, y).

view dstatic_meets(k: str, y: int, ri: int, si: int, ci: int, j: int)
dstatic_meets(k, y, ri, si, ci, j) :- dcand(k, y, ri, si, ci), cc(ri, si, ci, j, _, "id", a, _), eattr(k, y, "id", a).
dstatic_meets(k, y, ri, si, ci, j) :- dcand(k, y, ri, si, ci), cc(ri, si, ci, j, _, "class", a, _), ecls(k, y, a).
dstatic_meets(k, y, ri, si, ci, j) :- dcand(k, y, ri, si, ci), cc(ri, si, ci, j, _, "tag", a, _), etag(k, y, a).
dstatic_meets(k, y, ri, si, ci, j) :- dcand(k, y, ri, si, ci), cc(ri, si, ci, j, _, "attr", a, _), eattr(k, y, a, _).
dstatic_meets(k, y, ri, si, ci, j) :- dcand(k, y, ri, si, ci), cc(ri, si, ci, j, _, ty, a, b), starts_with(ty, "attr"), ty != "attr",
  eattr(k, y, a, v), attr_match(ty, v, b).
dstatic_meets(k, y, ri, si, ci, j) :- dcand(k, y, ri, si, ci), cc(ri, si, ci, j, _, "any", _, _).
dstatic_meets(k, y, ri, si, ci, j) :- dcand(k, y, ri, si, ci), cc(ri, si, ci, j, _, "pseudo", "first-child", _), sib(k, y, 0, _, _, _).
dstatic_meets(k, y, ri, si, ci, j) :- dcand(k, y, ri, si, ci), cc(ri, si, ci, j, _, "pseudo", "last-child", _), sib(k, y, i, n, _, _),
  i == n - 1.
dstatic_meets(k, y, ri, si, ci, j) :- dcand(k, y, ri, si, ci), cc(ri, si, ci, j, _, "pseudo", "only-child", _), sib(k, y, _, 1, _, _).
dstatic_meets(k, y, ri, si, ci, j) :- dcand(k, y, ri, si, ci), cc(ri, si, ci, j, _, "pseudo", nm, _), starts_with(nm, "nth-child("),
  sib(k, y, i, _, _, _), nth_ok(inside(nm), i + 1).
dstatic_meets(k, y, ri, si, ci, j) :- dcand(k, y, ri, si, ci), cc(ri, si, ci, j, _, "pseudo", nm, _), starts_with(nm, "nth-last-child("),
  sib(k, y, i, n, _, _), nth_ok(inside(nm), n - i).
dstatic_meets(k, y, ri, si, ci, j) :- dcand(k, y, ri, si, ci), cc(ri, si, ci, j, _, "pseudo", "root", _), k == "#html".
dstatic_meets(k, y, ri, si, ci, j) :- dcand(k, y, ri, si, ci), cc(ri, si, ci, j, _, "pseudo", "checked", _), eattr(k, y, "checked", v),
  v != "false".
dstatic_meets(k, y, ri, si, ci, j) :- dcand(k, y, ri, si, ci), cc(ri, si, ci, j, _, "pseudo", "disabled", _), eattr(k, y, "disabled", _).
dstatic_meets(k, y, ri, si, ci, j) :- dcand(k, y, ri, si, ci), cc(ri, si, ci, j, _, "pseudo", "empty", _), not kids(k, y, _),
  not has_text(k, y), not skip(k, y).

view ddynamic_meets(k: str, y: int, ri: int, si: int, ci: int, j: int)
ddynamic_meets(k, y, ri, si, ci, j) :- dcand(k, y, ri, si, ci), cc(ri, si, ci, j, _, "pseudo", "hover", _), hov(k, y).
ddynamic_meets(k, y, ri, si, ci, j) :- dcand(k, y, ri, si, ci), cc(ri, si, ci, j, _, "pseudo", "active", _), act(k, y).
ddynamic_meets(k, y, ri, si, ci, j) :- dcand(k, y, ri, si, ci), cc(ri, si, ci, j, _, "pseudo", "focus", _), foc(k, y).
ddynamic_meets(k, y, ri, si, ci, j) :- dcand(k, y, ri, si, ci), cc(ri, si, ci, j, _, "pseudo", "focus-within", _), focw(k, y).

// Candidate/condition joins change with the page or stylesheet. Keep them
// separate from the matches that change with pointer and focus events.
view dpositive(k: str, y: int, ri: int, si: int, ci: int, j: int)
dpositive(k, y, ri, si, ci, j) :- dcand(k, y, ri, si, ci), cc(ri, si, ci, j, false, _, _, _).
view dnegative(k: str, y: int, ri: int, si: int, ci: int, j: int)
dnegative(k, y, ri, si, ci, j) :- dcand(k, y, ri, si, ci), cc(ri, si, ci, j, true, _, _, _).
view drequired(k: str, y: int, ri: int, si: int, ci: int, j: int)
drequired(k, y, ri, si, ci, j) :- dcand(k, y, ri, si, ci), ccond(ri, si, ci, j, _, _, _).
always dpositive(k, y, ri, si, ci, j) => dcand(k, y, ri, si, ci).
always dnegative(k, y, ri, si, ci, j) => dcand(k, y, ri, si, ci).
always drequired(k, y, ri, si, ci, j) => dcand(k, y, ri, si, ci).

// Only these four tests read pointer/focus state. Partition by occurrence,
// so the split also works if multiple condition facts share an index.
view dvarying(ri: int, si: int, ci: int, j: int)
dvarying(ri, si, ci, j) :- cc(ri, si, ci, j, _, "pseudo", name, _),
  name == "hover" || name == "active" || name == "focus" || name == "focus-within".
view dfixed_need(k: str, y: int, ri: int, si: int, ci: int, j: int)
dfixed_need(k, y, ri, si, ci, j) :- drequired(k, y, ri, si, ci, j), not dvarying(ri, si, ci, j).
view dlive_need(k: str, y: int, ri: int, si: int, ci: int, j: int)
dlive_need(k, y, ri, si, ci, j) :- drequired(k, y, ri, si, ci, j), dvarying(ri, si, ci, j).
always dfixed_need(k, y, ri, si, ci, j) => drequired(k, y, ri, si, ci, j).
always dlive_need(k, y, ri, si, ci, j) => drequired(k, y, ri, si, ci, j).

view dstatic_holds(k: str, y: int, ri: int, si: int, ci: int, j: int)
dstatic_holds(k, y, ri, si, ci, j) :- dpositive(k, y, ri, si, ci, j),
  not dvarying(ri, si, ci, j), dstatic_meets(k, y, ri, si, ci, j).
dstatic_holds(k, y, ri, si, ci, j) :- dnegative(k, y, ri, si, ci, j),
  not dvarying(ri, si, ci, j), not dstatic_meets(k, y, ri, si, ci, j).
view ddynamic_holds(k: str, y: int, ri: int, si: int, ci: int, j: int)
ddynamic_holds(k, y, ri, si, ci, j) :- dpositive(k, y, ri, si, ci, j),
  dvarying(ri, si, ci, j), dstatic_meets(k, y, ri, si, ci, j).
ddynamic_holds(k, y, ri, si, ci, j) :- dpositive(k, y, ri, si, ci, j),
  dvarying(ri, si, ci, j), ddynamic_meets(k, y, ri, si, ci, j).
ddynamic_holds(k, y, ri, si, ci, j) :- dnegative(k, y, ri, si, ci, j),
  dvarying(ri, si, ci, j), not dstatic_meets(k, y, ri, si, ci, j), not ddynamic_meets(k, y, ri, si, ci, j).

view dstatic_fails(k: str, y: int, ri: int, si: int, ci: int)
dstatic_fails(k, y, ri, si, ci) :- dfixed_need(k, y, ri, si, ci, j), not dstatic_holds(k, y, ri, si, ci, j).
view ddynamic_fails(k: str, y: int, ri: int, si: int, ci: int)
ddynamic_fails(k, y, ri, si, ci) :- dlive_need(k, y, ri, si, ci, j), not ddynamic_holds(k, y, ri, si, ci, j).
view dfails(k: str, y: int, ri: int, si: int, ci: int)
dfails(k, y, ri, si, ci) :- dstatic_fails(k, y, ri, si, ci).
dfails(k, y, ri, si, ci) :- ddynamic_fails(k, y, ri, si, ci).

// (by element first: a selector's compounds are checked against an element's ancestors)
view dgood(k: str, y: int, ri: int, si: int, ci: int)
dgood(k, y, ri, si, ci) :- dcand(k, y, ri, si, ci), not dfails(k, y, ri, si, ci).

view dgoodr(ri: int, si: int, ci: int, k: str, y: int)
dgoodr(ri, si, ci, k, y) :- dgood(k, y, ri, si, ci), ci > 0.
view dchain0(ri: int, si: int, sk: str, sy: int, k: str, y: int)
dchain0(ri, si, k, y, k, y) :- dgood(k, y, ri, si, 0).
view dchain1(ri: int, si: int, sk: str, sy: int, k: str, y: int)
dchain1(ri, si, k, y, ak, ay) :- dgoodr(ri, si, 1, ak, ay), ccomb(ri, si, 0, ">"), par(k, y, ak, ay),
  dgood(k, y, ri, si, 0).
dchain1(ri, si, k, y, ak, ay) :- dgoodr(ri, si, 1, ak, ay), ccomb(ri, si, 0, " "), anc(k, y, ak, ay),
  dgood(k, y, ri, si, 0).
dchain1(ri, si, k, y, ak, ay) :- dgoodr(ri, si, 1, ak, ay), ccomb(ri, si, 0, "+"), prevsib(k, y, ak, ay),
  dgood(k, y, ri, si, 0).
dchain1(ri, si, k, y, ak, ay) :- dgoodr(ri, si, 1, ak, ay), ccomb(ri, si, 0, "~"), earlier(k, y, ak, ay),
  dgood(k, y, ri, si, 0).
view dchain1e(k: str, y: int, ri: int, si: int, sk: str, sy: int)
dchain1e(k, y, ri, si, sk, sy) :- dchain1(ri, si, sk, sy, k, y).
view dchain2(ri: int, si: int, sk: str, sy: int, k: str, y: int)
dchain2(ri, si, sk, sy, ak, ay) :- dgoodr(ri, si, 2, ak, ay), ccomb(ri, si, 1, ">"),
  par(k, y, ak, ay), dchain1e(k, y, ri, si, sk, sy).
dchain2(ri, si, sk, sy, ak, ay) :- dgoodr(ri, si, 2, ak, ay), ccomb(ri, si, 1, " "),
  anc(k, y, ak, ay), dchain1e(k, y, ri, si, sk, sy).
dchain2(ri, si, sk, sy, ak, ay) :- dgoodr(ri, si, 2, ak, ay), ccomb(ri, si, 1, "+"),
  prevsib(k, y, ak, ay), dchain1e(k, y, ri, si, sk, sy).
dchain2(ri, si, sk, sy, ak, ay) :- dgoodr(ri, si, 2, ak, ay), ccomb(ri, si, 1, "~"),
  earlier(k, y, ak, ay), dchain1e(k, y, ri, si, sk, sy).
view dchain2e(k: str, y: int, ri: int, si: int, sk: str, sy: int)
dchain2e(k, y, ri, si, sk, sy) :- dchain2(ri, si, sk, sy, k, y).
view dchain3(ri: int, si: int, sk: str, sy: int, k: str, y: int)
dchain3(ri, si, sk, sy, ak, ay) :- dgoodr(ri, si, 3, ak, ay), ccomb(ri, si, 2, ">"),
  par(k, y, ak, ay), dchain2e(k, y, ri, si, sk, sy).
dchain3(ri, si, sk, sy, ak, ay) :- dgoodr(ri, si, 3, ak, ay), ccomb(ri, si, 2, " "),
  anc(k, y, ak, ay), dchain2e(k, y, ri, si, sk, sy).
dchain3(ri, si, sk, sy, ak, ay) :- dgoodr(ri, si, 3, ak, ay), ccomb(ri, si, 2, "+"),
  prevsib(k, y, ak, ay), dchain2e(k, y, ri, si, sk, sy).
dchain3(ri, si, sk, sy, ak, ay) :- dgoodr(ri, si, 3, ak, ay), ccomb(ri, si, 2, "~"),
  earlier(k, y, ak, ay), dchain2e(k, y, ri, si, sk, sy).
view dchain3e(k: str, y: int, ri: int, si: int, sk: str, sy: int)
dchain3e(k, y, ri, si, sk, sy) :- dchain3(ri, si, sk, sy, k, y).
view dchain4(ri: int, si: int, sk: str, sy: int, k: str, y: int)
dchain4(ri, si, sk, sy, ak, ay) :- dgoodr(ri, si, 4, ak, ay), ccomb(ri, si, 3, ">"),
  par(k, y, ak, ay), dchain3e(k, y, ri, si, sk, sy).
dchain4(ri, si, sk, sy, ak, ay) :- dgoodr(ri, si, 4, ak, ay), ccomb(ri, si, 3, " "),
  anc(k, y, ak, ay), dchain3e(k, y, ri, si, sk, sy).
dchain4(ri, si, sk, sy, ak, ay) :- dgoodr(ri, si, 4, ak, ay), ccomb(ri, si, 3, "+"),
  prevsib(k, y, ak, ay), dchain3e(k, y, ri, si, sk, sy).
dchain4(ri, si, sk, sy, ak, ay) :- dgoodr(ri, si, 4, ak, ay), ccomb(ri, si, 3, "~"),
  earlier(k, y, ak, ay), dchain3e(k, y, ri, si, sk, sy).
view dchain4e(k: str, y: int, ri: int, si: int, sk: str, sy: int)
dchain4e(k, y, ri, si, sk, sy) :- dchain4(ri, si, sk, sy, k, y).
view dchain5(ri: int, si: int, sk: str, sy: int, k: str, y: int)
dchain5(ri, si, sk, sy, ak, ay) :- dgoodr(ri, si, 5, ak, ay), ccomb(ri, si, 4, ">"),
  par(k, y, ak, ay), dchain4e(k, y, ri, si, sk, sy).
dchain5(ri, si, sk, sy, ak, ay) :- dgoodr(ri, si, 5, ak, ay), ccomb(ri, si, 4, " "),
  anc(k, y, ak, ay), dchain4e(k, y, ri, si, sk, sy).
dchain5(ri, si, sk, sy, ak, ay) :- dgoodr(ri, si, 5, ak, ay), ccomb(ri, si, 4, "+"),
  prevsib(k, y, ak, ay), dchain4e(k, y, ri, si, sk, sy).
dchain5(ri, si, sk, sy, ak, ay) :- dgoodr(ri, si, 5, ak, ay), ccomb(ri, si, 4, "~"),
  earlier(k, y, ak, ay), dchain4e(k, y, ri, si, sk, sy).

view dmatched(k: str, y: int, ri: int, si: int)
dmatched(k, y, ri, si) :- crule(ri, si, _, _, 1), dchain0(ri, si, k, y, _, _).
dmatched(k, y, ri, si) :- crule(ri, si, _, _, 2), dchain1(ri, si, k, y, _, _).
dmatched(k, y, ri, si) :- crule(ri, si, _, _, 3), dchain2(ri, si, k, y, _, _).
dmatched(k, y, ri, si) :- crule(ri, si, _, _, 4), dchain3(ri, si, k, y, _, _).
dmatched(k, y, ri, si) :- crule(ri, si, _, _, 5), dchain4(ri, si, k, y, _, _).
dmatched(k, y, ri, si) :- crule(ri, si, _, _, 6), dchain5(ri, si, k, y, _, _).

// ---------- the cascade ----------

// Elements styled alike share their cascade: a style is the rules an
// element's selectors match and its style attribute, and what follows is
// worked out once per style, however many elements have it.
type sig_t = (rules: list<(int, int)>, style: str).
view mrules(k: str, y: int, l: list<(int, int)>)
mrules(k, y, collect((ri, si))) :- matched(k, y, ri, si).
view estyle(k: str, y: int, s: str)
estyle(k, y, s) :- eattr(k, y, "style", s).
view esig0(k: str, y: int, s: sig_t)
esig0(k, y, (rules: l, style: st)) :- mrules(k, y, l), estyle(k, y, st).
esig0(k, y, (rules: l, style: "")) :- mrules(k, y, l), not estyle(k, y, _).
esig0(k, y, (rules: nil<(int, int)>, style: st)) :- el(k, y), not mrules(k, y, _), estyle(k, y, st).
esig0(k, y, (rules: nil<(int, int)>, style: "")) :- el(k, y), not mrules(k, y, _), not estyle(k, y, _).
// (styles are named by strings: what is worked out per style is keyed by
// the name, quick to compare, not by the style's lists)
fn enc(s: str) = show(len(s)) ++ ":" ++ s.
fn sig_id(s: sig_t) = (fold s.rules from "" with (x, a) => a ++ show(x.0) ++ "." ++ show(x.1) ++ ",") ++ "|" ++ s.style.
view esig(k: str, y: int, s: str)
esig(k, y, sig_id(s)) :- esig0(k, y, s).
view sigs(s: str, sv: sig_t)
sigs(sig_id(s), s) :- esig0(_, _, s).

// a declaration that applies to a style (pe: "" or a pseudo-element),
// ranked by importance, specificity (inline styles above any selector) and
// order
view applies(s: str, pe: str, prop: str, rank: int, value: str)
applies(s, pe, prop, r, v) :- sigs(s, sv), x in sv.rules, crule(x.0, x.1, spec, pe, _), cdecl(x.0, o, prop, v, imp),
  r = (if imp then 1000000000000000 else 0) + spec * 100000000 + x.0 * 10000 + o.
applies(s, "", x.0, r, x.1) :- sigs(s, sv), sv.style != "", (di, d0) in enumerate(split_top(sv.style, ";")), d = decl(d0),
  d.0 != "", (j, x) in enumerate(longhands(d.0, d.1.0)),
  r = (if d.1.1 then 1000000000000000 else 0) + 10000000000000 + di * 100 + j.

// what wins without :hover, :active and :focus, worked out apart from them
// (the pointer moving changes only which of these a dynamic rule overrides):
// a style's declarations as one list, sorted by property and rank, and the
// last of each property (ranks are unique: rule and order are in them)
view decls(s: str, pe: str, l: list<(str, (int, str))>)
decls(s, pe, collect((prop, (r, v)))) :- applies(s, pe, prop, r, v).
fn winners(l: list<(str, (int, str))>) =
  (fold l from ("", nil<(str, (int, str))>) with (x, acc) => if x.0 == acc.0 then acc else (x.0, x :: acc.1)).1.
view sbest(s: str, pe: str, prop: str, rank: int, value: str)
sbest(s, pe, x.0, x.1.0, x.1.1) :- decls(s, pe, l), x in winners(l).

// the same of the dynamic selectors (per element: they match few)
view dapplies(k: str, y: int, pe: str, prop: str, rank: int, value: str)
dapplies(k, y, pe, prop, r, v) :- dmatched(k, y, ri, si), crule(ri, si, spec, pe, _), cdecl(ri, o, prop, v, imp),
  r = (if imp then 1000000000000000 else 0) + spec * 100000000 + ri * 10000 + o.
view dbest(prop: str, k: str, y: int, pe: str, rank: int)
dbest(prop, k, y, pe, max(r)) :- dapplies(k, y, pe, prop, r, _).

// where a dynamic declaration wins
view dover(k: str, y: int, pe: str, prop: str)
dover(k, y, pe, prop) :- dbest(prop, k, y, pe, r), esig(k, y, s), sbest(s, pe, prop, r0, _), r > r0.
dover(k, y, pe, prop) :- dbest(prop, k, y, pe, _), esig(k, y, s), not sbest(s, pe, prop, _, _).

// what a dynamic declaration overrides with
view dwin(k: str, y: int, pe: str, prop: str, value: str)
dwin(k, y, pe, prop, v) :- dapplies(k, y, pe, prop, r, v), dbest(prop, k, y, pe, r), dover(k, y, pe, prop).

// An element's style with its dynamic overrides of layout properties
// (elsig); the paint style (epsig) is the static style alone, and dynamic
// paint overrides go on per box (dpb, below): a :hover that changes only
// paint (as most do) leaves both, and all that is worked out from them, as
// they were.
fn dyn_id(l: list<(str, (str, str))>) = fold l from "" with (x, a) => a ++ enc(x.0) ++ enc(x.1.0) ++ enc(x.1.1).
view dyl(k: str, y: int, l: list<(str, (str, str))>)
dyl(k, y, collect((pe, (prop, v)))) :- dwin(k, y, pe, prop, v), !paint_prop(prop).
view elsig2(k: str, y: int, s: str, d: list<(str, (str, str))>)
elsig2(k, y, s, l) :- esig(k, y, s), dyl(k, y, l).
elsig2(k, y, s, nil<(str, (str, str))>) :- esig(k, y, s), not dyl(k, y, _).
view elsig(k: str, y: int, g: str)
elsig(k, y, enc(s) ++ dyn_id(d)) :- elsig2(k, y, s, d).
view epsig(k: str, y: int, g: str)
epsig(k, y, s) :- esig(k, y, s).
view lsigs(g: str, s: str, d: list<(str, (str, str))>)
lsigs(enc(s) ++ dyn_id(d), s, d) :- elsig2(_, _, s, d).
view psigs(g: str)
psigs(s) :- esig(_, _, s).
view gdov(g: str, pe: str, prop: str)
gdov(g, x.0, x.1.0) :- lsigs(g, _, d), x in d.
view win(g: str, pe: str, prop: str, value: str)
win(g, pe, prop, v) :- lsigs(g, s, _), sbest(s, pe, prop, _, v), !paint_prop(prop), not gdov(g, pe, prop).
win(g, x.0, x.1.0, x.1.1) :- lsigs(g, _, d), x in d.
view pwin(g: str, pe: str, prop: str, value: str)
pwin(g, pe, prop, v) :- psigs(g), sbest(g, pe, prop, _, v), paint_prop(prop).

// ---------- the pointer and the focus, as :hover, :active, :focus read them ----------

view hov(k: str, y: int)
view act(k: str, y: int)
view foc(k: str, y: int)
view focw(k: str, y: int)

// ---------- boxes ----------
//
// A box is an element that is displayed, a ::before or ::after with content,
// or the run of text an element starts with (its text fact, or a field's
// value). Text and pseudo-element boxes are named after their element.

// the quoted strings of a content value, one after another
fn strings_in(v: str) =
  join((fold chars(v) from ("", nil<str>, nil<str>) with (c, acc) =>
          if acc.0 == "" then (if c == "\"" || c == "'" then (c, nil<str>, acc.1.1) else acc)
          else if c == acc.0 then ("", nil<str>, join(acc.1.0) :: acc.1.1)
          else (acc.0, c :: acc.1.0, acc.1.1)).1.1).

view pcontent(k: str, y: int, pe: str, s: str)
pcontent(k, y, pe, c) :- elsig(k, y, g), gcontent(g, pe, c).
view gcontent(g: str, pe: str, s: str)
gcontent(g, pe, strings_in(v)) :- win(g, pe, "content", v), pe != "", v != "none", v != "normal".

view dnone(k: str, y: int)
dnone(k, y) :- elsig(k, y, g), win(g, "", "display", "none").
view gone(k: str, y: int)
gone(k, y) :- dnone(k, y).
gone(k, y) :- anc(k, y, a, b), dnone(a, b).

// what a field shows: its value (or what was typed into it), or its placeholder
view typed_value(k: str, y: int, v: str)
typed_value(k, y, v) :- edit(k, y, v).
typed_value(k, y, v) :- eattr(k, y, "value", v), not edit(k, y, _).
view field_text(k: str, y: int, s: str, ph: bool)
field_text(k, y, v, false) :- textfield(k, y), typed_value(k, y, v), v != "".
field_text(k, y, p, true) :- textfield(k, y), not shown_value(k, y), eattr(k, y, "placeholder", p), p != "".
view shown_value(k: str, y: int)
shown_value(k, y) :- typed_value(k, y, v), v != "".

// fields text is typed into
view textfield(k: str, y: int)
textfield(k, y) :- etag(k, y, "textarea").
textfield(k, y) :- etag(k, y, "input"), not eattr(k, y, "type", _).
textfield(k, y) :- etag(k, y, "input"), eattr(k, y, "type", t), t != "checkbox", t != "radio", t != "button",
  t != "submit", t != "hidden", t != "file", t != "range", t != "color", t != "image", t != "reset".

view box(b: str, y: int, k: str, kind: int)
box(k, y, k, 0) :- el(k, y), not gone(k, y).
box(k ++ "::before", y, k, 1) :- pbox(k, y, "before"), el(k, y).
box(k ++ "::text", y, k, 2) :- has_text(k, y), el(k, y), not textfield(k, y), not gone(k, y), not etag(k, y, "select").
box(k ++ "::text", y, k, 2) :- field_text(k, y, _, _), el(k, y), not gone(k, y).
box(k ++ "::text", y, k, 2) :- select_text(k, y, _), el(k, y), not gone(k, y).
box(k ++ "::after", y, k, 3) :- pbox(k, y, "after"), el(k, y).
// a pseudo-element's content: a run of text inside it (kinds 4 and 5)
box(k ++ "::before::text", y, k, 4) :- pbox(k, y, "before"), el(k, y), pcontent(k, y, "before", s), s != "".
box(k ++ "::after::text", y, k, 5) :- pbox(k, y, "after"), el(k, y), pcontent(k, y, "after", s), s != "".

// the pseudo-elements that are drawn
view pbox(k: str, y: int, pe: str)
pbox(k, y, pe) :- pcontent(k, y, pe, _), el(k, y), not gone(k, y), elsig(k, y, g), not win(g, pe, "display", "none").

// a select shows its chosen option: the one picked from its menu (the
// host's, below: select_menu), else the one its value attribute names, else
// the one marked selected, else the first
view sopt(k: str, y: int, i: int, ok: str, oy: int, v: str, s: str)
sopt(k, y, i, ok, oy, v, s) :- etag(k, y, "select"), sib(ok, oy, i, _, k, y), etag(ok, oy, "option"), etext(ok, oy, s),
  eattr(ok, oy, "value", v).
sopt(k, y, i, ok, oy, s, s) :- etag(k, y, "select"), sib(ok, oy, i, _, k, y), etag(ok, oy, "option"), etext(ok, oy, s),
  not eattr(ok, oy, "value", _).
input select_pick(rid: int, k: str, y: int, v: str)  // an option picked from a select's menu
state st_sel(k: str, y: int, v: str)
view upick(k: str, y: int, v: str)
upick(k, y, v) :- select_pick(_, k, y, v), sopt(k, y, _, _, _, v, _).
upick(k, y, v) :- st_sel(k, y, v), not select_pick(_, k, y, _), sopt(k, y, _, _, _, v, _).
next st_sel(k, y, v) :- upick(k, y, v).
view sfirst(k: str, y: int, i: int)
sfirst(k, y, min(i)) :- sopt(k, y, i, _, _, _, _).
view smarked(k: str, y: int, v: str)
smarked(k, y, v) :- sopt(k, y, _, ok, oy, v, _), eattr(ok, oy, "selected", _).
view chosen(k: str, y: int, v: str)
chosen(k, y, v) :- upick(k, y, v).
chosen(k, y, v) :- etag(k, y, "select"), eattr(k, y, "value", v), not upick(k, y, _).
chosen(k, y, v) :- smarked(k, y, v), not eattr(k, y, "value", _), not upick(k, y, _).
chosen(k, y, v) :- sfirst(k, y, i), sopt(k, y, i, _, _, v, _), not smarked(k, y, _), not eattr(k, y, "value", _),
  not upick(k, y, _).
view select_text(k: str, y: int, s: str)
select_text(k, y, s) :- chosen(k, y, v), sfirst_of(k, y, v, s).
// (the first option of the value)
view sfv(k: str, y: int, v: str, i: int)
sfv(k, y, v, min(i)) :- sopt(k, y, i, _, _, v, _).
view sfirst_of(k: str, y: int, v: str, s: str)
sfirst_of(k, y, v, s) :- sfv(k, y, v, i), sopt(k, y, i, _, _, v, s).

// a select clicked: its options, for the host to show as a menu where the
// pointer came up ("K\tY" then a line "* V\tLABEL" for the chosen one, "  V\tLABEL" for the rest)
view sopts(k: str, y: int, l: list<(int, (str, str))>)
sopts(k, y, collect((i, (v, s)))) :- sopt(k, y, i, _, _, v, s).
fn menu_items(l: list<(int, (str, str))>, cv: str) =
  fold l from "" with (x, acc) => (if x.1.0 == cv then "* " else "  ") ++ x.1.0 ++ "\t" ++ x.1.1 ++ "\n" ++ acc.
output select_menu(px: int, py: int, items: str)
select_menu(px, py, k ++ "\t" ++ show(y) ++ "\n" ++ menu_items(l, cv)) :- released_on(k, y), etag(k, y, "select"),
  release(_, px, py), sopts(k, y, l), chosen(k, y, cv).

view btext(b: str, y: int, s: str, esc: bool)
btext(b, y, s, false) :- box(b, y, k, 2), etext(k, y, s), not textfield(k, y), not etag(k, y, "select").
btext(b, y, s, false) :- box(b, y, k, 2), field_text(k, y, s, _).
btext(b, y, s, false) :- box(b, y, k, 2), select_text(k, y, s).
btext(b, y, s, true) :- box(b, y, k, 4), pcontent(k, y, "before", s), s != "".
btext(b, y, s, true) :- box(b, y, k, 5), pcontent(k, y, "after", s), s != "".

// the box tree: parents, ancestors (with the box itself: bself), depth
view bpar(b: str, y: int, pb: str, py: int)
bpar(k, y, pk, py) :- box(k, y, k, 0), par(k, y, pk, py).
bpar(b, y, k, y) :- box(b, y, k, kind), kind > 0, kind < 4.
bpar(b, y, k ++ (if kind == 4 then "::before" else "::after"), y) :- box(b, y, k, kind), kind >= 4.

// (of the boxes that need them: a scrolling box's clips, the wheel's target)
view nanc(b: str, y: int)
nanc(b, y) :- scroller(b, y).
nanc(b, y) :- wheel(_, _, _, _), hit(b, y).
view banc(b: str, y: int, a: str, ay: int)
banc(k, y, a, ay) :- nanc(k, y), box(k, y, k, 0), anc(k, y, a, ay).
banc(b, y, k, y) :- nanc(b, y), box(b, y, k, kind), kind > 0.
banc(b, y, k ++ (if kind == 4 then "::before" else "::after"), y) :- nanc(b, y), box(b, y, k, kind), kind >= 4.
banc(b, y, a, ay) :- nanc(b, y), box(b, y, k, kind), kind > 0, anc(k, y, a, ay).

view bself(b: str, y: int, a: str, ay: int)
bself(b, y, b, y) :- nanc(b, y), box(b, y, _, _).
bself(b, y, a, ay) :- banc(b, y, a, ay).

view bdepth(b: str, y: int, d: int)
bdepth(k, y, d) :- box(k, y, k, 0), depth(k, y, d).
bdepth(b, y, d + 1) :- box(b, y, k, kind), kind > 0, kind < 4, depth(k, y, d).
bdepth(b, y, d + 2) :- box(b, y, k, kind), kind >= 4, depth(k, y, d).

// where a box goes among its siblings: ::before, text, elements (by pos),
// ::after
view bkey(b: str, y: int, key: (int, int, str, int))
bkey(k, y, (2, pos, k, y)) :- box(k, y, k, 0), epos(k, y, pos).
bkey(k, y, (2, 0, k, y)) :- box(k, y, k, 0), not epos(k, y, _).
bkey(b, y, (if kind == 1 then 0 else if kind == 2 then 1 else 3, 0, "", 0)) :- box(b, y, _, kind), kind > 0.

// document order: each box's path of keys from the root, as a string that
// sorts as the path does (bcl: the levels): numbers fixed width, an element's
// key ended by a newline (below any character keys have)
fn pad10(n: int) = take("0000000000", 10 - len(show(n))) ++ show(n).
fn okey(key: (int, int, str, int)) = show(key.0) ++ pad10(key.1.0) ++ key.1.1.0 ++ "\n" ++ pad10(key.1.1.1).
view bchain(b: str, y: int, l: str)
bchain(b, y, l) :- bcl(b, y, l).

view order(l: list<(str, (str, int))>)
order(collect((ch, (b, y)))) :- bchain(b, y, ch).
view oi(b: str, y: int, i: int)
oi(x.1.0, x.1.1, i) :- order(l), (i, x) in enumerate(l).

// ---------- values: var() substituted ----------

// Properties that only painting reads are kept apart from those layout
// reads, from here on: what :hover usually changes (a color, a background)
// then leaves layout as it was, and the core does not compute it again.
fn paint_prop(p: str) =
  p == "color" || p == "background-color" || p == "border-top-color" || p == "border-right-color"
  || p == "border-bottom-color" || p == "border-left-color" || p == "opacity" || p == "visibility" || p == "cursor"
  || p == "transform" || p == "box-shadow" || p == "outline" || p == "outline-color" || p == "outline-offset"
  || p == "outline-width" || p == "outline-style" || p == "text-decoration" || p == "transition" || p == "animation"
  || p == "pointer-events" || p == "text-overflow" || p == "border-radius" || p == "caret-color"
  || p == "accent-color" || p == "filter" || p == "backdrop-filter" || p == "user-select" || p == "will-change"
  || p == "background-clip" || p == "text-shadow" || p == "color-scheme" || starts_with(p, "-webkit-") || p == "mask"
  || starts_with(p, "transition-") || starts_with(p, "animation-").


// a box's style and pseudo-element ("" for an element's own box)
view bg(b: str, y: int, g: str, pe: str)
bg(k, y, g, "") :- box(k, y, k, 0), elsig(k, y, g).
bg(b, y, g, "before") :- box(b, y, k, 1), elsig(k, y, g).
bg(b, y, g, "after") :- box(b, y, k, 3), elsig(k, y, g).
view pbg(b: str, y: int, g: str, pe: str)
pbg(k, y, g, "") :- box(k, y, k, 0), epsig(k, y, g).
pbg(b, y, g, "before") :- box(b, y, k, 1), epsig(k, y, g).
pbg(b, y, g, "after") :- box(b, y, k, 3), epsig(k, y, g).
view gpe(g: str, pe: str)
gpe(g, pe) :- bg(_, _, g, pe).
view pgpe(g: str, pe: str)
pgpe(g, pe) :- pbg(_, _, g, pe).
view gdecl(g: str, pe: str, p: str, v: str)
gdecl(g, pe, p, v) :- gpe(g, pe), win(g, pe, p, v).
view pgdecl(g: str, pe: str, p: str, v: str)
pgdecl(g, pe, p, v) :- pgpe(g, pe), pwin(g, pe, p, v).

// custom properties, where an element declares them
view gcvar(g: str, name: str, v: str)
gcvar(g, name, v) :- win(g, "", name, v), starts_with(name, "--").
view cvar(k: str, y: int, name: str, v: str)
cvar(k, y, name, v) :- elsig(k, y, g), gcvar(g, name, v).
view cvarel(k: str, y: int)
cvarel(k, y) :- cvar(k, y, _, _).

// A var() is looked up from the nearest element (the box's own or one above
// it) that declares any custom property: no element between declares one, so
// elements with the same style and that element have the same values. A
// style without var() needs no substitution. Cache each box owner's scope
// independently of which dynamic overrides are active, so a hover does not
// repeat ancestor searches or invalidate unchanged static style keys.
view gvar(g: str, pe: str)
gvar(g, pe) :- gdecl(g, pe, _, v), svm1(v, _).
view pgvar(g: str, pe: str)
pgvar(g, pe) :- pgdecl(g, pe, _, v), has_var(v).
view scopeowner(k: str, y: int)
scopeowner(k, y) :- box(_, y, k, _).
// (the depths of the element and those above it that declare one; the deepest)
view vscc(k: str, y: int, d: int)
vscc(k, y, d) :- scopeowner(k, y), cvarel(k, y), depth(k, y, d).
vscc(k, y, d) :- scopeowner(k, y), anc(k, y, a, ay), cvarel(a, ay), depth(a, ay, d).
view vscd(k: str, y: int, d: int)
vscd(k, y, max(d)) :- vscc(k, y, d).
view escope(k: str, y: int, sk: str, sy: int)
escope(k, y, k, y) :- vscd(k, y, d), cvarel(k, y), depth(k, y, d).
escope(k, y, a, ay) :- vscd(k, y, d), anc(k, y, a, ay), cvarel(a, ay), depth(a, ay, d).
escope(k, y, "", 0) :- scopeowner(k, y), not vscd(k, y, _).

// a box's values' key: its style, pseudo-element and that element
view bq0(b: str, y: int, g: str, pe: str, sk: str, sy: int)
bq0(b, y, g, pe, a, ay) :- bg(b, y, g, pe), gvar(g, pe), box(b, y, k, _), escope(k, y, a, ay).
bq0(b, y, g, pe, "", 0) :- bg(b, y, g, pe), not gvar(g, pe).
view pbq0(b: str, y: int, g: str, pe: str, sk: str, sy: int)
pbq0(b, y, g, pe, a, ay) :- pbg(b, y, g, pe), pgvar(g, pe), box(b, y, k, _), escope(k, y, a, ay).
pbq0(b, y, g, pe, "", 0) :- pbg(b, y, g, pe), not pgvar(g, pe).
fn q_id(g: str, pe: str, sk: str, sy: int) = enc(g) ++ enc(pe) ++ enc(sk) ++ show(sy).
view bq(b: str, y: int, q: str)
bq(b, y, q_id(g, pe, sk, sy)) :- bq0(b, y, g, pe, sk, sy).
view pbq(b: str, y: int, q: str)
pbq(b, y, q_id(g, pe, sk, sy)) :- pbq0(b, y, g, pe, sk, sy).
view qs(q: str, g: str, pe: str, sk: str, sy: int)
qs(q_id(g, pe, sk, sy), g, pe, sk, sy) :- bq0(_, _, g, pe, sk, sy).
view pqs(q: str, g: str, pe: str, sk: str, sy: int)
pqs(q_id(g, pe, sk, sy), g, pe, sk, sy) :- pbq0(_, _, g, pe, sk, sy).
view qdecl(q: str, p: str, v: str)
qdecl(q, p, v) :- qs(q, g, pe, _, _), gdecl(g, pe, p, v).
// a box's dynamic paint overrides (:hover, :focus, ...), keyed apart
view dpb(b: str, y: int, l: list<(str, str)>)
dpb(k, y, collect((p, v))) :- box(k, y, k, 0), dwin(k, y, "", p, v), paint_prop(p).
dpb(b, y, collect((p, v))) :- box(b, y, k, 1), dwin(k, y, "before", p, v), paint_prop(p).
dpb(b, y, collect((p, v))) :- box(b, y, k, 3), dwin(k, y, "after", p, v), paint_prop(p).
view dpp(b: str, y: int, p: str)
dpp(b, y, x.0) :- dpb(b, y, l), x in l.
fn dpb_id(l: list<(str, str)>) = fold l from "~" with (x, a) => a ++ enc(x.0) ++ enc(x.1).
view dq(b: str, y: int, q: str, l: list<(str, str)>)
dq(b, y, q_id(dpb_id(l), "", sk, sy), l) :- dpb(b, y, l), box(b, y, k, _), escope(k, y, sk, sy).
pqs(q, "", "", sk, sy) :- dq(b, y, q, _), box(b, y, k, _), escope(k, y, sk, sy).
view pqdecl(q: str, p: str, v: str)
pqdecl(q, p, v) :- pqs(q, g, pe, _, _), pgdecl(g, pe, p, v).
pqdecl(q, x.0, x.1) :- dq(_, _, q, l), x in l.

// the position of the first sub in s, or -1
fn find_sub(s: str, sub: str) = if s == "" then -1 else find(s, sub).

// the position of the ) that closes s (which starts just after a "(")
fn close_paren(s: str) =
  let total = fold chars(s) from 0 with (c, n) => n + (if c == "(" then 1 else if c == ")" then -1 else 0) in
  (fold chars(s) from (len(s), total, -1) with (c, acc) =>
     let pj = acc.1.0 - (if c == "(" then 1 else if c == ")" then -1 else 0) in
     (acc.0 - 1, pj, if c == ")" && pj == 0 then acc.0 - 1 else acc.1.1)).1.1.

// the first var(...) of s: the text before it, the name, the fallback, the text after it
fn first_var(s: str) =
  let i = find_sub(s, "var(") in
  let rest = rest_after(s, i + 4) in
  let j = close_paren(rest) in
  let arg = if j < 0 then rest else take(rest, j) in
  let comma = index_of(arg, ",") in
  (found: i >= 0, pre: take(s, i), name: trim(if comma < 0 then arg else take(arg, comma)),
   fallback: (if comma < 0 then "" else trim(rest_after(arg, comma + 1))), post: (if j < 0 then "" else rest_after(rest, j + 1))).

// whether a value has a var() (one pass over it)
fn has_var(v: str) = find(v, "var(") >= 0.

// layout values: a value with a var() goes through up to three substitutions
// (each distinct value worked out once); one without is final as declared
view sv0v(v: str)
sv0v(v) :- gdecl(_, _, _, v).
view svm1(v: str, f: (found: bool, pre: str, name: str, fallback: str, post: str))
svm1(v, first_var(v)) :- sv0v(v), has_var(v).
view vf1(q: str, p: str, f: (found: bool, pre: str, name: str, fallback: str, post: str))
vf1(q, p, f) :- qdecl(q, p, v), svm1(v, f).
view vneed1(k: str, y: int, name: str)
vneed1(sk, sy, f.name) :- vf1(q, _, f), f.found, qs(q, _, _, sk, sy).
view vcand1(k: str, y: int, name: str, d: int, v: str)
vcand1(k, y, name, d, v) :- vneed1(k, y, name), cvar(k, y, name, v), depth(k, y, d).
vcand1(k, y, name, d, v) :- vneed1(k, y, name), anc(k, y, a, ay), cvar(a, ay, name, v), depth(a, ay, d).
view vdeep1(k: str, y: int, name: str, d: int)
vdeep1(k, y, name, max(d)) :- vcand1(k, y, name, d, _).
view vval1(k: str, y: int, name: str, v: str)
vval1(k, y, name, v) :- vcand1(k, y, name, d, v), vdeep1(k, y, name, d).
view sv1x(q: str, p: str, v: str)
sv1x(q, p, v) :- vf1(q, p, f), !f.found, qdecl(q, p, v).
sv1x(q, p, f.pre ++ v ++ f.post) :- vf1(q, p, f), f.found, qs(q, _, _, sk, sy), vval1(sk, sy, f.name, v).
sv1x(q, p, f.pre ++ f.fallback ++ f.post) :- vf1(q, p, f), f.found, qs(q, _, _, sk, sy),
  not vval1(sk, sy, f.name, _).
view sv1v(v: str)
sv1v(v) :- sv1x(_, _, v).
view svm2(v: str, f: (found: bool, pre: str, name: str, fallback: str, post: str))
svm2(v, first_var(v)) :- sv1v(v), has_var(v).
view vf2(q: str, p: str, f: (found: bool, pre: str, name: str, fallback: str, post: str))
vf2(q, p, f) :- sv1x(q, p, v), svm2(v, f).
view vneed2(k: str, y: int, name: str)
vneed2(sk, sy, f.name) :- vf2(q, _, f), f.found, qs(q, _, _, sk, sy).
view vcand2(k: str, y: int, name: str, d: int, v: str)
vcand2(k, y, name, d, v) :- vneed2(k, y, name), cvar(k, y, name, v), depth(k, y, d).
vcand2(k, y, name, d, v) :- vneed2(k, y, name), anc(k, y, a, ay), cvar(a, ay, name, v), depth(a, ay, d).
view vdeep2(k: str, y: int, name: str, d: int)
vdeep2(k, y, name, max(d)) :- vcand2(k, y, name, d, _).
view vval2(k: str, y: int, name: str, v: str)
vval2(k, y, name, v) :- vcand2(k, y, name, d, v), vdeep2(k, y, name, d).
view sv2x(q: str, p: str, v: str)
sv2x(q, p, v) :- vf2(q, p, f), !f.found, sv1x(q, p, v).
sv2x(q, p, f.pre ++ v ++ f.post) :- vf2(q, p, f), f.found, qs(q, _, _, sk, sy), vval2(sk, sy, f.name, v).
sv2x(q, p, f.pre ++ f.fallback ++ f.post) :- vf2(q, p, f), f.found, qs(q, _, _, sk, sy),
  not vval2(sk, sy, f.name, _).
view sv2v(v: str)
sv2v(v) :- sv2x(_, _, v).
view svm3(v: str, f: (found: bool, pre: str, name: str, fallback: str, post: str))
svm3(v, first_var(v)) :- sv2v(v), has_var(v).
view vf3(q: str, p: str, f: (found: bool, pre: str, name: str, fallback: str, post: str))
vf3(q, p, f) :- sv2x(q, p, v), svm3(v, f).
view vneed3(k: str, y: int, name: str)
vneed3(sk, sy, f.name) :- vf3(q, _, f), f.found, qs(q, _, _, sk, sy).
view vcand3(k: str, y: int, name: str, d: int, v: str)
vcand3(k, y, name, d, v) :- vneed3(k, y, name), cvar(k, y, name, v), depth(k, y, d).
vcand3(k, y, name, d, v) :- vneed3(k, y, name), anc(k, y, a, ay), cvar(a, ay, name, v), depth(a, ay, d).
view vdeep3(k: str, y: int, name: str, d: int)
vdeep3(k, y, name, max(d)) :- vcand3(k, y, name, d, _).
view vval3(k: str, y: int, name: str, v: str)
vval3(k, y, name, v) :- vcand3(k, y, name, d, v), vdeep3(k, y, name, d).
view sv3x(q: str, p: str, v: str)
sv3x(q, p, v) :- vf3(q, p, f), !f.found, sv2x(q, p, v).
sv3x(q, p, f.pre ++ v ++ f.post) :- vf3(q, p, f), f.found, qs(q, _, _, sk, sy), vval3(sk, sy, f.name, v).
sv3x(q, p, f.pre ++ f.fallback ++ f.post) :- vf3(q, p, f), f.found, qs(q, _, _, sk, sy),
  not vval3(sk, sy, f.name, _).
view sv3(q: str, p: str, v: str)
sv3(q, p, v) :- qdecl(q, p, v), not svm1(v, _).
sv3(q, p, v) :- sv1x(q, p, v), not svm2(v, _).
sv3(q, p, v) :- sv2x(q, p, v), not svm3(v, _).
sv3(q, p, v) :- sv3x(q, p, v).

// paint values: a value with a var() goes through up to three substitutions
// (each distinct value worked out once); one without is final as declared
view psv0v(v: str)
psv0v(v) :- pgdecl(_, _, _, v).
psv0v(v) :- dq(_, _, _, l), x in l, v = x.1.
view psvm1(v: str, f: (found: bool, pre: str, name: str, fallback: str, post: str))
psvm1(v, first_var(v)) :- psv0v(v), has_var(v).
view pvf1(q: str, p: str, f: (found: bool, pre: str, name: str, fallback: str, post: str))
pvf1(q, p, f) :- pqdecl(q, p, v), psvm1(v, f).
view pvneed1(k: str, y: int, name: str)
pvneed1(sk, sy, f.name) :- pvf1(q, _, f), f.found, pqs(q, _, _, sk, sy).
view pvcand1(k: str, y: int, name: str, d: int, v: str)
pvcand1(k, y, name, d, v) :- pvneed1(k, y, name), cvar(k, y, name, v), depth(k, y, d).
pvcand1(k, y, name, d, v) :- pvneed1(k, y, name), anc(k, y, a, ay), cvar(a, ay, name, v), depth(a, ay, d).
view pvdeep1(k: str, y: int, name: str, d: int)
pvdeep1(k, y, name, max(d)) :- pvcand1(k, y, name, d, _).
view pvval1(k: str, y: int, name: str, v: str)
pvval1(k, y, name, v) :- pvcand1(k, y, name, d, v), pvdeep1(k, y, name, d).
view psv1x(q: str, p: str, v: str)
psv1x(q, p, v) :- pvf1(q, p, f), !f.found, pqdecl(q, p, v).
psv1x(q, p, f.pre ++ v ++ f.post) :- pvf1(q, p, f), f.found, pqs(q, _, _, sk, sy), pvval1(sk, sy, f.name, v).
psv1x(q, p, f.pre ++ f.fallback ++ f.post) :- pvf1(q, p, f), f.found, pqs(q, _, _, sk, sy),
  not pvval1(sk, sy, f.name, _).
view psv1v(v: str)
psv1v(v) :- psv1x(_, _, v).
view psvm2(v: str, f: (found: bool, pre: str, name: str, fallback: str, post: str))
psvm2(v, first_var(v)) :- psv1v(v), has_var(v).
view pvf2(q: str, p: str, f: (found: bool, pre: str, name: str, fallback: str, post: str))
pvf2(q, p, f) :- psv1x(q, p, v), psvm2(v, f).
view pvneed2(k: str, y: int, name: str)
pvneed2(sk, sy, f.name) :- pvf2(q, _, f), f.found, pqs(q, _, _, sk, sy).
view pvcand2(k: str, y: int, name: str, d: int, v: str)
pvcand2(k, y, name, d, v) :- pvneed2(k, y, name), cvar(k, y, name, v), depth(k, y, d).
pvcand2(k, y, name, d, v) :- pvneed2(k, y, name), anc(k, y, a, ay), cvar(a, ay, name, v), depth(a, ay, d).
view pvdeep2(k: str, y: int, name: str, d: int)
pvdeep2(k, y, name, max(d)) :- pvcand2(k, y, name, d, _).
view pvval2(k: str, y: int, name: str, v: str)
pvval2(k, y, name, v) :- pvcand2(k, y, name, d, v), pvdeep2(k, y, name, d).
view psv2x(q: str, p: str, v: str)
psv2x(q, p, v) :- pvf2(q, p, f), !f.found, psv1x(q, p, v).
psv2x(q, p, f.pre ++ v ++ f.post) :- pvf2(q, p, f), f.found, pqs(q, _, _, sk, sy), pvval2(sk, sy, f.name, v).
psv2x(q, p, f.pre ++ f.fallback ++ f.post) :- pvf2(q, p, f), f.found, pqs(q, _, _, sk, sy),
  not pvval2(sk, sy, f.name, _).
view psv2v(v: str)
psv2v(v) :- psv2x(_, _, v).
view psvm3(v: str, f: (found: bool, pre: str, name: str, fallback: str, post: str))
psvm3(v, first_var(v)) :- psv2v(v), has_var(v).
view pvf3(q: str, p: str, f: (found: bool, pre: str, name: str, fallback: str, post: str))
pvf3(q, p, f) :- psv2x(q, p, v), psvm3(v, f).
view pvneed3(k: str, y: int, name: str)
pvneed3(sk, sy, f.name) :- pvf3(q, _, f), f.found, pqs(q, _, _, sk, sy).
view pvcand3(k: str, y: int, name: str, d: int, v: str)
pvcand3(k, y, name, d, v) :- pvneed3(k, y, name), cvar(k, y, name, v), depth(k, y, d).
pvcand3(k, y, name, d, v) :- pvneed3(k, y, name), anc(k, y, a, ay), cvar(a, ay, name, v), depth(a, ay, d).
view pvdeep3(k: str, y: int, name: str, d: int)
pvdeep3(k, y, name, max(d)) :- pvcand3(k, y, name, d, _).
view pvval3(k: str, y: int, name: str, v: str)
pvval3(k, y, name, v) :- pvcand3(k, y, name, d, v), pvdeep3(k, y, name, d).
view psv3x(q: str, p: str, v: str)
psv3x(q, p, v) :- pvf3(q, p, f), !f.found, psv2x(q, p, v).
psv3x(q, p, f.pre ++ v ++ f.post) :- pvf3(q, p, f), f.found, pqs(q, _, _, sk, sy), pvval3(sk, sy, f.name, v).
psv3x(q, p, f.pre ++ f.fallback ++ f.post) :- pvf3(q, p, f), f.found, pqs(q, _, _, sk, sy),
  not pvval3(sk, sy, f.name, _).
view psv3(q: str, p: str, v: str)
psv3(q, p, v) :- pqdecl(q, p, v), not psvm1(v, _).
psv3(q, p, v) :- psv1x(q, p, v), not psvm2(v, _).
psv3(q, p, v) :- psv2x(q, p, v), not psvm3(v, _).
psv3(q, p, v) :- psv3x(q, p, v).

// a box's values, shorthands' parts taken
view pv(q: str, p: str, v: str)
pv(q, p, v) :- sv3(q, p, v0), lvm(p, v0, v).
view sv3pv(p: str, v: str)
sv3pv(p, v) :- sv3(_, p, v).
view lvm(p: str, v0: str, v: str)
lvm(p, v0, v) :- sv3pv(p, v0), v = longhand_value(p, v0), !css_wide(v).

// and the paint-only ones (by box: painting reads them per box)
view ppv(b: str, y: int, p: str, v: str)
ppv(b, y, p, v) :- pbq(b, y, q), qppv(q, p, v), not dpp(b, y, p).
ppv(b, y, p, v) :- dq(b, y, q, _), qppv(q, p, v).
view qppv(q: str, p: str, v: str)
qppv(q, p, v) :- psv3(q, p, v0), plvm(p, v0, v).
view psv3pv(p: str, v: str)
psv3pv(p, v) :- psv3(_, p, v).
view plvm(p: str, v0: str, v: str)
plvm(p, v0, v) :- psv3pv(p, v0), v = longhand_value(p, v0), !css_wide(v).

// the scroll bar's width (a rule for ::-webkit-scrollbar alone), as a
// declaration of every box: a scrolling box's content leaves it room
view sbw_val(v: str)
sbw_val(v) :- psel(ri, _, s), s == "::-webkit-scrollbar", pdecl(ri, _, "width", v, _).
pv(q, "-olr-sbw", v) :- qs(q, _, _, _, _), sbw_val(v).
view plist(q: str, l: list<(str, str)>)
plist(q, collect((p, v))) :- pv(q, p, v).

view btag(b: str, y: int, tag: str)
btag(b, y, t) :- box(b, y, k, 0), etag(k, y, t).
btag(b, y, "") :- box(b, y, _, kind), kind > 0.

// Only a box with a vw or vh length reads the window's size: the others'
// records stay as they are when it is resized, and so does what is worked
// out from them alone.
// (each distinct value tested once)
view lvmvw(p: str, v0: str)
lvmvw(p, v0) :- lvm(p, v0, v), contains(v, "vw") || contains(v, "vh").
view qvdep(q: str)
qvdep(q) :- sv3(q, p, v0), lvmvw(p, v0).
view vdep(b: str, y: int)
vdep(b, y) :- bq(b, y, q), qvdep(q).
// a box with declarations
view hasl(b: str, y: int)
hasl(b, y) :- bq(b, y, q), plist(q, _).
view blr0(b: str, y: int, r: lrec_t)
blr0(b, y, r) :- bq(b, y, q), plist(q, l), box(b, y, _, kind), btag(b, y, t), not vdep(b, y), lrm(l, t, kind, r).
// the layout records of the boxes' declarations (each worked out once,
// however many boxes have them)
view lrk(l: list<(str, str)>, t: str, kind: int)
lrk(l, t, kind) :- bq(b, y, q), plist(q, l), box(b, y, _, kind), btag(b, y, t), not vdep(b, y).
view lrm(l: list<(str, str)>, t: str, kind: int, r: lrec_t)
lrm(l, t, kind, lrec(l, t, kind, 0, 0)) :- lrk(l, t, kind).
blr0(b, y, r) :- box(b, y, _, kind), btag(b, y, t), not hasl(b, y), lrm(nil<(str, str)>, t, kind, r).
lrk(nil<(str, str)>, t, kind) :- box(b, y, _, kind), btag(b, y, t), not hasl(b, y).
view blrv(b: str, y: int, r: lrec_t)
blrv(b, y, lrec(l, t, kind, w, h)) :- bq(b, y, q), plist(q, l), box(b, y, _, kind), btag(b, y, t), vdep(b, y),
  vp(w, h).
view blr(b: str, y: int, r: lrec_t)
blr(b, y, r) :- blr0(b, y, r).
blr(b, y, r) :- blrv(b, y, r).

// ---------- layout ----------

// The passes run one parent at a time, level by level (the levels below,
// written by gen_levels.py): a change lays out again only the parents it
// reaches, with incremental ticks.

// the box tree by parent: a box's children, looked up by the parent
view kid(p: str, py: int, b: str, y: int)
kid(p, py, b, y) :- bpar(b, y, p, py).
view haskid(p: str, py: int)
haskid(p, py) :- kid(p, py, _, _).

// the boxes at each depth (by depth: a level finds its boxes by lookup)
view atd(d: int, b: str, y: int)
atd(d, b, y) :- bdepth(b, y, d).

// a box's place among its siblings, as a key that sorts the last first
view dkey(b: str, y: int, k: (int, (int, int)))
dkey(b, y, (0 - key.0, (0 - key.1.0, 0 - key.1.1.1))) :- bkey(b, y, key).

// pass 1, top down: inherited text properties (fnt, by level below)

// text: glyphs and their widths (asked of the host)
fn transform(s: str, tt: int) = if tt == 1 then upper(s) else if tt == 2 then lower(s) else s.
// (the host's font: 1000 + weight * 4 + 2 if italic + 1 if monospace)
fn font_id(h: inh_t) = 1000 + h.wt * 4 + (if h.ital then 2 else 0) + (if h.mono then 1 else 0).

// a box's glyphs, and each of them numbered (apart: a glyph fact checked
// again looks up the box's list rather than splitting its text again)
view tgs(b: str, y: int, l: list<str>, font: int)
tgs(b, y, if esc then css_glyphs(transform(s, h.tt)) else glyphs(transform(squash_ws(s, h.ws), h.tt)), font_id(h)) :-
  btext(b, y, s, esc), fnt(b, y, h), not tail_space(b, y).
// (a run that ends in white space, its element's children after it: one
// space stays between them, as a no-break space: it is the run's own width)
tgs(b, y, glyphs(transform(squash_ws(s, h.ws), h.tt) ++ " "), font_id(h)) :-
  btext(b, y, s, false), fnt(b, y, h), tail_space(b, y).
view tail_space(b: str, y: int)
tail_space(b, y) :- box(b, y, k, 2), etext(k, y, s), s != "", is_ws(rest_after(s, len(s) - 1)), kids(k, y, _),
  trim(s) != "".
view tg(b: str, y: int, i: int, g: str, font: int)
tg(b, y, i, g, f) :- tgs(b, y, l, f), (i, g) in enumerate(l).

// white space runs as one space, unless white-space keeps them
fn squash_ws(s: str, ws: int) = if ws == 2 || ws == 3 then s else squash(s).
fn squash(s: str) =
  join((fold chars(s) from (nil<str>, false) with (c, acc) =>
          if is_ws(c) then (acc.0, true)
          else (c :: (if acc.1 && acc.0 != nil<str> then " " :: acc.0 else acc.0), false)).0).

// Resolve a font/glyph pair once, however many text cells use it. These
// tables remain reusable when the text changes but its alphabet does not.
view used_glyph(font: int, g: str)
used_glyph(f, g) :- tg(_, _, _, g, f).
// Keep the shared relation at the output boundary as well: its key is the
// font/glyph pair, independent of the cells that use it.
key used_glyph(font, g).
view glyph_width(font: int, g: str, w: int)
glyph_width(f, g, w) :- used_glyph(f, g), gl(f, g, w).
glyph_width(f, g, 550) :- used_glyph(f, g), not gl(f, g, _).
view gw(b: str, y: int, i: int, g: str, w: int)
gw(b, y, i, g, w) :- tg(b, y, i, g, f), glyph_width(f, g, w).

output need_glyph(font: int, g: str)
need_glyph(f, g) :- used_glyph(f, g), not gl(f, g, _).

view tgl(b: str, y: int, l: list<(int, (str, int))>)
tgl(b, y, collect((i, (g, w)))) :- gw(b, y, i, g, w).

view tws(b: str, y: int, ws: list<(str, int)>, space: int)
tws(b, y, words_of(l, h.fs, h.ls, h.ws == 1 || h.ws == 2, h.ws == 3, h.ws >= 2), space_w(l, h.fs, h.ls)) :- tgl(b, y, l), fnt(b, y, h).
view trw(b: str, y: int, l: list<(int, (str, int))>)
trw(b, y, collect((0 - j, w))) :- tws(b, y, ws, _), (j, w) in enumerate(ws).

fn seconds_w(l: list<(int, (str, int))>) = fold l from nil<(str, int)> with (x, acc) => x.1 :: acc.
fn no_txt() = (rwords: nil<(str, int)>, total: 0, min: 0, space: 0, lh: 0).

view btxt0(b: str, y: int, t: txt_t)
btxt0(b, y, (rwords: seconds_w(l), total: sum_w(ws, sp), min: max_w(ws), space: sp, lh: line_px(h.lhk, h.fs, h.mono))) :-
  trw(b, y, l), not seltext(b, y), tws(b, y, ws, sp), fnt(b, y, h).
// (a select's line: a px of the browser's own padding above and below)
btxt0(b, y, (rwords: seconds_w(l), total: sum_w(ws, sp), min: max_w(ws), space: sp, lh: line_px(h.lhk, h.fs, h.mono) + 200)) :-
  trw(b, y, l), seltext(b, y), tws(b, y, ws, sp), fnt(b, y, h).
view seltext(b: str, y: int)
seltext(b, y) :- box(b, y, k, 2), etag(k, y, "select").
btxt0(b, y, no_txt()) :- box(b, y, _, _), not trw(b, y, _).
// (an inline element whose one child is text with a forced break: that
// text's, so the element goes on in its line as the text does: layout.ol, role 5)
view nbkid(b: str, y: int, n: int)
nbkid(b, y, count()) :- bpar(_, _, b, y).
view forced_text(b: str, y: int, t: txt_t)
forced_text(b, y, t) :- btxt0(b, y, t), has_brk(t.rwords).
view sbrk(b: str, y: int, t: txt_t)
sbrk(b, y, t) :- forced_text(c, cy, t), box(c, cy, _, 2), bpar(c, cy, b, y), nbkid(b, y, 1), blr(b, y, r),
  r.disp == 2.
view btxt(b: str, y: int, t: txt_t)
btxt(b, y, t) :- btxt0(b, y, t), not sbrk(b, y, _).
btxt(b, y, t) :- sbrk(b, y, t).

// pass 2, bottom up: intrinsic sizes (isz, by level below)
// Intrinsic sizing consumes three metrics, never the text's bytes or word
// list. Equal-width edits therefore leave its items and parent sums intact.
view intrinsic_text(b: str, y: int, t: intrinsic_text_t)
intrinsic_text(b, y, (total: t.total, min: t.min, lh: t.lh)) :- btxt(b, y, t).
view it2(b: str, y: int, x: item2_t)
it2(b, y, (b: b, y: y, d: d, r: r, fs: h.fs, txt: t)) :- bdepth(b, y, d), blr(b, y, r), fnt(b, y, h), intrinsic_text(b, y, t).
fn sum_kids(l: list<(str, (int, kagg_t))>) = fold l from no_kids() with (e, acc) => merge_kids(acc, e.1.1).

// ---------- tables ----------
//
// A table's rows are laid out as grid rows on the table's columns (its own
// rows, and those of its row groups): a column whose cells give a percentage
// width as wide as its widest cell, the others sharing what is left as their
// widest cells' widths are to each other (a browser's automatic table layout,
// in a table of a given width). A cell spanning columns (colspan: the UA
// sheet's grid-column) is not measured. Measuring sizes, a row is a flex row.
fn is_tgroup(v: str) = v == "table-row-group" || v == "table-header-group" || v == "table-footer-group".
view tdisp(b: str, y: int, v: str)
tdisp(b, y, v) :- bq(b, y, q), plist(q, l), v = getp(l, "display", ""), v == "table" || v == "table-row" || is_tgroup(v).
view trow(b: str, y: int, t: str, ty: int)
trow(b, y, t, ty) :- tdisp(b, y, "table-row"), bpar(b, y, t, ty), tdisp(t, ty, "table").
trow(b, y, t, ty) :- tdisp(b, y, "table-row"), bpar(b, y, g, gy), tdisp(g, gy, v), is_tgroup(v), bpar(g, gy, t, ty),
  tdisp(t, ty, "table").
// each column's widest cell, and whether its cells give a percentage width
view tcolw(t: str, ty: int, i: int, w: int)
tcolw(t, ty, i, max(w)) :- trow(b, y, t, ty), sib(c, cy, i, _, b, y), isz(c, cy, s, _), not eattr(c, cy, "colspan", _),
  w = s.1.0.
view tcolpct(t: str, ty: int, i: int)
tcolpct(t, ty, i) :- trow(b, y, t, ty), sib(c, cy, i, _, b, y), bq(c, cy, q), plist(q, l),
  ends_with(trim(getp(l, "width", "")), "%").
view tcolt(t: str, ty: int, i: int, tr: len_t)
tcolt(t, ty, i, (u_px(), w)) :- tcolw(t, ty, i, w), tcolpct(t, ty, i).
tcolt(t, ty, i, (u_fr(), max2(w, 1))) :- tcolw(t, ty, i, w), not tcolpct(t, ty, i).
view tcolc(t: str, ty: int, l: list<(int, len_t)>)
tcolc(t, ty, collect((i, tr))) :- tcolt(t, ty, i, tr).
// (collect's list, last first: folded back into order)
fn seconds_len(l: list<(int, len_t)>) = fold l from nil<len_t> with (x, acc) => x.1 :: acc.
// a row's frame: a grid's, on its table's columns
fn as_grid_row(r: lrec_t, cols: list<len_t>) =
  (disp: 6, pos: r.pos, dir: r.dir, wrap: r.wrap, grow: r.grow, shrink: r.shrink, basis: r.basis, ai: r.ai, aself: r.aself,
   jc: r.jc, ji: r.ji, jself: r.jself, rgap: r.rgap, cgap: r.cgap, w: r.w, h: r.h, minw: r.minw, minh: r.minh,
   maxw: r.maxw, maxh: r.maxh, mt: r.mt, mr: r.mr, mb: r.mb, ml: r.ml, pt: r.pt, pr: r.pr, pb: r.pb, pl: r.pl,
   bt: r.bt, br: r.br, bb: r.bb, bl: r.bl, bbox: r.bbox, ovx: r.ovx, ovy: r.ovy, it: r.it, ir: r.ir, ib: r.ib,
   il: r.il, gcols: cols, grows: r.grows, gcs: r.gcs, gce: r.gce, grs: r.grs, gre: r.gre, fs: r.fs, lh: r.lh,
   mono: r.mono, wt: r.wt, ital: r.ital, ws: r.ws, ta: r.ta, tt: r.tt, ls: r.ls, sbw: r.sbw, sball: r.sball).
view trowc(b: str, y: int, l: list<len_t>)
trowc(b, y, seconds_len(l)) :- trow(b, y, t, ty), tcolc(t, ty, l).
view blr3(b: str, y: int, r: lrec_t)
blr3(b, y, as_grid_row(r, l)) :- blr(b, y, r), trowc(b, y, l).
blr3(b, y, r) :- blr(b, y, r), not trowc(b, y, _).

// a textarea of no set height: as tall as its rows of lines (rows, else 2)
// and its padding and border
view ta_rows(b: str, y: int, n: int)
ta_rows(b, y, number(v, 0) / 100) :- btag(b, y, "textarea"), box(b, y, b, 0), eattr(b, y, "rows", v), number(v, 0) >= 100.
ta_rows(b, y, 2) :- btag(b, y, "textarea"), box(b, y, b, 0), not eattr(b, y, "rows", _).
fn with_h(r: lrec_t, h: len_t) =
  (disp: r.disp, pos: r.pos, dir: r.dir, wrap: r.wrap, grow: r.grow, shrink: r.shrink, basis: r.basis, ai: r.ai, aself: r.aself,
   jc: r.jc, ji: r.ji, jself: r.jself, rgap: r.rgap, cgap: r.cgap, w: r.w, h: h, minw: r.minw, minh: r.minh,
   maxw: r.maxw, maxh: r.maxh, mt: r.mt, mr: r.mr, mb: r.mb, ml: r.ml, pt: r.pt, pr: r.pr, pb: r.pb, pl: r.pl,
   bt: r.bt, br: r.br, bb: r.bb, bl: r.bl, bbox: r.bbox, ovx: r.ovx, ovy: r.ovy, it: r.it, ir: r.ir, ib: r.ib,
   il: r.il, gcols: r.gcols, grows: r.grows, gcs: r.gcs, gce: r.gce, grs: r.grs, gre: r.gre, fs: r.fs, lh: r.lh,
   mono: r.mono, wt: r.wt, ital: r.ital, ws: r.ws, ta: r.ta, tt: r.tt, ls: r.ls, sbw: r.sbw, sball: r.sball).
view tah(b: str, y: int, h: int)
tah(b, y, n * line_px(f.lhk, f.fs, f.mono) + (if r.bbox then px(r.pt, f.fs, -1) + px(r.pb, f.fs, -1) + r.bt + r.bb else 0)) :-
  ta_rows(b, y, n), blr3(b, y, r), !is_set(r.h), fnt(b, y, f).
view blr5(b: str, y: int, r: lrec_t)
blr5(b, y, with_h(r, (u_px(), h))) :- blr3(b, y, r), tah(b, y, h).
blr5(b, y, r) :- blr3(b, y, r), not tah(b, y, _).

// pass 3: each box's frame going down (fr), then its height and its
// children's places going up (hb), by level below
view it3(b: str, y: int, x: item3_t)
it3(b, y, (b: b, y: y, d: d, r: r, fs: h.fs, inh: h, sz: s, k: k, txt: t, tag: g)) :- bdepth(b, y, d), blr5(b, y, r),
  fnt(b, y, h), isz(b, y, s, k), btxt(b, y, t), btag(b, y, g).

input viewport(rid: int, w: int, h: int)   // the window's size, px
view vp(w: int, h: int)
vp(w * 100, h * 100) :- viewport(_, w, h).

// ---- levels (written by gen_levels.py: edit it, not this) ----
// the boxes of each level, their items, and their parents
view atd0(b: str, y: int)
atd0(b, y) :- atd(0, b, y).
view kidp0(p: str, py: int, b: str, y: int)
kidp0(p, py, b, y) :- atd0(b, y), bpar(b, y, p, py).
view par0(b: str, y: int, p: str, py: int)
par0(b, y, p, py) :- kidp0(p, py, b, y).
view it2_0(b: str, y: int, x: item2_t)
it2_0(b, y, x) :- atd0(b, y), it2(b, y, x).
view it3_0(b: str, y: int, x: item3_t)
it3_0(b, y, x) :- atd0(b, y), it3(b, y, x).
view atd1(b: str, y: int)
atd1(b, y) :- atd(1, b, y).
view kidp1(p: str, py: int, b: str, y: int)
kidp1(p, py, b, y) :- atd1(b, y), bpar(b, y, p, py).
view par1(b: str, y: int, p: str, py: int)
par1(b, y, p, py) :- kidp1(p, py, b, y).
view it2_1(b: str, y: int, x: item2_t)
it2_1(b, y, x) :- atd1(b, y), it2(b, y, x).
view it3_1(b: str, y: int, x: item3_t)
it3_1(b, y, x) :- atd1(b, y), it3(b, y, x).
view atd2(b: str, y: int)
atd2(b, y) :- atd(2, b, y).
view kidp2(p: str, py: int, b: str, y: int)
kidp2(p, py, b, y) :- atd2(b, y), bpar(b, y, p, py).
view par2(b: str, y: int, p: str, py: int)
par2(b, y, p, py) :- kidp2(p, py, b, y).
view it2_2(b: str, y: int, x: item2_t)
it2_2(b, y, x) :- atd2(b, y), it2(b, y, x).
view it3_2(b: str, y: int, x: item3_t)
it3_2(b, y, x) :- atd2(b, y), it3(b, y, x).
view atd3(b: str, y: int)
atd3(b, y) :- atd(3, b, y).
view kidp3(p: str, py: int, b: str, y: int)
kidp3(p, py, b, y) :- atd3(b, y), bpar(b, y, p, py).
view par3(b: str, y: int, p: str, py: int)
par3(b, y, p, py) :- kidp3(p, py, b, y).
view it2_3(b: str, y: int, x: item2_t)
it2_3(b, y, x) :- atd3(b, y), it2(b, y, x).
view it3_3(b: str, y: int, x: item3_t)
it3_3(b, y, x) :- atd3(b, y), it3(b, y, x).
view atd4(b: str, y: int)
atd4(b, y) :- atd(4, b, y).
view kidp4(p: str, py: int, b: str, y: int)
kidp4(p, py, b, y) :- atd4(b, y), bpar(b, y, p, py).
view par4(b: str, y: int, p: str, py: int)
par4(b, y, p, py) :- kidp4(p, py, b, y).
view it2_4(b: str, y: int, x: item2_t)
it2_4(b, y, x) :- atd4(b, y), it2(b, y, x).
view it3_4(b: str, y: int, x: item3_t)
it3_4(b, y, x) :- atd4(b, y), it3(b, y, x).
view atd5(b: str, y: int)
atd5(b, y) :- atd(5, b, y).
view kidp5(p: str, py: int, b: str, y: int)
kidp5(p, py, b, y) :- atd5(b, y), bpar(b, y, p, py).
view par5(b: str, y: int, p: str, py: int)
par5(b, y, p, py) :- kidp5(p, py, b, y).
view it2_5(b: str, y: int, x: item2_t)
it2_5(b, y, x) :- atd5(b, y), it2(b, y, x).
view it3_5(b: str, y: int, x: item3_t)
it3_5(b, y, x) :- atd5(b, y), it3(b, y, x).
view atd6(b: str, y: int)
atd6(b, y) :- atd(6, b, y).
view kidp6(p: str, py: int, b: str, y: int)
kidp6(p, py, b, y) :- atd6(b, y), bpar(b, y, p, py).
view par6(b: str, y: int, p: str, py: int)
par6(b, y, p, py) :- kidp6(p, py, b, y).
view it2_6(b: str, y: int, x: item2_t)
it2_6(b, y, x) :- atd6(b, y), it2(b, y, x).
view it3_6(b: str, y: int, x: item3_t)
it3_6(b, y, x) :- atd6(b, y), it3(b, y, x).
view atd7(b: str, y: int)
atd7(b, y) :- atd(7, b, y).
view kidp7(p: str, py: int, b: str, y: int)
kidp7(p, py, b, y) :- atd7(b, y), bpar(b, y, p, py).
view par7(b: str, y: int, p: str, py: int)
par7(b, y, p, py) :- kidp7(p, py, b, y).
view it2_7(b: str, y: int, x: item2_t)
it2_7(b, y, x) :- atd7(b, y), it2(b, y, x).
view it3_7(b: str, y: int, x: item3_t)
it3_7(b, y, x) :- atd7(b, y), it3(b, y, x).
view atd8(b: str, y: int)
atd8(b, y) :- atd(8, b, y).
view kidp8(p: str, py: int, b: str, y: int)
kidp8(p, py, b, y) :- atd8(b, y), bpar(b, y, p, py).
view par8(b: str, y: int, p: str, py: int)
par8(b, y, p, py) :- kidp8(p, py, b, y).
view it2_8(b: str, y: int, x: item2_t)
it2_8(b, y, x) :- atd8(b, y), it2(b, y, x).
view it3_8(b: str, y: int, x: item3_t)
it3_8(b, y, x) :- atd8(b, y), it3(b, y, x).
view atd9(b: str, y: int)
atd9(b, y) :- atd(9, b, y).
view kidp9(p: str, py: int, b: str, y: int)
kidp9(p, py, b, y) :- atd9(b, y), bpar(b, y, p, py).
view par9(b: str, y: int, p: str, py: int)
par9(b, y, p, py) :- kidp9(p, py, b, y).
view it2_9(b: str, y: int, x: item2_t)
it2_9(b, y, x) :- atd9(b, y), it2(b, y, x).
view it3_9(b: str, y: int, x: item3_t)
it3_9(b, y, x) :- atd9(b, y), it3(b, y, x).
view atd10(b: str, y: int)
atd10(b, y) :- atd(10, b, y).
view kidp10(p: str, py: int, b: str, y: int)
kidp10(p, py, b, y) :- atd10(b, y), bpar(b, y, p, py).
view par10(b: str, y: int, p: str, py: int)
par10(b, y, p, py) :- kidp10(p, py, b, y).
view it2_10(b: str, y: int, x: item2_t)
it2_10(b, y, x) :- atd10(b, y), it2(b, y, x).
view it3_10(b: str, y: int, x: item3_t)
it3_10(b, y, x) :- atd10(b, y), it3(b, y, x).
view atd11(b: str, y: int)
atd11(b, y) :- atd(11, b, y).
view kidp11(p: str, py: int, b: str, y: int)
kidp11(p, py, b, y) :- atd11(b, y), bpar(b, y, p, py).
view par11(b: str, y: int, p: str, py: int)
par11(b, y, p, py) :- kidp11(p, py, b, y).
view it2_11(b: str, y: int, x: item2_t)
it2_11(b, y, x) :- atd11(b, y), it2(b, y, x).
view it3_11(b: str, y: int, x: item3_t)
it3_11(b, y, x) :- atd11(b, y), it3(b, y, x).
view atd12(b: str, y: int)
atd12(b, y) :- atd(12, b, y).
view kidp12(p: str, py: int, b: str, y: int)
kidp12(p, py, b, y) :- atd12(b, y), bpar(b, y, p, py).
view par12(b: str, y: int, p: str, py: int)
par12(b, y, p, py) :- kidp12(p, py, b, y).
view it2_12(b: str, y: int, x: item2_t)
it2_12(b, y, x) :- atd12(b, y), it2(b, y, x).
view it3_12(b: str, y: int, x: item3_t)
it3_12(b, y, x) :- atd12(b, y), it3(b, y, x).
view atd13(b: str, y: int)
atd13(b, y) :- atd(13, b, y).
view kidp13(p: str, py: int, b: str, y: int)
kidp13(p, py, b, y) :- atd13(b, y), bpar(b, y, p, py).
view par13(b: str, y: int, p: str, py: int)
par13(b, y, p, py) :- kidp13(p, py, b, y).
view it2_13(b: str, y: int, x: item2_t)
it2_13(b, y, x) :- atd13(b, y), it2(b, y, x).
view it3_13(b: str, y: int, x: item3_t)
it3_13(b, y, x) :- atd13(b, y), it3(b, y, x).
view atd14(b: str, y: int)
atd14(b, y) :- atd(14, b, y).
view kidp14(p: str, py: int, b: str, y: int)
kidp14(p, py, b, y) :- atd14(b, y), bpar(b, y, p, py).
view par14(b: str, y: int, p: str, py: int)
par14(b, y, p, py) :- kidp14(p, py, b, y).
view it2_14(b: str, y: int, x: item2_t)
it2_14(b, y, x) :- atd14(b, y), it2(b, y, x).
view it3_14(b: str, y: int, x: item3_t)
it3_14(b, y, x) :- atd14(b, y), it3(b, y, x).
view atd15(b: str, y: int)
atd15(b, y) :- atd(15, b, y).
view kidp15(p: str, py: int, b: str, y: int)
kidp15(p, py, b, y) :- atd15(b, y), bpar(b, y, p, py).
view par15(b: str, y: int, p: str, py: int)
par15(b, y, p, py) :- kidp15(p, py, b, y).
view it2_15(b: str, y: int, x: item2_t)
it2_15(b, y, x) :- atd15(b, y), it2(b, y, x).
view it3_15(b: str, y: int, x: item3_t)
it3_15(b, y, x) :- atd15(b, y), it3(b, y, x).
view atd16(b: str, y: int)
atd16(b, y) :- atd(16, b, y).
view kidp16(p: str, py: int, b: str, y: int)
kidp16(p, py, b, y) :- atd16(b, y), bpar(b, y, p, py).
view par16(b: str, y: int, p: str, py: int)
par16(b, y, p, py) :- kidp16(p, py, b, y).
view it2_16(b: str, y: int, x: item2_t)
it2_16(b, y, x) :- atd16(b, y), it2(b, y, x).
view it3_16(b: str, y: int, x: item3_t)
it3_16(b, y, x) :- atd16(b, y), it3(b, y, x).
view atd17(b: str, y: int)
atd17(b, y) :- atd(17, b, y).
view kidp17(p: str, py: int, b: str, y: int)
kidp17(p, py, b, y) :- atd17(b, y), bpar(b, y, p, py).
view par17(b: str, y: int, p: str, py: int)
par17(b, y, p, py) :- kidp17(p, py, b, y).
view it2_17(b: str, y: int, x: item2_t)
it2_17(b, y, x) :- atd17(b, y), it2(b, y, x).
view it3_17(b: str, y: int, x: item3_t)
it3_17(b, y, x) :- atd17(b, y), it3(b, y, x).
view atd18(b: str, y: int)
atd18(b, y) :- atd(18, b, y).
view kidp18(p: str, py: int, b: str, y: int)
kidp18(p, py, b, y) :- atd18(b, y), bpar(b, y, p, py).
view par18(b: str, y: int, p: str, py: int)
par18(b, y, p, py) :- kidp18(p, py, b, y).
view it2_18(b: str, y: int, x: item2_t)
it2_18(b, y, x) :- atd18(b, y), it2(b, y, x).
view it3_18(b: str, y: int, x: item3_t)
it3_18(b, y, x) :- atd18(b, y), it3(b, y, x).
view atd19(b: str, y: int)
atd19(b, y) :- atd(19, b, y).
view kidp19(p: str, py: int, b: str, y: int)
kidp19(p, py, b, y) :- atd19(b, y), bpar(b, y, p, py).
view par19(b: str, y: int, p: str, py: int)
par19(b, y, p, py) :- kidp19(p, py, b, y).
view it2_19(b: str, y: int, x: item2_t)
it2_19(b, y, x) :- atd19(b, y), it2(b, y, x).
view it3_19(b: str, y: int, x: item3_t)
it3_19(b, y, x) :- atd19(b, y), it3(b, y, x).
view atd20(b: str, y: int)
atd20(b, y) :- atd(20, b, y).
view kidp20(p: str, py: int, b: str, y: int)
kidp20(p, py, b, y) :- atd20(b, y), bpar(b, y, p, py).
view par20(b: str, y: int, p: str, py: int)
par20(b, y, p, py) :- kidp20(p, py, b, y).
view it2_20(b: str, y: int, x: item2_t)
it2_20(b, y, x) :- atd20(b, y), it2(b, y, x).
view it3_20(b: str, y: int, x: item3_t)
it3_20(b, y, x) :- atd20(b, y), it3(b, y, x).
view atd21(b: str, y: int)
atd21(b, y) :- atd(21, b, y).
view kidp21(p: str, py: int, b: str, y: int)
kidp21(p, py, b, y) :- atd21(b, y), bpar(b, y, p, py).
view par21(b: str, y: int, p: str, py: int)
par21(b, y, p, py) :- kidp21(p, py, b, y).
view it2_21(b: str, y: int, x: item2_t)
it2_21(b, y, x) :- atd21(b, y), it2(b, y, x).
view it3_21(b: str, y: int, x: item3_t)
it3_21(b, y, x) :- atd21(b, y), it3(b, y, x).
view atd22(b: str, y: int)
atd22(b, y) :- atd(22, b, y).
view kidp22(p: str, py: int, b: str, y: int)
kidp22(p, py, b, y) :- atd22(b, y), bpar(b, y, p, py).
view par22(b: str, y: int, p: str, py: int)
par22(b, y, p, py) :- kidp22(p, py, b, y).
view it2_22(b: str, y: int, x: item2_t)
it2_22(b, y, x) :- atd22(b, y), it2(b, y, x).
view it3_22(b: str, y: int, x: item3_t)
it3_22(b, y, x) :- atd22(b, y), it3(b, y, x).
view atd23(b: str, y: int)
atd23(b, y) :- atd(23, b, y).
view kidp23(p: str, py: int, b: str, y: int)
kidp23(p, py, b, y) :- atd23(b, y), bpar(b, y, p, py).
view par23(b: str, y: int, p: str, py: int)
par23(b, y, p, py) :- kidp23(p, py, b, y).
view it2_23(b: str, y: int, x: item2_t)
it2_23(b, y, x) :- atd23(b, y), it2(b, y, x).
view it3_23(b: str, y: int, x: item3_t)
it3_23(b, y, x) :- atd23(b, y), it3(b, y, x).

// pass 1, going down: inherited text properties
view fnt0(b: str, y: int, h: inh_t)
fnt0(b, y, inherit(r, root_inh())) :- atd0(b, y), blr(b, y, r).
view fnt1(b: str, y: int, h: inh_t)
fnt1(b, y, inherit(r, h)) :- par1(b, y, p, py), fnt0(p, py, h), blr(b, y, r).
view fnt2(b: str, y: int, h: inh_t)
fnt2(b, y, inherit(r, h)) :- par2(b, y, p, py), fnt1(p, py, h), blr(b, y, r).
view fnt3(b: str, y: int, h: inh_t)
fnt3(b, y, inherit(r, h)) :- par3(b, y, p, py), fnt2(p, py, h), blr(b, y, r).
view fnt4(b: str, y: int, h: inh_t)
fnt4(b, y, inherit(r, h)) :- par4(b, y, p, py), fnt3(p, py, h), blr(b, y, r).
view fnt5(b: str, y: int, h: inh_t)
fnt5(b, y, inherit(r, h)) :- par5(b, y, p, py), fnt4(p, py, h), blr(b, y, r).
view fnt6(b: str, y: int, h: inh_t)
fnt6(b, y, inherit(r, h)) :- par6(b, y, p, py), fnt5(p, py, h), blr(b, y, r).
view fnt7(b: str, y: int, h: inh_t)
fnt7(b, y, inherit(r, h)) :- par7(b, y, p, py), fnt6(p, py, h), blr(b, y, r).
view fnt8(b: str, y: int, h: inh_t)
fnt8(b, y, inherit(r, h)) :- par8(b, y, p, py), fnt7(p, py, h), blr(b, y, r).
view fnt9(b: str, y: int, h: inh_t)
fnt9(b, y, inherit(r, h)) :- par9(b, y, p, py), fnt8(p, py, h), blr(b, y, r).
view fnt10(b: str, y: int, h: inh_t)
fnt10(b, y, inherit(r, h)) :- par10(b, y, p, py), fnt9(p, py, h), blr(b, y, r).
view fnt11(b: str, y: int, h: inh_t)
fnt11(b, y, inherit(r, h)) :- par11(b, y, p, py), fnt10(p, py, h), blr(b, y, r).
view fnt12(b: str, y: int, h: inh_t)
fnt12(b, y, inherit(r, h)) :- par12(b, y, p, py), fnt11(p, py, h), blr(b, y, r).
view fnt13(b: str, y: int, h: inh_t)
fnt13(b, y, inherit(r, h)) :- par13(b, y, p, py), fnt12(p, py, h), blr(b, y, r).
view fnt14(b: str, y: int, h: inh_t)
fnt14(b, y, inherit(r, h)) :- par14(b, y, p, py), fnt13(p, py, h), blr(b, y, r).
view fnt15(b: str, y: int, h: inh_t)
fnt15(b, y, inherit(r, h)) :- par15(b, y, p, py), fnt14(p, py, h), blr(b, y, r).
view fnt16(b: str, y: int, h: inh_t)
fnt16(b, y, inherit(r, h)) :- par16(b, y, p, py), fnt15(p, py, h), blr(b, y, r).
view fnt17(b: str, y: int, h: inh_t)
fnt17(b, y, inherit(r, h)) :- par17(b, y, p, py), fnt16(p, py, h), blr(b, y, r).
view fnt18(b: str, y: int, h: inh_t)
fnt18(b, y, inherit(r, h)) :- par18(b, y, p, py), fnt17(p, py, h), blr(b, y, r).
view fnt19(b: str, y: int, h: inh_t)
fnt19(b, y, inherit(r, h)) :- par19(b, y, p, py), fnt18(p, py, h), blr(b, y, r).
view fnt20(b: str, y: int, h: inh_t)
fnt20(b, y, inherit(r, h)) :- par20(b, y, p, py), fnt19(p, py, h), blr(b, y, r).
view fnt21(b: str, y: int, h: inh_t)
fnt21(b, y, inherit(r, h)) :- par21(b, y, p, py), fnt20(p, py, h), blr(b, y, r).
view fnt22(b: str, y: int, h: inh_t)
fnt22(b, y, inherit(r, h)) :- par22(b, y, p, py), fnt21(p, py, h), blr(b, y, r).
view fnt23(b: str, y: int, h: inh_t)
fnt23(b, y, inherit(r, h)) :- par23(b, y, p, py), fnt22(p, py, h), blr(b, y, r).
view fnt(b: str, y: int, h: inh_t)
fnt(b, y, h) :- fnt0(b, y, h).
fnt(b, y, h) :- fnt1(b, y, h).
fnt(b, y, h) :- fnt2(b, y, h).
fnt(b, y, h) :- fnt3(b, y, h).
fnt(b, y, h) :- fnt4(b, y, h).
fnt(b, y, h) :- fnt5(b, y, h).
fnt(b, y, h) :- fnt6(b, y, h).
fnt(b, y, h) :- fnt7(b, y, h).
fnt(b, y, h) :- fnt8(b, y, h).
fnt(b, y, h) :- fnt9(b, y, h).
fnt(b, y, h) :- fnt10(b, y, h).
fnt(b, y, h) :- fnt11(b, y, h).
fnt(b, y, h) :- fnt12(b, y, h).
fnt(b, y, h) :- fnt13(b, y, h).
fnt(b, y, h) :- fnt14(b, y, h).
fnt(b, y, h) :- fnt15(b, y, h).
fnt(b, y, h) :- fnt16(b, y, h).
fnt(b, y, h) :- fnt17(b, y, h).
fnt(b, y, h) :- fnt18(b, y, h).
fnt(b, y, h) :- fnt19(b, y, h).
fnt(b, y, h) :- fnt20(b, y, h).
fnt(b, y, h) :- fnt21(b, y, h).
fnt(b, y, h) :- fnt22(b, y, h).
fnt(b, y, h) :- fnt23(b, y, h).

// pass 2, going up: a box's own sizes from what its children add
view isz23(b: str, y: int, s: (int, (int, int)), k: kagg_t)
isz23(b, y, own_sizes(x, no_kids()), no_kids()) :- it2_23(b, y, x).
view kidsum23(p: str, py: int, l: list<(str, (int, kagg_t))>)
kidsum23(p, py, collect((b, (y, add_kid(no_kids(), x, s))))) :- kidp23(p, py, b, y), isz23(b, y, s, _), it2_23(b, y, x).
view isz22(b: str, y: int, s: (int, (int, int)), k: kagg_t)
isz22(p, py, own_sizes(x, k), k) :- it2_22(p, py, x), kidsum23(p, py, ks), k = sum_kids(ks).
isz22(b, y, own_sizes(x, no_kids()), no_kids()) :- it2_22(b, y, x), not haskid(b, y).
view kidsum22(p: str, py: int, l: list<(str, (int, kagg_t))>)
kidsum22(p, py, collect((b, (y, add_kid(no_kids(), x, s))))) :- kidp22(p, py, b, y), isz22(b, y, s, _), it2_22(b, y, x).
view isz21(b: str, y: int, s: (int, (int, int)), k: kagg_t)
isz21(p, py, own_sizes(x, k), k) :- it2_21(p, py, x), kidsum22(p, py, ks), k = sum_kids(ks).
isz21(b, y, own_sizes(x, no_kids()), no_kids()) :- it2_21(b, y, x), not haskid(b, y).
view kidsum21(p: str, py: int, l: list<(str, (int, kagg_t))>)
kidsum21(p, py, collect((b, (y, add_kid(no_kids(), x, s))))) :- kidp21(p, py, b, y), isz21(b, y, s, _), it2_21(b, y, x).
view isz20(b: str, y: int, s: (int, (int, int)), k: kagg_t)
isz20(p, py, own_sizes(x, k), k) :- it2_20(p, py, x), kidsum21(p, py, ks), k = sum_kids(ks).
isz20(b, y, own_sizes(x, no_kids()), no_kids()) :- it2_20(b, y, x), not haskid(b, y).
view kidsum20(p: str, py: int, l: list<(str, (int, kagg_t))>)
kidsum20(p, py, collect((b, (y, add_kid(no_kids(), x, s))))) :- kidp20(p, py, b, y), isz20(b, y, s, _), it2_20(b, y, x).
view isz19(b: str, y: int, s: (int, (int, int)), k: kagg_t)
isz19(p, py, own_sizes(x, k), k) :- it2_19(p, py, x), kidsum20(p, py, ks), k = sum_kids(ks).
isz19(b, y, own_sizes(x, no_kids()), no_kids()) :- it2_19(b, y, x), not haskid(b, y).
view kidsum19(p: str, py: int, l: list<(str, (int, kagg_t))>)
kidsum19(p, py, collect((b, (y, add_kid(no_kids(), x, s))))) :- kidp19(p, py, b, y), isz19(b, y, s, _), it2_19(b, y, x).
view isz18(b: str, y: int, s: (int, (int, int)), k: kagg_t)
isz18(p, py, own_sizes(x, k), k) :- it2_18(p, py, x), kidsum19(p, py, ks), k = sum_kids(ks).
isz18(b, y, own_sizes(x, no_kids()), no_kids()) :- it2_18(b, y, x), not haskid(b, y).
view kidsum18(p: str, py: int, l: list<(str, (int, kagg_t))>)
kidsum18(p, py, collect((b, (y, add_kid(no_kids(), x, s))))) :- kidp18(p, py, b, y), isz18(b, y, s, _), it2_18(b, y, x).
view isz17(b: str, y: int, s: (int, (int, int)), k: kagg_t)
isz17(p, py, own_sizes(x, k), k) :- it2_17(p, py, x), kidsum18(p, py, ks), k = sum_kids(ks).
isz17(b, y, own_sizes(x, no_kids()), no_kids()) :- it2_17(b, y, x), not haskid(b, y).
view kidsum17(p: str, py: int, l: list<(str, (int, kagg_t))>)
kidsum17(p, py, collect((b, (y, add_kid(no_kids(), x, s))))) :- kidp17(p, py, b, y), isz17(b, y, s, _), it2_17(b, y, x).
view isz16(b: str, y: int, s: (int, (int, int)), k: kagg_t)
isz16(p, py, own_sizes(x, k), k) :- it2_16(p, py, x), kidsum17(p, py, ks), k = sum_kids(ks).
isz16(b, y, own_sizes(x, no_kids()), no_kids()) :- it2_16(b, y, x), not haskid(b, y).
view kidsum16(p: str, py: int, l: list<(str, (int, kagg_t))>)
kidsum16(p, py, collect((b, (y, add_kid(no_kids(), x, s))))) :- kidp16(p, py, b, y), isz16(b, y, s, _), it2_16(b, y, x).
view isz15(b: str, y: int, s: (int, (int, int)), k: kagg_t)
isz15(p, py, own_sizes(x, k), k) :- it2_15(p, py, x), kidsum16(p, py, ks), k = sum_kids(ks).
isz15(b, y, own_sizes(x, no_kids()), no_kids()) :- it2_15(b, y, x), not haskid(b, y).
view kidsum15(p: str, py: int, l: list<(str, (int, kagg_t))>)
kidsum15(p, py, collect((b, (y, add_kid(no_kids(), x, s))))) :- kidp15(p, py, b, y), isz15(b, y, s, _), it2_15(b, y, x).
view isz14(b: str, y: int, s: (int, (int, int)), k: kagg_t)
isz14(p, py, own_sizes(x, k), k) :- it2_14(p, py, x), kidsum15(p, py, ks), k = sum_kids(ks).
isz14(b, y, own_sizes(x, no_kids()), no_kids()) :- it2_14(b, y, x), not haskid(b, y).
view kidsum14(p: str, py: int, l: list<(str, (int, kagg_t))>)
kidsum14(p, py, collect((b, (y, add_kid(no_kids(), x, s))))) :- kidp14(p, py, b, y), isz14(b, y, s, _), it2_14(b, y, x).
view isz13(b: str, y: int, s: (int, (int, int)), k: kagg_t)
isz13(p, py, own_sizes(x, k), k) :- it2_13(p, py, x), kidsum14(p, py, ks), k = sum_kids(ks).
isz13(b, y, own_sizes(x, no_kids()), no_kids()) :- it2_13(b, y, x), not haskid(b, y).
view kidsum13(p: str, py: int, l: list<(str, (int, kagg_t))>)
kidsum13(p, py, collect((b, (y, add_kid(no_kids(), x, s))))) :- kidp13(p, py, b, y), isz13(b, y, s, _), it2_13(b, y, x).
view isz12(b: str, y: int, s: (int, (int, int)), k: kagg_t)
isz12(p, py, own_sizes(x, k), k) :- it2_12(p, py, x), kidsum13(p, py, ks), k = sum_kids(ks).
isz12(b, y, own_sizes(x, no_kids()), no_kids()) :- it2_12(b, y, x), not haskid(b, y).
view kidsum12(p: str, py: int, l: list<(str, (int, kagg_t))>)
kidsum12(p, py, collect((b, (y, add_kid(no_kids(), x, s))))) :- kidp12(p, py, b, y), isz12(b, y, s, _), it2_12(b, y, x).
view isz11(b: str, y: int, s: (int, (int, int)), k: kagg_t)
isz11(p, py, own_sizes(x, k), k) :- it2_11(p, py, x), kidsum12(p, py, ks), k = sum_kids(ks).
isz11(b, y, own_sizes(x, no_kids()), no_kids()) :- it2_11(b, y, x), not haskid(b, y).
view kidsum11(p: str, py: int, l: list<(str, (int, kagg_t))>)
kidsum11(p, py, collect((b, (y, add_kid(no_kids(), x, s))))) :- kidp11(p, py, b, y), isz11(b, y, s, _), it2_11(b, y, x).
view isz10(b: str, y: int, s: (int, (int, int)), k: kagg_t)
isz10(p, py, own_sizes(x, k), k) :- it2_10(p, py, x), kidsum11(p, py, ks), k = sum_kids(ks).
isz10(b, y, own_sizes(x, no_kids()), no_kids()) :- it2_10(b, y, x), not haskid(b, y).
view kidsum10(p: str, py: int, l: list<(str, (int, kagg_t))>)
kidsum10(p, py, collect((b, (y, add_kid(no_kids(), x, s))))) :- kidp10(p, py, b, y), isz10(b, y, s, _), it2_10(b, y, x).
view isz9(b: str, y: int, s: (int, (int, int)), k: kagg_t)
isz9(p, py, own_sizes(x, k), k) :- it2_9(p, py, x), kidsum10(p, py, ks), k = sum_kids(ks).
isz9(b, y, own_sizes(x, no_kids()), no_kids()) :- it2_9(b, y, x), not haskid(b, y).
view kidsum9(p: str, py: int, l: list<(str, (int, kagg_t))>)
kidsum9(p, py, collect((b, (y, add_kid(no_kids(), x, s))))) :- kidp9(p, py, b, y), isz9(b, y, s, _), it2_9(b, y, x).
view isz8(b: str, y: int, s: (int, (int, int)), k: kagg_t)
isz8(p, py, own_sizes(x, k), k) :- it2_8(p, py, x), kidsum9(p, py, ks), k = sum_kids(ks).
isz8(b, y, own_sizes(x, no_kids()), no_kids()) :- it2_8(b, y, x), not haskid(b, y).
view kidsum8(p: str, py: int, l: list<(str, (int, kagg_t))>)
kidsum8(p, py, collect((b, (y, add_kid(no_kids(), x, s))))) :- kidp8(p, py, b, y), isz8(b, y, s, _), it2_8(b, y, x).
view isz7(b: str, y: int, s: (int, (int, int)), k: kagg_t)
isz7(p, py, own_sizes(x, k), k) :- it2_7(p, py, x), kidsum8(p, py, ks), k = sum_kids(ks).
isz7(b, y, own_sizes(x, no_kids()), no_kids()) :- it2_7(b, y, x), not haskid(b, y).
view kidsum7(p: str, py: int, l: list<(str, (int, kagg_t))>)
kidsum7(p, py, collect((b, (y, add_kid(no_kids(), x, s))))) :- kidp7(p, py, b, y), isz7(b, y, s, _), it2_7(b, y, x).
view isz6(b: str, y: int, s: (int, (int, int)), k: kagg_t)
isz6(p, py, own_sizes(x, k), k) :- it2_6(p, py, x), kidsum7(p, py, ks), k = sum_kids(ks).
isz6(b, y, own_sizes(x, no_kids()), no_kids()) :- it2_6(b, y, x), not haskid(b, y).
view kidsum6(p: str, py: int, l: list<(str, (int, kagg_t))>)
kidsum6(p, py, collect((b, (y, add_kid(no_kids(), x, s))))) :- kidp6(p, py, b, y), isz6(b, y, s, _), it2_6(b, y, x).
view isz5(b: str, y: int, s: (int, (int, int)), k: kagg_t)
isz5(p, py, own_sizes(x, k), k) :- it2_5(p, py, x), kidsum6(p, py, ks), k = sum_kids(ks).
isz5(b, y, own_sizes(x, no_kids()), no_kids()) :- it2_5(b, y, x), not haskid(b, y).
view kidsum5(p: str, py: int, l: list<(str, (int, kagg_t))>)
kidsum5(p, py, collect((b, (y, add_kid(no_kids(), x, s))))) :- kidp5(p, py, b, y), isz5(b, y, s, _), it2_5(b, y, x).
view isz4(b: str, y: int, s: (int, (int, int)), k: kagg_t)
isz4(p, py, own_sizes(x, k), k) :- it2_4(p, py, x), kidsum5(p, py, ks), k = sum_kids(ks).
isz4(b, y, own_sizes(x, no_kids()), no_kids()) :- it2_4(b, y, x), not haskid(b, y).
view kidsum4(p: str, py: int, l: list<(str, (int, kagg_t))>)
kidsum4(p, py, collect((b, (y, add_kid(no_kids(), x, s))))) :- kidp4(p, py, b, y), isz4(b, y, s, _), it2_4(b, y, x).
view isz3(b: str, y: int, s: (int, (int, int)), k: kagg_t)
isz3(p, py, own_sizes(x, k), k) :- it2_3(p, py, x), kidsum4(p, py, ks), k = sum_kids(ks).
isz3(b, y, own_sizes(x, no_kids()), no_kids()) :- it2_3(b, y, x), not haskid(b, y).
view kidsum3(p: str, py: int, l: list<(str, (int, kagg_t))>)
kidsum3(p, py, collect((b, (y, add_kid(no_kids(), x, s))))) :- kidp3(p, py, b, y), isz3(b, y, s, _), it2_3(b, y, x).
view isz2(b: str, y: int, s: (int, (int, int)), k: kagg_t)
isz2(p, py, own_sizes(x, k), k) :- it2_2(p, py, x), kidsum3(p, py, ks), k = sum_kids(ks).
isz2(b, y, own_sizes(x, no_kids()), no_kids()) :- it2_2(b, y, x), not haskid(b, y).
view kidsum2(p: str, py: int, l: list<(str, (int, kagg_t))>)
kidsum2(p, py, collect((b, (y, add_kid(no_kids(), x, s))))) :- kidp2(p, py, b, y), isz2(b, y, s, _), it2_2(b, y, x).
view isz1(b: str, y: int, s: (int, (int, int)), k: kagg_t)
isz1(p, py, own_sizes(x, k), k) :- it2_1(p, py, x), kidsum2(p, py, ks), k = sum_kids(ks).
isz1(b, y, own_sizes(x, no_kids()), no_kids()) :- it2_1(b, y, x), not haskid(b, y).
view kidsum1(p: str, py: int, l: list<(str, (int, kagg_t))>)
kidsum1(p, py, collect((b, (y, add_kid(no_kids(), x, s))))) :- kidp1(p, py, b, y), isz1(b, y, s, _), it2_1(b, y, x).
view isz0(b: str, y: int, s: (int, (int, int)), k: kagg_t)
isz0(p, py, own_sizes(x, k), k) :- it2_0(p, py, x), kidsum1(p, py, ks), k = sum_kids(ks).
isz0(b, y, own_sizes(x, no_kids()), no_kids()) :- it2_0(b, y, x), not haskid(b, y).
view isz(b: str, y: int, s: (int, (int, int)), k: kagg_t)
isz(b, y, s, k) :- isz0(b, y, s, k).
isz(b, y, s, k) :- isz1(b, y, s, k).
isz(b, y, s, k) :- isz2(b, y, s, k).
isz(b, y, s, k) :- isz3(b, y, s, k).
isz(b, y, s, k) :- isz4(b, y, s, k).
isz(b, y, s, k) :- isz5(b, y, s, k).
isz(b, y, s, k) :- isz6(b, y, s, k).
isz(b, y, s, k) :- isz7(b, y, s, k).
isz(b, y, s, k) :- isz8(b, y, s, k).
isz(b, y, s, k) :- isz9(b, y, s, k).
isz(b, y, s, k) :- isz10(b, y, s, k).
isz(b, y, s, k) :- isz11(b, y, s, k).
isz(b, y, s, k) :- isz12(b, y, s, k).
isz(b, y, s, k) :- isz13(b, y, s, k).
isz(b, y, s, k) :- isz14(b, y, s, k).
isz(b, y, s, k) :- isz15(b, y, s, k).
isz(b, y, s, k) :- isz16(b, y, s, k).
isz(b, y, s, k) :- isz17(b, y, s, k).
isz(b, y, s, k) :- isz18(b, y, s, k).
isz(b, y, s, k) :- isz19(b, y, s, k).
isz(b, y, s, k) :- isz20(b, y, s, k).
isz(b, y, s, k) :- isz21(b, y, s, k).
isz(b, y, s, k) :- isz22(b, y, s, k).
isz(b, y, s, k) :- isz23(b, y, s, k).

// pass 3, going down: each box's frame, from its parent's run
view kidsa0(l: list<((int, (int, int)), (str, (int, item3_t)))>)
kidsa0(collect((k, (b, (y, it))))) :- it3_0(b, y, it), dkey(b, y, k).
view frg0(g: list<(str, int, frame_t)>)
frg0(arun(root_frame(w, h), l)) :- kidsa0(l), vp(w, h).
view fr0(b: str, y: int, f: frame_t)
fr0(z.0, z.1.0, z.1.1) :- frg0(g), z in g.
view kidsa1(p: str, py: int, l: list<((int, (int, int)), (str, (int, item3_t)))>)
kidsa1(p, py, collect((k, (b, (y, it))))) :- kidp1(p, py, b, y), it3_1(b, y, it), dkey(b, y, k).
view frg1(p: str, py: int, g: list<(str, int, frame_t)>)
frg1(p, py, arun(f, l)) :- fr0(p, py, f), kidsa1(p, py, l).
view fr1(b: str, y: int, f: frame_t)
fr1(b, y, z.1.1) :- par1(b, y, p, py), frg1(p, py, g), z in g, z.0 == b, z.1.0 == y.
view kidsa2(p: str, py: int, l: list<((int, (int, int)), (str, (int, item3_t)))>)
kidsa2(p, py, collect((k, (b, (y, it))))) :- kidp2(p, py, b, y), it3_2(b, y, it), dkey(b, y, k).
view frg2(p: str, py: int, g: list<(str, int, frame_t)>)
frg2(p, py, arun(f, l)) :- fr1(p, py, f), kidsa2(p, py, l).
view fr2(b: str, y: int, f: frame_t)
fr2(b, y, z.1.1) :- par2(b, y, p, py), frg2(p, py, g), z in g, z.0 == b, z.1.0 == y.
view kidsa3(p: str, py: int, l: list<((int, (int, int)), (str, (int, item3_t)))>)
kidsa3(p, py, collect((k, (b, (y, it))))) :- kidp3(p, py, b, y), it3_3(b, y, it), dkey(b, y, k).
view frg3(p: str, py: int, g: list<(str, int, frame_t)>)
frg3(p, py, arun(f, l)) :- fr2(p, py, f), kidsa3(p, py, l).
view fr3(b: str, y: int, f: frame_t)
fr3(b, y, z.1.1) :- par3(b, y, p, py), frg3(p, py, g), z in g, z.0 == b, z.1.0 == y.
view kidsa4(p: str, py: int, l: list<((int, (int, int)), (str, (int, item3_t)))>)
kidsa4(p, py, collect((k, (b, (y, it))))) :- kidp4(p, py, b, y), it3_4(b, y, it), dkey(b, y, k).
view frg4(p: str, py: int, g: list<(str, int, frame_t)>)
frg4(p, py, arun(f, l)) :- fr3(p, py, f), kidsa4(p, py, l).
view fr4(b: str, y: int, f: frame_t)
fr4(b, y, z.1.1) :- par4(b, y, p, py), frg4(p, py, g), z in g, z.0 == b, z.1.0 == y.
view kidsa5(p: str, py: int, l: list<((int, (int, int)), (str, (int, item3_t)))>)
kidsa5(p, py, collect((k, (b, (y, it))))) :- kidp5(p, py, b, y), it3_5(b, y, it), dkey(b, y, k).
view frg5(p: str, py: int, g: list<(str, int, frame_t)>)
frg5(p, py, arun(f, l)) :- fr4(p, py, f), kidsa5(p, py, l).
view fr5(b: str, y: int, f: frame_t)
fr5(b, y, z.1.1) :- par5(b, y, p, py), frg5(p, py, g), z in g, z.0 == b, z.1.0 == y.
view kidsa6(p: str, py: int, l: list<((int, (int, int)), (str, (int, item3_t)))>)
kidsa6(p, py, collect((k, (b, (y, it))))) :- kidp6(p, py, b, y), it3_6(b, y, it), dkey(b, y, k).
view frg6(p: str, py: int, g: list<(str, int, frame_t)>)
frg6(p, py, arun(f, l)) :- fr5(p, py, f), kidsa6(p, py, l).
view fr6(b: str, y: int, f: frame_t)
fr6(b, y, z.1.1) :- par6(b, y, p, py), frg6(p, py, g), z in g, z.0 == b, z.1.0 == y.
view kidsa7(p: str, py: int, l: list<((int, (int, int)), (str, (int, item3_t)))>)
kidsa7(p, py, collect((k, (b, (y, it))))) :- kidp7(p, py, b, y), it3_7(b, y, it), dkey(b, y, k).
view frg7(p: str, py: int, g: list<(str, int, frame_t)>)
frg7(p, py, arun(f, l)) :- fr6(p, py, f), kidsa7(p, py, l).
view fr7(b: str, y: int, f: frame_t)
fr7(b, y, z.1.1) :- par7(b, y, p, py), frg7(p, py, g), z in g, z.0 == b, z.1.0 == y.
view kidsa8(p: str, py: int, l: list<((int, (int, int)), (str, (int, item3_t)))>)
kidsa8(p, py, collect((k, (b, (y, it))))) :- kidp8(p, py, b, y), it3_8(b, y, it), dkey(b, y, k).
view frg8(p: str, py: int, g: list<(str, int, frame_t)>)
frg8(p, py, arun(f, l)) :- fr7(p, py, f), kidsa8(p, py, l).
view fr8(b: str, y: int, f: frame_t)
fr8(b, y, z.1.1) :- par8(b, y, p, py), frg8(p, py, g), z in g, z.0 == b, z.1.0 == y.
view kidsa9(p: str, py: int, l: list<((int, (int, int)), (str, (int, item3_t)))>)
kidsa9(p, py, collect((k, (b, (y, it))))) :- kidp9(p, py, b, y), it3_9(b, y, it), dkey(b, y, k).
view frg9(p: str, py: int, g: list<(str, int, frame_t)>)
frg9(p, py, arun(f, l)) :- fr8(p, py, f), kidsa9(p, py, l).
view fr9(b: str, y: int, f: frame_t)
fr9(b, y, z.1.1) :- par9(b, y, p, py), frg9(p, py, g), z in g, z.0 == b, z.1.0 == y.
view kidsa10(p: str, py: int, l: list<((int, (int, int)), (str, (int, item3_t)))>)
kidsa10(p, py, collect((k, (b, (y, it))))) :- kidp10(p, py, b, y), it3_10(b, y, it), dkey(b, y, k).
view frg10(p: str, py: int, g: list<(str, int, frame_t)>)
frg10(p, py, arun(f, l)) :- fr9(p, py, f), kidsa10(p, py, l).
view fr10(b: str, y: int, f: frame_t)
fr10(b, y, z.1.1) :- par10(b, y, p, py), frg10(p, py, g), z in g, z.0 == b, z.1.0 == y.
view kidsa11(p: str, py: int, l: list<((int, (int, int)), (str, (int, item3_t)))>)
kidsa11(p, py, collect((k, (b, (y, it))))) :- kidp11(p, py, b, y), it3_11(b, y, it), dkey(b, y, k).
view frg11(p: str, py: int, g: list<(str, int, frame_t)>)
frg11(p, py, arun(f, l)) :- fr10(p, py, f), kidsa11(p, py, l).
view fr11(b: str, y: int, f: frame_t)
fr11(b, y, z.1.1) :- par11(b, y, p, py), frg11(p, py, g), z in g, z.0 == b, z.1.0 == y.
view kidsa12(p: str, py: int, l: list<((int, (int, int)), (str, (int, item3_t)))>)
kidsa12(p, py, collect((k, (b, (y, it))))) :- kidp12(p, py, b, y), it3_12(b, y, it), dkey(b, y, k).
view frg12(p: str, py: int, g: list<(str, int, frame_t)>)
frg12(p, py, arun(f, l)) :- fr11(p, py, f), kidsa12(p, py, l).
view fr12(b: str, y: int, f: frame_t)
fr12(b, y, z.1.1) :- par12(b, y, p, py), frg12(p, py, g), z in g, z.0 == b, z.1.0 == y.
view kidsa13(p: str, py: int, l: list<((int, (int, int)), (str, (int, item3_t)))>)
kidsa13(p, py, collect((k, (b, (y, it))))) :- kidp13(p, py, b, y), it3_13(b, y, it), dkey(b, y, k).
view frg13(p: str, py: int, g: list<(str, int, frame_t)>)
frg13(p, py, arun(f, l)) :- fr12(p, py, f), kidsa13(p, py, l).
view fr13(b: str, y: int, f: frame_t)
fr13(b, y, z.1.1) :- par13(b, y, p, py), frg13(p, py, g), z in g, z.0 == b, z.1.0 == y.
view kidsa14(p: str, py: int, l: list<((int, (int, int)), (str, (int, item3_t)))>)
kidsa14(p, py, collect((k, (b, (y, it))))) :- kidp14(p, py, b, y), it3_14(b, y, it), dkey(b, y, k).
view frg14(p: str, py: int, g: list<(str, int, frame_t)>)
frg14(p, py, arun(f, l)) :- fr13(p, py, f), kidsa14(p, py, l).
view fr14(b: str, y: int, f: frame_t)
fr14(b, y, z.1.1) :- par14(b, y, p, py), frg14(p, py, g), z in g, z.0 == b, z.1.0 == y.
view kidsa15(p: str, py: int, l: list<((int, (int, int)), (str, (int, item3_t)))>)
kidsa15(p, py, collect((k, (b, (y, it))))) :- kidp15(p, py, b, y), it3_15(b, y, it), dkey(b, y, k).
view frg15(p: str, py: int, g: list<(str, int, frame_t)>)
frg15(p, py, arun(f, l)) :- fr14(p, py, f), kidsa15(p, py, l).
view fr15(b: str, y: int, f: frame_t)
fr15(b, y, z.1.1) :- par15(b, y, p, py), frg15(p, py, g), z in g, z.0 == b, z.1.0 == y.
view kidsa16(p: str, py: int, l: list<((int, (int, int)), (str, (int, item3_t)))>)
kidsa16(p, py, collect((k, (b, (y, it))))) :- kidp16(p, py, b, y), it3_16(b, y, it), dkey(b, y, k).
view frg16(p: str, py: int, g: list<(str, int, frame_t)>)
frg16(p, py, arun(f, l)) :- fr15(p, py, f), kidsa16(p, py, l).
view fr16(b: str, y: int, f: frame_t)
fr16(b, y, z.1.1) :- par16(b, y, p, py), frg16(p, py, g), z in g, z.0 == b, z.1.0 == y.
view kidsa17(p: str, py: int, l: list<((int, (int, int)), (str, (int, item3_t)))>)
kidsa17(p, py, collect((k, (b, (y, it))))) :- kidp17(p, py, b, y), it3_17(b, y, it), dkey(b, y, k).
view frg17(p: str, py: int, g: list<(str, int, frame_t)>)
frg17(p, py, arun(f, l)) :- fr16(p, py, f), kidsa17(p, py, l).
view fr17(b: str, y: int, f: frame_t)
fr17(b, y, z.1.1) :- par17(b, y, p, py), frg17(p, py, g), z in g, z.0 == b, z.1.0 == y.
view kidsa18(p: str, py: int, l: list<((int, (int, int)), (str, (int, item3_t)))>)
kidsa18(p, py, collect((k, (b, (y, it))))) :- kidp18(p, py, b, y), it3_18(b, y, it), dkey(b, y, k).
view frg18(p: str, py: int, g: list<(str, int, frame_t)>)
frg18(p, py, arun(f, l)) :- fr17(p, py, f), kidsa18(p, py, l).
view fr18(b: str, y: int, f: frame_t)
fr18(b, y, z.1.1) :- par18(b, y, p, py), frg18(p, py, g), z in g, z.0 == b, z.1.0 == y.
view kidsa19(p: str, py: int, l: list<((int, (int, int)), (str, (int, item3_t)))>)
kidsa19(p, py, collect((k, (b, (y, it))))) :- kidp19(p, py, b, y), it3_19(b, y, it), dkey(b, y, k).
view frg19(p: str, py: int, g: list<(str, int, frame_t)>)
frg19(p, py, arun(f, l)) :- fr18(p, py, f), kidsa19(p, py, l).
view fr19(b: str, y: int, f: frame_t)
fr19(b, y, z.1.1) :- par19(b, y, p, py), frg19(p, py, g), z in g, z.0 == b, z.1.0 == y.
view kidsa20(p: str, py: int, l: list<((int, (int, int)), (str, (int, item3_t)))>)
kidsa20(p, py, collect((k, (b, (y, it))))) :- kidp20(p, py, b, y), it3_20(b, y, it), dkey(b, y, k).
view frg20(p: str, py: int, g: list<(str, int, frame_t)>)
frg20(p, py, arun(f, l)) :- fr19(p, py, f), kidsa20(p, py, l).
view fr20(b: str, y: int, f: frame_t)
fr20(b, y, z.1.1) :- par20(b, y, p, py), frg20(p, py, g), z in g, z.0 == b, z.1.0 == y.
view kidsa21(p: str, py: int, l: list<((int, (int, int)), (str, (int, item3_t)))>)
kidsa21(p, py, collect((k, (b, (y, it))))) :- kidp21(p, py, b, y), it3_21(b, y, it), dkey(b, y, k).
view frg21(p: str, py: int, g: list<(str, int, frame_t)>)
frg21(p, py, arun(f, l)) :- fr20(p, py, f), kidsa21(p, py, l).
view fr21(b: str, y: int, f: frame_t)
fr21(b, y, z.1.1) :- par21(b, y, p, py), frg21(p, py, g), z in g, z.0 == b, z.1.0 == y.
view kidsa22(p: str, py: int, l: list<((int, (int, int)), (str, (int, item3_t)))>)
kidsa22(p, py, collect((k, (b, (y, it))))) :- kidp22(p, py, b, y), it3_22(b, y, it), dkey(b, y, k).
view frg22(p: str, py: int, g: list<(str, int, frame_t)>)
frg22(p, py, arun(f, l)) :- fr21(p, py, f), kidsa22(p, py, l).
view fr22(b: str, y: int, f: frame_t)
fr22(b, y, z.1.1) :- par22(b, y, p, py), frg22(p, py, g), z in g, z.0 == b, z.1.0 == y.
view kidsa23(p: str, py: int, l: list<((int, (int, int)), (str, (int, item3_t)))>)
kidsa23(p, py, collect((k, (b, (y, it))))) :- kidp23(p, py, b, y), it3_23(b, y, it), dkey(b, y, k).
view frg23(p: str, py: int, g: list<(str, int, frame_t)>)
frg23(p, py, arun(f, l)) :- fr22(p, py, f), kidsa23(p, py, l).
view fr23(b: str, y: int, f: frame_t)
fr23(b, y, z.1.1) :- par23(b, y, p, py), frg23(p, py, g), z in g, z.0 == b, z.1.0 == y.

// pass 3, going up: each box closed (its height, its children's places)
view hb23(b: str, y: int, r: (h: int, out: out_t, mb: int, bl: int))
hb23(b, y, brun(f, nil<((int, (int, int)), (str, (int, (item3_t, (int, (int, int))))))>)) :- fr23(b, y, f).
view kidsb23(p: str, py: int, l: list<((int, (int, int)), (str, (int, (item3_t, (int, (int, int))))))>)
kidsb23(p, py, collect((k, (b, (y, (it, (r.h, (r.mb, r.bl)))))))) :- kidp23(p, py, b, y), hb23(b, y, r), it3_23(b, y, it), dkey(b, y, k).
view hb22(b: str, y: int, r: (h: int, out: out_t, mb: int, bl: int))
hb22(b, y, brun(f, l)) :- fr22(b, y, f), kidsb23(b, y, l).
hb22(b, y, brun(f, nil<((int, (int, int)), (str, (int, (item3_t, (int, (int, int))))))>)) :- fr22(b, y, f), not haskid(b, y).
view kidsb22(p: str, py: int, l: list<((int, (int, int)), (str, (int, (item3_t, (int, (int, int))))))>)
kidsb22(p, py, collect((k, (b, (y, (it, (r.h, (r.mb, r.bl)))))))) :- kidp22(p, py, b, y), hb22(b, y, r), it3_22(b, y, it), dkey(b, y, k).
view hb21(b: str, y: int, r: (h: int, out: out_t, mb: int, bl: int))
hb21(b, y, brun(f, l)) :- fr21(b, y, f), kidsb22(b, y, l).
hb21(b, y, brun(f, nil<((int, (int, int)), (str, (int, (item3_t, (int, (int, int))))))>)) :- fr21(b, y, f), not haskid(b, y).
view kidsb21(p: str, py: int, l: list<((int, (int, int)), (str, (int, (item3_t, (int, (int, int))))))>)
kidsb21(p, py, collect((k, (b, (y, (it, (r.h, (r.mb, r.bl)))))))) :- kidp21(p, py, b, y), hb21(b, y, r), it3_21(b, y, it), dkey(b, y, k).
view hb20(b: str, y: int, r: (h: int, out: out_t, mb: int, bl: int))
hb20(b, y, brun(f, l)) :- fr20(b, y, f), kidsb21(b, y, l).
hb20(b, y, brun(f, nil<((int, (int, int)), (str, (int, (item3_t, (int, (int, int))))))>)) :- fr20(b, y, f), not haskid(b, y).
view kidsb20(p: str, py: int, l: list<((int, (int, int)), (str, (int, (item3_t, (int, (int, int))))))>)
kidsb20(p, py, collect((k, (b, (y, (it, (r.h, (r.mb, r.bl)))))))) :- kidp20(p, py, b, y), hb20(b, y, r), it3_20(b, y, it), dkey(b, y, k).
view hb19(b: str, y: int, r: (h: int, out: out_t, mb: int, bl: int))
hb19(b, y, brun(f, l)) :- fr19(b, y, f), kidsb20(b, y, l).
hb19(b, y, brun(f, nil<((int, (int, int)), (str, (int, (item3_t, (int, (int, int))))))>)) :- fr19(b, y, f), not haskid(b, y).
view kidsb19(p: str, py: int, l: list<((int, (int, int)), (str, (int, (item3_t, (int, (int, int))))))>)
kidsb19(p, py, collect((k, (b, (y, (it, (r.h, (r.mb, r.bl)))))))) :- kidp19(p, py, b, y), hb19(b, y, r), it3_19(b, y, it), dkey(b, y, k).
view hb18(b: str, y: int, r: (h: int, out: out_t, mb: int, bl: int))
hb18(b, y, brun(f, l)) :- fr18(b, y, f), kidsb19(b, y, l).
hb18(b, y, brun(f, nil<((int, (int, int)), (str, (int, (item3_t, (int, (int, int))))))>)) :- fr18(b, y, f), not haskid(b, y).
view kidsb18(p: str, py: int, l: list<((int, (int, int)), (str, (int, (item3_t, (int, (int, int))))))>)
kidsb18(p, py, collect((k, (b, (y, (it, (r.h, (r.mb, r.bl)))))))) :- kidp18(p, py, b, y), hb18(b, y, r), it3_18(b, y, it), dkey(b, y, k).
view hb17(b: str, y: int, r: (h: int, out: out_t, mb: int, bl: int))
hb17(b, y, brun(f, l)) :- fr17(b, y, f), kidsb18(b, y, l).
hb17(b, y, brun(f, nil<((int, (int, int)), (str, (int, (item3_t, (int, (int, int))))))>)) :- fr17(b, y, f), not haskid(b, y).
view kidsb17(p: str, py: int, l: list<((int, (int, int)), (str, (int, (item3_t, (int, (int, int))))))>)
kidsb17(p, py, collect((k, (b, (y, (it, (r.h, (r.mb, r.bl)))))))) :- kidp17(p, py, b, y), hb17(b, y, r), it3_17(b, y, it), dkey(b, y, k).
view hb16(b: str, y: int, r: (h: int, out: out_t, mb: int, bl: int))
hb16(b, y, brun(f, l)) :- fr16(b, y, f), kidsb17(b, y, l).
hb16(b, y, brun(f, nil<((int, (int, int)), (str, (int, (item3_t, (int, (int, int))))))>)) :- fr16(b, y, f), not haskid(b, y).
view kidsb16(p: str, py: int, l: list<((int, (int, int)), (str, (int, (item3_t, (int, (int, int))))))>)
kidsb16(p, py, collect((k, (b, (y, (it, (r.h, (r.mb, r.bl)))))))) :- kidp16(p, py, b, y), hb16(b, y, r), it3_16(b, y, it), dkey(b, y, k).
view hb15(b: str, y: int, r: (h: int, out: out_t, mb: int, bl: int))
hb15(b, y, brun(f, l)) :- fr15(b, y, f), kidsb16(b, y, l).
hb15(b, y, brun(f, nil<((int, (int, int)), (str, (int, (item3_t, (int, (int, int))))))>)) :- fr15(b, y, f), not haskid(b, y).
view kidsb15(p: str, py: int, l: list<((int, (int, int)), (str, (int, (item3_t, (int, (int, int))))))>)
kidsb15(p, py, collect((k, (b, (y, (it, (r.h, (r.mb, r.bl)))))))) :- kidp15(p, py, b, y), hb15(b, y, r), it3_15(b, y, it), dkey(b, y, k).
view hb14(b: str, y: int, r: (h: int, out: out_t, mb: int, bl: int))
hb14(b, y, brun(f, l)) :- fr14(b, y, f), kidsb15(b, y, l).
hb14(b, y, brun(f, nil<((int, (int, int)), (str, (int, (item3_t, (int, (int, int))))))>)) :- fr14(b, y, f), not haskid(b, y).
view kidsb14(p: str, py: int, l: list<((int, (int, int)), (str, (int, (item3_t, (int, (int, int))))))>)
kidsb14(p, py, collect((k, (b, (y, (it, (r.h, (r.mb, r.bl)))))))) :- kidp14(p, py, b, y), hb14(b, y, r), it3_14(b, y, it), dkey(b, y, k).
view hb13(b: str, y: int, r: (h: int, out: out_t, mb: int, bl: int))
hb13(b, y, brun(f, l)) :- fr13(b, y, f), kidsb14(b, y, l).
hb13(b, y, brun(f, nil<((int, (int, int)), (str, (int, (item3_t, (int, (int, int))))))>)) :- fr13(b, y, f), not haskid(b, y).
view kidsb13(p: str, py: int, l: list<((int, (int, int)), (str, (int, (item3_t, (int, (int, int))))))>)
kidsb13(p, py, collect((k, (b, (y, (it, (r.h, (r.mb, r.bl)))))))) :- kidp13(p, py, b, y), hb13(b, y, r), it3_13(b, y, it), dkey(b, y, k).
view hb12(b: str, y: int, r: (h: int, out: out_t, mb: int, bl: int))
hb12(b, y, brun(f, l)) :- fr12(b, y, f), kidsb13(b, y, l).
hb12(b, y, brun(f, nil<((int, (int, int)), (str, (int, (item3_t, (int, (int, int))))))>)) :- fr12(b, y, f), not haskid(b, y).
view kidsb12(p: str, py: int, l: list<((int, (int, int)), (str, (int, (item3_t, (int, (int, int))))))>)
kidsb12(p, py, collect((k, (b, (y, (it, (r.h, (r.mb, r.bl)))))))) :- kidp12(p, py, b, y), hb12(b, y, r), it3_12(b, y, it), dkey(b, y, k).
view hb11(b: str, y: int, r: (h: int, out: out_t, mb: int, bl: int))
hb11(b, y, brun(f, l)) :- fr11(b, y, f), kidsb12(b, y, l).
hb11(b, y, brun(f, nil<((int, (int, int)), (str, (int, (item3_t, (int, (int, int))))))>)) :- fr11(b, y, f), not haskid(b, y).
view kidsb11(p: str, py: int, l: list<((int, (int, int)), (str, (int, (item3_t, (int, (int, int))))))>)
kidsb11(p, py, collect((k, (b, (y, (it, (r.h, (r.mb, r.bl)))))))) :- kidp11(p, py, b, y), hb11(b, y, r), it3_11(b, y, it), dkey(b, y, k).
view hb10(b: str, y: int, r: (h: int, out: out_t, mb: int, bl: int))
hb10(b, y, brun(f, l)) :- fr10(b, y, f), kidsb11(b, y, l).
hb10(b, y, brun(f, nil<((int, (int, int)), (str, (int, (item3_t, (int, (int, int))))))>)) :- fr10(b, y, f), not haskid(b, y).
view kidsb10(p: str, py: int, l: list<((int, (int, int)), (str, (int, (item3_t, (int, (int, int))))))>)
kidsb10(p, py, collect((k, (b, (y, (it, (r.h, (r.mb, r.bl)))))))) :- kidp10(p, py, b, y), hb10(b, y, r), it3_10(b, y, it), dkey(b, y, k).
view hb9(b: str, y: int, r: (h: int, out: out_t, mb: int, bl: int))
hb9(b, y, brun(f, l)) :- fr9(b, y, f), kidsb10(b, y, l).
hb9(b, y, brun(f, nil<((int, (int, int)), (str, (int, (item3_t, (int, (int, int))))))>)) :- fr9(b, y, f), not haskid(b, y).
view kidsb9(p: str, py: int, l: list<((int, (int, int)), (str, (int, (item3_t, (int, (int, int))))))>)
kidsb9(p, py, collect((k, (b, (y, (it, (r.h, (r.mb, r.bl)))))))) :- kidp9(p, py, b, y), hb9(b, y, r), it3_9(b, y, it), dkey(b, y, k).
view hb8(b: str, y: int, r: (h: int, out: out_t, mb: int, bl: int))
hb8(b, y, brun(f, l)) :- fr8(b, y, f), kidsb9(b, y, l).
hb8(b, y, brun(f, nil<((int, (int, int)), (str, (int, (item3_t, (int, (int, int))))))>)) :- fr8(b, y, f), not haskid(b, y).
view kidsb8(p: str, py: int, l: list<((int, (int, int)), (str, (int, (item3_t, (int, (int, int))))))>)
kidsb8(p, py, collect((k, (b, (y, (it, (r.h, (r.mb, r.bl)))))))) :- kidp8(p, py, b, y), hb8(b, y, r), it3_8(b, y, it), dkey(b, y, k).
view hb7(b: str, y: int, r: (h: int, out: out_t, mb: int, bl: int))
hb7(b, y, brun(f, l)) :- fr7(b, y, f), kidsb8(b, y, l).
hb7(b, y, brun(f, nil<((int, (int, int)), (str, (int, (item3_t, (int, (int, int))))))>)) :- fr7(b, y, f), not haskid(b, y).
view kidsb7(p: str, py: int, l: list<((int, (int, int)), (str, (int, (item3_t, (int, (int, int))))))>)
kidsb7(p, py, collect((k, (b, (y, (it, (r.h, (r.mb, r.bl)))))))) :- kidp7(p, py, b, y), hb7(b, y, r), it3_7(b, y, it), dkey(b, y, k).
view hb6(b: str, y: int, r: (h: int, out: out_t, mb: int, bl: int))
hb6(b, y, brun(f, l)) :- fr6(b, y, f), kidsb7(b, y, l).
hb6(b, y, brun(f, nil<((int, (int, int)), (str, (int, (item3_t, (int, (int, int))))))>)) :- fr6(b, y, f), not haskid(b, y).
view kidsb6(p: str, py: int, l: list<((int, (int, int)), (str, (int, (item3_t, (int, (int, int))))))>)
kidsb6(p, py, collect((k, (b, (y, (it, (r.h, (r.mb, r.bl)))))))) :- kidp6(p, py, b, y), hb6(b, y, r), it3_6(b, y, it), dkey(b, y, k).
view hb5(b: str, y: int, r: (h: int, out: out_t, mb: int, bl: int))
hb5(b, y, brun(f, l)) :- fr5(b, y, f), kidsb6(b, y, l).
hb5(b, y, brun(f, nil<((int, (int, int)), (str, (int, (item3_t, (int, (int, int))))))>)) :- fr5(b, y, f), not haskid(b, y).
view kidsb5(p: str, py: int, l: list<((int, (int, int)), (str, (int, (item3_t, (int, (int, int))))))>)
kidsb5(p, py, collect((k, (b, (y, (it, (r.h, (r.mb, r.bl)))))))) :- kidp5(p, py, b, y), hb5(b, y, r), it3_5(b, y, it), dkey(b, y, k).
view hb4(b: str, y: int, r: (h: int, out: out_t, mb: int, bl: int))
hb4(b, y, brun(f, l)) :- fr4(b, y, f), kidsb5(b, y, l).
hb4(b, y, brun(f, nil<((int, (int, int)), (str, (int, (item3_t, (int, (int, int))))))>)) :- fr4(b, y, f), not haskid(b, y).
view kidsb4(p: str, py: int, l: list<((int, (int, int)), (str, (int, (item3_t, (int, (int, int))))))>)
kidsb4(p, py, collect((k, (b, (y, (it, (r.h, (r.mb, r.bl)))))))) :- kidp4(p, py, b, y), hb4(b, y, r), it3_4(b, y, it), dkey(b, y, k).
view hb3(b: str, y: int, r: (h: int, out: out_t, mb: int, bl: int))
hb3(b, y, brun(f, l)) :- fr3(b, y, f), kidsb4(b, y, l).
hb3(b, y, brun(f, nil<((int, (int, int)), (str, (int, (item3_t, (int, (int, int))))))>)) :- fr3(b, y, f), not haskid(b, y).
view kidsb3(p: str, py: int, l: list<((int, (int, int)), (str, (int, (item3_t, (int, (int, int))))))>)
kidsb3(p, py, collect((k, (b, (y, (it, (r.h, (r.mb, r.bl)))))))) :- kidp3(p, py, b, y), hb3(b, y, r), it3_3(b, y, it), dkey(b, y, k).
view hb2(b: str, y: int, r: (h: int, out: out_t, mb: int, bl: int))
hb2(b, y, brun(f, l)) :- fr2(b, y, f), kidsb3(b, y, l).
hb2(b, y, brun(f, nil<((int, (int, int)), (str, (int, (item3_t, (int, (int, int))))))>)) :- fr2(b, y, f), not haskid(b, y).
view kidsb2(p: str, py: int, l: list<((int, (int, int)), (str, (int, (item3_t, (int, (int, int))))))>)
kidsb2(p, py, collect((k, (b, (y, (it, (r.h, (r.mb, r.bl)))))))) :- kidp2(p, py, b, y), hb2(b, y, r), it3_2(b, y, it), dkey(b, y, k).
view hb1(b: str, y: int, r: (h: int, out: out_t, mb: int, bl: int))
hb1(b, y, brun(f, l)) :- fr1(b, y, f), kidsb2(b, y, l).
hb1(b, y, brun(f, nil<((int, (int, int)), (str, (int, (item3_t, (int, (int, int))))))>)) :- fr1(b, y, f), not haskid(b, y).
view kidsb1(p: str, py: int, l: list<((int, (int, int)), (str, (int, (item3_t, (int, (int, int))))))>)
kidsb1(p, py, collect((k, (b, (y, (it, (r.h, (r.mb, r.bl)))))))) :- kidp1(p, py, b, y), hb1(b, y, r), it3_1(b, y, it), dkey(b, y, k).
view hb0(b: str, y: int, r: (h: int, out: out_t, mb: int, bl: int))
hb0(b, y, brun(f, l)) :- fr0(b, y, f), kidsb1(b, y, l).
hb0(b, y, brun(f, nil<((int, (int, int)), (str, (int, (item3_t, (int, (int, int))))))>)) :- fr0(b, y, f), not haskid(b, y).
view kidsb0(l: list<((int, (int, int)), (str, (int, (item3_t, (int, (int, int))))))>)
kidsb0(collect((k, (b, (y, (it, (r.h, (r.mb, r.bl)))))))) :- hb0(b, y, r), it3_0(b, y, it), dkey(b, y, k).
view hbroot(r: (h: int, out: out_t, mb: int, bl: int))
hbroot(brun(root_frame(w, h), l)) :- kidsb0(l), vp(w, h).
view hbr(b: str, y: int, r: (h: int, out: out_t, mb: int, bl: int))
hbr(b, y, r) :- hb0(b, y, r).
hbr(b, y, r) :- hb1(b, y, r).
hbr(b, y, r) :- hb2(b, y, r).
hbr(b, y, r) :- hb3(b, y, r).
hbr(b, y, r) :- hb4(b, y, r).
hbr(b, y, r) :- hb5(b, y, r).
hbr(b, y, r) :- hb6(b, y, r).
hbr(b, y, r) :- hb7(b, y, r).
hbr(b, y, r) :- hb8(b, y, r).
hbr(b, y, r) :- hb9(b, y, r).
hbr(b, y, r) :- hb10(b, y, r).
hbr(b, y, r) :- hb11(b, y, r).
hbr(b, y, r) :- hb12(b, y, r).
hbr(b, y, r) :- hb13(b, y, r).
hbr(b, y, r) :- hb14(b, y, r).
hbr(b, y, r) :- hb15(b, y, r).
hbr(b, y, r) :- hb16(b, y, r).
hbr(b, y, r) :- hb17(b, y, r).
hbr(b, y, r) :- hb18(b, y, r).
hbr(b, y, r) :- hb19(b, y, r).
hbr(b, y, r) :- hb20(b, y, r).
hbr(b, y, r) :- hb21(b, y, r).
hbr(b, y, r) :- hb22(b, y, r).
hbr(b, y, r) :- hb23(b, y, r).

// pass 4, going down: where each box is against the window, from where its
// parent is (the offsets of the box and every box above it that has one)
view axl0(b: str, y: int, x: int, yy: int)
axl0(b, y, x, yy) :- atd0(b, y), rel(b, y, x, yy, _, _).
axl0(b, y, 0, 0) :- atd0(b, y), not rel(b, y, _, _, _, _).
view axl1(b: str, y: int, x: int, yy: int)
axl1(b, y, px + x, pyy + yy) :- par1(b, y, p, py), axl0(p, py, px, pyy), rel(b, y, x, yy, _, _).
axl1(b, y, px, pyy) :- par1(b, y, p, py), axl0(p, py, px, pyy), not rel(b, y, _, _, _, _).
view axl2(b: str, y: int, x: int, yy: int)
axl2(b, y, px + x, pyy + yy) :- par2(b, y, p, py), axl1(p, py, px, pyy), rel(b, y, x, yy, _, _).
axl2(b, y, px, pyy) :- par2(b, y, p, py), axl1(p, py, px, pyy), not rel(b, y, _, _, _, _).
view axl3(b: str, y: int, x: int, yy: int)
axl3(b, y, px + x, pyy + yy) :- par3(b, y, p, py), axl2(p, py, px, pyy), rel(b, y, x, yy, _, _).
axl3(b, y, px, pyy) :- par3(b, y, p, py), axl2(p, py, px, pyy), not rel(b, y, _, _, _, _).
view axl4(b: str, y: int, x: int, yy: int)
axl4(b, y, px + x, pyy + yy) :- par4(b, y, p, py), axl3(p, py, px, pyy), rel(b, y, x, yy, _, _).
axl4(b, y, px, pyy) :- par4(b, y, p, py), axl3(p, py, px, pyy), not rel(b, y, _, _, _, _).
view axl5(b: str, y: int, x: int, yy: int)
axl5(b, y, px + x, pyy + yy) :- par5(b, y, p, py), axl4(p, py, px, pyy), rel(b, y, x, yy, _, _).
axl5(b, y, px, pyy) :- par5(b, y, p, py), axl4(p, py, px, pyy), not rel(b, y, _, _, _, _).
view axl6(b: str, y: int, x: int, yy: int)
axl6(b, y, px + x, pyy + yy) :- par6(b, y, p, py), axl5(p, py, px, pyy), rel(b, y, x, yy, _, _).
axl6(b, y, px, pyy) :- par6(b, y, p, py), axl5(p, py, px, pyy), not rel(b, y, _, _, _, _).
view axl7(b: str, y: int, x: int, yy: int)
axl7(b, y, px + x, pyy + yy) :- par7(b, y, p, py), axl6(p, py, px, pyy), rel(b, y, x, yy, _, _).
axl7(b, y, px, pyy) :- par7(b, y, p, py), axl6(p, py, px, pyy), not rel(b, y, _, _, _, _).
view axl8(b: str, y: int, x: int, yy: int)
axl8(b, y, px + x, pyy + yy) :- par8(b, y, p, py), axl7(p, py, px, pyy), rel(b, y, x, yy, _, _).
axl8(b, y, px, pyy) :- par8(b, y, p, py), axl7(p, py, px, pyy), not rel(b, y, _, _, _, _).
view axl9(b: str, y: int, x: int, yy: int)
axl9(b, y, px + x, pyy + yy) :- par9(b, y, p, py), axl8(p, py, px, pyy), rel(b, y, x, yy, _, _).
axl9(b, y, px, pyy) :- par9(b, y, p, py), axl8(p, py, px, pyy), not rel(b, y, _, _, _, _).
view axl10(b: str, y: int, x: int, yy: int)
axl10(b, y, px + x, pyy + yy) :- par10(b, y, p, py), axl9(p, py, px, pyy), rel(b, y, x, yy, _, _).
axl10(b, y, px, pyy) :- par10(b, y, p, py), axl9(p, py, px, pyy), not rel(b, y, _, _, _, _).
view axl11(b: str, y: int, x: int, yy: int)
axl11(b, y, px + x, pyy + yy) :- par11(b, y, p, py), axl10(p, py, px, pyy), rel(b, y, x, yy, _, _).
axl11(b, y, px, pyy) :- par11(b, y, p, py), axl10(p, py, px, pyy), not rel(b, y, _, _, _, _).
view axl12(b: str, y: int, x: int, yy: int)
axl12(b, y, px + x, pyy + yy) :- par12(b, y, p, py), axl11(p, py, px, pyy), rel(b, y, x, yy, _, _).
axl12(b, y, px, pyy) :- par12(b, y, p, py), axl11(p, py, px, pyy), not rel(b, y, _, _, _, _).
view axl13(b: str, y: int, x: int, yy: int)
axl13(b, y, px + x, pyy + yy) :- par13(b, y, p, py), axl12(p, py, px, pyy), rel(b, y, x, yy, _, _).
axl13(b, y, px, pyy) :- par13(b, y, p, py), axl12(p, py, px, pyy), not rel(b, y, _, _, _, _).
view axl14(b: str, y: int, x: int, yy: int)
axl14(b, y, px + x, pyy + yy) :- par14(b, y, p, py), axl13(p, py, px, pyy), rel(b, y, x, yy, _, _).
axl14(b, y, px, pyy) :- par14(b, y, p, py), axl13(p, py, px, pyy), not rel(b, y, _, _, _, _).
view axl15(b: str, y: int, x: int, yy: int)
axl15(b, y, px + x, pyy + yy) :- par15(b, y, p, py), axl14(p, py, px, pyy), rel(b, y, x, yy, _, _).
axl15(b, y, px, pyy) :- par15(b, y, p, py), axl14(p, py, px, pyy), not rel(b, y, _, _, _, _).
view axl16(b: str, y: int, x: int, yy: int)
axl16(b, y, px + x, pyy + yy) :- par16(b, y, p, py), axl15(p, py, px, pyy), rel(b, y, x, yy, _, _).
axl16(b, y, px, pyy) :- par16(b, y, p, py), axl15(p, py, px, pyy), not rel(b, y, _, _, _, _).
view axl17(b: str, y: int, x: int, yy: int)
axl17(b, y, px + x, pyy + yy) :- par17(b, y, p, py), axl16(p, py, px, pyy), rel(b, y, x, yy, _, _).
axl17(b, y, px, pyy) :- par17(b, y, p, py), axl16(p, py, px, pyy), not rel(b, y, _, _, _, _).
view axl18(b: str, y: int, x: int, yy: int)
axl18(b, y, px + x, pyy + yy) :- par18(b, y, p, py), axl17(p, py, px, pyy), rel(b, y, x, yy, _, _).
axl18(b, y, px, pyy) :- par18(b, y, p, py), axl17(p, py, px, pyy), not rel(b, y, _, _, _, _).
view axl19(b: str, y: int, x: int, yy: int)
axl19(b, y, px + x, pyy + yy) :- par19(b, y, p, py), axl18(p, py, px, pyy), rel(b, y, x, yy, _, _).
axl19(b, y, px, pyy) :- par19(b, y, p, py), axl18(p, py, px, pyy), not rel(b, y, _, _, _, _).
view axl20(b: str, y: int, x: int, yy: int)
axl20(b, y, px + x, pyy + yy) :- par20(b, y, p, py), axl19(p, py, px, pyy), rel(b, y, x, yy, _, _).
axl20(b, y, px, pyy) :- par20(b, y, p, py), axl19(p, py, px, pyy), not rel(b, y, _, _, _, _).
view axl21(b: str, y: int, x: int, yy: int)
axl21(b, y, px + x, pyy + yy) :- par21(b, y, p, py), axl20(p, py, px, pyy), rel(b, y, x, yy, _, _).
axl21(b, y, px, pyy) :- par21(b, y, p, py), axl20(p, py, px, pyy), not rel(b, y, _, _, _, _).
view axl22(b: str, y: int, x: int, yy: int)
axl22(b, y, px + x, pyy + yy) :- par22(b, y, p, py), axl21(p, py, px, pyy), rel(b, y, x, yy, _, _).
axl22(b, y, px, pyy) :- par22(b, y, p, py), axl21(p, py, px, pyy), not rel(b, y, _, _, _, _).
view axl23(b: str, y: int, x: int, yy: int)
axl23(b, y, px + x, pyy + yy) :- par23(b, y, p, py), axl22(p, py, px, pyy), rel(b, y, x, yy, _, _).
axl23(b, y, px, pyy) :- par23(b, y, p, py), axl22(p, py, px, pyy), not rel(b, y, _, _, _, _).
view axl(b: str, y: int, x: int, yy: int)
axl(b, y, x, yy) :- axl0(b, y, x, yy).
axl(b, y, x, yy) :- axl1(b, y, x, yy).
axl(b, y, x, yy) :- axl2(b, y, x, yy).
axl(b, y, x, yy) :- axl3(b, y, x, yy).
axl(b, y, x, yy) :- axl4(b, y, x, yy).
axl(b, y, x, yy) :- axl5(b, y, x, yy).
axl(b, y, x, yy) :- axl6(b, y, x, yy).
axl(b, y, x, yy) :- axl7(b, y, x, yy).
axl(b, y, x, yy) :- axl8(b, y, x, yy).
axl(b, y, x, yy) :- axl9(b, y, x, yy).
axl(b, y, x, yy) :- axl10(b, y, x, yy).
axl(b, y, x, yy) :- axl11(b, y, x, yy).
axl(b, y, x, yy) :- axl12(b, y, x, yy).
axl(b, y, x, yy) :- axl13(b, y, x, yy).
axl(b, y, x, yy) :- axl14(b, y, x, yy).
axl(b, y, x, yy) :- axl15(b, y, x, yy).
axl(b, y, x, yy) :- axl16(b, y, x, yy).
axl(b, y, x, yy) :- axl17(b, y, x, yy).
axl(b, y, x, yy) :- axl18(b, y, x, yy).
axl(b, y, x, yy) :- axl19(b, y, x, yy).
axl(b, y, x, yy) :- axl20(b, y, x, yy).
axl(b, y, x, yy) :- axl21(b, y, x, yy).
axl(b, y, x, yy) :- axl22(b, y, x, yy).
axl(b, y, x, yy) :- axl23(b, y, x, yy).

// translate() offsets of the box and those above it
view tsl0(b: str, y: int, dx: int, dy: int)
tsl0(b, y, dx, dy) :- atd0(b, y), tr(b, y, dx, dy).
tsl0(b, y, 0, 0) :- atd0(b, y), not tr(b, y, _, _).
view tsl1(b: str, y: int, dx: int, dy: int)
tsl1(b, y, px + dx, py2 + dy) :- par1(b, y, p, py), tsl0(p, py, px, py2), tr(b, y, dx, dy).
tsl1(b, y, px, py2) :- par1(b, y, p, py), tsl0(p, py, px, py2), not tr(b, y, _, _).
view tsl2(b: str, y: int, dx: int, dy: int)
tsl2(b, y, px + dx, py2 + dy) :- par2(b, y, p, py), tsl1(p, py, px, py2), tr(b, y, dx, dy).
tsl2(b, y, px, py2) :- par2(b, y, p, py), tsl1(p, py, px, py2), not tr(b, y, _, _).
view tsl3(b: str, y: int, dx: int, dy: int)
tsl3(b, y, px + dx, py2 + dy) :- par3(b, y, p, py), tsl2(p, py, px, py2), tr(b, y, dx, dy).
tsl3(b, y, px, py2) :- par3(b, y, p, py), tsl2(p, py, px, py2), not tr(b, y, _, _).
view tsl4(b: str, y: int, dx: int, dy: int)
tsl4(b, y, px + dx, py2 + dy) :- par4(b, y, p, py), tsl3(p, py, px, py2), tr(b, y, dx, dy).
tsl4(b, y, px, py2) :- par4(b, y, p, py), tsl3(p, py, px, py2), not tr(b, y, _, _).
view tsl5(b: str, y: int, dx: int, dy: int)
tsl5(b, y, px + dx, py2 + dy) :- par5(b, y, p, py), tsl4(p, py, px, py2), tr(b, y, dx, dy).
tsl5(b, y, px, py2) :- par5(b, y, p, py), tsl4(p, py, px, py2), not tr(b, y, _, _).
view tsl6(b: str, y: int, dx: int, dy: int)
tsl6(b, y, px + dx, py2 + dy) :- par6(b, y, p, py), tsl5(p, py, px, py2), tr(b, y, dx, dy).
tsl6(b, y, px, py2) :- par6(b, y, p, py), tsl5(p, py, px, py2), not tr(b, y, _, _).
view tsl7(b: str, y: int, dx: int, dy: int)
tsl7(b, y, px + dx, py2 + dy) :- par7(b, y, p, py), tsl6(p, py, px, py2), tr(b, y, dx, dy).
tsl7(b, y, px, py2) :- par7(b, y, p, py), tsl6(p, py, px, py2), not tr(b, y, _, _).
view tsl8(b: str, y: int, dx: int, dy: int)
tsl8(b, y, px + dx, py2 + dy) :- par8(b, y, p, py), tsl7(p, py, px, py2), tr(b, y, dx, dy).
tsl8(b, y, px, py2) :- par8(b, y, p, py), tsl7(p, py, px, py2), not tr(b, y, _, _).
view tsl9(b: str, y: int, dx: int, dy: int)
tsl9(b, y, px + dx, py2 + dy) :- par9(b, y, p, py), tsl8(p, py, px, py2), tr(b, y, dx, dy).
tsl9(b, y, px, py2) :- par9(b, y, p, py), tsl8(p, py, px, py2), not tr(b, y, _, _).
view tsl10(b: str, y: int, dx: int, dy: int)
tsl10(b, y, px + dx, py2 + dy) :- par10(b, y, p, py), tsl9(p, py, px, py2), tr(b, y, dx, dy).
tsl10(b, y, px, py2) :- par10(b, y, p, py), tsl9(p, py, px, py2), not tr(b, y, _, _).
view tsl11(b: str, y: int, dx: int, dy: int)
tsl11(b, y, px + dx, py2 + dy) :- par11(b, y, p, py), tsl10(p, py, px, py2), tr(b, y, dx, dy).
tsl11(b, y, px, py2) :- par11(b, y, p, py), tsl10(p, py, px, py2), not tr(b, y, _, _).
view tsl12(b: str, y: int, dx: int, dy: int)
tsl12(b, y, px + dx, py2 + dy) :- par12(b, y, p, py), tsl11(p, py, px, py2), tr(b, y, dx, dy).
tsl12(b, y, px, py2) :- par12(b, y, p, py), tsl11(p, py, px, py2), not tr(b, y, _, _).
view tsl13(b: str, y: int, dx: int, dy: int)
tsl13(b, y, px + dx, py2 + dy) :- par13(b, y, p, py), tsl12(p, py, px, py2), tr(b, y, dx, dy).
tsl13(b, y, px, py2) :- par13(b, y, p, py), tsl12(p, py, px, py2), not tr(b, y, _, _).
view tsl14(b: str, y: int, dx: int, dy: int)
tsl14(b, y, px + dx, py2 + dy) :- par14(b, y, p, py), tsl13(p, py, px, py2), tr(b, y, dx, dy).
tsl14(b, y, px, py2) :- par14(b, y, p, py), tsl13(p, py, px, py2), not tr(b, y, _, _).
view tsl15(b: str, y: int, dx: int, dy: int)
tsl15(b, y, px + dx, py2 + dy) :- par15(b, y, p, py), tsl14(p, py, px, py2), tr(b, y, dx, dy).
tsl15(b, y, px, py2) :- par15(b, y, p, py), tsl14(p, py, px, py2), not tr(b, y, _, _).
view tsl16(b: str, y: int, dx: int, dy: int)
tsl16(b, y, px + dx, py2 + dy) :- par16(b, y, p, py), tsl15(p, py, px, py2), tr(b, y, dx, dy).
tsl16(b, y, px, py2) :- par16(b, y, p, py), tsl15(p, py, px, py2), not tr(b, y, _, _).
view tsl17(b: str, y: int, dx: int, dy: int)
tsl17(b, y, px + dx, py2 + dy) :- par17(b, y, p, py), tsl16(p, py, px, py2), tr(b, y, dx, dy).
tsl17(b, y, px, py2) :- par17(b, y, p, py), tsl16(p, py, px, py2), not tr(b, y, _, _).
view tsl18(b: str, y: int, dx: int, dy: int)
tsl18(b, y, px + dx, py2 + dy) :- par18(b, y, p, py), tsl17(p, py, px, py2), tr(b, y, dx, dy).
tsl18(b, y, px, py2) :- par18(b, y, p, py), tsl17(p, py, px, py2), not tr(b, y, _, _).
view tsl19(b: str, y: int, dx: int, dy: int)
tsl19(b, y, px + dx, py2 + dy) :- par19(b, y, p, py), tsl18(p, py, px, py2), tr(b, y, dx, dy).
tsl19(b, y, px, py2) :- par19(b, y, p, py), tsl18(p, py, px, py2), not tr(b, y, _, _).
view tsl20(b: str, y: int, dx: int, dy: int)
tsl20(b, y, px + dx, py2 + dy) :- par20(b, y, p, py), tsl19(p, py, px, py2), tr(b, y, dx, dy).
tsl20(b, y, px, py2) :- par20(b, y, p, py), tsl19(p, py, px, py2), not tr(b, y, _, _).
view tsl21(b: str, y: int, dx: int, dy: int)
tsl21(b, y, px + dx, py2 + dy) :- par21(b, y, p, py), tsl20(p, py, px, py2), tr(b, y, dx, dy).
tsl21(b, y, px, py2) :- par21(b, y, p, py), tsl20(p, py, px, py2), not tr(b, y, _, _).
view tsl22(b: str, y: int, dx: int, dy: int)
tsl22(b, y, px + dx, py2 + dy) :- par22(b, y, p, py), tsl21(p, py, px, py2), tr(b, y, dx, dy).
tsl22(b, y, px, py2) :- par22(b, y, p, py), tsl21(p, py, px, py2), not tr(b, y, _, _).
view tsl23(b: str, y: int, dx: int, dy: int)
tsl23(b, y, px + dx, py2 + dy) :- par23(b, y, p, py), tsl22(p, py, px, py2), tr(b, y, dx, dy).
tsl23(b, y, px, py2) :- par23(b, y, p, py), tsl22(p, py, px, py2), not tr(b, y, _, _).
view tsl(b: str, y: int, dx: int, dy: int)
tsl(b, y, dx, dy) :- tsl0(b, y, dx, dy).
tsl(b, y, dx, dy) :- tsl1(b, y, dx, dy).
tsl(b, y, dx, dy) :- tsl2(b, y, dx, dy).
tsl(b, y, dx, dy) :- tsl3(b, y, dx, dy).
tsl(b, y, dx, dy) :- tsl4(b, y, dx, dy).
tsl(b, y, dx, dy) :- tsl5(b, y, dx, dy).
tsl(b, y, dx, dy) :- tsl6(b, y, dx, dy).
tsl(b, y, dx, dy) :- tsl7(b, y, dx, dy).
tsl(b, y, dx, dy) :- tsl8(b, y, dx, dy).
tsl(b, y, dx, dy) :- tsl9(b, y, dx, dy).
tsl(b, y, dx, dy) :- tsl10(b, y, dx, dy).
tsl(b, y, dx, dy) :- tsl11(b, y, dx, dy).
tsl(b, y, dx, dy) :- tsl12(b, y, dx, dy).
tsl(b, y, dx, dy) :- tsl13(b, y, dx, dy).
tsl(b, y, dx, dy) :- tsl14(b, y, dx, dy).
tsl(b, y, dx, dy) :- tsl15(b, y, dx, dy).
tsl(b, y, dx, dy) :- tsl16(b, y, dx, dy).
tsl(b, y, dx, dy) :- tsl17(b, y, dx, dy).
tsl(b, y, dx, dy) :- tsl18(b, y, dx, dy).
tsl(b, y, dx, dy) :- tsl19(b, y, dx, dy).
tsl(b, y, dx, dy) :- tsl20(b, y, dx, dy).
tsl(b, y, dx, dy) :- tsl21(b, y, dx, dy).
tsl(b, y, dx, dy) :- tsl22(b, y, dx, dy).
tsl(b, y, dx, dy) :- tsl23(b, y, dx, dy).

// how many of the box and those above it are positioned (lifted over the rest)
view lfl0(b: str, y: int, n: int)
lfl0(b, y, 1) :- atd0(b, y), posd(b, y).
lfl0(b, y, 0) :- atd0(b, y), not posd(b, y).
view lfl1(b: str, y: int, n: int)
lfl1(b, y, k + 1) :- par1(b, y, p, py), lfl0(p, py, k), posd(b, y).
lfl1(b, y, k) :- par1(b, y, p, py), lfl0(p, py, k), not posd(b, y).
view lfl2(b: str, y: int, n: int)
lfl2(b, y, k + 1) :- par2(b, y, p, py), lfl1(p, py, k), posd(b, y).
lfl2(b, y, k) :- par2(b, y, p, py), lfl1(p, py, k), not posd(b, y).
view lfl3(b: str, y: int, n: int)
lfl3(b, y, k + 1) :- par3(b, y, p, py), lfl2(p, py, k), posd(b, y).
lfl3(b, y, k) :- par3(b, y, p, py), lfl2(p, py, k), not posd(b, y).
view lfl4(b: str, y: int, n: int)
lfl4(b, y, k + 1) :- par4(b, y, p, py), lfl3(p, py, k), posd(b, y).
lfl4(b, y, k) :- par4(b, y, p, py), lfl3(p, py, k), not posd(b, y).
view lfl5(b: str, y: int, n: int)
lfl5(b, y, k + 1) :- par5(b, y, p, py), lfl4(p, py, k), posd(b, y).
lfl5(b, y, k) :- par5(b, y, p, py), lfl4(p, py, k), not posd(b, y).
view lfl6(b: str, y: int, n: int)
lfl6(b, y, k + 1) :- par6(b, y, p, py), lfl5(p, py, k), posd(b, y).
lfl6(b, y, k) :- par6(b, y, p, py), lfl5(p, py, k), not posd(b, y).
view lfl7(b: str, y: int, n: int)
lfl7(b, y, k + 1) :- par7(b, y, p, py), lfl6(p, py, k), posd(b, y).
lfl7(b, y, k) :- par7(b, y, p, py), lfl6(p, py, k), not posd(b, y).
view lfl8(b: str, y: int, n: int)
lfl8(b, y, k + 1) :- par8(b, y, p, py), lfl7(p, py, k), posd(b, y).
lfl8(b, y, k) :- par8(b, y, p, py), lfl7(p, py, k), not posd(b, y).
view lfl9(b: str, y: int, n: int)
lfl9(b, y, k + 1) :- par9(b, y, p, py), lfl8(p, py, k), posd(b, y).
lfl9(b, y, k) :- par9(b, y, p, py), lfl8(p, py, k), not posd(b, y).
view lfl10(b: str, y: int, n: int)
lfl10(b, y, k + 1) :- par10(b, y, p, py), lfl9(p, py, k), posd(b, y).
lfl10(b, y, k) :- par10(b, y, p, py), lfl9(p, py, k), not posd(b, y).
view lfl11(b: str, y: int, n: int)
lfl11(b, y, k + 1) :- par11(b, y, p, py), lfl10(p, py, k), posd(b, y).
lfl11(b, y, k) :- par11(b, y, p, py), lfl10(p, py, k), not posd(b, y).
view lfl12(b: str, y: int, n: int)
lfl12(b, y, k + 1) :- par12(b, y, p, py), lfl11(p, py, k), posd(b, y).
lfl12(b, y, k) :- par12(b, y, p, py), lfl11(p, py, k), not posd(b, y).
view lfl13(b: str, y: int, n: int)
lfl13(b, y, k + 1) :- par13(b, y, p, py), lfl12(p, py, k), posd(b, y).
lfl13(b, y, k) :- par13(b, y, p, py), lfl12(p, py, k), not posd(b, y).
view lfl14(b: str, y: int, n: int)
lfl14(b, y, k + 1) :- par14(b, y, p, py), lfl13(p, py, k), posd(b, y).
lfl14(b, y, k) :- par14(b, y, p, py), lfl13(p, py, k), not posd(b, y).
view lfl15(b: str, y: int, n: int)
lfl15(b, y, k + 1) :- par15(b, y, p, py), lfl14(p, py, k), posd(b, y).
lfl15(b, y, k) :- par15(b, y, p, py), lfl14(p, py, k), not posd(b, y).
view lfl16(b: str, y: int, n: int)
lfl16(b, y, k + 1) :- par16(b, y, p, py), lfl15(p, py, k), posd(b, y).
lfl16(b, y, k) :- par16(b, y, p, py), lfl15(p, py, k), not posd(b, y).
view lfl17(b: str, y: int, n: int)
lfl17(b, y, k + 1) :- par17(b, y, p, py), lfl16(p, py, k), posd(b, y).
lfl17(b, y, k) :- par17(b, y, p, py), lfl16(p, py, k), not posd(b, y).
view lfl18(b: str, y: int, n: int)
lfl18(b, y, k + 1) :- par18(b, y, p, py), lfl17(p, py, k), posd(b, y).
lfl18(b, y, k) :- par18(b, y, p, py), lfl17(p, py, k), not posd(b, y).
view lfl19(b: str, y: int, n: int)
lfl19(b, y, k + 1) :- par19(b, y, p, py), lfl18(p, py, k), posd(b, y).
lfl19(b, y, k) :- par19(b, y, p, py), lfl18(p, py, k), not posd(b, y).
view lfl20(b: str, y: int, n: int)
lfl20(b, y, k + 1) :- par20(b, y, p, py), lfl19(p, py, k), posd(b, y).
lfl20(b, y, k) :- par20(b, y, p, py), lfl19(p, py, k), not posd(b, y).
view lfl21(b: str, y: int, n: int)
lfl21(b, y, k + 1) :- par21(b, y, p, py), lfl20(p, py, k), posd(b, y).
lfl21(b, y, k) :- par21(b, y, p, py), lfl20(p, py, k), not posd(b, y).
view lfl22(b: str, y: int, n: int)
lfl22(b, y, k + 1) :- par22(b, y, p, py), lfl21(p, py, k), posd(b, y).
lfl22(b, y, k) :- par22(b, y, p, py), lfl21(p, py, k), not posd(b, y).
view lfl23(b: str, y: int, n: int)
lfl23(b, y, k + 1) :- par23(b, y, p, py), lfl22(p, py, k), posd(b, y).
lfl23(b, y, k) :- par23(b, y, p, py), lfl22(p, py, k), not posd(b, y).
view lfl(b: str, y: int, n: int)
lfl(b, y, n) :- lfl0(b, y, n).
lfl(b, y, n) :- lfl1(b, y, n).
lfl(b, y, n) :- lfl2(b, y, n).
lfl(b, y, n) :- lfl3(b, y, n).
lfl(b, y, n) :- lfl4(b, y, n).
lfl(b, y, n) :- lfl5(b, y, n).
lfl(b, y, n) :- lfl6(b, y, n).
lfl(b, y, n) :- lfl7(b, y, n).
lfl(b, y, n) :- lfl8(b, y, n).
lfl(b, y, n) :- lfl9(b, y, n).
lfl(b, y, n) :- lfl10(b, y, n).
lfl(b, y, n) :- lfl11(b, y, n).
lfl(b, y, n) :- lfl12(b, y, n).
lfl(b, y, n) :- lfl13(b, y, n).
lfl(b, y, n) :- lfl14(b, y, n).
lfl(b, y, n) :- lfl15(b, y, n).
lfl(b, y, n) :- lfl16(b, y, n).
lfl(b, y, n) :- lfl17(b, y, n).
lfl(b, y, n) :- lfl18(b, y, n).
lfl(b, y, n) :- lfl19(b, y, n).
lfl(b, y, n) :- lfl20(b, y, n).
lfl(b, y, n) :- lfl21(b, y, n).
lfl(b, y, n) :- lfl22(b, y, n).
lfl(b, y, n) :- lfl23(b, y, n).

// the least opacity of the box and those above it (nop(): none declared)
view opl0(b: str, y: int, o: int)
opl0(b, y, o) :- atd0(b, y), opv(b, y, o).
opl0(b, y, nop()) :- atd0(b, y), not opv(b, y, _).
view opl1(b: str, y: int, o: int)
opl1(b, y, min2(k, o)) :- par1(b, y, p, py), opl0(p, py, k), opv(b, y, o).
opl1(b, y, k) :- par1(b, y, p, py), opl0(p, py, k), not opv(b, y, _).
view opl2(b: str, y: int, o: int)
opl2(b, y, min2(k, o)) :- par2(b, y, p, py), opl1(p, py, k), opv(b, y, o).
opl2(b, y, k) :- par2(b, y, p, py), opl1(p, py, k), not opv(b, y, _).
view opl3(b: str, y: int, o: int)
opl3(b, y, min2(k, o)) :- par3(b, y, p, py), opl2(p, py, k), opv(b, y, o).
opl3(b, y, k) :- par3(b, y, p, py), opl2(p, py, k), not opv(b, y, _).
view opl4(b: str, y: int, o: int)
opl4(b, y, min2(k, o)) :- par4(b, y, p, py), opl3(p, py, k), opv(b, y, o).
opl4(b, y, k) :- par4(b, y, p, py), opl3(p, py, k), not opv(b, y, _).
view opl5(b: str, y: int, o: int)
opl5(b, y, min2(k, o)) :- par5(b, y, p, py), opl4(p, py, k), opv(b, y, o).
opl5(b, y, k) :- par5(b, y, p, py), opl4(p, py, k), not opv(b, y, _).
view opl6(b: str, y: int, o: int)
opl6(b, y, min2(k, o)) :- par6(b, y, p, py), opl5(p, py, k), opv(b, y, o).
opl6(b, y, k) :- par6(b, y, p, py), opl5(p, py, k), not opv(b, y, _).
view opl7(b: str, y: int, o: int)
opl7(b, y, min2(k, o)) :- par7(b, y, p, py), opl6(p, py, k), opv(b, y, o).
opl7(b, y, k) :- par7(b, y, p, py), opl6(p, py, k), not opv(b, y, _).
view opl8(b: str, y: int, o: int)
opl8(b, y, min2(k, o)) :- par8(b, y, p, py), opl7(p, py, k), opv(b, y, o).
opl8(b, y, k) :- par8(b, y, p, py), opl7(p, py, k), not opv(b, y, _).
view opl9(b: str, y: int, o: int)
opl9(b, y, min2(k, o)) :- par9(b, y, p, py), opl8(p, py, k), opv(b, y, o).
opl9(b, y, k) :- par9(b, y, p, py), opl8(p, py, k), not opv(b, y, _).
view opl10(b: str, y: int, o: int)
opl10(b, y, min2(k, o)) :- par10(b, y, p, py), opl9(p, py, k), opv(b, y, o).
opl10(b, y, k) :- par10(b, y, p, py), opl9(p, py, k), not opv(b, y, _).
view opl11(b: str, y: int, o: int)
opl11(b, y, min2(k, o)) :- par11(b, y, p, py), opl10(p, py, k), opv(b, y, o).
opl11(b, y, k) :- par11(b, y, p, py), opl10(p, py, k), not opv(b, y, _).
view opl12(b: str, y: int, o: int)
opl12(b, y, min2(k, o)) :- par12(b, y, p, py), opl11(p, py, k), opv(b, y, o).
opl12(b, y, k) :- par12(b, y, p, py), opl11(p, py, k), not opv(b, y, _).
view opl13(b: str, y: int, o: int)
opl13(b, y, min2(k, o)) :- par13(b, y, p, py), opl12(p, py, k), opv(b, y, o).
opl13(b, y, k) :- par13(b, y, p, py), opl12(p, py, k), not opv(b, y, _).
view opl14(b: str, y: int, o: int)
opl14(b, y, min2(k, o)) :- par14(b, y, p, py), opl13(p, py, k), opv(b, y, o).
opl14(b, y, k) :- par14(b, y, p, py), opl13(p, py, k), not opv(b, y, _).
view opl15(b: str, y: int, o: int)
opl15(b, y, min2(k, o)) :- par15(b, y, p, py), opl14(p, py, k), opv(b, y, o).
opl15(b, y, k) :- par15(b, y, p, py), opl14(p, py, k), not opv(b, y, _).
view opl16(b: str, y: int, o: int)
opl16(b, y, min2(k, o)) :- par16(b, y, p, py), opl15(p, py, k), opv(b, y, o).
opl16(b, y, k) :- par16(b, y, p, py), opl15(p, py, k), not opv(b, y, _).
view opl17(b: str, y: int, o: int)
opl17(b, y, min2(k, o)) :- par17(b, y, p, py), opl16(p, py, k), opv(b, y, o).
opl17(b, y, k) :- par17(b, y, p, py), opl16(p, py, k), not opv(b, y, _).
view opl18(b: str, y: int, o: int)
opl18(b, y, min2(k, o)) :- par18(b, y, p, py), opl17(p, py, k), opv(b, y, o).
opl18(b, y, k) :- par18(b, y, p, py), opl17(p, py, k), not opv(b, y, _).
view opl19(b: str, y: int, o: int)
opl19(b, y, min2(k, o)) :- par19(b, y, p, py), opl18(p, py, k), opv(b, y, o).
opl19(b, y, k) :- par19(b, y, p, py), opl18(p, py, k), not opv(b, y, _).
view opl20(b: str, y: int, o: int)
opl20(b, y, min2(k, o)) :- par20(b, y, p, py), opl19(p, py, k), opv(b, y, o).
opl20(b, y, k) :- par20(b, y, p, py), opl19(p, py, k), not opv(b, y, _).
view opl21(b: str, y: int, o: int)
opl21(b, y, min2(k, o)) :- par21(b, y, p, py), opl20(p, py, k), opv(b, y, o).
opl21(b, y, k) :- par21(b, y, p, py), opl20(p, py, k), not opv(b, y, _).
view opl22(b: str, y: int, o: int)
opl22(b, y, min2(k, o)) :- par22(b, y, p, py), opl21(p, py, k), opv(b, y, o).
opl22(b, y, k) :- par22(b, y, p, py), opl21(p, py, k), not opv(b, y, _).
view opl23(b: str, y: int, o: int)
opl23(b, y, min2(k, o)) :- par23(b, y, p, py), opl22(p, py, k), opv(b, y, o).
opl23(b, y, k) :- par23(b, y, p, py), opl22(p, py, k), not opv(b, y, _).
view opl(b: str, y: int, o: int)
opl(b, y, o) :- opl0(b, y, o).
opl(b, y, o) :- opl1(b, y, o).
opl(b, y, o) :- opl2(b, y, o).
opl(b, y, o) :- opl3(b, y, o).
opl(b, y, o) :- opl4(b, y, o).
opl(b, y, o) :- opl5(b, y, o).
opl(b, y, o) :- opl6(b, y, o).
opl(b, y, o) :- opl7(b, y, o).
opl(b, y, o) :- opl8(b, y, o).
opl(b, y, o) :- opl9(b, y, o).
opl(b, y, o) :- opl10(b, y, o).
opl(b, y, o) :- opl11(b, y, o).
opl(b, y, o) :- opl12(b, y, o).
opl(b, y, o) :- opl13(b, y, o).
opl(b, y, o) :- opl14(b, y, o).
opl(b, y, o) :- opl15(b, y, o).
opl(b, y, o) :- opl16(b, y, o).
opl(b, y, o) :- opl17(b, y, o).
opl(b, y, o) :- opl18(b, y, o).
opl(b, y, o) :- opl19(b, y, o).
opl(b, y, o) :- opl20(b, y, o).
opl(b, y, o) :- opl21(b, y, o).
opl(b, y, o) :- opl22(b, y, o).
opl(b, y, o) :- opl23(b, y, o).

// how far the boxes above it are scrolled
view sfl0(b: str, y: int, s: int)
sfl0(b, y, 0) :- atd0(b, y).
view sfl1(b: str, y: int, s: int)
sfl1(b, y, k + o) :- par1(b, y, p, py), sfl0(p, py, k), scv(p, py, o).
view sfl2(b: str, y: int, s: int)
sfl2(b, y, k + o) :- par2(b, y, p, py), sfl1(p, py, k), scv(p, py, o).
view sfl3(b: str, y: int, s: int)
sfl3(b, y, k + o) :- par3(b, y, p, py), sfl2(p, py, k), scv(p, py, o).
view sfl4(b: str, y: int, s: int)
sfl4(b, y, k + o) :- par4(b, y, p, py), sfl3(p, py, k), scv(p, py, o).
view sfl5(b: str, y: int, s: int)
sfl5(b, y, k + o) :- par5(b, y, p, py), sfl4(p, py, k), scv(p, py, o).
view sfl6(b: str, y: int, s: int)
sfl6(b, y, k + o) :- par6(b, y, p, py), sfl5(p, py, k), scv(p, py, o).
view sfl7(b: str, y: int, s: int)
sfl7(b, y, k + o) :- par7(b, y, p, py), sfl6(p, py, k), scv(p, py, o).
view sfl8(b: str, y: int, s: int)
sfl8(b, y, k + o) :- par8(b, y, p, py), sfl7(p, py, k), scv(p, py, o).
view sfl9(b: str, y: int, s: int)
sfl9(b, y, k + o) :- par9(b, y, p, py), sfl8(p, py, k), scv(p, py, o).
view sfl10(b: str, y: int, s: int)
sfl10(b, y, k + o) :- par10(b, y, p, py), sfl9(p, py, k), scv(p, py, o).
view sfl11(b: str, y: int, s: int)
sfl11(b, y, k + o) :- par11(b, y, p, py), sfl10(p, py, k), scv(p, py, o).
view sfl12(b: str, y: int, s: int)
sfl12(b, y, k + o) :- par12(b, y, p, py), sfl11(p, py, k), scv(p, py, o).
view sfl13(b: str, y: int, s: int)
sfl13(b, y, k + o) :- par13(b, y, p, py), sfl12(p, py, k), scv(p, py, o).
view sfl14(b: str, y: int, s: int)
sfl14(b, y, k + o) :- par14(b, y, p, py), sfl13(p, py, k), scv(p, py, o).
view sfl15(b: str, y: int, s: int)
sfl15(b, y, k + o) :- par15(b, y, p, py), sfl14(p, py, k), scv(p, py, o).
view sfl16(b: str, y: int, s: int)
sfl16(b, y, k + o) :- par16(b, y, p, py), sfl15(p, py, k), scv(p, py, o).
view sfl17(b: str, y: int, s: int)
sfl17(b, y, k + o) :- par17(b, y, p, py), sfl16(p, py, k), scv(p, py, o).
view sfl18(b: str, y: int, s: int)
sfl18(b, y, k + o) :- par18(b, y, p, py), sfl17(p, py, k), scv(p, py, o).
view sfl19(b: str, y: int, s: int)
sfl19(b, y, k + o) :- par19(b, y, p, py), sfl18(p, py, k), scv(p, py, o).
view sfl20(b: str, y: int, s: int)
sfl20(b, y, k + o) :- par20(b, y, p, py), sfl19(p, py, k), scv(p, py, o).
view sfl21(b: str, y: int, s: int)
sfl21(b, y, k + o) :- par21(b, y, p, py), sfl20(p, py, k), scv(p, py, o).
view sfl22(b: str, y: int, s: int)
sfl22(b, y, k + o) :- par22(b, y, p, py), sfl21(p, py, k), scv(p, py, o).
view sfl23(b: str, y: int, s: int)
sfl23(b, y, k + o) :- par23(b, y, p, py), sfl22(p, py, k), scv(p, py, o).
view sfl(b: str, y: int, s: int)
sfl(b, y, s) :- sfl0(b, y, s).
sfl(b, y, s) :- sfl1(b, y, s).
sfl(b, y, s) :- sfl2(b, y, s).
sfl(b, y, s) :- sfl3(b, y, s).
sfl(b, y, s) :- sfl4(b, y, s).
sfl(b, y, s) :- sfl5(b, y, s).
sfl(b, y, s) :- sfl6(b, y, s).
sfl(b, y, s) :- sfl7(b, y, s).
sfl(b, y, s) :- sfl8(b, y, s).
sfl(b, y, s) :- sfl9(b, y, s).
sfl(b, y, s) :- sfl10(b, y, s).
sfl(b, y, s) :- sfl11(b, y, s).
sfl(b, y, s) :- sfl12(b, y, s).
sfl(b, y, s) :- sfl13(b, y, s).
sfl(b, y, s) :- sfl14(b, y, s).
sfl(b, y, s) :- sfl15(b, y, s).
sfl(b, y, s) :- sfl16(b, y, s).
sfl(b, y, s) :- sfl17(b, y, s).
sfl(b, y, s) :- sfl18(b, y, s).
sfl(b, y, s) :- sfl19(b, y, s).
sfl(b, y, s) :- sfl20(b, y, s).
sfl(b, y, s) :- sfl21(b, y, s).
sfl(b, y, s) :- sfl22(b, y, s).
sfl(b, y, s) :- sfl23(b, y, s).

// the nearest value above (or on) the box of an inherited paint property
view ivl0(b: str, y: int, p: str, v: str)
ivl0(b, y, p, v) :- atd0(b, y), ownip(b, y, p, v).
view ivl1(b: str, y: int, p: str, v: str)
ivl1(b, y, p, v) :- atd1(b, y), ownip(b, y, p, v).
ivl1(b, y, q, v) :- par1(b, y, p, py), ivl0(p, py, q, v), not ownipp(b, y, q).
view ivl2(b: str, y: int, p: str, v: str)
ivl2(b, y, p, v) :- atd2(b, y), ownip(b, y, p, v).
ivl2(b, y, q, v) :- par2(b, y, p, py), ivl1(p, py, q, v), not ownipp(b, y, q).
view ivl3(b: str, y: int, p: str, v: str)
ivl3(b, y, p, v) :- atd3(b, y), ownip(b, y, p, v).
ivl3(b, y, q, v) :- par3(b, y, p, py), ivl2(p, py, q, v), not ownipp(b, y, q).
view ivl4(b: str, y: int, p: str, v: str)
ivl4(b, y, p, v) :- atd4(b, y), ownip(b, y, p, v).
ivl4(b, y, q, v) :- par4(b, y, p, py), ivl3(p, py, q, v), not ownipp(b, y, q).
view ivl5(b: str, y: int, p: str, v: str)
ivl5(b, y, p, v) :- atd5(b, y), ownip(b, y, p, v).
ivl5(b, y, q, v) :- par5(b, y, p, py), ivl4(p, py, q, v), not ownipp(b, y, q).
view ivl6(b: str, y: int, p: str, v: str)
ivl6(b, y, p, v) :- atd6(b, y), ownip(b, y, p, v).
ivl6(b, y, q, v) :- par6(b, y, p, py), ivl5(p, py, q, v), not ownipp(b, y, q).
view ivl7(b: str, y: int, p: str, v: str)
ivl7(b, y, p, v) :- atd7(b, y), ownip(b, y, p, v).
ivl7(b, y, q, v) :- par7(b, y, p, py), ivl6(p, py, q, v), not ownipp(b, y, q).
view ivl8(b: str, y: int, p: str, v: str)
ivl8(b, y, p, v) :- atd8(b, y), ownip(b, y, p, v).
ivl8(b, y, q, v) :- par8(b, y, p, py), ivl7(p, py, q, v), not ownipp(b, y, q).
view ivl9(b: str, y: int, p: str, v: str)
ivl9(b, y, p, v) :- atd9(b, y), ownip(b, y, p, v).
ivl9(b, y, q, v) :- par9(b, y, p, py), ivl8(p, py, q, v), not ownipp(b, y, q).
view ivl10(b: str, y: int, p: str, v: str)
ivl10(b, y, p, v) :- atd10(b, y), ownip(b, y, p, v).
ivl10(b, y, q, v) :- par10(b, y, p, py), ivl9(p, py, q, v), not ownipp(b, y, q).
view ivl11(b: str, y: int, p: str, v: str)
ivl11(b, y, p, v) :- atd11(b, y), ownip(b, y, p, v).
ivl11(b, y, q, v) :- par11(b, y, p, py), ivl10(p, py, q, v), not ownipp(b, y, q).
view ivl12(b: str, y: int, p: str, v: str)
ivl12(b, y, p, v) :- atd12(b, y), ownip(b, y, p, v).
ivl12(b, y, q, v) :- par12(b, y, p, py), ivl11(p, py, q, v), not ownipp(b, y, q).
view ivl13(b: str, y: int, p: str, v: str)
ivl13(b, y, p, v) :- atd13(b, y), ownip(b, y, p, v).
ivl13(b, y, q, v) :- par13(b, y, p, py), ivl12(p, py, q, v), not ownipp(b, y, q).
view ivl14(b: str, y: int, p: str, v: str)
ivl14(b, y, p, v) :- atd14(b, y), ownip(b, y, p, v).
ivl14(b, y, q, v) :- par14(b, y, p, py), ivl13(p, py, q, v), not ownipp(b, y, q).
view ivl15(b: str, y: int, p: str, v: str)
ivl15(b, y, p, v) :- atd15(b, y), ownip(b, y, p, v).
ivl15(b, y, q, v) :- par15(b, y, p, py), ivl14(p, py, q, v), not ownipp(b, y, q).
view ivl16(b: str, y: int, p: str, v: str)
ivl16(b, y, p, v) :- atd16(b, y), ownip(b, y, p, v).
ivl16(b, y, q, v) :- par16(b, y, p, py), ivl15(p, py, q, v), not ownipp(b, y, q).
view ivl17(b: str, y: int, p: str, v: str)
ivl17(b, y, p, v) :- atd17(b, y), ownip(b, y, p, v).
ivl17(b, y, q, v) :- par17(b, y, p, py), ivl16(p, py, q, v), not ownipp(b, y, q).
view ivl18(b: str, y: int, p: str, v: str)
ivl18(b, y, p, v) :- atd18(b, y), ownip(b, y, p, v).
ivl18(b, y, q, v) :- par18(b, y, p, py), ivl17(p, py, q, v), not ownipp(b, y, q).
view ivl19(b: str, y: int, p: str, v: str)
ivl19(b, y, p, v) :- atd19(b, y), ownip(b, y, p, v).
ivl19(b, y, q, v) :- par19(b, y, p, py), ivl18(p, py, q, v), not ownipp(b, y, q).
view ivl20(b: str, y: int, p: str, v: str)
ivl20(b, y, p, v) :- atd20(b, y), ownip(b, y, p, v).
ivl20(b, y, q, v) :- par20(b, y, p, py), ivl19(p, py, q, v), not ownipp(b, y, q).
view ivl21(b: str, y: int, p: str, v: str)
ivl21(b, y, p, v) :- atd21(b, y), ownip(b, y, p, v).
ivl21(b, y, q, v) :- par21(b, y, p, py), ivl20(p, py, q, v), not ownipp(b, y, q).
view ivl22(b: str, y: int, p: str, v: str)
ivl22(b, y, p, v) :- atd22(b, y), ownip(b, y, p, v).
ivl22(b, y, q, v) :- par22(b, y, p, py), ivl21(p, py, q, v), not ownipp(b, y, q).
view ivl23(b: str, y: int, p: str, v: str)
ivl23(b, y, p, v) :- atd23(b, y), ownip(b, y, p, v).
ivl23(b, y, q, v) :- par23(b, y, p, py), ivl22(p, py, q, v), not ownipp(b, y, q).
view ivl(b: str, y: int, p: str, v: str)
ivl(b, y, p, v) :- ivl0(b, y, p, v).
ivl(b, y, p, v) :- ivl1(b, y, p, v).
ivl(b, y, p, v) :- ivl2(b, y, p, v).
ivl(b, y, p, v) :- ivl3(b, y, p, v).
ivl(b, y, p, v) :- ivl4(b, y, p, v).
ivl(b, y, p, v) :- ivl5(b, y, p, v).
ivl(b, y, p, v) :- ivl6(b, y, p, v).
ivl(b, y, p, v) :- ivl7(b, y, p, v).
ivl(b, y, p, v) :- ivl8(b, y, p, v).
ivl(b, y, p, v) :- ivl9(b, y, p, v).
ivl(b, y, p, v) :- ivl10(b, y, p, v).
ivl(b, y, p, v) :- ivl11(b, y, p, v).
ivl(b, y, p, v) :- ivl12(b, y, p, v).
ivl(b, y, p, v) :- ivl13(b, y, p, v).
ivl(b, y, p, v) :- ivl14(b, y, p, v).
ivl(b, y, p, v) :- ivl15(b, y, p, v).
ivl(b, y, p, v) :- ivl16(b, y, p, v).
ivl(b, y, p, v) :- ivl17(b, y, p, v).
ivl(b, y, p, v) :- ivl18(b, y, p, v).
ivl(b, y, p, v) :- ivl19(b, y, p, v).
ivl(b, y, p, v) :- ivl20(b, y, p, v).
ivl(b, y, p, v) :- ivl21(b, y, p, v).
ivl(b, y, p, v) :- ivl22(b, y, p, v).
ivl(b, y, p, v) :- ivl23(b, y, p, v).

// the layer the box is in: its nearest scrolling box above, and that box's depth
view lyl0(b: str, y: int, lk: str, ly: int, d: int)
lyl0(b, y, "", 0, -1) :- atd0(b, y).
view lyl1(b: str, y: int, lk: str, ly: int, d: int)
lyl1(b, y, p, py, d) :- par1(b, y, p, py), scroller(p, py), bdepth(p, py, d).
lyl1(b, y, lk, ly, d) :- par1(b, y, p, py), lyl0(p, py, lk, ly, d), not scroller(p, py).
view lyl2(b: str, y: int, lk: str, ly: int, d: int)
lyl2(b, y, p, py, d) :- par2(b, y, p, py), scroller(p, py), bdepth(p, py, d).
lyl2(b, y, lk, ly, d) :- par2(b, y, p, py), lyl1(p, py, lk, ly, d), not scroller(p, py).
view lyl3(b: str, y: int, lk: str, ly: int, d: int)
lyl3(b, y, p, py, d) :- par3(b, y, p, py), scroller(p, py), bdepth(p, py, d).
lyl3(b, y, lk, ly, d) :- par3(b, y, p, py), lyl2(p, py, lk, ly, d), not scroller(p, py).
view lyl4(b: str, y: int, lk: str, ly: int, d: int)
lyl4(b, y, p, py, d) :- par4(b, y, p, py), scroller(p, py), bdepth(p, py, d).
lyl4(b, y, lk, ly, d) :- par4(b, y, p, py), lyl3(p, py, lk, ly, d), not scroller(p, py).
view lyl5(b: str, y: int, lk: str, ly: int, d: int)
lyl5(b, y, p, py, d) :- par5(b, y, p, py), scroller(p, py), bdepth(p, py, d).
lyl5(b, y, lk, ly, d) :- par5(b, y, p, py), lyl4(p, py, lk, ly, d), not scroller(p, py).
view lyl6(b: str, y: int, lk: str, ly: int, d: int)
lyl6(b, y, p, py, d) :- par6(b, y, p, py), scroller(p, py), bdepth(p, py, d).
lyl6(b, y, lk, ly, d) :- par6(b, y, p, py), lyl5(p, py, lk, ly, d), not scroller(p, py).
view lyl7(b: str, y: int, lk: str, ly: int, d: int)
lyl7(b, y, p, py, d) :- par7(b, y, p, py), scroller(p, py), bdepth(p, py, d).
lyl7(b, y, lk, ly, d) :- par7(b, y, p, py), lyl6(p, py, lk, ly, d), not scroller(p, py).
view lyl8(b: str, y: int, lk: str, ly: int, d: int)
lyl8(b, y, p, py, d) :- par8(b, y, p, py), scroller(p, py), bdepth(p, py, d).
lyl8(b, y, lk, ly, d) :- par8(b, y, p, py), lyl7(p, py, lk, ly, d), not scroller(p, py).
view lyl9(b: str, y: int, lk: str, ly: int, d: int)
lyl9(b, y, p, py, d) :- par9(b, y, p, py), scroller(p, py), bdepth(p, py, d).
lyl9(b, y, lk, ly, d) :- par9(b, y, p, py), lyl8(p, py, lk, ly, d), not scroller(p, py).
view lyl10(b: str, y: int, lk: str, ly: int, d: int)
lyl10(b, y, p, py, d) :- par10(b, y, p, py), scroller(p, py), bdepth(p, py, d).
lyl10(b, y, lk, ly, d) :- par10(b, y, p, py), lyl9(p, py, lk, ly, d), not scroller(p, py).
view lyl11(b: str, y: int, lk: str, ly: int, d: int)
lyl11(b, y, p, py, d) :- par11(b, y, p, py), scroller(p, py), bdepth(p, py, d).
lyl11(b, y, lk, ly, d) :- par11(b, y, p, py), lyl10(p, py, lk, ly, d), not scroller(p, py).
view lyl12(b: str, y: int, lk: str, ly: int, d: int)
lyl12(b, y, p, py, d) :- par12(b, y, p, py), scroller(p, py), bdepth(p, py, d).
lyl12(b, y, lk, ly, d) :- par12(b, y, p, py), lyl11(p, py, lk, ly, d), not scroller(p, py).
view lyl13(b: str, y: int, lk: str, ly: int, d: int)
lyl13(b, y, p, py, d) :- par13(b, y, p, py), scroller(p, py), bdepth(p, py, d).
lyl13(b, y, lk, ly, d) :- par13(b, y, p, py), lyl12(p, py, lk, ly, d), not scroller(p, py).
view lyl14(b: str, y: int, lk: str, ly: int, d: int)
lyl14(b, y, p, py, d) :- par14(b, y, p, py), scroller(p, py), bdepth(p, py, d).
lyl14(b, y, lk, ly, d) :- par14(b, y, p, py), lyl13(p, py, lk, ly, d), not scroller(p, py).
view lyl15(b: str, y: int, lk: str, ly: int, d: int)
lyl15(b, y, p, py, d) :- par15(b, y, p, py), scroller(p, py), bdepth(p, py, d).
lyl15(b, y, lk, ly, d) :- par15(b, y, p, py), lyl14(p, py, lk, ly, d), not scroller(p, py).
view lyl16(b: str, y: int, lk: str, ly: int, d: int)
lyl16(b, y, p, py, d) :- par16(b, y, p, py), scroller(p, py), bdepth(p, py, d).
lyl16(b, y, lk, ly, d) :- par16(b, y, p, py), lyl15(p, py, lk, ly, d), not scroller(p, py).
view lyl17(b: str, y: int, lk: str, ly: int, d: int)
lyl17(b, y, p, py, d) :- par17(b, y, p, py), scroller(p, py), bdepth(p, py, d).
lyl17(b, y, lk, ly, d) :- par17(b, y, p, py), lyl16(p, py, lk, ly, d), not scroller(p, py).
view lyl18(b: str, y: int, lk: str, ly: int, d: int)
lyl18(b, y, p, py, d) :- par18(b, y, p, py), scroller(p, py), bdepth(p, py, d).
lyl18(b, y, lk, ly, d) :- par18(b, y, p, py), lyl17(p, py, lk, ly, d), not scroller(p, py).
view lyl19(b: str, y: int, lk: str, ly: int, d: int)
lyl19(b, y, p, py, d) :- par19(b, y, p, py), scroller(p, py), bdepth(p, py, d).
lyl19(b, y, lk, ly, d) :- par19(b, y, p, py), lyl18(p, py, lk, ly, d), not scroller(p, py).
view lyl20(b: str, y: int, lk: str, ly: int, d: int)
lyl20(b, y, p, py, d) :- par20(b, y, p, py), scroller(p, py), bdepth(p, py, d).
lyl20(b, y, lk, ly, d) :- par20(b, y, p, py), lyl19(p, py, lk, ly, d), not scroller(p, py).
view lyl21(b: str, y: int, lk: str, ly: int, d: int)
lyl21(b, y, p, py, d) :- par21(b, y, p, py), scroller(p, py), bdepth(p, py, d).
lyl21(b, y, lk, ly, d) :- par21(b, y, p, py), lyl20(p, py, lk, ly, d), not scroller(p, py).
view lyl22(b: str, y: int, lk: str, ly: int, d: int)
lyl22(b, y, p, py, d) :- par22(b, y, p, py), scroller(p, py), bdepth(p, py, d).
lyl22(b, y, lk, ly, d) :- par22(b, y, p, py), lyl21(p, py, lk, ly, d), not scroller(p, py).
view lyl23(b: str, y: int, lk: str, ly: int, d: int)
lyl23(b, y, p, py, d) :- par23(b, y, p, py), scroller(p, py), bdepth(p, py, d).
lyl23(b, y, lk, ly, d) :- par23(b, y, p, py), lyl22(p, py, lk, ly, d), not scroller(p, py).
view lyl(b: str, y: int, lk: str, ly: int, d: int)
lyl(b, y, lk, ly, d) :- lyl0(b, y, lk, ly, d).
lyl(b, y, lk, ly, d) :- lyl1(b, y, lk, ly, d).
lyl(b, y, lk, ly, d) :- lyl2(b, y, lk, ly, d).
lyl(b, y, lk, ly, d) :- lyl3(b, y, lk, ly, d).
lyl(b, y, lk, ly, d) :- lyl4(b, y, lk, ly, d).
lyl(b, y, lk, ly, d) :- lyl5(b, y, lk, ly, d).
lyl(b, y, lk, ly, d) :- lyl6(b, y, lk, ly, d).
lyl(b, y, lk, ly, d) :- lyl7(b, y, lk, ly, d).
lyl(b, y, lk, ly, d) :- lyl8(b, y, lk, ly, d).
lyl(b, y, lk, ly, d) :- lyl9(b, y, lk, ly, d).
lyl(b, y, lk, ly, d) :- lyl10(b, y, lk, ly, d).
lyl(b, y, lk, ly, d) :- lyl11(b, y, lk, ly, d).
lyl(b, y, lk, ly, d) :- lyl12(b, y, lk, ly, d).
lyl(b, y, lk, ly, d) :- lyl13(b, y, lk, ly, d).
lyl(b, y, lk, ly, d) :- lyl14(b, y, lk, ly, d).
lyl(b, y, lk, ly, d) :- lyl15(b, y, lk, ly, d).
lyl(b, y, lk, ly, d) :- lyl16(b, y, lk, ly, d).
lyl(b, y, lk, ly, d) :- lyl17(b, y, lk, ly, d).
lyl(b, y, lk, ly, d) :- lyl18(b, y, lk, ly, d).
lyl(b, y, lk, ly, d) :- lyl19(b, y, lk, ly, d).
lyl(b, y, lk, ly, d) :- lyl20(b, y, lk, ly, d).
lyl(b, y, lk, ly, d) :- lyl21(b, y, lk, ly, d).
lyl(b, y, lk, ly, d) :- lyl22(b, y, lk, ly, d).
lyl(b, y, lk, ly, d) :- lyl23(b, y, lk, ly, d).

// the clips of the boxes above it in its layer (and the window's, in the
// window's layer): within a scrolling box, its own clips start again
view cll0(b: str, y: int, x0: int, y0: int, x1: int, y1: int)
cll0(b, y, 0, 0, w, h) :- atd0(b, y), vp(w, h).
view cll1(b: str, y: int, x0: int, y0: int, x1: int, y1: int)
cll1(b, y, 0, 0, far(), far()) :- par1(b, y, p, py), scroller(p, py).
cll1(b, y, max2(a0, c0), max2(a1, c1), min2(a2, c2), min2(a3, c3)) :- par1(b, y, p, py), cll0(p, py, a0, a1, a2, a3), not scroller(p, py), clipper(p, py, c0, c1, c2, c3).
cll1(b, y, a0, a1, a2, a3) :- par1(b, y, p, py), cll0(p, py, a0, a1, a2, a3), not scroller(p, py), not clipper(p, py, _, _, _, _).
view cll2(b: str, y: int, x0: int, y0: int, x1: int, y1: int)
cll2(b, y, 0, 0, far(), far()) :- par2(b, y, p, py), scroller(p, py).
cll2(b, y, max2(a0, c0), max2(a1, c1), min2(a2, c2), min2(a3, c3)) :- par2(b, y, p, py), cll1(p, py, a0, a1, a2, a3), not scroller(p, py), clipper(p, py, c0, c1, c2, c3).
cll2(b, y, a0, a1, a2, a3) :- par2(b, y, p, py), cll1(p, py, a0, a1, a2, a3), not scroller(p, py), not clipper(p, py, _, _, _, _).
view cll3(b: str, y: int, x0: int, y0: int, x1: int, y1: int)
cll3(b, y, 0, 0, far(), far()) :- par3(b, y, p, py), scroller(p, py).
cll3(b, y, max2(a0, c0), max2(a1, c1), min2(a2, c2), min2(a3, c3)) :- par3(b, y, p, py), cll2(p, py, a0, a1, a2, a3), not scroller(p, py), clipper(p, py, c0, c1, c2, c3).
cll3(b, y, a0, a1, a2, a3) :- par3(b, y, p, py), cll2(p, py, a0, a1, a2, a3), not scroller(p, py), not clipper(p, py, _, _, _, _).
view cll4(b: str, y: int, x0: int, y0: int, x1: int, y1: int)
cll4(b, y, 0, 0, far(), far()) :- par4(b, y, p, py), scroller(p, py).
cll4(b, y, max2(a0, c0), max2(a1, c1), min2(a2, c2), min2(a3, c3)) :- par4(b, y, p, py), cll3(p, py, a0, a1, a2, a3), not scroller(p, py), clipper(p, py, c0, c1, c2, c3).
cll4(b, y, a0, a1, a2, a3) :- par4(b, y, p, py), cll3(p, py, a0, a1, a2, a3), not scroller(p, py), not clipper(p, py, _, _, _, _).
view cll5(b: str, y: int, x0: int, y0: int, x1: int, y1: int)
cll5(b, y, 0, 0, far(), far()) :- par5(b, y, p, py), scroller(p, py).
cll5(b, y, max2(a0, c0), max2(a1, c1), min2(a2, c2), min2(a3, c3)) :- par5(b, y, p, py), cll4(p, py, a0, a1, a2, a3), not scroller(p, py), clipper(p, py, c0, c1, c2, c3).
cll5(b, y, a0, a1, a2, a3) :- par5(b, y, p, py), cll4(p, py, a0, a1, a2, a3), not scroller(p, py), not clipper(p, py, _, _, _, _).
view cll6(b: str, y: int, x0: int, y0: int, x1: int, y1: int)
cll6(b, y, 0, 0, far(), far()) :- par6(b, y, p, py), scroller(p, py).
cll6(b, y, max2(a0, c0), max2(a1, c1), min2(a2, c2), min2(a3, c3)) :- par6(b, y, p, py), cll5(p, py, a0, a1, a2, a3), not scroller(p, py), clipper(p, py, c0, c1, c2, c3).
cll6(b, y, a0, a1, a2, a3) :- par6(b, y, p, py), cll5(p, py, a0, a1, a2, a3), not scroller(p, py), not clipper(p, py, _, _, _, _).
view cll7(b: str, y: int, x0: int, y0: int, x1: int, y1: int)
cll7(b, y, 0, 0, far(), far()) :- par7(b, y, p, py), scroller(p, py).
cll7(b, y, max2(a0, c0), max2(a1, c1), min2(a2, c2), min2(a3, c3)) :- par7(b, y, p, py), cll6(p, py, a0, a1, a2, a3), not scroller(p, py), clipper(p, py, c0, c1, c2, c3).
cll7(b, y, a0, a1, a2, a3) :- par7(b, y, p, py), cll6(p, py, a0, a1, a2, a3), not scroller(p, py), not clipper(p, py, _, _, _, _).
view cll8(b: str, y: int, x0: int, y0: int, x1: int, y1: int)
cll8(b, y, 0, 0, far(), far()) :- par8(b, y, p, py), scroller(p, py).
cll8(b, y, max2(a0, c0), max2(a1, c1), min2(a2, c2), min2(a3, c3)) :- par8(b, y, p, py), cll7(p, py, a0, a1, a2, a3), not scroller(p, py), clipper(p, py, c0, c1, c2, c3).
cll8(b, y, a0, a1, a2, a3) :- par8(b, y, p, py), cll7(p, py, a0, a1, a2, a3), not scroller(p, py), not clipper(p, py, _, _, _, _).
view cll9(b: str, y: int, x0: int, y0: int, x1: int, y1: int)
cll9(b, y, 0, 0, far(), far()) :- par9(b, y, p, py), scroller(p, py).
cll9(b, y, max2(a0, c0), max2(a1, c1), min2(a2, c2), min2(a3, c3)) :- par9(b, y, p, py), cll8(p, py, a0, a1, a2, a3), not scroller(p, py), clipper(p, py, c0, c1, c2, c3).
cll9(b, y, a0, a1, a2, a3) :- par9(b, y, p, py), cll8(p, py, a0, a1, a2, a3), not scroller(p, py), not clipper(p, py, _, _, _, _).
view cll10(b: str, y: int, x0: int, y0: int, x1: int, y1: int)
cll10(b, y, 0, 0, far(), far()) :- par10(b, y, p, py), scroller(p, py).
cll10(b, y, max2(a0, c0), max2(a1, c1), min2(a2, c2), min2(a3, c3)) :- par10(b, y, p, py), cll9(p, py, a0, a1, a2, a3), not scroller(p, py), clipper(p, py, c0, c1, c2, c3).
cll10(b, y, a0, a1, a2, a3) :- par10(b, y, p, py), cll9(p, py, a0, a1, a2, a3), not scroller(p, py), not clipper(p, py, _, _, _, _).
view cll11(b: str, y: int, x0: int, y0: int, x1: int, y1: int)
cll11(b, y, 0, 0, far(), far()) :- par11(b, y, p, py), scroller(p, py).
cll11(b, y, max2(a0, c0), max2(a1, c1), min2(a2, c2), min2(a3, c3)) :- par11(b, y, p, py), cll10(p, py, a0, a1, a2, a3), not scroller(p, py), clipper(p, py, c0, c1, c2, c3).
cll11(b, y, a0, a1, a2, a3) :- par11(b, y, p, py), cll10(p, py, a0, a1, a2, a3), not scroller(p, py), not clipper(p, py, _, _, _, _).
view cll12(b: str, y: int, x0: int, y0: int, x1: int, y1: int)
cll12(b, y, 0, 0, far(), far()) :- par12(b, y, p, py), scroller(p, py).
cll12(b, y, max2(a0, c0), max2(a1, c1), min2(a2, c2), min2(a3, c3)) :- par12(b, y, p, py), cll11(p, py, a0, a1, a2, a3), not scroller(p, py), clipper(p, py, c0, c1, c2, c3).
cll12(b, y, a0, a1, a2, a3) :- par12(b, y, p, py), cll11(p, py, a0, a1, a2, a3), not scroller(p, py), not clipper(p, py, _, _, _, _).
view cll13(b: str, y: int, x0: int, y0: int, x1: int, y1: int)
cll13(b, y, 0, 0, far(), far()) :- par13(b, y, p, py), scroller(p, py).
cll13(b, y, max2(a0, c0), max2(a1, c1), min2(a2, c2), min2(a3, c3)) :- par13(b, y, p, py), cll12(p, py, a0, a1, a2, a3), not scroller(p, py), clipper(p, py, c0, c1, c2, c3).
cll13(b, y, a0, a1, a2, a3) :- par13(b, y, p, py), cll12(p, py, a0, a1, a2, a3), not scroller(p, py), not clipper(p, py, _, _, _, _).
view cll14(b: str, y: int, x0: int, y0: int, x1: int, y1: int)
cll14(b, y, 0, 0, far(), far()) :- par14(b, y, p, py), scroller(p, py).
cll14(b, y, max2(a0, c0), max2(a1, c1), min2(a2, c2), min2(a3, c3)) :- par14(b, y, p, py), cll13(p, py, a0, a1, a2, a3), not scroller(p, py), clipper(p, py, c0, c1, c2, c3).
cll14(b, y, a0, a1, a2, a3) :- par14(b, y, p, py), cll13(p, py, a0, a1, a2, a3), not scroller(p, py), not clipper(p, py, _, _, _, _).
view cll15(b: str, y: int, x0: int, y0: int, x1: int, y1: int)
cll15(b, y, 0, 0, far(), far()) :- par15(b, y, p, py), scroller(p, py).
cll15(b, y, max2(a0, c0), max2(a1, c1), min2(a2, c2), min2(a3, c3)) :- par15(b, y, p, py), cll14(p, py, a0, a1, a2, a3), not scroller(p, py), clipper(p, py, c0, c1, c2, c3).
cll15(b, y, a0, a1, a2, a3) :- par15(b, y, p, py), cll14(p, py, a0, a1, a2, a3), not scroller(p, py), not clipper(p, py, _, _, _, _).
view cll16(b: str, y: int, x0: int, y0: int, x1: int, y1: int)
cll16(b, y, 0, 0, far(), far()) :- par16(b, y, p, py), scroller(p, py).
cll16(b, y, max2(a0, c0), max2(a1, c1), min2(a2, c2), min2(a3, c3)) :- par16(b, y, p, py), cll15(p, py, a0, a1, a2, a3), not scroller(p, py), clipper(p, py, c0, c1, c2, c3).
cll16(b, y, a0, a1, a2, a3) :- par16(b, y, p, py), cll15(p, py, a0, a1, a2, a3), not scroller(p, py), not clipper(p, py, _, _, _, _).
view cll17(b: str, y: int, x0: int, y0: int, x1: int, y1: int)
cll17(b, y, 0, 0, far(), far()) :- par17(b, y, p, py), scroller(p, py).
cll17(b, y, max2(a0, c0), max2(a1, c1), min2(a2, c2), min2(a3, c3)) :- par17(b, y, p, py), cll16(p, py, a0, a1, a2, a3), not scroller(p, py), clipper(p, py, c0, c1, c2, c3).
cll17(b, y, a0, a1, a2, a3) :- par17(b, y, p, py), cll16(p, py, a0, a1, a2, a3), not scroller(p, py), not clipper(p, py, _, _, _, _).
view cll18(b: str, y: int, x0: int, y0: int, x1: int, y1: int)
cll18(b, y, 0, 0, far(), far()) :- par18(b, y, p, py), scroller(p, py).
cll18(b, y, max2(a0, c0), max2(a1, c1), min2(a2, c2), min2(a3, c3)) :- par18(b, y, p, py), cll17(p, py, a0, a1, a2, a3), not scroller(p, py), clipper(p, py, c0, c1, c2, c3).
cll18(b, y, a0, a1, a2, a3) :- par18(b, y, p, py), cll17(p, py, a0, a1, a2, a3), not scroller(p, py), not clipper(p, py, _, _, _, _).
view cll19(b: str, y: int, x0: int, y0: int, x1: int, y1: int)
cll19(b, y, 0, 0, far(), far()) :- par19(b, y, p, py), scroller(p, py).
cll19(b, y, max2(a0, c0), max2(a1, c1), min2(a2, c2), min2(a3, c3)) :- par19(b, y, p, py), cll18(p, py, a0, a1, a2, a3), not scroller(p, py), clipper(p, py, c0, c1, c2, c3).
cll19(b, y, a0, a1, a2, a3) :- par19(b, y, p, py), cll18(p, py, a0, a1, a2, a3), not scroller(p, py), not clipper(p, py, _, _, _, _).
view cll20(b: str, y: int, x0: int, y0: int, x1: int, y1: int)
cll20(b, y, 0, 0, far(), far()) :- par20(b, y, p, py), scroller(p, py).
cll20(b, y, max2(a0, c0), max2(a1, c1), min2(a2, c2), min2(a3, c3)) :- par20(b, y, p, py), cll19(p, py, a0, a1, a2, a3), not scroller(p, py), clipper(p, py, c0, c1, c2, c3).
cll20(b, y, a0, a1, a2, a3) :- par20(b, y, p, py), cll19(p, py, a0, a1, a2, a3), not scroller(p, py), not clipper(p, py, _, _, _, _).
view cll21(b: str, y: int, x0: int, y0: int, x1: int, y1: int)
cll21(b, y, 0, 0, far(), far()) :- par21(b, y, p, py), scroller(p, py).
cll21(b, y, max2(a0, c0), max2(a1, c1), min2(a2, c2), min2(a3, c3)) :- par21(b, y, p, py), cll20(p, py, a0, a1, a2, a3), not scroller(p, py), clipper(p, py, c0, c1, c2, c3).
cll21(b, y, a0, a1, a2, a3) :- par21(b, y, p, py), cll20(p, py, a0, a1, a2, a3), not scroller(p, py), not clipper(p, py, _, _, _, _).
view cll22(b: str, y: int, x0: int, y0: int, x1: int, y1: int)
cll22(b, y, 0, 0, far(), far()) :- par22(b, y, p, py), scroller(p, py).
cll22(b, y, max2(a0, c0), max2(a1, c1), min2(a2, c2), min2(a3, c3)) :- par22(b, y, p, py), cll21(p, py, a0, a1, a2, a3), not scroller(p, py), clipper(p, py, c0, c1, c2, c3).
cll22(b, y, a0, a1, a2, a3) :- par22(b, y, p, py), cll21(p, py, a0, a1, a2, a3), not scroller(p, py), not clipper(p, py, _, _, _, _).
view cll23(b: str, y: int, x0: int, y0: int, x1: int, y1: int)
cll23(b, y, 0, 0, far(), far()) :- par23(b, y, p, py), scroller(p, py).
cll23(b, y, max2(a0, c0), max2(a1, c1), min2(a2, c2), min2(a3, c3)) :- par23(b, y, p, py), cll22(p, py, a0, a1, a2, a3), not scroller(p, py), clipper(p, py, c0, c1, c2, c3).
cll23(b, y, a0, a1, a2, a3) :- par23(b, y, p, py), cll22(p, py, a0, a1, a2, a3), not scroller(p, py), not clipper(p, py, _, _, _, _).
view cll(b: str, y: int, x0: int, y0: int, x1: int, y1: int)
cll(b, y, x0, y0, x1, y1) :- cll0(b, y, x0, y0, x1, y1).
cll(b, y, x0, y0, x1, y1) :- cll1(b, y, x0, y0, x1, y1).
cll(b, y, x0, y0, x1, y1) :- cll2(b, y, x0, y0, x1, y1).
cll(b, y, x0, y0, x1, y1) :- cll3(b, y, x0, y0, x1, y1).
cll(b, y, x0, y0, x1, y1) :- cll4(b, y, x0, y0, x1, y1).
cll(b, y, x0, y0, x1, y1) :- cll5(b, y, x0, y0, x1, y1).
cll(b, y, x0, y0, x1, y1) :- cll6(b, y, x0, y0, x1, y1).
cll(b, y, x0, y0, x1, y1) :- cll7(b, y, x0, y0, x1, y1).
cll(b, y, x0, y0, x1, y1) :- cll8(b, y, x0, y0, x1, y1).
cll(b, y, x0, y0, x1, y1) :- cll9(b, y, x0, y0, x1, y1).
cll(b, y, x0, y0, x1, y1) :- cll10(b, y, x0, y0, x1, y1).
cll(b, y, x0, y0, x1, y1) :- cll11(b, y, x0, y0, x1, y1).
cll(b, y, x0, y0, x1, y1) :- cll12(b, y, x0, y0, x1, y1).
cll(b, y, x0, y0, x1, y1) :- cll13(b, y, x0, y0, x1, y1).
cll(b, y, x0, y0, x1, y1) :- cll14(b, y, x0, y0, x1, y1).
cll(b, y, x0, y0, x1, y1) :- cll15(b, y, x0, y0, x1, y1).
cll(b, y, x0, y0, x1, y1) :- cll16(b, y, x0, y0, x1, y1).
cll(b, y, x0, y0, x1, y1) :- cll17(b, y, x0, y0, x1, y1).
cll(b, y, x0, y0, x1, y1) :- cll18(b, y, x0, y0, x1, y1).
cll(b, y, x0, y0, x1, y1) :- cll19(b, y, x0, y0, x1, y1).
cll(b, y, x0, y0, x1, y1) :- cll20(b, y, x0, y0, x1, y1).
cll(b, y, x0, y0, x1, y1) :- cll21(b, y, x0, y0, x1, y1).
cll(b, y, x0, y0, x1, y1) :- cll22(b, y, x0, y0, x1, y1).
cll(b, y, x0, y0, x1, y1) :- cll23(b, y, x0, y0, x1, y1).

// the elements by their depth in the app's tree (0: the app div's children),
// to 32 steps below them, and each one's ancestors there (the parent's, and
// the parent): the elements whose parents lead to the root, their
// ancestors, their depth (below the shell's three)
view erl0(k: str, y: int)
erl0(k, y) :- pn(k, y, "root", _, _, _).
view erl1(k: str, y: int)
erl1(k, y) :- pn(k, y, p, py, _, _), p != "root", erl0(p, py).
view ancl1(k: str, y: int, a: str, ay: int)
ancl1(k, y, p, py) :- erl1(k, y), pn(k, y, p, py, _, _).
view erl2(k: str, y: int)
erl2(k, y) :- pn(k, y, p, py, _, _), p != "root", erl1(p, py).
view ancl2(k: str, y: int, a: str, ay: int)
ancl2(k, y, p, py) :- erl2(k, y), pn(k, y, p, py, _, _).
ancl2(k, y, a, ay) :- erl2(k, y), pn(k, y, p, py, _, _), ancl1(p, py, a, ay).
view erl3(k: str, y: int)
erl3(k, y) :- pn(k, y, p, py, _, _), p != "root", erl2(p, py).
view ancl3(k: str, y: int, a: str, ay: int)
ancl3(k, y, p, py) :- erl3(k, y), pn(k, y, p, py, _, _).
ancl3(k, y, a, ay) :- erl3(k, y), pn(k, y, p, py, _, _), ancl2(p, py, a, ay).
view erl4(k: str, y: int)
erl4(k, y) :- pn(k, y, p, py, _, _), p != "root", erl3(p, py).
view ancl4(k: str, y: int, a: str, ay: int)
ancl4(k, y, p, py) :- erl4(k, y), pn(k, y, p, py, _, _).
ancl4(k, y, a, ay) :- erl4(k, y), pn(k, y, p, py, _, _), ancl3(p, py, a, ay).
view erl5(k: str, y: int)
erl5(k, y) :- pn(k, y, p, py, _, _), p != "root", erl4(p, py).
view ancl5(k: str, y: int, a: str, ay: int)
ancl5(k, y, p, py) :- erl5(k, y), pn(k, y, p, py, _, _).
ancl5(k, y, a, ay) :- erl5(k, y), pn(k, y, p, py, _, _), ancl4(p, py, a, ay).
view erl6(k: str, y: int)
erl6(k, y) :- pn(k, y, p, py, _, _), p != "root", erl5(p, py).
view ancl6(k: str, y: int, a: str, ay: int)
ancl6(k, y, p, py) :- erl6(k, y), pn(k, y, p, py, _, _).
ancl6(k, y, a, ay) :- erl6(k, y), pn(k, y, p, py, _, _), ancl5(p, py, a, ay).
view erl7(k: str, y: int)
erl7(k, y) :- pn(k, y, p, py, _, _), p != "root", erl6(p, py).
view ancl7(k: str, y: int, a: str, ay: int)
ancl7(k, y, p, py) :- erl7(k, y), pn(k, y, p, py, _, _).
ancl7(k, y, a, ay) :- erl7(k, y), pn(k, y, p, py, _, _), ancl6(p, py, a, ay).
view erl8(k: str, y: int)
erl8(k, y) :- pn(k, y, p, py, _, _), p != "root", erl7(p, py).
view ancl8(k: str, y: int, a: str, ay: int)
ancl8(k, y, p, py) :- erl8(k, y), pn(k, y, p, py, _, _).
ancl8(k, y, a, ay) :- erl8(k, y), pn(k, y, p, py, _, _), ancl7(p, py, a, ay).
view erl9(k: str, y: int)
erl9(k, y) :- pn(k, y, p, py, _, _), p != "root", erl8(p, py).
view ancl9(k: str, y: int, a: str, ay: int)
ancl9(k, y, p, py) :- erl9(k, y), pn(k, y, p, py, _, _).
ancl9(k, y, a, ay) :- erl9(k, y), pn(k, y, p, py, _, _), ancl8(p, py, a, ay).
view erl10(k: str, y: int)
erl10(k, y) :- pn(k, y, p, py, _, _), p != "root", erl9(p, py).
view ancl10(k: str, y: int, a: str, ay: int)
ancl10(k, y, p, py) :- erl10(k, y), pn(k, y, p, py, _, _).
ancl10(k, y, a, ay) :- erl10(k, y), pn(k, y, p, py, _, _), ancl9(p, py, a, ay).
view erl11(k: str, y: int)
erl11(k, y) :- pn(k, y, p, py, _, _), p != "root", erl10(p, py).
view ancl11(k: str, y: int, a: str, ay: int)
ancl11(k, y, p, py) :- erl11(k, y), pn(k, y, p, py, _, _).
ancl11(k, y, a, ay) :- erl11(k, y), pn(k, y, p, py, _, _), ancl10(p, py, a, ay).
view erl12(k: str, y: int)
erl12(k, y) :- pn(k, y, p, py, _, _), p != "root", erl11(p, py).
view ancl12(k: str, y: int, a: str, ay: int)
ancl12(k, y, p, py) :- erl12(k, y), pn(k, y, p, py, _, _).
ancl12(k, y, a, ay) :- erl12(k, y), pn(k, y, p, py, _, _), ancl11(p, py, a, ay).
view erl13(k: str, y: int)
erl13(k, y) :- pn(k, y, p, py, _, _), p != "root", erl12(p, py).
view ancl13(k: str, y: int, a: str, ay: int)
ancl13(k, y, p, py) :- erl13(k, y), pn(k, y, p, py, _, _).
ancl13(k, y, a, ay) :- erl13(k, y), pn(k, y, p, py, _, _), ancl12(p, py, a, ay).
view erl14(k: str, y: int)
erl14(k, y) :- pn(k, y, p, py, _, _), p != "root", erl13(p, py).
view ancl14(k: str, y: int, a: str, ay: int)
ancl14(k, y, p, py) :- erl14(k, y), pn(k, y, p, py, _, _).
ancl14(k, y, a, ay) :- erl14(k, y), pn(k, y, p, py, _, _), ancl13(p, py, a, ay).
view erl15(k: str, y: int)
erl15(k, y) :- pn(k, y, p, py, _, _), p != "root", erl14(p, py).
view ancl15(k: str, y: int, a: str, ay: int)
ancl15(k, y, p, py) :- erl15(k, y), pn(k, y, p, py, _, _).
ancl15(k, y, a, ay) :- erl15(k, y), pn(k, y, p, py, _, _), ancl14(p, py, a, ay).
view erl16(k: str, y: int)
erl16(k, y) :- pn(k, y, p, py, _, _), p != "root", erl15(p, py).
view ancl16(k: str, y: int, a: str, ay: int)
ancl16(k, y, p, py) :- erl16(k, y), pn(k, y, p, py, _, _).
ancl16(k, y, a, ay) :- erl16(k, y), pn(k, y, p, py, _, _), ancl15(p, py, a, ay).
view erl17(k: str, y: int)
erl17(k, y) :- pn(k, y, p, py, _, _), p != "root", erl16(p, py).
view ancl17(k: str, y: int, a: str, ay: int)
ancl17(k, y, p, py) :- erl17(k, y), pn(k, y, p, py, _, _).
ancl17(k, y, a, ay) :- erl17(k, y), pn(k, y, p, py, _, _), ancl16(p, py, a, ay).
view erl18(k: str, y: int)
erl18(k, y) :- pn(k, y, p, py, _, _), p != "root", erl17(p, py).
view ancl18(k: str, y: int, a: str, ay: int)
ancl18(k, y, p, py) :- erl18(k, y), pn(k, y, p, py, _, _).
ancl18(k, y, a, ay) :- erl18(k, y), pn(k, y, p, py, _, _), ancl17(p, py, a, ay).
view erl19(k: str, y: int)
erl19(k, y) :- pn(k, y, p, py, _, _), p != "root", erl18(p, py).
view ancl19(k: str, y: int, a: str, ay: int)
ancl19(k, y, p, py) :- erl19(k, y), pn(k, y, p, py, _, _).
ancl19(k, y, a, ay) :- erl19(k, y), pn(k, y, p, py, _, _), ancl18(p, py, a, ay).
view erl20(k: str, y: int)
erl20(k, y) :- pn(k, y, p, py, _, _), p != "root", erl19(p, py).
view ancl20(k: str, y: int, a: str, ay: int)
ancl20(k, y, p, py) :- erl20(k, y), pn(k, y, p, py, _, _).
ancl20(k, y, a, ay) :- erl20(k, y), pn(k, y, p, py, _, _), ancl19(p, py, a, ay).
view erl21(k: str, y: int)
erl21(k, y) :- pn(k, y, p, py, _, _), p != "root", erl20(p, py).
view ancl21(k: str, y: int, a: str, ay: int)
ancl21(k, y, p, py) :- erl21(k, y), pn(k, y, p, py, _, _).
ancl21(k, y, a, ay) :- erl21(k, y), pn(k, y, p, py, _, _), ancl20(p, py, a, ay).
view erl22(k: str, y: int)
erl22(k, y) :- pn(k, y, p, py, _, _), p != "root", erl21(p, py).
view ancl22(k: str, y: int, a: str, ay: int)
ancl22(k, y, p, py) :- erl22(k, y), pn(k, y, p, py, _, _).
ancl22(k, y, a, ay) :- erl22(k, y), pn(k, y, p, py, _, _), ancl21(p, py, a, ay).
view erl23(k: str, y: int)
erl23(k, y) :- pn(k, y, p, py, _, _), p != "root", erl22(p, py).
view ancl23(k: str, y: int, a: str, ay: int)
ancl23(k, y, p, py) :- erl23(k, y), pn(k, y, p, py, _, _).
ancl23(k, y, a, ay) :- erl23(k, y), pn(k, y, p, py, _, _), ancl22(p, py, a, ay).
view erl24(k: str, y: int)
erl24(k, y) :- pn(k, y, p, py, _, _), p != "root", erl23(p, py).
view ancl24(k: str, y: int, a: str, ay: int)
ancl24(k, y, p, py) :- erl24(k, y), pn(k, y, p, py, _, _).
ancl24(k, y, a, ay) :- erl24(k, y), pn(k, y, p, py, _, _), ancl23(p, py, a, ay).
view erl25(k: str, y: int)
erl25(k, y) :- pn(k, y, p, py, _, _), p != "root", erl24(p, py).
view ancl25(k: str, y: int, a: str, ay: int)
ancl25(k, y, p, py) :- erl25(k, y), pn(k, y, p, py, _, _).
ancl25(k, y, a, ay) :- erl25(k, y), pn(k, y, p, py, _, _), ancl24(p, py, a, ay).
view erl26(k: str, y: int)
erl26(k, y) :- pn(k, y, p, py, _, _), p != "root", erl25(p, py).
view ancl26(k: str, y: int, a: str, ay: int)
ancl26(k, y, p, py) :- erl26(k, y), pn(k, y, p, py, _, _).
ancl26(k, y, a, ay) :- erl26(k, y), pn(k, y, p, py, _, _), ancl25(p, py, a, ay).
view erl27(k: str, y: int)
erl27(k, y) :- pn(k, y, p, py, _, _), p != "root", erl26(p, py).
view ancl27(k: str, y: int, a: str, ay: int)
ancl27(k, y, p, py) :- erl27(k, y), pn(k, y, p, py, _, _).
ancl27(k, y, a, ay) :- erl27(k, y), pn(k, y, p, py, _, _), ancl26(p, py, a, ay).
view erl28(k: str, y: int)
erl28(k, y) :- pn(k, y, p, py, _, _), p != "root", erl27(p, py).
view ancl28(k: str, y: int, a: str, ay: int)
ancl28(k, y, p, py) :- erl28(k, y), pn(k, y, p, py, _, _).
ancl28(k, y, a, ay) :- erl28(k, y), pn(k, y, p, py, _, _), ancl27(p, py, a, ay).
view erl29(k: str, y: int)
erl29(k, y) :- pn(k, y, p, py, _, _), p != "root", erl28(p, py).
view ancl29(k: str, y: int, a: str, ay: int)
ancl29(k, y, p, py) :- erl29(k, y), pn(k, y, p, py, _, _).
ancl29(k, y, a, ay) :- erl29(k, y), pn(k, y, p, py, _, _), ancl28(p, py, a, ay).
view erl30(k: str, y: int)
erl30(k, y) :- pn(k, y, p, py, _, _), p != "root", erl29(p, py).
view ancl30(k: str, y: int, a: str, ay: int)
ancl30(k, y, p, py) :- erl30(k, y), pn(k, y, p, py, _, _).
ancl30(k, y, a, ay) :- erl30(k, y), pn(k, y, p, py, _, _), ancl29(p, py, a, ay).
view erl31(k: str, y: int)
erl31(k, y) :- pn(k, y, p, py, _, _), p != "root", erl30(p, py).
view ancl31(k: str, y: int, a: str, ay: int)
ancl31(k, y, p, py) :- erl31(k, y), pn(k, y, p, py, _, _).
ancl31(k, y, a, ay) :- erl31(k, y), pn(k, y, p, py, _, _), ancl30(p, py, a, ay).
view erl32(k: str, y: int)
erl32(k, y) :- pn(k, y, p, py, _, _), p != "root", erl31(p, py).
view ancl32(k: str, y: int, a: str, ay: int)
ancl32(k, y, p, py) :- erl32(k, y), pn(k, y, p, py, _, _).
ancl32(k, y, a, ay) :- erl32(k, y), pn(k, y, p, py, _, _), ancl31(p, py, a, ay).
reach(k, y) :- erl0(k, y).
reach(k, y) :- erl1(k, y).
reach(k, y) :- erl2(k, y).
reach(k, y) :- erl3(k, y).
reach(k, y) :- erl4(k, y).
reach(k, y) :- erl5(k, y).
reach(k, y) :- erl6(k, y).
reach(k, y) :- erl7(k, y).
reach(k, y) :- erl8(k, y).
reach(k, y) :- erl9(k, y).
reach(k, y) :- erl10(k, y).
reach(k, y) :- erl11(k, y).
reach(k, y) :- erl12(k, y).
reach(k, y) :- erl13(k, y).
reach(k, y) :- erl14(k, y).
reach(k, y) :- erl15(k, y).
reach(k, y) :- erl16(k, y).
reach(k, y) :- erl17(k, y).
reach(k, y) :- erl18(k, y).
reach(k, y) :- erl19(k, y).
reach(k, y) :- erl20(k, y).
reach(k, y) :- erl21(k, y).
reach(k, y) :- erl22(k, y).
reach(k, y) :- erl23(k, y).
reach(k, y) :- erl24(k, y).
reach(k, y) :- erl25(k, y).
reach(k, y) :- erl26(k, y).
reach(k, y) :- erl27(k, y).
reach(k, y) :- erl28(k, y).
reach(k, y) :- erl29(k, y).
reach(k, y) :- erl30(k, y).
reach(k, y) :- erl31(k, y).
reach(k, y) :- erl32(k, y).
anc(k, y, a, ay) :- ancl1(k, y, a, ay).
anc(k, y, a, ay) :- ancl2(k, y, a, ay).
anc(k, y, a, ay) :- ancl3(k, y, a, ay).
anc(k, y, a, ay) :- ancl4(k, y, a, ay).
anc(k, y, a, ay) :- ancl5(k, y, a, ay).
anc(k, y, a, ay) :- ancl6(k, y, a, ay).
anc(k, y, a, ay) :- ancl7(k, y, a, ay).
anc(k, y, a, ay) :- ancl8(k, y, a, ay).
anc(k, y, a, ay) :- ancl9(k, y, a, ay).
anc(k, y, a, ay) :- ancl10(k, y, a, ay).
anc(k, y, a, ay) :- ancl11(k, y, a, ay).
anc(k, y, a, ay) :- ancl12(k, y, a, ay).
anc(k, y, a, ay) :- ancl13(k, y, a, ay).
anc(k, y, a, ay) :- ancl14(k, y, a, ay).
anc(k, y, a, ay) :- ancl15(k, y, a, ay).
anc(k, y, a, ay) :- ancl16(k, y, a, ay).
anc(k, y, a, ay) :- ancl17(k, y, a, ay).
anc(k, y, a, ay) :- ancl18(k, y, a, ay).
anc(k, y, a, ay) :- ancl19(k, y, a, ay).
anc(k, y, a, ay) :- ancl20(k, y, a, ay).
anc(k, y, a, ay) :- ancl21(k, y, a, ay).
anc(k, y, a, ay) :- ancl22(k, y, a, ay).
anc(k, y, a, ay) :- ancl23(k, y, a, ay).
anc(k, y, a, ay) :- ancl24(k, y, a, ay).
anc(k, y, a, ay) :- ancl25(k, y, a, ay).
anc(k, y, a, ay) :- ancl26(k, y, a, ay).
anc(k, y, a, ay) :- ancl27(k, y, a, ay).
anc(k, y, a, ay) :- ancl28(k, y, a, ay).
anc(k, y, a, ay) :- ancl29(k, y, a, ay).
anc(k, y, a, ay) :- ancl30(k, y, a, ay).
anc(k, y, a, ay) :- ancl31(k, y, a, ay).
anc(k, y, a, ay) :- ancl32(k, y, a, ay).
depth(k, y, 3) :- erl0(k, y).
depth(k, y, 4) :- erl1(k, y).
depth(k, y, 5) :- erl2(k, y).
depth(k, y, 6) :- erl3(k, y).
depth(k, y, 7) :- erl4(k, y).
depth(k, y, 8) :- erl5(k, y).
depth(k, y, 9) :- erl6(k, y).
depth(k, y, 10) :- erl7(k, y).
depth(k, y, 11) :- erl8(k, y).
depth(k, y, 12) :- erl9(k, y).
depth(k, y, 13) :- erl10(k, y).
depth(k, y, 14) :- erl11(k, y).
depth(k, y, 15) :- erl12(k, y).
depth(k, y, 16) :- erl13(k, y).
depth(k, y, 17) :- erl14(k, y).
depth(k, y, 18) :- erl15(k, y).
depth(k, y, 19) :- erl16(k, y).
depth(k, y, 20) :- erl17(k, y).
depth(k, y, 21) :- erl18(k, y).
depth(k, y, 22) :- erl19(k, y).
depth(k, y, 23) :- erl20(k, y).
depth(k, y, 24) :- erl21(k, y).
depth(k, y, 25) :- erl22(k, y).
depth(k, y, 26) :- erl23(k, y).
depth(k, y, 27) :- erl24(k, y).
depth(k, y, 28) :- erl25(k, y).
depth(k, y, 29) :- erl26(k, y).
depth(k, y, 30) :- erl27(k, y).
depth(k, y, 31) :- erl28(k, y).
depth(k, y, 32) :- erl29(k, y).
depth(k, y, 33) :- erl30(k, y).
depth(k, y, 34) :- erl31(k, y).
depth(k, y, 35) :- erl32(k, y).

// document order: each box's path of keys from the root, the deepest first
view bcl0(b: str, y: int, l: str)
bcl0(b, y, okey(key)) :- atd0(b, y), bkey(b, y, key).
view bcl1(b: str, y: int, l: str)
bcl1(b, y, k ++ okey(key)) :- par1(b, y, p, py), bcl0(p, py, k), bkey(b, y, key).
view bcl2(b: str, y: int, l: str)
bcl2(b, y, k ++ okey(key)) :- par2(b, y, p, py), bcl1(p, py, k), bkey(b, y, key).
view bcl3(b: str, y: int, l: str)
bcl3(b, y, k ++ okey(key)) :- par3(b, y, p, py), bcl2(p, py, k), bkey(b, y, key).
view bcl4(b: str, y: int, l: str)
bcl4(b, y, k ++ okey(key)) :- par4(b, y, p, py), bcl3(p, py, k), bkey(b, y, key).
view bcl5(b: str, y: int, l: str)
bcl5(b, y, k ++ okey(key)) :- par5(b, y, p, py), bcl4(p, py, k), bkey(b, y, key).
view bcl6(b: str, y: int, l: str)
bcl6(b, y, k ++ okey(key)) :- par6(b, y, p, py), bcl5(p, py, k), bkey(b, y, key).
view bcl7(b: str, y: int, l: str)
bcl7(b, y, k ++ okey(key)) :- par7(b, y, p, py), bcl6(p, py, k), bkey(b, y, key).
view bcl8(b: str, y: int, l: str)
bcl8(b, y, k ++ okey(key)) :- par8(b, y, p, py), bcl7(p, py, k), bkey(b, y, key).
view bcl9(b: str, y: int, l: str)
bcl9(b, y, k ++ okey(key)) :- par9(b, y, p, py), bcl8(p, py, k), bkey(b, y, key).
view bcl10(b: str, y: int, l: str)
bcl10(b, y, k ++ okey(key)) :- par10(b, y, p, py), bcl9(p, py, k), bkey(b, y, key).
view bcl11(b: str, y: int, l: str)
bcl11(b, y, k ++ okey(key)) :- par11(b, y, p, py), bcl10(p, py, k), bkey(b, y, key).
view bcl12(b: str, y: int, l: str)
bcl12(b, y, k ++ okey(key)) :- par12(b, y, p, py), bcl11(p, py, k), bkey(b, y, key).
view bcl13(b: str, y: int, l: str)
bcl13(b, y, k ++ okey(key)) :- par13(b, y, p, py), bcl12(p, py, k), bkey(b, y, key).
view bcl14(b: str, y: int, l: str)
bcl14(b, y, k ++ okey(key)) :- par14(b, y, p, py), bcl13(p, py, k), bkey(b, y, key).
view bcl15(b: str, y: int, l: str)
bcl15(b, y, k ++ okey(key)) :- par15(b, y, p, py), bcl14(p, py, k), bkey(b, y, key).
view bcl16(b: str, y: int, l: str)
bcl16(b, y, k ++ okey(key)) :- par16(b, y, p, py), bcl15(p, py, k), bkey(b, y, key).
view bcl17(b: str, y: int, l: str)
bcl17(b, y, k ++ okey(key)) :- par17(b, y, p, py), bcl16(p, py, k), bkey(b, y, key).
view bcl18(b: str, y: int, l: str)
bcl18(b, y, k ++ okey(key)) :- par18(b, y, p, py), bcl17(p, py, k), bkey(b, y, key).
view bcl19(b: str, y: int, l: str)
bcl19(b, y, k ++ okey(key)) :- par19(b, y, p, py), bcl18(p, py, k), bkey(b, y, key).
view bcl20(b: str, y: int, l: str)
bcl20(b, y, k ++ okey(key)) :- par20(b, y, p, py), bcl19(p, py, k), bkey(b, y, key).
view bcl21(b: str, y: int, l: str)
bcl21(b, y, k ++ okey(key)) :- par21(b, y, p, py), bcl20(p, py, k), bkey(b, y, key).
view bcl22(b: str, y: int, l: str)
bcl22(b, y, k ++ okey(key)) :- par22(b, y, p, py), bcl21(p, py, k), bkey(b, y, key).
view bcl23(b: str, y: int, l: str)
bcl23(b, y, k ++ okey(key)) :- par23(b, y, p, py), bcl22(p, py, k), bkey(b, y, key).
view bcl(b: str, y: int, l: str)
bcl(b, y, l) :- bcl0(b, y, l).
bcl(b, y, l) :- bcl1(b, y, l).
bcl(b, y, l) :- bcl2(b, y, l).
bcl(b, y, l) :- bcl3(b, y, l).
bcl(b, y, l) :- bcl4(b, y, l).
bcl(b, y, l) :- bcl5(b, y, l).
bcl(b, y, l) :- bcl6(b, y, l).
bcl(b, y, l) :- bcl7(b, y, l).
bcl(b, y, l) :- bcl8(b, y, l).
bcl(b, y, l) :- bcl9(b, y, l).
bcl(b, y, l) :- bcl10(b, y, l).
bcl(b, y, l) :- bcl11(b, y, l).
bcl(b, y, l) :- bcl12(b, y, l).
bcl(b, y, l) :- bcl13(b, y, l).
bcl(b, y, l) :- bcl14(b, y, l).
bcl(b, y, l) :- bcl15(b, y, l).
bcl(b, y, l) :- bcl16(b, y, l).
bcl(b, y, l) :- bcl17(b, y, l).
bcl(b, y, l) :- bcl18(b, y, l).
bcl(b, y, l) :- bcl19(b, y, l).
bcl(b, y, l) :- bcl20(b, y, l).
bcl(b, y, l) :- bcl21(b, y, l).
bcl(b, y, l) :- bcl22(b, y, l).
bcl(b, y, l) :- bcl23(b, y, l).
// ---- end of levels ----

// what the parents' runs say: where each box goes (its parent's run), how
// it moves, its lines (a text box's parent's run), its extent (its own)
view lay(b: str, y: int, x: int, yy: int, w: int, h: int)
lay(b, y, z.1.1.0, z.1.1.1.0, z.1.1.1.1.0, z.1.1.1.1.1) :- bpar(b, y, p, py), hbr(p, py, r), z in r.out.lays, z.0 == b,
  z.1.0 == y.
lay(z.0, z.1.0, z.1.1.0, z.1.1.1.0, z.1.1.1.1.0, z.1.1.1.1.1) :- hbroot(r), z in r.out.lays.
view tline(b: str, y: int, i: int, x: int, yy: int, s: str, w: int)
tline(b, y, z.1.1.0, z.1.1.1.0, z.1.1.1.1.0, z.1.1.1.1.1.0, z.1.1.1.1.1.1) :- bpar(b, y, p, py), hbr(p, py, r),
  z in r.out.lines, z.0 == b, z.1.0 == y.
view extent(b: str, y: int, content: int, room: int)
extent(b, y, z.1.1.0, z.1.1.1) :- hbr(b, y, r), z in r.out.ext, z.0 == b, z.1.0 == y.

// ---------- where boxes are ----------

view sh(b: str, y: int, j: int, dx: int, dy: int)
sh(b, y, j, s.1.1.0, s.1.1.1) :- bpar(b, y, p, py), hbr(p, py, r), (j, s) in enumerate(r.out.shifts), s.0 == b,
  s.1.0 == y.
sh(s.0, s.1.0, j, s.1.1.0, s.1.1.1) :- hbroot(r), (j, s) in enumerate(r.out.shifts).
sh(b, y, -1, 0, 0) :- lay(b, y, _, _, _, _).
view sdx(b: str, y: int, dx: int)
sdx(b, y, sum(dx)) :- sh(b, y, j, dx, _).
view sdy(b: str, y: int, dy: int)
sdy(b, y, sum(dy)) :- sh(b, y, j, _, dy).

view fixh(b: str, y: int, h: int)
fixh(b, y, max(z.1.1)) :- bpar(b, y, p, py), hbr(p, py, r), z in r.out.fixes, z.0 == b, z.1.0 == y.
fixh(z.0, z.1.0, max(z.1.1)) :- hbroot(r), z in r.out.fixes.

// position against the parent, and size
view rel(b: str, y: int, x: int, yy: int, w: int, h: int)
rel(b, y, x + dx, yy + dy, w, h) :- lay(b, y, x, yy, w, _), sdx(b, y, dx), sdy(b, y, dy), fixh(b, y, h).
rel(b, y, x + dx, yy + dy, w, h) :- lay(b, y, x, yy, w, h), sdx(b, y, dx), sdy(b, y, dy), not fixh(b, y, _).

// each box's scroll offset (0 when it is not scrolled); those above a box: sfl
view scv(b: str, y: int, o: int)
scv(b, y, o) :- scrolled(b, y, o).
scv(b, y, 0) :- box(b, y, _, _), not scrolled(b, y, _).

// translate() offsets of the box and those above it
view tr(b: str, y: int, dx: int, dy: int)
tr(b, y, translate_x(v, w), translate_y(v, h)) :- ppv(b, y, "transform", v), rel(b, y, _, _, w, h),
  not aprop(b, y, _, "transform").
tr(b, y, dx, dy) :- anim_tr(b, y, dx, dy).

// (of the first function: scale() and others after it are not drawn)
fn translate_arg(v: str, i: int) =
  let s0 = lower(trim(v)) in
  let j = index_of(s0, ")") in
  let s = if j < 0 then s0 else take(s0, j + 1) in
  if starts_with(s, "translatex(") then (if i == 0 then nth_str(args(s), 0, "0") else "0")
  else if starts_with(s, "translatey(") then (if i == 1 then nth_str(args(s), 0, "0") else "0")
  else if starts_with(s, "translate(") then nth_str(args(s), i, "0")
  else "0".
fn translate_x(v: str, w: int) = px(css_len(translate_arg(v, 0)), 1600, w).
fn translate_y(v: str, h: int) = px(css_len(translate_arg(v, 1)), 1600, h).


// where each box is, as if nothing were scrolled (its layer is: below)
view geo(b: str, y: int, x: int, yy: int, w: int, h: int)
geo(b, y, x + tx, yy + ty, w, h) :- rel(b, y, _, _, w, h), axl(b, y, x, yy), tsl(b, y, tx, ty), not inl_adj(b, y, _, _).
// An inline element in a flow is as tall as its font's content area (and
// its padding and border), not its line: what is drawn of it, and where it is
// hit (its children are placed from its line, as they were)
view inl_adj(b: str, y: int, dy: int, dh: int)
inl_adj(b, y, (lh - ca) / 2 / 100 * 100, lh - ca) :- box(b, y, b, 0), blr(b, y, r), r.disp == 2, bpar(b, y, p, py), blr(p, py, pr),
  pr.disp == 1 || pr.disp == 2 || pr.disp == 3, fnt(b, y, f), lh = line_px(f.lhk, f.fs, f.mono), ca = line_px((0, 0), f.fs, f.mono),
  lh != ca, rel(b, y, _, _, _, h), h >= lh.
geo(b, y, x + tx, yy + ty + dy, w, h - dh) :- rel(b, y, _, _, w, h), axl(b, y, x, yy), tsl(b, y, tx, ty), inl_adj(b, y, dy, dh).
// (benchmarks) where each element's box is, by its kind and key
output elgeo(k: str, y: int, x: int, yy: int, w: int, h: int)
elgeo(k, y, x, yy, w, h) :- geo(k, y, x, yy, w, h), box(k, y, k, 0).

// ---------- layers ----------
//
// A box that scrolls holds a layer: what is in it is laid out and painted
// where it is unscrolled, and the host moves the layer by the box's offset
// and clips it to the box (as a browser composites a scrolled box). So a
// turn of the wheel changes an offset, not where every box in it is. A
// box's layer is its nearest scrolling box above, or the window's ("", 0).
view scroller(b: str, y: int)
scroller(b, y) :- blr(b, y, r), r.ovy == 2 || r.ovx == 2.
view ldepth(b: str, y: int, d: int)
ldepth(b, y, d) :- lyl(b, y, _, _, d), d >= 0.
view blayer(b: str, y: int, lk: str, ly: int)
blayer(b, y, lk, ly) :- lyl(b, y, lk, ly, _).

// how far a box's layer is moved: what the boxes above it scrolled
view soff(b: str, y: int, s: int)
soff(b, y, s) :- sfl(b, y, s).

// clips: the padding box of each box above that clips, in the box's own
// layer (a layer's own clips are the host's), and the window for a box
// of the window's layer
view clipper(b: str, y: int, x0: int, y0: int, x1: int, y1: int)
clipper(b, y, x + r.bl, yy + r.bt, x + w - r.br, yy + h - r.bb) :- blr(b, y, r), r.ovx != 0 || r.ovy != 0, geo(b, y, x, yy, w, h).
// (a field's text, across: to its content box, as a browser's editor in it)
clipper(k, y, x + r.bl + px(r.pl, f.fs, w), yy + r.bt, x + w - r.br - px(r.pr, f.fs, w), yy + h - r.bb) :- textfield(k, y),
  box(k, y, k, 0), blr(k, y, r), r.ovx == 0 && r.ovy == 0, geo(k, y, x, yy, w, h), fnt(k, y, f).
fn far() = 1000000000.
view clip(b: str, y: int, x0: int, y0: int, x1: int, y1: int)
clip(b, y, max2(x0, 0), max2(y0, 0), x1, y1) :- cll(b, y, x0, y0, x1, y1).

// ---------- paint ----------

// inherited values that only painting and the pointer read: the nearest
// declaration above (or on) the box
fn paint_inherited(p: str) = p == "color" || p == "visibility" || p == "cursor" || p == "pointer-events".
// (a box's own declarations of them; the nearest above or on it: ivl)
view ownip(b: str, y: int, p: str, v: str)
ownip(b, y, p, v) :- ppv(b, y, p, v), paint_inherited(p), v != "inherit".
// (and, inherited as they are, whether the box is on a layer a browser
// composites apart: a backdrop filter, will-change; its text has no ClearType)
ownip(b, y, "-olr-gray", "1") :- ppv(b, y, "backdrop-filter", v), v != "none".
ownip(b, y, "-olr-gray", "1") :- ppv(b, y, "will-change", v), v != "auto".
view ownipp(b: str, y: int, p: str)
ownipp(b, y, p) :- ownip(b, y, p, _).
view ipv(b: str, y: int, p: str, v: str)
ipv(b, y, p, v) :- ivl(b, y, p, v).

view fg(b: str, y: int, c: int)
fg(b, y, if k.0 then k.1 else rgba(0, 0, 0, 255)) :- ipv(b, y, "color", v), colv(v, k).
fg(b, y, rgba(0, 0, 0, 255)) :- box(b, y, _, _), not ipv(b, y, "color", _).

// ---------- animations ----------
//
// An animation (animation: NAME DURATION TIMING [infinite]) of opacity, an
// outer box-shadow or a translate(), from the sheet's @keyframes NAME: its
// value now, by the host's clock (anow, in ms, each tick), and when it changes
// next (anim_wake: the end of a stepped or still segment, else the next
// frame). One that repeats runs from the clock's start; one that does not,
// from when its box first had it, until it ends.
input anow(rid: int, ms: int)
view kfrule(name: str, body: str)
kfrule(trim(rest_after(x.0, 10)), x.1) :- sheet_blocks(l), x in l, starts_with(x.0, "@keyframes").
// a keyframe: where (in 1/10 %), a property and its value
fn kf_at(s: str) = if s == "from" then 0 else if s == "to" then 1000 else number(take(s, max_i(index_of(s, "%"), 0)), 0) / 10.
view kf(name: str, at: int, p: str, v: str)
kf(n, kf_at(trim(s)), d.0, d.1.0) :- kfrule(n, body), x in blocks(uncomment(body)), s in split_top(x.0, ","),
  ds in split_top(x.1, ";"), d = decl(ds), d.0 != "".

// the shorthand: its duration (ms), stepped (steps(1): the value of the
// segment's start), repeating, and its timing as a cubic Bezier (x1, y1, x2, y2
// in 1/100)
type anim_t = (dur: int, steps: bool, inf: bool, x1: int, y1: int, x2: int, y2: int).
fn anim_spec(v: str) =
  fold words(v) from (dur: 0, steps: false, inf: false, x1: 25, y1: 10, x2: 25, y2: 100) with (w0, a) =>
    let w = lower(w0) in
    let n = num_unit(w) in
    if n.0 && (n.1.1 == "s" || n.1.1 == "ms") && a.dur == 0 then
      (dur: if n.1.1 == "s" then n.1.0 * 10 else n.1.0 / 100, steps: a.steps, inf: a.inf, x1: a.x1, y1: a.y1, x2: a.x2, y2: a.y2)
    else if w == "infinite" then (dur: a.dur, steps: a.steps, inf: true, x1: a.x1, y1: a.y1, x2: a.x2, y2: a.y2)
    else if starts_with(w, "steps(") || w == "step-start" || w == "step-end" then
      (dur: a.dur, steps: true, inf: a.inf, x1: a.x1, y1: a.y1, x2: a.x2, y2: a.y2)
    else if w == "linear" then (dur: a.dur, steps: a.steps, inf: a.inf, x1: 0, y1: 0, x2: 100, y2: 100)
    else if w == "ease-out" then (dur: a.dur, steps: a.steps, inf: a.inf, x1: 0, y1: 0, x2: 58, y2: 100)
    else if w == "ease-in" then (dur: a.dur, steps: a.steps, inf: a.inf, x1: 42, y1: 0, x2: 100, y2: 100)
    else if w == "ease-in-out" then (dur: a.dur, steps: a.steps, inf: a.inf, x1: 42, y1: 0, x2: 58, y2: 100)
    else if starts_with(w, "cubic-bezier(") then
      let ps = split_top(inside(w), ",") in
      (dur: a.dur, steps: a.steps, inf: a.inf, x1: number(trim(nth_str(ps, 0, "")), 0), y1: number(trim(nth_str(ps, 1, "")), 0),
       x2: number(trim(nth_str(ps, 2, "")), 100), y2: number(trim(nth_str(ps, 3, "")), 100))
    else a.
// a Bezier coordinate (control points p1, p2 in 1/100) at s (1/1000), in 1/1000
fn bez(p1: int, p2: int, s: int) =
  (3 * (1000 - s) * (1000 - s) * s * p1 / 100 + 3 * (1000 - s) * s * s * p2 / 100 + s * s * s) / 1000000.
// the timing at t (1/1000): the curve's y where its x is t
fn eased(a: anim_t, t: int) =
  let r = fold [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] from (0, 1000) with (i, lr) =>
    let m = (lr.0 + lr.1) / 2 in if bez(a.x1, a.x2, m) < t then (m, lr.1) else (lr.0, m) in
  bez(a.y1, a.y2, (r.0 + r.1) / 2).

view kfname(n: str)
kfname(n) :- kfrule(n, _).
view anim(b: str, y: int, name: str, a: anim_t)
anim(b, y, w, a) :- ppv(b, y, "animation", v), w in words(v), kfname(w), a = anim_spec(v), a.dur > 0.
state st_astart(b: str, y: int, name: str, t: int)
view astart(b: str, y: int, name: str, t: int)
astart(b, y, n, t) :- anim(b, y, n, a), !a.inf, st_astart(b, y, n, t).
astart(b, y, n, t) :- anim(b, y, n, a), !a.inf, not st_astart(b, y, n, _), anow(_, t).
next st_astart(b, y, n, t) :- astart(b, y, n, t).
// where in its cycle it is (1/1000), and when the cycle began (while it runs)
view aph(b: str, y: int, name: str, ph: int, base: int)
aph(b, y, n, div0(mod0(t, a.dur) * 1000, a.dur), t - mod0(t, a.dur)) :- anim(b, y, n, a), a.inf, anow(_, t).
aph(b, y, n, div0((t - t0) * 1000, a.dur), t0) :- anim(b, y, n, a), astart(b, y, n, t0), anow(_, t), t - t0 < a.dur.
// the properties it changes, their keyframes (the box's own value where the
// first or last is not given), the two around now, and how far between them
view aprop(b: str, y: int, name: str, p: str)
aprop(b, y, n, p) :- aph(b, y, n, _, _), kf(n, _, p, _), p == "opacity" || p == "box-shadow" || p == "transform".
view aown(b: str, y: int, p: str, v: str)
aown(b, y, p, v) :- aprop(b, y, _, p), ppv(b, y, p, v).
aown(b, y, "opacity", "1") :- aprop(b, y, _, "opacity"), not ppv(b, y, "opacity", _).
aown(b, y, "box-shadow", "none") :- aprop(b, y, _, "box-shadow"), not ppv(b, y, "box-shadow", _).
aown(b, y, "transform", "none") :- aprop(b, y, _, "transform"), not ppv(b, y, "transform", _).
view akf(b: str, y: int, p: str, at: int, v: str)
akf(b, y, p, at, v) :- aprop(b, y, n, p), kf(n, at, p, v).
akf(b, y, p, 0, v) :- aprop(b, y, n, p), not kf(n, 0, p, _), aown(b, y, p, v).
akf(b, y, p, 1000, v) :- aprop(b, y, n, p), not kf(n, 1000, p, _), aown(b, y, p, v).
view alo(b: str, y: int, p: str, at: int)
alo(b, y, p, max(at)) :- aprop(b, y, n, p), aph(b, y, n, ph, _), akf(b, y, p, at, _), at <= ph.
view ahi(b: str, y: int, p: str, at: int)
ahi(b, y, p, min(at)) :- aprop(b, y, n, p), aph(b, y, n, ph, _), akf(b, y, p, at, _), at > ph.
view aseg(b: str, y: int, p: str, v0: str, v1: str, e: int, still: bool, ends: int)
aseg(b, y, p, v0, v1, if a.steps then 0 else eased(a, (ph - lo) * 1000 / max_i(hi - lo, 1)), a.steps || v0 == v1,
  base + (hi * a.dur + 999) / 1000) :- alo(b, y, p, lo), ahi(b, y, p, hi), aprop(b, y, n, p), anim(b, y, n, a),
  aph(b, y, n, ph, base), akf(b, y, p, lo, v0), akf(b, y, p, hi, v1).

view anim_op(b: str, y: int, o: int)
anim_op(b, y, o0 + (number(v1, 100) - o0) * e / 1000) :- aseg(b, y, "opacity", v0, v1, e, _, _), o0 = number(v0, 100).

view anim_tr(b: str, y: int, dx: int, dy: int)
anim_tr(b, y, mix(translate_x(v0, w), translate_x(v1, w), e), mix(translate_y(v0, h), translate_y(v1, h), e)) :-
  aseg(b, y, "transform", v0, v1, e, _, _), rel(b, y, _, _, w, h).

// a shadow's color: currentColor the box's, none transparent
fn sh_col(v: str, cur: int) =
  let w = fold words(trim(v)) from "" with (x, acc) =>
    if lower(x) == "inset" || is_digit(nth_str(chars(x), 0, "")) || starts_with(x, "-") || starts_with(x, ".") then acc else x in
  if lower(w) == "currentcolor" then cur
  else let k = color(w) in if k.0 then k.1 else 0.
// colors between two, as a browser mixes them (premultiplied by alpha)
fn mix(a: int, b: int, e: int) = a + (b - a) * e / 1000.
fn mix_ch(c0: int, c1: int, sh: int, a: int, e: int) =
  if a == 0 then 0 else mix(c0 / sh % 256 * alpha_of(c0), c1 / sh % 256 * alpha_of(c1), e) / a.
fn mix_color(c0: int, c1: int, e: int) =
  let a = mix(alpha_of(c0), alpha_of(c1), e) in
  rgba(mix_ch(c0, c1, 65536, a, e), mix_ch(c0, c1, 256, a, e), mix_ch(c0, c1, 1, a, e), a).
view anim_sh(b: str, y: int, sx: int, sy: int, blur: int, sp: int, c: int)
anim_sh(b, y, mix(s0.x, s1.x, e), mix(s0.y, s1.y, e), mix(s0.blur, s1.blur, e), mix(s0.spread, s1.spread, e),
  mix_color(sh_col(p0, cur), sh_col(p1, cur), e)) :- aseg(b, y, "box-shadow", v0, v1, e, _, _), fg(b, y, cur),
  p0 = nth_str(split_top(v0, ","), 0, ""), p1 = nth_str(split_top(v1, ","), 0, ""), s0 = shadow_of(p0), s1 = shadow_of(p1).

// when to draw again: the soonest a value changes (still or stepped: when the
// segment ends; else the next frame, about 30 a second)
view awake(t: int)
awake(t) :- aseg(_, _, _, _, _, _, true, t).
awake(t + 33) :- aseg(_, _, _, _, _, _, false, _), anow(_, t).
view awake_min(t: int)
awake_min(min(t)) :- awake(t).
output anim_wake(t: int)
anim_wake(t) :- awake_min(t).

// opacity: the least of the box's and those above it
view opv(b: str, y: int, o: int)
opv(b, y, number(v, 100)) :- ppv(b, y, "opacity", v), not aprop(b, y, _, "opacity").
opv(b, y, o) :- anim_op(b, y, o).
fn nop() = 1000000000.
view alpha_by(b: str, y: int, o: int)
alpha_by(b, y, if o == nop() then 100 else o) :- opl(b, y, o).

view shown(b: str, y: int)
shown(b, y) :- box(b, y, _, _), not ipv(b, y, "visibility", "hidden"), alpha_by(b, y, o), o > 0.

fn fade(c: int, o: int) = with_alpha(c, alpha_of(c) * o / 100).

// the order boxes are painted in: document order, with absolutely
// positioned boxes (and what is in them) over the rest
// (lfl: how many of the box and those above it are positioned)
view posd(b: str, y: int)
posd(b, y) :- blr(b, y, r), r.pos >= 2.
view zorder(b: str, y: int, z: int)
zorder(b, y, (n * 1000000 + i) * 4) :- oi(b, y, i), lfl(b, y, n).

// What the host draws, in 1/100 px, each in the clip it gives (the host
// draws nothing outside it); z orders them.
output fill(z: int, x: int, y: int, w: int, h: int, color: int, radius: int, cx0: int, cy0: int, cx1: int, cy1: int)
output stroke(z: int, x: int, y: int, w: int, h: int, width: int, color: int, radius: int, cx0: int, cy0: int, cx1: int, cy1: int)
output text_run(z: int, x: int, y: int, lh: int, s: str, font: int, size: int, color: int, esc: bool,
                cx0: int, cy0: int, cx1: int, cy1: int, ls: int)  // ls: letter spacing, 1/100 px
// (each box's, with the box last: the outputs are these without it)
view pfill(z: int, x: int, y: int, w: int, h: int, color: int, radius: int, cx0: int, cy0: int, cx1: int, cy1: int,
  bk: str, bky: int)
fill(z, x, yy, w, h, c, r, x0, y0, x1, y1) :- pfill(z, x, yy, w, h, c, r, x0, y0, x1, y1, _, _).
view pstroke(z: int, x: int, y: int, w: int, h: int, width: int, color: int, radius: int, cx0: int, cy0: int, cx1: int,
  cy1: int, bk: str, bky: int)
stroke(z, x, yy, w, h, bw, c, r, x0, y0, x1, y1) :- pstroke(z, x, yy, w, h, bw, c, r, x0, y0, x1, y1, _, _).
view ptrun(z: int, x: int, y: int, lh: int, s: str, font: int, size: int, color: int, esc: bool, cx0: int, cy0: int,
  cx1: int, cy1: int, ls: int, bk: str, bky: int)
text_run(z, x, yy, lh, s, f, fs, c, esc, x0, y0, x1, y1, ls) :- ptrun(z, x, yy, lh, s, f, fs, c, esc, x0, y0, x1, y1, ls, _, _).
// the text runs drawn in grayscale, by paint order: on a layer composited
// apart, or under opacity (a browser's ClearType needs an opaque layer)
output gray_text(z: int)
gray_text(z + 2) :- box(b, y, _, kind), kind == 2 || kind >= 4, ipv(b, y, "-olr-gray", _), drawn(b, y, z, _, _, _, _, _, _, _, _, _).
gray_text(z + 2) :- box(b, y, _, kind), kind == 2 || kind >= 4, drawn(b, y, z, _, _, _, _, o, _, _, _, _), o < 100.

view drawn(b: str, y: int, z: int, x: int, yy: int, w: int, h: int, o: int, x0: int, y0: int, x1: int, y1: int)
drawn(b, y, z, x, yy, w, h, o, x0, y0, x1, y1) :- paintgeom(b, y, z, x, yy, w, h, x0, y0, x1, y1), shown(b, y), alpha_by(b, y, o).
// Geometry and clips are independent of visibility/opacity. Keep that
// join stable when a hover merely reveals or fades a box.
view paintgeom(b: str, y: int, z: int, x: int, yy: int, w: int, h: int, x0: int, y0: int, x1: int, y1: int)
paintgeom(b, y, z, x, yy, w, h, x0, y0, x1, y1) :- zorder(b, y, z), geo(b, y, x, yy, w, h),
  clip(b, y, x0, y0, x1, y1), x0 < x1, y0 < y1, x < x1, x + w > x0, yy < y1, yy + h > y0.

// The layers, for the host: each layer's clip (its box's padding box, in
// the layer the box is in), its offset, and the layer of what each box
// paints (by z; the window's layer when none is given)
view lrect(lk: str, ly: int, pk: str, py: int, x0: int, y0: int, x1: int, y1: int)
lrect(a, ay, pk, py, max2(x0, c0), max2(y0, c1), min2(x1, c2), min2(y1, c3)) :- scroller(a, ay),
  clipper(a, ay, x0, y0, x1, y1), clip(a, ay, c0, c1, c2, c3), blayer(a, ay, pk, py).
output layer(lk: str, ly: int, pk: str, py: int, x0: int, y0: int, x1: int, y1: int)
layer(lk, ly, pk, py, x0, y0, x1, y1) :- lrect(lk, ly, pk, py, x0, y0, x1, y1).
output layer_off(lk: str, ly: int, dy: int)
layer_off(a, ay, o) :- scroller(a, ay), scrolled(a, ay, o).
output zlayer(z: int, lk: str, ly: int)
zlayer(z, lk, ly) :- layerpaint(b, y, z, lk, ly), shown(b, y).
view layerpaint(b: str, y: int, z: int, lk: str, ly: int)
layerpaint(b, y, z, lk, ly) :- paintgeom(b, y, z, _, _, _, _, _, _, _, _), ldepth(b, y, _), blayer(b, y, lk, ly).

// Keep independent paint properties separate: a background change must not
// make every border, mask, radius and shadow parse its unchanged value again.
view bgprop(b: str, y: int, v: str)
bgprop(b, y, v) :- ppv(b, y, "background-color", v).
view radiusprop(b: str, y: int, v: str)
radiusprop(b, y, v) :- ppv(b, y, "border-radius", v).
view maskprop(b: str, y: int, v: str)
maskprop(b, y, v) :- ppv(b, y, "mask", v).
view shadowprop(b: str, y: int, v: str)
shadowprop(b, y, v) :- ppv(b, y, "box-shadow", v).
view backdropprop(b: str, y: int, v: str)
backdropprop(b, y, v) :- ppv(b, y, "backdrop-filter", v).

view rad(b: str, y: int, r: int)
rad(b, y, px(css_len(nth_str(words(v), 0, "0")), 1600, min2(w, h))) :- radiusprop(b, y, v), geo(b, y, _, _, w, h).
view radius(b: str, y: int, r: int)
radius(b, y, r) :- rad(b, y, r).
radius(b, y, 0) :- box(b, y, _, _), not rad(b, y, _).

// Parse a shared background once per distinct CSS value, not per box.
view bgvalue(v: str)
bgvalue(v) :- bgprop(_, _, v).
view bgsolid(v: str, c: int)
bgsolid(v, k.1) :- bgvalue(v), !grad_spec(v, 0).ok, k = color(v), k.0, alpha_of(k.1) > 0.
view bgc(b: str, y: int, c: int)
bgc(b, y, c) :- bgprop(b, y, v), bgsolid(v, c), not mask_src(b, y, _).
// a box masked by an image (mask: url(...)): its background color drawn
// through the image, an SVG the host draws (at "contain" size, centered)
fn mask_url(v: str) =
  let i = find_sub(v, "url(") in
  let r = rest_after(v, i + 4) in
  let q = nth_str(chars(r), 0, "") in
  let quoted = q == "\"" || q == "'" in
  let r2 = if quoted then rest_after(r, 1) else r in
  let j = index_of(r2, if quoted then q else ")") in
  if i < 0 || j < 0 then "" else take(r2, j).
view mask_src(b: str, y: int, s: str)
mask_src(b, y, s) :- maskprop(b, y, v), s = mask_url(v), starts_with(s, "data:image/svg+xml").
// (its color: the background's, currentColor the text's)
view mask_color(b: str, y: int, c: int)
mask_color(b, y, c) :- mask_src(b, y, _), bgprop(b, y, v), lower(trim(v)) == "currentcolor", fg(b, y, c).
mask_color(b, y, k.1) :- mask_src(b, y, _), bgprop(b, y, v), lower(trim(v)) != "currentcolor", k = color(v), k.0.
output icon(z: int, x: int, y: int, w: int, h: int, color: int, src: str, cx0: int, cy0: int, cx1: int, cy1: int)
icon(z, x, yy, w, h, fade(c, o), s, x0, y0, x1, y1) :- mask_src(b, y, s), mask_color(b, y, c), alpha_of(c) > 0,
  drawn(b, y, z, x, yy, w, h, o, x0, y0, x1, y1).

// a select's arrow, at its right, in its color (as a browser draws a menu list)
fn select_arrow() =
  "data:image/svg+xml,<svg xmlns='http://www.w3.org/2000/svg' viewBox='0 0 16 16'><path d='M3 6L8 11L13 6' fill='none' stroke='black' stroke-width='2' stroke-linecap='round' stroke-linejoin='round'/></svg>".
icon(z + 2, x + w - 1950, yy + (h - 1400) / 2, 1400, 1400, fade(c, o), select_arrow(), x0, y0, x1, y1) :- etag(b, y, "select"),
  box(b, y, b, 0), fg(b, y, c), drawn(b, y, z, x, yy, w, h, o, x0, y0, x1, y1), w > 3000, h > 1200.

// backdrop-filter: blur(N): what is drawn under the box blurred (before its
// background), by the host
fn blur_px(v: str) =
  let s = lower(trim(v)) in
  if starts_with(s, "blur(") then px(css_len(trim(take(rest_after(s, 5), len(s) - 6))), 1600, 0) else 0.
output backdrop(z: int, x: int, y: int, w: int, h: int, radius: int, blur: int, cx0: int, cy0: int, cx1: int, cy1: int)
backdrop(z, x, yy, w, h, r, bl, x0, y0, x1, y1) :- backdropprop(b, y, v), bl = blur_px(v), bl > 0,
  drawn(b, y, z, x, yy, w, h, _, x0, y0, x1, y1), radius(b, y, r).

// a background that is a gradient (values.ol: grad_spec), drawn by the host
view bggradbase(b: str, y: int, v: str, c: int)
bggradbase(b, y, v, c) :- bgprop(b, y, v), contains(v, "gradient("), fg(b, y, c).
view bggradinput(v: str, c: int)
bggradinput(v, c) :- bggradbase(_, _, v, c).
// currentColor is part of a gradient's key: equal CSS with different
// inherited foreground colors must still produce different stops.
view bggradvalue(v: str, c: int, g: (ok: bool, kind: int, a: int, cx: int, cy: int, stops: str))
bggradvalue(v, c, g) :- bggradinput(v, c), g = grad_spec(v, c), g.ok.
view bgrad(b: str, y: int, g: (ok: bool, kind: int, a: int, cx: int, cy: int, stops: str))
bgrad(b, y, g) :- bggradbase(b, y, v, c), bggradvalue(v, c, g).
view bgbox(b: str, y: int, v: str)
bgbox(b, y, v) :- bgprop(b, y, v), contains(v, "gradient(").
// (o: the box's opacity, in %; kind + 10: a tile smaller than the box, not
// snapped to whole pixels)
output gfill(z: int, x: int, y: int, w: int, h: int, radius: int, kind: int, a: int, gx: int, gy: int, stops: str, o: int,
             cx0: int, cy0: int, cx1: int, cy1: int)
gfill(z, x + bx.dx, yy + bx.dy, bx.w, bx.h, if bx.w == w && bx.h == h then r else 0,
  g.kind + (if bx.w == w && bx.h == h then 0 else 10), g.a, g.cx, g.cy, g.stops, o, x0, y0,
  x1, y1) :- bgrad(b, y, g), bgbox(b, y, v), drawn(b, y, z, x, yy, w, h, o, x0, y0, x1, y1), radius(b, y, r), bx = bg_box(v, w, h).

pfill(z, x, yy, w, h, fade(c, o), r, x0, y0, x1, y1, b, y) :- bgc(b, y, c), drawn(b, y, z, x, yy, w, h, o, x0, y0, x1, y1),
  radius(b, y, r).

// borders: one stroke when all four sides are alike, else a fill per side
fn sides4() = [("top", 0), ("right", 1), ("bottom", 2), ("left", 3)].
// the border colour properties, by side
view bside(p: str, side: int)
bside("border-" ++ s.0 ++ "-color", s.1) :- s in sides4().
view borderprop(b: str, y: int, side: int, v: str)
borderprop(b, y, side, v) :- ppv(b, y, p, v), bside(p, side).
// each colour value the boxes' colours and border colours have, parsed once
view cval(v: str)
cval(v) :- ipv(_, _, "color", v).
cval(v) :- borderprop(_, _, _, v).
view colv(v: str, k: (bool, int))
colv(v, color(v)) :- cval(v).
// (of the boxes with a border: only they draw one)
view bcol(b: str, y: int, side: int, c: int)
bcol(b, y, s, k.1) :- borderprop(b, y, s, v), bw4(b, y, _, _, _, _), lower(trim(v)) != "currentcolor", colv(v, k),
  k.0.
bcol(b, y, s, c) :- bw4(b, y, _, _, _, _), bside(_, s), not borderprop(b, y, s, _), fg(b, y, c).
bcol(b, y, s, c) :- borderprop(b, y, s, v), bw4(b, y, _, _, _, _), lower(trim(v)) == "currentcolor", fg(b, y, c).

view bw4(b: str, y: int, t: int, r: int, bo: int, l: int)
bw4(b, y, r.bt, r.br, r.bb, r.bl) :- blr(b, y, r), r.bt + r.br + r.bb + r.bl > 0.

view even(b: str, y: int, w: int, c: int)
even(b, y, t, c) :- bw4(b, y, t, t2, t3, t4), t == t2, t == t3, t == t4, bcol(b, y, 0, c), bcol(b, y, 1, c),
  bcol(b, y, 2, c), bcol(b, y, 3, c).

pstroke(z + 1, x, yy, w, h, bw, fade(c, o), r, x0, y0, x1, y1, b, y) :- even(b, y, bw, c), alpha_of(c) > 0,
  drawn(b, y, z, x, yy, w, h, o, x0, y0, x1, y1), radius(b, y, r), not bdash(b, y, _).
// a dashed or dotted border, alike on every side (style 1 dashed, 2 dotted)
view bdash(b: str, y: int, st: int)
bdash(b, y, if v == "dotted" then 2 else 1) :- even(b, y, _, _), bq(b, y, q), pv(q, "border-top-style", v),
  v == "dashed" || v == "dotted".
output dstroke(z: int, x: int, y: int, w: int, h: int, width: int, color: int, radius: int, style: int, cx0: int, cy0: int,
               cx1: int, cy1: int)
dstroke(z + 1, x, yy, w, h, bw, fade(c, o), r, st, x0, y0, x1, y1) :- bdash(b, y, st), even(b, y, bw, c), alpha_of(c) > 0,
  drawn(b, y, z, x, yy, w, h, o, x0, y0, x1, y1), radius(b, y, r).

view side_rect(b: str, y: int, side: int, x: int, yy: int, w: int, h: int)
side_rect(b, y, 0, x, yy, w, t) :- bw4(b, y, t, _, _, _), t > 0, not even(b, y, _, _), geo(b, y, x, yy, w, _).
side_rect(b, y, 2, x, yy + h - bo, w, bo) :- bw4(b, y, _, _, bo, _), bo > 0, not even(b, y, _, _), geo(b, y, x, yy, w, h).
side_rect(b, y, 3, x, yy + t, l, h - t - bo) :- bw4(b, y, t, _, bo, l), l > 0, not even(b, y, _, _), geo(b, y, x, yy, _, h).
side_rect(b, y, 1, x + w - r, yy + t, r, h - t - bo) :- bw4(b, y, t, r, bo, _), r > 0, not even(b, y, _, _),
  geo(b, y, x, yy, w, h).

pfill(z + 1, sx, sy, sw, sh, fade(c, o), 0, x0, y0, x1, y1, b, y) :- side_rect(b, y, side, sx, sy, sw, sh), bcol(b, y, side, c),
  alpha_of(c) > 0, drawn(b, y, z, _, _, _, _, o, x0, y0, x1, y1).

// text: each line of a run, in its box; a line that does not fit where its
// box's parent ends it with an ellipsis is cut, and ends with one
fn ellipsize(l: list<(int, (str, int))>, fs: int, ls: int, room: int) =
  let total = fold l from 0 with (x, a) => a + x.1.1 * fs / 1000 + ls in
  let ew = fs * 80 / 100 in
  join((fold l from (0, nil<str>) with (x, acc) =>
          let w = x.1.1 * fs / 1000 + ls in
          (acc.0 + w, if total - acc.0 <= room - ew then x.1.0 :: acc.1 else acc.1)).1) ++ "…".

view cut_line(b: str, y: int, s: str)
cut_line(b, y, ellipsize(l, h.fs, h.ls, x1 - x - lx)) :- tline(b, y, 0, lx, _, _, lw), bpar(b, y, pb, py),
  ppv(pb, py, "text-overflow", "ellipsis"), geo(b, y, x, _, _, _), clip(b, y, _, _, x1, _), lw > x1 - x - lx,
  tgl(b, y, l), fnt(b, y, h).

view line_text(b: str, y: int, i: int, s: str)
line_text(b, y, 0, s) :- cut_line(b, y, s).
line_text(b, y, i, s) :- tline(b, y, i, _, _, s, _), i > 0.
line_text(b, y, 0, s) :- tline(b, y, 0, _, _, s, _), not cut_line(b, y, _).

// a field's placeholder is drawn faded
view text_color(b: str, y: int, c: int)
text_color(b, y, fade(c, 45)) :- box(b, y, k, 2), field_text(k, y, _, true), fg(b, y, c).
text_color(b, y, c) :- fg(b, y, c), not placeholder_box(b, y).
view placeholder_box(b: str, y: int)
placeholder_box(b, y) :- box(b, y, k, 2), field_text(k, y, _, true).

ptrun(z + 2, x + lx, yy + ly, t.lh, s, font_id(h), h.fs, fade(c, o), esc, x0, y0, x1, y1, h.ls, b, y) :-
  tline(b, y, i, lx, ly, _, _), line_text(b, y, i, s), drawn(b, y, z, x, yy, _, _, o, x0, y0, x1, y1), btxt(b, y, t),
  fnt(b, y, h), text_color(b, y, c), btext(b, y, _, esc).

// inset box shadows without blur: strips along the sides (an x or y
// offset) and a ring (a spread); outer and blurred shadows are not drawn
// (one layer of the list: shadow_layers)
fn shadow_of(v: str) =
  let ws = words(trim(v)) in
  let r = fold ws from (inset: false, nums: nil<int>, col: "") with (w, a) =>
    if lower(w) == "inset" then (inset: true, nums: a.nums, col: a.col)
    else if is_digit(nth_str(chars(w), 0, "")) || starts_with(w, "-") || starts_with(w, ".") then
      (inset: a.inset, nums: px(css_len(w), 1600, 0) :: a.nums, col: a.col)
    else (inset: a.inset, nums: a.nums, col: w) in
  (inset: r.inset, x: nth_int(r.nums, 0, 0), y: nth_int(r.nums, 1, 0), blur: nth_int(r.nums, 2, 0),
   spread: nth_int(r.nums, 3, 0), color: color(r.col)).

view shadowvalue(v: str)
shadowvalue(v) :- shadowprop(_, _, v).
view shadowparsed(v: str, sh: (inset: bool, x: int, y: int, blur: int, spread: int, color: (bool, int)))
shadowparsed(v, shadow_of(part)) :- shadowvalue(v), part in split_top(v, ",").

view inset_shadow(b: str, y: int, sx: int, sy: int, spread: int, c: int)
inset_shadow(b, y, sh.x, sh.y, sh.spread, sh.color.1) :- shadowprop(b, y, v), shadowparsed(v, sh), sh.inset,
  sh.blur == 0, sh.color.0, alpha_of(sh.color.1) > 0.

view shadow_rect(b: str, y: int, x: int, yy: int, w: int, h: int, c: int)
shadow_rect(b, y, x, yy, sx, h, c) :- inset_shadow(b, y, sx, _, _, c), sx > 0, geo(b, y, x, yy, _, h).
shadow_rect(b, y, x + w + sx, yy, 0 - sx, h, c) :- inset_shadow(b, y, sx, _, _, c), sx < 0, geo(b, y, x, yy, w, h).
shadow_rect(b, y, x, yy, w, sy, c) :- inset_shadow(b, y, _, sy, _, c), sy > 0, geo(b, y, x, yy, w, _).
shadow_rect(b, y, x, yy + h + sy, w, 0 - sy, c) :- inset_shadow(b, y, _, sy, _, c), sy < 0, geo(b, y, x, yy, w, h).
shadow_rect(b, y, x, yy, w, sp, c) :- inset_shadow(b, y, _, _, sp, c), sp > 0, geo(b, y, x, yy, w, _), not ring(b, y).
shadow_rect(b, y, x, yy + h - sp, w, sp, c) :- inset_shadow(b, y, _, _, sp, c), sp > 0, geo(b, y, x, yy, w, h), not ring(b, y).
shadow_rect(b, y, x, yy + sp, sp, h - 2 * sp, c) :- inset_shadow(b, y, _, _, sp, c), sp > 0, geo(b, y, x, yy, _, h), not ring(b, y).
shadow_rect(b, y, x + w - sp, yy + sp, sp, h - 2 * sp, c) :- inset_shadow(b, y, _, _, sp, c), sp > 0, geo(b, y, x, yy, w, h), not ring(b, y).

pfill(z + 1, sx, sy, sw, sh, fade(c, o), 0, x0, y0, x1, y1, b, y) :- shadow_rect(b, y, sx, sy, sw, sh, c),
  drawn(b, y, z, _, _, _, _, o, x0, y0, x1, y1).
// a ring (a spread, no offset) inside a rounded box: a rounded outline
view ring(b: str, y: int)
ring(b, y) :- inset_shadow(b, y, 0, 0, sp, _), sp > 0, rad(b, y, r), r > 0.
pstroke(z + 1, x, yy, w, h, sp, fade(c, o), r, x0, y0, x1, y1, b, y) :- inset_shadow(b, y, 0, 0, sp, c), sp > 0,
  rad(b, y, r), r > 0, drawn(b, y, z, x, yy, w, h, o, x0, y0, x1, y1).

// outer shadows: the box's shape (offset, grown by the spread) under it,
// its edge blurred by the host
view outer_shadow(b: str, y: int, sx: int, sy: int, blur: int, spread: int, c: int)
outer_shadow(b, y, sh.x, sh.y, sh.blur, sh.spread, sh.color.1) :- shadowprop(b, y, v), shadowparsed(v, sh), !sh.inset,
  sh.color.0, alpha_of(sh.color.1) > 0, not aprop(b, y, _, "box-shadow").
outer_shadow(b, y, sx, sy, blur, sp, c) :- anim_sh(b, y, sx, sy, blur, sp, c), alpha_of(c) > 0.
output bshadow(z: int, x: int, y: int, w: int, h: int, radius: int, blur: int, color: int, cx0: int, cy0: int, cx1: int,
               cy1: int)
bshadow(z - 1, x + sx - sp, yy + sy - sp, w + 2 * sp, h + 2 * sp, max2(r + sp, 0), blur, fade(c, o), x0, y0, x1, y1) :-
  outer_shadow(b, y, sx, sy, blur, sp, c), drawn(b, y, z, x, yy, w, h, o, x0, y0, x1, y1), radius(b, y, r).

// a scroll bar's thumb, where a box's content is taller than it
// (in the color the sheet's ::-webkit-scrollbar-thumb gives, its var() from
// the box's element or the nearest above it; inside its 2 px border)
pfill(z + 3, x + w - 700, yy + off * room / c + 200, 500, room * room / c - 400, tc, 250, x0, y0, x1, y1, b, y) :-
  extent(b, y, c, room), c > room, room > 0, cur_scroll(b, y, off), drawn(b, y, z, x, yy, w, _, _, x0, y0, x1, y1),
  thumb_color(b, y, tc).
view thumb_v(v: str)
thumb_v(v) :- psel(ri, _, s), s == "::-webkit-scrollbar-thumb", pdecl(ri, _, p, v, _), p == "background" || p == "background-color".
view sbx(b: str, y: int)
sbx(b, y) :- extent(b, y, c, room), c > room.
view thumb_cand(b: str, y: int, d: int, v: str)
thumb_cand(b, y, d, v) :- sbx(b, y), thumb_v(t), f = first_var(t), f.found, box(b, y, k, _), cvar(k, y, f.name, v), depth(k, y, d).
thumb_cand(b, y, d, v) :- sbx(b, y), thumb_v(t), f = first_var(t), f.found, box(b, y, k, _), anc(k, y, a, ay), cvar(a, ay, f.name, v),
  depth(a, ay, d).
view thumb_deep(b: str, y: int, d: int)
thumb_deep(b, y, max(d)) :- thumb_cand(b, y, d, _).
view thumb_color(b: str, y: int, c: int)
thumb_color(b, y, k.1) :- thumb_cand(b, y, d, v), thumb_deep(b, y, d), k = color(v), k.0.
thumb_color(b, y, k.1) :- sbx(b, y), thumb_v(t), !first_var(t).found, k = color(t), k.0.
thumb_color(b, y, rgba(128, 128, 128, 90)) :- sbx(b, y), not thumb_any(b, y).
view thumb_any(b: str, y: int)
thumb_any(b, y) :- thumb_cand(b, y, _, _).
thumb_any(b, y) :- sbx(b, y), thumb_v(t), !first_var(t).found, k = color(t), k.0.

// the caret of the field that has the focus
pfill(z + 3, x + lx + lw + 50, yy + ly, 120, t.lh, c, 0, x0, y0, x1, y1, b, y) :- focused(k, y), textfield(k, y),
  box(b, y, k, 2), not placeholder_box(b, y), tline(b, y, i, lx, ly, _, lw), last_line(b, y, i),
  drawn(b, y, z, x, yy, _, _, _, x0, y0, x1, y1), btxt(b, y, t), fg(b, y, c).
pfill(z + 3, x + r.bl + px(r.pl, 1600, w), yy + r.bt + px(r.pt, 1600, w), 120, h - r.bt - r.bb - px(r.pt, 1600, w) - px(r.pb, 1600, w),
     c, 0, x0, y0, x1, y1, k, y) :- focused(k, y), textfield(k, y), not shown_value(k, y), blr(k, y, r), fg(k, y, c),
  drawn(k, y, z, x, yy, w, h, _, x0, y0, x1, y1).
view last_line(b: str, y: int, i: int)
last_line(b, y, max(i)) :- tline(b, y, i, _, _, _, _).

// ---------- the pointer, the keyboard and the app ----------

input glyph(rid: int, font: int, g: str, w: int)   // a glyph's width, 1/1000 em, in one of the host's fonts
// the inputs without their tick id. The host sends the page (and the glyph
// widths) when they change, with page_sent (glyphs_sent) even if empty; a
// tick without them has the last ones, kept.
input page_sent(rid: int)
input glyphs_sent(rid: int)
view page_in(n: int)
page_in(1) :- page_sent(_).
page_in(1) :- pnode(_, _, _, _, _, _, _).
view glyphs_in(n: int)
glyphs_in(1) :- glyphs_sent(_).
glyphs_in(1) :- glyph(_, _, _, _).
// (the page as the app sent it: pn0, pa0, pt0; what is drawn of it: pn, pa,
// pt, without what windowing leaves out, below)
view pn0(k: str, y: int, pk: str, py: int, pos: int, tag: str)
pn0(k, y, pk, py, pos, t) :- pnode(_, k, y, pk, py, pos, t).
pn0(k, y, pk, py, pos, t) :- st_pn(k, y, pk, py, pos, t), not page_in(1).
view pa0(k: str, y: int, n: str, v: str)
pa0(k, y, n, v) :- pattr(_, k, y, n, v).
pa0(k, y, n, v) :- st_pa(k, y, n, v), not page_in(1).
view pt0(k: str, y: int, s: str)
pt0(k, y, s) :- ptext(_, k, y, s).
pt0(k, y, s) :- st_pt(k, y, s), not page_in(1).

// ---------- windowing ----------
//
// The children of an element with many children (rows of a list, cards of
// a grid) are drawn in full only near what is seen. One far from it is
// skipped: it stays an element (so its siblings, the selectors on it and
// its own box are as they were), but without its text and children, and as
// tall as it last was (or as its measured siblings are, or a guess). So a
// list of hundreds of rows costs the cascade, text and layout of the rows
// in view, and one empty box each for the others.
//
// Which rows are skipped is decided from the last draw (state), before the
// tree: a row seen before is drawn in full if its box was within a margin
// of what its layers let through; a new row if it is among its parent's
// first ones. A skipped row that turns out to be near what is seen asks
// for another draw at once (again), which has it in full.
fn win_min() = 24.          // children an element has for them to be windowed
fn win_first() = 16.        // new children drawn in full before any draw says which are seen
fn win_near() = 24000.      // a skipped row this close to what is seen has rows drawn in full (1/100 px):
fn win_ahead() = 60000.     // those up to here, so a turn of the wheel seldom needs more
fn win_far() = 120000.      // a row drawn in full is skipped again beyond this
fn win_guess() = 3000.      // a skipped row's height when none of its siblings was ever measured
view wkidn(pk: str, py: int, n: int)
wkidn(pk, py, count()) :- pn0(_, _, pk, py, _, _).
view wbig(pk: str, py: int)
wbig(pk, py) :- wkidn(pk, py, n), n >= win_min().
view wkl(pk: str, py: int, l: list<(int, str, int)>)
wkl(pk, py, collect((pos, k, y))) :- pn0(k, y, pk, py, pos, _), wbig(pk, py).
view wcand(k: str, y: int, pk: str, py: int, i: int)
wcand(x.1.0, x.1.1, pk, py, i) :- wkl(pk, py, l), (i, x) in enumerate(l).
view wrow(k: str, y: int)
wrow(k, y) :- wcand(k, y, _, _, _).

state st_wseen(k: str, y: int)            // a windowed row of the last draw
state st_wshow(k: str, y: int)            // and near what was seen then
state st_wpin(k: str, y: int)             // or holding the pointer, the press or the focus
state st_wh(k: str, y: int, h: int)       // its height when last drawn in full
state st_west(pk: str, py: int, h: int)   // the tallest row of a parent drawn in full

view skip(k: str, y: int)
skip(k, y) :- wrow(k, y), st_wseen(k, y), not st_wshow(k, y), not st_wpin(k, y).
skip(k, y) :- wcand(k, y, _, _, i), not st_wseen(k, y), i >= win_first().
view skiph(k: str, y: int, h: int)
skiph(k, y, h) :- skip(k, y), st_wh(k, y, h).
skiph(k, y, h) :- skip(k, y), not st_wh(k, y, _), wcand(k, y, pk, py, _), st_west(pk, py, h).
skiph(k, y, win_guess()) :- skip(k, y), not st_wh(k, y, _), wcand(k, y, pk, py, _), not st_west(pk, py, _).
fn win_style(h: int) =
  "visibility:hidden;box-sizing:border-box;flex-shrink:0;min-height:0;height:" ++ show(h / 100) ++ "." ++ take("00", 2 - len(show(h % 100))) ++
  show(h % 100) ++ "px".

view pn(k: str, y: int, pk: str, py: int, pos: int, tag: str)
pn(k, y, pk, py, pos, t) :- pn0(k, y, pk, py, pos, t), not skip(pk, py).
view pa(k: str, y: int, n: str, v: str)
pa(k, y, n, v) :- pa0(k, y, n, v), not skip(k, y).
pa(k, y, n, v) :- pa0(k, y, n, v), skip(k, y), n != "style".
pa(k, y, "style", v ++ ";" ++ win_style(h)) :- pa0(k, y, "style", v), skiph(k, y, h).
pa(k, y, "style", win_style(h)) :- skiph(k, y, h), not pa0(k, y, "style", _).
view pt(k: str, y: int, s: str)
pt(k, y, s) :- pt0(k, y, s), not skip(k, y).
view gl(f: int, g: str, w: int)
gl(f, g, w) :- glyph(_, f, g, w).
gl(f, g, w) :- st_gl(f, g, w), not glyphs_in(1).
state st_pn(k: str, y: int, pk: str, py: int, pos: int, tag: str)
next st_pn(k, y, pk, py, pos, t) :- pn0(k, y, pk, py, pos, t).
state st_pa(k: str, y: int, n: str, v: str)
next st_pa(k, y, n, v) :- pa0(k, y, n, v).
state st_pt(k: str, y: int, s: str)
next st_pt(k, y, s) :- pt0(k, y, s).
state st_gl(f: int, g: str, w: int)
next st_gl(f, g, w) :- gl(f, g, w).
input mouse(rid: int, x: int, y: int)              // the pointer moved to (x, y), px
input press(rid: int, x: int, y: int)              // the main button went down there
input release(rid: int, x: int, y: int)            // and came up
input wheel(rid: int, x: int, y: int, dy: int)     // the wheel turned (dy px, down)
input leave(rid: int)                              // the pointer left the window
input typed(rid: int, s: str)                      // text typed
input keypress(rid: int, combo: str)               // a key: "enter", "backspace", "escape", "tab", "mod+b", ...
input settext(rid: int, kind: str, key: int, value: str)  // the app set a field's text (its set_text)
input dblpress(rid: int, x: int, y: int)           // a second press, soon after the first
input maximized(rid: int)                          // the window is maximized
input dwell(rid: int)                              // the pointer rested (a while after it last moved)

state pointer(x: int, y: int)     // where the pointer is, 1/100 px
state hovered(k: str, y: int)     // the element under it (as last drawn)
state pressed(k: str, y: int)     // the element the button went down on
state focused(k: str, y: int)     // the element with the keyboard focus
state scrolled(b: str, y: int, off: int)
state edit(k: str, y: int, v: str)  // what was typed into a field

view at(x: int, y: int)
at(x * 100, yy * 100) :- mouse(_, x, yy).
at(x * 100, yy * 100) :- press(_, x, yy).
at(x * 100, yy * 100) :- release(_, x, yy).
at(x * 100, yy * 100) :- wheel(_, x, yy, _).
at(x * 100, yy * 100) :- dblpress(_, x, yy).
at(x, yy) :- pointer(x, yy), not moved(1).
view moved(n: int)
moved(1) :- mouse(_, _, _).
moved(1) :- press(_, _, _).
moved(1) :- release(_, _, _).
moved(1) :- wheel(_, _, _, _).
moved(1) :- dblpress(_, _, _).
moved(1) :- leave(_).
next pointer(x, yy) :- at(x, yy).

// the box under the pointer: the last painted that is shown there, inside its clip
// (with the pointer, the box and its clip, for what is proved of it below)
// (in a layer: the pointer where the layer is unscrolled, and inside what
// the layers above it let through, on the screen)
view lsc(a: str, ay: int, x0: int, y0: int, x1: int, y1: int)
lsc(a, ay, x0, y0 - s, x1, y1 - s) :- lrect(a, ay, _, _, x0, y0, x1, y1), soff(a, ay, s).
view lvc(a: str, ay: int, x0: int, y0: int, x1: int, y1: int)
lvc(a, ay, x0, y0, x1, y1) :- scroller(a, ay), bself(a, ay, c, cy), lsc(c, cy, x0, y0, x1, y1).
view lvx0(a: str, ay: int, v: int)
lvx0(a, ay, max(v)) :- lvc(a, ay, v, _, _, _).
view lvy0(a: str, ay: int, v: int)
lvy0(a, ay, max(v)) :- lvc(a, ay, _, v, _, _).
view lvx1(a: str, ay: int, v: int)
lvx1(a, ay, min(v)) :- lvc(a, ay, _, _, v, _).
view lvy1(a: str, ay: int, v: int)
lvy1(a, ay, min(v)) :- lvc(a, ay, _, _, _, v).
view lvis(a: str, ay: int, x0: int, y0: int, x1: int, y1: int)
lvis(a, ay, x0, y0, x1, y1) :- lvx0(a, ay, x0), lvy0(a, ay, y0), lvx1(a, ay, x1), lvy1(a, ay, y1).

// The box under the pointer, against the boxes as last drawn (as a browser
// hit-tests its last layout): each box's rectangle where the pointer hits it
// on the screen (inside its clips, and in a layer inside what the layers
// let through, the layer's scroll taken off), kept for the next tick.
view hrect(b: str, y: int, z: int, x0: int, y0: int, x1: int, y1: int)
hrect(b, y, z, x0, y0, x1, y1) :- hitgeom(b, y, z, x0, y0, x1, y1), shown(b, y).
view hitgeom(b: str, y: int, z: int, x0: int, y0: int, x1: int, y1: int)
hitgeom(b, y, z, max2(x, cx0), max2(yy, cy0), min2(x + w, cx1), min2(yy + h, cy1)) :-
  paintgeom(b, y, z, x, yy, w, h, cx0, cy0, cx1, cy1), not ldepth(b, y, _), not ipv(b, y, "pointer-events", "none").
hitgeom(b, y, z, max2(max2(x, cx0), vx0), max2(max2(yy - s, cy0 - s), vy0), min2(min2(x + w, cx1), vx1),
      min2(min2(yy + h - s, cy1 - s), vy1)) :-
  paintgeom(b, y, z, x, yy, w, h, cx0, cy0, cx1, cy1), blayer(b, y, lk, ly), lvis(lk, ly, vx0, vy0, vx1, vy1), soff(b, y, s),
  not ipv(b, y, "pointer-events", "none").
state lasthit(b: str, y: int, k: str, z: int, x0: int, y0: int, x1: int, y1: int)
next lasthit(b, y, k, z, x0, y0, x1, y1) :- hrect(b, y, z, x0, y0, x1, y1), x0 < x1, y0 < y1, box(b, y, k, _).
view under(b: str, y: int, k: str, z: int, px: int, py: int, x0: int, y0: int, x1: int, y1: int)
under(b, y, k, z, px, py, x0, y0, x1, y1) :- at(px, py), lasthit(b, y, k, z, x0, y0, x1, y1),
  px >= x0, px < x1, py >= y0, py < y1.
view topz(z: int)
topz(max(z)) :- under(_, _, _, z, _, _, _, _, _, _).
view hit(b: str, y: int)
hit(b, y) :- under(b, y, _, z, _, _, _, _, _, _), topz(z).
view hitel(k: str, y: int)
hitel(k, y) :- under(_, y, k, z, _, _, _, _, _, _), topz(z).
view hnow(k: str, y: int)
hnow(k, y) :- hitel(k, y).
// the rectangles drawn this tick that were not last time, and those gone:
// one under the pointer may change what it hovers, so it is drawn again
view hmoved(b: str, y: int, z: int, x0: int, y0: int, x1: int, y1: int)
hmoved(b, y, z, x0, y0, x1, y1) :- hrect(b, y, z, x0, y0, x1, y1), x0 < x1, y0 < y1,
  not lasthit(b, y, _, z, x0, y0, x1, y1).
hmoved(b, y, z, x0, y0, x1, y1) :- lasthit(b, y, _, z, x0, y0, x1, y1), not hrect(b, y, z, x0, y0, x1, y1).

// While the wheel turns, what is hovered stays as it was until the pointer
// moves (as a browser does): restyling every row the list scrolls under the
// pointer would cost a whole cascade per turn.
state wheeling(n: int)
view hold_hover(n: int)
hold_hover(1) :- wheel(_, _, _, _).
hold_hover(1) :- wheeling(1), not mouse(_, _, _), not press(_, _, _), not release(_, _, _), not leave(_),
  not dblpress(_, _, _).
next wheeling(1) :- hold_hover(1).

// the element hovered this tick (held while the wheel turns)
view hovel(k: str, y: int)
hovel(k, y) :- hnow(k, y), not hold_hover(1).
hovel(k, y) :- hovered(k, y), hold_hover(1), el(k, y).
next hovered(k, y) :- hovel(k, y).

// (of the elements it is read from)
view sneed(k: str, y: int)
sneed(k, y) :- hovel(k, y).
sneed(k, y) :- hovered(k, y).
sneed(k, y) :- pressed(k, y).
sneed(k, y) :- focused(k, y).
sneed(k, y) :- hitel(k, y).
view selfanc(k: str, y: int, a: str, ay: int)
selfanc(k, y, k, y) :- sneed(k, y), el(k, y).
selfanc(k, y, a, ay) :- sneed(k, y), anc(k, y, a, ay).

// :hover, :active, :focus and :focus-within, as last drawn
hov(a, ay) :- hovel(k, y), selfanc(k, y, a, ay).
act(a, ay) :- pressed(k, y), selfanc(k, y, a, ay).
foc(k, y) :- focused(k, y).
focw(a, ay) :- focused(k, y), selfanc(k, y, a, ay).

next pressed(k, y) :- press(_, _, _), hitel(k, y).
next pressed(k, y) :- pressed(k, y), not press(_, _, _), not release(_, _, _), not leave(_), el(k, y).

// a click: the button came up over the clickable element it went down on
fn click_tag(t: str) = t == "button" || t == "a" || t == "summary" || t == "select".
view clickable(k: str, y: int)
clickable(k, y) :- etag(k, y, t), click_tag(t).
clickable(k, y) :- eattr(k, y, "data-click", _).
clickable(k, y) :- etag(k, y, "input"), eattr(k, y, "type", t), t == "checkbox" || t == "radio" || t == "submit" || t == "button".

view ccand(k: str, y: int, d: int)
ccand(ck, cy, d) :- pressed(k, y), selfanc(k, y, ck, cy), clickable(ck, cy), depth(ck, cy, d).
view cdeep(d: int)
cdeep(max(d)) :- ccand(_, _, d).
view ctarget(k: str, y: int)
ctarget(k, y) :- ccand(k, y, d), cdeep(d), clickable(k, y).

view released_on(k: str, y: int)
released_on(k, y) :- release(_, _, _), ctarget(k, y), clickable(k, y), hitel(rk, ry), selfanc(rk, ry, k, y).

// a link with an href is followed (in the system's browser), unless it has data-click
view link_out(k: str, y: int)
link_out(k, y) :- etag(k, y, "a"), eattr(k, y, "href", _), not eattr(k, y, "data-click", _).

output app_click(kind: str, key: int)
app_click(k, y) :- released_on(k, y), clickable(k, y), not link_out(k, y), not eattr(k, y, "data-window", _),
  not dragging(1).

// A page's own title bar (a frameless window): an element drawn with
// data-window="drag" moves the window when pressed (not on a button, link or
// field in it), and maximizes it when pressed twice; buttons drawn with
// data-window="min", "max" or "close" do that (and are no click of the app's).
output win_action(a: str)
win_action(a) :- released_on(k, y), eattr(k, y, "data-window", a), a != "drag".
view on_control(n: int)
on_control(1) :- hitel(k, y), selfanc(k, y, c, cy), etag(c, cy, t), t == "button" || t == "a" || t == "input".
view on_drag_bar(n: int)
on_drag_bar(1) :- hitel(k, y), selfanc(k, y, a, ay), eattr(a, ay, "data-window", "drag").
win_action("drag") :- press(_, _, _), on_drag_bar(1), not on_control(1).
win_action("max") :- dblpress(_, _, _), on_drag_bar(1), not on_control(1).
// The same title bar, for the host: where a press is the window's to move
// (the bar, less its controls and whatever is drawn over it), so that the
// system drags it, snaps it and maximizes it on a double press itself.
view in_bar(k: str, y: int)
in_bar(k, y) :- eattr(k, y, "data-window", "drag"), el(k, y).
in_bar(k, y) :- eattr(a, ay, "data-window", "drag"), anc(k, y, a, ay).
view dbar(z: int, x: int, yy: int, w: int, h: int)
dbar(z, x, yy, w, h) :- eattr(k, y, "data-window", "drag"), box(b, y, k, 0), drawn(b, y, z, x, yy, w, h, _, _, _, _, _).
output drag_area(x: int, y: int, w: int, h: int)
drag_area(x, yy, w, h) :- dbar(_, x, yy, w, h).
output no_drag(x: int, y: int, w: int, h: int)
no_drag(x, yy, w, h) :- in_bar(k, y), etag(k, y, t), t == "button" || t == "a" || t == "input", box(b, y, k, 0),
  drawn(b, y, _, x, yy, w, h, _, _, _, _, _).
no_drag(x, yy, w, h) :- dbar(qz, qx, qy, qw, qh), drawn(b, y, z, x, yy, w, h, _, _, _, _, _), z > qz, box(b, y, k, _),
  not in_bar(k, y), x < qx + qw, qx < x + w, yy < qy + qh, qy < yy + h.
output app_open_url(url: str)
app_open_url(h) :- released_on(k, y), link_out(k, y), eattr(k, y, "href", h).

// a form is submitted by its submit button, or Enter in one of its inputs
view submitter(k: str, y: int)
submitter(k, y) :- released_on(k, y), etag(k, y, "button"), not eattr(k, y, "type", "button"), not eattr(k, y, "type", "reset").
submitter(k, y) :- released_on(k, y), etag(k, y, "input"), eattr(k, y, "type", "submit").
view form_of(k: str, y: int, fk: str, fy: int)
form_of(k, y, fk, fy) :- anc(k, y, fk, fy), etag(fk, fy, "form").
view submit_form(fk: str, fy: int)
submit_form(fk, fy) :- submitter(k, y), form_of(k, y, fk, fy), etag(fk, fy, "form").
submit_form(fk, fy) :- keypress(_, "enter"), focused(k, y), etag(k, y, "input"), form_of(k, y, fk, fy), etag(fk, fy, "form").

output app_submitted(kind: str, key: int)
app_submitted(fk, fy) :- submit_form(fk, fy), etag(fk, fy, "form").
view fieldval(k: str, y: int, v: str)
fieldval(k, y, v) :- textfield(k, y), typed_value(k, y, v).
fieldval(k, y, "") :- textfield(k, y), not typed_value(k, y, _).
fieldval(k, y, v) :- chosen(k, y, v).
fieldval(k, y, v) :- etag(k, y, "input"), eattr(k, y, "type", "checkbox"), eattr(k, y, "checked", c), c != "false",
  eattr(k, y, "value", v).
fieldval(k, y, "on") :- etag(k, y, "input"), eattr(k, y, "type", "checkbox"), eattr(k, y, "checked", c), c != "false",
  not eattr(k, y, "value", _).
output app_field(name: str, value: str)
app_field(n, v) :- submit_form(fk, fy), anc(k, y, fk, fy), eattr(k, y, "name", n), fieldval(k, y, v), el(k, y).

// the focus: the focusable element pressed on (or one drawn with autofocus)
fn focus_tag(t: str) = t == "input" || t == "textarea" || t == "select" || t == "button" || t == "a".
view focusable(k: str, y: int)
focusable(k, y) :- etag(k, y, t), focus_tag(t).
focusable(k, y) :- widget(k, y).
focusable(k, y) :- eattr(k, y, "tabindex", _).
view fcand(k: str, y: int, d: int)
fcand(fk, fy, d) :- press(_, _, _), hitel(k, y), selfanc(k, y, fk, fy), focusable(fk, fy), depth(fk, fy, d).
view fdeep(d: int)
fdeep(max(d)) :- fcand(_, _, d).
next focused(k, y) :- fcand(k, y, d), fdeep(d).
next focused(k, y) :- focused(k, y), not press(_, _, _), el(k, y), not esc_blurs(1), not tab_moves(1), not new_af(1).
view esc_blurs(n: int)
esc_blurs(1) :- keypress(_, "escape"), focused(k, y), not widget(k, y).
view any_focus(n: int)
any_focus(1) :- focused(_, _).
next focused(k, y) :- eattr(k, y, "autofocus", _), not any_focus(1), not press(_, _, _), not tab_moves(1).
// an element with autofocus that was not there last tick takes the focus,
// as a browser gives it to one inserted (an app moves the focus so)
state af_seen(k: str, y: int)
next af_seen(k, y) :- eattr(k, y, "autofocus", _).
view af_new(k: str, y: int)
af_new(k, y) :- eattr(k, y, "autofocus", _), not af_seen(k, y), shown(k, y), any_focus(1).
view new_af(n: int)
new_af(1) :- af_new(_, _), not press(_, _, _), not tab_moves(1).
next focused(k, y) :- af_new(k, y), eattr(k, y, "autofocus", _), new_af(1).

// Tab moves the focus to the next element that can take it, Shift+Tab to
// the one before (in document order), unless the element with the focus
// lists the key in data-keys or is a widget (a terminal takes its Tab)
view tabbable(k: str, y: int, j: int)
tabbable(k, y, j) :- focusable(k, y), oi(k, y, j), shown(k, y), not eattr(k, y, "disabled", _),
  not eattr(k, y, "tabindex", "-1").
view tab_from(i: int, back: bool)
tab_from(i, c == "shift+tab") :- keypress(_, c), c == "tab" || c == "shift+tab", focused(k, y), oi(k, y, i),
  not listed_key(k, y, c), not widget(k, y).
tab_from(-1, false) :- keypress(_, "tab"), not any_focus(1).
view tab_to(j: int)
tab_to(min(j)) :- tab_from(i, false), tabbable(_, _, j), j > i.
tab_to(max(j)) :- tab_from(i, true), tabbable(_, _, j), j < i.
view tab_moves(n: int)
tab_moves(1) :- tab_to(_).
next focused(k, y) :- tab_to(j), tabbable(k, y, j).

// typing into the field with the focus
view fval(k: str, y: int, v: str)
fval(k, y, v) :- focused(k, y), textfield(k, y), typed_value(k, y, v).
fval(k, y, "") :- focused(k, y), textfield(k, y), not typed_value(k, y, _).

fn drop_last(v: str) =
  join((fold glyphs(v) from (true, nil<str>) with (g, acc) => if acc.0 then (false, acc.1) else (false, g :: acc.1)).1).

view new_edit(k: str, y: int, v: str)
new_edit(k, y, v ++ s) :- typed(_, s), fval(k, y, v), not eattr(k, y, "readonly", _), not eattr(k, y, "disabled", _).
new_edit(k, y, drop_last(v)) :- keypress(_, "backspace"), fval(k, y, v), not eattr(k, y, "readonly", _),
  not eattr(k, y, "disabled", _).
new_edit(k, y, v) :- settext(_, k, y, v).
view cleared(k: str, y: int)
cleared(k, y) :- submit_form(fk, fy), anc(k, y, fk, fy).
next edit(k, y, v) :- new_edit(k, y, v), not cleared(k, y).
next edit(k, y, v) :- edit(k, y, v), el(k, y), not new_edit(k, y, _), not cleared(k, y).

// a field drawn with data-edit reports its text as it changes
output app_edited(kind: str, key: int, value: str, start: int, end: int)
app_edited(k, y, v, len(v), len(v)) :- new_edit(k, y, v), eattr(k, y, "data-edit", _).

// keys an element with the focus lists in data-keys
output app_keydown(kind: str, key: int, combo: str)
app_keydown(k, y, c) :- keypress(_, c), listed_key(k, y, c).
view listed_key(k: str, y: int, c: str)
listed_key(k, y, c) :- keypress(_, c), focused(k, y), eattr(k, y, "data-keys", ks), w in words(ks), w == c.

// Widgets (custom elements, like ol-term) are drawn by the host into the
// page; it hears where each is, and what is typed while one has the focus
// (keys it lists in data-keys stay the app's).
view widget(k: str, y: int)
widget(k, y) :- etag(k, y, t), contains(t, "-").
// (a terminal: data-term="ID", its screen the terminal program's page, put in it by the host)
widget(k, y) :- eattr(k, y, "data-term", _).
// a widget's screen: the font of the element in it (its font, size and line
// height) and its content box (the host works out its size in cells)
output widget_cell(kind: str, key: int, font: int, size: int, lh: int, cw: int, ch: int)
widget_cell(k, y, font_id(f), f.fs, line_px(f.lhk, f.fs, f.mono), w - r.bl - r.br - px(r.pl, f0.fs, w) - px(r.pr, f0.fs, w),
  h - r.bt - r.bb - px(r.pt, f0.fs, w) - px(r.pb, f0.fs, w)) :-
  widget(k, y), par(c, cy, k, y), box(c, cy, c, 0), fnt(c, cy, f), fnt(k, y, f0), blr(k, y, r), geo(k, y, _, _, w, h).
// the widget with the keyboard focus
output widget_focused(kind: str, key: int)
widget_focused(k, y) :- focused(k, y), widget(k, y).
// where it is, its place in the paint order (the host draws it over the
// element's own background, under what is painted after it) and its clip
output widget_geo(kind: str, key: int, z: int, x: int, y: int, w: int, h: int, cx0: int, cy0: int, cx1: int, cy1: int)
widget_geo(k, y, z, x, yy, w, h, x0, y0, x1, y1) :- widget(k, y), drawn(k, y, z, x, yy, w, h, _, x0, y0, x1, y1).
output widget_typed(kind: str, key: int, s: str)
widget_typed(k, y, s) :- typed(_, s), focused(k, y), widget(k, y).
// the pointer on a widget: pressed on it (phase 0), moved while pressed on
// it (1), let go (2); where, against the widget's box
output widget_pointer(kind: str, key: int, phase: int, x: int, y: int)
widget_pointer(wk, wy, 0, px - x, py - yy) :- press(_, _, _), at(px, py), hitel(hk, hy), selfanc(hk, hy, wk, wy),
  widget(wk, wy), geo(wk, wy, x, yy, _, _).
widget_pointer(wk, wy, 1, px - x, py - yy) :- mouse(_, _, _), at(px, py), pressed(pk, pky), selfanc(pk, pky, wk, wy),
  widget(wk, wy), geo(wk, wy, x, yy, _, _).
widget_pointer(wk, wy, 2, px - x, py - yy) :- release(_, _, _), at(px, py), pressed(pk, pky), selfanc(pk, pky, wk, wy),
  widget(wk, wy), geo(wk, wy, x, yy, _, _).

// the wheel over a widget (or something in it) is the widget's
output widget_wheel(kind: str, key: int, dy: int)
widget_wheel(k, y, dy) :- wheel(_, _, _, dy), hitel(hk, hy), selfanc(hk, hy, k, y), widget(k, y).
output widget_key(kind: str, key: int, combo: str)
widget_key(k, y, c) :- keypress(_, c), focused(k, y), widget(k, y), not listed_key(k, y, c).

// the wheel scrolls the nearest box under the pointer that has more content than room
view scand(b: str, y: int, d: int)
scand(sb, sy, d) :- wheel(_, _, _, _), hit(b, y), bself(b, y, sb, sy), extent(sb, sy, c, r), c > r, bdepth(sb, sy, d).
view sdeep(d: int)
sdeep(max(d)) :- scand(_, _, d).
view starget(b: str, y: int)
starget(b, y) :- scand(b, y, d), sdeep(d).
view cur_scroll(b: str, y: int, off: int)
cur_scroll(b, y, o) :- scrolled(b, y, o).
cur_scroll(b, y, 0) :- extent(b, y, _, _), not scrolled(b, y, _).
next scrolled(b, y, max2(0, min2(o + dy * 100, c - r))) :- wheel(_, _, _, dy), starget(b, y), extent(b, y, c, r), cur_scroll(b, y, o).
next scrolled(b, y, max2(0, min2(o, c - r))) :- scrolled(b, y, o), not starget(b, y), extent(b, y, c, r).

// the pointer's shape over what it is on
output cursor(name: str)
cursor(v) :- hit(b, y), ipv(b, y, "cursor", v).
cursor("text") :- hit(b, y), box(b, y, k, _), textfield(k, y), not ipv(b, y, "cursor", _).

// draw again at once: what is hovered, pressed or focused changed, so styles may have
output again(n: int)
again(1) :- at(px, py), hmoved(_, _, _, x0, y0, x1, y1), px >= x0, px < x1, py >= y0, py < y1, not hold_hover(1).
again(1) :- press(_, _, _).
again(1) :- release(_, _, _).
again(1) :- leave(_).
again(1) :- typed(_, _), not widget_focus(1).
again(1) :- keypress(_, _), not widget_focus(1).
view widget_focus(n: int)
widget_focus(1) :- focused(k, y), widget(k, y).
again(1) :- wheel(_, _, _, _).
again(1) :- dwell(_).
again(1) :- settext(_, _, _, _).

// windowing, after the draw: where each windowed row is against what its
// layers let through (top, bottom; the band seen), which rows the next draw
// has in full, and what it knows of their heights
view wspan(k: str, y: int, t: int, b: int, v0: int, v1: int)
wspan(k, y, yy, yy + h, 0, vh) :- wrow(k, y), box(k, y, k, 0), geo(k, y, _, yy, _, h), not ldepth(k, y, _), vp(_, vh).
wspan(k, y, yy - s, yy + h - s, vy0, vy1) :- wrow(k, y), box(k, y, k, 0), geo(k, y, _, yy, _, h), blayer(k, y, lk, ly),
  lvis(lk, ly, _, vy0, _, vy1), soff(k, y, s).
view wwant(k: str, y: int)
wwant(k, y) :- wspan(k, y, t, b, v0, v1), t < v1 + win_near(), b > v0 - win_near().
view wload(k: str, y: int)
wload(k, y) :- wspan(k, y, t, b, v0, v1), t < v1 + win_ahead(), b > v0 - win_ahead().
view wkeep(k: str, y: int)
wkeep(k, y) :- wspan(k, y, t, b, v0, v1), t < v1 + win_far(), b > v0 - win_far().
view wtrig(n: int)
wtrig(1) :- wwant(k, y), skip(k, y).
next st_wseen(k, y) :- wrow(k, y).
next st_wshow(k, y) :- wwant(k, y).
next st_wshow(k, y) :- wload(k, y), wtrig(1).
next st_wshow(k, y) :- wkeep(k, y), not skip(k, y).
next st_wpin(a, ay) :- sneed(k, y), selfanc(k, y, a, ay), wrow(a, ay).
view wfull(k: str, y: int, pk: str, py: int, h: int)
wfull(k, y, pk, py, h) :- wcand(k, y, pk, py, _), not skip(k, y), box(k, y, k, 0), geo(k, y, _, _, _, h).
next st_wh(k, y, h) :- wfull(k, y, _, _, h).
next st_wh(k, y, h) :- skip(k, y), st_wh(k, y, h).
view wmeas(pk: str, py: int, h: int)
wmeas(pk, py, max(h)) :- wfull(_, _, pk, py, h).
next st_west(pk, py, h) :- wmeas(pk, py, h).
next st_west(pk, py, h) :- st_west(pk, py, h), wbig(pk, py), not wmeas(pk, py, _).
// a skipped row is near what is seen: drawn again, with it in full
again(1) :- wtrig(1).

// ---------- dragging ----------
//
// An element drawn with data-drag-out can be dragged: pressed on (not on a
// field in it) and moved more than 6 px. Taken out of the window, the app
// hears dragged_out (once); let go over an element drawn with data-drop
// (not the dragged one, nor in it), it hears dropped, with where on the
// target it landed: data-drop lists "before after" (its halves) or "left
// center right" (thirds). While it is dragged, the element has the class
// ol-dragging, the root ol-drag-active, and the target under it
// data-drop-at; a label follows the pointer.

state drag(k: str, y: int, x0: int, y0: int)   // pressed on a draggable element, there
state dragging(n: int)                         // and moved away
state drag_out(n: int)                         // and taken out of the window
state drop_hover(k: str, y: int, at: str)      // the target it is over

view drag_src(k: str, y: int, d: int)
drag_src(k, y, d) :- press(_, _, _), hitel(hk, hy), selfanc(hk, hy, k, y), eattr(k, y, "data-drag-out", _), depth(k, y, d).
view drag_deep(d: int)
drag_deep(max(d)) :- drag_src(_, _, d).
view on_field(n: int)
on_field(1) :- hitel(hk, hy), selfanc(hk, hy, f, fy), etag(f, fy, t), t == "input" || t == "textarea" || t == "select".
next drag(k, y, px, py) :- drag_src(k, y, d), drag_deep(d), at(px, py), not on_field(1).
next drag(k, y, x0, y0) :- drag(k, y, x0, y0), not release(_, _, _), not press(_, _, _), el(k, y).

view moved_far(n: int)
moved_far(1) :- drag(_, _, x0, y0), at(px, py), max2(px - x0, x0 - px) + max2(py - y0, y0 - py) > 600.
view now_dragging(n: int)
now_dragging(1) :- dragging(1).
now_dragging(1) :- moved_far(1).
next dragging(1) :- now_dragging(1), drag(_, _, _, _), not release(_, _, _), not press(_, _, _).

view outside(n: int)
outside(1) :- at(px, py), vp(w, h), px < 0 || py < 0 || px >= w || py >= h.
output app_dragged_out(kind: str, key: int)
app_dragged_out(k, y) :- now_dragging(1), drag(k, y, _, _), outside(1), not drag_out(1).
next drag_out(1) :- app_dragged_out(_, _).
next drag_out(1) :- drag_out(1), not release(_, _, _), not press(_, _, _).

fn has_word(s: str, w: str) = fold words(s) from false with (x, b) => b || x == w.
fn zone(zones: str, f: int) =
  if has_word(zones, "before") || has_word(zones, "after") then (if f < 5000 then "before" else "after")
  else if f < 3333 then "left" else if f > 6666 then "right" else "center".

view drop_cand(k: str, y: int, d: int)
drop_cand(k, y, d) :- now_dragging(1), not outside(1), not drag_out(1), hitel(hk, hy), selfanc(hk, hy, k, y),
  eattr(k, y, "data-drop", _), depth(k, y, d), drag(sk, sy, _, _), k != sk || y != sy, not anc(k, y, sk, sy).
view drop_deep(d: int)
drop_deep(max(d)) :- drop_cand(_, _, d).
view drop_at(k: str, y: int, at: str)
drop_at(k, y, a) :- drop_cand(k, y, d), drop_deep(d), eattr(k, y, "data-drop", zs), geo(k, y, x, _, w, _), at(px, _),
  w > 0, a = zone(zs, (px - x) * 10000 / w), has_word(zs, a).
next drop_hover(k, y, a) :- drop_at(k, y, a), not release(_, _, _).

output app_dropped(kind: str, key: int, onto: str, onto_key: int, at: str)
app_dropped(k, y, tk, ty, a) :- release(_, _, _), now_dragging(1), not drag_out(1), drag(k, y, _, _), drop_at(tk, ty, a).

// the label that follows the pointer
view ghost(label: str, hint: str)
ghost(l, h) :- now_dragging(1), not outside(1), drag(k, y, _, _), ghost_label(k, y, l), ghost_hint(k, y, h).
view ghost_label(k: str, y: int, s: str)
ghost_label(k, y, s) :- drag(k, y, _, _), eattr(k, y, "data-drag-label", s).
ghost_label(k, y, s) :- drag(k, y, _, _), not eattr(k, y, "data-drag-label", _), etext(k, y, s).
ghost_label(k, y, "") :- drag(k, y, _, _), not eattr(k, y, "data-drag-label", _), not has_text(k, y).
view ghost_hint(k: str, y: int, s: str)
ghost_hint(k, y, s) :- drag(k, y, _, _), eattr(k, y, "data-drag-hint", s).
ghost_hint(k, y, "Drop outside the window to open it in a new one") :- drag(k, y, _, _), not eattr(k, y, "data-drag-hint", _).

fn ghost_z() = 4000000000000.
fill(ghost_z(), px + 1400, py + 1200, 28000, 5600, rgba(23, 28, 40, 245), 1000, 0, 0, w, h) :- ghost(_, _), at(px, py),
  vp(w, h), w > 0, h > 0.
stroke(ghost_z() + 1, px + 1400, py + 1200, 28000, 5600, 100, rgba(245, 192, 111, 140), 1000, 0, 0, w, h) :- ghost(_, _),
  at(px, py), vp(w, h), w > 0, h > 0.
text_run(ghost_z() + 2, px + 2700, py + 2000, 1800, l, 1, 1300, rgba(223, 228, 236, 255), false, px + 1400, 0, px + 29400, h, 0) :-
  ghost(l, _), at(px, py), vp(w, h), h > 0, px + 1400 >= 0, w > 0.
text_run(ghost_z() + 2, px + 2700, py + 3800, 1600, hint, 0, 1100, rgba(154, 163, 178, 255), false, px + 1400, 0, px + 29400, h, 0) :-
  ghost(_, hint), at(px, py), vp(w, h), h > 0, px + 1400 >= 0, w > 0.

// ---------- tooltips ----------
//
// The pointer rests: the title of the element under it (or of the nearest
// element around it that has one) is shown by the pointer until it moves.

state tip(n: int)
next tip(1) :- dwell(_).
next tip(1) :- tip(1), not moved(1).

view tip_cand(s: str, d: int)
tip_cand(s, d) :- hovered(k, y), selfanc(k, y, a, ay), eattr(a, ay, "title", s), s != "", depth(a, ay, d).
view tip_deep(d: int)
tip_deep(max(d)) :- tip_cand(_, d).
view tip_text(s: str)
tip_text(s) :- tip(1), not dragging(1), tip_cand(s, d), tip_deep(d).

// where: below and right of the pointer, inside the window (its width
// guessed from its characters: the host has not measured them)
view tip_box(x: int, y: int, w: int, s: str)
tip_box(min2(px + 1000, vw - w - 400), min2(py + 2000, vh - 2800), w, s) :- tip_text(s), pointer(px, py), vp(vw, vh),
  w = min2(length(s) * 640 + 1800, 42000).
fn tip_z() = 4100000000000.
fill(tip_z(), x, y, w, 2600, rgba(23, 28, 40, 245), 600, 0, 0, vw, vh) :- tip_box(x, y, w, _), vp(vw, vh), vw > 0, vh > 0.
stroke(tip_z() + 1, x, y, w, 2600, 100, rgba(74, 90, 120, 255), 600, 0, 0, vw, vh) :- tip_box(x, y, w, _), vp(vw, vh),
  vw > 0, vh > 0.
text_run(tip_z() + 2, x + 900, y + 400, 1800, s, 0, 1200, rgba(223, 228, 236, 255), false, 0, 0, vw, vh, 0) :-
  tip_box(x, y, _, s), vp(vw, vh), vw > 0, vh > 0.

// ---------- what is proved of the renderer ----------
//
// ol build proves these for every run, before the host gets the renderer
// (LANGUAGE.md, "Properties"): whatever page an app draws, and whatever the
// pointer and keyboard do.

// Only what is on the page is drawn: every box belongs to an element of the
// page whose parents lead to the root (as ol-dom.js leaves out the others).
always pbox(k, y, pe) => el(k, y).
always box(b, y, k, kind) => el(k, y).

// The app hears of a click only on a clickable element (a button, a link, a
// checkbox, an element drawn with data-click), the one the button went down
// on or the nearest such one around it, when the button comes up over it or
// over something inside it.
always ccand(k, y, d) => clickable(k, y).
always ctarget(k, y) => clickable(k, y).
always released_on(k, y) => ctarget(k, y) && clickable(k, y).
always app_click(k, y) => released_on(k, y) && clickable(k, y).

// A submission is of a form, from its submit button or Enter in its input,
// and its fields are elements of the page.
always form_of(k, y, fk, fy) => etag(fk, fy, "form").
always submit_form(k, y) => etag(k, y, "form").
always app_submitted(k, y) => submit_form(k, y) && etag(k, y, "form").

// Typed text goes only into the text field that has the focus (or a field
// whose text the app itself sets), and keys only to the element with the focus.
always fval(k, y, v) => focused(k, y) && textfield(k, y).
always new_edit(k, y, v) => fval(k, y, _) || settext(_, k, y, v).
always app_edited(k, y, v, s, e) => new_edit(k, y, v) && eattr(k, y, "data-edit", _).
always app_keydown(k, y, c) => listed_key(k, y, c) && keypress(_, c).
always listed_key(k, y, c) => focused(k, y).
always widget_typed(k, y, s) => focused(k, y) && widget(k, y).
always widget_key(k, y, c) => focused(k, y) && widget(k, y).
always widget_wheel(k, y, dy) => widget(k, y).
always widget_pointer(k, y, ph, x, yy) => widget(k, y).

// The focus moves only to an element that can take it, or one drawn with
// autofocus; otherwise it stays where it was.
always fcand(k, y, d) => focusable(k, y).
always tabbable(k, y, j) => focusable(k, y).
always next focused(k, y) => fcand(k, y, _) || focused(k, y) || eattr(k, y, "autofocus", _) || tabbable(k, y, _).

// The box the pointer is on contains it, inside every clip above the box
// (and only a box that is drawn, the last drawn there, is under it).
always under(b, y, k, z, px, py, x0, y0, x1, y1) =>
  px >= x0 && px < x1 && py >= y0 && py < y1 && lasthit(b, y, k, z, x0, y0, x1, y1).

// A scroll offset is never negative.
always next scrolled(b, y, off) => off >= 0.

// A drop is of the element being dragged, onto a drop target that is not it
// nor in it, at a place the target lists.
always drop_cand(k, y, d) => eattr(k, y, "data-drop", _).
always drop_at(k, y, a) => drop_cand(k, y, _).
always app_dropped(k, y, tk, ty, a) => drag(k, y, _, _) && drop_at(tk, ty, a).

// Everything drawn has a clip that is not empty and starts inside the window.
always clip(b, y, x0, y0, x1, y1) => x0 >= 0 && y0 >= 0.
// Besides checking these boundaries, named properties keep the compiler
// from unfolding their stable joins into outputs on every visibility change.
always paintgeom(b, y, z, x, yy, w, h, x0, y0, x1, y1) => x0 >= 0 && y0 >= 0 && x0 < x1 && y0 < y1.
always layerpaint(b, y, z, lk, ly) => ldepth(b, y, _) && blayer(b, y, lk, ly).
always shown(b, y) => box(b, y, _, _).
always drawn(b, y, z, x, yy, w, h, o, x0, y0, x1, y1) => x0 >= 0 && y0 >= 0 && x0 < x1 && y0 < y1.
always fill(z, x, y, w, h, c, r, x0, y0, x1, y1) => x0 >= 0 && y0 >= 0 && x0 < x1 && y0 < y1.
always stroke(z, x, y, w, h, bw, c, r, x0, y0, x1, y1) => x0 >= 0 && y0 >= 0 && x0 < x1 && y0 < y1.
always text_run(z, x, y, lh, s, f, sz, c, esc, x0, y0, x1, y1, _) => x0 >= 0 && y0 >= 0 && x0 < x1 && y0 < y1.
always widget_geo(k, y, z, x, yy, w, h, x0, y0, x1, y1) => widget(k, y) && x0 >= 0 && y0 >= 0 && x0 < x1 && y0 < y1.
