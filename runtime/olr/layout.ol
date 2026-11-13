// layout.ol: the layout passes of olr.ol (functions only; the types they
// use are named in olr.ol).
//
// Each pass is a fold over the boxes in document order, with a stack of the
// boxes open above the current one; the stack's head is the innermost. Folds
// are right folds (they see a list's last element first): a top-down pass
// folds over the boxes listed last to first, a bottom-up pass over them
// listed first to last.

// ---------- stacks ----------

fn inh_keep(st: list<(int, inh_t)>, d: int) = fold st from nil<(int, inh_t)> with (f, acc) => if f.0 < d then f :: acc else acc.
fn inh_top(st: list<(int, inh_t)>, dflt: inh_t) = fold st from dflt with (f, acc) => f.1.

// ---------- pass 1, top down: inherited text properties ----------

fn root_inh() = (fs: 1600, lhk: (0, 0), mono: false, wt: 400, ital: false, ws: 0, ta: 0, tt: 0, ls: 0).

// a line height: normal, a number of font sizes, or a length (already px);
// normal is the font's own, as a browser takes it: its ascent and descent
// each rounded to pixels (the host's sans-serif, Segoe UI Variable: 2210 and
// 514 of 2048; its monospace, Cascadia Mono: 1900 and 480; no line gap)
fn round_px(v: int) = (v + 50) / 100 * 100.
fn line_px(lhk: (int, int), fs: int, mono: bool) =
  if lhk.0 == 0 then
    (if mono then round_px(fs * 1900 / 2048) + round_px(fs * 480 / 2048)
     else round_px(fs * 2210 / 2048) + round_px(fs * 514 / 2048))
  else if lhk.0 == 1 then fs * lhk.1 / 100 else lhk.1.

fn inherit(r: lrec_t, p: inh_t) =
  let fs = if r.fs.0 then px(r.fs.1, p.fs, p.fs) else p.fs in
  (fs: fs,
   lhk: (if !r.lh.0 then p.lhk
         else if r.lh.1.0.0 == 0 then (0, 0)
         else if r.lh.1.0.0 == 1 then (1, r.lh.1.0.1)
         else (2, px(r.lh.1.1, fs, fs))),
   mono: if r.mono.0 then r.mono.1 else p.mono,
   wt: if r.wt.0 then r.wt.1 else p.wt,
   ital: if r.ital.0 then r.ital.1 else p.ital,
   ws: if r.ws.0 then r.ws.1 else p.ws,
   ta: if r.ta.0 then r.ta.1 else p.ta,
   tt: if r.tt.0 then r.tt.1 else p.tt,
   ls: if r.ls.0 then px(r.ls.1, fs, 0) else p.ls).

fn pass1(l: list<(int, item1_t)>) =
  (fold l from (nil<(int, inh_t)>, nil<(str, int, inh_t)>) with (e, acc) =>
     let x = e.1 in
     let st = inh_keep(acc.0, x.d) in
     let me = inherit(x.r, inh_top(st, root_inh())) in
     ((x.d, me) :: st, (x.b, x.y, me) :: acc.1)).1.

// ---------- text ----------

// the words of a run of glyphs (glyph, width in 1/1000 em), widths in 1/100 px
// at font size fs with letter spacing ls; nowrap: one word (between breaks)
fn words_of(gl: list<(int, (str, int))>, fs: int, ls: int, nowrap: bool, pre: bool, brk: bool) =
  // (pre: white-space pre-wrap, a run of spaces kept: the spaces past the
  // first go at the start of the word after them, and those before the first
  // word too, those after the last are a word; the last word found is held as
  // lw, as the spaces before it come after it, the glyphs being seen last first.
  // brk: white-space pre, pre-wrap or pre-line, a newline is a word of its
  // own, brk_word(), where a line ends; else it is a space, as a tab is)
  let r = fold gl from (cur: nil<str>, cw: 0, out: nil<(str, int)>, lw: "", lwid: 0, has: false, sep: false, sw: 0)
    with (x, a) =>
    let g0 = x.1.0 in
    let g = if !brk && (g0 == "\n" || g0 == "\t") then " " else g0 in
    let w = x.1.1 * fs / 1000 + ls in
    // (spaces just after the newline, before the word that followed: the first too)
    let lw1 = if pre && a.sep && a.cur == nil<str> then " " ++ a.lw else a.lw in
    let lwid1 = if pre && a.sep && a.cur == nil<str> then a.lwid + a.sw else a.lwid in
    if g == "\n" then
      (cur: nil<str>, cw: 0,
       out: (if a.cur != nil<str> then (join(a.cur), a.cw) :: (if a.has then (a.lw, a.lwid) :: a.out else a.out)
             else if a.has then (lw1, lwid1) :: a.out else a.out),
       lw: brk_word(), lwid: 0, has: true, sep: false, sw: a.sw)
    else
    // (a hyphen with more of the word after it: the word may break after it;
    // the part up to it ends with glued(), and goes on the line before the next
    // part with no space)
    if g == "-" && !nowrap && a.cur != nil<str> then
      (cur: [g, glued()], cw: w, out: (if a.has then (a.lw, a.lwid) :: a.out else a.out), lw: join(a.cur), lwid: a.cw,
       has: true, sep: false, sw: a.sw)
    else if g == " " && !nowrap then
      (if a.cur != nil<str> then
         (cur: nil<str>, cw: 0, out: (if a.has then (a.lw, a.lwid) :: a.out else a.out), lw: join(a.cur), lwid: a.cw,
          has: true, sep: true, sw: w)
       else if pre && a.sep then
         (cur: a.cur, cw: 0, out: a.out, lw: " " ++ a.lw, lwid: a.lwid + w, has: a.has, sep: true, sw: a.sw)
       // (spaces at the end: a word of their own)
       else if pre then (cur: g :: a.cur, cw: a.cw + w, out: a.out, lw: a.lw, lwid: a.lwid, has: a.has, sep: false, sw: a.sw)
       else a)
    else (cur: g :: a.cur, cw: a.cw + w, out: a.out, lw: a.lw, lwid: a.lwid, has: a.has, sep: false, sw: a.sw) in
  let out = if !r.has then r.out
            else if pre && r.sep && r.cur == nil<str> then (" " ++ r.lw, r.lwid + r.sw) :: r.out
            else (r.lw, r.lwid) :: r.out in
  if r.cur == nil<str> then out else (join(r.cur), r.cw) :: out.

fn space_w(gl: list<(int, (str, int))>, fs: int, ls: int) =
  fold gl from fs * 28 / 100 + ls with (x, acc) => if x.1.0 == " " then x.1.1 * fs / 1000 + ls else acc.

fn sum_w(ws: list<(str, int)>, space: int) =
  let r = fold ws from (0, 0, 0) with (x, acc) =>
    if x.0 == brk_word() then (0, 0, max2(acc.1.1, seg_w(acc.0, acc.1.0, space)))
    else (acc.0 + x.1 - (if ends_with(x.0, glued()) then space else 0), acc.1.0 + 1, acc.1.1) in
  max2(r.1.1, seg_w(r.0, r.1.0, space)).
fn seg_w(w: int, n: int, space: int) = w + (if n > 0 then (n - 1) * space else 0).
// a forced line break (a newline in pre text), as a word
fn brk_word() = "\n".
fn has_brk(ws: list<(str, int)>) = fold ws from false with (x, b) => b || x.0 == brk_word().

// the end of the part of a word before a break after a hyphen (an escape
// character, which text never has: dropped from the lines)
fn glued() = "\e".
fn unglued(s: str) = if ends_with(s, glued()) then take(s, len(s) - len(glued())) else s.

fn max_w(ws: list<(str, int)>) = fold ws from 0 with (x, acc) => if x.1 > acc then x.1 else acc.

// lines of words (given last to first) in avail: (lines as (index, text,
// width), how many)
fn wrap(rwords: list<(str, int)>, space: int, avail: int, nowrap: bool) =
  let r = fold rwords from (n: 0, cur: "", cw: -1, out: nil<(int, str, int)>, hb: false) with (x, a) =>
    let g = ends_with(a.cur, glued()) in
    let sp = if g then 0 else space in
    if x.0 == brk_word() then (n: a.n + 1, cur: "", cw: -1, out: (a.n, unglued(a.cur), max2(a.cw, 0)) :: a.out, hb: true)
    else if a.cw < 0 then (n: a.n, cur: x.0, cw: x.1, out: a.out, hb: a.hb)
    else if nowrap || a.cw + sp + x.1 <= avail then
      (n: a.n, cur: unglued(a.cur) ++ (if g then "" else " ") ++ x.0, cw: a.cw + sp + x.1, out: a.out, hb: a.hb)
    else (n: a.n + 1, cur: x.0, cw: x.1, out: (a.n, unglued(a.cur), a.cw) :: a.out, hb: a.hb) in
  if r.cw < 0 && !r.hb then (nil<(int, str, int)>, 0)
  else ((r.n, unglued(r.cur), max2(r.cw, 0)) :: r.out, r.n + 1).

// ---------- pass 2, bottom up: intrinsic sizes ----------

// (nmb: the most an item's negative bottom margin takes it past the bottom)
fn no_kids() = (n: 0, smax: 0, mmax: 0, mmin: 0, smin: 0, sih: 0, mih: 0, inl: 0, blk: 0, rb: 0, cb: 0, g: 0, srb: 0, scb: 0, ninl: 0, nmb: 0, nam: 0).

fn agg_keep(st: list<(int, kagg_t)>, d: int) = fold st from nil<(int, kagg_t)> with (f, acc) => if f.0 <= d then f :: acc else acc.
fn agg_kids(st: list<(int, kagg_t)>, d: int) = fold st from no_kids() with (f, acc) => if f.0 == d + 1 then f.1 else acc.

fn max2(a: int, b: int) = if a > b then a else b.
fn min2(a: int, b: int) = if a < b then a else b.
// a division and a remainder that say what 0 gives (as ol's / and % do: 0, and x)
fn div0(x: int, d: int) = if d == 0 then 0 else x / d.
fn mod0(x: int, d: int) = if d == 0 then x else x % d.

fn is_set(l: len_t) = l.0 == u_px() || l.0 == u_em() || l.0 == u_rem() || (l.0 == u_lin() && lin_pct(l.1) == 0).

// a box's own sizes from its children's: (min width, max width, height at max width)
fn own_sizes(x: item2_t, k: kagg_t) =
  let r = x.r in
  let fs = x.fs in
  let hor = px(r.pl, fs, -1) + px(r.pr, fs, -1) + r.bl + r.br in
  let ver = px(r.pt, fs, -1) + px(r.pb, fs, -1) + r.bt + r.bb in
  let gaps_c = px(r.cgap, fs, -1) * max2(k.n - 1, 0) in
  let gaps_r = px(r.rgap, fs, -1) * max2(k.n - 1, 0) in
  let flex = r.disp == 4 || r.disp == 5 in
  let grid = r.disp == 6 || r.disp == 7 in
  let row = flex && r.dir == 0 in
  let content =
    if r.disp == 10 then (x.txt.min, x.txt.total, x.txt.lh)
    else if row then (if r.wrap then k.mmin else k.smin + gaps_c, k.smax + gaps_c, k.mih)
    else if flex then (k.mmin, k.mmax, k.sih + gaps_r)
    else if grid then
      (let nc = max2(1, ints_len_l(r.gcols)) in
       (k.mmin, (if nc > 1 then k.mmax * nc + px(r.cgap, fs, -1) * (nc - 1) else k.mmax),
        div0((k.sih + gaps_r) * 1, nc)))
    else (k.mmin, max2(k.blk, k.inl), (if k.ninl == k.n then k.mih else k.sih)) in
  let bb = r.bbox in
  let ew = if is_set(r.w) then px(r.w, fs, -1) + (if bb then 0 else hor) else -1 in
  let eh = if is_set(r.h) then px(r.h, fs, -1) + (if bb then 0 else ver) else -1 in
  // (min-width and max-width, min-height and max-height, where they are lengths)
  let lo = if is_set(r.minw) then px(r.minw, fs, -1) + (if bb then 0 else hor) else 0 in
  let hi = if is_set(r.maxw) then px(r.maxw, fs, -1) + (if bb then 0 else hor) else -1 in
  let loh = if is_set(r.minh) then px(r.minh, fs, -1) + (if bb then 0 else ver) else 0 in
  let hih = if is_set(r.maxh) then px(r.maxh, fs, -1) + (if bb then 0 else ver) else -1 in
  let maxw = clamp_w(if ew >= 0 then ew else content.1.0 + hor, lo, hi) in
  let minw = clamp_w(if ew >= 0 then ew else content.0 + hor, lo, hi) in
  let ih = clamp_w(if eh >= 0 then eh else content.1.1 + ver, loh, hih) in
  (minw, maxw, ih).

fn ints_len_l(l: list<len_t>) = fold l from 0 with (x, n) => n + 1.

fn pass2(l: list<(int, item2_t)>) =
  (fold l from (nil<(int, kagg_t)>, nil<(str, int, (int, int, int), kagg_t)>) with (e, acc) =>
     let x = e.1 in
     let k = agg_kids(acc.0, x.d) in
     let st = agg_keep(acc.0, x.d) in
     let s = own_sizes(x, k) in
     let r = x.r in
     let fs = x.fs in
     let mh = px(r.ml, fs, -1) + px(r.mr, fs, -1) in
     let mv = px(r.mt, fs, -1) + px(r.mb, fs, -1) in
     let rb = (if is_set(r.basis) then px(r.basis, fs, -1) else s.1.0) + mh in
     let cb = (if is_set(r.basis) then px(r.basis, fs, -1) else s.1.1) + mv in
     let out = r.pos >= 2 || r.disp == 0 in
     let inl = is_inline(r.disp) in
     // what this box adds to its parent's sums
     let p = fold st from no_kids() with (f, a) => if f.0 == x.d then f.1 else a in
     let p2 =
       if out then p
       else (n: p.n + 1, smax: p.smax + s.1.0 + mh, mmax: max2(p.mmax, s.1.0 + mh), mmin: max2(p.mmin, s.0 + mh),
             smin: p.smin + s.0 + mh, sih: p.sih + s.1.1 + mv, mih: max2(p.mih, s.1.1 + mv),
             inl: (if inl then p.inl + s.1.0 + mh else p.inl), blk: (if inl then p.blk else max2(p.blk, s.1.0 + mh)),
             rb: p.rb + rb, cb: p.cb + cb, g: p.g + r.grow, srb: p.srb + r.shrink * rb / 100,
             scb: p.scb + r.shrink * cb / 100, ninl: (if inl then p.ninl + 1 else p.ninl),
             nmb: max2(p.nmb, 0 - px(r.mb, fs, -1)),
        nam: p.nam + (if r.ml.0 == u_auto() then 1 else 0) + (if r.mr.0 == u_auto() then 1 else 0)) in
     let rest = fold st from nil<(int, kagg_t)> with (f, a) => if f.0 == x.d then a else f :: a in
     ((x.d, p2) :: rest, (x.b, x.y, s, k) :: acc.1)).1.

// ---------- pass 3, top down: boxes ----------
//
// A frame is a box being laid out: where it is (relative to its parent's
// border box), its size as far as known, and a cursor for its children. A
// box's height is known when it closes; its parent then moves its cursor on,
// and lines (and grid rows, and flex lines) are aligned when they end.

fn auto_i() = -999999999.

fn no_out() = (lays: nil<(str, int, int, int, int, int)>, shifts: nil<(str, int, int, int)>, fixes: nil<(str, int, int)>,
               lines: nil<(str, int, int, int, int, str, int)>, ext: nil<(str, int, int, int)>).

fn add_shift(o: out_t, b: str, y: int, dx: int, dy: int) =
  if dx == 0 && dy == 0 then o
  else (lays: o.lays, shifts: (b, y, dx, dy) :: o.shifts, fixes: o.fixes, lines: o.lines, ext: o.ext).

fn add_fix(o: out_t, b: str, y: int, h: int) =
  (lays: o.lays, shifts: o.shifts, fixes: (b, y, h) :: o.fixes, lines: o.lines, ext: o.ext).

fn with_cur(p: frame_t, c: cur_t) = (f: p.f, c: c, cols: p.cols, rows: p.rows).

// a flex column of known height, centered or at the end, and nothing in it
// grows: its items move down when it closes, by the room their heights (not
// known before: text wraps) leave
fn late_jc(mode: int, jc: int, grow: int, hdef: int) = mode == 2 && (jc == 1 || jc == 2) && grow == 0 && hdef >= 0.

// Block margins collapse (in a flow): two that meet are the larger (the
// most negative of two negative ones; a sum of one of each). A flow's
// cursor keeps the last block's bottom margin pending (pm): the next block's
// top margin collapses with it, a line puts it in first, and it goes through
// the box's bottom when nothing (padding, a border, a set height, a box
// laid out apart) is in the way.
fn collapse(a: int, b: int) = if a >= 0 && b >= 0 then max2(a, b) else if a < 0 && b < 0 then min2(a, b) else a + b.
// (the pending margin put in: the cursor where a line starts)
fn settle(p: frame_t) =
  let c = p.c in
  if c.pm == 0 then p
  else with_cur(p, (cx: c.cx, cy: c.cy + c.pm, lineh: c.lineh, line: c.line, n: c.n, gcol: c.gcol, grow: c.grow,
                    rowy: c.rowy, rowh: c.rowh, abs: c.abs, pm: 0, fb: c.fb)).

// a run of text's first baseline: half the leading its line height leaves
// (rounded down to a pixel), then the font's ascent (rounded: line_px)
fn asc_px(fs: int, mono: bool) = if mono then round_px(fs * 1900 / 2048) else round_px(fs * 2210 / 2048).
fn text_baseline(lh: int, fs: int, mono: bool) = (lh - line_px((0, 0), fs, mono)) / 2 / 100 * 100 + asc_px(fs, mono).
fn with_fb(c: cur_t, fb: int) =
  (cx: c.cx, cy: c.cy, lineh: c.lineh, line: c.line, n: c.n, gcol: c.gcol, grow: c.grow, rowy: c.rowy, rowh: c.rowh,
   abs: c.abs, pm: c.pm, fb: fb).

fn cur0(cx: int, cy: int) =
  (cx: cx, cy: cy, lineh: 0, line: nil<entry_t>, n: 0, gcol: 0, grow: 0, rowy: 0, rowh: 0, abs: nil<absent_t>, pm: 0, fb: -1).

// the line of a flow box ends: its items aligned (text-align across; down,
// on the line's baseline: an item's own, or its bottom margin edge if it has
// none; and extra lower still), the cursor at the next line, the box's first
// baseline the first line's
fn ebl(e: entry_t) = if e.bl >= 0 then e.mt + e.bl else e.mt + e.h + e.mb.
fn flush_flow(p: frame_t, o: out_t, extra: int) =
  let c = p.c in
  if c.line == nil<entry_t> then (p, o)
  else
    let dx = if p.f.ta == 1 then (p.f.cw - c.cx) / 2 else if p.f.ta == 2 then p.f.cw - c.cx else 0 in
    let base = fold c.line from 0 with (e, a) => max2(a, ebl(e)) in
    let below = fold c.line from 0 with (e, a) => max2(a, e.h + e.mt + e.mb - ebl(e)) in
    let lh = base + below in
    let o2 = fold c.line from o with (e, acc) => add_shift(acc, e.b, e.y, dx, base - ebl(e) + extra) in
    (with_cur(p, (cx: 0, cy: c.cy + lh, lineh: 0, line: nil<entry_t>, n: c.n, gcol: c.gcol, grow: c.grow,
                  rowy: c.rowy, rowh: c.rowh, abs: c.abs, pm: c.pm, fb: (if c.fb >= 0 then c.fb else c.cy + base))), o2).

// items across a line of height h: stretched, centered, at the end, or on
// the baseline of those aligned by theirs (baseline: the first baseline,
// else the bottom margin edge)
fn base_ext(l: list<entry_t>) =
  fold l from (0, 0, false) with (e, a) =>
    if e.align == 4 then (max2(a.0, ebl(e)), max2(a.1.0, e.h + e.mt + e.mb - ebl(e)), true) else a.
fn align_items(l: list<entry_t>, h: int, o: out_t) =
  let maxb = base_ext(l).0 in
  fold l from o with (e, acc) =>
    let room = h - e.h - e.mt - e.mb in
    if e.align == 0 && e.autoh then add_fix(acc, e.b, e.y, h - e.mt - e.mb)
    else if e.align == 4 then add_shift(acc, e.b, e.y, 0, maxb - ebl(e))
    else if e.align == 2 then add_shift(acc, e.b, e.y, 0, room / 2)
    else if e.align == 3 then add_shift(acc, e.b, e.y, 0, room)
    else acc.

// a grid row ends: its items aligned, the cursor at the next row
fn flush_row(p: frame_t, o: out_t) =
  let c = p.c in
  let o2 = align_items(c.line, c.rowh, o) in
  (with_cur(p, (cx: 0, cy: 0, lineh: 0, line: nil<entry_t>, n: c.n, gcol: 0, grow: c.grow + 1,
                rowy: c.rowy + c.rowh + p.f.rgap, rowh: 0, abs: c.abs, pm: c.pm, fb: c.fb)), o2).

fn track_at(l: list<(int, int)>, i: int, d: (int, int)) =
  (fold l from (ints_len_p(l) - 1, d) with (x, acc) => (acc.0 - 1, if acc.0 == i then x else acc.1)).1.
fn ints_len_p(l: list<(int, int)>) = fold l from 0 with (x, n) => n + 1.

// tracks as (offset, size) in space room with gaps: px, fr (and auto, as 1fr)
// the tracks with a repeat(auto-fill, ...) marker (style.ol: fill_track) made
// into as many tracks as fit in room
fn expand_fill(ts: list<len_t>, room: int, gap: int, fs: int) =
  fold ts from nil<len_t> with (t, l) =>
    if t.0 >= 30 then
      let grows = t.0 < 50 in
      let unit = t.0 - (if grows then 30 else 50) in
      let m = max2(1, px((unit, t.1), fs, room)) in
      let n = if room < 0 then 1 else min2(24, max2(1, div0(room + gap, m + gap))) in
      fold [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24] from l with (i, acc) =>
        if i <= n then (if grows then (u_fr(), 100) else (unit, t.1)) :: acc else acc
    else t :: l.

fn lay_tracks(ts: list<len_t>, room: int, gap: int, fs: int) =
  let n = ints_len_l(ts) in
  let fixed = fold ts from 0 with (t, a) => if t.0 == u_fr() || t.0 == u_auto() then a else a + px(t, fs, room) in
  let frs = fold ts from 0 with (t, a) => if t.0 == u_fr() then a + t.1 else if t.0 == u_auto() then a + 100 else a in
  let left = room - fixed - gap * max2(n - 1, 0) in
  let sizes = fold ts from nil<int> with (t, l) =>
    (if t.0 == u_fr() || t.0 == u_auto() then
       (if room < 0 then -1 else if frs > 0 then max2(0, left) * (if t.0 == u_fr() then t.1 else 100) / frs else 0)
     else px(t, fs, room)) :: l in
  // offsets: the last track ends at the total, each one before it a gap earlier
  (fold sizes from (nil<(int, int)>, total_ints(sizes) + gap * max2(n - 1, 0)) with (s, acc) =>
     (((acc.1 - s), s) :: acc.0, acc.1 - s - gap)).0.

fn total_ints(l: list<int>) = fold l from 0 with (x, a) => a + (if x < 0 then 0 else x).

// what a closed box tells its parent
fn closed_of(f: fixed_t, h: int) =
  (b: f.b, y: f.y, role: f.role, w: f.w, h: h, ml: f.ml, mr: f.mr, mt: f.mt, mb: f.mb, align: f.align, autoh: f.autoh,
   ins: f.ins, bl: -1).

// a box closes: its height, its line or row aligned, its absolutely
// positioned children placed; what its parent needs of it (its own place
// is its parent's to say: close_one adds it)
fn close_core(p: frame_t, o0: out_t) =
  let f = p.f in
  let c = p.c in
  // the last line or row (a button's line in the middle of its height)
  let extra = if f.vcenter && f.hdef >= 0 then max2(0, (f.hdef - (c.cy + c.lineh)) / 2) else 0 in
  let fl = if f.mode == 0 then flush_flow(p, o0, extra) else (p, o0) in
  let c1 = fl.0.c in
  let o1 = fl.1 in
  // (a block in a flow, of no set height, nothing at its bottom, not laid out apart)
  let through = f.mode == 0 && f.role == 0 && f.pbv == 0 && !f.scroll && f.hdef < 0 && f.minh == 0 in
  let bx = base_ext(c1.line) in
  let measured =
    if f.mode == 0 then c1.cy + (if through then 0 else c1.pm)
    else if f.mode == 1 then max2(c1.lineh, if bx.1.1 then bx.0 + bx.1.0 else 0)
    else if f.mode == 2 then c1.cy
    else if f.mode == 3 then c1.rowy + c1.rowh
    else 0 in
  let ch0 = if f.hdef >= 0 then (if f.soft then max2(f.hdef, measured) else f.hdef) else measured in
  let ch = max2(if f.maxh >= 0 then min2(ch0, f.maxh) else ch0, f.minh) in
  let o2 =
    if f.mode == 1 then align_items(c1.line, ch, o1)
    else if late_jc(f.mode, f.jc, f.sgrow, f.hdef) then
      (let room = max2(ch - measured, 0) in
       fold c1.line from o1 with (e, acc) => add_shift(acc, e.b, e.y, 0, if f.jc == 1 then room / 2 else room))
    else if f.mode == 3 then align_items(c1.line, c1.rowh, o1)
    else o1 in
  let h = ch + f.ct + f.pbv in
  // absolutely positioned children, against the padding box
  // (with no inset on an axis: where it would be as the container's only
  // item; in a flex container, across: align-items)
  let o3 = fold c1.abs from o2 with (a0, acc) =>
    let ph = h - f.bt - f.bb in
    let a = (b: a0.b, y: a0.y, w: a0.w, h: a0.h,
             ins: (res_ins(a0.ins.0, ph), a0.ins.1.0, res_ins(a0.ins.1.1.0, ph), a0.ins.1.1.1), ml: a0.ml, mt: a0.mt,
             autoh: a0.autoh) in
    // (of no set height, with a top and a bottom: as tall as they leave)
    let stretch = a.autoh && a.ins.0 != auto_i() && a.ins.1.1.0 != auto_i() in
    let cen = f.ai == 2 || f.ai == 4 in
    let ax = if a.ins.1.1.1 != auto_i() then f.bl + a.ins.1.1.1 + a.ml
             else if a.ins.1.0 != auto_i() then f.w - f.br - a.ins.1.0 - a.w
             else if f.mode == 2 && cen then f.cl + (f.cw - a.w) / 2
             else if f.mode == 2 && f.ai == 3 then f.cl + f.cw - a.w
             else f.cl in
    let ay = if a.ins.0 != auto_i() then f.bt + a.ins.0 + a.mt
             else if a.ins.1.1.0 != auto_i() then h - f.bb - a.ins.1.1.0 - a.h
             else if f.mode == 1 && cen then f.ct + (ch - a.h) / 2
             else if f.mode == 1 && f.ai == 3 then f.ct + ch - a.h
             else f.ct in
    add_shift(if stretch then add_fix(acc, a.b, a.y, max2(0, ph - a.ins.0 - a.ins.1.1.0)) else acc, a.b, a.y, ax, ay) in
  let o4 = if f.scroll then
             (lays: o3.lays, shifts: o3.shifts, fixes: o3.fixes, lines: o3.lines,
              ext: (f.b, f.y, measured + (if f.mode == 1 && f.ai == 3 then f.nmb else 0), ch) :: o3.ext)
           else o3 in
  let k = closed_of(f, h) in
  ((b: k.b, y: k.y, role: k.role, w: k.w, h: k.h, ml: k.ml, mr: k.mr, mt: k.mt,
    mb: (if through then collapse(k.mb, c1.pm) else k.mb), align: k.align, autoh: k.autoh, ins: k.ins,
    bl: (if (f.mode == 0 || f.mode == 4) && c1.fb >= 0 then f.ct + c1.fb
         else if f.mode == 1 && bx.1.1 then f.ct + bx.0 else -1)), o4).

fn close_one(p: frame_t, o0: out_t) =
  let c = close_core(p, o0) in
  let f = p.f in
  let o = c.1 in
  (c.0, (lays: (f.b, f.y, f.x, f.yy, f.w, c.0.h) :: o.lays, shifts: o.shifts, fixes: o.fixes, lines: o.lines, ext: o.ext)).

// a closed child moves its parent's cursor on
fn apply_child(p: frame_t, k: closed_t, o: out_t) =
  let f = p.f in
  let c = p.c in
  let e = (b: k.b, y: k.y, x: 0, w: k.w, h: k.h, align: k.align, autoh: k.autoh, mt: k.mt, mb: k.mb, bl: k.bl) in
  if k.role == 5 && f.mode == 0 then
    // text with a forced break: its first line ends the line it is on, the
    // lines between follow, and the line its last one is on goes on (k.mt:
    // its lines * 100000 + its line height, k.mr: its last line's width)
    let n = max2(k.mt / 100000, 1) in
    let lh = k.mt % 100000 in
    let e1 = (b: k.b, y: k.y, x: 0, w: 0, h: lh, align: 1, autoh: false, mt: 0, mb: 0, bl: k.bl) in
    let fl = flush_flow(with_cur(p, (cx: c.cx, cy: c.cy, lineh: max2(c.lineh, lh), line: e1 :: c.line, n: c.n + 1,
                                      gcol: c.gcol, grow: c.grow, rowy: c.rowy, rowh: c.rowh, abs: c.abs, pm: c.pm, fb: c.fb)),
                        o, 0) in
    let c2 = fl.0.c in
    let last = (b: "", y: -1, x: 0, w: k.mr, h: lh, align: 1, autoh: false, mt: 0, mb: 0, bl: k.bl) in
    (with_cur(fl.0, (cx: k.mr, cy: c2.cy + max2(n - 2, 0) * lh, lineh: (if k.mr > 0 then lh else 0),
                     line: (if k.mr > 0 then [last] else nil<entry_t>), n: c2.n, gcol: c2.gcol, grow: c2.grow, rowy: c2.rowy,
                     rowh: c2.rowh, abs: c2.abs, pm: c2.pm, fb: c2.fb)), fl.1)
  else if k.role == 2 then
    (with_cur(p, (cx: c.cx, cy: c.cy, lineh: c.lineh, line: c.line, n: c.n, gcol: c.gcol, grow: c.grow, rowy: c.rowy,
                  rowh: c.rowh, abs: (b: k.b, y: k.y, w: k.w, h: k.h, ins: k.ins, ml: k.ml, mt: k.mt, autoh: k.autoh) :: c.abs, pm: c.pm, fb: c.fb)), o)
  else if f.mode == 0 && k.role == 0 && k.h == 0 then
    // (an empty block: its margins and the pending one collapse through it)
    (with_cur(p, (cx: c.cx, cy: c.cy, lineh: c.lineh, line: c.line, n: c.n + 1, gcol: c.gcol,
                  grow: c.grow, rowy: c.rowy, rowh: c.rowh, abs: c.abs, pm: collapse(collapse(c.pm, k.mt), k.mb), fb: c.fb)), o)
  else if f.mode == 0 && k.role == 0 then
    (with_cur(p, (cx: c.cx, cy: c.cy + collapse(c.pm, k.mt) + k.h, lineh: c.lineh, line: c.line, n: c.n + 1, gcol: c.gcol,
                  grow: c.grow, rowy: c.rowy, rowh: c.rowh, abs: c.abs, pm: k.mb, fb: c.fb)), o)
  else if f.mode == 0 || f.mode == 1 then
    (with_cur(p, (cx: c.cx + k.w + k.ml + k.mr, cy: c.cy, lineh: max2(c.lineh, k.h + k.mt + k.mb), line: e :: c.line,
                  n: c.n + 1, gcol: c.gcol, grow: c.grow, rowy: c.rowy, rowh: c.rowh, abs: c.abs, pm: c.pm, fb: c.fb)), o)
  else if f.mode == 2 then
    (with_cur(p, (cx: c.cx, cy: c.cy + k.h + k.mt + k.mb, lineh: c.lineh, line: e :: c.line, n: c.n + 1, gcol: c.gcol,
                  grow: c.grow, rowy: c.rowy, rowh: c.rowh, abs: c.abs, pm: c.pm, fb: c.fb)), o)
  else if f.mode == 3 then
    (with_cur(p, (cx: c.cx, cy: c.cy, lineh: c.lineh, line: e :: c.line, n: c.n + 1, gcol: c.gcol, grow: c.grow,
                  rowy: c.rowy, rowh: max2(c.rowh, k.h + k.mt + k.mb), abs: c.abs, pm: c.pm, fb: c.fb)), o)
  else (p, o).

fn rev_frames(l: list<frame_t>) = fold l from nil<frame_t> with (f, acc) => fold acc from [f] with (g, a) => g :: a.

// close every frame at depth d or deeper, innermost first
fn close_to(st: list<frame_t>, d: int, o: out_t) =
  let popped = fold st from nil<frame_t> with (f, acc) => if f.f.d >= d then f :: acc else acc in
  let rest = fold st from nil<frame_t> with (f, acc) => if f.f.d < d then f :: acc else acc in
  let r = fold rev_frames(popped) from (none<closed_t>, o) with (f, acc) =>
    let g = match acc.0 with none => (f, acc.1) | some(k) => apply_child(f, k, acc.1) in
    let cl = close_one(g.0, g.1) in
    (some(cl.0), cl.1) in
  match r.0 with
  none => (rest, r.1)
  | some(k) =>
      let ht = split_frames(rest) in
      match ht.0 with
      none => (rest, r.1)
      | some(h) => let a = apply_child(h, k, r.1) in (a.0 :: ht.1, a.1).

// a stack's head and tail
fn split_frames(st: list<frame_t>) =
  fold st from (none<frame_t>, nil<frame_t>) with (f, acc) =>
    (some(f), match acc.0 with none => acc.1 | some(h) => h :: acc.1).

fn clamp_w(w: int, lo: int, hi: int) = max2(lo, if hi >= 0 then min2(w, hi) else w).

// a length that is set, or a percentage of a known size: in 1/100 px; or -1
fn opt_px(l: len_t, fs: int, of: int) =
  if is_set(l) then px(l, fs, of) else if (l.0 == u_pct() || l.0 == u_lin()) && of >= 0 then px(l, fs, of) else -1.

fn inset(l: len_t, fs: int, of: int) =
  if of < 0 && l.0 == u_pct() then pct_ins(l.1)
  else let v = opt_px(l, fs, of) in if v == -1 && !is_set(l) then auto_i() else v.
// a percentage inset of a height not known yet (the parent's, as it closes):
// kept as such, below any length and above auto
fn pct_ins(p: int) = -500000000 - p.
fn res_ins(v: int, of: int) = if v <= -500000000 && v > auto_i() then (-500000000 - v) * of / 10000 else v.

// a box opens under its parent p: where it goes, its width (and height, when
// that is known now), and its own frame for its children
fn open_box(p0: frame_t, x: item3_t, o0: out_t) =
  let r = x.r in
  let fs = x.fs in
  let pf = p0.f in
  let cbw = pf.cw in
  // (in a flex row where nothing grows, auto margins share the free space)
  let am = if pf.mode == 1 && pf.free > 0 && pf.sgrow == 0 && pf.nam > 0 then pf.free / pf.nam else 0 in
  let ml = if r.ml.0 == u_auto() then am else px(r.ml, fs, cbw) in
  let mr = if r.mr.0 == u_auto() then am else px(r.mr, fs, cbw) in
  let mt = px(r.mt, fs, cbw) in
  let mb = px(r.mb, fs, cbw) in
  let pl = px(r.pl, fs, cbw) in
  let pr = px(r.pr, fs, cbw) in
  let pt = px(r.pt, fs, cbw) in
  let pb = px(r.pb, fs, cbw) in
  let hor = pl + pr + r.bl + r.br in
  let ver = pt + pb + r.bt + r.bb in
  let bbx = if r.bbox then 0 else hor in
  let bby = if r.bbox then 0 else ver in
  let ew0 = opt_px(r.w, fs, cbw) in
  let ew = if ew0 >= 0 then ew0 + bbx else -1 in
  let eh0 = opt_px(r.h, fs, pf.hdef) in
  let eh = if eh0 >= 0 then eh0 + bby else -1 in
  let lo = max2(opt_px(r.minw, fs, cbw), 0) + (if is_set(r.minw) then bbx else 0) in
  let hi = let m = opt_px(r.maxw, fs, cbw) in if m >= 0 then m + bbx else -1 in
  let minh = let m = opt_px(r.minh, fs, pf.hdef) in if m >= 0 then max2(m + bby - ver, 0) else 0 in
  let maxh = let m = opt_px(r.maxh, fs, pf.hdef) in if m >= 0 then max2(m + bby - ver, 0) else -1 in
  let smin = x.sz.0 in
  let smax = x.sz.1.0 in
  let sih = x.sz.1.1 in
  let avail = cbw - ml - mr in
  let stf = max2(min2(smax, avail), smin) in
  // (a percentage top or bottom: of the parent's padding box's height, known when it closes)
  let ins = (inset(r.it, fs, -1), inset(r.ir, fs, cbw), inset(r.ib, fs, -1), inset(r.il, fs, cbw)) in
  let pl0 =
    if r.pos >= 2 then
      // out of flow: placed when the parent closes
      let w = if ew >= 0 then ew
              else if ins.1.1.1 != auto_i() && ins.1.0 != auto_i() then pf.w - pf.bl - pf.br - ins.1.1.1 - ins.1.0 - ml - mr
              else max2(min2(smax, cbw), smin) in
      let ph = pf.hdef + pf.ct + pf.pbv - pf.bt - pf.bb in
      let hbb = if eh >= 0 then eh
                else if ins.0 > -500000000 && ins.1.1.0 > -500000000 && pf.hdef >= 0 then ph - ins.0 - ins.1.1.0 - mt - mb
                else if ins.0 != auto_i() && ins.1.1.0 != auto_i() && pf.hdef >= 0 then ph - res_ins(ins.0, ph) - res_ins(ins.1.1.0, ph) - mt - mb
                else -1 in
      (p: p0, o: o0, role: 2, x: 0, yy: 0, w: clamp_w(w, lo, hi), hbb: hbb, align: 1, autoh: eh < 0, soft: false, ml: ml)
    else if pf.mode == 0 && (r.disp == 10 || r.disp == 2) && has_brk(x.txt.rwords) then
      // (text with a forced break: as wide as the flow, from where its line
      // starts; its first line goes on at the cursor (ml: there), and the
      // line its last one is on goes on after it: apply_child, role 5)
      (p: settle(p0), o: o0, role: 5, x: pf.cl, yy: pf.ct + p0.c.cy, w: cbw, hbb: -1, align: 1, autoh: false, soft: false,
       ml: p0.c.cx)
    else if pf.mode == 0 && is_inline(r.disp) then
      let w = clamp_w(if ew >= 0 then ew else stf, lo, hi) in
      let brk = p0.c.cx > 0 && (p0.c.cx + ml + w + mr > cbw || (r.disp == 10 && smax > cbw - p0.c.cx)) in
      let fl = if brk then flush_flow(p0, o0, 0) else (settle(p0), o0) in
      (p: fl.0, o: fl.1, role: 1, x: pf.cl + fl.0.c.cx + ml, yy: pf.ct + fl.0.c.cy + mt, w: w, hbb: eh, align: 1,
       autoh: eh < 0, soft: false, ml: ml)
    else if pf.mode == 0 then
      let fl = flush_flow(p0, o0, 0) in
      let w = clamp_w(if ew >= 0 then ew else avail, lo, hi) in
      // auto margins take what the width (or max-width) leaves
      let mlx = if w < avail && r.ml.0 == u_auto() && r.mr.0 == u_auto() then (cbw - w) / 2
                else if w < avail && r.ml.0 == u_auto() then cbw - w - mr else ml in
      (p: fl.0, o: fl.1, role: 0, x: pf.cl + mlx, yy: pf.ct + fl.0.c.cy + collapse(fl.0.c.pm, mt), w: w, hbb: eh, align: 1, autoh: eh < 0,
       soft: false, ml: mlx)
    else if pf.mode == 1 then
      let gap = if p0.c.n > 0 then pf.jgap else 0 in
      let base = if is_set(r.basis) then px(r.basis, fs, cbw) + bbx
                 else if r.basis.0 == u_pct() then px(r.basis, fs, cbw) else if ew >= 0 then ew else smax in
      let share = if pf.free > 0 && pf.sgrow > 0 then pf.free * r.grow / pf.sgrow
                  else if pf.free < 0 && pf.sshrink > 0 then pf.free * (r.shrink * (base + ml + mr) / 100) / pf.sshrink
                  else 0 in
      let autolo = if is_set(r.minw) then lo else if r.ovx == 0 then min2(smin, base) else 0 in
      let w = clamp_w(base + share, max2(lo, autolo), hi) in
      let align = if r.aself >= 0 then r.aself else pf.ai in
      let hbb = if eh >= 0 then eh else if align == 0 && pf.hdef >= 0 then pf.hdef - mt - mb else -1 in
      let c = p0.c in
      (p: with_cur(p0, (cx: c.cx + gap, cy: c.cy, lineh: c.lineh, line: c.line, n: c.n, gcol: c.gcol, grow: c.grow,
                        rowy: c.rowy, rowh: c.rowh, abs: c.abs, pm: c.pm, fb: c.fb)),
       o: o0, role: 3, x: pf.cl + c.cx + gap + ml, yy: pf.ct + mt, w: w, hbb: hbb, align: align, autoh: eh < 0, soft: eh < 0 && align == 0 && pf.hdef >= 0 && pf.soft, ml: ml)
    else if pf.mode == 2 then
      let gap = if p0.c.n > 0 then pf.jgap else 0 in
      let align = if r.aself >= 0 then r.aself else pf.ai in
      let w = clamp_w(if ew >= 0 then ew else if align == 0 then avail else stf, lo, hi) in
      let xoff = if align == 2 then (avail - w) / 2 else if align == 3 then avail - w else 0 in
      let base = if is_set(r.basis) then px(r.basis, fs, cbw) + bby else if eh >= 0 then eh else sih in
      let share = if pf.hdef < 0 then 0
                  else if pf.free > 0 && pf.sgrow > 0 then pf.free * r.grow / pf.sgrow
                  else if pf.free < 0 && pf.sshrink > 0 then pf.free * (r.shrink * (base + mt + mb) / 100) / pf.sshrink
                  else 0 in
      // The automatic minimum is content-based, capped by a specified
      // height, not by the flex basis (flex: 1 has a zero basis). Otherwise
      // a growing list can shrink below its rows and overlap its sibling.
      let autolo = if is_set(r.minh) then minh + ver
                   else if r.ovy == 0 && r.ovx == 0 then (if eh >= 0 then min2(sih, eh) else sih) else 0 in
      let hbb = if share != 0 || (is_set(r.basis) && pf.hdef >= 0) then max2(base + share, autolo) else eh in
      let c = p0.c in
      (p: with_cur(p0, (cx: c.cx, cy: c.cy + gap, lineh: c.lineh, line: c.line, n: c.n, gcol: c.gcol, grow: c.grow,
                        rowy: c.rowy, rowh: c.rowh, abs: c.abs, pm: c.pm, fb: c.fb)),
       o: o0, role: 3, x: pf.cl + ml + xoff, yy: pf.ct + c.cy + gap + mt, w: w, hbb: hbb, align: align, autoh: false,
       soft: false, ml: ml + xoff)
    else
      // a cell of a grid
      let ncols = max2(1, ints_len_p(p0.cols)) in
      let start0 = if r.gcs >= 1 && r.gcs < 1000 then r.gcs - 1 else if r.gcs < 0 then max2(0, ncols + 1 + r.gcs) else -1 in
      let s0 = if start0 >= 0 then min2(start0, ncols - 1) else p0.c.gcol in
      let endl = if r.gce >= 1000 then s0 + 1 + (r.gce - 1000)
                 else if r.gce < 0 then ncols + 2 + r.gce
                 else if r.gce >= 1 then r.gce
                 else if r.gcs >= 1000 then s0 + 1 + (r.gcs - 1000)
                 else s0 + 2 in
      let span = max2(1, min2(endl - (s0 + 1), ncols - min2(s0, ncols - 1))) in
      let full = p0.c.gcol > 0 && (if start0 < 0 then p0.c.gcol + span > ncols else s0 < p0.c.gcol) in
      let s1 = if full && start0 < 0 then 0 else s0 in
      let fl = if full then flush_row(p0, o0) else (p0, o0) in
      let c = fl.0.c in
      // (a row of a grid's one column that stretches: the item's height and its share)
      let rt0 = track_at(p0.rows, c.grow, (-1, -1)) in
      let rt = if rt0.0 < 0 && pf.free > 0 then (c.rowy, sih + mt + mb + pf.free) else rt0 in
      let rowy = if rt.0 >= 0 && rt.1 >= 0 then rt.0 else c.rowy in
      let cell = track_at(p0.cols, s1, (0, cbw)) in
      let cend = track_at(p0.cols, min2(s1 + span - 1, ncols - 1), cell) in
      let cellw = cend.0 + cend.1 - cell.0 in
      let jal = if r.jself >= 0 then r.jself else pf.ji in
      let cav = cellw - ml - mr in
      let w = clamp_w(if ew >= 0 then ew else if jal == 0 then cav else max2(min2(smax, cav), smin), lo, hi) in
      let xoff = if jal == 2 then (cav - w) / 2 else if jal == 3 then cav - w else 0 in
      let align = if r.aself >= 0 then r.aself else pf.ai in
      let hbb = if eh >= 0 then eh else if align == 0 && rt.1 >= 0 then rt.1 - mt - mb else -1 in
      (p: with_cur(fl.0, (cx: c.cx, cy: c.cy, lineh: c.lineh, line: c.line, n: c.n, gcol: s1 + span, grow: c.grow,
                          rowy: rowy, rowh: max2(c.rowh, if rt.1 >= 0 then rt.1 else 0), abs: c.abs, pm: c.pm, fb: c.fb)),
       o: fl.1, role: 4, x: pf.cl + cell.0 + ml + xoff, yy: pf.ct + rowy + mt, w: w, hbb: hbb, align: align,
       autoh: eh < 0, soft: false, ml: ml) in
  // the box: its own frame
  let mode = if r.disp == 10 then 4 else if r.disp == 4 || r.disp == 5 then (if r.dir == 1 then 2 else 1)
             else if r.disp == 6 || r.disp == 7 then 3 else 0 in
  let w = pl0.w in
  // (a scroll bar takes its room from the content's width)
  let room = if pl0.hbb >= 0 then pl0.hbb - ver
             else if is_set(r.maxh) then px(r.maxh, fs, -1) - (if r.bbox then ver else 0) else -1 in
  // (or a flex row's items at its end, one past the bottom by a negative margin)
  let gut = if r.sbw > 0 && (r.sball || (room >= 0 && x.k.sih > room) || (mode == 1 && r.ai == 3 && x.k.nmb > 0)) then r.sbw else 0 in
  let cw = max2(w - hor - gut, 0) in
  // (a flex row of no set height is as tall as its tallest item: known now,
  // so the items it stretches lay out at that height)
  // (and a flex column of no set height that its min-height makes taller
  // than its items: its items grow into that height, or are placed in it)
  let hdef0 = if pl0.hbb >= 0 then max2(pl0.hbb - ver, 0)
              else if mode == 1 && x.k.n > 0 && !r.wrap then x.k.mih
              else if mode == 2 && minh > x.k.cb + px(r.rgap, fs, 0) * max2(x.k.n - 1, 0) then minh
              else -1 in
  // a run of text: its lines
  let nowrap = x.inh.ws == 1 || x.inh.ws == 2 in
  let tl = if mode == 4 then wrap(x.txt.rwords, x.txt.space, cw, nowrap) else (nil<(int, str, int)>, 0) in
  let lh = x.txt.lh in
  let o1 = fold tl.0 from pl0.o with (ln, acc) =>
    let xo = if pl0.role == 5 then (if ln.0 == 0 then pl0.ml else 0)
             else if x.inh.ta == 1 then (w - ln.1.1) / 2 else if x.inh.ta == 2 then w - ln.1.1 else 0 in
    (lays: acc.lays, shifts: acc.shifts, fixes: acc.fixes,
     lines: (x.b, x.y, ln.0, max2(xo, 0), ln.0 * lh, ln.1.0, ln.1.1) :: acc.lines, ext: acc.ext) in
  let hdef = if mode == 4 then tl.1 * lh else hdef0 in
  // (text with a forced break, for apply_child: its last line's width, and its
  // lines and line height, as lines * 100000 + line height)
  let tl5 = if pl0.role == 5 then wrap(x.txt.rwords, x.txt.space, cw, nowrap) else (nil<(int, str, int)>, 0) in
  let mr = if pl0.role == 5 then (fold tl5.0 from 0 with (ln, a) => if ln.0 == tl5.1 - 1 then ln.1.1 else a) else mr in
  let mt = if pl0.role == 5 then tl5.1 * 100000 + x.txt.lh else mt in
  // flex: the free space, and justify-content
  let k = x.k in
  let n = k.n in
  let cgap = px(r.cgap, fs, cw) in
  let rgap = px(r.rgap, fs, if hdef >= 0 then hdef else 0) in
  let free = if mode == 1 then cw - k.rb - cgap * max2(n - 1, 0)
             else if mode == 2 && hdef >= 0 then hdef - k.cb - rgap * max2(n - 1, 0)
             else if mode == 3 && hdef >= 0 && r.grows == nil<len_t> && n > 0
                 && (fold r.gcols from 0 with (t, a) => a + (if t.0 >= 30 then 99 else 1)) <= 1 then
               div0(max2(0, hdef - k.sih - rgap * max2(n - 1, 0)), n)
             else 0 in
  let gap = if mode == 1 then cgap else rgap in
  let fr = if k.g > 0 || (mode == 1 && k.nam > 0) then 0 else max2(free, 0) in
  let jstart = if r.jc == 1 then fr / 2 else if r.jc == 2 then fr else if r.jc == 4 then fr / max2(2 * n, 1)
               else if r.jc == 5 then div0(fr, n + 1) else 0 in
  let jgap = gap + (if r.jc == 3 && n > 1 then fr / (n - 1) else if r.jc == 4 then fr / max2(n, 1)
                    else if r.jc == 5 then div0(fr, n + 1) else 0) in
  // a grid: its column and row tracks
  let cols = if mode != 3 then nil<(int, int)>
             else if r.gcols == nil<len_t> then [(0, cw)] else lay_tracks(expand_fill(r.gcols, cw, cgap, fs), cw, cgap, fs) in
  // (a grid of known height without row tracks: its implicit rows share it,
  // as auto tracks stretch; of one column, each row its item's height and an
  // equal share of what is left: free, given to the items as they open)
  let nrows = (k.n + ints_len_p(cols) - 1) / max2(ints_len_p(cols), 1) in
  let one_col = ints_len_p(cols) <= 1 in
  let rows = if mode != 3 || hdef < 0 then nil<(int, int)>
             else if r.grows == nil<len_t> then
               (if nrows < 1 || nrows > 12 || one_col then nil<(int, int)>
                else lay_tracks(fold [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] from nil<len_t> with (n, l) =>
                                  if n <= nrows then (u_fr(), 100) :: l else l, hdef, rgap, fs))
             else lay_tracks(r.grows, hdef, rgap, fs) in
  let me = (f: (d: x.d, b: x.b, y: x.y, mode: mode, role: pl0.role, x: pl0.x, yy: pl0.yy, w: w, hdef: hdef,
                cl: r.bl + pl, ct: r.bt + pt, cw: cw, pbv: pb + r.bb, ml: pl0.ml, mr: mr, mt: mt, mb: mb,
                minh: minh, maxh: maxh, align: pl0.align, autoh: pl0.autoh, ai: r.ai, ji: r.ji, ta: x.inh.ta,
                rgap: rgap, cgap: cgap, free: free, sgrow: k.g, sshrink: (if mode == 1 then k.srb else k.scb),
                jgap: jgap, ins: ins, bl: r.bl, br: r.br, bt: r.bt, bb: r.bb, scroll: r.ovy == 2 || r.ovx == 2,
                vcenter: x.tag == "button" || x.tag == "select", soft: (pl0.hbb < 0 && hdef >= 0 && (mode == 1 || mode == 2)) || pl0.soft,
                jc: r.jc, nam: k.nam, nmb: k.nmb),
            c: with_fb(cur0(if mode == 1 then jstart else if pl0.role == 5 then pl0.ml else 0, if mode == 2 && !late_jc(mode, r.jc, k.g, hdef) then jstart else 0),
                       if mode == 4 then text_baseline(x.txt.lh, x.inh.fs, x.inh.mono) else -1),
            cols: cols, rows: rows) in
  (pl0.p, me, o1).

// the root: the window
fn root_frame(vw: int, vh: int) =
  (f: (d: -1, b: "", y: 0, mode: 0, role: 0, x: 0, yy: 0, w: vw, hdef: vh, cl: 0, ct: 0, cw: vw, pbv: 0, ml: 0, mr: 0,
       mt: 0, mb: 0, minh: 0, maxh: -1, align: 1, autoh: false, ai: 0, ji: 0, ta: 0, rgap: 0, cgap: 0, free: 0,
       sgrow: 0, sshrink: 0, jgap: 0, ins: (auto_i(), auto_i(), auto_i(), auto_i()), bl: 0, br: 0, bt: 0, bb: 0,
       scroll: false, vcenter: false, soft: false, jc: 0, nam: 0, nmb: 0),
   c: cur0(0, 0), cols: nil<(int, int)>, rows: nil<(int, int)>).

fn pass3(l: list<(int, item3_t)>, vw: int, vh: int) =
  let r = fold l from ([root_frame(vw, vh)], no_out()) with (e, acc) =>
    let x = e.1 in
    let cl = close_to(acc.0, x.d, acc.1) in
    let ht = split_frames(cl.0) in
    match ht.0 with
    none => cl
    | some(p) => let ob = open_box(p, x, cl.1) in (ob.1.0 :: ob.0 :: ht.1, ob.1.1) in
  close_to(r.0, 0, r.1).1.

// ---------- layout by parent ----------
//
// The same passes, one parent at a time (olr.ol runs them level by level,
// so a change lays out again only the parents it reaches). A parent's
// children come as a list in document order, last first (folds see the
// last element first).

// pass 2: what one child adds to its parent's sums, and two sums together
fn add_kid(p: kagg_t, x: item2_t, s: (int, (int, int))) =
  let r = x.r in
  let fs = x.fs in
  let mh = px(r.ml, fs, -1) + px(r.mr, fs, -1) in
  let mv = px(r.mt, fs, -1) + px(r.mb, fs, -1) in
  let rb = (if is_set(r.basis) then px(r.basis, fs, -1) else s.1.0) + mh in
  let cb = (if is_set(r.basis) then px(r.basis, fs, -1) else s.1.1) + mv in
  let inl = is_inline(r.disp) in
  if r.pos >= 2 || r.disp == 0 then p
  else (n: p.n + 1, smax: p.smax + s.1.0 + mh, mmax: max2(p.mmax, s.1.0 + mh), mmin: max2(p.mmin, s.0 + mh),
        smin: p.smin + s.0 + mh, sih: p.sih + s.1.1 + mv, mih: max2(p.mih, s.1.1 + mv),
        inl: (if inl then p.inl + s.1.0 + mh else p.inl), blk: (if inl then p.blk else max2(p.blk, s.1.0 + mh)),
        rb: p.rb + rb, cb: p.cb + cb, g: p.g + r.grow, srb: p.srb + r.shrink * rb / 100,
        scb: p.scb + r.shrink * cb / 100, ninl: (if inl then p.ninl + 1 else p.ninl),
        nmb: max2(p.nmb, 0 - px(r.mb, fs, -1)),
        nam: p.nam + (if r.ml.0 == u_auto() then 1 else 0) + (if r.mr.0 == u_auto() then 1 else 0)).

fn merge_kids(a: kagg_t, b: kagg_t) =
  (n: a.n + b.n, smax: a.smax + b.smax, mmax: max2(a.mmax, b.mmax), mmin: max2(a.mmin, b.mmin), smin: a.smin + b.smin,
   sih: a.sih + b.sih, mih: max2(a.mih, b.mih), inl: a.inl + b.inl, blk: max2(a.blk, b.blk), rb: a.rb + b.rb,
   cb: a.cb + b.cb, g: a.g + b.g, srb: a.srb + b.srb, scb: a.scb + b.scb, ninl: a.ninl + b.ninl, nmb: max2(a.nmb, b.nmb), nam: a.nam + b.nam).

// pass 3, going down: the frames of a parent's children (but where they go:
// that waits for their heights, which no frame depends on)
fn arun(p: frame_t, kids: list<((int, (int, int)), (str, (int, item3_t)))>) =
  (fold kids from (p, no_out(), nil<(str, int, frame_t)>) with (e, acc) =>
     let x = e.1.1.1 in
     let ob = open_box(acc.0, x, acc.1.0) in
     let a = apply_child(ob.0, closed_of(ob.1.0.f, 0), ob.1.1) in
     (a.0, a.1, (x.b, x.y, ob.1.0) :: acc.1.1)).1.1.

// pass 3, going up: a parent's children placed (with their heights), and
// the parent closed: its height, and where its children go (out.lays), how
// they move (shifts, fixes), the lines of its text children, its extent
fn brun(p: frame_t, kids: list<((int, (int, int)), (str, (int, (item3_t, (int, (int, int))))))>) =
  let r = fold kids from (p, no_out()) with (e, acc) =>
    let x = e.1.1.1.0 in
    let h = e.1.1.1.1.0 in
    let ob = open_box(acc.0, x, acc.1) in
    let f = ob.1.0.f in
    let o = ob.1.1 in
    let o2 = (lays: (f.b, f.y, f.x, f.yy, f.w, h) :: o.lays, shifts: o.shifts, fixes: o.fixes, lines: o.lines, ext: o.ext) in
    // (its bottom margin: its own, or one that came through it)
    let k = closed_of(f, h) in
    apply_child(ob.0, (b: k.b, y: k.y, role: k.role, w: k.w, h: k.h, ml: k.ml, mr: k.mr, mt: k.mt, mb: e.1.1.1.1.1.0,
                       align: k.align, autoh: k.autoh, ins: k.ins, bl: e.1.1.1.1.1.1), o2) in
  let c = close_core(r.0, r.1) in
  (h: c.0.h, out: c.1, mb: c.0.mb, bl: c.0.bl).
