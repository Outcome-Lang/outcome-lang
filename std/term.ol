// std/term.ol: a terminal emulator (the VT100 / xterm subset programs use),
// as an OL program: one instance per terminal.
//
//   input  data(rid, bytes)        what the program in the terminal printed
//                                  (UTF-8, cut only between characters)
//   input  size(rid, cols, rows)   the terminal's size, in cells
//   input  draw(rid)               a tick for the page: it draws the screen
//   input  peek(rid)               a tick that asks for the screen as text
//   output line(rid, row, text)    each row of the screen, as text (on peek)
//   output span(rid, row, k, col, text, style)
//                                  the runs of a row that share a style
//   output reply(rid, bytes)       answers to send back (cursor position,
//                                  device attributes)
//   output title(rid, text)        a new title (OSC 0 or 2)
//   output bell(rid)               the bell rang
//   output progress(rid, phase, pct)  a program's progress (OSC 9;4: phase
//                                  0 none, 1 running, 2 error, 3 indeterminate,
//                                  4 paused)
//   output notify(rid, title, body)   a program asked for a notification
//                                  (OSC 9, OSC 777;notify)
//   output status(rid, state, kind, msg, record)
//                                  a program reported its state (OSC 7501, the
//                                  Program Status Protocol): idle, working,
//                                  done, blocked (kind: permission, question,
//                                  auth), error, or clear; msg decoded; record
//                                  the report's id ("" for the program's own)
//
// The screen is rows of exactly `cols` characters (`row(y, text, styles)`),
// with a style per cell: `pw()` bytes of styles per cell, the pen it was
// written with (`flags:fg:bg`, padded with spaces). Each tick splits what
// came at its escapes into tokens (text, controls, CSI and OSC sequences, and
// the others) and applies them in order with one fold; writing and erasing
// are slices of rows, not loops over bytes. Lines that scroll off the top of
// the main screen go to the scrollback, `sb(n, text, styles)`.
//
// Colors: -1 is the default, 0..255 the palette, 256 + 0xRRGGBB a true color.
//
// What it does is checked against a reference terminal, xterm.js:
// runtime/test/term_conform.ml feeds it the cases in runtime/test/term_conf
// (real programs recorded, and sequences of each kind) and compares the
// screen it ends with to xterm.js's; the differences meant are listed there
// (known.txt), with why.

type pen = (fl: int, fg: int, bg: int).
type ln = (t: str, s: str).
type vt = (cols: int, rows: int, x: int, y: int, wrap: bool, pen: str, sx: int, sy: int, spen: str,
           top: int, bot: int, modes: int, title: str, alt: bool, sbn: int, bell: bool, reply: str, pend: str).
type tok = (k: int, a: str, b: str).
// what vt leaves out (kept apart, so a state saved with the vt before still
// loads): the tab stops ("1" a stop, "0" none, a character a column; "" the
// stops every 8 columns), the character written last (for REP) and the
// character sets (cs bits: 1 G0 is the DEC line drawing set, 2 G1 is, 4 G1
// shifted in)
type ex = (tabs: str, last: str, cs: int).
// clr: the scrollback was cleared (ED 3); gone is what went after
type scr = (v: vt, ls: list<ln>, gone: list<ln>, sv: list<ln>, ev: list<tok>, x: ex, clr: bool).
type sgr = (p: pen, skip: int).

input data(rid: int, bytes: str)
input size(rid: int, cols: int, rows: int)
input draw(rid: int)                    // a tick for the page: only it works out the spans
input peek(rid: int)                    // a tick that wants the rows as text (line)
input resume(rid: int)                  // the state came back from an earlier run: what the
                                        // screen showed goes to the scrollback, under a line
output line(rid: int, row: int, text: str)
output span(rid: int, row: int, k: int, col: int, text: str, style: str)
output reply(rid: int, bytes: str)
output title(rid: int, text: str)
output bell(rid: int)
output progress(rid: int, phase: int, pct: int)
output notify(rid: int, title: str, body: str)
output status(rid: int, st: str, kind: str, msg: str, record: str)

state term(v: vt)
state row(y: int, t: str, s: str)
state alt_row(y: int, t: str, s: str)   // the main screen, while the alternate one is shown
state sb(n: int, t: str, s: str)        // the scrollback, oldest first
key term().
key row(y).
key alt_row(y).
key sb(n).
state voff(n: int)                      // how many lines up the view is scrolled (0: at the bottom)
key voff().
state extra(e: ex)                      // tab stops, the last character, character sets
key extra().

// ---------- small things ----------

fn pw() = 24.
fn sb_max() = 5000.
fn min2(a: int, b: int) = if a < b then a else b.
fn max2(a: int, b: int) = if a > b then a else b.
fn clamp(v: int, lo: int, hi: int) = if v < lo then lo else if v > hi then hi else v.
// a number written with leading zeros ("007")
fn num0(s: str, d: int) =
  let z = (fold rev(chars(s)) from (n: 0, done: false) with (c, a) => if a.done || c != "0" then a with (done: true) else a with (n: a.n + 1)).n in
  if z >= len(s) then (if len(s) > 0 then 0 else d) else match int(slice(s, z, len(s) - z)) with none => d | some(n) => n.
fn num(s: str, d: int) = match int(s) with none => (if starts_with(s, "0") then num0(s, d) else d) | some(n) => n.
// the number a parameter starts with ("4:3" is 4), d when it has none
fn param_num(s: str, d: int) = let c = find(s, ":", 0) in num(if c < 0 then s else slice(s, 0, c), d).
fn nth_s(xs: list<str>, k: int) = (fold enumerate(xs) from "" with (e, acc) => if e.0 == k then e.1 else acc).
fn trim_r(s: str) = let i = find(s, " ", 0) in if i < 0 then s else slice(s, 0, i).
// bit b (1, 2, 4, ...) of n
fn has_bit(n: int, b: int) = (n / b) % 2 == 1.
fn set_bit(n: int, b: int, on: bool) = if has_bit(n, b) == on then n else if on then n + b else n - b.

// ---------- pens ----------

fn pen0() = (fl: 0, fg: -1, bg: -1).
fn penc(p: pen) = let s = show(p.fl) ++ ":" ++ show(p.fg) ++ ":" ++ show(p.bg) in s ++ repeat(" ", pw() - len(s)).
fn pen_of(c: str) =
  let ps = split(trim_r(c), ":") in (fl: num(nth_s(ps, 0), 0), fg: num(nth_s(ps, 1), -1), bg: num(nth_s(ps, 2), -1)).
// what erasing fills with: the current background, nothing else
fn erase_pc(v: vt) = penc(pen0() with (bg: pen_of(v.pen).bg)).

// modes: bits
fn m_cursor() = 1.     // ?25: the cursor is shown
fn m_wrap() = 2.       // ?7: autowrap
fn m_appcur() = 4.     // ?1: application cursor keys
fn m_paste() = 8.      // ?2004: bracketed paste
fn m_insert() = 16.    // 4: insert mode
fn m_origin() = 32.    // ?6: origin mode
fn m_mouse() = 64.     // ?1000 / ?1002 / ?1003: mouse reports
fn m_sgrmouse() = 128. // ?1006
fn m_focus() = 256.    // ?1004
fn m_keypad() = 512.   // ESC = : application keypad
fn m_altscroll() = 1024. // ?1007: on the alternate screen, the wheel is the up and down keys

fn vt0(cols: int, rows: int) =
  (cols: cols, rows: rows, x: 0, y: 0, wrap: false, pen: penc(pen0()), sx: 0, sy: 0, spen: penc(pen0()),
   top: 0, bot: rows - 1, modes: m_cursor() + m_wrap(), title: "", alt: false, sbn: 0, bell: false, reply: "", pend: "").

// ---------- lines ----------

// a wide character's second cell (U+200B; see "wide characters")
fn pad() = from_byte(226) ++ from_byte(128) ++ from_byte(139).

fn blank(cols: int, pc: str) = (t: repeat(" ", cols), s: repeat(pc, cols)).
fn screen(n: int, cols: int, pc: str) = fold chars(repeat(" ", n)) from nil<ln> with (c, acc) => blank(cols, pc) :: acc.
fn get_l(l: list<ln>, y: int) = fold enumerate(l) from (t: "", s: "") with (e, acc) => if e.0 == y then e.1 else acc.
fn set_l(l: list<ln>, y: int, v: ln) = fold enumerate(l) from nil<ln> with (e, acc) => (if e.0 == y then v else e.1) :: acc.
fn app_l(a: list<ln>, b: list<ln>) = fold a from b with (x, acc) => x :: acc.
fn count_l(l: list<ln>) = fold l from 0 with (x, n) => n + 1.

// a wide character cut at column i (its pad there): both its cells blank
// (only rows that have a wide character look)
fn cut_wide(l: ln, i: int) =
  if i <= 0 || slice_chars(l.t, i, 1) != pad() then l
  else (t: slice_chars(l.t, 0, i - 1) ++ "  " ++ slice_chars(l.t, i + 1, length(l.t) - i - 1), s: l.s).
fn cut_wide2(l: ln, i: int, j: int) = if find(l.t, pad(), 0) < 0 then l else cut_wide(cut_wide(l, i), j).
// a line with cells [x, x + n) replaced by text t (n characters) written with pen pc
fn put(l0: ln, cols: int, x: int, t: str, n: int, pc: str) =
  let l = cut_wide2(l0, x, x + n) in
  (t: slice_chars(l.t, 0, x) ++ t ++ slice_chars(l.t, x + n, cols - x - n),
   s: slice(l.s, 0, x * pw()) ++ repeat(pc, n) ++ slice(l.s, (x + n) * pw(), (cols - x - n) * pw())).
// n cells at x taken out, the rest moved left, blanks at the end
fn del_cells(l0: ln, cols: int, x: int, n: int, pc: str) =
  let k = min2(n, cols - x) in
  let l = cut_wide2(l0, x, x + k) in
  (t: slice_chars(l.t, 0, x) ++ slice_chars(l.t, x + k, cols - x - k) ++ repeat(" ", k),
   s: slice(l.s, 0, x * pw()) ++ slice(l.s, (x + k) * pw(), (cols - x - k) * pw()) ++ repeat(pc, k)).
// n blanks put in at x, the rest moved right (what passes the end is lost)
fn ins_cells(l0: ln, cols: int, x: int, n: int, pc: str) =
  let k = min2(n, cols - x) in
  let l = cut_wide2(l0, x, cols - k) in
  (t: slice_chars(l.t, 0, x) ++ repeat(" ", k) ++ slice_chars(l.t, x, cols - x - k),
   s: slice(l.s, 0, x * pw()) ++ repeat(pc, k) ++ slice(l.s, x * pw(), (cols - x - k) * pw())).

// ---------- scrolling ----------

// the region top..bot moved up a line: its top line out (to the scrollback,
// on the main screen when the region starts at the top), a blank at its bottom
fn up1(s: scr, top: int, bot: int) =
  let b = blank(s.v.cols, erase_pc(s.v)) in
  let ls = fold enumerate(s.ls) from nil<ln> with (e, acc) =>
             if e.0 == top && top < bot then acc
             else if e.0 == top then b :: acc
             else if e.0 == bot then e.1 :: b :: acc
             else e.1 :: acc in
  let out = top == 0 && !s.v.alt in
  s with (ls: ls, gone: if out then app_l(s.gone, [get_l(s.ls, top)]) else s.gone).
// the region top..bot moved down a line: its bottom line lost, a blank at its top
fn down1(s: scr, top: int, bot: int) =
  let b = blank(s.v.cols, erase_pc(s.v)) in
  s with (ls: fold enumerate(s.ls) from nil<ln> with (e, acc) =>
                 if e.0 == bot && top < bot then acc
                 else if e.0 == bot then b :: acc
                 else if e.0 == top then b :: e.1 :: acc
                 else e.1 :: acc).
fn times(n: int, cap: int) = chars(repeat(" ", clamp(n, 0, cap))).
fn up_n(s: scr, top: int, bot: int, n: int) = fold times(n, bot - top + 1) from s with (c, a) => up1(a, top, bot).
fn down_n(s: scr, top: int, bot: int, n: int) = fold times(n, bot - top + 1) from s with (c, a) => down1(a, top, bot).

// line feed: down a line, the region scrolling at its bottom
fn index(s: scr) =
  if s.v.y == s.v.bot then up1(s, s.v.top, s.v.bot)
  else s with (v: s.v with (y: min2(s.v.y + 1, s.v.rows - 1))).
fn rindex(s: scr) =
  if s.v.y == s.v.top then down1(s, s.v.top, s.v.bot)
  else s with (v: s.v with (y: max2(s.v.y - 1, 0))).
fn newline(s: scr) = let s2 = index(s) in s2 with (v: s2.v with (x: 0, wrap: false)).

// ---------- text ----------

// text written at the cursor, n characters, all on this line
fn write(s: scr, t: str, n: int) =
  let v = s.v in
  let l0 = get_l(s.ls, v.y) in
  let l1 = if has_bit(v.modes, m_insert()) then ins_cells(l0, v.cols, v.x, n, v.pen) else l0 in
  let x2 = v.x + n in
  s with (ls: set_l(s.ls, v.y, put(l1, v.cols, v.x, t, n, v.pen)),
          v: v with (x: if x2 >= v.cols then v.cols - 1 else x2, wrap: x2 >= v.cols && has_bit(v.modes, m_wrap()))).

// ---------- wide characters ----------

// East Asian wide and fullwidth characters and emoji take two cells: in a
// row, the character and then pad(), a placeholder drawing leaves out.
// the code point of the UTF-8 character c
fn code_of(c: str) =
  let b0 = byte(c, 0) in
  if b0 < 128 then b0
  else if b0 < 224 then (b0 - 192) * 64 + (byte(c, 1) - 128)
  else if b0 < 240 then ((b0 - 224) * 64 + (byte(c, 1) - 128)) * 64 + (byte(c, 2) - 128)
  else (((b0 - 240) * 64 + (byte(c, 1) - 128)) * 64 + (byte(c, 2) - 128)) * 64 + (byte(c, 3) - 128).
fn in_r(n: int, lo: int, hi: int) = n >= lo && n <= hi.
// the tables (at the end): ranges of code points, each two numbers of 7
// digits (1000000 more than the code point), 8 ranges to a line
fn tbl_at(t: str, i: int, k: int) = num(slice(t, 1 + i / 8 * 113 + i % 8 * 14 + k * 7, 7), 1000000) - 1000000.
// u in one of the n ranges of table t (a binary search)
fn in_tbl(t: str, n: int, u: int) =
  if u < tbl_at(t, 0, 0) || u > tbl_at(t, n - 1, 1) then false
  else
    let r = fold times(10, 10) from (lo: 0, hi: n) with (c, b) =>
              if b.hi - b.lo <= 1 then b
              else let mid = (b.lo + b.hi) / 2 in if tbl_at(t, mid, 0) <= u then b with (lo: mid) else b with (hi: mid) in
    u <= tbl_at(t, r.lo, 1).
// the width of the characters of U+0000..U+FFFF, 16 at a time (w_line:
// a string for each 2048, unless they are all alike): 1 all one cell, 2
// all two, 0 all none, m some of each (looked up in the tables); above
// U+FFFF, the tables
fn w_class(u: int) = if u >= 65536 then "m" else w_line(u / 2048, u / 16 % 128).
// a character as cells: two for the wide ones (East Asian wide and
// fullwidth characters, emoji: it and pad()), none for the zero-width ones
// (combining marks, joiners, variation selectors: they are left out, a cell
// holds one code point), else one
fn cell_of(c: str) =
  let u = code_of(c) in let k = w_class(u) in
  if k == "1" then c
  else if k == "0" then ""
  else if k == "2" then c ++ pad()
  // (from U+1F000, where the emoji are, to the tags no zero-width ones)
  else if u < 126976 || u >= 917505 then (if in_tbl(zero_t(), 331, u) then "" else if in_tbl(wide_t(), 114, u) then c ++ pad() else c)
  else if in_tbl(wide_t(), 114, u) then c ++ pad()
  else c.
// text as cells: each wide character followed by pad(), the zero-width ones
// left out (plain ASCII as it is)
fn cells(t: str) =
  if len(t) == length(t) then t
  else
    // the characters, built from the bytes (a byte that continues one joins it)
    let r = fold rev(chars(t)) from (out: nil<str>, cur: "") with (c, a) =>
              if byte(c, 0) >= 128 && byte(c, 0) < 192 then a with (cur: a.cur ++ c)
              else (out: if a.cur == "" then a.out else cell_of(a.cur) :: a.out, cur: c) in
    let all = if r.cur == "" then r.out else cell_of(r.cur) :: r.out in
    join(rev(all)).

// a code point as UTF-8 (up to U+FFFF)
fn u8(u: int) =
  if u < 128 then from_byte(u)
  else if u < 2048 then from_byte(192 + u / 64) ++ from_byte(128 + u % 64)
  else from_byte(224 + u / 4096) ++ from_byte(128 + u / 64 % 64) ++ from_byte(128 + u % 64).
// the DEC line drawing set (ESC ( 0): the characters ` to ~ as lines and symbols
fn dec_codes() = [9670, 9618, 9225, 9228, 9229, 9226, 176, 177, 9252, 9227, 9496, 9488, 9484, 9492, 9532, 9146, 9147,
                  9472, 9148, 9149, 9500, 9508, 9524, 9516, 9474, 8804, 8805, 960, 8800, 163, 183].
fn dec_map(t: str) =
  join(fold chars(t) from nil<str> with (c, acc) =>
         (let b = byte(c, 0) in
          if b >= 96 && b <= 126 then u8(fold enumerate(dec_codes()) from 32 with (e, d) => if e.0 == b - 96 then e.1 else d)
          else c) :: acc).
fn dec_on(x: ex) = if has_bit(x.cs, 4) then has_bit(x.cs, 2) else has_bit(x.cs, 1).

// how many of the cells of t from at fit in room: one less when the last
// is a wide character's first (it goes to the next line whole)
fn fit_in(t: str, at: int, room: int) =
  if room >= 1 && slice_chars(t, at + room, 1) == pad() then room - 1 else room.
// the cells of t from at that go on a line with room cells: what fits, and
// a blank in the last cell when a wide character did not fit there
fn piece(t: str, at: int, room: int, left: int) =
  let f = fit_in(t, at, room) in
  let k = min2(max2(f, if room > 1 then 1 else 0), left) in
  if f < room then (t: slice_chars(t, at, k) ++ " ", n: k + 1, k: k) else (t: slice_chars(t, at, k), n: k, k: k).
// text: what fits on this line, then (with autowrap) the rest on the lines
// below, a line at a time
fn put_text(s0: scr, t1: str) =
  let t = cells(if dec_on(s0.x) then dec_map(t1) else t1) in
  if t == "" then s0 else
  let s = if s0.v.wrap then newline(s0) else s0 in
  let n = length(t) in
  let lastc = slice_chars(t, n - 1, 1) in
  let s1 = s with (x: s.x with (last: if lastc == pad() then slice_chars(t, n - 2, 1) else if n > 0 then lastc else s.x.last)) in
  let room = s.v.cols - s.v.x in
  if n <= room then write(s1, t, n)
  else if !has_bit(s.v.modes, m_wrap()) then
    write(s1, slice_chars(t, 0, room - 1) ++ slice_chars(t, n - 1, 1), room)
  else
    let p0 = piece(t, 0, room, n) in
    let first = write(s1, p0.t, p0.n) in
    let w = if s.v.cols > 1 then s.v.cols - 1 else 1 in
    let pieces = (n - p0.k + w - 1) / w + 1 in
    (fold times(pieces, 100000) from (s: first, at: p0.k) with (e, a) =>
       if a.at >= n then a
       else
         let p = piece(t, a.at, s.v.cols, n - a.at) in
         (s: write(newline(a.s), p.t, p.n), at: a.at + max2(p.k, 1))).s.

// ---------- erasing ----------

fn erase_in(l: ln, cols: int, x0: int, x1: int, pc: str) =
  let a = clamp(x0, 0, cols) in let b = clamp(x1, a, cols) in put(l, cols, a, repeat(" ", b - a), b - a, pc).
fn erase_line(s: scr, mode: int) =
  let v = s.v in let pc = erase_pc(v) in let l = get_l(s.ls, v.y) in
  s with (ls: set_l(s.ls, v.y,
            if mode == 1 then erase_in(l, v.cols, 0, v.x + 1, pc)
            else if mode == 2 then erase_in(l, v.cols, 0, v.cols, pc)
            else erase_in(l, v.cols, v.x, v.cols, pc))).
fn erase_screen(s: scr, mode: int) =
  let v = s.v in let pc = erase_pc(v) in
  // 3: the scrollback, not the screen
  if mode == 3 then s with (gone: nil<ln>, clr: true, v: v with (sbn: 0)) else
  s with (ls: fold enumerate(s.ls) from nil<ln> with (e, acc) =>
                (if mode == 0 && e.0 == v.y then erase_in(e.1, v.cols, v.x, v.cols, pc)
                 else if mode == 0 && e.0 > v.y then blank(v.cols, pc)
                 else if mode == 1 && e.0 == v.y then erase_in(e.1, v.cols, 0, v.x + 1, pc)
                 else if mode == 1 && e.0 < v.y then blank(v.cols, pc)
                 else if mode == 2 then blank(v.cols, pc)
                 else e.1) :: acc).

// ---------- SGR ----------

fn color(ps: list<str>, k: int) =
  let kind = param_num(nth_s(ps, k + 1), -1) in
  if kind == 5 then (c: clamp(param_num(nth_s(ps, k + 2), 0), 0, 255), skip: 2)
  else if kind == 2 then
    (c: 256 + clamp(param_num(nth_s(ps, k + 2), 0), 0, 255) * 65536 + clamp(param_num(nth_s(ps, k + 3), 0), 0, 255) * 256
        + clamp(param_num(nth_s(ps, k + 4), 0), 0, 255), skip: 4)
  else (c: -1, skip: 0).
// a color written with colons, in the one parameter: 38:5:N, 38:2:CS:R:G:B
// (CS, the color space, empty or not)
fn color_sub(q: str) =
  let ps = split(q, ":") in
  let kind = num(nth_s(ps, 1), -1) in
  if kind == 5 then clamp(num(nth_s(ps, 2), 0), 0, 255)
  else if kind == 2 then
    256 + clamp(num(nth_s(ps, 3), 0), 0, 255) * 65536 + clamp(num(nth_s(ps, 4), 0), 0, 255) * 256
        + clamp(num(nth_s(ps, 5), 0), 0, 255)
  else -1.
fn sgr1(ps: list<str>, k: int, p: pen) =
  let q = nth_s(ps, k) in
  let c = param_num(q, 0) in
  let sub = find(q, ":", 0) >= 0 in
  if sub && (c == 38 || c == 48) then
    let col = color_sub(q) in (p: if col < 0 then p else if c == 38 then p with (fg: col) else p with (bg: col), skip: 0)
  // 4:0 no underline, 4:N one of its kinds
  else if sub && c == 4 then (p: p with (fl: set_bit(p.fl, 8, num(slice(q, 2, len(q)), 1) != 0)), skip: 0)
  else if c == 0 then (p: pen0(), skip: 0)
  else if c >= 1 && c <= 9 && c != 6 then
    (p: p with (fl: set_bit(p.fl, if c == 1 then 1 else if c == 2 then 2 else if c == 3 then 4 else if c == 4 then 8
                                  else if c == 5 then 16 else if c == 7 then 32 else if c == 8 then 64 else 128, true)), skip: 0)
  else if c == 22 then (p: p with (fl: set_bit(set_bit(p.fl, 1, false), 2, false)), skip: 0)
  // 21: underlined twice (drawn as underlined)
  else if c == 21 then (p: p with (fl: set_bit(p.fl, 8, true)), skip: 0)
  else if c >= 23 && c <= 29 && c != 26 then
    (p: p with (fl: set_bit(p.fl, if c == 23 then 4 else if c == 24 then 8 else if c == 25 then 16
                                  else if c == 27 then 32 else if c == 28 then 64 else 128, false)), skip: 0)
  else if c >= 30 && c <= 37 then (p: p with (fg: c - 30), skip: 0)
  else if c == 39 then (p: p with (fg: -1), skip: 0)
  else if c >= 40 && c <= 47 then (p: p with (bg: c - 40), skip: 0)
  else if c == 49 then (p: p with (bg: -1), skip: 0)
  else if c >= 90 && c <= 97 then (p: p with (fg: c - 82), skip: 0)
  else if c >= 100 && c <= 107 then (p: p with (bg: c - 92), skip: 0)
  else if c == 38 then let r = color(ps, k) in (p: if r.c >= 0 then p with (fg: r.c) else p, skip: r.skip)
  else if c == 48 then let r = color(ps, k) in (p: if r.c >= 0 then p with (bg: r.c) else p, skip: r.skip)
  else (p: p, skip: 0).
fn sgr(v: vt, ps: list<str>) =
  let r = fold rev(enumerate(ps)) from (p: pen_of(v.pen), skip: 0) with (e, a) =>
            if a.skip > 0 then a with (skip: a.skip - 1) else sgr1(ps, e.0, a.p) in
  v with (pen: penc(r.p)).

// ---------- modes ----------

fn mode_bit(priv: str, n: int) =
  if priv == "?" then
    (if n == 25 then m_cursor() else if n == 7 then m_wrap() else if n == 1 then m_appcur() else if n == 2004 then m_paste()
     else if n == 6 then m_origin() else if n == 1000 || n == 1002 || n == 1003 then m_mouse()
     else if n == 1006 then m_sgrmouse() else if n == 1004 then m_focus() else if n == 1007 then m_altscroll() else 0)
  else if n == 4 then m_insert() else 0.
// the alternate screen (47, 1047), shown blank; the cursor stays where it is
fn alt_on(s: scr) =
  if s.v.alt then s
  else s with (sv: s.ls, ls: screen(s.v.rows, s.v.cols, penc(pen0())), v: s.v with (alt: true)).
fn alt_off(s: scr) =
  if !s.v.alt then s
  else s with (ls: if count_l(s.sv) == s.v.rows then s.sv else screen(s.v.rows, s.v.cols, penc(pen0())), sv: nil<ln>, v: s.v with (alt: false, wrap: false)).
// the cursor saved and restored (DECSC, DECRC; 1049 around the alternate screen)
fn save_cur(v: vt) = v with (sx: v.x, sy: v.y, spen: v.pen).
fn restore_cur(v: vt) = v with (x: min2(v.sx, v.cols - 1), y: min2(v.sy, v.rows - 1), pen: v.spen, wrap: false).
fn set_modes(s: scr, priv: str, ps: list<str>, on: bool) =
  fold rev(ps) from s with (p, a) =>
    let n = param_num(p, 0) in
    if priv == "?" && n == 1049 then
      (if on then alt_on(if a.v.alt then a else a with (v: save_cur(a.v))) else let b = alt_off(a) in b with (v: restore_cur(b.v)))
    else if priv == "?" && (n == 1047 || n == 47) then (if on then alt_on(a) else alt_off(a))
    else let b = mode_bit(priv, n) in
      if b == 0 then a
      else
        let v2 = a.v with (modes: set_bit(a.v.modes, b, on)) in
        // origin mode, set or reset, puts the cursor at its home
        a with (v: if b == m_origin() then v2 with (x: 0, y: if on then v2.top else 0, wrap: false) else v2).

// ---------- tabs ----------

fn ex0() = (tabs: "", last: "", cs: 0).
fn tabs_of(x: ex, cols: int) = if x.tabs == "" then slice(repeat("10000000", cols / 8 + 1), 0, cols) else x.tabs.
fn set_tab(x: ex, cols: int, at: int, c: str) =
  let t = tabs_of(x, cols) in slice(t, 0, at) ++ c ++ slice(t, at + 1, cols - at - 1).
// the next stop after column at (the last column if none)
fn next_tab(x: ex, cols: int, at: int) =
  if x.tabs == "" then min2((at / 8 + 1) * 8, cols - 1)
  else let i = find(x.tabs, "1", at + 1) in if i < 0 || i >= cols then cols - 1 else i.
// the stop before column at (the first column if none)
fn prev_tab(x: ex, cols: int, at: int) =
  if x.tabs == "" then (if at <= 0 then 0 else (at - 1) / 8 * 8)
  else
    let ps = split(slice(x.tabs, 0, max2(at, 0)), "1") in
    let lastp = (fold ps from (p: "", seen: false) with (q, a) => if a.seen then a else (p: q, seen: true)).p in
    if count_s(ps) <= 1 then 0 else at - len(lastp) - 1.
fn count_s(l: list<str>) = fold l from 0 with (x, n) => n + 1.

// the row a cursor goes to, n from 1: in origin mode, counted from the
// region's top and kept in it
fn row_to(v: vt, n: int) =
  if has_bit(v.modes, m_origin()) then clamp(v.top + n - 1, v.top, v.bot) else clamp(n - 1, 0, v.rows - 1).

// ---------- control sequences ----------

fn csi(s: scr, params: str, f: str) =
  let v = s.v in
  let priv = if starts_with(params, "?") || starts_with(params, ">") || starts_with(params, "=") || starts_with(params, "<")
             then slice(params, 0, 1) else "" in
  let ps = split(slice(params, len(priv), len(params)), ";") in
  let p1 = max2(param_num(nth_s(ps, 0), 1), 1) in
  let p0 = param_num(nth_s(ps, 0), 0) in
  let nowrap = v with (wrap: false) in
  if f == "A" then s with (v: nowrap with (y: max2(v.y - p1, if v.y >= v.top then v.top else 0)))
  else if f == "B" || f == "e" then s with (v: nowrap with (y: min2(v.y + p1, if v.y <= v.bot then v.bot else v.rows - 1)))
  else if f == "C" || f == "a" then s with (v: nowrap with (x: min2(v.x + p1, v.cols - 1)))
  else if f == "D" then s with (v: nowrap with (x: max2(v.x - p1, 0)))
  else if f == "E" then s with (v: nowrap with (x: 0, y: min2(v.y + p1, v.rows - 1)))
  else if f == "F" then s with (v: nowrap with (x: 0, y: max2(v.y - p1, 0)))
  else if f == "G" || f == "`" then s with (v: nowrap with (x: clamp(p1 - 1, 0, v.cols - 1)))
  else if f == "d" then s with (v: nowrap with (y: row_to(v, p1)))
  else if f == "H" || f == "f" then
    s with (v: nowrap with (y: row_to(v, max2(param_num(nth_s(ps, 0), 1), 1)),
                            x: clamp(max2(param_num(nth_s(ps, 1), 1), 1) - 1, 0, v.cols - 1)))
  else if f == "J" then erase_screen(s, p0)
  else if f == "K" then erase_line(s, p0)
  else if f == "X" then
    s with (ls: set_l(s.ls, v.y, erase_in(get_l(s.ls, v.y), v.cols, v.x, v.x + p1, erase_pc(v))))
  else if f == "P" then s with (v: nowrap, ls: set_l(s.ls, v.y, del_cells(get_l(s.ls, v.y), v.cols, v.x, p1, erase_pc(v))))
  else if f == "@" then s with (v: nowrap, ls: set_l(s.ls, v.y, ins_cells(get_l(s.ls, v.y), v.cols, v.x, p1, erase_pc(v))))
  else if f == "L" then if v.y < v.top || v.y > v.bot then s else let s2 = down_n(s, v.y, v.bot, p1) in s2 with (v: s2.v with (x: 0, wrap: false))
  else if f == "M" then if v.y < v.top || v.y > v.bot then s else let s2 = up_n(s, v.y, v.bot, p1) in s2 with (v: s2.v with (x: 0, wrap: false))
  else if f == "S" && priv == "" then up_n(s, v.top, v.bot, p1)
  else if f == "T" && priv == "" then down_n(s, v.top, v.bot, p1)
  else if f == "r" && priv == "" then
    let t = clamp(max2(param_num(nth_s(ps, 0), 1), 1) - 1, 0, v.rows - 1) in
    let b = clamp(param_num(nth_s(ps, 1), v.rows) - 1, 0, v.rows - 1) in
    if t < b then s with (v: nowrap with (top: t, bot: b, x: 0, y: if has_bit(v.modes, m_origin()) then t else 0)) else s
  else if f == "m" && priv == "" then s with (v: sgr(v, ps))
  else if f == "h" then set_modes(s, priv, ps, true)
  else if f == "l" then set_modes(s, priv, ps, false)
  else if f == "s" && priv == "" then s with (v: save_cur(v))
  else if f == "u" && priv == "" then s with (v: restore_cur(v))
  // tabs: forward (CHT), back (CBT), stops cleared (TBC: 0 here, 3 all)
  else if f == "I" && priv == "" then s with (v: nowrap with (x: fold times(p1, v.cols) from v.x with (c, x) => next_tab(s.x, v.cols, x)))
  else if f == "Z" && priv == "" then s with (v: nowrap with (x: fold times(p1, v.cols) from v.x with (c, x) => prev_tab(s.x, v.cols, x)))
  else if f == "g" && priv == "" && p0 == 0 then s with (x: s.x with (tabs: set_tab(s.x, v.cols, v.x, "0")))
  else if f == "g" && priv == "" && p0 == 3 then s with (x: s.x with (tabs: repeat("0", v.cols)))
  // REP: the character written last, again
  else if f == "b" && priv == "" then
    if s.x.last == "" then s else let r = put_text(s with (x: s.x with (cs: 0)), repeat(s.x.last, min2(p1, v.cols * v.rows))) in r with (x: r.x with (cs: s.x.cs))
  // DECSTR: a soft reset
  else if f == "p" && params == "!" then
    s with (v: nowrap with (modes: set_bit(set_bit(set_bit(set_bit(set_bit(set_bit(v.modes, m_cursor(), true), m_wrap(), true),
                                   m_insert(), false), m_origin(), false), m_appcur(), false), m_keypad(), false),
                            pen: penc(pen0()), top: 0, bot: v.rows - 1, sx: 0, sy: 0, spen: penc(pen0())),
            x: s.x with (cs: 0))
  else if f == "n" && priv == "" && p0 == 6 then
    s with (v: v with (reply: v.reply ++ "\e[" ++ show(v.y + 1) ++ ";" ++ show(v.x + 1) ++ "R"))
  else if f == "n" && priv == "" && p0 == 5 then s with (v: v with (reply: v.reply ++ "\e[0n"))
  else if f == "c" && priv == "" then s with (v: v with (reply: v.reply ++ "\e[?1;2c"))
  else if f == "c" && priv == ">" then s with (v: v with (reply: v.reply ++ "\e[>0;10;1c"))
  else s.

// OSC 7501 (the Program Status Protocol): key=value pairs joined by ':',
// msg in base64; the last of a key wins; a report without a known state, or
// with a message that does not decode to a line of text, is dropped
fn b64_val(c: str) = find("ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/", c, 0).
fn pow2(n: int) = if n <= 0 then 1 else if n == 1 then 2 else if n == 2 then 4 else if n == 3 then 8 else if n == 4 then 16
  else if n == 5 then 32 else if n == 6 then 64 else 128.
type b64 = (b: int, n: int, o: str, ok: bool).
fn b64_dec(t: str) =
  fold rev(chars(t)) from (b: 0, n: 0, o: "", ok: true) with (c, a) =>
    if c == "=" then a
    else let d = b64_val(c) in
      if d < 0 then a with (ok: false)
      else let b = (a.b % 64) * 64 + d in let n = a.n + 6 in
        if n >= 8 then
          let x = b / pow2(n - 8) in
          a with (b: b % pow2(n - 8), n: n - 8, o: a.o ++ from_byte(x), ok: a.ok && x >= 32 && x != 127)
        else a with (b: b, n: n).
fn kv(ps: list<str>, k: str) =
  fold rev(ps) from "" with (p, acc) => if starts_with(p, k ++ "=") then slice(p, len(k) + 1, len(p)) else acc.
fn status_state(st: str) =
  st == "idle" || st == "working" || st == "done" || st == "blocked" || st == "error" || st == "clear".
fn osc7501(s: scr, rest: str) =
  if rest == "?" then s with (v: s.v with (reply: s.v.reply ++ "\e]7501;?\e\\"))
  else
    let ps = split(rest, ":") in
    let st = kv(ps, "state") in
    let m = b64_dec(kv(ps, "msg")) in
    if !status_state(st) || !m.ok then s
    else s with (ev: app_t(s.ev, [tk(3, st ++ ":" ++ kv(ps, "kind") ++ ":" ++ kv(ps, "id"), m.o)])).

// titles (0, 2), progress (9;4), notifications (9, 777;notify), status (7501)
fn osc(s: scr, a: str) =
  let i = find(a, ";", 0) in
  let code = if i < 0 then a else slice(a, 0, i) in
  let rest = if i < 0 then "" else slice(a, i + 1, len(a)) in
  if (code == "0" || code == "2") && i >= 0 then s with (v: s.v with (title: rest))
  else if code == "9" && starts_with(rest, "4;") then
    let ps = split(rest, ";") in s with (ev: app_t(s.ev, [tk(1, nth_s(ps, 1), nth_s(ps, 2))]))
  else if code == "9" then s with (ev: app_t(s.ev, [tk(2, "", rest)]))
  else if code == "7501" && i >= 0 then osc7501(s, rest)
  else if code == "777" && starts_with(rest, "notify;") then
    let r2 = slice(rest, 7, len(rest)) in let j = find(r2, ";", 0) in
    s with (ev: app_t(s.ev, [tk(2, if j < 0 then r2 else slice(r2, 0, j), if j < 0 then "" else slice(r2, j + 1, len(r2)))]))
  else s.

fn esc(s: scr, a: str) =
  let v = s.v in
  if a == "7" then s with (v: save_cur(v))
  else if a == "8" then s with (v: restore_cur(v))
  else if a == "H" then s with (x: s.x with (tabs: set_tab(s.x, v.cols, v.x, "1")))
  // character sets: G0 and G1 the DEC line drawing set (0) or ASCII (the others)
  else if a == "(0" then s with (x: s.x with (cs: set_bit(s.x.cs, 1, true)))
  else if starts_with(a, "(") then s with (x: s.x with (cs: set_bit(s.x.cs, 1, false)))
  else if a == ")0" then s with (x: s.x with (cs: set_bit(s.x.cs, 2, true)))
  else if starts_with(a, ")") then s with (x: s.x with (cs: set_bit(s.x.cs, 2, false)))
  // DECALN: the screen full of E, the region all of it, the cursor home
  else if a == "#8" then
    s with (ls: fold s.ls from nil<ln> with (l, acc) => (t: repeat("E", v.cols), s: repeat(penc(pen0()), v.cols)) :: acc,
            v: v with (top: 0, bot: v.rows - 1, x: 0, y: 0, wrap: false))
  else if a == "D" then index(s)
  else if a == "E" then newline(s)
  else if a == "M" then rindex(s)
  else if a == "=" then s with (v: v with (modes: set_bit(v.modes, m_keypad(), true)))
  else if a == ">" then s with (v: v with (modes: set_bit(v.modes, m_keypad(), false)))
  else if a == "c" then
    s with (v: vt0(v.cols, v.rows) with (title: v.title, sbn: v.sbn), ls: screen(v.rows, v.cols, penc(pen0())), sv: nil<ln>, x: ex0())
  else s.

fn ctl(s: scr, c: str) =
  let v = s.v in
  if c == "\r" then s with (v: v with (x: 0, wrap: false))
  else if c == "\n" then index(s with (v: v with (wrap: false)))
  else if c == from_byte(8) then s with (v: v with (x: max2(v.x - 1, 0), wrap: false))
  else if c == "\t" then s with (v: v with (x: next_tab(s.x, v.cols, v.x)))
  // SO, SI: G1, G0
  else if c == from_byte(14) then s with (x: s.x with (cs: set_bit(s.x.cs, 4, true)))
  else if c == from_byte(15) then s with (x: s.x with (cs: set_bit(s.x.cs, 4, false)))
  else if c == from_byte(7) then s with (v: v with (bell: true))
  else if c == from_byte(11) || c == from_byte(12) then index(s)
  else s.

// (REP repeats the character just written: anything else between them
// leaves nothing to repeat)
fn step(s0: scr, t: tok) =
  if t.k == 0 then put_text(s0, t.a)
  else if t.k == 2 && t.b == "b" then csi(s0, t.a, t.b)
  else
    let s = if s0.x.last == "" then s0 else s0 with (x: s0.x with (last: "")) in
    if t.k == 1 then ctl(s, t.a)
    else if t.k == 2 then csi(s, t.a, t.b)
    else if t.k == 3 then osc(s, t.a)
    else if t.k == 4 then esc(s, t.a)
    else s.

// ---------- tokens ----------

fn tk(k: int, a: str, b: str) = (k: k, a: a, b: b).
fn app_t(a: list<tok>, b: list<tok>) = fold a from b with (x, acc) => x :: acc.
fn is_ctl(c: str) = let b = byte(c, 0) in (b >= 0 && b < 32) || b == 127.
// the control characters but line feed, carriage return and escape
fn ctl_bytes() = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 30, 31, 127].
// text with none of them (looked for once a tick, in all that came)
fn plain(t: str) = fold ctl_bytes() from true with (b, ok) => ok && find(t, from_byte(b), 0) < 0.

// a piece of text: its runs, and the controls between them (simple: it has
// no controls but line feeds and carriage returns)
fn text_toks(t: str, simple: bool) =
  if t == "" then nil<tok>
  else
    if simple then
      // lines, and carriage returns within them
      let lines = split(t, "\n") in
      fold enumerate(lines) from nil<tok> with (e, acc) =>
        let parts = split(e.1, "\r") in
        let here = fold enumerate(parts) from nil<tok> with (q, a2) =>
                     app_t(if q.0 > 0 then [tk(1, "\r", "")] else nil<tok>,
                           app_t(if q.1 == "" then nil<tok> else [tk(0, q.1, "")], a2)) in
        app_t(if e.0 > 0 then app_t([tk(1, "\n", "")], here) else here, acc)
    else
      // the slow way, a byte at a time (backspaces, tabs, bells): the runs
      // between the controls, from the end (end: where the run after this
      // byte ends); controls that do nothing here are left out by ctl
      let r = fold enumerate(chars(t)) from (toks: nil<tok>, end: len(t)) with (e, a) =>
                if is_ctl(e.1) then
                  let run = slice(t, e.0 + 1, a.end - e.0 - 1) in
                  (toks: tk(1, e.1, "") :: (if run == "" then a.toks else tk(0, run, "") :: a.toks), end: e.0)
                else a in
      let run0 = slice(t, 0, r.end) in
      if run0 == "" then r.toks else tk(0, run0, "") :: r.toks.

fn final_at(p: str) =
  fold rev(enumerate(chars(slice(p, 1, 64)))) from -1 with (e, acc) =>
    if acc >= 0 then acc else let b = byte(e.1, 0) in if b >= 64 && b <= 126 then e.0 + 1 else acc.

// one piece after an escape: its sequence, then text
fn piece_toks(p: str, last: bool, simple: bool) =
  let c = slice(p, 0, 1) in
  if p == "" then (toks: nil<tok>, pend: if last then "\e" else "")
  else if c == "[" then
    let f = final_at(p) in
    if f < 0 then (toks: nil<tok>, pend: if last && len(p) < 64 then "\e" ++ p else "")
    else (toks: tk(2, slice(p, 1, f - 1), slice(p, f, 1)) :: text_toks(slice(p, f + 1, len(p)), simple), pend: "")
  else if c == "]" || c == "P" || c == "_" || c == "^" || c == "X" then
    let b = find(p, from_byte(7), 1) in
    if b >= 0 then (toks: app_t(if c == "]" then [tk(3, slice(p, 1, b - 1), "")] else nil<tok>,
                                text_toks(slice(p, b + 1, len(p)), simple)), pend: "")
    else if last then (toks: nil<tok>, pend: if len(p) < 4096 then "\e" ++ p else "")
    else (toks: if c == "]" then [tk(3, slice(p, 1, len(p)), "")] else nil<tok>, pend: "")
  else if c == "\\" then (toks: text_toks(slice(p, 1, len(p)), simple), pend: "")
  else if c == "(" || c == ")" || c == "*" || c == "+" || c == "#" then
    if len(p) < 2 && last then (toks: nil<tok>, pend: "\e" ++ p)
    else (toks: tk(4, slice(p, 0, 2), "") :: text_toks(slice(p, 2, len(p)), simple), pend: "")
  else (toks: tk(4, c, "") :: text_toks(slice(p, 1, len(p)), simple), pend: "").

// what came, with what was left over from the last tick: its tokens, and the
// start of a sequence it ends with
fn tokens(src: str) =
  let ps = split(src, "\e") in
  let n = fold ps from 0 with (p, k) => k + 1 in
  let simple = plain(src) in
  fold enumerate(ps) from (toks: nil<tok>, pend: "") with (e, acc) =>
    if e.0 == 0 then acc with (toks: app_t(text_toks(e.1, simple), acc.toks))
    else let r = piece_toks(e.1, e.0 == n - 1, simple) in (toks: app_t(r.toks, acc.toks), pend: if e.0 == n - 1 then r.pend else acc.pend).

fn run(v: vt, x: ex, ls: list<ln>, sv: list<ln>, src: str) =
  let tt = tokens(v.pend ++ src) in
  let s0 = (v: v with (pend: tt.pend, bell: false, reply: ""), ls: ls, gone: nil<ln>, sv: sv, ev: nil<tok>, x: x, clr: false) in
  let s1 = fold rev(tt.toks) from s0 with (t, s) => step(s, t) in
  s1 with (v: s1.v with (sbn: s1.v.sbn + count_l(s1.gone))).

// a new size: rows kept from the top (the cursor's line kept on screen),
// each cut or padded to the new width
fn fit(l: ln, cols: int, old: int, pc: str) =
  if cols <= old then (t: slice_chars(l.t, 0, cols), s: slice(l.s, 0, cols * pw()))
  else (t: l.t ++ repeat(" ", cols - old), s: l.s ++ repeat(pc, cols - old)).
fn resize(v: vt, x: ex, ls: list<ln>, sv0: list<ln>, cols: int, rows: int) =
  let pc = penc(pen0()) in
  let drop = max2(v.y - (rows - 1), 0) in
  let kept = fold enumerate(ls) from nil<ln> with (e, acc) =>
               if e.0 < drop || e.0 >= drop + rows then acc else fit(e.1, cols, v.cols, pc) :: acc in
  let n = count_l(kept) in
  let gone = fold enumerate(ls) from nil<ln> with (e, acc) => if e.0 < drop && !v.alt then e.1 :: acc else acc in
  // the main screen kept while the alternate one is shown: cut or padded too
  let sv = fold enumerate(sv0) from nil<ln> with (e, acc) => if e.0 >= rows then acc else fit(e.1, cols, v.cols, pc) :: acc in
  (v: v with (cols: cols, rows: rows, x: min2(v.x, cols - 1), y: v.y - drop, top: 0, bot: rows - 1, wrap: false,
              sbn: v.sbn + count_l(gone)),
   ls: app_l(kept, screen(rows - n, cols, pc)), gone: gone,
   sv: if v.alt then app_l(sv, screen(rows - count_l(sv), cols, pc)) else nil<ln>, ev: nil<tok>,
   x: x with (tabs: ""), clr: false).

// ---------- the tick ----------

view vt_now(v: vt)
vt_now(v) :- term(v).
vt_now(vt0(80, 24)) :- not term(_).
key vt_now().

view rows_now(l: list<(int, ln)>)
rows_now(collect((y, (t: t, s: s)))) :- row(y, t, s).
view alts_now(l: list<(int, ln)>)
alts_now(collect((y, (t: t, s: s)))) :- alt_row(y, t, s).
fn vals(l: list<(int, ln)>) = fold l from nil<ln> with (e, acc) => e.1 :: acc.

view ls_now(l: list<ln>)
ls_now(vals(l)) :- rows_now(l).
ls_now(screen(v.rows, v.cols, penc(pen0()))) :- vt_now(v), not rows_now(_).
key ls_now().
view sv_now(l: list<ln>)
sv_now(vals(l)) :- alts_now(l).
sv_now(nil<ln>) :- not alts_now(_).
key sv_now().

// what came this tick, as one chunk (the host sends one), and the size
// asked for (the first, if several)
view chunks(l: list<(int, str)>)
chunks(collect((r, b))) :- data(r, b).
view chunk(b: str)
chunk(join(fold l from nil<str> with (e, acc) => e.1 :: acc)) :- chunks(l).
key chunk().
view sizes(l: list<(int, int)>)
sizes(collect((c, r))) :- size(_, c, r), c > 0, r > 0.
view new_size(c: int, r: int)
new_size(s.0, s.1) :- sizes(l), s = fold l from (0, 0) with (e, acc) => e.
key new_size().

// a run that starts again: the screen's lines (to its last line with
// anything on it) and a line saying so go to the scrollback; the screen is
// cleared, the cursor at its top, the modes as at the start
fn blank_line(l: ln) = trim_r(join(split(l.t, " "))) == "".
fn resumed(v: vt, ls: list<ln>) =
  let n = fold enumerate(ls) from 0 with (e, m) => if m == 0 && !blank_line(e.1) then e.0 + 1 else m in
  let used = fold enumerate(ls) from nil<ln> with (e, acc) => if e.0 < n then e.1 :: acc else acc in
  let h = from_byte(226) ++ from_byte(148) ++ from_byte(128) in
  let note = h ++ h ++ " what it printed before the app restarted " ++ h ++ h in
  let sep = put(blank(v.cols, penc(pen0())), v.cols, 0, slice_chars(note, 0, v.cols), min2(length(note), v.cols),
                penc(pen0() with (fl: 2))) in
  let gone = app_l(used, [sep]) in
  (v: vt0(v.cols, v.rows) with (title: v.title, sbn: v.sbn + count_l(gone)),
   ls: screen(v.rows, v.cols, penc(pen0())), gone: gone, sv: nil<ln>, ev: nil<tok>, x: ex0(), clr: false).

view ex_now(e: ex)
ex_now(e) :- extra(e).
ex_now(ex0()) :- not extra(_).
key ex_now().

view out(o: scr)
out(run(v, x, l, a, b)) :- chunk(b), vt_now(v), ex_now(x), ls_now(l), sv_now(a), not new_size(_, _), not resume(_).
out(resize(v, x, l, a, c, r)) :- new_size(c, r), c > 0, r > 0, vt_now(v), ex_now(x), ls_now(l), sv_now(a), not resume(_).
out(resumed(v, l)) :- resume(_), vt_now(v), ls_now(l).
key out().

next term(o.v) :- out(o).
next term(v) :- term(v), not out(_).
next extra(o.x) :- out(o).
next extra(e) :- extra(e), not out(_).
next row(y, e.t, e.s) :- out(o), (y, e) in enumerate(o.ls).
next row(y, t, s) :- row(y, t, s), not out(_).
next alt_row(y, e.t, e.s) :- out(o), (y, e) in enumerate(o.sv).
next alt_row(y, t, s) :- alt_row(y, t, s), not out(_).
// the scrollback: the lines that went, after the old ones (none, when it
// was cleared); the oldest go past sb_max()
view sbn_now(n: int)
sbn_now(v.sbn) :- vt_now(v).
key sbn_now().
view cleared(z: int)
cleared(0) :- out(o), o.clr.
next sb(b + k, e.t, e.s) :- out(o), not cleared(_), sbn_now(b), (k, e) in enumerate(o.gone), k >= 0.
next sb(k, e.t, e.s) :- out(o), cleared(_), (k, e) in enumerate(o.gone), k >= 0.
next sb(n, t, s) :- sb(n, t, s), out(o), not cleared(_), sbn_now(b), n < b, n >= o.v.sbn - sb_max().
next sb(n, t, s) :- sb(n, t, s), not out(_).

line(rid, y, t) :- peek(rid), row(y, t, _).
reply(rid, o.v.reply) :- data(rid, _), out(o), o.v.reply != "".
title(rid, o.v.title) :- data(rid, _), out(o), vt_now(v), o.v.title != v.title.
bell(rid) :- data(rid, _), out(o), o.v.bell.
progress(rid, num(e.a, 0), num(e.b, 0)) :- data(rid, _), out(o), e in o.ev, e.k == 1.
notify(rid, e.a, e.b) :- data(rid, _), out(o), e in o.ev, e.k == 2.
status(rid, nth_s(f, 0), nth_s(f, 1), e.b, nth_s(f, 2)) :- data(rid, _), out(o), e in o.ev, e.k == 3, f = split(e.a, ":").

// ---------- keys ----------

// A key pressed in the terminal (its name as the browser gives it: "a",
// "Enter", "ArrowUp", "F5"...; mods: shift 1, alt 2, ctrl 4, meta 8; text:
// what it types, if anything), pasted text and focus, as the bytes programs
// expect, in the modes they asked for.

fn csi_key(final: str, mods: int) = if mods == 0 then "\e[" ++ final else "\e[1;" ++ show(1 + mods % 8) ++ final.
fn tilde_key(n: int, mods: int) = if mods == 0 then "\e[" ++ show(n) ++ "~" else "\e[" ++ show(n) ++ ";" ++ show(1 + mods % 8) ++ "~".
fn arrow(final: str, mods: int, app: bool) = if mods == 0 && app then "\eO" ++ final else csi_key(final, mods).
fn fkey(n: int, mods: int) =
  if n >= 1 && n <= 4 then (if mods == 0 then "\eO" ++ slice("PQRS", n - 1, 1) else csi_key(slice("PQRS", n - 1, 1), mods))
  else tilde_key(if n == 5 then 15 else if n <= 10 then n + 11 else n + 12, mods).
// ctrl and a letter (or @ [ \ ] ^ _): its control byte
fn ctrl_byte(t: str) =
  let b = byte(upper(t), 0) in if len(t) == 1 && b >= 64 && b <= 95 then from_byte(b - 64) else if t == " " then from_byte(0) else "".
fn key_bytes(key: str, mods: int, t: str, modes: int) =
  let app = has_bit(modes, m_appcur()) in
  let ctrl = has_bit(mods, 4) in
  let alt = has_bit(mods, 2) in
  let named =
    if key == "Enter" then "\r"
    else if key == "Backspace" then (if ctrl then from_byte(8) else from_byte(127))
    else if key == "Tab" then (if has_bit(mods, 1) then "\e[Z" else "\t")
    else if key == "Escape" then "\e"
    else if key == "ArrowUp" then arrow("A", mods, app)
    else if key == "ArrowDown" then arrow("B", mods, app)
    else if key == "ArrowRight" then arrow("C", mods, app)
    else if key == "ArrowLeft" then arrow("D", mods, app)
    else if key == "Home" then arrow("H", mods, app)
    else if key == "End" then arrow("F", mods, app)
    else if key == "Insert" then tilde_key(2, mods)
    else if key == "Delete" then tilde_key(3, mods)
    else if key == "PageUp" then tilde_key(5, mods)
    else if key == "PageDown" then tilde_key(6, mods)
    else if starts_with(key, "F") && len(key) <= 3 then (match int(slice(key, 1, 2)) with none => "" | some(n) => if n >= 1 && n <= 12 then fkey(n, mods) else "")
    else "" in
  let typed = if ctrl then ctrl_byte(t) else t in
  let b = if named != "" then named else typed in
  if alt && b != "" && !starts_with(b, "\e") then "\e" ++ b else b.

input key(rid: int, key: str, mods: int, text: str)
input paste(rid: int, text: str)
input focus(rid: int, on: bool)
output send(rid: int, bytes: str)

send(rid, b) :- key(rid, k, m, t), vt_now(v), b = key_bytes(k, m, t, v.modes), b != "", !page_key(k, m).

// ---------- the scrollback, scrolled through ----------

// The wheel (lines up, negative for down; at a cell, col and row from 0):
// - a program that asked for the mouse (?1000, ?1002, ?1003) gets it as the
//   mouse's wheel, there (as ?1006 says, or in the old encoding);
// - otherwise, on the alternate screen (a full-screen program), the up and
//   down keys if the program asked for that (?1007), and nothing if not
//   (keys it did not ask for would be typed into it);
// - otherwise, and with shift+PageUp/PageDown, it moves the view up into the
//   scrollback and back; a key that types something brings it back to the
//   bottom.
input wheel(rid: int, lines: int, col: int, row: int)
// the mouse's wheel, up or down at a cell, as the program asked: ?1006's
// text, or the old bytes (coordinates up to 94, so the bytes stay ASCII)
fn wheel_report(up: bool, col: int, row: int, modes: int) =
  let b = if up then 64 else 65 in
  if has_bit(modes, m_sgrmouse()) then "\e[<" ++ show(b) ++ ";" ++ show(col + 1) ++ ";" ++ show(row + 1) ++ "M"
  else "\e[M" ++ from_byte(32 + b) ++ from_byte(33 + clamp(col, 0, 93)) ++ from_byte(33 + clamp(row, 0, 93)).
fn page_key(k: str, m: int) = m % 8 == 1 && (k == "PageUp" || k == "PageDown").
view kept_lines(n: int)
kept_lines(min2(v.sbn, sb_max())) :- vt_now(v).
key kept_lines().
view voff_now(n: int)
voff_now(n) :- voff(n).
voff_now(0) :- not voff(_).
key voff_now().
view scroll_step(n: int)
scroll_step(l) :- wheel(_, l, _, _), vt_now(v), !v.alt, !has_bit(v.modes, m_mouse()).
scroll_step(if k == "PageUp" then v.rows - 1 else 1 - v.rows) :- key(_, k, m, _), page_key(k, m), vt_now(v).
view scroll_by(n: int)
scroll_by(sum(d)) :- scroll_step(d).
next voff(clamp(o + d, 0, n)) :- scroll_by(d), voff_now(o), kept_lines(n).
next voff(0) :- key(_, k, m, _), !page_key(k, m), not scroll_by(_).
next voff(o) :- voff(o), not scroll_by(_), not key(_, _, _, _).
send(rid, repeat(if l > 0 then arrow("A", 0, has_bit(v.modes, m_appcur())) else arrow("B", 0, has_bit(v.modes, m_appcur())),
                 min2(if l > 0 then l else 0 - l, 20))) :-
  wheel(rid, l, _, _), vt_now(v), v.alt, has_bit(v.modes, m_altscroll()), !has_bit(v.modes, m_mouse()), l != 0.
send(rid, repeat(wheel_report(l > 0, clamp(c, 0, v.cols - 1), clamp(r, 0, v.rows - 1), v.modes), min2(if l > 0 then l else 0 - l, 10))) :-
  wheel(rid, l, c, r), vt_now(v), has_bit(v.modes, m_mouse()), l != 0.
send(rid, if has_bit(v.modes, m_paste()) then "\e[200~" ++ t ++ "\e[201~" else t) :- paste(rid, t), vt_now(v), t != "".
send(rid, if on then "\e[I" else "\e[O") :- focus(rid, on), vt_now(v), has_bit(v.modes, m_focus()).

// ---------- drawing ----------

// A row is drawn as the runs of its cells that share a pen (and the cursor's
// cell, alone), each a span with the pen's style.

type run = (at: int, n: int, pc: str).

fn hex2(n: int) = let d = "0123456789abcdef" in slice(d, clamp(n, 0, 255) / 16, 1) ++ slice(d, clamp(n, 0, 255) % 16, 1).
fn rgb(r: int, g: int, b: int) = "#" ++ hex2(r) ++ hex2(g) ++ hex2(b).
fn cube(i: int) = if i == 0 then 0 else 55 + i * 40.
// a color as CSS: the first 16 are the theme's (--t0 .. --t15), the rest the
// 6x6x6 cube, the grays and true colors
fn css_color(c: int) =
  if c < 16 then "var(--t" ++ show(c) ++ ")"
  else if c < 232 then rgb(cube((c - 16) / 36), cube((c - 16) / 6 % 6), cube((c - 16) % 6))
  else if c < 256 then let g = 8 + (c - 232) * 10 in rgb(g, g, g)
  else let v = c - 256 in rgb(v / 65536, v / 256 % 256, v % 256).
fn style_of(pc: str, cursor: bool) =
  let p = pen_of(pc) in
  let inv = has_bit(p.fl, 32) != cursor in
  // bold shows the bright version of the first 8 colors, as most terminals do
  let fg0 = if has_bit(p.fl, 1) && p.fg >= 0 && p.fg < 8 then p.fg + 8 else p.fg in
  let fg = if inv then p.bg else fg0 in
  let bg = if inv then fg0 else p.bg in
  (if fg >= 0 then "color:" ++ css_color(fg) ++ ";" else if inv then "color:var(--tbg);" else "")
  ++ (if bg >= 0 then "background:" ++ css_color(bg) ++ ";" else if inv then "background:var(--tfg);" else "")
  ++ (if has_bit(p.fl, 1) then "font-weight:bold;" else "")
  ++ (if has_bit(p.fl, 2) then "opacity:.6;" else "")
  ++ (if has_bit(p.fl, 4) then "font-style:italic;" else "")
  ++ (if has_bit(p.fl, 8) && has_bit(p.fl, 128) then "text-decoration:underline line-through;"
      else if has_bit(p.fl, 8) then "text-decoration:underline;"
      else if has_bit(p.fl, 128) then "text-decoration:line-through;" else "")
  ++ (if has_bit(p.fl, 64) then "visibility:hidden;" else "").

// the web addresses in a row's text (up to 8): their columns, start and end
type span2 = (a: int, b: int).
fn url_at(t: str, at: int) =
  let h1 = find(t, "https://", at) in let h2 = find(t, "http://", at) in
  if h1 < 0 then h2 else if h2 < 0 then h1 else min2(h1, h2).
fn url_end(t: str, i: int) =
  let sp = find(t, " ", i) in
  let e0 = if sp < 0 then len(t) else sp in
  // a closing mark right after an address is not part of it
  fold times(3, 3) from e0 with (c, e) => if closing_mark(slice(t, e - 1, 1)) && e > 0 then e - 1 else e.
fn closing_mark(c: str) = c == ")" || c == "." || c == "," || c == "'" || c == "\"" || c == ";" || c == ":" || c == "]".
fn urls(t: str) =
  (fold times(8, 8) from (at: 0, out: nil<span2>) with (c, acc) =>
     let i = url_at(t, acc.at) in
     if acc.at < 0 || i < 0 then acc with (at: -1)
     else let e = url_end(t, i) in
       (at: e, out: (a: length(slice(t, 0, i)), b: length(slice(t, 0, e))) :: acc.out)).out.
fn in_url(c: int, us: list<span2>) = fold us from false with (u, f) => f || (c >= u.a && c < u.b).

// the runs of a row, left to right; the cursor (at column cx, -1 for none)
// is a run of its own, and so is each web address. A run is found run by
// run, not cell by cell: its length is the longest stretch of styles equal
// to its first (a binary search, each step one comparison of the styles'
// text), cut at the next of the cursor, an address's start or end, and the
// row's end (most runs reach it: one comparison). The runs are taken eight
// at a time (`eights`: one step for each eight columns, `eight`: eight
// steps), so a row of a few runs takes a few steps, not one per column.
fn same_run(s: str, at: int, m: int, c: str) = slice(s, at * pw(), m * pw()) == repeat(c, m).
fn run_len(s: str, at: int, left: int) =
  let c = slice(s, at * pw(), pw()) in
  if same_run(s, at, left, c) then left
  else
    (fold times(14, 14) from (lo: 1, hi: left) with (e, b) =>
       if b.hi - b.lo <= 1 then b
       else let mid = (b.lo + b.hi) / 2 in if same_run(s, at, mid, c) then b with (lo: mid) else b with (hi: mid)).lo.
fn cut_after(at: int, x: int, lim: int) = if x > at && x < lim then x else lim.
fn next_cut(at: int, cx: int, us: list<span2>, cols: int) =
  let l0 = cut_after(at, cx, cut_after(at, cx + 1, cols)) in
  fold us from l0 with (u, lim) => cut_after(at, u.a, cut_after(at, u.b, lim)).
type scan = (rs: list<run>, at: int).
fn run_step(l: ln, cols: int, cx: int, us: list<span2>, a: scan) =
  if a.at >= cols then a
  else
    let lim = next_cut(a.at, cx, us, cols) in
    let n = if a.at == cx then 1 else run_len(l.s, a.at, lim - a.at) in
    let pc = slice(l.s, a.at * pw(), pw()) ++ (if a.at == cx then "#" else "") ++ (if in_url(a.at, us) then "@" else "") in
    (rs: (at: a.at, n: n, pc: pc) :: a.rs, at: a.at + n).
fn runs(l: ln, cols: int, cx: int, eights: list<str>, eight: list<str>) =
  let us = if find(l.t, "http", 0) < 0 then nil<span2> else urls(l.t) in
  let r = fold eights from (rs: nil<run>, at: 0) with (e, a) =>
            if a.at >= cols then a else fold eight from a with (f, b) => run_step(l, cols, cx, us, b) in
  rev(r.rs).

view screen_rows(y: int, t: str, s: str)
screen_rows(y, t, s) :- row(y, t, s).
view cursor_at(x: int, y: int)
cursor_at(if c then v.x else -1, if c then v.y else -1) :- vt_now(v), c = has_bit(v.modes, m_cursor()).
key cursor_at().

// the lines on view: the screen, or (scrolled up by off) the last off lines
// of the scrollback and the top of the screen
view vis(y: int, t: str, s: str)
vis(y, t, s) :- row(y, t, s), voff_now(0).
vis(r + off, t, s) :- row(r, t, s), voff_now(off), off > 0, vt_now(v), r >= 0, r + off < v.rows.
vis(y, t, s) :- sb(n, t, s), voff_now(off), off > 0, vt_now(v), sbn_now(b), y = n - b + off, y >= 0, y < off, y < v.rows.
key vis(y).

// the lists runs() steps along, made once a draw: one item for each eight
// columns, and eight items
view cells_now(eights: list<str>, eight: list<str>)
cells_now(times((v.cols + 7) / 8, 10000), times(8, 8)) :- draw(_), vt_now(v).
key cells_now().

// the spans of each row: k-th run of row y, its text and style
view cell_run(y: int, k: int, text: str, style: str, url: bool)
cell_run(y, k, join(split(slice_chars(t, r.at, r.n), pad())), style_of(slice(r.pc, 0, pw()), find(r.pc, "#", 0) >= 0),
         find(r.pc, "@", 0) >= 0) :-
  draw(_), vis(y, t, s), vt_now(v), cursor_at(cx0, cy0), voff_now(off), cx = cx0, cy = cy0 + off, cells_now(c8, c1),
  (k, r) in enumerate(runs((t: t, s: s), v.cols, if cy == y then cx else -1, c8, c1)),
  k >= 0, k < 1000, y >= 0.
key cell_run(y, k).

page {
  <div #tscreen[0] class="tscreen">
    {for vis(y, _, _)}
      <div #trow[y] class="trow" order={y}>
        {for cell_run(y, k, ct, cs, cu)}<span #tsp[y * 1000 + k] style={cs} order={k} data-url={if cu then ct else ""}>{ct}</span>{/for}
      </div>
    {/for}
  </div>
}
// ---------- character widths ----------

// xterm.js's, with Unicode 11 (what runtime/test/term_conf/widths.js writes)
// 114 ranges
fn wide_t() = """
1004352100444710089861008987100900110090021009193100919610092001009200100920310092031009725100972610097481009749
1009800100981110098551009855100987510098751009889100988910098981009899100991710099181009924100992510099341009934
1009940100994010099621009962100997010099711009973100997310099781009978100998110099811009989100998910099941009995
1010024101002410100601010060101006210100621010067101006910100711010071101013310101351010160101016010101751010175
1011035101103610110881011088101109310110931011904101192910119311012019101203210122451012272101228310122881012329
1012334101235010123531012438101244310125431012549101259110125931012686101268810127301012736101277110127841012830
1012832101287110128801019903101996810421241042128104218210433601043388104403210552031063744106425510650401065049
1065072106510610651081065126106512810651311065281106537610655041065510109417610941791094208110034311003521101106
1110592111087811109281110930111094811109511110960111135511269801126980112718311271831127374112737411273771127386
1127488112749011275041127547112755211275601127568112756911275841127589112774411277761127789112779711277991127868
1127870112789111279041127946112795111279551127968112798411279881127988112799211280621128064112806411280661128252
1128255112831711283311128334112833611283591128378112837811284051128406112842011284201128507112859111286401128709
1128716112871611287201128722112872511287251128747112874811287561128762112899211290031129293112939311293951129398
1129402112944211294451129450112945411294821129485112953511296481129651112965611296581129664112966611296801129685
1131072119660511966081262141""".
// 331 ranges
fn zero_t() = """
1000768100087910011551001161100142510014691001471100147110014731001474100147610014771001479100147910015361001541
1001552100156210015641001564100161110016311001648100164810017501001757100175910017641001767100176810017701001773
1001807100180710018091001809100184010018661001958100196810020271002035100204510020451002070100207310020751002083
1002085100208710020891002093100213710021391002259100230610023621002362100236410023641002369100237610023811002381
1002385100239110024021002403100243310024331002492100249210024971002500100250910025091002530100253110025581002558
1002561100256210026201002620100262510026261002631100263210026351002637100264110026411002672100267310026771002677
1002689100269010027481002748100275310027571002759100276010027651002765100278610027871002810100281510028171002817
1002876100287610028791002879100288110028841002893100289310029021002902100291410029151002946100294610030081003008
1003021100302110030721003072100307610030761003134100313610031421003144100314610031491003157100315810031701003171
1003201100320110032601003260100326310032631003270100327010032761003277100329810032991003328100332910033871003388
1003393100339610034051003405100342610034271003530100353010035381003540100354210035421003633100363310036361003642
1003655100366210037611003761100376410037721003784100378910038641003865100389310038931003895100389510038971003897
1003953100396610039681003972100397410039751003981100399110039931004028100403810040381004141100414410041461004151
1004153100415410041571004158100418410041851004190100419210042091004212100422610042261004229100423010042371004237
1004253100425310044481004607100495710049591005906100590810059381005940100597010059711006002100600310060681006069
1006071100607710060861006086100608910060991006109100610910061551006158100627710062781006313100631310064321006434
1006439100644010064501006450100645710064591006679100668010066831006683100674210067421006744100675010067521006752
1006754100675410067571006764100677110067801006783100678310068321006846100691210069151006964100696410069661006970
1006972100697210069781006978100701910070271007040100704110070741007077100708010070811007083100708510071421007142
1007144100714510071491007149100715110071531007212100721910072221007223100737610073781007380100739210073941007400
1007405100740510074121007412100741610074171007616100767310076751007679100820310082071008234100823810082881008292
1008294100830310084001008432101150310115051011647101164710117441011775101233010123331012441101244210426071042610
1042612104262110426541042655104273610427371043010104301010430141043014104301910430191043045104304610432041043205
1043232104324910432631043263104330210433091043335104334510433921043394104344310434431043446104344910434521043453
1043493104349310435611043566104356910435701043573104357410435871043587104359610435961043644104364410436961043696
1043698104370010437031043704104371010437111043713104371310437561043757104376610437661044005104400510440081044008
1044013104401310642861064286106502410650391065056106507110652791065279106552910655311066045106604510662721066272
1066422106642610680971068099106810110681021068108106811110681521068154106815910681591068325106832610689001068903
1069446106945610696331069633106968810697021069759106976110698111069814106981710698181069821106982110698371069837
1069888106989010699271069931106993310699401070003107000310700161070017107007010700781070089107009210701911070193
1070196107019610701981070199107020610702061070367107036710703711070378107040010704011070459107046010704641070464
1070502107050810705121070516107071210707191070722107072410707261070726107075010707501070835107084010708421070842
1070847107084810708501070851107109010710931071100107110110711031071104107113210711331071219107122610712291071229
1071231107123210713391071339107134110713411071344107134910713511071351107145310714551071458107146110714631071467
1071727107173510717371071738107214810721511072154107215510721601072160107219310722021072243107224810722511072254
1072263107226310722731072278107228110722831072330107234210723441072345107275210727581072760107276510727671072767
1072850107287110728741072880107288210728831072885107288610730091073014107301810730181073020107302110730231073029
1073031107303110731041073105107310910731091073111107311110734591073460107889610789041092912109291610929761092982
1094031109403110940951094098111382111138221113824111382711191431119145111915511191701119173111917911192101119213
1119362111936411213441121398112140311214521121461112146111214761121476112149911215031121505112151911228801122886
1122888112290411229071122913112291511229161122918112292211231841123190112362811236311125136112514211252521125258
191750519175051917536191763119177601917999""".
fn w_line(i: int, k: int) =
  if i < 16 then
    if i < 8 then
      if i < 4 then
        if i < 2 then
          if i < 1 then
            slice("111111111111111111111111111111111111111111111111000000011111111111111111m1111111111111111m0mm111mm11m01m11111mm1mm10m11111mm11mm", k, 1)
          else
            slice("1mm11m1111111m00m11mmmm1m11mm1mmm11mmm1mm11mm1mmm11mmmm1m111m111m11mmmm1m11mm1m1m11mm1m11111mm11111mm111111mm1111m1m111mmm0mm111", k, 1)
        else
          if i < 3 then
            slice("11mm1mmmmm1111112222220000000000111111111111111111111m11111111111111111111111111111111111111111111111111111111111m1m1m1m111mmm11", k, 1)
          else
            slice("m1111111m1m1111111mm1111111111111m111mmm111m1111m11mm1mmm1m111mm11mm111111111mmm111111111111000m11111111111111111111111111111111", k, 1)
      else
        if i < 6 then
          if i < 5 then
            slice("m1m111m11111100m111111111111111111111111111111111mm11111111111mm1111111111111111111111111111111m1m11mm1m1mmmmmmmm1m1mm111m1m1111", k, 1)
          else
            slice("1111111111111111111111111111111111111111111111111m111m111111111111111111111111mm1111111m11111100111111112m22222m2222222222222m1m", k, 1)
        else
          if i < 7 then
            slice("22mmm2222m222222m22m2222m22m22m22m22m2222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222", k, 1)
          else
            "2"
    else
      if i < 12 then
        if i < 10 then
          if i < 9 then
            "2"
          else
            slice("22222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222111122222222222222222222222222222222", k, 1)
        else
          if i < 11 then
            "2"
          else
            "2"
      else
        if i < 14 then
          if i < 13 then
            "2"
          else
            "2"
        else
          if i < 15 then
            "2"
          else
            "2"
  else
    if i < 24 then
      if i < 20 then
        if i < 18 then
          if i < 17 then
            "2"
          else
            "2"
        else
          if i < 19 then
            "2"
          else
            "2"
      else
        if i < 22 then
          if i < 21 then
            slice("222222222222222222222222222222222222222222222222222222222222222222222222m222m1111111111111111111111111mm1m11111m1111111111111111", k, 1)
          else
            slice("m1m111111111m10m11m1mm2mm11m11m111mmm11m111mm1mm11111111111111m12222222222222222222222222222222222222222222222222222222222222222", k, 1)
        else
          if i < 23 then
            "2"
          else
            "2"
    else
      if i < 28 then
        if i < 26 then
          if i < 25 then
            "2"
          else
            "2"
        else
          if i < 27 then
            slice("22222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222m11111", k, 1)
          else
            "1"
      else
        if i < 30 then
          if i < 29 then
            "1"
          else
            "1"
        else
          if i < 31 then
            "1"
          else
            slice("1111111111111111222222222222222222222222222222221m11111111111111111111111111111111111111111111110m022mm11111111mm22222m1111111mm", k, 1).
