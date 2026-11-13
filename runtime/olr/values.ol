// values.ol: CSS values as numbers, for olr.ol (functions only).
//
// Lengths are in 1/100 px, and every other number is in hundredths too
// ("12.5px" is 1250, "1.45" is 145, "50%" is 5000). A length is a pair
// (unit, value):

fn u_auto() = 0.
fn u_px() = 1.
fn u_pct() = 2.
fn u_em() = 3.
fn u_rem() = 4.
fn u_fr() = 5.
fn u_none() = 6.
fn u_content() = 7.  // min-content, max-content, fit-content

// "12.5px" as (ok, 1250, "px"); "-.5em" as (ok, -50, "em"); "3" as (ok, 300, "")
fn num_unit(s: str) =
  // from the right: the unit's letters, then digits (raw value, its place,
  // digits after the point), then a sign
  let r = fold chars(trim(s)) from (u: nil<str>, raw: 0, place: 1, frac: -1, digits: 0, neg: false, bad: false) with (c, a) =>
    if is_digit(c) then
      (u: a.u, raw: a.raw + digit(c) * a.place, place: a.place * 10, frac: a.frac, digits: a.digits + 1, neg: a.neg,
       bad: a.bad)
    else if c == "." then
      (u: a.u, raw: a.raw, place: a.place, frac: a.digits, digits: a.digits, neg: a.neg, bad: a.bad || a.frac >= 0)
    else if c == "-" && a.digits > 0 then
      (u: a.u, raw: a.raw, place: a.place, frac: a.frac, digits: a.digits, neg: true, bad: a.bad)
    else if c == "+" && a.digits > 0 then a
    else if a.digits == 0 && a.frac < 0 then
      (u: c :: a.u, raw: a.raw, place: a.place, frac: a.frac, digits: a.digits, neg: a.neg, bad: a.bad)
    else (u: a.u, raw: a.raw, place: a.place, frac: a.frac, digits: a.digits, neg: a.neg, bad: true) in
  let frac = if r.frac < 0 then 0 else r.frac in
  let v = if frac == 0 then r.raw * 100 else if frac == 1 then r.raw * 10 else if frac == 2 then r.raw
          else if frac == 3 then r.raw / 10 else r.raw / 100 in
  (r.digits > 0 && !r.bad, if r.neg then 0 - v else v, lower(join(r.u))).

fn u_lin() = 8.      // calc(): px plus a percentage, packed in one number (lin)

// px (1/100 px) and a percentage (1/100 %) as one number, and back
fn lin(pxv: int, pct: int) = (u_lin(), pxv * 1000000000 + pct + 500000000).
fn lin_px(v: int) = v / 1000000000.
fn lin_pct(v: int) = v - (v / 1000000000) * 1000000000 - 500000000.

// one term of calc(): (px, percentage), or a plain number as px with ok false
fn calc_term(w: str, vw: int, vh: int) =
  let n = num_unit(w) in
  if n.1.1 == "px" then (true, n.1.0, 0)
  else if n.1.1 == "%" then (true, 0, n.1.0)
  else if n.1.1 == "vw" then (true, n.1.0 * vw / 10000, 0)
  else if n.1.1 == "vh" then (true, n.1.0 * vh / 10000, 0)
  else if n.1.1 == "em" || n.1.1 == "rem" then (true, n.1.0 * 16, 0)
  else (false, n.1.0, 0).

// calc(a + b - c * 2): a sum of terms (a product of a term and a number)
fn calc_lin(expr: str, vw: int, vh: int) =
  // from the right: the term waiting for the operator before it
  let r = fold words(expr) from (px: 0, pct: 0, tpx: 0, tpct: 0, mul: false, have: false) with (w, a) =>
    if w == "+" || w == "-" then
      (px: a.px + (if w == "-" then 0 - a.tpx else a.tpx), pct: a.pct + (if w == "-" then 0 - a.tpct else a.tpct),
       tpx: 0, tpct: 0, mul: false, have: false)
    else if w == "*" then (px: a.px, pct: a.pct, tpx: a.tpx, tpct: a.tpct, mul: true, have: a.have)
    else
      let t = calc_term(w, vw, vh) in
      if a.mul then (px: a.px, pct: a.pct, tpx: a.tpx * t.1.0 / 100, tpct: a.tpct * t.1.0 / 100, mul: false, have: true)
      else (px: a.px, pct: a.pct, tpx: t.1.0, tpct: t.1.1, mul: false, have: true) in
  (r.px + r.tpx, r.pct + r.tpct).

// the inside of f(...)
fn inside(s: str) = let i = index_of(s, "(") in take(rest_after(s, i + 1), len(s) - i - 2).

fn lin_of(s: str, vw: int, vh: int) =
  let t = lower(trim(s)) in
  if starts_with(t, "calc(") then calc_lin(inside(t), vw, vh)
  else let c = calc_term(t, vw, vh) in (c.1.0, c.1.1).

// a length, or a keyword: (unit, value), with vw and vh against a window
// of vw x vh (1/100 px)
fn css_len_v(s: str, vw: int, vh: int) =
  let t = lower(trim(s)) in
  if starts_with(t, "calc(") || starts_with(t, "min(") || starts_with(t, "max(") || starts_with(t, "clamp(") then
    let parts = if starts_with(t, "calc(") then [t] else split_top(inside(t), ",") in
    let ls = fold parts from nil<(int, int)> with (p, l) => lin_of(p, vw, vh) :: l in
    let pure = fold ls from true with (x, b) => b && x.1 == 0 in
    let pick = if starts_with(t, "clamp(") then nth_lin(ls, 1)
               else fold ls from nth_lin(ls, 0) with (x, acc) =>
                 if !pure then (if x.1 != 0 then x else acc)
                 else if starts_with(t, "min(") then (if x.0 < acc.0 then x else acc)
                 else (if x.0 > acc.0 then x else acc) in
    if pick.1 == 0 then (u_px(), pick.0) else if pick.0 == 0 then (u_pct(), pick.1) else lin(pick.0, pick.1)
  else if ends_with(t, "vw") || ends_with(t, "vh") then (u_px(), calc_term(t, vw, vh).1.0)
  else css_len(t).

fn nth_lin(l: list<(int, int)>, k: int) =
  (fold l from (lins_len(l) - 1, (0, 0)) with (x, acc) => (acc.0 - 1, if acc.0 == k then x else acc.1)).1.
fn lins_len(l: list<(int, int)>) = fold l from 0 with (x, n) => n + 1.

// a length, or a keyword: (unit, value)
fn css_len(s: str) =
  let t = lower(trim(s)) in
  if t == "auto" || t == "" then (u_auto(), 0)
  else if t == "none" then (u_none(), 0)
  else if t == "min-content" || t == "max-content" || t == "fit-content" then (u_content(), 0)
  else
    let n = num_unit(t) in
    if !n.0 then (u_auto(), 0)
    else if n.1.1 == "px" || (n.1.1 == "" && n.1.0 == 0) then (u_px(), n.1.0)
    else if n.1.1 == "%" then (u_pct(), n.1.0)
    else if n.1.1 == "em" then (u_em(), n.1.0)
    else if n.1.1 == "rem" then (u_rem(), n.1.0)
    else if n.1.1 == "fr" then (u_fr(), n.1.0)
    else if n.1.1 == "pt" then (u_px(), n.1.0 * 4 / 3)
    else if n.1.1 == "vh" || n.1.1 == "vw" then (u_pct(), n.1.0)
    else (u_auto(), 0).

// a length as 1/100 px, given the font size (for em) and what a percentage
// is of (negative: unknown, then 0)
fn px(l: (int, int), fs: int, of: int) =
  if l.0 == u_px() then l.1
  else if l.0 == u_em() then l.1 * fs / 100
  else if l.0 == u_rem() then l.1 * 16
  else if l.0 == u_pct() then (if of < 0 then 0 else l.1 * of / 10000)
  else if l.0 == u_lin() then lin_px(l.1) + (if of < 0 then 0 else lin_pct(l.1) * of / 10000)
  else 0.

// a plain number ("1", "0.5"), in hundredths, or d
fn number(s: str, d: int) = let n = num_unit(s) in if n.0 && n.1.1 == "" then n.1.0 else d.

// ---------- colors ----------
//
// A color is alpha * 2^24 + red * 2^16 + green * 2^8 + blue (each 0..255).

fn clamp255(x: int) = if x < 0 then 0 else if x > 255 then 255 else x.

fn rgba(r: int, g: int, b: int, a: int) = clamp255(a) * 16777216 + clamp255(r) * 65536 + clamp255(g) * 256 + clamp255(b).

fn alpha_of(c: int) = c / 16777216.
fn with_alpha(c: int, a: int) = clamp255(a) * 16777216 + c % 16777216.

fn ints_len(l: list<int>) = fold l from 0 with (x, n) => n + 1.
fn nth_int(l: list<int>, k: int, d: int) =
  (fold l from (ints_len(l) - 1, d) with (x, acc) => (acc.0 - 1, if acc.0 == k then x else acc.1)).1.

// #rgb, #rgba, #rrggbb, #rrggbbaa (h without the #): (ok, color)
fn hex_color(h: str) =
  let l = fold chars(h) from nil<int> with (c, acc) => hexval(c) :: acc in
  let n = ints_len(l) in
  let ok = fold l from true with (x, b) => b && x >= 0 in
  let d = (a: nth_int(l, 0, 0), b: nth_int(l, 1, 0), c: nth_int(l, 2, 0), d: nth_int(l, 3, 0),
           e: nth_int(l, 4, 0), f: nth_int(l, 5, 0), g: nth_int(l, 6, 0), h: nth_int(l, 7, 0)) in
  if !ok then (false, 0)
  else if n == 3 then (true, rgba(d.a * 17, d.b * 17, d.c * 17, 255))
  else if n == 4 then (true, rgba(d.a * 17, d.b * 17, d.c * 17, d.d * 17))
  else if n == 6 then (true, rgba(d.a * 16 + d.b, d.c * 16 + d.d, d.e * 16 + d.f, 255))
  else if n == 8 then (true, rgba(d.a * 16 + d.b, d.c * 16 + d.d, d.e * 16 + d.f, d.g * 16 + d.h))
  else (false, 0).

// one channel of rgb(): 0..255, or a percentage
fn channel(s: str) =
  let n = num_unit(s) in if n.1.1 == "%" then n.1.0 * 255 / 10000 else n.1.0 / 100.

// an alpha: 0..1, or a percentage, as 0..255
fn alpha(s: str) =
  let n = num_unit(s) in if !n.0 then 255 else if n.1.1 == "%" then n.1.0 * 255 / 10000 else n.1.0 * 255 / 100.

// the parts inside f(...), split at commas, slashes and spaces
fn args(s: str) =
  let i = index_of(s, "(") in
  let inner = take(rest_after(s, i + 1), len(s) - i - 2) in
  words(join(fold chars(inner) from nil<str> with (c, l) => (if c == "," || c == "/" then " " else c) :: l)).

// hsl, with s and l as fractions of 10000
fn hue(p: int, q: int, t0: int) =
  let t = if t0 < 0 then t0 + 36000 else if t0 >= 36000 then t0 - 36000 else t0 in
  if t < 6000 then p + (q - p) * t / 6000
  else if t < 18000 then q
  else if t < 24000 then p + (q - p) * (24000 - t) / 6000
  else p.

fn hsl(h: int, s: int, l: int, a: int) =
  let hh = ((h % 36000) + 36000) % 36000 in
  let q = if l < 5000 then l * (10000 + s) / 10000 else l + s - l * s / 10000 in
  let p = 2 * l - q in
  rgba(hue(p, q, hh + 12000) * 255 / 10000, hue(p, q, hh) * 255 / 10000, hue(p, q, hh - 12000) * 255 / 10000, a).

fn named(n: str) =
  if n == "transparent" || n == "none" then (true, 0)
  else if n == "black" then (true, rgba(0, 0, 0, 255))
  else if n == "white" then (true, rgba(255, 255, 255, 255))
  else if n == "red" then (true, rgba(255, 0, 0, 255))
  else if n == "green" then (true, rgba(0, 128, 0, 255))
  else if n == "blue" then (true, rgba(0, 0, 255, 255))
  else if n == "gray" || n == "grey" then (true, rgba(128, 128, 128, 255))
  else if n == "silver" then (true, rgba(192, 192, 192, 255))
  else if n == "darkgray" || n == "darkgrey" then (true, rgba(169, 169, 169, 255))
  else if n == "lightgray" || n == "lightgrey" then (true, rgba(211, 211, 211, 255))
  else if n == "maroon" then (true, rgba(128, 0, 0, 255))
  else if n == "purple" then (true, rgba(128, 0, 128, 255))
  else if n == "fuchsia" || n == "magenta" then (true, rgba(255, 0, 255, 255))
  else if n == "lime" then (true, rgba(0, 255, 0, 255))
  else if n == "olive" then (true, rgba(128, 128, 0, 255))
  else if n == "yellow" then (true, rgba(255, 255, 0, 255))
  else if n == "navy" then (true, rgba(0, 0, 128, 255))
  else if n == "teal" then (true, rgba(0, 128, 128, 255))
  else if n == "aqua" || n == "cyan" then (true, rgba(0, 255, 255, 255))
  else if n == "orange" then (true, rgba(255, 165, 0, 255))
  else if n == "pink" then (true, rgba(255, 192, 203, 255))
  else if n == "brown" then (true, rgba(165, 42, 42, 255))
  else if n == "gold" then (true, rgba(255, 215, 0, 255))
  else if n == "crimson" then (true, rgba(220, 20, 60, 255))
  else if n == "tomato" then (true, rgba(255, 99, 71, 255))
  else if n == "dodgerblue" then (true, rgba(30, 144, 255, 255))
  else if n == "royalblue" then (true, rgba(65, 105, 225, 255))
  else if n == "steelblue" then (true, rgba(70, 130, 180, 255))
  else if n == "slategray" || n == "slategrey" then (true, rgba(112, 128, 144, 255))
  else if n == "whitesmoke" then (true, rgba(245, 245, 245, 255))
  else if n == "gainsboro" then (true, rgba(220, 220, 220, 255))
  else (false, 0).

// a color that is not a gradient: (ok, color); "currentcolor" is not ok
fn plain_color(s0: str) =
  let s = lower(trim(s0)) in
  if starts_with(s, "#") then hex_color(rest_after(s, 1))
  else if starts_with(s, "rgb") then
    let a = args(s) in
    (true, rgba(channel(nth_str(a, 0, "0")), channel(nth_str(a, 1, "0")), channel(nth_str(a, 2, "0")),
                alpha(nth_str(a, 3, "1"))))
  else if starts_with(s, "hsl") then
    let a = args(s) in
    let h = num_unit(nth_str(a, 0, "0")) in
    (true, hsl(if h.1.1 == "turn" then h.1.0 * 360 else h.1.0, num_unit(nth_str(a, 1, "0")).1.0,
               num_unit(nth_str(a, 2, "0")).1.0, alpha(nth_str(a, 3, "1"))))
  else named(s).

// a color: a gradient is drawn as its first color
fn color(s0: str) =
  let s = lower(trim(s0)) in
  if contains(s, "gradient(") then
    let i = index_of(s, "(") in
    let inner = take(rest_after(s, i + 1), len(s) - i - 2) in
    fold split_top(inner, ",") from (false, 0) with (part, acc) =>
      let c = plain_color(nth_str(words(trim(part)), 0, "")) in if c.0 then c else acc
  else plain_color(s).

// ---------- gradients ----------
//
// A background that is one linear-gradient(...) or radial-gradient(...):
// kind 0 linear (a: its angle, in 1/100 degree, 0 up, clockwise), kind 1
// radial (cx, cy: its center, in 1/100 % of the box; a: 1 a circle, 0 an
// ellipse; to the farthest corner); its stops as "pos:color;" (pos in 1/100 %,
// -1 where the stop gave none). Not ok for anything else (a size, a position,
// several layers, a color the stops cannot have, as currentColor).
fn grad_side(w: str) =
  if w == "top" then 0 else if w == "right" then 9000 else if w == "bottom" then 18000 else if w == "left" then 27000 else -1.

fn grad_to(s: str) =
  let ws = words(trim(rest_after(s, 2))) in
  let a = grad_side(nth_str(ws, 0, "")) in
  let b = grad_side(nth_str(ws, 1, "")) in
  if b < 0 then a
  else if (a == 0 && b == 27000) || (a == 27000 && b == 0) then 31500
  else (a + b) / 2.

fn grad_pos(w: str, d: int) =
  if w == "center" then 5000 else if w == "left" || w == "top" then 0 else if w == "right" || w == "bottom" then 10000
  else let n = num_unit(w) in if n.0 && n.1.1 == "%" then n.1.0 else d.

fn grad_stops(parts: list<str>, cur: int) =
  fold parts from (ok: true, s: "") with (p, acc) =>
    let ws = words(trim(p)) in
    let c = if lower(nth_str(ws, 0, "")) == "currentcolor" then (true, cur) else plain_color(nth_str(ws, 0, "")) in
    let pw = nth_str(ws, 1, "") in
    let n = num_unit(pw) in
    let pos = if pw != "" && n.0 && n.1.1 == "%" then n.1.0 else -1 in
    (ok: acc.ok && c.0, s: show(pos) ++ ":" ++ show(c.1) ++ ";" ++ acc.s).

// the words after "at" (a fold goes from the last word: until it meets "at")
fn after_at(ws: list<str>) =
  let r = fold ws from (false, nil<str>) with (w, acc) => if acc.0 then acc else if w == "at" then (true, acc.1) else (false, w :: acc.1) in
  if r.0 then r.1 else nil<str>.

// (cur: currentColor; the gradient is the layer's first part: a position
// and a size after it are bg_box's)
fn grad_spec(s0: str, cur: int) =
  let s = lower(nth_str(words(trim(s0)), 0, "")) in
  let lin = starts_with(s, "linear-gradient(") in
  let rad = starts_with(s, "radial-gradient(") in
  let i = index_of(s, "(") in
  let inner = take(rest_after(s, i + 1), len(s) - i - 2) in
  let parts = split_top(inner, ",") in
  let first = trim(nth_str(parts, 0, "")) in
  let fc = nth_str(chars(first), 0, "") in
  // a linear gradient's direction, a radial one's shape and center: or a stop
  let lspec = starts_with(first, "to ") || ((is_digit(fc) || fc == "-" || fc == ".") && (ends_with(first, "deg") || ends_with(first, "turn"))) in
  let rspec = starts_with(first, "circle") || starts_with(first, "ellipse") || starts_with(first, "at ")
              || starts_with(first, "closest") || starts_with(first, "farthest") in
  let spec = (lin && lspec) || (rad && rspec) in
  let ang = if !lin then 0
            else if !lspec then 18000
            else if starts_with(first, "to ") then grad_to(first)
            else let n = num_unit(first) in if n.1.1 == "turn" then n.1.0 * 360 else n.1.0 in
  let aw = if rad && rspec then after_at(words(first)) else nil<str> in
  let cx = grad_pos(nth_str(aw, 0, "center"), 5000) in
  let cy = grad_pos(nth_str(aw, 1, "center"), 5000) in
  // (a fold goes from the last part: k counts down to the first, 0, which a spec drops)
  let rest = (fold parts from (nwords(parts) - 1, nil<str>) with (p, acc) => (acc.0 - 1, if acc.0 == 0 then acc.1 else p :: acc.1)).1 in
  let st = grad_stops(if spec then rest else parts, cur) in
  (ok: (lin || rad) && ends_with(s, ")") && st.ok && nwords(parts) >= (if spec then 3 else 2),
   kind: (if rad then 1 else 0), a: (if rad then (if starts_with(first, "circle") then 1 else 0) else ang),
   cx: cx, cy: cy, stops: st.s).

// a background layer's box in a box of w x h: after the gradient, a position
// (keywords or percentages or lengths, across then down) and "/" a size
// (lengths or percentages, auto the box's); (dx, dy, w, h)
fn bg_len(t: str, of: int) = if t == "" || t == "auto" then of else px(css_len(t), 1600, of).
fn bg_pos(t: str, room: int) =
  if t == "" || t == "center" then room / 2 else if t == "left" || t == "top" then 0
  else if t == "right" || t == "bottom" then room
  else let n = num_unit(t) in if n.0 && n.1.1 == "%" then room * n.1.0 / 10000 else px(css_len(t), 1600, room).
fn bg_box(v: str, w: int, h: int) =
  let ws = words(trim(v)) in
  // (the words after the first, those before "/" and those after it; a fold
  // goes from the last word)
  let r = (fold ws from (nwords(ws) - 1, false, nil<str>, nil<str>) with (x, a) =>
             if a.0 == 0 then a
             else if x == "/" then (a.0 - 1, true, a.1.1.0, a.1.1.1)
             else if x == "no-repeat" || x == "repeat" || starts_with(x, "repeat-") || x == "border-box" || x == "padding-box"
                     || x == "content-box" then (a.0 - 1, a.1.0, a.1.1.0, a.1.1.1)
             else if a.1.0 then (a.0 - 1, true, a.1.1.0, x :: a.1.1.1)
             else (a.0 - 1, false, x :: a.1.1.0, a.1.1.1)) in
  // (before the "/": seen last, after the size's words were collected)
  let sz = if r.1.0 then r.1.1.0 else nil<str> in
  let pos = if r.1.0 then r.1.1.1 else r.1.1.0 in
  let bw = bg_len(nth_str(sz, 0, ""), w) in
  let bh = bg_len(nth_str(sz, 1, nth_str(sz, 0, "") ), h) in
  let bh2 = if nwords(sz) == 1 then h else bh in
  let px0 = nth_str(pos, 0, "center") in
  let py0 = nth_str(pos, 1, if px0 == "top" || px0 == "bottom" then px0 else "center") in
  let pxx = if px0 == "top" || px0 == "bottom" then "center" else px0 in
  (dx: bg_pos(pxx, w - bw), dy: bg_pos(py0, h - bh2), w: bw, h: bh2).
