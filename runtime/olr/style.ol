// style.ol: a box's computed style, from its declarations (functions only).
//
// A box's declarations come as a list of (property, value), sorted by
// property, after the cascade and var() substitution. The layout record
// holds what layout reads, as numbers; inherited properties are "set" or
// not (the layout's first pass passes them down).

fn getp(l: list<(str, str)>, p: str, d: str) = fold l from d with (x, acc) => if x.0 == p then x.1 else acc.
fn hasp(l: list<(str, str)>, p: str) = fold l from false with (x, acc) => acc || x.0 == p.

// display: 0 none, 1 block, 2 inline, 3 inline-block, 4 flex, 5 inline-flex,
// 6 grid, 7 inline-grid, 10 text (a run of text)
fn disp_code(s: str) =
  if s == "none" then 0
  else if s == "block" || s == "list-item" || s == "flow-root" || s == "table" || s == "contents"
       || s == "table-cell" || s == "table-row-group" || s == "table-header-group" || s == "table-footer-group" then 1
  // (a table's row: measured as a flex row, laid out as a grid row: olr.ol, tables)
  else if s == "table-row" then 4
  else if s == "inline-block" || s == "inline-table" then 3
  else if s == "flex" then 4
  else if s == "inline-flex" then 5
  else if s == "grid" then 6
  else if s == "inline-grid" then 7
  else 2.

fn is_inline(d: int) = d == 2 || d == 3 || d == 5 || d == 7 || d == 10.

// position: 0 static, 1 relative (and sticky), 2 absolute, 3 fixed
fn pos_code(s: str) =
  if s == "relative" || s == "sticky" then 1 else if s == "absolute" then 2 else if s == "fixed" then 3 else 0.

// align-items, align-self, justify-items: 0 stretch (normal), 1 start, 2 center, 3 end, 4 baseline; -1 auto
fn align_code(s: str) =
  if s == "auto" then -1
  else if s == "flex-start" || s == "start" || s == "self-start" || s == "left" then 1
  else if s == "center" then 2
  else if s == "flex-end" || s == "end" || s == "self-end" || s == "right" then 3
  else if s == "baseline" || s == "first" || s == "last" then 4
  else 0.

// justify-content: 0 start, 1 center, 2 end, 3 space-between, 4 space-around, 5 space-evenly
fn justify_code(s: str) =
  if s == "center" then 1
  else if s == "flex-end" || s == "end" || s == "right" then 2
  else if s == "space-between" then 3
  else if s == "space-around" then 4
  else if s == "space-evenly" then 5
  else 0.

// overflow: 0 visible, 1 hidden (and clip), 2 auto or scroll
// an axis's overflow as computed: visible (or clip) beside a scrolling axis is auto
fn ov_axis(a: str, other: str) =
  if (a == "visible" || a == "") && other != "visible" && other != "clip" && other != "" then "auto" else a.
fn overflow_code(s: str) = if s == "hidden" || s == "clip" then 1 else if s == "auto" || s == "scroll" || s == "overlay" then 2 else 0.

// white-space: 0 normal, 1 nowrap, 2 pre, 3 pre-wrap, 4 pre-line
fn ws_code(s: str) =
  if s == "nowrap" then 1 else if s == "pre" then 2 else if s == "pre-wrap" || s == "break-spaces" then 3
  else if s == "pre-line" then 4 else 0.

// text-align: 0 start, 1 center, 2 end
fn ta_code(s: str) =
  if s == "center" then 1 else if s == "right" || s == "end" then 2 else 0.

// text-transform: 0 none, 1 uppercase, 2 lowercase, 3 capitalize
fn tt_code(s: str) = if s == "uppercase" then 1 else if s == "lowercase" then 2 else if s == "capitalize" then 3 else 0.

fn weight_code(s: str) =
  if s == "bold" || s == "bolder" then 700 else if s == "normal" || s == "lighter" then 400
  else let n = number(s, 40000) in n / 100.

// a font family list is monospace when its first family that is one of
// these is a monospace one (the host has a sans-serif and a monospace font)
fn is_mono(s: str) =
  let l = lower(s) in
  contains(l, "mono") || contains(l, "consolas") || contains(l, "courier") || contains(l, "menlo")
  || contains(l, "cascadia") || contains(l, "monaco").

// border widths: 0 when the style draws none
// (in whole pixels, as a browser draws borders: any width at least 1 px,
// rounded down)
fn border_w(w: str, style: str, fs: int) =
  if style == "none" || style == "hidden" || style == "" then 0
  else if w == "thin" then 100 else if w == "medium" || w == "" then 300 else if w == "thick" then 500
  else let v = px(css_len(w), fs, -1) in if v <= 0 then 0 else if v < 100 then 100 else v / 100 * 100.

// grid tracks: "300px 1fr", "repeat(3, 1fr)", "minmax(0, 1fr)", "auto 1fr"
fn track(w: str) =
  if starts_with(w, "minmax(") then
    let a = split_top(take(rest_after(w, 7), len(w) - 8), ",") in css_len(trim(nth_str(a, 1, "auto")))
  else if w == "min-content" || w == "max-content" || w == "auto" then (u_auto(), 0)
  else css_len(w).

// repeat(auto-fill, T) and repeat(auto-fit, T): as many of T as fit, worked
// out in layout. One marker track stands for them: unit 30 + the unit of T's
// minimum when T grows (its maximum is in fr), 50 + it when T is fixed.
fn fill_count(c: str) = c == "auto-fill" || c == "auto-fit".
fn fill_track(t: str) =
  let mm = starts_with(t, "minmax(") in
  let a = split_top(take(rest_after(t, 7), len(t) - 8), ",") in
  let mn = if mm then css_len(trim(nth_str(a, 0, "0"))) else css_len(t) in
  let mx = if mm then trim(nth_str(a, 1, "auto")) else t in
  ((if ends_with(mx, "fr") then 30 else 50) + mn.0, mn.1).

fn tracks(s: str) =
  if trim(s) == "none" || trim(s) == "" then nil<(int, int)> else
  fold words(s) from nil<(int, int)> with (w, l) =>
    if starts_with(w, "repeat(") && fill_count(trim(nth_str(split_top(take(rest_after(w, 7), len(w) - 8), ","), 0, ""))) then
      fill_track(trim(nth_str(split_top(take(rest_after(w, 7), len(w) - 8), ","), 1, "auto"))) :: l
    else if starts_with(w, "repeat(") then
      let a = split_top(take(rest_after(w, 7), len(w) - 8), ",") in
      let n = number(trim(nth_str(a, 0, "1")), 100) / 100 in
      let t = track(trim(nth_str(a, 1, "auto"))) in
      (fold [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] from l with (i, acc) => if i <= n then t :: acc else acc)
    else track(w) :: l.

// a grid line: 0 auto, n (from 1), -n from the end, 1000 + n for "span n"
fn grid_line_n(s: str) =
  let t = trim(s) in
  if t == "auto" || t == "" then 0
  else if starts_with(t, "span") then 1000 + number(trim(rest_after(t, 4)), 100) / 100
  else number(t, 0) / 100.

fn length_or(l: list<(str, str)>, p: str, d: str, vw: int, vh: int) = css_len_v(getp(l, p, d), vw, vh).

// the layout record of a box (kind: 0 element, 1 ::before, 2 text, 3 ::after)
fn lrec(l: list<(str, str)>, tag: str, kind: int, vw: int, vh: int) =
  (disp: (if kind == 2 || kind >= 4 then 10 else disp_code(getp(l, "display", "inline"))),
   pos: pos_code(getp(l, "position", "static")),
   dir: (let d = getp(l, "flex-direction", "row") in if starts_with(d, "column") then 1 else 0),
   wrap: getp(l, "flex-wrap", "nowrap") == "wrap",
   grow: number(getp(l, "flex-grow", "0"), 0),
   shrink: number(getp(l, "flex-shrink", "1"), 100),
   basis: length_or(l, "flex-basis", "auto", vw, vh),
   ai: align_code(getp(l, "align-items", "normal")),
   aself: align_code(getp(l, "align-self", "auto")),
   jc: justify_code(getp(l, "justify-content", "normal")),
   ji: align_code(getp(l, "justify-items", "normal")),
   jself: align_code(getp(l, "justify-self", "auto")),
   rgap: length_or(l, "row-gap", "0", vw, vh),
   cgap: length_or(l, "column-gap", "0", vw, vh),
   w: length_or(l, "width", "auto", vw, vh),
   h: length_or(l, "height", "auto", vw, vh),
   minw: length_or(l, "min-width", "auto", vw, vh),
   minh: length_or(l, "min-height", "auto", vw, vh),
   maxw: length_or(l, "max-width", "none", vw, vh),
   maxh: length_or(l, "max-height", "none", vw, vh),
   mt: length_or(l, "margin-top", "0", vw, vh),
   mr: length_or(l, "margin-right", "0", vw, vh),
   mb: length_or(l, "margin-bottom", "0", vw, vh),
   ml: length_or(l, "margin-left", "0", vw, vh),
   pt: length_or(l, "padding-top", "0", vw, vh),
   pr: length_or(l, "padding-right", "0", vw, vh),
   pb: length_or(l, "padding-bottom", "0", vw, vh),
   pl: length_or(l, "padding-left", "0", vw, vh),
   bt: border_w(getp(l, "border-top-width", "medium"), getp(l, "border-top-style", "none"), 1600),
   br: border_w(getp(l, "border-right-width", "medium"), getp(l, "border-right-style", "none"), 1600),
   bb: border_w(getp(l, "border-bottom-width", "medium"), getp(l, "border-bottom-style", "none"), 1600),
   bl: border_w(getp(l, "border-left-width", "medium"), getp(l, "border-left-style", "none"), 1600),
   bbox: getp(l, "box-sizing", "content-box") == "border-box",
   ovx: overflow_code(ov_axis(getp(l, "overflow-x", "visible"), getp(l, "overflow-y", "visible"))),
   ovy: overflow_code(ov_axis(getp(l, "overflow-y", "visible"), getp(l, "overflow-x", "visible"))),
   it: length_or(l, "top", "auto", vw, vh),
   ir: length_or(l, "right", "auto", vw, vh),
   ib: length_or(l, "bottom", "auto", vw, vh),
   il: length_or(l, "left", "auto", vw, vh),
   gcols: tracks(getp(l, "grid-template-columns", "none")),
   grows: tracks(getp(l, "grid-template-rows", "none")),
   gcs: grid_line_n(getp(l, "grid-column-start", "auto")),
   gce: grid_line_n(getp(l, "grid-column-end", "auto")),
   grs: grid_line_n(getp(l, "grid-row-start", "auto")),
   gre: grid_line_n(getp(l, "grid-row-end", "auto")),
   // inherited: set here, or not (then the parent's)
   fs: (hasp(l, "font-size"), (let f = getp(l, "font-size", "") in
                                if f == "smaller" then (u_em(), 83) else if f == "larger" then (u_em(), 120)
                                else if f == "small" then (u_px(), 1300) else if f == "x-small" then (u_px(), 1000)
                                else if f == "medium" then (u_px(), 1600) else if f == "large" then (u_px(), 1800)
                                else if f == "x-large" then (u_px(), 2400) else css_len(f))),
   lh: (hasp(l, "line-height"), (let s = getp(l, "line-height", "normal") in
                                  if s == "normal" then (0, 0)
                                  else let n = num_unit(s) in if n.0 && n.1.1 == "" then (1, n.1.0) else (2, 0)),
        css_len(getp(l, "line-height", "normal"))),
   mono: (hasp(l, "font-family"), is_mono(getp(l, "font-family", ""))),
   wt: (hasp(l, "font-weight"), max2(1, min2(1000, weight_code(getp(l, "font-weight", "400"))))),
   ital: (hasp(l, "font-style"), (let st = getp(l, "font-style", "normal") in st == "italic" || starts_with(st, "oblique"))),
   ws: (hasp(l, "white-space"), ws_code(getp(l, "white-space", "normal"))),
   ta: (hasp(l, "text-align"), ta_code(getp(l, "text-align", "start"))),
   tt: (hasp(l, "text-transform"), tt_code(getp(l, "text-transform", "none"))),
   ls: (hasp(l, "letter-spacing"), (let s = getp(l, "letter-spacing", "normal") in
                                    if s == "normal" then (u_px(), 0) else css_len(s))),
   // a vertical scroll bar's room: overflow-y auto (when the content is
   // taller) or scroll (always)
   sbw: (let o = ov_axis(getp(l, "overflow-y", "visible"), getp(l, "overflow-x", "visible")) in
         if o == "auto" || o == "scroll" then px(css_len(getp(l, "-olr-sbw", "0")), 1600, 0) else 0),
   sball: ov_axis(getp(l, "overflow-y", "visible"), getp(l, "overflow-x", "visible")) == "scroll").
