// css.ol: text and CSS parsing for olr.ol, as functions (no relations).
//
// Every loop is a fold, and folds are right folds: they see a string's last
// character first. So the scanners here read right to left, and build what
// they keep by putting each character in front (which keeps it in order).

// ---------- characters ----------

fn is_ws(c: str) = c == " " || c == "\n" || c == "\t" || c == "\r".

fn is_digit(c: str) =
  c == "0" || c == "1" || c == "2" || c == "3" || c == "4" || c == "5" || c == "6" || c == "7" || c == "8" || c == "9".

fn digit(c: str) =
  if c == "1" then 1 else if c == "2" then 2 else if c == "3" then 3 else if c == "4" then 4 else if c == "5" then 5
  else if c == "6" then 6 else if c == "7" then 7 else if c == "8" then 8 else if c == "9" then 9 else 0.

fn hexval(c: str) =
  if is_digit(c) then digit(c)
  else if c == "a" || c == "A" then 10 else if c == "b" || c == "B" then 11 else if c == "c" || c == "C" then 12
  else if c == "d" || c == "D" then 13 else if c == "e" || c == "E" then 14 else if c == "f" || c == "F" then 15
  else -1.

fn is_hex(c: str) = hexval(c) >= 0.

// the characters of a string, as a list of strings that are each one
// character (code point): chars(s) gives bytes, and a byte that continues a
// character has no characters of its own (length 0)
fn glyphs(s: str) =
  (fold chars(s) from ("", nil<str>) with (c, acc) =>
     if length(c) == 0 then (c ++ acc.0, acc.1) else ("", (c ++ acc.0) :: acc.1)).1.

// glyphs of a CSS string, where a backslash and up to six hex digits (and one
// space after them) are one character, kept as written ("\E921"): the host
// decodes such a glyph when it measures and draws it
fn css_glyphs(s: str) =
  let r = fold glyphs(s) from (nil<str>, nil<str>) with (c, acc) =>
    if is_hex(c) then (c :: acc.0, acc.1)
    else if c == " " && acc.0 == nil<str> then (c :: acc.0, acc.1)
    else if c == "\\" && acc.0 != nil<str> then
      (nil<str>, ("\\" ++ join(fold acc.0 from nil<str> with (h, l) => if h == " " then l else h :: l)) :: acc.1)
    else (nil<str>, c :: (fold acc.0 from acc.1 with (h, l) => h :: l)) in
  fold r.0 from r.1 with (h, l) => h :: l.

// ---------- strings ----------

// white space off both ends
fn trim(s: str) =
  join((fold chars(s) from (false, nil<str>, nil<str>) with (c, acc) =>
          if is_ws(c) then (if acc.0 then (true, c :: acc.1.0, acc.1.1) else acc)
          else (true, nil<str>, c :: (fold acc.1.0 from acc.1.1 with (x, l) => x :: l))).1.1).

fn ends_with(s: str, suffix: str) = len(s) >= len(suffix) && rest_after(s, len(s) - len(suffix)) == suffix.

// the bytes of s from position i on
fn rest_after(s: str, i: int) =
  join((fold chars(s) from (len(s), nil<str>) with (c, acc) =>
          (acc.0 - 1, if acc.0 - 1 >= i then c :: acc.1 else acc.1)).1).

// the bytes of s before position i
fn take(s: str, i: int) =
  join((fold chars(s) from (len(s), nil<str>) with (c, acc) =>
          (acc.0 - 1, if acc.0 - 1 < i then c :: acc.1 else acc.1)).1).

// the position of the first d in s, or -1
fn index_of(s: str, d: str) =
  (fold chars(s) from (len(s), -1) with (c, acc) => (acc.0 - 1, if c == d then acc.0 - 1 else acc.1)).1.

fn contains(s: str, sub: str) =
  (fold chars(s) from ("", false) with (c, acc) =>
     let t = c ++ acc.0 in (t, acc.1 || starts_with(t, sub))).1
  || sub == "".

// s split at each d that is not inside parentheses, brackets or quotes
fn split_top(s: str, d: str) =
  let r = fold chars(s) from (0, "", nil<str>, nil<str>) with (c, acc) =>
    let depth = acc.0 in
    let q = acc.1.0 in
    let cur = acc.1.1.0 in
    let parts = acc.1.1.1 in
    if q != "" then (depth, (if c == q then "" else q), c :: cur, parts)
    else if c == "\"" || c == "'" then (depth, c, c :: cur, parts)
    else if c == ")" || c == "]" then (depth + 1, q, c :: cur, parts)
    else if c == "(" || c == "[" then (depth - 1, q, c :: cur, parts)
    else if c == d && depth == 0 then (depth, q, nil<str>, join(cur) :: parts)
    else (depth, q, c :: cur, parts) in
  join(r.1.1.0) :: r.1.1.1.

// s split at runs of white space outside parentheses (the parts of a value)
fn words(s: str) =
  let r = fold chars(s) from (0, nil<str>, nil<str>) with (c, acc) =>
    if is_ws(c) && acc.0 == 0 then (0, nil<str>, (if acc.1.0 == nil<str> then acc.1.1 else join(acc.1.0) :: acc.1.1))
    else if c == ")" then (acc.0 + 1, c :: acc.1.0, acc.1.1)
    else if c == "(" then (acc.0 - 1, c :: acc.1.0, acc.1.1)
    else (acc.0, c :: acc.1.0, acc.1.1) in
  if r.1.0 == nil<str> then r.1.1 else join(r.1.0) :: r.1.1.

fn nwords(l: list<str>) = fold l from 0 with (x, n) => n + 1.

// the k-th string of l (from 0), or d
fn nth_str(l: list<str>, k: int, d: str) =
  (fold l from (nwords(l) - 1, d) with (x, acc) => (acc.0 - 1, if acc.0 == k then x else acc.1)).1.

// a quoted string's contents ("a" or 'a'), or s
fn unquote(s: str) =
  if len(s) >= 2 && (starts_with(s, "\"") || starts_with(s, "'")) then take(rest_after(s, 1), len(s) - 2) else s.

// ---------- the stylesheet ----------

// comments out: the characters that are left, in order
fn uncomment(css: str) =
  let r = fold chars(css) from (false, "", nil<str>) with (c, acc) =>
    let inc = acc.0 in
    let p = acc.1.0 in
    let out = acc.1.1 in
    if inc then (if c == "/" && p == "*" then (false, "", out) else (true, c, out))
    else if c == "*" && p == "/" then (true, "", out)
    else (false, c, if p == "" then out else p :: out) in
  if r.1.0 == "" || r.0 then r.1.1 else r.1.0 :: r.1.1.

// the rules of a stylesheet, as (prelude, body): text before each top-level
// { ... } block, and the text inside it (a nested block, as in @media, is
// part of the body)
fn blocks(cs: list<str>) =
  // mode: 0 outside, 1 in a body, 2 in a prelude
  let r = fold cs from (0, 0, nil<str>, "", nil<str>, nil<(str, str)>) with (c, acc) =>
    let mode = acc.0 in
    let depth = acc.1.0 in
    let body = acc.1.1.0 in
    let done_body = acc.1.1.1.0 in
    let pre = acc.1.1.1.1.0 in
    let out = acc.1.1.1.1.1 in
    if mode == 1 then
      (if c == "}" then (1, depth + 1, c :: body, done_body, pre, out)
       else if c == "{" then
         (if depth == 1 then (2, 0, nil<str>, join(body), nil<str>, out)
          else (1, depth - 1, c :: body, done_body, pre, out))
       else (1, depth, c :: body, done_body, pre, out))
    else if mode == 2 then
      (if c == "}" then (1, 1, nil<str>, "", nil<str>, (trim(join(pre)), done_body) :: out)
       else if c == ";" then (0, 0, nil<str>, "", nil<str>, (trim(join(pre)), done_body) :: out)
       else (2, 0, body, done_body, c :: pre, out))
    else (if c == "}" then (1, 1, nil<str>, "", nil<str>, out) else acc) in
  if r.0 == 2 then (trim(join(r.1.1.1.1.0)), r.1.1.1.0) :: r.1.1.1.1.1 else r.1.1.1.1.1.

// a declaration "prop: value [!important]" as (prop, value, important), or
// ("", "", false)
fn decl(d: str) =
  let i = index_of(d, ":") in
  if i < 0 then ("", "", false)
  else
    let p = lower(trim(take(d, i))) in
    let v = trim(rest_after(d, i + 1)) in
    let bang = index_of(v, "!") in
    if bang >= 0 && lower(trim(rest_after(v, bang + 1))) == "important" then (p, trim(take(v, bang)), true)
    else (p, v, false).

// ---------- selectors ----------

// A simple selector's condition: (type, a, b)
//   ("tag", name, ""), ("class", c, ""), ("id", i, ""), ("attr", name, ""),
//   ("attr=", name, v) (and "attr~=", "attr^=", "attr*=", "attr$=", "attr|="),
//   ("pseudo", name, "") for :hover, :first-child, ..., ("not", inner type, inner a ++ "\n" ++ inner b),
//   ("any", "", "") for *
fn attr_cond(inside: str) =
  let i = index_of(inside, "=") in
  if i < 0 then ("attr", lower(trim(inside)), "")
  else
    let left = trim(take(inside, i)) in
    let v = unquote(trim(rest_after(inside, i + 1))) in
    let op = rest_after(left, len(left) - 1) in
    if op == "~" || op == "^" || op == "*" || op == "$" || op == "|" then
      ("attr" ++ op ++ "=", lower(trim(take(left, len(left) - 1))), v)
    else ("attr=", lower(left), v).

fn simple(s: str) =
  if starts_with(s, ".") then ("class", rest_after(s, 1), "")
  else if starts_with(s, "#") then ("id", rest_after(s, 1), "")
  else if starts_with(s, "[") then attr_cond(take(rest_after(s, 1), len(s) - 2))
  else if starts_with(s, ":") then ("pseudo", lower(rest_after(s, 1)), "")
  else if s == "*" then ("any", "", "")
  else ("tag", lower(s), "").

fn pseudo_cond(name: str) =
  if starts_with(name, "not(") then
    let inner = simple(trim(take(rest_after(name, 4), len(name) - 5))) in
    ("not", inner.0, inner.1.0 ++ "\n" ++ inner.1.1)
  else if starts_with(name, "has(") then
    // (:has of one simple selector: an element with a descendant it matches)
    let inner = simple(trim(take(rest_after(name, 4), len(name) - 5))) in
    ("has", inner.0, inner.1.0 ++ "\n" ++ inner.1.1)
  else if name == "focus-visible" then ("pseudo", "focus", "")
  else ("pseudo", name, "").

fn spec_of(ty: str) =
  if ty == "id" then 10000 else if ty == "tag" then 1 else if ty == "any" then 0 else 100.

// A selector, read right to left: its compounds are numbered from the subject
// (0) leftwards; the result is (conditions as (compound, type, a, b),
// combinators as (compound, ">" or " " or "+" or "~") between a compound and
// the next one left of it, number of compounds, specificity, pseudo-element)
fn selector(s: str) =
  // acc: ci, cur, conds, combs, brk, par, gap, spec, pe, pp, started
  let r = fold chars(trim(s)) from
      (ci: 0, cur: nil<str>, conds: nil<(int, str, str, str)>, combs: nil<(int, str)>, brk: 0, par: 0,
       gap: "", spec: 0, pe: "", pp: "", started: false)
    with (c, a) =>
      // a pseudo name waiting to see whether a second colon makes it a pseudo-element
      if a.pp != "" && c == ":" then
        (ci: a.ci, cur: a.cur, conds: a.conds, combs: a.combs, brk: a.brk, par: a.par, gap: a.gap, spec: a.spec + 1,
         pe: a.pp, pp: "", started: a.started)
      else
        let a1 =
          if a.pp == "" then a
          else
            let pc = pseudo_cond(a.pp) in
            if pc.1.0 == "before" || pc.1.0 == "after" then
              (ci: a.ci, cur: a.cur, conds: a.conds, combs: a.combs, brk: a.brk, par: a.par, gap: a.gap,
               spec: a.spec + 1, pe: pc.1.0, pp: "", started: a.started)
            else
              (ci: a.ci, cur: a.cur, conds: (a.ci, pc.0, pc.1.0, pc.1.1) :: a.conds, combs: a.combs, brk: a.brk,
               par: a.par, gap: a.gap, spec: a.spec + 100, pe: a.pe, pp: "", started: true) in
        if a1.brk > 0 then
          (if c == "[" then
             let ac = attr_cond(join(a1.cur)) in
             (ci: a1.ci, cur: nil<str>, conds: (a1.ci, ac.0, ac.1.0, ac.1.1) :: a1.conds, combs: a1.combs, brk: 0,
              par: a1.par, gap: a1.gap, spec: a1.spec + 100, pe: a1.pe, pp: "", started: true)
           else
             (ci: a1.ci, cur: c :: a1.cur, conds: a1.conds, combs: a1.combs, brk: a1.brk, par: a1.par, gap: a1.gap,
              spec: a1.spec, pe: a1.pe, pp: "", started: a1.started))
        else if a1.par > 0 then
          (ci: a1.ci, cur: c :: a1.cur, conds: a1.conds, combs: a1.combs, brk: a1.brk,
           par: (if c == "(" then a1.par - 1 else if c == ")" then a1.par + 1 else a1.par), gap: a1.gap,
           spec: a1.spec, pe: a1.pe, pp: "", started: a1.started)
        else if is_ws(c) || c == ">" || c == "+" || c == "~" then
          // the end of a compound (its type selector, if any, is cur)
          let t = join(a1.cur) in
          let st = a1.started || t != "" in
          (ci: a1.ci, cur: nil<str>,
           conds: (if t == "" then a1.conds else (a1.ci, (if t == "*" then "any" else "tag"), lower(t), "") :: a1.conds),
           combs: a1.combs, brk: 0, par: 0,
           gap: (if !st then "" else if is_ws(c) then (if a1.gap == "" then " " else a1.gap) else c),
           spec: a1.spec + (if t == "" || t == "*" then 0 else 1), pe: a1.pe, pp: "", started: st)
        else
          // a character of this compound: one left of a gap starts the next compound
          let b =
            if a1.gap == "" then a1
            else
              (ci: a1.ci + 1, cur: a1.cur, conds: a1.conds, combs: (a1.ci, a1.gap) :: a1.combs, brk: 0, par: 0,
               gap: "", spec: a1.spec, pe: a1.pe, pp: "", started: true) in
          if c == "]" then
            (ci: b.ci, cur: nil<str>, conds: b.conds, combs: b.combs, brk: 1, par: 0, gap: "", spec: b.spec, pe: b.pe,
             pp: "", started: true)
          else if c == ")" then
            (ci: b.ci, cur: c :: b.cur, conds: b.conds, combs: b.combs, brk: 0, par: 1, gap: "", spec: b.spec,
             pe: b.pe, pp: "", started: true)
          else if c == "." || c == "#" then
            let ty = if c == "." then "class" else "id" in
            (ci: b.ci, cur: nil<str>, conds: (b.ci, ty, join(b.cur), "") :: b.conds, combs: b.combs, brk: 0, par: 0,
             gap: "", spec: b.spec + spec_of(ty), pe: b.pe, pp: "", started: true)
          else if c == ":" then
            (ci: b.ci, cur: nil<str>, conds: b.conds, combs: b.combs, brk: 0, par: 0, gap: "", spec: b.spec, pe: b.pe,
             pp: lower(join(b.cur)), started: true)
          else
            (ci: b.ci, cur: c :: b.cur, conds: b.conds, combs: b.combs, brk: 0, par: 0, gap: "", spec: b.spec,
             pe: b.pe, pp: "", started: true) in
  // what is left at the start: a pseudo name, a type selector
  let f =
    if r.pp == "" then r
    else
      let pc = pseudo_cond(r.pp) in
      if pc.1.0 == "before" || pc.1.0 == "after" then
        (ci: r.ci, cur: r.cur, conds: r.conds, combs: r.combs, brk: 0, par: 0, gap: "", spec: r.spec + 1,
         pe: pc.1.0, pp: "", started: true)
      else
        (ci: r.ci, cur: r.cur, conds: (r.ci, pc.0, pc.1.0, pc.1.1) :: r.conds, combs: r.combs, brk: 0, par: 0,
         gap: "", spec: r.spec + 100, pe: r.pe, pp: "", started: true) in
  let t = join(f.cur) in
  let conds = if t == "" then f.conds else (f.ci, (if t == "*" then "any" else "tag"), lower(t), "") :: f.conds in
  (conds: conds, combs: f.combs, n: f.ci + 1, spec: f.spec + (if t == "" || t == "*" then 0 else 1), pe: f.pe).

// ---------- shorthands ----------

fn cat(a: list<(str, str)>, b: list<(str, str)>) = fold a from b with (x, l) => x :: l.

// four sides from one to four values (top, right, bottom, left)
fn sides(v: str, pre: str, post: str) =
  let w = words(v) in
  let n = nwords(w) in
  let t = nth_str(w, 0, "") in
  let r = if n > 1 then nth_str(w, 1, "") else t in
  let b = if n > 2 then nth_str(w, 2, "") else t in
  let l = if n > 3 then nth_str(w, 3, "") else r in
  [(pre ++ "top" ++ post, t), (pre ++ "right" ++ post, r), (pre ++ "bottom" ++ post, b), (pre ++ "left" ++ post, l)].

fn is_style_word(w: str) =
  w == "none" || w == "solid" || w == "dashed" || w == "dotted" || w == "double" || w == "hidden" || w == "groove"
  || w == "ridge" || w == "inset" || w == "outset".

fn is_width_word(w: str) =
  w == "thin" || w == "medium" || w == "thick" || (w != "" && (is_digit(nth_str(chars(w), 0, "")) || starts_with(w, "."))).

// "1px solid red" as (width, style, color)
fn border_parts(v: str) =
  fold words(v) from ("medium", "none", "currentcolor") with (w, acc) =>
    if is_style_word(lower(w)) then (acc.0, lower(w), acc.1.1)
    else if is_width_word(lower(w)) then (w, acc.1.0, acc.1.1)
    else (acc.0, acc.1.0, w).

fn border_side(side: str, v: str) =
  let p = border_parts(v) in
  [("border-" ++ side ++ "-width", p.0), ("border-" ++ side ++ "-style", p.1.0), ("border-" ++ side ++ "-color", p.1.1)].

fn is_size_word(w: str) =
  ((w != "" && (is_digit(nth_str(chars(w), 0, "")) || starts_with(w, ".")))
   && (contains(w, "px") || contains(w, "em") || contains(w, "%") || contains(w, "pt") || contains(w, "/")))
  || w == "small" || w == "medium" || w == "large" || w == "x-small" || w == "x-large" || w == "smaller"
  || w == "larger" || w == "xx-small" || w == "xx-large".

// "600 12.5px/1.4 var(--mono)": style, weight, size, line height, family
fn font_parts(v: str) =
  // from the right: family words until the size, then style and weight words
  let r = fold words(v) from (false, nil<str>, "normal", "normal", "medium", "normal") with (w, acc) =>
    if acc.0 then
      (if lower(w) == "italic" || lower(w) == "oblique" then (true, acc.1.0, lower(w), acc.1.1.1.0, acc.1.1.1.1.0, acc.1.1.1.1.1)
       else if lower(w) == "bold" || is_digit(nth_str(chars(w), 0, "")) then (true, acc.1.0, acc.1.1.0, w, acc.1.1.1.1.0, acc.1.1.1.1.1)
       else acc)
    else if is_size_word(w) then
      let sl = index_of(w, "/") in
      (true, acc.1.0, acc.1.1.0, acc.1.1.1.0,
       (if sl >= 0 then take(w, sl) else w), (if sl >= 0 then rest_after(w, sl + 1) else "normal"))
    else (false, w :: acc.1.0, acc.1.1.0, acc.1.1.1.0, acc.1.1.1.1.0, acc.1.1.1.1.1) in
  let fam = trim(join(fold r.1.0 from nil<str> with (w, l) => (if l == nil<str> then w else w ++ " ") :: l)) in
  [("font-style", r.1.1.0), ("font-weight", r.1.1.1.0), ("font-size", r.1.1.1.1.0), ("line-height", r.1.1.1.1.1),
   ("font-family", fam)].

fn is_num_word(w: str) =
  w != "" && (is_digit(nth_str(chars(w), 0, "")) || starts_with(w, ".")) && index_of(w, "p") < 0 && index_of(w, "%") < 0
  && index_of(w, "e") < 0 && index_of(w, "r") < 0.

fn flex_parts(v: str) =
  let w = words(v) in
  let n = nwords(w) in
  let a = nth_str(w, 0, "") in
  if v == "none" then [("flex-grow", "0"), ("flex-shrink", "0"), ("flex-basis", "auto")]
  else if v == "auto" then [("flex-grow", "1"), ("flex-shrink", "1"), ("flex-basis", "auto")]
  else if n == 1 && is_num_word(a) then [("flex-grow", a), ("flex-shrink", "1"), ("flex-basis", "0px")]
  else if n == 1 then [("flex-grow", "1"), ("flex-shrink", "1"), ("flex-basis", a)]
  else if n == 2 && is_num_word(nth_str(w, 1, "")) then
    [("flex-grow", a), ("flex-shrink", nth_str(w, 1, "")), ("flex-basis", "0px")]
  else if n == 2 then [("flex-grow", a), ("flex-shrink", "1"), ("flex-basis", nth_str(w, 1, ""))]
  else [("flex-grow", a), ("flex-shrink", nth_str(w, 1, "")), ("flex-basis", nth_str(w, 2, ""))].

fn two(v: str, first: str, second: str) =
  let w = words(v) in
  [(first, nth_str(w, 0, "")), (second, if nwords(w) > 1 then nth_str(w, 1, "") else nth_str(w, 0, ""))].

// "1 / -1", "span 2": start and end
fn grid_line(v: str, pre: str) =
  let i = index_of(v, "/") in
  if i < 0 then [(pre ++ "-start", trim(v)), (pre ++ "-end", "auto")]
  else [(pre ++ "-start", trim(take(v, i))), (pre ++ "-end", trim(rest_after(v, i + 1)))].

fn is_shorthand(p: str) =
  p == "margin" || p == "padding" || p == "border" || p == "border-top" || p == "border-right" || p == "border-bottom"
  || p == "border-left" || p == "border-width" || p == "border-color" || p == "border-style" || p == "font"
  || p == "flex" || p == "flex-flow" || p == "gap" || p == "grid-gap" || p == "inset" || p == "place-items"
  || p == "place-self" || p == "place-content" || p == "background" || p == "overflow" || p == "grid-column"
  || p == "grid-row".

// a declaration as the longhands it sets
fn css_wide(v: str) = let t = lower(trim(v)) in t == "inherit" || t == "initial" || t == "unset" || t == "revert".

fn expand(p: str, v: str) =
  if css_wide(v) && is_shorthand(p) then fold expand0(p, "0") from nil<(str, str)> with (x, l) => (x.0, v) :: l
  else expand0(p, v).

fn expand0(p: str, v: str) =
  if p == "margin" then sides(v, "margin-", "")
  else if p == "padding" then sides(v, "padding-", "")
  else if p == "border" then
    cat(border_side("top", v), cat(border_side("right", v), cat(border_side("bottom", v), border_side("left", v))))
  else if p == "border-top" then border_side("top", v)
  else if p == "border-right" then border_side("right", v)
  else if p == "border-bottom" then border_side("bottom", v)
  else if p == "border-left" then border_side("left", v)
  else if p == "border-width" then sides(v, "border-", "-width")
  else if p == "border-color" then sides(v, "border-", "-color")
  else if p == "border-style" then sides(v, "border-", "-style")
  else if p == "font" then font_parts(v)
  else if p == "flex" then flex_parts(v)
  else if p == "flex-flow" then
    fold words(v) from nil<(str, str)> with (w, l) =>
      (if starts_with(w, "row") || starts_with(w, "column") then "flex-direction" else "flex-wrap", w) :: l
  else if p == "gap" || p == "grid-gap" then two(v, "row-gap", "column-gap")
  else if p == "inset" then sides(v, "", "")
  else if p == "place-items" then two(v, "align-items", "justify-items")
  else if p == "place-self" then two(v, "align-self", "justify-self")
  else if p == "place-content" then two(v, "align-content", "justify-content")
  else if p == "background" then [("background-color", v)]
  else if p == "overflow" then two(v, "overflow-x", "overflow-y")
  else if p == "grid-column" then grid_line(v, "grid-column")
  else if p == "grid-row" then grid_line(v, "grid-row")
  else [(p, v)].

// the longhands of a declaration as written: a shorthand whose value has a
// var() waits until it is substituted, as "@sh:" ++ shorthand ++ "|" ++ value
// in each longhand it sets (those of its value with no var())
fn longhands(p: str, v: str) =
  if is_shorthand(p) && contains(v, "var(") then
    fold expand0(p, "0") from nil<(str, str)> with (x, l) => (x.0, "@sh:" ++ p ++ "|" ++ v) :: l
  else expand(p, v).

// a longhand's value once var() is substituted: a shorthand's part
fn longhand_value(prop: str, v: str) =
  if starts_with(v, "@sh:") then
    let rest = rest_after(v, 4) in
    let bar = index_of(rest, "|") in
    let sh = take(rest, bar) in
    fold expand(sh, rest_after(rest, bar + 1)) from "" with (x, acc) => if x.0 == prop then x.1 else acc
  else v.
