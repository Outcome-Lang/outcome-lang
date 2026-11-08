// std/highlight.ol: syntax highlighting, for editors drawn from facts.
//
//   use "std/highlight.ol".
//   hl_lang(path)          the language of a file, by its name: 1 C-like (C, Java,
//                          JS/TS, Go, Rust, C#, Kotlin, Swift, OL...), 2 # comments
//                          (Python, shell, YAML, TOML, Ruby, R), 3 ML (OCaml, F#),
//                          4 SQL, 5 Markdown, 0 none
//   hl_lines(text, lang)   each line of text as its tokens, in order: (class,
//                          text) with class "k" keyword, "s" string, "c" comment,
//                          "n" number, "t" a capitalized name, "h" a heading,
//                          "" anything else; the lines after the first
//                          hl_max() are not highlighted
//
// One pass over the text's characters, carrying whether a block comment is
// open from line to line; strings end where their line does.

type hl_tok = (c: str, t: str).
type hl_line = list<hl_tok>.
type hl_st = (mode: int, q: str, cur: str, prev: str, toks: list<hl_tok>, blk: bool, lang: int).

fn hl_max() = 3000.

fn hl_ext(path: str) =
  let parts = split(lower(path), ".") in
  fold parts from "" with (p, acc) => if acc == "" then p else acc.
fn hl_lang(path: str) =
  let e = hl_ext(path) in
  let k = " " ++ e ++ " " in
  if e == "" || !(find(path, ".", 0) >= 0) then 0
  else if find(" c h cpp hpp cc cxx java js mjs cjs jsx ts tsx go rs cs kt kts swift scala dart ol php css scss less json jsonc ", k, 0) >= 0 then 1
  else if find(" py sh bash zsh yaml yml toml rb r pl conf ini cfg ps1 dockerfile mk makefile ", k, 0) >= 0 then 2
  else if find(" ml mli fs fsi fsx sml v ", k, 0) >= 0 then 3
  else if find(" sql ", k, 0) >= 0 then 4
  else if find(" md markdown ", k, 0) >= 0 then 5
  else 0.

fn hl_keywords(lang: int) =
  if lang == 1 then
    " if else for while do switch case default break continue return function fn func let const var new delete class struct enum interface type typeof instanceof import export from package public private protected static final abstract extends implements this self super true false null nil undefined void try catch finally throw throws async await yield in of match impl trait mod use pub mut ref where loop as go defer chan select range map string int bool float double char long short byte unsigned signed auto extern sizeof namespace template typename using virtual override sealed readonly val fun object when is not and or input output state view next key keep init answers always eventually change add "
  else if lang == 2 then
    " if elif else for while in def return class import from as with try except finally raise pass break continue lambda yield and or not is None True False global nonlocal assert del async await then fi do done case esac function local export echo true false null "
  else if lang == 3 then
    " let in if then else match with fun function type module struct sig end open rec and or not of begin val exception try raise when as mutable true false Definition Theorem Lemma Proof Qed Fixpoint Inductive Record "
  else if lang == 4 then
    " select from where insert into values update set delete create table index view drop alter add join left right inner outer on and or not null is in as order by group having limit offset union all distinct primary key foreign references default "
    ++ " SELECT FROM WHERE INSERT INTO VALUES UPDATE SET DELETE CREATE TABLE INDEX VIEW DROP ALTER ADD JOIN LEFT RIGHT INNER OUTER ON AND OR NOT NULL IS IN AS ORDER BY GROUP HAVING LIMIT OFFSET UNION ALL DISTINCT PRIMARY KEY FOREIGN REFERENCES DEFAULT "
  else " ".

fn hl_word_char(c: str) = let b = byte(c, 0) in (b >= 48 && b <= 57) || (b >= 65 && b <= 90) || (b >= 97 && b <= 122) || b == 95 || b >= 128.
fn hl_digit(c: str) = let b = byte(c, 0) in b >= 48 && b <= 57.
fn hl_upper(c: str) = let b = byte(c, 0) in b >= 65 && b <= 90.
fn hl_quote(c: str, lang: int) =
  (c == "\"") || (c == "'" && lang != 3 && lang != 5) || (c == "`" && lang == 1).

// the class of a word
fn hl_word(w: str, lang: int) =
  if hl_digit(slice(w, 0, 1)) then "n"
  else if find(hl_keywords(lang), " " ++ w ++ " ", 0) >= 0 then "k"
  else if hl_upper(slice(w, 0, 1)) && (lang == 1 || lang == 3) then "t"
  else "".

// the token being built, ended: added to the line's tokens (reversed)
fn hl_flush(s: hl_st) =
  if s.cur == "" then s
  else s with (toks: (c: if s.mode == 1 then hl_word(s.cur, s.lang) else if s.mode == 2 then "s"
                         else if s.mode == 3 || s.mode == 5 then "c" else "", t: s.cur) :: s.toks,
               cur: "").
// the last character of cur taken off (it was the start of a comment marker)
fn hl_unput(s: hl_st) = s with (cur: slice(s.cur, 0, len(s.cur) - 1)).

// one character
fn hl_char(s0: hl_st, c: str) =
  let lang = s0.lang in
  let s = s0 with (prev: c) in
  let p = s0.prev in
  if s0.mode == 5 then
    // in a block comment: until */ (or *) in ML)
    let e = c == "/" && p == "*" && lang == 1 || c == ")" && p == "*" && lang == 3 in
    if e then hl_flush(s with (cur: s.cur ++ c)) with (mode: 0, blk: false, prev: "")
    else s with (cur: s.cur ++ c)
  else if s0.mode == 3 then s with (cur: s.cur ++ c)
  else if s0.mode == 2 then
    if c == s0.q && p != "\\" then hl_flush(s with (cur: s.cur ++ c)) with (mode: 0, prev: "")
    else if c == "\\" && p == "\\" then s with (cur: s.cur ++ c, prev: "")
    else s with (cur: s.cur ++ c)
  else if s0.mode == 1 && hl_word_char(c) then s with (cur: s.cur ++ c)
  else
    // not inside a token that goes on: what c starts
    let s1 = if s0.mode == 1 then hl_flush(s) with (mode: 0) else s in
    if (c == "/" && p == "/" && lang == 1) || (c == "-" && p == "-" && lang == 4) then
      hl_flush(hl_unput(s1)) with (mode: 3, cur: p ++ c)
    else if c == "*" && p == "/" && lang == 1 then hl_flush(hl_unput(s1)) with (mode: 5, cur: "/*", blk: true, prev: "")
    else if c == "*" && p == "(" && lang == 3 then hl_flush(hl_unput(s1)) with (mode: 5, cur: "(*", blk: true, prev: "")
    else if c == "#" && lang == 2 then hl_flush(s1) with (mode: 3, cur: c)
    else if hl_quote(c, lang) then hl_flush(s1) with (mode: 2, q: c, cur: c)
    else if hl_word_char(c) then hl_flush(s1) with (mode: 1, cur: c)
    else s1 with (mode: 0, cur: s1.cur ++ c).

// one line, starting inside a block comment or not: its tokens, and whether
// one is open at its end
fn hl_line1(line: str, blk: bool, lang: int) =
  if lang == 5 then
    (toks: if starts_with(line, "#") then [(c: "h", t: line)] else if starts_with(line, "```") then [(c: "s", t: line)]
           else [(c: "", t: line)], blk: false)
  else if lang == 0 || len(line) > 2000 then (toks: [(c: "", t: line)], blk: blk)
  else
    let s0 = (mode: if blk then 5 else 0, q: "", cur: "", prev: "", toks: nil<hl_tok>, blk: blk, lang: lang) in
    let s = hl_flush(fold rev(chars(line)) from s0 with (c, a) => hl_char(a, c)) in
    (toks: rev(s.toks), blk: s.mode == 5).

type hl_acc = (blk: bool, n: int, out: list<hl_line>).
fn hl_lines(text: str, lang: int) =
  let r = fold rev(split(text, "\n")) from (blk: false, n: 0, out: nil<hl_line>) with (line, a) =>
            if a.n >= hl_max() then a with (n: a.n + 1, out: [(c: "", t: line)] :: a.out)
            else let l = hl_line1(line, a.blk, lang) in (blk: l.blk, n: a.n + 1, out: l.toks :: a.out) in
  rev(r.out).
