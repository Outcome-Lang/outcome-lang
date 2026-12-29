(* Tokens for .ol programs. *)

open Ast

type token =
  | IDENT of string
  | KW of string
  | INT of Z.t (* exact, so a literal means the same where machine ints are narrower (the browser) *)
  | STRING of string
  | PROJ of int (* ".0", ".1" *)
  | FIELD of string (* ".title", written right after what it is a field of *)
  | SYM of string (* punctuation and operators *)
  | TEMPLATE of string (* the raw text of [page { ... }], parsed by Parser.parse_page *)
  | EOF

let max_literal = Z.of_string "4611686018427387903"

let keywords =
  [ "input"; "state"; "view"; "output"; "init"; "next"; "not"; "if"; "then"; "else";
    "let"; "in"; "fold"; "foldl"; "from"; "with"; "true"; "false"; "fn"; "answers"; "by";
    "nil"; "none"; "match"; "enum" ]

(* Longest first, so that "==" wins over "=". *)
let symbols =
  [ ":-"; "::"; "=="; "!="; "<="; ">="; "=>"; "++"; "&&"; "||"; "("; ")"; "["; "]"; ",";
    "."; ":"; "="; "<"; ">"; "+"; "-"; "*"; "/"; "%"; "!"; "|" ]

let show_token = function
  | IDENT s -> s
  | KW s -> s
  | INT n -> Z.to_string n
  | STRING s -> Printf.sprintf "%S" s
  | PROJ n -> "." ^ string_of_int n
  | FIELD f -> "." ^ f
  | SYM s -> s
  | TEMPLATE _ -> "a page template"
  | EOF -> "end of file"

(* Identifiers are interned: every occurrence of a name is the same string, so
   the evaluator's name comparisons usually succeed on physical equality. *)
let names : (string, string) Hashtbl.t = Hashtbl.create 64

let intern s =
  match Hashtbl.find_opt names s with
  | Some s' -> s'
  | None -> Hashtbl.add names s s; s

(* [part changes-tab(p: int) {]: the declaration so far starts with part and a
   name, so this brace opens the part's template (tokens most recent first,
   back to the end of the previous declaration) *)
let part_header (toks : (token * pos) list) : bool =
  let rec back acc = function
    | [] -> acc
    | ((SYM "." | SYM "}" | TEMPLATE _), _) :: _ -> acc
    | t :: r -> back (t :: acc) r
  in
  match back [] toks with (IDENT "part", _) :: (IDENT _, _) :: _ -> true | _ -> false

let tokenize (src : string) : (token * pos) array =
  let n = String.length src in
  let toks = ref [] in
  let line = ref 1 and bol = ref 0 in
  let i = ref 0 in
  (* Strip UTF-8 BOM (EF BB BF) if present, common on Windows editors/PowerShell *)
  if n >= 3 && src.[0] = '\xef' && src.[1] = '\xbb' && src.[2] = '\xbf' then (i := 3; bol := 3);
  let pos_at k = { line = !line; col = k - !bol + 1 } in
  let emit t p = toks := (t, p) :: !toks in
  let is_ident_start c = (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || c = '_' in
  let is_ident c = is_ident_start c || (c >= '0' && c <= '9') in
  let is_digit c = c >= '0' && c <= '9' in
  while !i < n do
    let c = src.[!i] in
    if c = '\n' then (incr line; incr i; bol := !i)
    else if c = ' ' || c = '\t' || c = '\r' then incr i
    else if c = '/' && !i + 1 < n && src.[!i + 1] = '/' then
      while !i < n && src.[!i] <> '\n' do incr i done
    else if is_digit c then begin
      let p = pos_at !i in
      let start = !i in
      while !i < n && is_digit src.[!i] do incr i done;
      let digits = String.sub src start (!i - start) in
      (* the same limit everywhere: a native OCaml int's (2^62 - 1) *)
      match Z.of_string digits with
      | v when Z.leq v max_literal -> emit (INT v) p
      | _ -> error p "the number %s is too large to write here; compute it (for example 4611686018427387903 * 4)" digits
    end
    else if is_ident_start c then begin
      let p = pos_at !i in
      let start = !i in
      while !i < n && is_ident src.[!i] do incr i done;
      (* todo#missing: a view the compiler makes for todo (Elab.desugar_updates) *)
      if !i + 1 < n && src.[!i] = '#' && is_ident_start src.[!i + 1] then begin
        incr i;
        while !i < n && is_ident src.[!i] do incr i done
      end;
      let s = String.sub src start (!i - start) in
      emit (if List.mem s keywords then KW s else IDENT (intern s)) p
    end
    else if c = '"' && !i + 2 < n && src.[!i + 1] = '"' && src.[!i + 2] = '"' then begin
      (* """raw string""": no escapes, may span lines (for embedded pages and scripts) *)
      let p = pos_at !i in
      i := !i + 3;
      let start = !i in
      while !i + 2 < n && not (src.[!i] = '"' && src.[!i + 1] = '"' && src.[!i + 2] = '"') do
        if src.[!i] = '\n' then (incr line; bol := !i + 1);
        incr i
      done;
      if !i + 2 >= n then error p "unterminated raw string";
      emit (STRING (String.sub src start (!i - start))) p;
      i := !i + 3
    end
    else if c = '"' || c = '\'' then begin
      (* "..." or '...': the same string either way, so HTML can be written
         '<a href="/x">' without escaping its quotes *)
      let q = c in
      let p = pos_at !i in
      let b = Buffer.create 16 in
      incr i;
      while !i < n && src.[!i] <> q do
        let ch = src.[!i] in
        if ch = '\\' && !i + 1 < n then begin
          (match src.[!i + 1] with
           | 'n' -> Buffer.add_char b '\n'
           | 't' -> Buffer.add_char b '\t'
           | 'r' -> Buffer.add_char b '\r'
           | 'e' -> Buffer.add_char b '\027' (* escape, for terminal sequences *)
           | '"' -> Buffer.add_char b '"'
           | '\'' -> Buffer.add_char b '\''
           | '\\' -> Buffer.add_char b '\\'
           | other -> error (pos_at !i) "unknown escape \\%c (the escapes are \\n \\t \\r \\e \\\" \\' \\\\)" other);
          i := !i + 2
        end
        else begin
          if ch = '\n' then (incr line; bol := !i + 1);
          Buffer.add_char b ch;
          incr i
        end
      done;
      if !i >= n then error p "unterminated string";
      incr i;
      emit (STRING (Buffer.contents b)) p
    end
    else if c = '{' && (match !toks with (IDENT "page", _) :: _ -> true | _ -> false || part_header !toks) then begin
      (* page { ... }: everything up to the matching brace, braces inside
         double-quoted strings aside *)
      incr i;
      let p = pos_at !i in
      let start = !i in
      let depth = ref 1 in
      while !depth > 0 do
        if !i >= n then error p "unclosed page { ... }";
        (match src.[!i] with
         | '"' ->
             incr i;
             while !i < n && src.[!i] <> '"' do
               if src.[!i] = '\\' then incr i;
               if !i < n && src.[!i] = '\n' then (incr line; bol := !i + 1);
               incr i
             done
         | '\'' when !depth > 1 ->
             (* Single-quoted OL strings inside {...} interpolations; raw HTML text at depth 1 allows apostrophes *)
             incr i;
             while !i < n && src.[!i] <> '\'' do
               if src.[!i] = '\\' then incr i;
               if !i < n && src.[!i] = '\n' then (incr line; bol := !i + 1);
               incr i
             done
         | '{' -> incr depth
         | '}' -> decr depth
         | '\n' -> incr line; bol := !i + 1
         | _ -> ());
        if !depth > 0 then incr i
      done;
      emit (TEMPLATE (String.sub src start (!i - start))) p;
      incr i
    end
    else if c = '.' && !i + 1 < n && is_digit src.[!i + 1] then begin
      let p = pos_at !i in
      incr i;
      let start = !i in
      while !i < n && is_digit src.[!i] do incr i done;
      let part = String.sub src start (!i - start) in
      match int_of_string_opt part with
      | Some k -> emit (PROJ k) p
      | None -> error p "there is no part .%s: a tuple's parts are .1, .2 and so on" (if String.length part > 20 then String.sub part 0 20 ^ "..." else part)
    end
    else if c = '.' && !i > 0 && !i + 1 < n && is_ident_start src.[!i + 1]
            && (is_ident src.[!i - 1] || src.[!i - 1] = ')') then begin
      (* r.title: a field, written right after what it is a field of (a "."
         that ends a declaration is followed by a space or a line break) *)
      let p = pos_at !i in
      incr i;
      let start = !i in
      while !i < n && is_ident src.[!i] do incr i done;
      emit (FIELD (intern (String.sub src start (!i - start)))) p
    end
    else begin
      let p = pos_at !i in
      match
        List.find_opt
          (fun s ->
            let l = String.length s in
            !i + l <= n && String.sub src !i l = s)
          symbols
      with
      | Some s ->
          i := !i + String.length s;
          emit (SYM s) p
      | None ->
          if c = '\\' then
            error p "a backslash outside a string: the string before it probably ended early. \
                     Inside \"...\" write \\\" for a quote, or use single quotes: '<a href=\"/x\">'"
          else if c = '{' || c = '}' then begin
            (* blocks: on a(x) { ... }, route ... { ... }, state r(...) { ... }
               (docs/archive/research/blocks.md) *)
            incr i;
            emit (SYM (String.make 1 c)) p
          end
          else error p "unexpected character %C" c
    end
  done;
  emit EOF (pos_at !i);
  Array.of_list (List.rev !toks)
