(* Canonical source formatter for .ol programs (`ol fmt`).
   Preserves all // comments, raw """...""" strings, page/part templates,
   and intentional single blank lines while normalizing indentation (2 spaces
   per block level), operator spacing, trailing whitespace, and final newline.
   Guaranteed idempotent: format (format s) = format s. *)

type item =
  | Tok of string * bool (* text, is_word_or_lit *)
  | Comment of string (* raw "//..." to end of line *)
  | RawBlock of string (* """...""" or page/part { ... } template *)
  | Newline

let is_ident_start c = (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || c = '_'
let is_ident c = is_ident_start c || (c >= '0' && c <= '9')
let is_digit c = c >= '0' && c <= '9'

let two_char_syms = [ ":-"; "::"; "=="; "!="; "<="; ">="; "=>"; "++"; "&&"; "||"; ".." ]
let spaced_bin_ops = [ ":-"; "::"; "=="; "!="; "<="; ">="; "=>"; "++"; "&&"; "||"; "="; "+"; "*"; "/"; "%"; "|" ]

(* Preserve raw page { ... } / part name(...) { ... } template bodies verbatim
   so HTML/template whitespace is never distorted. *)
let scan (src : string) : item list =
  let n = String.length src in
  let out = ref [] in
  let emit x = out := x :: !out in
  let i = ref 0 in
  (* Track recent non-comment tokens on the current statement to detect page/part templates *)
  let last_word = ref "" in
  let in_part_header = ref false in
  let scan_template_brace () =
    let start = !i in
    let depth = ref 1 in
    incr i;
    while !i < n && !depth > 0 do
      let c = src.[!i] in
      if c = '{' then (incr depth; incr i)
      else if c = '}' then (decr depth; incr i)
      else if c = '"' || c = '\'' then begin
        let q = c in
        incr i;
        while !i < n && src.[!i] <> q do
          if src.[!i] = '\\' && !i + 1 < n then i := !i + 2 else incr i
        done;
        if !i < n then incr i
      end
      else incr i
    done;
    emit (RawBlock (String.sub src start (!i - start)));
    last_word := "";
    in_part_header := false
  in
  while !i < n do
    let c = src.[!i] in
    if c = '\n' then (emit Newline; incr i)
    else if c = ' ' || c = '\t' || c = '\r' then incr i
    else if c = '/' && !i + 1 < n && src.[!i + 1] = '/' then begin
      let start = !i in
      while !i < n && src.[!i] <> '\n' do incr i done;
      let raw = String.trim (String.sub src start (!i - start)) in
      emit (Comment raw)
    end
    else if c = '"' && !i + 2 < n && src.[!i + 1] = '"' && src.[!i + 2] = '"' then begin
      let start = !i in
      i := !i + 3;
      while !i + 2 < n && not (src.[!i] = '"' && src.[!i + 1] = '"' && src.[!i + 2] = '"') do incr i done;
      if !i + 2 < n then i := !i + 3;
      emit (RawBlock (String.sub src start (!i - start)));
      last_word := ""
    end
    else if c = '"' || c = '\'' then begin
      let q = c in
      let start = !i in
      incr i;
      while !i < n && src.[!i] <> q do
        if src.[!i] = '\\' && !i + 1 < n then i := !i + 2 else incr i
      done;
      if !i < n then incr i;
      emit (Tok (String.sub src start (!i - start), true));
      last_word := ""
    end
    else if c = '{' && (!last_word = "page" || !in_part_header) then
      scan_template_brace ()
    else if is_digit c then begin
      let start = !i in
      while !i < n && is_digit src.[!i] do incr i done;
      emit (Tok (String.sub src start (!i - start), true));
      last_word := ""
    end
    else if is_ident_start c then begin
      let start = !i in
      while !i < n && is_ident src.[!i] do incr i done;
      if !i + 1 < n && src.[!i] = '#' && is_ident_start src.[!i + 1] then begin
        incr i;
        while !i < n && is_ident src.[!i] do incr i done
      end;
      let w = String.sub src start (!i - start) in
      emit (Tok (w, true));
      if w = "part" then in_part_header := true
      else if w = "page" then last_word := "page"
      else last_word := w
    end
    else if c = '.' && !i + 1 < n && (is_ident_start src.[!i + 1] || is_digit src.[!i + 1]) then begin
      (* .field or .0 projection *)
      let start = !i in
      incr i;
      while !i < n && (is_ident src.[!i] || is_digit src.[!i]) do incr i done;
      emit (Tok (String.sub src start (!i - start), false));
      last_word := ""
    end
    else if !i + 1 < n && List.mem (String.sub src !i 2) two_char_syms then begin
      let s = String.sub src !i 2 in
      emit (Tok (s, false));
      i := !i + 2;
      if s = "." then in_part_header := false;
      last_word := ""
    end
    else begin
      let s = String.make 1 c in
      emit (Tok (s, false));
      incr i;
      if c = '.' || c = '}' then in_part_header := false;
      last_word := ""
    end
  done;
  List.rev !out

(* Split items into physical lines while keeping raw blocks attached *)
let split_lines (items : item list) : item list list =
  let rec go cur acc = function
    | [] -> List.rev (List.rev cur :: acc)
    | Newline :: rest -> go [] (List.rev cur :: acc) rest
    | x :: rest -> go (x :: cur) acc rest
  in
  go [] [] items

(* Determine whether '<' or '>' is a generic type bracket (list<T>, fn f<T>,
   nil<T>, none<T>, ok<E>, err<T>, option<T>, result<A, B>) vs comparison op. *)
let is_type_angle_prev = function
  | Some (Tok (w, true)) ->
      List.mem w [ "list"; "option"; "result"; "nil"; "none"; "ok"; "err" ]
      || (String.length w > 0 && w.[0] >= 'a' && w.[0] <= 'z')
  | _ -> false

(* True when the token stream from index [idx] onward has a balanced `< ... >`
   containing only type syntax (idents, commas, parens, colons, nested <>). *)
let looks_like_type_args (arr : item array) (idx : int) : bool =
  let n = Array.length arr in
  let depth = ref 0 in
  let i = ref idx in
  let ok = ref true in
  let closed = ref false in
  while !i < n && !ok && not !closed do
    match arr.(!i) with
    | Tok ("<", _) -> incr depth; incr i
    | Tok (">", _) ->
        decr depth;
        if !depth = 0 then closed := true;
        incr i
    | Tok (("," | "(" | ")" | ":" | "->"), _) -> incr i
    | Tok (w, true) when not (List.mem w [ "if"; "then"; "else"; "let"; "in"; "fold"; "foldl"; "from"; "with"; "match"; "not"; "true"; "false" ]) ->
        incr i
    | _ -> ok := false
  done;
  !ok && !closed

(* Format a single line's token list into canonical spacing *)
let format_line_tokens (line : item list) : string =
  let arr = Array.of_list line in
  let n = Array.length arr in
  (* Pre-mark type-parameter / generic angle brackets *)
  let is_angle_bracket = Array.make n false in
  let angle_depth = ref 0 in
  for i = 0 to n - 1 do
    match arr.(i) with
    | Tok ("<", _) ->
        let prev = if i > 0 then Some arr.(i - 1) else None in
        let after_fn_name =
          i >= 2 && (match arr.(i - 2) with Tok ("fn", true) -> true | _ -> false)
        in
        let is_generic_head =
          match prev with
          | Some (Tok (("list" | "option" | "result" | "nil" | "none" | "ok" | "err"), true)) -> true
          | _ -> after_fn_name
        in
        if (is_generic_head || (!angle_depth > 0 && is_type_angle_prev prev)) && looks_like_type_args arr i then begin
          is_angle_bracket.(i) <- true;
          incr angle_depth
        end
    | Tok (">", _) when !angle_depth > 0 ->
        is_angle_bracket.(i) <- true;
        decr angle_depth
    | _ -> ()
  done;

  let b = Buffer.create 64 in
  let prev_tok = ref None in
  let prev_was_angle_open = ref false in
  let prev_was_unary_minus = ref false in
  let is_unary_context prev =
    match prev with
    | None -> true
    | Some (Tok (s, false)) ->
        List.mem s [ "("; "["; ","; ":"; "="; ":-"; "=="; "!="; "<"; "<="; ">"; ">="; "+"; "-"; "*"; "/"; "%"; "&&"; "||"; "=>"; "::"; "++"; "!"; "|" ]
    | Some (Tok (w, true)) ->
        List.mem w [ "if"; "then"; "else"; "in"; "from"; "with"; "not"; "return" ]
    | _ -> false
  in
  for i = 0 to n - 1 do
    let cur = arr.(i) in
    let need_space =
      match (!prev_tok, cur) with
      | None, _ -> false
      | _, Comment _ -> true
      | Some (Tok (("!" | "(" | "["), false)), _ -> false
      | Some (Tok ("-", false)), _ when !prev_was_unary_minus -> false
      | Some (Tok ("<", false)), _ when !prev_was_angle_open -> false
      | _, Tok ((")" | "]" | "." | "," | ";"), false) -> false
      | _, Tok (s, false) when String.length s >= 2 && s.[0] = '.' && s <> ".." -> false
      | _, Tok (":", false) -> false
      | _, Tok ("<", false) when is_angle_bracket.(i) -> false
      | _, Tok (">", false) when is_angle_bracket.(i) -> false
      | Some (Tok (w, true)), Tok ("(", false) ->
          List.mem w
            [ "if"; "then"; "else"; "let"; "in"; "fold"; "foldl"; "from"; "with"; "match"; "not";
              "when"; "where"; "always"; "next"; "and"; "or"; "by"; "else"; "init"; "checked" ]
      | Some (Tok (">", false)), Tok ("(", false) -> false
      | _, Tok ("{", false) -> true
      | Some (Tok ("{", false)), _ -> true
      | _, Tok ("}", false) -> true
      | Some (Tok (s, false)), _ when List.mem s spaced_bin_ops -> true
      | _, Tok (s, false) when List.mem s spaced_bin_ops -> true
      | Some (Tok ("-", false)), _ -> true
      | _, Tok ("-", false) -> true
      | Some (Tok (("<" | ">"), false)), _ when not !prev_was_angle_open -> true
      | _, Tok (("<" | ">"), false) when not is_angle_bracket.(i) -> true
      | Some (Tok (("," | ":" | "."), false)), _ -> true
      | Some (Tok (_, true)), Tok (_, true) -> true
      | Some (Tok (_, true)), Tok ("!", false) -> true
      | Some (Tok (_, true)), RawBlock _ -> true
      | Some (RawBlock _), _ -> true
      | Some (Tok ((")" | "]"), false)), Tok (_, true) -> true
      | Some (Tok ((")" | "]"), false)), Tok ("!", false) -> true
      | Some (Tok (s, false)), Tok (_, true) when String.length s >= 2 && s.[0] = '.' && s <> ".." -> true
      | Some (Tok ("..", false)), _ -> false
      | _, Tok ("..", false) -> false
      | Some (Tok (")", false)), Tok ("(", false) -> true
      | Some (Tok (">", false)), Tok (_, true) -> true
      | _ -> false
    in
    if need_space then Buffer.add_char b ' ';
    (match cur with
     | Tok (s, _) -> Buffer.add_string b s
     | Comment c -> Buffer.add_string b c
     | RawBlock r -> Buffer.add_string b r
     | Newline -> ());
    prev_was_unary_minus := (match cur with Tok ("-", false) -> is_unary_context !prev_tok | _ -> false);
    prev_was_angle_open := is_angle_bracket.(i) && (match cur with Tok ("<", false) -> true | _ -> false);
    prev_tok := Some cur
  done;
  Buffer.contents b

let brace_delta (line : item list) : int * int =
  (* Returns (leading_close_braces, net_brace_delta) *)
  let leading = ref 0 in
  let seen_non_close = ref false in
  let delta = ref 0 in
  List.iter
    (function
      | Tok ("}", false) ->
          if not !seen_non_close then incr leading;
          decr delta
      | Tok ("{", false) ->
          seen_non_close := true;
          incr delta
      | Comment _ | Newline -> ()
      | _ -> seen_non_close := true)
    line;
  (!leading, !delta)

let format_source (src : string) : string =
  (* Validate syntax first so we never silently mangle unparseable code *)
  ignore (Parser.parse_program src);
  let lines = split_lines (scan src) in
  let out = Buffer.create (String.length src + 64) in
  let indent = ref 0 in
  let prev_blank = ref true in
  let prev_continuation = ref false in
  let line_continues line =
    let rec last_non_comment = function
      | [] -> None
      | Comment _ :: rest -> last_non_comment rest
      | x :: _ -> Some x
    in
    match last_non_comment (List.rev line) with
    | Some (Tok ((":-" | "=" | "=>" | "&&" | "||" | "++" | "+" | "-" | "*" | "," | "|" | "from" | "with" | "then" | "else" | "in"), _)) -> true
    | _ -> false
  in
  List.iter
    (fun line ->
      if line = [] then begin
        if not !prev_blank then (Buffer.add_char out '\n'; prev_blank := true);
        prev_continuation := false
      end
      else begin
        let leading_close, delta = brace_delta line in
        let base_indent = max 0 (!indent - leading_close) in
        let extra = if !prev_continuation && leading_close = 0 then 1 else 0 in
        let formatted = format_line_tokens line in
        if formatted <> "" then begin
          Buffer.add_string out (String.make ((base_indent + extra) * 2) ' ');
          Buffer.add_string out formatted;
          Buffer.add_char out '\n';
          prev_blank := false
        end;
        indent := max 0 (!indent + delta);
        prev_continuation := delta = 0 && line_continues line
      end)
    lines;
  let res = Buffer.contents out in
  (* Trim any trailing blank lines down to exactly one trailing newline *)
  let len = ref (String.length res) in
  while !len > 1 && res.[!len - 1] = '\n' && res.[!len - 2] = '\n' do decr len done;
  if !len = 0 then "" else String.sub res 0 !len
