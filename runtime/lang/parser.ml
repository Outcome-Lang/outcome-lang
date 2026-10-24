(* Recursive-descent parser for .ol programs. *)

open Ast
open Lexer

type st = { toks : (token * pos) array; mutable i : int; slice : pos -> pos -> string }

let peek s = fst s.toks.(s.i)
let peek2 s = if s.i + 1 < Array.length s.toks then fst s.toks.(s.i + 1) else EOF
let pos s = snd s.toks.(s.i)
let advance s = s.i <- s.i + 1

let expect s t =
  if peek s = t then advance s
  else error (pos s) "expected %s but found %s" (show_token t) (show_token (peek s))

let expect_sym s x = expect s (SYM x)

let ident s =
  match peek s with
  | IDENT x -> advance s; x
  | t -> error (pos s) "expected a name but found %s" (show_token t)

let sep_by s f sep =
  let first = f s in
  let rec loop acc =
    if peek s = SYM sep then (advance s; loop (f s :: acc)) else List.rev acc
  in
  loop [ first ]

(* Possibly empty, comma-separated, closed by [close]. *)
let list_until s f close =
  if peek s = SYM close then [] else sep_by s f ","

let rec nest = function
  | [] -> TyUnit
  | [ t ] -> t
  | t :: ts -> TyPair (t, nest ts)

let rec parse_type s =
  let p = pos s in
  match peek s with
  | IDENT "int" -> advance s; TyInt
  | IDENT "str" -> advance s; TyStr
  | IDENT "bool" -> advance s; TyBool
  | IDENT "unit" -> advance s; TyUnit
  | IDENT "list" ->
      advance s;
      expect_sym s "<";
      let t = parse_type s in
      expect_sym s ">";
      TyList t
  | SYM "(" ->
      advance s;
      let ts = list_until s parse_type ")" in
      expect_sym s ")";
      nest ts
  | t -> error p "expected a type but found %s" (show_token t)

let mk e pos = { e; pos }

let rec parse_expr s =
  let p = pos s in
  match peek s with
  | KW "if" ->
      advance s;
      let c = parse_expr s in
      expect s (KW "then");
      let a = parse_expr s in
      expect s (KW "else");
      let b = parse_expr s in
      mk (EIf (c, a, b)) p
  | KW "let" ->
      advance s;
      let x = ident s in
      expect_sym s "=";
      let a = parse_expr s in
      expect s (KW "in");
      let b = parse_expr s in
      mk (ELet (x, a, b)) p
  | KW "fold" ->
      advance s;
      let l = parse_expr s in
      expect s (KW "from");
      let i = parse_expr s in
      expect s (KW "with");
      expect_sym s "(";
      let x = ident s in
      expect_sym s ",";
      let acc = ident s in
      expect_sym s ")";
      expect_sym s "=>";
      let b = parse_expr s in
      mk (EFold (l, i, x, acc, b)) p
  | _ -> parse_or s

and binary s next ops =
  let rec loop a =
    match peek s with
    | SYM op when List.mem op ops ->
        let p = pos s in
        advance s;
        let b = next s in
        loop (mk (EBin (op, a, b)) p)
    | _ -> a
  in
  loop (next s)

and parse_or s = binary s parse_and [ "||" ]
and parse_and s = binary s parse_cmp [ "&&" ]

and parse_cmp s =
  let a = parse_cons s in
  match peek s with
  | SYM (("==" | "!=" | "<" | "<=" | ">" | ">=") as op) ->
      let p = pos s in
      advance s;
      let b = parse_cons s in
      mk (EBin (op, a, b)) p
  | _ -> a

(* x :: xs, right-associative *)
and parse_cons s =
  let a = parse_add s in
  match peek s with
  | SYM "::" ->
      let p = pos s in
      advance s;
      mk (EBin ("::", a, parse_cons s)) p
  | _ -> a

and parse_add s = binary s parse_mul [ "+"; "-"; "++" ]
and parse_mul s = binary s parse_unary [ "*"; "/"; "%" ]

and parse_unary s =
  let p = pos s in
  match peek s with
  | SYM "!" -> advance s; mk (EUn ("!", parse_unary s)) p
  | SYM "-" -> advance s; mk (EUn ("-", parse_unary s)) p
  | _ -> parse_postfix s

and parse_postfix s =
  let rec loop a =
    match peek s with
    | PROJ n ->
        let p = pos s in
        advance s;
        loop (mk (EProj (a, n)) p)
    | _ -> a
  in
  loop (parse_primary s)

and parse_primary s =
  let p = pos s in
  match peek s with
  | INT n -> advance s; mk (EInt n) p
  | STRING x -> advance s; mk (EStr x) p
  | KW "true" -> advance s; mk (EBool true) p
  | KW "false" -> advance s; mk (EBool false) p
  | KW "nil" ->
      advance s;
      expect_sym s "<";
      let t = parse_type s in
      expect_sym s ">";
      mk (ENil t) p
  | IDENT "_" -> advance s; mk EWild p
  | IDENT x ->
      advance s;
      if peek s = SYM "(" then begin
        advance s;
        let args = list_until s parse_expr ")" in
        expect_sym s ")";
        mk (ECall (x, args)) p
      end
      else mk (EVar x) p
  | SYM "(" ->
      advance s;
      let es = list_until s parse_expr ")" in
      expect_sym s ")";
      (match es with [] -> mk EUnit p | [ e ] -> e | _ -> mk (ETuple es) p)
  | SYM "[" ->
      advance s;
      if peek s = SYM "]" then error p "write an empty list as nil<T>";
      let es = sep_by s parse_expr "," in
      expect_sym s "]";
      mk (EList es) p
  | t -> error p "unexpected %s in an expression" (show_token t)

let parse_head s =
  let p = pos s in
  let name = ident s in
  expect_sym s "(";
  let args = list_until s parse_expr ")" in
  expect_sym s ")";
  let args, agg =
    match List.rev args with
    | { e = ECall ("collect", [ e ]); _ } :: rest -> (List.rev rest, Some e)
    | _ -> (args, None)
  in
  { hname = name; hargs = args; hagg = agg; hpos = p }

let parse_literal s =
  let p = pos s in
  match (peek s, peek2 s) with
  | KW "not", _ -> (
      advance s;
      let e = parse_primary s in
      match e.e with
      | ECall (r, args) -> LNot (r, args, p)
      | _ -> error p "expected a relation after 'not'")
  | IDENT x, SYM "=" ->
      advance s;
      advance s;
      LBind (x, parse_expr s, p)
  | _ -> LExpr (parse_expr s)

(* Records the text from [p] to the "." that ends the declaration. *)
let end_decl s p =
  let q = pos s in
  expect_sym s ".";
  let text = s.slice p q in
  Hashtbl.replace spans (p.line, p.col) text;
  text

let rule_rest s p next h =
  let body =
    if peek s = SYM ":-" then (advance s; sep_by s parse_literal ",") else []
  in
  let text = end_decl s p in
  (* rules are reported by their head's position *)
  Hashtbl.replace spans (h.hpos.line, h.hpos.col) text;
  DRule (next, h, body)

let rec parse_decl s =
  let p = pos s in
  match peek s with
  | KW (("input" | "state" | "view" | "output") as r) ->
      advance s;
      let role =
        match r with
        | "input" -> RInput
        | "state" -> RState
        | "view" -> RView
        | _ -> ROutput
      in
      let name = ident s in
      expect_sym s "(";
      let cols =
        list_until s
          (fun s ->
            let c = ident s in
            expect_sym s ":";
            (c, parse_type s))
          ")"
      in
      expect_sym s ")";
      DRel (role, name, cols, p)
  | KW "init" ->
      advance s;
      let name = ident s in
      expect_sym s "(";
      let args = list_until s parse_expr ")" in
      expect_sym s ")";
      expect_sym s ".";
      DInit (name, args, p)
  | KW "fn" ->
      advance s;
      let name = ident s in
      expect_sym s "(";
      let params =
        list_until s
          (fun s ->
            let x = ident s in
            expect_sym s ":";
            (x, parse_type s))
          ")"
      in
      expect_sym s ")";
      expect_sym s "=";
      let body = parse_expr s in
      expect_sym s ".";
      DFn (name, params, body, p)
  | IDENT "checked" when (match peek2 s with IDENT "key" | KW "answers" -> true | _ -> false) ->
      (* an outcome allowed to stay a run-time check when the compiler cannot prove it *)
      advance s;
      DChecked (parse_decl s, p)
  | IDENT "key" when (match peek2 s with IDENT _ -> true | _ -> false) ->
      (* "key" is only a keyword at the start of a declaration *)
      advance s;
      let name = ident s in
      expect_sym s "(";
      let cols = list_until s ident ")" in
      expect_sym s ")";
      expect_sym s ".";
      DKey (name, cols, p)
  | KW "answers" ->
      advance s;
      let src = ident s in
      expect_sym s "(";
      let k = ident s in
      expect_sym s ")";
      expect s (KW "by");
      let targets =
        sep_by s
          (fun s ->
            let t = ident s in
            expect_sym s "(";
            let c = ident s in
            expect_sym s ")";
            (t, c))
          ","
      in
      expect_sym s ".";
      DAnswers (src, k, targets, p)
  | IDENT "share" when (match peek2 s with IDENT _ -> true | _ -> false) ->
      advance s;
      let name = ident s in
      ignore (end_decl s p);
      DShare (name, p)
  | IDENT "shared" when (match peek2 s with IDENT _ -> true | _ -> false) ->
      advance s;
      let name = ident s in
      expect_sym s "(";
      let cols =
        list_until s
          (fun s ->
            let c = ident s in
            expect_sym s ":";
            (c, parse_type s))
          ")"
      in
      expect_sym s ")";
      DShared (name, cols, p)
  | IDENT "serve" when peek2 s = IDENT "client" -> (
      advance s;
      advance s;
      match peek s with
      | STRING f ->
          advance s;
          ignore (end_decl s p);
          DServeClient (f, p)
      | t -> error (pos s) "expected the client program's file name (a string) but found %s" (show_token t))
  | (KW "from" | IDENT "to") as dir when peek2 s = IDENT "client" || peek2 s = IDENT "server" ->
      (* [from client m(x: int, ...)], [to server m(...)], ...: a typed message *)
      advance s;
      let peer = ident s in
      let name = ident s in
      expect_sym s "(";
      let cols =
        list_until s
          (fun s ->
            let c = ident s in
            expect_sym s ":";
            (c, parse_type s))
          ")"
      in
      expect_sym s ")";
      ignore (end_decl s p);
      DMsg (dir = KW "from", peer = "client", name, cols, p)
  | IDENT "assume" when (match peek2 s with IDENT _ -> true | _ -> false) ->
      error p
        "there is no assume: what is known about inputs is what the platform proves (ol check lists it)"
  | IDENT "always" when (match peek2 s with IDENT _ | KW "next" -> true | _ -> false) ->
      (* like "key", only a keyword at the start of a declaration *)
      advance s;
      let pnext = peek s = KW "next" in
      if pnext then advance s;
      let rel = ident s in
      expect_sym s "(";
      let args = list_until s parse_expr ")" in
      expect_sym s ")";
      expect_sym s "=>";
      let rhs = parse_expr s in
      let text = end_decl s p in
      DProp { pnext; prel = rel; pargs = args; prhs = rhs; ppos = p; ptext = text }
  | KW "next" ->
      advance s;
      rule_rest s p true (parse_head s)
  | IDENT _ -> rule_rest s p false (parse_head s)
  | t -> error p "expected a declaration or a rule but found %s" (show_token t)

let parse_program (src : string) : decl list =
  let starts =
    let l = ref [ 0 ] in
    String.iteri (fun i c -> if c = '\n' then l := (i + 1) :: !l) src;
    Array.of_list (List.rev !l)
  in
  let off (p : pos) = starts.(p.line - 1) + p.col - 1 in
  (* The text between two token positions, the second token included, with
     runs of white space (line breaks, indentation) shown as one space. *)
  let slice a b =
    let raw = String.sub src (off a) (off b - off a + 1) in
    let buf = Buffer.create (String.length raw) in
    let space = ref false in
    String.iter
      (fun c ->
        if c = ' ' || c = '\n' || c = '\r' || c = '\t' then space := true
        else begin
          if !space && Buffer.length buf > 0 then Buffer.add_char buf ' ';
          space := false;
          Buffer.add_char buf c
        end)
      raw;
    Buffer.contents buf
  in
  let s = { toks = Lexer.tokenize src; i = 0; slice } in
  let rec loop acc = if peek s = EOF then List.rev acc else loop (parse_decl s :: acc) in
  loop []
