(* Recursive-descent parser for .ol programs. *)

open Ast
open Lexer

type st = { toks : (token * pos) array; mutable i : int; mutable expanded : int;
            frames : (string * Stack_frame.frame) list; slice : pos -> pos -> string }

let charge s p n =
  if n > 65536 - s.expanded then error p "exceeds the 65536-token source expansion budget";
  s.expanded <- s.expanded + n

let find_frame s p name = match List.assoc_opt name s.frames with
  | Some frame -> frame | None -> error p "no scratch array named %s in this scope" name

let peek s = fst s.toks.(s.i)
let peek2 s = if s.i + 1 < Array.length s.toks then fst s.toks.(s.i + 1) else EOF
let peek_at s k = if s.i + k < Array.length s.toks then fst s.toks.(s.i + k) else EOF
let pos s = snd s.toks.(s.i)
let advance s = s.i <- s.i + 1

let expect s t =
  if peek s = t then advance s
  else error (pos s) "expected %s but found %s" (show_token t) (show_token (peek s))

let expect_sym s x = expect s (SYM x)

(* The "." that ends a rule, fn, init, key or property. *)
let expect_dot s what =
  if peek s = SYM "." then advance s
  else
    error (pos s) "expected . to end the %s, but found %s (rules, fn, init, key, answers and always end with .)"
      what (show_token (peek s))

(* Contextual keywords: valid as identifiers in column names, record fields,
   form fields, fn parameters, bindings, and variables where unambiguous. *)
let soft_kw = function
  | "from" | "by" | "match" | "state" | "input" | "output" | "view" | "init"
  | "next" | "answers" | "fold" | "foldl" | "with" | "enum" -> true
  | _ -> false

(* Keywords that never begin an expression on their own, so they are always
   unambiguous as variables / function names inside expressions. *)
let soft_expr_kw = function
  | "from" | "by" | "state" | "input" | "output" | "view" | "init"
  | "next" | "answers" | "enum" -> true
  | _ -> false

let is_name_tok = function
  | IDENT _ -> true
  | KW x -> soft_kw x
  | _ -> false

let ident s =
  match peek s with
  | IDENT x -> advance s; x
  | KW x when soft_kw x -> advance s; Lexer.intern x
  | t -> error (pos s) "expected a name but found %s" (show_token t)

(* True when `match` / `fold` / `foldl` / `with` is followed by a delimiter or
   operator, meaning it is being used as an ordinary variable name rather than
   starting a match/fold expression. *)
let kw_as_var_follow s =
  match peek2 s with
  | SYM ("," | ")" | "]" | "." | "==" | "!=" | "+" | "-" | "*" | "/" | "%" | "++"
         | "<" | "<=" | ">" | ">=" | "&&" | "||" | "::" | ":" | ";" | "}")
  | KW ("then" | "else" | "in" | "from" | "with" | "by")
  | PROJ _ | FIELD _ | EOF -> true
  | _ -> false

(* A column or parameter's name, up to its type: [name:]. *)
let typed_name s what =
  let x = ident s in
  (match peek s with
   | SYM ":" -> advance s
   | SYM ("," | ")") -> error (pos s) "the %s %s needs a type, like %s: int or %s: str" what x x x
   | t -> error (pos s) "expected : and a type after %s but found %s" x (show_token t));
  x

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

(* at "(", the parts that follow are named ("(id: ..."): a record *)
let named_parts s =
  s.i + 2 < Array.length s.toks
  && is_name_tok (fst s.toks.(s.i + 1)) && fst s.toks.(s.i + 2) = SYM ":"

let record_type p fs =
  List.iteri
    (fun i (f, _) ->
      if List.mem_assoc f (List.filteri (fun j _ -> j < i) fs) then error p "the record names %s twice" f)
    fs;
  TyRec fs

(* [type name = T.]: names for types, each from its declaration to the end
   of its file *)
let aliases : (string, sty) Hashtbl.t = Hashtbl.create 8

(* Active type parameter names while parsing a generic [fn f<T, U>(...)]. *)
let active_tparams : string list ref = ref []

(* [ok<T>(], [err<T>(]: a result constructor, not a comparison ok < x *)
let rec result_ctor s =
  let save = s.i in
  let r =
    try
      advance s;
      advance s;
      ignore (parse_type s);
      peek s = SYM ">" && peek2 s = SYM "("
    with Error _ -> false
  in
  s.i <- save;
  r

and parse_type s =
  let p = pos s in
  match peek s with
  | IDENT "int" -> advance s; TyInt
  | IDENT "str" -> advance s; TyStr
  | IDENT "bool" -> advance s; TyBool
  | IDENT "unit" -> advance s; TyUnit
  | IDENT "html" -> advance s; TyHtml
  | IDENT "list" ->
      advance s;
      expect_sym s "<";
      let t = parse_type s in
      expect_sym s ">";
      TyList t
  | IDENT "option" ->
      advance s;
      expect_sym s "<";
      let t = parse_type s in
      expect_sym s ">";
      TyOpt t
  | IDENT "result" when peek2 s = SYM "<" ->
      advance s;
      expect_sym s "<";
      let a = parse_type s in
      expect_sym s ",";
      let b = parse_type s in
      expect_sym s ">";
      TyResult (a, b)
  | SYM "(" when not (named_parts s) ->
      advance s;
      let ts = list_until s parse_type ")" in
      expect_sym s ")";
      nest ts
  | SYM "(" ->
      (* (id: int, title: str): a record *)
      advance s;
      let fs =
        list_until s
          (fun s ->
            let f = ident s in
            expect_sym s ":";
            (f, parse_type s))
          ")"
      in
      expect_sym s ")";
      record_type p fs
  | IDENT n -> (
      advance s;
      if List.mem n !active_tparams then TyVar n
      else match Hashtbl.find_opt aliases n with Some t -> t | None -> TyEnum n)
  | t -> error p "expected a type but found %s" (show_token t)

let mk e pos = { e; pos }

(* Pack literals before elaboration, including in properties and inside modules.
   The resulting byte expression is shared by the reference and Wasm paths. *)
let literal_table p args =
  match args with
  | [{ e = EList values; pos = table_pos }; index] ->
      let literal v = match v.e with
        | EInt n -> n
        | _ -> error v.pos "a u8_at table needs literal integers from 0 to 255" in
      (match Oc_core.pack_bytes (List.map literal values) with
       | Some bytes -> mk (ECall ("byte", [mk (EStr bytes) table_pos; index])) p
       | None -> error table_pos "a u8_at table entry is outside 0 to 255")
  | [{ e = ENil TyInt; pos = table_pos }; index] ->
      mk (ECall ("byte", [mk (EStr "") table_pos; index])) p
  | _ -> error p "u8_at expects a literal byte array and an integer index"

(* Small, statically bounded loops keep a single continuation per iteration.
   Binding the initial value outside the template evaluates it exactly once. *)
let bounded_iter s start p args =
  match args with
  | [{ e = EInt limit; pos = lp }; seed; { e = EVar name; pos = np }; done_; next] ->
      if Z.sign limit <= 0 || Z.gt limit (Z.of_int 64) then
        error lp "bounded_iter needs a literal limit between 1 and 64";
      (* Include expansions already counted inside these arguments. The parser
         shares subtrees, but elaboration visits each of their occurrences. *)
      let size = s.i + s.expanded - start in
      let count = Z.to_int limit in
      if size > (65536 - s.expanded) / count then
        error lp "bounded_iter exceeds the 65536-token source expansion budget";
      s.expanded <- s.expanded + count * size;
      let acc = mk (EVar name) np in
      let test rest = mk (EIf (done_, acc, rest)) done_.pos in
      let advance rest = mk (ELet (name, next, rest)) next.pos in
      mk (ELet (name, seed, Oc_core.iter_template count acc test advance)) p
  | _ -> error p "expected bounded_iter(limit, initial, accumulator_name, done, next)"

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
  | KW "match" when not (kw_as_var_follow s) ->
      (* match e with none => a | some(x) => b   (either case first), and by
         cases: Toggle => a | Rect(w, h) => b | ok(x) => c | _ => d *)
      advance s;
      let e = parse_expr s in
      expect s (KW "with");
      let case () =
        let q = pos s in
        let name =
          match peek s with
          | KW "none" -> advance s; "none"
          | IDENT x -> advance s; x
          | t -> error q "expected a case (a name, Name(x, ...), none, some(x), ok(x), err(e) or _) but found %s" (show_token t)
        in
        let vars =
          if peek s = SYM "(" then begin
            advance s;
            let vs = list_until s ident ")" in
            expect_sym s ")";
            vs
          end
          else []
        in
        expect_sym s "=>";
        (name, vars, parse_expr s, q)
      in
      let rec cases acc = if peek s = SYM "|" then (advance s; cases (case () :: acc)) else List.rev acc in
      let cs = cases [ case () ] in
      (match cs with
       | [ ("none", [], a, _); ("some", [ x ], b, _) ] | [ ("some", [ x ], b, _); ("none", [], a, _) ] ->
           mk (EMatch (e, a, x, b)) p
       | _ -> mk (EMatchCases (e, cs)) p)
  | (KW "fold" | KW "foldl") as kw when not (kw_as_var_follow s) ->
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
      mk (if kw = KW "foldl" then EFoldl (l, i, x, acc, b) else EFold (l, i, x, acc, b)) p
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
  (* not fact(...), not (a(x), b(x)): only in rule bodies, where facts combine
     with &&, || and parentheses (Elab.expand_formulas) *)
  | KW "not" -> advance s; mk (EUn ("not", parse_unary s)) p
  | SYM "-" -> advance s; mk (EUn ("-", parse_unary s)) p
  (* Allow if / let / fold / foldl / match directly inside larger expressions
     without requiring outer parentheses (e.g. "a" ++ if c then "x" else "y"). *)
  | KW ("if" | "let") -> parse_expr s
  | KW ("fold" | "foldl" | "match") when not (kw_as_var_follow s) -> parse_expr s
  | _ -> parse_postfix s

and parse_postfix s =
  let rec loop a =
    match peek s with
    | PROJ n ->
        let p = pos s in
        advance s;
        loop (mk (EProj (a, n)) p)
    | FIELD f ->
        let p = pos s in
        advance s;
        loop (mk (EField (a, f)) p)
    | KW "with"
      when s.i + 1 < Array.length s.toks
           && fst s.toks.(s.i + 1) = SYM "("
           && (s.i <- s.i + 1;
               let named = named_parts s in
               s.i <- s.i - 1;
               named) ->
        (* r with (title: "y"): a record with some of its fields changed *)
        let p = pos s in
        advance s;
        advance s;
        let fs =
          sep_by s
            (fun s ->
              let f = ident s in
              expect_sym s ":";
              (f, parse_expr s))
            ","
        in
        expect_sym s ")";
        ignore (record_type p (List.map (fun (f, _) -> (f, TyUnit)) fs));
        loop (mk (EWith (a, fs)) p)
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
      if peek s <> SYM "<" then
        error (pos s) "write an empty list with its element type, like nil<str> or nil<(int, str)>";
      expect_sym s "<";
      let t = parse_type s in
      expect_sym s ">";
      mk (ENil t) p
  | KW "none" ->
      advance s;
      if peek s = SYM "<" then begin
        expect_sym s "<";
        let t = parse_type s in
        expect_sym s ">";
        mk (ENone t) p
      end
      else mk ENoneInfer p
  | IDENT (("ok" | "err") as k) when peek2 s = SYM "<" && result_ctor s ->
      (* ok<E>(x), err<T>(e): the other side's type is written, as for none<T> *)
      advance s;
      expect_sym s "<";
      let t = parse_type s in
      expect_sym s ">";
      expect_sym s "(";
      let a = parse_expr s in
      expect_sym s ")";
      mk (if k = "ok" then EOk (t, a) else EErr (t, a)) p
  | SYM "(" when named_parts s ->
      (* (id: 1, title: "x"): a record *)
      advance s;
      let fs =
        list_until s
          (fun s ->
            let f = ident s in
            expect_sym s ":";
            (f, parse_expr s))
          ")"
      in
      expect_sym s ")";
      ignore (record_type p (List.map (fun (f, _) -> (f, TyUnit)) fs));
      mk (ERecord fs) p
  | IDENT "stack" when (match peek2 s with IDENT _ -> peek_at s 2 = SYM "[" | _ -> false) -> parse_stack s p
  | IDENT x when peek2 s = SYM "[" ->
      let f = find_frame s p x in
      advance s; advance s;
      let index = parse_expr s in expect_sym s "]";
      charge s p (if Stack_frame.subscript index = None then 6 * f.capacity + 3 else 1);
      Stack_frame.get p f index
  | IDENT "_" -> advance s; mk EWild p
  | IDENT x
    when (match peek2 s with FIELD _ -> true | _ -> false)
         && s.i + 2 < Array.length s.toks
         && fst s.toks.(s.i + 2) = SYM "(" -> (
      (* [login.allowed(rid, k)]: a relation or function of a module instance *)
      advance s;
      match peek s with
      | FIELD f ->
          advance s;
          advance s;
          let args = list_until s parse_arg ")" in
          expect_sym s ")";
          mk (ECall (x ^ "." ^ f, args)) p
      | _ -> assert false)
  | IDENT x ->
      advance s;
      if peek s = SYM "(" then begin
        let start = s.i + s.expanded in
        advance s;
        let args = list_until s parse_arg ")" in
        expect_sym s ")";
        match x with
        | "u8_at" -> literal_table p args
        | "bounded_iter" -> bounded_iter s start p args
        | _ -> mk (ECall (x, args)) p
      end
      else mk (EVar x) p
  | KW x when soft_expr_kw x ->
      let x = Lexer.intern x in
      advance s;
      if peek s = SYM "(" then begin
        advance s;
        let args = list_until s parse_arg ")" in
        expect_sym s ")";
        mk (ECall (x, args)) p
      end
      else mk (EVar x) p
  | KW (("match" | "fold" | "foldl" | "with") as x) when kw_as_var_follow s ->
      advance s;
      mk (EVar (Lexer.intern x)) p
  | SYM "(" ->
      advance s;
      let es = list_until s parse_expr ")" in
      expect_sym s ")";
      (match es with [] -> mk EUnit p | [ e ] -> e | _ -> mk (ETuple es) p)
  | SYM "[" ->
      advance s;
      if peek s = SYM "]" then (advance s; mk (EList []) p)
      else begin
        let es = sep_by s parse_expr "," in
        expect_sym s "]";
        mk (EList es) p
      end
  | KW "not" -> error p "not is for rule bodies (not fact(...)); in an expression write !(condition)"
  | t -> error p "unexpected %s in an expression" (show_token t)

(* an argument of a call: an expression, [col: e] (the column [col] of a relation) or
   [..] (its other columns); Elab.resolve_named puts them in place *)
(* Only array subscripts see the scratch namespace. Scalar statements use
   private bindings; aliases scope each source expression to its own block,
   even when a counted loop has been expanded around its continuation. *)
and parse_stack s p =
  advance s;
  let name = ident s in
  if name = "return" then error p "return cannot be the name of a scratch array";
  expect_sym s "[";
  let literal s what = match peek s with
    | INT n when Z.sign n > 0 && Z.leq n (Z.of_int 64) -> advance s; Z.to_int n
    | _ -> error (pos s) "%s needs a literal bound from 1 through 64" what in
  let capacity = literal s "stack" in
  expect_sym s "]"; expect_sym s "{";
  let f = Stack_frame.frame p capacity in
  let scope = { s with frames = (name, f) :: s.frames } in
  let start = scope.i + scope.expanded in
  let scoped env e =
    match e.e with
    | EInt _ | EStr _ | EBool _ | EUnit | EUn ("-", {e = EInt _; _}) -> e
    | EVar x -> (match List.assoc_opt x env with Some slot -> Stack_frame.var e.pos slot | None -> e)
    | ECall (tag, [i]) when Stack_frame.subscript i <> None &&
        List.exists (fun (_, f) -> f.Stack_frame.read = tag) scope.frames -> e
    | _ ->
        charge scope e.pos (3 * List.length env);
        List.fold_right (fun (x, slot) tail -> Stack_frame.bind e.pos x (Stack_frame.var e.pos slot) tail) env e in
  let expr env = scoped env (parse_expr scope) in
  let rec statements top env acc =
    let q = pos scope in
    let next stmt = statements top env (stmt :: acc) in
    match peek scope, peek2 scope with
    | SYM "}", _ when not top -> advance scope; List.rev acc, None
    | IDENT "return", _ ->
        if not top then error q "use 'if condition return value.' inside a stack loop";
        advance scope; let result = expr env in
        expect_sym scope "."; expect_sym scope "}"; List.rev acc, Some result
    | KW "if", _ ->
        advance scope; let guard = expr env in expect scope (IDENT "return");
        let value = expr env in expect_sym scope "."; next (Stack_frame.Return_if (q, guard, value))
    | KW "let", _ ->
        advance scope; let x = ident scope in expect_sym scope "=";
        let value = expr env in expect_sym scope ".";
        let slot = Stack_frame.private_name q "let" in
        statements top ((x,slot) :: List.remove_assoc x env) (Stack_frame.Local (q, slot, value) :: acc)
    | IDENT "for", IDENT _ ->
        advance scope; let x = ident scope in expect scope (KW "in");
        let n = literal scope "stack for" in expect_sym scope "{";
        let before = scope.i + scope.expanded in
        let counter = Stack_frame.private_name q "counter" in
        let body, _ = statements false ((x,counter) :: List.remove_assoc x env) [] in
        let size = 3 + scope.i + scope.expanded - before in
        charge scope q (n * size);
        next (Stack_frame.For (q, counter, n, body))
    | IDENT a, SYM "[" ->
        let frame = find_frame scope q a in
        advance scope; advance scope;
        let raw_index = parse_expr scope in
        let affine = Stack_frame.counter_subscript env raw_index in
        let index = scoped env raw_index in expect_sym scope "]"; expect_sym scope "=";
        let value = expr env in expect_sym scope ".";
        charge scope q (8 + (if Stack_frame.subscript index = None then 8 * frame.capacity else 1));
        next (Stack_frame.Put (q, frame, index, affine, value))
    | _ -> error q "expected a scratch assignment, let, for, conditional return or final return"
  in
  let stmts, result = statements true [] [] in
  charge scope p (3 * capacity);
  if scope.i + scope.expanded - start > 4096 then error p "stack block exceeds the 4096-token expansion limit";
  s.i <- scope.i; s.expanded <- scope.expanded;
  Stack_frame.block p f stmts (Option.get result)

and parse_arg s =
  let p = pos s in
  match (peek s, peek_at s 1) with
  | IDENT x, SYM ":" ->
      advance s;
      advance s;
      mk (ENamed (x, parse_expr s)) p
  | KW x, SYM ":" when soft_kw x ->
      advance s;
      advance s;
      mk (ENamed (Lexer.intern x, parse_expr s)) p
  | SYM ".", SYM "." ->
      let q = snd s.toks.(s.i + 1) in
      if q.line <> p.line || q.col <> p.col + 1 then error p "write the other columns as .. (two dots together)";
      advance s;
      advance s;
      mk ERest p
  | _ -> parse_expr s

let parse_head s =
  let p = pos s in
  let name = ident s in
  expect_sym s "(";
  let args = list_until s parse_arg ")" in
  expect_sym s ")";
  let agg_of (a : expr) =
    match a.e with
    | ECall ("collect", [ e ]) -> Some e
    (* collect0(e), count0(), sum0(e): total empty-default aggregates;
       count(), sum(e), min(e), max(e): aggregates over the body's solutions,
       marked with a name no program can write (Elab.expand_aggregates) *)
    | ECall ((("count" | "count0") as k), ([] as es))
    | ECall ((("sum" | "sum0" | "min" | "max" | "collect0") as k), ([ _ ] as es)) ->
        Some { a with e = ECall ("%" ^ k, es) }
    | _ -> None
  in
  let args, agg =
    match List.rev args with
    | a :: rest -> (
        match a.e with
        | ENamed (f, b) -> (
            (* [n: count()]: the aggregate, named; Elab.resolve_named checks the name *)
            match agg_of b with Some g -> (List.rev rest, Some { a with e = ENamed (f, g) }) | None -> (args, None))
        | _ -> ( match agg_of a with Some g -> (List.rev rest, Some g) | None -> (args, None)))
    | [] -> (args, None)
  in
  { hname = name; hargs = args; hagg = agg; hpos = p }

(* at "(": a list of names, ")" and "in" follow ([(k, x) in e]) *)
let names_in s =
  let tok k = if s.i + k < Array.length s.toks then Some (fst s.toks.(s.i + k)) else None in
  let rec go k =
    match tok k with
    | Some t when is_name_tok t -> (
        match tok (k + 1) with
        | Some (SYM ",") -> go (k + 2)
        | Some (SYM ")") -> tok (k + 2) = Some (KW "in")
        | _ -> false)
    | _ -> false
  in
  go 1

(* At `some(` / `ok(` / `err(`: check whether `(x) =` or `((a, b, ...)) =` follows *)
let unwrap_pat s =
  let tok k = if s.i + k < Array.length s.toks then Some (fst s.toks.(s.i + k)) else None in
  match tok 2 with
  | Some t when is_name_tok t && tok 3 = Some (SYM ")") && tok 4 = Some (SYM "=") -> true
  | Some (SYM "(") ->
      let rec go k =
        match tok k with
        | Some t when is_name_tok t -> (
            match tok (k + 1) with
            | Some (SYM ",") -> go (k + 2)
            | Some (SYM ")") -> tok (k + 2) = Some (SYM ")") && tok (k + 3) = Some (SYM "=")
            | _ -> false)
        | _ -> false
      in
      go 3
  | _ -> false

let parse_unwrap_vars s =
  advance s;
  advance s;
  let xs =
    if peek s = SYM "(" then begin
      advance s;
      let vs = sep_by s ident "," in
      expect_sym s ")";
      vs
    end
    else [ ident s ]
  in
  expect_sym s ")";
  expect_sym s "=";
  xs

let parse_literal s =
  let p = pos s in
  match (peek s, peek2 s) with
  | KW "not", _ -> (
      (* not fact(...) on its own, or not as part of a formula over facts,
         like not a(x) || b(x) or not (a(x), b(x)) (Elab.expand_formulas) *)
      let e = parse_expr s in
      match e.e with
      | EUn ("not", { e = ECall (r, args); _ }) -> LNot (r, args, p)
      | _ -> LExpr e)
  | IDENT x, SYM "=" ->
      advance s;
      advance s;
      LBind (x, parse_expr s, p)
  | KW x, SYM "=" when soft_kw x ->
      advance s;
      advance s;
      LBind (Lexer.intern x, parse_expr s, p)
  | IDENT "some", SYM "(" when unwrap_pat s ->
      let xs = parse_unwrap_vars s in
      LSome (xs, parse_expr s, p)
  | IDENT "ok", SYM "(" when unwrap_pat s ->
      let xs = parse_unwrap_vars s in
      LOk (xs, parse_expr s, p)
  | IDENT "err", SYM "(" when unwrap_pat s ->
      let xs = parse_unwrap_vars s in
      LErr (xs, parse_expr s, p)
  | IDENT x, KW "in" ->
      (* x in e: one solution per element of the list e *)
      advance s;
      advance s;
      LIn ([ x ], parse_expr s, p)
  | KW x, KW "in" when soft_kw x ->
      advance s;
      advance s;
      LIn ([ Lexer.intern x ], parse_expr s, p)
  | SYM "(", t when is_name_tok t && names_in s ->
      (* (k, x) in e: the parts of each element *)
      advance s;
      let xs = sep_by s ident "," in
      expect_sym s ")";
      expect s (KW "in");
      LIn (xs, parse_expr s, p)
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
  let dot = pos s in
  if peek s <> SYM "." then
    error (pos s) "expected . to end the rule, but found %s (a rule is head :- literal, literal, ... .)"
      (show_token (peek s));
  let text = end_decl s p in
  (* rules are reported by their head's position *)
  Hashtbl.replace spans (h.hpos.line, h.hpos.col) text;
  Hashtbl.replace rule_ends (h.hpos.line, h.hpos.col) (dot, body <> []);
  DRule (next, h, body)

(* declarations a declaration brings along (a port's [DPort], a block's rules) *)
let extra : decl list ref = ref []

(* the views of route blocks named after their routes, in this program *)
let route_names : (string, unit) Hashtbl.t = Hashtbl.create 8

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
            let c = typed_name s "column" in
            (c, parse_type s))
          ")"
      in
      expect_sym s ")";
      (* a port: [input r(...) from media], [output r(...) to media] *)
      let port_name t = match t with IDENT x when x <> "client" && x <> "server" && x <> "net" -> Some x | _ -> None in
      (match (peek s, port_name (peek2 s)) with
       | KW "from", Some "stored" ->
           (* [input old_todo(...) from stored todo]: a stored table, read in its
              old shape when the database is migrated *)
           advance s;
           advance s;
           let table = ident s in
           if role <> RInput then error p "only an input reads a stored table";
           extra := DStored (name, table, p) :: !extra
       | KW "from", Some port | IDENT "to", Some port ->
           let incoming = peek s = KW "from" in
           advance s;
           advance s;
           extra := DPort (name, incoming, port, p) :: !extra
       | _ -> ());
      if peek s = SYM "." then advance s;  (* optional, like the other declarations' *)
      (* state note(...) { key id. keep. ... }: what is true of the relation, next to its columns *)
      if peek s = SYM "{" then extra := relation_block s name (List.map fst cols) @ !extra;
      DRel (role, name, cols, p)
  | IDENT "widget" when (match peek2 s with STRING _ -> true | _ -> false) -> (
      advance s;
      match peek s with
      | STRING f ->
          advance s;
          ignore (end_decl s p);
          DWidget (f, p)
      | _ -> assert false)
  | IDENT "extern" when (match peek2 s with IDENT _ -> true | _ -> false) -> (
      advance s;
      let name = ident s in
      expect_sym s "=";
      match peek s with
      | STRING cmd ->
          advance s;
          ignore (end_decl s p);
          DExtern (name, cmd, p)
      | t -> error (pos s) "expected the handler's command (a string) but found %s" (show_token t))
  | KW "init" ->
      advance s;
      let name = ident s in
      expect_sym s "(";
      let args = list_until s parse_arg ")" in
      expect_sym s ")";
      expect_dot s "init";
      DInit (name, args, p)
  | IDENT "type" when (match (peek_at s 1, peek_at s 2) with IDENT _, SYM "=" -> true | _ -> false) ->
      (* type point = (x: int, y: int). *)
      advance s;
      let name = ident s in
      expect_sym s "=";
      let t = parse_type s in
      expect_sym s ".";
      if Hashtbl.mem aliases name then error p "the type %s is named twice" name;
      (* the types it names are written out in it: not without end *)
      let parts = ref 0 in
      let rec count t =
        incr parts;
        if !parts > 10_000 then error p "the type %s has more than 10000 parts with the types it names written out" name;
        match t with
        | TyList t | TyOpt t -> count t
        | TyPair (a, b) | TyResult (a, b) -> count a; count b
        | TyRec fs -> List.iter (fun (_, t) -> count t) fs
        | _ -> ()
      in
      count t;
      Hashtbl.replace aliases name t;
      DType (name, t, p)
  | KW "enum" ->
      (* enum action = Toggle | Delete | Clear.
         enum shape = Circle(r: int) | Rect(w: int, h: int) | Empty.  (cases with values) *)
      advance s;
      let name = ident s in
      expect_sym s "=";
      let rec ctors acc =
        let q = pos s in
        let c = ident s in
        if not (c.[0] >= 'A' && c.[0] <= 'Z') then
          error q "the cases of an enum start with a capital letter (%s), so they never look like variables"
            (String.capitalize_ascii c);
        let fields =
          if peek s = SYM "(" then begin
            advance s;
            let fs =
              list_until s
                (fun s ->
                  let f = ident s in
                  expect_sym s ":";
                  (f, parse_type s))
                ")"
            in
            expect_sym s ")";
            if fs = [] then error q "%s() has no values: write it %s" c c;
            fs
          end
          else []
        in
        if peek s = SYM "|" then (advance s; ctors ((c, fields) :: acc)) else List.rev ((c, fields) :: acc)
      in
      let cs = ctors [] in
      expect_sym s ".";
      if List.for_all (fun (_, fs) -> fs = []) cs then DEnum (name, List.map fst cs, p) else DUnion (name, cs, p)
  | IDENT (("newtype" | "refine") as k) when (match peek2 s with IDENT _ -> true | _ -> false) ->
      (* newtype UserId = int.   refine Title = str where len(value) > 0 && len(value) <= 200. *)
      advance s;
      let q = pos s in
      let name = ident s in
      if not (name.[0] >= 'A' && name.[0] <= 'Z') then
        error q "a %s's name starts with a capital letter (%s), like a type of its own" k (String.capitalize_ascii name);
      expect_sym s "=";
      let base = parse_type s in
      let pred =
        if k = "refine" then begin
          (match peek s with IDENT "where" -> advance s | t -> error (pos s) "expected where (the condition its values meet) but found %s" (show_token t));
          Some (parse_expr s)
        end
        else None
      in
      expect_sym s ".";
      DNominal (name, base, pred, p)
  | KW "fn" ->
      advance s;
      let name = ident s in
      let tparams =
        if peek s = SYM "<" then begin
          advance s;
          let ts = sep_by s ident "," in
          expect_sym s ">";
          List.iteri
            (fun i t ->
              if List.mem t (List.filteri (fun j _ -> j < i) ts) then
                error p "fn %s names type parameter %s twice" name t)
            ts;
          ts
        end
        else []
      in
      let saved_tp = !active_tparams in
      active_tparams := tparams;
      Fun.protect ~finally:(fun () -> active_tparams := saved_tp) (fun () ->
          expect_sym s "(";
          let params =
            list_until s
              (fun s ->
                let x = typed_name s "parameter" in
                (x, parse_type s))
              ")"
          in
          expect_sym s ")";
          expect_sym s "=";
          let body = parse_expr s in
          expect_dot s "fn";
          DFn (name, tparams, params, body, p))
  | IDENT "checked" when (match peek2 s with IDENT "key" | IDENT "always" | KW "answers" -> true | _ -> false) ->
      (* an outcome allowed to stay a run-time check when the compiler cannot prove it *)
      advance s;
      DChecked (parse_decl s, p)
  | IDENT "checked" when (match peek2 s with IDENT _ -> true | _ -> false) ->
      advance s;
      let rel = ident s in
      expect_sym s "(";
      let args = list_until s parse_arg ")" in
      expect_sym s ")";
      expect_sym s "=>";
      let rhs = parse_expr s in
      let text = end_decl s p in
      DChecked (DProp { pnext = false; prel = rel; pargs = args; prhs = rhs; ppos = p; ptext = text }, p)
  | IDENT "key" when (match peek2 s with IDENT _ -> true | _ -> false) ->
      (* "key" is only a keyword at the start of a declaration *)
      advance s;
      let name = ident s in
      expect_sym s "(";
      let cols = list_until s ident ")" in
      expect_sym s ")";
      expect_dot s "key";
      DKey (name, cols, p)
  | IDENT "limit" when (match peek2 s with IDENT _ -> true | _ -> false) ->
      (* like "key", only a keyword at the start of a declaration *)
      advance s;
      let name = ident s in
      let n = match peek s with
        | INT k when Z.sign k >= 0 && Z.fits_int k -> advance s; Z.to_int k
        | t -> error (pos s) "a limit is a nonnegative machine-sized number of facts, not %s" (show_token t) in
      expect_sym s ".";
      DLimit (name, n, p)
  | KW "answers" ->
      advance s;
      let src = ident s in
      expect_sym s "(";
      let k = ident s in
      expect_sym s ")";
      expect s (KW "by");
      (* the targets are alternatives: by response(rid) || redirect(rid). A
         comma between them, the older spelling, still works but reads as
         "and" next to rule bodies, so it is a warning. *)
      let target s =
        let t = ident s in
        expect_sym s "(";
        let c = ident s in
        expect_sym s ")";
        (t, c)
      in
      let rec targets acc =
        match peek s with
        | SYM "||" -> advance s; targets (target s :: acc)
        | SYM "," ->
            warn (pos s) "write the targets of answers with || between them (by a(rid) || b(rid)): a comma reads as \"and\"";
            advance s;
            targets (target s :: acc)
        | _ -> List.rev acc
      in
      let targets = targets [ target s ] in
      if peek s = KW "else" then begin
        advance s;
        let d = parse_head s in
        if d.hagg <> None then error d.hpos "the default answer is one fact, without collect";
        expect_dot s "answers";
        DAnswersElse (src, k, targets, d, p)
      end
      else begin
        expect_dot s "answers";
        DAnswers (src, k, targets, p)
      end
  | IDENT "promise" when (match peek2 s with IDENT _ -> true | _ -> false) ->
      (* promise created(rid) => next todo(rid).: every created fact of a tick has a
         todo fact with its rid in the next state (checked on every tick) *)
      advance s;
      let src = ident s in
      expect_sym s "(";
      let k = ident s in
      expect_sym s ")";
      expect_sym s "=>";
      expect s (KW "next");
      let t = ident s in
      expect_sym s "(";
      let c = ident s in
      expect_sym s ")";
      expect_sym s ".";
      DChecked (DAnswers (src, k, [ (t, c) ], p), p)
  | IDENT "route" when (match peek2 s with IDENT _ -> true | _ -> false) ->
      (* route POST "/toggle/{id: TodoId}" form(note: str) => toggle. *)
      advance s;
      let meth = ident s in
      let q = pos s in
      let path = match peek s with STRING x -> advance s; x | t -> error q "expected the route's path, a string, but found %s" (show_token t) in
      if String.length path = 0 || path.[0] <> '/' then error q "a route's path starts with /";
      let segs =
        List.filter (( <> ) "") (String.split_on_char '/' path)
        |> List.map (fun seg ->
               let n = String.length seg in
               if n >= 2 && seg.[0] = '{' && seg.[n - 1] = '}' then begin
                 match String.index_opt seg ':' with
                 | Some i ->
                     let name = String.trim (String.sub seg 1 (i - 1)) in
                     let ty = String.trim (String.sub seg (i + 1) (n - i - 2)) in
                     let sty =
                       try parse_type { toks = Lexer.tokenize ty; i = 0; expanded = 0; frames = []; slice = (fun _ _ -> "") }
                       with Error _ -> error q "%s is not a type" ty
                     in
                     RParam (name, sty)
                 | None -> error q "a path value is written {name: type}"
               end
               else if String.contains seg '{' || String.contains seg '}' then error q "a path segment is all text or one {name: type}"
               else RLit seg)
      in
      let form =
        match peek s with
        | IDENT "form" when peek2 s = SYM "(" ->
            advance s;
            expect_sym s "(";
            let fs =
              list_until s
                (fun s ->
                  let f = ident s in
                  expect_sym s ":";
                  (f, parse_type s))
                ")"
            in
            expect_sym s ")";
            fs
        | _ -> []
      in
      (match peek s with
       | SYM "=>" ->
           advance s;
           let name = ident s in
           expect_sym s ".";
           DRoute (meth, segs, form, name, p)
       | IDENT "as" when (match peek2 s with IDENT _ -> true | _ -> false) ->
           advance s;
           let name = ident s in
           route_block s p meth path segs form name
       | SYM "{" -> route_block s p meth path segs form (route_name meth segs)
       | t -> error (pos s) "expected => NAME. or a block { ... } after the route, but found %s" (show_token t))
  | IDENT "foreign" when (match peek2 s with IDENT _ -> true | _ -> false) ->
      (* foreign tag(id) references todo(id).: every tag fact of the next state
         has a todo fact with its id; an answers outcome on the next state,
         checked on every tick (Elab: the static checker reads a state source
         in the tick, not the next state) *)
      advance s;
      let src = ident s in
      expect_sym s "(";
      let k = ident s in
      expect_sym s ")";
      (match peek s with IDENT "references" -> advance s | t -> error (pos s) "expected references but found %s" (show_token t));
      let t = ident s in
      expect_sym s "(";
      let c = ident s in
      expect_sym s ")";
      expect_sym s ".";
      DChecked (DAnswers (src, k, [ (t, c) ], p), p)
  | IDENT "share" when (match peek2 s with IDENT _ -> true | _ -> false) ->
      advance s;
      let name = ident s in
      let scope =
        if peek s = IDENT "to" then begin
          advance s;
          let viewer = ident s in
          expect s (KW "by");
          Some (viewer, ident s)
        end
        else None
      in
      ignore (end_decl s p);
      DShare (name, scope, p)
  | IDENT "partition" when (match peek2 s with IDENT _ -> true | _ -> false) ->
      (* like "share", only a keyword at the start of a declaration *)
      advance s;
      let names = sep_by s (fun s -> let q = pos s in let n = ident s in (n, q)) "," in
      expect s (KW "by");
      let col = ident s in
      ignore (end_decl s p);
      DPartition (names, col, p)
  | IDENT "shared" when (match peek2 s with IDENT _ -> true | KW k -> soft_kw k | _ -> false) ->
      advance s;
      let name = ident s in
      expect_sym s "(";
      let cols =
        list_until s
          (fun s ->
            let c = typed_name s "column" in
            (c, parse_type s))
          ")"
      in
      expect_sym s ")";
      if peek s = SYM "{" then extra := relation_block s name (List.map fst cols) @ !extra
      else if peek s = SYM "." then advance s;
      DShared (name, cols, p)
  | IDENT "use" when (match peek2 s with STRING _ -> true | _ -> false) -> (
      advance s;
      match peek s with
      | STRING f when peek2 s = IDENT "as" ->
          advance s;
          advance s;
          let m = ident s in
          let args =
            if peek s = KW "with" then begin
              advance s;
              sep_by s
                (fun s ->
                  let ap = pos s in
                  let n = ident s in
                  expect_sym s "=";
                  (n, parse_expr s, ap))
                ","
            end
            else []
          in
          ignore (end_decl s p);
          DUseAs (f, m, args, p)
      | STRING f ->
          advance s;
          ignore (end_decl s p);
          DUse (f, p)
      | _ -> assert false)
  | IDENT "param" when (match peek2 s with IDENT _ -> true | _ -> false) ->
      advance s;
      let name = ident s in
      if peek s = SYM "(" then begin
        advance s;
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
        DParam (name, cols, p)
      end
      else begin
        expect_sym s ":";
        let t = parse_type s in
        let default = if peek s = SYM "=" then (advance s; Some (parse_expr s)) else None in
        ignore (end_decl s p);
        DParamConst (name, t, default, p)
      end
  | IDENT "export" when (match peek2 s with IDENT _ -> true | _ -> false) ->
      advance s;
      let names = sep_by s ident "," in
      ignore (end_decl s p);
      DExport (names, p)
  | IDENT "serve" when peek2 s = IDENT "client" -> (
      advance s;
      advance s;
      match peek s with
      | STRING f ->
          advance s;
          ignore (end_decl s p);
          DServeClient (f, p)
      | t -> error (pos s) "expected the client program's file name (a string) but found %s" (show_token t))
  | IDENT "to" when peek2 s = IDENT "net" ->
      (* [to net ask(fields) METHOD "URL" header ... FIELD from ... when ... .] *)
      advance s;
      advance s;
      let nname = ident s in
      expect_sym s "(";
      let nfields =
        list_until s
          (fun s ->
            let fp = pos s in
            let f = ident s in
            if peek s = SYM ":" then (advance s; (f, NFree (parse_type s), fp))
            else (expect_sym s "="; (f, NFixed (parse_expr s), fp)))
          ")"
      in
      expect_sym s ")";
      (* [rel.col] only when written together: "when chat." ends the declaration *)
      let next_to k =
        s.i + k < Array.length s.toks
        &&
        let a = snd s.toks.(s.i + k - 1) and b = snd s.toks.(s.i + k) in
        a.line = b.line && b.col = a.col + 1
      in
      (* [[key = "q"]]: one element of the relation *)
      let elem s =
        if peek s = SYM "[" then begin
          advance s;
          let k = ident s in
          expect_sym s "=";
          let v = parse_expr s in
          expect_sym s "]";
          Some (k, v)
        end
        else None
      in
      let source s =
        let sp = pos s in
        match peek s with
        | STRING lit -> advance s; (SLit lit, sp)
        | IDENT r -> (
            advance s;
            match (peek s, peek2 s) with
            | FIELD c, _ ->
                (* relation.column, lexed as a field *)
                advance s;
                let e = elem s in
                (SCol (r, c, e), sp)
            | SYM ".", IDENT c when next_to 1 && (pos s).line = sp.line && (pos s).col = sp.col + String.length r ->
                advance s;
                advance s;
                let e = elem s in
                (SCol (r, c, e), sp)
            | _ ->
                let e = elem s in
                (SRow (r, e), sp))
        | t -> error sp "expected a source (an input relation, relation.column, or a string) but found %s" (show_token t)
      in
      let part s =
        match peek s with
        | STRING x -> advance s; NLit x
        | IDENT "secret" -> advance s; NSecret (ident s)
        | t -> error (pos s) "expected a string or secret NAME but found %s" (show_token t)
      in
      let meth = ref None and headers = ref [] and froms = ref [] and whn = ref None and reply = ref None in
      let stream = ref None and stop = ref None in
      let body = ref None and blob = ref None in
      (* the fields of [json(...)], after its opening parenthesis *)
      let reply_fields s =
        (* a path into the body: KEY, then .key or [index] or ["key"];
           the first key may be a string too ("content-type") *)
        let path s =
          let first =
            match peek s with
            | IDENT k -> advance s; k
            | STRING k -> advance s; k
            | t -> error (pos s) "expected a path into the reply's body (key.key[0]...) but found %s" (show_token t)
          in
          let rec more acc =
            match (peek s, peek2 s) with
            | FIELD c, _ -> advance s; more (JSKey c :: acc)
            | SYM ".", IDENT c -> advance s; advance s; more (JSKey c :: acc)
            | SYM "[", INT n ->
                advance s;
                advance s;
                expect_sym s "]";
                if Z.sign n < 0 then error (pos s) "an index into a reply's array is 0 or more";
                more (JSIdx (Z.to_int n) :: acc)
            | SYM "[", STRING k ->
                advance s;
                advance s;
                expect_sym s "]";
                more (JSKey k :: acc)
            | SYM "(", IDENT "json" ->
                advance s;
                advance s;
                expect_sym s ")";
                more (JSParse :: acc)
            | _ -> List.rev acc
          in
          more [ JSKey first ]
        in
        let fs =
          list_until s
            (fun s ->
              let f = ident s in
              expect_sym s ":";
              let t = parse_type s in
              let p = if peek s = KW "from" then (advance s; path s) else [ JSKey f ] in
              (* PATH[]: a list, each element itself; PATH[] (p, q): each
                 element a tuple of what the paths find in it *)
              let parts =
                if peek s = SYM "[]" || (peek s = SYM "[" && peek2 s = SYM "]") then begin
                  if peek s = SYM "[]" then advance s else (advance s; advance s);
                  if peek s = SYM "(" then begin
                    advance s;
                    let ps = list_until s path ")" in
                    expect_sym s ")";
                    if ps = [] then error (pos s) "a list field's element paths: (key, key.key, ...)";
                    Some ps
                  end
                  else Some [ [] ]
                end
                else None
              in
              { jname = f; jty = t; jpath = p; jparts = parts })
            ")"
        in
        expect_sym s ")";
        fs
      in
      let rec clauses () =
        match (peek s, peek2 s) with
        | SYM ".", _ -> ()
        | IDENT (("get" | "post" | "put" | "patch" | "delete") as m), STRING url ->
            if !meth <> None then error (pos s) "%s has one method and URL" nname;
            advance s;
            advance s;
            meth := Some (String.uppercase_ascii m, url);
            clauses ()
        | IDENT "header", STRING h ->
            advance s;
            advance s;
            expect_sym s "=";
            headers := (h, sep_by s part "++") :: !headers;
            clauses ()
        | IDENT "reply", IDENT "stream" ->
            (* [reply stream sse] or [reply stream lines], then json(...) or nothing *)
            let rp = pos s in
            if !reply <> None || !stream <> None then error rp "%s has one reply clause" nname;
            advance s;
            advance s;
            (match peek s with
             | IDENT (("sse" | "lines") as k) -> advance s; stream := Some k
             | t ->
                 error (pos s)
                   "expected how the stream is cut into pieces, sse (server-sent events) or lines, but found %s"
                   (show_token t));
            if peek s = IDENT "json" then begin
              advance s;
              expect_sym s "(";
              reply := Some (reply_fields s, rp)
            end;
            clauses ()
        | IDENT "stop", IDENT "when" ->
            if !stop <> None then error (pos s) "%s has one stop when clause" nname;
            advance s;
            advance s;
            stop := Some (sep_by s source ",");
            clauses ()
        | IDENT "reply", IDENT "json" ->
            let rp = pos s in
            if !reply <> None || !stream <> None then error rp "%s has one reply clause" nname;
            advance s;
            advance s;
            expect_sym s "(";
            reply := Some (reply_fields s, rp);
            clauses ()
        | IDENT "body", STRING t ->
            if !body <> None || !blob <> None then error (pos s) "%s has one body clause" nname;
            advance s;
            advance s;
            body := Some t;
            clauses ()
        | IDENT "body", IDENT "blob" ->
            if !body <> None || !blob <> None then error (pos s) "%s has one body clause" nname;
            advance s;
            advance s;
            blob := Some (ident s);
            clauses ()
        | IDENT "when", _ ->
            if !whn <> None then error (pos s) "%s has one when clause" nname;
            advance s;
            whn := Some (sep_by s source ",");
            clauses ()
        | IDENT f, KW "from" ->
            let fp = pos s in
            advance s;
            advance s;
            froms := (f, sep_by s source ",", fp) :: !froms;
            clauses ()
        | t, _ ->
            error (pos s)
              "expected get/post/put/patch/delete \"URL\", header \"Name\" = ..., body \"...\" or body blob FIELD, FIELD from ..., when ..., reply json(...), reply stream sse|lines [json(...)], stop when ..., or the end (.) but found %s"
              (show_token t)
      in
      clauses ();
      ignore (end_decl s p);
      let nmethod, nurl =
        match !meth with Some mu -> mu | None -> error p "%s needs a method and URL, like post \"https://...\"" nname
      in
      DNet { nname; nfields; nmethod; nurl; nheaders = List.rev !headers; nfrom = List.rev !froms; nwhen = !whn; nbody = !body; nblob = !blob; nreply = !reply; nstream = !stream; nstop = !stop; npos = p }
  | (KW "from" | IDENT "to") as dir when peek2 s = IDENT "client" || peek2 s = IDENT "server" ->
      (* [from client m(x: int, ...)], [to server m(...)], ...: a typed message *)
      advance s;
      let peer = ident s in
      let name = ident s in
      expect_sym s "(";
      let cols =
        list_until s
          (fun s ->
            let c = typed_name s "column" in
            (c, parse_type s))
          ")"
      in
      expect_sym s ")";
      ignore (end_decl s p);
      DMsg (dir = KW "from", peer = "client", name, cols, p)
  | IDENT "assume" when (match peek2 s with IDENT _ -> true | _ -> false) ->
      error p
        "there is no assume: what is known about inputs is what the platform proves (ol check lists it)"
  | IDENT "eventually" when (match peek2 s with IDENT _ -> true | _ -> false) ->
      advance s;
      let rel = ident s in
      expect_sym s "(";
      let args = list_until s parse_arg ")" in
      expect_sym s ")";
      let rec conds acc = if peek s = SYM "," then (advance s; conds (parse_expr s :: acc)) else List.rev acc in
      let lconds = conds [] in
      expect_sym s "=>";
      let rec goals acc =
        let gp = pos s in
        let g = ident s in
        expect_sym s "(";
        let gargs = list_until s parse_arg ")" in
        expect_sym s ")";
        let acc = (g, gargs, gp) :: acc in
        if peek s = SYM "||" then (advance s; goals acc) else List.rev acc
      in
      let lgoals = goals [] in
      expect s (KW "by");
      let ldeadline = parse_expr s in
      let ltrig = if peek s = IDENT "on" then (advance s; ident s) else "tick" in
      let ltext = end_decl s p in
      DEventually { lrel = rel; largs = args; lconds; lgoals; ldeadline; ltrig; lpos = p; ltext }
  | IDENT "always" when (match peek2 s with IDENT _ | KW "next" -> true | _ -> false) ->
      (* like "key", only a keyword at the start of a declaration *)
      advance s;
      let pnext = peek s = KW "next" in
      if pnext then advance s;
      let rel = ident s in
      expect_sym s "(";
      let args = list_until s parse_arg ")" in
      expect_sym s ")";
      expect_sym s "=>";
      let rhs = parse_expr s in
      let text = end_decl s p in
      DProp { pnext; prel = rel; pargs = args; prhs = rhs; ppos = p; ptext = text }
  | KW "next" ->
      advance s;
      rule_rest s p true (parse_head s)
  (* update R(...) :- ..., upsert ..., delete ..., add ..., keep R., rebuild R., prefer delete R. *)
  | IDENT "change" when (match peek2 s with IDENT _ -> true | _ -> false) ->
      error p
        "change is now update (the key must have a fact: an update of a missing key does nothing, and R#missing says so) or upsert (makes the fact if the key has none)"
  | IDENT (("update" | "upsert" | "delete" | "add") as k) when (match peek2 s with IDENT _ -> true | _ -> false) -> (
      advance s;
      match rule_rest s p true (parse_head s) with
      | DRule (_, h, body) -> DUpdate (k, h, body)
      | d -> d)
  | IDENT (("keep" | "rebuild" | "transient") as k) when (match peek2 s with IDENT _ -> true | KW w -> soft_kw w | _ -> false) ->
      advance s;
      let r = ident s in
      expect_sym s ".";
      if k = "keep" then DKeep (r, p)
      else if k = "rebuild" then DRebuild (r, p)
      else DTransient (r, p)
  | IDENT "prefer" when (match peek2 s with IDENT ("delete" | "update") -> true | _ -> false) ->
      advance s;
      let k = ident s in
      let r = ident s in
      expect_sym s ".";
      DPrefer (k, r, p)
  | IDENT "own" when (match peek2 s with IDENT _ -> true | _ -> false) ->
      (* own agent(id) by tab(id). *)
      advance s;
      let r = ident s in
      expect_sym s "(";
      let cols = list_until s ident ")" in
      expect_sym s ")";
      expect s (KW "by");
      let o = ident s in
      expect_sym s "(";
      let ocols = list_until s ident ")" in
      expect_sym s ")";
      let text = end_decl s p in
      DOwn (r, cols, o, ocols, text, p)
  | IDENT "clear" when (match peek2 s, peek_at s 2 with IDENT _, IDENT "on" -> true | _ -> false) ->
      (* clear update_job on boot(_). *)
      advance s;
      let r = ident s in
      expect s (IDENT "on");
      let q = pos s in
      let a = parse_primary s in
      (match a.e with
       | ECall (_, args) ->
           let rec simple (x : expr) =
             match x.e with
             | EVar _ | EWild | EInt _ | EStr _ | EBool _ | EUnit | EUn ("-", { e = EInt _; _ }) | ERest -> ()
             | ENamed (_, v) -> simple v
             | _ -> error x.pos "clear on takes a fact with names, _ or constants"
           in
           List.iter simple args
       | _ -> error q "clear on takes one fact, like clear job on boot(_).");
      let text = end_decl s p in
      DClear (r, a, text, p)
  | IDENT "ttl" when (match peek2 s, peek_at s 2 with IDENT _, INT _ -> true | _ -> false) ->
      (* ttl attach_done 60000 by at [on clock]. *)
      advance s;
      let r = ident s in
      let ms = match peek s with INT n -> advance s; n | _ -> assert false in
      expect s (KW "by");
      let col = ident s in
      let clk =
        if peek s = IDENT "on" then (advance s; Some (ident s)) else None
      in
      expect_sym s ".";
      DTtl (r, ms, col, clk, p)
  | IDENT "first"
    when peek2 s = SYM "{"
         || (match peek2 s, peek_at s 2 with IDENT _, SYM "{" -> true | _ -> false) ->
      (* first [R] { rule1. rule2. ... }: earlier branches take priority on R's key *)
      advance s;
      let target = if peek s = SYM "{" then None else Some (ident s) in
      let where = match target with Some n -> "first " ^ n | None -> "first" in
      let saved = !extra in
      extra := [];
      expect_sym s "{";
      let rec go acc =
        match peek s with
        | SYM "}" -> advance s; List.rev acc
        | EOF -> error (pos s) "%s block has no closing }" where
        | _ ->
            let q = pos s in
            (match (peek s, peek2 s) with
             | IDENT "on", IDENT _
             | IDENT "otherwise", SYM "{"
             | IDENT "route", IDENT _
             | IDENT "first", (SYM "{" | IDENT _) ->
                 error q "blocks do not nest: write this one outside %s" where
             | _ -> ());
            let d = parse_decl s in
            if !extra <> [] then error q "only rules go inside %s; write this declaration outside the block" where;
            (match d with
             | DRule _ | DUpdate (("add" | "upsert" | "update"), _, _) -> ()
             | DUpdate ("delete", _, _) ->
                 error q "delete rules cannot go inside a %s block (put them outside; use prefer for update/delete precedence)" where
             | _ -> error q "only rules go inside %s; write this declaration outside the block" where);
            go (d :: acc)
      in
      let ds = go [] in
      extra := saved;
      if ds = [] then error p "this %s block has no rules" where;
      DFirst (target, ds, p)
  | IDENT "on" when (match peek2 s with IDENT _ -> true | _ -> false) -> (
      (* on say(rid, conn, room, text) { rules }: each rule with the fact first
         in its body (docs/archive/research/blocks.md) *)
      advance s;
      let q = pos s in
      let a = parse_primary s in
      let last = snd s.toks.(s.i - 1) in
      (match a.e with
       | ECall (_, args) ->
           let rec simple (x : expr) =
             match x.e with
             | EVar _ | EWild | EInt _ | EStr _ | EBool _ | EUnit | EUn ("-", { e = EInt _; _ }) | ERest -> ()
             | ENamed (_, v) -> simple v
             | _ -> error x.pos "the fact of an on block takes names, _ or constants; put conditions in its rules"
           in
           List.iter simple args
       | _ -> error q "on takes one fact, like on say(rid, conn, room, text) { ... }");
      match block_rules s ("the block on " ^ s.slice q last) (LExpr a) (fun _ -> ()) with
      | [] -> error p "this on block has no rules"
      | d :: ds -> extra := List.rev_append ds !extra; d)
  | IDENT "test" when (match peek2 s with STRING _ -> true | _ -> false) ->
      (* test "name" { http ...; tick ...; assert ...; reject ... } *)
      advance s;
      let tname = match peek s with STRING x -> advance s; x | _ -> assert false in
      expect_sym s "{";
      let parse_kv_pairs () =
        expect_sym s "(";
        let ps =
          list_until s
            (fun s ->
              let k =
                match peek s with
                | IDENT x -> advance s; x
                | STRING x -> advance s; x
                | t -> error (pos s) "expected a key name or string but found %s" (show_token t)
              in
              expect_sym s ":";
              let v =
                match peek s with
                | STRING x -> advance s; x
                | INT n -> advance s; Z.to_string n
                | KW "true" -> advance s; "true"
                | KW "false" -> advance s; "false"
                | t -> error (pos s) "expected a string value but found %s" (show_token t)
              in
              (k, v))
            ")"
        in
        expect_sym s ")";
        ps
      in
      let parse_test_assert () =
        let ap = pos s in
        let neg = if peek s = KW "not" then (advance s; true) else false in
        let kind =
          match peek s with
          | KW "state" -> advance s; `State
          | KW "output" -> advance s; `Output
          | t -> error (pos s) "expected state or output in test assertion but found %s" (show_token t)
        in
        let rel = ident s in
        expect_sym s "(";
        let args = list_until s parse_arg ")" in
        expect_sym s ")";
        { ta_neg = neg; ta_kind = kind; ta_rel = rel; ta_args = args; ta_pos = ap }
      in
      let rec steps acc =
        match peek s with
        | SYM "}" -> advance s; List.rev acc
        | EOF -> error (pos s) "test %S has no closing }" tname
        | IDENT "http" ->
            let sp = pos s in
            advance s;
            let meth = ident s in
            let path =
              match peek s with
              | STRING x -> advance s; x
              | t -> error (pos s) "expected request path string after http %s but found %s" meth (show_token t)
            in
            let tform = ref [] and theaders = ref [] and tbody = ref None in
            let rec opts () =
              match peek s with
              | IDENT "form" -> advance s; tform := !tform @ parse_kv_pairs (); opts ()
              | IDENT "header" | IDENT "headers" -> advance s; theaders := !theaders @ parse_kv_pairs (); opts ()
              | IDENT "body" ->
                  advance s;
                  let b = match peek s with STRING x -> advance s; x | t -> error (pos s) "expected body string but found %s" (show_token t) in
                  tbody := Some b; opts ()
              | _ -> ()
            in
            opts ();
            let tstatus = ref None and tcontains = ref [] and tnot_contains = ref [] and tlocation = ref None and tctype = ref None in
            if peek s = SYM "=>" then begin
              advance s;
              let rec exps () =
                (match peek s with
                 | IDENT "status" ->
                     advance s;
                     let code = match peek s with INT n -> advance s; Z.to_int n | t -> error (pos s) "expected HTTP status integer but found %s" (show_token t) in
                     tstatus := Some code
                 | IDENT "contains" ->
                     advance s;
                     let sub = match peek s with STRING x -> advance s; x | t -> error (pos s) "expected string after contains but found %s" (show_token t) in
                     tcontains := !tcontains @ [ sub ]
                 | IDENT "not_contains" ->
                     advance s;
                     let sub = match peek s with STRING x -> advance s; x | t -> error (pos s) "expected string after not_contains but found %s" (show_token t) in
                     tnot_contains := !tnot_contains @ [ sub ]
                 | IDENT "location" ->
                     advance s;
                     let loc = match peek s with STRING x -> advance s; x | t -> error (pos s) "expected string after location but found %s" (show_token t) in
                     tlocation := Some loc
                 | IDENT "ctype" ->
                     advance s;
                     let ct = match peek s with STRING x -> advance s; x | t -> error (pos s) "expected string after ctype but found %s" (show_token t) in
                     tctype := Some ct
                 | t -> error (pos s) "expected status, contains, not_contains, location or ctype but found %s" (show_token t));
                if peek s = SYM "," then (advance s; exps ())
              in
              exps ()
            end;
            expect_dot s "test http step";
            steps
              (THttp
                 {
                   tmeth = meth;
                   tpath = path;
                   tform = !tform;
                   theaders = !theaders;
                   tbody = !tbody;
                   tstatus = !tstatus;
                   tcontains = !tcontains;
                   tnot_contains = !tnot_contains;
                   tlocation = !tlocation;
                   tctype = !tctype;
                   tpos = sp;
                 }
              :: acc)
        | IDENT "tick" ->
            let sp = pos s in
            advance s;
            let parse_fact () =
              let fp = pos s in
              let rel = ident s in
              expect_sym s "(";
              let args = list_until s parse_expr ")" in
              expect_sym s ")";
              (rel, args, fp)
            in
            let tinputs =
              if peek s = SYM "=>" || peek s = SYM "." then [] else sep_by s (fun _ -> parse_fact ()) ","
            in
            let texpect =
              if peek s = SYM "=>" then (advance s; sep_by s (fun _ -> parse_test_assert ()) ",") else []
            in
            expect_dot s "test tick step";
            steps (TTick { tinputs; texpect; tpos = sp } :: acc)
        | IDENT "assert" ->
            advance s;
            let a = parse_test_assert () in
            expect_dot s "test assert";
            steps (TAssert a :: acc)
        | IDENT "reject" ->
            let sp = pos s in
            advance s;
            let tsnippet =
              match peek s with
              | STRING x -> advance s; x
              | t -> error (pos s) "expected OL snippet string after reject but found %s" (show_token t)
            in
            let texpect_err =
              if peek s = KW "with" then begin
                advance s;
                match peek s with
                | STRING x -> advance s; Some x
                | t -> error (pos s) "expected error substring after with but found %s" (show_token t)
              end
              else None
            in
            expect_dot s "test reject";
            steps (TReject { tsnippet; texpect_err; tpos = sp } :: acc)
        | t -> error (pos s) "expected http, tick, assert or reject in test block but found %s" (show_token t)
      in
      DTest { test_name = tname; test_steps = steps []; test_pos = p }
  | IDENT "otherwise" when peek2 s = SYM "{" -> (
      (* otherwise { rules }: for requests of no route's shape, unrouted(rid).
         When any rule in the block references [method] or [path] (without an
         explicit request(...) literal), bind unrouted#req(rid, method, path)
         directly so Answers.v proves totality with zero extra queries. *)
      advance s;
      let rid = LExpr { e = ECall ("unrouted", [ { e = EVar "rid"; pos = p } ]); pos = p } in
      let rs = block_rules s "otherwise" rid (fun _ -> ()) in
      if rs = [] then error p "this otherwise block has no rules";
      let uses_mp d =
        let names = List.map fst (decl_names d) in
        let has_req =
          match d with
          | DRule (_, _, lits) | DUpdate (_, _, lits) ->
              List.exists (function LExpr { e = ECall ("request", _); _ } -> true | _ -> false) lits
          | _ -> false
        in
        (not has_req) && (List.mem "method" names || List.mem "path" names)
      in
      let any_mp = List.exists uses_mp rs in
      let rewrite d =
        if not any_mp then d
        else
          let names = List.map fst (decl_names d) in
          let m = if List.mem "method" names then { e = EVar "method"; pos = p } else { e = EWild; pos = p } in
          let pa = if List.mem "path" names then { e = EVar "path"; pos = p } else { e = EWild; pos = p } in
          let hd_req = LExpr { e = ECall ("unrouted#req", [ { e = EVar "rid"; pos = p }; m; pa ]); pos = p } in
          match d with
          | DRule (nx, h, _ :: tl) -> DRule (nx, h, hd_req :: tl)
          | DUpdate (k, h, _ :: tl) -> DUpdate (k, h, hd_req :: tl)
          | d -> d
      in
      match List.map rewrite rs with
      | [] -> error p "this otherwise block has no rules"
      | d :: ds -> extra := List.rev_append ds !extra; d)
  | IDENT _ -> rule_rest s p false (parse_head s)
  | t -> error p "expected a declaration or a rule but found %s" (show_token t)

(* ---------- blocks (docs/archive/research/blocks.md) ----------

   Blocks are written out here, so nothing after the parser sees them: an
   event block's rules get its fact first in their bodies, a route block is
   the route and rules that read its view, its #bad view or unrouted, and a
   relation block's lines are the declarations they stand for. *)

(* One rule (or nested `on` block) inside a block, with [prefix] first in every rule body. *)
and block_item s (where : string) (prefix : literal) : decl list =
  let q = pos s in
  let prepend_prefix = function
    | DRule (next, h, lits) ->
        (match span_of h.hpos with
         | Some t -> Hashtbl.replace spans (h.hpos.line, h.hpos.col) (t ^ "  (in " ^ where ^ ")")
         | None -> ());
        DRule (next, h, prefix :: lits)
    | DUpdate (k, h, lits) ->
        (match span_of h.hpos with
         | Some t -> Hashtbl.replace spans (h.hpos.line, h.hpos.col) (t ^ "  (in " ^ where ^ ")")
         | None -> ());
        DUpdate (k, h, prefix :: lits)
    | _ -> error q "only rules go inside %s; write this declaration outside the block" where
  in
  match (peek s, peek2 s) with
  | IDENT "on", t when is_name_tok t ->
      (* Nested on block: on outer(...) { on inner(...) { rule. } } *)
      advance s;
      let fq = pos s in
      let a = parse_primary s in
      let last = snd s.toks.(s.i - 1) in
      (match a.e with
       | ECall (_, args) ->
           let rec simple (x : expr) =
             match x.e with
             | EVar _ | EWild | EInt _ | EStr _ | EBool _ | EUnit | EUn ("-", { e = EInt _; _ }) | ERest -> ()
             | ENamed (_, v) -> simple v
             | _ -> error x.pos "the fact of an on block takes names, _ or constants; put conditions in its rules"
           in
           List.iter simple args
       | _ -> error fq "on takes one fact, like on say(rid, conn, room, text) { ... }");
      let inner = block_rules s ("the block on " ^ s.slice fq last) (LExpr a) (fun _ -> ()) in
      if inner = [] then error q "this on block has no rules";
      List.map prepend_prefix inner
  | IDENT "otherwise", SYM "{" | IDENT "route", IDENT _ ->
      error q "blocks do not nest: write this one outside %s" where
  | IDENT "first", SYM "{" ->
      error q "blocks do not nest: write this one outside %s" where
  | IDENT "first", IDENT _ when peek_at s 2 = SYM "{" ->
      error q "blocks do not nest: write this one outside %s" where
  | _ ->
      let d = parse_decl s in
      if !extra <> [] then error q "only rules go inside %s; write this declaration outside the block" where;
      [ prepend_prefix d ]

and block_rule s (where : string) (prefix : literal) : decl =
  match block_item s where prefix with
  | [ d ] -> d
  | _ -> error (pos s) "only a single rule goes after bad:"

(* { rule ... } *)
and block_rules s (where : string) (prefix : literal) (check : decl -> unit) : decl list =
  let saved = !extra in
  extra := [];
  expect_sym s "{";
  let rec go acc =
    match peek s with
    | SYM "}" -> advance s; List.rev acc
    | EOF -> error (pos s) "%s has no closing }" where
    | _ ->
        let ds = block_item s where prefix in
        List.iter check ds;
        go (List.rev_append ds acc)
  in
  let ds = go [] in
  extra := saved;
  ds

(* route METHOD "PATH" form(...) [as NAME] { rules; bad: rule; bad { rules } } *)
and route_block s p meth path segs form name =
  let where = Printf.sprintf "route %s %s" meth path in
  let var x = { e = EVar x; pos = p } in
  let params = List.filter_map (function RParam (x, _) -> Some x | RLit _ -> None) segs @ List.map fst form in
  let carried = List.filter_map (function RParam (x, TyStr) -> Some x | _ -> None) segs in
  let view = LExpr { e = ECall (name, List.map var ("rid" :: params)); pos = p } in
  let bad = LExpr { e = ECall (name ^ "#bad", List.map var ("rid" :: carried)); pos = p } in
  (* in a bad request rid, the path's str values, and raw_<param> for any path
     segment or form field are known. When any bad: rule uses a raw_<param>,
     bind name#bad_raw(rid, ...carried, ...raw_params) directly so Answers.v
     proves totality with zero extra queries. *)
  let raw_params = List.map (fun x -> "raw_" ^ x) params in
  let lost = List.filter (fun x -> not (List.mem x carried)) params in
  let check_bad d =
    match List.find_opt (fun (x, _) -> List.mem x lost) (decl_names d) with
    | Some (x, q) ->
        error q "%s did not decode in a bad request: only rid%s %s known here (use raw_%s for its raw text, or name another value differently)" x
          (String.concat "" (List.map (fun c -> ", " ^ c) carried))
          (if carried = [] then "is" else "are") x
    | None -> ()
  in
  let bad_ok q = if params = [] then error q "this route has no values to decode, so no request of its shape is bad" in
  let saved = !extra in
  extra := [];
  expect_sym s "{";
  let rec go acc =
    match (peek s, peek2 s) with
    | SYM "}", _ -> advance s; List.rev acc
    | EOF, _ -> error (pos s) "%s has no closing }" where
    | IDENT "bad", SYM ":" ->
        bad_ok (pos s);
        advance s;
        advance s;
        let d = block_rule s (where ^ ", a bad request") bad in
        check_bad d;
        go ((true, d) :: acc)
    | IDENT "bad", SYM "{" ->
        bad_ok (pos s);
        advance s;
        let ds = block_rules s (where ^ ", a bad request") bad check_bad in
        go (List.rev_append (List.map (fun d -> (true, d)) ds) acc)
    | _ -> go ((false, block_rule s where view) :: acc)
  in
  let tagged = go [] in
  let any_raw =
    List.exists
      (fun (is_bad, d) ->
        is_bad && List.exists (fun (n, _) -> List.mem n raw_params) (decl_names d))
      tagged
  in
  let rules =
    List.map
      (fun (is_bad, d) ->
        if not (is_bad && any_raw) then d
        else
          let used = List.map fst (decl_names d) in
          let raw_args =
            List.map (fun rn -> if List.mem rn used then var rn else { e = EWild; pos = p }) raw_params
          in
          let hd_raw =
            LExpr { e = ECall (name ^ "#bad_raw", List.map var ("rid" :: carried) @ raw_args); pos = p }
          in
          match d with
          | DRule (nx, h, _ :: tl) -> DRule (nx, h, hd_raw :: tl)
          | DUpdate (k, h, _ :: tl) -> DUpdate (k, h, hd_raw :: tl)
          | d -> d)
      tagged
  in
  extra := List.rev_append rules saved;
  DRoute (meth, segs, form, name, p)

(* what a relation's block says: key id. keep. always text != "". ..., each
   line read as the declaration it stands for (key note(id). keep note. ...) *)
and relation_block s (name : string) (cols : string list) : decl list =
  expect_sym s "{";
  let out = ref [] in
  while peek s <> SYM "}" do
    if peek s = EOF then error (pos s) "the block of %s has no closing }" name;
    let q = pos s in
    let start = s.i in
    let rec scan depth = match peek s with
      | EOF -> ()
      | SYM ("." | "}") when depth = 0 -> ()
      | SYM "{" -> advance s; scan (depth + 1)
      | SYM "}" -> advance s; scan (depth - 1)
      | _ -> advance s; scan depth in
    scan 0;
    if peek s <> SYM "." then error (pos s) "expected . to end this line of %s's block" name;
    advance s;
    let item = Array.to_list (Array.sub s.toks start (s.i - start)) in
    let toks = Array.of_list (relation_item name cols q item @ [ (EOF, q) ]) in
    let sub = { s with toks; i = 0 } in
    let d = parse_decl sub in
    s.expanded <- sub.expanded;
    if fst sub.toks.(sub.i) <> EOF then
      error (snd sub.toks.(sub.i)) "unexpected %s in %s's block" (show_token (fst sub.toks.(sub.i))) name;
    let rec allowed = function
      | DKey _ | DKeep _ | DRebuild _ | DTransient _ | DPrefer _ | DLimit _ | DShare _ | DPartition _ | DOwn _
      | DClear _ | DTtl _ | DAnswers _ | DAnswersElse _ | DProp _ | DInit _ -> true
      | DChecked (d, _) -> allowed d
      | _ -> false
    in
    if not (allowed d) then error q "this does not go in a relation's block";
    let d =
      match d with
      | DProp pd ->
          (* the property as it reads written out: always note(id, text) => ... *)
          let strip k t =
            let n = String.length k in
            if String.length t >= n && String.sub t 0 n = k then String.sub t n (String.length t - n) else t
          in
          let cond = strip "next " (strip "always " pd.ptext) in
          DProp
            { pd with
              ptext = Printf.sprintf "always %s%s(%s) => %s" (if pd.pnext then "next " else "") name (String.concat ", " cols) cond }
      | d -> d
    in
    out := d :: !out
  done;
  advance s;
  !out

(* a relation block's line as the declaration it stands for *)
and relation_item name cols q (item : (token * pos) list) : (token * pos) list =
  let nm = (IDENT name, q) and sym x = (SYM x, q) in
  let col_toks = List.concat (List.mapi (fun i c -> (if i > 0 then [ sym "," ] else []) @ [ (IDENT (Lexer.intern c), q) ]) cols) in
  let rec until_dot = function [ (SYM ".", _) ] | [] -> [] | t :: r -> t :: until_dot r in
  let dot = sym "." in
  match item with
  | ((IDENT "key", _) as k) :: (((SYM "(", _) :: _) as rest) -> k :: nm :: rest
  | ((IDENT "key", _) as k) :: rest -> (k :: nm :: sym "(" :: until_dot rest) @ [ sym ")"; dot ]
  | ((IDENT "checked", _) as c) :: (((IDENT ("key" | "always"), _) :: _ | (KW "answers", _) :: _) as rest) ->
      c :: relation_item name cols q rest
  | ((IDENT "checked", _) as c) :: rest ->
      (c :: nm :: sym "(" :: col_toks) @ (sym ")" :: sym "=>" :: rest)
  | ((IDENT ("keep" | "rebuild" | "transient" | "limit" | "share" | "partition"), _) as k) :: rest -> k :: nm :: rest
  | ((IDENT "prefer", _) as k) :: kind :: rest -> k :: kind :: nm :: rest
  | ((IDENT "own", _) as k) :: (((SYM "(", _) :: _) as rest) -> k :: nm :: rest
  | ((IDENT "own", _) as k) :: ((KW "by", _) :: _ :: (SYM "(", _) :: inner as rest) ->
      (* own by tab(id): the columns of the same names *)
      let rec keys = function (SYM ")", _) :: _ | [] -> [] | t :: r -> t :: keys r in
      (k :: nm :: sym "(" :: keys inner) @ (sym ")" :: rest)
  | ((IDENT "clear", _) as k) :: (((IDENT "on", _) :: _) as rest) -> k :: nm :: rest
  | ((IDENT "ttl", _) as k) :: (((INT _, _) :: _) as rest) -> k :: nm :: rest
  | ((KW "answers", _) as k) :: c :: rest | ((IDENT ("foreign" | "promise"), _) as k) :: c :: rest ->
      k :: nm :: sym "(" :: c :: sym ")" :: rest
  | ((IDENT "always", _) as k) :: (((KW "next", _) as n) :: rest) ->
      (k :: n :: nm :: sym "(" :: col_toks) @ (sym ")" :: sym "=>" :: rest)
  | ((IDENT "always", _) as k) :: rest -> (k :: nm :: sym "(" :: col_toks) @ (sym ")" :: sym "=>" :: rest)
  | ((KW "init", _) as k) :: rest -> k :: nm :: rest
  | (_, tq) :: _ ->
      error tq
        "a relation's block holds what is true of it: key, keep, rebuild, prefer, limit, share, partition, own, clear, ttl, answers, foreign, promise, always and init. Rules go at the top level or in an on block"
  | [] -> error q "an empty line in %s's block" name

(* the names a rule mentions, with where *)
and decl_names (d : decl) : (string * pos) list =
  let rec ex acc (e : expr) =
    match e.e with
    | EVar x -> (x, e.pos) :: acc
    | ECall (_, a) | ETuple a | EList a -> List.fold_left ex acc a
    | EBin (_, a, b) | ELet (_, a, b) -> ex (ex acc a) b
    | EUn (_, a) | EProj (a, _) | EField (a, _) | EOk (_, a) | EErr (_, a) | EOkInfer a | EErrInfer a | ENamed (_, a) -> ex acc a
    | EIf (a, b, c) | EFold (a, b, _, _, c) | EFoldl (a, b, _, _, c) | EMatch (a, b, _, c) -> ex (ex (ex acc a) b) c
    | ERecord fs -> List.fold_left (fun acc (_, x) -> ex acc x) acc fs
    | EWith (a, fs) -> List.fold_left (fun acc (_, x) -> ex acc x) (ex acc a) fs
    | EMatchCases (a, cs) -> List.fold_left (fun acc (_, _, x, _) -> ex acc x) (ex acc a) cs
    | EInt _ | EStr _ | EBool _ | EUnit | EWild | ERest | ENil _ | ENone _ | ENoneInfer -> acc
  in
  let lit acc = function
    | LNot (_, a, _) -> List.fold_left ex acc a
    | LBind (x, e, p) -> ex ((x, p) :: acc) e
    | LSome (xs, e, p) | LOk (xs, e, p) | LErr (xs, e, p) | LIn (xs, e, p) -> ex (List.map (fun x -> (x, p)) xs @ acc) e
    | LExpr e -> ex acc e
  in
  match d with
  | DRule (_, h, lits) | DUpdate (_, h, lits) ->
      let acc = List.fold_left ex [] h.hargs in
      let acc = match h.hagg with Some a -> ex acc a | None -> acc in
      List.rev (List.fold_left lit acc lits)
  | _ -> []

(* the view of a route block without [as NAME]: route_post_notes_id_pin *)
and route_name meth segs =
  let clean x =
    String.map (fun c -> match c with 'a' .. 'z' | '0' .. '9' -> c | 'A' .. 'Z' -> Char.lowercase_ascii c | _ -> '_') x
  in
  let parts = List.map (function RLit x -> clean x | RParam (x, _) -> x) segs in
  let base = String.concat "_" ("route" :: String.lowercase_ascii meth :: parts) in
  let rec fresh k =
    let n = if k = 1 then base else base ^ "_" ^ string_of_int k in
    if Hashtbl.mem route_names n then fresh (k + 1) else n
  in
  let n = fresh 1 in
  Hashtbl.replace route_names n ();
  Lexer.intern n

(* ---------- page templates ----------

   page {
     <main>
       <h1>todo</h1>
       <ul #list>
         {for todo(i, t, d)}
           <li #row[i] class={if d then "done" else "open"}>{t}</li>
         {/for}
       </ul>
     </main>
   }

   is a set of rules for the page's facts: each element is a node fact, each
   attribute an attr fact, and the text inside an element (literal text and
   {expressions}) its text fact. [#name] names an element (its kind) and
   [#name[expr]] gives it a key; an unnamed element gets a kind from its
   position and its parent's key. {for literals} ... {/for} adds a rule body
   (atoms, not, conditions) to everything inside it, and {if cond} ... {/if}
   a condition ({if c then a else b}, with then, is an expression). Nothing here is checked by itself: the rules go through the
   compiler and the verified checker like any others. *)

let void_tags = [ "input"; "br"; "hr"; "img"; "area"; "col"; "source"; "wbr" ]

(* The page's relations, declared by a program that has a page block. *)
let page_rels =
  [ (ROutput, "node", [ ("kind", TyStr); ("key", TyInt); ("parent", TyStr); ("pkey", TyInt); ("pos", TyInt); ("tag", TyStr) ]);
    (ROutput, "text", [ ("kind", TyStr); ("key", TyInt); ("value", TyStr) ]);
    (ROutput, "attr", [ ("kind", TyStr); ("key", TyInt); ("name", TyStr); ("value", TyStr) ]);
    (RInput, "click", [ ("rid", TyInt); ("kind", TyStr); ("key", TyInt) ]);
    (RInput, "submitted", [ ("rid", TyInt); ("kind", TyStr); ("key", TyInt) ]);
    (RInput, "field", [ ("rid", TyInt); ("name", TyStr); ("value", TyStr) ]) ]

(* the tokens of a piece of the template, at its place in the file *)
let sub_state (text : string) (p : pos) : st =
  let toks =
    Array.map
      (fun (t, (q : pos)) ->
        (t, if q.line = 1 then { line = p.line; col = p.col + q.col - 1 } else { q with line = p.line + q.line - 1 }))
      (Lexer.tokenize text)
  in
  { toks; i = 0; expanded = 0; frames = []; slice = (fun _ _ -> text) }

let at_end s what = if peek s <> EOF then error (pos s) "unexpected %s in %s" (show_token (peek s)) what

let parse_template (raw : string) (base : pos) : titem list =
  let n = String.length raw in
  let i = ref 0 in
  let line = ref base.line and col = ref base.col in
  let here () = { line = !line; col = !col } in
  let adv () =
    if !i < n then begin
      if raw.[!i] = '\n' then (incr line; col := 1) else incr col;
      incr i
    end
  in
  let peekc k = if !i + k < n then Some raw.[!i + k] else None in
  let skip_ws () = while !i < n && String.contains " \n\t\r" raw.[!i] do adv () done in
  let name () =
    let start = !i in
    while
      !i < n
      && match raw.[!i] with 'a' .. 'z' | 'A' .. 'Z' | '0' .. '9' | '-' | '_' | ':' -> true | _ -> false
    do
      adv ()
    done;
    if !i = start then error (here ()) "expected a name";
    String.sub raw start (!i - start)
  in
  (* up to the matching close, past it; returns the text inside and where it starts *)
  let delimited opening closing =
    adv ();
    let p = here () in
    let start = !i in
    let depth = ref 1 in
    while !depth > 0 do
      if !i >= n then error p "unclosed %c" opening;
      let c = raw.[!i] in
      if c = '"' || c = '\'' then begin
        let q = c in
        adv ();
        while !i < n && raw.[!i] <> q do
          if raw.[!i] = '\\' then adv ();
          adv ()
        done
      end
      else if c = opening then incr depth
      else if c = closing then decr depth;
      if !depth > 0 then adv ()
    done;
    let text = String.sub raw start (!i - start) in
    adv ();
    (text, p)
  in
  let expr_of text p =
    let s = sub_state text p in
    let e = parse_expr s in
    at_end s "{...}";
    e
  in
  let is_ascii_alpha = function Some ('a' .. 'z' | 'A' .. 'Z') -> true | _ -> false in
  let rec items_if (e : expr) : titem =
    let then_items, stop = items_ex true "{/if}" in
    match stop with
    | `End -> TIf (e, then_items, [])
    | `Else ->
        let else_items, _ = items_ex false "{/if}" in
        TIf (e, then_items, else_items)
    | `ElseIf (cond_body, cp) ->
        let s = sub_state cond_body cp in
        let e2 = parse_expr s in
        at_end s "{else if ...}";
        TIf (e, then_items, [ items_if e2 ])
  and items (close : string) : titem list = fst (items_ex false close)
  and items_ex (allow_else : bool) (close : string) : titem list * [ `End | `Else | `ElseIf of string * pos ] =
    (* close: "" at the end of the page, "</tag>", "{/for}", "{/with}" or "{/if}" *)
    let acc = ref [] in
    let stop = ref `End in
    let text = Buffer.create 16 in
    let flush () =
      if Buffer.length text > 0 then begin
        acc := TText (Buffer.contents text) :: !acc;
        Buffer.clear text
      end
    in
    let fin = ref false in
    while not !fin do
      if !i >= n then begin
        if close <> "" then error (here ()) "missing %s" close;
        fin := true
      end
      else if raw.[!i] = '<' && peekc 1 = Some '/' && is_ascii_alpha (peekc 2) then begin
        flush ();
        let p = here () in
        adv ();
        adv ();
        let t = String.lowercase_ascii (name ()) in
        skip_ws ();
        if peekc 0 <> Some '>' then error (here ()) "expected > after </%s" t;
        adv ();
        if close <> "</" ^ t ^ ">" then
          error p "</%s> does not close anything here%s" t (if close = "" then "" else " (expected " ^ close ^ ")");
        fin := true
      end
      else if raw.[!i] = '<' && is_ascii_alpha (peekc 1) then begin
        flush ();
        acc := TElem (element ()) :: !acc
      end
      else if raw.[!i] = '{' then begin
        flush ();
        let body, p = delimited '{' '}' in
        let t = String.trim body in
        let starts kw = String.length t > String.length kw && String.sub t 0 (String.length kw) = kw in
        if t = "/for" || t = "/if" || t = "/with" then begin
          if close <> "{" ^ t ^ "}" then error p "{%s} does not close anything here" t;
          fin := true
        end
        else if t = "else" then begin
          if not allow_else then error p "{else} is only valid inside an {if ...} block";
          stop := `Else;
          fin := true
        end
        else if starts "else if " || starts "else if\n" then begin
          if not allow_else then error p "{else if ...} is only valid inside an {if ...} block";
          let rest = String.sub t 7 (String.length t - 7) in
          stop := `ElseIf (rest, p);
          fin := true
        end
        else if starts "for " || starts "for\n" then begin
          let s = sub_state body p in
          advance s;
          let ls = sep_by s parse_literal "," in
          at_end s "{for ...}";
          acc := TFor (ls, items "{/for}") :: !acc
        end
        else if starts "with " || starts "with\n" then begin
          let s = sub_state body p in
          advance s;
          let ls = sep_by s parse_literal "," in
          at_end s "{with ...}";
          acc := TWith (ls, items "{/with}") :: !acc
        end
        else if (starts "if " || starts "if\n")
                && (let s = sub_state body p in
                    advance s;
                    ignore (parse_expr s);
                    (* {if cond} ... {/if} ends after the condition; an
                       {if c then a else b} is an expression (the condition
                       may itself hold an if-expression, so look past it) *)
                    peek s = EOF) then begin
          let s = sub_state body p in
          advance s;
          let e = parse_expr s in
          at_end s "{if ...}";
          acc := items_if e :: !acc
        end
        else acc := TTextExpr (expr_of body p) :: !acc
      end
      else begin
        Buffer.add_char text raw.[!i];
        adv ()
      end
    done;
    flush ();
    (List.rev !acc, !stop)
  and element () : telem =
    let p = here () in
    let start = !i in
    adv ();
    let tag = String.lowercase_ascii (name ()) in
    let kind = ref None and key = ref None and attrs = ref [] in
    let rec attributes () =
      skip_ws ();
      match peekc 0 with
      | Some '>' -> adv (); false
      | Some '/' when peekc 1 = Some '>' -> adv (); adv (); true
      | Some '#' ->
          adv ();
          kind := Some (name ());
          if peekc 0 = Some '[' then begin
            let t, kp = delimited '[' ']' in
            key := Some (expr_of t kp)
          end;
          attributes ()
      | Some _ ->
          let a = name () in
          skip_ws ();
          (if peekc 0 = Some '=' then begin
             adv ();
             skip_ws ();
             match peekc 0 with
             | Some '"' ->
                 adv ();
                 let b = Buffer.create 8 in
                 while !i < n && raw.[!i] <> '"' do
                   Buffer.add_char b raw.[!i];
                   adv ()
                 done;
                 if !i >= n then error p "unclosed \" in <%s>" tag;
                 adv ();
                 attrs := (a, TStr (Buffer.contents b)) :: !attrs
             | Some '{' ->
                 let t, tp = delimited '{' '}' in
                 attrs := (a, TExpr (expr_of t tp)) :: !attrs
             | _ -> error (here ()) "expected \"...\" or {...} after %s=" a
           end
           else attrs := (a, TFlag) :: !attrs);
          attributes ()
      | None -> error p "unclosed <%s" tag
    in
    let self_closed = attributes () in
    let src = String.sub raw start (!i - start) in
    let kids = if self_closed || List.mem tag void_tags then [] else items ("</" ^ tag ^ ">") in
    { tag; tkind = !kind; tkey = !key; tattrs = List.rev !attrs; kids; tpos = p; tsrc = src }
  in
  items ""

(* A part's variables, renamed apart for one use ([rn]: the names [is_var]
   says are variables, not enum cases or constants). *)
let rec rename_expr rn e = map_expr_children ~rn (rename_expr rn) e

let rename_literal rn (l : literal) : literal =
  match l with
  | LNot (rel, args, p) -> LNot (rel, List.map (rename_expr rn) args, p)
  | LBind (x, e, p) -> LBind (rn x, rename_expr rn e, p)
  | LSome (xs, e, p) -> LSome (List.map rn xs, rename_expr rn e, p)
  | LOk (xs, e, p) -> LOk (List.map rn xs, rename_expr rn e, p)
  | LErr (xs, e, p) -> LErr (List.map rn xs, rename_expr rn e, p)
  | LIn (xs, e, p) -> LIn (List.map rn xs, rename_expr rn e, p)
  | LExpr e -> LExpr (rename_expr rn e)

let rec rename_item rn (t : titem) : titem =
  match t with
  | TElem el ->
      TElem
        { el with
          tkey = Option.map (rename_expr rn) el.tkey;
          tattrs = List.map (fun (a, v) -> (a, match v with TExpr e -> TExpr (rename_expr rn e) | v -> v)) el.tattrs;
          kids = List.map (rename_item rn) el.kids }
  | TText _ -> t
  | TTextExpr e -> TTextExpr (rename_expr rn e)
  | TFor (ls, b) -> TFor (List.map (rename_literal rn) ls, List.map (rename_item rn) b)
  | TWith (ls, b) -> TWith (List.map (rename_literal rn) ls, List.map (rename_item rn) b)
  | TIf (e, tb, eb) -> TIf (rename_expr rn e, List.map (rename_item rn) tb, List.map (rename_item rn) eb)

(* The rules of a page: its tree, with each part a tag like <changes-tab p={p}/>
   stands for written out in its place. [parts]: each part's parameters and
   tree. *)
let template_rules ?(parts = []) ?(widgets = false) ?(is_var = fun (_ : string) -> true) (base : pos) (top : titem list) :
    decl list =
  let uses = ref 0 in
  let rules = ref [] in
  let add rel args conds (p : pos) src =
    Hashtbl.replace spans (p.line, p.col) src;
    rules := DRule (false, { hname = rel; hargs = args; hagg = None; hpos = p }, conds) :: !rules
  in
  let str s p = { e = EStr s; pos = p } in
  (* the text inside an element: runs of white space are one space, and the
     ends are trimmed; text under {for} / {if} is a text fact of its own *)
  let squeeze s =
    let b = Buffer.create (String.length s) in
    let sp = ref false in
    String.iter
      (fun c ->
        if String.contains " \n\t\r" c then sp := true
        else begin
          if !sp then Buffer.add_char b ' ';
          sp := false;
          Buffer.add_char b c
        end)
      s;
    if !sp then Buffer.add_char b ' ';
    Buffer.contents b
  in
  let rec texts (kind, key) conds kids p src =
    (* white space across a line break is layout, not text *)
    let layout s = String.trim s = "" && String.contains s '\n' in
    let pieces =
      List.filter_map
        (function TText s when not (layout s) -> Some (`S (squeeze s)) | TTextExpr e -> Some (`E e) | _ -> None)
        kids
    in
    let lstrip s = if String.length s > 0 && s.[0] = ' ' then String.sub s 1 (String.length s - 1) else s in
    let rstrip s = let k = String.length s in if k > 0 && s.[k - 1] = ' ' then String.sub s 0 (k - 1) else s in
    let pieces = match pieces with `S s :: r -> `S (lstrip s) :: r | l -> l in
    (* a space before a child element is part of the text ("use <b>x</b>") *)
    let has_child = List.exists (function TElem _ -> true | _ -> false) kids in
    let pieces =
      if has_child then pieces
      else match List.rev pieces with `S s :: r -> List.rev (`S (rstrip s) :: r) | _ -> pieces
    in
    let pieces = List.filter (function `S "" -> false | _ -> true) pieces in
    (match pieces with
     | [] -> ()
     | first :: rest ->
         let ex = function `S s -> str s p | `E e -> e in
         let e = List.fold_left (fun acc x -> { e = EBin ("++", acc, ex x); pos = p }) (ex first) rest in
         add "text" [ kind; key; e ] conds p src);
    List.iter
      (function
        | TFor (ls, body) | TWith (ls, body) -> texts (kind, key) (conds @ ls) body p src
        | TIf (e, tb, eb) ->
            texts (kind, key) (conds @ [ LExpr e ]) tb p src;
            if eb <> [] then texts (kind, key) (conds @ [ LExpr { e = EUn ("!", e); pos = e.pos } ]) eb p src
        | _ -> ())
      kids
  in
  let counter = ref 0 in
  let rec walk ?(stack = []) ?(scope = 0) ~inside (parent : expr * expr) keyed conds (kids : titem list) =
    List.iter
      (function
        (* a tag with a - is a part when the program has one of that name; with a
           widget (widget "x.js"), any other is one of its custom elements *)
        | TElem el when String.contains el.tag '-' && (List.mem_assoc el.tag parts || not widgets) -> (
            (* a part: its tree here, its parameters bound to the tag's values *)
            let p = el.tpos and name = el.tag in
            match List.assoc_opt name parts with
            | None ->
                error p "no part <%s>%s" name
                  (if parts = [] then ": declare it with part " ^ name ^ "(...) { ... }"
                   else " (the parts: " ^ String.concat ", " (List.map fst parts) ^ ")")
            | Some (params, body) ->
                if List.mem name stack then
                  error p "the part <%s> uses itself (%s): parts cannot recurse" name
                    (String.concat " -> " (List.rev (name :: stack)));
                if el.tkind <> None || el.tkey <> None then
                  error p "<%s> is a part: its elements have names (#...), the tag has none" name;
                if List.exists (function TText s -> String.trim s <> "" | _ -> true) el.kids then
                  error p "<%s> is a part: it takes its parameters, not contents (write <%s .../>)" name name;
                List.iter
                  (fun (a, _) ->
                    if not (List.mem a params) then
                      error p "the part <%s> has no parameter %s (its parameters: %s)" name a (String.concat ", " params))
                  el.tattrs;
                incr uses;
                if !uses > 20_000 then
                  error p "the page uses its parts more than 20000 times (a part that uses another twice doubles it at each level): repeat with {for} instead";
                let u = !uses in
                let rn x = if is_var x then x ^ "'" ^ string_of_int u else x in
                let binds =
                  List.map
                    (fun x ->
                      match List.assoc_opt x el.tattrs with
                      | Some (TExpr e) -> LBind (rn x, e, p)
                      | Some (TStr s) -> LBind (rn x, str s p, p)
                      | Some TFlag -> error p "the parameter %s of <%s> needs a value: %s={...}" x name x
                      | None -> error p "<%s> needs its parameter %s" name x)
                    params
                in
                walk ~stack:(name :: stack) ~scope:u ~inside parent keyed (conds @ binds) (List.map (rename_item rn) body))
        | TElem el ->
            let p = el.tpos in
            (* Explicit event names stay stable. #_[key] is an anonymous keyed
               element; anonymous names include the expansion site so repeated
               uses of a shared part cannot alias one another's DOM facts. *)
            let kind = match el.tkind with Some k when k <> "_" -> k | _ ->
              Printf.sprintf "%s@%d:%d/use%d" el.tag p.line p.col scope in
            if kind = "root" then error p "#root is the page's own name (its elements' parent); give the element another";
            let key, keyed =
              match el.tkey with Some k -> (k, true) | None -> (snd parent, keyed)
            in
            if not keyed then
              error p "<%s> is repeated by {for ...}: give it a key, like <%s #item[i]>" el.tag el.tag;
            let me = (str kind p, key) in
            (* order={e} (0 to 999999) orders repeated elements among themselves;
               otherwise they follow their keys *)
            let order = List.assoc_opt "order" el.tattrs in
            let place =
              match order with
              | Some (TExpr e) ->
                  { e = EBin ("+", { e = EInt (Z.mul (Z.of_int !counter) (Z.of_int 1000000)); pos = p }, e); pos = p }
              | Some _ -> error p "order takes an expression: order={...}"
              | None -> { e = EInt (Z.mul (Z.of_int !counter) (Z.of_int 1000000)); pos = p }
            in
            add "node" [ fst me; key; fst parent; snd parent; place; str el.tag p ] conds p el.tsrc;
            incr counter;
            List.iter
              (fun (a, v) ->
                let ve = match v with TStr s -> str s p | TExpr e -> e | TFlag -> str "" p in
                add "attr" [ fst me; key; str a p; ve ] conds p el.tsrc)
              (List.filter (fun (a, _) -> a <> "order") el.tattrs);
            texts me conds el.kids p el.tsrc;
            walk ~stack ~scope ~inside:true me keyed conds el.kids
        | TFor (ls, body) -> walk ~stack ~scope ~inside parent false (conds @ ls) body
        (* a {with} draws what it holds at most once, and an {if} does not repeat
           it: a key from above still names it (two elements the key cannot tell
           apart are two facts for one key: the page's key proof refuses them) *)
        | TWith (ls, body) -> walk ~stack ~scope ~inside parent keyed (conds @ ls) body
        | TIf (e, tb, eb) ->
            walk ~stack ~scope ~inside parent keyed (conds @ [ LExpr e ]) tb;
            if eb <> [] then
              walk ~stack ~scope ~inside parent keyed (conds @ [ LExpr { e = EUn ("!", e); pos = e.pos } ]) eb
        (* an element's text is its text fact (see texts) *)
        | TText s -> if (not inside) && String.trim s <> "" then error base "text outside an element: %s" (String.trim s)
        | TTextExpr e -> if not inside then error e.pos "text outside an element")
      kids
  in
  walk ~inside:false (str "root" base, { e = EInt Z.zero; pos = base }) true [] top;
  List.rev !rules

let parse_program ?(base = 0) (src : string) : decl list =
  Hashtbl.reset aliases;
  if base = 0 then Hashtbl.reset route_names;
  let starts =
    let l = ref [ 0 ] in
    String.iteri (fun i c -> if c = '\n' then l := (i + 1) :: !l) src;
    Array.of_list (List.rev !l)
  in
  let off (p : pos) = starts.(p.line - base - 1) + p.col - 1 in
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
  let toks =
    try Lexer.tokenize src with Error (q, m) when base <> 0 -> raise (Error ({ q with line = q.line + base }, m))
  in
  let toks = if base = 0 then toks else Array.map (fun (t, (q : pos)) -> (t, { q with line = q.line + base })) toks in
  let s = { toks; i = 0; expanded = 0; frames = []; slice } in
  let has_page = ref false in
  let page_pos = ref None in
  let parse_errs = ref [] in
  if base = 0 then all_errors := [];
  let is_decl_starter = function
    | KW ("input" | "state" | "view" | "output" | "init" | "next" | "fn" | "answers" | "enum") -> true
    | IDENT ("route" | "on" | "otherwise" | "first" | "always" | "eventually" | "key" | "checked"
             | "keep" | "rebuild" | "transient" | "prefer" | "own" | "clear" | "ttl" | "limit"
             | "share" | "shared" | "partition" | "use" | "export" | "param" | "type" | "newtype"
             | "refine" | "page" | "part" | "widget" | "extern" | "serve" | "from" | "to" | "test"
             | "foreign" | "promise" | "update" | "upsert" | "delete" | "add") -> true
    | _ -> false
  in
  let sync_decl s =
    let rec skip depth =
      match peek s with
      | EOF -> ()
      | SYM "{" -> advance s; skip (depth + 1)
      | SYM "}" -> advance s; if depth <= 1 then () else skip (depth - 1)
      | SYM "." when depth = 0 -> advance s
      | t when depth = 0 && is_decl_starter t -> ()
      | _ -> advance s; skip depth
    in
    if peek s <> EOF then (advance s; skip 0)
  in
  let rec loop acc =
    match (peek s, peek2 s) with
    | EOF, _ -> List.rev acc
    | _ -> (
        let before = s.i in
        try
          match (peek s, peek2 s) with
          | IDENT "page", TEMPLATE raw ->
              advance s;
              let p = pos s in
              advance s;
              has_page := true;
              if !page_pos = None then page_pos := Some p;
              loop (DPage (parse_template raw p, p) :: acc)
          | IDENT "part", IDENT _ ->
              (* [part changes-tab(p: int) { ... }]: a piece of a page, used as <changes-tab p={...}/> *)
              let p = pos s in
              advance s;
              let first = ident s in
              let rec rest acc = match peek s with SYM "-" -> advance s; rest (acc ^ "-" ^ ident s) | _ -> acc in
              let name = rest first in
              if not (String.contains name '-') then
                error p "a part's name has a - in it (like changes-tab), so it is never taken for an HTML tag: %s" name;
              expect_sym s "(";
              let params = list_until s (fun s -> let x = typed_name s "parameter" in (x, parse_type s)) ")" in
              expect_sym s ")";
              (match peek s with
               | TEMPLATE raw ->
                   let tp = pos s in
                   advance s;
                   loop (DPart (name, params, parse_template raw tp, p) :: acc)
               | t -> error (pos s) "expected { ... } (the part's elements) but found %s" (show_token t))
          | _ ->
              let d = parse_decl s in
              let more = !extra in
              extra := [];
              loop (more @ (d :: acc))
        with Error (ep, em) ->
          extra := [];
          parse_errs := (ep, em) :: !parse_errs;
          if List.length !parse_errs >= 15 then List.rev acc
          else begin
            if s.i = before then sync_decl s else sync_decl s;
            loop acc
          end)
  in
  let decls = loop [] in
  (match List.rev !parse_errs with
   | [] -> ()
   | [ (p, m) ] ->
       all_errors := [ (p, m) ];
       raise (Error (p, m))
   | ((p, m) :: rest) as all ->
       all_errors := all;
       let extras =
         String.concat "\n"
           (List.map (fun (q, msg) -> Printf.sprintf "  %s: %s" (show_pos q) msg) rest)
       in
       raise (Error (p, Printf.sprintf "%s\n\n(+ %d more parse error%s):\n%s" m (List.length rest) (if List.length rest = 1 then "" else "s") extras)));
  (* a page block declares the page's relations (unless the program does) *)
  if not !has_page then decls
  else
    let declared = List.filter_map (function DRel (_, n, _, _) -> Some n | _ -> None) decls in
    let pp = Option.value ~default:{ line = 1; col = 1 } !page_pos in
    List.filter_map
      (fun (role, n, cols) -> if List.mem n declared then None else Some (DRel (role, Lexer.intern n, cols, pp)))
      page_rels
    @ decls
