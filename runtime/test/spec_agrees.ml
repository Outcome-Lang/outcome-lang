(* The compiler translates a program's properties, keys, answers and
   aggregates into the core, and the verified checkers prove that
   translation, so a mistranslation would be proved without anyone noticing.
   This checks the translation against a reference semantics written here,
   directly over the surface language, on random programs:

   - properties (always, always next): random right-hand sides of conditions
     and required facts are printed as source text (with only the parentheses
     the grammar needs, and some more), compiled by the real parser and
     compiler, and the elaborated core property is evaluated by the core's
     own evaluator (Props.inv_check) on random facts. The reference evaluates
     the generated tree itself, with its own definitions of the operators,
     builtins and functions;
   - keys and answers: the columns the core gets are the ones named;
   - collect: a tick of the compiled program groups exactly as the reference
     does (by the other head arguments, a sorted list without duplicates).

   The reference only shares the surface grammar with the compiler (it prints
   the text the compiler parses). *)

module C = Oc_core

(* ---------- surface terms, and their meaning ---------- *)

type ty = I | S | B

type g =
  | Int of int
  | Str of string
  | Bool of bool
  | Var of string
  | Bin of string * g * g
  | Un of string * g
  | Call of string * g list
  | If of g * g * g
  | Let of string * g * g
  | Atom of string * arg list (* a required fact, only on a property's right-hand side *)
  | IntOr of g (* match int(s) with none => -1 | some(v) => v *)

and arg = AVar of string | AWild | AConst of g

type v = VI of int | VS of string | VB of bool

let fdiv x y = if y = 0 then 0 else if (x >= 0) = (y > 0) || x mod y = 0 then x / y else (x / y) - 1
let fmod x y = if y = 0 then x else x - (y * fdiv x y)

(* int(s): the digits up to the first non-digit, after an optional '-' *)
let parse_int s =
  let n = String.length s in
  let neg = n > 0 && s.[0] = '-' in
  let rec go i acc = if i < n && s.[i] >= '0' && s.[i] <= '9' then go (i + 1) ((acc * 10) + Char.code s.[i] - 48) else acc in
  let x = go (if neg then 1 else 0) 0 in
  if neg then -x else x

let escape s =
  String.concat ""
    (List.map
       (function '<' -> "&lt;" | '>' -> "&gt;" | '&' -> "&amp;" | '"' -> "&quot;" | '\'' -> "&#39;" | c -> String.make 1 c)
       (List.of_seq (String.to_seq s)))

let starts_with s p = String.length p <= String.length s && String.sub s 0 (String.length p) = p

(* the byte-string built-ins, written here from their documented meaning *)
let slice s i n =
  let lo = max i 0 and hi = min (i + n) (String.length s) in
  if lo < hi then String.sub s lo (hi - lo) else ""

(* the bytes whose character (a byte 0x00-0x7f or 0xc0-0xff begins one; the
   bytes before the first belong to none) is one of i .. i+n-1 *)
let slice_chars s i n =
  let b = Buffer.create 8 and k = ref (-1) in
  String.iter
    (fun c ->
      let x = Char.code c in
      if x < 0x80 || x > 0xbf then incr k;
      if !k >= 0 && !k >= i && !k < i + n then Buffer.add_char b c)
    s;
  Buffer.contents b

let byte s i = if i >= 0 && i < String.length s then Char.code s.[i] else -1
let from_byte n = if n >= 0 && n <= 255 then String.make 1 (Char.chr n) else ""

let find s sub from =
  let n = String.length s and m = String.length sub in
  let rec go p = if p + m > n then -1 else if String.sub s p m = sub then p else go (p + 1) in
  go (max from 0)

let repeat s n = String.concat "" (List.init (max n 0) (fun _ -> s))

(* The program's functions, as source and as their meaning. *)
let fns_src =
  {|fn f1(x: int, y: str) = if starts_with(y, "a") then x + len(y) else x * 2.
fn f2(s: str) = s ++ "!" ++ escape(s).
fn f3(x: int, z: int) = let x = z - x in x * x - z.
fn f4(b: bool, x: int) = if b then f3(x, x + 1) else f1(x, show(x)).
|}

let rec fn_meaning f args =
  match (f, args) with
  | "f1", [ VI x; VS y ] -> VI (if starts_with y "a" then x + String.length y else x * 2)
  | "f2", [ VS s ] -> VS (s ^ "!" ^ escape s)
  | "f3", [ VI x; VI z ] -> let x = z - x in VI ((x * x) - z)
  | "f4", [ VB b; VI x ] -> if b then fn_meaning "f3" [ VI x; VI (x + 1) ] else fn_meaning "f1" [ VI x; VS (string_of_int x) ]
  | "len", [ VS s ] -> VI (String.length s)
  | "show", [ VI x ] -> VS (string_of_int x)
  | "escape", [ VS s ] -> VS (escape s)
  | "lower", [ VS s ] -> VS (String.lowercase_ascii s)
  | "upper", [ VS s ] -> VS (String.uppercase_ascii s)
  | "int", [ VS s ] -> VI (parse_int s)
  | "starts_with", [ VS s; VS p ] -> VB (starts_with s p)
  | "slice", [ VS s; VI i; VI n ] -> VS (slice s i n)
  | "slice_chars", [ VS s; VI i; VI n ] -> VS (slice_chars s i n)
  | "byte", [ VS s; VI i ] -> VI (byte s i)
  | "from_byte", [ VI n ] -> VS (from_byte n)
  | "find", [ VS s; VS sub ] -> VI (find s sub 0)
  | "find", [ VS s; VS sub; VI from ] -> VI (find s sub from)
  | "repeat", [ VS s; VI n ] -> VS (repeat s n)
  | _ -> failwith ("reference: bad call " ^ f)

let rec eval env = function
  | Int n -> VI n
  | Str s -> VS s
  | Bool b -> VB b
  | Var x -> List.assoc x env
  | Un ("!", a) -> (match eval env a with VB b -> VB (not b) | _ -> assert false)
  | Un ("-", a) -> (match eval env a with VI n -> VI (-n) | _ -> assert false)
  | Un (o, _) -> failwith ("reference: bad operator " ^ o)
  | Bin (("&&" | "||") as o, a, b) -> (
      match (eval env a, eval env b) with VB x, VB y -> VB (if o = "&&" then x && y else x || y) | _ -> assert false)
  | Bin ("++", a, b) -> (match (eval env a, eval env b) with VS x, VS y -> VS (x ^ y) | _ -> assert false)
  | Bin (o, a, b) -> (
      match (o, eval env a, eval env b) with
      | "+", VI x, VI y -> VI (x + y)
      | "-", VI x, VI y -> VI (x - y)
      | "*", VI x, VI y -> VI (x * y)
      | "/", VI x, VI y -> VI (fdiv x y)
      | "%", VI x, VI y -> VI (fmod x y)
      | "==", x, y -> VB (x = y)
      | "!=", x, y -> VB (x <> y)
      | "<", VI x, VI y -> VB (x < y)
      | "<=", VI x, VI y -> VB (x <= y)
      | ">", VI x, VI y -> VB (x > y)
      | ">=", VI x, VI y -> VB (x >= y)
      | _ -> failwith ("reference: bad operator " ^ o))
  | Call (f, args) -> fn_meaning f (List.map (eval env) args)
  | If (c, a, b) -> (match eval env c with VB true -> eval env a | VB false -> eval env b | _ -> assert false)
  | Let (x, a, b) -> eval ((x, eval env a) :: env) b
  | IntOr a -> (
      match eval env a with
      | VS s -> let n = parse_int s in VI (if string_of_int n = s then n else -1)
      | _ -> assert false)
  | Atom _ -> failwith "reference: a fact inside an expression"

let core_value = function VI n -> C.VInt (Big_int_Z.big_int_of_int n) | VS s -> C.VStr s | VB b -> C.VBool b

(* A property's right-hand side: facts are looked up in [db] (the core facts
   of the tick), conditions evaluated in [env]. *)
let rec holds db env = function
  | Bin ("&&", a, b) when has_atom a || has_atom b -> holds db env a && holds db env b
  | Bin ("||", a, b) when has_atom a || has_atom b -> holds db env a || holds db env b
  | Atom (r, args) ->
      List.exists
        (fun (r', vs) ->
          r' = r
          && List.length vs = List.length args
          && List.for_all2
               (fun a v ->
                 match a with
                 | AWild -> true
                 | AVar x -> core_value (List.assoc x env) = v
                 | AConst e -> core_value (eval env e) = v)
               args vs)
        db
  | e -> eval env e = VB true

and has_atom = function
  | Atom _ -> true
  | Bin (_, a, b) -> has_atom a || has_atom b
  | _ -> false

(* ---------- printing, as the grammar reads it ---------- *)

(* Binding strength, as parser.ml parses (weakest first): if/let/fold 0,
   || 1, && 2, comparisons 3 (not associative), :: 4, + - ++ 5, * / % 6,
   unary ! - 7, calls, constants and parentheses 8. *)
let level = function
  | If _ | Let _ -> 0
  | Bin ("||", _, _) -> 1
  | Bin ("&&", _, _) -> 2
  | Bin (("==" | "!=" | "<" | "<=" | ">" | ">="), _, _) -> 3
  | Bin (("+" | "-" | "++"), _, _) -> 5
  | Bin (_, _, _) -> 6
  | Un _ -> 7
  | Int n when n < 0 -> 7
  | _ -> 8

let str_lit s =
  let b = Buffer.create 8 in
  Buffer.add_char b '"';
  String.iter
    (function
      | '"' -> Buffer.add_string b "\\\""
      | '\\' -> Buffer.add_string b "\\\\"
      | '\n' -> Buffer.add_string b "\\n"
      | '\t' -> Buffer.add_string b "\\t"
      | c -> Buffer.add_char b c)
    s;
  Buffer.add_char b '"';
  Buffer.contents b

(* [need]: the weakest level that may stand here without parentheses; some
   redundant parentheses are added at random *)
let rec pr need e =
  let s =
    match e with
    | Int n -> string_of_int n
    | Str s -> str_lit s
    | Bool b -> string_of_bool b
    | Var x -> x
    | Un (o, a) -> o ^ " " ^ pr 7 a
    | Bin (o, a, b) ->
        let l = level e in
        (* left-associative at its level; comparisons take operands of level 4 or more *)
        let la, lb = if l = 3 then (4, 4) else (l, l + 1) in
        pr la a ^ " " ^ o ^ " " ^ pr lb b
    | Call (f, args) -> f ^ "(" ^ String.concat ", " (List.map (pr 0) args) ^ ")"
    | IntOr a -> "(match int(" ^ pr 0 a ^ ") with none => -1 | some(v) => v)"
    | If (c, a, b) -> "if " ^ pr 0 c ^ " then " ^ pr 0 a ^ " else " ^ pr 0 b
    | Let (x, a, b) -> "let " ^ x ^ " = " ^ pr 0 a ^ " in " ^ pr 0 b
    | Atom (r, args) ->
        r ^ "(" ^ String.concat ", " (List.map (function AWild -> "_" | AVar x -> x | AConst c -> pr 0 c) args) ^ ")"
  in
  if level e < need || Random.int 8 = 0 then "(" ^ s ^ ")" else s

(* ---------- random terms ---------- *)

let pick l = List.nth l (Random.int (List.length l))
let strings = [ ""; "a"; "ab"; "A"; "<b>"; "-1"; "12x"; "x\"y"; "a\\b"; "\n"; "'&"; "a,b,"; "\xc3\xa9t\xc3\xa9" ]

(* [vars]: the variables in scope, with their types *)
let rec gen vars t d =
  let leaf () =
    let mine = List.filter (fun (_, t') -> t' = t) vars in
    if mine <> [] && Random.bool () then Var (fst (pick mine))
    else match t with I -> Int (Random.int 7 - 3) | S -> Str (pick strings) | B -> Bool (Random.bool ())
  in
  if d = 0 then leaf ()
  else
    let sub t = gen vars t (d - 1) in
    let choices =
      match t with
      | I ->
          [ (fun () -> Bin (pick [ "+"; "-"; "*"; "/"; "%" ], sub I, sub I));
            (fun () -> Un ("-", sub I));
            (fun () -> Call ("len", [ sub S ]));
            (fun () -> Call ("byte", [ sub S; sub I ]));
            (fun () -> Call ("find", [ sub S; sub S ]));
            (fun () -> Call ("find", [ sub S; sub S; sub I ]));
            (fun () -> IntOr (sub S));
            (fun () -> Call ("f1", [ sub I; sub S ]));
            (fun () -> Call ("f3", [ sub I; sub I ]));
            (fun () -> Call ("f4", [ sub B; sub I ])) ]
      | S ->
          [ (fun () -> Bin ("++", sub S, sub S));
            (fun () -> Call ("show", [ sub I ]));
            (fun () -> Call (pick [ "escape"; "lower"; "upper"; "f2" ], [ sub S ]));
            (fun () -> Call (pick [ "slice"; "slice_chars" ], [ sub S; sub I; sub I ]));
            (fun () -> Call ("from_byte", [ Bin ("+", sub I, Int (pick [ 0; 40; 97; 250 ])) ]));
            (* a small count, so repeats inside repeats stay small *)
            (fun () -> Call ("repeat", [ sub S; Bin ("%", sub I, Int 4) ])) ]
      | B ->
          [ (fun () -> Bin (pick [ "&&"; "||" ], sub B, sub B));
            (fun () -> Un ("!", sub B));
            (fun () -> Bin (pick [ "=="; "!="; "<"; "<="; ">"; ">=" ], sub I, sub I));
            (fun () -> Bin (pick [ "=="; "!=" ], sub S, sub S));
            (fun () -> Bin (pick [ "=="; "!=" ], sub B, sub B));
            (fun () -> Call ("starts_with", [ sub S; sub S ])) ]
    in
    let compound =
      [ (fun () -> If (sub B, sub t, sub t));
        (fun () ->
          (* sometimes shadowing a column *)
          let x, tx = pick [ ("t", I); ("u", S); ("a", I); ("b", S) ] in
          Let (x, gen vars tx (d - 1), gen ((x, tx) :: List.remove_assoc x vars) t (d - 1))) ]
    in
    if Random.int 4 = 0 then leaf () else (pick (choices @ compound)) ()

(* a right-hand side: conditions on the subject's columns combined with facts
   v(x: int, y: str) and w(n: int) that must exist *)
let rec gen_rhs cols d =
  let atom () =
    let arg t =
      let mine = List.filter (fun (_, t') -> t' = t) cols in
      match Random.int 3 with
      | 0 -> AWild
      | 1 when mine <> [] -> AVar (fst (pick mine))
      | _ -> AConst (match t with I -> Int (Random.int 5 - 2) | _ -> Str (pick [ "a"; "ab"; "" ]))
    in
    if Random.bool () then Atom ("v", [ arg I; arg S ]) else Atom ("w", [ arg I ])
  in
  if d = 0 then (if Random.bool () then atom () else gen cols B 3)
  else
    match Random.int 4 with
    | 0 -> Bin ("&&", gen_rhs cols (d - 1), gen_rhs cols (d - 1))
    | 1 -> Bin ("||", gen_rhs cols (d - 1), gen_rhs cols (d - 1))
    | 2 -> atom ()
    | _ -> gen cols B 3

(* ---------- properties ---------- *)

let header =
  {|input ev(rid: int)
view p(a: int, b: str, c: bool)
view v(x: int, y: str)
view w(n: int)
state st(a: int, b: str, c: bool)
p(1, "a", true) :- ev(_).
v(1, "a") :- ev(_).
w(1) :- ev(_).
next st(1, "a", true) :- ev(_).
|}
  ^ fns_src

let random_db () =
  let some n f = List.init (Random.int n) (fun _ -> f ()) in
  some 4 (fun () -> ("v", [ C.VInt (Big_int_Z.big_int_of_int (Random.int 5 - 2)); C.VStr (pick [ "a"; "ab"; "" ]) ]))
  @ some 3 (fun () -> ("w", [ C.VInt (Big_int_Z.big_int_of_int (Random.int 5 - 2)) ]))

let random_subject () = [ VI (Random.int 7 - 3); VS (pick strings); VB (Random.bool ()) ]

let line_of src = Scanf.sscanf src "line %d:" Fun.id

let props_round () =
  (* each property: its relation, whether it is [always next], the column
     names (None: _), and the right-hand side *)
  let one () =
    let next = Random.int 4 = 0 in
    let names = List.map (fun x -> if Random.int 6 = 0 then None else Some x) [ "a"; "b"; "c" ] in
    let cols = List.filter_map Fun.id (List.map2 (fun n t -> Option.map (fun x -> (x, t)) n) names [ I; S; B ]) in
    let rhs = gen_rhs cols 3 in
    ((if next then "st" else "p"), next, names, rhs)
  in
  let props = List.init 25 (fun _ -> one ()) in
  let first = List.length (String.split_on_char '\n' header) in
  let text (rel, next, names, rhs) =
    Printf.sprintf "always %s%s(%s) => %s." (if next then "next " else "") rel
      (String.concat ", " (List.map (function Some x -> x | None -> "_") names))
      (pr 0 rhs)
  in
  let src = header ^ String.concat "\n" (List.map text props) ^ "\n" in
  let p =
    try Elab.compile ~file:"spec.ol" src
    with Ast.Error (pos, msg) ->
      Printf.printf "spec: the compiler rejects a generated program at %s: %s\n%s\n" (Ast.show_pos pos) msg src;
      exit 1
  in
  let cs = p.Elab.core_spec in
  let core_of line =
    let all = cs.Elab.cs_props @ cs.Elab.cs_next in
    match List.find_opt (fun (s, _) -> String.length s > 5 && String.sub s 0 5 = "line " && line_of s = line) all with
    | Some (_, rp) -> rp
    | None -> Printf.printf "spec: no core property for line %d\n" line; exit 1
  in
  let checked = ref 0 in
  List.iteri
    (fun i ((_, _, names, rhs) as d) ->
      let line = first + i in
      let rel, cp = core_of line in
      for _ = 1 to 30 do
        let db = C.norm (random_db ()) in
        let vs = random_subject () in
        let env = List.concat (List.map2 (fun n v -> match n with Some x -> [ (x, v) ] | None -> []) names vs) in
        let want = try holds db env rhs with Division_by_zero -> assert false in
        let got = C.inv_check [ (rel, cp) ] db [ (rel, List.map core_value vs) ] in
        incr checked;
        if want <> got then begin
          Printf.printf "spec: property translated wrongly:\n  %s\n  core: %s\n  fact %s(%s), facts %s\n  reference: %b, core: %b\n"
            (text d) (Coreshow.prop (rel, cp)) rel
            (String.concat ", " (List.map (fun v -> Coreshow.value (core_value v)) vs))
            (String.concat " " (List.map Zint.show_fact db)) want got;
          exit 1
        end
      done)
    props;
  !checked

(* ---------- keys and answers ---------- *)

let keys_round () =
  let cols = [ "k1"; "k2"; "k3"; "k4" ] in
  let rels = [ "q1"; "q2"; "q3" ] in
  let decl r = Printf.sprintf "state %s(k1: int, k2: str, k3: int, k4: bool)" r in
  let shuffle l = List.map snd (List.sort compare (List.map (fun x -> (Random.bits (), x)) l)) in
  let keys = List.map (fun r -> (r, List.filteri (fun _ _ -> Random.bool ()) (shuffle cols))) rels in
  let keys = List.filter (fun (_, ks) -> ks <> []) keys in
  let src_rel = pick rels and src_col = pick [ "k1"; "k3" ] in
  let targets = List.map (fun r -> (r, pick [ "k1"; "k3" ])) (List.filteri (fun _ _ -> Random.bool ()) rels) in
  let targets = if targets = [] then [ ("q2", "k1") ] else targets in
  let src =
    String.concat "\n" (List.map decl rels)
    ^ "\n"
    ^ String.concat "\n" (List.map (fun (r, ks) -> Printf.sprintf "key %s(%s)." r (String.concat ", " ks)) keys)
    ^ Printf.sprintf "\nanswers %s(%s) by %s.\n" src_rel src_col
        (String.concat ", " (List.map (fun (r, c) -> Printf.sprintf "%s(%s)" r c) targets))
  in
  let p = Elab.compile ~file:"keys.ol" src in
  let index c = let rec go i = function [] -> -1 | x :: r -> if x = c then i else go (i + 1) r in go 0 cols in
  let core_keys = p.Elab.keys @ p.Elab.state_keys @ p.Elab.core_spec.Elab.cs_keys in
  List.iter
    (fun (r, ks) ->
      let want = List.sort compare (List.map index ks) in
      match List.assoc_opt r core_keys with
      | Some got when List.sort compare got = want -> ()
      | got ->
          Printf.printf "spec: key %s(%s) became %s\n" r (String.concat ", " ks)
            (match got with Some g -> String.concat "," (List.map string_of_int g) | None -> "nothing");
          exit 1)
    keys;
  let core_answers =
    p.Elab.answers @ List.map (fun ((s, k), t) -> (s, k, t)) p.Elab.core_spec.Elab.cs_answers
  in
  let want = (src_rel, index src_col, List.map (fun (r, c) -> (r, index c)) targets) in
  if not (List.mem want core_answers) then begin
    Printf.printf "spec: answers %s(%s) translated wrongly\n%s\n" src_rel src_col src;
    exit 1
  end

(* ---------- share ... to viewer by ---------- *)

(* a relation shared by scope: the core gets the viewer and the index of the
   column named, wherever it is *)
let share_round () =
  let cols = List.sort (fun _ _ -> if Random.bool () then 1 else -1) [ ("l", "str"); ("a", "int"); ("b", "int"); ("c", "bool") ] in
  let src =
    Printf.sprintf "input ws_msg(rid: int, conn: int, text: str)\nstate viewer(conn: int, l: str)\nstate pl(%s)\nshare pl to viewer by l.\nshare viewer.\n"
      (String.concat ", " (List.map (fun (n, t) -> n ^ ": " ^ t) cols))
  in
  let p = Elab.compile ~file:"share.ol" src in
  let want = let rec go i = function [] -> -1 | (n, _) :: r -> if n = "l" then i else go (i + 1) r in go 0 cols in
  match List.assoc_opt "pl" p.Elab.scopes with
  | Some ("viewer", i) when i = want ->
      if not (List.mem_assoc "viewer" p.Elab.shares && List.mem_assoc "pl" p.Elab.shares) then begin
        Printf.printf "spec: share lost a relation\n%s\n" src;
        exit 1
      end
  | got ->
      Printf.printf "spec: share pl to viewer by l became %s\n%s\n"
        (match got with Some (v, i) -> Printf.sprintf "(%s, column %d)" v i | None -> "nothing") src;
      exit 1

(* ---------- collect ---------- *)

let collect_src =
  {|input ev(rid: int)
state q(a: int, b: str, c: bool)
output agg(rid: int, a: int, l: list<(str, bool)>)
output cnt(rid: int, n: list<int>)
agg(rid, a, collect((b, c))) :- ev(rid), q(a, b, c).
cnt(rid, collect(a)) :- ev(rid), q(a, _, true).
|}

let collect_round (p : Elab.program) =
  let q = List.init (Random.int 12) (fun _ -> (Random.int 4, pick [ "a"; "b"; ""; "ab" ], Random.bool ())) in
  let state = C.norm (List.map (fun (a, b, c) -> ("q", [ C.VInt (Big_int_Z.big_int_of_int a); C.VStr b; C.VBool c ])) q) in
  let rid = C.VInt (Big_int_Z.big_int_of_int 7) in
  match C.tick 1000 p.Elab.prog state [ ("ev", [ rid ]) ] with
  | None -> Printf.printf "spec: collect tick ran out of fuel\n"; exit 1
  | Some (_, outs) ->
      let uniq l = List.sort_uniq compare l in
      let want_agg =
        List.map
          (fun a ->
            let l = uniq (List.filter_map (fun (a', b, c) -> if a' = a then Some (b, c) else None) q) in
            ("agg", [ rid; C.VInt (Big_int_Z.big_int_of_int a);
                      List.fold_right (fun (b, c) acc -> C.VCons (C.VPair (C.VStr b, C.VBool c), acc)) l C.VNil ]))
          (uniq (List.map (fun (a, _, _) -> a) q))
      in
      let ns = uniq (List.filter_map (fun (a, _, c) -> if c then Some a else None) q) in
      let want_cnt =
        if ns = [] then []
        else [ ("cnt", [ rid; List.fold_right (fun n acc -> C.VCons (C.VInt (Big_int_Z.big_int_of_int n), acc)) ns C.VNil ]) ]
      in
      let want = List.sort compare (want_agg @ want_cnt) in
      let got = List.sort compare (List.filter (fun (r, _) -> r = "agg" || r = "cnt") outs) in
      if want <> got then begin
        Printf.printf "spec: collect differs on %s\n  reference: %s\n  core: %s\n"
          (String.concat " " (List.map Zint.show_fact state))
          (String.concat " " (List.map Zint.show_fact want))
          (String.concat " " (List.map Zint.show_fact got));
        exit 1
      end

(* ---------- page templates ----------

   A random template over the state it(i: int, t: str, d: bool), printed as
   a page block and compiled; a tick of the compiled program makes the page's
   node, text and attr facts, from which the page is rebuilt as a tree. The
   reference builds the tree straight from the template, by docs/language.md's
   rules: an element per {for} solution, siblings in template order and
   repeated ones by key, an element's text from its own pieces (runs of white
   space one space, the ends trimmed, white space across a line break left
   out, a space before a child element kept), and text under {if} its own. *)

type item =
  | Elem of string * string option * g option * (string * attrv) list * item list
      (* tag, #name, [key], attributes, children *)
  | Lit of string (* raw text, white space and line breaks included *)
  | TxtE of g (* {expr}, a string *)
  | IfT of g * item list (* {if cond} ... {/if} *)
  | ForT of item list (* {for it(i, t, d)} ... {/for} *)

and attrv = AStr of string | AExpr of g | AFlag

type dom = D of string * (string * string) list * string option * dom list

let loop_vars = [ ("i", I); ("t", S); ("d", B) ]

let rec gen_items ~vars ~in_for ~names d : item list =
  let n = 1 + Random.int 3 in
  List.concat
    (List.init n (fun _ ->
         let sep = if Random.int 3 = 0 then [ Lit (pick [ "\n  "; "\n"; " \n " ]) ] else [] in
         sep
         @
         if d = 0 then [ gen_elem ~vars ~in_for ~names 0 ]
         else
           match Random.int 6 with
           | 0 when vars = [] -> [ ForT [ gen_elem ~vars:loop_vars ~in_for:true ~names (d - 1) ] ]
           | 1 -> [ IfT (gen vars B 2, [ gen_elem ~vars ~in_for ~names (d - 1) ]) ]
           | _ -> [ gen_elem ~vars ~in_for ~names (d - 1) ]))

(* An element: directly under a {for}, it needs a key (i, or a function of
   it); its text is either its own pieces or a pair of complementary {if}s *)
and gen_elem ~vars ~in_for ~names d =
  let tag = pick [ "div"; "span"; "p"; "b"; "li"; "ul" ] in
  incr names;
  let name = if in_for || Random.bool () then Some (Printf.sprintf "k%d" !names) else None in
  let key =
    if in_for then Some (pick [ Var "i"; Bin ("*", Var "i", Int 10); Bin ("+", Var "i", Int 100) ])
    else if vars = [] && name <> None && Random.int 3 = 0 then Some (Int (Random.int 50))
    else None
  in
  let attrs =
    List.filteri
      (fun _ _ -> Random.bool ())
      [ ("class", if Random.bool () then AStr (pick [ "x"; "a b"; "" ]) else AExpr (gen vars S 2));
        ("title", AExpr (gen vars S 1));
        ("hidden", AFlag) ]
  in
  let text =
    match Random.int 4 with
    | 0 -> []
    | 1 -> let c = gen vars B 2 in [ IfT (c, [ Lit (pick [ "yes"; " y  es " ]) ]); IfT (Un ("!", c), [ TxtE (gen vars S 2) ]) ]
    | _ ->
        List.init (1 + Random.int 3) (fun _ ->
            if Random.bool () then Lit (pick [ "hi"; "a  b"; " c "; "ok "; "\n x" ]) else TxtE (gen vars S 2))
  in
  let kids = if d = 0 then [] else gen_items ~vars ~in_for:false ~names (d - 1) in
  (* text pieces and child elements, interleaved *)
  let mixed = List.sort (fun _ _ -> if Random.bool () then 1 else -1) (text @ kids) in
  Elem (tag, name, key, attrs, mixed)

let rec pr_items items = String.concat "" (List.map pr_item items)

and pr_item = function
  | Lit s -> s
  | TxtE e -> "{" ^ pr 0 e ^ "}"
  | IfT (c, body) -> "{if " ^ pr 0 c ^ "}" ^ pr_items body ^ "{/if}"
  | ForT body -> "{for it(i, t, d)}" ^ pr_items body ^ "{/for}"
  | Elem (tag, name, key, attrs, kids) ->
      let name = match (name, key) with
        | Some n, Some k -> " #" ^ n ^ "[" ^ pr 0 k ^ "]"
        | Some n, None -> " #" ^ n
        | None, Some _ -> assert false
        | None, None -> ""
      in
      let attr (a, v) = " " ^ a ^ match v with AStr s -> "=\"" ^ s ^ "\"" | AExpr e -> "={" ^ pr 0 e ^ "}" | AFlag -> "" in
      "<" ^ tag ^ name ^ String.concat "" (List.map attr attrs) ^ ">" ^ pr_items kids ^ "</" ^ tag ^ ">"

(* the text of an element from its pieces (docs/language.md, "Pages drawn from facts") *)
let text_of env (kids : item list) : string option =
  let rec merge = function Lit a :: Lit b :: r -> merge (Lit (a ^ b) :: r) | x :: r -> x :: merge r | [] -> [] in
  let is_ws c = c = ' ' || c = '\n' || c = '\t' || c = '\r' in
  let squeeze s =
    let b = Buffer.create 8 and sp = ref false in
    String.iter (fun c -> if is_ws c then sp := true else (if !sp then Buffer.add_char b ' '; sp := false; Buffer.add_char b c)) s;
    if !sp then Buffer.add_char b ' ';
    Buffer.contents b
  in
  let layout s = String.for_all is_ws s && String.contains s '\n' in
  let kids = merge kids in
  let pieces =
    List.filter_map
      (function Lit s when not (layout s) -> Some (`L (squeeze s)) | TxtE e -> Some (`E e) | _ -> None)
      kids
  in
  let has_child = List.exists (function Elem _ -> true | _ -> false) kids in
  let strip_l s = if s <> "" && s.[0] = ' ' then String.sub s 1 (String.length s - 1) else s in
  let strip_r s = let k = String.length s in if k > 0 && s.[k - 1] = ' ' then String.sub s 0 (k - 1) else s in
  let pieces = match pieces with `L s :: r -> `L (strip_l s) :: r | l -> l in
  let pieces = if has_child then pieces else match List.rev pieces with `L s :: r -> List.rev (`L (strip_r s) :: r) | _ -> pieces in
  let pieces = List.filter (function `L "" -> false | _ -> true) pieces in
  if pieces = [] then None
  else Some (String.concat "" (List.map (function `L s -> s | `E e -> (match eval env e with VS s -> s | _ -> assert false)) pieces))

(* the reference page: [rows] are the it facts, sorted by i *)
let rec ref_items env rows (items : item list) : dom list =
  (* each template site's instances in order; a {for}'s by key *)
  List.concat_map
    (function
      | Elem (tag, _, key, attrs, kids) as _el ->
          let attrs =
            List.sort compare
              (List.map (fun (a, v) -> (a, match v with AStr s -> s | AFlag -> "" | AExpr e -> (match eval env e with VS s -> s | _ -> assert false))) attrs)
          in
          (* text: its own pieces, or the text under one of its {if}s *)
          let own = text_of env kids in
          let under_if =
            List.filter_map
              (function IfT (c, body) when eval env c = VB true -> text_of env body | _ -> None)
              kids
          in
          let text = match (own, under_if) with Some s, [] -> Some s | None, [ s ] -> Some s | None, [] -> None | _ -> Some "<several>" in
          ignore key;
          [ D (tag, attrs, text, ref_items env rows kids) ]
      | IfT (c, body) -> if eval env c = VB true then ref_items env rows (List.filter (function Elem _ | IfT _ | ForT _ -> true | _ -> false) body) else []
      | ForT body ->
          (* instances of each element of the body, site by site, by key *)
          List.concat_map
            (fun it ->
              match it with
              | Elem (_, _, Some k, _, _) ->
                  let inst = List.map (fun (i, t, d) -> let env = [ ("i", VI i); ("t", VS t); ("d", VB d) ] in (eval env k, ref_items env rows [ it ])) rows in
                  List.concat_map snd (List.sort (fun (a, _) (b, _) -> compare a b) inst)
              | _ -> [])
            body
      | _ -> [])
    items

(* the page the facts describe *)
let page_of (outs : C.db) : dom list =
  let s = function C.VStr s -> s | _ -> assert false and n = function C.VInt z -> Big_int_Z.int_of_big_int z | _ -> assert false in
  let nodes = List.filter_map (function ("node", [ k; key; p; pk; pos; tag ]) -> Some (s k, n key, s p, n pk, n pos, s tag) | _ -> None) outs in
  let rec kids (pk, pkey) =
    let mine = List.filter (fun (_, _, p, q, _, _) -> p = pk && q = pkey) nodes in
    let mine = List.sort (fun (_, k1, _, _, p1, _) (_, k2, _, _, p2, _) -> compare (p1, k1) (p2, k2)) mine in
    List.map
      (fun (k, key, _, _, _, tag) ->
        let texts = List.filter_map (function ("text", [ k'; key'; v ]) when s k' = k && n key' = key -> Some (s v) | _ -> None) outs in
        let text = match texts with [] -> None | [ t ] -> Some t | _ -> Some "<several>" in
        let attrs = List.sort compare (List.filter_map (function ("attr", [ k'; key'; a; v ]) when s k' = k && n key' = key -> Some (s a, s v) | _ -> None) outs) in
        D (tag, attrs, text, kids (k, key)))
      mine
  in
  kids ("root", 0)

let rec show_dom (D (tag, attrs, text, kids)) =
  Printf.sprintf "<%s%s>%s%s</%s>" tag
    (String.concat "" (List.map (fun (a, v) -> Printf.sprintf " %s=%S" a v) attrs))
    (match text with Some t -> Printf.sprintf "%S" t | None -> "")
    (String.concat "" (List.map show_dom kids)) tag

let template_round () =
  let names = ref 0 in
  let items = gen_items ~vars:[] ~in_for:false ~names 3 in
  let src = "state it(i: int, t: str, d: bool)\n" ^ fns_src ^ "page {\n" ^ pr_items items ^ "\n}\n" in
  match Elab.compile ~file:"page.ol" src with
  | exception Ast.Error (pos, msg) ->
      Printf.printf "spec: the compiler rejects a generated page at %s: %s\n%s\n" (Ast.show_pos pos) msg src;
      exit 1
  | p ->
      for _ = 1 to 20 do
        let rows = List.sort_uniq (fun (a, _, _) (b, _, _) -> compare a b) (List.init (Random.int 4) (fun _ -> (Random.int 5, pick strings, Random.bool ()))) in
        let state = C.norm (List.map (fun (i, t, d) -> ("it", [ C.VInt (Big_int_Z.big_int_of_int i); C.VStr t; C.VBool d ])) rows) in
        match C.tick 1000 p.Elab.prog state [] with
        | None -> Printf.printf "spec: page tick ran out of fuel\n"; exit 1
        | Some (_, outs) ->
            let want = ref_items [] rows items and got = page_of outs in
            if want <> got then begin
              Printf.printf "spec: page differs\n%s\n  state: %s\n  reference: %s\n  core:      %s\n" src
                (String.concat " " (List.map Zint.show_fact state))
                (String.concat "" (List.map show_dom want)) (String.concat "" (List.map show_dom got));
              exit 1
            end
      done

let () =
  Random.init 11;
  Elab.proving := false;
  let rounds = match Sys.getenv_opt "SPEC_ROUNDS" with Some n -> int_of_string n | None -> 60 in
  let n = ref 0 in
  for _ = 1 to rounds do n := !n + props_round () done;
  Printf.printf "spec: %d random properties (always and always next) agree with the reference on %d facts\n"
    (rounds * 25) !n;
  for _ = 1 to rounds * 4 do keys_round () done;
  Printf.printf "spec: %d random key and answers declarations name the right columns\n" (rounds * 4);
  for _ = 1 to 50 do share_round () done;
  print_endline "spec: share ... to viewer by names the right column, wherever it is";
  let p = Elab.compile ~file:"collect.ol" collect_src in
  for _ = 1 to 2000 do collect_round p done;
  print_endline "spec: collect groups 2000 random states as the reference does";
  for _ = 1 to rounds * 5 do template_round () done;
  Printf.printf "spec: %d random page templates draw the page the reference draws, on 20 states each\n" (rounds * 5)
