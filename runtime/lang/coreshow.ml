(* Exact printing of the core language, for `ol check --show-core`.

   The compiler is untrusted, and so is its translation of a program's
   properties, keys, answers and eventually statements into the core: the
   verified checkers prove what they are handed. These printers show exactly
   that, nothing elided (unlike the messages' printers, which shorten long
   strings and hide what a reader of an error does not need). Every binary
   operation is parenthesized, so the grouping is the core's own, and
   variables keep their core names (an expression the compiler named starts
   with %). *)

module C = Oc_core

let rec ty = function
  | C.TUnit -> "unit"
  | C.TBool -> "bool"
  | C.TInt -> "int"
  | C.TStr -> "str"
  | C.TProd (a, b) -> "(" ^ ty a ^ ", " ^ ty b ^ ")"
  | C.TSum (a, b) -> "(" ^ ty a ^ " + " ^ ty b ^ ")"
  | C.TList t -> "list<" ^ ty t ^ ">"

(* A string with ol's escapes; other control bytes as \xNN (which ol's lexer
   does not read: they only come from the platform or computed values). *)
let str s =
  let b = Buffer.create (String.length s + 2) in
  Buffer.add_char b '"';
  String.iter
    (fun c ->
      match c with
      | '"' -> Buffer.add_string b "\\\""
      | '\\' -> Buffer.add_string b "\\\\"
      | '\n' -> Buffer.add_string b "\\n"
      | '\t' -> Buffer.add_string b "\\t"
      | c when Char.code c < 32 || Char.code c = 127 -> Buffer.add_string b (Printf.sprintf "\\x%02x" (Char.code c))
      | c -> Buffer.add_char b c)
    s;
  Buffer.add_char b '"';
  Buffer.contents b

let rec value = function
  | C.VUnit -> "()"
  | C.VBool b -> string_of_bool b
  | C.VInt z -> Big_int_Z.string_of_big_int z
  | C.VStr s -> str s
  | C.VPair (a, b) -> "(" ^ value a ^ ", " ^ value b ^ ")"
  | C.VInl a -> "inl(" ^ value a ^ ")"
  | C.VInr a -> "inr(" ^ value a ^ ")"
  | C.VNil -> "[]"
  | C.VCons _ as l ->
      let rec items = function C.VCons (h, t) -> value h :: items t | _ -> [] in
      "[" ^ String.concat ", " (items l) ^ "]"

let unop = function
  | C.ONot -> "!"
  | C.ONeg -> "-"
  | C.OStrLen -> "len"
  | C.OShow -> "show"
  | C.OEscape -> "escape"
  | C.OJoin -> "join"
  | C.OParseInt -> "int"
  | C.OChars -> "chars"
  | C.OLower -> "lower"
  | C.OUpper -> "upper"
  | C.OCharLen -> "length"
  | C.OFromByte -> "from_byte"
  | C.ORev -> "rev"
  | C.OSha256 -> "sha256"

let binop = function
  | C.OAdd -> "+" | C.OSub -> "-" | C.OMul -> "*" | C.ODiv -> "/" | C.OMod -> "%"
  | C.OLt -> "<" | C.OLe -> "<=" | C.OEq -> "==" | C.OAnd -> "&&" | C.OOr -> "||"
  | C.OConcat -> "++" | C.OPrefix -> "starts_with"
  | C.OSlice -> "slice" | C.OByte -> "byte" | C.OFind -> "find" | C.OSplit -> "split" | C.ORepeat -> "repeat"
  | C.OSliceChars -> "slice_chars"
  | C.OHmac -> "hmac_sha256" | C.OPwHash -> "password_hash"

(* [un] and [bin] print an operation given its printed operands, the same way
   for expressions and terms. [OPrefix (a, b)]: [a] is a prefix of [b], which
   ol writes [starts_with(b, a)]. *)
let un o a = match o with C.ONot | C.ONeg -> unop o ^ a | _ -> unop o ^ "(" ^ a ^ ")"

let bin o a b =
  match o with
  | C.OPrefix -> "starts_with(" ^ b ^ ", " ^ a ^ ")"
  | C.OSlice | C.OSliceChars | C.OByte | C.OFind | C.OSplit | C.ORepeat | C.OHmac | C.OPwHash ->
      binop o ^ "(" ^ a ^ ", " ^ b ^ ")"
  | _ -> "(" ^ a ^ " " ^ binop o ^ " " ^ b ^ ")"

let rec expr = function
  | C.EVar x -> x
  | C.EConst (v, _) -> value v
  | C.EUn (o, a) -> un o (expr a)
  | C.EBin (o, a, b) -> bin o (expr a) (expr b)
  | C.EPair (a, b) -> "(" ^ expr a ^ ", " ^ expr b ^ ")"
  | C.EFst a -> expr a ^ ".0"
  | C.ESnd a -> expr a ^ ".1"
  | C.EInl (_, a) -> "inl(" ^ expr a ^ ")"
  | C.EInr (_, a) -> "inr(" ^ expr a ^ ")"
  | C.ECase (e, x, a, y, b) -> "(case " ^ expr e ^ " of inl " ^ x ^ " => " ^ expr a ^ " | inr " ^ y ^ " => " ^ expr b ^ ")"
  | C.EIf (c, a, b) -> "(if " ^ expr c ^ " then " ^ expr a ^ " else " ^ expr b ^ ")"
  | C.ELet (x, a, b) -> "(let " ^ x ^ " = " ^ expr a ^ " in " ^ expr b ^ ")"
  | C.ENil t -> "nil<" ^ ty t ^ ">"
  | C.ECons (a, b) -> "(" ^ expr a ^ " :: " ^ expr b ^ ")"
  | C.EFold (l, i, x, acc, b) -> "(fold " ^ expr l ^ " from " ^ expr i ^ " with (" ^ x ^ ", " ^ acc ^ ") => " ^ expr b ^ ")"

let pat = function C.PVar x -> x | C.PWild -> "_" | C.PConst v -> value v

(* An opaque term [TE (x, e, a)] (Props.v, [opaque]): [e] is an expression
   under [let]s that take its free variables out of the tuple [a]. Its free
   variables with their terms, and the expression. *)
let te_parts (e : C.expr) (a : C.tm) : (string * C.tm) list * C.expr =
  let rec comps = function C.TPr (t, rest) -> t :: comps rest | _ -> [] in
  let rec strip ys = function
    | C.ELet (y, C.EFst (C.EVar _), C.ELet (_, C.ESnd (C.EVar _), rest)) -> strip (y :: ys) rest
    | e -> (List.rev ys, e)
  in
  let ys, body = strip [] e in
  let ts = comps a in
  if List.length ys = List.length ts then (List.combine ys ts, body) else ([], e)

(* how an opaque term reads: a function the compiler inlined is called by its
   name (its parameters are named [%.f.p]); anything else is its expression *)
let te_show (show : C.tm -> string) (e : C.expr) (a : C.tm) : string =
  let args, body = te_parts e a in
  let fn_param y =
    match String.split_on_char '.' y with
    | [ "%"; f; p ] -> Some (f, p)
    | _ -> None
  in
  let fs = List.map (fun (y, _) -> fn_param y) args in
  match fs with
  | Some (f, _) :: _ when List.for_all (function Some (g, _) -> g = f | None -> false) fs -> (
      match args with
      | [ (_, t) ] -> f ^ "(" ^ show t ^ ")"
      | _ ->
          f ^ "(" ^ String.concat ", "
            (List.map2 (fun (_, t) p -> (match p with Some (_, p) -> p ^ ": " | None -> "") ^ show t) args fs) ^ ")")
  | _ ->
      let where = List.map (fun (y, t) -> y ^ " = " ^ show t) args in
      "{" ^ expr body ^ (if where = [] then "" else " where " ^ String.concat ", " where) ^ "}"

let atom r ps = r ^ "(" ^ String.concat ", " ps ^ ")"

let literal = function
  | C.LPos (r, ps) -> atom r (List.map pat ps)
  | C.LNeg (r, ps) -> "not " ^ atom r (List.map pat ps)
  | C.LBind (x, e) -> x ^ " = " ^ expr e
  | C.LGuard e -> expr e
  | C.LIn (x, e) -> x ^ " in " ^ expr e

let rec pf = function
  | C.PfGuard e -> expr e
  | C.PfAtom (r, ps) -> atom r (List.map pat ps)
  | C.PfAnd (a, b) -> "(" ^ pf a ^ " && " ^ pf b ^ ")"
  | C.PfOr (a, b) -> "(" ^ pf a ^ " || " ^ pf b ^ ")"

let prop ?(next = false) (r, (p : C.prop)) =
  Printf.sprintf "always %s%s => %s" (if next then "next " else "") (atom r p.C.pvars0) (pf p.C.pbody)

let rule (r : C.rule) =
  let args = List.map expr r.C.head_args @ match r.C.ragg with Some e -> [ "collect(" ^ expr e ^ ")" ] | None -> [] in
  Printf.sprintf "%s%s :- %s." (match r.C.rwhen with C.Next -> "next " | C.Now -> "") (atom r.C.head args)
    (String.concat ", " (List.map literal r.C.body))

(* [cols r] names relation [r]'s columns, by position *)
let col cols r i = match List.nth_opt (cols r) i with Some c -> c | None -> "#" ^ string_of_int i

let key cols (r, ks) =
  if ks = [] then Printf.sprintf "at most one %s fact per tick" r
  else "key " ^ atom r (List.map (col cols r) ks)

let answers cols ((src, k), targets) =
  Printf.sprintf "answers %s by %s" (atom src [ col cols src k ])
    (String.concat " || " (List.map (fun (t, kt) -> atom t [ col cols t kt ]) targets))

(* Terms of an eventually statement: atom [AF (0, i)] is the source fact's
   column [i] (named by [vars]), [AF (1, 0)] the tick's time. *)
let rec tm vars = function
  | C.TA (C.AF (0, i)) -> (match List.nth_opt vars i with Some x -> x | None -> "#" ^ string_of_int i)
  | C.TA (C.AF (1, 0)) -> "now"
  | C.TA (C.AF (j, i)) -> Printf.sprintf "#%d.%d" j i
  | C.TA (C.AV x) -> x
  | C.TA (C.AH i) -> "head." ^ string_of_int i
  | C.TA (C.AW x) -> x ^ "'"
  | C.TA (C.AE k) -> "exists#" ^ string_of_int k
  | C.TC v -> value v
  | C.TUn (o, a) -> un o (tm vars a)
  | C.TBin (o, a, b) -> bin o (tm vars a) (tm vars b)
  | C.TIf (c, a, b) -> "(if " ^ tm vars c ^ " then " ^ tm vars a ^ " else " ^ tm vars b ^ ")"
  | C.TPr (a, b) -> "(" ^ tm vars a ^ ", " ^ tm vars b ^ ")"
  | C.TE (_, e, a) -> te_show (tm vars) e a

let live (lv : C.live) =
  let goal ((r, ps), w) =
    atom r (List.map (function Some t -> tm lv.C.lv_vars t | None -> "_") ps)
    ^ match w with C.After -> " (in the next state)" | C.Here -> " (in the tick)"
  in
  Printf.sprintf "eventually %s%s => %s by %s on %s"
    (atom lv.C.lv_src lv.C.lv_vars)
    (String.concat "" (List.map (fun e -> ", " ^ expr e) lv.C.lv_conds))
    (String.concat " || " (List.map goal lv.C.lv_goals))
    (expr lv.C.lv_deadline) lv.C.lv_trig
