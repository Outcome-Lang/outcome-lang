(* The upload boundary. No Marshal, Obj, executable terms or file references.
   Olart's typed syntax codecs are reused, but NOT its trusted binary reader or
   permissive s-expression parser. Bounds apply before recursive decoding. *)
module C = Oc_core
open Olart

let fail s = raise (Bad s)
let max_bytes = 16 * 1024 * 1024
let max_depth = 128
let max_nodes = 500_000
let max_atom = 4096

let parse s =
  let n = String.length s in
  if n > max_bytes then fail "certificate exceeds 16 MiB";
  let pos = ref 0 and nodes = ref 0 in
  let space = function ' ' | '\n' | '\r' | '\t' -> true | _ -> false in
  let skip () = while !pos < n && space s.[!pos] do incr pos done in
  let rec item depth =
    if depth > max_depth then fail "certificate nesting limit";
    incr nodes;
    if !nodes > max_nodes then fail "certificate node limit";
    skip ();
    if !pos = n then fail "unexpected end of certificate";
    match s.[!pos] with
    | ')' -> fail "unexpected closing parenthesis"
    | '(' ->
        incr pos;
        let xs = ref [] in
        skip ();
        while !pos < n && s.[!pos] <> ')' do
          xs := item (depth + 1) :: !xs; skip ()
        done;
        if !pos = n then fail "unclosed certificate list";
        incr pos; L (List.rev !xs)
    | '#' ->
        incr pos;
        let start = !pos and len = ref 0 in
        while !pos < n && s.[!pos] >= '0' && s.[!pos] <= '9' do
          let digit = Char.code s.[!pos] - 48 in
          if !len > (max_bytes - digit) / 10 then fail "certificate string length limit";
          len := !len * 10 + digit; incr pos
        done;
        if !pos = start || !pos = n || s.[!pos] <> ':' then fail "invalid string length";
        incr pos;
        if !len > n - !pos then fail "truncated certificate string";
        let value = String.sub s !pos !len in
        pos := !pos + !len; S value
    | _ ->
        let start = !pos in
        while !pos < n && not (space s.[!pos]) && s.[!pos] <> '(' && s.[!pos] <> ')' do
          if !pos - start >= max_atom then fail "certificate atom length limit";
          incr pos
        done;
        A (String.sub s start (!pos - start))
  in
  let x = item 0 in
  skip ();
  if !pos <> n then fail "trailing certificate data";
  x

let nat = function
  | A s when String.length s > 0 && String.for_all (fun c -> c >= '0' && c <= '9') s ->
      (match int_of_string_opt s with Some n when n >= 0 && n <= 1_000_000 -> n
       | _ -> fail "certificate integer limit")
  | _ -> fail "expected a nonnegative integer"
let num n = A (string_of_int n)
let bool = function A "true" -> true | A "false" -> false | _ -> fail "expected a boolean"
let boolean b = A (string_of_bool b)
let list f = function L xs -> List.map f xs | _ -> fail "expected a list"
let seq f xs = L (List.map f xs)
let pair f g = function L [x; y] -> (f x, g y) | _ -> fail "expected a pair"
let tup f g (x,y) = L [f x; g y]
let option f = function L [] -> None | L [x] -> Some (f x) | _ -> fail "expected an option"
let opt f = function None -> L [] | Some x -> L [f x]
let text = function S s -> s | _ -> fail "expected a string"

(* Do not intern names in Olart's process-global table: even a rejected upload
   must release its memory. The encoder is shared; these decoders are local. *)
let sx_name x =
  let s = text x in
  if String.length s > max_atom then fail "certificate name length limit";
  s
(* Strict local value decoder: canonical bounded decimal integers and bounded
   strings rather than Olart's permissive Z.of_string. *)
let canonical_signed_int s =
  let n = String.length s in
  if n = 0 || n > 41 then fail "certificate integer limit";
  let start = if s.[0] = '-' then 1 else 0 in
  let digits = n - start in
  if digits = 0 || digits > 40 then fail "certificate integer limit";
  if digits > 1 && s.[start] = '0' then fail "non-canonical certificate integer";
  if start = 1 && digits = 1 && s.[1] = '0' then fail "non-canonical certificate integer";
  for i = start to n - 1 do
    let c = s.[i] in
    if c < '0' || c > '9' then fail "invalid certificate integer"
  done;
  Big_int_Z.big_int_of_string s
let rec sx_value = function
  | A "U" -> C.VUnit
  | A "T" -> C.VBool true
  | A "F" -> C.VBool false
  | L [ A "z"; A s ] -> C.VInt (canonical_signed_int s)
  | S s ->
      if String.length s > max_bytes then fail "certificate string limit";
      C.VStr s
  | L [ A "P"; a; b ] -> C.VPair (sx_value a, sx_value b)
  | L [ A "L"; a ] -> C.VInl (sx_value a)
  | L [ A "R"; a ] -> C.VInr (sx_value a)
  | A "N" -> C.VNil
  | L [ A "C"; a; b ] -> C.VCons (sx_value a, sx_value b)
  | _ -> fail "expected a value"
let rec sx_expr = function
  | L [ A "var"; x ] -> C.EVar (sx_name x)
  | L [ A "const"; v; t ] -> C.EConst (sx_value v, sx_ty t)
  | L [ A "un"; A o; a ] -> C.EUn (rassoc o unops, sx_expr a)
  | L [ A "bin"; A o; a; b ] -> C.EBin (rassoc o binops, sx_expr a, sx_expr b)
  | L [ A "pair"; a; b ] -> C.EPair (sx_expr a, sx_expr b)
  | L [ A "fst"; a ] -> C.EFst (sx_expr a)
  | L [ A "snd"; a ] -> C.ESnd (sx_expr a)
  | L [ A "inl"; t; a ] -> C.EInl (sx_ty t, sx_expr a)
  | L [ A "inr"; t; a ] -> C.EInr (sx_ty t, sx_expr a)
  | L [ A "case"; a; x; l; y; r ] -> C.ECase (sx_expr a, sx_name x, sx_expr l, sx_name y, sx_expr r)
  | L [ A "if"; c; a; b ] -> C.EIf (sx_expr c, sx_expr a, sx_expr b)
  | L [ A "let"; x; a; b ] -> C.ELet (sx_name x, sx_expr a, sx_expr b)
  | L [ A "nil"; t ] -> C.ENil (sx_ty t)
  | L [ A "cons"; a; b ] -> C.ECons (sx_expr a, sx_expr b)
  | L [ A "fold"; l; i; x; acc; b ] -> C.EFold (sx_expr l, sx_expr i, sx_name x, sx_name acc, sx_expr b)
  | _ -> fail "expected an expression"
let sx_pat = function
  | L [ A "v"; x ] -> C.PVar (sx_name x) | A "_" -> C.PWild
  | L [ A "c"; v ] -> C.PConst (sx_value v) | _ -> fail "expected a pattern"
let sx_literal = function
  | L (A "pos" :: r :: ps) -> C.LPos (sx_name r, List.map sx_pat ps)
  | L (A "neg" :: r :: ps) -> C.LNeg (sx_name r, List.map sx_pat ps)
  | L [ A "bind"; x; e ] -> C.LBind (sx_name x, sx_expr e)
  | L [ A "guard"; e ] -> C.LGuard (sx_expr e)
  | L [ A "in"; x; e ] -> C.LIn (sx_name x, sx_expr e)
  | _ -> fail "expected a literal"
let sx_rule = function
  | L [h; A w; L args; L body; L agg] ->
      { C.head = sx_name h; head_args = List.map sx_expr args;
        rwhen = (match w with "now" -> C.Now | "next" -> C.Next | _ -> fail "expected now or next");
        body = List.map sx_literal body;
        ragg = (match agg with [] -> None | [e] -> Some (sx_expr e) | _ -> fail "expected an aggregate") }
  | _ -> fail "expected a rule"
let sx_decl = function
  | L [n; A r; L ts] -> { C.rname = sx_name n; rrole = rassoc r roles; rcols = List.map sx_ty ts }
  | _ -> fail "expected a declaration"
let sx_fact = function L (r :: vs) -> (sx_name r, List.map sx_value vs) | _ -> fail "expected a fact"
let rec sx_pf = function
  | L [ A "guard"; e ] -> C.PfGuard (sx_expr e)
  | L (A "atom" :: r :: ps) -> C.PfAtom (sx_name r, List.map sx_pat ps)
  | L [ A "and"; a; b ] -> C.PfAnd (sx_pf a, sx_pf b)
  | L [ A "or"; a; b ] -> C.PfOr (sx_pf a, sx_pf b)
  | _ -> fail "expected a property"
let sx_prop = function
  | L [r; L vs; b] -> (sx_name r, { C.pvars0 = List.map sx_name vs; pbody = sx_pf b })
  | _ -> fail "expected a property"

let prog_sx (p : C.prog) = L [seq decl_sx p.decls; seq (seq rule_sx) p.strata; seq rule_sx p.next_rules]
let sx_prog = function
  | L [ds; ss; ns] -> { C.decls = list sx_decl ds; strata = list (list sx_rule) ss; next_rules = list sx_rule ns }
  | _ -> fail "expected a core program"
let keys_sx = seq (tup name (seq num))
let sx_keys = list (pair sx_name (list nat))
let answers_sx = seq (tup (tup name num) (seq (tup name num)))
let sx_answers = list (pair (pair sx_name nat) (list (pair sx_name nat)))

let atom_sx = function
  | C.AV x -> L [A "v"; name x] | C.AF (i,j) -> L [A "f"; num i; num j]
  | C.AH i -> L [A "h"; num i] | C.AW x -> L [A "w"; name x] | C.AE i -> L [A "e"; num i]
let sx_atom = function
  | L [A "v"; x] -> C.AV (sx_name x) | L [A "f"; i; j] -> C.AF (nat i, nat j)
  | L [A "h"; i] -> C.AH (nat i) | L [A "w"; x] -> C.AW (sx_name x)
  | L [A "e"; i] -> C.AE (nat i) | _ -> fail "expected a proof atom"
let rec tm_sx = function
  | C.TA a -> L [A "a"; atom_sx a] | C.TC v -> L [A "c"; value_sx v]
  | C.TUn (o,t) -> L [A "un"; A (List.assoc o unops); tm_sx t]
  | C.TBin (o,a,b) -> L [A "bin"; A (List.assoc o binops); tm_sx a; tm_sx b]
  | C.TIf (a,b,c) -> L [A "if"; tm_sx a; tm_sx b; tm_sx c]
  | C.TPr (a,b) -> L [A "pair"; tm_sx a; tm_sx b]
  | C.TE (x,e,t) -> L [A "expr"; name x; expr_sx e; tm_sx t]
let rec sx_tm = function
  | L [A "a"; a] -> C.TA (sx_atom a) | L [A "c"; v] -> C.TC (sx_value v)
  | L [A "un"; A o; t] -> C.TUn (rassoc o unops, sx_tm t)
  | L [A "bin"; A o; a; b] -> C.TBin (rassoc o binops, sx_tm a, sx_tm b)
  | L [A "if"; a; b; c] -> C.TIf (sx_tm a, sx_tm b, sx_tm c)
  | L [A "pair"; a; b] -> C.TPr (sx_tm a, sx_tm b)
  | L [A "expr"; x; e; t] -> C.TE (sx_name x, sx_expr e, sx_tm t)
  | _ -> fail "expected a proof term"
let spat_sx = tup name (seq (opt tm_sx))
let sx_spat = pair sx_name (list (option sx_tm))
let goal_sx = tup spat_sx (function C.Here -> A "here" | C.After -> A "after")
let sx_goal = pair sx_spat (function A "here" -> C.Here | A "after" -> C.After | _ -> fail "expected a goal location")
let rec cert_sx = function
  | C.LDone (a,b) -> L [A "done"; num a; num b] | C.LContra -> A "contra"
  | C.LClash (a,b) -> L [A "clash"; num a; num b]
  | C.LSplit (t,a,b) -> L [A "split"; tm_sx t; cert_sx a; cert_sx b]
  | C.LExists (p,a,b) -> L [A "exists"; spat_sx p; cert_sx a; cert_sx b]
  | C.LDerive (b,i,ts,ns,c) -> L [A "derive"; boolean b; num i; seq (tup name tm_sx) ts; seq num ns; cert_sx c]
  | C.LProp (i,c) -> L [A "prop"; num i; cert_sx c]
  | C.LCases (i,c) -> L [A "cases"; num i; cert_sx c]
  | C.LAlt (a,b) -> L [A "alt"; cert_sx a; cert_sx b] | C.LNoAlt -> A "no-alt"
let rec sx_cert = function
  | L [A "done"; a; b] -> C.LDone (nat a, nat b) | A "contra" -> C.LContra
  | L [A "clash"; a; b] -> C.LClash (nat a, nat b)
  | L [A "split"; t; a; b] -> C.LSplit (sx_tm t, sx_cert a, sx_cert b)
  | L [A "exists"; p; a; b] -> C.LExists (sx_spat p, sx_cert a, sx_cert b)
  | L [A "derive"; b; i; ts; ns; c] -> C.LDerive (bool b, nat i, list (pair sx_name sx_tm) ts, list nat ns, sx_cert c)
  | L [A "prop"; i; c] -> C.LProp (nat i, sx_cert c)
  | L [A "cases"; i; c] -> C.LCases (nat i, sx_cert c)
  | L [A "alt"; a; b] -> C.LAlt (sx_cert a, sx_cert b) | A "no-alt" -> C.LNoAlt
  | _ -> fail "expected a liveness certificate"
let live_sx (v : C.live) = L [name v.lv_src; seq name v.lv_vars; seq expr_sx v.lv_conds;
  expr_sx v.lv_deadline; name v.lv_trig; seq goal_sx v.lv_goals; cert_sx v.lv_persist; cert_sx v.lv_due]
let sx_live = function
  | L [src; vars; conds; deadline; trig; goals; persist; due] ->
      { C.lv_src = sx_name src; lv_vars = list sx_name vars; lv_conds = list sx_expr conds;
        lv_deadline = sx_expr deadline; lv_trig = sx_name trig; lv_goals = list sx_goal goals;
        lv_persist = sx_cert persist; lv_due = sx_cert due }
  | _ -> fail "expected a liveness claim"

let rlab_sx (l : C.rlab) = L [boolean l.C.lrow; seq boolean l.C.lcols]
let sx_rlab = function
  | L [r; cs] -> { C.lrow = bool r; lcols = list bool cs }
  | _ -> fail "expected a relation flow label"
let plab_sx (p : C.plab) = L [opt num p.C.pkey; seq (tup value_sx rlab_sx) p.C.pparts; rlab_sx p.C.pdef]
let sx_plab = function
  | L [k; ps; d] -> { C.pkey = option nat k; pparts = list (pair sx_value sx_rlab) ps; pdef = sx_rlab d }
  | _ -> fail "expected a partitioned flow label"
let labeling_sx = seq (tup name plab_sx)
let sx_labeling = list (pair sx_name sx_plab)
