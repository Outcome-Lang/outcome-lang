(* The GIR printer (TRUSTED; listed in docs/archive/research/codegen.md): a GIR
   program, as the proved generator builds it ([GirGen.gen]), to the OCaml
   module that computes it. Each construct prints to the OCaml construct of
   the same meaning (Gir.geval), each primitive to a Rt function or OCaml
   operator computing Gir.prim_sem. Locals are de Bruijn indexes in GIR;
   here they become fresh names, so no printed name ever shadows one still
   in use. GIR evaluates every subexpression before combining them, and
   fails (bails) if any fails; the printed code binds every operator's
   arguments with [let] first, so it does too (GIR has no other effects, so
   evaluation order is otherwise unobservable). *)

module C = Oc_core

exception Unprintable of string

let counter = ref 0
let fresh p = incr counter; Printf.sprintf "%s%d" p !counter

let bail = "(raise Rt.Bail)"

(* ---- types: converters and comparisons ---- *)

let rec cmp_ty (t : C.ty) : string =
  match t with
  | C.TUnit -> "(fun () () -> 0)"
  | C.TBool -> "Bool.compare"
  | C.TInt -> "Int.compare"
  | C.TStr -> "String.compare"
  | C.TProd (a, b) ->
      Printf.sprintf "(fun (a1, b1) (a2, b2) -> let c = %s a1 a2 in if c <> 0 then c else %s b1 b2)" (cmp_ty a) (cmp_ty b)
  | C.TSum (a, b) -> Printf.sprintf "(Rt.either_cmp %s %s)" (cmp_ty a) (cmp_ty b)
  | C.TList a -> Printf.sprintf "(Rt.list_cmp %s)" (cmp_ty a)

(* a row of column types [ts]: () for none, the value for one, a tuple otherwise *)
let row_pat (xs : string list) = match xs with [] -> "()" | [ x ] -> x | _ -> "(" ^ String.concat ", " xs ^ ")"

let cmp_row (ts : C.ty list) : string =
  match ts with
  | [] -> "(fun () () -> 0)"
  | [ t ] -> cmp_ty t
  | _ ->
      let xs = List.mapi (fun i _ -> Printf.sprintf "x%d" i) ts and ys = List.mapi (fun i _ -> Printf.sprintf "y%d" i) ts in
      let rec chain = function
        | [] -> "0"
        | [ (t, x, y) ] -> Printf.sprintf "%s %s %s" (cmp_ty t) x y
        | (t, x, y) :: r -> Printf.sprintf "(let c = %s %s %s in if c <> 0 then c else %s)" (cmp_ty t) x y (chain r)
      in
      Printf.sprintf "(fun %s %s -> %s)" (row_pat xs) (row_pat ys) (chain (List.map2 (fun (t, x) y -> (t, x, y)) (List.combine ts xs) ys))

let rec enc_ty (t : C.ty) : string =
  match t with
  | C.TUnit -> "(function Oc_core.VUnit -> () | _ -> raise Rt.Bail)"
  | C.TBool -> "(function Oc_core.VBool b -> b | _ -> raise Rt.Bail)"
  | C.TInt -> "Rt.int_of_v"
  | C.TStr -> "(function Oc_core.VStr s -> s | _ -> raise Rt.Bail)"
  | C.TProd (a, b) -> Printf.sprintf "(function Oc_core.VPair (x, y) -> let x = %s x in let y = %s y in (x, y) | _ -> raise Rt.Bail)" (enc_ty a) (enc_ty b)
  | C.TSum (a, b) ->
      Printf.sprintf "(function Oc_core.VInl x -> Either.Left (%s x) | Oc_core.VInr y -> Either.Right (%s y) | _ -> raise Rt.Bail)" (enc_ty a) (enc_ty b)
  | C.TList a -> Printf.sprintf "(Rt.list_of %s)" (enc_ty a)

let rec dec_ty (t : C.ty) : string =
  match t with
  | C.TUnit -> "(fun () -> Oc_core.VUnit)"
  | C.TBool -> "(fun b -> Oc_core.VBool b)"
  | C.TInt -> "Rt.v_of_int"
  | C.TStr -> "(fun s -> Oc_core.VStr s)"
  | C.TProd (a, b) -> Printf.sprintf "(fun (x, y) -> Oc_core.VPair (%s x, %s y))" (dec_ty a) (dec_ty b)
  | C.TSum (a, b) -> Printf.sprintf "(function Either.Left x -> Oc_core.VInl (%s x) | Either.Right y -> Oc_core.VInr (%s y))" (dec_ty a) (dec_ty b)
  | C.TList a -> Printf.sprintf "(Rt.list_to %s)" (dec_ty a)

let row_enc (ts : C.ty list) : string =
  let xs = List.mapi (fun i _ -> Printf.sprintf "v%d" i) ts in
  Printf.sprintf "(function [%s] -> %s%s | _ -> raise Rt.Bail)" (String.concat "; " xs)
    (String.concat "" (List.map2 (fun t x -> Printf.sprintf "let %s = %s %s in " x (enc_ty t) x) ts xs))
    (row_pat xs)

let row_dec (ts : C.ty list) : string =
  let xs = List.mapi (fun i _ -> Printf.sprintf "v%d" i) ts in
  Printf.sprintf "(fun %s -> [%s])" (row_pat xs) (String.concat "; " (List.map2 (fun t x -> Printf.sprintf "%s %s" (dec_ty t) x) ts xs))

(* ---- constants ---- *)

let rec const (g : C.gv) : string =
  match g with
  | C.GU -> "()"
  | C.GB b -> string_of_bool b
  | C.GI n ->
      if not (Big_int_Z.is_int_big_int n) then raise (Unprintable "integer constant out of range");
      "(" ^ Big_int_Z.string_of_big_int n ^ ")"
  | C.GS s -> Printf.sprintf "%S" s
  | C.GT1 l -> row_pat (List.map const l)
  | C.GInl a -> "(Either.Left " ^ const a ^ ")"
  | C.GInr a -> "(Either.Right " ^ const a ^ ")"
  | C.GL0 l -> "[" ^ String.concat "; " (List.map const l) ^ "]"
  | C.GA0 l -> "[|" ^ String.concat "; " (List.map const l) ^ "|]"
  | C.GRaw _ -> raise (Unprintable "boxed constant")
  | C.GRef _ -> raise (Unprintable "carried table constant")

(* ---- primitives: arguments already bound to the names [a] ---- *)

let unop (o : C.unop) a =
  match o with
  | C.ONot -> "not " ^ a
  | C.ONeg -> "Rt.neg " ^ a
  | C.OStrLen -> "String.length " ^ a
  | C.OShow -> "string_of_int " ^ a
  | C.OEscape -> "Rt.escape " ^ a
  | C.OJoin -> "String.concat \"\" " ^ a
  | C.OParseInt -> "Rt.parse_int " ^ a
  | C.OChars -> "Rt.chars " ^ a
  | C.OLower -> "Oc_core.lower " ^ a
  | C.OUpper -> "Oc_core.upper " ^ a
  | C.OCharLen -> "Oc_core.char_count " ^ a
  | C.OFromByte -> "Rt.from_byte " ^ a
  | C.ORev -> "List.rev " ^ a
  | C.OSha256 -> "Oc_core.sha256_hex " ^ a

let binop (o : C.binop) a b =
  let f name = Printf.sprintf "%s %s %s" name a b in
  match o with
  | C.OAdd -> f "Rt.add" | C.OSub -> f "Rt.sub" | C.OMul -> f "Rt.mul" | C.ODiv -> f "Rt.div" | C.OMod -> f "Rt.md"
  | C.OLt -> f "Rt.lt" | C.OLe -> f "Rt.le"
  | C.OEq -> Printf.sprintf "%s = %s" a b
  | C.OAnd -> Printf.sprintf "%s && %s" a b
  | C.OOr -> Printf.sprintf "%s || %s" a b
  | C.OConcat -> Printf.sprintf "%s ^ %s" a b
  | C.OPrefix -> f "Rt.prefix" | C.OSlice -> f "Rt.slice" | C.OByte -> f "Rt.byte" | C.OFind -> f "Rt.find"
  | C.OSplit -> f "Rt.split" | C.ORepeat -> f "Rt.repeat" | C.OSliceChars -> f "Rt.slice_chars"
  | C.OHmac -> f "Oc_core.hmac_hex" | C.OPwHash -> f "Oc_core.password_hash_hex"

(* [Gir.PArith]'s template ([GirGen.as_arith]: [CVar] and integer [CBin]
   only), as native code over the arguments' names, and as a value *)
let rec arith_native (args : string list) (t : C.ctree) : string =
  match t with
  | C.CVar i -> (match List.nth_opt args i with Some a -> a | None -> raise (Unprintable "template variable"))
  | C.CBin (o, a, b) -> "(" ^ binop o (arith_native args a) (arith_native args b) ^ ")"
  | _ -> raise (Unprintable "template")

let rec arith_value (t : C.ctree) : string =
  match t with
  | C.CVar i -> Printf.sprintf "(Oc_core.CVar %d)" i
  | C.CBin (o, a, b) ->
      let op = match o with
        | C.OAdd -> "OAdd" | C.OSub -> "OSub" | C.OMul -> "OMul" | C.ODiv -> "ODiv" | C.OMod -> "OMod"
        | _ -> raise (Unprintable "template operator") in
      Printf.sprintf "(Oc_core.CBin (Oc_core.%s, %s, %s))" op (arith_value a) (arith_value b)
  | _ -> raise (Unprintable "template")

let prim (p : C.prim) (args : string list) : string =
  let xs = List.map (fun _ -> fresh "a") args in
  let body =
    match p, xs with
    | C.PUn o, [ a ] -> unop o a
    | C.PBin o, [ a; b ] -> binop o a b
    | C.PCmp, [ a; b ] -> Printf.sprintf "Rt.sign (compare %s %s)" a b
    | C.PSortRows ts, [ l ] -> Printf.sprintf "Rt.sort_dedup %s %s" (cmp_row ts) l
    | C.PSortPairs (ts, t), [ l ] ->
        Printf.sprintf "Rt.sort_dedup (fun (k1, v1) (k2, v2) -> let c = %s k1 k2 in if c <> 0 then c else %s v1 v2) %s" (cmp_row ts) (cmp_ty t) l
    | C.PMergeRows ts, [ a; b ] -> Printf.sprintf "Rt.merge %s %s %s" (cmp_row ts) a b
    | C.PMinusRows ts, [ a; b ] -> Printf.sprintf "Rt.minus %s %s %s" (cmp_row ts) a b
    | C.PRowEq, [ a; b ] -> Printf.sprintf "%s = %s" a b
    | C.PInsRows ts, [ t; l ] -> Printf.sprintf "Rt.vec_insert %s %s %s" (cmp_row ts) t l
    | C.PRowCmp ts, [ a; b ] -> Printf.sprintf "Rt.sign (%s %s %s)" (cmp_row ts) a b
    | C.PBsearch (n, upper), [ t; k ] ->
        let op = if upper then "<=" else "<" in
        let below =
          if n = 0 then "(fun _ -> true)"
          else
            let x = fresh "f" in
            Printf.sprintf "(fun %s -> compare %s %s %s 0)" (row_pat (List.init n (fun j -> if j = 0 then x else "_"))) x k op
        in
        Printf.sprintf "Rt.bsearch %s %s" below t
    | C.PTabEq ts, [ a; b ] -> Printf.sprintf "Rt.vec_equal %s %s %s" (cmp_row ts) a b
    | C.PArith t, xs ->
        Printf.sprintf "(try %s with Rt.Bail -> Rt.arith_z %s [%s])" (arith_native xs t) (arith_value t)
          (String.concat "; " (List.map (fun x -> "Rt.v_of_int " ^ x) xs))
    | C.PRBsearch ts, [ t; k ] -> Printf.sprintf "Rt.bsearch (fun r -> %s r %s < 0) %s" (cmp_row ts) k t
    | C.PAppend ps, acc :: rest ->
        let arg a = List.nth rest a in
        let piece = function
          | C.RLit s -> Printf.sprintf "%S" s
          | C.RStr a -> arg a
          | C.RShow a -> "string_of_int " ^ arg a
          | C.REsc a -> "Rt.escape " ^ arg a
          | C.RIf0 (a, t, e) -> Printf.sprintf "(if %s then %S else %S)" (arg a) t e
        in
        Printf.sprintf "String.concat \"\" [%s]" (String.concat "; " (acc :: List.map piece ps))
    | C.PArr, [ l ] -> "Rt.vec_of_list " ^ l
    | C.PToList, [ a ] -> "Rt.vto_list " ^ a
    | C.PLen, [ a ] -> "Rt.vlen " ^ a
    | C.PGet, [ a; i ] -> Printf.sprintf "Rt.vget %s %s" a i
    | C.PRowEnc ts, [ l ] -> Printf.sprintf "%s %s" (row_enc ts) l
    | C.PRowDec ts, [ r ] -> Printf.sprintf "%s %s" (row_dec ts) r
    | _ -> bail
  in
  "(" ^ String.concat "" (List.map2 (fun x a -> Printf.sprintf "let %s = %s in " x a) xs args) ^ body ^ ")"

(* ---- expressions: [ng] globals, locals named by [env] ---- *)

(* the operands of a chain of concatenations, in order *)
let rec concat_args (e : C.ge) : C.ge list =
  match e with
  | C.XPrim (C.PBin C.OConcat, [ a; b ]) -> concat_args a @ concat_args b
  | e -> [ e ]

let rec expr (ng : int) (env : string list) (e : C.ge) : string =
  let ex = expr ng env in
  match e with
  | C.XVar i -> (match List.nth_opt env i with Some x -> x | None -> bail)
  | C.XGlob i -> if i < ng then Printf.sprintf "g%d" i else bail
  | C.XConst c -> const c
  | C.XLet0 (a, b) -> let x = fresh "l" in Printf.sprintf "(let %s = %s in %s)" x (ex a) (expr ng (x :: env) b)
  | C.XWith (es, b) ->
      let xs = List.map (fun _ -> fresh "w") es in
      "(" ^ String.concat "" (List.map2 (fun x e -> Printf.sprintf "let %s = %s in " x (ex e)) xs es) ^ expr ng xs b ^ ")"
  | C.XIf0 (c, a, b) -> Printf.sprintf "(if %s then %s else %s)" (ex c) (ex a) (ex b)
  | C.XTup es ->
      let xs = List.map (fun _ -> fresh "t") es in
      "(" ^ String.concat "" (List.map2 (fun x e -> Printf.sprintf "let %s = %s in " x (ex e)) xs es) ^ row_pat xs ^ ")"
  | C.XProj (n, i, a) ->
      if n = 1 && i = 0 then ex a
      else if n >= 2 && i < n then begin
        let x = fresh "p" in
        Printf.sprintf "(match %s with %s -> %s)" (ex a) (row_pat (List.init n (fun j -> if j = i then x else "_"))) x
      end
      else Printf.sprintf "(let _ = %s in %s)" (ex a) bail
  | C.XInl a -> "(Either.Left " ^ ex a ^ ")"
  | C.XInr a -> "(Either.Right " ^ ex a ^ ")"
  | C.XCase (a, l, r) ->
      let x = fresh "c" in
      Printf.sprintf "(match %s with Either.Left %s -> %s | Either.Right %s -> %s)" (ex a) x (expr ng (x :: env) l) x (expr ng (x :: env) r)
  | C.XNil -> "[]"
  | C.XCons (h, t) -> let x = fresh "h" and y = fresh "r" in Printf.sprintf "(let %s = %s in let %s = %s in %s :: %s)" x (ex h) y (ex t) x y
  | C.XFoldR (l, i, b) ->
      let xl = fresh "fl" and xi = fresh "fi" and x = fresh "e" and acc = fresh "acc" in
      Printf.sprintf "(let %s = %s in let %s = %s in List.fold_right (fun %s %s -> %s) %s %s)" xl (ex l) xi (ex i) x acc
        (expr ng (x :: acc :: env) b) xl xi
  | C.XRange (lo, hi, i, b) ->
      let xlo = fresh "lo" and xhi = fresh "hi" and xi = fresh "ri" and go = fresh "go" and k = fresh "k" and acc = fresh "acc" in
      Printf.sprintf
        "(let %s = %s in let %s = %s in let %s = %s in let rec %s %s %s = let %s = %s in if %s = %s then %s else %s (%s - 1) %s in if %s <= %s then %s else %s (%s - 1) %s)"
        xlo (ex lo) xhi (ex hi) xi (ex i) go k acc acc (expr ng (k :: acc :: env) b) k xlo acc go k acc xhi xlo xi go xhi xi
  | C.XWhile (n, s, c, b) ->
      let xn = fresh "n" and xs = fresh "s" and go = fresh "loop" and k = fresh "k" and st = fresh "st" in
      Printf.sprintf "(let %s = %s in let %s = %s in let rec %s %s %s = if %s <= 0 then raise Rt.Bail else if %s then %s (%s - 1) %s else %s in %s %s %s)"
        xn (ex n) xs (ex s) go k st k (expr ng (st :: env) c) go k (expr ng (st :: env) b) st go xn xs
  | C.XGLet (a, b) -> Printf.sprintf "(let g%d = %s in %s)" ng (ex a) (expr (ng + 1) env b)
  | C.XMatchL (l, n, c) ->
      let h = fresh "mh" and t = fresh "mt" in
      Printf.sprintf "(match %s with [] -> %s | %s :: %s -> %s)" (ex l) (ex n) h t (expr ng (h :: t :: env) c)
  (* x / 2 (Z.div, which rounds down) is x asr 1 on every OCaml int: no
     division instruction, no overflow (the binary search's midpoints) *)
  | C.XPrim (C.PBin C.ODiv, [ a; C.XConst (C.GI two) ]) when Big_int_Z.eq_big_int two (Big_int_Z.big_int_of_int 2) ->
      let x = fresh "a" in
      Printf.sprintf "(let %s = %s in %s asr 1)" x (ex a) x
  (* a chain of concatenations, one String.concat: every operand bound in
     GIR's order first (so any bail bails), then the result built once *)
  | C.XPrim (C.PBin C.OConcat, [ _; _ ]) when List.length (concat_args e) > 2 ->
      let args = concat_args e in
      let xs = List.map (fun _ -> fresh "c") args in
      let binds = String.concat "" (List.map2 (fun x a -> Printf.sprintf "let %s = %s in " x (ex a)) xs args) in
      Printf.sprintf "(%sString.concat \"\" [%s])" binds (String.concat "; " xs)
  | C.XPrim (p, es) -> prim p (List.map ex es)
  | C.XBail -> bail

(* ---- the module ---- *)

(* [run_NAME rows tabs]: the program [p] on [nr] row inputs (each a
   relation's facts' arguments, [GirGen.raw_rows]) then [nt] table inputs
   (a module's own arrays, carried between ticks wrapped by Gir_hook.wrap);
   of its main tuple, all but the last [nto] components are row results,
   those last are table results (wrapped). [None] for a bail, or for a table
   input that is not wrapped. *)
let run_fn ?(prefix = false) b name (p : C.gprog) nr nt nto =
  let pr fmt = Printf.bprintf b fmt in
  let names pre k = String.concat "; " (List.init k (fun i -> Printf.sprintf "%s%d" pre i)) in
  pr "let run_%s (rows : Oc_core.value list list list) (tabs : Obj.t list) : (Oc_core.value list list list * Obj.t list) option =\n" name;
  pr "  match rows, tabs with\n";
  (* [prefix]: the first [nt] tables, of any more (a dump reads the state's
     tables, the first ones, whatever else is carried: GirSkip.genm's dump
     is GirGen.genc's) *)
  if prefix then
    pr "  | [%s], %s_ ->\n" (names "g" nr) (String.concat "" (List.init nt (fun i -> Printf.sprintf "t%d :: " i)))
  else pr "  | [%s], [%s] ->\n" (names "g" nr) (names "t" nt);
  pr "    (try\n";
  for i = 0 to nt - 1 do pr "      let g%d = Obj.obj (Gir_hook.unwrap t%d) in\n" (nr + i) i done;
  let ng = ref (nr + nt) in
  List.iter (fun d ->
      pr "      let g%d = %s in\n" !ng (expr !ng [] d);
      incr ng) p.C.gp_defs;
  (match p.C.gp_main with
   | C.XTup es ->
       let nrow = List.length es - nto in
       if nrow < 0 then raise (Unprintable "fewer results than tables");
       (* every component in order, each bound before the next is computed:
          the table results come last, and one of them may insert rows into
          a carried table in place ([PInsRows]), which nothing computed
          after it reads *)
       let names = List.map (fun _ -> fresh "m") es in
       List.iter2 (fun x e -> pr "      let %s = %s in\n" x (expr !ng [] e)) names es;
       let rs = List.filteri (fun i _ -> i < nrow) names and ts = List.filteri (fun i _ -> i >= nrow) names in
       pr "      Some ([%s],\n        [%s])\n" (String.concat "; " rs)
         (String.concat "; " (List.map (fun x -> "Gir_hook.wrap (Obj.repr " ^ x ^ ")") ts))
   | _ -> raise (Unprintable "main is not a tuple"));
  pr "    with (Rt.Bail | Gir_hook.Not_native) as e -> Rt.traced e; None)\n";
  pr "  | _ -> None\n\n"

(* How many values a carried-state program carries: the results of its load
   (the state's tables, and for [GirSkip.genm] the strata's head tables and
   the flags) *)
let carried_count (load : C.gprog) : int =
  match load.C.gp_main with C.XTup es -> List.length es | _ -> raise (Unprintable "load's main is not a tuple")

(* The module of a program's tick ([GirGen.gen], [ninputs] relations) and
   its carried-state programs ([GirGen.genc], [GirGen.genh]: each step,
   load, dump, for [nrels] relations of which [nstates] are state relations). Each
   program is registered with Gir_hook, by the program it was printed from,
   with the function type its [GirGen.ir_*] hook expects. *)
let program ~(source : string) ?(carried = []) ?rt (p : C.gprog) (ninputs : int) : string =
  counter := 0;
  let b = Buffer.create 65536 in
  let pr fmt = Printf.bprintf b fmt in
  pr "(* Generated by olgen from %s: do not edit. The GIR programs it was printed\n   from are [ir] (and [ir_step], [ir_load], [ir_dump]); Gir_hook runs each\n   [run_*] for its program only. *)\n\n" source;
  pr "[@@@warning \"-a\"]\n\n";
  (match rt with
   | Some text -> pr "(* runtime/gen/rt.ml, pasted (olgen --rt) *)\nmodule Rt = struct\n%s\nend\n\n" text
   | None -> ());
  pr "let ir : Oc_core.gprog = Marshal.from_string %S 0\n\n" (Marshal.to_string p []);
  run_fn b "main" p ninputs 0 0;
  pr "let () = Gir_hook.register Gir_hook.Exec (Obj.repr ir) (fun x -> Obj.repr (Option.map fst (run_main (Obj.obj x) [])))\n\n";
  List.iteri
    (fun j ((step : C.gprog), (load : C.gprog), (dump : C.gprog), nrels, nstates) ->
       pr "let ir_step%d : Oc_core.gprog = Marshal.from_string %S 0\n" j (Marshal.to_string step []);
       pr "let ir_load%d : Oc_core.gprog = Marshal.from_string %S 0\n" j (Marshal.to_string load []);
       pr "let ir_dump%d : Oc_core.gprog = Marshal.from_string %S 0\n\n" j (Marshal.to_string dump []);
       run_fn b (Printf.sprintf "step%d" j) step nrels nstates nstates;
       run_fn b (Printf.sprintf "load%d" j) load (List.length load.C.gp_defs) 0 nstates;
       run_fn ~prefix:true b (Printf.sprintf "dump%d" j) dump 0 (carried_count dump) 0;
       pr "let () = Gir_hook.register Gir_hook.Step (Obj.repr ir_step%d) (fun x -> let (rows, tabs) = Obj.obj x in Obj.repr (run_step%d rows tabs))\n" j j;
       pr "let () = Gir_hook.register Gir_hook.Load (Obj.repr ir_load%d) (fun x -> Obj.repr (Option.map snd (run_load%d (Obj.obj x) [])))\n" j j;
       pr "let () = Gir_hook.register Gir_hook.Dump (Obj.repr ir_dump%d) (fun x -> Obj.repr (Option.map fst (run_dump%d [] (Obj.obj x))))\n\n" j j)
    carried;
  pr "let registered = ()\n";
  Buffer.contents b
