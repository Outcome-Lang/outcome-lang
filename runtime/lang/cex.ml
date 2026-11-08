(* Concrete counterexamples. When the verified checker cannot rule out a case,
   it returns the case as literals over atoms (rule variables, columns of the
   facts the rules read, "there is a fact like ..."). This module looks for
   concrete values that satisfy those literals, so the compiler can show the
   failing case as facts, and then runs the rules on those facts to confirm it.

   Nothing here is trusted: a counterexample only explains a failure the
   verified checker already reported, and it is shown only when running the
   rules (the extracted core) on it reproduces the failure. *)

module C = Oc_core

let debugging = Sys.getenv_opt "OL_CEX_DEBUG" <> None
let debug msg = if debugging then prerr_endline ("[cex] " ^ msg)

let z = Big_int_Z.big_int_of_int

let rec default_of (t : C.ty) : C.value =
  match t with
  | C.TUnit -> C.VUnit
  | C.TBool -> C.VBool false
  | C.TInt -> C.VInt (z 0)
  | C.TStr -> C.VStr ""
  | C.TProd (a, b) -> C.VPair (default_of a, default_of b)
  | C.TSum (a, _) -> C.VInl (default_of a)
  | C.TList _ -> C.VNil

let rec tm_atoms (t : C.tm) : C.atom list =
  match t with
  | C.TA a -> [ a ]
  | C.TC _ -> []
  | C.TUn (_, a) -> tm_atoms a
  | C.TBin (_, a, b) -> tm_atoms a @ tm_atoms b
  | C.TIf (x, a, b) -> tm_atoms x @ tm_atoms a @ tm_atoms b
  | C.TPr (a, b) -> tm_atoms a @ tm_atoms b
  | C.TE (_, _, a) -> tm_atoms a

let lit_tm = function C.LTrue t | C.LFalse t -> t

let rec consts (t : C.tm) : C.value list =
  match t with
  | C.TA _ -> []
  | C.TC v -> [ v ]
  | C.TUn (_, a) -> consts a
  | C.TBin (_, a, b) -> consts a @ consts b
  | C.TIf (x, a, b) -> consts x @ consts a @ consts b
  | C.TPr (a, b) -> consts a @ consts b
  | C.TE (_, _, a) -> consts a

let rec ev (look : C.atom -> C.value option) (t : C.tm) : C.value option =
  match t with
  | C.TA a -> look a
  | C.TC c -> Some c
  | C.TUn (o, a) -> Option.bind (ev look a) (C.eval_unop o)
  | C.TBin (o, a, b) -> (
      match (ev look a, ev look b) with Some x, Some y -> C.eval_binop o x y | _ -> None)
  | C.TIf (c, a, b) -> (
      match ev look c with Some (C.VBool true) -> ev look a | Some (C.VBool false) -> ev look b | _ -> None)
  | C.TPr (a, b) -> ( match (ev look a, ev look b) with Some x, Some y -> Some (C.VPair (x, y)) | _ -> None)
  | C.TE (x, e, a) -> Option.bind (ev look a) (fun v -> C.eval [ (x, v) ] e)

let holds m l =
  match l with
  | C.LTrue t -> ev (Hashtbl.find_opt m) t = Some (C.VBool true)
  | C.LFalse t -> ev (Hashtbl.find_opt m) t = Some (C.VBool false)

let add_int v k = match v with C.VInt n -> Some (C.VInt (Big_int_Z.add_big_int n (z k))) | _ -> None

let rec vtype_ok (t : C.ty) (v : C.value) =
  match (t, v) with
  | C.TUnit, C.VUnit | C.TBool, C.VBool _ | C.TInt, C.VInt _ | C.TStr, C.VStr _ -> true
  | C.TProd (a, b), C.VPair (x, y) -> vtype_ok a x && vtype_ok b y
  | C.TSum (a, _), C.VInl x -> vtype_ok a x
  | C.TSum (_, b), C.VInr x -> vtype_ok b x
  | C.TList _, C.VNil -> true
  | C.TList a, C.VCons (h, tl) -> vtype_ok a h && vtype_ok t tl
  | _ -> false

let dedup l = List.fold_left (fun acc x -> if List.mem x acc then acc else acc @ [ x ]) [] l

(* Values worth trying for an atom of type [t]: a few plain ones first (so
   examples read naturally), then the constants of the case (and their
   neighbours, for integers). *)
let pool (cs : C.value list) (t : C.ty) : C.value list =
  let mine = List.filter (vtype_ok t) cs in
  match t with
  | C.TBool -> [ C.VBool true; C.VBool false ]
  | C.TInt ->
      dedup
        (List.map (fun k -> C.VInt (z k)) [ 1; 2; 3; 0 ]
        @ (List.concat_map (fun v -> [ Some v; add_int v 1; add_int v (-1) ]) mine |> List.filter_map Fun.id)
        @ List.map (fun k -> C.VInt (z k)) [ 10; 1000; -1 ])
  | C.TStr -> dedup (List.map (fun s -> C.VStr s) [ "a"; "b" ] @ mine @ List.map (fun s -> C.VStr s) [ "c"; "1"; "abc" ])
  | _ -> dedup (mine @ [ default_of t ])

(* Values suggested by the literals for atom [a], given what is assigned:
   the other side of a comparison with [a] (or an atom the literals say
   equals it, [same]), and its neighbours. *)
let suggested m (lits : C.lit list) (same : C.atom -> bool) (a : C.atom) : C.value list * bool =
  let is_a t = match t with C.TA b -> same b | _ -> false in
  let free t = not (List.exists same (tm_atoms t)) in
  ignore a;
  let forced = ref false in
  let sug =
    List.concat_map
      (fun l ->
        let pos = match l with C.LTrue _ -> true | C.LFalse _ -> false in
        match lit_tm l with
        | C.TBin (((C.OEq | C.OLt | C.OLe) as o), x, y) -> (
            let other = if is_a x then Some y else if is_a y then Some x else None in
            (* [f(a)] against a known value: values of [a] that make [f(a)]
               that value, or near it *)
            let inverse f =
              let un_a t = match t with C.TUn (g, b) -> g = f && is_a b | _ -> false in
              let other = if un_a x then Some y else if un_a y then Some x else None in
              match other with
              | Some t when free t -> (
                  match (f, ev (Hashtbl.find_opt m) t) with
                  | C.OStrLen, Some (C.VInt n) ->
                      let n = Zint.int_of_z n in
                      List.concat_map
                        (fun k -> if k >= 0 && k <= 64 then [ C.VStr (String.make k 'a'); C.VStr (String.make k 'b') ] else [])
                        [ n; n + 1; n - 1 ]
                  | C.OParseInt, Some (C.VInt n) -> [ C.VStr (Big_int_Z.string_of_big_int n) ]
                  | (C.OLower | C.OUpper), Some (C.VStr s) -> [ C.VStr s ]
                  | _ -> [])
              | _ -> []
            in
            match other with
            | Some t when free t -> (
                match ev (Hashtbl.find_opt m) t with
                | Some v ->
                    if o = C.OEq && pos then (
                      forced := true;
                      [ v ])
                    else if o = C.OEq then []
                    else List.filter_map Fun.id [ Some v; add_int v 1; add_int v (-1); add_int v 2; add_int v (-2) ]
                | None -> [])
            | _ -> List.concat_map inverse [ C.OStrLen; C.OParseInt; C.OLower; C.OUpper ])
        | _ -> [])
      lits
  in
  (dedup sug, !forced)

(* A valuation of the atoms of [lits] (and [extra]) that satisfies every
   literal, if a small search finds one. *)
let model ~(ty_of : C.atom -> C.ty option) ?(extra = []) (lits : C.lit list) :
    (C.atom -> C.value option) option =
  let lits = List.filter (fun l -> l <> C.gave_up) lits in
  let atoms = dedup (List.concat_map (fun l -> tm_atoms (lit_tm l)) lits) in
  let ty a = match a with C.AE _ -> Some C.TBool | _ -> ty_of a in
  if List.exists (fun a -> ty a = None) atoms then begin
    debug (Printf.sprintf "untyped atoms: %d" (List.length (List.filter (fun a -> ty a = None) atoms)));
    None
  end
  else
    let cs = dedup (List.concat_map (fun l -> consts (lit_tm l)) lits) in
    let m : (C.atom, C.value) Hashtbl.t = Hashtbl.create 32 in
    (* atoms the literals say are equal *)
    let classes =
      List.fold_left
        (fun cls l ->
          match l with
          | C.LTrue (C.TBin (C.OEq, C.TA x, C.TA y)) ->
              let cx = List.find_opt (List.mem x) cls and cy = List.find_opt (List.mem y) cls in
              let merged = dedup (Option.value cx ~default:[ x ] @ Option.value cy ~default:[ y ]) in
              merged :: List.filter (fun c -> Some c <> cx && Some c <> cy) cls
          | _ -> cls)
        [] lits
    in
    let same_as a = match List.find_opt (List.mem a) classes with Some c -> fun b -> List.mem b c | None -> fun b -> b = a in
    let lits_of a = List.filter (fun l -> List.mem a (tm_atoms (lit_tm l))) lits in
    let ready l = List.for_all (Hashtbl.mem m) (tm_atoms (lit_tm l)) in
    let freq a = List.length (lits_of a) in
    let nodes = ref 0 in
    let rec go (todo : C.atom list) =
      incr nodes;
      if !nodes > 50_000 then false
      else
        match todo with
        | [] -> true
        | _ ->
            (* the atom with a forced value first, else the most constrained *)
            let scored =
              List.map
                (fun a ->
                  let sug, forced = suggested m lits (same_as a) a in
                  (a, sug, forced))
                todo
            in
            let a, sug, forced =
              match List.find_opt (fun (_, _, f) -> f) scored with
              | Some x -> x
              | None ->
                  List.fold_left
                    (fun ((_, _, _) as best) ((a, _, _) as x) ->
                      let (b, _, _) = best in
                      if freq a > freq b then x else best)
                    (List.hd scored) (List.tl scored)
            in
            let t = Option.get (ty a) in
            let cands =
              let short = List.stable_sort (fun x y -> match (x, y) with C.VStr a, C.VStr b -> compare (String.length a) (String.length b) | _ -> 0) sug in
              List.filter (vtype_ok t) (if forced then sug else dedup (short @ pool cs t))
            in
            let rest = List.filter (fun b -> b <> a) todo in
            List.exists
              (fun v ->
                Hashtbl.replace m a v;
                let ok = List.for_all (fun l -> (not (ready l)) || holds m l) (lits_of a) in
                (ok && go rest)
                || (Hashtbl.remove m a;
                    false))
              cands
    in
    let found = go atoms in
    if debugging && not found then begin
      let rec st = function
        | C.TA (C.AV x) -> x | C.TA (C.AW x) -> x ^ "'" | C.TA (C.AH i) -> "H" ^ string_of_int i
        | C.TA (C.AF (j, i)) -> Printf.sprintf "F%d.%d" j i | C.TA (C.AE k) -> "E" ^ string_of_int k
        | C.TC v -> Zint.show_value v
        | C.TUn (o, a) -> (match o with C.OStrLen -> "len" | C.OLower -> "lower" | C.OParseInt -> "int" | C.OChars -> "chars" | C.OUpper -> "upper" | C.ONot -> "not" | _ -> "un") ^ "(" ^ st a ^ ")"
        | C.TBin (o, a, b) ->
            let op = match o with C.OEq -> "==" | C.OLt -> "<" | C.OLe -> "<=" | C.OAdd -> "+" | C.OSub -> "-" | C.OAnd -> "&&" | C.OOr -> "||" | C.OConcat -> "++" | _ -> "op" in
            "(" ^ st a ^ " " ^ op ^ " " ^ st b ^ ")"
        | C.TIf (c, a, b) -> "if " ^ st c ^ " then " ^ st a ^ " else " ^ st b
        | C.TPr (a, b) -> "(" ^ st a ^ ", " ^ st b ^ ")"
        | C.TE (_, e, a) -> Coreshow.te_show st e a
      in
      List.iter (fun l -> debug ((match l with C.LTrue _ -> "  T " | C.LFalse _ -> "  F ") ^ st (lit_tm l))) lits
    end;
    debug (Printf.sprintf "model search: %d atoms, %d literals, %d nodes, found %b" (List.length atoms) (List.length lits) !nodes found);
    if found then (
      List.iter
        (fun a ->
          if not (Hashtbl.mem m a) then
            match ty a with Some t -> Hashtbl.replace m a (default_of t) | None -> ())
        extra;
      Some (Hashtbl.find_opt m))
    else None

(* The facts a rule makes from [db] (None for aggregates, which this does
   not reproduce). *)
let run_rule (db : C.db) (r : C.rule) : C.fact list option =
  match r.C.ragg with
  | Some _ -> None
  | None ->
      let envs = C.sols (C.norm db) r in
      Some
        (dedup
           (List.filter_map
              (fun e -> Option.map (fun vs -> (r.C.head, vs)) (C.eval_exprs e r.C.head_args))
              envs))

(* ---------- examples of failures, confirmed by running the rules ---------- *)

let value_or look ty a = match look a with Some v -> v | None -> default_of ty

(* the facts the rules' body instances read, under the valuation *)
let read_facts look cols (all : (C.rel * C.pat list) list) : C.fact list =
  List.mapi (fun j (rel, _) -> (rel, List.mapi (fun i t -> value_or look t (C.AF (j, i))) (cols rel))) all

let query_fact look cols ((qr, args) : C.query) : C.fact =
  ( qr,
    List.mapi
      (fun i t ->
        match Option.bind (Option.join (List.nth_opt args i)) (ev look) with Some v -> v | None -> default_of t)
      (cols qr) )

let show_query look ((qr, args) : C.query) =
  qr ^ "("
  ^ String.concat ", "
      (List.map
         (function
           | Some t -> (match ev look t with Some v -> Zint.show_value v | None -> "_")
           | None -> "_")
         args)
  ^ ")"

(* facts asked for by queries the case says exist, and text for the ones it
   says do not (only the first [nneg] queries are the rules' own [not]s) *)
let query_parts look cols nneg (qs : C.query list) : C.fact list * string list =
  let pos = List.filteri (fun k _ -> look (C.AE k) = Some (C.VBool true)) qs in
  let neg = List.filteri (fun k _ -> k < nneg && look (C.AE k) = Some (C.VBool false)) qs in
  (* two rules' [not]s of one fact say it once *)
  let neg = List.fold_left (fun acc q -> let t = "no " ^ show_query look q in if List.mem t acc then acc else acc @ [ t ]) [] neg in
  (List.map (query_fact look cols) pos, neg)

let conflict ks (outs : (C.rule * C.fact) list) =
  let agree (f : C.fact) (g : C.fact) = List.for_all (fun i -> List.nth_opt (snd f) i = List.nth_opt (snd g) i) ks in
  let rec go = function
    | [] -> None
    | (r, f) :: rest -> (
        match List.find_opt (fun (_, g) -> g <> f && agree f g) rest with Some (r', g) -> Some ((r, f), (r', g)) | None -> go rest)
  in
  go outs

let render ~(line_of : C.rule -> int) facts absent made tail =
  let lines = List.map Zint.show_fact facts @ absent in
  Printf.sprintf "\n  Nothing rules out this case (found by the compiler, and confirmed by running the rules on it):\n    %s\n%s%s"
    (if lines = [] then "(no facts at all)" else String.concat "\n    " lines)
    (String.concat ""
       (List.map
          (fun (r, f, why) ->
            if line_of r > 0 then Printf.sprintf "  the rule at line %d makes %s%s\n" (line_of r) (Zint.show_fact f) why
            else Printf.sprintf "  a rule makes %s%s\n" (Zint.show_fact f) why)
          made))
    tail

(* drop the facts a failure does not need, one at a time *)
let minimize (still : C.db -> bool) (db : C.db) : C.db =
  List.fold_left
    (fun kept f ->
      let without = List.filter (fun g -> g <> f) kept in
      if still without then without else kept)
    db db

let fuel = 100_000

let whole_text ~all_base =
  if all_base then
    "  A whole tick of the program on these facts does the same: unless the program can never reach\n  this state, this is a bug.\n"
  else
    "  A whole tick of the program on just the input and state facts above does the same: unless the\n  program can never reach this state, this is a bug.\n"

(* the case needs view facts the program's rules may never make together *)
let not_whole_text =
  "  But a whole tick of the program on just the input and state facts above does not do this: the\n\
  \  case needs the views to be as shown (present or absent), which the program may never make.\n\
  \  If so, state a property of those views that rules it out.\n"

(* A concrete case of two facts that agree on key [ks] of [r] and differ:
   facts for the rules to read, on which [r1] and [r2] make two such facts. *)
let key_example ~(decls : C.reldecl list) ~(strata : C.rule list list) ~(next_rules : C.rule list)
    ~(is_base : string -> bool) ~(line_of : C.rule -> int) ?(valid = fun _ -> true) (r : string) (ks : int list)
    (r1 : C.rule) (r2 : C.rule)
    (lits : C.lit list) : string option =
  let cols rel = match C.cols decls rel with Some ts -> ts | None -> [] in
  let defs = List.concat strata in
  let all = C.insts r1.C.body @ C.insts r2.C.body in
  let h2 = List.length all in
  let negs = C.neg_queries (fun x -> C.AV x) r1.C.body @ C.neg_queries (fun x -> C.AW x) r2.C.body in
  let qs = negs @ List.map (fun ((q, _), _) -> q) (C.closures defs all) in
  let ctx b = match C.check_body decls [] b with Some g -> g | None -> [] in
  let g1 = ctx r1.C.body and g2 = ctx r2.C.body in
  let col_ty rel i = List.nth_opt (cols rel) i in
  let ty_of = function
    | C.AV x -> List.assoc_opt x g1
    | C.AW x -> List.assoc_opt x g2
    | C.AH i -> col_ty r i
    | C.AF (j, i) -> if j = h2 then col_ty r i else Option.bind (List.nth_opt all j) (fun (rel, _) -> col_ty rel i)
    | C.AE _ -> Some C.TBool
  in
  let extra = List.concat (List.mapi (fun j (rel, _) -> List.mapi (fun i _ -> C.AF (j, i)) (cols rel)) all) in
  match model ~ty_of ~extra lits with
  | None -> None
  | Some look -> (
      let qfacts, absent = query_parts look cols (List.length negs) qs in
      let made db =
        let outs rr = match run_rule db rr with Some fs -> List.map (fun f -> (rr, f)) fs | None -> [] in
        if r1 == r2 || r1 = r2 then outs r1 else outs r1 @ outs r2
      in
      let db = dedup (read_facts look cols all @ qfacts) in
      let bad d = valid d && conflict ks (made d) <> None in
      if not (bad db) then None
      else
        let db = minimize bad db in
        match conflict ks (made db) with
        | None -> None
        | Some ((ra, fa), (rb, fb)) ->
            let next = r1.C.rwhen = C.Next in
            let base = List.filter (fun (rel, _) -> is_base rel) db in
            let whole =
              match C.run_strata fuel strata (C.norm base) with
              | Some d ->
                  let made =
                    if next then
                      List.concat_map
                        (fun (nr : C.rule) ->
                          if nr.C.head = r then match run_rule d nr with Some fs -> List.map (fun f -> (nr, f)) fs | None -> []
                          else [])
                        next_rules
                    else List.filter_map (fun ((rel, _) as f) -> if rel = r then Some (r1, f) else None) d
                  in
                  conflict ks made <> None
              | None -> false
            in
            let tail = if whole then whole_text ~all_base:(List.length base = List.length db) else not_whole_text in
            Some (render ~line_of db absent [ (ra, fa, ""); (rb, fb, "") ] tail))

(* A concrete case of a rule making a fact that breaks property [pr]. *)
let prop_example ~(decls : C.reldecl list) ~(line_of : C.rule -> int) ?(valid = fun _ -> true)
    ((rel, pr) : C.rel * C.prop) (r : C.rule)
    (lits : C.lit list) : string option =
  let cols rel = match C.cols decls rel with Some ts -> ts | None -> [] in
  let all = C.insts r.C.body in
  let g = match C.check_body decls [] r.C.body with Some g -> g | None -> [] in
  let col_ty rel i = List.nth_opt (cols rel) i in
  let ty_of = function
    | C.AV x -> List.assoc_opt x g
    | C.AH i -> col_ty r.C.head i
    | C.AF (j, i) -> Option.bind (List.nth_opt all j) (fun (rel, _) -> col_ty rel i)
    | C.AW _ -> None
    | C.AE _ -> Some C.TBool
  in
  let extra = List.concat (List.mapi (fun j (rel, _) -> List.mapi (fun i _ -> C.AF (j, i)) (cols rel)) all) in
  let bad db =
    if not (valid db) then None
    else
    match run_rule db r with
    | None -> None
    | Some fs -> List.find_opt (fun f -> not (C.inv_check [ (rel, pr) ] (C.norm db) [ f ])) fs
  in
  match model ~ty_of ~extra lits with
  | None -> debug "prop_example: no model"; None
  | Some look -> (
      let db = dedup (read_facts look cols all) in
      if debugging then
        debug (Printf.sprintf "prop_example: facts %s; valid %b; makes %s"
                 (String.concat " " (List.map Zint.show_fact db)) (valid db)
                 (match run_rule db r with Some fs -> String.concat " " (List.map Zint.show_fact fs) | None -> "(aggregate)"));
      if bad db = None then None
      else
        let db = minimize (fun d -> bad d <> None) db in
        match bad db with
        | None -> None
        | Some f -> Some (render ~line_of db [] [ (r, f, ", which breaks it") ] ""))

(* A concrete request no rule answers: the request, and facts (with [absent]
   ones) on which no rule makes an answer to it. [qs] are the checker's
   queries, numbered as its atoms [AE j]; the request's columns are [AF 0 i]. *)
let answer_example ~(decls : C.reldecl list) ~(strata : C.rule list list) ~(is_base : string -> bool)
    ?(valid = fun _ -> true)
    (src : string) (k : int) (targets : (string * int) list) (qs : C.query list) (lits : C.lit list) : string option =
  let cols rel = match C.cols decls rel with Some ts -> ts | None -> [] in
  let ty_of = function C.AF (0, i) -> List.nth_opt (cols src) i | C.AE _ -> Some C.TBool | _ -> None in
  let extra = List.mapi (fun i _ -> C.AF (0, i)) (cols src) in
  match model ~ty_of ~extra lits with
  | None -> None
  | Some look -> (
      let req = (src, List.mapi (fun i t -> value_or look t (C.AF (0, i))) (cols src)) in
      let key = List.nth_opt (snd req) k in
      let qfacts, absent = query_parts look cols (List.length qs) qs in
      let answered (d : C.db) =
        List.exists (fun (rel, vs) -> match List.assoc_opt rel targets with Some kt -> List.nth_opt vs kt = key | None -> false) d
      in
      let rules = List.filter (fun (ru : C.rule) -> List.mem_assoc ru.C.head targets) (List.concat strata) in
      let unanswered db =
        valid db && List.mem req db
        && List.for_all (fun ru -> match run_rule db ru with Some fs -> not (answered fs) | None -> false) rules
      in
      let db = dedup (req :: qfacts) in
      if not (unanswered db) then None
      else
        let db = minimize unanswered db in
        let base = List.filter (fun (rel, _) -> is_base rel) db in
        let whole = match C.run_strata fuel strata (C.norm base) with Some d -> not (answered d) | None -> false in
        let tail = if whole then whole_text ~all_base:(List.length base = List.length db) else not_whole_text in
        let lines = List.map Zint.show_fact db @ absent in
        Some
          (Printf.sprintf
             "\n  Nothing rules out this case (found by the compiler, and confirmed by running the rules on it):\n    %s\n  and no rule answers it.\n%s"
             (String.concat "\n    " lines) tail))
