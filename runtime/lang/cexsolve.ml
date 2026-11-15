(* Concrete values for a case. When the verified checker cannot rule out a
   case, it returns it as literals over atoms (rule variables, columns of
   facts, "there is a fact like ..."). [model] searches for values of those
   atoms that make every literal true.

   Nothing here is trusted (see Cex): a valuation it finds is only shown once
   running the rules (the extracted core) on the facts it gives reproduces
   the failure.

   The search assigns one atom at a time and backtracks. What makes it more
   than a blind enumeration:
   - linear integer equalities are solved exactly first (Gaussian elimination
     over the rationals): each pivot atom is then computed from the free
     atoms, never guessed, so [a + b == 3337, a - b == 1001] needs no search;
   - every linear inequality becomes a bound on the last free atom of it that
     is not yet assigned, and the candidates for an atom are its bounds and
     the plain values inside them, so [b > 2000, a + b == 3337] gives b = 2001
     at once;
   - an equality with one side known gives the other side's value (also
     through ++, len, int(...), lower and upper);
   - pools for every type: pairs, enums (sums) and lists, not just numbers
     and strings. *)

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

let holds_with look l =
  match l with
  | C.LTrue t -> ev look t = Some (C.VBool true)
  | C.LFalse t -> ev look t = Some (C.VBool false)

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

let dedup l =
  let seen = Hashtbl.create 16 in
  List.filter (fun x -> if Hashtbl.mem seen x then false else (Hashtbl.add seen x (); true)) l

let rec take n l = match l with x :: r when n > 0 -> x :: take (n - 1) r | _ -> []

(* ---------- pools ---------- *)

(* Values worth trying for an atom of type [t]: a few plain ones first (so
   examples read naturally), then the constants of the case (and their
   neighbours, for integers), then less plain ones. Pairs, enums and lists
   are built from their parts' pools; a list from distinct elements, in the
   order a [collect] keeps them. *)
let rec pool ?(depth = 2) (cs : C.value list) (t : C.ty) : C.value list =
  let mine = List.filter (vtype_ok t) cs in
  match t with
  | C.TUnit -> [ C.VUnit ]
  | C.TBool -> [ C.VBool true; C.VBool false ]
  | C.TInt ->
      dedup
        (List.map (fun k -> C.VInt (z k)) [ 1; 2; 3; 0 ]
        @ (List.concat_map (fun v -> [ Some v; add_int v 1; add_int v (-1) ]) mine |> List.filter_map Fun.id)
        @ List.map (fun k -> C.VInt (z k)) [ 10; 1000; -1; 4; 5; 100 ])
  | C.TStr ->
      dedup
        (List.map (fun s -> C.VStr s) [ "a"; "b" ]
        @ mine
        @ List.map (fun s -> C.VStr s) [ "c"; "1"; "abc"; ""; " "; "a b"; "A"; "0"; "-1" ])
  | C.TProd (a, b) ->
      if depth <= 0 then dedup (mine @ [ default_of t ])
      else
        let pa = take 3 (pool ~depth:(depth - 1) cs a) and pb = take 3 (pool ~depth:(depth - 1) cs b) in
        dedup (mine @ List.concat_map (fun x -> List.map (fun y -> C.VPair (x, y)) pb) pa)
  | C.TSum (a, b) ->
      (* an enum's constructors nest to the right: do not count them as depth *)
      dedup
        (mine
        @ List.map (fun v -> C.VInl v) (take 3 (pool ~depth cs a))
        @ List.map (fun v -> C.VInr v) (take 6 (pool ~depth cs b)))
  | C.TList a ->
      if depth <= 0 then dedup (mine @ [ C.VNil ])
      else
        let pa = dedup (take 4 (pool ~depth:(depth - 1) cs a)) in
        let lst vs = C.list_to_value (C.canon vs) in
        dedup
          (mine @ [ C.VNil ]
          @ List.map (fun v -> lst [ v ]) pa
          @ List.map (fun n -> lst (take n pa)) [ 2; 3; 4 ])

(* ---------- linear integer constraints ---------- *)

(* sum of coefficient * atom, plus a constant, over the rationals *)
type lin = { co : (C.atom * Q.t) list; k : Q.t }

let lin_scale q (a : lin) =
  if Q.equal q Q.zero then { co = []; k = Q.zero } else { co = List.map (fun (x, c) -> (x, Q.mul q c)) a.co; k = Q.mul q a.k }

let lin_add (a : lin) (b : lin) =
  let co =
    List.fold_left
      (fun acc (x, c) ->
        match List.assoc_opt x acc with
        | Some d ->
            let s = Q.add c d in
            let acc = List.filter (fun (y, _) -> y <> x) acc in
            if Q.equal s Q.zero then acc else acc @ [ (x, s) ]
        | None -> if Q.equal c Q.zero then acc else acc @ [ (x, c) ])
      a.co b.co
  in
  { co; k = Q.add a.k b.k }

let lin_sub a b = lin_add a (lin_scale Q.minus_one b)

let rec lin ~(int_atom : C.atom -> bool) (t : C.tm) : lin option =
  let l = lin ~int_atom in
  match t with
  | C.TA a -> if int_atom a then Some { co = [ (a, Q.one) ]; k = Q.zero } else None
  | C.TC (C.VInt n) -> Some { co = []; k = Q.of_bigint n }
  | C.TBin (C.OAdd, x, y) -> ( match (l x, l y) with Some a, Some b -> Some (lin_add a b) | _ -> None)
  | C.TBin (C.OSub, x, y) -> ( match (l x, l y) with Some a, Some b -> Some (lin_sub a b) | _ -> None)
  | C.TBin (C.OMul, x, y) -> (
      match (l x, l y) with
      | Some a, Some b when a.co = [] -> Some (lin_scale a.k b)
      | Some a, Some b when b.co = [] -> Some (lin_scale b.k a)
      | _ -> None)
  | C.TUn (C.ONeg, x) -> Option.map (lin_scale Q.minus_one) (l x)
  | _ -> None

type cons = Eq of lin | Le of lin (* = 0, <= 0 *) | Ne of lin

let one = { co = []; k = Q.one }

let cons_of_lit ~int_atom (l : C.lit) : cons option =
  let both x y f = match (lin ~int_atom x, lin ~int_atom y) with Some a, Some b -> Some (f a b) | _ -> None in
  match l with
  | C.LTrue (C.TBin (C.OEq, x, y)) -> both x y (fun a b -> Eq (lin_sub a b))
  | C.LFalse (C.TBin (C.OEq, x, y)) -> both x y (fun a b -> Ne (lin_sub a b))
  | C.LTrue (C.TBin (C.OLt, x, y)) -> both x y (fun a b -> Le (lin_add (lin_sub a b) one))
  | C.LTrue (C.TBin (C.OLe, x, y)) -> both x y (fun a b -> Le (lin_sub a b))
  | C.LFalse (C.TBin (C.OLt, x, y)) -> both x y (fun a b -> Le (lin_sub b a))
  | C.LFalse (C.TBin (C.OLe, x, y)) -> both x y (fun a b -> Le (lin_add (lin_sub b a) one))
  | _ -> None

(* which atom of an equation to compute from the others: one with a unit
   coefficient if there is one (its value is then an integer whenever the
   others are), and a head column or a variable before a fact's column, so
   that the facts shown keep the plain values the search picks for them *)
let pivot_rank ((a : C.atom), c) =
  (if Q.equal (Q.abs c) Q.one then 0 else 10)
  + match a with C.AH _ -> 0 | C.AV _ | C.AW _ -> 1 | C.AF _ -> 2 | C.AE _ -> 3

let subst_lin (p, (e : lin)) (l : lin) =
  match List.assoc_opt p l.co with
  | None -> l
  | Some c -> lin_add { l with co = List.filter (fun (x, _) -> x <> p) l.co } (lin_scale c e)

(* Reduced row echelon form of the equalities: pivots, each equal to a
   linear form over atoms that are no pivot. None: they contradict. *)
let eliminate (eqs : lin list) : (C.atom * lin) list option =
  let rec go piv = function
    | [] -> Some piv
    | l :: rest -> (
        let l = List.fold_left (fun l pe -> subst_lin pe l) l piv in
        match l.co with
        | [] -> if Q.equal l.k Q.zero then go piv rest else None
        | co ->
            let p, c =
              List.fold_left (fun best x -> if pivot_rank x < pivot_rank best then x else best) (List.hd co) (List.tl co)
            in
            let e = lin_scale (Q.neg (Q.inv c)) { l with co = List.filter (fun (x, _) -> x <> p) l.co } in
            let piv = List.map (fun (q, f) -> (q, subst_lin (p, e) f)) piv in
            go (piv @ [ (p, e) ]) rest)
  in
  go [] eqs

let qint (q : Q.t) : C.value option = if Z.equal (Q.den q) Z.one then Some (C.VInt (Q.num q)) else None

(* ---------- suggestions from the literals ---------- *)

(* Values suggested by the literals for atom [a], given what is assigned:
   the other side of a comparison with [a] (or an atom the literals say
   equals it, [same]), and its neighbours; inverses of ++, len, int(...),
   lower and upper; a prefix. [forced] when an equality fixes the value. *)
let suggested look (lits : C.lit list) (same : C.atom -> bool) : C.value list * bool =
  let is_a t = match t with C.TA b -> same b | _ -> false in
  let free t = not (List.exists same (tm_atoms t)) in
  let forced = ref false in
  let known t = if free t then ev look t else None in
  let sug =
    List.concat_map
      (fun l ->
        let pos = match l with C.LTrue _ -> true | C.LFalse _ -> false in
        match lit_tm l with
        | C.TBin (C.OPrefix, p, x) when is_a x && pos -> (
            match known p with Some (C.VStr s) -> [ C.VStr s; C.VStr (s ^ "a"); C.VStr (s ^ "/1") ] | _ -> [])
        | C.TBin (((C.OEq | C.OLt | C.OLe) as o), x, y) -> (
            let other = if is_a x then Some y else if is_a y then Some x else None in
            (* [f(a)] against a known value: values of [a] that make [f(a)]
               that value, or near it *)
            let inverse f =
              let un_a t = match t with C.TUn (g, b) -> g = f && is_a b | _ -> false in
              let other = if un_a x then Some y else if un_a y then Some x else None in
              match other with
              | Some t -> (
                  match (f, known t) with
                  | C.OStrLen, Some (C.VInt n) ->
                      let n = Zint.int_of_z n in
                      List.concat_map
                        (fun k -> if k >= 0 && k <= 64 then [ C.VStr (String.make k 'a'); C.VStr (String.make k 'b') ] else [])
                        [ n; n + 1; n - 1 ]
                  | C.OParseInt, Some (C.VInt n) -> [ C.VStr (Big_int_Z.string_of_big_int n) ]
                  | (C.OLower | C.OUpper), Some (C.VStr s) -> [ C.VStr s ]
                  | _ -> [])
              | None -> []
            in
            (* [a ++ t] or [t ++ a] equal to a known string *)
            let concat cat other =
              match (cat, known other) with
              | C.TBin (C.OConcat, p, q), Some (C.VStr s) when o = C.OEq && pos -> (
                  let n = String.length s in
                  if is_a p then
                    match known q with
                    | Some (C.VStr t) when String.ends_with ~suffix:t s ->
                        forced := true;
                        [ C.VStr (String.sub s 0 (n - String.length t)) ]
                    | _ -> []
                  else if is_a q then
                    match known p with
                    | Some (C.VStr t) when String.starts_with ~prefix:t s ->
                        forced := true;
                        [ C.VStr (String.sub s (String.length t) (n - String.length t)) ]
                    | _ -> []
                  else [])
              | _ -> []
            in
            match other with
            | Some t when free t -> (
                match ev look t with
                | Some v ->
                    if o = C.OEq && pos then (
                      forced := true;
                      [ v ])
                    else if o = C.OEq then []
                    else List.filter_map Fun.id [ Some v; add_int v 1; add_int v (-1); add_int v 2; add_int v (-2) ]
                | None -> [])
            | _ -> concat x y @ concat y x @ List.concat_map inverse [ C.OStrLen; C.OParseInt; C.OLower; C.OUpper ])
        | _ -> [])
      lits
  in
  (dedup sug, !forced)

(* ---------- the search ---------- *)

let show_atom = function
  | C.AV x -> x
  | C.AW x -> x ^ "'"
  | C.AH i -> "H" ^ string_of_int i
  | C.AF (j, i) -> Printf.sprintf "F%d.%d" j i
  | C.AE k -> "E" ^ string_of_int k

let rec show_tm = function
  | C.TA a -> show_atom a
  | C.TC v -> Zint.show_value v
  | C.TUn (o, a) ->
      (match o with
       | C.OStrLen -> "len" | C.OLower -> "lower" | C.OParseInt -> "int" | C.OChars -> "chars" | C.OUpper -> "upper"
       | C.ONot -> "not" | C.ONeg -> "-" | _ -> "un")
      ^ "(" ^ show_tm a ^ ")"
  | C.TBin (o, a, b) ->
      let op =
        match o with
        | C.OEq -> "==" | C.OLt -> "<" | C.OLe -> "<=" | C.OAdd -> "+" | C.OSub -> "-" | C.OMul -> "*"
        | C.OAnd -> "&&" | C.OOr -> "||" | C.OConcat -> "++" | C.OPrefix -> "prefix" | _ -> "op"
      in
      "(" ^ show_tm a ^ " " ^ op ^ " " ^ show_tm b ^ ")"
  | C.TIf (c, a, b) -> "if " ^ show_tm c ^ " then " ^ show_tm a ^ " else " ^ show_tm b
  | C.TPr (a, b) -> "(" ^ show_tm a ^ ", " ^ show_tm b ^ ")"
  | C.TE (_, e, a) -> Coreshow.te_show show_tm e a

(* A valuation of the atoms of [lits] (and [extra]) that satisfies every
   literal, if a bounded search finds one.
   [members]: atoms that must be elements of a list (a rule's [x in e]).
   [cands]: candidates for an atom computed elsewhere (given what is
   assigned), tried in place of the pool: an aggregate's possible lists.
   [budget]: nodes the search may visit. *)
let model ~(ty_of : C.atom -> C.ty option) ?(extra = []) ?(members = [])
    ?(cands : (C.atom -> (C.atom -> C.value option) -> C.value list option) option) ?(budget = 50_000)
    (lits : C.lit list) : (C.atom -> C.value option) option =
  let lits = List.filter (fun l -> l <> C.gave_up) lits in
  let atoms =
    dedup (List.concat_map (fun l -> tm_atoms (lit_tm l)) lits @ List.concat_map (fun (a, t) -> a :: tm_atoms t) members)
  in
  let ty a = match a with C.AE _ -> Some C.TBool | _ -> ty_of a in
  if List.exists (fun a -> ty a = None) atoms then begin
    debug (Printf.sprintf "untyped atoms: %s" (String.concat ", " (List.map show_atom (List.filter (fun a -> ty a = None) atoms))));
    None
  end
  else
    let int_atom a = ty a = Some C.TInt in
    let cs = dedup (List.concat_map (fun l -> consts (lit_tm l)) lits) in
    let cons = List.filter_map (cons_of_lit ~int_atom) lits in
    let eqs = List.filter_map (function Eq l -> Some l | _ -> None) cons in
    match eliminate eqs with
    | None ->
        debug "the linear equalities contradict";
        None
    | Some piv -> (
        let sub l = List.fold_left (fun l pe -> subst_lin pe l) l piv in
        let les = List.filter_map (function Le l -> Some (sub l) | _ -> None) cons in
        if List.exists (fun l -> l.co = [] && Q.gt l.k Q.zero) les then begin
          debug "the linear inequalities contradict";
          None
        end
        else
          let m : (C.atom, C.value) Hashtbl.t = Hashtbl.create 32 in
          let look = Hashtbl.find_opt m in
          let qval a = match look a with Some (C.VInt n) -> Some (Q.of_bigint n) | _ -> None in
          (* the value of a linear form, if its atoms are assigned *)
          let lin_val (l : lin) =
            List.fold_left
              (fun acc (x, c) -> match (acc, qval x) with Some s, Some v -> Some (Q.add s (Q.mul c v)) | _ -> None)
              (Some l.k) l.co
          in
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
          let same_as a =
            match List.find_opt (List.mem a) classes with Some c -> fun b -> List.mem b c | None -> fun b -> b = a
          in
          let lits_of a = List.filter (fun l -> List.mem a (tm_atoms (lit_tm l))) lits in
          let mem_of a = List.filter (fun (x, t) -> x = a || List.mem a (tm_atoms t)) members in
          let ready_atoms l = List.for_all (Hashtbl.mem m) l in
          let freq a = List.length (lits_of a) in
          (* the integer interval inequalities give [a], the other atoms of
             each being assigned *)
          let bounds a =
            List.fold_left
              (fun (lo, hi) (l : lin) ->
                match List.assoc_opt a l.co with
                | None -> (lo, hi)
                | Some c -> (
                    match lin_val { l with co = List.filter (fun (x, _) -> x <> a) l.co } with
                    | None -> (lo, hi)
                    | Some rest ->
                        (* c * a + rest <= 0 *)
                        let r = Q.div (Q.neg rest) c in
                        if Q.gt c Q.zero then
                          let b = Z.fdiv (Q.num r) (Q.den r) in
                          (lo, Some (match hi with Some h -> Z.min h b | None -> b))
                        else
                          let b = Z.cdiv (Q.num r) (Q.den r) in
                          ((Some (match lo with Some h -> Z.max h b | None -> b)), hi)))
              (None, None) les
          in
          let pivot_of a = List.assoc_opt a piv in
          (* a pivot is computed once the atoms it depends on are assigned *)
          let determined a =
            match pivot_of a with Some e -> List.for_all (fun (x, _) -> Hashtbl.mem m x) e.co | None -> true
          in
          let member_ready a = List.for_all (fun (x, t) -> x <> a || ready_atoms (tm_atoms t)) members in
          let candidates a =
            let t = Option.get (ty a) in
            (* an atom the literals say equals one already assigned *)
            let same = same_as a in
            match List.find_map (fun b -> if b <> a && same b then look b else None) atoms with
            | Some v -> ([ v ], 2)
            | None -> (
            match pivot_of a with
            | Some e -> (
                match lin_val e with Some q -> (match qint q with Some v -> ([ v ], 2) | None -> ([], 2)) | None -> ([], 0))
            | None -> (
                match List.find_opt (fun (x, _) -> x = a) members with
                | Some (_, tl) -> ( match ev look tl with Some v -> (dedup (C.elems v), 2) | None -> ([], 0))
                | None -> (
                    match Option.bind cands (fun f -> f a look) with
                    | Some vs -> (List.filter (vtype_ok t) vs, 2)
                    | None ->
                        let sug, forced = suggested look lits (same_as a) in
                        if forced then (List.filter (vtype_ok t) sug, 2)
                        else
                          let short =
                            List.stable_sort
                              (fun x y ->
                                match (x, y) with C.VStr a, C.VStr b -> compare (String.length a) (String.length b) | _ -> 0)
                              sug
                          in
                          let base = List.filter (vtype_ok t) (dedup (short @ pool cs t)) in
                          if not (int_atom a) then (base, 0)
                          else
                            let lo, hi = bounds a in
                            let inside v =
                              match v with
                              | C.VInt n ->
                                  (match lo with Some l -> Z.geq n l | None -> true)
                                  && (match hi with Some h -> Z.leq n h | None -> true)
                              | _ -> false
                            in
                            let vi n = C.VInt n in
                            let edges =
                              match (lo, hi) with
                              | Some l, Some h ->
                                  [ vi l; vi (Z.succ l); vi h; vi (Z.pred h); vi (Z.fdiv (Z.add l h) (Z.of_int 2)) ]
                              | Some l, None -> [ vi l; vi (Z.succ l); vi (Z.add l (Z.of_int 2)); vi (Z.add l (Z.of_int 10)) ]
                              | None, Some h -> [ vi h; vi (Z.pred h); vi (Z.sub h (Z.of_int 2)); vi (Z.sub h (Z.of_int 10)) ]
                              | None, None -> []
                            in
                            (List.filter inside (dedup (base @ edges)), if lo <> None || hi <> None then 1 else 0))))
          in
          let nodes = ref 0 in
          let rec go (todo : C.atom list) =
            incr nodes;
            if !nodes > budget then false
            else
              match todo with
              | [] -> true
              | _ ->
                  (* atoms that can be assigned now: not a pivot or a member
                     still waiting for what it depends on *)
                  let now = List.filter (fun a -> determined a && member_ready a) todo in
                  let now = if now = [] then todo else now in
                  let scored = List.map (fun a -> let c, f = candidates a in (a, c, f)) now in
                  (* an atom whose value is fixed first, then one the
                     inequalities bound, then the most constrained *)
                  let a, cands_a, _ =
                    List.fold_left
                      (fun ((b, _, pb) as best) ((a, _, pa) as x) ->
                        if pa > pb || (pa = pb && freq a > freq b) then x else best)
                      (List.hd scored) (List.tl scored)
                  in
                  let rest = List.filter (fun b -> b <> a) todo in
                  List.exists
                    (fun v ->
                      Hashtbl.replace m a v;
                      let ok =
                        List.for_all (fun l -> (not (ready_atoms (tm_atoms (lit_tm l)))) || holds_with look l) (lits_of a)
                        && List.for_all
                             (fun (x, t) ->
                               (not (ready_atoms (x :: tm_atoms t)))
                               || match (look x, ev look t) with Some v, Some l -> List.mem v (C.elems l) | _ -> false)
                             (mem_of a)
                      in
                      (ok && go rest)
                      || (Hashtbl.remove m a;
                          false))
                    cands_a
          in
          let found = go atoms in
          if debugging && not found then
            List.iter (fun l -> debug ((match l with C.LTrue _ -> "  T " | C.LFalse _ -> "  F ") ^ show_tm (lit_tm l))) lits;
          debug
            (Printf.sprintf "model search: %d atoms (%d computed), %d literals, %d nodes, found %b" (List.length atoms)
               (List.length piv) (List.length lits) !nodes found);
          if found then (
            List.iter
              (fun a ->
                if not (Hashtbl.mem m a) then
                  match ty a with
                  | Some t -> Hashtbl.replace m a (match pool cs t with v :: _ -> v | [] -> default_of t)
                  | None -> ())
              extra;
            Some (fun a -> Hashtbl.find_opt m a))
          else None)
