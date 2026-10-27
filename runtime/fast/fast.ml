(* A fast, unverified evaluator of ol programs, for olr's ticks.

   The proved evaluator (Oc_core: IncrState.ist_tick) is the reference:
   this one computes the same outputs (checked against it on recorded
   traces, tests/fast_agree), faster on ticks that change much.

   - Relations are hash tables of facts, each with the number of ways it is
     derived (its body solutions), and indexes by the columns lookups bind,
     built when first needed and kept as facts come and go.
   - A tick pushes the changes of the inputs and the state through the
     strata in order. A rule's change is the sum, over each literal that
     changed, of its solutions with that literal's change, the literals
     before it as they are now and those after it as they were (counting
     maintenance; a negation's change is its pattern's existence flipping).
   - An aggregate keeps, for each group, how many solutions give each value;
     a group's fact is its canonical list of values.
   - A stratum whose reads changed much (or that reads its own heads) is
     worked out again in full and compared with what it had.
   - The next rules are views of the final facts; their changes are the
     state's changes in the next tick. *)

module C = Oc_core

exception Fail

(* ---------- facts ---------- *)

let rec veq (a : C.value) (b : C.value) =
  a == b
  ||
  match (a, b) with
  | C.VStr x, C.VStr y -> String.equal x y
  | C.VInt x, C.VInt y -> Z.equal x y
  | C.VBool x, C.VBool y -> x = y
  | C.VPair (a1, a2), C.VPair (b1, b2) -> veq a1 b1 && veq a2 b2
  | C.VInl x, C.VInl y | C.VInr x, C.VInr y -> veq x y
  | C.VCons (a1, a2), C.VCons (b1, b2) -> veq a1 b1 && veq a2 b2
  | C.VNil, C.VNil | C.VUnit, C.VUnit -> true
  | _ -> false

let rec vseq (a : C.value list) (b : C.value list) =
  a == b || match (a, b) with x :: a', y :: b' -> veq x y && vseq a' b' | [], [] -> true | _ -> false

(* a string's hash from its length and its first and last bytes (long texts
   and style values are hashed often; equality still compares them whole) *)
let shash s =
  let n = String.length s in
  if n <= 64 then Hashtbl.hash s else
  let h = ref n in
  let take i = h := (!h * 31) + Char.code (String.unsafe_get s i) in
  if n <= 24 then for i = 0 to n - 1 do take i done
  else begin
    for i = 0 to 11 do take i done;
    for i = n - 12 to n - 1 do take i done
  end;
  !h

(* a value's hash from at most its first [budget] parts (a long list, or a
   deep record, is not walked whole) *)
let rec vhash_b (budget : int ref) (h : int) (v : C.value) =
  if !budget <= 0 then h
  else begin
    decr budget;
    match v with
    | C.VStr s -> (h * 31) + shash s
    | C.VInt z -> (h * 31) + Z.hash z
    | C.VBool b -> (h * 31) + if b then 7 else 3
    | C.VPair (a, b) -> vhash_b budget (vhash_b budget ((h * 31) + 11) a) b
    | C.VInl a -> vhash_b budget ((h * 31) + 13) a
    | C.VInr a -> vhash_b budget ((h * 31) + 17) a
    | C.VCons (a, b) -> vhash_b budget (vhash_b budget ((h * 31) + 19) a) b
    | C.VNil -> (h * 31) + 23
    | C.VUnit -> (h * 31) + 29
  end

let vhash h v = vhash_b (ref 24) h v

let vshash l =
  let budget = ref 24 in
  List.fold_left (vhash_b budget) 5381 l land max_int

(* a fact (or a key), with its hash worked out once *)
type fk = { vs : C.value list; h : int }

let mk vs = { vs; h = vshash vs }

module FH = Hashtbl.Make (struct
  type t = fk
  let equal a b = a == b || (a.h = b.h && vseq a.vs b.vs)
  let hash k = k.h
end)

module SH = Hashtbl.Make (struct
  type t = string
  let equal = String.equal
  let hash = Hashtbl.hash
end)

module VH = Hashtbl.Make (struct
  type t = C.value
  let equal = veq
  let hash v = vhash 0 v land max_int
end)

(* ---------- relations ---------- *)

(* an index's bucket: the facts with one key. Most hold a few, kept as a
   list (a hash table each would be most of the heap, and of the GC's work);
   one that grows past [bk_max] becomes a hash table. *)
let bk_max = 8

type bk = { mutable small : fk list; mutable n : int; mutable big : unit FH.t option }

let fk_eq (a : fk) (b : fk) = a == b || (a.h = b.h && vseq a.vs b.vs)

let bk_one f = { small = [ f ]; n = 1; big = None }

let bk_add b f =
  match b.big with
  | Some t -> FH.replace t f ()
  | None ->
      if not (List.exists (fk_eq f) b.small) then begin
        b.small <- f :: b.small;
        b.n <- b.n + 1;
        if b.n > bk_max then begin
          let t = FH.create (2 * b.n) in
          List.iter (fun x -> FH.replace t x ()) b.small;
          b.big <- Some t;
          b.small <- []
        end
      end

let bk_remove b f =
  match b.big with
  | Some t -> FH.remove t f
  | None ->
      let rec go = function [] -> [] | x :: l -> if fk_eq x f then (b.n <- b.n - 1; l) else x :: go l in
      b.small <- go b.small

let bk_length b = match b.big with Some t -> FH.length t | None -> b.n

let bk_iter f b = match b.big with Some t -> FH.iter (fun x () -> f x) t | None -> List.iter f b.small

let bucket_list b = match b.big with Some t -> FH.fold (fun f () acc -> f :: acc) t [] | None -> b.small

type rstore = {
  rname : string;
  facts : int ref FH.t; (* each fact, with how many ways it holds *)
  mutable idx : (int list * bk FH.t) list; (* by columns: key -> facts *)
  (* this tick's change *)
  mutable added : unit FH.t;
  mutable removed : unit FH.t;
  mutable added_l : fk list;
  mutable removed_l : fk list;
  mutable ridx : (int list * bk FH.t) list; (* the removed facts by columns *)
  mutable changed : bool;
  mutable dmemo : (fk list * fk list) option; (* the change, as it ended *)
}

let new_store name =
  { rname = name; facts = FH.create 16; idx = []; added = FH.create 1; removed = FH.create 1; added_l = []; removed_l = [];
    ridx = []; changed = false; dmemo = None }

(* the columns' values (cols ascending) *)
let key_of cols (f : fk) =
  let rec go i cols f =
    match (cols, f) with
    | [], _ | _, [] -> []
    | c :: cols', v :: f' -> if c = i then v :: go (i + 1) cols' f' else go (i + 1) cols f'
  in
  mk (go 0 cols f.vs)

let idx_add ix cols f =
  let k = key_of cols f in
  match FH.find_opt ix k with
  | Some b -> bk_add b f
  | None -> FH.add ix k (bk_one f)

let idx_remove ix cols f =
  let k = key_of cols f in
  match FH.find_opt ix k with
  | Some b ->
      bk_remove b f;
      if bk_length b = 0 then FH.remove ix k
  | None -> ()

(* column lists compared without the polymorphic compare (slow on OCaml 4) *)
let rec cols_eq (a : int list) (b : int list) =
  match (a, b) with x :: a', y :: b' -> Int.equal x y && cols_eq a' b' | [], [] -> true | _ -> false

let rec cols_assoc cols = function [] -> None | (c, ix) :: l -> if cols_eq c cols then Some ix else cols_assoc cols l

let index_of (s : rstore) cols =
  match cols_assoc cols s.idx with
  | Some ix -> ix
  | None ->
      let ix = FH.create (max 16 (FH.length s.facts)) in
      FH.iter (fun f _ -> idx_add ix cols f) s.facts;
      s.idx <- (cols, ix) :: s.idx;
      ix

let removed_index (s : rstore) cols =
  match cols_assoc cols s.ridx with
  | Some ix -> ix
  | None ->
      let ix = FH.create 16 in
      List.iter (fun f -> idx_add ix cols f) s.removed_l;
      s.ridx <- (cols, ix) :: s.ridx;
      ix

(* the relations changed this tick (their changes are cleared at the next) *)
let dirty : rstore list ref = ref []

let mark (s : rstore) = if not s.changed then begin s.changed <- true; dirty := s :: !dirty end

(* a fact appears or goes (its count passed 0): the indexes and the change *)
let fact_in (s : rstore) f =
  mark s;
  s.dmemo <- None;
  List.iter (fun (cols, ix) -> idx_add ix cols f) s.idx;
  if FH.mem s.removed f then FH.remove s.removed f
  else begin
    FH.replace s.added f ();
    s.added_l <- f :: s.added_l
  end;
  s.changed <- true

let fact_out (s : rstore) f =
  mark s;
  s.dmemo <- None;
  List.iter (fun (cols, ix) -> idx_remove ix cols f) s.idx;
  if FH.mem s.added f then FH.remove s.added f
  else begin
    FH.replace s.removed f ();
    s.removed_l <- f :: s.removed_l;
    List.iter (fun (cols, ix) -> idx_add ix cols f) s.ridx
  end;
  s.changed <- true

(* add d ways a fact holds *)
let bump (s : rstore) f d =
  if d <> 0 then
    match FH.find_opt s.facts f with
    | Some c ->
        let c' = !c + d in
        if c' <= 0 then begin
          FH.remove s.facts f;
          fact_out s f
        end
        else c := c'
    | None ->
        if d > 0 then begin
          FH.add s.facts f (ref d);
          fact_in s f
        end

(* the change, as it ended (a fact added then removed is neither) *)
let dmemo (s : rstore) =
  match s.dmemo with
  | Some d -> d
  | None ->
      let d = (List.filter (fun f -> FH.mem s.added f) s.added_l, List.filter (fun f -> FH.mem s.removed f) s.removed_l) in
      s.dmemo <- Some d;
      d

let delta_added (s : rstore) = fst (dmemo s)
let delta_removed (s : rstore) = snd (dmemo s)

let clear_delta (s : rstore) =
  if s.changed then begin
    s.added <- FH.create 1;
    s.removed <- FH.create 1;
    s.added_l <- [];
    s.removed_l <- [];
    s.ridx <- [];
    s.dmemo <- None;
    s.changed <- false
  end

(* the facts with these column values, now or as they were at the tick's start *)
let lookup_new (s : rstore) cols key =
  if (match cols with [] -> true | _ -> false) then FH.fold (fun f _ acc -> f :: acc) s.facts []
  else match FH.find_opt (index_of s cols) (mk key) with Some b -> bucket_list b | None -> []

let lookup_old (s : rstore) cols key =
  let now = lookup_new s cols key in
  if not s.changed then now
  else
    let now = List.filter (fun f -> not (FH.mem s.added f)) now in
    let gone =
      if (match cols with [] -> true | _ -> false) then delta_removed s
      else match FH.find_opt (removed_index s cols) (mk key) with Some b -> List.filter (fun f -> FH.mem s.removed f) (bucket_list b) | None -> []
    in
    gone @ now

(* each fact with these column values, now or as it was at the tick's start
   (without building lists) *)
let iter_new (s : rstore) cols key (f : fk -> unit) =
  if (match cols with [] -> true | _ -> false) then FH.iter (fun x _ -> f x) s.facts
  else match FH.find_opt (index_of s cols) (mk key) with Some b -> bk_iter f b | None -> ()

let iter_old (s : rstore) cols key (f : fk -> unit) =
  if not s.changed then iter_new s cols key f
  else begin
    iter_new s cols key (fun x -> if not (FH.mem s.added x) then f x);
    if (match cols with [] -> true | _ -> false) then List.iter f (delta_removed s)
    else
      match FH.find_opt (removed_index s cols) (mk key) with
      | Some b -> bk_iter (fun x -> if FH.mem s.removed x then f x) b
      | None -> ()
  end

exception Found

let exists_in iter (p : fk -> bool) = try iter (fun x -> if p x then raise Found); false with Found -> true

(* ---------- expressions: closures over a slot array ---------- *)

type frame = { mutable nslots : int }

let new_slot fr =
  let i = fr.nslots in
  fr.nslots <- i + 1;
  i

let some = function Some v -> v | None -> raise Fail

let rec cexpr fr (sc : (string * int) list) (e : C.expr) : C.value array -> C.value =
  match e with
  | C.EVar x -> (
      match List.assoc_opt x sc with Some i -> fun env -> env.(i) | None -> fun _ -> raise Fail)
  | C.EConst (v, _) -> fun _ -> v
  | C.EUn (o, a) ->
      let fa = cexpr fr sc a in
      fun env -> some (C.eval_unop o (fa env))
  | C.EBin (o, a, b) ->
      let fa = cexpr fr sc a and fb = cexpr fr sc b in
      fun env ->
        let va = fa env in
        let vb = fb env in
        some (C.eval_binop o va vb)
  | C.EPair (a, b) ->
      let fa = cexpr fr sc a and fb = cexpr fr sc b in
      fun env ->
        let va = fa env in
        C.VPair (va, fb env)
  | C.EFst _ | C.ESnd _ -> (
      (* a chain of them (a record's field: records are nested pairs) is
         walked in one closure; path: true for snd, innermost first *)
      let rec chain e path =
        match e with C.EFst a -> chain a (false :: path) | C.ESnd a -> chain a (true :: path) | _ -> (e, path)
      in
      let base, path = chain e [] in
      let path = Array.of_list path in
      let n = Array.length path in
      let rec walk v i =
        if i = n then v
        else match v with
          | C.VPair (x, y) -> walk (if Array.unsafe_get path i then y else x) (i + 1)
          | _ -> raise Fail
      in
      match base with
      | C.EVar x -> (
          match List.assoc_opt x sc with Some s -> fun env -> walk env.(s) 0 | None -> fun _ -> raise Fail)
      | _ ->
          let fb = cexpr fr sc base in
          fun env -> walk (fb env) 0)
  | C.EInl (_, a) ->
      let fa = cexpr fr sc a in
      fun env -> C.VInl (fa env)
  | C.EInr (_, a) ->
      let fa = cexpr fr sc a in
      fun env -> C.VInr (fa env)
  | C.ECase (a, x, l, y, r) -> (
      let fa = cexpr fr sc a in
      let sx = new_slot fr and sy = new_slot fr in
      let fl = cexpr fr ((x, sx) :: sc) l and fr_ = cexpr fr ((y, sy) :: sc) r in
      fun env ->
        match fa env with
        | C.VInl v ->
            env.(sx) <- v;
            fl env
        | C.VInr v ->
            env.(sy) <- v;
            fr_ env
        | _ -> raise Fail)
  | C.EIf (c, a, b) -> (
      let fc = cexpr fr sc c and fa = cexpr fr sc a and fb = cexpr fr sc b in
      fun env -> match fc env with C.VBool true -> fa env | C.VBool false -> fb env | _ -> raise Fail)
  | C.ELet (x, a, b) ->
      let fa = cexpr fr sc a in
      let sx = new_slot fr in
      let fb = cexpr fr ((x, sx) :: sc) b in
      fun env ->
        env.(sx) <- fa env;
        fb env
  | C.ENil _ -> fun _ -> C.VNil
  | C.ECons (h, t) ->
      let fh = cexpr fr sc h and ft = cexpr fr sc t in
      fun env ->
        let vh = fh env in
        C.VCons (vh, ft env)
  | C.EFold (l, i, x, acc, b) ->
      let fl = cexpr fr sc l and fi = cexpr fr sc i in
      let sx = new_slot fr and sa = new_slot fr in
      let fb = cexpr fr ((acc, sa) :: (x, sx) :: sc) b in
      fun env ->
        let vl = fl env in
        let vi = fi env in
        let rec go = function
          | C.VNil -> vi
          | C.VCons (h, t) ->
              let va = go t in
              env.(sx) <- h;
              env.(sa) <- va;
              fb env
          | _ -> raise Fail
        in
        go vl

(* ---------- rule plans ---------- *)

(* a column of an atom: a variable bound before (or by the seed), a constant,
   a variable this atom binds (first time: then again in the same atom, a
   check), or anything *)
type col = Chk of int | Rep of int | Cst of C.value | Bnd of int | Any

type version = New | Old

type step =
  | SPos of rstore * version * int list (* key columns *) * col array
  | SNeg of rstore * version * int list * col array
  | SBind of int * bool * (C.value array -> C.value) (* slot, already bound: check *)
  | SGuard of (C.value array -> C.value)
  | SIn of int * bool * (C.value array -> C.value)
  | SSeed (* the literal the change comes from: already matched *)

type plan = { steps : step array; nslots : int }

type crule = {
  rule : C.rule;
  head : rstore;
  vars : (string, int) Hashtbl.t; (* the rule's variables' slots *)
  fr : frame;
  head_fs : (C.value array -> C.value) list;
  agg : (C.value array -> C.value) option;
  mutable plans : (int option * plan) list; (* by seed position (None: no seed) *)
  (* aggregates: each group's values, with how many solutions give them *)
  groups : int ref VH.t FH.t;
}

let var_slot cr x =
  match Hashtbl.find_opt cr.vars x with
  | Some i -> i
  | None ->
      let i = new_slot cr.fr in
      Hashtbl.add cr.vars x i;
      i

let pat_vars ps = List.concat_map (function C.PVar x -> [ x ] | _ -> []) ps

(* an expression's free variables *)
let rec fv (bound : string list) (e : C.expr) (acc : string list) =
  match e with
  | C.EVar x -> if List.mem x bound || List.mem x acc then acc else x :: acc
  | C.EConst _ | C.ENil _ -> acc
  | C.EUn (_, a) | C.EFst a | C.ESnd a | C.EInl (_, a) | C.EInr (_, a) -> fv bound a acc
  | C.EBin (_, a, b) | C.EPair (a, b) | C.ECons (a, b) -> fv bound b (fv bound a acc)
  | C.ECase (a, x, l, y, r) -> fv (y :: bound) r (fv (x :: bound) l (fv bound a acc))
  | C.EIf (c, a, b) -> fv bound b (fv bound a (fv bound c acc))
  | C.ELet (x, a, b) -> fv (x :: bound) b (fv bound a acc)
  | C.EFold (l, i, x, a, b) -> fv (x :: a :: bound) b (fv bound i (fv bound l acc))

(* the plan of a rule's body, given the variables the seed binds: its literals
   in an order that binds before it filters and looks up by what is bound
   (the solutions are the same in any order; each literal keeps the version,
   as it is now or as it was, its place relative to the seed gives it) *)
let make_plan stores cr (seed : int option) =
  let bound = Hashtbl.create 16 in
  let sc_of () = Hashtbl.fold (fun x i acc -> (x, i) :: acc) cr.vars [] in
  (match seed with
   | Some k -> (
       match List.nth cr.rule.C.body k with
       | C.LPos (_, ps) | C.LNeg (_, ps) -> List.iter (fun x -> Hashtbl.replace bound x ()) (pat_vars ps)
       | _ -> ())
   | None -> ());
  let store r = stores r in
  let cols_of ps =
    let seen = Hashtbl.create 4 in
    Array.of_list
      (List.map
         (function
           | C.PVar x ->
               let i = var_slot cr x in
               if Hashtbl.mem bound x then Chk i
               else if Hashtbl.mem seen x then Rep i
               else begin
                 Hashtbl.add seen x ();
                 Bnd i
               end
           | C.PConst v -> Cst v
           | C.PWild -> Any)
         ps)
  in
  let keycols cs = List.filter_map (fun (i, c) -> match c with Chk _ | Cst _ -> Some i | _ -> None) (List.mapi (fun i c -> (i, c)) (Array.to_list cs)) in
  let is_var x = Hashtbl.mem cr.vars x in
  let needs e = List.filter is_var (fv [] e []) in
  let ready = function
    | C.LPos _ -> true
    | C.LNeg (_, ps) -> List.for_all (fun x -> Hashtbl.mem bound x) (pat_vars ps)
    | C.LBind (_, e) | C.LGuard e | C.LIn (_, e) -> List.for_all (fun x -> Hashtbl.mem bound x) (needs e)
  in
  let step_of j l =
    let ver = match seed with Some k when j > k -> Old | _ -> New in
    match l with
    | C.LPos (r, ps) ->
        let cs = cols_of ps in
        let kc = keycols cs in
        List.iter (fun x -> Hashtbl.replace bound x ()) (pat_vars ps);
        SPos (store r, ver, kc, cs)
    | C.LNeg (r, ps) ->
        let cs = cols_of ps in
        SNeg (store r, ver, keycols cs, cs)
    | C.LBind (x, e) ->
        let f = cexpr cr.fr (sc_of ()) e in
        let already = Hashtbl.mem bound x in
        let i = var_slot cr x in
        Hashtbl.replace bound x ();
        SBind (i, already, f)
    | C.LGuard e -> SGuard (cexpr cr.fr (sc_of ()) e)
    | C.LIn (x, e) ->
        let f = cexpr cr.fr (sc_of ()) e in
        let already = Hashtbl.mem bound x in
        let i = var_slot cr x in
        Hashtbl.replace bound x ();
        SIn (i, already, f)
  in
  let lits = List.mapi (fun j l -> (j, l)) cr.rule.C.body in
  let rest = ref (List.filter (fun (j, _) -> seed <> Some j) lits) in
  let steps = ref (match seed with Some _ -> [ SSeed ] | None -> []) in
  while !rest <> [] do
    (* a filter or binding that can run, first; else the atom looked up by
       the most bound columns (then the smallest) *)
    let pick =
      match List.find_opt (fun (_, l) -> (match l with C.LPos _ -> false | _ -> true) && ready l) !rest with
      | Some x -> x
      | None -> (
          let atoms = List.filter (fun (_, l) -> match l with C.LPos _ -> true | _ -> false) !rest in
          let score (_, l) =
            match l with
            | C.LPos (r, ps) ->
                let nb = List.length (List.filter (function C.PVar x -> Hashtbl.mem bound x | C.PConst _ -> true | C.PWild -> false) ps) in
                (nb, - (FH.length (store r).facts))
            | _ -> (-1, 0)
          in
          match atoms with
          | [] -> List.hd !rest (* not range-restricted as ordered: as written *)
          | a :: more -> List.fold_left (fun best x -> if compare (score x) (score best) > 0 then x else best) a more)
    in
    rest := List.filter (fun (j, _) -> j <> fst pick) !rest;
    steps := step_of (fst pick) (snd pick) :: !steps
  done;
  { steps = Array.of_list (List.rev !steps); nslots = cr.fr.nslots }

let plan_for stores cr seed =
  match List.assoc_opt seed cr.plans with
  | Some p -> p
  | None ->
      let p = make_plan stores cr seed in
      cr.plans <- (seed, p) :: cr.plans;
      p

(* match a fact against an atom's columns, binding and checking slots *)
let match_cols env (cs : col array) (f : fk) =
  let rec go i = function
    | [] -> true
    | v :: rest -> (
        match cs.(i) with
        | Any -> go (i + 1) rest
        | Cst c -> veq c v && go (i + 1) rest
        | Chk s | Rep s -> veq env.(s) v && go (i + 1) rest
        | Bnd s ->
            env.(s) <- v;
            go (i + 1) rest)
  in
  go 0 f.vs

let key_env env (cs : col array) kc =
  List.map (fun i -> match cs.(i) with Chk s -> env.(s) | Cst c -> c | _ -> assert false) kc

(* every solution of the plan's steps from position j, with multiplicity m *)
let nsol = ref 0

let[@inline never] rec solve (p : plan) env j m (k : int -> unit) =
  if j = Array.length p.steps then (incr nsol; k m)
  else
    match p.steps.(j) with
    | SSeed -> solve p env (j + 1) m k
    | SPos (s, ver, kc, cs) ->
        let key = key_env env cs kc in
        let each f = if match_cols env cs f then solve p env (j + 1) m k in
        (match ver with New -> iter_new s kc key each | Old -> iter_old s kc key each)
    | SNeg (s, ver, kc, cs) ->
        let key = key_env env cs kc in
        (* the negated atom's variables are all bound: a fact matches it when its other columns do *)
        let it = match ver with New -> iter_new s kc key | Old -> iter_old s kc key in
        if not (exists_in it (fun f -> match_cols env cs f)) then solve p env (j + 1) m k
    | SBind (i, already, f) -> (
        match f env with
        | v ->
            if already then (if veq env.(i) v then solve p env (j + 1) m k)
            else begin
              env.(i) <- v;
              solve p env (j + 1) m k
            end
        | exception Fail -> ())
    | SGuard f -> (match f env with C.VBool true -> solve p env (j + 1) m k | _ -> () | exception Fail -> ())
    | SIn (i, already, f) -> (
        match f env with
        | l ->
            let rec each = function
              | C.VCons (h, t) ->
                  if already then (if veq env.(i) h then solve p env (j + 1) m k)
                  else begin
                    env.(i) <- h;
                    solve p env (j + 1) m k
                  end;
                  each t
              | _ -> ()
            in
            each l
        | exception Fail -> ())

(* ---------- strata ---------- *)

type stratum = {
  rules : crule list;
  heads : rstore list;
  reads : rstore list;
  recursive : bool;
}

type t = {
  prog : C.prog;
  stores : rstore SH.t;
  strata : stratum list;
  nexts : (string * stratum) list; (* each state relation's next rules, as a view *)
  outs : rstore list; (* output relations, by name *)
  mutable last_inputs : C.fact list;
  mutable first : bool;
  mutable out_cache : (string * C.fact list) list;
  mutable pending : (rstore * fk list * fk list) list; (* each state relation's change, from its next view *)
}

let store_of t r =
  match SH.find_opt t.stores r with
  | Some s -> s
  | None ->
      let s = new_store r in
      SH.add t.stores r s;
      s

let compile_rule stores head (r : C.rule) =
  let cr =
    { rule = r; head; vars = Hashtbl.create 16; fr = { nslots = 0 }; head_fs = []; agg = None; plans = []; groups = FH.create 16 }
  in
  (* every variable of the body gets its slot first (patterns, bindings, ins) *)
  List.iter
    (function
      | C.LPos (_, ps) | C.LNeg (_, ps) -> List.iter (fun x -> ignore (var_slot cr x)) (pat_vars ps)
      | C.LBind (x, _) | C.LIn (x, _) -> ignore (var_slot cr x)
      | C.LGuard _ -> ())
    r.C.body;
  let sc = Hashtbl.fold (fun x i acc -> (x, i) :: acc) cr.vars [] in
  let head_fs = List.map (cexpr cr.fr sc) r.C.head_args in
  let agg = Option.map (cexpr cr.fr sc) r.C.ragg in
  ignore stores;
  { cr with head_fs; agg }

let body_rels (r : C.rule) = List.filter_map (function C.LPos (x, _) | C.LNeg (x, _) -> Some x | _ -> None) r.C.body

let make_stratum t (rs : C.rule list) =
  let heads = List.sort_uniq compare (List.map (fun (r : C.rule) -> r.C.head) rs) in
  let reads = List.sort_uniq compare (List.concat_map body_rels rs) in
  let recursive = List.exists (fun x -> List.mem x heads) reads in
  let stores r = store_of t r in
  {
    rules = List.map (fun (r : C.rule) -> compile_rule stores (store_of t r.C.head) r) rs;
    heads = List.map (store_of t) heads;
    reads = List.map (store_of t) reads;
    recursive;
  }

let create (p : C.prog) (init : C.fact list) =
  let t =
    { prog = p; stores = SH.create 512; strata = []; nexts = []; outs = []; last_inputs = []; first = true; out_cache = []; pending = [] }
  in
  let strata = List.map (make_stratum t) p.C.strata in
  (* the next rules derive into views named "next:" ^ the state relation *)
  let by_head = Hashtbl.create 16 in
  List.iter
    (fun (r : C.rule) ->
      let l = try Hashtbl.find by_head r.C.head with Not_found -> [] in
      Hashtbl.replace by_head r.C.head (r :: l))
    p.C.next_rules;
  let nexts =
    Hashtbl.fold
      (fun h rs acc ->
        let rs' = List.map (fun (r : C.rule) -> { r with C.head = "next:" ^ h }) (List.rev rs) in
        (h, make_stratum t rs') :: acc)
      by_head []
  in
  let outs =
    List.filter_map (fun (d : C.reldecl) -> if d.C.rrole = C.Output then Some (store_of t d.C.rname) else None) p.C.decls
  in
  let t = { t with strata; nexts; outs = List.sort (fun a b -> compare a.rname b.rname) outs } in
  (* the initial state *)
  List.iter (fun ((r, vs) : C.fact) -> bump (store_of t r) (mk vs) 1) init;
  t

(* ---------- maintaining a stratum ---------- *)

let head_fact cr env = List.map (fun f -> f env) cr.head_fs

(* add, for every solution the callback finds, its head fact's count *)
let[@inline never] derive_into (acc : int ref FH.t) cr env m =
  match mk (head_fact cr env) with
  | f -> (
      match FH.find_opt acc f with Some c -> c := !c + m | None -> FH.add acc f (ref m))
  | exception Fail -> ()

(* an aggregate rule's solutions change its groups' values *)
let[@inline never] agg_touch (touched : unit FH.t) cr env m =
  match (mk (head_fact cr env), cr.agg) with
  | g, Some fa -> (
      match fa env with
      | v ->
          let vs = match FH.find_opt cr.groups g with Some vs -> vs | None -> let vs = VH.create 4 in FH.add cr.groups g vs; vs in
          (match VH.find_opt vs v with
           | Some c -> if !c + m = 0 then VH.remove vs v else c := !c + m
           | None -> VH.add vs v (ref m));
          FH.replace touched g ()
      | exception Fail -> ())
  | _ -> ()
  | exception Fail -> ()

let group_fact cr g =
  match FH.find_opt cr.groups g with
  | Some vs when VH.length vs > 0 ->
      let l = VH.fold (fun v c acc -> if !c > 0 then v :: acc else acc) vs [] in
      Some (mk (g.vs @ [ C.list_to_value (C.canon l) ]))
  | _ -> None

(* the solutions of every rule seeded at each changed literal *)
let[@inline never] seeded t (st : stratum) (on_plain : crule -> C.value array -> int -> unit) (on_agg : crule -> C.value array -> int -> unit) =
  let stores r = store_of t r in
  List.iter
    (fun cr ->
      let k = if cr.agg = None then on_plain cr else on_agg cr in
      List.iteri
        (fun pos l ->
          match l with
          | C.LPos (r, _) ->
              let s = store_of t r in
              if s.changed then begin
                let p = plan_for stores cr (Some pos) in
                let env = Array.make (max 1 cr.fr.nslots) C.VUnit in
                let pcs =
                  (* the seed atom's own columns: every variable binds (first) or checks (repeat) *)
                  let seen = Hashtbl.create 4 in
                  Array.of_list
                    (List.map
                       (function
                         | C.PVar x ->
                             let i = var_slot cr x in
                             if Hashtbl.mem seen x then Rep i else (Hashtbl.add seen x (); Bnd i)
                         | C.PConst v -> Cst v
                         | C.PWild -> Any)
                       (match l with C.LPos (_, ps) -> ps | _ -> []))
                in
                let run sign f =
                  if match_cols env pcs f then solve p env 0 sign (fun m -> k env m)
                in
                List.iter (run 1) (delta_added s);
                List.iter (run (-1)) (delta_removed s)
              end
          | C.LNeg (r, ps) ->
              let s = store_of t r in
              if s.changed then begin
                let p = plan_for stores cr (Some pos) in
                let env = Array.make (max 1 cr.fr.nslots) C.VUnit in
                (* the bindings of the negated pattern whose existence flipped *)
                let seen_b = FH.create 8 in
                let vars = pat_vars ps in
                let slots = List.map (var_slot cr) vars in
                let pcs = Array.of_list (List.map (function C.PVar x -> Bnd (var_slot cr x) | C.PConst v -> Cst v | C.PWild -> Any) ps) in
                let chk = Array.map (function Bnd i -> Chk i | c -> c) pcs in
                let kc = List.filter_map (fun (i, c) -> match c with Chk _ | Cst _ -> Some i | _ -> None) (List.mapi (fun i c -> (i, c)) (Array.to_list chk)) in
                let try_fact f =
                  if match_cols env pcs f then begin
                    let b = mk (List.map (fun i -> env.(i)) slots) in
                    if not (FH.mem seen_b b) then begin
                      FH.add seen_b b ();
                      let key = key_env env chk kc in
                      let ex_new = exists_in (iter_new s kc key) (fun g -> match_cols env chk g) in
                      let ex_old = exists_in (iter_old s kc key) (fun g -> match_cols env chk g) in
                      let d = (if ex_new then 0 else 1) - if ex_old then 0 else 1 in
                      if d <> 0 then solve p env 0 d (fun m -> k env m)
                    end
                  end
                in
                List.iter try_fact (delta_added s);
                List.iter try_fact (delta_removed s)
              end
          | _ -> ())
        cr.rule.C.body)
    st.rules

(* every solution of every rule, as things are now *)
let[@inline never] full t (st : stratum) (on_plain : crule -> C.value array -> int -> unit) (on_agg : crule -> C.value array -> int -> unit) =
  let stores r = store_of t r in
  List.iter
    (fun cr ->
      let p = plan_for stores cr None in
      let env = Array.make (max 1 cr.fr.nslots) C.VUnit in
      let k = if cr.agg = None then on_plain cr else on_agg cr in
      solve p env 0 1 (fun m -> k env m))
    st.rules

let total_size l = List.fold_left (fun a s -> a + FH.length s.facts) 0 l
let delta_size l = List.fold_left (fun a s -> if s.changed then a + List.length s.added_l + List.length s.removed_l else a) 0 l

(* the stratum's heads, set to the counts given (facts not there: gone) *)
let[@inline never] set_heads (counts : (rstore * int ref FH.t) list) =
  List.iter
    (fun (h, cnt) ->
      let old = FH.fold (fun f c acc -> (f, !c) :: acc) h.facts [] in
      (* much changes: the indexes are built again when next looked up *)
      let gone = List.fold_left (fun a (f, _) -> if FH.mem cnt f then a else a + 1) 0 old in
      let come = FH.fold (fun f _ a -> if FH.mem h.facts f then a else a + 1) cnt 0 in
      if 2 * (gone + come) > FH.length h.facts + FH.length cnt then h.idx <- [];
      List.iter (fun (f, c) -> match FH.find_opt cnt f with Some c' -> bump h f (!c' - c) | None -> bump h f (-c)) old;
      FH.iter (fun f c -> if not (FH.mem h.facts f) then bump h f !c) cnt)
    counts

let[@inline never] saturate_recursive t (st : stratum) =
  (* set semantics, from nothing to the fixpoint: each head fact counts once *)
  (* naive: evaluate until no new head fact, with the heads emptied first *)
  List.iter (fun h -> FH.iter (fun f c -> bump h f (- !c)) (FH.copy h.facts)) st.heads;
  let again = ref true in
  while !again do
    again := false;
    let found = List.map (fun h -> (h, FH.create 64)) st.heads in
    full t st (fun cr env _ -> derive_into (List.assq cr.head found) cr env 1) (fun _ _ _ -> ());
    List.iter
      (fun (h, f) ->
        FH.iter
          (fun x _ ->
            if not (FH.mem h.facts x) then begin
              bump h x 1;
              again := true
            end)
          f)
      found
  done

(* a stratum is worked out again in full when its reads changed by more than
   1/full_ratio of them (OLR_FASTRATIO, for experiments) *)
let full_ratio = match Sys.getenv_opt "OLR_FASTRATIO" with Some r -> int_of_string r | None -> 4

let[@inline never] run_stratum t (st : stratum) =
  let dreads = delta_size st.reads in
  if dreads > 0 || t.first then
    if st.recursive then saturate_recursive t st
    else if t.first || dreads * full_ratio > total_size st.reads then begin
      (* worked out again in full *)
      let counts = List.map (fun h -> (h, FH.create (max 16 (FH.length h.facts)))) st.heads in
      List.iter (fun cr -> FH.reset cr.groups) st.rules;
      let touched = FH.create 16 in
      full t st (fun cr env m -> derive_into (List.assq cr.head counts) cr env m) (fun cr env m -> agg_touch touched cr env m);
      List.iter
        (fun cr ->
          if cr.agg <> None then
            FH.iter (fun g _ -> match group_fact cr g with Some f -> (let c = List.assq cr.head counts in FH.replace c f (ref 1)) | None -> ()) cr.groups)
        st.rules;
      set_heads counts
    end
    else begin
      (* maintained: each changed literal's solutions *)
      let dh = List.map (fun h -> (h, FH.create 16)) st.heads in
      let touched = List.map (fun cr -> (cr, FH.create 4)) (List.filter (fun cr -> cr.agg <> None) st.rules) in
      (* an aggregate's groups touched: their facts before *)
      let before = List.map (fun (cr, _) -> (cr, FH.create 4)) touched in
      seeded t st
        (fun cr env m -> derive_into (List.assq cr.head dh) cr env m)
        (fun cr env m ->
          (match mk (head_fact cr env) with
           | g -> let b = List.assq cr before in if not (FH.mem b g) then FH.replace b g (group_fact cr g)
           | exception Fail -> ());
          agg_touch (List.assq cr touched) cr env m);
      List.iter
        (fun (cr, b) ->
          let dd = List.assq cr.head dh in
          FH.iter
            (fun g old ->
              let nw = group_fact cr g in
              if old <> None && nw <> None && vseq (Option.get old).vs (Option.get nw).vs then ()
              else begin
                (match old with Some f -> (match FH.find_opt dd f with Some c -> c := !c - 1 | None -> FH.add dd f (ref (-1))) | None -> ());
                match nw with Some f -> (match FH.find_opt dd f with Some c -> c := !c + 1 | None -> FH.add dd f (ref 1)) | None -> ()
              end)
            b)
        before;
      List.iter (fun (h, d) -> FH.iter (fun f c -> bump h f !c) d) dh
    end

(* ---------- ticks ---------- *)

let sort_facts l = C.norm l

(* the state relations take their next views' facts, for the next tick *)
let advance t =
  (* a state relation no next rule derives is empty after the first tick *)
  List.iter
    (fun (d : C.reldecl) ->
      if d.C.rrole = C.State && not (List.mem_assoc d.C.rname t.nexts) then begin
        let s = store_of t d.C.rname in
        FH.iter (fun f c -> bump s f (- !c)) (FH.copy s.facts)
      end)
    t.prog.C.decls;
  List.iter
    (fun (h, _) ->
      let s = store_of t h and v = store_of t ("next:" ^ h) in
      let old = FH.fold (fun f c acc -> (f, !c) :: acc) s.facts [] in
      List.iter (fun (f, c) -> if not (FH.mem v.facts f) then bump s f (-c)) old;
      FH.iter (fun f _ -> if not (FH.mem s.facts f) then bump s f 1) v.facts)
    t.nexts

(* every plan a change may run, with the indexes it looks up by (so the first
   ticks that change little do not build them) *)
let warm t =
  let stores r = store_of t r in
  let all = t.strata @ List.map snd t.nexts in
  List.iter
    (fun st ->
      List.iter
        (fun cr ->
          List.iteri
            (fun pos l ->
              match l with
              | C.LPos _ | C.LNeg _ ->
                  let p = plan_for stores cr (Some pos) in
                  Array.iter
                    (function
                      | SPos (s, _, kc, _) | SNeg (s, _, kc, _) -> if kc <> [] then ignore (index_of s kc)
                      | _ -> ())
                    p.steps
              | _ -> ())
            cr.rule.C.body)
        st.rules)
    all

let tick t (inputs : C.fact list) : C.fact list =
  List.iter clear_delta !dirty;
  dirty := [];
  (* the state: what last tick's next rules derived *)
  if not t.first then begin
    if t.pending = [] then advance t
    else
      List.iter
        (fun (s, adds, rems) ->
          List.iter (fun f -> bump s f (-1)) rems;
          List.iter (fun f -> bump s f 1) adds)
        t.pending
  end;
  (* the inputs: last tick's go, this tick's come *)
  List.iter (fun ((r, vs) : C.fact) -> bump (store_of t r) (mk vs) (-1)) t.last_inputs;
  List.iter (fun ((r, vs) : C.fact) -> bump (store_of t r) (mk vs) 1) inputs;
  t.last_inputs <- inputs;
  let dbg = Sys.getenv_opt "OLR_FASTDBG" <> None && t.first in
  List.iter
    (fun st ->
      let prof = Sys.getenv_opt "OLR_FASTPROF" <> None in
      nsol := 0;
      let t0 = if prof then Unix.gettimeofday () else 0. in
      let dreads = if prof then delta_size st.reads else 0 in
      run_stratum t st;
      if prof then begin
        let ms = (Unix.gettimeofday () -. t0) *. 1000. in
        if ms > 0.3 then
          Printf.printf "    f %7.3f ms sol=%d %s |dreads|=%d |reads|=%d heads=%d
" ms
            !nsol (String.concat "," (List.map (fun h -> h.rname) st.heads)) dreads (total_size st.reads)
            (List.fold_left (fun a h -> a + FH.length h.facts) 0 st.heads)
      end;
      if dbg && List.exists (fun h -> h.rname = "bpar") st.heads then begin
        let show_lit = function
          | C.LPos (r, ps) -> r ^ "(" ^ String.concat "," (List.map (function C.PVar x -> x | C.PWild -> "_" | C.PConst _ -> "c") ps) ^ ")"
          | C.LNeg (r, _) -> "not " ^ r
          | C.LBind (x, _) -> x ^ "=.."
          | C.LGuard _ -> "guard"
          | C.LIn (x, _) -> x ^ " in .."
        in
        List.iter
          (fun cr ->
            let n = ref 0 in
            let p = plan_for (store_of t) cr None in
            let env = Array.make (max 1 cr.fr.nslots) C.VUnit in
            solve p env 0 1 (fun _ -> incr n);
            Printf.printf "    rule %s :- %s  => %d solutions
" cr.rule.C.head
              (String.concat ", " (List.map show_lit cr.rule.C.body)) !n)
          st.rules
      end;
      if dbg then
        Printf.printf "  stratum %s%s: %s
" (if st.recursive then "(rec) " else "")
          (String.concat "," (List.map (fun h -> h.rname) st.heads))
          (String.concat " " (List.map (fun h -> string_of_int (FH.length h.facts)) st.heads)))
    t.strata;
  List.iter (fun (_, st) -> run_stratum t st) t.nexts;
  (* the state's change for the next tick: the next views' (after the first,
     where the state is compared whole) *)
  t.pending <-
    (if t.first then []
     else List.map (fun (h, _) -> let v = store_of t ("next:" ^ h) in (store_of t h, delta_added v, delta_removed v)) t.nexts);
  if t.first && Sys.getenv_opt "OLR_NOWARM" = None then warm t;
  (* the outputs, sorted (each relation's own list kept while it is unchanged) *)
  let outs =
    List.concat_map
      (fun s ->
        match List.find_opt (fun (n, _) -> String.equal n s.rname) t.out_cache |> Option.map snd with
        | Some l when not s.changed -> l
        | _ ->
            let l = sort_facts (FH.fold (fun f _ acc -> (s.rname, f.vs) :: acc) s.facts []) in
            t.out_cache <- (s.rname, l) :: List.filter (fun (n, _) -> not (String.equal n s.rname)) t.out_cache;
            l)
      t.outs
  in
  t.first <- false;
  outs

let state_facts t =
  sort_facts (List.concat_map (fun (h, _) -> FH.fold (fun f _ acc -> (h, f.vs) :: acc) (store_of t h).facts []) t.nexts)

(* each relation's size (debugging) *)
let sizes t = SH.fold (fun k s acc -> (k, FH.length s.facts) :: acc) t.stores [] |> List.sort compare
