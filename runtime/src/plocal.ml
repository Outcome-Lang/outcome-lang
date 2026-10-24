(* Local ticks on the partitions they touch (a prototype; trusted, and
   checked against the full tick by bench/fzprof.ml and bench/plcheck.ml).

   [Partition.tick_part] proves that a local tick, restricted to a set R of
   partitions and the global facts, is the tick of the state restricted to
   them. So when every partition outside R is known to keep its state and
   to make no outputs, the tick is [tick (S|R + G)] spliced into S. This
   module finds such an R without looking at every partition's rules:

   - A ("anchored") relations can only have facts when there are inputs:
     every rule for one reads an input or another anchored relation
     positively. Global relations whose facts may depend on the inputs are
     [gdep]. A rule is quiet when it reads no anchored relation positively
     and no [gdep] relation at all. Quiet rules see the same facts with or
     without the tick's inputs, partition by partition.
   - The "quiet tick" of q is the tick of S|q + G with no inputs at all: it
     depends on q's state (and G) alone, so it is computed when q's state
     changes and remembered. q is unstable if its quiet tick changes its
     state or makes outputs of its own.
   - Claim (the frame lemma): in a local tick, partition q's facts are those
     of its quiet tick unless some non-quiet rule instance reading q fires
     differently in the two. Such a rule fires first somewhere, at a point
     where q's facts so far are quiet-tick facts. So it suffices to look,
     over the tick's global facts and the remembered quiet facts, at
     - entry rules (they read an anchored relation positively, all such
       global): an instance can only exist in the tick, so q counts where
       the body holds, without its negated partitioned literals (dropping
       literals only makes it hold more often);
     - other non-quiet rules (they read a [gdep] global relation but no
       anchored one positively: the pattern "copy unless the input says
       otherwise", [not conn_closed(c)]): q counts where an instance holds
       in one of the two and a [gdep] literal's truth differs between the
       tick's global facts and the quiet tick's;
     - rules whose body is global but whose head is partitioned: the
       partitions of the partitioned facts the global facts make alone.
   - R = those partitions plus the unstable ones. Outside R each partition
     is its quiet tick, which is its state, with no outputs.

   [Partition.tick_part] is proved; the frame lemma is not (see the commit
   message for its statement and what proving it needs). *)

open Oc_core

module VM = Map.Make (struct
  type t = value
  let compare a b = match value_cmp a b with Lt -> -1 | Eq -> 0 | Gt -> 1
end)

module SS = Set.Make (String)

(* [Partition.part_of], with the partition columns in a hash table *)
let part_tbl : (pspec * (string, int) Hashtbl.t) ref = ref ([], Hashtbl.create 1)

let part_of (sp : pspec) (f : fact) : value option =
  let sp0, tb = !part_tbl in
  let tb =
    if sp0 == sp then tb
    else begin
      let tb = Hashtbl.create 32 in
      List.iter (fun (r, i) -> Hashtbl.replace tb r i) sp;
      part_tbl := (sp, tb);
      tb
    end
  in
  match Hashtbl.find_opt tb (fst f) with Some i -> List.nth_opt (snd f) i | None -> None

let part_is sp q f = match part_of sp f with Some v -> value_eqb v q | None -> false

type analysis = {
  sp : pspec;
  anchored : SS.t;
  gdep : SS.t;
  (* rules with a partition variable that read an anchored relation
     positively, all of them global: that variable, and the body without
     its negated partitioned literals *)
  entry : (string * literal list) list;
  (* the other non-quiet rules with a partition variable (they read a
     [gdep] relation, but no anchored one positively, so they may also fire
     in a quiet tick): that variable, the body without its negated
     partitioned and [gdep] literals, and the [gdep] literals *)
  noinput : (string * literal list * literal list) list;
  (* partitioned relations entry rules read positively: what the quiet
     facts remember *)
  cache_rels : SS.t;
}

let is_part sp x = pcol sp x <> None

let analyse (p : Elab.program) : analysis =
  let sp = p.Elab.pspec and prog = p.Elab.prog in
  let inputs = List.filter_map (fun d -> if d.rrole = Input then Some d.rname else None) prog.decls in
  let srules = List.concat prog.strata in
  let rules = srules @ prog.next_rules in
  let pos r = List.filter_map (function LPos (x, _) -> Some x | _ -> None) r.body in
  let reads r = List.filter_map (function LPos (x, _) | LNeg (x, _) -> Some x | _ -> None) r.body in
  (* A: greatest set of derived relations whose every rule reads A or an
     input positively. Least fixpoint of "may have facts without inputs"
     (complement), as is usual. *)
  let derived = SS.of_list (List.map (fun r -> r.head) srules) in
  let free = ref SS.empty in
  (* free: may have facts with no inputs; state and derived-from-free *)
  let changed = ref true in
  while !changed do
    changed := false;
    List.iter
      (fun r ->
        if (not (SS.mem r.head !free))
           && List.for_all (fun x -> not (List.mem x inputs) && (SS.mem x !free || not (SS.mem x derived))) (pos r)
        then begin
          free := SS.add r.head !free;
          changed := true
        end)
      srules
  done;
  let anchored = SS.union (SS.of_list inputs) (SS.diff derived !free) in
  (* gdep: global relations whose facts may depend on the inputs *)
  let gdep = ref (SS.of_list inputs) in
  let changed = ref true in
  while !changed do
    changed := false;
    List.iter
      (fun r ->
        if (not (is_part sp r.head)) && (not (SS.mem r.head !gdep))
           && List.exists (fun x -> SS.mem x !gdep || is_part sp x) (reads r)
        then begin
          gdep := SS.add r.head !gdep;
          changed := true
        end)
      srules
  done;
  let gdep = !gdep in
  let nonquiet r =
    List.exists
      (function
        | LPos (x, _) -> SS.mem x anchored || ((not (is_part sp x)) && SS.mem x gdep)
        | LNeg (x, _) -> (not (is_part sp x)) && SS.mem x gdep
        | _ -> false)
      r.body
  in
  let entry = ref [] and noinput = ref [] in
  let gd x = (not (is_part sp x)) && SS.mem x gdep in
  List.iter
    (fun r ->
      if nonquiet r then
        match body_var sp r.body with
        | Some (Some l) ->
            let pos_anch = List.filter (fun x -> SS.mem x anchored) (pos r) in
            if pos_anch = [] then begin
              let relaxed = List.filter (function LNeg (x, _) -> not (is_part sp x || gd x) | _ -> true) r.body in
              let lits = List.filter (function LPos (x, _) | LNeg (x, _) -> gd x | _ -> false) r.body in
              noinput := (l, relaxed, lits) :: !noinput
            end
            else if List.for_all (fun x -> not (is_part sp x)) pos_anch then begin
              let relaxed = List.filter (function LNeg (x, _) -> not (is_part sp x) | _ -> true) r.body in
              entry := (l, relaxed) :: !entry
            end
        | _ -> ())
    rules;
  let cache_rels =
    List.fold_left
      (fun acc b ->
        List.fold_left (fun acc l -> match l with LPos (x, _) when is_part sp x -> SS.add x acc | _ -> acc) acc b)
      SS.empty
      (List.map snd !entry @ List.map (fun (_, b, _) -> b) !noinput)
  in
  { sp; anchored; gdep; entry = List.rev !entry; noinput = List.rev !noinput; cache_rels }

(* ---------- per-partition quiet ticks ---------- *)

type pinfo = { unstable : bool; qfacts : db (* remembered quiet facts of cache_rels *) }

type t = {
  prog : Elab.program;
  an : analysis;
  mutable globals : db; (* the global state facts the caches were computed with *)
  mutable out0 : db; (* outputs of the quiet tick of the global state alone *)
  mutable dg0 : db; (* its derived facts: the global facts of every quiet tick *)
  mutable stg0 : db; (* and its next state *)
  mutable info : pinfo VM.t;
  qidx : (string, db VM.t) Hashtbl.t; (* the remembered quiet facts, by relation and partition *)
  mutable last : db; (* the state the remembered quiet ticks are of *)
  (* counters, for reports *)
  mutable fast : int;
  mutable full : int;
  mutable touched : int;
}

let fuel () = if !Elab.sandbox then max_int else 100_000

let tick_d' prog st inp = match tick_d (fuel ()) prog st inp with Some r -> r | None -> failwith "out of fuel"

(* the facts of each partition, and the global ones, in order *)
let split sp (st : db) : db VM.t * db =
  let parts = ref VM.empty and glob = ref [] in
  List.iter
    (fun f ->
      match part_of sp f with
      | Some v -> parts := VM.update v (function Some l -> Some (f :: l) | None -> Some [ f ]) !parts
      | None -> glob := f :: !glob)
    (List.rev st);
  (!parts, !glob)

let subset (a : db) (b : db) = List.for_all (fun f -> List.exists (fun g -> fact_cmp f g = Eq) b) a

(* q's quiet tick, from its facts [sq] (in order) and the globals [g] *)
let quiet (t : t) (q : value) (sq : db) : pinfo =
  let sp = t.an.sp and prog = t.prog.Elab.prog in
  let base = add_facts sq t.globals in
  let d0, (st0, out0) = tick_d' prog base [] in
  let st0q = List.filter (part_is sp q) st0 in
  let unstable = (not (db_eqb st0q sq)) || not (subset out0 t.out0) in
  let qfacts = List.filter (fun f -> SS.mem (fst f) t.an.cache_rels && part_is sp q f) d0 in
  { unstable; qfacts }

let by_rel (fs : db) : (string * db) list =
  let rec go acc = function
    | [] -> acc
    | (r, _) :: _ as l ->
        let mine = List.filter (fun f -> fst f = r) l and rest = List.filter (fun f -> fst f <> r) l in
        go ((r, mine) :: acc) rest
  in
  go [] fs

let set_info (t : t) (q : value) (i : pinfo option) =
  (match VM.find_opt q t.info with
   | Some old ->
       List.iter
         (fun (r, _) -> Hashtbl.replace t.qidx r (VM.remove q (try Hashtbl.find t.qidx r with Not_found -> VM.empty)))
         (by_rel old.qfacts)
   | None -> ());
  match i with
  | None -> t.info <- VM.remove q t.info
  | Some i ->
      t.info <- VM.add q i t.info;
      List.iter
        (fun (r, fs) -> Hashtbl.replace t.qidx r (VM.add q fs (try Hashtbl.find t.qidx r with Not_found -> VM.empty)))
        (by_rel i.qfacts)

let rebuild (t : t) (st : db) =
  let parts, glob = split t.an.sp st in
  t.globals <- glob;
  let d, (s, o) = tick_d' t.prog.Elab.prog glob [] in
  t.stg0 <- s;
  t.out0 <- o;
  t.dg0 <- d;
  t.info <- VM.empty;
  Hashtbl.reset t.qidx;
  VM.iter (fun q sq -> set_info t q (Some (quiet t q sq))) parts;
  t.last <- st

(* after a tick computed in full: the quiet ticks of the partitions it
   changed *)
let refresh (t : t) (st : db) (st' : db) =
  let p0, g0 = split t.an.sp st and p1, g1 = split t.an.sp st' in
  if not (db_eqb g0 g1 && db_eqb g1 t.globals) then rebuild t st'
  else begin
    let upd q =
      match VM.find_opt q p1 with
      | Some sq -> set_info t q (Some (quiet t q sq))
      | None -> set_info t q None
    in
    VM.iter (fun q sq -> match VM.find_opt q p0 with Some s0 when db_eqb s0 sq -> () | _ -> upd q) p1;
    VM.iter (fun q _ -> if not (VM.mem q p1) then upd q) p0;
    t.last <- st'
  end

let describe (an : analysis) =
  Printf.sprintf "%d anchored relations, %d input-dependent global relations, %d entry rules, %d rules that may fire without inputs; remembered quiet facts: %s"
    (SS.cardinal an.anchored) (SS.cardinal an.gdep) (List.length an.entry) (List.length an.noinput)
    (String.concat ", " (SS.elements an.cache_rels))

let create (p : Elab.program) (st : db) : t =
  let t = { prog = p; an = analyse p; globals = []; out0 = []; dg0 = []; stg0 = []; info = VM.empty; qidx = Hashtbl.create 32; last = []; fast = 0; full = 0; touched = 0 } in
  rebuild t st;
  t

(* ---------- which partitions a tick may touch ---------- *)

let local_memo : (string list, bool) Hashtbl.t = Hashtbl.create 16

let is_local (p : Elab.program) inputs =
  let names = List.sort_uniq compare (List.map fst inputs) in
  match Hashtbl.find_opt local_memo names with
  | Some b -> b
  | None ->
      let b = tick_local p.Elab.pspec p.Elab.prog inputs in
      Hashtbl.replace local_memo names b;
      b

(* The partitions where a non-quiet rule may fire differently than in the
   quiet tick, over the global facts [dg] of the tick, the global facts
   [dg0] of every quiet tick, and the remembered quiet facts:
   - an entry rule: where its body, without its negated partitioned
     literals, holds (it cannot fire in a quiet tick at all);
   - another non-quiet rule: where its body, without its negated
     partitioned and [gdep] literals and with its positive [gdep] literals
     read in [dg] or [dg0], holds, and one of its [gdep] literals has a
     match in one of [dg] and [dg0] but not in the other.
   [None] when a rule's partition variable is not bound (all of them). *)
let entry_parts (t : t) (dg : db) : value list option =
  let sp = t.an.sp in
  let g1 = by_rel dg and g0 = by_rel t.dg0 in
  let memo = Hashtbl.create 16 in
  let quietf x =
    match Hashtbl.find_opt memo x with
    | Some fs -> fs
    | None ->
        let fs = match Hashtbl.find_opt t.qidx x with Some m -> VM.fold (fun _ fs acc -> fs @ acc) m [] | None -> [] in
        Hashtbl.replace memo x fs;
        fs
  in
  let in1 x = match List.assoc_opt x g1 with Some fs -> fs | None -> [] in
  let in0 x = match List.assoc_opt x g0 with Some fs -> fs | None -> [] in
  (* the facts a positive literal is read in *)
  let facts both x =
    if is_part sp x then quietf x else if both && SS.mem x t.an.gdep then in1 x @ in0 x else in1 x
  in
  let found = ref VM.empty and unbound = ref false in
  let rec go both env ls k =
    match ls with
    | [] -> k env
    | LPos (x, ps) :: ls' ->
        List.iter (fun f -> match match_pats env ps (snd f) with Some e -> go both e ls' k | None -> ()) (facts both x)
    | LNeg (x, ps) :: ls' -> if not (List.exists (matches env x ps) (in1 x)) then go both env ls' k
    | LBind (x, e) :: ls' -> ( match eval env e with Some v -> go both ((x, v) :: env) ls' k | None -> ())
    | LGuard e :: ls' -> ( match eval env e with Some (VBool true) -> go both env ls' k | _ -> ())
  in
  let mark l env = match lookup env l with Some v -> found := VM.add v () !found | None -> unbound := true in
  List.iter
    (fun (l, body) ->
      (* a rule that reads an input this tick does not have cannot fire *)
      if List.for_all (function LPos (x, _) when not (is_part sp x) && SS.mem x t.an.anchored -> in1 x <> [] | _ -> true) body
      then go false [] body (mark l))
    t.an.entry;
  List.iter
    (fun (l, body, lits) ->
      let differs env =
        List.exists
          (function
            | LPos (x, ps) | LNeg (x, ps) ->
                List.exists (matches env x ps) (in1 x) <> List.exists (matches env x ps) (in0 x)
            | _ -> false)
          lits
      in
      go true [] body (fun env -> if differs env then mark l env))
    t.an.noinput;
  if !unbound then None else Some (List.map fst (VM.bindings !found))

type stats = { mutable last_r : int; mutable t_plan : float; mutable t_run : float; mutable t_after : float }

let stats = { last_r = 0; t_plan = 0.; t_run = 0.; t_after = 0. }
let now () = Unix.gettimeofday ()

(* The tick of [st] with [inputs]: as [Oc_core.tick], computed on the
   partitions it may touch. *)
let tick (t : t) (st : db) (inputs : db) : (db * db) option =
  let sp = t.an.sp and prog = t.prog.Elab.prog in
  let full () =
    t.full <- t.full + 1;
    let r = tick (fuel ()) prog st inputs in
    (match r with Some (st', _) -> refresh t st st' | None -> ());
    stats.last_r <- -1;
    r
  in
  if st != t.last then refresh t t.last st;
  if sp = [] || not (is_local t.prog inputs) then full ()
  else begin
    let t0 = now () in
    let glob = List.filter (fun f -> part_of sp f = None) st in
    if not (db_eqb glob t.globals) then rebuild t st;
    let dg, (stg, outg) = tick_d' prog t.globals inputs in
    match entry_parts t dg with
    | None -> full ()
    | Some q ->
        let r = ref (VM.of_seq (List.to_seq (List.map (fun v -> (v, ())) q))) in
        let addf f = match part_of sp f with Some v -> r := VM.add v () !r | None -> () in
        (* partitioned facts that rules with a global body make in the tick
           but not in every quiet tick, or the other way around *)
        let rec diff a b =
          match (a, b) with
          | [], l | l, [] -> List.iter addf l
          | x :: a', y :: b' -> (
              match fact_cmp x y with
              | Eq -> diff a' b'
              | Lt -> addf x; diff a' b
              | Gt -> addf y; diff a b')
        in
        diff dg t.dg0;
        diff stg t.stg0;
        diff outg t.out0;
        VM.iter (fun q i -> if i.unstable then r := VM.add q () !r) t.info;
        let rs = List.map fst (VM.bindings !r) in
        stats.last_r <- List.length rs;
        let inr f = match part_of sp f with Some v -> VM.mem v !r | None -> true in
        let sr = List.filter inr st in
        let t1 = now () in
        stats.t_plan <- stats.t_plan +. (t1 -. t0);
        match Oc_core.tick (fuel ()) prog sr inputs with
        | None -> None
        | Some (st'r, out) ->
            let t2 = now () in
            stats.t_run <- stats.t_run +. (t2 -. t1);
            let glob' = List.filter (fun f -> part_of sp f = None) st'r in
            if not (db_eqb glob' t.globals) then full ()
            else begin
              t.fast <- t.fast + 1;
              t.touched <- t.touched + List.length rs;
              let mine = List.filter (fun f -> part_of sp f <> None) st'r in
              let st' = add_facts mine (List.filter (fun f -> not (inr f) || part_of sp f = None) st) in
              (* the quiet ticks of the partitions it ran on *)
              let parts, _ = split sp mine and before, _ = split sp sr in
              List.iter
                (fun q ->
                  match VM.find_opt q parts with
                  | Some sq -> (
                      (* a partition that kept its state keeps its quiet tick *)
                      match (VM.find_opt q before, VM.find_opt q t.info) with
                      | Some s0, Some _ when db_eqb s0 sq -> ()
                      | _ -> set_info t q (Some (quiet t q sq)))
                  | None -> set_info t q None)
                rs;
              stats.t_after <- stats.t_after +. (now () -. t2);
              t.last <- st';
              Some (st', out)
            end
  end
