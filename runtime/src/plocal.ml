(* Local ticks on the partitions they touch (OL_PLOCAL=1).

   The tick itself, the choice of partitions to run it on, the quiet ticks
   it chooses them from, and the splice of the result into the state are
   the verified [PLocal.pl_tick], [quiet_part] and [quiet_glob] (extracted
   into [Oc_core]); [PLocal.pl_tick_correct] proves the result is
   [Oc_core.tick] on the whole state. What this module does is the trusted
   bookkeeping that theorem assumes ([PLocal.cache_ok]):

   - [ge] is [quiet_glob] of the global facts of the current state;
   - [entries] holds, for every partition with facts in the current state,
     [quiet_part] of its facts and the global ones (and nothing else);
   - [loc] and [loc0] are [tick_local] of the tick's inputs and of none,
     remembered for each set of input relations ([Partition.tick_local_set])
     in [local], which belongs to this [t] and so to its program (a new
     program, after a reload, gets a new [t] and remembers afresh);
   - [prep] and [crels] are [PLocal.prep] and [PLocal.crels] of the program,
     computed once.

   After a tick, only the partitions it ran on can have changed (the others
   keep their state: that is part of what [pl_tick_correct] proves), so only
   their quiet ticks are recomputed; a change of global state recomputes all
   of them. *)

open Oc_core

module VM = Map.Make (struct
  type t = value
  let compare a b = match value_cmp a b with Lt -> -1 | Eq -> 0 | Gt -> 1
end)

type entry = bool * db

type t = {
  prog : Elab.program;
  prep : (rule * (string * pat list) list) list; (* [PLocal.prep] of it *)
  crels : string list; (* [PLocal.crels] of it *)
  local : (string list, bool) Hashtbl.t; (* [tick_local] of [prog], for each set of input relations *)
  mutable globals : db; (* the global facts the quiet ticks are of *)
  mutable ge : (db * value list) option; (* [quiet_glob] of them *)
  mutable parts : db VM.t; (* each partition's facts, in order *)
  mutable entries : entry VM.t; (* [quiet_part] of each *)
  mutable last : db; (* the state all this is of *)
  (* counters, for reports *)
  mutable fast : int;
  mutable full : int;
  mutable touched : int;
}

type stats = {
  mutable last_r : int;
  mutable t_run : float; (* in [pl_tick], fast ticks *)
  mutable t_full : float; (* in [pl_tick], ticks it ran in full *)
  mutable t_after : float; (* keeping the quiet ticks up to date *)
  mutable quiet_n : int; (* quiet ticks computed *)
  mutable t_quiet : float;
  mutable rebuilds : int; (* after a change of global state *)
}

let stats = { last_r = 0; t_run = 0.; t_full = 0.; t_after = 0.; quiet_n = 0; t_quiet = 0.; rebuilds = 0 }
let now () = Unix.gettimeofday ()

let fuel () = if !Elab.sandbox then max_int else 100_000

let sp t = t.prog.Elab.pspec

let pcol_tbl : (pspec * (string, int) Hashtbl.t) ref = ref ([], Hashtbl.create 1)

(* [Partition.part_of], with the partition columns in a hash table *)
let part_of_h (sp : pspec) (f : fact) : value option =
  let sp0, tb = !pcol_tbl in
  let tb =
    if sp0 == sp then tb
    else begin
      let tb = Hashtbl.create 32 in
      List.iter (fun (r, i) -> if not (Hashtbl.mem tb r) then Hashtbl.replace tb r i) sp;
      pcol_tbl := (sp, tb);
      tb
    end
  in
  match Hashtbl.find_opt tb (fst f) with Some i -> List.nth_opt (snd f) i | None -> None

(* the facts of each partition, in order, and the global ones *)
let split sp (st : db) : db VM.t * db =
  let parts = ref VM.empty and glob = ref [] in
  List.iter
    (fun f ->
      match part_of_h sp f with
      | Some v -> parts := VM.update v (function Some l -> Some (f :: l) | None -> Some [ f ]) !parts
      | None -> glob := f :: !glob)
    (List.rev st);
  (!parts, !glob)

let quiet t q sq =
  let a = now () in
  let r = quiet_part (fuel ()) t.prog.Elab.prog (sp t) t.crels q (add_facts sq t.globals) in
  stats.quiet_n <- stats.quiet_n + 1;
  stats.t_quiet <- stats.t_quiet +. (now () -. a);
  r

let rebuild (t : t) (st : db) =
  let parts, glob = split (sp t) st in
  stats.rebuilds <- stats.rebuilds + 1;
  t.globals <- glob;
  t.ge <- quiet_glob (fuel ()) t.prog.Elab.prog (sp t) glob;
  t.parts <- parts;
  t.entries <- VM.mapi (fun q sq -> quiet t q sq) parts;
  t.last <- st

(* The state became [st']; only the partitions in [only] (all, if [None])
   may have changed. *)
let refresh ?only (t : t) (st' : db) =
  let p1, g1 =
    match only with
    | None -> split (sp t) st'
    | Some qs ->
        (* only the facts of [qs] (and the global ones) *)
        let keep = List.fold_left (fun m q -> VM.add q () m) VM.empty qs in
        let parts = ref VM.empty and glob = ref [] in
        List.iter
          (fun f ->
            match part_of_h (sp t) f with
            | Some v -> if VM.mem v keep then parts := VM.update v (function Some l -> Some (f :: l) | None -> Some [ f ]) !parts
            | None -> glob := f :: !glob)
          (List.rev st');
        (!parts, !glob)
  in
  if not (db_eqb g1 t.globals) then rebuild t st'
  else begin
    let upd q =
      let old = VM.find_opt q t.parts and nw = VM.find_opt q p1 in
      match (old, nw) with
      | Some a, Some b when db_eqb a b -> ()
      | _, Some b ->
          t.parts <- VM.add q b t.parts;
          t.entries <- VM.add q (quiet t q b) t.entries
      | _, None ->
          t.parts <- VM.remove q t.parts;
          t.entries <- VM.remove q t.entries
    in
    (match only with
     | Some qs -> List.iter upd qs
     | None ->
         VM.iter (fun q _ -> upd q) p1;
         VM.iter (fun q _ -> if not (VM.mem q p1) then upd q) t.parts);
    t.last <- st'
  end

let describe (t : t) =
  Printf.sprintf "%d partitions remembered, %d stable; the global quiet tick %s"
    (VM.cardinal t.entries)
    (VM.fold (fun _ (s, _) n -> if s then n + 1 else n) t.entries 0)
    (match t.ge with
     | Some (_, []) -> "is stable"
     | Some (_, l) -> Printf.sprintf "makes state or outputs in %d partitions" (List.length (canon l))
     | None -> "ran out of fuel (every tick runs in full)")

let create (p : Elab.program) (st : db) : t =
  let t =
    { prog = p; prep = prep p.Elab.pspec p.Elab.prog; crels = crels p.Elab.pspec p.Elab.prog; local = Hashtbl.create 16; globals = []; ge = None; parts = VM.empty; entries = VM.empty; last = []; fast = 0; full = 0; touched = 0 }
  in
  rebuild t st;
  t

(* [tick_local] of [t.prog] for each set of input relations
   ([Partition.tick_local_set]), remembered in [t] (never across programs:
   [pl_tick_correct] needs loc = true -> tick_local of this program) *)
let is_local (t : t) inputs =
  let names = List.sort_uniq compare (List.map fst inputs) in
  match Hashtbl.find_opt t.local names with
  | Some b -> b
  | None ->
      let b = tick_local t.prog.Elab.pspec t.prog.Elab.prog inputs in
      Hashtbl.replace t.local names b;
      b

(* OL_PLOCAL_PROF=1: each fast tick's steps are redone one by one and
   timed (for reports only): seconds in the tick of the global facts, the
   plan, the run on the chosen partitions; and how many *)
let prof = Array.make 4 0.
let profiling = Sys.getenv_opt "OL_PLOCAL_PROF" <> None

let () =
  at_exit (fun () ->
      if profiling && prof.(3) > 0. then begin
        let ms i = prof.(i) /. prof.(3) *. 1e3 in
        Printf.printf "plocal steps of a fast tick (%g), ms each: global tick %.3f, plan %.3f, run %.3f\n" prof.(3) (ms 0)
          (ms 1) (ms 2);
        Printf.printf "plocal quiet ticks: %d, %.3f ms each; %d rebuilds\n" stats.quiet_n
          (stats.t_quiet /. float (max 1 stats.quiet_n) *. 1e3)
          stats.rebuilds
      end)

let profile t st inputs rs d0 =
  let p = t.prog in
  let pr = p.Elab.prog and sp = p.Elab.pspec in
  let a = now () in
  let d1 = match tick_d (fuel ()) pr (globals_of sp st) inputs with Some (d1, _) -> d1 | None -> [] in
  let b = now () in
  ignore (plan sp t.prep (List.map (fun (_, (_, q)) -> q) (VM.bindings t.entries)) d1 d0);
  let c = now () in
  ignore (tick_d (fuel ()) pr (List.filter (keep_in sp rs) st) inputs);
  let e = now () in
  prof.(0) <- prof.(0) +. (b -. a);
  prof.(1) <- prof.(1) +. (c -. b);
  prof.(2) <- prof.(2) +. (e -. c);
  prof.(3) <- prof.(3) +. 1.

(* The tick of [st] with [inputs]: [Oc_core.tick], computed on the
   partitions it may touch ([PLocal.pl_tick_correct]). *)
let tick (t : t) (st : db) (inputs : db) : (db * db) option =
  let t0 = now () in
  if st != t.last then refresh t st;
  let t1 = now () in
  let p = t.prog in
  let loc = p.Elab.pspec <> [] && is_local t inputs and loc0 = p.Elab.pspec <> [] && is_local t [] in
  let rsel, r = pl_tick (fuel ()) p.Elab.prog p.Elab.pspec t.prep loc loc0 t.ge (VM.bindings t.entries) st inputs in
  let t2 = now () in
  (match (rsel, r) with
   | Some rs, Some (st', _) ->
       stats.t_run <- stats.t_run +. (t2 -. t1);
       t.fast <- t.fast + 1;
       t.touched <- t.touched + List.length rs;
       stats.last_r <- List.length rs;
       refresh ~only:rs t st'
   | _, Some (st', _) ->
       stats.t_full <- stats.t_full +. (t2 -. t1);
       t.full <- t.full + 1;
       stats.last_r <- -1;
       refresh t st'
   | _, None -> ());
  stats.t_after <- stats.t_after +. (t1 -. t0) +. (now () -. t2);
  (match (rsel, t.ge) with Some rs, Some (d0, _) when profiling -> profile t st inputs rs d0 | _ -> ());
  r
