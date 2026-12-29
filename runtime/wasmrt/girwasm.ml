(* The Wasm backend's tick (OL_GEN_KIND=w, docs/archive/research/wasm_backend.md):
   a program's GIR tick ([GirGen.gen]) compiled by the extracted compiler
   ([GirWasm.compile_tick], proved in theories/GirWasmProof.v), encoded by
   the extracted encoder ([WasmSubEncode.encode], trusted), run by wasmtime
   (trusted) with its facts through the proved codec ([WasmCodec], via
   Wasmio). TRUSTED glue only: the order of the calls of the module's
   entry ABI (reset, write the inputs at its result, alloc past them, tick,
   read the outputs at its result), as GirWasm.v documents it.

   The primitives come from [GirWasmBench.bench_lib], an UNPROVED library
   for benchmarks until the proved one (WasmPrims) lands: every result is
   still checked against the interpreter wherever OL_GEN=check is honoured. *)

module C = Oc_core
module Generated_codegen = Generated_codegen
module Local_alloc = Local_alloc
module Wasmio = Wasmio.Structured
module Reachcache = Reachcache
module Access_indexes = Access_indexes

let string_of_chars (l : char list) : string =
  let b = Buffer.create (List.length l) in
  List.iter (Buffer.add_char b) l;
  Buffer.contents b

(* the column types of each relation of [rs], by the program's declarations *)
let schemas (p : C.prog) (rs : C.rel list) : C.ty list list option =
  let rec go = function
    | [] -> Some []
    | r :: rs -> (match C.cols p.C.decls r, go rs with Some ts, Some tss -> Some (ts :: tss) | _ -> None)
  in
  go rs

(* ---- performance variants (OL_WASM_VARIANT, measurement only, UNSAFE) ----
   'a': every call of alloc (function 0) replaced by an inline bump of
   global 0 with no check, the memory made 4096 pages up front. *)
let variant c = match Sys.getenv_opt "OL_WASM_VARIANT" with Some v -> String.contains v c | None -> false

(* The primitives: the proved instances (WasmLib.proved_inst) first, the
   bench library (UNPROVED) only for the instances not proved yet
   (WasmLib.mixed_lib). OL_WASM_LIB=bench selects the bench library alone,
   for A/B timings. OL_WASM_LIB=proved selects the proved library alone
   (WasmLib.proved_lib_st: proved_lib and the stateful-step instances,
   every instance proved by lib_ok/lib_okF; diagnostic, it refuses
   programs that need an unproved instance). OL_WASM_LIB=proved_ins
   (measurement) adds mixed_lib's in-place insertion (PInsRows, proved
   under its separate frame contract, WasmInsRowsRun) to it. *)
let proved_only = match Sys.getenv_opt "OL_WASM_LIB" with Some ("proved" | "proved_ins") -> true | _ -> false

(* The proved profile: OL_WASM_LIB=proved with no rewrite of the step asked
   for (no fusion, no retain rewrite, no measurement variant). Its module is
   [GirWasmEntry.wasm_compile]'s, the one GirWasmEndToEnd's theorems are
   about ([wasm_load_sound], [wasm_step_sound]). *)
let theorem_profile =
  Sys.getenv_opt "OL_WASM_LIB" = Some "proved"
  && (match Sys.getenv_opt "OL_WASM_FUSE" with None | Some "0" -> true | _ -> false)
  && Sys.getenv_opt "OL_WASM_RETAIN" <> Some "1"
  && Sys.getenv_opt "OL_WASM_VARIANT" = None
  && Sys.getenv_opt "OL_WASM_FUSE_EXP" = None
(* OL_WASM_SKIP=1: compile [GirSkipW.genw]'s code (strata skipped when
   what they read did not change; every carried value a table), on the
   program with its rule bodies in static order and equality indexes
   ([GirOrder.genwo]), instead of [genh_checked]'s. Opt-in. With
   OL_WASM_LIB unset the module is the proved composition's when it
   compiles the program ([prepare_skip]: GirWasmEndToEndW.wasm_compile_w,
   or GirWasmSkipWFused.wasm_compile_wf with OL_WASM_FUSE=1, at
   [ord_prog p], which compiles genwo's code; their load theorems are
   closed, the step and run theorems take #257's prefix provenance as a
   hypothesis); otherwise, and with OL_WASM_LIB=mixed (A/B), genwo's code
   at the library OL_WASM_LIB selects, an UNPROVED composition. Not under
   OL_WASM_LIB=proved (that is the genh profile, [theorem_profile]).
   OL_WASM_SKIP=proved: the same, but only the proved composition's module
   runs ([skip_strict]): where it does not compile the program, or a
   setting selects anything else (the mixed library, symbols, gend), no
   module is registered and the server ticks on the interpreter; a step
   that bails falls back to the interpreter for that tick (GirServer's
   [gst_tick]), as on every Wasm path. This is the path #118 would make
   the default. *)
let skip_on = (match Sys.getenv_opt "OL_WASM_SKIP" with Some ("1" | "proved") -> true | _ -> false)
              && Sys.getenv_opt "OL_WASM_LIB" <> Some "proved"
let skip_strict = skip_on && Sys.getenv_opt "OL_WASM_SKIP" = Some "proved"

(* OL_WASM_DELTA=1 (with OL_WASM_SKIP=1): [GirDeltaOrder.gendo]'s code (GirDelta.gendx
   on the program with next rules that read this tick's inputs first) instead of
   genwx's: each delta state carried as a base and two overlays (added and
   removed rows), read and updated through them (docs/archive/research/
   wasm_backend.md, "Compiled incremental maintenance", step 3). Opt-in as
   genw is: the GIR theorems are GirDelta's and GirDeltaOrder's, the Wasm composition (#257) is
   not proved for it. *)
let delta_on = skip_on && Sys.getenv_opt "OL_WASM_DELTA" = Some "1"

(* With OL_WASM_DELTA=1, unless OL_WASM_PAGE=0: [GirDeltaPage.gendko]'s code
   instead of gendo's (gendo's, plus a kept ordered list for each page of a
   collected list: the collect's head is never built, a page reads its
   window by rank, and the list follows its source's delta; step 5 of the
   design). Opt-in as gendo is. *)
let page_on = delta_on && Sys.getenv_opt "OL_WASM_PAGE" <> Some "0"

(* With OL_WASM_DELTA=1, unless OL_WASM_AGG=0: [GirDeltaAgg.gendak]'s code
   when the program has an aggregate it serves ([GirDeltaAgg.saggs]):
   gendko's (or gendo's when gendko does not cover it) for the program
   without its served aggregates, with their fold heads kept in carried
   stores patched from the state's delta (step 4;
   GirDeltaAggTick.gendak_tick_spec, gendak_load_spec). *)
let agg_on = delta_on && Sys.getenv_opt "OL_WASM_AGG" <> Some "0"

(* The step epilogue of [GirWasmKeepView.compile_carried_v] (opt-in): an
   array result that is its table's own untouched rows keeps its low-water
   word, so its strings are not checked again. Its step theorem is proved
   for genh's code at the proved library (GirWasmEndToEndV.wasm_step_sound_v,
   flat schemas); not for genw's code (#257) nor its load, so it stays
   opt-in. On with
   OL_WASM_SKIP=1 (genw returns unchanged tables as such views), or with
   OL_WASM_KEEPVIEW=1; OL_WASM_KEEPVIEW=0 turns it off. *)
let keep_view = match Sys.getenv_opt "OL_WASM_KEEPVIEW" with
  | Some "1" -> not proved_only
  | Some "0" -> false
  | _ -> skip_on

let reach_cache = not proved_only && (match Sys.getenv_opt "OL_WASM_FUSE" with Some ("rc" | "rc0") -> true | _ -> false) && Reachcache.enabled ()

(* The in-module reclaim (the default; OL_WASM_RECLAIM_MODE=host turns it
   off, for A/B): the carried module gets [GirWasmReclaim.add_reclaim]'s
   "reclaim" function (carried schemas of flat columns: integers,
   booleans, strings, units), and the host calls it instead of dumping,
   decoding and loading the tables when the carried region passes its
   threshold; the dump and
   load remain the fallback (the module has no such function, the memory
   cannot hold copy 1, or the function returns 0). Proved:
   GirWasmReclaimSound.add_reclaim_sound (the tables kept, for any module
   [add_reclaim] accepts) and GirWasmEndToEndReclaim (the proved profile's
   run with reclaims). Not with the reach cache, whose reserved block lies
   inside the carried region. *)
let module_reclaim = Sys.getenv_opt "OL_WASM_RECLAIM_MODE" <> Some "host" && not reach_cache

(* Diagnostic counters of the last registered instance: hits, misses,
   exact graph changes. Loads/reclaims clear entries but retain counters. *)
let reach_cache_stats : (unit -> int * int * int) ref = ref (fun () -> 0, 0, 0)

let blib : C.prim_lib =
  match Sys.getenv_opt "OL_WASM_LIB" with
  | Some "bench" -> C.bench_lib
  | Some "proved" -> C.proved_lib_st
  | Some "proved_ins" ->
      { C.proved_lib_st with C.pl_inst = (fun pr ats ->
          match pr, ats with
          | C.PInsRows _, [ C.YRef _; (C.YL _ | C.YV _) ] -> C.mixed_lib.C.pl_inst pr ats
          | _ -> C.proved_lib_st.C.pl_inst pr ats) }
  (* measurement only: mixed_lib as it was before WasmLib.st_inst (the
     stateful-step instances answered by the bench library) *)
  | Some "mixed_old" ->
      { C.mixed_lib with C.pl_inst = (fun pr ats ->
          match pr, ats with
          | C.PInsRows _, [ C.YRef _; (C.YL _ | C.YV _) ] -> C.mixed_lib.C.pl_inst pr ats
          | _ -> (match C.proved_inst pr ats with Some r -> Some r | None -> C.bench_inst pr ats)) }
  (* measurement only: mixed_lib with the WasmLib.st_inst families named by
     the letters after "st:" answered by the bench library instead (t
     PToList, n the typed-nil PArr/merges, v the vector-list merges, p PArr
     on rows with list columns, s PSortRows / m vector-vector merges / c
     row comparisons on rows with list columns), to attribute the default
     path's cost *)
  | Some s when String.length s >= 3 && String.sub s 0 3 = "st:" ->
      let has c = String.contains (String.sub s 3 (String.length s - 3)) c in
      let routed (pr : C.prim) (ats : C.gty list) = match pr, ats with
        | C.PToList, _ -> has 't'
        | C.PArr, [ C.YL C.YBot ] -> has 'n'
        | C.PArr, _ -> has 'p'
        | (C.PMergeRows _ | C.PMinusRows _), ([ C.YL C.YBot; _ ] | [ _; C.YL C.YBot ]) -> has 'n'
        | (C.PMergeRows _ | C.PMinusRows _), [ C.YV _; C.YV _ ] -> has 'm'
        | (C.PMergeRows _ | C.PMinusRows _), _ -> has 'v'
        | C.PSortRows _, _ -> has 's'
        | (C.PRowCmp _ | C.PRowEq), _ -> has 'c'
        | _ -> false
      in
      { C.mixed_lib with C.pl_inst = (fun pr ats ->
          match pr, ats with
          | C.PInsRows _, [ C.YRef _; (C.YL _ | C.YV _) ] -> C.mixed_lib.C.pl_inst pr ats
          | _ ->
              (match C.proved_inst pr ats with
               | Some r -> Some r
               | None ->
                   (match C.st_inst pr ats with
                    | Some r when not (routed pr ats) -> Some r
                    | _ -> C.bench_inst pr ats))) }
  | _ -> C.mixed_lib

(* OL_WASM_GROUP=1 (measurement only, UNPROVED until WasmGroupV's instance
   lands): PSortPairs by hash grouping (WasmGroupV.f_groupv). *)
let blib : C.prim_lib =
  if Sys.getenv_opt "OL_WASM_GROUP" = Some "1" || Sys.getenv_opt "OL_WASM_GROUP" = Some "2" then
    { blib with C.pl_inst = (fun pr ats ->
        match pr, ats, blib.C.pl_inst pr ats with
        | C.PSortPairs _, [ C.YL (C.YT [ C.YT a; v ]) ], Some (rt, _) ->
            let rec g (t : C.gty) = match t with C.YI -> "i" | C.YS -> "s" | C.YB -> "b" | C.YU -> "u" | C.YT l -> "(" ^ String.concat "," (List.map g l) ^ ")" | _ -> "?" in
            if Sys.getenv_opt "OL_WASM_GROUP_LOG" <> None then prerr_endline ("group: " ^ g (C.YT [ C.YT a; v ]));
            Some (rt, if Sys.getenv_opt "OL_WASM_GROUP" = Some "2" then C.f_sortpairs a v else C.f_groupv a v)
        | _, _, r -> r) }
  else blib

(* PGroupFold (the fusion pass's rewrite 7, OL_WASM_FUSE=1) for one integer
   key, (int, int) values and the integer sum: the mixed library takes the
   proved WasmGroupFoldP.f_gfold_p (WasmLib.st_inst: the merge sort, then a
   backward scan), as OL_WASM_LIB=proved does. On report-multi-300x1500
   (2 and 4 report requests in a tick, the only suite case that reaches it)
   it measured 7-11% slower in the module step than the bench one (#256).
   A/B only: OL_WASM_GFOLD=bench takes WasmGroupFold.f_groupfold (hash
   grouping, NOT proved). Never under OL_WASM_LIB=proved (or proved_ins). *)
let blib : C.prim_lib =
  if proved_only then blib else
  { blib with C.pl_inst = (fun pr ats ->
      match pr, ats with
      | C.PGroupFold (_, _, _, C.VInt z), [ C.YL (C.YT [ C.YT [ C.YI ]; C.YT [ C.YI; C.YI ] ]) ]
        when Sys.getenv_opt "OL_WASM_GFOLD" = Some "bench" ->
          (match C.prim_rt pr ats with Some rt -> Some (rt, C.f_groupfold z) | None -> None)
      | _ -> blib.C.pl_inst pr ats) }

(* PGroupFoldT (rewrite 7 over the table itself, GirFuseTab, OL_WASM_FUSE=1)
   for a table of three integer fields, the value fields the other two in
   order (GirFuseTab.tchoose), the integer sum. The mixed library takes the
   proved dense instance (WasmTabFoldP.f_tabfold_p, from WasmLib.st_inst as
   OL_WASM_LIB=proved does: a slot per key value, a trap where the keys are
   sparse, then the interpreter runs the step); on report-kept-300x1500 it
   measured the same as the bench one (the same instructions). A/B only:
   OL_WASM_TABFOLD=dense takes WasmTabFoldDense.f_tabfold_dense (hashing
   where the keys are sparse, UNPROVED), =old WasmTabFold.f_tabfold (hash
   grouping and a heapsort, UNPROVED). Never under OL_WASM_LIB=proved (or
   proved_ins). *)
let blib : C.prim_lib =
  if proved_only then blib else
  { blib with C.pl_inst = (fun pr ats ->
      match pr, ats with
      | C.PGroupFoldT (_, C.VInt z, 3, kc, v1, v2), [ (C.YRef (C.YT [ C.YI; C.YI; C.YI ]) | C.YA (C.YT [ C.YI; C.YI; C.YI ])) as t ]
        when (kc, v1, v2) = (0, 1, 2) || (kc, v1, v2) = (1, 0, 2) || (kc, v1, v2) = (2, 0, 1) ->
          (match C.prim_rt pr ats with
           | Some rt ->
               let f = match Sys.getenv_opt "OL_WASM_TABFOLD" with
                 | Some "old" -> C.f_tabfold | Some "dense" -> C.f_tabfold_dense | _ -> C.f_tabfold_p in
               Some (rt, f z kc v2 (match t with C.YRef _ -> true | _ -> false))
           | None -> None)
      | _ -> blib.C.pl_inst pr ats) }

(* PAppend (the fusion pass's string builder): the mixed library answers it
   with the proved instance (WasmAppendP.f_append_p, from WasmLib.st_inst,
   as OL_WASM_LIB=proved does). A/B only: OL_WASM_APPEND=fast takes the
   tuned bench instance (WasmAppendFast.f_append_fast: an eight-byte escape
   loop, short copies inline; UNPROVED; on todo-get-1000 the proved one's
   tick is ~4% slower, its module step ~15%), OL_WASM_APPEND=old
   GirWasmBench.append_fn. Never under OL_WASM_LIB=proved (or proved_ins),
   nor under OL_WASM_LIB=bench. *)
let blib : C.prim_lib =
  if proved_only || Sys.getenv_opt "OL_WASM_LIB" = Some "bench" then blib else
  match Sys.getenv_opt "OL_WASM_APPEND" with
  | Some "fast" ->
      { blib with C.pl_inst = (fun pr ats ->
          match pr, ats with
          | C.PAppend ps, C.YS :: ats' ->
              (match C.f_append_fast ps ats' with Some f -> Some (C.YS, f) | None -> blib.C.pl_inst pr ats)
          | _ -> blib.C.pl_inst pr ats) }
  | Some "old" ->
      { blib with C.pl_inst = (fun pr ats ->
          match pr, ats with
          | C.PAppend _, C.YS :: _ -> C.bench_inst pr ats
          | _ -> blib.C.pl_inst pr ats) }
  | _ -> blib

(* The reach rewrite is proved, and so is its BFS instance
   [WasmClosure2.f_closure2] (WasmClosureInst: inst_ok and inst_okF), which
   WasmLib.st_inst answers for PClosure: the proved-only library (and
   proved_ins) has it from there, unwrapped. Outside the proved-only library
   only: the bounded memo (Reachcache.wrap, unproved) and
   OL_WASM_CLOSURE=1's [WasmClosure.f_closure] (unproved, A/B). *)
let blib : C.prim_lib =
  if proved_only then blib else
  { blib with C.pl_inst = (fun pr ats ->
      let r2 = C.YT [ C.YI; C.YI ] in
      match pr, ats with
      | C.PClosure _, [ C.YA a; C.YA d; e; C.YI ]
        when a = r2 && d = r2 && (e = C.YA r2 || e = C.YRef r2) ->
          (match C.prim_rt pr ats with
           | Some rt ->
               let eref = e = C.YRef r2 in
               (* [WasmClosure2.f_closure2] (proved): the same search with
                  one pass over the edges per call instead of four;
                  OL_WASM_CLOSURE=1: [WasmClosure.f_closure] (A/B, unproved). *)
               let f = if Sys.getenv_opt "OL_WASM_CLOSURE" = Some "1" then C.f_closure eref else C.f_closure2 eref in
               Some (rt, if reach_cache then Reachcache.wrap eref f else f)
           | None -> None)
      | _ -> blib.C.pl_inst pr ats) }

(* [PTabEq] ([GirSkipW.genw]'s head flags) is answered by the libraries
   themselves: WasmLib.st_inst's entry WasmPrimTabEq.tabeq_st, proved
   (inst_ok and inst_okF), in mixed_lib and the proved-only libraries. *)

let inline_alloc (m : C.wmodule) : C.wmodule =
  let rec tr t (is : C.instr list) : C.instr list =
    List.concat_map (fun (i : C.instr) ->
      match i with
      | C.ICall 0 -> [ C.ILocalSet t; C.IGlobalGet 0; C.IGlobalGet 0; C.ILocalGet t; C.IBin (C.I32, C.BAdd0); C.IGlobalSet 0 ]
      | C.IBlock (bt, b) -> [ C.IBlock (bt, tr t b) ]
      | C.ILoop (bt, b) -> [ C.ILoop (bt, tr t b) ]
      | C.IIf0 (bt, a, b) -> [ C.IIf0 (bt, tr t a, tr t b) ]
      | i -> [ i ]) is
  in
  let fs = List.mapi (fun k (f : C.func) ->
    if k = 0 then f else
    let t = List.length f.C.fn_params + List.length f.C.fn_locals in
    { f with C.fn_locals = f.C.fn_locals @ [ C.I32 ]; C.fn_body = tr t f.C.fn_body }) m.C.wm_funcs in
  { m with C.wm_funcs = fs; C.wm_mem_min = Big_int_Z.big_int_of_int 4096 }

(* The counters of the measurement variants 'c' and 'p': one mutable i64
   global each, appended after the module's own globals, so they lie in no
   memory the module uses (#286: at 0x0F000000 in the memory they were
   overwritten once the arena passed 240 MiB). The module keeps 4096 pages
   up front, as before, so that the counts compare with earlier records.
   [add_counters m n export]: [m] with [n] counters (the first at the
   returned index) and an exported function [export] (i32 -> i32) that
   stores counter k at its argument + 8k; [read_counters] calls it at the
   memory's end, grown to hold them, and reads them back. *)
let add_counters (m : C.wmodule) (n : int) (export : string) : C.wmodule * int =
  (* with the reach cache, global 2 is its block's address (added after
     the variants): kept free, an i32 *)
  let m = if reach_cache && List.length m.C.wm_globals = 2
    then { m with C.wm_globals = m.C.wm_globals @ [ { C.gl_type = C.I32; C.gl_mut = true; C.gl_init = Big_int_Z.zero_big_int } ] }
    else m in
  let g0 = List.length m.C.wm_globals in
  let z = Big_int_Z.zero_big_int in
  let store k = [ C.ILocalGet 0; C.IGlobalGet (g0 + k); C.IStore (C.I64, None, Big_int_Z.big_int_of_int (8 * k)) ] in
  let f = { C.fn_params = [ C.I32 ]; C.fn_results = [ C.I32 ]; C.fn_locals = [];
            C.fn_body = List.concat (List.init n store) @ [ C.IConst (C.I32, z) ] } in
  ({ m with C.wm_globals = m.C.wm_globals @ List.init n (fun _ -> { C.gl_type = C.I64; C.gl_mut = true; C.gl_init = z });
            C.wm_funcs = m.C.wm_funcs @ [ f ];
            C.wm_exports = m.C.wm_exports @ [ (export, C.EFunc (List.length m.C.wm_funcs)) ];
            C.wm_mem_min = Big_int_Z.big_int_of_int 4096 }, g0)

let read_counters (i : Wasmrt.inst) (export : string) (n : int) : string option =
  match Wasmrt.func i export "i:i" with
  | Error _ -> None
  | Ok f ->
      let at = (Wasmrt.mem_size i + 7) land (-8) in
      if not (Wasmrt.mem_reserve i (at + 8 * n)) then None
      else (match Wasmrt.call f [| at |] with Some _ -> Wasmrt.read i at (8 * n) | None -> None)

(* the instructions that add [c] to counter global [g] *)
let count_add (g : int) (c : int) : C.instr list =
  [ C.IGlobalGet g; C.IConst (C.I64, Big_int_Z.big_int_of_int c); C.IBin (C.I64, C.BAdd0); C.IGlobalSet g ]

(* 'c': each function counts its calls (counter k for function k), printed
   at exit by [count_report] *)
let count_calls (m : C.wmodule) : C.wmodule =
  let n = List.length m.C.wm_funcs in
  let m', g0 = add_counters m n "prof_calls" in
  let fs = List.mapi (fun k (f : C.func) ->
    if k >= n then f else { f with C.fn_body = count_add (g0 + k) 1 @ f.C.fn_body }) m'.C.wm_funcs in
  { m' with C.wm_funcs = fs }

let variants (m : C.wmodule) : C.wmodule =
  let m = if variant 'a' then inline_alloc m else m in
  if variant 'c' then count_calls m else m

(* the last module compiled, and the instances asked of the library *)
let last_module : (C.wmodule * (C.prim * C.gty list) list) option ref = ref None

(* OL_WASM_FUSE=1: compile the fused program ([GirFuse.fuse_prog], proved:
   when it returns, the original returns the same) instead of the program
   itself. Opt-in until measured (docs/archive/research/wasm_backend.md, "Fusion
   pass"). *)
let fuse0 ?ni (p : C.gprog) : C.gprog =
  (* =1: the whole pass ([GirFuseGroup.fuse_all]: GirFuse's rewrites, then
     the group points, proved the same way; for a step program, whose
     number of inputs [ni] is known, then [GirFuseView.view_prog]: a view
     read by one definition moved into it, [fuse_view_step_ok]); =g: the
     step without the view step (A/B); =s1: GirFuse's alone (A/B) *)
  (* =1 for a step program: [GirFuseRespProg.fuse_resp] (the view read by
     one definition replaced by a light table, [fuse_resp_step_ok]); =vw:
     the view step alone (the previous =1, A/B) *)
  (* =1 for a step program: [GirFuseFold.fuse_fold] ([fuse_resp], then
     rewrite 7: a view's group code and its reader's sum replaced by
     [PGroupFold], [fuse_fold_step_ok]); =rs: [fuse_resp] alone (the
     previous =1, A/B) *)
  (* =1 for a step program: [GirFuseTab.fuse_tab] ([fuse_fold], then
     rewrite 7 over the order table: [PGroupFoldT], no pairs built,
     [fuse_tab_step_ok]); =gf: [fuse_fold] alone (the previous =1, A/B) *)
  (* =1 for a step program: [GirFuseLines.fuse_lines] ([fuse_tab]'s stages
     with report's line, lines and response replaced, under a check, by one
     loop appending each line straight onto the response body,
     [fuse_lines_step_ok]); =tb: [fuse_tab] (the previous =1, A/B). With
     [true] the loop takes customer j directly when the customers are
     aligned with the sums (a run-time check), else the two binary
     searches; =ln: [fuse_lines false] (always the searches, A/B) *)
  (* A collected integer column used for both count and sum can be folded
     from its ordered table, before the group is materialized. The extracted
     matcher checks the complete consumer (fuse_lines_count_step_ok). *)
  let whole p = match ni with Some n -> C.fuse_lines_count n p | None -> C.fuse_all p in
  match Sys.getenv_opt "OL_WASM_FUSE" with
  | Some "1" ->
      (* OL_WASM_FUSE_ONLY=n (diagnostic): definition n from the whole
         pass, the others from GirFuse's alone *)
      (match Option.bind (Sys.getenv_opt "OL_WASM_FUSE_ONLY") int_of_string_opt with
       | None -> whole p
       | Some n ->
           let a = whole p and b = C.fuse_prog p in
           { b with C.gp_defs = List.mapi (fun i d -> if i = n then List.nth a.C.gp_defs i else d) b.C.gp_defs })
  | Some "g" -> C.fuse_all p
  | Some "vw" -> (match ni with Some n -> C.fuse_view n p | None -> C.fuse_all p)
  | Some "rs" -> (match ni with Some n -> C.fuse_resp n p | None -> C.fuse_all p)
  | Some "gf" -> (match ni with Some n -> C.fuse_fold n p | None -> C.fuse_all p)
  (* =rc: [GirFuseCount.fuse_count] ([fuse_lines true]'s stages with the
     count-and-sum pass over a collected column before the group points,
     then the reach pass, [fuse_count_step_ok]); =rc0: [fuse_reach] alone
     (the previous =rc, A/B) *)
  | Some "rc" -> (match ni with Some n -> C.fuse_count n p | None -> C.fuse_all p)
  | Some "rc0" -> (match ni with Some n -> C.fuse_reach n p | None -> C.fuse_all p)
  | Some "ct" -> whole p
  | Some "tb" -> (match ni with Some n -> C.fuse_tab n p | None -> C.fuse_all p)
  | Some "ln" -> (match ni with Some n -> C.fuse_lines false n p | None -> C.fuse_all p)
  | Some "s1" -> C.fuse_prog p
  (* =pre (diagnostic): [fuse_fold]'s stages before its group points *)
  | Some "pre" -> (match ni with Some n -> C.fold_prog n (C.resp_prog n (C.view_prog n (C.fuse_prog p))) | None -> p)
  (* =v (diagnostic): the view step on GirFuse's rewrites, no group points *)
  | Some "v" -> (match ni with Some n -> C.view_prog n (C.fuse_prog p) | None -> C.fuse_prog p)
  | _ -> p

(* MEASUREMENT ONLY, UNSAFE (OL_WASM_FUSE_EXP): what removing work would
   save, before any proof. 's': every [PSortPairs [x]] and [PSortRows [x]]
   becomes [x]; 'm': every [PMergeRows [PToList [XGlob _]; x]] becomes [x].
   Wrong in general; OL_GEN=check says where. *)
let exp_has c = match Sys.getenv_opt "OL_WASM_FUSE_EXP" with Some v -> String.contains v c | None -> false

let rec exp_rw (e : C.ge) : C.ge =
  let r = exp_rw in
  match e with
  | C.XVar _ | C.XGlob _ | C.XConst _ | C.XNil | C.XBail -> e
  | C.XLet0 (a, b) -> C.XLet0 (r a, r b)
  | C.XWith (es, b) -> C.XWith (List.map r es, r b)
  | C.XIf0 (c, a, b) -> C.XIf0 (r c, r a, r b)
  | C.XTup es -> C.XTup (List.map r es)
  | C.XProj (n, i, a) -> C.XProj (n, i, r a)
  | C.XInl a -> C.XInl (r a)
  | C.XInr a -> C.XInr (r a)
  | C.XCase (a, l, rr) -> C.XCase (r a, r l, r rr)
  | C.XCons (h, t) -> C.XCons (r h, r t)
  | C.XFoldR (l, i, b) -> C.XFoldR (r l, r i, r b)
  | C.XRange (lo, hi, i, b) -> C.XRange (r lo, r hi, r i, r b)
  | C.XWhile (n, st, c, b) -> C.XWhile (r n, r st, r c, r b)
  | C.XGLet (a, b) -> C.XGLet (r a, r b)
  | C.XMatchL (l, n, c) -> C.XMatchL (r l, r n, r c)
  | C.XPrim ((C.PSortPairs _ | C.PSortRows _), [ x ]) when exp_has 's' -> r x
  | C.XPrim (C.PMergeRows _, [ C.XPrim (C.PToList, [ C.XGlob _ ]); x ]) when exp_has 'm' -> r x
  | C.XPrim (p, es) -> C.XPrim (p, List.map r es)

(* 'f' (bench/app.ol's step only: definitions 7 = items, 9 = response;
   globals 11 = request, 12 = response's row input, 14 = todo): the
   response as the design's target shape for rewrites 3, 4 and 6, one scan
   of the requests writing the page in one loop over the todos (no tick
   lookup); 'd': items' table empty (dead). *)
let exp_app (ds : C.ge list) : C.ge list =
  let z n = C.XConst (C.GI (Big_int_Z.big_int_of_int n)) in
  let str s = C.XConst (C.GS s) in
  let p1 p a = C.XPrim (p, [ a ]) and p2 p a b = C.XPrim (p, [ a; b ]) in
  let len g = p1 C.PLen (C.XGlob g) in
  let eq a b = p2 (C.PBin C.OEq) a b and sub a b = p2 (C.PBin C.OSub) a b in
  (* profiling modifiers (outputs differ: OL_SUITE_NOCHECK=1): 'e' the
     title unescaped, 'n' no number, 'g' rows read backwards (no index
     arithmetic) *)
  let ps = [ C.RLit "<li id=\"t"; (if exp_has 'n' then C.RLit "1" else C.RShow 0); C.RLit "\" class=\"";
             C.RIf0 (1, "done", "open"); C.RLit "\">"; (if exp_has 'e' then C.RStr 2 else C.REsc 2); C.RLit "</li>" ] in
  let loop =
    C.XRange (z 0, len 14, str "<ul>",
      C.XLet0 (p2 C.PGet (C.XGlob 14) (if exp_has 'g' then C.XVar 0 else sub (sub (len 14) (z 1)) (C.XVar 0)),
        C.XPrim (C.PAppend ps, [ C.XVar 2; C.XProj (3, 0, C.XVar 0); C.XProj (3, 2, C.XVar 0); C.XProj (3, 1, C.XVar 0) ]))) in
  let scan =
    C.XRange (z 0, len 11, C.XVar 0,
      C.XLet0 (p2 C.PGet (C.XGlob 11) (C.XVar 0),
        C.XLet0 (C.XProj (3, 0, C.XVar 0),
          C.XIf0 (eq (C.XProj (3, 1, C.XVar 1)) (str "GET"),
            C.XIf0 (eq (C.XProj (3, 2, C.XVar 1)) (str "/"),
              C.XCons (C.XTup [ C.XVar 0; z 200; str "text/html"; C.XPrim (C.PAppend [ C.RLit "</ul>" ], [ loop ]) ], C.XVar 3),
              C.XVar 3),
            C.XVar 3)))) in
  let resp = p1 C.PArr (p2 (C.PMergeRows []) (p1 C.PToList (C.XGlob 12)) (p1 (C.PSortRows []) (C.XWith ([ C.XNil ], scan)))) in
  List.mapi (fun i d ->
    if i = 9 && exp_has 'f' then resp
    else if i = 7 && exp_has 'd' then p1 C.PArr C.XNil
    else d) ds

(* report-300x1500's step (bench/suite/report.ol; definitions 9 = spent and
   line, 10 = lines, 11 = response), parts by subtraction (outputs differ:
   OL_SUITE_NOCHECK=1): 'R' the response empty; 'L' lines empty (so the
   response's join is of nothing); 'P' definition 9 keeps only the grouped
   sums (line empty); 'Q' only the pairs (built, then dropped); 'S'
   definition 9 empty. *)
let exp_report (ds : C.ge list) : C.ge list =
  let empty = C.XPrim (C.PArr, [ C.XNil ]) in
  List.mapi (fun i d ->
    if i = 11 && exp_has 'R' then empty
    (* fuse_lines' response (def 11 = if(C; glet(sums; if(kchk; with(..;
       let(row; let(rid; let(body; row)))); bail)); orig)): 'G' only the
       sums' array, 'K' the sums and kchk, 'A' the aligned loop without
       its check (achk) *)
    else if i = 11 && (exp_has 'G' || exp_has 'K' || exp_has 'A') then
      (match d with
       | C.XIf0 (c, C.XGLet (a, C.XIf0 (k, C.XWith (es, C.XLet0 (r1, C.XLet0 (r2, C.XLet0 (C.XIf0 (_, fast, _), fr)))), f)), o) ->
           if exp_has 'G' then C.XIf0 (c, C.XGLet (a, empty), o)
           else if exp_has 'K' then C.XIf0 (c, C.XGLet (a, C.XIf0 (k, empty, f)), o)
           else C.XIf0 (c, C.XGLet (a, C.XIf0 (k, C.XWith (es, C.XLet0 (r1, C.XLet0 (r2, C.XLet0 (fast, fr)))), f)), o)
       | _ -> prerr_endline "exp_report: definition 11 not fuse_lines' shape"; d)
    else if i = 10 && exp_has 'L' then empty
    else if i = 9 && exp_has 'S' then empty
    else if i = 9 && (exp_has 'P' || exp_has 'Q') then
      (match d with
       | C.XIf0 (c, C.XGLet (C.XPrim (C.PArr, [ C.XPrim (gf, [ C.XWith ([ C.XNil ], pc) ]) ]), _), f) ->
           if exp_has 'Q' then C.XLet0 (C.XWith ([ C.XNil ], pc), empty)
           else C.XIf0 (c, C.XGLet (C.XPrim (C.PArr, [ C.XPrim (gf, [ C.XWith ([ C.XNil ], pc) ]) ]), empty), f)
       | C.XIf0 (c, C.XGLet (C.XPrim (C.PArr, [ a ]), _), f) ->
           if exp_has 'Q' then empty
           else C.XIf0 (c, C.XGLet (C.XPrim (C.PArr, [ a ]), empty), f)
       | _ -> prerr_endline "exp_report: definition 9 not the fused shape"; d)
    else d) ds

(* OL_WASM_SIMP=1 (opt-in): tests a definition repeats are dropped and
   branches that cannot be taken removed ([GirSimp.simp_prog], the same
   results on every input: [simp_prog_eq]) *)
let simp_on = Sys.getenv_opt "OL_WASM_SIMP" = Some "1"

(* OL_WASM_LOOKUP=1 (opt-in): a carried step ([carried]: its codec) searches
   a sorted table once for the rows with a key ([GirLookup.lk_step], proved:
   [lk_codec_load], [lk_codec_tick]) *)
let lookup_on = Sys.getenv_opt "OL_WASM_LOOKUP" = Some "1"

let fuse ?ni ?carried (p : C.gprog) : C.gprog =
  let p = fuse0 ?ni p in
  let p = if simp_on then C.simp_prog p else p in
  let p = match carried with
    | Some k when lookup_on ->
        C.lk_step (List.length k.C.gk_rels) (List.length k.C.gk_states) k.C.gk_load p
    | _ -> p in
  (* Proven [GirRetain.retain_step_ok]: an unchanged replacement can keep
     the old row buffer. =0 is an A/B diagnostic, independent of fusion. *)
  (* Not under OL_WASM_LIB=proved unless asked for (OL_WASM_RETAIN=1): the
     carried step theorem is about the generator's step as it is. Nor in
     the skip path's proved module ([prepare_skip] does not come here; no
     composition covers retain_prog, which rewrote nothing on any program
     measured on that path); its fallback keeps it. *)
  let p = match ni, Sys.getenv_opt "OL_WASM_RETAIN" with
    | Some n, Some "1" -> C.retain_prog n p
    | Some n, None when Sys.getenv_opt "OL_WASM_LIB" <> Some "proved" -> C.retain_prog n p
    | _ -> p in
  if Sys.getenv_opt "OL_WASM_FUSE_EXP" = None then p
  else { C.gp_defs = exp_report (exp_app (List.map exp_rw p.C.gp_defs)); C.gp_main = exp_rw p.C.gp_main }

(* A carried step, as compiled. *)
let fuse_step (k : C.gcodec) : C.gprog =
  fuse ~ni:(List.length k.C.gk_rels + List.length k.C.gk_states) ~carried:k k.C.gk_step

(* The module of [g]'s tick: its binary, and the input and output schemas. *)
let tick_module (p : C.prog) (g : C.gcode) : (string * C.ty list list * C.ty list list, string) result =
  match schemas p g.C.gc_rels, schemas p (g.C.gc_outs @ g.C.gc_states) with
  | Some ins, Some outs -> (
      let logged = ref [] in
      let lib = { blib with C.pl_inst = (fun pr ats -> logged := (pr, ats) :: !logged; blib.C.pl_inst pr ats) } in
      let compile = if not proved_only && Wasmio.structured outs
        then Structured_codegen.tick else C.compile_tick in
      match compile lib 0 (fuse g.C.gc_prog) ins outs with
      | None -> Error "the Wasm compiler refuses this program (a type it cannot lay out, or a primitive the library lacks)"
      | Some m -> (
          last_module := Some (m, !logged);
          match C.encode0 (variants m) with
          | Some bytes -> Ok (string_of_chars bytes, ins, outs)
          | None -> Error "the encoder refuses the module"))
  | _ -> Error "a relation without declared columns"

let ( let* ) = Result.bind

let count_report : (Wasmrt.inst -> unit) ref = ref (fun _ -> ())

(* The tick as [GirGen.ir_exec] takes it: each input relation's rows in,
   each output's rows out; None on a trap (a bail) or anything the codec
   refuses. *)
let tick_fn (i : Wasmrt.inst) (ins : C.ty list list) (outs : C.ty list list) : (C.value list list list -> C.value list list list option, string) result =
  let* reset = Wasmrt.func i "reset" ":i" in
  let* alloc = Wasmrt.func i "alloc" "i:i" in
  let* tick = Wasmrt.func i "tick" "i:i" in
  (* a relation with columns the codec does not handle (products, sums,
     lists) can only be passed empty, as a relation of no columns *)
  let flat_ty (t : C.ty) = match t with C.TInt | C.TBool | C.TStr | C.TUnit -> true | _ -> false in
  let enc_ins = ins in
  let passable facts = not proved_only || List.for_all2 (fun ts rows -> List.for_all flat_ty ts || rows = []) ins facts in
  let prof = Sys.getenv_opt "OL_WASM_PROF" = Some "1" in
  (* OL_WASM_TICK_ONLY=1 (benchmarks of the module alone): after the first
     tick, outputs are not decoded again; the first tick's are returned *)
  let tick_only = Sys.getenv_opt "OL_WASM_TICK_ONLY" = Some "1" in
  let last = ref None in
  let t_enc = ref 0. and t_tick = ref 0. and t_dec = ref 0. and calls = ref 0 in
  if prof then at_exit (fun () ->
    Printf.eprintf "wasm prof: %d ticks, encode+write %.1f us, tick %.1f us, read+decode %.1f us (per tick)
"
      !calls (!t_enc /. float !calls *. 1e6) (!t_tick /. float !calls *. 1e6) (!t_dec /. float !calls *. 1e6));
  let timed r f = if prof then (let t0 = Unix.gettimeofday () in let x = f () in r := !r +. (Unix.gettimeofday () -. t0); x) else f () in
  Ok
    (fun facts ->
      incr calls;
      if List.length facts <> List.length ins || not (passable facts) then None else
      match Wasmrt.call_u32 reset [||] with
      | None -> None
      | Some base -> (
          match timed t_enc (fun () -> Wasmio.write_rels i enc_ins facts base) with
          | None -> None
          | Some len -> (
              match Wasmrt.call alloc [| len |] with
              | None -> None
              | Some _ -> (
                  match timed t_tick (fun () -> Wasmrt.call tick [| base |]) with
                  | None -> None
                  | Some h -> timed t_dec (fun () ->
                      match (if tick_only then !last else None) with
                      | Some r -> r
                      | None ->
                      (* in place: a view of the memory, no copy *)
                      let res = Wasmio.read_rels i outs (h land 0xffffffff) in
                      last := Some res; res)))))

(* Compiles [g]'s tick, instantiates it, and registers it for [GirGen.ir_exec]
   on [g]'s program (Gir_hook.Exec). *)
let register (p : C.prog) (g : C.gcode) : (unit, string) result =
  let* bytes, ins, outs = tick_module p g in
  let* m = Wasmrt.compile bytes in
  let* i = Wasmrt.instantiate m in
  let* f = tick_fn i ins outs in
  if variant 'c' then at_exit (fun () -> !count_report i);
  Gir_hook.register Gir_hook.Exec (Obj.repr g.C.gc_prog) (fun x -> Obj.repr (f (Obj.obj x)));
  Ok ()

(* ---- diagnostics (OL_WASM_DIAG=1): why the compiler refuses a program ---- *)

let rec gty_str (t : C.gty) : string =
  match t with
  | C.YBot -> "bot" | C.YU -> "unit" | C.YB -> "bool" | C.YI -> "int" | C.YS -> "str"
  | C.YT ts -> "(" ^ String.concat ", " (List.map gty_str ts) ^ ")"
  | C.YSum (a, b) -> "sum(" ^ gty_str a ^ ", " ^ gty_str b ^ ")"
  | C.YL t -> "list<" ^ gty_str t ^ ">" | C.YA t -> "arr<" ^ gty_str t ^ ">" | C.YV t -> "vec<" ^ gty_str t ^ ">"
  | C.YRef t -> "ref<" ^ gty_str t ^ ">" | C.YRaw _ -> "raw"

let prim_str (p : C.prim) : string =
  match p with
  | C.PBin o -> "PBin " ^ (match o with
      | C.OAdd -> "add" | C.OSub -> "sub" | C.OMul -> "mul" | C.ODiv -> "div" | C.OMod -> "mod" | C.OLt -> "lt"
      | C.OLe -> "le" | C.OEq -> "eq" | C.OAnd -> "and" | C.OOr -> "or" | C.OConcat -> "concat" | C.OPrefix -> "prefix"
      | C.OSlice -> "slice" | C.OByte -> "byte" | C.OFind -> "find" | C.OSplit -> "split" | C.ORepeat -> "repeat"
      | C.OSliceChars -> "slice_chars" | C.OHmac -> "hmac" | C.OPwHash -> "pwhash")
  | C.PUn o -> "PUn " ^ (match o with
      | C.ONot -> "not" | C.ONeg -> "neg" | C.OStrLen -> "strlen" | C.OShow -> "show" | C.OEscape -> "escape"
      | C.OJoin -> "join" | C.OParseInt -> "parse_int" | C.OChars -> "chars" | C.OLower -> "lower" | C.OUpper -> "upper"
      | C.OCharLen -> "char_len" | C.OFromByte -> "from_byte" | C.ORev -> "rev" | C.OSha256 -> "sha256") | C.PCmp -> "PCmp" | C.PSortRows _ -> "PSortRows" | C.PSortPairs _ -> "PSortPairs"
  | C.PMergeRows _ -> "PMergeRows" | C.PMinusRows _ -> "PMinusRows" | C.PRowEq -> "PRowEq" | C.PArr -> "PArr"
  | C.PToList -> "PToList" | C.PLen -> "PLen" | C.PGet -> "PGet" | C.PRowEnc _ -> "PRowEnc" | C.PRowDec _ -> "PRowDec"
  | C.PInsRows _ -> "PInsRows" | C.PRowCmp _ -> "PRowCmp" | C.PBsearch (_, u) -> if u then "PBsearchU" else "PBsearch" | C.PRBsearch _ -> "PRBsearch"
  | C.PTabEq _ -> "PTabEq" | C.PLookup _ -> "PLookup" | C.PArith _ -> "PArith" | C.PAppend _ -> "PAppend"
  | C.PGroupFold _ -> "PGroupFold" | C.PGroupFoldT _ -> "PGroupFoldT" | C.PClosure _ -> "PClosure"

(* OL_WASM_FUSE_DUMP=2: constants and PAppend's pieces printed too *)
let dump_full = Sys.getenv_opt "OL_WASM_FUSE_DUMP" = Some "2"

let const_str (c : C.gv) : string =
  if not dump_full then "const" else
  match c with
  | C.GS s -> Printf.sprintf "%S" s
  | C.GI n -> Big_int_Z.string_of_big_int n
  | C.GB b -> string_of_bool b
  | C.GU -> "()"
  | _ -> "const"

let piece_str (p : C.rpiece) : string =
  match p with
  | C.RLit s -> Printf.sprintf "%S" s | C.RStr a -> Printf.sprintf "str%d" a | C.RShow a -> Printf.sprintf "show%d" a
  | C.REsc a -> Printf.sprintf "esc%d" a | C.RIf0 (a, t, e) -> Printf.sprintf "if%d?%S:%S" a t e

let rec ge_str (d : int) (e : C.ge) : string =
  let s = ge_str (d - 1) in
  if d <= 0 then "..." else
  match e with
  | C.XPrim (C.PAppend ps, es) when dump_full ->
      "PAppend[" ^ String.concat "," (List.map piece_str ps) ^ "](" ^ String.concat "; " (List.map s es) ^ ")"
  | C.XVar i -> Printf.sprintf "v%d" i | C.XGlob i -> Printf.sprintf "g%d" i | C.XConst c -> const_str c
  | C.XLet0 (a, b) -> "let(" ^ s a ^ "; " ^ s b ^ ")"
  | C.XWith (es, b) -> "with([" ^ String.concat "; " (List.map s es) ^ "]; " ^ s b ^ ")"
  | C.XIf0 (c, a, b) -> "if(" ^ s c ^ "; " ^ s a ^ "; " ^ s b ^ ")"
  | C.XTup es -> "tup(" ^ String.concat "; " (List.map s es) ^ ")"
  | C.XProj (n, i, a) -> Printf.sprintf "proj%d/%d(%s)" i n (s a)
  | C.XInl a -> "inl(" ^ s a ^ ")" | C.XInr a -> "inr(" ^ s a ^ ")"
  | C.XCase (a, l, r) -> "case(" ^ s a ^ "; " ^ s l ^ "; " ^ s r ^ ")"
  | C.XNil -> "nil" | C.XCons (h, t) -> "cons(" ^ s h ^ "; " ^ s t ^ ")"
  | C.XFoldR (l, i, b) -> "foldr(" ^ s l ^ "; " ^ s i ^ "; " ^ s b ^ ")"
  | C.XRange (lo, hi, i, b) -> "range(" ^ s lo ^ "; " ^ s hi ^ "; " ^ s i ^ "; " ^ s b ^ ")"
  | C.XWhile (n, st, c, b) -> "while(" ^ s n ^ "; " ^ s st ^ "; " ^ s c ^ "; " ^ s b ^ ")"
  | C.XGLet (a, b) -> "glet(" ^ s a ^ "; " ^ s b ^ ")"
  | C.XMatchL (l, n, c) -> "matchl(" ^ s l ^ "; " ^ s n ^ "; " ^ s c ^ ")"
  | C.XPrim (p, es) -> prim_str p ^ "(" ^ String.concat "; " (List.map s es) ^ ")"
  | C.XBail -> "bail"

(* OL_WASM_FUSE_DIAG=1 (diagnostic, changes no code): for a step program of
   [ni] inputs, which step definitions each stage of [fuse_lines_count]
   rewrites (fuse_prog, view_prog, resp_prog, fold_prog, count_prog,
   lines_prog, gz_prog, tab_prog, in that order), and which
   [GirRetain.retain_prog] (applied after the pass off the proved
   profile) rewrites; =2 also prints the rewritten definitions *)
let fuse_diag (ni : int) (p : C.gprog) : unit =
  let stages = [ ("chain/join", C.fuse_prog); ("view", C.view_prog ni); ("resp", C.resp_prog ni);
                 ("fold", C.fold_prog ni); ("count/sum", C.count_prog ni);
                 ("lines", C.lines_prog true ni); ("group", C.gz_prog);
                 ("tab", C.tab_prog) ] in
  let changed (a : C.gprog) (b : C.gprog) =
    if List.length a.C.gp_defs <> List.length b.C.gp_defs then None
    else Some (List.concat (List.mapi (fun i (x, y) -> if x = y then [] else [ i ])
                              (List.combine a.C.gp_defs b.C.gp_defs))) in
  let show nm a b =
    match changed a b with
    | None -> Printf.eprintf "fuse diag: %s: the number of definitions changed\n" nm
    | Some l ->
        Printf.eprintf "fuse diag: %s: %d of %d definitions rewritten [%s]%s\n" nm (List.length l)
          (List.length a.C.gp_defs) (String.concat " " (List.map string_of_int l))
          (if a.C.gp_main = b.C.gp_main then "" else ", main rewritten");
        if Sys.getenv_opt "OL_WASM_FUSE_DIAG" = Some "2" then
          List.iter (fun i -> Printf.eprintf "fuse diag:   %s def %d: %s\n" nm i (ge_str 12 (List.nth b.C.gp_defs i))) l in
  let last = List.fold_left (fun a (nm, f) -> let b = f a in show nm a b; b) p stages in
  Printf.eprintf "fuse diag: the stages compose to fuse_lines_count: %b\n" (last = C.fuse_lines_count ni p);
  show "retain (unfused)" p (C.retain_prog ni p);
  show "retain (after fusion)" last (C.retain_prog ni last);
  flush stderr

(* every primitive instance asked for, with whether the bench library has it *)
let diag (p : C.prog) (g : C.gcode) : unit =
  let asked = ref [] in
  let lib = { C.pl_funcs = []; C.pl_inst = (fun pr ats ->
    let have = blib.C.pl_inst pr ats <> None in
    asked := (pr, ats, have) :: !asked;
    match C.prim_rt pr ats with
    | Some rt -> Some (rt, { C.fn_params = []; C.fn_results = []; C.fn_locals = []; C.fn_body = [] })
    | None -> None) } in
  (match schemas p g.C.gc_rels, schemas p (g.C.gc_outs @ g.C.gc_states) with
   | Some ins, Some outs ->
       let r = C.compile_tick lib 0 g.C.gc_prog ins outs in
       Printf.eprintf "diag: with every primitive typed by prim_rt the compiler %s\n" (if r = None then "still refuses" else "accepts");
       List.iter (fun (pr, ats, have) ->
         Printf.eprintf "diag: %s %s [%s]\n" (if have then "have" else "MISSING") (prim_str pr) (String.concat "; " (List.map gty_str ats)))
         (List.rev !asked);
       (* the first definition the typing refuses *)
       let ds = g.C.gc_prog.C.gp_defs in
       let rec go gs i = function
         | [] -> Printf.eprintf "diag: every definition types; main: %s\n" (ge_str 6 g.C.gc_prog.C.gp_main)
         | d :: r ->
             (match C.cdefs lib (Big_int_Z.big_int_of_int 64) gs [d] { C.c_locals = List.init 64 (fun _ -> C.I32); C.c_data = []; C.c_insts = [] } with
              | Some ((gs', _), _) -> go gs' (i + 1) r
              | None -> Printf.eprintf "diag: definition %d refused: %s\n" i (ge_str 8 d))
       in
       let gs0 = List.mapi (fun k ts -> (C.YV (C.YRaw ts), 2 * k + 1)) ins in
       go gs0 0 ds
   | _ -> prerr_endline "diag: schemas")

let () =
  count_report := fun i ->
    match !last_module with
    | None -> ()
    | Some (m, logged) ->
        let n = List.length m.C.wm_funcs in
        (match read_counters i "prof_calls" n with
         | None -> prerr_endline "count: no counters"
         | Some b ->
             List.iteri (fun k (f : C.func) ->
               let c = Int64.to_int (String.get_int64_le b (8 * k)) in
               let name =
                 if k = 0 then "alloc" else if k = n - 1 then "tick" else if k = n - 2 then "reset" else
                 match List.find_opt (fun (pr, ats) -> match blib.C.pl_inst pr ats with Some (_, g) -> g = f | None -> false) logged with
                 | Some (pr, ats) -> prim_str pr ^ " [" ^ String.concat "; " (List.map gty_str ats) ^ "]"
                 | None -> "?"
               in
               if c > 0 then Printf.eprintf "count: f%d %s: %d calls, %d instrs
" k name c (List.length f.C.fn_body)) m.C.wm_funcs)

(* ---- instruction-count profile of the carried module (OL_WASM_VARIANT=p,
   measurement only) ----
   Every instruction sequence (a function body, a block, a loop body, an
   if arm) starts by adding its own length (its top-level instructions) to
   an i64 counter, global slot ([add_counters]): an estimate of the
   instructions executed (a branch out of a sequence still counts it
   whole). Slots: one per module function, and the step function's
   top-level code split by what compiled it: prologue, each step
   definition, the main expression, the epilogue. Printed at exit, ranked:
   primitive instances (summed over their call sites by primitive and
   argument types) and the step's constructs.
   With 'q' too (OL_WASM_VARIANT=pq): the string comparison's instructions
   by the function or step slot that called it ("strcmp by"), and each step
   slot's instructions with everything it calls ("inclusive"). *)
let carried_prof : (Wasmrt.inst -> unit) ref = ref (fun _ -> ())

let count_instrs (m : C.wmodule) (step_ix : int) (step_slots : (int * int) list) (nslots : int) : C.wmodule =
  let n = List.length m.C.wm_funcs in
  let w = n + nslots in
  let q = variant 'q' in
  (* the own counts; with 'q' then the comparison's by caller, the inclusive
     counts, and the running total they are differences of *)
  let m, g0 = add_counters m (if q then 3 * w + 1 else w) "prof_counts" in
  let total = g0 + 3 * w in
  let inc slot c = count_add (g0 + slot) c @ (if q then count_add total c else []) in
  let since at from sign = [ C.IGlobalGet at; C.IGlobalGet from; C.IBin (C.I64, sign); C.IGlobalSet at ] in
  let around slot (i : C.instr) = match i with
    | C.ICall 1 when q -> since (g0 + w + slot) (g0 + 1) C.BSub @ [ i ] @ since (g0 + w + slot) (g0 + 1) C.BAdd0
    | i -> [ i ] in
  let rec nested slot (i : C.instr) : C.instr =
    match i with
    | C.IBlock (bt, b) -> C.IBlock (bt, seq slot b)
    | C.ILoop (bt, b) -> C.ILoop (bt, seq slot b)
    | C.IIf0 (bt, a, b) -> C.IIf0 (bt, seq slot a, seq slot b)
    | i -> i
  and seq slot is = inc slot (List.length is) @ List.concat_map (fun i -> around slot (nested slot i)) is in
  let fs = List.mapi (fun k (f : C.func) ->
    if k >= n then f (* [add_counters]' function *)
    else if k <> step_ix then { f with C.fn_body = seq k f.C.fn_body }
    else begin
      (* the step's top level: runs of instructions by slot, each run
         counted at its start; nested sequences counted in their run's slot *)
      let slot_of t = match List.find_opt (fun (lo, _) -> t >= lo) (List.rev step_slots) with
        | Some (_, sl) -> n + sl | None -> k in
      let body = List.mapi (fun t i -> (slot_of t, i)) f.C.fn_body in
      let rec runs acc cur = function
        | [] -> List.rev (match cur with Some (sl, is) -> (sl, List.rev is) :: acc | None -> acc)
        | (sl, i) :: r -> (
            match cur with
            | Some (sl', is) when sl' = sl -> runs acc (Some (sl, i :: is)) r
            | Some (sl', is) -> runs ((sl', List.rev is) :: acc) (Some (sl, [ i ])) r
            | None -> runs acc (Some (sl, [ i ])) r) in
      let code = List.concat_map (fun (sl, is) ->
        let c = inc sl (List.length is) @ List.concat_map (fun i -> around sl (nested sl i)) is in
        if q then since (g0 + 2 * w + sl) total C.BSub @ c @ since (g0 + 2 * w + sl) total C.BAdd0 else c)
        (runs [] None body) in
      { f with C.fn_body = code }
    end) m.C.wm_funcs in
  { m with C.wm_funcs = fs }

(* the step's top-level slot boundaries: (first instruction index, slot)
   with slot 0 the prologue, 1 + d definition d, 1 + nd the main, 2 + nd
   the epilogue; and the slot names *)
let step_layout ?(lib = blib) ?body (k : C.gcodec) ins sts : ((int * int) list * string array) option =
  let db = C.heap_base (List.length sts) in
  let c00 = { C.c_locals = [ C.I32 ]; C.c_data = []; C.c_insts = [] } in
  let (gi, pro), c0 = C.in_globals 0 ins c00 in
  let (gt, pro'), c0' = C.tab_globals 0 sts c0 in
  let kcs, c0'' = C.fresh_i32s (List.length sts) c0' in
  let pre = List.length pro + List.length pro' + List.length (C.counts_pro 0 kcs) in
  let defs = k.C.gk_step.C.gp_defs in
  let nd = List.length defs in
  (* one definition at a time, threading the globals and the state, as
     cdefs does: la.(i) is the length of the first i definitions' code *)
  let la = Array.make (nd + 1) 0 in
  let codes = Array.make nd [] in
  let rec go i gs c = function
    | [] -> Some (gs, c)
    | d :: r -> (
        match C.cdefs lib db gs [ d ] c with
        | Some ((gs', code), c') -> codes.(i) <- code; la.(i + 1) <- la.(i) + List.length code; go (i + 1) gs' c' r
        | None -> None) in
  match go 0 (gi @ gt) c0'' defs with
  | None -> None
  | Some (gs, c1) ->
      let all_defs = la.(nd) in
      let main_len =
        match C.cexp0 lib db gs [] k.C.gk_step.C.gp_main c1 with
        | Some ((_, cm), _) -> List.length cm
        | None -> 0 in
      (* where the definitions' code really starts in the compiled step
         [body] (the step's frame may add instructions of its own before it):
         the first place the code of the first definitions is found *)
      let pre = match body with
        | None -> pre
        | Some b ->
            let b = Array.of_list b in
            let want = Array.of_list (List.concat (Array.to_list (Array.sub codes 0 (min nd 12)))) in
            let at o = o + Array.length want <= Array.length b
                       && (let rec eq i = i >= Array.length want || (b.(o + i) = want.(i) && eq (i + 1)) in eq 0) in
            let rec find o = if o > Array.length b then None else if at o then Some o else find (o + 1) in
            (match find 0 with
             | Some o ->
                 (* the same check on the last definition: its code where the layout puts it *)
                 let ok = nd = 0 || (let c = Array.of_list codes.(nd - 1) in
                   let o' = o + la.(nd - 1) in
                   o' + Array.length c <= Array.length b
                   && (let rec eq i = i >= Array.length c || (b.(o' + i) = c.(i) && eq (i + 1)) in eq 0)) in
                 Printf.eprintf "wasm prof: definitions start at %d (assumed %d), the last one %s\n%!" o pre (if ok then "in place" else "MOVED: names are unreliable"); o
             | None -> Printf.eprintf "wasm prof: definitions not found in the step: names are unreliable\n%!"; pre) in
      let slots = (0, 0) :: List.init nd (fun d -> (pre + la.(d), 1 + d))
                  @ [ (pre + all_defs, 1 + nd); (pre + all_defs + main_len, 2 + nd) ] in
      let names = Array.init (nd + 3) (fun s ->
        if s = 0 then "step prologue" else if s = nd + 1 then "step main" else if s = nd + 2 then "step epilogue"
        else Printf.sprintf "step def %d: %s" (s - 1) (ge_str 4 (List.nth defs (s - 1)))) in
      Some (slots, names)

(* OL_WASM_VARIANT=p: [m'] (the module [m] compiled at [lib], with the other
   variants applied) with [count_instrs]' counters, the slots laid out from
   [k]'s step as compiled; [carried_prof] then prints them at exit, the
   primitive instances named from [logged] (those asked of [lib]) *)
let prof_instrument ?(lib = blib) (logged : (C.prim * C.gty list) list) (m : C.wmodule) (m' : C.wmodule)
    (k : C.gcodec) ins sts : C.wmodule =
  let body = (List.nth m.C.wm_funcs (List.length m.C.wm_funcs - 2)).C.fn_body in
  match step_layout ~lib ~body k ins sts with
  | None -> prerr_endline "wasm prof: no step layout"; m'
  | Some (slots, names) ->
      (* OL_WASM_PROF_DEFS=i,j,..: these definitions in full *)
      Option.iter (fun l -> List.iter (fun d -> match int_of_string_opt d with
        | Some d when d < List.length k.C.gk_step.C.gp_defs ->
            Printf.eprintf "wasm def %d: %s\n%!" d (ge_str 60 (List.nth k.C.gk_step.C.gp_defs d))
        | _ -> ()) (String.split_on_char ',' l)) (Sys.getenv_opt "OL_WASM_PROF_DEFS");
      let n = List.length m.C.wm_funcs in
      let step_ix = n - 2 in
      carried_prof := (fun i ->
        let nslots = n + Array.length names in
        (* the memory the run left (before the counters are read out past it) *)
        Printf.eprintf "wasm prof: the memory at exit: %d bytes\n" (Wasmrt.mem_size i);
        let q = variant 'q' in
        match read_counters i "prof_counts" (if q then 3 * nslots + 1 else nslots) with
        | None -> prerr_endline "wasm prof: no counters"
        | Some b ->
            let get s = Int64.to_int (String.get_int64_le b (8 * s)) in
            let total = ref 0 in
            let rows = Hashtbl.create 64 and by = Hashtbl.create 64 and incl = Hashtbl.create 64 in
            let put h name c = Hashtbl.replace h name (c + Option.value ~default:0 (Hashtbl.find_opt h name)) in
            let add name c = total := !total + c; put rows name c in
            List.iteri (fun fk (f : C.func) ->
              let c = get fk in
              let cs = if q then get (nslots + fk) else 0 in
              if c > 0 || cs > 0 then
                let name =
                  if fk = 0 then "alloc" else if fk = step_ix then "step (outside the slots)"
                  else if fk = n - 1 then "dump" else if fk = n - 3 then "load" else if fk = n - 4 then "clear" else if fk = n - 5 then "reset"
                  else match List.find_opt (fun (pr, ats) -> match lib.C.pl_inst pr ats with Some (_, g) -> g = f | None -> false) logged with
                    | Some (pr, ats) -> "prim " ^ prim_str pr ^ " [" ^ String.concat "; " (List.map gty_str ats) ^ "]"
                    | None -> Printf.sprintf "f%d ?" fk in
                add name c; if cs > 0 then put by name cs) m.C.wm_funcs;
            Array.iteri (fun s nm -> let c = get (n + s) in if c > 0 then add nm c;
              if q then begin
                let cs = get (nslots + n + s) and ci = get (2 * nslots + n + s) in
                if cs > 0 then put by nm cs; if ci > 0 then put incl nm ci end) names;
            let l = List.sort (fun (_, a) (_, b) -> compare b a) (Hashtbl.fold (fun k v a -> (k, v) :: a) rows []) in
            Printf.eprintf "wasm prof (instructions, estimated): %d in all\n" !total;
            List.iter (fun (nm, c) ->
              Printf.eprintf "wasm prof: %6.2f%% %14d  %s\n" (100. *. float c /. float (max 1 !total)) c nm) l;
            List.iter (fun (what, h) ->
              List.iter (fun (nm, c) -> Printf.eprintf "wasm %s: %6.2f%% %14d  %s\n" what (100. *. float c /. float (max 1 !total)) c nm)
                (List.sort (fun (_, a) (_, b) -> compare b a) (Hashtbl.fold (fun k v a -> (k, v) :: a) h [])))
              [ ("strcmp by", by); ("inclusive", incl) ]);
      count_instrs m' step_ix slots (Array.length names)

(* ---- carried state (GirGen.genh): load, step, dump ---- *)

(* OL_WASM_DIAG=1: which of the carried module's functions the compiler
   refuses, the primitives it asked for, and the step's first refused
   definition *)
let diag_carried (k : C.gcodec) ins sts rows : unit =
  let asked = ref [] in
  let lib = { C.pl_funcs = []; C.pl_inst = (fun pr ats ->
    let have = blib.C.pl_inst pr ats <> None in
    if not (List.exists (fun (pr', ats', _) -> pr' = pr && ats' = ats) !asked) then asked := (pr, ats, have) :: !asked;
    match blib.C.pl_inst pr ats with
    | Some _ as r -> r
    | None -> (
        match C.prim_rt pr ats with
        | Some rt -> Some (rt, { C.fn_params = []; C.fn_results = []; C.fn_locals = []; C.fn_body = [] })
        | None -> None)) } in
  let c0 = { C.c_locals = []; C.c_data = []; C.c_insts = [] } in
  let db = Big_int_Z.big_int_of_int 64 in
  let say what r = Printf.eprintf "diag carried: %s: %s
%!" what (if r then "accepted" else "REFUSED") in
  say "step (the bench library, else prim_rt)" (C.cstep0 lib db k.C.gk_step ins sts rows c0 <> None);
  say "step (bench library)" (C.cstep0 blib db k.C.gk_step ins sts rows c0 <> None);
  say "load (bench library)" (C.cload blib db k.C.gk_load sts c0 <> None);
  say "dump (bench library)" (C.cdump blib db k.C.gk_dump sts c0 <> None);
  say "outputs flat" (List.for_all (List.for_all C.flat_col) rows);
  List.iter (fun (pr, ats, have) ->
    Printf.eprintf "diag carried: %s %s [%s]
" (if have then "have" else "MISSING") (prim_str pr) (String.concat "; " (List.map gty_str ats)))
    (List.rev !asked);
  (* every primitive the step names, by name *)
  let names = Hashtbl.create 16 in
  let rec walk (e : C.ge) = match e with
    | C.XPrim (pr, es) -> Hashtbl.replace names (prim_str pr) (); List.iter walk es
    | C.XLet0 (a, b) | C.XGLet (a, b) | C.XCons (a, b) -> walk a; walk b
    | C.XWith (es, b) -> List.iter walk es; walk b
    | C.XIf0 (a, b, c) | C.XCase (a, b, c) | C.XMatchL (a, b, c) | C.XFoldR (a, b, c) -> walk a; walk b; walk c
    | C.XRange (a, b, c, d) | C.XWhile (a, b, c, d) -> walk a; walk b; walk c; walk d
    | C.XTup es -> List.iter walk es
    | C.XProj (_, _, a) | C.XInl a | C.XInr a -> walk a
    | _ -> () in
  List.iter walk k.C.gk_step.C.gp_defs; walk k.C.gk_step.C.gp_main;
  Printf.eprintf "diag carried: the step's primitives: %s
" (String.concat ", " (List.sort compare (Hashtbl.fold (fun n () a -> n :: a) names [])));
  let (gi, _), c1 = C.in_globals 0 ins { C.c_locals = [ C.I32 ]; C.c_data = []; C.c_insts = [] } in
  let (gt, _), c2 = C.tab_globals 0 sts c1 in
  let rec go gs i c = function
    | [] ->
        Printf.eprintf "diag carried: every step definition types; main: %s\n%!"
          (ge_str 6 k.C.gk_step.C.gp_main);
        (match C.cexp0 blib db gs [] k.C.gk_step.C.gp_main c with
         | Some ((C.YT ts, _), _) ->
             let tables = List.filteri (fun i _ -> i >= List.length rows) ts in
             if List.length tables = List.length sts then
               List.iteri (fun i (t, schema) ->
                 Printf.eprintf "diag carried: next table %d: %s; expected %s; schema check %s\n%!"
                   i (gty_str t) (gty_str (C.YA (C.YT (List.map C.ty_gty schema))))
                   (if C.tab_type_ok (t, schema) then "accepted" else "REFUSED"))
                 (List.combine tables sts)
         | _ -> ())
    | d :: r ->
        (match C.cdefs blib db gs [ d ] c with
         | Some ((gs', _), c') -> go gs' (i + 1) c' r
         | None ->
             Printf.eprintf "diag carried: step definition %d refused: %s
%!" i (ge_str 8 d);
             (* the types of the globals it names *)
             let rec globs acc (e : C.ge) = match e with
               | C.XGlob g -> if List.mem g acc then acc else g :: acc
               | C.XLet0 (a, b) | C.XGLet (a, b) -> globs (globs acc a) b
               | C.XWith (es, b) -> globs (List.fold_left globs acc es) b
               | C.XIf0 (a, b, c) | C.XCase (a, b, c) | C.XMatchL (a, b, c) | C.XFoldR (a, b, c) -> globs (globs (globs acc a) b) c
               | C.XRange (a, b, c, d) | C.XWhile (a, b, c, d) -> globs (globs (globs (globs acc a) b) c) d
               | C.XTup es | C.XPrim (_, es) -> List.fold_left globs acc es
               | C.XProj (_, _, a) | C.XInl a | C.XInr a -> globs acc a
               | C.XCons (a, b) -> globs (globs acc a) b
               | _ -> acc in
             (* the smallest refused subexpression (binders typed from what
                they bind, locals numbered 0: typing only) *)
             let cx = { C.c_locals = List.init 64 (fun _ -> C.I32); C.c_data = []; C.c_insts = [] } in
             let ty_in pl gs rs e = match C.cexp0 pl db gs rs e cx with Some ((t, _), _) -> Some t | None -> None in
             let ty = ty_in blib in
             if Sys.getenv_opt "OL_WASM_DIAG_DEEP" <> None then
               Printf.eprintf "diag carried:   the definition: %s
%!" (ge_str 60 d);
             let elem = function C.YL t | C.YV t | C.YA t -> Some t | _ -> None in
             let rec probe ?(ty = ty) gs rs (e : C.ge) : unit =
               let tyf = ty in
               let ty = tyf gs in
               match e with
               | C.XGLet (a, b) when ty rs a <> None && tyf (gs @ [ (Option.get (ty rs a), 0) ]) rs b = None ->
                   (* the bound value is the next global *)
                   probe ~ty:tyf (gs @ [ (Option.get (ty rs a), 0) ]) rs b
               | _ ->
               let kids : ((C.gty * int) list * C.ge) list =
                 match e with
                 | C.XLet0 (a, b) -> (rs, a) :: (match ty rs a with Some t -> [ ((t, 0) :: rs, b) ] | None -> [])
                 | C.XMatchL (l, n, c) ->
                     (rs, l) :: (rs, n) :: (match ty rs l with
                       | Some (C.YL t) -> [ ((t, 0) :: (C.YL t, 0) :: rs, c) ]
                       | Some (C.YV t) -> [ ((t, 0) :: (C.YV t, 0) :: rs, c) ] | _ -> [])
                 | C.XFoldR (l, i, b) ->
                     (rs, l) :: (rs, i) :: (match ty rs l, ty rs i with
                       | Some tl, Some ti -> (match elem tl with Some te -> [ ((te, 0) :: (ti, 0) :: rs, b) ] | None -> []) | _ -> [])
                 | C.XWith (es, b) ->
                     let ts = List.map (ty rs) es in
                     List.map (fun e -> (rs, e)) es
                     @ (if List.for_all Option.is_some ts then [ (List.map (fun t -> (Option.get t, 0)) ts, b) ] else [])
                 | C.XRange (lo, hi, i, b) ->
                     (rs, lo) :: (rs, hi) :: (rs, i)
                     :: (match ty rs i with
                         | Some ti ->
                             (* the accumulator's type: a few rounds of the body from the initial one *)
                             let rec fix n t = if n = 0 then t else
                               match ty ((C.YI, 0) :: (t, 0) :: rs) b with
                               | Some tb when tb <> t -> (match C.join1 t tb with Some t' -> fix (n - 1) t' | None -> t)
                               | _ -> t in
                             [ ((C.YI, 0) :: (fix 4 ti, 0) :: rs, b) ]
                         | None -> [])
                 | C.XIf0 (a, b, c) -> [ (rs, a); (rs, b); (rs, c) ]
                 | C.XTup es | C.XPrim (_, es) -> List.map (fun e -> (rs, e)) es
                 | C.XProj (_, _, a) | C.XInl a | C.XInr a -> [ (rs, a) ]
                 | C.XCons (a, b) -> [ (rs, a); (rs, b) ]
                 | C.XGLet (a, _) -> [ (rs, a) ]
                 | _ -> [] in
               match List.find_opt (fun (rs', k) -> ty rs' k = None) kids with
               | Some (rs', k) -> probe ~ty:tyf gs rs' k
               | None ->
                   Printf.eprintf "diag carried:   smallest refused: %s
" (ge_str 4 e);
                   List.iter (fun (rs', k) ->
                     Printf.eprintf "diag carried:     part %s : %s
" (ge_str 3 k)
                       (match ty rs' k with Some t -> gty_str t | None -> "?")) kids
             in
             probe gs [] d;
             List.iter (fun g -> match List.nth_opt gs g with
               | Some (t, _) -> Printf.eprintf "diag carried:   g%d : %s
" g (gty_str t)
               | None -> Printf.eprintf "diag carried:   g%d : (none)
" g) (List.rev (globs [] d));
             (* past it: with the missing primitives typed by prim_rt the
                definition may type, and the later ones can be diagnosed
                too; if it still does not, what the compiler itself
                refuses in it *)
             (match C.cdefs lib db gs [ d ] c with
              | Some ((gs', _), c') ->
                  Printf.eprintf "diag carried:   (only missing primitives: it types with them typed by prim_rt; continuing)
%!";
                  go gs' (i + 1) c' r
              | None ->
                  Printf.eprintf "diag carried:   refused even with every primitive typed by prim_rt (a construct the compiler refuses):
%!";
                  probe ~ty:(ty_in lib) gs [] d))
  in
  go (gi @ gt) 0 c2 k.C.gk_step.C.gp_defs

(* The carried tables' column types: the state relations', or for
   [GirSkipW.genw]'s code (its cache tables are named by strings of '~',
   [GirSkipW.wnames]) [GirSkipW.genw_sts]. *)
let carried_schemas (p : C.prog) (k : C.gcodec) : C.ty list list option =
  if List.exists (fun (r : C.rel) -> String.length r > 0 && r.[0] = '~') k.C.gk_states then
    (* genw's tables, or [GirDelta.gend]'s (genw's, then each delta state's
       two overlays), or [GirDeltaPage.gendk]'s (gend's, then each page's
       kept base and overlays): the one with a schema per carried table *)
    let n = List.length k.C.gk_states in
    match C.genw_sts p with
    | Some l when List.length l = n -> Some l
    | _ -> (match C.gend_sts p with
            | Some l when List.length l = n -> Some l
            | _ -> (match C.gendk_sts p with Some l when List.length l = n -> Some l | _ -> None))
  else schemas p k.C.gk_states

(* OL_WASM_RECLAIM_DROP=1 (UNPROVED; GirSkipW.genw's code only): when a
   cache table (named by '~') has a column [GirWasmReclaim.add_reclaim]
   does not take (a collect's list column), the reclaim function
   for the schemas with those tables' columns removed, after a prologue
   that does to the carried tables what genw's load does: each such cache
   table emptied (count and capacity 0), and the flags row (the last table:
   one boolean per relation, then whether the cached heads are from a tick)
   set as the load sets it (every relation's flag set, the last bit clear),
   so that the next step runs every stratum, as after the host's dump and
   load. The state tables must all have flat columns.
   Exported as "reclaim_drop", so that the host knows the next step
   recomputes (as after a load). *)
let genw_reclaim_drop (m : C.wmodule) (names : C.rel list) (sts : C.ty list list) : C.wmodule option =
  let word = List.for_all C.flat_col in
  let cache (r : C.rel) = String.length r > 0 && r.[0] = '~' in
  let n = List.length sts in
  if Sys.getenv_opt "OL_WASM_RECLAIM_DROP" <> Some "1" || n = 0 || List.length names <> n then None
  else if not (List.for_all2 (fun r tys -> cache r || word tys) names sts) then None
  else
    let flags = n - 1 in
    let flag_tys = List.nth sts flags in
    if not (cache (List.nth names flags)) || flag_tys = [] || not (List.for_all (fun t -> t = C.TBool) flag_tys) then None
    else
      let sts' = List.map (fun tys -> if word tys then tys else []) sts in
      match C.add_reclaim m sts' with
      | None -> None
      | Some r ->
          let big = Big_int_Z.big_int_of_int in
          let i32 x = C.IConst (C.I32, big x) in
          let hdr j = 8 + 16 * j in (* GirWasm.tab_hdr *)
          let empty = List.concat (List.mapi (fun j tys ->
            if word tys then []
            else [ i32 (hdr j); i32 0; C.IStore (C.I32, None, big 4);
                   i32 (hdr j); i32 0; C.IStore (C.I32, None, big 8) ]) sts) in
          let nf = List.length flag_tys in
          let row = List.concat (List.init nf (fun i ->
            [ i32 (hdr flags); C.ILoad (C.I32, None, Big_int_Z.zero_big_int);
              i32 (if i = nf - 1 then 0 else 1); C.IStore (C.I32, None, big (4 * i)) ])) in
          (* only when the flags table has its row *)
          let set_flags = [ i32 (hdr flags); C.ILoad (C.I32, None, big 4); C.IIf0 (None, row, []) ] in
          let fs = r.C.wm_funcs in
          let nfs = List.length fs in
          let fs' = List.mapi (fun i (f : C.func) ->
            if i = nfs - 1 then { f with C.fn_body = empty @ set_flags @ f.C.fn_body } else f) fs in
          let exports = List.map (fun (nm, d) -> if nm = C.reclaim_name then ("reclaim_drop", d) else (nm, d)) r.C.wm_exports in
          Some { r with C.wm_funcs = fs'; C.wm_exports = exports }

(* The proved compiler adds each new Wasm local at the end of the
   function's list of locals (GirWasm.fresh), so a step function of n
   locals allocates O(n^2) list cells, each list dead at the next local.
   With a small minor heap each copy is promoted before it dies: Friendzi
   under gendo (40,647 locals) took 58 s in the compiler with the default
   minor heap, 23 s with 64 MB. The compile runs with a minor heap of at
   least OL_WASM_COMPILE_MINOR words (default 8M, 64 MB; 0: as it is),
   then the caller's is restored: collection frequency only, nothing the
   compiler computes. *)
let with_compile_gc ?(outline = false) f =
  let words = match Option.bind (Sys.getenv_opt "OL_WASM_COMPILE_MINOR") int_of_string_opt with
    | Some w -> w
    | None -> if outline then 0 else 8 * 1024 * 1024 in
  let before = (Gc.get ()).Gc.minor_heap_size in
  if words <= before then f () else begin
    Gc.set { (Gc.get ()) with Gc.minor_heap_size = words };
    Fun.protect ~finally:(fun () -> Gc.set { (Gc.get ()) with Gc.minor_heap_size = before }) f
  end

let carried_code_refusal = "the Wasm compiler refuses this program's carried-state code"

(* the module of a gcodec's three programs *)
let carried_module ?sts (p : C.prog) (k : C.gcodec) : (string * C.ty list list * C.ty list list * C.ty list list, string) result =
  (* [sts]: the carried tables' columns when the codec has tables the
     program's relations do not tell ([GirDeltaAgg.genda_sts]) *)
  let carried = match sts with Some l -> Some l | None -> carried_schemas p k in
  match schemas p k.C.gk_rels, carried, schemas p k.C.gk_outs with
  | Some ins, Some sts, Some outs -> (
      (* each carried table's added and removed rows: a table with a list
         column is one of genw's cache tables, which add and remove none,
         so its rows are given no columns (the compiler's row results are flat) *)
      let flat_ty (t : C.ty) = match t with C.TInt | C.TBool | C.TStr | C.TUnit -> true | _ -> false in
      let pseudo (r : C.rel) = String.length r > 0 && r.[0] = '~' in
      let rsts = List.map2 (fun r ts -> if pseudo r && not (List.for_all flat_ty ts) then [] else ts) k.C.gk_states sts in
      let rows = outs @ rsts @ rsts in
      if Sys.getenv_opt "OL_WASM_DIAG" = Some "2" then begin
        (* the step program's shape: each definition and the main, shallowly *)
        List.iteri (fun i d -> Printf.eprintf "diag step def %d: %s
" i (ge_str 5 d)) k.C.gk_step.C.gp_defs;
        Printf.eprintf "diag step main: %s
%!" (ge_str 6 k.C.gk_step.C.gp_main)
      end;
      if Sys.getenv_opt "OL_WASM_FUSE_DUMP" <> None then
        List.iteri (fun i d -> Printf.eprintf "fused step def %d: %s\n%!" i (ge_str 40 d)) (fuse_step k).C.gp_defs;
      if Sys.getenv_opt "OL_WASM_FUSE_DIAG" <> None then
        fuse_diag (List.length k.C.gk_rels + List.length k.C.gk_states) k.C.gk_step;
      let logged = ref [] in
      let has_closure = ref false in
      let lib = { blib with C.pl_inst = (fun pr ats ->
        (match pr with C.PClosure _ -> has_closure := true | _ -> ());
        if variant 'p' && not (List.mem (pr, ats) !logged) then logged := (pr, ats) :: !logged;
        blib.C.pl_inst pr ats) } in
      let use_structured = not proved_only && (Wasmio.structured rows || Sys.getenv_opt "OL_WASM_OUTLINE" = Some "1") in
      let use_outline_flat =
        not proved_only && not use_structured && not (variant 'p')
        && Sys.getenv_opt "OL_WASM_LIB" <> Some "mixed"
        && Sys.getenv_opt "OL_WASM_OUTLINE" <> Some "0"
      in
      let compile =
        if use_structured then Structured_codegen.carried
        else if use_outline_flat then
          (fun lib st ld dm ins sts rows ->
             Structured_codegen.carried_flat ~keep_view lib st ld dm ins sts (if keep_view then rsts else sts) rows)
        else if keep_view then (fun lib st ld dm ins sts rows -> C.compile_carried_v lib st ld dm ins sts rsts rows)
        else C.compile_carried in
      match with_compile_gc ~outline:(use_structured || use_outline_flat) (fun () ->
              compile lib (fuse_step k) k.C.gk_load k.C.gk_dump ins sts rows) with
      | None ->
          (* the step as compiled: fused when OL_WASM_FUSE asks for it *)
          let fk = { k with C.gk_step = fuse_step k } in
          if Sys.getenv_opt "OL_WASM_DIAG" = Some "1" then
            diag_carried fk ins sts rows;
          let missing = ref [] in
          let probe = { C.pl_funcs = []; C.pl_inst = (fun pr ats ->
            match blib.C.pl_inst pr ats with
            | Some _ as r -> r
            | None ->
                let m = Printf.sprintf "%s [%s]" (prim_str pr) (String.concat "; " (List.map gty_str ats)) in
                if not (List.mem m !missing) then missing := m :: !missing;
                match C.prim_rt pr ats with
                | Some rt -> Some (rt, { C.fn_params = []; C.fn_results = []; C.fn_locals = []; C.fn_body = [] })
                | None -> None) } in
          let c0 = { C.c_locals = []; C.c_data = []; C.c_insts = [] } in
          let db = Big_int_Z.big_int_of_int 64 in
          ignore (C.cstep0 probe db fk.C.gk_step ins sts rows c0);
          let detail =
            if !missing <> [] then
              let shown = List.filteri (fun i _ -> i < 3) (List.rev !missing) in
              let more = List.length !missing - List.length shown in
              Printf.sprintf " (missing primitive%s: %s%s)"
                (if List.length !missing = 1 then "" else "s")
                (String.concat ", " shown)
                (if more > 0 then Printf.sprintf " +%d more" more else "")
            else if not (List.for_all (List.for_all C.flat_col) rows) then
              " (non-flat output or state columns)"
            else ""
          in
          Error (carried_code_refusal ^ detail)
      | Some m -> (
          let m' = variants m in
          let m' =
            if not (variant 'p') then m'
            else
              (* The module above contains the fused step, so profiling slot
                 boundaries must be computed from that same program. *)
              prof_instrument !logged m m' { k with C.gk_step =
                fuse_step k } ins sts
          in
          (* global 1 (the carried region's top) exported as "ctop", so the
             host reads it instead of calling [reset] (the reclaim check,
             the step's base). An export changes no code: the module
             computes the same. Host-side until compile_carried exports it
             itself (proposed to the compiler piece). *)
          (* the in-module reclaim (unless OL_WASM_RECLAIM_MODE=host)
             ([GirWasmReclaim.add_reclaim]: carried schemas of flat columns,
             strings included, proved: GirWasmReclaimSound).
             OL_WASM_RECLAIM_DROP=1 (UNPROVED, genw's code only): when only
             cache tables (named by '~') have other columns, the reclaim
             first does what a load does to them (genw_reclaim_drop), so
             that [add_reclaim] accepts the rest *)
          let m' =
            if module_reclaim && not (not proved_only && (Wasmio.structured rows || Sys.getenv_opt "OL_WASM_OUTLINE" = Some "1"))
            then (match C.add_reclaim m' sts with
                  | Some r -> r
                  | None -> (match genw_reclaim_drop m' k.C.gk_states sts with Some r -> r | None -> m'))
            else m' in
          let m' = { m' with C.wm_exports = m'.C.wm_exports @ [ ("ctop", C.EGlobal 1) ] } in
          let m' = if not (reach_cache && !has_closure) then m' else begin
            (* global 2 (Reachcache's code reads it): appended here, or the
               place [add_counters] kept for it before its counters *)
            let gs = m'.C.wm_globals in
            assert (List.length gs = 2 || (List.length gs > 2 && (List.nth gs 2).C.gl_type = C.I32));
            { m' with C.wm_globals = (if List.length gs = 2 then gs @
                [{ C.gl_type = C.I32; C.gl_mut = true; C.gl_init = Big_int_Z.zero_big_int }] else gs);
              C.wm_exports = m'.C.wm_exports @ [("reach_cache", C.EGlobal 2)] }
          end in
          let m' =
            if not proved_only && not (variant 'p')
               && not use_structured && not use_outline_flat
               && Sys.getenv_opt "OL_WASM_LIB" <> Some "mixed"
               && Sys.getenv_opt "OL_WASM_COMPACT" <> Some "0"
            then { m' with C.wm_funcs = List.map Local_alloc.compact m'.C.wm_funcs }
            else m' in
          match C.encode0 m' with
          | Some bytes ->
              let b = string_of_chars bytes in
              (* OL_WASM_SAVE=FILE: the carried module's bytes, for wasm-tools *)
              (match Sys.getenv_opt "OL_WASM_SAVE" with
               | Some f -> let oc = open_out_bin f in output_string oc b; close_out oc
               | None -> ());
              Ok (b, ins, sts, rows)
          | None -> Error "the encoder refuses the module"))
  | _ -> Error "a relation without declared columns"

(* reclaims of the carried region (dump + clear + load), and their time *)
let reclaims = ref 0

(* steps that trapped (a bail: the tables are undefined until the next load) *)
let traps = ref 0

(* of those, with OL_WASM_FAULT=after_insert, steps whose tables had grown
   (an in-place insertion) when they trapped or were failed *)
let traps_after_insert = ref 0
let t_reclaim = ref 0.

(* of those, done by the module's own reclaim (the default), and the
   module's calls that left the region as large or larger (returned 0: the
   tables are kept as they are, #149) *)
let module_reclaims = ref 0
let module_reclaim_fallbacks = ref 0
(* reclaims skipped because the room could not be reserved *)
let reclaims_no_room = ref 0

(* Loads that made a new instance (#149: [instantiate_carried]), and their
   time (dropping the old one, collecting it, instantiating the module) *)
let fresh_instances = ref 0
let t_fresh = ref 0.
(* of those, the ones that collected the dropped instances, and their time *)
let fresh_gcs = ref 0 and t_fresh_gc = ref 0.

(* the in-module reclaims' time: the host's room computation, then the call *)
let t_reclaim_room = ref 0. and t_reclaim_call = ref 0.

(* Registers the load, step and dump of [k] (Gir_hook.Load/Step/Dump). The
   tables live in the instance; the host holds one marker per table, fresh
   at every load. A step or dump runs only when it is handed the markers of
   the last load (the tables it holds are those the instance holds); any
   other tables, and every call after a trapped step (tables undefined) until
   the next load, give None: a bail, and the server reloads (GirServer's
   [owns]/reload path), after a trap into a new instance ([instantiate_carried],
   #149). TRUSTED (docs/archive/research/wasm_backend.md): with the
   module computing genh's programs on the tables in place, this is the
   in-place code's contract (a load's tables are the state's, a step changes
   them as genh's step does). On the skip path's proved module, what the
   host does around the calls (clear, the images written, load, reset, the
   reclaims, the reloads) is proved (theories/GirWasmHostGlue.v); the
   markers stay trusted: they are how the extracted ir_step's tables are
   the instance's state. *)
type carried = {
  load : C.value list list list -> Obj.t list option;
  step : C.value list list list -> Obj.t list -> (C.value list list list * Obj.t list) option;
  dump : Obj.t list -> C.value list list list option;
  memory : unit -> int;
  bloated : unit -> bool;
  release : unit -> unit;
}

(* The proved profile's module bytes, from the extracted entry point's
   result itself: [GirWasmEndToEndReclaim.with_reclaim]'s module (the
   reclaim function appended, unless OL_WASM_RECLAIM_MODE=host), with the
   "ctop" export (global 1) added: [GirWasmExport.add_export m ("ctop",
   EGlobal 1)], whose instantiation and invocations are [m]'s
   ([instantiate_add_export], [invoke_add_export]). The skip path's proved
   module ([prepare_skip]) is built the same way: GirWasmOrdHost.skip_host
   names it, and its run theorems are about it. *)
let theorem_module (w : C.wasm_program) : (string * C.ty list list * C.ty list list * C.ty list list, string) result =
  let m = w.C.wp_module in
  (* the skip path's measurement variants (OL_WASM_VARIANT c and p, never
     under the proved profile, [theorem_profile]): counters added to the
     composition's module, which compute nothing else (#286: globals) *)
  let m = if not (variant 'c' || variant 'p') then m else
    let m' = if variant 'c' then count_calls m else m in
    if not (variant 'p') then m' else begin
      let logged = ref [] in
      let lib = { C.proved_lib_st with C.pl_inst = (fun pr ats ->
        if not (List.mem (pr, ats) !logged) then logged := (pr, ats) :: !logged;
        C.proved_lib_st.C.pl_inst pr ats) } in
      let g = w.C.wp_code in
      (* the instances asked for, by compiling the step again (the same module) *)
      ignore (C.compile_carried_v lib g.C.gk_step g.C.gk_load g.C.gk_dump w.C.wp_ins w.C.wp_sts w.C.wp_sts
                (w.C.wp_outs @ w.C.wp_sts @ w.C.wp_sts));
      prof_instrument ~lib:C.proved_lib_st !logged m m' g w.C.wp_ins w.C.wp_sts
    end in
  (* the in-module reclaim: [GirWasmReclaim.add_reclaim]'s module
     (the reclaim function appended; every other function's invocations
     unchanged, GirWasmReclaimFuncs) *)
  let m = if module_reclaim then (match C.add_reclaim m w.C.wp_sts with Some r -> r | None -> m) else m in
  let m' = { m with C.wm_exports = m.C.wm_exports @ [ ("ctop", C.EGlobal 1) ] } in
  match C.encode0 m' with
  | Some bytes ->
      let b = string_of_chars bytes in
      (* OL_WASM_SAVE=FILE: the module's bytes, as [carried_module] saves them *)
      (match Sys.getenv_opt "OL_WASM_SAVE" with
       | Some f -> let oc = open_out_bin f in output_string oc b; close_out oc
       | None -> ());
      Ok (b, w.C.wp_ins, w.C.wp_sts, w.C.wp_outs @ w.C.wp_sts @ w.C.wp_sts)
  | None -> Error "the encoder refuses the module"

(* what names this build of the compiler in a cache key ([Sys_error]: nothing does) *)
let executable = ref (fun () -> Digest.file Sys.executable_name)

let compile_carried ?cache_dir ?theorem ?sts p k =
  (* Cache directories are operator-owned admission artifacts, never uploads.
     Both stages survive instance/process teardown: emitted Wasm and Cranelift. *)
  let cache_dir = match cache_dir with Some _ -> cache_dir | None -> Sys.getenv_opt "OL_WASM_CACHE" in
  let generated () = match theorem with Some w -> theorem_module w | None -> carried_module ?sts p k in
  let cached_module = match cache_dir with
    | None -> generated ()
    | Some dir ->
        (* Everything that can change the emitted module is in the key: the
           executable, wasmtime, the program, and every OL_WASM_* variable
           set (they select libraries, rewrites and experiments, some of
           them unsound by their own description; a module built under one
           setting is never served under another). The cache's own location
           and the instance limits do not change the module. *)
        let options =
          Array.to_list (Unix.environment ())
          |> List.filter (fun kv ->
                 String.length kv >= 8 && String.sub kv 0 8 = "OL_WASM_"
                 && not (List.exists (fun n -> String.length kv > String.length n && String.sub kv 0 (String.length n + 1) = n ^ "=")
                           ["OL_WASM_CACHE"; "OL_WASM_CACHE_SHARED"; "OL_WASM_MAX_MEMORY"; "OL_WASM_TIMEOUT_MS"; "OL_WASM_FAULT_TICKER"]))
          |> List.sort compare in
        let sha s = Digestif.SHA256.(to_hex (digest_string s)) in
        (* no key (the executable cannot be read): no cache *)
        let name = match !executable () with
          | exe -> Some (sha (Marshal.to_string (exe, Wasmrt.version, options, p, k, theorem <> None) []) ^ ".wasm-cd")
          | exception Sys_error _ -> None in
        (* The emitted module and its schemas, in the proved codec (Cdio:
           Codec.cd_roundtrip, Codec.schemas_cd), inside Wasmrt.Cache's
           checked file: a directory and file only this user (or root) can
           write, read whole, SHA-256 verified. A file that is damaged or
           does not decode is removed and the module emitted again. *)
        let to_cd (bytes, ins, sts, rows) =
          Cdio.node 0 [Cdio.str bytes; C.schemas_to_cd ins; C.schemas_to_cd sts; C.schemas_to_cd rows] in
        let of_cd t = Cdio.(match get_node 0 t with
          | [bytes; ins; sts; rows] ->
              let schemas = proved "column types" C.schemas_of_cd in
              (get_str bytes, schemas ins, schemas sts, schemas rows)
          | _ -> bad "a cached module has four parts") in
        let hit = Option.bind name (fun name ->
          match Wasmrt.Cache.read ~limit:(64 * 1024 * 1024) dir name with
          | None -> None
          | Some payload -> (
              match Option.map of_cd (Cdio.of_string payload) with
              | Some value -> Some value
              | None | exception Cdio.Bad _ ->
                  (try Sys.remove (Filename.concat dir name) with Sys_error _ -> ()); None)) in
        (match hit with
         | Some value -> Printf.printf "Wasm cache: emitted module hit\n%!"; Ok value
         | None -> (match generated () with Error e -> Error e | Ok value ->
             Option.iter (fun name -> ignore (Wasmrt.Cache.write dir name (Cdio.to_string (to_cd value)))) name;
             Ok value))
  in
  let* bytes, ins, sts, rows = cached_module in
  (* Native compilation allocates outside the OCaml heap and cannot trigger
     its collector. Release dead instruction/encoding trees before Cranelift
     runs, and again after Cranelift returns so Wasm startup RSS stays low. *)
  Gc.compact ();
  let* m = Wasmrt.compile ?cache_dir bytes in
  Gc.compact ();
  Ok (m, ins, sts, rows)

(* for the experiment's bench driver (runtime/olrwasm): the keyed-evaluation
   analysis, and reads and writes of the last carried instance's memory *)
module Delta_plan = Delta_plan
let narrow_defs defs = List.map (Structured_codegen.map_ge Structured_codegen.narrow_range) defs
let debug_poke : (int -> string -> bool) ref = ref (fun _ _ -> false)
let debug_peek : (int -> int -> string option) ref = ref (fun _ _ -> None)
(* [max_memory]: the sandbox ceiling for this instance, at most the 128 MiB
   host cap. An admitted budget may lower it; nothing raises it. *)
let sandbox_memory_cap = 128 * 1024 * 1024
(* What the host reads of one sandboxed step's rows (Wasmio's [budget]): the
   call itself is stopped after 100 ms, but the rows it leaves are decoded and
   checked by the host, whose work no deadline covers. A response is at most
   4 MiB and state is under its quota, so an honest step is far below this;
   past it the step fails like one that ran out of memory. *)
let sandbox_rows_budget = 16 * 1024 * 1024
(* [proved]: the module is a proved composition's (the proved profile's, or
   the skip path's, [prepare_skip]): laid out by the proved compiler, not
   [Structured_codegen], and fed only what the proved codec encodes (a
   relation with a non-flat column only empty, else the step bails) *)
let instantiate_one ?(sandbox = false) ?(fault = false) ?(max_memory = sandbox_memory_cap) ?(proved = proved_only) (m, ins, sts, rows) =
  let max_memory = max 65536 (min max_memory sandbox_memory_cap) in
  let structured = not proved && (Wasmio.structured rows || Sys.getenv_opt "OL_WASM_OUTLINE" = Some "1") in
  let* i = if sandbox then Wasmrt.instantiate ~max_memory ~timeout_ms:100 m else Wasmrt.instantiate m in
  if not sandbox && Sys.getenv_opt "OL_WASM_DEBUG_MEM" = Some "1" then begin
    debug_poke := (fun at bytes -> Wasmrt.write i at bytes);
    debug_peek := (fun at len -> Wasmrt.read i at len)
  end;
  let* reset = Wasmrt.func i "reset" ":i" in
  let* clear = Wasmrt.func i "clear" ":i" in
  let* load = Wasmrt.func i "load" "i:i" in
  let* step = Wasmrt.func i "step" "i:i" in
  let* dump = Wasmrt.func i "dump" ":i" in
  (* the in-module reclaim, when the module has one (unless OL_WASM_RECLAIM_MODE=host) *)
  let reclaim_fn = if not module_reclaim then None else
    match Wasmrt.func i "reclaim" ":i" with
    | Ok f -> Some (f, false)
    | Error _ -> (match Wasmrt.func i "reclaim_drop" ":i" with Ok f -> Some (f, true) | Error _ -> None) in
  (* each carried table's row size and the offsets of its strings' length
     words, when the reclaim moves its rows (flat columns only): copy 1
     moves every table's capacity and every string of its rows *)
  let reclaim_rows = List.map (fun tys ->
    if List.for_all C.flat_col tys then
      Some (Big_int_Z.int_of_big_int (C.msize (C.YT (List.map C.ty_gty tys))),
            Array.of_list (List.map (fun o -> Big_int_Z.int_of_big_int o + 4) (C.str_offs tys)))
    else None) sts in
  let* hp = Wasmrt.global i "hp" in
  let* ctop = Wasmrt.global i "ctop" in
  (* The optional export exists only when the module actually contains a
     cached closure. Other programs incur no cache storage reservation. *)
  let cache_global = if reach_cache then
      (match Wasmrt.global i "reach_cache" with Ok g -> Some g | Error _ -> None)
    else None in
  let flat_ty (t : C.ty) = match t with C.TInt | C.TBool | C.TStr | C.TUnit -> true | _ -> false in
  let enc_ins = ins in
  (* the codec's layouts, once *)
  let c_ins = Wasmio.prepare enc_ins and c_sts = Wasmio.prepare sts and c_rows = Wasmio.prepare rows in
  (* a relation with a column the codec cannot carry may be passed only
     empty; when every input relation is flat there is nothing to check *)
  let all_flat = List.for_all (List.for_all flat_ty) ins in
  let nonflat = List.map (fun ts -> not (List.for_all flat_ty ts)) ins in
  let passable facts = not proved || all_flat || List.for_all2 (fun nf rows -> not nf || rows = []) nonflat facts in
  (* global 1 as the last step left it (read once, after the step, by the
     reclaim check, and used as the next step's base); -1: read it again
     (after a load, a reclaim, a trap) *)
  let next_base = ref (-1) in
  let valid = ref false in
  (* whether every call into the instance since it was made returned
     normally and was one GirWasmHostGlue models (glue_life: clear, the
     image, load, reset; ticks with their inputs at or above global 1;
     reclaims; resets), so that it holds a state or may be loaded
     (glue_clear); false after anything else (a trap, a failed load or
     write, rows that did not decode, a step failed by OL_WASM_FAULT, a
     dump): [instantiate_carried] then loads into a new instance *)
  let loadable = ref true in
  let marks = ref [] in
  let current (tabs : Obj.t list) =
    !valid && (tabs == !marks || (List.compare_lengths tabs !marks = 0 && List.for_all2 ( == ) tabs !marks)) in
  (* the memory view, taken again only after the memory grew or moved;
     [view_valid] tracks whether any call that can grow memory has run since
     the last verified view, avoiding redundant C [view_ok] calls per step *)
  let vw = ref (Wasmrt.view i) in
  let view_valid = ref true in
  let mem () =
    if !view_valid then !vw
    else begin
      if not (Wasmrt.view_ok i !vw) then vw := Wasmrt.view i;
      view_valid := true;
      !vw
    end in
  let step_out = [| 0; 0 |] in
  let cache_totals = Array.make 3 0 in
  let cache_counts () =
    let counts = Array.copy cache_totals in
    (match cache_global with
     | Some g ->
         let at = Wasmrt.global_get i g in
         if at > 0 then (match Wasmrt.read i at 12 with
           | Some s -> for k = 0 to 2 do
               counts.(k) <- counts.(k) + (Int32.to_int (String.get_int32_le s (4*k)) land 0xffffffff)
             done
           | None -> ())
     | None -> ());
    counts.(0), counts.(1), counts.(2)
  in
  if reach_cache then reach_cache_stats := cache_counts;
  let cache_clear () = match cache_global with
    | None -> ()
    | Some g ->
        let h, m, c = cache_counts () in
        cache_totals.(0) <- h; cache_totals.(1) <- m; cache_totals.(2) <- c;
        ignore (Wasmrt.global_set i g 0)
  in
  (* Reserve below the carried top, outside every future input/scratch
     arena. A dump/clear/load reclaims this region and starts a cold cache.
     If the reservation cannot fit, BFS still runs with caching disabled. *)
  let cache_reserve top = match cache_global with
    | None -> true
    | Some g ->
        let at = (top + 7) land (-8) in
        let finish = at + Reachcache.bytes in
        if finish > 0xffffffff || not (Wasmrt.mem_reserve i finish) then true
        else Wasmrt.write i at (String.make 64 '\000') &&
             Wasmrt.global_set i hp finish && Wasmrt.global_set i ctop finish &&
             Wasmrt.global_set i g at
  in
  (* in place, through the codec (the view, layouts prepared once). The
     lifetime rule: the rows a call leaves in memory (its header and
     everything it points to) are read right after that call returns and
     before any other call into the instance, which may overwrite the arena
     or grow (move) the memory; decoding copies every string, so nothing
     returned refers to the memory afterwards. *)
  let rows_budget = if sandbox then Some sandbox_rows_budget else None in
  let decode (c : Wasmio.codec) h = Wasmio.decode c (mem ()) (h land 0xffffffff) in
  (* a step's row results: a long string whose bytes are those of the
     previous step's (the same page asked for again) is returned as that
     same string, not copied again (Wasmio.decode_reusing).
     OL_WASM_OUT_REUSE=0: every string copied, as before (A/B). Not on a
     proved composition's module ([proved]: OL_WASM_LIB=proved or
     proved_ins, and the skip path's proved module, #149): its host
     decoding stays the plain one docs/internals.md lists as trusted. On
     feed (the proved skip path), N=1000, the reuse measured no gain
     (median same-launch ratios 0.99 feed-read, 1.04 feed-change); on blog
     (not on the proved path) about 5%, inside the noise (0.95, 0.94;
     docs/archive/research/wasm_backend.md, #149). OL_WASM_OUT_REUSE=1: the
     reuse on the skip path's proved module too (A/B). *)
  let out_reuse = match Sys.getenv_opt "OL_WASM_OUT_REUSE" with
    | Some "0" -> None
    | Some "1" when not proved_only -> Some (Wasmio.reuse ())
    | _ -> if proved then None else Some (Wasmio.reuse ()) in
  let decode_rows h = match out_reuse with
    | Some r -> Wasmio.decode_reusing ?budget:rows_budget r c_rows (mem ()) (h land 0xffffffff)
    | None -> Wasmio.decode ?budget:rows_budget c_rows (mem ()) (h land 0xffffffff) in
  (* the image of [facts] at [base + gap], written straight into the
     memory: its size first, then the arena top (global 0, "hp", from
     [base], the arena's bottom after reset) raised past the gap and the
     image, the memory grown to hold it (what [alloc (gap + len)] does,
     without the call), then the image; the address it was written at *)
  let write_in_raw ?(gap = 0) base (c : Wasmio.codec) facts =
    let at = base + gap in
    (* in one pass when the memory already has room (the usual case after
       the first steps), else sized, the memory grown, then written *)
    let len =
      match Wasmio.write_view c (mem ()) at facts with
      | -2 ->
          let len = Wasmio.image_size c facts in
          if len >= 0 && Wasmrt.mem_reserve i (at + len) then begin
            view_valid := false;
            if Wasmio.write_image c (mem ()) at len facts then len else -1
          end else -1
      | len -> len in
    if len >= 0 && at + len <= 0xffffffff then len else -1
  in
  let write_in ?(gap = 0) base (c : Wasmio.codec) facts =
    let at = base + gap in
    let len = write_in_raw ~gap base c facts in
    if len >= 0 && Wasmrt.global_set i hp (at + len) then Some at else None
  in
  (* the gap the step's inputs leave above global 1, where the step moves
     new row buffers and the strings of new rows (GirWasm.move_tab,
     keep_str); when they need more, the step keeps the whole arena *)
  let fixed_gap = match Option.bind (Sys.getenv_opt "OL_WASM_GAP") int_of_string_opt with Some g when g >= 0 -> Some g | _ -> None in
  (* reclaim: the carried region (from the static data's end to global 1)
     only grows, by kept strings and by tables that moved or were
     replaced; when it passes the threshold after a step, the tables are
     dumped, cleared and loaded again (the same state, so the same
     markers). Threshold: OL_WASM_RECLAIM bytes, else twice the region
     after the last load, at least 4 MiB. Structured steps retain their
     scratch arena too, so allow four times the live image to amortize
     copying it instead of reclaiming on nearly every large-state tick. *)
  let fixed_threshold = Option.bind (Sys.getenv_opt "OL_WASM_RECLAIM") int_of_string_opt in
  let bottom = ref 0 and live = ref 0 in
  let threshold () = match fixed_threshold with Some t -> t
    | None -> max (4 lsl 20) ((if structured then 4 else 2) * !live) in
  let prof = Sys.getenv_opt "OL_WASM_PROF" = Some "1" in
  let t_step = ref 0. and n_step = ref 0 in
  if prof && reach_cache then at_exit (fun () ->
    let h, m, c = cache_counts () in
    Printf.eprintf "wasm reach cache: hits=%d misses=%d graph_changes=%d\n" h m c);
  if prof then at_exit (fun () ->
    Printf.eprintf "wasm prof (carried): %d steps, step %.1f us (per step, module only), %d reclaims (%.1f us each; %d in the module, %d of its calls shrank nothing (tables kept), %d skipped for room; in the module %.1f us room, %.1f us call each); %d loads into a new instance (%.1f us each; %d collections, %.1f us each)\n"
      !n_step (!t_step /. float !n_step *. 1e6) !reclaims (!t_reclaim /. float (max 1 !reclaims) *. 1e6)
      !module_reclaims !module_reclaim_fallbacks !reclaims_no_room
      (!t_reclaim_room /. float (max 1 !module_reclaims) *. 1e6) (!t_reclaim_call /. float (max 1 !module_reclaims) *. 1e6)
      !fresh_instances (!t_fresh /. float (max 1 !fresh_instances) *. 1e6) !fresh_gcs (!t_fresh_gc /. float (max 1 !fresh_gcs) *. 1e6));
  let tick_only = Sys.getenv_opt "OL_WASM_TICK_ONLY" = Some "1" in
  let fault = fault || Sys.getenv_opt "OL_WASM_FAULT" = Some "after_insert" and fault_n = ref 0 in
  if variant 'p' then at_exit (fun () -> !carried_prof i);
  let last_rows = ref None in
  (* clear, then the tables built from [facts]; the carried region's size
     after it is the live size *)
  (* set by a load: the next step runs every stratum of genw's code (its
     caches are not from a tick) and may keep its whole arena (a cache table
     with a list column); that step's carried size becomes the live size,
     instead of reclaiming at once and loading again *)
  let fresh_load = ref false in
  (* GirWasmHostGlue.glue_load: "clear" (on an instance that holds a state
     or is fresh: glue_clear), the image at its result (host_put), "load",
     "reset" (glue_reset); any failure ends the instance's life *)
  let load_facts facts =
    cache_clear ();
    view_valid := false;
    let ok = match Wasmrt.call_u32 clear [||] with
      | Some base -> (
          match write_in base c_sts facts with
          | Some at when Wasmrt.call load [| at |] <> None -> (
              match Wasmrt.call_u32 reset [||] with
              | Some top -> bottom := base; live := top - base; next_base := -1; fresh_load := true; view_valid := false; cache_reserve top
              | None -> false)
          | _ -> false)
      | None -> false in
    if not ok then loadable := false;
    ok
  in
  (* after a step: when the carried region passed the threshold, the same
     tables again from their dump, compact; any failure leaves no valid
     tables (the next tick reloads) *)
  let maybe_reclaim ?top () =
    (* the carried region's top, read from step_fast or the global *)
    next_base := -1;
    let cur_top = match top with Some t -> t | None -> Wasmrt.global_get i ctop in
    match cur_top with
    | -1 -> valid := false; loadable := false
    | top when !fresh_load && skip_on ->
        fresh_load := false; live := max !live (top - !bottom); next_base := top
    | top when top - !bottom > threshold () ->
        view_valid := false;
        let t0 = Unix.gettimeofday () in
        (* in the module: the arena from the carried top up to [top + room]
           is copy 1's destination (global 0, the memory grown to hold it:
           GirWasmHostGlue.host_put of the empty image); a positive result
           is the new carried top, 0 that the tables stayed valid but the
           region did not shrink (copy 2 did not fit, or copy 1 ran out of
           room). Either way the instance holds the same state
           (GirWasmOrdHost.host_reclaim, any normal return; glue_run's
           reclaim, at any threshold), so nothing is dumped or loaded: the
           new top is read from global 1 (the result is not proved to be
           it) and becomes the live size, so the next attempt waits for
           the region to double. When the room cannot be reserved, nothing
           is called and the tables stay as they are. A trap leaves no
           valid tables. The dump and load below run only for a module
           without an in-module reclaim (OL_WASM_RECLAIM_MODE=host, the
           reach cache, a schema [add_reclaim] refuses): no theorem covers
           that path. *)
        let in_module = match reclaim_fn with
          | None -> `Fallback
          | Some (f, _) ->
              (* what copy 1 moves: each table's capacity, read from its
                 header, and the bytes of every string of its rows (each
                 string is copied, a shared one once per row), summed in
                 place over its row buffer ([Wasmrt.mem_sum32]: copying the
                 rows out cost about as much as the reclaim); a table the
                 drop variant empties moves nothing. Too little room only
                 makes copy 1 stop and the function return 0. *)
              let big = max_int / 4 in
              let add a b = if a < 0 || b < 0 || a >= big || b >= big then big else a + b in
              let u32 s o = Int32.to_int (String.get_int32_le s o) land 0xffffffff in
              let need = List.fold_left (fun (acc, j) sz ->
                (match sz with
                 | None -> acc
                 | Some (rs, offs) -> (match Wasmrt.read i (8 + 16 * j) 12 with
                     | None -> big
                     | Some h ->
                         let buf = u32 h 0 and cnt = u32 h 4 and cap = u32 h 8 in
                         let strs = Wasmrt.mem_sum32 i buf cnt rs offs in
                         add acc (add (rs * cap) strs))), j + 1) (0, 0) reclaim_rows |> fst in
              let room = 65536 + min need (max_int / 4) in
              let ok_room = top + room < 0xffffffff && Wasmrt.mem_reserve i (top + room) && Wasmrt.global_set i hp (top + room) in
              let t1 = Unix.gettimeofday () in
              t_reclaim_room := !t_reclaim_room +. (t1 -. t0);
              if not ok_room then `No_room
              else
                let r = Wasmrt.call f [||] in
                t_reclaim_call := !t_reclaim_call +. (Unix.gettimeofday () -. t1);
                match r with
                | None -> `Trap
                | Some r -> `Returned (r land 0xffffffff <> 0) in
        let ok = match in_module with
          | `Returned shrank -> (
              if shrank then incr module_reclaims else incr module_reclaim_fallbacks;
              match Wasmrt.global_get i ctop with
              | -1 -> loadable := false; false
              | t ->
                  live := t - !bottom; next_base := t;
                  (* a reclaim that emptied genw's caches: the next step runs
                     every stratum, as after a load *)
                  (match reclaim_fn with Some (_, true) -> fresh_load := true | _ -> ());
                  true)
          | `No_room -> incr reclaims_no_room; live := top - !bottom; next_base := top; true
          | `Trap -> loadable := false; false
          | `Fallback ->
              (* the arena emptied first, as [reset] would *)
              (match Wasmrt.global_get i ctop with -1 -> false | top -> Wasmrt.global_set i hp top) &&
              match Wasmrt.call dump [||] with
              | Some h -> (match decode c_sts h with Some facts -> load_facts facts | None -> false)
              | None -> false
        in
        incr reclaims;
        t_reclaim := !t_reclaim +. (Unix.gettimeofday () -. t0);
        if not ok then (valid := false; loadable := false)
    | top -> next_base := top
  in
  let load_hook x =
    let facts : C.value list list list = Obj.obj x in
    valid := false;
    Obj.repr
      (if load_facts facts then begin
         let ms = List.mapi (fun j _ -> Gir_hook.wrap (Obj.repr (ref j))) sts in
         marks := ms; valid := true; Some ms
       end
       else None) in
  (* OL_WASM_PROF=2: the host boundary of each step, phase by phase:
     the base (global 1), the inputs (size, hp and memory, write in place), the step call, decoding the
     row results, the reclaim check; mean ns per step at exit *)
  let prof2 = Sys.getenv_opt "OL_WASM_PROF" = Some "2" in
  let ph = Array.make 5 0. and ph_n = ref 0 in
  let ph_names = [| "base (ctop)"; "inputs (size, hp, write)"; "step call"; "decode results"; "reclaim check" |] in
  let ph_t () = if prof2 then Unix.gettimeofday () else 0. in
  let ph_add k t0 = if prof2 then ph.(k) <- ph.(k) +. (Unix.gettimeofday () -. t0) in
  (* OL_WASM_FAULT=after_insert (tests): the tables' counts before the step
     (header j at 8 + 16 j, count at +4); every other step that returns
     with a table grown in place is then treated as a trap, as a trap in the
     epilogue (after PInsRows: an allocation past the memory limit, the
     time limit) would be *)
  let counts () = List.mapi (fun j _ -> match Wasmrt.read i (8 + 16 * j + 4) 4 with
    | Some b -> Int32.to_int (String.get_int32_le b 0) | None -> -1) sts in
  let grew c0 = List.exists2 (fun a b -> b > a) c0 (counts ()) in
  if prof2 then at_exit (fun () ->
    let n = float (max 1 !ph_n) in
    Printf.eprintf "wasm boundary (%d steps, mean ns per step):" !ph_n;
    Array.iteri (fun k nm -> Printf.eprintf " %s %.0f;" nm (ph.(k) /. n *. 1e9)) ph_names;
    Printf.eprintf " total outside the step call %.0f\n" ((Array.fold_left (+.) 0. ph -. ph.(2)) /. n *. 1e9));
  (* OL_WASM_PROF=3: the host boundary as a whole, with four clock reads
     per step instead of ten: the hook's time minus the step call's. Each
     of the two outside intervals includes about one clock read; the mean
     cost of a read (measured at exit) is printed and subtracted. *)
  let prof3 = Sys.getenv_opt "OL_WASM_PROF" = Some "3" in
  let p3_all = ref 0. and p3_step = ref 0. and p3_n = ref 0 in
  if prof3 then at_exit (fun () ->
    let reads = 1_000_000 in
    let t0 = Unix.gettimeofday () in
    for _ = 1 to reads do ignore (Sys.opaque_identity (Unix.gettimeofday ())) done;
    let clk = (Unix.gettimeofday () -. t0) /. float reads in
    let n = float (max 1 !p3_n) in
    let outside = (!p3_all -. !p3_step) /. n in
    Printf.eprintf "wasm boundary (%d steps): outside the step call %.0f ns per step (%.0f less two clock reads of %.0f ns); step call %.0f ns\n"
      !p3_n (outside *. 1e9) ((outside -. 2. *. clk) *. 1e9) (clk *. 1e9) (!p3_step /. n *. 1e9));
  (* OL_WASM_PROF=4 (measurement only): every 16th step, right after its
     results are decoded, each host operation of the boundary repeated 200
     times back to back (inputs rewritten with the same bytes at the same
     place, results decoded again, globals read, hp set to its own value),
     so each one's cost is timed without a clock read per operation; mean
     ns per operation at exit *)
  let prof4 = Sys.getenv_opt "OL_WASM_PROF" = Some "4" in
  let mic_names = [| "guard (current tabs, flat inputs)"; "image_size"; "write_image"; "mem () (view_ok)"; "mem_reserve";
                     "global_get"; "global_get + global_set hp"; "decode results"; "empty loop"; "write_view (one pass)" |] in
  let mic = Array.make (Array.length mic_names) 0. and mic_n = ref 0 and mic_k = ref 0 in
  let reps = 200 in
  let micro facts at h =
    incr mic_k;
    if !mic_k = 1 then begin
      let ne l = List.length (List.filter (fun r -> r <> []) l) in
      let rs = match decode c_rows h with Some r -> r | None -> [] in
      Printf.eprintf "wasm boundary shape: %d input relations (%d with facts, %d facts), image %d bytes; %d row results (%d with rows, %d rows)\n%!"
        (List.length facts) (ne facts) (List.fold_left (fun a r -> a + List.length r) 0 facts) (Wasmio.image_size c_ins facts)
        (List.length rs) (ne rs) (List.fold_left (fun a r -> a + List.length r) 0 rs)
    end;
    if !mic_k land 15 = 0 then begin
      incr mic_n;
      let time k f =
        let t0 = Unix.gettimeofday () in
        for _ = 1 to reps do ignore (Sys.opaque_identity (f ())) done;
        mic.(k) <- mic.(k) +. (Unix.gettimeofday () -. t0) /. float reps in
      let len = Wasmio.image_size c_ins facts in
      time 0 (fun () -> !valid && passable facts);
      time 1 (fun () -> Wasmio.image_size c_ins facts);
      time 2 (fun () -> Wasmio.write_image c_ins (mem ()) at len facts);
      time 3 (fun () -> mem ());
      time 4 (fun () -> Wasmrt.mem_reserve i (at + len));
      time 5 (fun () -> Wasmrt.global_get i ctop);
      time 6 (fun () -> Wasmrt.global_set i hp (Wasmrt.global_get i hp));
      time 7 (fun () -> decode c_rows h);
      time 8 (fun () -> ());
      time 9 (fun () -> Wasmio.write_view c_ins (mem ()) at facts)
    end in
  if prof4 then at_exit (fun () ->
    Printf.eprintf "wasm boundary ops (%d samples of %d each, mean ns per op):" !mic_n reps;
    Array.iteri (fun k nm -> Printf.eprintf " %s %.1f;" nm (mic.(k) /. float (max 1 !mic_n) *. 1e9)) mic_names;
    prerr_newline ());
  let step_hook x =
    let (facts, tabs) : C.value list list list * Obj.t list = Obj.obj x in
    Obj.repr
      (if not (current tabs) then None
       else
         (* the arena's bottom: global 1 read, not reset called (write_in
            sets global 0 past the gap and the inputs, which is what reset
            then alloc did) *)
         let t = ph_t () in
         if prof2 then incr ph_n;
         let base = if !next_base >= 0 then !next_base else Wasmrt.global_get i ctop in
         next_base := -1;
         ph_add 0 t;
         if base < 0 || not (passable facts) then None
         else begin
           (* OL_WASM_GAP bytes, else twice the carried region after the
              last load (a step that replaces every table moves about that
              much, with the capacity reserved), at least 64 KiB *)
           (* Structured steps retain the whole arena; they never relocate
              rows into the flat compiler's reserved gap. *)
           let gap = match fixed_gap with Some g -> g
             | None -> if structured then 0 else max 65536 (2 * !live) in
           let at = base + gap in
           let t = ph_t () in
           let len = write_in_raw ~gap base c_ins facts in
           ph_add 1 t;
           if len < 0 then (loadable := false; None)
           else begin
             let c0 = if fault then counts () else [] in
             let t0 = if prof || prof3 then Unix.gettimeofday () else 0. in
             (* Fused noalloc step: sets hp = at + len, calls step(at),
                reads ctop into step_out.(0) and view_ok into step_out.(1). *)
             let t = ph_t () in
             let r = Wasmrt.step_fast i hp ctop step (mem ()) step_out (at + len) at in
             ph_add 2 t;
             if prof then (t_step := !t_step +. (Unix.gettimeofday () -. t0); incr n_step);
             if prof3 then p3_step := !p3_step +. (Unix.gettimeofday () -. t0);
             match r with
             | h when h >= 0 && fault && grew c0 && (incr fault_n; !fault_n mod 2 = 0) ->
                 view_valid := false;
                 incr traps; incr traps_after_insert; valid := false; loadable := false; None
             | -1 ->
                 view_valid := false;
                 incr traps; if fault && grew c0 then incr traps_after_insert; if prof then prerr_endline ("wasm step trapped: " ^ Wasmrt.last_error ()); valid := false; loadable := false; None
             | h ->
                 if step_out.(1) = 0 then vw := Wasmrt.view i;
                 view_valid := true;
                 let out = match (if tick_only then !last_rows else None) with
                   | Some o -> o
                   | None ->
                       let t = ph_t () in
                       let o = decode_rows h in
                       ph_add 3 t;
                       if prof && o = None then
                         Printf.eprintf "wasm step: outputs at %d not decoded (memory %d bytes)
%!" (h land 0xffffffff) (Wasmrt.mem_size i);
                       if tick_only then last_rows := Some o;
                       if prof4 && o <> None then micro facts at h;
                       o in
                 (match out with
                  | Some _ -> let t = ph_t () in maybe_reclaim ~top:step_out.(0) (); ph_add 4 t
                  | None -> valid := false; loadable := false);
                 if !valid then (match out with Some rs -> Some (rs, !marks) | None -> None) else None
           end
         end) in
  let step_hook =
    (if not prof3 then step_hook
     else fun x ->
       let t0 = Unix.gettimeofday () in
       let r = step_hook x in
       p3_all := !p3_all +. (Unix.gettimeofday () -. t0);
       incr p3_n;
       r) in
  (* the dump (only tests and appbench's checks call it; the server never
     does) is outside GirWasmHostGlue's model: the next load uses a new
     instance *)
  let dump_hook x =
    let tabs : Obj.t list = Obj.obj x in
    Obj.repr
      (if not (current tabs) then None
       else begin
         loadable := false;
         view_valid := false;
         match Wasmrt.call reset [||] with
         | None -> None
         | Some _ -> (match Wasmrt.call dump [||] with Some h -> decode c_sts h | None -> None)
       end) in
  Ok ({ load = (fun facts -> Obj.obj (load_hook (Obj.repr facts)));
        step = (fun facts tabs -> Obj.obj (step_hook (Obj.repr (facts,tabs))));
        dump = (fun tabs -> Obj.obj (dump_hook (Obj.repr tabs)));
        memory = (fun () -> Wasmrt.mem_size i);
        (* Wasm linear memory grows monotonically: flag instances whose
           committed memory grew past 16 MiB while live carried state sits
           under a third of it so the host can recycle into a compact store. *)
        bloated = (fun () ->
          let m = Wasmrt.mem_size i in
          m > 16 * 1024 * 1024 && !next_base > 0 && !next_base * 3 < m);
        release = (fun () ->
          valid := false; loadable := false; view_valid := false;
          Wasmrt.free_instance i) },
      loadable)

(* The carried instance the hooks run on: [instantiate_one]'s, replaced at
   a load once it is not [loadable] (#149). A load then goes to a new
   instance of the same compiled module, which starts as
   GirWasmOrdHost.host_fresh says, so the load and the run after it are
   GirWasmHostGlue.glue_life_sound's (the reload after a trap, or after a
   reclaim or a load that failed, is no longer in the same instance). The
   old instance is dropped first. Its store's memory is outside the OCaml
   heap, which does not see its size, so the host counts the memory of the
   instances it dropped and, once that passes OL_WASM_FRESH_GC bytes
   (default 64 MiB; 0: at every replacement), collects them
   (Gc.full_major, which finalizes their stores): at most that much
   memory of dropped instances is held besides the current one. Markers
   handed out by the old instance are not the new one's, so a step or dump
   given them bails. OL_WASM_FRESH=0 (A/B, measurement only): every load
   in the same instance, as before #149 (no theorem covers a load after a
   trap). *)
let fresh_after_trap = Sys.getenv_opt "OL_WASM_FRESH" <> Some "0"
let fresh_gc_bytes = match Option.bind (Sys.getenv_opt "OL_WASM_FRESH_GC") int_of_string_opt with
  | Some n when n >= 0 -> n | _ -> 64 lsl 20
(* the memory of dropped instances not yet collected for certain *)
let dropped_bytes = ref 0

let instantiate_carried ?sandbox ?fault ?max_memory ?proved compiled =
  let* first = instantiate_one ?sandbox ?fault ?max_memory ?proved compiled in
  let cur = ref first in
  let dead = {
    load = (fun _ -> None); step = (fun _ _ -> None); dump = (fun _ -> None);
    memory = (fun () -> 0); bloated = (fun () -> false); release = (fun () -> ()) } in
  let load facts =
    if !(snd !cur) || not fresh_after_trap then (fst !cur).load facts
    else begin
      let t0 = Unix.gettimeofday () in
      (* the reach cache's counts so far, carried over to the new instance's
         (they count over the registration, not the instance) *)
      let h0, m0, c0 = !reach_cache_stats () in
      (fst !cur).release ();
      cur := (dead, ref false);
      debug_poke := (fun _ _ -> false);
      debug_peek := (fun _ _ -> None);
      reach_cache_stats := (fun () -> h0, m0, c0);
      let r = match instantiate_one ?sandbox ?fault ?max_memory ?proved compiled with
        | Ok n ->
            incr fresh_instances; cur := n;
            if reach_cache then begin
              let inner = !reach_cache_stats in
              reach_cache_stats := (fun () -> let h, m, c = inner () in h + h0, m + m0, c + c0)
            end;
            (fst n).load facts
        | Error _ -> None in
      t_fresh := !t_fresh +. (Unix.gettimeofday () -. t0);
      r
    end in
  Ok { load;
       step = (fun facts tabs -> (fst !cur).step facts tabs);
       dump = (fun tabs -> (fst !cur).dump tabs);
       memory = (fun () -> (fst !cur).memory ());
       bloated = (fun () -> (fst !cur).bloated ());
       release = (fun () -> (fst !cur).release (); cur := (dead, ref false)) }

(* A compiled program that outlives its instances: the in-place code [k] and
   its native module. A host keeps one per deployment so that waking an
   evicted instance is an instantiation, not a reload from disk. The module
   holds code only; every instance made from it has its own store and memory.
   [proved]: [compiled] is a proved composition's module
   ([instantiate_carried]'s [proved]). [sts]: as [carried_module]'s. *)
let prepare_carried ?cache_dir ?theorem ?sts ?(proved = proved_only) p k =
  let* compiled = compile_carried ?cache_dir ?theorem ?sts p k in
  Ok (k, compiled, None, proved)

(* OL_WASM_SYMBOLS=1, on top of OL_WASM_SKIP=1 (W8; opt-in, UNPROVED end
   to end until #257's open step obligation closes: theories/SymbolsWasm.v
   states it relative to that obligation). The columns that
   [Symbols.sym_cols] finds the program reading only by equality carry
   integers: the module is genwx's code of the renamed program
   ([SymbolsGir.gens]: [Symbols.sym_prog] with the host's [Wasmsym.sg]),
   registered under the program's own genwx code, so the server and the
   reference paths are unchanged; the hooks rename each tick's inputs and
   the loaded state on the way in, and the step's and the dump's rows back,
   each slot sorted again ([SymbolsGir.gens_tick_spec],
   [SymbolsWasm.wasm_run_sound_sym]). With OL_WASM_DELTA=1, gend's code of
   the renamed program instead ([prepare_delta_symbols],
   [SymbolsDelta.gends_tick_spec]). OL_WASM_SYMBOLS_DIAG=1 prints the
   columns. *)
let symbols_on = skip_on && Sys.getenv_opt "OL_WASM_SYMBOLS" = Some "1"

type symbols = { sy_tab : Wasmsym.t; sy_cols : (string * int) list; sy_k : C.gcodec }

type store_layout = { states : int; outputs : int; public_slots : int; module_slots : int }
type carried_adapter = Symbols of symbols | Extrema of store_layout | Access of store_layout * C.access_store list

(* OL_WASM_SYMBOLS_DIAG=2: [Symbols.refine]'s rounds, each rule's reasons
   ([Symbols.rule_bad]: the columns it makes the analysis give up) *)
let symbols_diag (p : C.prog) =
  let rules = List.concat p.C.strata @ p.C.next_rules in
  let col (r, i) = Printf.sprintf "%s.%d" r i in
  let rec go n cs =
    let bad = List.concat_map (fun (r : C.rule) ->
      match C.rule_bad cs r with
      | [] -> []
      | b -> Printf.eprintf "wasm symbols round %d: a rule of %s gives up %s
" n r.C.head (String.concat " " (List.map col b)); b) rules in
    if bad <> [] && n < 1000 then go (n + 1) (List.filter (fun c -> not (List.mem c bad)) cs) in
  go 0 (C.str_cols p)

(* Register under the server's codec. With ordering enabled, prefer
   SymbolsGir.gens_input_order and retain genwo for incompatible layouts
   or code the backend cannot compile. With ordering disabled use genwx
   on the source bodies. *)
let prepare_symbols ?(order = true) ?cache_dir (p : C.prog) (fuel : int) =
  match (if order then C.genwo fuel p else C.genwx fuel p) with
  | None -> Error "no strata-skipping code for this program (GirOrder.genwo / GirIndex.genwx)"
  | Some k ->
      let tab = Wasmsym.create () in
      let compatible ks = ks.C.gk_rels = k.C.gk_rels && ks.C.gk_states = k.C.gk_states && ks.C.gk_outs = k.C.gk_outs in
      let compile cols q ks =
        let* compiled = compile_carried ?cache_dir (C.ix_prog q) ks in
        if Sys.getenv_opt "OL_WASM_SYMBOLS_DIAG" <> None then
          Printf.eprintf "wasm symbols: %d columns: %s\n%!" (List.length cols)
            (String.concat " " (List.map (fun (r, i) -> Printf.sprintf "%s.%d" r i) cols));
        Ok (k, compiled, Some (Symbols { sy_tab = tab; sy_cols = cols; sy_k = k }), proved_only) in
      let without_symbols () =
        if Sys.getenv_opt "OL_WASM_SYMBOLS_DIAG" <> None then prerr_endline "wasm symbols: none";
        prepare_carried ?cache_dir (C.ix_prog (C.orp order p)) k in
      let ordinary () =
        match C.gens_by order (Wasmsym.sg tab) fuel p with
        | Some ((cols, ps), ks) when cols <> [] ->
            if compatible ks then compile cols (C.orp order ps) ks
            else Error "symbols: the renamed program's code has other relations"
        | _ -> without_symbols () in
      if Sys.getenv_opt "OL_WASM_SYMBOLS_DIAG" = Some "2" then symbols_diag p;
      if C.sym_cols p = [] then without_symbols ()
      else if not order then ordinary () else
        match C.gens_input_order (Wasmsym.sg tab) fuel p with
        | Some ((cols, ps), ks) when cols <> [] && compatible ks ->
            (match compile cols ps ks with
             | Error reason when reason = carried_code_refusal -> ordinary ()
             | result -> result)
        | _ -> ordinary ()

(* OL_WASM_SYMBOLS=1 with OL_WASM_DELTA=1 (opt-in, as gend is: the GIR
   theorems are SymbolsDelta.gends_tick_spec and gends_load_spec, closed;
   the Wasm composition for gend's code is #305's): gend's code of the
   renamed program ([SymbolsDelta.gends_by]: gendko's when [kk], the
   server's KK, else gendo's, KD), registered under the program's own code
   [k] of the same kind, with the hooks of [symbols_carried]. gend's
   carried tables past the states (heads, flags, overlays, kept lists) are
   named [wnames], never a symbol column's relation, so only the states'
   and outputs' rows are renamed. *)
let prepare_delta_symbols ?cache_dir ~(kk : bool) (p : C.prog) (fuel : int) (k : C.gcodec) =
  let tab = Wasmsym.create () in
  match C.gends_by kk (Wasmsym.sg tab) fuel p with
  | Some ((cols, ps), ks) when cols <> [] ->
      if Sys.getenv_opt "OL_WASM_SYMBOLS_DIAG" = Some "2" then symbols_diag p;
      if Sys.getenv_opt "OL_WASM_SYMBOLS_DIAG" <> None then
        Printf.eprintf "wasm symbols (gend%s): %d columns: %s\n%!" (if kk then "ko" else "o") (List.length cols)
          (String.concat " " (List.map (fun (r, i) -> Printf.sprintf "%s.%d" r i) cols));
      if ks.C.gk_rels <> k.C.gk_rels || ks.C.gk_states <> k.C.gk_states || ks.C.gk_outs <> k.C.gk_outs then
        Error "symbols: the renamed program's overlay code has other relations"
      else
        let* compiled = compile_carried ?cache_dir (C.gendo_prog ps) ks in
        Ok (k, compiled, Some (Symbols { sy_tab = tab; sy_cols = cols; sy_k = k }), proved_only)
  | _ ->
      if Sys.getenv_opt "OL_WASM_SYMBOLS_DIAG" = Some "2" then symbols_diag p;
      if Sys.getenv_opt "OL_WASM_SYMBOLS_DIAG" <> None then prerr_endline "wasm symbols (gend): none";
      prepare_carried ?cache_dir (C.gendo_prog p) k

(* the instance seen through the renaming: inputs and loaded states
   renamed, rows renamed back, each slot sorted again *)
let symbols_carried (s : symbols) (c : carried) : carried =
  let k = s.sy_k in
  let ins = Wasmsym.slots s.sy_tab s.sy_cols k.C.gk_rels
  and sts = Wasmsym.slots s.sy_tab s.sy_cols k.C.gk_states
  and rows = Wasmsym.slots s.sy_tab s.sy_cols (k.C.gk_outs @ k.C.gk_states @ k.C.gk_states) in
  let guard f x = try f x with Invalid_argument _ -> None in
  { load = guard (fun facts -> c.load (sts facts));
    step = (fun facts tabs -> guard (fun facts ->
      match c.step (ins facts) tabs with Some (rs, ms) -> Some (rows rs, ms) | None -> None) facts);
    dump = (fun tabs -> match c.dump tabs with Some rs -> guard (fun rs -> Some (sts rs)) rs | None -> None);
    memory = c.memory;
    bloated = c.bloated;
    release = c.release }

(* Real state relations occupy the same prefix in both codecs. Hidden
   tables have no input, dump or delta rows. Native table markers travel
   directly between the caller and the instance that issued them. *)
let store_carried s (c : carried) =
  let pad_to dst = List.init (max 0 (dst - s.states)) (fun _ -> []) in
  let pad_module = pad_to s.module_slots in
  let pad_public = pad_to s.public_slots in
  let project src pad rows =
    let real = C.firstn s.states rows and hidden = C.skipn s.states rows in
    if List.length rows = src && List.for_all ((=) []) hidden then
      Some (real @ pad)
    else None in
  let to_module = project s.public_slots pad_module in
  let public = project s.module_slots pad_public in
  { load = (fun rows -> Option.bind (to_module rows) c.load);
    dump = (fun tabs -> Option.bind (c.dump tabs) public);
    step = (fun facts tabs -> Option.bind (c.step facts tabs) (fun (rows, marks) ->
      let out = C.firstn s.outputs rows and deltas = C.skipn s.outputs rows in
      match public (C.firstn s.module_slots deltas), public (C.skipn s.module_slots deltas) with
      | Some adds, Some dels -> Some (out @ adds @ dels, marks)
      | _ -> None));
    memory = c.memory;
    bloated = c.bloated;
    release = c.release }

(* The ordered-store generator is experimental until the extrema suffix
   and its composition have a refinement proof. The standard generator
   remains the reference and handles uncovered shapes or layouts. *)
let extrema_on = agg_on && not skip_strict && not proved_only && Sys.getenv_opt "OL_WASM_EXTREMA" = Some "1"

let store_layout p k m =
  let names = C.states_of p in
  let states = List.length names in
  let prefix codec = C.firstn states codec.C.gk_states in
  if k.C.gk_rels <> m.C.gk_rels || k.C.gk_outs <> m.C.gk_outs ||
     prefix k <> prefix m || List.sort compare (prefix m) <> List.sort compare names then None
  else Some {states; outputs=List.length k.C.gk_outs; public_slots=List.length k.C.gk_states;
             module_slots=List.length m.C.gk_states}

let with_access_using ~pages ~build p fuel k ordinary =
  match Access_indexes.generate ~pages fuel p k with
  | Some (q,m,sts,stores) ->
    (match store_layout p k m with
     | None -> ordinary ()
     | Some layout ->
       match build ~sts q m with
       | Ok compiled -> Ok (k, compiled, Some (Access (layout,stores)), false)
       | Error why when String.starts_with ~prefix:carried_code_refusal why -> ordinary ()
       | Error why -> Error why)
  | None -> ordinary ()

let with_extrema_using ~pages ~build p fuel k ordinary =
  let candidate =
    let ( let* ) = Option.bind in
    let* m = C.gen_extreme pages fuel p in
    let* layout = store_layout p k m in
    let* sts = C.extreme_sts pages fuel p in
    Some (m, sts, layout) in
  match candidate with
  | None -> ordinary ()
  | Some (m, sts, layout) ->
      match build ~sts (C.extreme_prog p) m with
      | Ok compiled -> Ok (k, compiled, Some (Extrema layout), false)
      | Error why when String.starts_with ~prefix:carried_code_refusal why -> ordinary ()
      | Error why -> Error why

let with_access ?cache_dir p fuel k ordinary =
  if symbols_on || skip_strict || proved_only || Sys.getenv_opt "OL_WASM_IX" = Some "0"
  then ordinary () else with_access_using ~pages:page_on
    ~build:(fun ~sts q m -> compile_carried ?cache_dir ~sts q m) p fuel k ordinary

let with_extrema ?cache_dir p fuel k ordinary =
  if not extrema_on then ordinary () else with_extrema_using ~pages:page_on
    ~build:(fun ~sts q m -> compile_carried ?cache_dir ~sts q m) p fuel k ordinary

(* Share the incremental codec selection for delta/aggregate/page modes. *)
let select_delta ~pages ~aggregates ~aggregate ~overlay p fuel =
  match (if aggregates && C.saggs p <> [] then C.gmode fuel p (if pages then C.KAK else C.KA) else None) with
  | Some (k, _) ->
      let sts = if pages then C.gendak_sts fuel p else C.genda_sts p in
      aggregate sts k
  | None ->
      match (if pages then C.gendko fuel p else None) with
      | Some k -> overlay true k
      | None ->
          match C.gendo fuel p with
          | Some k -> overlay false k
          | None -> Error "no overlay code for this program (GirDeltaOrder.gendo)"

let instantiate_prepared ?sandbox ?fault ?max_memory (_, compiled, adapter, proved) =
  let* instance = instantiate_carried ?sandbox ?fault ?max_memory ~proved compiled in
  Ok (match adapter with None -> instance | Some (Symbols s) -> symbols_carried s instance
    | Some (Extrema s) | Some (Access (s,_)) -> store_carried s instance)

(* A new instance of [prepared], registered in the active Gir_hook context. *)
let register_prepared ?(sandbox = false) ?fault ?max_memory ((k, _, _, _) as prepared) =
  let sandbox = sandbox || Sys.getenv_opt "OL_SANDBOX_WASM" = Some "checked" in
  let* instance = instantiate_prepared ~sandbox ?fault ?max_memory prepared in
  Gir_hook.register Gir_hook.Load (Obj.repr k.C.gk_load)
    (fun x -> Obj.repr (instance.load (Obj.obj x)));
  Gir_hook.register Gir_hook.Step (Obj.repr k.C.gk_step)
    (fun x -> let facts,tabs = Obj.obj x in Obj.repr (instance.step facts tabs));
  Gir_hook.register Gir_hook.Dump (Obj.repr k.C.gk_dump)
    (fun x -> Obj.repr (instance.dump (Obj.obj x)));
  Ok ()

let register_carried ?cache_dir ?sandbox ?fault ?max_memory p k =
  let* prepared = prepare_carried ?cache_dir p k in
  register_prepared ?sandbox ?fault ?max_memory prepared

(* ---- the skip path's proved module (#295) ---- *)

(* The program the skip path's proved compositions are applied to. With
   [order] (the default, the server's KW): [GirOrder.ord_prog p], so that
   [GirWasmEndToEndW.wasm_compile_w fuel (ord_prog p)] compiles genwx's code
   of the reordered program, which is [GirOrder.genwo fuel p] (genwo is
   genwx on ord_prog p), with the schemas of [ix_prog (ord_prog p)]: the
   module of the code the skip path runs, at [proved_lib_st]. Its theorems
   ([wasm_load_sound_w], [wasm_step_sound_w], [wasm_run_sound_w]; [_wf] for
   the fused one) are stated for any program, so at [ord_prog p] they speak
   of [tick fuel (ord_prog p)], which [GirOrder.tick_ord_prog] equates with
   [tick fuel p] on a sorted state (every state [holds_w] describes):
   GirWasmOrdRun.wasm_load_run_sound_wo (and [_wfo], fused) is the run
   theorem for this module and [tick fuel p], with #257's open prefix
   obligation as its explicit hypothesis; GirWasmOrdHost's
   skip_load_run_sound_wo (and [_wfo]) is the same for the module as
   [theorem_module] gives the host ([skip_host]: the reclaim appended, the
   "ctop" export added), ticks and in-module reclaims interleaved.
   #296 restates [wasm_compile_w] for genwo ([wasm_compile_w fuel p] then
   compiles genwo's code of [p]); when it lands, this line becomes [p] and
   the modules stay byte for byte the same. Without [order]
   (appbench's OL_WASM_ORDER=0): genwx's code of [p] as written. *)
let skip_comp_prog ?(order = true) (p : C.prog) : C.prog = if order then C.ord_prog p else p

(* why [wasm_compile_w fuel q] (or [_wf], with [g] its generator's result)
   refuses *)
let w_refusal (q : C.prog) (g : C.gcodec option) : string =
  match g with
  | None -> "the generator refuses (genwx_checked: no genwx code, or a step constant holds a table; genwxf_checked: fshape_ok fails)"
  | Some g ->
      match C.relation_schemas (C.ix_prog q) g.C.gk_rels, C.genwx_sts q, C.relation_schemas (C.ix_prog q) g.C.gk_outs with
      | Some ins, Some sts, Some outs ->
          let deep = List.length (List.filter (fun ts -> not (List.for_all C.flat_col ts)) sts) in
          if deep > 0 then
            let ix = C.ix_prog q in
            (* genw_sts orders state relations before cached heads and ends with the flags row. *)
            let names = C.states_of ix @ C.wheads ix in
            let rec nonflat names schemas = match names, schemas with
              | r :: rs, ts :: rest ->
                  if List.for_all C.flat_col ts then nonflat rs rest else r :: nonflat rs rest
              | _ -> [] in
            Printf.sprintf "%d of %d carried schemas not flat (list-column caches: %s)"
              deep (List.length sts) (String.concat ", " (nonflat names sts))
          else if C.compile_carried_v C.proved_lib_st g.C.gk_step g.C.gk_load g.C.gk_dump ins sts sts (outs @ sts @ sts) = None
          then "the compiler at proved_lib_st refuses (OL_WASM_FUSE_DIAG=1 lists the missing instances)" else "?"
      | _ -> "a relation without schemas"

(* OL_WASM_FUSE_DIAG (diagnostic, changes no code): whether the proved
   compositions cover program [p] at the proved library, applied as the
   skip path applies them ([skip_comp_prog]):
   [GirWasmEndToEndW.wasm_compile_w] (genwx's code, unfused),
   [GirWasmSkipWFused.wasm_compile_wf] (the same fused, with its shape check
   [genwxf_checked]), and the shape check [fshape_ok] on [k] fused, the
   code the skip path runs (genwo's); when [wasm_compile_w] refuses, every
   instance [proved_lib_st] lacks for its code (and, with OL_WASM_DIAG=1,
   [diag_carried] on that code) *)
let proved_cover_diag ?order (fuel : int) (p : C.prog) (k : C.gcodec) : unit =
  if Sys.getenv_opt "OL_WASM_FUSE_DIAG" <> None then begin
    let p = skip_comp_prog ?order p in
    let why = w_refusal p in
    let w = C.wasm_compile_w fuel p and wf = C.wasm_compile_wf fuel p in
    Printf.eprintf "fuse diag: wasm_compile_w %s; genwxf_checked %s; wasm_compile_wf %s; fshape_ok of the skip path's code fused %b\n%!"
      (if w = None then "refuses (" ^ why (C.genwx_checked fuel p) ^ ")" else "compiles")
      (if C.genwxf_checked fuel p = None then "refuses" else "passes")
      (if wf = None then "refuses (" ^ why (C.genwxf_checked fuel p) ^ ")" else "compiles")
      (C.fshape_ok (C.fuse_gc k));
    (match w, wf with
     | Some a, Some b ->
         Printf.eprintf "fuse diag: the fused module is the unfused one: %b\n%!" (a.C.wp_module = b.C.wp_module)
     | _ -> ());
    (* when a composition refuses: every instance [proved_lib_st] lacks for
       its code (the compile goes on with [mixed_lib]'s instance, so each
       one shows, as bench/wasmcover does); with OL_WASM_DIAG=1 also
       [diag_carried] on that code, at the library OL_WASM_LIB selects *)
    let missing_for (name : string) (g : C.gcodec option) =
      match g with
      | None -> ()
      | Some g -> (
          match C.relation_schemas (C.ix_prog p) g.C.gk_rels, C.genwx_sts p, C.relation_schemas (C.ix_prog p) g.C.gk_outs with
          | Some ins, Some sts, Some outs ->
              let missing = ref [] in
              let probe = { C.proved_lib_st with C.pl_inst = (fun pr ats ->
                match C.proved_lib_st.C.pl_inst pr ats with
                | Some _ as r -> r
                | None ->
                    let m = prim_str pr ^ " [" ^ String.concat "; " (List.map gty_str ats) ^ "]" in
                    (match C.mixed_lib.C.pl_inst pr ats with
                     | Some _ as r -> if not (List.mem m !missing) then missing := m :: !missing; r
                     | None -> None)) } in
              let ok = C.compile_carried_v probe g.C.gk_step g.C.gk_load g.C.gk_dump ins sts sts (outs @ sts @ sts) <> None in
              Printf.eprintf "fuse diag: %s's code at proved_lib_st, missing instances from mixed_lib: %s; missing [%s]\n%!"
                name (if ok then "then compiles" else "still refuses") (String.concat " | " (List.rev !missing));
              if Sys.getenv_opt "OL_WASM_DIAG" = Some "1" then begin
                Printf.eprintf "fuse diag: %s's code, at OL_WASM_LIB's library:\n%!" name;
                diag_carried g ins sts (outs @ sts @ sts)
              end
          | _ -> ()) in
    if w = None then missing_for "wasm_compile_w" (C.genwx_checked fuel p);
    if wf = None then missing_for "wasm_compile_wf" (C.genwxf_checked fuel p)
  end

(* What the skip path ran the last time [prepare_skip] chose (appbench
   prints it): "proved wasm_compile_w ..." / "proved wasm_compile_wf ...",
   or "fallback: " and why the proved composition was not used. *)
let skip_module = ref ""

(* Why the skip path, as the environment configures it, cannot run a proved
   composition's module at all: a library other than [proved_lib_st], or
   a rewrite or code generator no composition covers. Measurement counters
   (OL_WASM_VARIANT c, p) are allowed: they add globals and their updates
   only (#286), and the diagnostic line says the module is instrumented. *)
let skip_env_refusal () : string option =
  let env n = Sys.getenv_opt n in
  let set n = match env n with Some _ -> true | None -> false in
  let knobs = [ "OL_WASM_GROUP"; "OL_WASM_GFOLD"; "OL_WASM_TABFOLD"; "OL_WASM_APPEND"; "OL_WASM_CLOSURE" ] in
  match env "OL_WASM_LIB" with
  | Some l -> Some ("OL_WASM_LIB=" ^ l ^ " selects that library (the compositions are at proved_lib_st)")
  | None ->
  match List.find_opt set knobs with
  | Some n -> Some (n ^ " selects an instance of the mixed library")
  | None ->
  match env "OL_WASM_FUSE" with
  | Some f when f <> "0" && f <> "1" -> Some ("OL_WASM_FUSE=" ^ f ^ ": no composition covers that pass")
  | _ ->
  if set "OL_WASM_FUSE_ONLY" || set "OL_WASM_FUSE_EXP" then Some "OL_WASM_FUSE_ONLY / OL_WASM_FUSE_EXP rewrite the step (diagnostic)"
  else if env "OL_WASM_RETAIN" = Some "1" then Some "OL_WASM_RETAIN=1: GirRetain.retain_prog, which no composition covers"
  else if env "OL_WASM_KEEPVIEW" = Some "0" then Some "OL_WASM_KEEPVIEW=0: compile_carried (the compositions use compile_carried_v)"
  else if env "OL_WASM_OUTLINE" = Some "1" then Some "OL_WASM_OUTLINE=1: Structured_codegen (unproved)"
  else if variant 'a' then Some "OL_WASM_VARIANT=a: inline allocation (unsafe measurement)"
  else None

(* The proved composition's program for the skip path's code [k] (genwo's,
   or genwx's without [order]): [wasm_compile_wf] with OL_WASM_FUSE=1, else
   [wasm_compile_w], at [skip_comp_prog p]; its name, or why not. Checked
   here, not assumed: its code is [k] (fused: [fuse_gc k], whose load, dump
   and relations are [k]'s), since the hooks are registered under [k]'s
   programs; and its row results are flat, so that the host decodes them
   with the proved codec ([Wasmio]'s flat layouts), as the theorems'
   [decode_rels] does. *)
let skip_proved ?order (fuel : int) (p : C.prog) (k : C.gcodec) : (C.wasm_program * string, string) result =
  match skip_env_refusal () with
  | Some why -> Error why
  | None ->
      let q = skip_comp_prog ?order p in
      let fused = Sys.getenv_opt "OL_WASM_FUSE" = Some "1" in
      let name = if fused then "wasm_compile_wf" else "wasm_compile_w" in
      match (if fused then C.wasm_compile_wf fuel q else C.wasm_compile_w fuel q) with
      | None -> Error (name ^ " refuses: " ^ w_refusal q (if fused then C.genwxf_checked fuel q else C.genwx_checked fuel q))
      | Some w ->
          if w.C.wp_code <> (if fused then C.fuse_gc k else k) then Error (name ^ "'s code is not the skip path's")
          else if Wasmio.structured (w.C.wp_outs @ w.C.wp_sts @ w.C.wp_sts) then
            Error (name ^ " compiles, but its row results have non-flat columns, which the proved codec does not carry")
          else Ok (w, name)

(* The skip path's module for its code [k] of [p] ([p'] = ix_prog of the
   program [k] is the code of, for the fallback): [skip_proved]'s module,
   exactly ([theorem_module]: the composition's module, with the reclaim
   appended unless OL_WASM_RECLAIM_MODE=host and the "ctop" export, as the
   proved profile has them; plus counters under OL_WASM_VARIANT c/p), on
   the proved profile's host side ([instantiate_carried] ~proved); else,
   as before #295, [k] compiled at the library OL_WASM_LIB selects (mixed
   by default), with GirRetain (unproved, opt-in as the skip path is).
   OL_WASM_DIAG (any value) prints which, and why. *)
let prepare_skip ?cache_dir ?order (fuel : int) (p : C.prog) (p' : C.prog) (k : C.gcodec) =
  let say s =
    skip_module := s;
    if Sys.getenv_opt "OL_WASM_DIAG" <> None then Printf.eprintf "wasm skip: %s\n%!" s in
  match skip_proved ?order fuel p k with
  | Ok (w, name) ->
      say (Printf.sprintf "proved %s (at %s)%s" name
             (if order = Some false then "the program" else "ord_prog p")
             (if variant 'c' || variant 'p' then ", instrumented (OL_WASM_VARIANT, measurement only)" else ""));
      prepare_carried ?cache_dir ~theorem:w ~proved:true p' k
  | Error why when skip_strict ->
      (* OL_WASM_SKIP=proved: no module (the server ticks on the interpreter) *)
      say ("refused: " ^ why ^ "; OL_WASM_SKIP=proved runs only the proved composition's module");
      Error ("OL_WASM_SKIP=proved: " ^ why)
  | Error why ->
      say ("fallback: " ^ why ^ "; the code compiled at "
           ^ (match Sys.getenv_opt "OL_WASM_LIB" with Some l -> "OL_WASM_LIB=" ^ l | None -> "the mixed library")
           ^ ", as before #295 (no theorem covers this module)");
      prepare_carried ?cache_dir p' k

(* what compiles in a sandbox is held to its sizes (Wasmrt.sandbox_sizes) *)
let sized sandbox f = if sandbox then Wasmrt.with_size_limits Wasmrt.sandbox_sizes f else f ()

let prepare_server ?cache_dir ?(sandbox = false) (p : C.prog) (fuel : int) =
  sized sandbox @@ fun () ->
  if theorem_profile then
    (* the proved profile: [GirWasmEntry.wasm_compile], nothing else *)
    match C.wasm_compile fuel p with
    | None -> Error "the proved Wasm profile refuses this program (no in-place code, a column type it cannot carry, or a primitive instance the proved library lacks)"
    | Some w -> prepare_carried ?cache_dir ~theorem:w p w.C.wp_code
  else if skip_strict && (delta_on || symbols_on) then
    Error "OL_WASM_SKIP=proved: OL_WASM_DELTA / OL_WASM_SYMBOLS select a module no theorem covers"
  else if delta_on then
    let prep kk k = with_extrema ?cache_dir p fuel k (fun () -> with_access ?cache_dir p fuel k (fun () ->
      if symbols_on then prepare_delta_symbols ?cache_dir ~kk p fuel k
      else prepare_carried ?cache_dir (C.gendo_prog p) k)) in
    select_delta ~pages:page_on ~aggregates:agg_on ~overlay:prep p fuel
      ~aggregate:(fun sts k -> with_extrema ?cache_dir p fuel k
        (fun () -> prepare_carried ?cache_dir ?sts (C.genda_prog p) k))
  else if symbols_on then prepare_symbols ?cache_dir p fuel
  else if skip_on then
    match C.genwo fuel p with
    | None -> Error "no strata-skipping code for this program (GirOrder.genwo)"
    | Some k ->
        proved_cover_diag fuel p k;
        let q = C.ord_prog p in
        let p' = C.ix_prog q in
        (* OL_WASM_IX_DIAG=1: the rules GirOrder.ord_prog reordered and the
           equality indexes GirIndex.ix_prog added *)
        if Sys.getenv_opt "OL_WASM_IX_DIAG" = Some "1" then begin
          let moved a b = List.fold_left2 (fun n (r : C.rule) (r' : C.rule) -> if r.C.body == r'.C.body then n else n + 1) 0 a b in
          Printf.eprintf "wasm order: %d rules reordered\n%!"
            (moved (List.concat p.C.strata) (List.concat q.C.strata) + moved p.C.next_rules q.C.next_rules);
          let pat = function C.PVar x -> x | C.PWild -> "_" | C.PConst _ -> "c" in
          let lit = function
            | C.LPos (r, ps) -> Printf.sprintf "%s(%s)" r (String.concat "," (List.map pat ps))
            | C.LNeg (r, ps) -> Printf.sprintf "not %s(%s)" r (String.concat "," (List.map pat ps))
            | C.LBind (x, _) -> x ^ " = _" | C.LGuard _ -> "guard" | C.LIn (x, _) -> x ^ " in _" in
          let body b = String.concat ", " (List.map lit b) in
          List.iter2 (fun (r : C.rule) (r' : C.rule) -> if r.C.body != r'.C.body then
            Printf.eprintf "wasm order: %s%s :- %s\n  now :- %s\n%!" (if r.C.rwhen = C.Next then "next " else "") r.C.head (body r.C.body) (body r'.C.body))
            (List.concat p.C.strata @ p.C.next_rules) (List.concat q.C.strata @ q.C.next_rules);
          List.iter (fun (d : C.reldecl) -> if String.length d.C.rname > 0 && d.C.rname.[0] = '!' then
            Printf.eprintf "wasm index %s\n%!" d.C.rname) p'.C.decls
        end;
        prepare_skip ?cache_dir fuel p p' k
  else
  match C.genh_checked fuel p with
  | None -> Error "no in-place code for this program (genh_checked)"
  | Some k -> prepare_carried ?cache_dir p k

(* For the server (ol run, fzprof): [genh_checked]'s code at [fuel] compiled
   and registered, so Server.gen_mode's 'w' finds it as 'h' would. *)
let register_server ?cache_dir ?sandbox ?fault ?max_memory (p : C.prog) (fuel : int) : (unit, string) result =
  let* prepared = prepare_server ?cache_dir ?sandbox p fuel in
  register_prepared ?sandbox ?fault ?max_memory prepared

(* Register an already-verified carried Wasm artifact directly into Wasmtime
   without recompiling from GIR (ol run --sandbox --strict --cert FILE.wasm). *)
let register_certified ?sandbox ?fault ?max_memory ~bytes ~(k : C.gcodec) (p : C.prog) : (unit, string) result =
  let schemas rs =
    let rec loop = function
      | [] -> Some []
      | r :: rest -> (match C.cols p.C.decls r, loop rest with Some ts, Some acc -> Some (ts :: acc) | _ -> None)
    in loop rs
  in
  match schemas k.C.gk_rels, schemas k.C.gk_states, schemas k.C.gk_outs with
  | Some ins, Some sts, Some outs ->
      Gc.compact ();
      let* m = sized (sandbox = Some true) (fun () -> Wasmrt.compile bytes) in
      Gc.compact ();
      register_prepared ?sandbox ?fault ?max_memory (k, (m, ins, sts, outs @ sts @ sts), None, true)
  | _ -> Error "certified carried module has a missing relation schema"
