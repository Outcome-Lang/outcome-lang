(** * A step epilogue that keeps an unchanged array result's rows (opt-in)

    [GirWasm.cstep]'s epilogue sets the low-water word of every array result
    ([YA]) to 0, so [keep_tab] checks the strings of every row: a carried
    table that comes back as an array view of its own carried rows (a
    stratum [GirSkipW.genw] skipped, a table [GirRetain] retained) costs
    O(rows) per tick when it has a string column.

    [cstep_v] also saves each header's row pointer at the step's start
    ([saves], the function's first instructions, into fresh locals [kps]
    allocated after every other local, so everything from the input code
    to the end of the row results is [cstep]'s code, local for local),
    and before the keep decides every array result's low-water word
    ([keep_lows], [keep_low]): the count, when the header's row pointer
    is the saved one and its count is at most the word (those rows are
    the table's rows at the step's start, which nothing in the step
    wrote: the step writes below global 1 only headers and, through an
    in-place insertion, its own table's capacity, which lowers that
    table's word), else 0 as [cstep] does. The keep is then [cstep]'s, on
    the result types with no array left ([map no_ya]: no further reset),
    after [deep_keep] for each table with a list column (empty on flat
    schemas).

    Proved (GirWasmKeepViewRun): on flat schemas the low-water decisions
    leave the keep's precondition ([GirWasmCarriedKeepRun.keep_all_wp]),
    given the step-start fact for an array result on its own rows
    ([lwfY]), so the keep code gives [cstep]'s postcondition. The step
    theorem for [cstep_v] (GirWasmCarriedStepV) derives [lwfY] from the
    carried invariant and the step's frame; it is closed for genh's code
    at the proved library (GirWasmEndToEndV). Not yet proved for genw's
    code (#257; docs/archive/research/wasm_backend.md, "Status"). Used
    only when the host asks for it (runtime/wasmrt/girwasm.ml, with
    OL_WASM_SKIP=1). *)
From Stdlib Require Import ZArith NArith List Bool.
From OC Require Import Types Gir WasmSub GirWasm.
Import ListNotations.

Local Open Scope Z_scope.

Local Notation "'do' ' p <- a ; b" := (match a with Some p => b | None => None end)
  (at level 200, p pattern, a at level 100, b at level 200).

(** Each table's row pointer at the step's start into [kps]. *)
Fixpoint saves (j : nat) (kps : list nat) : list instr :=
  match kps with
  | kp :: r => [IConst I32 (Z.of_N (tab_hdr j)); ILoad I32 None 0; ILocalSet kp] ++ saves (S j) r
  | [] => []
  end.

(** An array result's low-water word: its count when the header (as
    [tab_out] wrote it) has the saved row pointer [kp0] and a count at
    most the word, else 0. *)
Definition keep_low (j kp0 : nat) : list instr :=
  let h := Z.of_N (tab_hdr j) in
  [IConst I32 h; ILoad I32 None 0; ILocalGet kp0; IRel I32 RNe;
   IConst I32 h; ILoad I32 None 4; IConst I32 h; ILoad I32 None 12; IRel I32 RGtU; IBin I32 BOr;
   IIf None [IConst I32 h; IConst I32 0; IStore I32 None 12]
            [IConst I32 h; IConst I32 h; ILoad I32 None 4; IStore I32 None 12]].

(** Every array result's low-water word, before the keep. *)
Fixpoint keep_lows (j : nat) (kps : list nat) (tgs : list gty) : list instr :=
  match tgs, kps with
  | t :: tgs', kp0 :: kps' =>
      (match t with YA _ => keep_low j kp0 | _ => [] end) ++ keep_lows (S j) kps' tgs'
  | _, _ => []
  end.

(** A table with a list column: when its rows are not the step-start rows
    (the low-water word below the count), the whole arena is kept ([kf]
    := 1), since [keep_tab] copies strings but not list cells. *)
Definition deep_keep (j kf : nat) : list instr :=
  let h := Z.of_N (tab_hdr j) in
  [IConst I32 h; ILoad I32 None 12; IConst I32 h; ILoad I32 None 4; IRel I32 RLtU;
   IIf None [IConst I32 1; ILocalSet kf] []].

Fixpoint deep_keeps (j kf : nat) (sts : list (list ty)) : list instr :=
  match sts with
  | tys :: sts' => (if forallb flat_col tys then [] else deep_keep j kf) ++ deep_keeps (S j) kf sts'
  | [] => []
  end.

(** A result type with its low-water word decided: no reset in [keep_tabs]. *)
Definition no_ya (t : gty) : gty := match t with YA x => YRef x | _ => t end.

(** [GirWasm.cstep] with [saves] first, [keep_lows] and [deep_keeps]. *)
Definition cstep_v (L : prim_lib) (db : N) (p : gprog) (ins sts outs : list (list ty)) (c00 : cst) : option (func * cst) :=
  if forallb (forallb flat_col) outs then
    let '(Gi, pro, c0) := in_globals 0 ins (mk_cst [I32] (c_data c00) (c_insts c00)) in
    let '(Gtab, pro', c0') := tab_globals 0 sts c0 in
    let (kcs, c0'') := fresh_i32s (length sts) c0' in
    do '(Gs, cd, c1) <- cdefs L db (Gi ++ Gtab) (gp_defs p) c0'';
    do '(rt, cm, c2) <- cexp L db Gs [] (gp_main p) c1;
    match rt with
    | YT ts =>
        if Nat.eqb (length ts) (length outs + length sts) &&
           forallb tab_type_ok (combine (skipn (length outs) ts) sts) && forallb row_size_ok sts then
          let (kr, c3) := fresh_vt I32 c2 in
          let (kf, c4) := fresh_vt I32 c3 in
          do '(epi, kh, c5) <- rows_epi kr ts outs c4;
          do 'te <- tabs_out kr kf 0 (skipn (length outs) ts) (skipn (length outs) (offsets 0 ts));
          let (kp, c6) := fresh_vt I32 c5 in
          let (ke, c7) := fresh_vt I32 c6 in
          let (ks, c8) := fresh_vt I32 c7 in
          let (kl, c9) := fresh_vt I32 c8 in
          let (kd, c10) := fresh_vt I32 c9 in
          let (kq, c11) := fresh_vt I32 c10 in
          let (kps, c12) := fresh_i32s (length sts) c11 in
          let tgs := skipn (length outs) ts in
          let keep :=
            [IGlobalGet 1; ILocalSet kd; IConst I32 0; ILocalSet kf;
             IGlobalGet 1; ILocalGet 0; IRel I32 RGtU; IIf None [IConst I32 1; ILocalSet kf] [];
             ILocalGet kf; IEqz I32;
             IIf None (deep_keeps 0 kf sts ++ keep_tabs kp ke ks kl kd kf kq 0 (map no_ya tgs) sts) []] in
          Some (mk_func [I32] [I32] (skipn 1 (c_locals c12))
                  (saves 0 kps ++ pro ++ pro' ++ counts_pro 0 kcs ++ cd ++ cm ++ [ILocalSet kr; IConst I32 0; ILocalSet kf] ++
                   epi ++ te ++ keep_lows 0 kps tgs ++ keep ++
                   [ILocalGet kf; IIf None [IGlobalGet 0; IGlobalSet 1] [ILocalGet kd; IGlobalSet 1]; ILocalGet kh]), c12)
        else None
    | _ => None
    end
  else None.

(** [GirWasm.compile_carried] with [cstep_v]; [dsts]: the dump's row
    schemas (a carried table the dump gives no rows for may have any). *)
Definition compile_carried_v (L : prim_lib) (step load dump : gprog) (ins sts dsts outs : list (list ty)) : option wmodule :=
  let k := List.length sts in
  let db := heap_base k in
  do '(fs, c1) <- cstep_v L db step ins sts outs (mk_cst [] [] []);
  do '(fl, c2) <- cload L db load sts c1;
  do '(fd, c3) <- cdump L db dump dsts c2;
  let top := round8 (db + N.of_nat (List.length (c_data c3))) in
  let b := (inst_base L + List.length (c_insts c3))%nat in
  Some (mk_wmodule (alloc :: pl_funcs L ++ c_insts c3 ++ [reset_carried; clear_func top; fl; fs; fd])
                   [mk_global I32 true (Z.of_N top); mk_global I32 true (Z.of_N top)]
                   (top / page_size + 1) None
                   [mk_data db (c_data c3)]
                   [(reset_name, EFunc b); (clear_name, EFunc (S b)); (load_name, EFunc (S (S b)));
                    (step_name, EFunc (S (S (S b)))); (dump_name, EFunc (S (S (S (S b)))));
                    (alloc_name, EFunc 0); (hp_name, EGlobal 0); (mem_name, EMem)]).
