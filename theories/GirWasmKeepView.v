(** * A step epilogue that keeps an unchanged array result's rows (UNPROVED, opt-in)

    [GirWasm.cstep]'s epilogue sets the low-water word of every array result
    ([YA]) to 0, so [keep_tab] checks the strings of every row: a carried
    table that comes back as an array view of its own carried rows (a
    stratum [GirSkipW.genw] skipped, a table [GirRetain] retained) costs
    O(rows) per tick when it has a string column.

    [cstep_v] also saves each header's row pointer at the step's start
    ([counts_pro_v]), and keeps the low-water word of an array result whose
    pointer is the saved one and whose count is at most that word
    ([keep_tabs_v]): those rows are the table's rows at the step's start
    and nothing in the step wrote them (the prefix writes below global 1
    only through an in-place insertion, into its own table's capacity,
    which lowers that table's word), so their strings lie below global 1
    already. Any other array result gets 0, as in [cstep].

    Definitions only: no theorem covers [compile_carried_v] yet. It is used
    only when the host asks for it (runtime/wasmrt/girwasm.ml, with
    OL_WASM_SKIP=1). *)
From Stdlib Require Import ZArith NArith List Bool.
From OC Require Import Types Gir WasmSub GirWasm.
Import ListNotations.

Local Open Scope Z_scope.

Local Notation "'do' ' p <- a ; b" := (match a with Some p => b | None => None end)
  (at level 200, p pattern, a at level 100, b at level 200).

(** As [counts_pro], and each table's row pointer at the start into [kps]. *)
Fixpoint counts_pro_v (j : nat) (kcs kps : list nat) : list instr :=
  match kcs, kps with
  | k :: r, kp :: rp =>
      [IConst I32 (Z.of_N (tab_hdr j)); ILoad I32 None 4; ILocalSet k;
       IConst I32 (Z.of_N (tab_hdr j)); ILocalGet k; IStore I32 None 12;
       IConst I32 (Z.of_N (tab_hdr j)); ILoad I32 None 0; ILocalSet kp] ++ counts_pro_v (S j) r rp
  | _, _ => []
  end.

(** An array result's low-water word: kept when the header (as [tab_out]
    wrote it) has the saved row pointer [kp0] and a count at most the word,
    else 0. *)
Definition keep_low (j kp0 : nat) : list instr :=
  let h := Z.of_N (tab_hdr j) in
  [IConst I32 h; ILoad I32 None 0; ILocalGet kp0; IRel I32 RNe;
   IConst I32 h; ILoad I32 None 4; IConst I32 h; ILoad I32 None 12; IRel I32 RGtU; IBin I32 BOr;
   IIf None [IConst I32 h; IConst I32 0; IStore I32 None 12]
            [IConst I32 h; IConst I32 h; ILoad I32 None 4; IStore I32 None 12]].

(** A table with a list column: when its rows are not the step-start rows
    (the low-water word below the count), the whole arena is kept ([kf]
    := 1), since [keep_tab] copies strings but not list cells. *)
Definition deep_keep (j kf : nat) : list instr :=
  let h := Z.of_N (tab_hdr j) in
  [IConst I32 h; ILoad I32 None 12; IConst I32 h; ILoad I32 None 4; IRel I32 RLtU;
   IIf None [IConst I32 1; ILocalSet kf] []].

(** As [keep_tabs], with [keep_low] for array results and [deep_keep] for
    tables with a list column. *)
Fixpoint keep_tabs_v (kp ke ks kl kd kf kq : nat) (j : nat) (kps : list nat) (tgs : list gty) (sts : list (list ty)) : list instr :=
  match tgs, sts, kps with
  | t :: tgs', tys :: sts', kp0 :: kps' =>
      (match t with YA _ => keep_low j kp0 | _ => [] end) ++
      (if forallb flat_col tys then [] else deep_keep j kf) ++
      move_tab kp kq kd kf j tys ++ keep_tab kp ke ks kl kd kf j tys ++ keep_tabs_v kp ke ks kl kd kf kq (S j) kps' tgs' sts'
  | _, _, _ => []
  end.

(** [GirWasm.cstep] with [counts_pro_v] and [keep_tabs_v]. *)
Definition cstep_v (L : prim_lib) (db : N) (p : gprog) (ins sts outs : list (list ty)) (c00 : cst) : option (func * cst) :=
  if forallb (forallb flat_col) outs then
    let '(Gi, pro, c0) := in_globals 0 ins (mk_cst [I32] (c_data c00) (c_insts c00)) in
    let '(Gtab, pro', c0') := tab_globals 0 sts c0 in
    let (kcs, c0a) := fresh_i32s (length sts) c0' in
    let (kps, c0'') := fresh_i32s (length sts) c0a in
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
          let keep :=
            [IGlobalGet 1; ILocalSet kd; IConst I32 0; ILocalSet kf;
             IGlobalGet 1; ILocalGet 0; IRel I32 RGtU; IIf None [IConst I32 1; ILocalSet kf] [];
             ILocalGet kf; IEqz I32;
             IIf None (keep_tabs_v kp ke ks kl kd kf kq 0 kps (skipn (length outs) ts) sts) []] in
          Some (mk_func [I32] [I32] (skipn 1 (c_locals c11))
                  (pro ++ pro' ++ counts_pro_v 0 kcs kps ++ cd ++ cm ++ [ILocalSet kr; IConst I32 0; ILocalSet kf] ++
                   epi ++ te ++ keep ++
                   [ILocalGet kf; IIf None [IGlobalGet 0; IGlobalSet 1] [ILocalGet kd; IGlobalSet 1]; ILocalGet kh]), c11)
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
