(** * The skip path's proved modules, at the reordered program (#295)

    The runtime's skip path (OL_WASM_SKIP=1, runtime/wasmrt/girwasm.ml
    [prepare_skip]) runs the module of [GirWasmEndToEndW.wasm_compile_w fuel
    (GirOrder.ord_prog p)] (with OL_WASM_FUSE=1,
    [GirWasmSkipWFused.wasm_compile_wf]'s), when that compiles the program:
    genwx's code of the reordered program, which is [GirOrder.genwo fuel p]
    by definition, the code the server's [KW] ticks. The compositions'
    theorems hold for any program, so at [ord_prog p] they speak of
    [tick fuel (ord_prog p)]; [GirOrder.tick_ord_prog] (the reordered
    program's tick is the program's, on a sorted state) turns them into
    statements about [tick fuel p]:

    - [ticks_agree_ord]: a run that agrees with [ord_prog p]'s ticks from a
      sorted state agrees with [p]'s (every state a tick returns is sorted,
      [IncrProof.tick_sorted']).
    - [wasm_run_sound_wo], [wasm_load_run_sound_wo]:
      [GirWasmEndToEndWLoad.wasm_run_sound_w] and [wasm_load_run_sound_w] at
      [ord_prog p], for [tick fuel p]; [wasm_run_sound_wfo] and
      [wasm_load_run_sound_wfo]: the same for the fused module.

    They take the step's open obligation (#257: [step_prefix_tables_w], or
    [step_prefix_tables_wf]) as the theorems they restate do: a Section
    hypothesis, an explicit argument after the Section. When #296 states
    [wasm_compile_w] for genwo itself, its theorems say this directly and
    this file can go. *)
From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Sorted.
From Stdlib Require Import Strings.Byte.
From OC Require Import IncrProof.
From OC Require Import Types Order Expr Rules Plan Gir GirGen GirCarried GirInPlace GirFrame
  GirSkip GirSkipW GirIndex GirOrder GirSkipWTagged
  WasmSub WasmCodec GirWasm GirWasmProof GirWasmSim GirWasmFoot GirWasmTick
  GirWasmCarried GirWasmCarriedOwn GirWasmCarriedStep GirWasmCarriedStepObl
  GirWasmCarriedLoadReady GirWasmCarriedHost
  WasmLib WasmLibStFoot Carried GirServer CompilerCertificate GirWasmEntry GirWasmEndToEnd
  GirWasmKeepView GirWasmCarriedStepV GirWasmLibCongr GirWasmNoIns
  GirWasmSkipWShape GirWasmSkipWStep GirWasmCarriedSuffixView GirWasmEndToEndW
  GirWasmCarriedLoadX GirWasmSkipWLoad GirWasmEndToEndWLoad GirWasmSkipWFused.
Import ListNotations.
Local Open Scope N_scope.
Set Default Timeout 60.

(** A run that agrees with the reordered program's ticks agrees with the
    program's. *)
Lemma ticks_agree_ord : forall fuel p k evs s s_end, StronglySorted flt s ->
  ticks_agree fuel (ord_prog p) k s evs s_end -> ticks_agree fuel p k s evs s_end.
Proof.
  intros fuel p k evs. induction evs as [| [inputs rd] rest IH]; intros s s_end Ss H; [exact H |].
  cbn [ticks_agree] in H |- *. destruct H as (s' & outputs & T & Eo & Ea & Ed & Rest).
  exists s', outputs. rewrite <- (tick_ord_prog fuel p s inputs Ss).
  split; [exact T |]. split; [exact Eo |]. split; [exact Ea |]. split; [exact Ed |].
  exact (IH s' s_end (tick_sorted' _ _ _ _ _ _ T) Rest).
Qed.

(** A state an instance holds is sorted. *)
Lemma holds_w_sorted : forall W s g m, holds_w W s g m -> StronglySorted flt s.
Proof. intros W s g m (rows & (Rep & _) & _). exact (crepw_sorted _ _ _ _ Rep). Qed.

Section RunWO.

(** The step's open obligation, as [GirWasmEndToEndWLoad]'s Section has it. *)
Hypothesis step_prefix_tables_w : forall q p F s st hp G vs ws,
  step_pre_w proved_lib_st q -> plan_static proved_lib_st q p ->
  step_reached q p F (cp_ip p ++ cp_prefix p) s st ->
  run_defs (map raw_rows (si_facts q) ++ tagged (si_rows q)) (gp_defs (gk_step (si_gc q))) = Some G ->
  gevals G [] (cp_es p) = Some vs -> st = rev ws ->
  minv proved_lib_st (heap_base (List.length (si_sts q))) (si_module q) (cp_cE p) (cp_Gs p) [] G []
    (List.length (c_locals (cp_c1 p))) hp s ->
  prefix_tables_v q p G vs ws s hp.

Theorem wasm_run_sound_wo : forall fuel p W k,
  wasm_compile_w fuel (ord_prog p) = Some W ->
  find_export step_name (wm_exports (wp_module W)) = Some (EFunc k) ->
  forall evs s g m g' m', holds_w W s g m -> wasm_run_w W k g m evs g' m' ->
  exists s_end, ticks_agree fuel p (wp_code W) s evs s_end /\ holds_w W s_end g' m'.
Proof.
  intros fuel p W k Comp Export evs s g m g' m' Holds Run.
  destruct (wasm_run_sound_w step_prefix_tables_w fuel (ord_prog p) W k Comp Export evs s g m g' m' Holds Run)
    as (s_end & Agree & HoldsEnd).
  exists s_end. split; [| exact HoldsEnd].
  exact (ticks_agree_ord fuel p (wp_code W) evs s s_end (holds_w_sorted W s g m Holds) Agree).
Qed.

Theorem wasm_load_run_sound_wo : forall fuel p W kl ks s g m lim hp base img F sf st evs g' m',
  wasm_compile_w fuel (ord_prog p) = Some W ->
  find_export load_name (wm_exports (wp_module W)) = Some (EFunc kl) ->
  find_export step_name (wm_exports (wp_module W)) = Some (EFunc ks) ->
  StronglySorted flt s -> (forall f, In f s -> In (fst f) (states_of p)) ->
  loadable_at W g m lim -> nth_error g 0 = Some (V32 (Z.of_N hp)) ->
  encode_rels (wp_sts W) (split_rels (gk_states (wp_code W)) s) base = Some img ->
  wc_agrees (getm m) base img ->
  lim <= N.of_nat base -> N.of_nat (base + List.length img) <= hp ->
  invoke F (wp_module W) kl [V32 (Z.of_nat base)] g m = ONormal sf st ->
  wasm_run_w W ks (s_globals sf) (s_mem sf) evs g' m' ->
  st = [V32 0] /\ exists s_end, ticks_agree fuel p (wp_code W) s evs s_end /\ holds_w W s_end g' m'.
Proof.
  intros fuel p W kl ks s g m lim hp base img F sf st evs g' m'
    Comp El Es Sorted States Loadable G0 Enc Agree Gap Bound Load Run.
  rewrite <- (states_ord p) in States.
  destruct (wasm_load_run_sound_w step_prefix_tables_w fuel (ord_prog p) W kl ks s g m lim hp base img F sf st
    evs g' m' Comp El Es Sorted States Loadable G0 Enc Agree Gap Bound Load Run)
    as (Stack & s_end & Agree' & HoldsEnd).
  split; [exact Stack |]. exists s_end. split; [| exact HoldsEnd].
  exact (ticks_agree_ord fuel p (wp_code W) evs s s_end Sorted Agree').
Qed.

End RunWO.

Section RunWFO.

(** The fused step's open obligation, as [GirWasmSkipWFused]'s Section has it. *)
Hypothesis step_prefix_tables_wf : forall q p F s st hp G vs ws,
  step_pre_wf proved_lib_st q -> plan_static proved_lib_st q p ->
  step_reached q p F (cp_ip p ++ cp_prefix p) s st ->
  run_defs (map raw_rows (si_facts q) ++ tagged (si_rows q)) (gp_defs (gk_step (si_gc q))) = Some G ->
  gevals G [] (cp_es p) = Some vs -> st = rev ws ->
  minv proved_lib_st (heap_base (List.length (si_sts q))) (si_module q) (cp_cE p) (cp_Gs p) [] G []
    (List.length (c_locals (cp_c1 p))) hp s ->
  prefix_tables_v q p G vs ws s hp.

Theorem wasm_run_sound_wfo : forall fuel p W k,
  wasm_compile_wf fuel (ord_prog p) = Some W ->
  find_export step_name (wm_exports (wp_module W)) = Some (EFunc k) ->
  forall evs s g m g' m', holds_w W s g m -> wasm_run_w W k g m evs g' m' ->
  exists s_end, ticks_agree fuel p (wp_code W) s evs s_end /\ holds_w W s_end g' m'.
Proof.
  intros fuel p W k Comp Export evs s g m g' m' Holds Run.
  destruct (wasm_run_sound_wf step_prefix_tables_wf fuel (ord_prog p) W k Comp Export evs s g m g' m' Holds Run)
    as (s_end & Agree & HoldsEnd).
  exists s_end. split; [| exact HoldsEnd].
  exact (ticks_agree_ord fuel p (wp_code W) evs s s_end (holds_w_sorted W s g m Holds) Agree).
Qed.

Theorem wasm_load_run_sound_wfo : forall fuel p W kl ks s g m lim hp base img F sf st evs g' m',
  wasm_compile_wf fuel (ord_prog p) = Some W ->
  find_export load_name (wm_exports (wp_module W)) = Some (EFunc kl) ->
  find_export step_name (wm_exports (wp_module W)) = Some (EFunc ks) ->
  StronglySorted flt s -> (forall f, In f s -> In (fst f) (states_of p)) ->
  loadable_at W g m lim -> nth_error g 0 = Some (V32 (Z.of_N hp)) ->
  encode_rels (wp_sts W) (split_rels (gk_states (wp_code W)) s) base = Some img ->
  wc_agrees (getm m) base img ->
  lim <= N.of_nat base -> N.of_nat (base + List.length img) <= hp ->
  invoke F (wp_module W) kl [V32 (Z.of_nat base)] g m = ONormal sf st ->
  wasm_run_w W ks (s_globals sf) (s_mem sf) evs g' m' ->
  st = [V32 0] /\ exists s_end, ticks_agree fuel p (wp_code W) s evs s_end /\ holds_w W s_end g' m'.
Proof.
  intros fuel p W kl ks s g m lim hp base img F sf st evs g' m'
    Comp El Es Sorted States Loadable G0 Enc Agree Gap Bound Load Run.
  rewrite <- (states_ord p) in States.
  destruct (wasm_load_run_sound_wf step_prefix_tables_wf fuel (ord_prog p) W kl ks s g m lim hp base img F sf st
    evs g' m' Comp El Es Sorted States Loadable G0 Enc Agree Gap Bound Load Run)
    as (Stack & s_end & Agree' & HoldsEnd).
  split; [exact Stack |]. exists s_end. split; [| exact HoldsEnd].
  exact (ticks_agree_ord fuel p (wp_code W) evs s s_end Sorted Agree').
Qed.

End RunWFO.

Print Assumptions wasm_load_run_sound_wo.
Print Assumptions wasm_load_run_sound_wfo.
