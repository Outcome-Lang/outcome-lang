(** * The skip path's Wasm load, and a run of loads and steps (#257)

    [wasm_load_sound_w]: [GirWasmEndToEnd.wasm_load_sound] for
    [GirWasmEndToEndW.wasm_compile_w] (genwx's code, the keep-view module at
    the proved library [WasmLib.proved_lib_st]): a normal return of the
    module's [load] on the image of a state leaves an instance that holds
    it ([GirWasmEndToEndW.holds_w]). Closed: from
    [GirWasmSkipWLoad.load_genw_ready].

    [wasm_run_sound_w] / [wasm_load_run_sound_w]: any number of ticks, from
    an instance that holds a state or from a load, agree with [tick]
    ([GirWasmEndToEnd.ticks_agree]). They take the step's one open
    obligation, [step_prefix_tables_w], as [GirWasmEndToEndW.wasm_step_sound_w]
    does (a Section hypothesis, an explicit argument after the Section).
    The host encodes each tick's inputs without index facts ([ix_strip]),
    as [wasm_step_sound_w] has them ([wasm_run_w]). *)
From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Sorted.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Order Expr Rules Plan Gir GirGen GirCarried GirInPlace GirFrame GirSkip GirSkipW GirIndex
  WasmSub WasmCodec GirWasm GirWasmProof GirWasmSim GirWasmFoot GirWasmTick
  GirWasmCarried GirWasmCarriedOwn GirWasmCarriedStep GirWasmCarriedStepObl
  GirWasmCarriedLoadReady GirWasmCarriedHost
  WasmLib WasmLibStFoot Carried GirServer CompilerCertificate GirWasmEntry GirWasmEndToEnd
  GirWasmKeepView GirWasmCarriedStepV GirWasmLibCongr GirWasmNoIns
  GirSkipWTagged GirWasmSkipWShape GirWasmSkipWStep GirWasmCarriedSuffixView GirWasmEndToEndW
  GirWasmCarriedLoadX GirWasmSkipWLoad.
Import ListNotations.
Local Open Scope N_scope.
Set Default Timeout 60.

Lemma wasm_compile_w_sts : forall fuel p W, wasm_compile_w fuel p = Some W -> genwx_sts p = Some (wp_sts W).
Proof.
  intros fuel p W H. unfold wasm_compile_w in H.
  destruct (genwx_checked fuel p) as [k|]; [| discriminate].
  destruct (relation_schemas (ix_prog p) (gk_rels k)) as [ins|]; [| discriminate].
  destruct (genwx_sts p) as [sts|]; [| discriminate].
  destruct (relation_schemas (ix_prog p) (gk_outs k)) as [outs|]; [| discriminate].
  destruct (forallb (forallb GirWasm.flat_col) sts); [| discriminate].
  destruct (compile_carried_v _ _ _ _ _ _ _ _) as [M|]; [| discriminate].
  injection H as <-. reflexivity.
Qed.

(** The proved library's empty head tables: an empty vector at the top,
    viewed as an array. *)
Lemma proved_st_heads : forall ts, xdef_inst proved_lib_st (XDHead ts).
Proof. intros ts. split; reflexivity. Qed.

Definition load_genw_ready_st :=
  load_genw_ready proved_lib_st flat_schema (lib_ok_ni_of _ _ proved_lib_st_ok) (lib_okF_ni_of _ _ proved_lib_st_okF)
    proved_lib_st_arr_list (fun its H => H) proved_st_heads.

(** ** Load *)

Theorem wasm_load_sound_w : forall fuel p W s g m lim hp base img k F sf st,
  wasm_compile_w fuel p = Some W ->
  StronglySorted flt s -> (forall f, In f s -> In (fst f) (states_of p)) ->
  loadable_at W g m lim -> nth_error g 0 = Some (V32 (Z.of_N hp)) ->
  find_export load_name (wm_exports (wp_module W)) = Some (EFunc k) ->
  encode_rels (wp_sts W) (split_rels (gk_states (wp_code W)) s) base = Some img ->
  wc_agrees (getm m) base img ->
  lim <= N.of_nat base -> N.of_nat (base + List.length img) <= hp ->
  invoke F (wp_module W) k [V32 (Z.of_nat base)] g m = ONormal sf st ->
  st = [V32 0] /\ holds_w W s (s_globals sf) (s_mem sf).
Proof.
  intros fuel p W s g m lim hp base img k F sf st Comp Sorted States Loadable G0 Export Enc Agree Gap Bound Run.
  destruct (wasm_compile_w_inv _ _ _ Comp) as (Ef & Ep & Gen & Flat & Module).
  pose proof (wasm_compile_w_sts _ _ _ Comp) as Sts.
  destruct Loadable as (hp0 & z1 & tail & -> & A & Le & Base & Data0).
  cbn in G0. injection G0 as E0. apply N2Z.inj in E0. subst hp0.
  assert (Data : Forall (fun d => data_ok (d_offset d) (d_bytes d) (mem_bytes m) hp) (wm_data (wp_module W))).
  { eapply Forall_impl; [| exact Data0]. intros d Hd.
    exact (data_ok_mono _ _ _ _ lim hp (conj (fun x _ => eq_refl) Le) Hd). }
  destruct (genwx_checked_genwx _ _ _ Gen) as [Gx _].
  destruct (genwx_okN _ _ _ Gx) as (_ & _ & Ld & Lm & Dd & Dm).
  destruct (forallb_okN_and _ Ld) as [Ld' _]. destruct (forallb_okN_and _ Dd) as [Dd' _].
  destruct (okN_and _ Lm) as [Lm' _]. destruct (okN_and _ Dm) as [Dm' _].
  set (q := Build_load_input fuel p (wp_code W) (wp_ins W) (wp_sts W) (wp_rows W) (wp_module W)
    s base img hp z1 tail m k).
  assert (Base' : heap_base (List.length (wp_sts W)) <= N.of_nat base) by lia.
  assert (Pre : load_pre_by genwx_checked true proved_lib_st q).
  { unfold load_pre_by, compile_var. cbn [q li_fuel li_prog li_gc li_ins li_sts li_outs li_module li_state li_base
      li_image li_hp li_z1 li_tail li_mem li_entry]. unfold li_globals.
    cbn [li_hp li_z1 li_tail]. auto 20. }
  destruct (load_genw_ready_st q F sf st Pre Sts Run) as (rows & top & Load & Rep & Stack & Ready & _).
  split; [exact Stack |]. exists rows. rewrite Ef, Ep. split; [exact Rep | exact Ready].
Qed.

(** ** Any number of ticks *)

(** [GirWasmEndToEnd.wasm_run] with each tick's inputs encoded without
    index facts. *)
Inductive wasm_run_w (W : wasm_program) (k : nat) : list val -> mem ->
    list (db * list (list (list value))) -> list val -> mem -> Prop :=
| runw_done : forall g m, wasm_run_w W k g m [] g m
| runw_tick : forall g m g1 m1 hp1 top inputs base img F sf h rd rest g' m',
    host_writes g m g1 m1 ->
    nth_error g1 0 = Some (V32 (Z.of_N hp1)) -> nth_error g1 1 = Some (V32 (Z.of_N top)) ->
    encode_rels (wp_ins W) (split_rels (gk_rels (wp_code W)) (norm (ix_strip inputs))) base = Some img ->
    wc_agrees (getm m1) base img ->
    top <= N.of_nat base -> N.of_nat (base + List.length img) <= hp1 ->
    invoke F (wp_module W) k [V32 (Z.of_nat base)] g1 m1 = ONormal sf [V32 (Z.of_N h)] ->
    decode_rels (getm (s_mem sf)) (wp_rows W) (N.to_nat h) = Some rd ->
    wasm_run_w W k (s_globals sf) (s_mem sf) rest g' m' ->
    wasm_run_w W k g m ((inputs, rd) :: rest) g' m'.

Section RunW.

(** The step's open obligation, as [GirWasmEndToEndW]'s Section has it. *)
Hypothesis step_prefix_tables_w : forall q p F s st hp G vs ws,
  step_pre_w proved_lib_st q -> plan_static proved_lib_st q p ->
  step_reached q p F (cp_ip p ++ cp_prefix p) s st ->
  run_defs (map raw_rows (si_facts q) ++ tagged (si_rows q)) (gp_defs (gk_step (si_gc q))) = Some G ->
  gevals G [] (cp_es p) = Some vs -> st = rev ws ->
  minv proved_lib_st (heap_base (List.length (si_sts q))) (si_module q) (cp_cE p) (cp_Gs p) [] G []
    (List.length (c_locals (cp_c1 p))) hp s ->
  prefix_tables_v q p G vs ws s hp.

Theorem wasm_run_sound_w : forall fuel p W k,
  wasm_compile_w fuel p = Some W ->
  find_export step_name (wm_exports (wp_module W)) = Some (EFunc k) ->
  forall evs s g m g' m', holds_w W s g m -> wasm_run_w W k g m evs g' m' ->
  exists s_end, ticks_agree fuel p (wp_code W) s evs s_end /\ holds_w W s_end g' m'.
Proof.
  intros fuel p W k Comp Export evs.
  induction evs as [|[inputs rd] rest IH]; intros s g m g' m' Holds Run.
  - inversion Run; subst. exists s. split; [reflexivity | exact Holds].
  - inversion Run as [| g0 m0 g1 m1 hp1 top inputs0 base img F sf h rd0 rest0 g2 m2
      Host G0 G1 Enc Agree Gap Bound Call Dec Rest]; subst.
    destruct (wasm_step_sound_w step_prefix_tables_w fuel p W s g m g1 m1 inputs base img k F sf _ hp1 top
      Comp Holds Host G0 G1 Export Enc Agree Gap Bound Call)
      as (s' & outputs & h' & Tick & Stack & Holds' & Rows).
    injection Stack as Eh. apply N2Z.inj in Eh. subst h'.
    destruct (Rows rd Dec) as (Eo & Ea & Ed).
    destruct (IH s' _ _ g' m' Holds' Rest) as (s_end & Agree' & HoldsEnd).
    exists s_end. split; [| exact HoldsEnd].
    cbn [ticks_agree]. exists s', outputs. auto.
Qed.

(** A load, then any number of ticks. *)
Theorem wasm_load_run_sound_w : forall fuel p W kl ks s g m lim hp base img F sf st evs g' m',
  wasm_compile_w fuel p = Some W ->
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
  destruct (wasm_load_sound_w fuel p W s g m lim hp base img kl F sf st
    Comp Sorted States Loadable G0 El Enc Agree Gap Bound Load) as [Stack Holds].
  split; [exact Stack |].
  exact (wasm_run_sound_w fuel p W ks Comp Es evs s _ _ g' m' Holds Run).
Qed.

End RunW.

Timeout 300 Print Assumptions wasm_compile_w_sts.
Timeout 300 Print Assumptions proved_st_heads.
Timeout 300 Print Assumptions load_genw_ready_st.
Timeout 300 Print Assumptions wasm_load_sound_w.
Timeout 300 Print Assumptions wasm_run_sound_w.
Timeout 300 Print Assumptions wasm_load_run_sound_w.
