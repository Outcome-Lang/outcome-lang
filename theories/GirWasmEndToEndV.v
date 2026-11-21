(** * The keep-view variant of the carried Wasm backend: the step, closed

    [GirWasmEndToEnd]'s step theorems for the module
    [GirWasmKeepView.compile_carried_v] emits (the keep-view epilogue:
    an array result on its own step-start rows keeps its low-water word),
    on genh's code at the proved library [WasmLib.proved_lib_st]:
    [wasm_compile_v] is [wasm_compile] with [compile_carried_v] (the dump
    on the carried schemas).

    Composed from [GirWasmCarriedStepV.step_tick_sound_v] /
    [step_gst_sound_v] with the suffix proof
    [GirWasmCarriedSuffixTab.step_suffix_save_tab_fr] (its boundary and
    frame) and the two generated obligations [proved_st_tables_arrays] and
    [proved_st_prefix_tables], as GirWasmEndToEnd composes
    [step_tick_sound]. [holds] and [host_writes] are GirWasmEndToEnd's.

    The load: [wasm_load_sound_v], from
    [GirWasmCarriedLoadClose.load_genh_ready_lib_v] at the keep-view
    variant (its [load] is [cload]'s, as [compile_carried]'s: the load
    proofs read the module through [GirWasmCarriedLoad.load_shape]).
    genw's code is GirWasmEndToEndW's (#257). *)
From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Sorted.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Order Expr Rules Plan Gir GirGen GirCarried GirInPlace GirFrame
  WasmSub WasmCodec GirWasm GirWasmProof GirWasmSim GirWasmFoot GirWasmTick
  GirWasmCarried GirWasmCarriedOwn GirWasmCarriedIns GirWasmCarriedStep GirWasmCarriedStepObl
  GirWasmCarriedSuffixTab GirWasmCarriedStateful GirWasmCarriedStateShape
  GirWasmCarriedStateOutputs GirWasmCarriedHost
  WasmLib WasmLibStFoot Carried GirServer CompilerCertificate GirWasmEntry GirWasmEndToEnd
  GirWasmKeepView GirWasmCarriedStepV GirWasmCarriedLoadReady GirWasmCarriedLoadClose GirWasmLibCongr.
Import ListNotations.
Local Open Scope N_scope.
Set Default Timeout 60.

Definition wasm_compile_v (fuel : nat) (p : prog) : option wasm_program :=
  match genh_checked fuel p with
  | Some k =>
      match relation_schemas p (gk_rels k), relation_schemas p (gk_states k), relation_schemas p (gk_outs k) with
      | Some ins, Some sts, Some outs =>
          if forallb (forallb GirWasm.flat_col) sts then
            match compile_carried_v proved_lib_st (gk_step k) (gk_load k) (gk_dump k) ins sts sts (outs ++ sts ++ sts) with
            | Some M => Some (mk_wasm_program fuel p k ins sts outs M)
            | None => None
            end
          else None
      | _, _, _ => None
      end
  | None => None
  end.

Lemma wasm_compile_v_inv : forall fuel p W, wasm_compile_v fuel p = Some W ->
  wp_fuel W = fuel /\ wp_prog W = p /\
  genh_checked fuel p = Some (wp_code W) /\
  forallb (forallb GirWasm.flat_col) (wp_sts W) = true /\
  compile_carried_v proved_lib_st (gk_step (wp_code W)) (gk_load (wp_code W)) (gk_dump (wp_code W))
    (wp_ins W) (wp_sts W) (wp_sts W) (wp_rows W) = Some (wp_module W).
Proof.
  intros fuel p W H. unfold wasm_compile_v in H.
  destruct (genh_checked fuel p) as [k|] eqn:Gen; [| discriminate].
  destruct (relation_schemas p (gk_rels k)) as [ins|]; [| discriminate].
  destruct (relation_schemas p (gk_states k)) as [sts|]; [| discriminate].
  destruct (relation_schemas p (gk_outs k)) as [outs|]; [| discriminate].
  destruct (forallb (forallb GirWasm.flat_col) sts) eqn:Flat; [| discriminate].
  destruct (compile_carried_v proved_lib_st (gk_step k) (gk_load k) (gk_dump k) ins sts sts (outs ++ sts ++ sts))
    as [M|] eqn:Comp; [| discriminate].
  injection H as <-. cbn. repeat split; assumption || reflexivity.
Qed.

(** ** The proved library's load *)

Definition load_genh_ready_st_v :=
  load_genh_ready_lib_v proved_lib_st flat_schema (lib_ok_ni_of _ _ proved_lib_st_ok) (lib_okF_ni_of _ _ proved_lib_st_okF)
    proved_lib_st_arr_list (fun its H => H) true.

(** [GirWasmEndToEnd.wasm_load_sound] for [wasm_compile_v]. *)
Theorem wasm_load_sound_v : forall fuel p W s g m lim hp base img k F sf st,
  wasm_compile_v fuel p = Some W ->
  StronglySorted flt s -> (forall f, In f s -> In (fst f) (states_of p)) ->
  loadable_at W g m lim -> nth_error g 0 = Some (V32 (Z.of_N hp)) ->
  find_export load_name (wm_exports (wp_module W)) = Some (EFunc k) ->
  encode_rels (wp_sts W) (split_rels (gk_states (wp_code W)) s) base = Some img ->
  wc_agrees (getm m) base img ->
  lim <= N.of_nat base -> N.of_nat (base + List.length img) <= hp ->
  invoke F (wp_module W) k [V32 (Z.of_nat base)] g m = ONormal sf st ->
  st = [V32 0] /\ holds W s (s_globals sf) (s_mem sf).
Proof.
  intros fuel p W s g m lim hp base img k F sf st Comp Sorted States Loadable G0 Export Enc Agree Gap Bound Run.
  destruct (wasm_compile_v_inv _ _ _ Comp) as (Ef & Ep & Gen & Flat & Module).
  destruct Loadable as (hp0 & z1 & tail & -> & A & Le & Base & Data0).
  cbn in G0. injection G0 as E0. apply N2Z.inj in E0. subst hp0.
  assert (Data : Forall (fun d => data_ok (d_offset d) (d_bytes d) (mem_bytes m) hp) (wm_data (wp_module W))).
  { eapply Forall_impl; [| exact Data0]. intros d Hd.
    exact (data_ok_mono _ _ _ _ lim hp (conj (fun x _ => eq_refl) Le) Hd). }
  assert (Genh : genh fuel p = Some (wp_code W)).
  { unfold genh_checked in Gen. destruct (genh fuel p) as [g'|]; [| discriminate].
    destruct (_ && _); [| discriminate]. exact Gen. }
  destruct (genh_okA _ _ _ Genh) as (_ & _ & Ld & Lm & Dd & Dm).
  set (q := Build_load_input fuel p (wp_code W) (wp_ins W) (wp_sts W) (wp_rows W) (wp_module W)
    s base img hp z1 tail m k).
  assert (Base' : heap_base (List.length (wp_sts W)) <= N.of_nat base) by lia.
  assert (Pre : load_pre_by genh true proved_lib_st q).
  { unfold load_pre_by, compile_var. cbn [q li_fuel li_prog li_gc li_ins li_sts li_outs li_module li_state li_base
      li_image li_hp li_z1 li_tail li_mem li_entry]. unfold li_globals.
    cbn [li_hp li_z1 li_tail]. auto 20. }
  destruct (load_genh_ready_st_v q F sf st Pre Run) as (rows & top & Load & Rep & Stack & Ready & _).
  split; [exact Stack |]. exists rows. rewrite Ep. split; [exact Rep | exact Ready].
Qed.

(** ** The proved library's step *)

Definition proved_st_suffix_save_v :=
  step_suffix_save_tab_fr proved_lib_st proved_lib_st_ok proved_lib_st_okF
    proved_lib_st_no_insertion proved_st_tables_arrays proved_st_prefix_tables.

Definition step_tick_sound_st_v :=
  step_tick_sound_v proved_lib_st proved_lib_st_ok proved_lib_st_okF proved_st_suffix_save_v.

Definition step_gst_sound_st_v :=
  step_gst_sound_v proved_lib_st proved_lib_st_ok proved_lib_st_okF proved_st_suffix_save_v.

(** ** Step *)

(** [GirWasmEndToEnd.wasm_step_sound] for [wasm_compile_v]. *)
Theorem wasm_step_sound_v : forall fuel p W s g m g' m' inputs base img k F sf st hp' top,
  wasm_compile_v fuel p = Some W ->
  holds W s g m -> host_writes g m g' m' ->
  nth_error g' 0 = Some (V32 (Z.of_N hp')) -> nth_error g' 1 = Some (V32 (Z.of_N top)) ->
  find_export step_name (wm_exports (wp_module W)) = Some (EFunc k) ->
  encode_rels (wp_ins W) (split_rels (gk_rels (wp_code W)) (norm inputs)) base = Some img ->
  wc_agrees (getm m') base img ->
  top <= N.of_nat base -> N.of_nat (base + List.length img) <= hp' ->
  invoke F (wp_module W) k [V32 (Z.of_nat base)] g' m' = ONormal sf st ->
  exists s' outputs h,
    tick fuel p s inputs = Some (s', outputs) /\
    st = [V32 (Z.of_N h)] /\
    holds W s' (s_globals sf) (s_mem sf) /\
    forall rd, decode_rels (getm (s_mem sf)) (wp_rows W) (N.to_nat h) = Some rd ->
      outputs = facts_of (gk_outs (wp_code W)) (firstn (List.length (gk_outs (wp_code W))) rd) /\
      Rules.fresh s' s = facts_of (gk_states (wp_code W))
        (firstn (List.length (gk_states (wp_code W))) (skipn (List.length (gk_outs (wp_code W))) rd)) /\
      Rules.fresh s s' = facts_of (gk_states (wp_code W))
        (skipn (List.length (gk_outs (wp_code W)) + List.length (gk_states (wp_code W))) rd).
Proof.
  intros fuel p W s g m g' m' inputs base img k F sf st hp' top
    Comp Holds Host G0 G1 Export Enc Agree Gap Bound Run.
  destruct (wasm_compile_v_inv _ _ _ Comp) as (Ef & Ep & Gen & Flat & Module).
  pose proof (holds_host W s g m g' m' Holds Host) as (rows & Rep & Ready).
  destruct Host as (hp0 & top0 & tail & hp1 & _ & Eg' & _ & _ & _).
  subst g'. cbn in G0, G1. injection G0 as E0. injection G1 as E1.
  apply N2Z.inj in E0, E1. subst hp1 top0.
  set (q := Build_step_input fuel p (wp_code W) (wp_ins W) (wp_sts W) (wp_rows W) (wp_module W)
    rows (split_rels (gk_rels (wp_code W)) (norm inputs)) base img hp' top tail m' k true).
  rewrite Ep in Rep.
  assert (Pre : step_pre proved_lib_st q).
  { unfold step_pre.
    split; [exact Gen |]. split; [exact Module |]. split; [exact Export |].
    split; [exact Ready |]. split; [exact Flat |]. split; [exact Enc |].
    split; [exact Agree |]. split; [exact Bound |]. split; [exact Gap |].
    exists s, inputs. split; [exact Rep | reflexivity]. }
  assert (Run' : invoke F (si_module q) (si_entry q) [V32 (Z.of_nat (si_base q))]
    (si_globals q) (si_mem q) = ONormal sf st) by exact Run.
  destruct (step_tick_sound_st_v q F sf st s inputs Pre eq_refl Rep eq_refl Run')
    as (rd & tabs & rows' & h & s' & adds & dels & outputs & _ & Tick & _ & Rep' & Ea & Ed &
      Stack & Ready' & Decode & Eo & Ea' & Ed').
  exists s', outputs, h.
  split; [exact Tick |]. split; [exact Stack |]. split.
  - exists rows'. rewrite Ep. split; [exact Rep' | exact Ready'].
  - intros rd0 Dec. cbn [q si_outs si_gc] in Decode, Eo, Ea', Ed'.
    rewrite Dec in Decode.
    destruct (wc_oks (wp_rows W) rd); [| discriminate Decode].
    injection Decode as ->. subst adds dels. auto.
Qed.

(** Any number of ticks, as [GirWasmEndToEnd.wasm_run_sound]. *)
Theorem wasm_run_sound_v : forall fuel p W k,
  wasm_compile_v fuel p = Some W ->
  find_export step_name (wm_exports (wp_module W)) = Some (EFunc k) ->
  forall evs s g m g' m', holds W s g m -> wasm_run W k g m evs g' m' ->
  exists s_end, ticks_agree fuel p (wp_code W) s evs s_end /\ holds W s_end g' m'.
Proof.
  intros fuel p W k Comp Export evs.
  induction evs as [|[inputs rd] rest IH]; intros s g m g' m' Holds Run.
  - inversion Run; subst. exists s. split; [reflexivity | exact Holds].
  - inversion Run as [| g0 m0 g1 m1 hp1 top inputs0 base img F sf h rd0 rest0 g2 m2
      Host G0 G1 Enc Agree Gap Bound Call Dec Rest]; subst.
    destruct (wasm_step_sound_v fuel p W s g m g1 m1 inputs base img k F sf _ hp1 top
      Comp Holds Host G0 G1 Export Enc Agree Gap Bound Call)
      as (s' & outputs & h' & Tick & Stack & Holds' & Rows).
    injection Stack as Eh. apply N2Z.inj in Eh. subst h'.
    destruct (Rows rd Dec) as (Eo & Ea & Ed).
    destruct (IH s' _ _ g' m' Holds' Rest) as (s_end & Agree' & HoldsEnd).
    exists s_end. split; [| exact HoldsEnd].
    cbn [ticks_agree]. exists s', outputs. auto.
Qed.

(** The server's state, as [GirWasmEndToEnd.wasm_step_gst]. *)
Theorem wasm_step_gst_v : forall fuel p W g m g' m' rows inputs base img k F sf st hp' top c own t,
  wasm_compile_v fuel p = Some W ->
  carried_ready (wp_module W) (wp_sts W) rows g m -> host_writes g m g' m' ->
  nth_error g' 0 = Some (V32 (Z.of_N hp')) -> nth_error g' 1 = Some (V32 (Z.of_N top)) ->
  find_export step_name (wm_exports (wp_module W)) = Some (EFunc k) ->
  encode_rels (wp_ins W) (split_rels (gk_rels (wp_code W)) (norm inputs)) base = Some img ->
  wc_agrees (getm m') base img ->
  top <= N.of_nat base -> N.of_nat (base + List.length img) <= hp' ->
  gst_ok c -> gs_mode c = Some (wp_code W, KH) ->
  gst_tabs c (wp_code W) own = Some t -> pre KH t = tagged rows ->
  fuel = cst_fuel (gs_c c) -> p = cst_prog (gs_c c) ->
  invoke F (wp_module W) k [V32 (Z.of_nat base)] g' m' = ONormal sf st ->
  exists sp outputs,
    gst_tick c own inputs = Some (sp, outputs) /\ gst_ok (gp_new sp) /\ step_ok (gp_step sp) /\
    tick fuel p (cst_db (gs_c c)) inputs = Some (cst_db (gs_c (gp_new sp)), outputs).
Proof.
  intros fuel p W g m g' m' rows inputs base img k F sf st hp' top c own t
    Comp Ready Host G0 G1 Export Enc Agree Gap Bound Ok Mode Tabs Tag Fuel Prog Run.
  destruct (wasm_compile_v_inv _ _ _ Comp) as (Ef & Ep & Gen & Flat & Module).
  destruct Host as (hp0 & top0 & tail & hp1 & Eg & Eg' & Le & Same & A).
  subst g g'. pose proof (carried_ready_host _ _ _ hp0 top0 tail m hp1 m' Ready Same A Le) as Ready'.
  cbn in G0, G1. injection G0 as E0. injection G1 as E1.
  apply N2Z.inj in E0, E1. subst hp1 top0.
  set (q := Build_step_input fuel p (wp_code W) (wp_ins W) (wp_sts W) (wp_rows W) (wp_module W)
    rows (split_rels (gk_rels (wp_code W)) (norm inputs)) base img hp' top tail m' k true).
  pose proof (gst_tabs_ok c (wp_code W) KH own t Ok Mode Tabs) as TabsOk. cbn [gtabs_ok] in TabsOk.
  assert (Rep : crep p (map GA rows) (cst_db (gs_c c))).
  { rewrite Prog. cbn [pre] in Tag. unfold retag, retag_ref in Tag.
    apply tagged_inj in Tag. rewrite <- Tag, (retag_rows _ _ _ TabsOk). exact TabsOk. }
  assert (Pre : step_pre proved_lib_st q).
  { unfold step_pre.
    split; [exact Gen |]. split; [exact Module |]. split; [exact Export |].
    split; [exact Ready' |]. split; [exact Flat |]. split; [exact Enc |].
    split; [exact Agree |]. split; [exact Bound |]. split; [exact Gap |].
    exists (cst_db (gs_c c)), inputs. split; [exact Rep | reflexivity]. }
  assert (Run' : invoke F (si_module q) (si_entry q) [V32 (Z.of_nat (si_base q))]
    (si_globals q) (si_mem q) = ONormal sf st) by exact Run.
  destruct (step_gst_sound_st_v q F sf st c own t inputs Pre eq_refl Ok Mode Tabs Tag Fuel Prog eq_refl Run')
    as [_ (sp & outputs & E & Ok' & Step & Tick)].
  exists sp, outputs. auto.
Qed.

Timeout 300 Print Assumptions wasm_compile_v_inv.
Timeout 300 Print Assumptions load_genh_ready_st_v.
Timeout 300 Print Assumptions wasm_load_sound_v.
Timeout 300 Print Assumptions step_tick_sound_st_v.
Timeout 300 Print Assumptions step_gst_sound_st_v.
Timeout 300 Print Assumptions wasm_step_sound_v.
Timeout 300 Print Assumptions wasm_run_sound_v.
Timeout 300 Print Assumptions wasm_step_gst_v.
