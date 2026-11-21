(** * The skip path's Wasm step, composed but for the prefix's provenance (#257)

    [wasm_compile_w]: the skip path's module ([GirSkipWTagged.genwx_checked]'s
    code compiled by [GirWasmKeepView.compile_carried_v] at the proved
    library [WasmLib.proved_lib_st], flat schemas only: a program whose
    cached heads have list columns is refused, as [deep_keep] is not
    proved). Its step theorem [wasm_step_sound_w] and the per-step
    [step_tick_sound_w] are composed from the generic step theorems:
    - [GirWasmCarriedStepV.step_sound_v] at [step_pre_w], with genw's plan
      ([GirWasmSkipWStep.step_plan_w], [plan_ni_w]);
    - its suffix [GirWasmCarriedSuffixView.step_suffix_save_view_fr] with
      [GirWasmSkipWTables.step_tables_arrays_w];
    - the GIR side [GirSkipWTagged.genwx_tagged_tick_spec].
    The one obligation left is the Section hypothesis
    [step_prefix_tables_w] ([prefix_tables_v] for genw's prefix: each next
    table's array fresh or the view of its own carried rows, the arrays
    apart, other values and outputs outside them), so after the Section
    the theorems take it as an explicit argument. Not here either: the
    load of the module (#257 step 5). *)
From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Sorted.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Order Expr Rules Plan Gir GirGen GirCarried GirInPlace GirFrame GirSkip GirSkipW GirIndex
  WasmSub WasmCodec GirWasm GirWasmProof GirWasmSim GirWasmFoot GirWasmTick
  GirWasmCarried GirWasmCarriedOwn GirWasmCarriedIns GirWasmCarriedStep GirWasmCarriedStepObl
  GirWasmCarriedSuffixTab GirWasmCarriedStateful GirWasmCarriedHost
  WasmLib WasmLibStFoot Carried GirServer CompilerCertificate GirWasmEntry GirWasmEndToEnd
  GirWasmKeepView GirWasmCarriedStepV GirWasmCarriedSuffixView
  GirWasmLibCongr GirSkipWTagged GirWasmSkipWStep GirWasmSkipWTables.
Import ListNotations.
Local Open Scope N_scope.
Set Default Timeout 60.

Definition wasm_compile_w (fuel : nat) (p : prog) : option wasm_program :=
  match genwx_checked fuel p with
  | Some k =>
      match relation_schemas (ix_prog p) (gk_rels k), genwx_sts p, relation_schemas (ix_prog p) (gk_outs k) with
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

Lemma wasm_compile_w_inv : forall fuel p W, wasm_compile_w fuel p = Some W ->
  wp_fuel W = fuel /\ wp_prog W = p /\
  genwx_checked fuel p = Some (wp_code W) /\
  forallb (forallb GirWasm.flat_col) (wp_sts W) = true /\
  compile_carried_v proved_lib_st (gk_step (wp_code W)) (gk_load (wp_code W)) (gk_dump (wp_code W))
    (wp_ins W) (wp_sts W) (wp_sts W) (wp_rows W) = Some (wp_module W).
Proof.
  intros fuel p W H. unfold wasm_compile_w in H.
  destruct (genwx_checked fuel p) as [k|] eqn:Gen; [| discriminate].
  destruct (relation_schemas (ix_prog p) (gk_rels k)) as [ins|]; [| discriminate].
  destruct (genwx_sts p) as [sts|]; [| discriminate].
  destruct (relation_schemas (ix_prog p) (gk_outs k)) as [outs|]; [| discriminate].
  destruct (forallb (forallb GirWasm.flat_col) sts) eqn:Flat; [| discriminate].
  destruct (compile_carried_v proved_lib_st (gk_step k) (gk_load k) (gk_dump k) ins sts sts (outs ++ sts ++ sts))
    as [M|] eqn:Comp; [| discriminate].
  injection H as <-. cbn. repeat split; assumption || reflexivity.
Qed.

(** The carried tables stand for the state and the instance is ready. *)
Definition holds_w (W : wasm_program) (s : db) (g : list val) (m : mem) : Prop :=
  exists rows, crepwr (wp_fuel W) (wp_prog W) (map GA rows) s /\
    carried_ready (wp_module W) (wp_sts W) rows g m.

Lemma holds_w_host : forall W s g m g' m',
  holds_w W s g m -> host_writes g m g' m' -> holds_w W s g' m'.
Proof.
  intros W s g m g' m' (rows & Rep & Ready) (hp & top & tail & hp' & -> & -> & Le & Same & A).
  exists rows. split; [exact Rep |].
  exact (carried_ready_host _ _ _ hp top tail m hp' m' Ready Same A Le).
Qed.

Section W.

(** The obligation left (#257 step c): genw's prefix provenance. *)
Hypothesis step_prefix_tables_w : forall q p F s st hp G vs ws,
  step_pre_w proved_lib_st q -> plan_static proved_lib_st q p ->
  step_reached q p F (cp_ip p ++ cp_prefix p) s st ->
  run_defs (map raw_rows (si_facts q) ++ tagged (si_rows q)) (gp_defs (gk_step (si_gc q))) = Some G ->
  gevals G [] (cp_es p) = Some vs -> st = rev ws ->
  minv proved_lib_st (heap_base (List.length (si_sts q))) (si_module q) (cp_cE p) (cp_Gs p) [] G []
    (List.length (c_locals (cp_c1 p))) hp s ->
  prefix_tables_v q p G vs ws s hp.

Lemma w_suffix_save : forall q p F s st, step_pre_w proved_lib_st q -> plan_static proved_lib_st q p ->
  prefix_ready proved_lib_st q p s st ->
  step_reached q p F (cp_ip p ++ cp_prefix p) s st ->
  wp (si_module q) (exec F (si_module q)) (cp_suffix p) s st (fun s' st' =>
    (st' = [] /\ exists rd tabs rows h hp, suffix_ready q p rd tabs rows h hp s' /\
      suffix_bound q p rd rows h hp s') /\ suffix_frame q s s').
Proof.
  exact (step_suffix_save_view_fr proved_lib_st proved_lib_st_ok proved_lib_st_okF proved_lib_st_no_insertion
    genwx_checked crepwr (step_tables_arrays_w proved_lib_st proved_lib_st_arr_type) step_prefix_tables_w).
Qed.

Theorem step_sound_w : forall q F s st, step_pre_w proved_lib_st q -> si_v q = true ->
  invoke F (si_module q) (si_entry q) [V32 (Z.of_nat (si_base q))] (si_globals q) (si_mem q) = ONormal s st ->
  step_result q s st.
Proof.
  exact (step_sound_v proved_lib_st proved_lib_st_ok proved_lib_st_okF genwx_checked crepwr
    (step_plan_w proved_lib_st (lib_ok_ni_of alloc proved_lib_st proved_lib_st_ok)) (plan_ni_w proved_lib_st)
    w_suffix_save).
Qed.

(** The skip path's step: [GirWasmCarriedStepV.step_tick_sound_v]'s
    statement for genw's code, on the inputs without index facts. *)
Theorem step_tick_sound_w : forall q F s st state inputs,
  step_pre_w proved_lib_st q -> si_v q = true -> crepwr (si_fuel q) (si_prog q) (map GA (si_rows q)) state ->
  si_facts q = split_rels (gk_rels (si_gc q)) (norm (ix_strip inputs)) ->
  invoke F (si_module q) (si_entry q) [V32 (Z.of_nat (si_base q))] (si_globals q) (si_mem q) = ONormal s st ->
  exists rd tabs rows h state' adds dels outputs,
    genc_tick (si_gc q) (tagged (si_rows q)) (ix_strip inputs) = Some (tabs, adds, dels, outputs) /\
    tick (si_fuel q) (si_prog q) state inputs = Some (state', outputs) /\
    crepwr (si_fuel q) (si_prog q) (map GA rows) state' /\
    adds = Rules.fresh state' state /\ dels = Rules.fresh state state' /\
    st = [V32 (Z.of_N h)] /\ carried_ready (si_module q) (si_sts q) rows (s_globals s) (s_mem s) /\
    decode_rels (getm (s_mem s)) (si_outs q) (N.to_nat h) =
      (if wc_oks (si_outs q) rd then Some rd else None) /\
    outputs = facts_of (gk_outs (si_gc q)) (firstn (List.length (gk_outs (si_gc q))) rd) /\
    adds = facts_of (gk_states (si_gc q))
      (firstn (List.length (gk_states (si_gc q))) (skipn (List.length (gk_outs (si_gc q))) rd)) /\
    dels = facts_of (gk_states (si_gc q))
      (skipn (List.length (gk_outs (si_gc q)) + List.length (gk_states (si_gc q))) rd).
Proof.
  intros q F s st state inputs Pre V Rep Facts Run.
  destruct (step_sound_w q F s st Pre V Run) as (rd & tabs & rows & h & Eval & Erase & Stack & Ready & Decode).
  set (adds := facts_of (gk_states (si_gc q))
    (firstn (List.length (gk_states (si_gc q))) (skipn (List.length (gk_outs (si_gc q))) rd))).
  set (dels := facts_of (gk_states (si_gc q))
    (skipn (List.length (gk_outs (si_gc q)) + List.length (gk_states (si_gc q))) rd)).
  set (outputs := facts_of (gk_outs (si_gc q)) (firstn (List.length (gk_outs (si_gc q))) rd)).
  assert (Tick : genc_tick (si_gc q) (tagged (si_rows q)) (ix_strip inputs) = Some (tabs, adds, dels, outputs)).
  { unfold genc_tick. rewrite <- Facts, Eval. reflexivity. }
  destruct (genwx_tagged_tick_spec (si_fuel q) (si_prog q) (si_gc q) (si_rows q) state inputs
    tabs adds dels outputs (proj1 Pre) Rep Tick) as (state' & T & R & A & D).
  exists rd, tabs, rows, h, state', adds, dels, outputs.
  split; [exact Tick |]. split; [exact T |]. split; [rewrite <- Erase; exact R |]. auto 12.
Qed.

(** [GirWasmEndToEndV.wasm_step_sound_v] for [wasm_compile_w]: the host
    encodes the inputs without index facts ([ix_strip]). *)
Theorem wasm_step_sound_w : forall fuel p W s g m g' m' inputs base img k F sf st hp' top,
  wasm_compile_w fuel p = Some W ->
  holds_w W s g m -> host_writes g m g' m' ->
  nth_error g' 0 = Some (V32 (Z.of_N hp')) -> nth_error g' 1 = Some (V32 (Z.of_N top)) ->
  find_export step_name (wm_exports (wp_module W)) = Some (EFunc k) ->
  encode_rels (wp_ins W) (split_rels (gk_rels (wp_code W)) (norm (ix_strip inputs))) base = Some img ->
  wc_agrees (getm m') base img ->
  top <= N.of_nat base -> N.of_nat (base + List.length img) <= hp' ->
  invoke F (wp_module W) k [V32 (Z.of_nat base)] g' m' = ONormal sf st ->
  exists s' outputs h,
    tick fuel p s inputs = Some (s', outputs) /\
    st = [V32 (Z.of_N h)] /\
    holds_w W s' (s_globals sf) (s_mem sf) /\
    forall rd, decode_rels (getm (s_mem sf)) (wp_rows W) (N.to_nat h) = Some rd ->
      outputs = facts_of (gk_outs (wp_code W)) (firstn (List.length (gk_outs (wp_code W))) rd) /\
      Rules.fresh s' s = facts_of (gk_states (wp_code W))
        (firstn (List.length (gk_states (wp_code W))) (skipn (List.length (gk_outs (wp_code W))) rd)) /\
      Rules.fresh s s' = facts_of (gk_states (wp_code W))
        (skipn (List.length (gk_outs (wp_code W)) + List.length (gk_states (wp_code W))) rd).
Proof.
  intros fuel p W s g m g' m' inputs base img k F sf st hp' top
    Comp Holds Host G0 G1 Export Enc Agree Gap Bound Run.
  destruct (wasm_compile_w_inv _ _ _ Comp) as (Ef & Ep & Gen & Flat & Module).
  pose proof (holds_w_host W s g m g' m' Holds Host) as (rows & Rep & Ready).
  destruct Host as (hp0 & top0 & tail & hp1 & _ & Eg' & _ & _ & _).
  subst g'. cbn in G0, G1. injection G0 as E0. injection G1 as E1.
  apply N2Z.inj in E0, E1. subst hp1 top0.
  set (q := Build_step_input fuel p (wp_code W) (wp_ins W) (wp_sts W) (wp_rows W) (wp_module W)
    rows (split_rels (gk_rels (wp_code W)) (norm (ix_strip inputs))) base img hp' top tail m' k true).
  rewrite Ef, Ep in Rep.
  assert (Pre : step_pre_w proved_lib_st q).
  { unfold step_pre_w, step_pre_by.
    split; [exact Gen |]. split; [exact Module |]. split; [exact Export |].
    split; [exact Ready |]. split; [exact Flat |]. split; [exact Enc |].
    split; [exact Agree |]. split; [exact Bound |]. split; [exact Gap |].
    exists s, (ix_strip inputs). split; [exact Rep | reflexivity]. }
  assert (Run' : invoke F (si_module q) (si_entry q) [V32 (Z.of_nat (si_base q))]
    (si_globals q) (si_mem q) = ONormal sf st) by exact Run.
  destruct (step_tick_sound_w q F sf st s inputs Pre eq_refl Rep eq_refl Run')
    as (rd & tabs & rows' & h & s' & adds & dels & outputs & _ & Tick & Rep' & Ea & Ed &
      Stack & Ready' & Decode & Eo & Ea' & Ed').
  exists s', outputs, h.
  split; [exact Tick |]. split; [exact Stack |]. split.
  - exists rows'. rewrite Ef, Ep. split; [exact Rep' | exact Ready'].
  - intros rd0 Dec. cbn [q si_outs si_gc] in Decode, Eo, Ea', Ed'.
    rewrite Dec in Decode.
    destruct (wc_oks (wp_rows W) rd); [| discriminate Decode].
    injection Decode as ->. subst adds dels. auto.
Qed.

End W.

Timeout 300 Print Assumptions wasm_compile_w_inv.
Timeout 300 Print Assumptions step_sound_w.
Timeout 300 Print Assumptions step_tick_sound_w.
Timeout 300 Print Assumptions wasm_step_sound_w.
