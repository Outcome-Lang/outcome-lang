(** * End-to-end cross-tick soundness of carried-state artifact certificates

    Composes:
    1. [ArtifactTranslation.carried_artifact_translation_program]: certificate
       acceptance implies the exact [GirWasmEndToEndReclaim.wasm_compile_r]
       carried-state module plus the host's ["ctop"] export (global 1) and exact
       [WasmSubEncode.encode] bytes;
    2. [GirWasmExport] + [GirWasmEndToEndReclaim.wasm_load_sound_r] and
       [wasm_run_sound_r]: loading the initial state and executing any sequence
       of [step] and [reclaim] calls on the exact certified module keeps carried
       state across ticks and agrees tick-by-tick with [Rules.tick];
    3. [Props.tick_props], [Temporal.tick_next], [Static.tick_keys], and
       [Answers.tick_answers]: every tick along the multi-tick Wasm run
       preserves all declared [always] invariants, [always next] cross-tick
       properties, state and derived/output keys, and [answers] obligations. *)
From Stdlib Require Import List Bool String ZArith NArith Sorting.Sorted.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Rules Safety Semantics Outcomes Props Temporal Static Answers
  GirGen GirCarried WasmSub WasmSubEncode WasmCodec GirWasm GirWasmTick GirWasmReclaim GirWasmExport GirWasmEntry
  GirWasmEndToEnd GirWasmEndToEndReclaim ArtifactTranslation.
Import ListNotations.

Definition with_ctop (W : wasm_program) : wasm_program :=
  mk_wasm_program (wp_fuel W) (wp_prog W) (wp_code W) (wp_ins W) (wp_sts W) (wp_outs W)
    (add_export (wp_module W) ("ctop"%string, EGlobal 1)).

Lemma reference_carried_eq_ctop fuel p :
  reference_carried_program fuel p = option_map with_ctop (wasm_compile_st_r fuel p).
Proof.
  unfold reference_carried_program, wasm_compile_st_r, wasm_compile_r_b, wasm_compile_st, with_carried_host, with_reclaim, with_ctop, option_map.
  destruct (wasm_compile_b false fuel p) as [W|]; [|reflexivity].
  destruct (add_reclaim (wp_module W) (wp_sts W)); reflexivity.
Qed.

Lemma holds_ctop W s g m : holds (with_ctop W) s g m <-> holds W s g m.
Proof. reflexivity. Qed.

Lemma loadable_at_ctop W g m lim : loadable_at (with_ctop W) g m lim <-> loadable_at W g m lim.
Proof. reflexivity. Qed.

Lemma wasm_run_r_ctop W ks kr g0 m0 evs g' m' :
  wasm_run_r (with_ctop W) ks kr g0 m0 evs g' m' ->
  wasm_run_r W ks kr g0 m0 evs g' m'.
Proof.
  intro H.
  induction H as [g m
    | g m g1 m1 hp1 top inputs base img F sf h rd rest g' m' Host G0 G1 Enc Agree Gap Bound Call Dec Rest IH
    | g m g1 m1 F sf st evs g' m' Host Call Rest IH].
  - constructor.
  - eapply rr_tick; eauto.
    cbn [with_ctop wp_module] in Call.
    rewrite invoke_add_export in Call. exact Call.
  - eapply rr_reclaim; eauto.
    cbn [with_ctop wp_module] in Call.
    rewrite invoke_add_export in Call. exact Call.
Qed.

(** Valid inputs for one tick under the program's declared input premises
    (enforced by the host on every tick). *)
Definition tick_inputs_valid (p : prog) (I : props) (KI : list (rel * list nat)) (inp : db) : Prop :=
  db_ok (decls p) inp /\
  (forall f, In f inp -> has_role (decls p) Input f = true) /\
  (forall f, In f inp -> inv_fact I (in_db inp) f) /\
  (forall r k, In (r, k) KI -> key_holds (in_db inp) r k /\ role_of (decls p) r = Some Input).

(** Valid state under the program's declared state invariants and keys. *)
Definition state_valid (p : prog) (I : props) (Ks : list (rel * list nat)) (st : db) : Prop :=
  db_ok (decls p) st /\
  (forall f, In f st -> has_role (decls p) State f = true) /\
  (forall f, In f st -> inv_fact I (in_db st) f) /\
  (forall r k, In (r, k) Ks -> key_holds (in_db st) r k).

(** Cross-tick semantic guarantee along every tick of a multi-tick Wasm trace. *)
Fixpoint cross_tick_trace_ok (fuel : nat) (p : prog) (g : gcodec)
    (I N : props) (Ks Kd : list (rel * list nat))
    (A : list (rel * nat * list (rel * nat)))
    (s : db) (evs : list (db * list (list (list value)))) (s_end : db) : Prop :=
  match evs with
  | [] => s = s_end /\ state_valid p I Ks s
  | (inp, rd) :: rest =>
      exists s' out d,
        tick fuel p s inp = Some (s', out) /\
        run_strata fuel (strata p) (add_facts inp s) = Some d /\
        (* Wasm-decoded outputs and state deltas agree exactly with [tick] *)
        out = facts_of (gk_outs g) (firstn (List.length (gk_outs g)) rd) /\
        Rules.fresh s' s = facts_of (gk_states g)
          (firstn (List.length (gk_states g)) (skipn (List.length (gk_outs g)) rd)) /\
        Rules.fresh s s' = facts_of (gk_states g)
          (skipn (List.length (gk_outs g) + List.length (gk_states g)) rd) /\
        (* Cross-tick invariants, next properties, keys, and answers *)
        state_valid p I Ks s' /\
        (forall f, In f out <-> In f d /\ has_role (decls p) Output f = true) /\
        (forall f, In f d -> inv_fact I (in_db d) f) /\
        (forall f, In f s -> In f d) /\
        (forall f, In f inp -> In f d) /\
        (forall f, In f s' -> forall pr, In (fst f, pr) N -> prop_holds (in_db d) pr (snd f)) /\
        (forall r k, In (r, k) Kd -> key_holds (in_db d) r k) /\
        (forall src kr targets qv, In (src, kr, targets) A -> In (src, qv) d ->
          exists t ko hv, In (t, ko) targets /\ In (t, hv) d /\ nth_error hv ko = nth_error qv kr) /\
        cross_tick_trace_ok fuel p g I N Ks Kd A s' rest s_end
  end.

Lemma ticks_agree_cross_tick fuel p g I N KI Ks Kd A :
  wf_prog p = true ->
  props_ok p I = true ->
  next_ok p I N = true ->
  derived_keys_ok p I (KI ++ Ks) Kd = true ->
  state_keys_ok p I (KI ++ Ks ++ Kd) Ks = true ->
  answers_ok p I A = true ->
  forall evs s s_end,
    state_valid p I Ks s ->
    Forall (fun e => tick_inputs_valid p I KI (fst e)) evs ->
    ticks_agree fuel p g s evs s_end ->
    cross_tick_trace_ok fuel p g I N Ks Kd A s evs s_end /\ state_valid p I Ks s_end.
Proof.
  intros Hwf Hok Hn Hdk Hsk Hans evs.
  induction evs as [|[inp rd] rest IH]; intros s s_end Hsv Hinv Hta; cbn [ticks_agree cross_tick_trace_ok] in *.
  - subst s_end. split; [split; [reflexivity | exact Hsv] | exact Hsv].
  - inversion Hinv as [|? ? Hin1 Hinrest]; subst; cbn [fst] in Hin1.
    destruct Hta as (s' & out & Htick & Eo & Ea & Ed & Hrest).
    destruct Hsv as (Hst_ok & Hst_role & Hst_inv & Hst_keys).
    destruct Hin1 as (Hinp_ok & Hinp_role & Hinp_inv & Hinp_keys).
    destruct (tick_sound fuel p s inp s' out Hwf Hst_ok Hinp_ok Htick) as (Hs'_ok & _ & Hs'_role & _).
    destruct (tick_props fuel p I s inp s' out Hwf Hok Hst_ok Hinp_ok Hst_inv Hinp_inv Htick)
      as (Hs'_inv & d & Hrun & Hout_in & Hd_inv).
    destruct (tick_next fuel p I N s inp s' out Hwf Hok Hn Hst_ok Hinp_ok Hst_inv Hinp_inv Htick)
      as (d1 & Hrun1 & Hs_in_d1 & Hinp_in_d1 & Hnext_holds).
    rewrite Hrun in Hrun1; injection Hrun1 as E1; subst d1.
    destruct (tick_keys fuel p I s inp s' out KI Ks Kd Hwf Hok Hst_ok Hinp_ok
                Hst_inv Hinp_inv Hinp_role Hst_role Hinp_keys Hst_keys Hdk Hsk Htick)
      as (d2 & Hrun2 & Hout_iff & Hd_keys & Hs'_keys).
    rewrite Hrun in Hrun2; injection Hrun2 as E2; subst d2.
    destruct (tick_answers fuel p I s inp s' out A Hwf Hok Hst_ok Hinp_ok
                Hst_inv Hinp_inv Hans Htick)
      as (d3 & Hrun3 & _ & _ & Hans_holds).
    rewrite Hrun in Hrun3; injection Hrun3 as E3; subst d3.
    assert (Hsv' : state_valid p I Ks s') by (repeat split; assumption).
    destruct (IH s' s_end Hsv' Hinrest Hrest) as [Htrace Hsv_end].
    split; [|exact Hsv_end].
    exists s', out, d.
    repeat (split; [assumption |]). exact Htrace.
Qed.

(** Loading an initial state into the exact certified carried module (including
    its ["ctop"] export) establishes [holds]. *)
Theorem carried_artifact_load_sound :
  forall fuel p rows k m bytes,
    carried_artifact_translation_check fuel p rows k m bytes = true ->
    exists W,
      reference_carried_program fuel p = Some W /\
      wp_code W = k /\
      wp_module W = m /\
      encode m = Some bytes /\
      forall s g mem0 lim hp base img kl F sf st,
        StronglySorted flt s ->
        (forall f, In f s -> In (fst f) (states_of p)) ->
        loadable_at W g mem0 lim ->
        nth_error g 0 = Some (V32 (Z.of_N hp)) ->
        find_export load_name (wm_exports m) = Some (EFunc kl) ->
        encode_rels (wp_sts W) (split_rels (gk_states k) s) base = Some img ->
        wc_agrees (getm mem0) base img ->
        (lim <= N.of_nat base)%N ->
        (N.of_nat (base + List.length img) <= hp)%N ->
        invoke F m kl [V32 (Z.of_nat base)] g mem0 = ONormal sf st ->
        st = [V32 0] /\ holds W s (s_globals sf) (s_mem sf).
Proof.
  intros fuel p rows k m bytes Hcert.
  destruct (carried_artifact_translation_program _ _ _ _ _ _ Hcert) as (W & Href & Hk & Hm & Henc).
  exists W. split; [exact Href | split; [exact Hk | split; [exact Hm | split; [exact Henc |]]]].
  intros st0 g mem0 lim hp base img kl F sf stk Hsort Hsts Hload Hg0 Hkl Hencr Hag Hgap Hbd Hinv.
  rewrite reference_carried_eq_ctop in Href. unfold option_map in Href.
  destruct (wasm_compile_st_r fuel p) as [W0|] eqn:Hcr; [|discriminate].
  injection Href as <-.
  subst k m. cbn [with_ctop wp_module wp_code wp_sts] in *.
  apply (find_export_app_back load_name "ctop"%string _ _ _ eq_refl) in Hkl.
  rewrite invoke_add_export in Hinv.
  apply loadable_at_ctop in Hload.
  destruct (wasm_load_sound_st_r fuel p W0 st0 g mem0 lim hp base img kl F sf stk
              Hcr Hsort Hsts Hload Hg0 Hkl Hencr Hag Hgap Hbd Hinv) as [Hst Hh].
  split; [exact Hst | apply holds_ctop; exact Hh].
Qed.

(** End-to-end theorem for carried-state cross-tick artifact certificates:
    acceptance of the translation certificate + checked program claims implies
    that ANY multi-tick run of the exact certified Wasm binary (including
    ["ctop"] and [reclaim], across any number of [step] ticks and [reclaim]
    compactions) agrees tick-by-tick with [tick] and preserves all invariants,
    [always next] cross-tick properties, keys, and answers across the trace. *)
Theorem carried_artifact_cross_tick_sound :
  forall fuel p rows k m bytes I N KI Ks Kd A,
    carried_artifact_translation_check fuel p rows k m bytes = true ->
    wf_prog p = true ->
    props_ok p I = true ->
    next_ok p I N = true ->
    derived_keys_ok p I (KI ++ Ks) Kd = true ->
    state_keys_ok p I (KI ++ Ks ++ Kd) Ks = true ->
    answers_ok p I A = true ->
    exists W,
      reference_carried_program fuel p = Some W /\
      wp_code W = k /\
      wp_module W = m /\
      encode m = Some bytes /\
      forall ks kr evs s0 g0 m0 g' m',
        find_export step_name (wm_exports m) = Some (EFunc ks) ->
        find_export reclaim_name (wm_exports m) = Some (EFunc kr) ->
        state_valid p I Ks s0 ->
        holds W s0 g0 m0 ->
        Forall (fun e => tick_inputs_valid p I KI (fst e)) evs ->
        wasm_run_r W ks kr g0 m0 evs g' m' ->
        exists s_end,
          holds W s_end g' m' /\
          state_valid p I Ks s_end /\
          cross_tick_trace_ok fuel p k I N Ks Kd A s0 evs s_end.
Proof.
  intros fuel p rows k m bytes I N KI Ks Kd A Hcert Hwf Hok Hn Hdk Hsk Hans.
  destruct (carried_artifact_translation_program _ _ _ _ _ _ Hcert) as (W & Href & Hk & Hm & Henc).
  exists W. split; [exact Href | split; [exact Hk | split; [exact Hm | split; [exact Henc |]]]].
  intros ks kr evs s0 g0 m0 g' m' Eks Ekr Hsv0 Hholds0 Hinv Hrun.
  rewrite reference_carried_eq_ctop in Href. unfold option_map in Href.
  destruct (wasm_compile_st_r fuel p) as [W0|] eqn:Hcr; [|discriminate].
  injection Href as <-.
  subst k m. cbn [with_ctop wp_module wp_code] in Eks, Ekr, Hholds0 |- *.
  apply (find_export_app_back step_name "ctop"%string _ _ _ eq_refl) in Eks.
  apply (find_export_app_back reclaim_name "ctop"%string _ _ _ eq_refl) in Ekr.
  apply holds_ctop in Hholds0.
  apply wasm_run_r_ctop in Hrun.
  destruct (wasm_run_sound_st_r fuel p W0 ks kr Hcr Eks Ekr evs s0 g0 m0 g' m' Hholds0 Hrun)
    as (s_end & Hta & Hholds_end).
  destruct (ticks_agree_cross_tick fuel p (wp_code W0) I N KI Ks Kd A
              Hwf Hok Hn Hdk Hsk Hans evs s0 s_end Hsv0 Hinv Hta)
    as [Htrace Hsv_end].
  exists s_end. split; [apply holds_ctop; exact Hholds_end | split; [exact Hsv_end | exact Htrace]].
Qed.
