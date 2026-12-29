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
From OC Require Import Types Rules Safety Semantics Outcomes Props Temporal Static Answers Flow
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

(** ** Multi-tick Wasm information-flow (egress confinement) and output-whitelist soundness *)

Definition wasm_decoded_outs (k : gcodec) (evs : list (db * list (list (list value)))) : list db :=
  map (fun e => facts_of (gk_outs k) (firstn (List.length (gk_outs k)) (snd e))) evs.

Lemma ticks_agree_run : forall fuel p k s evs s_end,
  ticks_agree fuel p k s evs s_end ->
  Flow.run fuel p s (map fst evs) = Some (wasm_decoded_outs k evs, s_end).
Proof.
  intros fuel p k s evs. revert s.
  induction evs as [|[inp rd] rest IH]; intros s s_end Hta; cbn [ticks_agree map fst snd wasm_decoded_outs Flow.run] in *.
  - subst s_end. reflexivity.
  - destruct Hta as (s' & out & Htick & Hout & _ & _ & Hrest).
    rewrite Htick. rewrite (IH s' s_end Hrest). subst out. reflexivity.
Qed.

(** Every output fact decoded from any tick of a certified carried Wasm run
    belongs to a relation declared with role [Output] in [p] (combined with
    zero host imports in [WasmSub.wmodule], a certified module with no declared
    egress output relation can never emit any egress fact). *)
Theorem carried_artifact_declared_outputs :
  forall fuel p rows k m bytes,
    carried_artifact_translation_check fuel p rows k m bytes = true ->
    wf_prog p = true ->
    exists W,
      reference_carried_program fuel p = Some W /\
      wp_code W = k /\
      wp_module W = m /\
      encode m = Some bytes /\
      forall ks kr evs s0 g0 m0 g' m',
        find_export step_name (wm_exports m) = Some (EFunc ks) ->
        find_export reclaim_name (wm_exports m) = Some (EFunc kr) ->
        db_ok (decls p) s0 ->
        Forall (fun e => db_ok (decls p) (fst e)) evs ->
        holds W s0 g0 m0 ->
        wasm_run_r W ks kr g0 m0 evs g' m' ->
        Forall (fun out => Forall (fun f => has_role (decls p) Output f = true) out)
          (wasm_decoded_outs k evs).
Proof.
  intros fuel p rows k m bytes Hcert Hwf.
  destruct (carried_artifact_translation_program _ _ _ _ _ _ Hcert) as (W & Href & Hk & Hm & Henc).
  exists W. split; [exact Href | split; [exact Hk | split; [exact Hm | split; [exact Henc |]]]].
  intros ks kr evs s0 g0 m0 g' m' Eks Ekr Hs0 Hinv Hholds0 Hrun.
  rewrite reference_carried_eq_ctop in Href. unfold option_map in Href.
  destruct (wasm_compile_st_r fuel p) as [W0|] eqn:Hcr; [|discriminate].
  injection Href as <-.
  subst k m. cbn [with_ctop wp_module wp_code] in Eks, Ekr, Hholds0 |- *.
  apply (find_export_app_back step_name "ctop"%string _ _ _ eq_refl) in Eks.
  apply (find_export_app_back reclaim_name "ctop"%string _ _ _ eq_refl) in Ekr.
  apply holds_ctop in Hholds0. apply wasm_run_r_ctop in Hrun.
  destruct (wasm_run_sound_st_r fuel p W0 ks kr Hcr Eks Ekr evs s0 g0 m0 g' m' Hholds0 Hrun)
    as (s_end & Hta & _).
  clear Hcr Eks Ekr Hholds0 Hrun.
  revert s0 Hs0 Hta. induction evs as [|[inp rd] rest IH]; intros s0 Hs0 Hta;
    cbn [ticks_agree wasm_decoded_outs map] in *.
  - constructor.
  - inversion Hinv as [| ? ? Hinp Hrest_in]; subst. cbn [fst] in Hinp.
    destruct Hta as (s' & out & Htick & Hout & _ & _ & Hrest).
    destruct (tick_sound fuel p s0 inp s' out Hwf Hs0 Hinp Htick) as (Hs' & _ & _ & Hout_role).
    constructor.
    + subst out. apply Forall_forall. intros f Hf. exact (Hout_role f Hf).
    + exact (IH Hrest_in s' Hs' Hrest).
Qed.

(** End-to-end multi-tick information-flow soundness for certified carried-state
    WebAssembly artifacts: if the certificate passes translation checking and
    [Flow.flow_check] accepts an egress sink [s] on columns [js], then for ANY
    multi-tick Wasm execution of the certified binary from [init1] and ANY
    multi-tick execution of a secret-equivalent program [p2] from [init2] on
    input traces agreeing on the allowed public sources ([inputs_agree]), the
    decoded Wasm outputs agree tick by tick on [(s, js)]. *)
Theorem carried_artifact_flow_sound :
  forall fuel1 fuel2 p1 p2 rows1 k1 m1 bytes1 init1 init2 lits keys parts rows colsrc L s js,
    carried_artifact_translation_check fuel1 p1 rows1 k1 m1 bytes1 = true ->
    wf_prog p1 = true ->
    wf_prog p2 = true ->
    flow_check lits keys parts rows colsrc L p1 init1 s js = true ->
    prog_rel (lits_ok lits) p1 p2 = true ->
    db_rel (lits_ok lits) init1 init2 = true ->
    db_ok (decls p1) init1 ->
    db_ok (decls p1) init2 ->
    exists W1,
      reference_carried_program fuel1 p1 = Some W1 /\
      wp_code W1 = k1 /\
      wp_module W1 = m1 /\
      encode m1 = Some bytes1 /\
      forall ks kr evs1 g0 m0 g' m' ins2 outs2 fin2,
        find_export step_name (wm_exports m1) = Some (EFunc ks) ->
        find_export reclaim_name (wm_exports m1) = Some (EFunc kr) ->
        holds W1 init1 g0 m0 ->
        wasm_run_r W1 ks kr g0 m0 evs1 g' m' ->
        Forall (inputs_only (decls p1)) (map fst evs1) ->
        Forall (inputs_only (decls p1)) ins2 ->
        Forall2 (inputs_agree (decls p1) keys parts rows colsrc) (map fst evs1) ins2 ->
        Flow.run fuel2 p2 init2 ins2 = Some (outs2, fin2) ->
        Forall2 (sink_same s js) (wasm_decoded_outs k1 evs1) outs2.
Proof.
  intros fuel1 fuel2 p1 p2 rows1 k1 m1 bytes1 init1 init2 lits keys parts rows colsrc L s js
    Hcert Hwf1 Hwf2 Hflow Hprel Hirel Hi1 Hi2.
  destruct (carried_artifact_translation_program _ _ _ _ _ _ Hcert) as (W1 & Href & Hk & Hm & Henc).
  exists W1. split; [exact Href | split; [exact Hk | split; [exact Hm | split; [exact Henc |]]]].
  intros ks kr evs1 g0 m0 g' m' ins2 outs2 fin2 Eks Ekr Hholds0 Hrun Hin1 Hin2 Hag Hrun2.
  rewrite reference_carried_eq_ctop in Href. unfold option_map in Href.
  destruct (wasm_compile_st_r fuel1 p1) as [W0|] eqn:Hcr; [|discriminate].
  injection Href as <-.
  subst k1 m1. cbn [with_ctop wp_module wp_code] in Eks, Ekr, Hholds0 |- *.
  apply (find_export_app_back step_name "ctop"%string _ _ _ eq_refl) in Eks.
  apply (find_export_app_back reclaim_name "ctop"%string _ _ _ eq_refl) in Ekr.
  apply holds_ctop in Hholds0. apply wasm_run_r_ctop in Hrun.
  destruct (wasm_run_sound_st_r fuel1 p1 W0 ks kr Hcr Eks Ekr evs1 init1 g0 m0 g' m' Hholds0 Hrun)
    as (s_end & Hta & _).
  pose proof (ticks_agree_run fuel1 p1 (wp_code W0) init1 evs1 s_end Hta) as Hrun1.
  exact (flow_check_sound lits keys parts rows colsrc L p1 p2 init1 init2 s js fuel1 fuel2
           (map fst evs1) ins2 (wasm_decoded_outs (wp_code W0) evs1) outs2 s_end fin2
           Hflow Hwf1 Hwf2 Hprel Hirel Hi1 Hi2 Hin1 Hin2 Hag Hrun1 Hrun2).
Qed.

(** Two certified carried-state Wasm binaries differing only in secret string
    constants (or running on two traces differing only in secret inputs) produce
    identical decoded egress outputs on [(s, js)] tick by tick. *)
Theorem carried_artifact_flow_sound_both :
  forall fuel1 fuel2 p1 p2 rows1 k1 m1 bytes1 rows2 k2 m2 bytes2 init1 init2 lits keys parts rows colsrc L s js,
    carried_artifact_translation_check fuel1 p1 rows1 k1 m1 bytes1 = true ->
    carried_artifact_translation_check fuel2 p2 rows2 k2 m2 bytes2 = true ->
    wf_prog p1 = true ->
    wf_prog p2 = true ->
    flow_check lits keys parts rows colsrc L p1 init1 s js = true ->
    prog_rel (lits_ok lits) p1 p2 = true ->
    db_rel (lits_ok lits) init1 init2 = true ->
    db_ok (decls p1) init1 ->
    db_ok (decls p1) init2 ->
    exists W1 W2,
      reference_carried_program fuel1 p1 = Some W1 /\
      reference_carried_program fuel2 p2 = Some W2 /\
      wp_code W1 = k1 /\ wp_module W1 = m1 /\ encode m1 = Some bytes1 /\
      wp_code W2 = k2 /\ wp_module W2 = m2 /\ encode m2 = Some bytes2 /\
      forall ks1 kr1 ks2 kr2 evs1 evs2 g1 m01 g1' m1' g2 m02 g2' m2',
        find_export step_name (wm_exports m1) = Some (EFunc ks1) ->
        find_export reclaim_name (wm_exports m1) = Some (EFunc kr1) ->
        find_export step_name (wm_exports m2) = Some (EFunc ks2) ->
        find_export reclaim_name (wm_exports m2) = Some (EFunc kr2) ->
        holds W1 init1 g1 m01 ->
        holds W2 init2 g2 m02 ->
        wasm_run_r W1 ks1 kr1 g1 m01 evs1 g1' m1' ->
        wasm_run_r W2 ks2 kr2 g2 m02 evs2 g2' m2' ->
        Forall (inputs_only (decls p1)) (map fst evs1) ->
        Forall (inputs_only (decls p1)) (map fst evs2) ->
        Forall2 (inputs_agree (decls p1) keys parts rows colsrc) (map fst evs1) (map fst evs2) ->
        Forall2 (sink_same s js) (wasm_decoded_outs k1 evs1) (wasm_decoded_outs k2 evs2).
Proof.
  intros fuel1 fuel2 p1 p2 rows1 k1 m1 bytes1 rows2 k2 m2 bytes2 init1 init2 lits keys parts rows colsrc L s js
    Hc1 Hc2 Hwf1 Hwf2 Hflow Hprel Hirel Hi1 Hi2.
  destruct (carried_artifact_flow_sound fuel1 fuel2 p1 p2 rows1 k1 m1 bytes1 init1 init2 lits keys parts rows colsrc L s js
              Hc1 Hwf1 Hwf2 Hflow Hprel Hirel Hi1 Hi2)
    as (W1 & Href1 & Hk1 & Hm1 & Henc1 & Hfl).
  destruct (carried_artifact_translation_program _ _ _ _ _ _ Hc2) as (W2 & Href2 & Hk2 & Hm2 & Henc2).
  exists W1, W2. repeat (split; [assumption |]).
  intros ks1 kr1 ks2 kr2 evs1 evs2 g1 m01 g1' m1' g2 m02 g2' m2'
    Eks1 Ekr1 Eks2 Ekr2 Hh1 Hh2 Hr1 Hr2 Hin1 Hin2 Hag.
  rewrite reference_carried_eq_ctop in Href2. unfold option_map in Href2.
  destruct (wasm_compile_st_r fuel2 p2) as [W02|] eqn:Hcr2; [|discriminate].
  injection Href2 as <-.
  subst k2 m2. cbn [with_ctop wp_module wp_code] in Eks2, Ekr2, Hh2 |- *.
  apply (find_export_app_back step_name "ctop"%string _ _ _ eq_refl) in Eks2.
  apply (find_export_app_back reclaim_name "ctop"%string _ _ _ eq_refl) in Ekr2.
  apply holds_ctop in Hh2. apply wasm_run_r_ctop in Hr2.
  destruct (wasm_run_sound_st_r fuel2 p2 W02 ks2 kr2 Hcr2 Eks2 Ekr2 evs2 init2 g2 m02 g2' m2' Hh2 Hr2)
    as (s_end2 & Hta2 & _).
  pose proof (ticks_agree_run fuel2 p2 (wp_code W02) init2 evs2 s_end2 Hta2) as Hrun2.
  exact (Hfl ks1 kr1 evs1 g1 m01 g1' m1' (map fst evs2) (wasm_decoded_outs (wp_code W02) evs2) s_end2
           Eks1 Ekr1 Hh1 Hr1 Hin1 Hin2 Hag Hrun2).
Qed.
