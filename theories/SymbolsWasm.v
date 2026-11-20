(** * Symbols on the skip path: the renamed program's Wasm module (W8)

    [SymbolsGir.gens_tick_spec] composes [Symbols.sym_tick] with genwx's
    tick theorem. Here the same composition for the Wasm module of the
    renamed program ([GirWasmEndToEndW.wasm_compile_w], of the reordered
    renamed program when [ord], as the server's), through a host
    that renames each tick's inputs on the way in ([rnf]) and the decoded
    rows back, re-sorted ([norm (map rnf ...)]), on the way out:

    - [wasm_run_sound_sym] / [wasm_load_run_sound_sym]:
      [GirWasmEndToEndWLoad.wasm_run_sound_w] / [wasm_load_run_sound_w] for
      the renamed program's module, on renamed inputs: any number of ticks,
      renamed back, agree with the program's [tick] ([ticks_agree_sym]),
      and the instance holds the renamed state.
      They take the step's open obligation [step_prefix_tables_w] as
      [wasm_run_sound_w] does (a Section hypothesis); nothing else. *)
From Stdlib Require Import ZArith NArith String List Bool Lia Sorting.Sorted.
From OC Require Import Types Order Expr Rules Safety Semantics Termination IncrProof Symbols SymbolsGir
  Plan Gir GirGen GirCarried GirInPlace GirFrame GirSkip GirSkipW GirIndex
  WasmSub WasmCodec GirWasm GirWasmProof GirWasmSim GirWasmFoot GirWasmTick
  GirWasmCarried GirWasmCarriedOwn GirWasmCarriedStep GirWasmCarriedStepObl
  GirWasmCarriedLoadReady GirWasmCarriedHost
  WasmLib WasmLibStFoot Carried GirServer CompilerCertificate GirWasmEntry GirWasmEndToEnd
  GirWasmKeepView GirWasmCarriedStepV GirWasmLibCongr GirWasmNoIns
  GirSkipWTagged GirWasmSkipWShape GirWasmSkipWStep GirWasmCarriedSuffixView GirWasmEndToEndW
  GirWasmCarriedLoadX GirWasmSkipWLoad GirWasmEndToEndWLoad.
Import ListNotations.

(** ** The renamed program's Wasm module *)

(** [GirWasmEndToEnd.ticks_agree] for the program, through the renamed
    program's module: each tick's rows, renamed back and re-sorted, are the
    program's outputs, added and removed facts. *)
Fixpoint ticks_agree_sym (sg : value -> value) (C : list col) (fuel : nat) (p : prog) (k : gcodec) (s : db)
    (evs : list (db * list (list (list value)))) (s_end : db) : Prop :=
  match evs with
  | [] => s_end = s
  | (inputs, rd) :: rest =>
      exists s' outputs, tick fuel p s inputs = Some (s', outputs) /\
        outputs = norm (map (rnf sg C) (facts_of (gk_outs k) (firstn (List.length (gk_outs k)) rd))) /\
        Rules.fresh s' s = norm (map (rnf sg C) (facts_of (gk_states k)
          (firstn (List.length (gk_states k)) (skipn (List.length (gk_outs k)) rd)))) /\
        Rules.fresh s s' = norm (map (rnf sg C) (facts_of (gk_states k)
          (skipn (List.length (gk_outs k) + List.length (gk_states k)) rd))) /\
        ticks_agree_sym sg C fuel p k s' rest s_end
  end.

(** The host's events: each tick's inputs renamed. *)
Definition ren_events (sg : value -> value) (C : list col) (evs : list (db * list (list (list value)))) :=
  map (fun e => (map (rnf sg C) (fst e), snd e)) evs.

Section RunSym.
Variable sg : value -> value.
Hypothesis sg_inv : forall v, sg (sg v) = v.
Hypothesis sg_short : forall w, (String.length w <= 7)%nat -> sg (VStr w) = VInt (pack w).

Lemma ticks_agree_to_sym : forall C fuel p k evs s s2_end,
  sym_ok C p = true -> wf_prog p = true -> wf_prog (sym_prog sg C p) = true -> StronglySorted flt s ->
  ticks_agree fuel (sym_prog sg C p) k (norm (map (rnf sg C) s)) (ren_events sg C evs) s2_end ->
  exists s_end, ticks_agree_sym sg C fuel p k s evs s_end /\ s2_end = norm (map (rnf sg C) s_end).
Proof.
  intros C fuel p k evs. induction evs as [|[inputs rd] rest IH]; intros s s2_end Ok W W2 Ss A;
    cbn [ticks_agree ticks_agree_sym ren_events map fst snd] in A |- *.
  - exists s. auto.
  - destruct A as (s2' & o2 & T2 & Eo & Ea & Ed & A).
    pose proof (sym_tick sg sg_inv sg_short C fuel p s inputs Ok W W2 Ss) as H.
    rewrite T2 in H. revert H. destruct (tick fuel p s inputs) as [[s' o]|] eqn:T1; intros H; [| contradiction].
    destruct H as (E1 & E2 & E3 & E4). subst s2'.
    assert (Ss' : StronglySorted flt s') by (rewrite E3; apply (proj2 (norm_spec _))).
    destruct (IH s' s2_end Ok W W2 Ss' A) as (s_end & Ag & Eend).
    exists s_end. split; [| exact Eend].
    exists s', o. split; [reflexivity |]. split; [rewrite E4, Eo; reflexivity |].
    split; [rewrite <- Ea; symmetry; apply fresh_rnf; assumption |].
    split; [rewrite <- Ed; symmetry; apply fresh_rnf; assumption |].
    exact Ag.
Qed.

(** The reordered program's ticks are the program's ([GirOrder.tick_ord_prog]). *)
Lemma ticks_agree_orp : forall ord fuel q k evs s s_end, StronglySorted flt s ->
  ticks_agree fuel (orp ord q) k s evs s_end -> ticks_agree fuel q k s evs s_end.
Proof.
  intros ord fuel q k evs. induction evs as [|[inputs rd] rest IH]; intros s s_end Ss A;
    cbn [ticks_agree] in A |- *; [exact A |].
  destruct A as (s' & o & T & Eo & Ea & Ed & A). rewrite tick_orp in T by exact Ss.
  exists s', o. repeat split; try assumption.
  exact (IH s' s_end (tick_state_sorted _ _ _ _ _ _ T) A).
Qed.

(** The step's open obligation, as [GirWasmEndToEndWLoad]'s Section has it. *)
Hypothesis step_prefix_tables_w : forall q p F s st hp G vs ws,
  step_pre_w proved_lib_st q -> plan_static proved_lib_st q p ->
  step_reached q p F (cp_ip p ++ cp_prefix p) s st ->
  run_defs (map raw_rows (si_facts q) ++ tagged (si_rows q)) (gp_defs (gk_step (si_gc q))) = Some G ->
  gevals G [] (cp_es p) = Some vs -> st = rev ws ->
  minv proved_lib_st (heap_base (List.length (si_sts q))) (si_module q) (cp_cE p) (cp_Gs p) [] G []
    (List.length (c_locals (cp_c1 p))) hp s ->
  prefix_tables_v q p G vs ws s hp.

(** Any number of ticks of the renamed program's module, from an instance
    that holds the renamed state, on the renamed inputs: renamed back, the
    program's ticks; the instance then holds the renamed final state. *)
Theorem wasm_run_sound_sym : forall ord fuel p C ps W k,
  sym_ok C p = true -> wf_prog p = true -> ps = sym_prog sg C p -> wf_prog ps = true ->
  wasm_compile_w fuel (orp ord ps) = Some W ->
  find_export step_name (wm_exports (wp_module W)) = Some (EFunc k) ->
  forall evs s g m g' m', StronglySorted flt s -> holds_w W (norm (map (rnf sg C) s)) g m ->
  wasm_run_w W k g m (ren_events sg C evs) g' m' ->
  exists s_end, ticks_agree_sym sg C fuel p (wp_code W) s evs s_end /\
    holds_w W (norm (map (rnf sg C) s_end)) g' m'.
Proof.
  intros ord fuel p C ps W k Ok Wf Eps Wf2 Comp Export evs s g m g' m' Ss Holds Run.
  destruct (wasm_run_sound_w step_prefix_tables_w fuel (orp ord ps) W k Comp Export _ _ g m g' m' Holds Run)
    as (s2_end & Agree & HoldsEnd).
  apply ticks_agree_orp in Agree; [| apply (proj2 (norm_spec _))].
  subst ps.
  destruct (ticks_agree_to_sym C fuel p (wp_code W) evs s s2_end Ok Wf Wf2 Ss Agree) as (s_end & Ag & E).
  exists s_end. split; [exact Ag |]. rewrite <- E. exact HoldsEnd.
Qed.

(** A load of the renamed state, then any number of ticks. *)
Theorem wasm_load_run_sound_sym : forall ord fuel p C ps W kl ks s g m lim hp base img F sf st evs g' m',
  sym_ok C p = true -> wf_prog p = true -> ps = sym_prog sg C p -> wf_prog ps = true ->
  wasm_compile_w fuel (orp ord ps) = Some W ->
  find_export load_name (wm_exports (wp_module W)) = Some (EFunc kl) ->
  find_export step_name (wm_exports (wp_module W)) = Some (EFunc ks) ->
  StronglySorted flt s -> (forall f, In f s -> In (fst f) (states_of p)) ->
  loadable_at W g m lim -> nth_error g 0 = Some (V32 (Z.of_N hp)) ->
  encode_rels (wp_sts W) (split_rels (gk_states (wp_code W)) (norm (map (rnf sg C) s))) base = Some img ->
  wc_agrees (getm m) base img ->
  (lim <= N.of_nat base)%N -> (N.of_nat (base + List.length img) <= hp)%N ->
  invoke F (wp_module W) kl [V32 (Z.of_nat base)] g m = ONormal sf st ->
  wasm_run_w W ks (s_globals sf) (s_mem sf) (ren_events sg C evs) g' m' ->
  st = [V32 0] /\ exists s_end, ticks_agree_sym sg C fuel p (wp_code W) s evs s_end /\
    holds_w W (norm (map (rnf sg C) s_end)) g' m'.
Proof.
  intros ord fuel p C ps W kl ks s g m lim hp base img F sf st evs g' m'
    Ok Wf Eps Wf2 Comp El Es Ss States Loadable G0 Enc Agree Gap Bound Load Run.
  assert (States2 : forall f, In f (norm (map (rnf sg C) s)) -> In (fst f) (states_of (orp ord ps))).
  { intros f Hf. rewrite states_orp, Eps, states_of_sym. apply (in_norm_map sg sg_inv C s f) in Hf. exact (States _ Hf). }
  destruct (wasm_load_sound_w fuel (orp ord ps) W _ g m lim hp base img kl F sf st
    Comp (proj2 (norm_spec _)) States2 Loadable G0 El Enc Agree Gap Bound Load) as [Stack Holds].
  split; [exact Stack |].
  exact (wasm_run_sound_sym ord fuel p C ps W ks Ok Wf Eps Wf2 Comp Es evs s _ _ g' m' Ss Holds Run).
Qed.

End RunSym.

Print Assumptions wasm_run_sound_sym.
Print Assumptions wasm_load_run_sound_sym.
