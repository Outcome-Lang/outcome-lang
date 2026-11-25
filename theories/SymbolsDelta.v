(** * Symbols on gend: the overlay code of the renamed program (W8)

    [SymbolsGir.gens_by] composes [Symbols.sym_tick] with genwx's tick
    theorem. Here the same composition for gend's code, as the server's
    [KD] and [KK] run it: [GirDeltaOrder.gendo] (each delta state carried
    as a base and two overlays) and [GirDeltaPage.gendko] (gendo's, with a
    kept ordered list for each page), through a host that renames each
    tick's inputs on the way in ([rnf]) and the results back, re-sorted
    ([norm (map rnf ...)]), on the way out:

    - [gends_by kk sg fuel p]: the symbol columns, the renamed program, and
      gendko's code of it ([kk] = true) or gendo's ([kk] = false), when both
      programs check; the host's entry point (runtime/wasmrt/girwasm.ml,
      OL_WASM_SYMBOLS=1 with OL_WASM_DELTA=1).
    - [gends_tick_spec]: [GirDeltaOrder.gendo_tick_spec] /
      [GirDeltaPageTick.gendko_tick_spec] for the program, through the
      renamed program's code: the carried tables stand for the renamed
      state ([crepds]: [crepd] / [crepdk] of the renamed program's
      [gendo_prog]), and the results renamed back are the program's tick,
      its added and its removed facts.
    - [gends_load_spec]: the load, likewise. *)
From Stdlib Require Import ZArith String List Bool Lia Sorting.Sorted.
From OC Require Import Types Order Expr Rules Safety Semantics Termination IncrProof Symbols SymbolsGir
  Plan Gir GirGen GirCarried GirSkip GirSkipW GirIndex GirOrder GirDeltaSub GirDelta GirDeltaOrder
  GirDeltaPage GirDeltaPageTick.
Import ListNotations.

(** gendko's code when [kk] (the server's [KK]), else gendo's ([KD]). *)
Definition gendso (kk : bool) (fuel : nat) (q : prog) : option gcodec :=
  if kk then gendko fuel q else gendo fuel q.

(** What its carried tables stand for. *)
Definition crepds (kk : bool) (fuel : nat) (q : prog) (t : ctabs) (s : db) : Prop :=
  if kk then crepdk fuel (gendo_prog q) t s else crepd fuel (gendo_prog q) t s.

(** The symbol columns, the renamed program, and its overlay code, when the
    program and the renamed program both check ([SymbolsGir.gens_by]'s
    shape: [sg] is the host's). *)
Definition gends_by (kk : bool) (sg : value -> value) (fuel : nat) (p : prog) : option (list col * prog * gcodec) :=
  let C := sym_cols p in
  let ps := sym_prog sg C p in
  if wf_prog p && wf_prog ps then
    match gendso kk fuel ps with Some g => Some (C, ps, g) | None => None end
  else None.

Lemma gends_inv : forall kk sg fuel p C ps g, gends_by kk sg fuel p = Some (C, ps, g) ->
  C = sym_cols p /\ ps = sym_prog sg C p /\ wf_prog p = true /\ wf_prog ps = true /\ gendso kk fuel ps = Some g.
Proof.
  intros kk sg fuel p C ps g H. unfold gends_by in H.
  destruct (wf_prog p) eqn:W; [| discriminate]. destruct (wf_prog (sym_prog sg (sym_cols p) p)) eqn:W2; [| discriminate].
  cbn in H. destruct (gendso kk fuel _) as [g'|] eqn:G; [| discriminate]. injection H as <- <- <-. auto.
Qed.

(** gendo's and gendko's tick theorems, as one. *)
Lemma gendso_tick_spec : forall kk fuel q g t s inputs t' adds dels outs,
  gendso kk fuel q = Some g -> crepds kk fuel q t s ->
  genc_tick g t (ix_strip inputs) = Some (t', adds, dels, outs) ->
  exists s', tick fuel q s inputs = Some (s', outs) /\ crepds kk fuel q t' s' /\
    adds = Rules.fresh s' s /\ dels = Rules.fresh s s'.
Proof.
  intros [] fuel q g t s inputs t' adds dels outs Hg Hc Ht; unfold gendso, crepds in *.
  - exact (gendko_tick_spec fuel q g t s inputs t' adds dels outs Hg Hc Ht).
  - exact (gendo_tick_spec fuel q g t s inputs t' adds dels outs Hg Hc Ht).
Qed.

Lemma gendso_load_spec : forall kk fuel q g s t,
  gendso kk fuel q = Some g -> StronglySorted flt s -> (forall f, In f s -> In (fst f) (states_of q)) ->
  genc_load g s = Some t -> crepds kk fuel q t s.
Proof.
  intros [] fuel q g s t Hg Ss Hs Hl; unfold gendso, crepds in *.
  - exact (gendko_load_spec fuel q g s t Hg Ss Hs Hl).
  - exact (gendo_load_spec fuel q g s t Hg Ss Hs Hl).
Qed.

Section Delta.
Variable sg : value -> value.
Hypothesis sg_inv : forall v, sg (sg v) = v.
Hypothesis sg_short : forall w, (String.length w <= 7)%nat -> sg (VStr w) = VInt (pack w).

(** One tick of the renamed program's overlay code on the renamed inputs,
    renamed back: the program's tick, its added and its removed facts; the
    carried tables then stand for the renamed next state. *)
Theorem gends_tick_spec : forall kk fuel p C ps g t s inputs t' adds dels outs,
  gends_by kk sg fuel p = Some (C, ps, g) -> StronglySorted flt s ->
  crepds kk fuel ps t (norm (map (rnf sg C) s)) ->
  genc_tick g t (ix_strip (map (rnf sg C) inputs)) = Some (t', adds, dels, outs) ->
  exists s', tick fuel p s inputs = Some (s', norm (map (rnf sg C) outs)) /\
    crepds kk fuel ps t' (norm (map (rnf sg C) s')) /\
    norm (map (rnf sg C) adds) = Rules.fresh s' s /\ norm (map (rnf sg C) dels) = Rules.fresh s s'.
Proof.
  intros kk fuel p C ps g t s inputs t' adds dels outs Hg Ss Hc Ht.
  destruct (gends_inv kk sg fuel p C ps g Hg) as (EC & Eps & W & W2 & Gx).
  destruct (gendso_tick_spec kk fuel ps g t _ _ t' adds dels outs Gx Hc Ht) as (s2' & T2 & Hc' & Ea & Ed).
  assert (Ok : sym_ok C p = true) by (subst C; apply sym_cols_ok).
  subst ps.
  pose proof (sym_tick sg sg_inv sg_short C fuel p s inputs Ok W W2 Ss) as H.
  rewrite T2 in H. revert H. destruct (tick fuel p s inputs) as [[s' o]|] eqn:T1; intros H; [| contradiction].
  destruct H as (E1 & E2 & E3 & E4). subst s2'.
  exists s'. split; [rewrite E4; reflexivity |]. split; [exact Hc' |].
  assert (Ss' : StronglySorted flt s') by (rewrite E3; apply (proj2 (norm_spec _))).
  subst adds dels. split; apply fresh_rnf; assumption.
Qed.

(** The load of the renamed state. *)
Theorem gends_load_spec : forall kk fuel p C ps g s t,
  gends_by kk sg fuel p = Some (C, ps, g) -> StronglySorted flt s -> (forall f, In f s -> In (fst f) (states_of p)) ->
  genc_load g (norm (map (rnf sg C) s)) = Some t -> crepds kk fuel ps t (norm (map (rnf sg C) s)).
Proof.
  intros kk fuel p C ps g s t Hg Ss Hs Hl.
  destruct (gends_inv kk sg fuel p C ps g Hg) as (EC & Eps & W & W2 & Gx).
  apply (gendso_load_spec kk fuel ps g _ t Gx (proj2 (norm_spec _))); [| exact Hl].
  intros f Hf. rewrite Eps, states_of_sym. apply (in_norm_map sg sg_inv C s f) in Hf. exact (Hs _ Hf).
Qed.

End Delta.

Print Assumptions gends_tick_spec.
Print Assumptions gends_load_spec.
