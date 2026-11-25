(** * Symbols on the skip path: genwx's code of the renamed program (W8)

    [Symbols.sym_tick] says the renamed program ticks as the program does,
    renamed. Composed with [GirIndex.genwx_tick_spec], genwx's code of the
    renamed program serves the program itself through a host that renames
    the inputs on the way in ([rnf]) and the results back, re-sorted
    ([norm (map rnf ...)]), on the way out:

    - [gens_by ord]: the analysis's columns, the renamed program, and
      genwx's code for it, of the reordered renamed program when [ord]
      ([GirOrder.genwo]'s, as the server's: [gens]), when both programs
      check; the host's entry point.
    - [gens_tick_spec]: [GirIndex.genwx_tick_spec] for the program, through
      the renamed program's code: the tables stand for the renamed state,
      and the results renamed back are the program's tick, its added and its
      removed facts.
    - [gens_load_spec]: the load, likewise.

    [SymbolsWasm] composes these with the Wasm module's theorems. *)
From Stdlib Require Import ZArith String List Bool Lia Sorting.Sorted.
From OC Require Import Types Order Expr Rules Safety Semantics Termination IncrProof Symbols
  Plan Gir GirGen GirCarried GirSkip GirSkipW GirIndex GirOrder GirDeltaOrder.
Import ListNotations.

(** ** The program's state relations are the renamed program's *)

Lemma states_of_sym : forall sg C p, states_of (sym_prog sg C p) = states_of p.
Proof.
  intros sg C p. unfold states_of, sym_prog. cbn [decls].
  rewrite map_map. cbn [rname retype].
  apply filter_ext. intros r. unfold grole_of. rewrite find_decl_retype.
  destruct (find_decl (decls p) r); reflexivity.
Qed.

(** ** Sets renamed *)

Section Fresh.
Variable sg : value -> value.
Hypothesis sg_inv : forall v, sg (sg v) = v.
Variable C : list col.

Lemma in_norm_map : forall d f, In f (norm (map (rnf sg C) d)) <-> In (rnf sg C f) d.
Proof. intros d f. rewrite (proj1 (norm_spec _)). apply (corr_map sg sg_inv C d f). Qed.

(** [fresh] commutes with the renaming. *)
Lemma fresh_rnf : forall a b, StronglySorted flt a -> StronglySorted flt b ->
  norm (map (rnf sg C) (Rules.fresh (norm (map (rnf sg C) a)) (norm (map (rnf sg C) b)))) = Rules.fresh a b.
Proof.
  intros a b Sa Sb. apply fsorted_unique; [apply (proj2 (norm_spec _)) | apply fresh_sorted, Sa |].
  intros f. rewrite in_norm_map, (fresh_iff a b f Sa Sb).
  rewrite (fresh_iff _ _ _ (proj2 (norm_spec _)) (proj2 (norm_spec _))), !in_norm_map, !(rnf_inv sg sg_inv).
  reflexivity.
Qed.

(** A sorted list is its renaming renamed back. *)
Lemma norm_rnf_rnf : forall d, StronglySorted flt d -> norm (map (rnf sg C) (norm (map (rnf sg C) d))) = d.
Proof.
  intros d Sd. apply fsorted_unique; [apply (proj2 (norm_spec _)) | exact Sd |].
  intros f. rewrite !in_norm_map, (rnf_inv sg sg_inv). reflexivity.
Qed.

End Fresh.

(** ** The skipping code of the renamed program *)

(** [ord_prog] when [ord]: the server's and the skip path's code is
    [GirOrder.genwo], genwx of the reordered program ([ord] = true);
    [ord] = false is genwx on the bodies as written. *)
Definition orp (ord : bool) (q : prog) : prog := if ord then ord_prog q else q.

(** The symbol columns, the renamed program, and its code, when the program
    and the renamed program both check. [sg] is the host's: its table of
    long strings grows with the inputs, and the program's constants are
    renamed here, so they are in it before any input. *)
Definition gens_by (ord : bool) (sg : value -> value) (fuel : nat) (p : prog) : option (list col * prog * gcodec) :=
  let C := sym_cols p in
  let ps := sym_prog sg C p in
  if wf_prog p && wf_prog ps then
    match genwx fuel (orp ord ps) with Some g => Some (C, ps, g) | None => None end
  else None.

(** The default: genwo's code, as the server's. *)
Definition gens (sg : value -> value) (fuel : nat) (p : prog) : option (list col * prog * gcodec) := gens_by true sg fuel p.

Lemma genwx_orp : forall ord fuel q, genwx fuel (orp ord q) = if ord then genwo fuel q else genwx fuel q.
Proof. intros [] fuel q; reflexivity. Qed.

Lemma tick_orp : forall ord fuel q s i, StronglySorted flt s -> tick fuel (orp ord q) s i = tick fuel q s i.
Proof. intros [] fuel q s i Ss; [apply tick_ord_prog, Ss | reflexivity]. Qed.

Lemma states_orp : forall ord q, states_of (orp ord q) = states_of q.
Proof. intros [] q; reflexivity. Qed.

Lemma gens_inv : forall ord sg fuel p C ps g, gens_by ord sg fuel p = Some (C, ps, g) ->
  C = sym_cols p /\ ps = sym_prog sg C p /\ wf_prog p = true /\ wf_prog ps = true /\ genwx fuel (orp ord ps) = Some g.
Proof.
  intros ord sg fuel p C ps g H. unfold gens_by in H.
  destruct (wf_prog p) eqn:W; [| discriminate]. destruct (wf_prog (sym_prog sg (sym_cols p) p)) eqn:W2; [| discriminate].
  cbn in H. destruct (genwx fuel _) as [g'|] eqn:G; [| discriminate]. injection H as <- <- <-. auto.
Qed.

Section Gir.
Variable sg : value -> value.
Hypothesis sg_inv : forall v, sg (sg v) = v.
Hypothesis sg_short : forall w, (String.length w <= 7)%nat -> sg (VStr w) = VInt (pack w).

(** One tick of the renamed program's code on the renamed inputs, renamed
    back: the program's tick, its added and its removed facts. *)
Theorem gens_tick_spec : forall ord fuel p C ps g t s inputs t' adds dels outs,
  gens_by ord sg fuel p = Some (C, ps, g) -> StronglySorted flt s ->
  crepw fuel (ix_prog (orp ord ps)) t (norm (map (rnf sg C) s)) ->
  genc_tick g t (ix_strip (map (rnf sg C) inputs)) = Some (t', adds, dels, outs) ->
  exists s', tick fuel p s inputs = Some (s', norm (map (rnf sg C) outs)) /\
    crepw fuel (ix_prog (orp ord ps)) t' (norm (map (rnf sg C) s')) /\
    norm (map (rnf sg C) adds) = Rules.fresh s' s /\ norm (map (rnf sg C) dels) = Rules.fresh s s'.
Proof.
  intros ord fuel p C ps g t s inputs t' adds dels outs Hg Ss Hc Ht.
  destruct (gens_inv ord sg fuel p C ps g Hg) as (EC & Eps & W & W2 & Gx).
  destruct (genwx_tick_spec fuel (orp ord ps) g t _ _ t' adds dels outs Gx Hc Ht) as (s2' & T2 & Hc' & Ea & Ed).
  rewrite tick_orp in T2 by apply (proj2 (norm_spec _)).
  assert (Ok : sym_ok C p = true) by (subst C; apply sym_cols_ok).
  subst ps.
  pose proof (sym_tick sg sg_inv sg_short C fuel p s inputs Ok W W2 Ss) as H.
  rewrite T2 in H. revert H. destruct (tick fuel p s inputs) as [[s' o]|] eqn:T1; intros H; [| contradiction].
  destruct H as (E1 & E2 & E3 & E4). subst s2'.
  exists s'. split; [rewrite E4; reflexivity |]. split; [exact Hc' |].
  assert (Ss' : StronglySorted flt s').
  { rewrite E3. apply (proj2 (norm_spec _)). }
  subst adds dels. split; apply fresh_rnf; assumption.
Qed.

Theorem gens_load_spec : forall ord fuel p C ps g s t,
  gens_by ord sg fuel p = Some (C, ps, g) -> StronglySorted flt s -> (forall f, In f s -> In (fst f) (states_of p)) ->
  genc_load g (norm (map (rnf sg C) s)) = Some t -> crepw fuel (ix_prog (orp ord ps)) t (norm (map (rnf sg C) s)).
Proof.
  intros ord fuel p C ps g s t Hg Ss Hs Hl.
  destruct (gens_inv ord sg fuel p C ps g Hg) as (EC & Eps & W & W2 & Gx).
  apply (genwx_load_spec fuel (orp ord ps) g _ t Gx (proj2 (norm_spec _))); [| exact Hl].
  intros f Hf. rewrite states_orp, Eps, states_of_sym. apply (in_norm_map sg sg_inv C s f) in Hf. exact (Hs _ Hf).
Qed.

End Gir.

(** On the ordered symbol path, rules may read a relation derived from an
    input before scanning the state. The host registers the resulting
    codec only when its relation slots match the server's. *)
Definition gens_input_order sg fuel p := gens_by false sg fuel (iord_prog p).

Corollary gens_input_tick_spec : forall sg,
  (forall v, sg (sg v) = v) -> (forall w, (String.length w <= 7)%nat -> sg (VStr w) = VInt (pack w)) ->
  forall fuel p C ps g t s inputs t' adds dels outs,
  gens_input_order sg fuel p = Some (C, ps, g) -> StronglySorted flt s ->
  crepw fuel (ix_prog ps) t (norm (map (rnf sg C) s)) ->
  genc_tick g t (ix_strip (map (rnf sg C) inputs)) = Some (t', adds, dels, outs) ->
  exists s', tick fuel p s inputs = Some (s', norm (map (rnf sg C) outs)) /\
    crepw fuel (ix_prog ps) t' (norm (map (rnf sg C) s')) /\
    norm (map (rnf sg C) adds) = Rules.fresh s' s /\ norm (map (rnf sg C) dels) = Rules.fresh s s'.
Proof.
  intros sg I K fuel p C ps g t s inputs t' adds dels outs G S T R.
  rewrite <- (tick_iord_prog fuel p s inputs S). exact (gens_tick_spec sg I K false _ _ _ _ _ _ _ _ _ _ _ _ G S T R).
Qed.

Print Assumptions gens_tick_spec.
Print Assumptions gens_load_spec.
Print Assumptions gens_input_tick_spec.
