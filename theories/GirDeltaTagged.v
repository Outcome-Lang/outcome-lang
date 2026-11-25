(** * The incremental generators' step on carried Wasm tables (#305)

    The Wasm step reads the carried tables through tagged references.
    Erasing these references gives the tables used by the GIR tick
    specifications for both delta generators. *)

From Stdlib Require Import List Bool Lia.
From OC Require Import Types Order Expr Rules Plan Gir GirGen GirCarried GirInPlace
  GirFrame GirSkip GirSkipW GirIndex GirSkipWTagged GirDelta GirDeltaOrder
  GirDeltaPage GirDeltaPageTick.
Import ListNotations.

Definition delta_generator (pages : bool) :=
  if pages then gendko else gendo.

Definition delta_schemas (pages : bool) :=
  if pages then gendko_sts else gendo_sts.

Definition delta_rep (pages : bool) fuel p t s :=
  if pages then crepdk fuel (gendo_prog p) t s else crepd fuel (gendo_prog p) t s.

Definition delta_rep_refree pages fuel p t s :=
  delta_rep pages fuel p t s /\ forallb refree t = true.

Theorem delta_tagged_tick : forall pages fuel p g rows s inputs tabs' a dl outs,
  delta_generator pages fuel p = Some g ->
  refree_prog (gk_step g) = true -> delta_rep_refree pages fuel p (map GA rows) s ->
  genc_tick g (tagged rows) (ix_strip inputs) = Some (tabs', a, dl, outs) ->
  exists s', tick fuel p s inputs = Some (s', outs) /\
    delta_rep_refree pages fuel p (map erase tabs') s' /\ a = fresh s' s /\ dl = fresh s s'.
Proof.
  intros pages fuel p g rows s inputs tabs' a dl outs Gen R [Rep Free] T.
  pose proof (genc_tick_erase_tagged g rows (ix_strip inputs) tabs' a dl outs R Free T) as Plain.
  assert (E : exists s', tick fuel p s inputs = Some (s', outs) /\
    delta_rep pages fuel p (map erase tabs') s' /\ a = fresh s' s /\ dl = fresh s s').
  { destruct pages.
    - exact (gendko_tick_spec _ _ _ _ _ _ _ _ _ _ Gen Rep Plain).
    - exact (gendo_tick_spec _ _ _ _ _ _ _ _ _ _ Gen Rep Plain). }
  destruct E as (s' & Tick & Next & Added & Deleted).
  exists s'. split; [exact Tick |]. split; [split; [exact Next | apply forallb_refree_erase] | auto].
Qed.

Lemma delta_rep_length : forall pages fuel p g t s, delta_generator pages fuel p = Some g ->
  delta_rep pages fuel p t s -> length t = length (gk_states g).
Proof.
  intros [] fuel p g t s Gen Rep.
  - unfold delta_generator, gendko, gendkx in Gen.
    destruct (ix_hyg (iord_prog p)); [| discriminate].
    destruct (gendk_shape _ _ _ Gen) as (tys & stys & htys & _ & _ & _ & _ & _ & States & _).
    destruct Rep as [L _]. unfold gendo_prog in L. rewrite States, length_app, wnames_length. lia.
  - unfold delta_generator, gendo, gendx in Gen.
    destruct (ix_hyg (iord_prog p)); [| discriminate].
    destruct (gend_shape _ _ _ Gen) as (tys & stys & htys & _ & _ & _ & States & _).
    destruct Rep as [L _]. unfold gendo_prog in L. rewrite States, length_app, wnames_length. lia.
Qed.

Print Assumptions delta_tagged_tick.
Print Assumptions delta_rep_length.
