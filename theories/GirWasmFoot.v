(** * Footprints: values that read no byte of a region (item 8a, foundation)

    [fsafe a b m lim t ws v]: the value keeps its representation in any
    memory that agrees with [m] below [lim] outside [[a, b)]. This is the
    semantic frame of the design doc's "Footprint plan"; the carried step
    needs it for the gap [[g1, b)] (copies by [keep_str]/[move_tab]) and,
    in the typed form [fsY] proposed there, for the header region.

    Proved here, for any type: [fsafe_rflat] (it is a representation),
    [fsafe_below] (a value laid out below [a] reads nothing of [[a, b)]),
    [fsafe_mono] (survives the [mono] growth every construct does),
    [fsafe_write] (survives any write inside [[a, b)] or at or above the
    bound: the carried step's use), [fsafe_sub] (a smaller region). *)

From Stdlib Require Import ZArith NArith List Bool Lia.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Order Expr Plan Gir WasmSub GirWasm GirWasmProof.
Import ListNotations.

Local Open Scope N_scope.

Definition agree_out (a b lim : N) (m m' : N -> byte) : Prop :=
  forall x, x < lim -> (x < a \/ b <= x) -> m' x = m x.

Definition fsafe (a b : N) (m : N -> byte) (lim : N) (t : gty) (ws : list val) (v : gv) : Prop :=
  forall m', agree_out a b lim m m' -> rflat m' lim t ws v.

Lemma fsafe_rflat : forall a b m lim t ws v, fsafe a b m lim t ws v -> rflat m lim t ws v.
Proof. intros a b m lim t ws v H. apply H. intros x _ _. reflexivity. Qed.

Lemma fsafe_below : forall a b m lim t ws v, lim <= a -> rflat m lim t ws v -> fsafe a b m lim t ws v.
Proof.
  intros a b m lim t ws v L H m' Ag. eapply rflat_mono; [| exact H].
  split; [| lia]. intros x Hx. apply Ag; lia.
Qed.

Lemma fsafe_mono : forall a b m m2 lim lim2 t ws v, mono m m2 lim lim2 ->
  fsafe a b m lim t ws v -> fsafe a b m2 lim2 t ws v.
Proof.
  intros a b m m2 lim lim2 t ws v [Sb L] H m' Ag.
  apply (rflat_mono t m' m' lim lim2); [split; [intros x _; reflexivity | exact L] |].
  apply H. intros x Hx Ho. rewrite (Ag x ltac:(lia) Ho). apply Sb. exact Hx.
Qed.

Lemma fsafe_write : forall a b m m2 lim t ws v, agree_out a b lim m m2 ->
  fsafe a b m lim t ws v -> fsafe a b m2 lim t ws v.
Proof.
  intros a b m m2 lim t ws v A H m' Ag. apply H. intros x Hx Ho. rewrite (Ag x Hx Ho). apply A; assumption.
Qed.

Lemma fsafe_sub : forall a b a' b' m lim t ws v, a <= a' -> b' <= b ->
  fsafe a b m lim t ws v -> fsafe a' b' m lim t ws v.
Proof.
  intros a b a' b' m lim t ws v L1 L2 H m' Ag. apply H. intros x Hx Ho. apply Ag; [exact Hx | lia].
Qed.

(** The write itself: memory after any store into [[a, b)] agrees outside. *)
Lemma agree_out_refl : forall a b lim m, agree_out a b lim m m.
Proof. intros a b lim m x _ _. reflexivity. Qed.

Lemma agree_out_trans : forall a b lim m1 m2 m3, agree_out a b lim m1 m2 -> agree_out a b lim m2 m3 ->
  agree_out a b lim m1 m3.
Proof. intros a b lim m1 m2 m3 A B x Hx Ho. rewrite (B x Hx Ho). apply A; assumption. Qed.

Print Assumptions fsafe_mono.
Print Assumptions fsafe_write.
