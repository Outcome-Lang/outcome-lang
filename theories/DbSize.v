(** * DbSize: the sizes a sandboxed server checks of a database

    The widest fact ([amax]), the largest value ([dsize], by [Bound.vsize])
    and the longest relation name ([nmax]) of a list of facts. *)

From Stdlib Require Import String List Arith Lia.
From OC Require Import Types Order Expr Rules Bound.
Import ListNotations.

Definition vmax (l : list value) : nat := fold_right (fun v m => Nat.max (vsize v) m) 0 l.
Definition dsize (d : db) : nat := vmax (flat_map snd d).

Lemma vmax_in : forall l v, In v l -> vsize v <= vmax l.
Proof.
  induction l as [|w l IH]; simpl; intros v H; [contradiction |].
  destruct H as [<- | H]; [lia |]. specialize (IH v H). lia.
Qed.

Lemma vmax_le : forall l k, (forall v, In v l -> vsize v <= k) -> vmax l <= k.
Proof.
  induction l as [|w l IH]; simpl; intros k H; [lia |].
  pose proof (H w (or_introl eq_refl)). pose proof (IH k (fun v Hv => H v (or_intror Hv))). lia.
Qed.

Lemma dsize_in : forall d f v, In f d -> In v (snd f) -> vsize v <= dsize d.
Proof. intros d f v Hf Hv. apply vmax_in. apply in_flat_map. eauto. Qed.

Lemma dsize_le : forall d k, (forall f v, In f d -> In v (snd f) -> vsize v <= k) -> dsize d <= k.
Proof.
  intros d k H. apply vmax_le. intros v Hv. apply in_flat_map in Hv as [f [Hf Hv]]. eauto.
Qed.

Definition amax (d : db) : nat := fold_right (fun f m => Nat.max (length (snd f)) m) 0 d.

Lemma amax_in : forall d f, In f d -> length (snd f) <= amax d.
Proof.
  induction d as [|g d IH]; simpl; intros f H; [contradiction |].
  destruct H as [<- | H]; [lia |]. specialize (IH f H). lia.
Qed.

Lemma amax_le : forall d k, (forall f, In f d -> length (snd f) <= k) -> amax d <= k.
Proof.
  induction d as [|g d IH]; simpl; intros k H; [lia |].
  pose proof (H g (or_introl eq_refl)). pose proof (IH k (fun f Hf => H f (or_intror Hf))). lia.
Qed.

Definition nmax (d : db) : nat := fold_right (fun f m => Nat.max (String.length (fst f)) m) 0 d.

Lemma nmax_in : forall d f, In f d -> String.length (fst f) <= nmax d.
Proof.
  induction d as [|g d IH]; simpl; intros f H; [contradiction |].
  destruct H as [<- | H]; [lia |]. specialize (IH f H). lia.
Qed.

Lemma nmax_le : forall d k, (forall f, In f d -> String.length (fst f) <= k) -> nmax d <= k.
Proof.
  induction d as [|g d IH]; simpl; intros k H; [lia |].
  pose proof (H g (or_introl eq_refl)). pose proof (IH k (fun f Hf => H f (or_intror Hf))). lia.
Qed.
