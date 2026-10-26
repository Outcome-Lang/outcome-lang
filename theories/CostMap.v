(** * CostMap: what the verified search trees cost

    [VMap] (relation maps: the standard library's AVL maps) and [ValueSet]
    (sets of relation names: its red-black sets), costed on their raw trees.
    A lookup or an insertion walks one path from the root, comparing the key
    at each node; rebalancing a node ([bal], [lbal], [rbal], [makeBlack]) is
    a fixed amount of work, [BAL]. A path is no longer than the tree has
    nodes, so with every key among the values [KS] (relation names, for the
    maps and sets the evaluator builds) a step costs at most
    [(length KS + 1) * (key size + BAL + 1)]. *)

From Stdlib Require Import String List Arith Lia Sorting.Sorted SetoidList.
From OC Require Import Types Order Expr Rules Safety Bound CostBase.
Import ListNotations.

(** A node's rebalancing: a few height reads and comparisons, and at most
    three new nodes. *)
Definition BAL : nat := 16.

(** ** AVL maps *)

Section AVL.
  Variable A : Type.

  Fixpoint tfind_c (x : value) (t : VMap.Raw.tree A) : nat :=
    match t with
    | VMap.Raw.Leaf _ => 1
    | VMap.Raw.Node l y _ r _ =>
        1 + vcmp_c x y + match value_cmp x y with Lt => tfind_c x l | Eq => 0 | Gt => tfind_c x r end
    end.

  Fixpoint tadd_c (x : value) (t : VMap.Raw.tree A) : nat :=
    match t with
    | VMap.Raw.Leaf _ => 1
    | VMap.Raw.Node l y _ r _ =>
        1 + vcmp_c x y + BAL + match value_cmp x y with Lt => tadd_c x l | Eq => 0 | Gt => tadd_c x r end
    end.

  (** [elements] and [fold]: one step per node. *)
  Definition tall_c (t : VMap.Raw.tree A) : nat := 2 * VMap.Raw.cardinal t + 1.

  Lemma tfind_c_le : forall x t, tfind_c x t <= (VMap.Raw.cardinal t + 1) * (vsize x + 1).
  Proof.
    intros x. induction t as [| l IHl y d r IHr h]; cbn [tfind_c VMap.Raw.cardinal]; [lia |].
    unfold vcmp_c. destruct (value_cmp x y); nia.
  Qed.

  Lemma tadd_c_le : forall x t, tadd_c x t <= (VMap.Raw.cardinal t + 1) * (vsize x + BAL + 1).
  Proof.
    intros x. induction t as [| l IHl y d r IHr h]; cbn [tadd_c VMap.Raw.cardinal]; [lia |].
    unfold vcmp_c. destruct (value_cmp x y); nia.
  Qed.

  Definition find_c (x : value) (m : VMap.t A) : nat := tfind_c x (VMap.this m).
  Definition add_c (x : value) (m : VMap.t A) : nat := tadd_c x (VMap.this m).
  Definition all_c (m : VMap.t A) : nat := tall_c (VMap.this m).

  (** Every key of [m] is among [KS]. *)
  Definition keys_in (KS : list value) (m : VMap.t A) : Prop := forall k, VMap.In k m -> In k KS.

  Lemma card_keys : forall KS m, keys_in KS m -> VMap.cardinal m <= length KS.
  Proof.
    intros KS m H. rewrite VMap.cardinal_1.
    rewrite <- (length_map fst (VMap.elements m)).
    apply NoDup_incl_length.
    - pose proof (VMap.elements_3w m) as N. induction (VMap.elements m) as [|[k e] l IH]; [constructor |].
      inversion N as [|x l' Hx N']; subst. cbn [map]. constructor; [| apply IH, N'].
      intros Hin. apply Hx. apply in_map_iff in Hin as [[k' e'] [Ek Hk]]. cbn in Ek. subst k'.
      apply InA_alt. exists (k, e'). split; [reflexivity | exact Hk].
    - intros k Hk. apply in_map_iff in Hk as [[k' e] [Ek Hk]]. cbn in Ek. subst k. apply H.
      apply VMapF.elements_in_iff. exists e. apply InA_alt. exists (k', e). split; [reflexivity | exact Hk].
  Qed.

  Lemma find_c_le : forall KS x m, keys_in KS m -> find_c x m <= (length KS + 1) * (vsize x + 1).
  Proof.
    intros KS x m H. unfold find_c. eapply Nat.le_trans; [apply tfind_c_le |].
    pose proof (card_keys KS m H). unfold VMap.cardinal in *. nia.
  Qed.

  Lemma add_c_le : forall KS x m, keys_in KS m -> add_c x m <= (length KS + 1) * (vsize x + BAL + 1).
  Proof.
    intros KS x m H. unfold add_c. eapply Nat.le_trans; [apply tadd_c_le |].
    pose proof (card_keys KS m H). unfold VMap.cardinal in *. nia.
  Qed.

  Lemma all_c_le : forall KS m, keys_in KS m -> all_c m <= 2 * length KS + 1.
  Proof. intros KS m H. unfold all_c, tall_c. pose proof (card_keys KS m H). unfold VMap.cardinal in *. lia. Qed.

  Lemma keys_in_add : forall KS x e m, keys_in KS m -> In x KS -> keys_in KS (VMap.add x e m).
  Proof.
    intros KS x e m H Hx k Hk. apply VMapF.add_in_iff in Hk as [Hk | Hk]; [subst; exact Hx | apply H, Hk].
  Qed.

  Lemma keys_in_empty : forall KS, keys_in KS (VMap.empty A).
  Proof. intros KS k Hk. apply VMapF.empty_in_iff in Hk. contradiction. Qed.
End AVL.

Arguments find_c {A} x m.
Arguments add_c {A} x m.
Arguments all_c {A} m.
Arguments keys_in {A} KS m.

(** ** Red-black sets *)

Fixpoint sfind_c (x : value) (t : ValueSet.Raw.tree) : nat :=
  match t with
  | ValueSet.Raw.Leaf => 1
  | ValueSet.Raw.Node _ l y r =>
      1 + vcmp_c x y + match value_cmp x y with Lt => sfind_c x l | Eq => 0 | Gt => sfind_c x r end
  end.

Fixpoint sins_c (x : value) (t : ValueSet.Raw.tree) : nat :=
  match t with
  | ValueSet.Raw.Leaf => 1
  | ValueSet.Raw.Node _ l y r =>
      1 + vcmp_c x y + BAL + match value_cmp x y with Lt => sins_c x l | Eq => 0 | Gt => sins_c x r end
  end.

Lemma sfind_c_le : forall x t, sfind_c x t <= (ValueSet.Raw.cardinal t + 1) * (vsize x + 1).
Proof.
  intros x. induction t as [| c l IHl y r IHr]; cbn [sfind_c ValueSet.Raw.cardinal]; [lia |].
  unfold vcmp_c. destruct (value_cmp x y); nia.
Qed.

Lemma sins_c_le : forall x t, sins_c x t <= (ValueSet.Raw.cardinal t + 1) * (vsize x + BAL + 1).
Proof.
  intros x. induction t as [| c l IHl y r IHr]; cbn [sins_c ValueSet.Raw.cardinal]; [lia |].
  unfold vcmp_c. destruct (value_cmp x y); nia.
Qed.

Definition smem_c (x : value) (s : ValueSet.t) : nat := sfind_c x (ValueSet.this s).
Definition sadd_c (x : value) (s : ValueSet.t) : nat := sins_c x (ValueSet.this s) + BAL.

Definition skeys_in (KS : list value) (s : ValueSet.t) : Prop := forall k, ValueSet.In k s -> In k KS.

Lemma scard_keys : forall KS s, skeys_in KS s -> ValueSet.cardinal s <= length KS.
Proof.
  intros KS s H. rewrite ValueSet.cardinal_spec. apply NoDup_incl_length.
  - pose proof (ValueSet.elements_spec2w s) as N. induction (ValueSet.elements s) as [|k l IH]; [constructor |].
    inversion N as [|x l' Hx N']; subst. constructor; [| apply IH, N'].
    intros Hin. apply Hx. apply InA_alt. exists k. split; [reflexivity | exact Hin].
  - intros k Hk. apply H. apply ValueSet.elements_spec1. apply InA_alt. exists k. split; [reflexivity | exact Hk].
Qed.

Lemma smem_c_le : forall KS x s, skeys_in KS s -> smem_c x s <= (length KS + 1) * (vsize x + 1).
Proof.
  intros KS x s H. unfold smem_c. eapply Nat.le_trans; [apply sfind_c_le |].
  pose proof (scard_keys KS s H). unfold ValueSet.cardinal in *. nia.
Qed.

Lemma sadd_c_le : forall KS x s, skeys_in KS s -> sadd_c x s <= (length KS + 2) * (vsize x + BAL + 1).
Proof.
  intros KS x s H. unfold sadd_c. pose proof (sins_c_le x (ValueSet.this s)).
  pose proof (scard_keys KS s H). unfold ValueSet.cardinal in *. nia.
Qed.

Lemma skeys_in_add : forall KS x s, skeys_in KS s -> In x KS -> skeys_in KS (ValueSet.add x s).
Proof.
  intros KS x s H Hx k Hk. apply ValueSet.add_spec in Hk as [Hk | Hk]; [rewrite Hk; exact Hx | apply H, Hk].
Qed.

Lemma skeys_in_empty : forall KS, skeys_in KS ValueSet.empty.
Proof. intros KS k Hk. apply ValueSet.empty_spec in Hk. contradiction. Qed.
