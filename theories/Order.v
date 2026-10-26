(** * A total order on values, and canonical sorted lists.

    Aggregation ([collect]) turns a *set* of values into a list. To keep the
    result deterministic, the list is the unique strictly sorted list with
    those elements ([sorted_unique]). It is computed with the standard
    library's verified red-black sets, ordered by [value_cmp]. *)

From Stdlib Require Import ZArith NArith String Ascii List Bool Sorting.Sorted Lia.
From Stdlib Require Import MSets MSetRBT Orders RelationClasses Morphisms SetoidList.
From Stdlib Require Import Sorting.Mergesort Sorting.Permutation.
From OC Require Import Types.
Import ListNotations.

(** Strings are compared as character lists: recursion directly on an
    extracted (native) string would copy it at every step. *)
Fixpoint chars_cmp (a b : list ascii) : comparison :=
  match a, b with
  | [], [] => Eq
  | [], _ :: _ => Lt
  | _ :: _, [] => Gt
  | x :: a', y :: b' =>
      match N.compare (N_of_ascii x) (N_of_ascii y) with
      | Eq => chars_cmp a' b'
      | c => c
      end
  end.

Definition str_cmp (a b : string) : comparison :=
  chars_cmp (list_ascii_of_string a) (list_ascii_of_string b).

Lemma chars_cmp_refl : forall a, chars_cmp a a = Eq.
Proof. induction a; simpl; auto. rewrite N.compare_refl. auto. Qed.

Lemma chars_cmp_eq : forall a b, chars_cmp a b = Eq -> a = b.
Proof.
  induction a as [|x a IH]; destruct b as [|y b]; simpl; intros H; try discriminate; auto.
  destruct (N.compare_spec (N_of_ascii x) (N_of_ascii y)) as [E|E|E]; try discriminate.
  rewrite (IH b H).
  rewrite <- (ascii_N_embedding x), <- (ascii_N_embedding y), E. reflexivity.
Qed.

Lemma chars_cmp_antisym : forall a b, chars_cmp b a = CompOpp (chars_cmp a b).
Proof.
  induction a as [|x a IH]; destruct b as [|y b]; simpl; auto.
  replace (N.compare (N_of_ascii y) (N_of_ascii x))
    with (CompOpp (N.compare (N_of_ascii x) (N_of_ascii y)))
    by (apply N.compare_antisym || (symmetry; apply N.compare_antisym)).
  destruct (N.compare (N_of_ascii x) (N_of_ascii y)); simpl; auto.
Qed.

Lemma chars_cmp_trans : forall a b c,
  chars_cmp a b = Lt -> chars_cmp b c = Lt -> chars_cmp a c = Lt.
Proof.
  induction a as [|x a IH]; destruct b as [|y b]; destruct c as [|z c];
    simpl; intros H1 H2; try discriminate; auto.
  destruct (N.compare_spec (N_of_ascii x) (N_of_ascii y)) as [E1|E1|E1];
  destruct (N.compare_spec (N_of_ascii y) (N_of_ascii z)) as [E2|E2|E2];
  destruct (N.compare_spec (N_of_ascii x) (N_of_ascii z)) as [E3|E3|E3];
    try discriminate; try lia; eauto.
Qed.

Lemma str_cmp_refl : forall a, str_cmp a a = Eq.
Proof. intros a. apply chars_cmp_refl. Qed.

Lemma str_cmp_eq : forall a b, str_cmp a b = Eq -> a = b.
Proof.
  unfold str_cmp. intros a b H. apply chars_cmp_eq in H.
  rewrite <- (string_of_list_ascii_of_string a), <- (string_of_list_ascii_of_string b), H.
  reflexivity.
Qed.

Lemma str_cmp_antisym : forall a b, str_cmp b a = CompOpp (str_cmp a b).
Proof. intros a b. apply chars_cmp_antisym. Qed.

Lemma str_cmp_trans : forall a b c, str_cmp a b = Lt -> str_cmp b c = Lt -> str_cmp a c = Lt.
Proof. intros a b c. apply chars_cmp_trans. Qed.

Definition tag (v : value) : nat :=
  match v with
  | VUnit => 0 | VBool _ => 1 | VInt _ => 2 | VStr _ => 3 | VPair _ _ => 4
  | VInl _ => 5 | VInr _ => 6 | VNil => 7 | VCons _ _ => 8
  end.

Definition bool_cmp (a b : bool) : comparison :=
  match a, b with
  | false, true => Lt
  | true, false => Gt
  | _, _ => Eq
  end.

Definition lex (c k : comparison) : comparison :=
  match c with Eq => k | _ => c end.

Fixpoint value_cmp (a b : value) : comparison :=
  match a, b with
  | VUnit, VUnit => Eq
  | VBool x, VBool y => bool_cmp x y
  | VInt x, VInt y => Z.compare x y
  | VStr x, VStr y => str_cmp x y
  (* Written as a match, not with [lex]: extracted to OCaml, the second
     comparison then only runs when the first parts are equal. *)
  | VPair a1 a2, VPair b1 b2 =>
      match value_cmp a1 b1 with Eq => value_cmp a2 b2 | c => c end
  | VInl x, VInl y => value_cmp x y
  | VInr x, VInr y => value_cmp x y
  | VNil, VNil => Eq
  | VCons h1 t1, VCons h2 t2 =>
      match value_cmp h1 h2 with Eq => value_cmp t1 t2 | c => c end
  | _, _ => Nat.compare (tag a) (tag b)
  end.

Lemma value_cmp_refl : forall a, value_cmp a a = Eq.
Proof.
  induction a; simpl; auto.
  - destruct b; auto.
  - apply Z.compare_refl.
  - apply str_cmp_refl.
  - rewrite IHa1. auto.
  - rewrite IHa1. auto.
Qed.

Lemma value_cmp_eq : forall a b, value_cmp a b = Eq -> a = b.
Proof.
  induction a as [| x | x | x | a1 IH1 a2 IH2 | a1 IH1 | a1 IH1 | | a1 IH1 a2 IH2];
    destruct b as [| y | y | y | b1 b2 | b1 | b1 | | b1 b2];
    simpl; intros H; try discriminate; auto.
  - destruct x, y; simpl in H; congruence.
  - apply Z.compare_eq in H. subst. auto.
  - apply str_cmp_eq in H. subst. auto.
  - destruct (value_cmp a1 b1) eqn:E; simpl in H; try discriminate.
    rewrite (IH1 _ E), (IH2 _ H). auto.
  - rewrite (IH1 _ H). auto.
  - rewrite (IH1 _ H). auto.
  - destruct (value_cmp a1 b1) eqn:E; simpl in H; try discriminate.
    rewrite (IH1 _ E), (IH2 _ H). auto.
Qed.

Lemma value_cmp_antisym : forall a b, value_cmp b a = CompOpp (value_cmp a b).
Proof.
  induction a as [| x | x | x | a1 IH1 a2 IH2 | a1 IH1 | a1 IH1 | | a1 IH1 a2 IH2];
    destruct b as [| y | y | y | b1 b2 | b1 | b1 | | b1 b2];
    simpl; auto.
  - destruct x, y; auto.
  - apply Z.compare_antisym.
  - apply str_cmp_antisym.
  - rewrite IH1, IH2. destruct (value_cmp a1 b1); auto.
  - rewrite IH1, IH2. destruct (value_cmp a1 b1); auto.
Qed.

Ltac lex_trans_case IH1 IH2 :=
  match goal with
  | H1 : match value_cmp ?a1 ?b1 with _ => _ end = Lt,
    H2 : match value_cmp ?b1 ?c1 with _ => _ end = Lt |- _ =>
      destruct (value_cmp a1 b1) eqn:E1; destruct (value_cmp b1 c1) eqn:E2;
      simpl in H1, H2; try discriminate;
      [ apply value_cmp_eq in E1; apply value_cmp_eq in E2; subst;
        rewrite value_cmp_refl; simpl; eauto
      | apply value_cmp_eq in E1; subst; rewrite E2; reflexivity
      | apply value_cmp_eq in E2; subst; rewrite E1; reflexivity
      | rewrite (IH1 _ _ E1 E2); reflexivity ]
  end.

Lemma value_cmp_trans : forall a b c,
  value_cmp a b = Lt -> value_cmp b c = Lt -> value_cmp a c = Lt.
Proof.
  induction a as [| x | x | x | a1 IH1 a2 IH2 | a1 IH1 | a1 IH1 | | a1 IH1 a2 IH2];
    destruct b as [| y | y | y | b1 b2 | b1 | b1 | | b1 b2];
    destruct c as [| z | z | z | c1 c2 | c1 | c1 | | c1 c2];
    simpl; intros H1 H2; try discriminate; try reflexivity; eauto.
  - destruct x, y, z; simpl in *; congruence.
  - rewrite Z.compare_lt_iff in *. lia.
  - eapply str_cmp_trans; eauto.
  - lex_trans_case IH1 IH2.
  - lex_trans_case IH1 IH2.
Qed.

(** ** Sorted lists *)

Definition vlt (a b : value) : Prop := value_cmp a b = Lt.

(** Values as an ordered type, for the standard library's verified sets. *)
Module ValueOT <: OrderedType.
  Definition t := value.
  Definition eq := @Logic.eq value.
  #[global] Instance eq_equiv : Equivalence eq := eq_equivalence.
  Definition lt := vlt.
  #[global] Instance lt_strorder : StrictOrder lt.
  Proof.
    split.
    - intros x H. unfold lt, vlt in H. rewrite value_cmp_refl in H. discriminate.
    - intros x y z. apply value_cmp_trans.
  Qed.
  #[global] Instance lt_compat : Proper (eq ==> eq ==> iff) lt.
  Proof. intros x x' Hx y y' Hy. unfold eq in *. subst. reflexivity. Qed.
  Definition compare := value_cmp.
  Lemma compare_spec : forall x y, CompareSpec (eq x y) (lt x y) (lt y x) (compare x y).
  Proof.
    intros x y. unfold compare, eq, lt, vlt.
    destruct (value_cmp x y) eqn:E; constructor.
    - apply value_cmp_eq. auto.
    - auto.
    - rewrite value_cmp_antisym, E. reflexivity.
  Qed.
  Definition eq_dec := value_eq_dec.
End ValueOT.

Module ValueSet := MSetRBT.Make ValueOT.

Fixpoint vsorted_b (l : list value) : bool :=
  match l with
  | x :: ((y :: _) as t) => match value_cmp x y with Lt => vsorted_b t | _ => false end
  | _ => true
  end.

(** ** Sorting by merge sort, then dropping adjacent duplicates *)

Section Dedup.
  Variable A : Type.
  Variable cmp : A -> A -> comparison.
  Hypothesis cmp_eq : forall a b, cmp a b = Eq -> a = b.
  Hypothesis cmp_antisym : forall a b, cmp b a = CompOpp (cmp a b).
  Hypothesis cmp_trans : forall a b c, cmp a b = Lt -> cmp b c = Lt -> cmp a c = Lt.

  Definition cle (a b : A) : bool := match cmp a b with Gt => false | _ => true end.
  Definition clt (a b : A) : Prop := cmp a b = Lt.

  Fixpoint dedup (l : list A) : list A :=
    match l with
    | x :: ((y :: _) as t) => match cmp x y with Eq => dedup t | _ => x :: dedup t end
    | _ => l
    end.

  Lemma cmp_refl : forall a, cmp a a = Eq.
  Proof.
    intros a. pose proof (cmp_antisym a a) as H.
    destruct (cmp a a); simpl in H; congruence.
  Qed.

  Lemma dedup_in : forall l a, In a (dedup l) <-> In a l.
  Proof.
    induction l as [|x t IH]; intros a; [simpl; tauto |].
    destruct t as [|y t']; [simpl; tauto |].
    cbn [dedup]. destruct (cmp x y) eqn:E.
    - rewrite IH. apply cmp_eq in E. subst y. simpl. tauto.
    - simpl. rewrite <- (IH a). simpl. tauto.
    - simpl. rewrite <- (IH a). simpl. tauto.
  Qed.

  Lemma cle_trans : forall a b c, cle a b = true -> cle b c = true -> cle a c = true.
  Proof.
    unfold cle. intros a b c H1 H2.
    destruct (cmp a b) eqn:E1; try discriminate; destruct (cmp b c) eqn:E2; try discriminate.
    - apply cmp_eq in E1, E2. subst. rewrite cmp_refl. auto.
    - apply cmp_eq in E1. subst. rewrite E2. auto.
    - apply cmp_eq in E2. subst. rewrite E1. auto.
    - rewrite (cmp_trans _ _ _ E1 E2). auto.
  Qed.

  Lemma dedup_sorted : forall l, StronglySorted (fun a b => cle a b = true) l -> StronglySorted clt (dedup l).
  Proof.
    induction l as [|x t IH]; intros S; [constructor |].
    inversion S as [|x' t' St Ft]; subst. rewrite Forall_forall in Ft.
    destruct t as [|y t']; [repeat constructor |].
    assert (Hd : dedup (x :: y :: t') =
      match cmp x y with Eq => dedup (y :: t') | _ => x :: dedup (y :: t') end) by reflexivity.
    rewrite Hd. destruct (cmp x y) eqn:E; [apply IH; auto | |].
    - constructor; [apply IH; auto |]. apply Forall_forall. intros z Hz.
      rewrite dedup_in in Hz. pose proof (Ft z Hz) as Hxz. unfold cle, clt in *.
      destruct (cmp x z) eqn:Exz; try discriminate; auto.
      exfalso. apply cmp_eq in Exz. subst z.
      inversion St as [|y' t'' St' Fy]; subst. rewrite Forall_forall in Fy.
      destruct Hz as [Hyx | Hz]; [subst; rewrite cmp_refl in E; discriminate |].
      pose proof (Fy x Hz) as Hyx. unfold cle in Hyx.
      rewrite (cmp_antisym x y), E in Hyx. simpl in Hyx. discriminate.
    - exfalso. pose proof (Ft y (or_introl eq_refl)) as H. unfold cle in H. rewrite E in H. discriminate.
  Qed.
End Dedup.

Module ValueOrder <: Orders.TotalLeBool'.
  Definition t := value.
  Definition leb (a b : value) : bool := cle value value_cmp a b.
  Theorem leb_total : forall a b, leb a b = true \/ leb b a = true.
  Proof.
    intros a b. unfold leb, cle. rewrite (value_cmp_antisym a b).
    destruct (value_cmp a b); auto.
  Qed.
End ValueOrder.

Module ValueSort := Sort ValueOrder.

(** The canonical (strictly sorted, duplicate-free) form of a list: free when
    the list already is. *)
Definition canon (l : list value) : list value :=
  if vsorted_b l then l else dedup value value_cmp (ValueSort.sort l).

Lemma vsorted_b_sorted : forall l, vsorted_b l = true -> StronglySorted vlt l.
Proof.
  intros l H. apply Sorted_StronglySorted; [intros x y z; apply value_cmp_trans |].
  induction l as [|x l IH]; [constructor |].
  destruct l as [|y l]; [repeat constructor |].
  simpl in H. destruct (value_cmp x y) eqn:E; try discriminate.
  constructor; auto.
Qed.

Fixpoint list_to_value (l : list value) : value :=
  match l with
  | [] => VNil
  | h :: t => VCons h (list_to_value t)
  end.

Lemma canon_in : forall l x, In x (canon l) <-> In x l.
Proof.
  intros l x. unfold canon. destruct (vsorted_b l); [tauto |].
  rewrite (dedup_in value value_cmp value_cmp_eq). split; apply Permutation_in;
    [symmetry; apply ValueSort.Permuted_sort | apply ValueSort.Permuted_sort].
Qed.

Lemma canon_sorted : forall l, StronglySorted vlt (canon l).
Proof.
  intros l. unfold canon. destruct (vsorted_b l) eqn:Hs; [apply vsorted_b_sorted; auto |].
  apply (dedup_sorted value value_cmp value_cmp_eq value_cmp_antisym).
  apply Sorted_StronglySorted; [intros a b c; apply (cle_trans value value_cmp value_cmp_eq value_cmp_antisym value_cmp_trans) |].
  apply Sorted_LocallySorted_iff. apply ValueSort.LocallySorted_sort.
Qed.

Lemma sorted_unique : forall l1 l2,
  StronglySorted vlt l1 -> StronglySorted vlt l2 ->
  (forall x, In x l1 <-> In x l2) -> l1 = l2.
Proof.
  induction l1 as [|h1 t1 IH]; intros l2 S1 S2 Hiff; destruct l2 as [|h2 t2]; auto.
  - exfalso. apply (Hiff h2). simpl. auto.
  - exfalso. apply (Hiff h1). simpl. auto.
  - inversion S1 as [|x1 y1 St1 F1]; inversion S2 as [|x2 y2 St2 F2]; subst.
    rewrite Forall_forall in F1, F2.
    assert (Hh : h1 = h2).
    { destruct (proj1 (Hiff h1) (or_introl eq_refl)) as [H | H]; auto.
      destruct (proj2 (Hiff h2) (or_introl eq_refl)) as [H' | H']; auto.
      pose proof (F2 _ H) as L1. pose proof (F1 _ H') as L2.
      unfold vlt in *. rewrite value_cmp_antisym, L2 in L1. discriminate. }
    subst h2. f_equal. apply IH; auto.
    intros x. split; intros Hx.
    + destruct (proj1 (Hiff x) (or_intror Hx)) as [H | H]; auto.
      subst. pose proof (F1 _ Hx). unfold vlt in *. rewrite value_cmp_refl in *. discriminate.
    + destruct (proj2 (Hiff x) (or_intror Hx)) as [H | H]; auto.
      subst. pose proof (F2 _ Hx). unfold vlt in *. rewrite value_cmp_refl in *. discriminate.
Qed.

Lemma list_to_value_typed : forall l t,
  (forall v, In v l -> check_value v t = true) -> check_value (list_to_value l) (TList t) = true.
Proof.
  induction l as [|h l IH]; intros t H; simpl; auto.
  rewrite (H h (or_introl eq_refl)). simpl. apply IH. intros v Hv. apply H. simpl. auto.
Qed.

(** ** Value-keyed maps (verified AVL maps), used as join indexes *)

From Stdlib Require FMapAVL FMapFacts.

Module ValueOTF <: Stdlib.Structures.OrderedType.OrderedType.
  Definition t := value.
  Definition eq := @Logic.eq value.
  Definition lt := vlt.
  Lemma eq_refl : forall x, eq x x.
  Proof. intros x. reflexivity. Qed.
  Lemma eq_sym : forall x y, eq x y -> eq y x.
  Proof. unfold eq. intros. symmetry. auto. Qed.
  Lemma eq_trans : forall x y z, eq x y -> eq y z -> eq x z.
  Proof. unfold eq. intros. congruence. Qed.
  Lemma lt_trans : forall x y z, lt x y -> lt y z -> lt x z.
  Proof. intros x y z. apply value_cmp_trans. Qed.
  Lemma lt_not_eq : forall x y, lt x y -> ~ eq x y.
  Proof. unfold lt, vlt, eq. intros x y H Hxy. subst. rewrite value_cmp_refl in H. discriminate. Qed.
  Definition compare (x y : value) : Stdlib.Structures.OrderedType.Compare lt eq x y.
  Proof.
    destruct (value_cmp x y) eqn:E.
    - apply Stdlib.Structures.OrderedType.EQ. apply value_cmp_eq. exact E.
    - apply Stdlib.Structures.OrderedType.LT. exact E.
    - apply Stdlib.Structures.OrderedType.GT. unfold lt, vlt. rewrite value_cmp_antisym, E. reflexivity.
  Defined.
  Definition eq_dec := value_eq_dec.
End ValueOTF.

Module VMap := FMapAVL.Make ValueOTF.
Module VMapF := FMapFacts.WFacts VMap.

(** ** Relation-keyed maps and sets

    Relation maps and sets of relations are keyed by [VStr r]. Their keys
    are compared by [rk_cmp]: names by length first, then by [str_cmp]. That
    is a strict total order like [value_cmp] (it is [value_cmp] after an
    injective encoding, [rk_cmp_enc]), but two names of different lengths
    are told apart without looking at their characters, which is the common
    case when a lookup descends the tree. Nothing observable depends on
    this order: it is internal to the maps (facts and values keep
    [value_cmp]'s order). *)

Definition enc_rk (v : value) : value :=
  match v with
  | VStr x => VInl (VPair (VInt (Z.of_nat (String.length x))) (VStr x))
  | _ => VInr v
  end.

Definition rk_cmp (a b : value) : comparison :=
  match a, b with
  | VStr x, VStr y =>
      (* [Nat.ltb] rather than [Nat.compare]: extracted, it is typed [int] *)
      if Nat.ltb (String.length x) (String.length y) then Lt
      else if Nat.ltb (String.length y) (String.length x) then Gt
      else str_cmp x y
  | VStr _, _ => Lt
  | _, VStr _ => Gt
  | _, _ => value_cmp a b
  end.

Lemma rk_cmp_enc : forall a b, rk_cmp a b = value_cmp (enc_rk a) (enc_rk b).
Proof.
  intros a b. destruct a; destruct b; try reflexivity.
  cbn -[Z.compare Z.of_nat String.length str_cmp Nat.ltb]. rewrite Nat2Z.inj_compare.
  destruct (Nat.ltb (String.length s) (String.length s0)) eqn:E1.
  - apply Nat.ltb_lt in E1. apply Nat.compare_lt_iff in E1. rewrite E1. reflexivity.
  - destruct (Nat.ltb (String.length s0) (String.length s)) eqn:E2.
    + apply Nat.ltb_lt in E2. apply Nat.compare_gt_iff in E2. rewrite E2. reflexivity.
    + apply Nat.ltb_ge in E1, E2. assert (E : String.length s = String.length s0) by lia.
      rewrite E, Nat.compare_refl. reflexivity.
Qed.

Lemma enc_rk_inj : forall a b, enc_rk a = enc_rk b -> a = b.
Proof. intros a b. destruct a; destruct b; cbn; intros H; inversion H; subst; reflexivity. Qed.

Lemma rk_cmp_refl : forall a, rk_cmp a a = Eq.
Proof. intros a. rewrite rk_cmp_enc. apply value_cmp_refl. Qed.

Lemma rk_cmp_eq : forall a b, rk_cmp a b = Eq -> a = b.
Proof. intros a b H. rewrite rk_cmp_enc in H. apply enc_rk_inj, value_cmp_eq, H. Qed.

Lemma rk_cmp_antisym : forall a b, rk_cmp b a = CompOpp (rk_cmp a b).
Proof. intros a b. rewrite !rk_cmp_enc. apply value_cmp_antisym. Qed.

Lemma rk_cmp_trans : forall a b c, rk_cmp a b = Lt -> rk_cmp b c = Lt -> rk_cmp a c = Lt.
Proof. intros a b c. rewrite !rk_cmp_enc. apply value_cmp_trans. Qed.

Definition rklt (a b : value) : Prop := rk_cmp a b = Lt.

Module RelKeyOT <: OrderedType.
  Definition t := value.
  Definition eq := @Logic.eq value.
  #[global] Instance eq_equiv : Equivalence eq := eq_equivalence.
  Definition lt := rklt.
  #[global] Instance lt_strorder : StrictOrder lt.
  Proof.
    split.
    - intros x H. unfold lt, rklt in H. rewrite rk_cmp_refl in H. discriminate.
    - intros x y z. apply rk_cmp_trans.
  Qed.
  #[global] Instance lt_compat : Proper (eq ==> eq ==> iff) lt.
  Proof. intros x x' Hx y y' Hy. unfold eq in *. subst. reflexivity. Qed.
  Definition compare := rk_cmp.
  Lemma compare_spec : forall x y, CompareSpec (eq x y) (lt x y) (lt y x) (compare x y).
  Proof.
    intros x y. unfold compare, eq, lt, rklt.
    destruct (rk_cmp x y) eqn:E; constructor.
    - apply rk_cmp_eq. auto.
    - auto.
    - rewrite rk_cmp_antisym, E. reflexivity.
  Qed.
  Definition eq_dec := value_eq_dec.
End RelKeyOT.

Module RSet := MSetRBT.Make RelKeyOT.

Module RelKeyOTF <: Stdlib.Structures.OrderedType.OrderedType.
  Definition t := value.
  Definition eq := @Logic.eq value.
  Definition lt := rklt.
  Lemma eq_refl : forall x, eq x x.
  Proof. intros x. reflexivity. Qed.
  Lemma eq_sym : forall x y, eq x y -> eq y x.
  Proof. unfold eq. intros. symmetry. auto. Qed.
  Lemma eq_trans : forall x y z, eq x y -> eq y z -> eq x z.
  Proof. unfold eq. intros. congruence. Qed.
  Lemma lt_trans : forall x y z, lt x y -> lt y z -> lt x z.
  Proof. intros x y z. apply rk_cmp_trans. Qed.
  Lemma lt_not_eq : forall x y, lt x y -> ~ eq x y.
  Proof. unfold lt, rklt, eq. intros x y H Hxy. subst. rewrite rk_cmp_refl in H. discriminate. Qed.
  Definition compare (x y : value) : Stdlib.Structures.OrderedType.Compare lt eq x y.
  Proof.
    destruct (rk_cmp x y) eqn:E.
    - apply Stdlib.Structures.OrderedType.EQ. apply rk_cmp_eq. exact E.
    - apply Stdlib.Structures.OrderedType.LT. exact E.
    - apply Stdlib.Structures.OrderedType.GT. unfold lt, rklt. rewrite rk_cmp_antisym, E. reflexivity.
  Defined.
  Definition eq_dec := value_eq_dec.
End RelKeyOTF.

Module RMap := FMapAVL.Make RelKeyOTF.
Module RMapF := FMapFacts.WFacts RMap.
