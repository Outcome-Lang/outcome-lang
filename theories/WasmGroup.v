(** * WasmGroup: grouping pairs by key ([GroupCore])

    The hash grouping behind [PSortPairs] (and the fusion piece's
    [PGroupFold]): the elements of a list are grouped by a key; the
    distinct keys are sorted; each key's elements are emitted together,
    sorted among themselves.

    [Section GroupCore] is the value-level core the Wasm code refines:
    - [gkeys l]: the distinct keys of [l], sorted ([sort_dedup kc]);
    - [grp k l]: the elements of [l] whose key is [k], in input order;
    - [gemit l]: for each key of [gkeys l] in order, [sort_dedup cmp] of
      its group.
    [gemit_ok]: when the element order [cmp] refines the key order
    (a smaller key makes a smaller element), [gemit l = sort_dedup cmp l].
    So [PSortPairs] may group first and sort only within the groups, and a
    fold per key ([PGroupFold]) may run over [grp k l] for [k] in
    [gkeys l].

    The Wasm side (open addressing over the key row's words, Fibonacci
    hash, linear probing, a used-slot list, the distinct keys sorted with
    [WasmSortV]'s generic passes) refines [gkeys] and [grp]; see the
    design note "GroupCore" in docs/archive/research/wasm_backend.md. *)

From Stdlib Require Import List Bool Sorting.Sorted.
From OC Require Import Types Order Rules Expr Gir GirFacts.
From OC Require WasmSortV.
Import ListNotations.

Section GroupCore.
  Variable P : gv -> Prop.
  Variable key : gv -> gv.
  Variable kc : gv -> gv -> comparison.
  Variable cmp : gv -> gv -> comparison.

  (** [kc] is a strict total order on the keys of [P] elements. *)
  Let PK (k : gv) : Prop := exists x, P x /\ key x = k.
  Hypothesis HkEq : forall a b, PK a -> PK b -> kc a b = Eq -> a = b.
  Hypothesis HkRefl : forall a, PK a -> kc a a = Eq.
  Hypothesis HkAnti : forall a b, PK a -> PK b -> kc b a = CompOpp (kc a b).
  Hypothesis HkTrans : forall a b c, PK a -> PK b -> PK c -> kc a b = Lt -> kc b c = Lt -> kc a c = Lt.

  (** [cmp] is a strict total order on [P] elements ... *)
  Hypothesis Heq : forall a b, P a -> P b -> cmp a b = Eq -> a = b.
  Hypothesis Hrefl : forall a, P a -> cmp a a = Eq.
  Hypothesis Hanti : forall a b, P a -> P b -> cmp b a = CompOpp (cmp a b).
  Hypothesis Htrans : forall a b c, P a -> P b -> P c -> cmp a b = Lt -> cmp b c = Lt -> cmp a c = Lt.
  (** ... that refines the key order. *)
  Hypothesis Hlex : forall a b, P a -> P b -> kc (key a) (key b) = Lt -> cmp a b = Lt.

  Definition gkeys (l : list gv) : list gv := sort_dedup kc (map key l).

  Definition grp (k : gv) (l : list gv) : list gv :=
    filter (fun x => match kc (key x) k with Eq => true | _ => false end) l.

  Definition gemit (l : list gv) : list gv := flat_map (fun k => sort_dedup cmp (grp k l)) (gkeys l).

  Lemma PK_map : forall l, Forall P l -> Forall PK (map key l).
  Proof.
    intros l H. apply Forall_forall. intros k Hk. apply in_map_iff in Hk. destruct Hk as [x [<- Hx]].
    exists x. split; [rewrite Forall_forall in H; auto | reflexivity].
  Qed.

  Lemma gkeys_ok : forall l, Forall P l ->
    StronglySorted (fun a b => kc a b = Lt) (gkeys l) /\ (forall k, In k (gkeys l) <-> In k (map key l)).
  Proof. intros l H. apply (sort_dedup_ok kc PK HkEq HkRefl HkAnti HkTrans). apply PK_map. exact H. Qed.

  Lemma grp_in : forall k l x, In x (grp k l) <-> In x l /\ kc (key x) k = Eq.
  Proof.
    intros k l x. unfold grp. rewrite filter_In.
    destruct (kc (key x) k); split; intros [A B]; try discriminate; auto.
  Qed.

  Lemma grp_P : forall k l, Forall P l -> Forall P (grp k l).
  Proof.
    intros k l H. apply Forall_forall. intros x Hx. apply grp_in in Hx. rewrite Forall_forall in H. apply H, Hx.
  Qed.

  Lemma grp_sorted : forall k l, Forall P l ->
    StronglySorted (fun a b => cmp a b = Lt) (sort_dedup cmp (grp k l)) /\
    (forall x, In x (sort_dedup cmp (grp k l)) <-> In x l /\ kc (key x) k = Eq).
  Proof.
    intros k l H. destruct (sort_dedup_ok cmp P Heq Hrefl Hanti Htrans (grp k l) (grp_P k l H)) as [S I].
    split; [exact S |]. intros x. rewrite I. apply grp_in.
  Qed.

  (** An element of a group has that group's key. *)
  Lemma grp_key : forall k l x, Forall P l -> In k (gkeys l) -> In x l -> kc (key x) k = Eq -> key x = k.
  Proof.
    intros k l x H Hk Hx E. apply HkEq; [exists x; split; [rewrite Forall_forall in H; auto | reflexivity] | | exact E].
    apply (proj2 (gkeys_ok l H)) in Hk. apply in_map_iff in Hk. destruct Hk as [y [<- Hy]].
    exists y. split; [rewrite Forall_forall in H; auto | reflexivity].
  Qed.

  Lemma gemit_in : forall l, Forall P l -> forall x, In x (gemit l) <-> In x l.
  Proof.
    intros l H x. unfold gemit. rewrite in_flat_map. split.
    - intros [k [_ Hx]]. apply (proj2 (grp_sorted k l H)) in Hx. apply Hx.
    - intros Hx. exists (key x). split.
      + apply (proj2 (gkeys_ok l H)). apply in_map. exact Hx.
      + apply (proj2 (grp_sorted (key x) l H)). split; [exact Hx |]. apply HkRefl.
        exists x. split; [rewrite Forall_forall in H; auto | reflexivity].
  Qed.

  Lemma gemit_sorted_aux : forall ks l, Forall P l ->
    StronglySorted (fun a b => kc a b = Lt) ks -> (forall k, In k ks -> In k (gkeys l)) ->
    StronglySorted (fun a b => cmp a b = Lt) (flat_map (fun k => sort_dedup cmp (grp k l)) ks).
  Proof.
    induction ks as [|k ks IH]; intros l H S Inc; cbn [flat_map]; [constructor |].
    inversion S as [| ? ? S' F]; subst. rewrite Forall_forall in F.
    destruct (grp_sorted k l H) as [Sg Ig].
    assert (Rest : StronglySorted (fun a b => cmp a b = Lt) (flat_map (fun k => sort_dedup cmp (grp k l)) ks))
      by (apply IH; [exact H | exact S' | intros k' Hk'; apply Inc; right; exact Hk']).
    assert (Cross : forall x y, In x (sort_dedup cmp (grp k l)) ->
                      In y (flat_map (fun k => sort_dedup cmp (grp k l)) ks) -> cmp x y = Lt).
    { intros x y Hx Hy. apply in_flat_map in Hy. destruct Hy as [k' [Hk' Hy]].
      apply Ig in Hx. destruct Hx as [Hx Ex]. apply (proj2 (grp_sorted k' l H)) in Hy. destruct Hy as [Hy Ey].
      rewrite Forall_forall in H. apply Hlex; [auto | auto |].
      rewrite (grp_key k l x (proj2 (Forall_forall P l) H) (Inc k (or_introl eq_refl)) Hx Ex).
      rewrite (grp_key k' l y (proj2 (Forall_forall P l) H) (Inc k' (or_intror Hk')) Hy Ey).
      apply F. exact Hk'. }
    clear IH S S' F Ig.
    induction (sort_dedup cmp (grp k l)) as [|x g IHg]; cbn [List.app]; [exact Rest |].
    inversion Sg as [| ? ? Sg' Fg]; subst. constructor.
    - apply IHg; [exact Sg' |]. intros a b Ha Hb. apply Cross; [right; exact Ha | exact Hb].
    - apply Forall_forall. intros y Hy. apply in_app_or in Hy. destruct Hy as [Hy | Hy].
      + rewrite Forall_forall in Fg. auto.
      + apply Cross; [left; reflexivity | exact Hy].
  Qed.

  Theorem gemit_ok : forall l, Forall P l -> gemit l = sort_dedup cmp l.
  Proof.
    intros l H. apply (WasmSortV.sort_dedup_eq cmp P Heq Hrefl Hanti Htrans); [exact H | | | apply gemit_in; exact H].
    - apply Forall_forall. intros x Hx. apply (gemit_in l H) in Hx. rewrite Forall_forall in H. auto.
    - apply gemit_sorted_aux; [exact H | apply (proj1 (gkeys_ok l H)) | auto].
  Qed.
End GroupCore.
Print Assumptions gemit_ok.
