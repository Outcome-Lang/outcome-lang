(** * Uniform integer grids

    Buckets are verified AVL maps. Queries visit only intersecting cells,
    then restore source order using unique position tags. No machine-sized
    conversion is made until the number of cells is bounded. Large boxes
    fall back to the original source. Negative coordinates use floor division. *)

From Stdlib Require Import List Bool ZArith Lia Sorting.Sorted.
From OC Require Import Types Order Expr Rules Safety.
Import ListNotations.

Definition grid_map := VMap.t (list value).
Definition grid_get (m : grid_map) (k : value) : list value :=
  match VMap.find k m with Some vs => vs | None => [] end.

Fixpoint grid_build_from (key : value -> value) (vs : list value) (m : grid_map) : grid_map :=
  match vs with
  | [] => m
  | v :: vs' => grid_build_from key vs' (VMap.add (key v) (v :: grid_get m (key v)) m)
  end.
Definition grid_build (key : value -> value) (vs : list value) : grid_map := grid_build_from key vs (VMap.empty _).

Lemma grid_build_from_spec : forall key vs m k v,
  In v (grid_get (grid_build_from key vs m) k) <-> In v (grid_get m k) \/ (In v vs /\ key v = k).
Proof.
  intros key vs. induction vs as [|a vs IH]; intros m k v.
  - cbn. tauto.
  - cbn [grid_build_from]. rewrite IH. unfold grid_get at 1. rewrite VMapF.add_o.
    destruct (ValueOTF.eq_dec (key a) k) as [E|E].
    + change (key a = k) in E. subst k. cbn [In]. intuition congruence.
    + change (key a <> k) in E. fold (grid_get m k). cbn [In]. intuition congruence.
Qed.

Lemma grid_build_spec : forall key vs k v,
  In v (grid_get (grid_build key vs) k) <-> In v vs /\ key v = k.
Proof.
  intros key vs k v. unfold grid_build. rewrite grid_build_from_spec.
  unfold grid_get. rewrite VMapF.empty_o. cbn. tauto.
Qed.

Definition grid_pick (m : grid_map) (ks : list value) : list value :=
  canon (flat_map (grid_get m) ks).

Lemma grid_pick_spec : forall key vs ks v,
  In v (grid_pick (grid_build key vs) ks) <-> In v vs /\ In (key v) ks.
Proof.
  intros key vs ks v. unfold grid_pick. rewrite canon_in, in_flat_map.
  split.
  - intros [k [Hk Hv]]. apply grid_build_spec in Hv as [Hv <-]. auto.
  - intros [Hv Hk]. exists (key v). split; [exact Hk | apply grid_build_spec; auto].
Qed.

Lemma grid_filter_sorted : forall p vs, StronglySorted vlt vs -> StronglySorted vlt (filter p vs).
Proof.
  intros p vs H. induction H; cbn; [constructor |]. destruct (p a); [constructor |]; auto.
  apply Forall_forall. intros x Hx. apply filter_In in Hx as [Hx _]. eapply Forall_forall; eauto.
Qed.

Definition grid_mem (k : value) (ks : list value) : bool := existsb (value_eqb k) ks.
Lemma grid_mem_spec : forall k ks, grid_mem k ks = true <-> In k ks.
Proof.
  intros k ks. unfold grid_mem. rewrite existsb_exists. split.
  - intros [x [Hx E]]. apply value_eqb_eq in E. subst. exact Hx.
  - intros H. exists k. split; [exact H |]. unfold value_eqb. destruct (value_eq_dec k k); congruence.
Qed.

Lemma grid_pick_filter : forall key vs ks, StronglySorted vlt vs ->
  grid_pick (grid_build key vs) ks = filter (fun v => grid_mem (key v) ks) vs.
Proof.
  intros key vs ks H. apply sorted_unique.
  - apply canon_sorted.
  - apply grid_filter_sorted, H.
  - intros v. rewrite grid_pick_spec, filter_In, grid_mem_spec. reflexivity.
Qed.

(** Tagging preserves both duplicates and arbitrary source order. *)
Fixpoint grid_tag (n : Z) (vs : list value) : list value :=
  match vs with [] => [] | v :: vs' => VPair (VInt n) v :: grid_tag (n + 1) vs' end.
Definition grid_payload (v : value) : value := match v with VPair _ x => x | _ => VUnit end.

Lemma grid_tag_rank : forall vs n x, In x (grid_tag n vs) ->
  exists i v, x = VPair (VInt i) v /\ (n <= i)%Z.
Proof.
  induction vs as [|v vs IH]; intros n x H; cbn in H; [contradiction |].
  destruct H as [<-|H]; [exists n, v; split; [reflexivity | lia] |].
  destruct (IH _ _ H) as [i [w [-> Hi]]]. exists i, w. split; [reflexivity | lia].
Qed.

Lemma grid_tag_sorted : forall vs n, StronglySorted vlt (grid_tag n vs).
Proof.
  induction vs as [|v vs IH]; intros n; cbn; constructor; [apply IH |].
  apply Forall_forall. intros x Hx. destruct (grid_tag_rank _ _ _ Hx) as [i [w [-> Hi]]].
  unfold vlt. cbn [value_cmp]. assert (Z.compare n i = Lt) as E by (apply Z.compare_lt_iff; lia).
  rewrite E. reflexivity.
Qed.

Lemma grid_untag : forall vs n, map grid_payload (grid_tag n vs) = vs.
Proof. induction vs; intros n; cbn; [reflexivity | rewrite IHvs; reflexivity]. Qed.

Lemma grid_map_filter : forall A B (f : A -> B) p l,
  map f (filter (fun x => p (f x)) l) = filter p (map f l).
Proof. intros A B f p l. induction l; cbn; [reflexivity |]. destruct (p (f a)); cbn; rewrite IHl; reflexivity. Qed.

Lemma grid_pick_payload : forall key vs ks,
  map grid_payload (grid_pick (grid_build (fun t => key (grid_payload t)) (grid_tag 0 vs)) ks) =
  filter (fun v => grid_mem (key v) ks) vs.
Proof.
  intros key vs ks. rewrite grid_pick_filter by apply grid_tag_sorted.
  rewrite (grid_map_filter value value grid_payload (fun v => grid_mem (key v) ks)), grid_untag. reflexivity.
Qed.

(** A width of at least one; all coordinates and cell arithmetic are Z. *)
Definition grid_width (w : Z) : Z := Z.max 1 w.
Definition grid_cell (w z : Z) : Z := (z / grid_width w)%Z.
Definition grid_key (w : Z) (zs : list Z) : value := list_to_value (map (fun z => VInt (grid_cell w z)) zs).
Definition grid_between (z : Z) (b : Z * Z) : Prop := (fst b <= z <= snd b)%Z.
Definition grid_cell_limit : nat := Nat.pow 2 12.

Definition grid_axis (w lo hi : Z) : option (list Z) :=
  let a := grid_cell w lo in
  let count := (grid_cell w hi - a + 1)%Z in
  if (count <=? 4096)%Z then Some (map (fun n => (a + Z.of_nat n)%Z) (seq 0 (Z.to_nat count))) else None.

Lemma grid_axis_complete : forall w lo hi zs z, grid_axis w lo hi = Some zs ->
  (lo <= z <= hi)%Z -> In (grid_cell w z) zs.
Proof.
  intros w lo hi zs z H B. unfold grid_axis in H.
  destruct (Z.leb _ _); [| discriminate]. injection H as <-.
  assert (W : (0 < grid_width w)%Z) by (unfold grid_width; lia).
  assert (L : (grid_cell w lo <= grid_cell w z)%Z) by (apply Z.div_le_mono; tauto).
  assert (U : (grid_cell w z <= grid_cell w hi)%Z) by (apply Z.div_le_mono; tauto).
  apply in_map_iff. exists (Z.to_nat (grid_cell w z - grid_cell w lo)). split.
  - rewrite Z2Nat.id by lia. lia.
  - apply in_seq. split; [lia |]. apply Z2Nat.inj_lt; lia.
Qed.

Fixpoint grid_box (w : Z) (bs : list (Z * Z)) : option (list value) :=
  match bs with
  | [] => Some [VNil]
  | (lo, hi) :: bs' =>
      match grid_axis w lo hi, grid_box w bs' with
      | Some zs, Some ks =>
          if Nat.leb (length zs * length ks) grid_cell_limit
          then Some (flat_map (fun z => map (fun k => VCons (VInt z) k) ks) zs)
          else None
      | _, _ => None
      end
  end.

Lemma grid_box_complete : forall bs zs w ks, Forall2 grid_between zs bs ->
  grid_box w bs = Some ks -> In (grid_key w zs) ks.
Proof.
  intros bs zs w ks H. revert ks. induction H as [|z [lo hi] zs bs B H IH]; intros ks E.
  - injection E as <-. left. reflexivity.
  - cbn [grid_box] in E. destruct (grid_axis w lo hi) as [axis|] eqn:Ha; [| discriminate].
    destruct (grid_box w bs) as [tail|] eqn:Ht; [| discriminate].
    destruct (Nat.leb _ _); [| discriminate]. injection E as <-.
    apply in_flat_map. exists (grid_cell w z). split.
    + eapply grid_axis_complete; eauto.
    + change (In (VCons (VInt (grid_cell w z)) (grid_key w zs))
                (map (fun k => VCons (VInt (grid_cell w z)) k) tail)).
      apply in_map. apply IH. reflexivity.
Qed.
