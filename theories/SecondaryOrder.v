(** * Buckets ordered by an integer column, for one-sided range guards

    A secondary index finds the rows of one indexed value (a queue's jobs);
    a guard right after the scan that bounds another column from above by a
    value known before the scan ([due <= now]) still visited every row of
    the bucket. Here a bucket also has its rows listed by that column's
    integer, smallest first: the rows that can pass the guard are a prefix
    of that list. They are put back in the bucket's own order, so a scan
    through the ordered list yields exactly the rows, in order, that the
    scan of the whole bucket would not have dropped at the guard.

    The key of a row is the integer the guard reads ([GridPlan.grid_upper]'s
    slot, through [GridPlan.grid_binds]); rows without one fail the guard
    and are not listed. *)
From Stdlib Require Import List String Bool ZArith Lia Sorting.Sorted Sorting.Mergesort Orders Permutation.
From OC Require Import Types Order Expr Rules Safety Plan ReadPlan Grid GridPlan.
Import ListNotations.
Open Scope list_scope.

Definition okey (os : list colop) (slot : nat) (f : fact) : option Z :=
  match grid_binds os (snd f) with
  | Some pre => match nth_error pre slot with Some (VInt z) => Some z | _ => None end
  | None => None
  end.

Module ZFOrder <: Orders.TotalLeBool'.
  Definition t := (Z * fact)%type.
  Definition leb (a b : t) : bool := Z.leb (fst a) (fst b).
  Theorem leb_total : forall a b, leb a b = true \/ leb b a = true.
  Proof.
    intros a b. unfold leb. destruct (Z.leb_spec (fst a) (fst b)); [left; reflexivity | right; apply Z.leb_le; lia].
  Qed.
End ZFOrder.
Module ZFSort := Sort ZFOrder.

Definition okeyed (os : list colop) (slot : nat) (b : db) : list (Z * fact) :=
  flat_map (fun f => match okey os slot f with Some z => [(z, f)] | None => [] end) b.

Definition obuild (os : list colop) (slot : nat) (b : db) : list (Z * fact) := ZFSort.sort (okeyed os slot b).

Definition zle (a b : Z * fact) : Prop := (fst a <= fst b)%Z.
Definition zsorted (L : list (Z * fact)) : Prop := StronglySorted zle L.

(** [L] lists the keyed rows of [b], smallest key first. *)
Definition ovalid (os : list colop) (slot : nat) (b : db) (L : list (Z * fact)) : Prop :=
  zsorted L /\ forall z f, In (z, f) L <-> In f b /\ okey os slot f = Some z.

Lemma okeyed_in : forall os slot b z f, In (z, f) (okeyed os slot b) <-> In f b /\ okey os slot f = Some z.
Proof.
  intros os slot b z f. unfold okeyed. rewrite in_flat_map. split.
  - intros [g [Ig H]]. destruct (okey os slot g) as [w|] eqn:E; [| contradiction].
    destruct H as [H | []]. injection H as <- <-. auto.
  - intros [I E]. exists f. split; [exact I |]. rewrite E. left. reflexivity.
Qed.

Theorem obuild_valid : forall os slot b, ovalid os slot b (obuild os slot b).
Proof.
  intros os slot b. unfold obuild. split.
  - assert (T : Transitive (fun x y : Z * fact => is_true (ZFOrder.leb x y))).
    { intros x y z H1 H2. unfold is_true, ZFOrder.leb in *. apply Z.leb_le in H1, H2. apply Z.leb_le. lia. }
    pose proof (ZFSort.StronglySorted_sort (okeyed os slot b) T) as S.
    unfold zsorted. induction S as [|a l S IH F]; constructor; [exact IH |].
    apply Forall_forall. intros x Hx. rewrite Forall_forall in F. specialize (F x Hx).
    unfold is_true, ZFOrder.leb in F. apply Z.leb_le in F. exact F.
  - intros z f. rewrite <- okeyed_in. split; apply Permutation_in;
      [symmetry; apply ZFSort.Permuted_sort | apply ZFSort.Permuted_sort].
Qed.

(** The rows with key at most [hi]: a prefix. *)
Fixpoint take_le (hi : Z) (L : list (Z * fact)) : db :=
  match L with
  | zf :: L' => if Z.leb (fst zf) hi then snd zf :: take_le hi L' else []
  | [] => []
  end.

Lemma take_le_in : forall hi L f, zsorted L -> (In f (take_le hi L) <-> exists z, In (z, f) L /\ (z <= hi)%Z).
Proof.
  intros hi L f S. induction S as [|[z0 f0] L S IH F]; cbn [take_le fst snd].
  - split; [intros [] | intros [z [[] _]]].
  - rewrite Forall_forall in F. destruct (Z.leb_spec z0 hi) as [Hle | Hgt]; cbn [In].
    + rewrite IH. split.
      * intros [E | [z [I Hz]]]; [exists z0; subst; split; [left; reflexivity | exact Hle] | exists z; auto].
      * intros [z [[E | I] Hz]]; [injection E as <- <-; left; reflexivity | right; exists z; auto].
    + split; [intros [] |]. intros [z [[E | I] Hz]].
      * injection E as <- <-. lia.
      * specialize (F (z, f) I). unfold zle in F. cbn [fst] in F. lia.
Qed.

(** The rows of a sorted bucket with key at most [hi], in the bucket's order. *)
Definition orows (hi : Z) (L : list (Z * fact)) : db := norm (take_le hi L).

Definition okeep (os : list colop) (slot : nat) (hi : Z) (f : fact) : bool :=
  match okey os slot f with Some z => Z.leb z hi | None => false end.

Theorem orows_filter : forall os slot b L hi, ovalid os slot b L -> StronglySorted flt b ->
  orows hi L = filter (okeep os slot hi) b.
Proof.
  intros os slot b L hi [S V] Sb. unfold orows. apply fsorted_unique; [apply norm_spec | apply sorted_filter, Sb |].
  intros f. rewrite (proj1 (norm_spec _)), (take_le_in hi L f S), filter_In. unfold okeep. split.
  - intros [z [I Hz]]. apply V in I as [Ib E]. split; [exact Ib |]. rewrite E. apply Z.leb_le, Hz.
  - intros [Ib K]. destruct (okey os slot f) as [z|] eqn:E; [| discriminate].
    exists z. split; [apply V; auto | apply Z.leb_le, K].
Qed.

(** A row the guard's bound rules out contributes nothing to the scan. *)
Theorem upper_dead : forall os e h sv (f : fact) (tail : list value -> list (list value)),
  grid_upper (grid_nbinds os) (ce_t e) = Some h ->
  match grid_high h sv with Some hi => okeep os (gh_slot h) hi f | None => false end = false ->
  match exec_cols os sv (snd f) with
  | Some sv' => match ceval sv' e with Some (VBool true) => tail sv' | _ => [] end
  | None => []
  end = [].
Proof.
  intros os e h sv f tail G D. destruct (exec_cols os sv (snd f)) as [sv'|] eqn:X; [| reflexivity].
  destruct (grid_binds_ok os (snd f) sv sv' X) as [pre [B [N ->]]].
  destruct (ceval (pre ++ sv) e) as [[]|] eqn:C; try reflexivity.
  destruct b; [| reflexivity]. exfalso.
  rewrite ceval_t in C. destruct (grid_upper_ok (ce_t e) (grid_nbinds os) h G pre sv N C) as [z [hi [Hz [Hh Hle]]]].
  rewrite Hh in D. unfold okeep, okey in D. rewrite B, Hz in D. apply Z.leb_gt in D. lia.
Qed.

(** ** One row leaves or joins an ordered bucket *)

Definition odel (f : fact) (L : list (Z * fact)) : list (Z * fact) :=
  filter (fun zf => negb (fact_eqb (snd zf) f)) L.

Fixpoint oins (z : Z) (f : fact) (L : list (Z * fact)) : list (Z * fact) :=
  match L with
  | zf :: L' => if Z.leb z (fst zf) then (z, f) :: L else zf :: oins z f L'
  | [] => [(z, f)]
  end.

Local Lemma fact_eqb_true : forall a b : fact, fact_eqb a b = true <-> a = b.
Proof. intros a b. unfold fact_eqb. destruct (fact_eq_dec a b); split; congruence. Qed.

Lemma odel_in : forall f L z g, In (z, g) (odel f L) <-> In (z, g) L /\ g <> f.
Proof.
  intros f L z g. unfold odel. rewrite filter_In. cbn [snd]. rewrite negb_true_iff. split.
  - intros [I N]. split; [exact I |]. intros E. apply fact_eqb_true in E. congruence.
  - intros [I N]. split; [exact I |]. destruct (fact_eqb g f) eqn:E; [apply fact_eqb_true in E; contradiction | reflexivity].
Qed.

Lemma odel_sorted : forall f L, zsorted L -> zsorted (odel f L).
Proof.
  intros f L S. unfold odel, zsorted in *. induction S as [|a l S IH F]; [constructor |]. cbn [filter].
  destruct (negb _); [| exact IH]. constructor; [exact IH |].
  rewrite Forall_forall in *. intros x Hx. apply filter_In in Hx as [Hx _]. exact (F x Hx).
Qed.

Lemma oins_in : forall z f L w g, In (w, g) (oins z f L) <-> (w, g) = (z, f) \/ In (w, g) L.
Proof.
  intros z f. induction L as [|zf L IH]; intros w g; cbn [oins In].
  - split; [intros [E | []]; left; symmetry; exact E | intros [E | []]; left; symmetry; exact E].
  - destruct (Z.leb z (fst zf)); cbn [In].
    + split; [intros [E | H]; [left; symmetry; exact E | right; exact H]
             | intros [E | H]; [left; symmetry; exact E | right; exact H]].
    + rewrite IH. tauto.
Qed.

Lemma oins_sorted : forall z f L, zsorted L -> zsorted (oins z f L).
Proof.
  intros z f L S. unfold zsorted in *. induction S as [|a l S IH F]; cbn [oins]; [repeat constructor |].
  rewrite Forall_forall in F. destruct (Z.leb_spec z (fst a)) as [Hle | Hgt].
  - constructor; [constructor; [exact S | apply Forall_forall; exact F] |].
    apply Forall_forall. intros x [<- | Hx]; unfold zle; cbn [fst]; [exact Hle |].
    specialize (F x Hx). unfold zle in F. lia.
  - constructor; [exact IH |]. apply Forall_forall. intros [w g] Hx. apply oins_in in Hx as [E | Hx].
    + injection E as -> ->. unfold zle. cbn [fst]. lia.
    + exact (F _ Hx).
Qed.

(** ** Ordered buckets of a table's rows *)

Definition order_map := VMap.t (list (Z * fact)).

(** Every bucket listed is right for the rows with that value at [column]. *)
Definition order_valid (column : nat) (rows : db) (os : list colop) (slot : nat) (m : order_map) : Prop :=
  forall key L, VMap.find key m = Some L ->
    ovalid os slot (filter (fun f => guard_lookup column key (snd f)) rows) L.

Record order_table := mk_order_table {
  ot_column : nat;
  ot_rows : db;
  ot_os : list colop;
  ot_slot : nat;
  ot_map : order_map;
  ot_ok : order_valid ot_column ot_rows ot_os ot_slot ot_map
}.

Lemma order_build_valid : forall column rows os slot (buckets : VMap.t db),
  (forall key b, VMap.find key buckets = Some b -> b = filter (fun f => guard_lookup column key (snd f)) rows) ->
  order_valid column rows os slot (VMap.map (obuild os slot) buckets).
Proof.
  intros column rows os slot buckets H key L E. rewrite VMapF.map_o in E.
  destruct (VMap.find key buckets) as [b|] eqn:F; [| discriminate]. injection E as <-.
  rewrite <- (H key b F). apply obuild_valid.
Qed.

Definition order_make (column : nat) (rows : db) (os : list colop) (slot : nat) (buckets : VMap.t db)
    (H : forall key b, VMap.find key buckets = Some b -> b = filter (fun f => guard_lookup column key (snd f)) rows)
  : order_table :=
  mk_order_table column rows os slot (VMap.map (obuild os slot) buckets)
    (order_build_valid column rows os slot buckets H).

Fixpoint colops_eqb (a b : list colop) : bool :=
  match a, b with
  | [], [] => true
  | x :: a', y :: b' =>
      match x, y with
      | OBind, OBind => colops_eqb a' b'
      | OConst v, OConst w => value_eqb v w && colops_eqb a' b'
      | OSlot i, OSlot j => Nat.eqb i j && colops_eqb a' b'
      | OSkip, OSkip => colops_eqb a' b'
      | _, _ => false
      end
  | _, _ => false
  end.

Lemma colops_eqb_eq : forall a b, colops_eqb a b = true -> a = b.
Proof.
  induction a as [|x a IH]; intros [|y b] H; try reflexivity; try discriminate.
  cbn [colops_eqb] in H. destruct x, y; try discriminate.
  - f_equal. apply IH, H.
  - apply andb_true_iff in H as [E H]. apply value_eqb_eq in E. subst. f_equal. apply IH, H.
  - apply andb_true_iff in H as [E H]. apply Nat.eqb_eq in E. subst. f_equal. apply IH, H.
  - f_equal. apply IH, H.
Qed.

(** One row's change to the bucket of value [v]. *)
Definition order_step (add : bool) (os : list colop) (slot : nat) (v : value) (f : fact) (m : order_map) : order_map :=
  match VMap.find v m with
  | Some L =>
      VMap.add v (if add then match okey os slot f with Some z => oins z f L | None => L end else odel f L) m
  | None => m
  end.

Print Assumptions orows_filter.
Print Assumptions upper_dead.
Print Assumptions order_build_valid.
