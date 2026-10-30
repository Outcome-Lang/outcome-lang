(** * CostRmap: what relation maps and first-key indexes cost

    The cost of each operation on relation maps ([Rules.rmap]) that a tick
    uses, following [Rules.v]'s definitions, and bounds from the map's
    shape: its keys among [KS] (the relation names), each key of size at
    most [L], so that one map operation costs at most [MC]. *)

From Stdlib Require Import String List Arith Lia Sorting.Sorted SetoidList.
From OC Require Import Types Order Expr Rules Safety Bound Incr CostBase CostMap.
Import ListNotations.
Set Default Timeout 60.

(** ** Folds *)

Fixpoint fold_c {M X : Type} (sc : M -> X -> nat) (st : M -> X -> M) (l : list X) (m : M) : nat :=
  match l with [] => 1 | x :: l' => sc m x + fold_c sc st l' (st m x) end.

Lemma fold_c_le : forall {M X : Type} (I : M -> Prop) (sc : M -> X -> nat) st (g : X -> nat) l m,
  (forall m x, I m -> In x l -> I (st m x) /\ sc m x <= g x) -> I m ->
  fold_c sc st l m <= 1 + list_sum (map g l).
Proof.
  intros M X I sc st g. induction l as [|x l IH]; intros m H Hm; cbn [fold_c map]; [cbn; lia |]. rewrite lsum_cons.
  destruct (H m x Hm (or_introl eq_refl)) as [Hm' Hc].
  pose proof (IH (st m x) (fun m0 y Hm0 Hy => H m0 y Hm0 (or_intror Hy)) Hm'). lia.
Qed.

Lemma fold_c_const : forall {M X : Type} (I : M -> Prop) (sc : M -> X -> nat) st k l m,
  (forall m x, I m -> In x l -> I (st m x) /\ sc m x <= k) -> I m ->
  fold_c sc st l m <= 1 + length l * k.
Proof.
  intros. eapply Nat.le_trans; [eapply (fold_c_le I sc st (fun _ => k)); eauto |].
  clear. induction l; cbn [map length]; [cbn; lia | rewrite lsum_cons; lia].
Qed.

Lemma fold_left_inv : forall {M X : Type} (I : M -> Prop) (st : M -> X -> M) l m,
  (forall m x, I m -> In x l -> I (st m x)) -> I m -> I (fold_left st l m).
Proof.
  intros M X I st. induction l as [|x l IH]; intros m H Hm; [exact Hm |].
  cbn [fold_left]. apply IH; [intros; apply H; auto; right; auto | apply H; auto; left; auto].
Qed.

Lemma list_sum_le : forall {X : Type} (g h : X -> nat) l, (forall x, In x l -> g x <= h x) ->
  list_sum (map g l) <= list_sum (map h l).
Proof.
  intros X g h. induction l as [|x l IH]; intros H; cbn [map]; [cbn; lia |]. rewrite !lsum_cons.
  pose proof (H x (or_introl eq_refl)). pose proof (IH (fun y Hy => H y (or_intror Hy))). lia.
Qed.

Lemma list_sum_const : forall {X : Type} (k : nat) (l : list X), list_sum (map (fun _ => k) l) = length l * k.
Proof. intros X k. induction l; cbn [map length]; [reflexivity | rewrite lsum_cons; lia]. Qed.

Lemma list_sum_mul_le : forall {X : Type} (g : X -> nat) (l : list X) k, (forall x, In x l -> g x <= k) ->
  list_sum (map g l) <= length l * k.
Proof. intros. rewrite <- list_sum_const. apply list_sum_le. exact H. Qed.

Lemma length_flat_map_le : forall {X Y : Type} (g : X -> list Y) (l : list X) k, (forall x, In x l -> length (g x) <= k) ->
  length (flat_map g l) <= length l * k.
Proof.
  intros X Y g l k H. rewrite length_flat_map. apply list_sum_mul_le. exact H.
Qed.

(** ** Index trees *)

Fixpoint ixt_find_c (k : value) (t : ixt) : nat :=
  match t with
  | IxLeaf => 1
  | IxNode l k' _ r => 1 + vcmp_c k k' + match value_cmp k k' with Lt => ixt_find_c k l | Eq => 0 | Gt => ixt_find_c k r end
  end.

(** [runs_find] appends each matching run in front of the rest. *)
Fixpoint runs_find_c (k : value) (l : list (value * list fact)) : nat :=
  match l with
  | [] => 1
  | (k', fs) :: l' => 1 + vcmp_c k k' + match value_cmp k k' with Eq => length fs + 1 | _ => 0 end + runs_find_c k l'
  end.

Fixpoint kix_find_c (k : value) (ix : kindex) : nat :=
  match ix with
  | IxTree t rest => ixt_find_c k t + runs_find_c k rest + length (ixt_find k t) + 1
  | IxRuns l => runs_find_c k l
  | IxCols b _ => 1 + kix_find_c k b
  end.

Definition run_facts (l : list (value * list fact)) : nat := list_sum (map (fun kr => length (snd kr)) l).

Lemma ixt_find_c_le : forall k t, ixt_find_c k t <= (length (inorder t) + 1) * (vsize k + 1).
Proof.
  intros k. induction t as [|l IHl k' fs r IHr]; cbn [ixt_find_c inorder]; [cbn; lia |].
  rewrite length_app. cbn [length]. unfold vcmp_c. destruct (value_cmp k k'); nia.
Qed.

Lemma runs_find_c_le : forall k l, runs_find_c k l <= (length l + 1) * (vsize k + 2) + run_facts l.
Proof.
  intros k. induction l as [|[k' fs] l IH]; cbn [runs_find_c length]; unfold run_facts in *; cbn [map snd]; [cbn; lia |].
  rewrite lsum_cons. cbn [snd].
  unfold vcmp_c. destruct (value_cmp k k'); nia.
Qed.

Lemma ixt_find_in : forall k t, ixt_find k t = [] \/ exists k', In (k', ixt_find k t) (inorder t).
Proof.
  intros k. induction t as [|l IHl k' fs r IHr]; cbn [ixt_find inorder]; [left; reflexivity |].
  destruct (value_cmp k k').
  - right. exists k'. apply in_or_app. right. left. reflexivity.
  - destruct IHl as [H | [k0 H]]; [left; exact H | right; exists k0; apply in_or_app; left; exact H].
  - destruct IHr as [H | [k0 H]]; [left; exact H | right; exists k0; apply in_or_app; right; right; exact H].
Qed.

Lemma run_facts_in : forall l k fs, In (k, fs) l -> length fs <= run_facts l.
Proof.
  unfold run_facts. induction l as [|[k' fs'] l IH]; intros k fs H; [contradiction |].
  cbn [map]. rewrite lsum_cons. cbn [snd]. destruct H as [E | H]; [injection E as <- <-; lia | specialize (IH k fs H); lia].
Qed.

Lemma run_facts_app : forall a b, run_facts (a ++ b) = run_facts a + run_facts b.
Proof. intros. unfold run_facts. rewrite map_app, list_sum_app. reflexivity. Qed.

Lemma key_runs_concat : forall key d, concat (map snd (key_runs key d)) = d.
Proof.
  intros key. induction d as [|f d IH]; [reflexivity |]. cbn [key_runs].
  destruct (key_runs key d) as [|[k fs] rs] eqn:E; cbn [map concat] in *.
  - rewrite <- IH. reflexivity.
  - destruct (value_cmp (key f) k); cbn [map concat snd]; rewrite <- IH; reflexivity.
Qed.

Lemma run_facts_key_runs : forall key d, run_facts (key_runs key d) = length d.
Proof.
  intros key d. rewrite <- (key_runs_concat key d) at 2. unfold run_facts.
  induction (key_runs key d) as [|[k fs] rs IH]; [reflexivity |].
  cbn [map concat]. rewrite lsum_cons. cbn [snd]. rewrite length_app, IH. reflexivity.
Qed.

Lemma key_runs_length : forall key d, length (key_runs key d) <= length d.
Proof.
  intros key. induction d as [|f d IH]; [simpl; lia |]. cbn [key_runs].
  destruct (key_runs key d) as [|[k fs] rs]; cbn [length] in *; [lia |].
  destruct (value_cmp (key f) k); cbn [length]; lia.
Qed.

Lemma kix_find_c_le : forall key d k,
  kix_find_c k (build_kindex key d) <= 3 * (length d + 1) * (vsize k + 2).
Proof.
  intros key d k. unfold build_kindex.
  pose proof (key_runs_length key d) as Lr. pose proof (run_facts_key_runs key d) as Rf.
  destruct (keys_sorted (key_runs key d)).
  - pose proof (ixt_mk_inorder (length (key_runs key d)) (length (key_runs key d)) (key_runs key d)) as Hin.
    destruct (ixt_mk (length (key_runs key d)) (length (key_runs key d)) (key_runs key d)) as [t rest].
    cbn [fst snd] in Hin. cbn [kix_find_c].
    pose proof (ixt_find_c_le k t). pose proof (runs_find_c_le k rest).
    assert (L1 : length (inorder t) + length rest <= length d) by (rewrite <- length_app, Hin; exact Lr).
    assert (R1 : run_facts rest <= length d) by (rewrite <- Rf, <- Hin, run_facts_app; lia).
    assert (F1 : length (ixt_find k t) <= length d).
    { destruct (ixt_find_in k t) as [E | [k' Hk]]; [rewrite E; cbn; lia |].
      rewrite <- Rf, <- Hin, run_facts_app. pose proof (run_facts_in _ _ _ Hk). lia. }
    nia.
  - cbn [kix_find_c]. pose proof (runs_find_c_le k (key_runs key d)). nia.
Qed.

(** ** Building an index *)

Fixpoint keys_sorted_c (l : list (value * list fact)) : nat :=
  match l with
  | (k, _) :: ((((k', _) :: _) as t)) => 1 + vcmp_c k k' + match value_cmp k k' with Lt => keys_sorted_c t | _ => 0 end
  | _ => 1
  end.

Fixpoint ixt_mk_c (fuel n : nat) (l : list (value * list fact)) : nat :=
  match fuel with
  | O => 1
  | S f =>
      match n with
      | O => 1
      | S _ =>
          let nl := Nat.div2 n in
          1 + ixt_mk_c f nl l +
          match snd (ixt_mk f nl l) with
          | [] => 0
          | _ :: rest' => 1 + ixt_mk_c f (n - 1 - nl) rest'
          end
      end
  end.

Definition build_kindex_c (key : fact -> value) (d : db) : nat :=
  let rs := key_runs key d in
  key_runs_c (fun _ => 3) key d + keys_sorted_c rs +
  if keys_sorted rs then length rs + 1 + ixt_mk_c (length rs) (length rs) rs else 1.

Lemma keys_sorted_c_le : forall V l, (forall k fs, In (k, fs) l -> vsize k <= V) ->
  keys_sorted_c l <= (length l + 1) * (V + 1).
Proof.
  intros V. induction l as [|[k fs] l IH]; intros H; [simpl; lia |].
  destruct l as [|[k' fs'] l]; [simpl; lia |].
  change (keys_sorted_c ((k, fs) :: (k', fs') :: l)) with
    (1 + vcmp_c k k' + match value_cmp k k' with Lt => keys_sorted_c ((k', fs') :: l) | _ => 0 end).
  pose proof (H k fs (or_introl eq_refl)).
  pose proof (IH (fun k0 fs0 H0 => H k0 fs0 (or_intror H0))). cbn [length] in *.
  unfold vcmp_c. destruct (value_cmp k k'); nia.
Qed.

Lemma ixt_mk_c_le : forall fuel n l, ixt_mk_c fuel n l <= 4 * n + 1.
Proof.
  induction fuel as [|f IH]; intros n l; [cbn; lia |]. destruct n as [|n']; [cbn; lia |].
  cbn [ixt_mk_c]. pose proof (IH (Nat.div2 (S n')) l).
  assert (Nat.div2 (S n') <= n') by (apply Nat.div2_decr; lia).
  destruct (snd (ixt_mk f (Nat.div2 (S n')) l)) as [|x rest']; [lia |].
  pose proof (IH (S n' - 1 - Nat.div2 (S n')) rest'). lia.
Qed.

Lemma key_runs_nonempty : forall key d k fs, In (k, fs) (key_runs key d) -> fs <> [].
Proof.
  intros key. induction d as [|g d IH]; intros k fs Hin; [contradiction |].
  cbn [key_runs] in Hin. destruct (key_runs key d) as [|[k0 fs0] rs] eqn:E.
  - destruct Hin as [Hin | []]. injection Hin as _ <-. discriminate.
  - destruct (value_cmp (key g) k0).
    + destruct Hin as [Hin | Hin]; [injection Hin as _ <-; discriminate | apply (IH k fs); right; exact Hin].
    + destruct Hin as [Hin | Hin]; [injection Hin as _ <-; discriminate | apply (IH k fs Hin)].
    + destruct Hin as [Hin | Hin]; [injection Hin as _ <-; discriminate | apply (IH k fs Hin)].
Qed.

Lemma build_kindex_c_le : forall key d V, (forall f, In f d -> vsize (key f) <= V) ->
  build_kindex_c key d <= 3 * (length d + 1) * (V + 5).
Proof.
  intros key d V H. unfold build_kindex_c.
  pose proof (key_runs_c_le (fun _ => 3) key 3 V d (fun _ _ => le_n 3) H).
  pose proof (key_runs_length key d).
  assert (Hk : forall k fs, In (k, fs) (key_runs key d) -> vsize k <= V).
  { intros k fs Hin. pose proof (key_runs_nonempty key d k fs Hin) as Hne.
    destruct fs as [|f fs']; [contradiction |].
    destruct (proj1 (key_runs_spec key d k f) (ex_intro _ (f :: fs') (conj Hin (or_introl eq_refl)))) as [Hf Ek].
    rewrite <- Ek. apply H, Hf. }
  pose proof (keys_sorted_c_le V _ Hk).
  destruct (keys_sorted (key_runs key d)); [| nia].
  pose proof (ixt_mk_c_le (length (key_runs key d)) (length (key_runs key d)) (key_runs key d)). nia.
Qed.

(** ** Relation maps *)

(** *** The indexes a tick builds

    Each index in the map is its relation's first-key index, maybe with its
    index by the first two columns ([Rules.rm_index_cols1]: a stratum's
    [sp_cix] are by the first two columns, [Incr.cols_prefix]). [rm_wfs]
    says so of every index, so that their lookups' costs are those of
    [build_kindex]'s (it implies [Safety.rm_wf]). *)

Definition kix_shape (fs : list fact) (ki : kindex) : Prop :=
  ki = build_kindex first_key fs \/ ki = IxCols (build_kindex first_key fs) [([0; 1], build_cols [0; 1] fs)] \/
  ki = IxCols (build_kindex first_key fs) [].

Definition rm_wfs (m : rmap) : Prop :=
  forall k fs ki, RMap.find k m = Some (fs, Some ki) -> kix_shape fs ki.

Lemma build_kindex_cols : forall key fs b more, build_kindex key fs <> IxCols b more.
Proof. intros key fs b more. unfold build_kindex. destruct (keys_sorted _); [destruct (ixt_mk _ _ _) |]; discriminate. Qed.

Lemma kix_shape_find : forall fs ki k, kix_shape fs ki -> kix_find k ki = kix_find k (build_kindex first_key fs).
Proof. intros fs ki k [-> | [-> | ->]]; reflexivity. Qed.

Lemma kix_shape_find_c : forall fs ki k, kix_shape fs ki -> kix_find_c k ki <= 1 + kix_find_c k (build_kindex first_key fs).
Proof. intros fs ki k [-> | [-> | ->]]; cbn [kix_find_c]; lia. Qed.

Lemma kix_shape_ok : forall fs ki, kix_shape fs ki -> kix_ok fs ki.
Proof.
  intros fs ki [-> | [-> | ->]]; [apply kix_ok_build | |].
  2: { destruct (kix_ok_build fs) as [Hb _]. split; [intros k f; cbn [kix_find]; apply Hb | intros cs t E; discriminate E]. }
  assert (E : IxCols (build_kindex first_key fs) [([0; 1], build_cols [0; 1] fs)] =
              add_cols [0; 1] (build_cols [0; 1] fs) (build_kindex first_key fs)).
  { unfold add_cols. destruct (build_kindex first_key fs) eqn:Eb; try reflexivity.
    exfalso. exact (build_kindex_cols _ _ _ _ Eb). }
  rewrite E. apply kix_ok_add_cols; [apply kix_ok_build | apply build_cols_spec].
Qed.

Lemma rm_wfs_wf : forall m, rm_wfs m -> rm_wf m.
Proof. intros m W k fs ki E. apply kix_shape_ok, (W k fs ki E). Qed.

Lemma rm_wfs_none : forall m k fs, rm_wfs m -> rm_wfs (RMap.add k (fs, None) m).
Proof.
  intros m k fs H k' fs' ki. rewrite RMapF.add_o.
  destruct (RMap.E.eq_dec k k'); [intros E; discriminate E | apply H].
Qed.

Lemma rm_wfs_empty : rm_wfs (RMap.empty rentry).
Proof. intros k fs ki E. rewrite RMapF.empty_o in E. discriminate. Qed.

Lemma rm_wfs_put : forall m kr, rm_wfs m -> rm_wfs (rm_put m kr).
Proof. intros m kr H. unfold rm_put. apply rm_wfs_none. exact H. Qed.

Lemma rm_wfs_build : forall d, rm_wfs (build_rmap d).
Proof.
  intros d. unfold build_rmap. generalize rm_wfs_empty. generalize (RMap.empty rentry).
  induction (key_runs rel_key d) as [|kr l IH]; intros m H; [exact H | apply IH, rm_wfs_put, H].
Qed.

Lemma rm_wfs_merge : forall m kr, rm_wfs m -> rm_wfs (rm_merge m kr).
Proof. intros m kr H. unfold rm_merge. apply rm_wfs_none. exact H. Qed.

Lemma rm_wfs_add : forall nd m, rm_wfs m -> rm_wfs (rm_add nd m).
Proof.
  intros nd m. unfold rm_add. revert m.
  induction (key_runs rel_key (norm nd)) as [|kr l IH]; intros m H; [exact H | apply IH, rm_wfs_merge, H].
Qed.

Lemma rm_wfs_set : forall m r fs, rm_wfs m -> rm_wfs (rm_set m r fs).
Proof. intros. unfold rm_set. apply rm_wfs_none. auto. Qed.

Lemma rm_wfs_clear : forall rs m, rm_wfs m -> rm_wfs (rm_clear rs m).
Proof.
  intros rs. unfold rm_clear. induction rs as [|r rs IH]; intros m W; cbn [fold_left]; [exact W |].
  apply IH, rm_wfs_set, W.
Qed.

Lemma rm_wfs_index1 : forall m r, rm_wfs m -> rm_wfs (rm_index1 m r).
Proof.
  intros m r W. unfold rm_index1. destruct (RMap.find (VStr r) m) as [[fs [ki|]]|] eqn:He; try exact W.
  intros k fs' ki'. rewrite RMapF.add_o. destruct (RMap.E.eq_dec (VStr r) k).
  - intros E. injection E as <- <-. left. reflexivity.
  - apply W.
Qed.

Lemma rm_wfs_index : forall rels m, rm_wfs m -> rm_wfs (rm_index rels m).
Proof.
  intros rels. unfold rm_index. induction rels as [|r rels IH]; intros m W; cbn [fold_left]; [exact W |].
  apply IH, rm_wfs_index1, W.
Qed.

(** Indexing by the first two columns keeps the shape. *)
Lemma cols_entry_shape : forall fs, kix_shape fs (cols_entry [0; 1] fs (build_kindex first_key fs)).
Proof.
  intros fs. unfold cols_entry. destruct (cols_pay fs (build_kindex first_key fs)); [right; left | right; right; reflexivity].
  unfold add_cols. destruct (build_kindex first_key fs) eqn:Eb; try reflexivity.
  exfalso. exact (build_kindex_cols _ _ _ _ Eb).
Qed.

Lemma rm_wfs_index_cols1 : forall m r, rm_wfs m -> rm_wfs (rm_index_cols1 m (r, [0; 1])).
Proof.
  intros m r W. unfold rm_index_cols1.
  destruct (RMap.find (VStr r) m) as [[fs [ix|]]|] eqn:He; [| | exact W].
  - pose proof (W _ _ _ He) as Sh.
    destruct ix as [t rest | l | b more]; [| | exact W];
      (intros k fs' ki'; rewrite RMapF.add_o; destruct (RMap.E.eq_dec (VStr r) k) as [Q|Q]; [| apply W];
       intros E; injection E as <- <-;
       destruct Sh as [Sh | [Sh | Sh]]; [rewrite Sh; apply cols_entry_shape | discriminate Sh | discriminate Sh]).
  - intros k fs' ki'. rewrite RMapF.add_o. destruct (RMap.E.eq_dec (VStr r) k) as [Q|Q]; [| apply W].
    intros E. injection E as <- <-. apply cols_entry_shape.
Qed.

Lemma rm_wfs_index_cols : forall rcs m, (forall rc, In rc rcs -> snd rc = [0; 1]) -> rm_wfs m -> rm_wfs (rm_index_cols rcs m).
Proof.
  intros rcs. unfold rm_index_cols. induction rcs as [|[r cs] rcs IH]; intros m Hc W; cbn [fold_left]; [exact W |].
  apply IH; [intros rc Hrc; apply Hc; right; exact Hrc |].
  pose proof (Hc (r, cs) (or_introl eq_refl)) as E. cbn [snd] in E. subst cs. apply rm_wfs_index_cols1, W.
Qed.

Definition rm_get_c (m : rmap) (k : value) : nat := 1 + find_c k m.

Definition rm_first_c (m : rmap) (k : value) : nat :=
  1 + match k with
      | VPair rk _ =>
          find_c rk m +
          match RMap.find rk m with
          | Some (_, Some ki) => kix_find_c k ki
          | Some (fs, None) => 1 + list_sum (map (fun f => 3 + vcmp_c (first_key f) k) fs)
          | None => 0
          end
      | _ => 0
      end.

(** [rm_put] appends the new run in front of the old facts. *)
Definition rm_put_c (m : rmap) (kr : value * list fact) : nat :=
  rm_get_c m (fst kr) + length (snd kr) + 1 + add_c (fst kr) m.

Definition build_rmap_c (d : db) : nat :=
  key_runs_c (fun _ => 2) rel_key d + fold_c rm_put_c rm_put (key_runs rel_key d) (RMap.empty rentry).

Definition rm_index1_c (m : rmap) (r : rel) : nat :=
  find_c (VStr r) m +
  match RMap.find (VStr r) m with
  | Some (fs, None) => build_kindex_c first_key fs + add_c (VStr r) m
  | _ => 1
  end.

Definition rm_index_c (rels : list rel) (m : rmap) : nat := fold_c rm_index1_c rm_index1 rels m.

Definition rm_merge_c (m : rmap) (kr : value * list fact) : nat :=
  rm_get_c m (fst kr) + merge_c (snd kr) (rm_get m (fst kr)) + add_c (fst kr) m.

Definition rm_add_c (fs : db) (m : rmap) : nat :=
  norm_c fs + key_runs_c (fun _ => 2) rel_key (norm fs) + fold_c rm_merge_c rm_merge (key_runs rel_key (norm fs)) m.

Definition rm_set_c (m : rmap) (r : rel) : nat := 1 + add_c (VStr r) m.

Definition rm_clear_c (rs : list rel) (m : rmap) : nat := fold_c (fun m r => rm_set_c m r) (fun m r => rm_set m r []) rs m.

Definition rfacts_c (m : rmap) (r : rel) : nat := rm_get_c m (VStr r).

(** *** Bounds *)

Section Bounds.
  Variable KS : list value.
  Variable L : nat.
  Hypothesis HKS : forall k, In k KS -> vsize k <= L.

  (** One lookup or insertion, of a key of size at most [L]. *)
  Definition MC : nat := (length KS + 1) * (L + BAL + 1).

  Lemma find_mc : forall (m : rmap) x, keys_in KS m -> vsize x <= L -> find_c x m <= MC.
  Proof. intros m x H Hx. pose proof (find_c_le _ KS x m H). unfold MC. nia. Qed.

  Lemma add_mc : forall (m : rmap) x, keys_in KS m -> vsize x <= L -> add_c x m <= MC.
  Proof. intros m x H Hx. pose proof (add_c_le _ KS x m H). unfold MC. nia. Qed.

  Lemma rm_get_c_le : forall m k, keys_in KS m -> vsize k <= L -> rm_get_c m k <= MC + 1.
  Proof. intros. unfold rm_get_c. pose proof (find_mc m k H H0). lia. Qed.

  (** The first-key lookup of a key [VPair rk v] whose relation's facts are
      at most [n] facts of size at most [F]. *)
  Lemma rm_first_c_le : forall m rk v n F, keys_in KS m -> rm_wfs m -> vsize rk <= L ->
    length (rm_get m rk) <= n -> fbd F (rm_get m rk) ->
    rm_first_c m (VPair rk v) <= MC + 3 * (n + 1) * (vsize (VPair rk v) + F + 5) + 1.
  Proof.
    intros m rk v n F Hk W Hr Hn HF. unfold rm_first_c. pose proof (find_mc m rk Hk Hr).
    unfold rm_get in Hn, HF. destruct (RMap.find rk m) as [[fs [ki|]]|] eqn:E; cbn [fst] in Hn, HF.
    - pose proof (kix_shape_find_c fs ki (VPair rk v) (W _ _ _ E)). pose proof (kix_find_c_le first_key fs (VPair rk v)). nia.
    - assert (list_sum (map (fun f => 3 + vcmp_c (first_key f) (VPair rk v)) fs) <= length fs * (vsize (VPair rk v) + 3)).
      { rewrite <- list_sum_const. apply list_sum_le. intros f _. unfold vcmp_c. lia. }
      nia.
    - lia.
  Qed.

  Lemma keys_in_put : forall m kr, keys_in KS m -> In (fst kr) KS -> keys_in KS (rm_put m kr).
  Proof. intros m kr H Hk. unfold rm_put. apply keys_in_add; assumption. Qed.

  Lemma keys_in_merge : forall m kr, keys_in KS m -> In (fst kr) KS -> keys_in KS (rm_merge m kr).
  Proof. intros m kr H Hk. unfold rm_merge. apply keys_in_add; assumption. Qed.

  Lemma keys_in_set : forall m r fs, keys_in KS m -> In (VStr r) KS -> keys_in KS (rm_set m r fs).
  Proof. intros m r fs H Hk. unfold rm_set. apply keys_in_add; assumption. Qed.

  Lemma keys_in_clear : forall (rs : list rel) m, keys_in KS m -> (forall r, In r rs -> In (VStr r) KS) -> keys_in KS (rm_clear rs m).
  Proof.
    intros rs m H Hr. unfold rm_clear. apply (fold_left_inv (keys_in KS)); [| exact H].
    intros m0 r H0 Hin. apply keys_in_set; auto.
  Qed.

  Lemma keys_in_index1 : forall m r, keys_in KS m -> keys_in KS (rm_index1 m r).
  Proof.
    intros m r H. unfold rm_index1. destruct (RMap.find (VStr r) m) as [[fs [ki|]]|] eqn:E; try exact H.
    apply keys_in_add; [exact H |]. apply H. apply RMapF.in_find_iff. rewrite E. discriminate.
  Qed.

  Lemma keys_in_index : forall rels m, keys_in KS m -> keys_in KS (rm_index rels m).
  Proof.
    intros rels m H. unfold rm_index. apply (fold_left_inv (keys_in KS)); [| exact H].
    intros. apply keys_in_index1. assumption.
  Qed.

  Lemma rm_set_c_le : forall m r, keys_in KS m -> In (VStr r) KS -> rm_set_c m r <= MC + 1.
  Proof. intros m r H Hr. unfold rm_set_c. pose proof (add_mc m (VStr r) H (HKS _ Hr)). lia. Qed.

  Lemma rm_clear_c_le : forall (rs : list rel) m, keys_in KS m -> (forall r, In r rs -> In (VStr r) KS) ->
    rm_clear_c rs m <= 1 + length rs * (MC + 1).
  Proof.
    intros rs m H Hr. unfold rm_clear_c. apply (fold_c_const (keys_in KS)); [| exact H].
    intros m0 r H0 Hin. split; [apply keys_in_set; auto | apply rm_set_c_le; auto].
  Qed.

  (** Building the index of one relation whose facts are at most [n] facts of
      size at most [F]. *)
  Lemma rm_index1_c_le : forall m r n F, keys_in KS m -> In (VStr r) KS ->
    length (rm_get m (VStr r)) <= n -> fbd F (rm_get m (VStr r)) ->
    rm_index1_c m r <= 2 * MC + 3 * (n + 1) * (F + 6).
  Proof.
    intros m r n F H Hr Hn HF. unfold rm_index1_c. pose proof (find_mc m (VStr r) H (HKS _ Hr)).
    unfold rm_get in Hn, HF. destruct (RMap.find (VStr r) m) as [[fs [ki|]]|] eqn:E; cbn [fst] in Hn, HF; try lia.
    pose proof (add_mc m (VStr r) H (HKS _ Hr)).
    assert (Hv : forall f, In f fs -> vsize (first_key f) <= F + 1).
    { intros f Hf. pose proof (HF f Hf) as Hs. unfold fsize, vlsize, first_key in *.
      destruct f as [fr [|v vs]]; cbn [snd fst vsize map] in *; rewrite ?lsum_cons in *; cbn [list_sum fold_right] in *; lia. }
    pose proof (build_kindex_c_le first_key fs (F + 1) Hv). nia.
  Qed.

  Lemma rm_get_index1 : forall m r k, rm_get (rm_index1 m r) k = rm_get m k.
  Proof.
    intros m r k. unfold rm_index1, rm_get. destruct (RMap.find (VStr r) m) as [[fs [ki|]]|] eqn:E; try reflexivity.
    rewrite RMapF.add_o. destruct (RMap.E.eq_dec (VStr r) k) as [Ek|Ek]; [| reflexivity].
    unfold RMap.E.eq, ValueOTF.eq in Ek. subst k. rewrite E. reflexivity.
  Qed.

  Lemma rm_get_index : forall rels m k, rm_get (rm_index rels m) k = rm_get m k.
  Proof.
    induction rels as [|r rels IH]; intros m k; [reflexivity |]. cbn [rm_index fold_left].
    unfold rm_index in IH. rewrite IH. apply rm_get_index1.
  Qed.

  (** Indexing relations [rels], each with at most [n] facts of size at most
      [F]. *)
  Lemma rm_index_c_le : forall (rels : list rel) m n F, keys_in KS m -> (forall r, In r rels -> In (VStr r) KS) ->
    (forall r, In r rels -> length (rm_get m (VStr r)) <= n /\ fbd F (rm_get m (VStr r))) ->
    rm_index_c rels m <= 1 + length rels * (2 * MC + 3 * (n + 1) * (F + 6)).
  Proof.
    intros rels m n F H Hr Hb. unfold rm_index_c.
    apply (fold_c_const (fun m0 => keys_in KS m0 /\ forall k, rm_get m0 k = rm_get m k)); [| split; auto].
    intros m0 r [H0 E0] Hin. split; [split; [apply keys_in_index1, H0 | intros k; rewrite rm_get_index1; apply E0] |].
    destruct (Hb r Hin) as [Hn HF]. apply rm_index1_c_le; auto; rewrite E0; auto.
  Qed.

End Bounds.

(** *** Runs of a sorted list, by relation *)

Lemma key_runs_keys : forall key d k fs, In (k, fs) (key_runs key d) -> exists f, In f fs /\ In f d /\ key f = k.
Proof.
  intros key d k fs H. destruct fs as [|f fs'] eqn:E; [exfalso; eapply key_runs_nonempty; eauto |].
  exists f. split; [left; reflexivity |].
  apply (proj1 (key_runs_spec key d k f)). exists (f :: fs'). split; [exact H | left; reflexivity].
Qed.

Lemma key_runs_sub : forall key d k fs f, In (k, fs) (key_runs key d) -> In f fs -> In f d.
Proof.
  intros key d k fs f H Hf. apply (proj1 (key_runs_spec key d k f)). exists fs. auto.
Qed.

Lemma flt_rel : forall f g, flt f g -> value_cmp (rel_key f) (rel_key g) <> Gt.
Proof.
  intros [r a] [s b] H. unfold flt, fact_cmp, fact_cmp_def in H. unfold rel_key. cbn [fst value_cmp] in *.
  destruct (str_cmp r s); congruence.
Qed.

Lemma key_runs_rel_sorted : forall d, StronglySorted flt d -> StronglySorted klt (key_runs rel_key d).
Proof.
  induction d as [|f d IH]; intros Sd; [constructor |].
  inversion Sd as [|f' d' Sd' Fd]; subst. rewrite Forall_forall in Fd. specialize (IH Sd').
  cbn [key_runs]. destruct (key_runs rel_key d) as [|[k fs] rs] eqn:E.
  - repeat constructor.
  - assert (Hk : value_cmp (rel_key f) k <> Gt).
    { destruct (key_runs_keys rel_key d k fs ltac:(rewrite E; left; reflexivity)) as [g [_ [Hg Eg]]].
      rewrite <- Eg. apply flt_rel, Fd, Hg. }
    inversion IH as [|x l Srs Frs]; subst. rewrite Forall_forall in Frs.
    destruct (value_cmp (rel_key f) k) eqn:Ec.
    + constructor; [exact Srs |]. apply Forall_forall. intros y Hy. apply (Frs y Hy).
    + constructor; [exact IH |]. apply Forall_forall. intros [k' fs'] [Hy | Hy].
      * injection Hy as <- <-. unfold klt. exact Ec.
      * unfold klt. cbn [fst]. pose proof (Frs (k', fs') Hy) as Hl. unfold klt in Hl. cbn [fst] in Hl.
        eapply value_cmp_trans; eauto.
    + contradiction.
Qed.

Lemma klt_nodup : forall l, StronglySorted klt l -> NoDup (map fst l).
Proof.
  induction l as [|x l IH]; intros S; [constructor |].
  inversion S as [|x' l' S' F]; subst. rewrite Forall_forall in F. cbn [map]. constructor; [| apply IH, S'].
  intros Hin. apply in_map_iff in Hin as [y [Ey Hy]]. pose proof (F y Hy) as Hl. unfold klt in Hl.
  rewrite Ey, value_cmp_refl in Hl. discriminate.
Qed.

Lemma rm_get_merge_neq : forall m k fs k', k <> k' -> rm_get (rm_merge m (k, fs)) k' = rm_get m k'.
Proof.
  intros m k fs k' Hne. unfold rm_merge, rm_get. cbn [fst snd]. rewrite RMapF.add_neq_o; [reflexivity |].
  intros E. apply Hne. exact E.
Qed.

Section MapAdd.
  Variable KS : list value.
  Variable L : nat.
  Hypothesis HKS : forall k, In k KS -> vsize k <= L.

  (** Merging runs into a map, each run with a key of its own, whose old
      facts are at most [C0] facts; all facts of size at most [F]. *)
  Lemma merge_runs_c_le : forall F C0 runs (m : rmap), NoDup (map fst runs) -> keys_in KS m ->
    (forall k fs, In (k, fs) runs -> In k KS /\ fbd F fs /\ length (rm_get m k) <= C0 /\ fbd F (rm_get m k)) ->
    fold_c rm_merge_c rm_merge runs m <=
    1 + list_sum (map (fun kr => 2 * MC KS L + 1 + (length (snd kr) + C0 + 1) * (F + 1)) runs).
  Proof.
    intros F C0. induction runs as [|[k fs] runs IH]; intros m Nd Hk H; cbn [fold_c map]; [cbn; lia |].
    rewrite lsum_cons. inversion Nd as [|x l Hx Nd']; subst. cbn [fst snd] in *.
    destruct (H k fs (or_introl eq_refl)) as [Kk [Ff [Lo Fo]]].
    assert (Hc : rm_merge_c m (k, fs) <= 2 * MC KS L + 1 + (length fs + C0 + 1) * (F + 1)).
    { unfold rm_merge_c. cbn [fst snd]. pose proof (rm_get_c_le KS L m k Hk (HKS k Kk)).
      pose proof (add_mc KS L m k Hk (HKS k Kk)). pose proof (merge_c_le F fs (rm_get m k) Ff Fo).
      assert ((length fs + length (rm_get m k) + 1) * (F + 1) <= (length fs + C0 + 1) * (F + 1))
        by (apply Nat.mul_le_mono_r; lia). lia. }
    assert (IH' := IH (rm_merge m (k, fs)) Nd' (keys_in_merge KS m (k, fs) Hk Kk)).
    assert (Hr : forall k' fs', In (k', fs') runs -> In k' KS /\ fbd F fs' /\
               length (rm_get (rm_merge m (k, fs)) k') <= C0 /\ fbd F (rm_get (rm_merge m (k, fs)) k')).
    { intros k' fs' Hin. assert (Ne : k <> k') by (intros <-; apply Hx; apply in_map_iff; exists (k, fs'); auto).
      rewrite rm_get_merge_neq by exact Ne. apply H. right. exact Hin. }
    specialize (IH' Hr). lia.
  Qed.

  (** Adding [n] facts of relations in [KS], whose relations had at most [C0]
      facts; all facts of size at most [F]. *)
  Lemma rm_add_c_le : forall F C0 (fs : db) (m : rmap), keys_in KS m ->
    (forall f, In f fs -> In (VStr (fst f)) KS) -> fbd F fs ->
    (forall f, In f fs -> length (rm_get m (VStr (fst f))) <= C0 /\ fbd F (rm_get m (VStr (fst f)))) ->
    rm_add_c fs m <= 6 * (F + 1) * logk (length fs) * (length fs + 1) + (length fs + 1) * (L + 3) + 1 +
                     length fs * (2 * MC KS L + 1 + (C0 + 2) * (F + 1)).
  Proof.
    intros F C0 fs m Hk Hr Hf Ho. unfold rm_add_c.
    pose proof (norm_c_le F fs Hf). pose proof (norm_length fs) as Ln.
    assert (Nf : forall f, In f (norm fs) -> In f fs) by (intros f Hin; apply norm_spec, Hin).
    pose proof (key_runs_c_le (fun _ => 2) rel_key 2 L (norm fs) (fun _ _ => le_n 2)
                  (fun f Hin => HKS _ (Hr f (Nf f Hin)))) as Kr.
    set (runs := key_runs rel_key (norm fs)).
    assert (Hb : forall k fs', In (k, fs') runs -> In k KS /\ fbd F fs' /\ length (rm_get m k) <= C0 /\ fbd F (rm_get m k)).
    { intros k fs' Hin. destruct (key_runs_keys rel_key (norm fs) k fs' Hin) as [g [Hg1 [Hg2 Eg]]].
      unfold rel_key in Eg. subst k. apply Nf in Hg2. split; [apply Hr, Hg2 |]. split.
      - intros f0 Hf0. apply Hf, Nf. eapply key_runs_sub; eauto.
      - apply Ho, Hg2. }
    pose proof (merge_runs_c_le F C0 runs m (klt_nodup _ (key_runs_rel_sorted _ (proj2 (norm_spec fs)))) Hk Hb) as Hm.
    assert (Hs : list_sum (map (fun kr => 2 * MC KS L + 1 + (length (snd kr) + C0 + 1) * (F + 1)) runs) <=
                 length runs * (2 * MC KS L + 1 + (C0 + 1) * (F + 1)) + run_facts runs * (F + 1)).
    { unfold run_facts. clear. induction runs as [|[k fs'] rs IH]; cbn [map length]; [cbn; lia |].
      rewrite !lsum_cons. cbn [snd].
      assert ((length fs' + C0 + 1) * (F + 1) = length fs' * (F + 1) + (C0 + 1) * (F + 1)) by ring.
      assert (S (length rs) * (2 * MC KS L + 1 + (C0 + 1) * (F + 1)) =
              (2 * MC KS L + 1 + (C0 + 1) * (F + 1)) + length rs * (2 * MC KS L + 1 + (C0 + 1) * (F + 1))) by ring.
      assert ((length fs' + list_sum (map (fun kr => length (snd kr)) rs)) * (F + 1) =
              length fs' * (F + 1) + list_sum (map (fun kr => length (snd kr)) rs) * (F + 1)) by ring.
      lia. }
    pose proof (key_runs_length rel_key (norm fs)) as Lr. pose proof (run_facts_key_runs rel_key (norm fs)) as Rf.
    assert (R1 : run_facts runs <= length fs) by (unfold runs; rewrite run_facts_key_runs; exact Ln).
    assert (R2 : length runs <= length fs) by (unfold runs; eapply Nat.le_trans; [apply key_runs_length | apply norm_length]).
    assert (length runs * (2 * MC KS L + 1 + (C0 + 1) * (F + 1)) <= length fs * (2 * MC KS L + 1 + (C0 + 1) * (F + 1)))
      by (apply Nat.mul_le_mono_r; lia).
    assert (run_facts runs * (F + 1) <= length fs * (F + 1)) by (apply Nat.mul_le_mono_r; lia).
    assert ((length (norm fs) + 1) * (2 + L + 1) <= (length fs + 1) * (L + 3)) by (apply Nat.mul_le_mono; [pose proof (norm_length fs); lia | lia]).
    assert (length fs * (2 * MC KS L + 1 + (C0 + 2) * (F + 1)) =
            length fs * (2 * MC KS L + 1 + (C0 + 1) * (F + 1)) + length fs * (F + 1)) by ring.
    lia.
  Qed.

  Lemma build_rmap_c_le : forall F (d : db), (forall f, In f d -> In (VStr (fst f)) KS) -> fbd F d ->
    build_rmap_c d <= (length d + 1) * (L + 3) + 1 + length d * (2 * MC KS L + 3).
  Proof.
    intros F d Hr Hf. unfold build_rmap_c.
    pose proof (key_runs_c_le (fun _ => 2) rel_key 2 L d (fun _ _ => le_n 2) (fun f Hin => HKS _ (Hr f Hin))).
    assert (Hk : forall k fs, In (k, fs) (key_runs rel_key d) -> In k KS).
    { intros k fs Hin. destruct (key_runs_keys rel_key d k fs Hin) as [g [_ [Hg Eg]]]. rewrite <- Eg. apply Hr, Hg. }
    assert (Hc : fold_c rm_put_c rm_put (key_runs rel_key d) (RMap.empty rentry) <=
                 1 + list_sum (map (fun kr => 2 * MC KS L + 2 + length (snd kr)) (key_runs rel_key d))).
    { apply (fold_c_le (keys_in KS)); [| apply keys_in_empty].
      intros m [k fs] Hm Hin. split; [apply keys_in_put; [exact Hm | exact (Hk k fs Hin)] |].
      unfold rm_put_c. cbn [fst snd]. pose proof (rm_get_c_le KS L m k Hm (HKS _ (Hk k fs Hin))).
      pose proof (add_mc KS L m k Hm (HKS _ (Hk k fs Hin))). lia. }
    assert (Hs : list_sum (map (fun kr => 2 * MC KS L + 2 + length (snd kr)) (key_runs rel_key d)) <=
                 length (key_runs rel_key d) * (2 * MC KS L + 2) + run_facts (key_runs rel_key d)).
    { unfold run_facts. clear. induction (key_runs rel_key d) as [|[k fs] rs IH]; cbn [map length]; [cbn; lia |].
      rewrite !lsum_cons. cbn [snd]. lia. }
    rewrite run_facts_key_runs in Hs. pose proof (key_runs_length rel_key d).
    assert (length (key_runs rel_key d) * (2 * MC KS L + 2) <= length d * (2 * MC KS L + 2)) by (apply Nat.mul_le_mono_r; lia).
    assert ((length d + 1) * (2 + L + 1) = (length d + 1) * (L + 3)) by ring.
    assert (length d * (2 * MC KS L + 3) = length d * (2 * MC KS L + 2) + length d) by ring.
    lia.
  Qed.
End MapAdd.
