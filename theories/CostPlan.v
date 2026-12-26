(** * CostPlan: what running a compiled rule body costs

    [rexec_c] is the cost of [Plan.rexec], the join that runs a rule's
    compiled body over a relation map: for each atom, finding its candidate
    facts (through the relation's first-key index when it has one) and
    matching each; for each other step, evaluating its expression.

    [lbound] bounds it from the rule's body, given bounds on the map: each
    relation [r] has at most [ct r] facts, of values of size at most [sz r]
    (both [bexp]s, so the bounds are polynomials in a few symbols). The
    bound is a product over the body's atoms of their relations' counts,
    each multiplied by the cost of what follows ([rexec_c_le]). *)

From Stdlib Require Import String List Arith Lia Bool Sorting.Sorted ZArith.
From OC Require Import Types Order Expr Rules Safety Cost Bound Incr Plan CostBase CostMap CostRmap CostExpr ShowInj.
Import ListNotations.
Set Default Timeout 120.

(** ** Matching patterns *)

Lemma lookup_app : forall A (l1 l2 : list (string * A)) x,
  lookup (l1 ++ l2) x = match lookup l1 x with Some p => Some p | None => lookup l2 x end.
Proof.
  induction l1 as [|[y a] l1 IH]; simpl; intros l2 x; [reflexivity |].
  destruct (String.eqb x y); [reflexivity | apply IH].
Qed.

Lemma lookup_const : forall A (xs : list string) (c : A) x,
  lookup (map (fun y => (y, c)) xs) x = if existsb (String.eqb x) xs then Some c else None.
Proof.
  induction xs as [|y xs IH]; simpl; intros c x; [reflexivity |].
  destruct (String.eqb x y); simpl; [reflexivity | apply IH].
Qed.

Lemma match_pats_ext : forall ps vs E E1, match_pats E ps vs = Some E1 ->
  forall x v, lookup E x = Some v -> lookup E1 x = Some v.
Proof.
  induction ps as [|p ps IH]; intros vs E E1 Hm x v Hx; destruct vs as [|w vs];
    simpl in Hm; try discriminate.
  - inversion Hm; subst. exact Hx.
  - destruct p as [y| |c].
    + destruct (lookup E y) eqn:Hy.
      * destruct (value_eqb v0 w); [| discriminate]. eapply IH; eauto.
      * eapply IH; [exact Hm |]. simpl. destruct (String.eqb x y) eqn:E'; [| exact Hx].
        apply String.eqb_eq in E'. subst. congruence.
    + eapply IH; eauto.
    + destruct (value_eqb c w); [| discriminate]. eapply IH; eauto.
Qed.

Lemma match_pats_vars : forall ps vs E E1, match_pats E ps vs = Some E1 ->
  forall x, existsb (String.eqb x) (pat_vars ps) = true -> exists v, lookup E1 x = Some v /\ In v vs.
Proof.
  induction ps as [|p ps IH]; intros vs E E1 Hm x Hx; destruct vs as [|w vs];
    simpl in Hm; try discriminate.
  destruct p as [y| |c]; simpl in Hx.
    + destruct (String.eqb x y) eqn:Exy; simpl in Hx.
      * apply String.eqb_eq in Exy. subst.
        destruct (lookup E y) eqn:Hy.
        -- destruct (value_eqb v w) eqn:Ev; [| discriminate]. apply value_eqb_eq in Ev. subst.
           exists w. split; [eapply match_pats_ext; eauto | left; reflexivity].
        -- exists w. split; [| left; reflexivity]. eapply match_pats_ext; [exact Hm |].
           simpl. rewrite String.eqb_refl. reflexivity.
      * destruct (lookup E y).
        -- destruct (value_eqb v w); [| discriminate].
           destruct (IH _ _ _ Hm x Hx) as [v1 [H1 H2]]. exists v1. split; [exact H1 | right; exact H2].
        -- destruct (IH _ _ _ Hm x Hx) as [v1 [H1 H2]]. exists v1. split; [exact H1 | right; exact H2].
    + destruct (IH _ _ _ Hm x Hx) as [v1 [H1 H2]]. exists v1. split; [exact H1 | right; exact H2].
    + destruct (value_eqb c w); [| discriminate].
      destruct (IH _ _ _ Hm x Hx) as [v1 [H1 H2]]. exists v1. split; [exact H1 | right; exact H2].
Qed.

Lemma ccols_length : forall ps cx, length (snd (ccols cx ps)) <= length cx + length (pat_vars ps).
Proof.
  induction ps as [|p ps IH]; intros cx; [cbn; lia |].
  destruct p as [x | | c]; cbn [ccols pat_vars].
  - destruct (slot_of cx x).
    + specialize (IH cx). destruct (ccols cx ps). cbn [snd length] in *. lia.
    + specialize (IH (x :: cx)). destruct (ccols (x :: cx) ps). cbn [snd length] in *. lia.
  - specialize (IH cx). destruct (ccols cx ps). cbn [snd] in *. lia.
  - specialize (IH cx). destruct (ccols cx ps). cbn [snd] in *. lia.
Qed.

(** ** Lists of values *)

Lemma elems_size : forall l v, In v (elems l) -> vsize v <= vsize l.
Proof.
  induction l as [| | | | | | | | h IHh t IHt]; intros v H; cbn [elems] in H; try contradiction.
  cbn [vsize]. destruct H as [<- | H]; [lia | specialize (IHt v H); lia].
Qed.

Lemma elems_length : forall l, length (elems l) <= vsize l.
Proof.
  induction l as [| | | | | | | | h IHh t IHt]; cbn [elems length vsize]; lia.
Qed.

(** A list's cardinality and its element shape are separate facts. Preserve
    both through relational iteration; retain the old fallback for values
    whose analysis has only a total-size bound. *)
Definition each_count (s : shape) : bexp := match s with SV n _ => n | _ => flat s end.
Definition each_shape (s : shape) : shape := match s with SV _ e => e | _ => SL (flat s) end.
Lemma elems_vlist : forall v l, vlist v = Some l -> elems v = l.
Proof.
  induction v; intros l H; cbn [vlist] in H; try discriminate.
  - injection H as <-. reflexivity.
  - destruct (vlist v2) eqn:E; cbn [option_map] in H; [| discriminate].
    injection H as <-. cbn [elems]. f_equal. apply IHv2, eq_refl.
Qed.
Lemma each_fits : forall s v sg, fits sg v s ->
  length (elems v) <= beval sg (each_count s) /\
  forall h, In h (elems v) -> fits sg h (each_shape s).
Proof.
  intros s v sg H. pose proof (fits_flat _ _ _ H) as F.
  destruct s; cbn [each_count each_shape]; try (split; [pose proof (elems_length v); lia | intros h Hi; pose proof (elems_size v h Hi); cbn [fits]; lia]).
  cbn [fits] in H. destruct (vlist v) as [l|] eqn:E; [| contradiction].
  rewrite (elems_vlist v l E). exact H.
Qed.
Lemma each_count_fresh : forall s n, sfresh n s = true -> bfresh n (each_count s) = true.
Proof. intros s n H. destruct s; cbn [each_count]; try (apply flat_fresh, H). cbn [sfresh] in H. apply andb_true_iff in H. tauto. Qed.
Lemma each_shape_fresh : forall s n, sfresh n s = true -> sfresh n (each_shape s) = true.
Proof. intros s n H. destruct s; cbn [each_shape sfresh]; try (apply flat_fresh, H). cbn [sfresh] in H. apply andb_true_iff in H. tauto. Qed.

(** ** Candidates *)

Lemma kix_find_length : forall key d k, length (kix_find k (build_kindex key d)) <= length d.
Proof.
  intros key d k. rewrite build_kindex_eq. rewrite <- (run_facts_key_runs key d).
  assert (R : forall l, length (runs_find k l) <= run_facts l).
  { induction l as [|[k' fs] l IH]; cbn [runs_find]; [cbn; lia |]. unfold run_facts in *. cbn [map].
    rewrite lsum_cons. cbn [snd]. destruct (value_cmp k k'); [rewrite length_app; lia | lia | lia]. }
  destruct (keys_sorted (key_runs key d)); [| apply R].
  pose proof (ixt_mk_inorder (length (key_runs key d)) (length (key_runs key d)) (key_runs key d)) as Hin.
  destruct (ixt_mk (length (key_runs key d)) (length (key_runs key d)) (key_runs key d)) as [t rest].
  cbn [fst snd] in Hin. cbn [kix_find]. rewrite length_app, <- Hin, run_facts_app.
  pose proof (R rest).
  destruct (ixt_find_in k t) as [E | [k' Hk]]; [rewrite E; cbn; lia |].
  pose proof (run_facts_in _ _ _ Hk). lia.
Qed.

(** The index lookup, bounded by the stored keys' size. *)
Lemma ixt_find_c_le' : forall k t V, (forall k' fs, In (k', fs) (inorder t) -> vsize k' <= V) ->
  ixt_find_c k t <= (length (inorder t) + 1) * (V + 1).
Proof.
  intros k. induction t as [|l IHl k' fs r IHr]; intros V H; cbn [ixt_find_c inorder] in *; [cbn; lia |].
  rewrite length_app. cbn [length].
  assert (Hk : vsize k' <= V) by (apply (H k' fs), in_or_app; right; left; reflexivity).
  pose proof (IHl V (fun a b Hab => H a b (in_or_app _ _ _ (or_introl Hab)))).
  pose proof (IHr V (fun a b Hab => H a b (in_or_app _ _ _ (or_intror (in_cons _ _ _ Hab))))).
  unfold vcmp_c. destruct (value_cmp k k'); nia.
Qed.

Lemma runs_find_c_le' : forall k l V, (forall k' fs, In (k', fs) l -> vsize k' <= V) ->
  runs_find_c k l <= (length l + 1) * (V + 2) + run_facts l.
Proof.
  intros k. induction l as [|[k' fs] l IH]; intros V H; cbn [runs_find_c length]; unfold run_facts in *; cbn [map];
    [cbn; lia |].
  rewrite lsum_cons. cbn [snd]. pose proof (H k' fs (or_introl eq_refl)).
  pose proof (IH V (fun a b Hab => H a b (or_intror Hab))).
  unfold vcmp_c. destruct (value_cmp k k'); nia.
Qed.

Lemma kix_find_c_le' : forall key d k V, (forall f, In f d -> vsize (key f) <= V) ->
  kix_find_c k (build_kindex key d) <= 3 * (length d + 1) * (V + 2).
Proof.
  intros key d k V Hd. rewrite build_kindex_eq.
  assert (Hk : forall k' fs, In (k', fs) (key_runs key d) -> vsize k' <= V).
  { intros k' fs Hin. destruct (key_runs_keys key d k' fs Hin) as [g [_ [Hg Eg]]]. rewrite <- Eg. apply Hd, Hg. }
  pose proof (key_runs_length key d) as Lr. pose proof (run_facts_key_runs key d) as Rf.
  destruct (keys_sorted (key_runs key d)).
  - pose proof (ixt_mk_inorder (length (key_runs key d)) (length (key_runs key d)) (key_runs key d)) as Hin.
    destruct (ixt_mk (length (key_runs key d)) (length (key_runs key d)) (key_runs key d)) as [t rest].
    cbn [fst snd] in Hin. cbn [kix_find_c].
    pose proof (ixt_find_c_le' k t V (fun a b Hab => Hk a b ltac:(rewrite <- Hin; apply in_or_app; left; exact Hab))).
    pose proof (runs_find_c_le' k rest V (fun a b Hab => Hk a b ltac:(rewrite <- Hin; apply in_or_app; right; exact Hab))).
    assert (L1 : length (inorder t) + length rest <= length d) by (rewrite <- length_app, Hin; exact Lr).
    assert (R1 : run_facts rest <= length d) by (rewrite <- Rf, <- Hin, run_facts_app; lia).
    assert (F1 : length (ixt_find k t) <= length d).
    { destruct (ixt_find_in k t) as [E | [k' Hk']]; [rewrite E; cbn; lia |].
      rewrite <- Rf, <- Hin, run_facts_app. pose proof (run_facts_in _ _ _ Hk'). lia. }
    nia.
  - cbn [kix_find_c]. pose proof (runs_find_c_le' k (key_runs key d) V Hk). nia.
Qed.

Fixpoint kval_c (sv : list value) (k : kref) : nat :=
  match k with KSlot i => 1 + Nat.min i (length sv) | K2 a b => 1 + kval_c sv a + kval_c sv b | _ => 1 end.

(** [Rules.first2_e]: with the second value, the index by the first two
    columns when the relation has one ([kix_cols]: a walk of its list of
    column indexes), else the first-key index, else a scan. *)
Definition kix_cols_c (ix : kindex) : nat := match ix with IxCols _ more => 1 + 3 * length more | _ => 1 end.

Definition first2_e_c (e : option rentry) (r : rel) (v0 : value) (o1 : option value) : nat :=
  match e with
  | Some (_, Some ix) =>
      match o1 with
      | Some v1 =>
          1 + kix_cols_c ix +
          match kix_cols c01 ix with
          | Some t => kix_find_c (VPair (VStr r) (list_to_value [v0; v1])) t
          | None => kix_find_c (VPair (VStr r) v0) ix
          end
      | None => 1 + kix_find_c (VPair (VStr r) v0) ix
      end
  | Some (fs, None) => 1 + list_sum (map (fun f => 3 + vcmp_c (first_key f) (VPair (VStr r) v0)) fs)
  | None => 1
  end.

Definition ecands_c (e : option rentry) (sv : list value) (r : rel) (k : kref) : nat :=
  1 + kval_c sv k +
  match kval sv k with
  | Some v => first2_e_c e r v (kval2 sv k)
  | None => 1
  end.

Lemma first2_sub_get : forall m r v o f, rm_wfs m -> In f (first2 m r v o) -> In f (rm_get m (VStr r)) /\ first_key f = VPair (VStr r) v.
Proof.
  intros m r v o f W H. apply (first2_sub m r v o f (rm_wfs_wf m W)) in H.
  apply (rm_first_spec m r v f (rm_wfs_wf m W)) in H. exact H.
Qed.

Lemma first2_length : forall m r v o, rm_wfs m -> length (first2 m r v o) <= length (rm_get m (VStr r)).
Proof.
  intros m r v o W. unfold first2, first2_e, rm_get.
  destruct (RMap.find (VStr r) m) as [[fs [ki|]]|] eqn:E; cbn [fst]; try lia; [| apply filter_length_le].
  pose proof (W _ _ _ E) as Hs.
  assert (H0 : length (kix_find (VPair (VStr r) v) ki) <= length fs)
    by (rewrite (kix_shape_find fs ki _ Hs); apply kix_find_length).
  destruct o as [v1|]; [| exact H0].
  destruct Hs as [-> | [-> | ->]]; cbn [kix_cols cols_assoc list_eq_dec]; [| apply kix_find_length | exact H0].
  destruct (build_kindex first_key fs) eqn:Eb; try exact H0. exfalso. exact (build_kindex_cols _ _ _ _ Eb).
Qed.

Lemma ecands_sub : forall m sv r k f, rm_wfs m ->
  In f (ecands (RMap.find (VStr r) m) sv r k) -> In f (rm_get m (VStr r)).
Proof.
  intros m sv r k f W H. rewrite ecands_find in H. unfold pcands in H.
  destruct (kval sv k) as [v|]; [| exact H].
  apply (first2_sub_get m r v _ f W) in H. apply H.
Qed.

Lemma ecands_length : forall m sv r k, rm_wfs m ->
  length (ecands (RMap.find (VStr r) m) sv r k) <= length (rm_get m (VStr r)).
Proof.
  intros m sv r k W. rewrite ecands_find. unfold pcands.
  destruct (kval sv k); [apply first2_length, W | lia].
Qed.

(** ** A relation's candidates have no repeats *)

Lemma runs_find_filter : forall k l,
  runs_find k l = concat (map snd (filter (fun kr => match value_cmp k (fst kr) with Eq => true | _ => false end) l)).
Proof.
  intros k. induction l as [|[k' fs] l IH]; [reflexivity |]. cbn [runs_find filter fst].
  destruct (value_cmp k k'); cbn [map concat snd]; rewrite IH; reflexivity.
Qed.

Lemma runs_find_app : forall k l1 l2, runs_find k (l1 ++ l2) = runs_find k l1 ++ runs_find k l2.
Proof. intros k l1 l2. rewrite !runs_find_filter, filter_app, map_app, concat_app. reflexivity. Qed.

Lemma nodup_app_out : forall {X : Type} (l1 l2 : list X) a, NoDup (l1 ++ l2) -> In a l1 -> ~ In a l2.
Proof.
  intros X l1. induction l1 as [|x l1 IH]; intros l2 a H Ha; [destruct Ha |]. inversion H as [|x' l' Hx Nd]; subst.
  destruct Ha as [<- | Ha]; [intros Hb; apply Hx, in_or_app; right; exact Hb | apply (IH l2 a Nd Ha)].
Qed.

Lemma nodup_concat_filter : forall (q : value * list fact -> bool) l,
  NoDup (concat (map snd l)) -> NoDup (concat (map snd (filter q l))).
Proof.
  intros q. induction l as [|[k fs] l IH]; intros H; [constructor |]. cbn [filter map concat snd] in *.
  assert (H1 : NoDup fs) by exact (NoDup_app_remove_r _ _ H).
  assert (H2 : NoDup (concat (map snd l))) by exact (NoDup_app_remove_l _ _ H).
  destruct (q (k, fs)); [| apply IH, H2]. cbn [map concat snd].
  apply NoDup_app; [exact H1 | apply IH, H2 |].
  intros a Ha Hb. apply in_concat in Hb as [fs' [Hfs Ha']]. apply in_map_iff in Hfs as [kr [Ekr Hkr]].
  apply filter_In in Hkr as [Hkr _].
  apply (nodup_app_out _ _ _ H Ha). apply in_concat. exists fs'. split; [apply in_map_iff; exists kr; auto | exact Ha'].
Qed.

Lemma ixt_find_runs : forall t k, StronglySorted klt (inorder t) -> ixt_find k t = runs_find k (inorder t).
Proof.
  induction t as [|l IHl k' fs r IHr]; intros k S; [reflexivity |]. cbn [ixt_find inorder].
  destruct (ss_app klt _ _ S) as [Sl [Sr0 Hlr]].
  inversion Sr0 as [|x' y' Sr F]; subst. rewrite Forall_forall in F.
  assert (Nl : forall k0, value_cmp k' k0 <> Gt -> runs_find k0 (inorder l) = []).
  { intros k0 Hk0. rewrite runs_find_filter. apply concat_nil_Forall, Forall_forall. intros fs0 Hfs0.
    apply in_map_iff in Hfs0 as [[k1 fs1] [<- Hin]]. apply filter_In in Hin as [Hin Eq0]. cbn [fst snd] in *.
    destruct (value_cmp k0 k1) eqn:E; [| discriminate | discriminate]. apply value_cmp_eq in E. subst k1.
    pose proof (Hlr _ (k', fs) Hin (or_introl eq_refl)) as Hl0. unfold klt in Hl0. cbn [fst] in Hl0.
    exfalso. apply Hk0. rewrite value_cmp_antisym, Hl0. reflexivity. }
  assert (Nr : forall k0, value_cmp k0 k' <> Gt -> runs_find k0 (inorder r) = []).
  { intros k0 Hk0. rewrite runs_find_filter. apply concat_nil_Forall, Forall_forall. intros fs0 Hfs0.
    apply in_map_iff in Hfs0 as [[k1 fs1] [<- Hin]]. apply filter_In in Hin as [Hin Eq0]. cbn [fst snd] in *.
    destruct (value_cmp k0 k1) eqn:E; [| discriminate | discriminate]. apply value_cmp_eq in E. subst k1.
    pose proof (F _ Hin) as Hr0. unfold klt in Hr0. cbn [fst] in Hr0.
    exfalso. apply Hk0. rewrite value_cmp_antisym, Hr0. reflexivity. }
  rewrite runs_find_app. cbn [runs_find].
  destruct (value_cmp k k') eqn:E.
  - apply value_cmp_eq in E. subst k'. rewrite Nl, Nr by (rewrite value_cmp_refl; discriminate). cbn [app]. rewrite app_nil_r. reflexivity.
  - rewrite IHl by exact Sl. rewrite Nr by (rewrite E; discriminate). rewrite app_nil_r. reflexivity.
  - rewrite IHr by exact Sr. rewrite Nl by (rewrite value_cmp_antisym, E; discriminate). reflexivity.
Qed.

Lemma kix_find_runs : forall key d k, kix_find k (build_kindex key d) = runs_find k (key_runs key d).
Proof.
  intros key d k. rewrite build_kindex_eq. destruct (keys_sorted (key_runs key d)) eqn:Hs; [| reflexivity].
  pose proof (ixt_mk_inorder (length (key_runs key d)) (length (key_runs key d)) (key_runs key d)) as Hin.
  pose proof (keys_sorted_ok _ Hs) as S.
  destruct (ixt_mk (length (key_runs key d)) (length (key_runs key d)) (key_runs key d)) as [t rest].
  cbn [fst snd] in Hin. cbn [kix_find]. rewrite <- Hin in S. destruct (ss_app klt _ _ S) as [St _].
  rewrite ixt_find_runs by exact St. rewrite <- runs_find_app, Hin. reflexivity.
Qed.

Lemma kix_find_nodup : forall key d k, NoDup d -> NoDup (kix_find k (build_kindex key d)).
Proof.
  intros key d k H. rewrite kix_find_runs, runs_find_filter. apply nodup_concat_filter. rewrite key_runs_concat. exact H.
Qed.

Lemma rm_first_nodup : forall m r v, rm_wfs m -> NoDup (rm_get m (VStr r)) -> NoDup (rm_first m (VPair (VStr r) v)).
Proof.
  intros m r v W H. unfold rm_first, rm_get in *. destruct (RMap.find (VStr r) m) as [[fs [ki|]]|] eqn:E; cbn [fst] in H.
  - rewrite (kix_shape_find fs ki _ (W _ _ _ E)). apply kix_find_nodup, H.
  - apply NoDup_filter, H.
  - constructor.
Qed.

Lemma first2_nodup : forall m r v o, rm_wfs m -> NoDup (rm_get m (VStr r)) -> NoDup (first2 m r v o).
Proof.
  intros m r v o W H. unfold first2, first2_e, rm_get in *.
  destruct (RMap.find (VStr r) m) as [[fs [ki|]]|] eqn:E; cbn [fst] in H; [| apply NoDup_filter, H | constructor].
  pose proof (W _ _ _ E) as Hs.
  assert (H0 : NoDup (kix_find (VPair (VStr r) v) ki)) by (rewrite (kix_shape_find fs ki _ Hs); apply kix_find_nodup, H).
  destruct o as [v1|]; [| exact H0].
  destruct Hs as [-> | [-> | ->]]; cbn [kix_cols cols_assoc list_eq_dec]; [| apply kix_find_nodup, H | exact H0].
  destruct (build_kindex first_key fs) eqn:Eb; try exact H0. exfalso. exact (build_kindex_cols _ _ _ _ Eb).
Qed.

Lemma ecands_nodup : forall m sv r k, rm_wfs m -> NoDup (rm_get m (VStr r)) -> NoDup (ecands (RMap.find (VStr r) m) sv r k).
Proof.
  intros m sv r k W H. rewrite ecands_find. unfold pcands. destruct (kval sv k) as [v|]; [apply first2_nodup; assumption | exact H].
Qed.

(** ** At most one candidate matches a literal whose patterns are all bound *)

Definition bpat (G : list (string * shape)) (p : pat) : bool :=
  match p with PConst _ => true | PVar x => match lookup G x with Some _ => true | None => false end | PWild => false end.

Lemma match_fixed : forall E ps vs vs' E1 E2,
  (forall p, In p ps -> match p with PConst _ => True | PVar x => lookup E x <> None | PWild => False end) ->
  match_pats E ps vs = Some E1 -> match_pats E ps vs' = Some E2 -> vs = vs'.
Proof.
  intros E. induction ps as [|p ps IH]; intros vs vs' E1 E2 Hb H1 H2.
  - destruct vs, vs'; cbn in H1, H2; congruence.
  - destruct vs as [|v vs]; [destruct p; discriminate |]. destruct vs' as [|v' vs']; [destruct p; discriminate |].
    pose proof (Hb p (or_introl eq_refl)) as Hp.
    assert (Hb' : forall p, In p ps -> match p with PConst _ => True | PVar x => lookup E x <> None | PWild => False end)
      by (intros q Hq; apply Hb; right; exact Hq).
    cbn [match_pats] in H1, H2. destruct p as [x | | c].
    + destruct (lookup E x) as [w|]; [| contradiction].
      destruct (value_eqb w v) eqn:Ev; [| discriminate]. destruct (value_eqb w v') eqn:Ev'; [| discriminate].
      apply value_eqb_eq in Ev, Ev'. subst. f_equal. eapply IH; eauto.
    + contradiction.
    + destruct (value_eqb c v) eqn:Ev; [| discriminate]. destruct (value_eqb c v') eqn:Ev'; [| discriminate].
      apply value_eqb_eq in Ev, Ev'. subst. f_equal. eapply IH; eauto.
Qed.

Lemma bpat_bound : forall G E sg ps, envb G E sg -> forallb (bpat G) ps = true ->
  forall p, In p ps -> match p with PConst _ => True | PVar x => lookup E x <> None | PWild => False end.
Proof.
  intros G E sg ps HE Hb p Hp. rewrite forallb_forall in Hb. specialize (Hb p Hp). destruct p as [x | | c]; cbn [bpat] in Hb; auto.
  - destruct (lookup G x) as [s|] eqn:Ex; [| discriminate]. destruct (HE x s Ex) as [v [Hv _]]. congruence.
  - discriminate.
Qed.

(** ** Column shapes

    [cs r k]: the shape of every value at column [k] of [r]'s facts
    ([cfits]): an integer of bounded magnitude, or a value of bounded size. A
    literal gives each of its pattern variables the shape of its column. *)

Fixpoint pshapes (cs : rel -> nat -> shape) (r : rel) (k : nat) (ps : list pat) : list (string * shape) :=
  match ps with
  | [] => []
  | PVar x :: ps' => (x, cs r k) :: pshapes cs r (S k) ps'
  | _ :: ps' => pshapes cs r (S k) ps'
  end.

Definition cfits (cs : rel -> nat -> shape) (sg : nat -> nat) (m : rmap) : Prop :=
  forall r f, In f (rm_get m (VStr r)) -> forall k v, nth_error (snd f) k = Some v -> fits sg v (cs r k).

(** Column [k] of [r] has at most [D r k] distinct values. *)
Definition dfits (D : rel -> nat -> bexp) (sg : nat -> nat) (m : rmap) : Prop :=
  forall r k, exists Lv : list value, length Lv <= beval sg (D r k) /\
    forall f v, In f (rm_get m (VStr r)) -> nth_error (snd f) k = Some v -> In v Lv.

(** At most as many as the relation has facts. *)
Lemma dfits_count : forall m r k, exists Lv : list value, length Lv <= length (rm_get m (VStr r)) /\
  forall f v, In f (rm_get m (VStr r)) -> nth_error (snd f) k = Some v -> In v Lv.
Proof.
  intros m r k. exists (map (fun f => nth k (snd f) VUnit) (rm_get m (VStr r))). split; [rewrite length_map; apply le_n |].
  intros f v Hf Hv. apply in_map_iff. exists f. split; [apply nth_error_nth; exact Hv | exact Hf].
Qed.

Lemma pshapes_lookup : forall cs r ps k y p, lookup (pshapes cs r k ps) y = Some p ->
  exists j, nth_error ps j = Some (PVar y) /\ p = cs r (k + j).
Proof.
  intros cs r. induction ps as [|q ps IH]; intros k y p H; [discriminate |].
  destruct q as [x | | c]; cbn [pshapes] in H.
  - cbn [lookup] in H. destruct (String.eqb y x) eqn:E.
    + injection H as <-. apply String.eqb_eq in E. subst. exists 0. rewrite Nat.add_0_r. auto.
    + destruct (IH (S k) y p H) as [j [Hj Ep]]. exists (S j). cbn [nth_error]. rewrite Ep. split; [exact Hj | f_equal; lia].
  - destruct (IH (S k) y p H) as [j [Hj Ep]]. exists (S j). cbn [nth_error]. rewrite Ep. split; [exact Hj | f_equal; lia].
  - destruct (IH (S k) y p H) as [j [Hj Ep]]. exists (S j). cbn [nth_error]. rewrite Ep. split; [exact Hj | f_equal; lia].
Qed.

Lemma match_var : forall ps E vs E1, match_pats E ps vs = Some E1 ->
  forall j y, nth_error ps j = Some (PVar y) -> exists w, lookup E1 y = Some w /\ nth_error vs j = Some w.
Proof.
  induction ps as [|q ps IH]; intros E vs E1 Hm j y Hj; [destruct j; discriminate |].
  destruct vs as [|w vs]; [destruct q; discriminate |].
  cbn [match_pats] in Hm. destruct j as [|j].
  - cbn [nth_error] in Hj. injection Hj as ->.
    destruct (lookup E y) as [w'|] eqn:Ey.
    + destruct (value_eqb w' w) eqn:Ew; [| discriminate]. apply value_eqb_eq in Ew.
      exists w'. split; [exact (match_pats_ext _ _ _ _ Hm y w' Ey) | cbn [nth_error]; congruence].
    + exists w. split; [| reflexivity]. apply (match_pats_ext _ _ _ _ Hm y w). cbn [lookup]. rewrite String.eqb_refl. reflexivity.
  - cbn [nth_error] in Hj. destruct q as [x | | c].
    + destruct (lookup E x) as [w'|] eqn:Ex.
      * destruct (value_eqb w' w); [| discriminate]. exact (IH _ _ _ Hm j y Hj).
      * exact (IH _ _ _ Hm j y Hj).
    + exact (IH _ _ _ Hm j y Hj).
    + destruct (value_eqb c w); [| discriminate]. exact (IH _ _ _ Hm j y Hj).
Qed.

Lemma envb_pshapes : forall cs sg r ps G E E1 vs, envb G E sg -> match_pats E ps vs = Some E1 ->
  (forall k v, nth_error vs k = Some v -> fits sg v (cs r k)) ->
  envb (pshapes cs r 0 ps ++ G) E1 sg.
Proof.
  intros cs sg r ps G E E1 vs HE Hm Hv y p Hy. rewrite lookup_app in Hy.
  destruct (lookup (pshapes cs r 0 ps) y) as [p'|] eqn:Ey.
  - injection Hy as <-. destruct (pshapes_lookup cs r ps 0 y p' Ey) as [j [Hj ->]].
    destruct (match_var ps E vs E1 Hm j y Hj) as [w [Hw Hwj]]. exists w. split; [exact Hw | apply Hv, Hwj].
  - destruct (HE y p Hy) as [v [Hl Hf]]. exists v. split; [eapply match_pats_ext; eauto | exact Hf].
Qed.

Lemma gfresh_pshapes : forall cs n r ps k G, gfresh n G -> (forall j, sfresh n (cs r j) = true) ->
  gfresh n (pshapes cs r k ps ++ G).
Proof.
  intros cs n r ps k G HG Hc x p Hin. apply in_app_or in Hin as [Hin | Hin]; [| eapply HG; eauto].
  revert k Hin. induction ps as [|q ps IH]; intros k Hin; [destruct Hin |].
  destruct q as [y | | c]; cbn [pshapes] in Hin; [destruct Hin as [E | Hin]; [injection E as <- <-; apply Hc |] | |]; eapply IH; eauto.
Qed.

(** ** Keys

    [kz r]: column lists on which no two of [r]'s facts agree ([kfun]). A
    literal whose patterns bind every column of one, or every column, is
    matched by at most one fact. *)

Definition kproj (K : list nat) (vs : list value) : list (option value) := map (fun i => nth_error vs i) K.

Definition kfun (kz : rel -> list (list nat)) (m : rmap) : Prop :=
  forall r K f g, In K (kz r) -> In f (rm_get m (VStr r)) -> In g (rm_get m (VStr r)) ->
    kproj K (snd f) = kproj K (snd g) -> f = g.

Definition pbound (E : env) (p : pat) : option value :=
  match p with PConst c => Some c | PVar x => lookup E x | PWild => None end.

Lemma match_at : forall ps E vs E1 k p v, match_pats E ps vs = Some E1 -> nth_error ps k = Some p ->
  pbound E p = Some v -> nth_error vs k = Some v.
Proof.
  induction ps as [|q ps IH]; intros E vs E1 k p v Hm Hk Hp; [destruct k; discriminate |].
  destruct vs as [|w vs]; [destruct q; discriminate |].
  destruct k as [|k].
  - cbn [nth_error] in *. injection Hk as <-. cbn [match_pats] in Hm. destruct q as [x | | c]; cbn [pbound] in Hp.
    + rewrite Hp in Hm. destruct (value_eqb v w) eqn:Ev; [| discriminate]. apply value_eqb_eq in Ev. subst. reflexivity.
    + discriminate.
    + injection Hp as <-. destruct (value_eqb c w) eqn:Ev; [| discriminate]. apply value_eqb_eq in Ev. subst. reflexivity.
  - cbn [nth_error] in *. cbn [match_pats] in Hm. destruct q as [x | | c].
    + destruct (lookup E x) as [w'|] eqn:Ex.
      * destruct (value_eqb w' w); [| discriminate]. eapply IH; eauto.
      * eapply IH; [exact Hm | exact Hk |]. destruct p as [y | | c]; cbn [pbound] in *; auto.
        cbn [lookup]. destruct (String.eqb y x) eqn:Eyx; [apply String.eqb_eq in Eyx; subst; congruence | exact Hp].
    + eapply IH; eauto.
    + destruct (value_eqb c w); [| discriminate]. eapply IH; eauto.
Qed.

Lemma bpat_pbound : forall G E sg p, envb G E sg -> bpat G p = true -> exists v, pbound E p = Some v.
Proof.
  intros G E sg p HE Hb. destruct p as [x | | c]; cbn [bpat pbound] in *; [| discriminate | eauto].
  destruct (lookup G x) as [s|] eqn:Ex; [| discriminate]. destruct (HE x s Ex) as [v [Hv _]]. eauto.
Qed.

Definition kpats (G : list (string * shape)) (ps : list pat) (K : list nat) : bool :=
  forallb (fun k => match nth_error ps k with Some p => bpat G p | None => false end) K.

Definition keyed (kz : rel -> list (list nat)) (G : list (string * shape)) (r : rel) (ps : list pat) : bool :=
  forallb (bpat G) ps || existsb (kpats G ps) (kz r).


Lemma keyed_unique : forall kz G E sg m r ps f g E1 E2, keyed kz G r ps = true -> envb G E sg -> kfun kz m ->
  In f (rm_get m (VStr r)) -> In g (rm_get m (VStr r)) -> fst f = r -> fst g = r ->
  match_pats E ps (snd f) = Some E1 -> match_pats E ps (snd g) = Some E2 -> f = g.
Proof.
  intros kz G E sg m r ps [fr fvs] [gr gvs] E1 E2 Hk HE Hkf Hf Hg Ef Eg Mf Mg. cbn [fst snd] in *. subst fr gr.
  unfold keyed in Hk. apply orb_true_iff in Hk as [Hk | Hk].
  - rewrite (match_fixed _ ps fvs gvs _ _ (bpat_bound G _ sg ps HE Hk) Mf Mg). reflexivity.
  - apply existsb_exists in Hk as [K [HK Hkp]]. apply (Hkf r K _ _ HK Hf Hg). cbn [snd].
    unfold kproj. apply map_ext_in. intros k Hkk. unfold kpats in Hkp. rewrite forallb_forall in Hkp.
    specialize (Hkp k Hkk). destruct (nth_error ps k) as [p|] eqn:Ep; [| discriminate].
    destruct (bpat_pbound G E sg p HE Hkp) as [v Hv].
    rewrite (match_at _ _ _ _ _ _ _ Mf Ep Hv), (match_at _ _ _ _ _ _ _ Mg Ep Hv). reflexivity.
Qed.

Lemma filter_le1 : forall {X : Type} (q : X -> bool) l, NoDup l ->
  (forall a b, In a l -> In b l -> q a = true -> q b = true -> a = b) -> length (filter q l) <= 1.
Proof.
  intros X q. induction l as [|x l IH]; intros Nd H; [cbn; lia |]. inversion Nd as [|x' l' Hx Nd']; subst.
  cbn [filter]. destruct (q x) eqn:Ex.
  - cbn [length]. destruct (filter q l) as [|y l2] eqn:Ef; [cbn; lia |]. exfalso.
    assert (Hy : In y (filter q l)) by (rewrite Ef; left; reflexivity). apply filter_In in Hy as [Hy Qy].
    apply Hx. rewrite (H x y (or_introl eq_refl) (or_intror Hy) Ex Qy). exact Hy.
  - apply IH; [exact Nd' | intros a b Ha Hb; apply H; right; assumption].
Qed.

Lemma sum_le1 : forall {X : Type} (q : X -> bool) (c : X -> nat) l P B, length (filter q l) <= 1 ->
  (forall x, In x l -> c x <= P + if q x then B else 0) -> list_sum (map c l) <= length l * P + B.
Proof.
  intros X q c. induction l as [|x l IH]; intros P B H1 Hc; [cbn; lia |]. cbn [map filter length] in *. rewrite lsum_cons.
  pose proof (Hc x (or_introl eq_refl)) as Cx. destruct (q x) eqn:Qx.
  - cbn [length] in H1. assert (H0 : length (filter q l) = 0) by lia.
    assert (Hr : list_sum (map c l) <= length l * P + 0).
    { apply IH; [lia |]. intros y Hy. pose proof (Hc y (or_intror Hy)). destruct (q y) eqn:Qy; [| exact H].
      exfalso. apply length_zero_iff_nil in H0. assert (In y (filter q l)) by (apply filter_In; auto). rewrite H0 in H2. exact H2. }
    lia.
  - assert (Hr : list_sum (map c l) <= length l * P + B) by (apply IH; [exact H1 | intros y Hy; apply Hc; right; exact Hy]). lia.
Qed.

Lemma first_key_size0 : forall f L Z, String.length (fst f) <= L ->
  (forall v, nth_error (snd f) 0 = Some v -> vsize v <= Z) -> vsize (first_key f) <= 3 + L + Z.
Proof.
  intros [r vs] L Z HL HZ. unfold first_key. cbn [fst snd vsize] in *.
  destruct vs as [|v vs]; cbn [vsize]; [lia |]. pose proof (HZ v eq_refl). lia.
Qed.

Lemma cols_key_size01 : forall f L Z0 Z1, String.length (fst f) <= L ->
  (forall v, nth_error (snd f) 0 = Some v -> vsize v <= Z0) -> (forall v, nth_error (snd f) 1 = Some v -> vsize v <= Z1) ->
  vsize (cols_key [0; 1] f) <= 7 + L + Z0 + Z1.
Proof.
  intros [r vs] L Z0 Z1 HL H0 H1. unfold cols_key. cbn [fst snd map list_to_value vsize] in *.
  assert (A0 : vsize (nth 0 vs VUnit) <= 1 + Z0) by (destruct vs as [|a vs]; cbn; [lia | pose proof (H0 a eq_refl); lia]).
  assert (A1 : vsize (nth 1 vs VUnit) <= 1 + Z1)
    by (destruct vs as [|a [|b vs]]; cbn; [lia | lia | pose proof (H1 b eq_refl); lia]).
  lia.
Qed.

Lemma kval_c_pkref : forall cx sv p, kval_c sv (pkref cx p) <= 1 + length sv.
Proof. intros cx sv [x | | c]; cbn; try lia. destruct (slot_of cx x); cbn; lia. Qed.

Lemma kval_c_ckey : forall rels cx r ps sv, kval_c sv (ckey rels cx r ps) <= 2 * length sv + 3.
Proof.
  intros rels cx r ps sv. unfold ckey. destruct (mem r rels); [| cbn; lia].
  destruct ps as [|p0 rest]; [cbn; lia |]. pose proof (kval_c_pkref cx sv p0) as H0.
  destruct (pkref cx p0) eqn:E0; [cbn; lia | | | exfalso; exact (pkref_k2 _ _ _ _ E0)];
    (destruct rest as [|p1 rest']; [cbn in *; lia |]; pose proof (kval_c_pkref cx sv p1);
     destruct (pkref cx p1); cbn [kval_c] in *; lia).
Qed.

(** A lookup [first2_e] in an entry of at most [n] facts, of keys of size at
    most [V]. *)
Lemma first2_e_c_le : forall (e : option rentry) r v0 o1 n V,
  (forall fs ki, e = Some (fs, Some ki) -> kix_shape fs ki) ->
  (forall fs x, e = Some (fs, x) -> length fs <= n /\ forall f, In f fs -> vsize (first_key f) <= V /\ vsize (cols_key [0; 1] f) <= V) ->
  first2_e_c e r v0 o1 <= 6 + 4 * (n + 1) * (V + 3).
Proof.
  intros e r v0 o1 n V Hs Hb. unfold first2_e_c.
  destruct e as [[fs [ki|]]|]; [| | lia].
  - destruct (Hb fs (Some ki) eq_refl) as [Hn Hf]. pose proof (Hs fs ki eq_refl) as S.
    pose proof (kix_find_c_le' first_key fs (VPair (VStr r) v0) V (fun f Hin => proj1 (Hf f Hin))) as K0.
    pose proof (kix_shape_find_c fs ki (VPair (VStr r) v0) S) as K2.
    assert (C : kix_cols_c ki <= 4)
      by (destruct S as [-> | [-> | ->]]; cbn; [destruct (build_kindex first_key fs) eqn:Eb; cbn; try lia; exfalso; exact (build_kindex_cols _ _ _ _ Eb) | lia | lia]).
    assert (3 * (length fs + 1) * (V + 2) <= 4 * (n + 1) * (V + 3)) by nia.
    destruct o1 as [v1|]; [| lia].
    destruct (kix_cols c01 ki) as [t|] eqn:Ec; [| lia].
    destruct S as [-> | [-> | ->]]; [| | cbn in Ec; discriminate Ec].
    + destruct (build_kindex first_key fs) eqn:Eb; try discriminate. exfalso. exact (build_kindex_cols _ _ _ _ Eb).
    + cbn in Ec. injection Ec as <-.
      pose proof (kix_find_c_le' (cols_key [0; 1]) fs (VPair (VStr r) (list_to_value [v0; v1])) V (fun f Hin => proj2 (Hf f Hin))).
      unfold build_cols in *. lia.
  - destruct (Hb fs None eq_refl) as [Hn Hf].
    assert (list_sum (map (fun f => 3 + vcmp_c (first_key f) (VPair (VStr r) v0)) fs) <= length fs * (V + 3)).
    { rewrite <- list_sum_const. apply list_sum_le. intros f Hin. pose proof (proj1 (Hf f Hin)). unfold vcmp_c. lia. }
    nia.
Qed.

Lemma first_key_size : forall f A L Z, length (snd f) <= A -> String.length (fst f) <= L ->
  (forall v, In v (snd f) -> vsize v <= Z) -> vsize (first_key f) <= 3 + L + Z.
Proof.
  intros [r vs] A L Z HA HL HZ. unfold first_key. cbn [fst snd vsize] in *.
  destruct vs as [|v vs]; cbn [vsize]; [lia |]. pose proof (HZ v (or_introl eq_refl)). lia.
Qed.

(** ** Matching a fact *)

Fixpoint exec_cols_c (os : list colop) (sv : list value) (vs : list value) : nat :=
  match os, vs with
  | o :: os', v :: vs' =>
      1 + match o with
          | OSkip => exec_cols_c os' sv vs'
          | OConst c => vcmp_c c v + if value_eqb c v then exec_cols_c os' sv vs' else 0
          | OSlot i =>
              1 + Nat.min i (length sv) + match nth_error sv i with
                      | Some v' => vcmp_c v' v + if value_eqb v' v then exec_cols_c os' sv vs' else 0
                      | None => 0
                      end
          | OBind => exec_cols_c os' (v :: sv) vs'
          end
  | _, _ => 1
  end.

Lemma exec_cols_c_le : forall os vs sv Z, (forall v, In v vs -> vsize v <= Z) ->
  exec_cols_c os sv vs <= (length vs + 1) * (length sv + length vs + Z + 2).
Proof.
  induction os as [|o os IH]; intros vs sv Z HZ; [destruct vs; cbn; lia |].
  destruct vs as [|v vs]; [cbn; lia |]. cbn [exec_cols_c length].
  pose proof (HZ v (or_introl eq_refl)) as Hv. assert (HZ' : forall w, In w vs -> vsize w <= Z) by (intros; apply HZ; right; auto).
  destruct o as [| c | i |].
  - pose proof (IH vs sv Z HZ'). nia.
  - pose proof (IH vs sv Z HZ'). unfold vcmp_c. destruct (value_eqb c v); nia.
  - pose proof (Nat.le_min_r i (length sv)).
    destruct (nth_error sv i) as [v'|] eqn:En; [| nia].
    pose proof (IH vs sv Z HZ'). unfold vcmp_c. destruct (value_eqb v' v); nia.
  - pose proof (IH vs (v :: sv) Z HZ'). cbn [length] in *. nia.
Qed.

(** ** The join *)

Fixpoint rexec_c (p : list rstep) (sv : list value) : nat :=
  match p with
  | [] => 1
  | RScan r e k os :: p' =>
      1 + ecands_c e sv r k +
      list_sum (map (fun f => 2 + scmp_c (fst f) r +
                      if String.eqb (fst f) r then
                        exec_cols_c os sv (snd f) +
                        match exec_cols os sv (snd f) with
                        | Some sv' => rexec_c p' sv' + length (rexec p' sv')
                        | None => 0
                        end
                      else 0) (ecands e sv r k))
  | RNot r e k os :: p' =>
      1 + ecands_c e sv r k +
      list_sum (map (fun f => 2 + scmp_c (fst f) r + exec_cols_c os sv (snd f)) (ecands e sv r k)) +
      if existsb (matches_c r os sv) (ecands e sv r k) then 0 else rexec_c p' sv
  | RLet ce :: p' => 1 + ccost sv ce + match ceval sv ce with Some v => rexec_c p' (v :: sv) | None => 0 end
  | RIf ce :: p' => 1 + ccost sv ce + match ceval sv ce with Some (VBool true) => rexec_c p' sv | _ => 0 end
  | RIn ce :: p' =>
      1 + ccost sv ce +
      match ceval sv ce with
      | Some l => 1 + length (elems l) + list_sum (map (fun v => 1 + rexec_c p' (v :: sv) + length (rexec p' (v :: sv))) (elems l))
      | None => 0
      end
  end.

(** ** The bound *)

(** The first pattern bound, and the first column a key: a lookup by the
    first key finds at most two facts (one with that first value, and one with
    no values). *)
Definition fkey (kz : rel -> list (list nat)) (G : list (string * shape)) (r : rel) (ps : list pat) : bool :=
  match ps with p0 :: _ => bpat G p0 | [] => false end && existsb (fun K => match K with [0] => true | _ => false end) (kz r).

Lemma fkey_in : forall kz G r ps, fkey kz G r ps = true -> In [0] (kz r).
Proof.
  intros kz G r ps H. unfold fkey in H. apply andb_true_iff in H as [_ H]. apply existsb_exists in H as [K [HK E]].
  destruct K as [|[|j] [|k K]]; try discriminate. exact HK.
Qed.

Lemma filter_split : forall {X : Type} (q : X -> bool) l, length l = length (filter q l) + length (filter (fun x => negb (q x)) l).
Proof. intros X q. induction l as [|x l IH]; [reflexivity |]. cbn [filter length]. destruct (q x); cbn [negb length]; lia. Qed.

Lemma cands_le2 : forall kz m sv r k v, rm_wfs m -> NoDup (rm_get m (VStr r)) -> kfun kz m -> In [0] (kz r) ->
  (forall f, In f (rm_get m (VStr r)) -> fst f = r) -> kval sv k = Some v ->
  length (ecands (RMap.find (VStr r) m) sv r k) <= 2.
Proof.
  intros kz m sv r k v W Hnd Hkf HK Hr Hv.
  set (cs := ecands (RMap.find (VStr r) m) sv r k).
  assert (Nd : NoDup cs) by (apply ecands_nodup; assumption).
  assert (Hc : forall f, In f cs -> In f (rm_get m (VStr r)) /\ first_key f = VPair (VStr r) v).
  { intros f Hf. unfold cs in Hf. rewrite ecands_find in Hf. unfold pcands in Hf. rewrite Hv in Hf.
    apply (first2_sub_get m r v _ f W) in Hf. exact Hf. }
  set (q := fun f : fact => match snd f with [] => false | _ => true end).
  rewrite (filter_split q cs).
  assert (A1 : length (filter q cs) <= 1).
  { apply filter_le1; [exact Nd |]. intros [fr fvs] [gr gvs] Hf Hg Qf Qg.
    destruct (Hc _ Hf) as [Hf' Ef]. destruct (Hc _ Hg) as [Hg' Eg]. unfold q in Qf, Qg. cbn [snd] in Qf, Qg.
    apply (Hkf r [0] _ _ HK Hf' Hg'). unfold first_key in Ef, Eg. cbn [fst snd] in *.
    destruct fvs as [|a fvs]; [discriminate |]. destruct gvs as [|b gvs]; [discriminate |].
    injection Ef as _ ->. injection Eg as _ ->. reflexivity. }
  assert (A2 : length (filter (fun x => negb (q x)) cs) <= 1).
  { apply filter_le1; [exact Nd |]. intros [fr fvs] [gr gvs] Hf Hg Qf Qg.
    destruct (Hc _ Hf) as [Hf' _]. destruct (Hc _ Hg) as [Hg' _]. unfold q in Qf, Qg. cbn [snd] in Qf, Qg.
    pose proof (Hr _ Hf') as Ef. pose proof (Hr _ Hg') as Eg. cbn [fst] in Ef, Eg.
    destruct fvs; [| discriminate]. destruct gvs; [| discriminate]. subst. reflexivity. }
  lia.
Qed.

(** The relations a body's first-key lookups index, for the variables bound so far. *)
Lemma pshapes_dom : forall cs r k ps, map fst (pshapes cs r k ps) = pat_vars ps.
Proof. intros cs r k ps. revert k. induction ps as [|q ps IH]; intros k; [reflexivity |]. destruct q; cbn [pshapes map pat_vars]; rewrite ?IH; reflexivity. Qed.

Lemma fkey_ix : forall kz G r ps, fkey kz G r ps = true -> first_bound (map fst G) ps = true.
Proof.
  intros kz G r ps H. unfold fkey in H. apply andb_true_iff in H as [H _]. destruct ps as [|p0 ps]; [discriminate |].
  destruct p0 as [x | | c]; cbn [bpat first_bound] in *; [| discriminate | reflexivity].
  destruct (lookup G x) as [s|] eqn:E; [| discriminate]. apply existsb_exists. exists x. split; [| apply String.eqb_refl].
  clear H. induction G as [|[y t] G IH]; [discriminate |]. cbn [lookup] in E. cbn [map fst].
  destruct (String.eqb x y) eqn:Ex; [apply String.eqb_eq in Ex; left; congruence | right; apply IH, E].
Qed.

(** ** Environments through a body *)

Definition lbinds (l : literal) : list string := match l with LBind x _ | LIn x _ => [x] | _ => [] end.

Lemma lookup_cons_other : forall (E : env) x v y, x <> y -> lookup ((x, v) :: E) y = lookup E y.
Proof. intros E x v y H. cbn [lookup]. destruct (String.eqb y x) eqn:Ey; [apply String.eqb_eq in Ey; congruence | reflexivity]. Qed.

Lemma match_pats_keep : forall ps vs E E', match_pats E ps vs = Some E' -> forall y v, lookup E y = Some v -> lookup E' y = Some v.
Proof.
  induction ps as [|p ps IH]; intros vs E E' H y v Hy; destruct vs as [|w vs]; cbn [match_pats] in H; try discriminate.
  - injection H as <-. exact Hy.
  - destruct p as [x | | c].
    + destruct (lookup E x) as [v'|] eqn:Ex.
      * destruct (value_eqb v' w); [| discriminate]. exact (IH vs E E' H y v Hy).
      * apply (IH vs ((x, w) :: E) E' H y v). rewrite lookup_cons_other; [exact Hy | intros <-; congruence].
    + exact (IH vs E E' H y v Hy).
    + destruct (value_eqb c w); [| discriminate]. exact (IH vs E E' H y v Hy).
Qed.

Lemma match_pats_at : forall ps vs E E', match_pats E ps vs = Some E' -> forall j y, nth_error ps j = Some (PVar y) ->
  exists v, nth_error vs j = Some v /\ lookup E' y = Some v.
Proof.
  induction ps as [|p ps IH]; intros vs E E' H j y Hj; [destruct j; discriminate |].
  destruct vs as [|w vs]; cbn [match_pats] in H; [discriminate |].
  destruct j as [|j]; cbn [nth_error] in Hj |- *.
  - injection Hj as ->. exists w. split; [reflexivity |].
    destruct (lookup E y) as [v'|] eqn:Ey.
    + destruct (value_eqb v' w) eqn:Ev; [| discriminate]. apply value_eqb_eq in Ev. subst v'.
      exact (match_pats_keep ps vs E E' H y w Ey).
    + apply (match_pats_keep ps vs ((y, w) :: E) E' H y w). cbn [lookup]. rewrite String.eqb_refl. reflexivity.
  - destruct p as [x | | c].
    + destruct (lookup E x) as [v'|]; [destruct (value_eqb v' w); [| discriminate] |]; eapply IH; eauto.
    + eapply IH; eauto.
    + destruct (value_eqb c w); [| discriminate]. eapply IH; eauto.
Qed.

(** A variable no later literal binds keeps its value. *)
Lemma ebix_keep : forall rels srels ix d ls E E', In E' (eval_body_ix rels srels ix d ls E) ->
  forall y v, (forall l, In l ls -> ~ In y (lbinds l)) -> lookup E y = Some v -> lookup E' y = Some v.
Proof.
  induction ls as [|l ls IH]; intros E E' Hin y v Hb Hy; cbn [eval_body_ix] in Hin.
  - destruct Hin as [<- | []]. exact Hy.
  - assert (Hb' : forall l', In l' ls -> ~ In y (lbinds l')) by (intros l' H'; apply Hb; right; exact H').
    destruct l as [r ps | r ps | x e | e | x e].
    + apply in_flat_map in Hin as [f [_ Hf]]. destruct (String.eqb (fst f) r); [| contradiction].
      destruct (match_pats E ps (snd f)) as [E1|] eqn:Em; [| contradiction].
      exact (IH E1 E' Hf y v Hb' (match_pats_keep ps (snd f) E E1 Em y v Hy)).
    + destruct (existsb _ _); [contradiction | exact (IH E E' Hin y v Hb' Hy)].
    + destruct (eval E e) as [w|]; [| contradiction]. apply (IH _ E' Hin y v Hb').
      rewrite lookup_cons_other; [exact Hy | intros ->; exact (Hb _ (or_introl eq_refl) (or_introl eq_refl))].
    + destruct (eval E e) as [w|]; [| contradiction]. destruct w; try contradiction.
      destruct b; [exact (IH E E' Hin y v Hb' Hy) | contradiction].
    + destruct (eval E e) as [w|]; [| contradiction]. apply in_flat_map in Hin as [u [_ Hin]].
      apply (IH _ E' Hin y v Hb').
      rewrite lookup_cons_other; [exact Hy | intros ->; exact (Hb _ (or_introl eq_refl) (or_introl eq_refl))].
Qed.

(** A guard holds where it is evaluated; what is bound there and not bound
    again since keeps its value. *)
Lemma ebix_guard : forall rels srels ix d ls E E' e, In E' (eval_body_ix rels srels ix d ls E) -> In (LGuard e) ls ->
  exists Eg, eval Eg e = Some (VBool true) /\
    forall z v, lookup E z = Some v -> (forall l, In l ls -> ~ In z (lbinds l)) -> lookup Eg z = Some v.
Proof.
  induction ls as [|l ls IH]; intros E E' e Hin Hl; [destruct Hl |]. cbn [eval_body_ix] in Hin.
  assert (Tail : forall E1, In E' (eval_body_ix rels srels ix d ls E1) -> In (LGuard e) ls ->
            (forall z v, lookup E z = Some v -> (forall l', In l' (l :: ls) -> ~ In z (lbinds l')) -> lookup E1 z = Some v) ->
            exists Eg, eval Eg e = Some (VBool true) /\
              forall z v, lookup E z = Some v -> (forall l', In l' (l :: ls) -> ~ In z (lbinds l')) -> lookup Eg z = Some v).
  { intros E1 H1 H2 K. destruct (IH E1 E' e H1 H2) as [Eg [Ge Gk]]. exists Eg. split; [exact Ge |].
    intros z v Hz Hb. apply Gk; [apply K; assumption | intros l' H'; apply Hb; right; exact H']. }
  destruct l as [r ps | r ps | x a | a | x a].
  - destruct Hl as [El | Hl]; [discriminate |].
    apply in_flat_map in Hin as [f [_ Hin]]. destruct (String.eqb (fst f) r); [| contradiction].
    destruct (match_pats E ps (snd f)) as [E1|] eqn:Em; [| contradiction].
    apply (Tail E1 Hin Hl). intros z v Hz _. exact (match_pats_keep ps (snd f) E E1 Em z v Hz).
  - destruct Hl as [El | Hl]; [discriminate |].
    destruct (existsb _ _); [contradiction |]. apply (Tail E Hin Hl). auto.
  - destruct Hl as [El | Hl]; [discriminate |].
    destruct (eval E a) as [w|]; [| contradiction]. apply (Tail _ Hin Hl). intros z v Hz Hb.
    rewrite lookup_cons_other; [exact Hz | intros ->; exact (Hb _ (or_introl eq_refl) (or_introl eq_refl))].
  - destruct (eval E a) as [w|] eqn:Ea; [| contradiction]. destruct w; try contradiction. destruct b; [| contradiction].
    destruct Hl as [El | Hl].
    + injection El as ->. exists E. split; [exact Ea | auto].
    + apply (Tail E Hin Hl). auto.
  - destruct Hl as [El | Hl]; [discriminate |].
    destruct (eval E a) as [w|]; [| contradiction]. apply in_flat_map in Hin as [u [_ Hin]].
    apply (Tail _ Hin Hl). intros z v Hz Hb.
    rewrite lookup_cons_other; [exact Hz | intros ->; exact (Hb _ (or_introl eq_refl) (or_introl eq_refl))].
Qed.

(** ** Pinned literals

    A literal [r(y, ...)] whose first column is a key of [r], with a later
    guard [s == y] or [s == show(y)] ([s] bound before it, neither bound again
    after): of the facts it matches, at most one has solutions, since [s]
    fixes [y]. *)
Definition bvar (G : list (string * shape)) (z : string) : bool := match lookup G z with Some _ => true | None => false end.
Definition nob (ls : list literal) (z : string) : bool := forallb (fun l => negb (existsb (String.eqb z) (lbinds l))) ls.
Definition pexp (y : string) (e : expr) : bool :=
  match e with EVar z => String.eqb z y | EUn OShow (EVar z) => String.eqb z y | _ => false end.
Definition pin_of (G : list (string * shape)) (ls : list literal) (y : string) (l : literal) : bool :=
  match l with
  | LGuard (EBin OEq (EVar s) b) => bvar G s && nob ls s && pexp y b
  | LGuard (EBin OEq a (EVar s)) => bvar G s && nob ls s && pexp y a
  | _ => false
  end.
Definition pinned (kz : rel -> list (list nat)) (G : list (string * shape)) (r : rel) (ps : list pat) (ls : list literal) : bool :=
  match ps with
  | PVar y :: _ => existsb (fun K => match K with [0] => true | _ => false end) (kz r) && nob ls y && existsb (pin_of G ls y) ls
  | _ => false
  end.

Lemma nob_spec : forall ls z, nob ls z = true -> forall l, In l ls -> ~ In z (lbinds l).
Proof.
  intros ls z H l Hl Hz. unfold nob in H. rewrite forallb_forall in H. specialize (H l Hl). apply negb_true_iff in H.
  assert (existsb (String.eqb z) (lbinds l) = true) by (apply existsb_exists; exists z; split; [exact Hz | apply String.eqb_refl]).
  congruence.
Qed.

Definition pshow (v : value) : option value := match v with VInt z => Some (VStr (show_int z)) | _ => None end.

Lemma pexp_eval : forall y e E v, pexp y e = true -> lookup E y = Some v ->
  (e = EVar y /\ eval E e = Some v) \/ (e = EUn OShow (EVar y) /\ eval E e = pshow v).
Proof.
  intros y e E v H Hv. destruct e as [z | cv ct0 | o a | o a d | a d | a | a | tr a | tl a | a x0 l y0 r0 | c a d | x0 a d | t | h tl | l i x0 acc body]; cbn [pexp] in H; try discriminate.
  - apply String.eqb_eq in H. subst. left. split; [reflexivity | exact Hv].
  - destruct o; try discriminate. destruct a as [z | cv ct0 | o a | o a d | a d | a | a | tr a | tl a | a x0 l y0 r0 | c a d | x0 a d | t | h tl | l i x0 acc body]; try discriminate. apply String.eqb_eq in H. subst. right.
    split; [reflexivity |]. cbn [eval]. rewrite Hv. destruct v; reflexivity.
Qed.

Lemma pin_of_spec : forall G ls y l, pin_of G ls y l = true ->
  exists s ge b, l = LGuard ge /\ bvar G s = true /\ nob ls s = true /\
    (b = true -> forall E v vs, lookup E y = Some v -> lookup E s = Some vs -> eval E ge = Some (VBool true) -> vs = v) /\
    (b = false -> forall E v vs, lookup E y = Some v -> lookup E s = Some vs -> eval E ge = Some (VBool true) -> pshow v = Some vs).
Proof.
  intros G ls y l H.
  assert (Eq : forall E va vb, eval E (EBin OEq va vb) = Some (VBool true) ->
             exists x1 x2, eval E va = Some x1 /\ eval E vb = Some x2 /\ x1 = x2).
  { intros E va vb He. cbn [eval] in He. destruct (eval E va) as [x1|]; [| discriminate]. destruct (eval E vb) as [x2|]; [| discriminate].
    cbn in He. injection He as He. exists x1, x2. split; [reflexivity | split; [reflexivity |]]. apply value_eqb_eq, He. }
  destruct l as [| | | ge |]; try discriminate. cbn [pin_of] in H.
  destruct ge as [| | | o a b | | | | | | | | | | | ]; try discriminate. destruct o; try discriminate.
  destruct a as [s | cv ct0 | o1 a1 | o1 a1 d1 | a1 d1 | a1 | a1 | tr a1 | tl a1 | a1 x0 l1 y0 r0 | c1 a1 d1 | x0 a1 d1 | t1 | h1 tl1 | l1 i1 x0 acc1 body1].
  2-15: destruct b as [s | cv' ct1 | o2 a2 | o2 a2 d2 | a2 d2 | a2 | a2 | tr' a2 | tl' a2 | a2 x1 l2 y1 r1 | c2 a2 d2 | x1 a2 d2 | t2 | h2 tl2 | l2 i2 x1 acc2 body2]; try discriminate;
      apply andb_true_iff in H as [H Ha]; apply andb_true_iff in H as [Hs Hn];
      eexists s, _, false; split; [reflexivity |]; split; [exact Hs |]; split; [exact Hn |];
      split; intros Hk E0 w0 ws0 Hv Hvs He; destruct (Eq E0 _ _ He) as [x1 [x2 [E1 [E2 ->]]]]; cbn [eval] in E2; rewrite Hvs in E2;
      injection E2 as <-; destruct (pexp_eval y _ E0 w0 Ha Hv) as [[Ee Eb] | [Ee Eb]]; try discriminate; congruence.
  apply andb_true_iff in H as [H Hb]. apply andb_true_iff in H as [Hs Hn].
    exists s, (EBin OEq (EVar s) b), (match b with EVar _ => true | _ => false end).
    split; [reflexivity |]. split; [exact Hs |]. split; [exact Hn |].
    split; intros Hk E0 w0 ws0 Hv Hvs He; destruct (Eq E0 _ _ He) as [x1 [x2 [E1 [E2 ->]]]]; cbn [eval] in E1; rewrite Hvs in E1;
      injection E1 as <-; destruct (pexp_eval y b E0 w0 Hb Hv) as [[-> Eb] | [-> Eb]]; try discriminate; congruence.
Qed.

Lemma pshow_inj : forall a b c, pshow a = Some c -> pshow b = Some c -> a = b.
Proof.
  intros a b c H1 H2. destruct a; try discriminate. destruct b; try discriminate. cbn [pshow] in *.
  rewrite <- H2 in H1. injection H1 as H1. f_equal. apply show_int_inj, H1.
Qed.

(** Of the facts a pinned literal matches, at most one has solutions. *)
Lemma pin_unique : forall kz G r ps ls rels cx sv sg m os cx1 p cx2 f g,
  pinned kz G r ps ls = true -> envb G (combine cx sv) sg -> length sv = length cx -> kfun kz m ->
  ccols cx ps = (os, cx1) -> cbody rels cx1 ls = (p, cx2) ->
  In f (rm_get m (VStr r)) -> In g (rm_get m (VStr r)) ->
  (exists s1 x1 l1, exec_cols os sv (snd f) = Some s1 /\ rexec (resolve_plan m p) s1 = x1 :: l1) ->
  (exists s2 x2 l2, exec_cols os sv (snd g) = Some s2 /\ rexec (resolve_plan m p) s2 = x2 :: l2) -> f = g.
Proof.
  intros kz G r ps ls rels cx sv sg m os cx1 p cx2 f g Hpin HE Hl Hkf Hcc Hcb Hfin Hgin Hf Hg.
  unfold pinned in Hpin. destruct ps as [|[y | | c] ps']; try discriminate.
  apply andb_true_iff in Hpin as [Hpin Hex]. apply andb_true_iff in Hpin as [HK Hny].
  assert (HK' : In [0] (kz r)).
  { apply existsb_exists in HK as [K [HK E]]. destruct K as [|[|j] [|k K]]; try discriminate. exact HK. }
  apply existsb_exists in Hex as [l0 [Hl0 Hp0]].
  destruct (pin_of_spec G ls y l0 Hp0) as [s [ge [bk [-> [Hs [Hns [Ht Hf']]]]]]].
  unfold bvar in Hs. destruct (lookup G s) as [t|] eqn:Gs; [| discriminate].
  destruct (HE s t Gs) as [vs [Hvs _]].
  assert (Key : forall h : fact, (exists s1 x1 l1, exec_cols os sv (snd h) = Some s1 /\ rexec (resolve_plan m p) s1 = x1 :: l1) ->
                exists v, nth_error (snd h) 0 = Some v /\ (bk = true -> vs = v) /\ (bk = false -> pshow v = Some vs)).
  { intros h [s1 [x1 [l1 [Ex Er]]]].
    destruct (ccols_correct (PVar y :: ps') cx sv (snd h) Hl) as [Cm Cl]. rewrite Hcc in Cm, Cl. cbn [fst snd] in Cm, Cl.
    rewrite Ex in Cm. cbn [option_map] in Cm.
    destruct (match_pats_at _ _ _ _ Cm 0 y eq_refl) as [v [Hv Hy]].
    pose proof (match_pats_keep _ _ _ _ Cm s vs Hvs) as Hs1.
    destruct (cbody_correct ls rels (body_rels ls) m cx1 s1 (Cl s1 Ex) (fun x Hx => proj2 (mem_iff x _) Hx)) as [Ce _].
    rewrite Hcb in Ce. cbn [fst snd] in Ce. rewrite <- rexec_resolve, Er in Ce. cbn [map] in Ce.
    assert (Hin : In (combine cx2 x1) (eval_body_ix rels (body_rels ls) (mk_index m []) [] ls (combine cx1 s1)))
      by (rewrite Ce; left; reflexivity).
    destruct (ebix_guard _ _ _ _ _ _ _ _ Hin Hl0) as [Eg [Ge Gk]].
    pose proof (Gk y v Hy (nob_spec ls y Hny)) as Ey. pose proof (Gk s vs Hs1 (nob_spec ls s Hns)) as Es.
    exists v. split; [exact Hv |]. split; intros Hb; [exact (Ht Hb Eg v vs Ey Es Ge) | exact (Hf' Hb Eg v vs Ey Es Ge)]. }
  destruct (Key f Hf) as [vf [Nf [Tf Ff]]]. destruct (Key g Hg) as [vg [Ng [Tg Fg]]].
  assert (Evg : vf = vg) by (destruct bk; [rewrite <- (Tf eq_refl), <- (Tg eq_refl); reflexivity | exact (pshow_inj _ _ _ (Ff eq_refl) (Fg eq_refl))]).
  apply (Hkf r [0] f g HK' Hfin Hgin). cbn [kproj map]. rewrite Nf, Ng, Evg. reflexivity.
Qed.

(** ** Guards that narrow a variable

    A guard [len(x) <= c] (a constant [c >= 0]) holds only of a string [x]
    of at most [c] characters: after it, [x]'s shape is [SL (c + 1)]. The
    program writes [c], and a [nat] is a machine integer in the extracted
    code: a guard with a [c] of [big_base] or more says nothing useful about
    a string and is ignored ([x] keeps the shape it had). *)
Definition glen (g : expr) : option (string * nat) :=
  match g with
  | EBin OLe (EUn OStrLen (EVar x)) (EConst (VInt z) _) => if (Z.leb 0 z && Z.ltb z big_base)%bool then Some (x, Z.to_nat z) else None
  | _ => None
  end.

Definition gshape (G : list (string * shape)) (x : string) (c : nat) :=
  map (fun p => if String.eqb (fst p) x then (fst p, SL (BC (S c))) else p) G.
Definition gref (G : list (string * shape)) (g : expr) : list (string * shape) :=
  match glen g with Some (x, c) => gshape G x c | None => G end.

Lemma lookup_gshape : forall G x c y,
  lookup (gshape G x c) y = option_map (fun s => if String.eqb y x then SL (BC (S c)) else s) (lookup G y).
Proof.
  induction G as [|[z q] G IH]; intros x c y; [reflexivity |].
  cbn [gshape map fst lookup]. destruct (String.eqb z x) eqn:Zx; cbn [lookup].
  - destruct (String.eqb y z) eqn:Yz; [| apply IH].
    apply String.eqb_eq in Yz. subst y. cbn [option_map]. rewrite Zx. reflexivity.
  - destruct (String.eqb y z) eqn:Yz; [| apply IH].
    apply String.eqb_eq in Yz. subst y. cbn [option_map]. rewrite Zx. reflexivity.
Qed.

Lemma gref_names : forall G g, map fst (gref G g) = map fst G.
Proof.
  intros G g. unfold gref. destruct (glen g) as [[x c]|]; [| reflexivity].
  unfold gshape. rewrite map_map. apply map_ext. intros [y s]. cbn [fst]. destruct (String.eqb y x); reflexivity.
Qed.

Lemma gref_envb : forall G E sg g, envb G E sg -> eval E g = Some (VBool true) -> envb (gref G g) E sg.
Proof.
  intros G E sg g HE Hg. unfold gref, glen.
  destruct g as [| | | o a b | | | | | | | | | | | ]; try exact HE.
  destruct o; try exact HE. destruct a as [| | u a' | | | | | | | | | | | | ]; try exact HE.
  destruct u; try exact HE. destruct a' as [x | | | | | | | | | | | | | | ]; try exact HE.
  destruct b as [| c t | | | | | | | | | | | | | ]; try exact HE. destruct c; try exact HE.
  destruct (Z.leb 0 z && Z.ltb z big_base)%bool eqn:Ez; [| exact HE]. apply andb_true_iff in Ez as [Ez _].
  intros y p Hy. rewrite lookup_gshape in Hy.
  destruct (lookup G y) as [q|] eqn:Ey; cbn [option_map] in Hy; [| discriminate].
  destruct (String.eqb y x) eqn:Eyx; [| injection Hy as <-; exact (HE y q Ey)].
  injection Hy as <-. apply String.eqb_eq in Eyx. subst y.
  cbn [eval] in Hg. destruct (lookup E x) as [v|] eqn:Ex; [| discriminate].
  exists v. split; [reflexivity |].
  destruct v; cbn in Hg; try discriminate. injection Hg as Hg. apply Z.leb_le in Hg. apply Z.leb_le in Ez.
  cbn [fits beval vsize]. lia.
Qed.

Lemma gref_fresh : forall n G g, gfresh n G -> gfresh n (gref G g).
Proof.
  intros n G g HG. unfold gref. destruct (glen g) as [[x c]|]; [| exact HG].
  intros y s H. unfold gshape in H. apply in_map_iff in H as [[z q] [E Hin]]. cbn [fst] in E.
  destruct (String.eqb z x); injection E as <- <-; [reflexivity | apply (HG z q Hin)].
Qed.

Section Bound.
  (** Bounds on the map's relations, as [bexp]s, and the program's widest
      fact [A], longest name [L], longest slot list [K], one map operation
      [MCc]; [n] is the first symbol the bounds do not use. *)
  Variable ct sz : rel -> bexp.
  Variable kz : rel -> list (list nat).
  Variable cols : rel -> nat -> shape.
  Variables A L K MCc n : nat.

  (** A stored first key: the relation's name and its first column. *)
  Definition FZ (r : rel) : bexp := BAdd (BC (7 + L)) (BAdd (flat (cols r 0)) (flat (cols r 1))).

  Definition EC (r : rel) : bexp :=
    BAdd (BC (2 * K + 12 + MCc)) (BMul (BC 4) (BMul (BAdd (ct r) (BC 1)) (BAdd (FZ r) (BC 6)))).

  Definition ROW (r : rel) : bexp :=
    BAdd (BC (3 + L)) (BMul (BC (A + 1)) (BAdd (BC (K + A + 2)) (sz r))).

  Fixpoint lbound (G : list (string * shape)) (ls : list literal) : option (bexp * bexp) :=
    match ls with
    | [] => Some (BC 1, BC 1)
    | LPos r ps :: ls' =>
        match lbound (pshapes cols r 0 ps ++ G) ls' with
        | Some (cb, sb) =>
            if keyed kz G r ps then
              (* every pattern of a key bound: at most one fact matches *)
              if fkey kz G r ps then
                (* and the first column a key: at most two candidates *)
                Some (BAdd (BC 1) (BAdd (EC r) (BAdd (BMul (BC 2) (ROW r)) (BAdd cb sb))), sb)
              else Some (BAdd (BC 1) (BAdd (EC r) (BAdd (BMul (ct r) (ROW r)) (BAdd cb sb))), sb)
            else if pinned kz G r ps ls' then
              (* pinned by a later guard: at most one matched fact has solutions *)
              Some (BAdd (BC 1) (BAdd (EC r) (BMul (ct r) (BAdd (ROW r) (BAdd cb sb)))), sb)
            else
              Some (BAdd (BC 1) (BAdd (EC r) (BMul (ct r) (BAdd (ROW r) (BAdd cb sb)))), BMul (ct r) sb)
        | None => None
        end
    | LNeg r ps :: ls' =>
        match lbound G ls' with
        | Some (cb, sb) =>
            if fkey kz G r ps then Some (BAdd (BC 1) (BAdd (EC r) (BAdd (BMul (BC 2) (ROW r)) cb)), sb)
            else Some (BAdd (BC 1) (BAdd (EC r) (BAdd (BMul (ct r) (ROW r)) cb)), sb)
        | None => None
        end
    | LBind x e :: ls' =>
        match ebound n G e with
        | Some (s, ce) =>
            match lbound ((x, s) :: G) ls' with
            | Some (cb, sb) => Some (BAdd (BC 1) (BAdd (BMul (BC K) ce) cb), sb)
            | None => None
            end
        | None => None
        end
    | LGuard e :: ls' =>
        match ebound n G e with
        | Some (_, ce) =>
            match lbound (gref G e) ls' with
            | Some (cb, sb) => Some (BAdd (BC 1) (BAdd (BMul (BC K) ce) cb), sb)
            | None => None
            end
        | None => None
        end
    | LIn x e :: ls' =>
        match ebound n G e with
        | Some (s, ce) =>
            match lbound ((x, each_shape s) :: G) ls' with
            | Some (cb, sb) =>
                Some (BAdd (BC 2) (BAdd (BMul (BC K) ce) (BMul (each_count s) (BAdd (BC 2) (BAdd cb sb)))),
                      BMul (each_count s) sb)
            | None => None
            end
        | None => None
        end
    end.

  (** What a body may add to the slot list, and how deeply its expressions
      bind. *)
  Fixpoint lvars (ls : list literal) : nat :=
    match ls with
    | [] => 0
    | LPos _ ps :: ls' => length (pat_vars ps) + lvars ls'
    | (LBind _ e | LIn _ e) :: ls' => 1 + bdepth e + lvars ls'
    | LGuard e :: ls' => bdepth e + lvars ls'
    | LNeg _ _ :: ls' => lvars ls'
    end.

  Variable sg : nat -> nat.

  (** The map's relations within the bounds. *)
  Definition mbd (KS : list value) (m : rmap) : Prop :=
    keys_in KS m /\ rm_wfs m /\ MC KS L <= MCc /\
    forall r, length (rm_get m (VStr r)) <= beval sg (ct r) /\
      forall f, In f (rm_get m (VStr r)) ->
        fst f = r /\ length (snd f) <= A /\ String.length r <= L /\
        vlsize (snd f) <= beval sg (sz r).

  Lemma ecands_c_le : forall KS m sv r k, mbd KS m -> cfits cols sg m -> In (VStr r) KS -> length sv <= K ->
    kval_c sv k <= 2 * K + 3 ->
    ecands_c (RMap.find (VStr r) m) sv r k <= beval sg (EC r).
  Proof.
    intros KS m sv r k [Hk [W [HM Hb]]] Hcf Hr Hkv Hkc.
    unfold ecands_c, EC, FZ. cbn [beval].
    destruct (Hb r) as [Hn Hf]. unfold rm_get in Hn, Hf.
    destruct (kval sv k) as [v|]; [| lia].
    set (V := 7 + L + (beval sg (flat (cols r 0)) + beval sg (flat (cols r 1)))).
    assert (C : first2_e_c (RMap.find (VStr r) m) r v (kval2 sv k) <= 6 + 4 * (beval sg (ct r) + 1) * (V + 3)).
    { apply first2_e_c_le; [intros fs ki E; exact (W _ _ _ E) |].
      intros fs x E. rewrite E in Hn, Hf. cbn [fst] in Hn, Hf. split; [exact Hn |].
      intros f Hin. destruct (Hf f Hin) as [Ef [HA [HL HZ]]]. rewrite <- Ef in HL.
      assert (Z : forall j v0, nth_error (snd f) j = Some v0 -> vsize v0 <= beval sg (flat (cols r j)))
        by (intros j v0 Hv0; apply fits_flat, (Hcf r f); [unfold rm_get; rewrite E; exact Hin | exact Hv0]).
      split.
      - pose proof (first_key_size0 f L _ HL (Z 0)). unfold V. lia.
      - pose proof (cols_key_size01 f L _ _ HL (Z 0) (Z 1)). unfold V. lia. }
    unfold V in C. nia.
  Qed.
  Lemma gfresh_pats : forall r ps G, gfresh n G -> bfresh n (sz r) = true ->
    gfresh n (map (fun x => (x, SL (sz r))) (pat_vars ps) ++ G).
  Proof.
    intros r ps G HG Hz x p Hin. apply in_app_or in Hin as [Hin | Hin]; [| eapply HG; eauto].
    apply in_map_iff in Hin as [y [Ey _]]. injection Ey as _ <-. exact Hz.
  Qed.

  Lemma envb_pats : forall r ps G E E1 vs, envb G E sg -> match_pats E ps vs = Some E1 ->
    (forall v, In v vs -> vsize v <= beval sg (sz r)) ->
    envb (map (fun x => (x, SL (sz r))) (pat_vars ps) ++ G) E1 sg.
  Proof.
    intros r ps G E E1 vs HE Hm Hv y p Hy. rewrite lookup_app, lookup_const in Hy.
    destruct (existsb (String.eqb y) (pat_vars ps)) eqn:Ey.
    - injection Hy as <-. destruct (match_pats_vars _ _ _ _ Hm y Ey) as [v [Hl Hin]].
      exists v. split; [exact Hl | cbn [fits]; apply Hv, Hin].
    - destruct (HE y p Hy) as [v [Hl Hf]]. exists v. split; [eapply match_pats_ext; eauto | exact Hf].
  Qed.

  Theorem rexec_c_le : forall ls KS rels cx sv m G cb sb,
    lbound G ls = Some (cb, sb) -> gfresh n G -> envb G (combine cx sv) sg -> length sv = length cx ->
    mbd KS m -> (forall r, NoDup (rm_get m (VStr r))) -> kfun kz m -> cfits cols sg m ->
    (forall r, In r (body_rels ls) -> In (VStr r) KS) -> (forall r, bfresh n (sz r) = true) ->
    (forall r k, sfresh n (cols r k) = true) ->
    1 + length cx + lvars ls <= K ->
    (forall x, In x (ix_rels (map fst G) ls) -> mem x rels = true) ->
    rexec_c (resolve_plan m (fst (cbody rels cx ls))) sv <= beval sg cb /\
    length (rexec (resolve_plan m (fst (cbody rels cx ls))) sv) <= beval sg sb.
  Proof.
    induction ls as [|l ls IH]; intros KS rels cx sv m G cb sb Hb HG HE Hl Hm Hnd Hkf Hcf HKS Hz Hcsf HK Hix.
    - cbn in Hb. injection Hb as <- <-. cbn. lia.
    - pose proof Hm as Hm0. destruct Hm0 as [Hk [W [HMC Hrel]]].
      destruct l as [r ps | r ps | x e | e | x e]; cbn [lbound lvars body_rels] in Hb, HK, HKS.
      + (* a positive atom *)
        destruct (lbound (pshapes cols r 0 ps ++ G) ls) as [[cb' sb']|] eqn:Hb'; [| discriminate].
        cbn [cbody].
        destruct (ccols cx ps) as [os cx1] eqn:Hc. destruct (cbody rels cx1 ls) as [p cx2] eqn:Hp.
        cbn [fst resolve_plan map rexec_c rexec]. fold (resolve_plan m p).
        pose proof (ccols_length ps cx) as Lc. rewrite Hc in Lc. cbn [snd] in Lc.
        destruct (Hrel r) as [Hn Hf].
        pose proof (ecands_c_le KS m sv r (ckey rels cx r ps) Hm Hcf (HKS r (or_introl eq_refl)) ltac:(lia)
                  ltac:(pose proof (kval_c_ckey rels cx r ps sv); lia)) as He.
        set (cs := ecands (RMap.find (VStr r) m) sv r (ckey rels cx r ps)) in *.
        assert (Lcs : length cs <= beval sg (ct r)) by (eapply Nat.le_trans; [apply ecands_length; exact W | exact Hn]).
        assert (Hcs : forall f, In f cs -> In f (rm_get m (VStr r))) by (intros f Hin; eapply ecands_sub; eauto).
        (* each candidate: only one that matches goes on *)
        assert (Hf1 : forall f, In f cs ->
          (2 + scmp_c (fst f) r +
           if String.eqb (fst f) r then
             exec_cols_c os sv (snd f) +
             match exec_cols os sv (snd f) with Some sv' => rexec_c (resolve_plan m p) sv' + length (rexec (resolve_plan m p) sv') | None => 0 end
           else 0) <= beval sg (ROW r) +
             (if String.eqb (fst f) r && match exec_cols os sv (snd f) with Some _ => true | None => false end
              then beval sg cb' + beval sg sb' else 0) /\
          length (if String.eqb (fst f) r then
                    match exec_cols os sv (snd f) with Some sv' => rexec (resolve_plan m p) sv' | None => [] end
                  else []) <=
             (if String.eqb (fst f) r && match exec_cols os sv (snd f) with Some _ => true | None => false end
              then beval sg sb' else 0)).
        { intros f Hin. destruct (Hf f (Hcs f Hin)) as [Ef [HA [HL HZ]]].
          assert (Sc : scmp_c (fst f) r <= 1 + L) by (unfold scmp_c; pose proof (Nat.le_min_r (String.length (fst f)) (String.length r)); lia).
          pose proof (exec_cols_c_le os (snd f) sv _ (vl_le _ _ HZ)) as Ec.
          assert (Ec' : exec_cols_c os sv (snd f) <= (A + 1) * (K + A + 2 + beval sg (sz r))) by
            (eapply Nat.le_trans; [exact Ec | apply Nat.mul_le_mono; lia]).
          unfold ROW. cbn [beval].
          destruct (String.eqb (fst f) r); cbn [andb]; [| split; [nia | cbn; lia]].
          destruct (ccols_correct ps cx sv (snd f) Hl) as [Cm Cl]. rewrite Hc in Cm, Cl. cbn [fst snd] in Cm, Cl.
          destruct (exec_cols os sv (snd f)) as [sv'|] eqn:Ex; [| split; [nia | cbn; lia]].
          specialize (Cl sv' eq_refl). cbn [option_map] in Cm.
          destruct (IH KS rels cx1 sv' m _ cb' sb' Hb' (gfresh_pshapes cols n r ps 0 G HG (Hcsf r))
                      (envb_pshapes cols sg r ps G _ _ _ HE Cm (Hcf r f (Hcs f Hin))) Cl Hm Hnd Hkf Hcf (fun r' Hr' => HKS r' (or_intror Hr')) Hz Hcsf ltac:(lia)
                      ltac:(intros y Hy; apply Hix; cbn [ix_rels]; apply in_or_app; right; rewrite map_app, pshapes_dom in Hy; exact Hy))
            as [I1 I2].
          rewrite Hp in I1, I2. cbn [fst] in I1, I2. split; nia. }
        assert (L2 : fkey kz G r ps = true -> length cs <= 2).
        { intros Hfk. destruct ps as [|p0 ps']; [discriminate |].
          assert (Hm' : mem r rels = true) by (apply Hix; cbn [ix_rels]; rewrite (fkey_ix _ _ _ _ Hfk); left; reflexivity).
          assert (Hv : exists v, kval sv (ckey rels cx r (p0 :: ps')) = Some v).
          { rewrite ckey_correct by exact Hl. rewrite Hm'. unfold fkey in Hfk. apply andb_true_iff in Hfk as [Hb0 _].
            destruct p0 as [y | | c]; cbn [bpat bound_val] in *; [| discriminate | eauto].
            destruct (lookup G y) as [t|] eqn:Ey; [| discriminate]. destruct (HE y t Ey) as [v [Lv _]]. eauto. }
          destruct Hv as [v Hv].
          exact (cands_le2 kz m sv r _ v W (Hnd r) Hkf (fkey_in _ _ _ _ Hfk) (fun f H0 => proj1 (Hf f H0)) Hv). }
        destruct (keyed kz G r ps) eqn:Hfb; [destruct (fkey kz G r ps) eqn:Hfk | destruct (pinned kz G r ps ls) eqn:Hpn]; injection Hb as <- <-.
        * (* the first column a key: at most two candidates, the matches one fact *)
          set (q := fun f : fact => String.eqb (fst f) r && match exec_cols os sv (snd f) with Some _ => true | None => false end).
          assert (Q1 : length (filter q cs) <= 1).
          { apply filter_le1; [apply ecands_nodup; [exact W | apply Hnd] |].
            intros [fr fvs] [gr gvs] Hfi Hgi Qf Qg. unfold q in Qf, Qg. cbn [fst snd] in *.
            apply andb_true_iff in Qf as [Ef Xf]. apply andb_true_iff in Qg as [Eg Xg].
            apply String.eqb_eq in Ef, Eg. subst fr gr.
            destruct (ccols_correct ps cx sv fvs Hl) as [Cf _]. destruct (ccols_correct ps cx sv gvs Hl) as [Cg _].
            rewrite Hc in Cf, Cg. cbn [fst] in Cf, Cg.
            destruct (exec_cols os sv fvs) as [s1|]; [| discriminate]. destruct (exec_cols os sv gvs) as [s2|]; [| discriminate].
            cbn [option_map] in Cf, Cg.
            exact (keyed_unique kz G _ sg m r ps (r, fvs) (r, gvs) _ _ Hfb HE Hkf (Hcs _ Hfi) (Hcs _ Hgi) eq_refl eq_refl Cf Cg). }
          specialize (L2 eq_refl).
          split.
          -- assert (Hs : list_sum (map (fun f => 2 + scmp_c (fst f) r +
                      if String.eqb (fst f) r then
                        exec_cols_c os sv (snd f) +
                        match exec_cols os sv (snd f) with Some sv' => rexec_c (resolve_plan m p) sv' + length (rexec (resolve_plan m p) sv') | None => 0 end
                      else 0) cs) <= length cs * beval sg (ROW r) + (beval sg cb' + beval sg sb'))
               by (apply (sum_le1 q); [exact Q1 | intros f Hin; apply (Hf1 f Hin)]).
             assert (length cs * beval sg (ROW r) <= 2 * beval sg (ROW r)) by (apply Nat.mul_le_mono_r; exact L2).
             cbn [beval]. lia.
          -- rewrite flat_map_concat_map, length_concat, map_map.
             assert (Hs : list_sum (map (fun f => length (if String.eqb (fst f) r then
                      match exec_cols os sv (snd f) with Some sv' => rexec (resolve_plan m p) sv' | None => [] end
                    else [])) cs) <= length cs * 0 + beval sg sb')
               by (apply (sum_le1 q); [exact Q1 | intros f Hin; apply (Hf1 f Hin)]).
             lia.
        * (* every pattern is bound: the candidates that match are one fact *)
          set (q := fun f : fact => String.eqb (fst f) r && match exec_cols os sv (snd f) with Some _ => true | None => false end).
          assert (Q1 : length (filter q cs) <= 1).
          { apply filter_le1; [apply ecands_nodup; [exact W | apply Hnd] |].
            intros [fr fvs] [gr gvs] Hfi Hgi Qf Qg. unfold q in Qf, Qg. cbn [fst snd] in *.
            apply andb_true_iff in Qf as [Ef Xf]. apply andb_true_iff in Qg as [Eg Xg].
            apply String.eqb_eq in Ef, Eg. subst fr gr.
            destruct (ccols_correct ps cx sv fvs Hl) as [Cf _]. destruct (ccols_correct ps cx sv gvs Hl) as [Cg _].
            rewrite Hc in Cf, Cg. cbn [fst] in Cf, Cg.
            destruct (exec_cols os sv fvs) as [s1|]; [| discriminate]. destruct (exec_cols os sv gvs) as [s2|]; [| discriminate].
            cbn [option_map] in Cf, Cg.
            exact (keyed_unique kz G _ sg m r ps (r, fvs) (r, gvs) _ _ Hfb HE Hkf (Hcs _ Hfi) (Hcs _ Hgi) eq_refl eq_refl Cf Cg). }
          split.
          -- assert (Hs : list_sum (map (fun f => 2 + scmp_c (fst f) r +
                      if String.eqb (fst f) r then
                        exec_cols_c os sv (snd f) +
                        match exec_cols os sv (snd f) with Some sv' => rexec_c (resolve_plan m p) sv' + length (rexec (resolve_plan m p) sv') | None => 0 end
                      else 0) cs) <= length cs * beval sg (ROW r) + (beval sg cb' + beval sg sb'))
               by (apply (sum_le1 q); [exact Q1 | intros f Hin; apply (Hf1 f Hin)]).
             assert (length cs * beval sg (ROW r) <= beval sg (ct r) * beval sg (ROW r)) by (apply Nat.mul_le_mono_r; exact Lcs).
             cbn [beval]. lia.
          -- rewrite flat_map_concat_map, length_concat, map_map.
             assert (Hs : list_sum (map (fun f => length (if String.eqb (fst f) r then
                      match exec_cols os sv (snd f) with Some sv' => rexec (resolve_plan m p) sv' | None => [] end
                    else [])) cs) <= length cs * 0 + beval sg sb')
               by (apply (sum_le1 q); [exact Q1 | intros f Hin; apply (Hf1 f Hin)]).
             lia.
        * split.
          -- assert (Hs : list_sum (map (fun f => 2 + scmp_c (fst f) r +
                      if String.eqb (fst f) r then
                        exec_cols_c os sv (snd f) +
                        match exec_cols os sv (snd f) with Some sv' => rexec_c (resolve_plan m p) sv' + length (rexec (resolve_plan m p) sv') | None => 0 end
                      else 0) cs) <= length cs * (beval sg (ROW r) + beval sg cb' + beval sg sb')).
             { apply list_sum_mul_le. intros f Hin. destruct (Hf1 f Hin) as [H1 _]. eapply Nat.le_trans; [exact H1 |].
               match goal with |- context [if ?b then _ else _] => destruct b end; lia. }
             assert (length cs * (beval sg (ROW r) + beval sg cb' + beval sg sb') <=
                     beval sg (ct r) * (beval sg (ROW r) + beval sg cb' + beval sg sb')) by (apply Nat.mul_le_mono_r; exact Lcs).
             cbn [beval]. lia.
          -- (* a pinned literal: only one candidate has solutions *)
             set (c := fun f : fact => length (if String.eqb (fst f) r then
                      match exec_cols os sv (snd f) with Some sv' => rexec (resolve_plan m p) sv' | None => [] end
                    else [])).
             set (q := fun f : fact => negb (Nat.eqb (c f) 0)).
             assert (Hq : forall f, q f = true -> exists s1 x1 l1, exec_cols os sv (snd f) = Some s1 /\ rexec (resolve_plan m p) s1 = x1 :: l1).
             { intros f Qf. unfold q, c in Qf. apply negb_true_iff, Nat.eqb_neq in Qf.
               cbv beta in Qf. match type of Qf with context [String.eqb ?a ?b] => destruct (String.eqb a b) end; [| cbn in Qf; lia].
               match type of Qf with context [exec_cols ?o ?w ?v] => destruct (exec_cols o w v) as [s1|] eqn:Ex end; [| cbn in Qf; lia].
               destruct (rexec (resolve_plan m p) s1) as [|x1 l1] eqn:Er; [cbn in Qf; lia |]. exists s1, x1, l1. split; [first [exact Ex | reflexivity] | first [exact Er | reflexivity]]. }
             assert (Q1 : length (filter q cs) <= 1).
             { apply filter_le1; [apply ecands_nodup; [exact W | apply Hnd] |].
               intros f g Hfi Hgi Qf Qg.
               exact (pin_unique kz G r ps ls rels cx sv sg m os cx1 p cx2 f g Hpn HE Hl Hkf Hc Hp (Hcs _ Hfi) (Hcs _ Hgi) (Hq f Qf) (Hq g Qg)). }
             rewrite flat_map_concat_map, length_concat, map_map. fold c.
             assert (Hs : list_sum (map c cs) <= length cs * 0 + beval sg sb').
             { apply (sum_le1 q); [exact Q1 |]. intros f Hin. destruct (Hf1 f Hin) as [_ H2].
               destruct (q f) eqn:Qf.
               - eapply Nat.le_trans; [exact H2 |]. match goal with |- context [if ?b then _ else _] => destruct b end; lia.
               - unfold q in Qf. apply negb_false_iff, Nat.eqb_eq in Qf. lia. }
             eapply Nat.le_trans; [exact Hs |]. cbn [beval]. lia.
        * split.
          -- assert (Hs : list_sum (map (fun f => 2 + scmp_c (fst f) r +
                      if String.eqb (fst f) r then
                        exec_cols_c os sv (snd f) +
                        match exec_cols os sv (snd f) with Some sv' => rexec_c (resolve_plan m p) sv' + length (rexec (resolve_plan m p) sv') | None => 0 end
                      else 0) cs) <= length cs * (beval sg (ROW r) + beval sg cb' + beval sg sb')).
             { apply list_sum_mul_le. intros f Hin. destruct (Hf1 f Hin) as [H1 _]. eapply Nat.le_trans; [exact H1 |].
               match goal with |- context [if ?b then _ else _] => destruct b end; lia. }
             assert (length cs * (beval sg (ROW r) + beval sg cb' + beval sg sb') <=
                     beval sg (ct r) * (beval sg (ROW r) + beval sg cb' + beval sg sb')) by (apply Nat.mul_le_mono_r; exact Lcs).
             cbn [beval]. lia.
          -- assert (Hs : length (flat_map (fun f => if String.eqb (fst f) r then
                      match exec_cols os sv (snd f) with Some sv' => rexec (resolve_plan m p) sv' | None => [] end
                    else []) cs) <= length cs * beval sg sb').
             { apply length_flat_map_le. intros f Hin. destruct (Hf1 f Hin) as [_ H2]. eapply Nat.le_trans; [exact H2 |].
               match goal with |- context [if ?b then _ else _] => destruct b end; lia. }
             assert (length cs * beval sg sb' <= beval sg (ct r) * beval sg sb') by (apply Nat.mul_le_mono_r; exact Lcs).
             cbn [beval]. lia.
      + (* a negated atom *)
        destruct (lbound G ls) as [[cb' sb']|] eqn:Hb'; [| discriminate].
        cbn [cbody].
        destruct (cbody rels cx ls) as [p cx2] eqn:Hp.
        cbn [fst resolve_plan map rexec_c rexec]. fold (resolve_plan m p).
        destruct (Hrel r) as [Hn Hf].
        pose proof (ecands_c_le KS m sv r (ckey rels cx r ps) Hm Hcf (HKS r (or_introl eq_refl)) ltac:(lia)
                  ltac:(pose proof (kval_c_ckey rels cx r ps sv); lia)) as He.
        set (cs := ecands (RMap.find (VStr r) m) sv r (ckey rels cx r ps)) in *.
        assert (Lcs : length cs <= beval sg (ct r)) by (eapply Nat.le_trans; [apply ecands_length; exact W | exact Hn]).
        assert (Hcs : forall f, In f cs -> In f (rm_get m (VStr r))) by (intros f Hin; eapply ecands_sub; eauto).
        destruct (IH KS rels cx sv m G cb' sb' Hb' HG HE Hl Hm Hnd Hkf Hcf (fun r' Hr' => HKS r' (or_intror Hr')) Hz Hcsf ltac:(lia)
                    ltac:(intros y Hy; apply Hix; cbn [ix_rels]; apply in_or_app; right; exact Hy))
          as [I1 I2]. rewrite Hp in I1, I2. cbn [fst] in I1, I2.
        assert (L2 : fkey kz G r ps = true -> length cs <= 2).
        { intros Hfk. destruct ps as [|p0 ps']; [discriminate |].
          assert (Hm' : mem r rels = true) by (apply Hix; cbn [ix_rels]; rewrite (fkey_ix _ _ _ _ Hfk); left; reflexivity).
          assert (Hv : exists v, kval sv (ckey rels cx r (p0 :: ps')) = Some v).
          { rewrite ckey_correct by exact Hl. rewrite Hm'. unfold fkey in Hfk. apply andb_true_iff in Hfk as [Hb0 _].
            destruct p0 as [y | | c]; cbn [bpat bound_val] in *; [| discriminate | eauto].
            destruct (lookup G y) as [t|] eqn:Ey; [| discriminate]. destruct (HE y t Ey) as [v [Lv _]]. eauto. }
          destruct Hv as [v Hv].
          exact (cands_le2 kz m sv r _ v W (Hnd r) Hkf (fkey_in _ _ _ _ Hfk) (fun f H0 => proj1 (Hf f H0)) Hv). }
        assert (Hs : list_sum (map (fun f => 2 + scmp_c (fst f) r + exec_cols_c (fst (ccols cx ps)) sv (snd f)) cs) <=
                     length cs * beval sg (ROW r)).
        { apply list_sum_mul_le. intros [fr fvs] Hin. destruct (Hf (fr, fvs) (Hcs _ Hin)) as [Ef [HA [HL HZ]]].
          cbn [fst snd] in *.
          assert (Sc : scmp_c fr r <= 1 + L) by (unfold scmp_c; pose proof (Nat.le_min_r (String.length fr) (String.length r)); lia).
          pose proof (exec_cols_c_le (fst (ccols cx ps)) fvs sv _ (vl_le _ _ HZ)) as Ec.
          assert (exec_cols_c (fst (ccols cx ps)) sv fvs <= (A + 1) * (K + A + 2 + beval sg (sz r))) by
            (eapply Nat.le_trans; [exact Ec | apply Nat.mul_le_mono; lia]).
          unfold ROW. cbn [beval]. lia. }
        destruct (fkey kz G r ps) eqn:Hfk; injection Hb as <- <-.
        * specialize (L2 eq_refl).
          assert (length cs * beval sg (ROW r) <= 2 * beval sg (ROW r)) by (apply Nat.mul_le_mono_r; exact L2).
          cbn [beval]. destruct (existsb (matches_c r (fst (ccols cx ps)) sv) cs); cbn [length]; split; lia.
        * assert (length cs * beval sg (ROW r) <= beval sg (ct r) * beval sg (ROW r)) by (apply Nat.mul_le_mono_r; exact Lcs).
          cbn [beval]. destruct (existsb (matches_c r (fst (ccols cx ps)) sv) cs); cbn [length]; split; lia.
      + (* x = e *)
        destruct (ebound n G e) as [[s ce]|] eqn:He; [| discriminate].
        destruct (lbound ((x, s) :: G) ls) as [[cb' sb']|] eqn:Hb'; [| discriminate].
        injection Hb as <- <-. cbn [cbody].
        destruct (cbody rels (x :: cx) ls) as [p cx2] eqn:Hp.
        cbn [fst resolve_plan map rexec_c rexec]. fold (resolve_plan m p).
        destruct (ecost_ebound e n G s ce (combine cx sv) sg He HG HE) as [Ce Se].
        pose proof (ccost_cexp e cx sv K Hl ltac:(lia)) as Cc.
        rewrite cexp_correct by exact Hl.
        destruct (eval (combine cx sv) e) as [v|] eqn:Ev.
        * destruct (IH KS rels (x :: cx) (v :: sv) m ((x, s) :: G) cb' sb' Hb'
                      (gfresh_cons n G x s HG (proj1 (ebound_fresh e n G s ce He HG)))
                      (envb_cons G (combine cx sv) sg x s v HE (Se v eq_refl)) ltac:(cbn; lia) Hm Hnd Hkf Hcf
                      (fun r' Hr' => HKS r' Hr') Hz Hcsf ltac:(cbn [length]; lia)
                      ltac:(intros y Hy; apply Hix; cbn [ix_rels map fst]; exact Hy)) as [I1 I2].
          rewrite Hp in I1, I2. cbn [fst] in I1, I2.
          assert (K * ecost (combine cx sv) e <= K * beval sg ce) by (apply Nat.mul_le_mono_l; exact Ce).
          cbn [beval]. split; lia.
        * assert (K * ecost (combine cx sv) e <= K * beval sg ce) by (apply Nat.mul_le_mono_l; exact Ce).
          cbn [beval length]. split; lia.
      + (* guard e *)
        destruct (ebound n G e) as [[s ce]|] eqn:He; [| discriminate].
        destruct (lbound (gref G e) ls) as [[cb' sb']|] eqn:Hb'; [| discriminate].
        injection Hb as <- <-. cbn [cbody].
        destruct (cbody rels cx ls) as [p cx2] eqn:Hp.
        cbn [fst resolve_plan map rexec_c rexec]. fold (resolve_plan m p).
        destruct (ecost_ebound e n G s ce (combine cx sv) sg He HG HE) as [Ce _].
        pose proof (ccost_cexp e cx sv K Hl ltac:(lia)) as Cc.
        assert (K * ecost (combine cx sv) e <= K * beval sg ce) by (apply Nat.mul_le_mono_l; exact Ce).
        rewrite cexp_correct by exact Hl.
        destruct (eval (combine cx sv) e) as [[| [|] | | | | | | |]|] eqn:Ev; cbn [beval length]; try (split; lia).
        destruct (IH KS rels cx sv m (gref G e) cb' sb' Hb' (gref_fresh n G e HG) (gref_envb G _ sg e HE Ev) Hl Hm Hnd Hkf Hcf (fun r' Hr' => HKS r' Hr') Hz Hcsf ltac:(lia)
                    ltac:(intros y Hy; apply Hix; rewrite gref_names in Hy; cbn [ix_rels]; exact Hy)) as [I1 I2].
        rewrite Hp in I1, I2. cbn [fst] in I1, I2.
        split; lia.
      + (* x in e *)
        destruct (ebound n G e) as [[s ce]|] eqn:He; [| discriminate].
        destruct (lbound ((x, each_shape s) :: G) ls) as [[cb' sb']|] eqn:Hb'; [| discriminate].
        injection Hb as <- <-. cbn [cbody].
        destruct (cbody rels (x :: cx) ls) as [p cx2] eqn:Hp.
        cbn [fst resolve_plan map rexec_c rexec]. fold (resolve_plan m p).
        destruct (ecost_ebound e n G s ce (combine cx sv) sg He HG HE) as [Ce Se].
        pose proof (ccost_cexp e cx sv K Hl ltac:(lia)) as Cc.
        assert (KC : K * ecost (combine cx sv) e <= K * beval sg ce) by (apply Nat.mul_le_mono_l; exact Ce).
        rewrite cexp_correct by exact Hl.
        destruct (eval (combine cx sv) e) as [lv|] eqn:Ev; [| cbn [beval length]; split; lia].
        destruct (each_fits s lv sg (Se lv eq_refl)) as [Fl Fel].
        assert (Hel : forall v, In v (elems lv) ->
          1 + rexec_c (resolve_plan m p) (v :: sv) + length (rexec (resolve_plan m p) (v :: sv)) <= 1 + beval sg cb' + beval sg sb' /\
          length (rexec (resolve_plan m p) (v :: sv)) <= beval sg sb').
        { intros v Hin. pose proof (elems_size lv v Hin) as Sv.
          destruct (IH KS rels (x :: cx) (v :: sv) m ((x, each_shape s) :: G) cb' sb' Hb'
                      (gfresh_cons n G x (each_shape s) HG (each_shape_fresh s n (proj1 (ebound_fresh e n G s ce He HG))))
                      (envb_cons G (combine cx sv) sg x (each_shape s) v HE ltac:(apply (proj2 (each_fits s lv sg (Se lv eq_refl))); assumption)) ltac:(cbn; lia) Hm Hnd Hkf Hcf
                      (fun r' Hr' => HKS r' Hr') Hz Hcsf ltac:(cbn [length]; lia)
                      ltac:(intros y Hy; apply Hix; cbn [ix_rels map fst]; exact Hy)) as [I1 I2].
          rewrite Hp in I1, I2. cbn [fst] in I1, I2. split; lia. }
        assert (S1 : list_sum (map (fun v => 1 + rexec_c (resolve_plan m p) (v :: sv) + length (rexec (resolve_plan m p) (v :: sv))) (elems lv))
                     <= length (elems lv) * (1 + beval sg cb' + beval sg sb')) by (apply list_sum_mul_le; intros v Hin; apply Hel, Hin).
        assert (S2 : length (flat_map (fun v => rexec (resolve_plan m p) (v :: sv)) (elems lv)) <= length (elems lv) * beval sg sb')
          by (apply length_flat_map_le; intros v Hin; apply Hel, Hin).
        assert (length (elems lv) * (1 + beval sg cb' + beval sg sb') <= beval sg (each_count s) * (1 + beval sg cb' + beval sg sb'))
          by (apply Nat.mul_le_mono_r; lia).
        assert (length (elems lv) * beval sg sb' <= beval sg (each_count s) * beval sg sb') by (apply Nat.mul_le_mono_r; lia).
        cbn [beval]. split; nia.
  Qed.
  (** The shapes of the slots at the body's end. *)
  Fixpoint lgamma (G : list (string * shape)) (ls : list literal) : option (list (string * shape)) :=
    match ls with
    | [] => Some G
    | LPos r ps :: ls' => lgamma (pshapes cols r 0 ps ++ G) ls'
    | LNeg _ _ :: ls' => lgamma G ls'
    | LGuard g :: ls' => lgamma (gref G g) ls'
    | LBind x e :: ls' => match ebound n G e with Some (s, _) => lgamma ((x, s) :: G) ls' | None => None end
    | LIn x e :: ls' => match ebound n G e with Some (s, _) => lgamma ((x, each_shape s) :: G) ls' | None => None end
    end.

  Theorem rexec_env : forall ls KS rels cx sv m G Gf sv',
    lgamma G ls = Some Gf -> gfresh n G -> envb G (combine cx sv) sg -> length sv = length cx ->
    mbd KS m -> cfits cols sg m -> (forall r k, sfresh n (cols r k) = true) ->
    In sv' (rexec (resolve_plan m (fst (cbody rels cx ls))) sv) ->
    envb Gf (combine (snd (cbody rels cx ls)) sv') sg /\ length sv' = length (snd (cbody rels cx ls)) /\ gfresh n Gf.
  Proof.
    induction ls as [|l ls IH]; intros KS rels cx sv m G Gf sv' Hg HG HE Hl Hm Hcf Hcsf Hin.
    - cbn in Hg. injection Hg as <-. cbn in Hin. destruct Hin as [<- | []]. cbn. auto.
    - pose proof Hm as Hm0. destruct Hm0 as [Hk [W [HMC Hrel]]].
      destruct l as [r ps | r ps | x e | e | x e]; cbn [lgamma] in Hg; cbn [cbody] in *.
      + destruct (ccols cx ps) as [os cx1] eqn:Hc. destruct (cbody rels cx1 ls) as [p cx2] eqn:Hp.
        cbn [fst snd resolve_plan map rexec] in *. fold (resolve_plan m p) in Hin.
        apply in_flat_map in Hin as [f [Hf Hin]].
        destruct (String.eqb (fst f) r); [| contradiction].
        pose proof (Hcf r f (ecands_sub m sv r _ f W Hf)) as HZ.
        destruct (ccols_correct ps cx sv (snd f) Hl) as [Cm Cl]. rewrite Hc in Cm, Cl. cbn [fst snd] in Cm, Cl.
        destruct (exec_cols os sv (snd f)) as [s1|] eqn:Ex; [| contradiction].
        specialize (Cl s1 eq_refl). cbn [option_map] in Cm.
        pose proof (IH KS rels cx1 s1 m _ Gf sv' Hg (gfresh_pshapes cols n r ps 0 G HG (Hcsf r)) (envb_pshapes cols sg r ps G _ _ _ HE Cm HZ) Cl Hm Hcf Hcsf)
          as HI. rewrite Hp in HI. apply HI, Hin.
      + destruct (cbody rels cx ls) as [p cx2] eqn:Hp.
        cbn [fst snd resolve_plan map rexec] in *. fold (resolve_plan m p) in Hin.
        destruct (existsb _ _); [contradiction |].
        pose proof (IH KS rels cx sv m G Gf sv' Hg HG HE Hl Hm Hcf Hcsf) as HI. rewrite Hp in HI. apply HI, Hin.
      + destruct (ebound n G e) as [[s ce]|] eqn:He; [| discriminate].
        destruct (cbody rels (x :: cx) ls) as [p cx2] eqn:Hp.
        cbn [fst snd resolve_plan map rexec] in *. fold (resolve_plan m p) in Hin.
        rewrite cexp_correct in Hin by exact Hl.
        destruct (ecost_ebound e n G s ce (combine cx sv) sg He HG HE) as [_ Se].
        destruct (eval (combine cx sv) e) as [v|] eqn:Ev; [| contradiction].
        pose proof (IH KS rels (x :: cx) (v :: sv) m ((x, s) :: G) Gf sv' Hg
                      (gfresh_cons n G x s HG (proj1 (ebound_fresh e n G s ce He HG)))
                      (envb_cons G (combine cx sv) sg x s v HE (Se v eq_refl)) ltac:(cbn; lia) Hm Hcf Hcsf) as HI.
        rewrite Hp in HI. apply HI, Hin.
      + destruct (cbody rels cx ls) as [p cx2] eqn:Hp.
        cbn [fst snd resolve_plan map rexec] in *. fold (resolve_plan m p) in Hin.
        destruct (ceval sv (cexp cx e)) as [[| [|] | | | | | | |]|] eqn:Ec; try contradiction.
        rewrite cexp_correct in Ec by exact Hl.
        pose proof (IH KS rels cx sv m (gref G e) Gf sv' Hg (gref_fresh n G e HG) (gref_envb G _ sg e HE Ec) Hl Hm Hcf Hcsf) as HI.
        rewrite Hp in HI. apply HI, Hin.
      + destruct (ebound n G e) as [[s ce]|] eqn:He; [| discriminate].
        destruct (cbody rels (x :: cx) ls) as [p cx2] eqn:Hp.
        cbn [fst snd resolve_plan map rexec] in *. fold (resolve_plan m p) in Hin.
        rewrite cexp_correct in Hin by exact Hl.
        destruct (ecost_ebound e n G s ce (combine cx sv) sg He HG HE) as [_ Se].
        destruct (eval (combine cx sv) e) as [lv|] eqn:Ev; [| contradiction].
        apply in_flat_map in Hin as [v [Hv Hin]].
        destruct (each_fits s lv sg (Se lv eq_refl)) as [Fl Fel]. pose proof (elems_size lv v Hv).
        pose proof (IH KS rels (x :: cx) (v :: sv) m ((x, each_shape s) :: G) Gf sv' Hg
                      (gfresh_cons n G x (each_shape s) HG (each_shape_fresh s n (proj1 (ebound_fresh e n G s ce He HG))))
                      (envb_cons G (combine cx sv) sg x (each_shape s) v HE ltac:(apply (proj2 (each_fits s lv sg (Se lv eq_refl))); assumption)) ltac:(cbn; lia) Hm Hcf Hcsf) as HI.
        rewrite Hp in HI. apply HI, Hin.
  Qed.
End Bound.
