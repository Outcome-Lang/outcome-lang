(** * CostAgg: what grouping an aggregate's solutions costs

    [apply_agg_ps] (the head of an aggregating rule) checks whether every
    pair has one key; if so it sorts the values once ([canon]); otherwise it
    sorts the pairs by key ([ksort], a bottom-up merge sort whose passes
    halve the number of runs), cuts them into groups ([runs]) and sorts each
    group's values. With [n] pairs, keys of size at most [KZ] and values of
    size at most [VZ], that is at most
    [20 * (KZ + VZ + 2) * logk n * (n + 1)] ([apply_agg_c_le]). *)

From Stdlib Require Import String List Arith Lia Sorting.Sorted Permutation Orders.
From OC Require Import Types Order Expr Rules Safety Bound CostSort CostBase CostRmap.
Import ListNotations.
Set Default Timeout 120.

Notation kv := (list value * value)%type.

(** Comparing two keys. *)
Definition kc (a b : kv) : nat := vals_c (fst a) (fst b).

(** Every key is at most [KZ] ([vlsize]), every value at most [VZ]. *)
Definition kvbd (KZ VZ : nat) (ps : list kv) : Prop := forall p, In p ps -> vlsize (fst p) <= KZ /\ vsize (snd p) <= VZ.

Lemma kc_le : forall a b KZ, vlsize (fst a) <= KZ -> kc a b <= KZ.
Proof. intros a b KZ H. unfold kc. pose proof (vals_c_le (fst a) (fst b)). lia. Qed.

(** ** The merge sort of pairs *)

Fixpoint kmerge_c (l1 l2 : list kv) : nat :=
  let fix aux (l2 : list kv) : nat :=
    match l1, l2 with
    | [], _ => 1
    | _, [] => 1
    | a :: l1', b :: l2' => 1 + kc a b + if KeyOrder.leb a b then kmerge_c l1' l2 else aux l2'
    end
  in aux l2.

Lemma kmerge_c_cons : forall a l1 b l2, kmerge_c (a :: l1) (b :: l2) =
  1 + kc a b + if KeyOrder.leb a b then kmerge_c l1 (b :: l2) else kmerge_c (a :: l1) l2.
Proof. reflexivity. Qed.

Lemma kmerge_c_le : forall KZ VZ l1 l2, kvbd KZ VZ l1 -> kvbd KZ VZ l2 ->
  kmerge_c l1 l2 <= (length l1 + length l2 + 1) * (KZ + 1).
Proof.
  intros KZ VZ. induction l1 as [|a l1 IH1]; intros l2 H1 H2; [destruct l2; cbn; lia |].
  induction l2 as [|b l2 IH2]; [cbn; lia |]. rewrite kmerge_c_cons.
  pose proof (kc_le a b KZ (proj1 (H1 a (or_introl eq_refl)))).
  destruct (KeyOrder.leb a b).
  - pose proof (IH1 (b :: l2) (fun p Hp => H1 p (or_intror Hp)) H2). cbn [length] in *. nia.
  - pose proof (IH2 (fun p Hp => H2 p (or_intror Hp))). cbn [length] in *. nia.
Qed.

Fixpoint kpairs_c (ls : list (list kv)) : nat :=
  match ls with a :: b :: rest => 1 + kmerge_c a b + kpairs_c rest | _ => 1 end.

Fixpoint kall_c (fuel : nat) (ls : list (list kv)) : nat :=
  1 + match ls with
      | [] => 0
      | [_] => 0
      | _ => match fuel with O => length (concat ls) + length ls | S f => kpairs_c ls + kall_c f (kpairs ls) end
      end.

Definition ksort_c (l : list kv) : nat := length l + kall_c (length l) (map (fun x => [x]) l).

Definition kvbds (KZ VZ : nat) (ls : list (list kv)) : Prop := forall l, In l ls -> kvbd KZ VZ l.

Lemma kvbds_concat : forall KZ VZ ls, kvbds KZ VZ ls -> kvbd KZ VZ (concat ls).
Proof.
  intros KZ VZ ls H p Hp. apply in_concat in Hp as [l [Hl Hp]]. exact (H l Hl p Hp).
Qed.

Lemma kpairs_c_le : forall KZ VZ ls, kvbds KZ VZ ls ->
  kpairs_c ls <= (length (concat ls) + length ls + 1) * (KZ + 1).
Proof.
  intros KZ VZ. fix IH 1. intros [|a [|b rest]] H; [cbn; lia | cbn; lia |].
  cbn [kpairs_c concat length]. rewrite !length_app.
  pose proof (kmerge_c_le KZ VZ a b (H a (or_introl eq_refl)) (H b (or_intror (or_introl eq_refl)))).
  pose proof (IH rest (fun l Hl => H l (or_intror (or_intror Hl)))). nia.
Qed.

Lemma kpairs_half : forall ls, 2 * length (kpairs ls) <= length ls + 1.
Proof.
  fix IH 1. intros [|a [|b rest]]; [cbn; lia | cbn; lia |].
  cbn [kpairs length]. pose proof (IH rest). lia.
Qed.

Lemma kpairs_kvbds : forall KZ VZ ls, kvbds KZ VZ ls -> kvbds KZ VZ (kpairs ls).
Proof.
  intros KZ VZ. fix IH 1. intros [|a [|b rest]] H; [exact H | exact H |].
  intros l [<- | Hl].
  - intros p Hp. apply (Permutation_in _ (kmerge_perm a b)) in Hp. apply in_app_or in Hp as [Hp | Hp];
      [exact (H a (or_introl eq_refl) p Hp) | exact (H b (or_intror (or_introl eq_refl)) p Hp)].
  - exact (IH rest (fun l0 Hl0 => H l0 (or_intror (or_intror Hl0))) l Hl).
Qed.

Lemma concat_kpairs_length : forall ls, length (concat (kpairs ls)) = length (concat ls).
Proof. intros ls. apply Permutation_length, kpairs_perm. Qed.

Lemma kall_c_le : forall KZ VZ fuel ls k, kvbds KZ VZ ls -> length ls <= 2 ^ k ->
  kall_c fuel ls <= (k + 1) * ((length (concat ls) + length ls + 1) * (KZ + 1) + 1) + 1.
Proof.
  intros KZ VZ. induction fuel as [|f IH]; intros ls k H Hk; destruct ls as [|a [|b rest]]; cbn [kall_c]; try lia.
  all: try (set (X := length (concat (a :: b :: rest)) + length (a :: b :: rest) + 1);
             assert (E1 : X <= X * (KZ + 1)) by nia;
             assert (E2 : X * (KZ + 1) + 1 <= (k + 1) * (X * (KZ + 1) + 1)) by nia;
             unfold X in *; lia).
  - set (ls := a :: b :: rest) in *.
    assert (L2 : 2 <= length ls) by (unfold ls; cbn; lia).
    assert (Hk1 : 1 <= k) by (destruct k; [cbn in Hk; lia | lia]).
    assert (Hh : length (kpairs ls) <= 2 ^ (k - 1)).
    { pose proof (kpairs_half ls). replace k with (S (k - 1)) in Hk by lia. rewrite Nat.pow_succ_r' in Hk. lia. }
    pose proof (IH (kpairs ls) (k - 1) (kpairs_kvbds KZ VZ ls H) Hh) as Hi.
    rewrite concat_kpairs_length in Hi. pose proof (kpairs_len ls).
    pose proof (kpairs_c_le KZ VZ ls H).
    replace (k - 1 + 1) with k in Hi by lia.
    assert ((length (concat ls) + length (kpairs ls) + 1) * (KZ + 1) <= (length (concat ls) + length ls + 1) * (KZ + 1))
      by (apply Nat.mul_le_mono_r; lia).
    nia.
Qed.

Lemma log2_pow : forall n, n <= 2 ^ (Nat.log2 n + 1).
Proof.
  intros n. destruct n as [|n]; [cbn; lia |]. pose proof (Nat.log2_spec (S n) ltac:(lia)) as [_ H].
  rewrite Nat.add_1_r. lia.
Qed.

Lemma ksort_c_le : forall KZ VZ l, kvbd KZ VZ l ->
  ksort_c l <= length l + 1 + logk (length l) * ((2 * length l + 1) * (KZ + 1) + 1) + 1.
Proof.
  intros KZ VZ l H. unfold ksort_c, logk.
  assert (Hs : kvbds KZ VZ (map (fun x => [x]) l)).
  { intros l0 Hl0. apply in_map_iff in Hl0 as [x [<- Hx]]. intros p [<- | []]. apply H, Hx. }
  assert (Lc : length (concat (map (fun x => [x]) l)) = length l).
  { clear. induction l as [|x l IHl]; [reflexivity |]. cbn. f_equal. exact IHl. }
  pose proof (kall_c_le KZ VZ (length l) _ (Nat.log2 (length l) + 1) Hs ltac:(rewrite length_map; apply log2_pow)) as Hk.
  rewrite Lc, length_map in Hk. replace (Nat.log2 (length l) + 1 + 1) with (Nat.log2 (length l) + 2) in Hk by lia.
  assert (length l + length l + 1 = 2 * length l + 1) by lia. rewrite H0 in Hk. lia.
Qed.

(** ** Groups *)

Fixpoint runs_c (ps : list kv) : nat :=
  match ps with
  | [] => 1
  | (k, _) :: ps' => 1 + runs_c ps' + match runs ps' with (k', _) :: _ => vals_c k k' | [] => 0 end
  end.

Lemma runs_c_le : forall KZ VZ ps, kvbd KZ VZ ps -> runs_c ps <= (length ps + 1) * (KZ + 1).
Proof.
  intros KZ VZ. induction ps as [|[k v] ps IH]; intros H; cbn [runs_c length]; [lia |].
  pose proof (H (k, v) (or_introl eq_refl)) as [Hk _]. cbn [fst] in Hk.
  pose proof (IH (fun p Hp => H p (or_intror Hp))).
  destruct (runs ps) as [|[k' vs] rs]; [lia |]. pose proof (vals_c_le k k'). nia.
Qed.

(** The groups' keys are keys of the pairs, their values the pairs' values. *)
Lemma runs_parts : forall ps,
  (forall kvs, In kvs (runs ps) -> exists v, In (fst kvs, v) ps) /\
  concat (map snd (runs ps)) = map snd ps /\ length (runs ps) <= length ps.
Proof.
  induction ps as [|[k v] ps IH]; [cbn; split; [tauto | auto] |].
  destruct IH as [IK [IC IL]]. cbn [runs map].
  destruct (runs ps) as [|[k' vs] rs] eqn:E.
  - cbn in *. split; [intros kvs [<- | []]; exists v; left; reflexivity |].
    split; [rewrite <- IC; reflexivity | lia].
  - destruct (vals_eqb k k') eqn:Ek.
    + unfold vals_eqb in Ek. destruct (list_eq_dec value_eq_dec k k') as [<- |]; [| discriminate].
      split; [| split].
      * intros kvs [<- | Hin]; [exists v; left; reflexivity |].
        destruct (IK kvs (or_intror Hin)) as [w Hw]. exists w. right. exact Hw.
      * cbn [map concat snd] in *. rewrite <- IC. reflexivity.
      * cbn [length] in *. lia.
    + split; [| split].
      * intros kvs [<- | Hin]; [exists v; left; reflexivity |].
        destruct (IK kvs Hin) as [w Hw]. exists w. right. exact Hw.
      * cbn [map concat snd] in *. rewrite <- IC. reflexivity.
      * cbn [length] in *. lia.
Qed.

(** ** Sorting values *)

Module VSC := SortCost ValueOrder.

Fixpoint vsorted_c (l : list value) : nat :=
  match l with
  | x :: ((y :: _) as t) => 1 + vcmp_c x y + match value_cmp x y with Lt => vsorted_c t | _ => 0 end
  | _ => 1
  end.

Fixpoint vdedup_c (l : list value) : nat :=
  match l with
  | x :: ((y :: _) as t) => 1 + vcmp_c x y + vdedup_c t
  | _ => 1
  end.

Definition canon_c (l : list value) : nat :=
  vsorted_c l + if vsorted_b l then 0 else VSC.sort_cost vcmp_c l + vdedup_c (ValueSort.sort l).

Definition vbd (VZ : nat) (l : list value) : Prop := forall v, In v l -> vsize v <= VZ.

Lemma vsorted_c_le : forall VZ l, vbd VZ l -> vsorted_c l <= (length l + 1) * (VZ + 1).
Proof.
  intros VZ. induction l as [|x l IH]; intros H; [cbn; lia |]. destruct l as [|y l]; [cbn; lia |].
  change (vsorted_c (x :: y :: l)) with (1 + vcmp_c x y + match value_cmp x y with Lt => vsorted_c (y :: l) | _ => 0 end).
  pose proof (H x (or_introl eq_refl)). pose proof (IH (fun v Hv => H v (or_intror Hv))).
  unfold vcmp_c. cbn [length] in *. destruct (value_cmp x y); nia.
Qed.

Lemma vdedup_c_le : forall VZ l, vbd VZ l -> vdedup_c l <= (length l + 1) * (VZ + 1).
Proof.
  intros VZ. induction l as [|x l IH]; intros H; [cbn; lia |]. destruct l as [|y l]; [cbn; lia |].
  change (vdedup_c (x :: y :: l)) with (1 + vcmp_c x y + vdedup_c (y :: l)).
  pose proof (H x (or_introl eq_refl)). pose proof (IH (fun v Hv => H v (or_intror Hv))).
  unfold vcmp_c. cbn [length] in *. nia.
Qed.

Lemma canon_c_le : forall VZ l, vbd VZ l -> canon_c l <= 6 * (VZ + 1) * logk (length l) * (length l + 1).
Proof.
  intros VZ l H. unfold canon_c, logk. pose proof (vsorted_c_le VZ l H).
  destruct (vsorted_b l); [nia |].
  pose proof (VSC.sort_cost_le vcmp_c (fun v => vsize v <= VZ) VZ l
                (fun x y Hx _ => Nat.le_trans _ _ _ (Nat.le_min_l _ _) Hx) H) as Hs.
  assert (Hp : Permutation l (ValueSort.sort l)) by apply ValueSort.Permuted_sort.
  assert (Hd : vbd VZ (ValueSort.sort l)) by (intros v Hv; apply H; eapply Permutation_in; [symmetry; exact Hp | exact Hv]).
  pose proof (vdedup_c_le VZ _ Hd) as Hdd. rewrite <- (Permutation_length Hp) in Hdd.
  change (VSC.S.sort l) with (ValueSort.sort l) in *. nia.
Qed.

Lemma canon_length : forall l, length (canon l) <= length l.
Proof.
  intros l. unfold canon. destruct (vsorted_b l); [lia |].
  rewrite (Permutation_length (ValueSort.Permuted_sort l)).
  generalize (ValueSort.sort l). intros l'. induction l' as [|x l' IH]; [cbn; lia |].
  destruct l' as [|y l']; [cbn; lia |].
  change (dedup value value_cmp (x :: y :: l')) with
    (match value_cmp x y with Eq => dedup value value_cmp (y :: l') | _ => x :: dedup value value_cmp (y :: l') end).
  cbn [length] in *. destruct (value_cmp x y); cbn [length]; lia.
Qed.

Lemma list_to_value_size : forall VZ l, vbd VZ l -> vsize (list_to_value l) <= 1 + length l * (VZ + 1).
Proof.
  intros VZ. induction l as [|v l IH]; intros H; cbn [list_to_value vsize length]; [lia |].
  pose proof (H v (or_introl eq_refl)). pose proof (IH (fun w Hw => H w (or_intror Hw))). nia.
Qed.

(** ** The aggregate's head *)

Definition apply_agg_c (ps : list kv) : nat :=
  match ps with
  | [] => 1
  | (k0, _) :: _ =>
      1 + list_sum (map (fun p => 1 + vals_c (fst p) k0) ps) +
      if forallb (fun p => vals_eqb (fst p) k0) ps
      then length k0 + 2 * length ps + canon_c (map snd ps) + length (canon (map snd ps)) + 2
      else ksort_c ps + runs_c (ksort ps) +
           list_sum (map (fun kvs => 3 + length (fst kvs) + canon_c (snd kvs) + length (canon (snd kvs))) (runs (ksort ps)))
  end.

Lemma logk_mono : forall a b, a <= b -> logk a <= logk b.
Proof. intros a b H. unfold logk. pose proof (Nat.log2_le_mono a b H). lia. Qed.

Lemma vlsize_length : forall l, length l <= vlsize l.
Proof. intros l. unfold vlsize. induction l as [|v l IH]; cbn [map length]; [cbn; lia |]. rewrite lsum_cons. lia. Qed.

Theorem apply_agg_c_le : forall KZ VZ ps, kvbd KZ VZ ps ->
  apply_agg_c ps <= 20 * (KZ + VZ + 2) * logk (length ps) * (length ps + 1).
Proof.
  intros KZ VZ ps H. destruct ps as [|[k0 v0] ps']; [cbn; unfold logk; lia |].
  unfold apply_agg_c. set (ps := (k0, v0) :: ps') in *.
  set (n := length ps). set (Lg := logk n).
  assert (Lg2 : 2 <= Lg) by (unfold Lg, logk; lia).
  assert (Hk0 : vlsize k0 <= KZ) by exact (proj1 (H (k0, v0) (or_introl eq_refl))).
  pose proof (vlsize_length k0) as Lk0.
  assert (F : list_sum (map (fun p => 1 + vals_c (fst p) k0) ps) <= n * (1 + KZ)).
  { apply list_sum_mul_le. intros p Hp. pose proof (vals_c_le (fst p) k0). pose proof (proj1 (H p Hp)). lia. }
  assert (Vs : vbd VZ (map snd ps)) by (intros v Hv; apply in_map_iff in Hv as [p [<- Hp]]; apply (H p Hp)).
  destruct (forallb (fun p => vals_eqb (fst p) k0) ps).
  - pose proof (canon_c_le VZ (map snd ps) Vs) as Hc. rewrite length_map in Hc. fold n in Hc. fold Lg in Hc.
    pose proof (canon_length (map snd ps)) as Hl. rewrite length_map in Hl. fold n in Hl.
    assert (n * (1 + KZ) <= (KZ + VZ + 2) * Lg * (n + 1)) by nia.
    assert (6 * (VZ + 1) * Lg * (n + 1) <= 6 * (KZ + VZ + 2) * Lg * (n + 1)) by nia.
    assert (KZ + 2 * n + n + 3 <= 4 * (KZ + VZ + 2) * Lg * (n + 1)) by nia.
    nia.
  - pose proof (ksort_c_le KZ VZ ps H) as Hs. fold n Lg in Hs.
    assert (Hp : Permutation (ksort ps) ps) by apply ksort_perm.
    assert (Hb : kvbd KZ VZ (ksort ps)) by (intros p Hin; apply H; eapply Permutation_in; [exact Hp | exact Hin]).
    pose proof (runs_c_le KZ VZ _ Hb) as Hr. rewrite (Permutation_length Hp) in Hr. fold n in Hr.
    destruct (runs_parts (ksort ps)) as [RK [RC RL]].
    rewrite (Permutation_length Hp) in RL. fold n in RL.
    assert (Hg : list_sum (map (fun kvs => 3 + length (fst kvs) + canon_c (snd kvs) + length (canon (snd kvs))) (runs (ksort ps))) <=
                 list_sum (map (fun kvs => 3 + KZ + 6 * (VZ + 1) * Lg * (length (snd kvs) + 1) + length (snd kvs)) (runs (ksort ps)))).
    { apply list_sum_le. intros kvs Hin. destruct (RK kvs Hin) as [w Hw].
      pose proof (proj1 (Hb _ Hw)) as Hkz. cbn [fst] in Hkz. pose proof (vlsize_length (fst kvs)) as Lfk.
      assert (Hv : vbd VZ (snd kvs)).
      { intros v Hv. assert (Hm : In v (map snd (ksort ps))).
        { rewrite <- RC. apply in_concat. exists (snd kvs). split; [apply in_map, Hin | exact Hv]. }
        apply in_map_iff in Hm as [p [<- Hp']]. apply (Hb p Hp'). }
      pose proof (canon_c_le VZ (snd kvs) Hv) as Cc. pose proof (canon_length (snd kvs)) as Cl.
      assert (Ln : length (snd kvs) <= n).
      { unfold n. rewrite <- (Permutation_length Hp). rewrite <- (length_map snd (ksort ps)), <- RC.
        clear -Hin. induction (runs (ksort ps)) as [|x l IH]; [contradiction |].
        cbn [map concat]. rewrite length_app. destruct Hin as [<- | Hin]; [lia | specialize (IH Hin); lia]. }
      pose proof (logk_mono _ _ Ln) as Lm. fold Lg in Lm.
      assert (6 * (VZ + 1) * logk (length (snd kvs)) * (length (snd kvs) + 1) <= 6 * (VZ + 1) * Lg * (length (snd kvs) + 1))
        by (apply Nat.mul_le_mono_r; apply Nat.mul_le_mono_l; exact Lm).
      lia. }
    assert (Hsum : forall (l : list (list value * list value)) a b,
      list_sum (map (fun kvs => a + b * (length (snd kvs) + 1) + length (snd kvs)) l) =
      length l * (a + b) + (b + 1) * length (concat (map snd l))).
    { intros l a b. induction l as [|x l IH]; [cbn; lia |]. cbn [map concat]. rewrite lsum_cons, length_app, IH. cbn [length]. nia. }
    assert (Ec : length (concat (map snd (runs (ksort ps)))) = n) by (rewrite RC, length_map, (Permutation_length Hp); reflexivity).
    replace (list_sum (map (fun kvs => 3 + KZ + 6 * (VZ + 1) * Lg * (length (snd kvs) + 1) + length (snd kvs)) (runs (ksort ps))))
      with (length (runs (ksort ps)) * (3 + KZ + 6 * (VZ + 1) * Lg) + (6 * (VZ + 1) * Lg + 1) * n) in Hg
      by (rewrite <- Ec; rewrite <- Hsum; apply f_equal; apply map_ext; intros; lia).
    assert (length (runs (ksort ps)) * (3 + KZ + 6 * (VZ + 1) * Lg) <= n * (3 + KZ + 6 * (VZ + 1) * Lg)) by (apply Nat.mul_le_mono_r; exact RL).
    assert (X1 : n * (1 + KZ) <= (KZ + VZ + 2) * Lg * (n + 1)) by nia.
    assert (X2 : n + 1 + Lg * ((2 * n + 1) * (KZ + 1) + 1) + 1 <= 4 * (KZ + VZ + 2) * Lg * (n + 1)) by nia.
    (* One monotone step: nia over the whole context took about 57 s. *)
    assert (X3 : (n + 1) * (KZ + 1) <= (KZ + VZ + 2) * Lg * (n + 1)).
    { rewrite (Nat.mul_comm (n + 1) (KZ + 1)). apply Nat.mul_le_mono_r. clear - Lg2. nia. }
    assert (X4 : n * (3 + KZ + 6 * (VZ + 1) * Lg) + (6 * (VZ + 1) * Lg + 1) * n <= 13 * (KZ + VZ + 2) * Lg * (n + 1))
      by (clearbody n Lg; clear - Lg2; nia).
    assert (X5 : 1 <= (KZ + VZ + 2) * Lg * (n + 1)) by nia.
    lia.
Qed.

(** What it makes: one fact per group at most, of a key and a list of at
    most [n] values. *)
Lemma apply_agg_out : forall h ps f, In f (apply_agg_ps h ps) ->
  fst f = h /\ exists k l, snd f = k ++ [list_to_value l] /\ (exists v, In (k, v) ps) /\
                           (forall v, In v l -> In v (map snd ps)) /\ length l <= length ps.
Proof.
  intros h ps f Hf. unfold apply_agg_ps in Hf. destruct ps as [|[k0 v0] ps']; [contradiction |].
  set (ps := (k0, v0) :: ps') in *.
  destruct (forallb (fun kv => vals_eqb (fst kv) k0) ps).
  - destruct Hf as [<- | []]. split; [reflexivity |]. exists k0, (canon (map snd ps)).
    split; [reflexivity |]. split; [exists v0; left; reflexivity |].
    split; [intros v Hv; apply canon_in, Hv | rewrite canon_length, length_map; lia].
  - apply in_map_iff in Hf as [kvs [<- Hin]]. split; [reflexivity |].
    assert (Hp : Permutation (ksort ps) ps) by apply ksort_perm.
    destruct (runs_parts (ksort ps)) as [RK [RC RL]].
    exists (fst kvs), (canon (snd kvs)). split; [reflexivity |].
    destruct (RK kvs Hin) as [w Hw]. split; [exists w; eapply Permutation_in; [exact Hp | exact Hw] |].
    assert (Hsub : forall v, In v (snd kvs) -> In v (map snd ps)).
    { intros v Hv. assert (In v (map snd (ksort ps))).
      { rewrite <- RC. apply in_concat. exists (snd kvs). split; [apply in_map, Hin | exact Hv]. }
      apply in_map_iff in H as [p [<- Hp']]. apply in_map. eapply Permutation_in; [exact Hp | exact Hp']. }
    split; [intros v Hv; apply Hsub, canon_in, Hv |].
    rewrite canon_length. rewrite <- (Permutation_length Hp), <- (length_map snd (ksort ps)), <- RC.
    clear -Hin. induction (runs (ksort ps)) as [|x l IH]; [contradiction |].
    cbn [map concat]. rewrite length_app. destruct Hin as [<- | Hin]; [lia | specialize (IH Hin); lia].
Qed.
