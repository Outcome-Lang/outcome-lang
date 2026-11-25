(** The ordered contributor index and the meaning of its result for one
    group. Equal amounts can have distinct witnesses in the index. *)
From Stdlib Require Import ZArith String List Bool Lia Sorting.Sorted.
From OC Require Import Types Order Expr Rules Safety Plan AggMaint Gir GirFacts GirGen GirProof GirCarried
  GirDeltaSub GirDelta GirDeltaPage GirDeltaPageSem GirDeltaPageCode GirDeltaPageStrata GirDeltaPageNext
  GirDeltaAggSem GirDeltaExtrema.
Import ListNotations.

Lemma extreme_columns_cover : forall n k v, covers n (extreme_columns n k v) = true.
Proof.
  intros n k v. unfold covers, extreme_columns. apply forallb_forall. intros i I.
  apply existsb_exists. exists (LCol i). split; [apply in_map |apply Nat.eqb_refl].
  destruct (Nat.eq_dec i k) as [-> | K]; [left; reflexivity |].
  destruct (Nat.eq_dec i v) as [-> | V]; [right; left; reflexivity |].
  right; right. apply filter_In. split; [exact I |].
  apply negb_true_iff, orb_false_iff. split; apply Nat.eqb_neq; assumption.
Qed.

(** The actual GIR definitions used by [extreme_step] preserve all
    contributor rows after both ordinary updates and compaction. *)
Theorem extreme_index_next : forall G n k v ts its kb kp km ga gl B P M before after adds dels G',
  nth_error G kb = Some (GA B) -> nth_error G kp = Some (GA P) -> nth_error G km = Some (GA M) ->
  oinv B P M -> krep (extreme_columns n k v) before (oview B P M) ->
  nth_error G ga = Some (raw_rows adds) -> nth_error G gl = Some (raw_rows dels) ->
  (forall r, In r adds <-> In r after /\ ~ In r before) ->
  (forall r, In r dels <-> In r before /\ ~ In r after) ->
  Forall (fun r => length r = n) before -> Forall (fun r => length r = n) after ->
  run_defs G (ordered_next n (extreme_columns n k v) ts its kb kp km ga gl (length G)) = Some G' ->
  exists B' P' M', nth_error G' (length G + 7) = Some (GA B') /\ nth_error G' (length G + 8) = Some (GA P') /\
    nth_error G' (length G + 9) = Some (GA M') /\ oinv B' P' M' /\ krep (extreme_columns n k v) after (oview B' P' M').
Proof.
  intros G n k v ts its kb kp km ga gl B P M before after adds dels G' HB HP HM Inv Rep Ha Hd A D L L' Run.
  set (ps := mk_pspec ""%string ""%string ""%string 0 0 ""%string n ts (extreme_columns n k v) its (CVar 0) (CVar 0) [] []).
  exact (knext_ok G ps kb kp km ga gl B P M before after adds dels G' HB HP HM Inv Rep Ha Hd A D
           (extreme_columns_cover n k v) L L' Run).
Qed.

(** The head-input nonempty test can use just the three array lengths. *)
Lemma grouped_head_nonempty : forall B P M, oinv B P M ->
  (length M < length B + length P <-> oview B P M <> []).
Proof.
  intros B P M Inv. pose proof (oview_length B P M Inv) as L.
  destruct Inv as [_ [_ [GM [_ [_ [SM [Sub _]]]]]]].
  pose proof (NoDup_incl_length (GirDeltaPageCode.ss_nodup M GM SM) Sub).
  destruct (oview B P M); cbn in L; split; intros; try discriminate; try lia; contradiction.
Qed.

(** Deltas derived from just the dirty groups suffice for the actual GIR
    patch. Untouched groups, deleted groups, and groups whose result stayed
    the same are covered by the same statement. *)
Theorem patch_groups_view : forall G ts b p m before after B P M old fresh next
    (dirty : gv -> bool) G',
  nth_error G b = Some (GA B) -> nth_error G p = Some (GA P) -> nth_error G m = Some (GA M) ->
  nth_error G before = Some (GL old) -> nth_error G after = Some (GL fresh) -> oinv B P M ->
  Forall good_row old -> StronglySorted nlt old -> Forall good_row fresh -> StronglySorted nlt fresh ->
  Forall good_row next -> StronglySorted nlt next ->
  (forall x, In x old <-> In x (oview B P M) /\ dirty x = true) ->
  (forall x, In x fresh <-> In x next /\ dirty x = true) ->
  (forall x, dirty x = false -> (In x next <-> In x (oview B P M))) ->
  run_defs G (patch_groups ts b p m (length G) before after) = Some G' ->
  exists B' P' M', nth_error G' (length G + 7) = Some (GA B') /\ nth_error G' (length G + 8) = Some (GA P') /\
    nth_error G' (length G + 9) = Some (GA M') /\ oinv B' P' M' /\ oview B' P' M' = next.
Proof.
  intros G ts b p m before after B P M old fresh next dirty G' B0 P0 M0 O F Inv Go So Gf Sf Gn Sn Ho Hf Hc Run.
  apply (ordered_patch_ok G ts b p m (XPrim (PMinusRows ts) [XGlob after; XGlob before])
    (XPrim (PMinusRows ts) [XGlob before; XGlob after]) B P M (gminus row_cmp fresh old) (gminus row_cmp old fresh) next G'
    B0 P0 M0 Inv); try assumption.
  - rewrite geval_prim. cbn [gevals geval]. rewrite F, O. reflexivity.
  - rewrite geval_prim. cbn [gevals geval]. rewrite (nth_error_app_l _ _ _ _ O), (nth_error_app_l _ _ _ _ F).
    reflexivity.
  - apply minus_good, Gf.
  - apply sorted_minus, Sf.
  - apply minus_good, Go.
  - apply sorted_minus, So.
  - intros x. rewrite (in_minus fresh old x Gf Go Sf So), Ho, Hf.
    destruct (dirty x) eqn:E; [tauto | specialize (Hc x E); intuition congruence].
  - intros x. rewrite (in_minus old fresh x Go Gf So Sf), Ho, Hf.
    destruct (dirty x) eqn:E; [tauto | specialize (Hc x E); intuition congruence].
Qed.

(** The bound used by [extreme_base_window] holds in either traversal
    direction. A prefix longer than the entire delete set must contain a
    survivor, since the base includes the full identity of every row. *)
Lemma extreme_window_first : forall {A : Type} (live : A -> bool) (base deleted : list A),
  NoDup base -> (forall x, live x = false -> In x deleted) ->
  find live (firstn (S (length deleted)) base) = find live base.
Proof.
  intros A live base deleted Nd Dead. set (n := S (length deleted)).
  destruct (Nat.le_gt_cases (length base) n) as [Short | Long].
  { rewrite firstn_all2 by exact Short. reflexivity. }
  set (pre := firstn n base). set (post := skipn n base).
  assert (Split : (pre ++ post)%list = base) by apply firstn_skipn.
  destruct (find live pre) as [x |] eqn:F.
  - rewrite <- Split. clear Split Nd Long Dead. induction pre as [|y ys IH]; cbn in *.
    + discriminate.
    + destruct (live y); auto.
  - assert (Np : NoDup pre) by (apply (NoDup_app_remove_r pre post); rewrite Split; exact Nd).
    assert (Inc : incl pre deleted) by (intros x I; apply Dead; exact (find_none live pre F x I)).
    pose proof (NoDup_incl_length Np Inc) as Bound.
    unfold pre in Bound. rewrite length_firstn, Nat.min_l in Bound by lia. unfold n in Bound. lia.
Qed.

Corollary extreme_window_last : forall {A : Type} (live : A -> bool) (base deleted : list A),
  NoDup base -> (forall x, live x = false -> In x deleted) ->
  find live (firstn (S (length deleted)) (rev base)) = find live (rev base).
Proof. intros. apply extreme_window_first; auto using NoDup_rev. Qed.

(** A present amount is the minimum/maximum exactly when it bounds every
    contributor to the group. An empty group has no head row. *)
Theorem hfacts_extreme : forall a s (mx proj : bool) f,
  sa_ok a = true -> sa_zero a = None -> sa_fk a = (if mx then FMax proj else FMin proj) ->
  StronglySorted flt s -> (forall kv, In kv (PR a s) -> isbad proj (snd kv) = false) ->
  (In f (hfacts a s) <->
   exists k v, In (k,v) (PR a s) /\
     (forall w, In (k,w) (PR a s) -> if mx then (zval proj w <= zval proj v)%Z else (zval proj v <= zval proj w)%Z) /\
     f = (sa_h a, k ++ [VInt (zval proj v)])).
Proof.
  intros a s mx proj f Ok Zero Kind Sorted Good.
  destruct (sa_ok_spec a Ok) as [Shape [_ Inj]].
  set (grp := fun k => group (agg_pairs s (sa_rA a) (sh_val (sa_sh a))) k).
  assert (I : forall k v, In v (grp k) <-> In (k,v) (PR a s)).
  { intros k v. unfold grp, PR. rewrite in_group, in_prs. apply agg_pairs_shape, Shape. }
  assert (F : forall k, grp k <> [] -> fold_list (sa_fk a) (grp k) = Some (zext mx (map (zval proj) (grp k)))).
  { intros k N. pose proof (bad_group a s k proj Shape Inj (AggMaint.ss_nodup s Sorted) Good) as B.
    fold (grp k) in B. rewrite Kind. destruct mx; cbn [fold_list]; rewrite B; destruct (grp k); try contradiction; reflexivity. }
  rewrite (hfacts_iff a s f Ok). split.
  - intros [[k [l [z [A [_ [Z ->]]]]]] | [c [E _]]]; [| congruence].
    apply (afacts_in a s _ Shape) in A as [k' [K E]]. injection E as E.
    apply app_inj_tail in E as [<- L]. apply list_to_value_inj in L. change (l = grp k) in L. subst l.
    apply in_map_iff in K as [[key val] [E K]]. cbn in E. subst key.
    assert (N : grp k <> []) by (intros E; apply I in K; rewrite E in K; exact K).
    rewrite (F k N) in Z. injection Z as <-.
    assert (Nz : map (zval proj) (grp k) <> []) by (destruct (grp k); [contradiction | discriminate]).
    pose proof (zext_in mx _ Nz) as Hit. apply in_map_iff in Hit as [v [E V]].
    exists k,v. split; [apply I, V |]. split; [|rewrite E; reflexivity].
    intros w W. rewrite E. apply zext_bound. apply in_map, I, W.
  - intros [k [v [V [Bound ->]]]]. left.
    assert (N : grp k <> []) by (intros E; apply I in V; rewrite E in V; exact V).
    exists k,(grp k),(zval proj v). split.
    + apply (afacts_in a s _ Shape). exists k. split; [apply in_map_iff; exists (k,v); auto | reflexivity].
    + split; [apply (PR_key_length a s k v Shape V) |]. split; [|reflexivity].
      rewrite (F k N). f_equal. apply zext_unique; [apply in_map, I, V |].
      intros z Z. apply in_map_iff in Z as [w [<- W]]. apply Bound, I, W.
Qed.

Print Assumptions extreme_index_next.
Print Assumptions grouped_head_nonempty.
Print Assumptions patch_groups_view.
Print Assumptions extreme_window_first.
Print Assumptions extreme_window_last.
Print Assumptions hfacts_extreme.
