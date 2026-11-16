(** * CostStratum: what a non-recursive stratum costs, and what it leaves

    A stratum that reads none of its own relations runs once
    ([Plan.stratum_mp]): it indexes the relations its rules look up by first
    key, runs each compiled rule and adds their outputs to the map. With
    the map's relations within their bounds and the stratum's own relations
    empty, it costs at most [scost], and leaves its relations within the
    bounds the rules give ([stratum_le]). *)

From Stdlib Require Import String List Arith Lia Bool Sorting.Sorted Permutation.
From OC Require Import Types Order Expr Rules Safety Cost Bound Incr IncrProof Plan
  CostBase CostMap CostRmap CostExpr CostPlan CostAgg CostRule CostKeys.
Import ListNotations.
Set Default Timeout 120.

(** ** What adding facts leaves in a relation *)

Lemma rm_get_merge_eq : forall m k fs, rm_get (rm_merge m (k, fs)) k = fst (merge fs (rm_get m k)).
Proof. intros m k fs. unfold rm_merge, rm_get at 1. cbn [fst snd]. rewrite RMapF.add_eq_o by reflexivity. reflexivity. Qed.

Lemma find_none_intro : forall {A} (p : A -> bool) l, (forall x, In x l -> p x = false) -> find p l = None.
Proof.
  intros A p. induction l as [|x l IH]; intros H; [reflexivity |]. cbn [find].
  rewrite (H x (or_introl eq_refl)). apply IH. intros y Hy. apply H. right. exact Hy.
Qed.

Lemma rm_get_fold_merge : forall L m k, NoDup (map fst L) ->
  rm_get (fold_left rm_merge L m) k =
  match find (fun kr => if value_eq_dec (fst kr) k then true else false) L with
  | Some (_, fs) => fst (merge fs (rm_get m k))
  | None => rm_get m k
  end.
Proof.
  induction L as [|[k0 fs0] L IH]; intros m k Nd; [reflexivity |].
  inversion Nd as [|x l Hx Nd']; subst. cbn [fold_left find fst].
  rewrite IH by exact Nd'.
  destruct (value_eq_dec k0 k) as [<- | Hne].
  - assert (Hn : find (fun kr => if value_eq_dec (fst kr) k0 then true else false) L = None).
    { apply find_none_intro. intros [k1 fs1] Hin. cbn [fst]. destruct (value_eq_dec k1 k0) as [-> |]; [| reflexivity].
      exfalso. apply Hx. apply in_map_iff. exists (k0, fs1). auto. }
    rewrite Hn. apply rm_get_merge_eq.
  - destruct (find _ L) as [[k1 fs1]|]; rewrite rm_get_merge_neq by exact Hne; reflexivity.
Qed.

Lemma key_runs_sorted : forall key d, StronglySorted flt d ->
  forall k fs, In (k, fs) (key_runs key d) -> StronglySorted flt fs.
Proof.
  intros key. induction d as [|f d IH]; intros Sd k fs Hin; [contradiction |].
  inversion Sd as [|f' d' Sd' Fd]; subst. rewrite Forall_forall in Fd.
  rewrite key_runs_cons in Hin. destruct (key_runs key d) as [|[k0 fs0] rs] eqn:E.
  - destruct Hin as [Hin | []]. injection Hin as _ <-. repeat constructor.
  - destruct (value_cmp (key f) k0).
    + destruct Hin as [Hin | Hin].
      * injection Hin as _ <-. constructor; [apply (IH Sd' k0 fs0); left; reflexivity |].
        apply Forall_forall. intros g Hg. apply Fd. eapply key_runs_sub; [rewrite E; left; reflexivity | exact Hg].
      * apply (IH Sd' k fs). right. exact Hin.
    + destruct Hin as [Hin | Hin]; [injection Hin as _ <-; repeat constructor | apply (IH Sd' k fs Hin)].
    + destruct Hin as [Hin | Hin]; [injection Hin as _ <-; repeat constructor | apply (IH Sd' k fs Hin)].
Qed.

Lemma find_some_in : forall {A} (p : A -> bool) l x, find p l = Some x -> In x l.
Proof. intros A p l x H. apply find_some in H. apply H. Qed.

(** Adding [nd] to a relation whose facts are sorted: still sorted, and at
    most its old facts and [nd]'s of that relation. *)
Lemma rm_add_count : forall nd m r, StronglySorted flt (rm_get m (VStr r)) ->
  StronglySorted flt (rm_get (rm_add nd m) (VStr r)) /\
  length (rm_get (rm_add nd m) (VStr r)) <= length (rm_get m (VStr r)) + length (filter (fun f => String.eqb (fst f) r) nd).
Proof.
  intros nd m r So. unfold rm_add.
  pose proof (klt_nodup _ (key_runs_rel_sorted _ (proj2 (norm_spec nd)))) as Nd.
  rewrite rm_get_fold_merge by exact Nd.
  destruct (find _ (key_runs rel_key (norm nd))) as [[k fs]|] eqn:Ef; [| split; [exact So | lia]].
  pose proof (find_some_in _ _ _ Ef) as Hin. apply find_some in Ef as [_ Ek]. cbn [fst] in Ek.
  destruct (value_eq_dec k (VStr r)) as [-> |]; [| discriminate].
  pose proof (key_runs_sorted rel_key _ (proj2 (norm_spec nd)) _ _ Hin) as Sf.
  pose proof (merge_sorted fs (rm_get m (VStr r)) Sf So) as Sm.
  split; [exact Sm |].
  rewrite <- length_app. apply NoDup_incl_length; [apply sorted_nodup, Sm |].
  intros f Hf. apply (proj1 (merge_spec fs (rm_get m (VStr r)))) in Hf as [Hf | Hf]; apply in_or_app; [right | left; exact Hf].
  apply filter_In. pose proof (key_runs_sub rel_key (norm nd) _ fs f Hin Hf) as Hn.
  destruct (proj1 (key_runs_spec rel_key (norm nd) (VStr r) f) (ex_intro _ fs (conj Hin Hf))) as [_ Ek'].
  unfold rel_key in Ek'. injection Ek' as Ek'. split; [apply norm_spec, Hn | apply String.eqb_eq, Ek'].
Qed.

Lemma rm_get_add_other : forall nd m r, (forall f, In f nd -> fst f <> r) -> rm_get (rm_add nd m) (VStr r) = rm_get m (VStr r).
Proof.
  intros nd m r H. unfold rm_add.
  rewrite rm_get_fold_merge by exact (klt_nodup _ (key_runs_rel_sorted _ (proj2 (norm_spec nd)))).
  destruct (find _ (key_runs rel_key (norm nd))) as [[k fs]|] eqn:Ef; [| reflexivity].
  pose proof (find_some_in _ _ _ Ef) as Hin. apply find_some in Ef as [_ Ek]. cbn [fst] in Ek.
  destruct (value_eq_dec k (VStr r)) as [-> |]; [| discriminate].
  destruct (key_runs_keys rel_key (norm nd) (VStr r) fs Hin) as [g [_ [Hg Eg]]].
  unfold rel_key in Eg. injection Eg as Eg. exfalso. apply (H g); [apply norm_spec, Hg | exact Eg].
Qed.

Lemma keys_in_add_facts : forall KS nd m, keys_in KS m -> (forall f, In f nd -> In (VStr (fst f)) KS) ->
  keys_in KS (rm_add nd m).
Proof.
  intros KS nd m H Hn. unfold rm_add. apply (fold_left_inv (keys_in KS)); [| exact H].
  intros m0 [k fs] Hm0 Hin. apply keys_in_merge; [exact Hm0 |]. cbn [fst].
  destruct (key_runs_keys rel_key (norm nd) k fs Hin) as [g [_ [Hg Eg]]]. rewrite <- Eg. apply Hn, norm_spec, Hg.
Qed.

(** ** A stratum's cost *)

(** Indexing by more columns ([Rules.rm_index_cols1]): whether the
    relation's first-key runs are long enough ([cols_pay]: counting them),
    building the index by those columns (computing each fact's key), and
    putting it in the map. *)

Fixpoint kix_runs_c (ix : kindex) : nat :=
  match ix with
  | IxTree t rest => 2 + ixt_size t + length rest
  | IxRuns l => 1 + length l
  | IxCols b _ => 1 + kix_runs_c b
  end.

Definition cols_pay_c (fs : list fact) (ix : kindex) : nat := 2 + kix_runs_c ix + length fs.

Definition build_cols_c (cs : list nat) (fs : list fact) : nat :=
  length fs * (2 * length cs + 3) + build_kindex_c (cols_key cs) fs.

Definition cols_entry_c (cs : list nat) (fs : list fact) (ix : kindex) : nat :=
  cols_pay_c fs ix + if cols_pay fs ix then build_cols_c cs fs + 1 else 1.

Definition rm_index_cols1_c (m : rmap) (rc : rel * list nat) : nat :=
  let (r, cs) := rc in
  1 + find_c (VStr r) m +
  match RMap.find (VStr r) m with
  | Some (fs, None) => build_kindex_c first_key fs + cols_entry_c cs fs (build_kindex first_key fs) + add_c (VStr r) m
  | Some (_, Some _) => 1
  | None => 0
  end.

Definition rm_index_cols_c (rcs : list (rel * list nat)) (m : rmap) : nat := fold_c rm_index_cols1_c rm_index_cols1 rcs m.

Definition stratum_c (sp : splan) (prs : list prule) (m : rmap) : nat :=
  let m1 := sp_index sp m in
  rm_index_c (sp_ix sp) m + rm_index_cols_c (sp_cix sp) (rm_index (sp_ix sp) m) + 1 +
  list_sum (map (fun pr => plan_out_c m1 pr + length (plan_out m1 pr)) prs) +
  rm_add_c (flat_map (plan_out m1) prs) m1.

Definition msorted (m : rmap) : Prop := forall r, StronglySorted flt (rm_get m (VStr r)).

Lemma msorted_index : forall rels m, msorted m -> msorted (rm_index rels m).
Proof. intros rels m H r. rewrite rm_get_index. apply H. Qed.

Lemma msorted_sp_index : forall sp m, msorted m -> msorted (sp_index sp m).
Proof. intros sp m H r. rewrite rm_get_sp_index. apply H. Qed.

Lemma ixt_size_inorder : forall t, ixt_size t = length (inorder t).
Proof. induction t as [|l IHl k fs r IHr]; cbn [ixt_size inorder]; [reflexivity |]. rewrite length_app. cbn [length]. lia. Qed.

Lemma kix_runs_c_build : forall key fs, kix_runs_c (build_kindex key fs) <= 2 + length fs.
Proof.
  intros key fs. rewrite build_kindex_eq. pose proof (key_runs_length key fs) as Lr.
  destruct (keys_sorted (key_runs key fs)); [| cbn [kix_runs_c]; lia].
  pose proof (ixt_mk_inorder (length (key_runs key fs)) (length (key_runs key fs)) (key_runs key fs)) as Hin.
  destruct (ixt_mk (length (key_runs key fs)) (length (key_runs key fs)) (key_runs key fs)) as [t rest].
  cbn [fst snd] in Hin. cbn [kix_runs_c]. rewrite ixt_size_inorder.
  assert (length (inorder t) + length rest <= length fs) by (rewrite <- length_app, Hin; exact Lr). lia.
Qed.

Lemma cols_key_fsize : forall f, vsize (cols_key [0; 1] f) <= fsize f + 5.
Proof.
  intros [r vs]. unfold cols_key, fsize, vlsize. cbn [fst snd map list_to_value vsize].
  destruct vs as [|a [|b vs]]; cbn [nth map list_sum vsize]; rewrite ?lsum_cons; cbn [list_sum]; lia.
Qed.

(** Kept by indexing, which leaves the facts alone. *)
Lemma kfun_sp_index : forall kz sp m, kfun kz m -> kfun kz (sp_index sp m).
Proof. intros kz sp m H r K f g HK Hf Hg. rewrite rm_get_sp_index in Hf, Hg. apply (H r K f g HK Hf Hg). Qed.

Lemma cfits_sp_index : forall cols sg sp m, cfits cols sg m -> cfits cols sg (sp_index sp m).
Proof. intros cols sg sp m H r f Hf. rewrite rm_get_sp_index in Hf. apply (H r f Hf). Qed.

Lemma dfits_sp_index : forall D sg sp m, dfits D sg m -> dfits D sg (sp_index sp m).
Proof. intros D sg sp m H r k. destruct (H r k) as [Lv [L1 L2]]. exists Lv. split; [exact L1 |]. intros f v Hf. rewrite rm_get_sp_index in Hf. apply L2, Hf. Qed.

Lemma msorted_clear : forall rs m, msorted m -> msorted (rm_clear rs m).
Proof. intros rs m H r. rewrite rm_get_clear. destruct (mem r rs); [constructor | apply H]. Qed.

Lemma msorted_add : forall nd m, msorted m -> msorted (rm_add nd m).
Proof. intros nd m H r. apply (proj1 (rm_add_count nd m r (H r))). Qed.

Lemma filter_flat_map_length : forall {X : Type} (g : X -> db) (l : list X) h,
  length (filter (fun f => String.eqb (fst f) h) (flat_map g l)) =
  list_sum (map (fun x => length (filter (fun f => String.eqb (fst f) h) (g x))) l).
Proof.
  intros X g l h. induction l as [|x l IH]; [reflexivity |]. cbn [flat_map map]. rewrite filter_app, length_app, lsum_cons.
  f_equal. exact IH.
Qed.

Lemma filter_none : forall {X : Type} (p : X -> bool) l, (forall x, In x l -> p x = false) -> filter p l = [].
Proof.
  intros X p. induction l as [|x l IH]; intros H; [reflexivity |]. cbn [filter].
  rewrite (H x (or_introl eq_refl)). apply IH. intros y Hy. apply H. right. exact Hy.
Qed.

Definition lmax {X : Type} (g : X -> nat) (l : list X) : nat := fold_right (fun x m => Nat.max (g x) m) 0 l.

Lemma lmax_in : forall {X : Type} (g : X -> nat) l x, In x l -> g x <= lmax g l.
Proof. intros X g l x H. induction l as [|y l IH]; [contradiction |]. cbn [lmax fold_right]. destruct H as [<- | H]; [lia | specialize (IH H); unfold lmax in IH; lia]. Qed.

(** The size of a fact of relation [r]. *)
(** A fact's size from its name's and its row's ([vlsize]); [A] is kept for
    the callers. *)
Definition FS (L : nat) (z : nat) : nat := 2 + L + z.

Lemma fsize_le : forall f L z, String.length (fst f) <= L ->
  vlsize (snd f) <= z -> fsize f <= FS L z.
Proof. intros [fr vs] L z HL HZ. cbn [fst snd] in *. unfold fsize, FS. cbn [fst snd]. lia. Qed.

Lemma FS_mono : forall L z z', z <= z' -> FS L z <= FS L z'.
Proof. intros. unfold FS. lia. Qed.

Section Stratum.
  Variable ct sz : rel -> bexp.
  Variables A L MCc n : nat.
  Variable sg : nat -> nat.
  Variable KS : list value.
  Hypothesis HKL : forall k, In k KS -> vsize k <= L.

  Lemma rm_index_c_le' : forall (rels : list rel) m, mbd ct sz A L MCc sg KS m -> (forall r, In r rels -> In (VStr r) KS) ->
    rm_index_c rels m <= 1 + list_sum (map (fun r => 2 * MCc + 3 * (beval sg (ct r) + 1) * (FS L (beval sg (sz r)) + 6)) rels).
  Proof.
    intros rels m Hm Hr. pose proof Hm as [Hk [W [HMC Hrel]]]. unfold rm_index_c.
    apply (fold_c_le (fun m0 => keys_in KS m0 /\ forall k, rm_get m0 k = rm_get m k)); [| split; auto].
    intros m0 r [H0 E0] Hin. split; [split; [apply keys_in_index1, H0 | intros k; rewrite rm_get_index1; apply E0] |].
    destruct (Hrel r) as [Hn Hf].
    assert (HF : fbd (FS L (beval sg (sz r))) (rm_get m0 (VStr r))).
    { rewrite E0. intros [fr fvs] Hfi. destruct (Hf (fr, fvs) Hfi) as [Ef [HA [HL HZ]]]. cbn [fst snd] in *. subst fr.
      apply fsize_le; cbn [fst snd]; assumption. }
    pose proof (rm_index1_c_le KS L HKL m0 r (beval sg (ct r)) _ H0 (Hr r Hin) ltac:(rewrite E0; exact Hn) HF).
    unfold MC in *. nia.
  Qed.

  Lemma mbd_index : forall rels m, mbd ct sz A L MCc sg KS m -> mbd ct sz A L MCc sg KS (rm_index rels m).
  Proof.
    intros rels m [Hk [W [HMC Hrel]]]. split; [apply keys_in_index, Hk |]. split; [apply rm_wfs_index, W |].
    split; [exact HMC |]. intros r. rewrite rm_get_index. apply Hrel.
  Qed.

  Lemma keys_in_index_cols1 : forall m rc, keys_in KS m -> keys_in KS (rm_index_cols1 m rc).
  Proof.
    intros m [r cs] H. unfold rm_index_cols1.
    assert (Hr : forall e, RMap.find (VStr r) m = Some e -> In (VStr r) KS)
      by (intros e E; apply H, RMapF.in_find_iff; rewrite E; discriminate).
    destruct (RMap.find (VStr r) m) as [[fs [ix|]]|] eqn:E; [exact H | | exact H].
    apply keys_in_add; [exact H | exact (Hr _ eq_refl)].
  Qed.

  Lemma keys_in_index_cols : forall rcs m, keys_in KS m -> keys_in KS (rm_index_cols rcs m).
  Proof.
    intros rcs m H. unfold rm_index_cols. apply (fold_left_inv (keys_in KS)); [| exact H].
    intros. apply keys_in_index_cols1. assumption.
  Qed.

  Lemma mbd_sp_index : forall sp m, (forall rc, In rc (sp_cix sp) -> snd rc = [0; 1]) ->
    mbd ct sz A L MCc sg KS m -> mbd ct sz A L MCc sg KS (sp_index sp m).
  Proof.
    intros sp m Hc Hm. pose proof (mbd_index (sp_ix sp) m Hm) as [Hk [W [HMC Hrel]]]. unfold sp_index.
    split; [apply keys_in_index_cols, Hk |]. split; [apply rm_wfs_index_cols; [exact Hc | exact W] |].
    split; [exact HMC |]. intros r. rewrite rm_get_index_cols. apply Hrel.
  Qed.

  (** Indexing relation [r] by its first two columns. *)
  Lemma rm_index_cols1_c_le : forall m r, mbd ct sz A L MCc sg KS m -> In (VStr r) KS ->
    rm_index_cols1_c m (r, [0; 1]) <= 2 * MCc + 8 * (beval sg (ct r) + 1) * (FS L (beval sg (sz r)) + 9).
  Proof.
    intros m r [Hk [W [HMC Hrel]]] Kr. unfold rm_index_cols1_c.
    pose proof (find_mc KS L m (VStr r) Hk (HKL _ Kr)). pose proof (add_mc KS L m (VStr r) Hk (HKL _ Kr)).
    destruct (Hrel r) as [Hn Hf]. unfold rm_get in Hn, Hf.
    set (nn := beval sg (ct r)) in *. set (F := FS L (beval sg (sz r))) in *.
    assert (HF : forall fs x, RMap.find (VStr r) m = Some (fs, x) -> length fs <= nn /\ fbd F fs).
    { intros fs x E. rewrite E in Hn, Hf. cbn [fst] in Hn, Hf. split; [exact Hn |].
      intros [fr fvs] Hfi. destruct (Hf (fr, fvs) Hfi) as [Ef [HA [HL HZ]]]. cbn [fst snd] in *. subst fr.
      apply fsize_le; cbn [fst snd]; assumption. }
    assert (B0 : forall fs, fbd F fs -> length fs <= nn -> build_kindex_c first_key fs <= 3 * (nn + 1) * (F + 6)).
    { intros fs HFs Hl.
      assert (Hv : forall f, In f fs -> vsize (first_key f) <= F + 1).
      { intros f Hin. pose proof (HFs f Hin) as Hs. unfold fsize, vlsize, first_key in *.
        destruct f as [fr [|v vs]]; cbn [snd fst vsize map] in *; rewrite ?lsum_cons in *; cbn [list_sum fold_right] in *; lia. }
      pose proof (build_kindex_c_le first_key fs (F + 1) Hv). nia. }
    assert (B1 : forall fs, fbd F fs -> length fs <= nn -> build_cols_c [0; 1] fs <= 7 * nn + 3 * (nn + 1) * (F + 10)).
    { intros fs HFs Hl. unfold build_cols_c.
      assert (Hv : forall f, In f fs -> vsize (cols_key [0; 1] f) <= F + 5)
        by (intros f Hin; pose proof (cols_key_fsize f); pose proof (HFs f Hin); lia).
      pose proof (build_kindex_c_le (cols_key [0; 1]) fs (F + 5) Hv). cbn [length]. nia. }
    assert (8 * (nn + 1) * (F + 9) = 3 * (nn + 1) * (F + 6) + 3 * (nn + 1) * (F + 10) + (nn + 1) * (2 * F + 24)) by ring.
    destruct (RMap.find (VStr r) m) as [[fs [ix|]]|] eqn:E; [| | lia].
    - lia.
    - destruct (HF fs None eq_refl) as [Hl HFs].
      pose proof (B0 fs HFs Hl). pose proof (B1 fs HFs Hl). pose proof (kix_runs_c_build first_key fs).
      unfold cols_entry_c, cols_pay_c. destruct (cols_pay fs (build_kindex first_key fs)); nia.
  Qed.

  Lemma rm_index_cols_c_le : forall (rcs : list (rel * list nat)) m, mbd ct sz A L MCc sg KS m ->
    (forall rc, In rc rcs -> snd rc = [0; 1] /\ In (VStr (fst rc)) KS) ->
    rm_index_cols_c rcs m <= 1 + list_sum (map (fun rc => 2 * MCc + 8 * (beval sg (ct (fst rc)) + 1) * (FS L (beval sg (sz (fst rc))) + 9)) rcs).
  Proof.
    intros rcs m Hm Hr. unfold rm_index_cols_c.
    apply (fold_c_le (fun m0 => mbd ct sz A L MCc sg KS m0)); [| exact Hm].
    intros m0 [r cs] H0 Hin. destruct (Hr (r, cs) Hin) as [Ec Kr]. cbn [fst snd] in *. subst cs. split.
    - destruct H0 as [Hk [W [HMC Hrel]]]. split; [apply keys_in_index_cols1, Hk |].
      split; [apply rm_wfs_index_cols1, W |]. split; [exact HMC |]. intros x. rewrite rm_get_index_cols1. apply Hrel.
    - apply rm_index_cols1_c_le; assumption.
  Qed.
End Stratum.

(** A non-recursive stratum: its rules [sp_rules sp], each with its bound
    [rb r] given its [logk] symbol [lg r], and [lgs] for [logk] of the
    number of facts they make. *)
(** Keys are kept by what leaves a relation's facts alone. *)
Lemma kfun_index : forall kz rels m, kfun kz m -> kfun kz (rm_index rels m).
Proof. intros kz rels m H r K f g HK Hf Hg. rewrite rm_get_index in Hf, Hg. apply (H r K f g HK Hf Hg). Qed.

Lemma kfun_add_other : forall kz nd m, kfun kz m -> (forall f K, In f nd -> ~ In K (kz (fst f))) -> kfun kz (rm_add nd m).
Proof.
  intros kz nd m H Hnd r K f g HK Hf Hg.
  assert (Ho : forall f0, In f0 nd -> fst f0 <> r) by (intros f0 Hf0 E; apply (Hnd f0 K Hf0); rewrite E; exact HK).
  rewrite rm_get_add_other in Hf, Hg by exact Ho. apply (H r K f g HK Hf Hg).
Qed.

Lemma kfun_clear : forall kz rs m, kfun kz m -> kfun kz (rm_clear rs m).
Proof.
  intros kz rs m H r K f g HK Hf Hg. rewrite rm_get_clear in Hf, Hg. destruct (mem r rs); [destruct Hf |].
  apply (H r K f g HK Hf Hg).
Qed.

(** Column shapes likewise: kept by what leaves a relation's facts alone. *)
Lemma cfits_index : forall cols sg rels m, cfits cols sg m -> cfits cols sg (rm_index rels m).
Proof. intros cols sg rels m H r f Hf. rewrite rm_get_index in Hf. apply (H r f Hf). Qed.

Lemma cfits_clear : forall cols sg rs m, cfits cols sg m -> cfits cols sg (rm_clear rs m).
Proof. intros cols sg rs m H r f Hf. rewrite rm_get_clear in Hf. destruct (mem r rs); [destruct Hf | apply (H r f Hf)]. Qed.

Lemma cfits_add : forall cols sg nd m, rm_wfs m -> cfits cols sg m ->
  (forall f, In f nd -> forall k v, nth_error (snd f) k = Some v -> fits sg v (cols (fst f) k)) -> cfits cols sg (rm_add nd m).
Proof.
  intros cols sg nd m W H Hnd r f Hf. apply in_rm_add in Hf; [| exact (rm_wfs_wf _ W)].
  destruct Hf as [Hf | [Hf Ef]]; [apply (H r f Hf) | rewrite <- Ef; apply (Hnd f Hf)].
Qed.

(** Domains likewise. *)
Lemma dfits_index : forall D sg rels m, dfits D sg m -> dfits D sg (rm_index rels m).
Proof. intros D sg rels m H r k. destruct (H r k) as [Lv [L1 L2]]. exists Lv. split; [exact L1 |]. intros f v Hf. rewrite rm_get_index in Hf. apply L2, Hf. Qed.

Lemma dfits_clear : forall D sg rs m, dfits D sg m -> dfits D sg (rm_clear rs m).
Proof.
  intros D sg rs m H r k. destruct (H r k) as [Lv [L1 L2]]. exists Lv. split; [exact L1 |].
  intros f v Hf. rewrite rm_get_clear in Hf. destruct (mem r rs); [destruct Hf | apply L2, Hf].
Qed.

Lemma nodup_const_le1 : forall {X : Type} (l : list X) (c : X), NoDup l -> (forall a, In a l -> a = c) -> length l <= 1.
Proof.
  intros X [|a [|b l]] c Nd H; cbn; try lia. exfalso.
  assert (a = b) by (rewrite (H a (or_introl eq_refl)), (H b (or_intror (or_introl eq_refl))); reflexivity). subst b.
  inversion Nd as [|a' l' Hn _]; subst. apply Hn. left. reflexivity.
Qed.

Lemma nodup_unique_le1 : forall {X : Type} (l : list X), NoDup l ->
  (forall a b, In a l -> In b l -> a = b) -> length l <= 1.
Proof.
  intros X [|a l] Nd H; [cbn; lia |]. apply (nodup_const_le1 (a :: l) a Nd).
  intros b Hb. apply H; [exact Hb | left; reflexivity].
Qed.

Theorem stratum_le : forall ct sz ct' sz' kz cols dm dm' A L MCc n sg KS sp m rb lg lgs fuel,
  (forall k, In k KS -> vsize k <= L) ->
  mbd ct sz A L MCc sg KS m -> msorted m -> kfun kz m -> cfits cols sg m -> dfits dm sg m ->
  (* a head's keys: aggregates, singleton columns, or structural dependencies *)
  (forall h K, In h (sp_heads sp) -> In K (kz h) ->
     (exists r e, (forall r', In r' (sp_rules sp) -> head r' = h -> r' = r) /\ ragg r = Some e /\ K = seq 0 (length (head_args r))) \/
     (* or a head of one column *)
     (K = [0] /\ forall r', In r' (sp_rules sp) -> head r' = h -> ragg r' = None /\ length (head_args r') = 1) \/
     (exists r, (forall r', In r' (sp_rules sp) -> head r' = h -> r' = r) /\ dep_rule kz r K = true)) -> sp_own sp = false ->
  (forall h, In h (sp_heads sp) -> rm_get m (VStr h) = []) ->
  (forall r, In r (sp_rules sp) -> rbound ct sz kz cols dm A L MCc n (lg r) r = Some (rb r)) ->
  (forall r, In r (sp_rules sp) -> logk (beval sg (rsols ct sz kz cols A L MCc n r)) <= beval sg (lg r)) ->
  (forall r, In r (sp_rules sp) ->
     (forall x, In x (body_rels (body r)) -> In (VStr x) KS) /\ In (head r) (sp_heads sp) /\
     In (VStr (head r)) KS /\ length (head_args r) + 1 <= A) ->
  (forall x, In x (sp_ix sp) -> In (VStr x) KS) ->
  (forall rc, In rc (sp_cix sp) -> snd rc = [0; 1] /\ In (VStr (fst rc)) KS) ->
  (forall x, bfresh n (sz x) = true) -> (forall x k, sfresh n (cols x k) = true) ->
  let rcost := fun r => let '(c, _, _) := rb r in beval sg c in
  let rcnt := fun r => let '(_, k, _) := rb r in beval sg k in
  let rsz := fun r => let '(_, _, z) := rb r in beval sg z in
  let NF := list_sum (map rcnt (sp_rules sp)) in
  let FO := FS L (lmax rsz (sp_rules sp)) in
  let rdom := fun r k => match csrc r k with Some (x, j) => beval sg (dm x j) | None => rcnt r end in
  logk NF <= beval sg lgs ->
  (forall x, ~ In x (sp_heads sp) -> beval sg (ct x) <= beval sg (ct' x) /\ beval sg (sz x) <= beval sg (sz' x)) ->
  (forall h, In h (sp_heads sp) ->
     (list_sum (map rcnt (filter (fun r => String.eqb (head r) h) (sp_rules sp))) <= beval sg (ct' h) \/
      (* or a head of no columns: one fact at most *)
      (((forall r, In r (sp_rules sp) -> head r = h -> ragg r = None /\ head_args r = []) \/
        dep_head kz (sp_rules sp) h [] = true) /\ 1 <= beval sg (ct' h))) /\
     forall r, In r (sp_rules sp) -> head r = h -> rsz r <= beval sg (sz' h)) ->
  (* a head's column shapes cover what its rules put there *)
  (forall r, In r (sp_rules sp) -> forall k v, vsize v <= rsz r ->
     (k < length (head_args r) -> fits sg v (rcol cols n r k)) ->
     (k = length (head_args r) -> fits sg v (racol ct sz kz cols A L MCc n r)) -> fits sg v (cols (head r) k)) ->
  (* and its domains its rules' *)
  (forall x k, ~ In x (sp_heads sp) -> beval sg (dm x k) <= beval sg (dm' x k)) ->
  (forall h k, In h (sp_heads sp) -> k < A -> list_sum (map (fun r => rdom r k) (filter (fun r => String.eqb (head r) h) (sp_rules sp))) <= beval sg (dm' h k)) ->
  stratum_c sp (map compile_rule (sp_rules sp)) m <=
    1 + list_sum (map (fun r => 2 * MCc + 3 * (beval sg (ct r) + 1) * (FS L (beval sg (sz r)) + 6)) (sp_ix sp)) +
    (1 + list_sum (map (fun rc => 2 * MCc + 8 * (beval sg (ct (fst rc)) + 1) * (FS L (beval sg (sz (fst rc))) + 9)) (sp_cix sp))) + 1 +
    list_sum (map (fun r => rcost r + rcnt r) (sp_rules sp)) +
    (6 * (FO + 1) * beval sg lgs * (NF + 1) + (NF + 1) * (L + 3) + 1 + NF * (2 * MCc + 1 + 2 * (FO + 1))) /\
  stratum_mp (S fuel) sp (map compile_rule (sp_rules sp)) m =
    Some (rm_add (flat_map (plan_out (sp_index sp m)) (map compile_rule (sp_rules sp))) (sp_index sp m)) /\
  mbd ct' sz' A L MCc sg KS
    (rm_add (flat_map (plan_out (sp_index sp m)) (map compile_rule (sp_rules sp))) (sp_index sp m)) /\
  msorted (rm_add (flat_map (plan_out (sp_index sp m)) (map compile_rule (sp_rules sp))) (sp_index sp m)) /\
  kfun kz (rm_add (flat_map (plan_out (sp_index sp m)) (map compile_rule (sp_rules sp))) (sp_index sp m)) /\
  cfits cols sg (rm_add (flat_map (plan_out (sp_index sp m)) (map compile_rule (sp_rules sp))) (sp_index sp m)) /\
  dfits dm' sg (rm_add (flat_map (plan_out (sp_index sp m)) (map compile_rule (sp_rules sp))) (sp_index sp m)).
Proof.
  intros ct sz ct' sz' kz cols dm dm' A L MCc n sg KS sp m rb lg lgs fuel HKL Hm Hs Hkf Hcf Hdf Hkh Hown Hempty Hrb Hlg Hr Hix Hcix Hz Hcsf
    rcost rcnt rsz NF FO rdom Hlgs Hold Hnew Hch Hdo Hdn.
  set (m1 := sp_index sp m).
  assert (Hm1 : mbd ct sz A L MCc sg KS m1) by (apply mbd_sp_index; [intros rc Hrc; apply (Hcix rc Hrc) | exact Hm]).
  pose proof Hm1 as [Hk1 [W1 [HMC1 Hrel1]]].
  set (outs := flat_map (plan_out m1) (map compile_rule (sp_rules sp))).
  (* each rule *)
  assert (Hpo : forall r, In r (sp_rules sp) ->
    plan_out_c m1 (compile_rule r) <= rcost r /\ length (plan_out m1 (compile_rule r)) <= rcnt r /\
    forall f, In f (plan_out m1 (compile_rule r)) ->
      fst f = head r /\ length (snd f) <= length (head_args r) + 1 /\ vlsize (snd f) <= rsz r /\
      (forall k v, nth_error (snd f) k = Some v -> k < length (head_args r) -> fits sg v (rcol cols n r k)) /\
      (ragg r = None -> length (snd f) = length (head_args r)) /\
      forall v, nth_error (snd f) (length (head_args r)) = Some v -> fits sg v (racol ct sz kz cols A L MCc n r)).
  { intros r Hin. destruct (rb r) as [[c k] z] eqn:Erb.
    pose proof (Hrb r Hin) as Hb. rewrite Erb in Hb.
    destruct (Hr r Hin) as [Hbr _].
    pose proof (plan_out_le ct sz kz cols dm A L MCc n sg r KS m1 (lg r) c k z Hb Hm1 (fun x => sorted_nodup _ (msorted_sp_index sp m Hs x))
                  (kfun_sp_index kz sp m Hkf) (cfits_sp_index cols sg sp m Hcf) (dfits_sp_index dm sg sp m Hdf) HKL Hbr Hz Hcsf (Hlg r Hin)) as H.
    unfold rcost, rcnt, rsz. rewrite Erb. exact H. }
  assert (Houts : forall f, In f outs -> exists r, In r (sp_rules sp) /\ In f (plan_out m1 (compile_rule r))).
  { intros f Hf. unfold outs in Hf. rewrite flat_map_map in Hf. apply in_flat_map in Hf as [r [Hr' Hf]]. exists r. auto. }
  assert (Lo : length outs <= NF).
  { unfold outs, NF. rewrite flat_map_map, length_flat_map. apply list_sum_le. intros r Hin. apply (Hpo r Hin). }
  assert (Fo : fbd FO outs).
  { intros [fr fvs] Hf. destruct (Houts _ Hf) as [r [Hin Hf']]. destruct (Hpo r Hin) as [_ [_ Ho]].
    destruct (Ho _ Hf') as [Ef [Lf [Vf _]]]. destruct (Hr r Hin) as [_ [_ [Kh Ah]]]. cbn [fst snd] in *. subst fr.
    pose proof (HKL _ Kh) as HL. cbn [vsize] in HL.
    eapply Nat.le_trans; [apply fsize_le with (L := L) (z := rsz r); cbn [fst snd]; [lia | exact Vf] |].
    apply FS_mono, lmax_in, Hin. }
  assert (Ko : forall f, In f outs -> In (VStr (fst f)) KS).
  { intros f Hf. destruct (Houts f Hf) as [r [Hin Hf']]. destruct (Hpo r Hin) as [_ [_ Ho]].
    destruct (Ho f Hf') as [Ef _]. rewrite Ef. apply (Hr r Hin). }
  assert (Eo : forall f, In f outs -> rm_get m1 (VStr (fst f)) = []).
  { intros f Hf. destruct (Houts f Hf) as [r [Hin Hf']]. destruct (Hpo r Hin) as [_ [_ Ho]].
    destruct (Ho f Hf') as [Ef _]. rewrite Ef. unfold m1. rewrite rm_get_sp_index. apply Hempty, (Hr r Hin). }
  split; [| split; [| split; [| split; [| split; [| split]]]]].
  - (* the cost *)
    unfold stratum_c. fold m1. fold outs.
    pose proof (rm_index_c_le' ct sz A L MCc sg KS HKL (sp_ix sp) m Hm Hix) as Ci.
    pose proof (rm_index_cols_c_le ct sz A L MCc sg KS HKL (sp_cix sp) (rm_index (sp_ix sp) m) (mbd_index ct sz A L MCc sg KS (sp_ix sp) m Hm) Hcix) as Cc.
    assert (Cr : list_sum (map (fun pr => plan_out_c m1 pr + length (plan_out m1 pr)) (map compile_rule (sp_rules sp))) <=
                 list_sum (map (fun r => rcost r + rcnt r) (sp_rules sp))).
    { rewrite map_map. apply list_sum_le. intros r Hin. destruct (Hpo r Hin) as [C1 [C2 _]]. lia. }
    assert (Ho0 : forall f, In f outs -> length (rm_get m1 (VStr (fst f))) <= 0 /\ fbd FO (rm_get m1 (VStr (fst f)))).
    { intros f Hf. rewrite (Eo f Hf). split; [cbn; lia | intros g []]. }
    pose proof (rm_add_c_le KS L HKL FO 0 outs m1 Hk1 Ko Fo Ho0) as Ca.
    assert (logk (length outs) <= beval sg lgs) by (eapply Nat.le_trans; [apply logk_mono, Lo | exact Hlgs]).
    assert (6 * (FO + 1) * logk (length outs) * (length outs + 1) <= 6 * (FO + 1) * beval sg lgs * (NF + 1))
      by (apply Nat.mul_le_mono; [apply Nat.mul_le_mono_l; assumption | lia]).
    assert ((length outs + 1) * (L + 3) <= (NF + 1) * (L + 3)) by (apply Nat.mul_le_mono_r; lia).
    assert (length outs * (2 * MC KS L + 1 + (0 + 2) * (FO + 1)) <= NF * (2 * MCc + 1 + 2 * (FO + 1)))
      by (apply Nat.mul_le_mono; lia).
    lia.
  - unfold stratum_mp. rewrite Hown. reflexivity.
  - (* the new map's bounds *)
    split; [apply keys_in_add_facts; [exact Hk1 | exact Ko] |]. split; [apply rm_wfs_add, W1 |]. split; [exact HMC1 |].
    intros x. destruct (in_dec string_dec x (sp_heads sp)) as [Hh | Hh].
    + destruct (rm_add_count outs m1 x (msorted_sp_index _ _ Hs x)) as [_ Lc].
      unfold m1 in Lc at 2. rewrite rm_get_sp_index, (Hempty x Hh) in Lc. cbn [length] in Lc.
      destruct (Hnew x Hh) as [Nc Nz]. split.
      * destruct Nc as [Nc | [Har0 N1]].
        2: { destruct Har0 as [Har0 | Hdep].
             2: { destruct (dep_head_spec _ _ _ _ Hdep) as [r [Honly Hdep']].
                  assert (Fr : forall f0, In f0 (rm_get (rm_add outs m1) (VStr x)) -> In f0 (plan_out m1 (compile_rule r))).
                  { intros f0 Hf0. apply in_rm_add in Hf0; [| exact (rm_wfs_wf _ W1)]. destruct Hf0 as [Hf0 | [Hf0 Ef0]].
                    - unfold m1 in Hf0. rewrite rm_get_sp_index, (Hempty x Hh) in Hf0. destruct Hf0.
                    - destruct (Houts f0 Hf0) as [r0 [Hin Hf0']]. destruct (Hpo r0 Hin) as [_ [_ Ho]].
                      destruct (Ho f0 Hf0') as [Ef' _]. rewrite (Honly r0 Hin ltac:(rewrite <- Ef'; exact Ef0)) in Hf0'. exact Hf0'. }
                  eapply Nat.le_trans; [apply nodup_unique_le1 | exact N1].
                  - exact (sorted_nodup _ (proj1 (rm_add_count outs m1 x (msorted_sp_index _ _ Hs x)))).
                  - intros f g Hf Hg. exact (dep_rule_sound kz r [] m1 f g Hdep' W1 (kfun_sp_index kz sp m Hkf) (Fr f Hf) (Fr g Hg) eq_refl). }
             assert (Hall : forall f, In f (rm_get (rm_add outs m1) (VStr x)) -> f = (x, [])).
             { intros [fr fvs] Hf. apply in_rm_add in Hf; [| exact (rm_wfs_wf _ W1)]. destruct Hf as [Hf | [Hf Ef]].
               - unfold m1 in Hf. rewrite rm_get_sp_index, (Hempty x Hh) in Hf. destruct Hf.
               - destruct (Houts _ Hf) as [r [Hin Hf']]. destruct (Hpo r Hin) as [_ [_ Ho]].
                 destruct (Ho _ Hf') as [Efr [_ [_ [_ [Xf _]]]]]. cbn [fst snd] in *.
                 destruct (Har0 r Hin ltac:(rewrite <- Efr; exact Ef)) as [Ha0 Eh0].
                 specialize (Xf Ha0). rewrite Eh0 in Xf. destruct fvs; [| discriminate]. subst. reflexivity. }
             pose proof (sorted_nodup _ (proj1 (rm_add_count outs m1 x (msorted_sp_index _ _ Hs x)))) as Nd.
             exact (Nat.le_trans _ _ _ (nodup_const_le1 _ (x, []) Nd Hall) N1). }
        eapply Nat.le_trans; [exact Lc |]. eapply Nat.le_trans; [| exact Nc].
        unfold outs. rewrite flat_map_map, filter_flat_map_length.
        clear -Hpo. induction (sp_rules sp) as [|r rs IH]; [cbn; lia |].
        cbn [map filter]. rewrite lsum_cons. destruct (String.eqb (head r) x) eqn:Ehx.
        -- cbn [map]. rewrite lsum_cons.
           assert (length (filter (fun f => String.eqb (fst f) x) (plan_out m1 (compile_rule r))) <= rcnt r).
           { eapply Nat.le_trans; [apply filter_length_le |]. apply (Hpo r (or_introl eq_refl)). }
           specialize (IH (fun r0 H0 => Hpo r0 (or_intror H0))). lia.
        -- assert (length (filter (fun f => String.eqb (fst f) x) (plan_out m1 (compile_rule r))) = 0).
           { apply length_zero_iff_nil. apply filter_none. intros [fr fvs] Hf.
             destruct (Hpo r (or_introl eq_refl)) as [_ [_ Ho]]. destruct (Ho _ Hf) as [Ef _].
             cbn [fst] in *. subst fr. exact Ehx. }
           specialize (IH (fun r0 H0 => Hpo r0 (or_intror H0))). lia.
      * intros [fr fvs] Hf. apply in_rm_add in Hf; [| exact (rm_wfs_wf _ W1)].
        destruct Hf as [Hf | [Hf Ef]]; [unfold m1 in Hf; rewrite rm_get_sp_index, (Hempty x Hh) in Hf; contradiction |].
        cbn [fst] in Ef. subst x.
        destruct (Houts _ Hf) as [r [Hin Hf']]. destruct (Hpo r Hin) as [_ [_ Ho]].
        destruct (Ho _ Hf') as [Efr [Lf [Vf _]]]. destruct (Hr r Hin) as [_ [_ [Kh Ah]]]. cbn [fst snd] in *.
        split; [reflexivity |]. split; [lia |]. split; [rewrite Efr; pose proof (HKL _ Kh); cbn [vsize] in *; lia |].
        eapply Nat.le_trans; [exact Vf | apply Nz; [exact Hin | symmetry; exact Efr]].
    + rewrite rm_get_add_other.
      * unfold m1. rewrite rm_get_sp_index. destruct (Hrel1 x) as [Hn Hf]. unfold m1 in Hn, Hf. rewrite rm_get_sp_index in Hn, Hf.
        destruct (Hold x Hh) as [Oc Oz]. split; [lia |].
        intros f Hfi. destruct (Hf f Hfi) as [E1 [E2 [E3 E4]]]. split; [exact E1 |]. split; [exact E2 |]. split; [exact E3 |].
        lia.
      * intros [fr fvs] Hf Ef. destruct (Houts _ Hf) as [r [Hin Hf']]. destruct (Hpo r Hin) as [_ [_ Ho]].
        destruct (Ho _ Hf') as [Efr _]. cbn [fst] in *. apply Hh. rewrite <- Ef, Efr. apply (Hr r Hin).
  - apply msorted_add, msorted_sp_index, Hs.
  - (* keys: the stratum adds facts only to its heads, whose keys are an aggregate's *)
    intros x K f g HK Hf Hg Hp.
    destruct (in_dec string_dec x (sp_heads sp)) as [Hh | Hh].
    + destruct (Hkh x K Hh HK) as [[r [e [Hfl [Ha EK]]]] | [[EK Har] | [r [Hfl Hdep]]]].
      3: { assert (Fr : forall f0, In f0 (rm_get (rm_add outs m1) (VStr x)) -> In f0 (plan_out m1 (compile_rule r))).
           { intros f0 Hf0. apply in_rm_add in Hf0; [| exact (rm_wfs_wf _ W1)]. destruct Hf0 as [Hf0 | [Hf0 Ef0]].
             - unfold m1 in Hf0. rewrite rm_get_sp_index, (Hempty x Hh) in Hf0. destruct Hf0.
             - destruct (Houts f0 Hf0) as [r0 [Hin Hf0']]. destruct (Hpo r0 Hin) as [_ [_ Ho]].
               destruct (Ho f0 Hf0') as [Ef' _]. rewrite (Hfl r0 Hin ltac:(rewrite <- Ef'; exact Ef0)) in Hf0'. exact Hf0'. }
           exact (dep_rule_sound kz r K m1 f g Hdep W1 (kfun_sp_index kz sp m Hkf) (Fr f Hf) (Fr g Hg) Hp). }
      2: { subst K.
           assert (One : forall f0, In f0 (rm_get (rm_add outs m1) (VStr x)) -> fst f0 = x /\ length (snd f0) = 1).
           { intros f0 Hf0. apply in_rm_add in Hf0; [| exact (rm_wfs_wf _ W1)]. destruct Hf0 as [Hf0 | [Hf0 Ef0]].
             - unfold m1 in Hf0. rewrite rm_get_sp_index, (Hempty x Hh) in Hf0. destruct Hf0.
             - destruct (Houts f0 Hf0) as [r0 [Hin0 Hf0']]. destruct (Hpo r0 Hin0) as [_ [_ Ho]].
               destruct (Ho f0 Hf0') as [Ef' [_ [_ [_ [Xf _]]]]].
               destruct (Har r0 Hin0 ltac:(rewrite <- Ef'; exact Ef0)) as [Hn1 Hl1].
               split; [exact Ef0 | rewrite (Xf Hn1); exact Hl1]. }
           destruct (One f Hf) as [Ef Lf]. destruct (One g Hg) as [Eg Lg].
           destruct f as [fr [|a [|]]], g as [gr [|b [|]]]; cbn [fst snd length] in *; try lia.
           cbn [kproj map nth_error] in Hp. injection Hp as ->. subst. reflexivity. }
      subst K.
      assert (Hcp : copy_of r = None).
      { destruct (copy_of r) as [[y j]|] eqn:E; [| reflexivity]. destruct (copy_of_spec r y j E) as [Ha' _]. congruence. }
      assert (Fr : forall f0, In f0 (rm_get (rm_add outs m1) (VStr x)) -> In f0 (plan_out m1 (compile_rule r))).
      { intros f0 Hf0. apply in_rm_add in Hf0; [| exact (rm_wfs_wf _ W1)]. destruct Hf0 as [Hf0 | [Hf0 Ef0]].
        - unfold m1 in Hf0. rewrite rm_get_sp_index, (Hempty x Hh) in Hf0. destruct Hf0.
        - destruct (Houts f0 Hf0) as [r0 [Hin0 Hf0']]. destruct (Hpo r0 Hin0) as [_ [_ Ho]]. destruct (Ho f0 Hf0') as [Ef' _].
          rewrite (Hfl r0 Hin0 ltac:(rewrite <- Ef'; exact Ef0)) in Hf0'. exact Hf0'. }
      exact (agg_key_fun r m1 e Hcp Ha f g (Fr f Hf) (Fr g Hg) Hp).
    + assert (Hox : forall f0, In f0 outs -> fst f0 <> x).
      { intros f0 Hf0 E. destruct (Houts f0 Hf0) as [r [Hin Hf']]. destruct (Hpo r Hin) as [_ [_ Ho]].
        destruct (Ho f0 Hf') as [Ef _]. apply Hh. rewrite <- E, Ef. apply (Hr r Hin). }
      rewrite rm_get_add_other in Hf, Hg by exact Hox. exact (kfun_sp_index kz sp m Hkf x K f g HK Hf Hg Hp).
  - (* columns: each rule's outputs fit its head's shapes *)
    apply cfits_add; [apply W1 | apply cfits_sp_index, Hcf |]. intros f Hf k v Hk.
    destruct (Houts f Hf) as [r [Hin Hf']]. destruct (Hpo r Hin) as [_ [_ Ho]]. destruct (Ho f Hf') as [Ef [_ [Vf [Cf [_ Af]]]]].
    rewrite Ef. apply (Hch r Hin k v); [apply (vl_le _ _ Vf), (nth_error_In _ _ Hk) | intros Hlt; apply (Cf k v Hk Hlt) | intros ->; apply (Af v Hk)].
  - (* domains: a head's values are its rules', each from its source column or one per fact *)
    intros x k. destruct (in_dec string_dec x (sp_heads sp)) as [Hh | Hh].
    + destruct (Nat.lt_ge_cases k A) as [HkA | HkA].
      2: { (* past every head's arity: no values *)
           exists []. split; [cbn; lia |]. intros f v Hf Hv. exfalso.
           apply in_rm_add in Hf; [| exact (rm_wfs_wf _ W1)]. destruct Hf as [Hf | [Hf Ef]].
           - unfold m1 in Hf. rewrite rm_get_sp_index, (Hempty x Hh) in Hf. destruct Hf.
           - destruct (Houts f Hf) as [r [Hin Hf']]. destruct (Hpo r Hin) as [_ [_ Ho]]. destruct (Ho f Hf') as [_ [Lf _]].
             destruct (Hr r Hin) as [_ [_ [_ Ah]]].
             assert (k < length (snd f)) by (apply nth_error_Some; rewrite Hv; discriminate). lia. }
      assert (Gen : forall rs, (forall r, In r rs -> In r (sp_rules sp)) -> exists Lv : list value,
          length Lv <= list_sum (map (fun r => rdom r k) rs) /\
          forall r f v, In r rs -> In f (plan_out m1 (compile_rule r)) -> nth_error (snd f) k = Some v -> In v Lv).
      { induction rs as [|r rs IH]; intros Hsub.
        - exists []. split; [cbn; lia | intros r f v []].
        - destruct (IH (fun r0 H0 => Hsub r0 (or_intror H0))) as [Lt [Lt1 Lt2]].
          assert (Hd : exists Lr : list value, length Lr <= rdom r k /\
                    forall f v, In f (plan_out m1 (compile_rule r)) -> nth_error (snd f) k = Some v -> In v Lr).
          { unfold rdom. destruct (csrc r k) as [[y j]|] eqn:Hc.
            - destruct (Hdf y j) as [Lr [Lr1 Lr2]]. exists Lr. split; [exact Lr1 |].
              intros f v Hf Hv. destruct (csrc_ok r m1 k y j f v W1 Hc Hf Hv) as [g [Hg Hgj]].
              apply (Lr2 g v); [unfold m1 in Hg; rewrite rm_get_sp_index in Hg; exact Hg | exact Hgj].
            - exists (map (fun f => nth k (snd f) VUnit) (plan_out m1 (compile_rule r))).
              split; [rewrite length_map; apply (Hpo r (Hsub r (or_introl eq_refl))) |].
              intros f v Hf Hv. apply in_map_iff. exists f. split; [apply nth_error_nth; exact Hv | exact Hf]. }
          destruct Hd as [Lr [Lr1 Lr2]]. exists (Lr ++ Lt). split; [rewrite length_app; cbn [map]; rewrite lsum_cons; lia |].
          intros r0 f v [<- | Hr0] Hf Hv; apply in_or_app; [left; exact (Lr2 f v Hf Hv) | right; exact (Lt2 r0 f v Hr0 Hf Hv)]. }
      destruct (Gen (filter (fun r => String.eqb (head r) x) (sp_rules sp)) (fun r H0 => proj1 (proj1 (filter_In _ _ _) H0)))
        as [Lv [Lv1 Lv2]].
      exists Lv. split; [eapply Nat.le_trans; [exact Lv1 | exact (Hdn x k Hh HkA)] |].
      intros f v Hf Hv. apply in_rm_add in Hf; [| exact (rm_wfs_wf _ W1)]. destruct Hf as [Hf | [Hf Ef]].
      * unfold m1 in Hf. rewrite rm_get_sp_index, (Hempty x Hh) in Hf. destruct Hf.
      * destruct (Houts f Hf) as [r [Hin Hf']]. destruct (Hpo r Hin) as [_ [_ Ho]]. destruct (Ho f Hf') as [Efr _].
        apply (Lv2 r f v); [apply filter_In; split; [exact Hin | apply String.eqb_eq; rewrite <- Efr; exact Ef] | exact Hf' | exact Hv].
    + destruct (Hdf x k) as [Lv [Lv1 Lv2]]. exists Lv. split; [eapply Nat.le_trans; [exact Lv1 | exact (Hdo x k Hh)] |].
      assert (Hox : forall f0, In f0 outs -> fst f0 <> x).
      { intros f0 Hf0 E. destruct (Houts f0 Hf0) as [r [Hin Hf']]. destruct (Hpo r Hin) as [_ [_ Ho]].
        destruct (Ho f0 Hf') as [Ef _]. apply Hh. rewrite <- E, Ef. apply (Hr r Hin). }
      intros f v Hf Hv. rewrite rm_get_add_other in Hf by exact Hox. unfold m1 in Hf. rewrite rm_get_sp_index in Hf. exact (Lv2 f v Hf Hv).
Qed.
