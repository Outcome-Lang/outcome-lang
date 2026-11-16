(** * Recursive strata on retained per-relation indexes

    [IdMap.istratum] saturates a recursive stratum from one flat, sorted list
    of every relation the stratum touches: each tick it concatenates and
    normalizes those relations, partitions them again by relation, rebuilds or
    compares their first-key indexes, checks sortedness, splits frozen from
    own facts, and at the end merges the derived facts back into the frozen
    ones only to filter them out again. All of that is linear in the state
    the stratum reads, however few facts a request derives.

    Here the same rounds ([Plan.sat_split_x]'s, rule by rule) run on an index
    assembled from one retained part per relation. A part ([rpart]) is a
    relation's fact list with what was checked and built from it: that the
    list is strictly sorted and holds only that relation's facts, and its
    first-key index. A part is reused when the relation's list is the same
    ([SecondaryIndex.secondary_same]: physically identical in the extracted
    code, else structurally equal), so an unchanged relation costs nothing.
    The frozen facts are never listed: every compiled rule of the stratum
    reads frozen relations through the index only ([Plan.sr_lean], checked),
    and the facts derived are exactly the saturation's own part.

    [istratum_rec_eq]: when this path answers, its answer is
    [IdMap.istratum]'s, fuel and failure included. The retained parts are
    bounded ([rpart_get_bounded]): at most [rec_limit] entries and [budget]
    row references. A part carries its own proofs, so a cache needs no
    invariant and any cache value is safe. *)
From Stdlib Require Import String List Bool Arith Lia Sorting.Sorted.
From OC Require Import Types Order Expr Rules Safety Incr IncrProof Plan IvmTick IdMap IncrMemo SecondaryIndex.
Import ListNotations.
Open Scope list_scope.

(** ** Rounds that never list the frozen facts *)

Definition contrib_o (ix : index) (delta : option db) (own : db) (s : srule) : option db :=
  match delta with
  | None => Some (xout ix own (sr_x s))
  | Some dl => if sr_frozen s then None else Some (xout ix (if sr_linear s then dl else own) (sr_x s))
  end.

Fixpoint sat_own (fuel : nat) (ix : index) (srs : list srule) (delta : option db) (own : db) : option db :=
  match fuel with
  | O => None
  | S n =>
      let '(own', ch, nd) := fold_left (sn_stepx (contrib_o ix delta own)) srs (own, false, []) in
      if ch then sat_own n ix srs (Some nd) own' else Some own
  end.

Lemma contrib_o_eq : forall ix frz delta own s, sr_lean s = true ->
  contrib_x ix frz delta own s = contrib_o ix delta own s.
Proof. intros ix frz delta own s H. unfold contrib_x, contrib_o. cbv zeta. rewrite H. reflexivity. Qed.

Lemma fold_sn_ext : forall (c c' : srule -> option db) l st, (forall s, In s l -> c s = c' s) ->
  fold_left (sn_stepx c) l st = fold_left (sn_stepx c') l st.
Proof.
  intros c c'. induction l as [|a l IH]; intros st H; [reflexivity |]. cbn [fold_left].
  replace (sn_stepx c st a) with (sn_stepx c' st a)
    by (unfold sn_stepx; rewrite (H a (or_introl eq_refl)); reflexivity).
  apply IH. intros s Hs. apply H. right. exact Hs.
Qed.

Lemma sat_own_split : forall fuel ix srs frz delta own, forallb sr_lean srs = true ->
  sat_split_x fuel ix srs frz delta own = option_map (fun o => fst (merge o frz)) (sat_own fuel ix srs delta own).
Proof.
  induction fuel as [|n IH]; intros ix srs frz delta own H; [reflexivity |].
  cbn [sat_split_x sat_own].
  rewrite (fold_sn_ext (contrib_x ix frz delta own) (contrib_o ix delta own) srs)
    by (intros s Hs; apply contrib_o_eq; rewrite forallb_forall in H; apply H, Hs).
  destruct (fold_left _ srs _) as [[own' ch] nd]. destruct ch; [apply IH, H | reflexivity].
Qed.

Lemma sn_stepx_sorted : forall c st s, StronglySorted flt (fst (fst st)) ->
  StronglySorted flt (fst (fst (sn_stepx c st s))).
Proof.
  intros c [[l ch] nd] s H. unfold sn_stepx. destruct (c s) as [x|]; [| exact H].
  cbn [fst] in H. pose proof (merge_sorted (norm x) l (proj2 (norm_spec x)) H) as M. cbv zeta.
  destruct (merge (norm x) l) as [l' ch']. exact M.
Qed.

Lemma fold_sn_sorted : forall c l st, StronglySorted flt (fst (fst st)) ->
  StronglySorted flt (fst (fst (fold_left (sn_stepx c) l st))).
Proof.
  intros c. induction l as [|a l IH]; intros st H; [exact H |]. cbn [fold_left]. apply IH, sn_stepx_sorted, H.
Qed.

Lemma sat_own_sorted : forall fuel ix srs delta own o, StronglySorted flt own ->
  sat_own fuel ix srs delta own = Some o -> StronglySorted flt o.
Proof.
  induction fuel as [|n IH]; intros ix srs delta own o S E; [discriminate |]. cbn [sat_own] in E.
  pose proof (fold_sn_sorted (contrib_o ix delta own) srs (own, false, []) S) as F.
  destruct (fold_left _ srs _) as [[own' ch] nd]. cbn [fst] in F.
  destruct ch; [exact (IH _ _ _ _ _ F E) | injection E as <-; exact S].
Qed.

(** ** The rounds see an index only through its lookups *)

Definition ix_same (a b : index) : Prop :=
  ix_srels a = ix_srels b /\ forall r, RMap.find (VStr r) (ix_map a) = RMap.find (VStr r) (ix_map b).

Lemma xcands_same : forall ia ib d sv r k sr, ix_same ia ib -> xcands ia d sv r k sr = xcands ib d sv r k sr.
Proof. intros ia ib d sv r k sr [_ H]. unfold xcands, rel_find, rm_get. rewrite (H r). reflexivity. Qed.

Lemma xexec_same : forall ia ib d, ix_same ia ib -> forall p sv, xexec ia d p sv = xexec ib d p sv.
Proof.
  intros ia ib d H. induction p as [|st p IH]; intros sv; [reflexivity |].
  destruct st as [r k sr os | r k sr os | e | e | e]; cbn [xexec].
  - rewrite (xcands_same ia ib d sv r k sr H). apply flat_map_ext. intros f.
    destruct (String.eqb (fst f) r); [| reflexivity]. destruct (exec_cols os sv (snd f)); [apply IH | reflexivity].
  - rewrite (xcands_same ia ib d sv r k sr H). destruct (existsb _ _); [reflexivity | apply IH].
  - destruct (ceval sv e); [apply IH | reflexivity].
  - destruct (ceval sv e) as [v|]; [| reflexivity]. destruct v; try reflexivity.
    match goal with |- (if ?c then _ else _) = _ => destruct c end; [apply IH | reflexivity].
  - destruct (ceval sv e); [| reflexivity]. apply flat_map_ext. intros x. apply IH.
Qed.

Lemma xout_same : forall ia ib src xr, ix_same ia ib -> xout ia src xr = xout ib src xr.
Proof.
  intros ia ib src xr H. unfold xout. destruct (copy_of (xr_rule xr)) as [[x n]|].
  - unfold copy_out_ix, rel_find, rm_get. destruct H as [Hs Hf]. rewrite Hs, (Hf x). reflexivity.
  - rewrite (xexec_same ia ib src H). reflexivity.
Qed.

Lemma contrib_o_same : forall ia ib delta own s, ix_same ia ib -> contrib_o ia delta own s = contrib_o ib delta own s.
Proof.
  intros ia ib delta own s H. unfold contrib_o.
  destruct delta; [destruct (sr_frozen s); [reflexivity |] |]; rewrite (xout_same ia ib _ _ H); reflexivity.
Qed.

Lemma sat_own_same : forall fuel ia ib srs delta own, ix_same ia ib ->
  sat_own fuel ia srs delta own = sat_own fuel ib srs delta own.
Proof.
  induction fuel as [|n IH]; intros ia ib srs delta own H; [reflexivity |]. cbn [sat_own].
  rewrite (fold_sn_ext (contrib_o ia delta own) (contrib_o ib delta own) srs)
    by (intros s _; apply contrib_o_same, H).
  destruct (fold_left _ srs _) as [[own' ch] nd]. destruct ch; [apply IH, H | reflexivity].
Qed.

(** ** What [build_index] holds for a sorted list *)

(** The facts of relation [r], in order. *)
Definition slice (r : rel) (d : db) : db := filter (fun f => String.eqb (fst f) r) d.

(* [fst f] of a fact elaborates at [string] or at [rel]: find the test in the goal. *)
Local Ltac deqb E := match goal with |- context [String.eqb ?a ?b] => destruct (String.eqb a b) eqn:E end.

Local Lemma flt_rel : forall f g, flt f g -> value_cmp (rel_key f) (rel_key g) <> Gt.
Proof.
  intros [r a] [s b] H. unfold flt, fact_cmp, fact_cmp_def in H. unfold rel_key. cbn [fst value_cmp] in *.
  destruct (str_cmp r s); congruence.
Qed.

Local Lemma runs_nonempty : forall key d k fs, In (k, fs) (key_runs key d) -> fs <> [].
Proof.
  intros key. induction d as [|g d IH]; intros k fs Hin; [contradiction |].
  rewrite key_runs_cons in Hin. destruct (key_runs key d) as [|[k0 fs0] rs] eqn:E.
  - destruct Hin as [Hin | []]. injection Hin as _ <-. discriminate.
  - destruct (value_cmp (key g) k0).
    + destruct Hin as [Hin | Hin]; [injection Hin as _ <-; discriminate | apply (IH k fs); right; exact Hin].
    + destruct Hin as [Hin | Hin]; [injection Hin as _ <-; discriminate | apply (IH k fs Hin)].
    + destruct Hin as [Hin | Hin]; [injection Hin as _ <-; discriminate | apply (IH k fs Hin)].
Qed.

Local Lemma runs_keys : forall key d k fs, In (k, fs) (key_runs key d) -> exists f, In f fs /\ In f d /\ key f = k.
Proof.
  intros key d k fs H. destruct fs as [|f fs'] eqn:E; [exfalso; eapply runs_nonempty; eauto |].
  exists f. split; [left; reflexivity |].
  apply (proj1 (key_runs_spec key d k f)). exists (f :: fs'). split; [exact H | left; reflexivity].
Qed.

Local Lemma runs_rel_sorted : forall d, StronglySorted flt d -> StronglySorted klt (key_runs rel_key d).
Proof.
  induction d as [|f d IH]; intros Sd; [constructor |].
  inversion Sd as [|f' d' Sd' Fd]; subst. rewrite Forall_forall in Fd. specialize (IH Sd').
  rewrite key_runs_cons. destruct (key_runs rel_key d) as [|[k fs] rs] eqn:E.
  - repeat constructor.
  - assert (Hk : value_cmp (rel_key f) k <> Gt).
    { destruct (runs_keys rel_key d k fs ltac:(rewrite E; left; reflexivity)) as [g [_ [Hg Eg]]].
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

Local Lemma klt_nodup : forall l, StronglySorted klt l -> NoDup (map fst l).
Proof.
  induction l as [|x l IH]; intros S; [constructor |].
  inversion S as [|x' l' S' F]; subst. rewrite Forall_forall in F. cbn [map]. constructor; [| apply IH, S'].
  intros Hin. apply in_map_iff in Hin as [y [Ey Hy]]. pose proof (F y Hy) as Hl. unfold klt in Hl.
  rewrite Ey, value_cmp_refl in Hl. discriminate.
Qed.

Lemma filter_none : forall {A} (p : A -> bool) l, (forall x, In x l -> p x = false) -> filter p l = [].
Proof.
  intros A p l H. destruct (filter p l) as [|x t] eqn:E; [reflexivity |].
  assert (I : In x (filter p l)) by (rewrite E; left; reflexivity).
  apply filter_In in I as [I P]. rewrite (H x I) in P. discriminate.
Qed.

Lemma runs_absent : forall d r, ~ In (VStr r) (map fst (key_runs rel_key d)) -> slice r d = [].
Proof.
  intros d r H. apply filter_none. intros g Hg. cbv beta. deqb E; [| reflexivity].
  apply String.eqb_eq in E. exfalso. apply H.
  destruct (proj2 (key_runs_spec rel_key d (VStr r) g)) as [fs [I _]]; [split; [exact Hg | unfold rel_key; f_equal; exact E] |].
  apply in_map_iff. exists (VStr r, fs). split; [reflexivity | exact I].
Qed.

Lemma runs_slice : forall d r fs, NoDup (map fst (key_runs rel_key d)) ->
  In (VStr r, fs) (key_runs rel_key d) -> fs = slice r d.
Proof.
  induction d as [|f d IH]; intros r fs N I; [contradiction |].
  rewrite key_runs_cons in N, I. destruct (key_runs rel_key d) as [|[k0 fs0] rs] eqn:E.
  - destruct I as [I | []]. unfold rel_key in I. injection I as <- <-.
    unfold slice. cbn [filter]. rewrite String.eqb_refl. f_equal. symmetry. apply (runs_absent d (fst f)).
    rewrite E. intros [].
  - assert (Hother : forall k1 fs1, value_cmp (rel_key f) k0 <> Eq ->
        NoDup (map fst ((rel_key f, [f]) :: (k0, fs0) :: rs)) ->
        In (VStr r, fs) ((rel_key f, [f]) :: (k0, fs0) :: rs) -> k1 = k0 -> fs1 = fs0 -> fs = slice r (f :: d)).
    { intros k1 fs1 _ N' I' _ _. change (NoDup (rel_key f :: map fst ((k0, fs0) :: rs))) in N'. inversion N' as [|? ? Nk NL]; subst.
      destruct I' as [I' | I'].
      - unfold rel_key in I'. injection I' as <- <-. unfold slice. cbn [filter]. rewrite String.eqb_refl.
        f_equal. symmetry. apply (runs_absent d (fst f)). rewrite E. exact Nk.
      - unfold slice. cbn [filter]. deqb Er.
        + apply String.eqb_eq in Er. exfalso. apply Nk. change (In (rel_key f) (map fst ((k0, fs0) :: rs))).
          apply in_map_iff. exists (VStr r, fs).
          split; [cbn [fst]; unfold rel_key; f_equal; symmetry; exact Er | exact I'].
        + apply (IH r fs NL I'). }
    destruct (value_cmp (rel_key f) k0) eqn:C.
    + apply value_cmp_eq in C. cbn [map fst] in N. destruct I as [I | I].
      * injection I as Ek Ef. subst fs. rewrite Ek in C. unfold rel_key in C. injection C as C.
        unfold slice. cbn [filter]. deqb Er; [| apply String.eqb_neq in Er; exfalso; apply Er; exact C].
        f_equal. apply (IH r fs0); [exact N | left; rewrite Ek; reflexivity].
      * unfold slice. cbn [filter]. deqb Er.
        -- apply String.eqb_eq in Er. exfalso. inversion N as [|? ? Nk NL]. apply Nk.
           apply in_map_iff. exists (VStr r, fs). split; [| exact I].
           cbn [fst]. rewrite <- C. unfold rel_key. f_equal. symmetry. exact Er.
        -- apply (IH r fs N). right. exact I.
    + apply (Hother k0 fs0); [discriminate | exact N | exact I | reflexivity | reflexivity].
    + apply (Hother k0 fs0); [discriminate | exact N | exact I | reflexivity | reflexivity].
Qed.

Lemma find_fold_put_notin : forall L m k, ~ In k (map fst L) ->
  RMap.find k (fold_left rm_put L m) = RMap.find k m.
Proof.
  induction L as [|[k0 fs0] L IH]; intros m k H; [reflexivity |]. cbn [fold_left].
  rewrite IH by (intros C; apply H; right; exact C).
  unfold rm_put. cbn [fst snd]. rewrite RMapF.add_neq_o; [reflexivity |]. intros C. apply H. left. exact C.
Qed.

Lemma find_fold_put_in : forall L m k fs, NoDup (map fst L) -> In (k, fs) L -> RMap.find k m = None ->
  RMap.find k (fold_left rm_put L m) = Some (Rows fs, None).
Proof.
  induction L as [|[k0 fs0] L IH]; intros m k fs N I Hm; [contradiction |].
  cbn [fold_left]. cbn [map fst] in N. inversion N as [|? ? Nk NL]; subst.
  destruct I as [I | I].
  - injection I as -> ->. rewrite find_fold_put_notin by exact Nk.
    unfold rm_put, rm_get. cbn [fst snd]. rewrite Hm. rewrite RMapF.add_eq_o by reflexivity. reflexivity.
  - apply IH; [exact NL | exact I |]. unfold rm_put. cbn [fst snd]. rewrite RMapF.add_neq_o; [exact Hm |].
    intros C. apply Nk. apply in_map_iff. exists (k, fs). split; [symmetry; exact C | exact I].
Qed.

Lemma build_rmap_find : forall d r, StronglySorted flt d ->
  RMap.find (VStr r) (build_rmap d) = match slice r d with [] => None | fs => Some (Rows fs, None) end.
Proof.
  intros d r S. unfold build_rmap. pose proof (klt_nodup _ (runs_rel_sorted d S)) as N.
  destruct (in_dec value_eq_dec (VStr r) (map fst (key_runs rel_key d))) as [I | I].
  - apply in_map_iff in I as [[k fs] [Ek I]]. cbn [fst] in Ek. subst k.
    rewrite (find_fold_put_in _ _ _ fs N I) by apply RMapF.empty_o.
    rewrite <- (runs_slice d r fs N I). destruct fs; [exfalso; exact (runs_nonempty _ _ _ _ I eq_refl) | reflexivity].
  - rewrite find_fold_put_notin by exact I. rewrite RMapF.empty_o. rewrite (runs_absent d r I). reflexivity.
Qed.

Lemma rm_index1_find : forall m r0 r, RMap.find (VStr r) (rm_index1 m r0) =
  match RMap.find (VStr r) m with
  | Some (fs, None) => if String.eqb r r0 then Some (fs, Some (build_kindex first_key fs)) else Some (fs, None)
  | o => o
  end.
Proof.
  intros m r0 r. unfold rm_index1. destruct (String.eqb r r0) eqn:Eb.
  - apply String.eqb_eq in Eb. subst r0.
    destruct (RMap.find (VStr r) m) as [[fs [ix|]]|] eqn:E0; try reflexivity; try (rewrite E0; reflexivity).
    rewrite RMapF.add_eq_o by reflexivity. reflexivity.
  - destruct (RMap.find (VStr r0) m) as [[fs0 [ix0|]]|] eqn:E0.
    1, 3: destruct (RMap.find (VStr r) m) as [[fs [ix|]]|]; reflexivity.
    transitivity (RMap.find (VStr r) m); [| destruct (RMap.find (VStr r) m) as [[fs [ix|]]|]; reflexivity].
    apply RMapF.add_neq_o. intros C. injection C as C. subst r0. rewrite String.eqb_refl in Eb. discriminate.
Qed.

Lemma rm_index_find : forall rels m r, RMap.find (VStr r) (rm_index rels m) =
  match RMap.find (VStr r) m with
  | Some (fs, None) => if mem r rels then Some (fs, Some (build_kindex first_key fs)) else Some (fs, None)
  | o => o
  end.
Proof.
  unfold rm_index. induction rels as [|r0 rels IH]; intros m r.
  - cbn [fold_left mem existsb]. destruct (RMap.find (VStr r) m) as [[fs [ix|]]|]; reflexivity.
  - cbn [fold_left]. rewrite IH, rm_index1_find. unfold mem. cbn [existsb].
    destruct (RMap.find (VStr r) m) as [[fs [ix|]]|]; try reflexivity.
    destruct (String.eqb r r0); reflexivity.
Qed.

Lemma slice_filter_rel : forall (p : rel -> bool) r d,
  slice r (filter (fun f => p (fst f)) d) = if p r then slice r d else [].
Proof.
  intros p r. unfold slice. induction d as [|f d IH]; [destruct (p r); reflexivity |].
  cbn [filter]. destruct (p (fst f)) eqn:P; cbn [filter]; deqb E.
  - apply String.eqb_eq in E. assert (Pr : p r = true) by (rewrite <- E; exact P).
    rewrite Pr in IH |- *. f_equal. exact IH.
  - exact IH.
  - apply String.eqb_eq in E. assert (Pr : p r = false) by (rewrite <- E; exact P).
    rewrite Pr in IH |- *. exact IH.
  - exact IH.
Qed.

Lemma build_index_find : forall rels srels d r, StronglySorted flt d ->
  RMap.find (VStr r) (ix_map (build_index rels srels d)) =
  if mem r srels then
    match slice r d with
    | [] => None
    | fs => Some (Rows fs, if mem r rels then Some (build_kindex first_key fs) else None)
    end
  else None.
Proof.
  intros rels srels d r S. unfold build_index. cbn [ix_map]. rewrite rm_index_find, filter_rel_eq1.
  rewrite build_rmap_find by (apply sorted_filter, S).
  rewrite (slice_filter_rel (fun x => mem x srels) r d).
  destruct (mem r srels); [| reflexivity]. destruct (slice r d) as [|f fs]; [reflexivity |].
  destruct (mem r rels); reflexivity.
Qed.

(** ** Retained parts *)

Definition part_okb (r : rel) (fs : db) : bool :=
  sorted_b fs && forallb (fun f => String.eqb (fst f) r) fs.

Record rpart : Type := mk_rpart {
  rp_rel : rel;
  rp_rows : db;
  rp_ix : option kindex;
  rp_size : nat;
  rp_good : part_okb rp_rel rp_rows = true;
  rp_ix_ok : forall ix, rp_ix = Some ix -> ix = build_kindex first_key rp_rows;
  rp_size_ok : rp_size = List.length rp_rows
}.

Lemma rp_sorted : forall p, StronglySorted flt (rp_rows p).
Proof. intros p. pose proof (rp_good p) as H. apply andb_true_iff in H as [H _]. apply sorted_b_sorted, H. Qed.

Lemma rp_fst : forall p f, In f (rp_rows p) -> fst f = rp_rel p.
Proof.
  intros p f I. pose proof (rp_good p) as H. apply andb_true_iff in H as [_ H].
  rewrite forallb_forall in H. apply String.eqb_eq, H, I.
Qed.

(** The index a part gives, built when it has none. *)
Definition rp_index (p : rpart) : kindex :=
  match rp_ix p with Some ix => ix | None => build_kindex first_key (rp_rows p) end.

Lemma rp_index_eq : forall p, rp_index p = build_kindex first_key (rp_rows p).
Proof. intros p. unfold rp_index. destruct (rp_ix p) as [ix|] eqn:E; [apply (rp_ix_ok p ix E) | reflexivity]. Qed.

Local Lemma want_ix_ok : forall (want : bool) (fs : db) ix,
  (if want then Some (build_kindex first_key fs) else None) = Some ix -> ix = build_kindex first_key fs.
Proof. intros [|] fs ix H; [injection H as <-; reflexivity | discriminate]. Qed.

(** A part of [fs], when [fs] is sorted and holds facts of [r] only. *)
Definition rpart_make (r : rel) (fs : db) (want : bool) : option rpart :=
  match bool_dec (part_okb r fs) true with
  | left H => Some (mk_rpart r fs (if want then Some (build_kindex first_key fs) else None)
                      (List.length fs) H (want_ix_ok want fs) eq_refl)
  | right _ => None
  end.

Lemma rpart_make_spec : forall r fs want p, rpart_make r fs want = Some p -> rp_rel p = r /\ rp_rows p = fs.
Proof.
  intros r fs want p E. unfold rpart_make in E. destruct (bool_dec (part_okb r fs) true); [| discriminate].
  injection E as <-. split; reflexivity.
Qed.

Lemma rpart_make_size : forall r fs want p, rpart_make r fs want = Some p -> rp_size p = List.length fs.
Proof.
  intros r fs want p E. unfold rpart_make in E. destruct (bool_dec (part_okb r fs) true); [| discriminate].
  injection E as <-. reflexivity.
Qed.

Local Lemma some_ix_ok : forall (fs : db) ix, Some (build_kindex first_key fs) = Some ix -> ix = build_kindex first_key fs.
Proof. intros fs ix H. injection H as <-. reflexivity. Qed.

(** The same part with its index built. *)
Definition rpart_indexed (p : rpart) : rpart :=
  match rp_ix p with
  | Some _ => p
  | None => mk_rpart (rp_rel p) (rp_rows p) (Some (build_kindex first_key (rp_rows p))) (rp_size p)
              (rp_good p) (some_ix_ok (rp_rows p)) (rp_size_ok p)
  end.

Lemma rpart_indexed_spec : forall p,
  rp_rel (rpart_indexed p) = rp_rel p /\ rp_rows (rpart_indexed p) = rp_rows p /\ rp_size (rpart_indexed p) = rp_size p.
Proof. intros p. unfold rpart_indexed. destruct (rp_ix p); repeat split. Qed.

(** *** The cache: parts by relation id, newest first

    At most [rec_limit] entries and [budget] row references in all; an entry
    that does not fit is used for its tick and not kept. A list under
    [rec_small] rows is kept the first time its relation is seen; when it
    has changed it is not kept, and the relation's old part is dropped
    (it would only hold stale rows): checking a small list costs less than
    storing it (a request's own input relation changes every tick), and one
    that stops changing is kept again. *)
Definition rec_cache := list (nat * rpart).
Definition rec_limit : nat := 64.
Definition rec_small : nat := 16.

Definition rec_used (R : rec_cache) : nat := fold_right (fun e n => rp_size (snd e) + n) 0 R.
Definition rec_find (i : nat) (R : rec_cache) : option (nat * rpart) := find (fun e => Nat.eqb (fst e) i) R.
Definition rec_without (i : nat) (R : rec_cache) : rec_cache := filter (fun e => negb (Nat.eqb (fst e) i)) R.
Fixpoint rec_fit (budget : nat) (R : rec_cache) : rec_cache :=
  match R with
  | [] => []
  | e :: rest => if rp_size (snd e) <=? budget then e :: rec_fit (budget - rp_size (snd e)) rest
                else rec_fit budget rest
  end.
Definition rec_store (budget i : nat) (p : rpart) (R : rec_cache) : rec_cache :=
  rec_fit budget ((i, p) :: firstn (rec_limit - 1) (rec_without i R)).

Definition rpart_fresh (budget : nat) (R : rec_cache) (i : nat) (r : rel) (fs : db) (want seen : bool)
  : option rpart * rec_cache :=
  match rpart_make r fs want with
  | Some p =>
      (Some p, if secondary_at_least rec_small fs || (negb seen && secondary_at_least 1 fs)
               then rec_store budget i p R else if seen then rec_without i R else R)
  | None => (None, R)
  end.

(** The part of relation [r] (id [i]) with facts [fs]: the retained one when
    it is of the same list, else a new one. [want]: with its index. *)
Definition rpart_get (budget : nat) (R : rec_cache) (i : nat) (r : rel) (fs : db) (want : bool)
  : option rpart * rec_cache :=
  match rec_find i R with
  | Some (_, p) =>
      if String.eqb r (rp_rel p) && secondary_same fs (rp_rows p) then
        if want && match rp_ix p with None => true | Some _ => false end
        then let p' := rpart_indexed p in (Some p', rec_store budget i p' R)
        else (Some p, R)
      else rpart_fresh budget R i r fs want true
  | None => rpart_fresh budget R i r fs want false
  end.

Lemma rpart_fresh_spec : forall budget R i r fs want seen p R',
  rpart_fresh budget R i r fs want seen = (Some p, R') -> rp_rel p = r /\ rp_rows p = fs.
Proof.
  intros budget R i r fs want seen p R' E. unfold rpart_fresh in E.
  destruct (rpart_make r fs want) as [q|] eqn:Em; [| discriminate]. injection E as <- _.
  exact (rpart_make_spec r fs want q Em).
Qed.

Theorem rpart_get_spec : forall budget R i r fs want p R',
  rpart_get budget R i r fs want = (Some p, R') -> rp_rel p = r /\ rp_rows p = fs.
Proof.
  intros budget R i r fs want p R' E. unfold rpart_get in E.
  destruct (rec_find i R) as [[j q]|]; [| exact (rpart_fresh_spec _ _ _ _ _ _ _ _ _ E)].
  destruct (String.eqb r (rp_rel q) && secondary_same fs (rp_rows q)) eqn:B;
    [| exact (rpart_fresh_spec _ _ _ _ _ _ _ _ _ E)].
  apply andb_true_iff in B as [Br Bf]. apply String.eqb_eq in Br. apply secondary_same_eq in Bf.
  destruct (want && _).
  - injection E as <- _. destruct (rpart_indexed_spec q) as [A [B _]]. rewrite A, B. auto.
  - injection E as <- _. auto.
Qed.

(** *** The bound *)

Definition rec_bounded (budget : nat) (R : rec_cache) : Prop :=
  List.length R <= rec_limit /\ rec_used R <= budget.

Lemma rec_fit_bound : forall R budget,
  List.length (rec_fit budget R) <= List.length R /\ rec_used (rec_fit budget R) <= budget.
Proof.
  induction R as [|e R IH]; intros budget; [cbn; lia |].
  cbn [rec_fit]. destruct (rp_size (snd e) <=? budget) eqn:B.
  - apply Nat.leb_le in B. destruct (IH (budget - rp_size (snd e))). cbn [List.length].
    split; [lia |]. change (rp_size (snd e) + rec_used (rec_fit (budget - rp_size (snd e)) R) <= budget). lia.
  - destruct (IH budget). cbn [List.length]. lia.
Qed.

Lemma rec_store_bounded : forall budget i p R, rec_bounded budget (rec_store budget i p R).
Proof.
  intros budget i p R. unfold rec_store, rec_bounded.
  destruct (rec_fit_bound ((i, p) :: firstn (rec_limit - 1) (rec_without i R)) budget) as [L U].
  split; [| exact U]. cbn [List.length] in L. rewrite length_firstn in L. unfold rec_limit in *. lia.
Qed.

Lemma rec_without_bounded : forall budget i R, rec_bounded budget R -> rec_bounded budget (rec_without i R).
Proof.
  intros budget i R [L U]. unfold rec_without.
  assert (A : forall (p : nat * rpart -> bool) R0, List.length (filter p R0) <= List.length R0 /\
                         rec_used (filter p R0) <= rec_used R0).
  { intros p R0. induction R0 as [|e R0 [IH1 IH2]]; [cbn; lia |]. cbn [filter].
    change (rec_used (e :: R0)) with (rp_size (snd e) + rec_used R0).
    destruct (p e); cbn [List.length]; [change (rec_used (e :: filter p R0)) with (rp_size (snd e) + rec_used (filter p R0)) |]; lia. }
  destruct (A (fun e => negb (Nat.eqb (fst e) i)) R) as [A1 A2]. split; lia.
Qed.

Theorem rpart_get_bounded : forall budget R i r fs want,
  rec_bounded budget R -> rec_bounded budget (snd (rpart_get budget R i r fs want)).
Proof.
  intros budget R i r fs want H.
  assert (F : forall seen, rec_bounded budget (snd (rpart_fresh budget R i r fs want seen))).
  { intros seen. unfold rpart_fresh. destruct (rpart_make r fs want); [| exact H]. cbn [snd].
    destruct (_ || _); [apply rec_store_bounded |]. destruct seen; [apply rec_without_bounded, H | exact H]. }
  unfold rpart_get. destruct (rec_find i R) as [[j q]|]; [| apply F].
  destruct (String.eqb r (rp_rel q) && secondary_same fs (rp_rows q)); [| apply F].
  destruct (want && _); cbn [snd]; [apply rec_store_bounded | exact H].
Qed.

(** What an entry counts is its rows. *)
Lemma rec_used_rows : forall R, rec_used R = list_sum (map (fun e => List.length (rp_rows (snd e))) R).
Proof.
  induction R as [|e R IH]; [reflexivity |]. cbn [rec_used fold_right map list_sum].
  rewrite (rp_size_ok (snd e)). f_equal. exact IH.
Qed.

(** ** The flat list, by parts *)

Lemma parts_in : forall (ps : list rpart) f,
  In f (norm (flat_map rp_rows ps)) <-> exists p, In p ps /\ In f (rp_rows p).
Proof. intros ps f. rewrite (proj1 (norm_spec _)), in_flat_map. reflexivity. Qed.

Local Lemma nodup_map_inj : forall {A B} (g : A -> B) l a b,
  NoDup (map g l) -> In a l -> In b l -> g a = g b -> a = b.
Proof.
  intros A B g. induction l as [|x l IH]; intros a b N Ia Ib E; [contradiction |].
  cbn [map] in N. inversion N as [|? ? Nx Nl]; subst.
  destruct Ia as [<- | Ia]; destruct Ib as [<- | Ib]; [reflexivity | | | apply IH; assumption].
  - exfalso. apply Nx. rewrite E. apply in_map, Ib.
  - exfalso. apply Nx. rewrite <- E. apply in_map, Ia.
Qed.

Definition part_named (r : rel) (ps : list rpart) : option rpart := find (fun p => String.eqb (rp_rel p) r) ps.

Lemma slice_parts : forall ps r, NoDup (map rp_rel ps) ->
  slice r (norm (flat_map rp_rows ps)) = match part_named r ps with Some p => rp_rows p | None => [] end.
Proof.
  intros ps r N. unfold part_named. destruct (find _ ps) as [p|] eqn:F.
  - apply find_some in F as [Ip Er]. apply String.eqb_eq in Er.
    apply fsorted_unique; [apply sorted_filter, norm_spec | apply rp_sorted |].
    intros x. unfold slice. rewrite filter_In, parts_in. split.
    + intros [[q [Iq Hx]] Ex]. apply String.eqb_eq in Ex.
      assert (q = p) by (apply (nodup_map_inj rp_rel ps q p N Iq Ip);
        transitivity r; [rewrite <- (rp_fst q x Hx); exact Ex | symmetry; exact Er]).
      subst q. exact Hx.
    + intros Hx. split; [exists p; auto |]. apply String.eqb_eq.
      transitivity (rp_rel p); [exact (rp_fst p x Hx) | exact Er].
  - apply filter_none. intros x Hx. apply parts_in in Hx as [q [Iq Hx]].
    pose proof (find_none _ _ F q Iq) as Hq. cbv beta in Hq |- *. rewrite <- (rp_fst q x Hx) in Hq. exact Hq.
Qed.

Lemma parts_filter : forall (q : rel -> bool) ps,
  filter (fun f => q (fst f)) (norm (flat_map rp_rows ps)) =
  norm (flat_map rp_rows (filter (fun p => q (rp_rel p)) ps)).
Proof.
  intros q ps. apply fsorted_unique; [apply sorted_filter, norm_spec | apply norm_spec |].
  intros x. rewrite filter_In, !parts_in. split.
  - intros [[p [Ip Hx]] Q]. exists p. split; [| exact Hx]. apply filter_In. split; [exact Ip |].
    rewrite <- (rp_fst p x Hx). exact Q.
  - intros [p [Ip Hx]]. apply filter_In in Ip as [Ip Q]. split; [exists p; auto |].
    rewrite (rp_fst p x Hx). exact Q.
Qed.

(** ** The index from parts *)

Definition rec_entry (rels : list rel) (p : rpart) : rentry :=
  (Rows (rp_rows p), if mem (rp_rel p) rels then Some (rp_index p) else None).

Definition rec_keep (srels : list rel) (p : rpart) : bool :=
  mem (rp_rel p) srels && match rp_rows p with [] => false | _ => true end.

Definition rec_index (rels srels : list rel) (ps : list rpart) : index :=
  mk_index (fold_left (fun m p => RMap.add (VStr (rp_rel p)) (rec_entry rels p) m)
              (filter (rec_keep srels) ps) (RMap.empty rentry)) srels.

Lemma fold_parts_find : forall rels ps m r, NoDup (map rp_rel ps) ->
  RMap.find (VStr r) (fold_left (fun m p => RMap.add (VStr (rp_rel p)) (rec_entry rels p) m) ps m) =
  match part_named r ps with Some p => Some (rec_entry rels p) | None => RMap.find (VStr r) m end.
Proof.
  intros rels. unfold part_named. induction ps as [|p ps IH]; intros m r N; [reflexivity |].
  cbn [map] in N. inversion N as [|? ? Np Nl]; subst. cbn [fold_left find]. rewrite (IH _ r Nl).
  destruct (String.eqb (rp_rel p) r) eqn:E.
  - apply String.eqb_eq in E. subst r.
    destruct (find (fun q => String.eqb (rp_rel q) (rp_rel p)) ps) as [q|] eqn:F.
    + apply find_some in F as [Iq Eq]. apply String.eqb_eq in Eq. exfalso. apply Np. rewrite <- Eq. apply in_map, Iq.
    + apply RMapF.add_eq_o. reflexivity.
  - destruct (find _ ps); [reflexivity |]. apply RMapF.add_neq_o. intros C. injection C as C.
    rewrite C, String.eqb_refl in E. discriminate.
Qed.

Local Lemma nodup_map_filter : forall {A B} (g : A -> B) (p : A -> bool) l, NoDup (map g l) -> NoDup (map g (filter p l)).
Proof.
  intros A B g p. induction l as [|x l IH]; intros N; [constructor |].
  cbn [map] in N. inversion N as [|? ? Nx Nl]; subst. cbn [filter]. destruct (p x); [| apply IH, Nl].
  cbn [map]. constructor; [| apply IH, Nl]. intros I. apply Nx. apply in_map_iff in I as [y [Ey Iy]].
  apply filter_In in Iy as [Iy _]. rewrite <- Ey. apply in_map, Iy.
Qed.

Lemma part_named_filter : forall (g : rpart -> bool) r ps, NoDup (map rp_rel ps) ->
  part_named r (filter g ps) = match part_named r ps with Some p => if g p then Some p else None | None => None end.
Proof.
  intros g r. unfold part_named. induction ps as [|p ps IH]; intros N; [reflexivity |].
  cbn [map] in N. inversion N as [|? ? Np Nl]; subst. cbn [filter find].
  destruct (String.eqb (rp_rel p) r) eqn:E.
  - destruct (g p); [cbn [find]; rewrite E; reflexivity |].
    rewrite (IH Nl). apply String.eqb_eq in E. subst r.
    destruct (find (fun q => String.eqb (rp_rel q) (rp_rel p)) ps) as [q|] eqn:F; [| reflexivity].
    apply find_some in F as [Iq Eq]. apply String.eqb_eq in Eq. exfalso. apply Np. rewrite <- Eq. apply in_map, Iq.
  - destruct (g p); [cbn [find]; rewrite E |]; apply (IH Nl).
Qed.

Theorem rec_index_same : forall rels srels ps, NoDup (map rp_rel ps) ->
  ix_same (rec_index rels srels ps) (build_index rels srels (norm (flat_map rp_rows ps))).
Proof.
  intros rels srels ps N. split; [reflexivity |]. intros r.
  rewrite build_index_find by apply norm_spec. rewrite (slice_parts ps r N).
  unfold rec_index. cbn [ix_map].
  rewrite fold_parts_find by (apply nodup_map_filter, N).
  rewrite (part_named_filter (rec_keep srels) r ps N), RMapF.empty_o.
  destruct (part_named r ps) as [p|] eqn:F; [| destruct (mem r srels); reflexivity].
  assert (Er : rp_rel p = r) by (apply find_some in F as [_ E]; apply String.eqb_eq, E).
  unfold rec_keep. rewrite Er. destruct (mem r srels); cbn [andb]; [| reflexivity].
  destruct (rp_rows p) as [|f l] eqn:Rw; [reflexivity |].
  unfold rec_entry. rewrite Er, rp_index_eq, Rw. reflexivity.
Qed.

(** ** The parts of a stratum's relations *)

Fixpoint rec_parts (budget : nat) (rels : list rel) (M : imap) (pairs : list (rel * nat)) (R : rec_cache)
  : option (list rpart) * rec_cache :=
  match pairs with
  | [] => (Some [], R)
  | (r, i) :: rest =>
      let (op, R1) := rpart_get budget R i r (iget M i) (mem r rels) in
      match op with
      | Some p => let (ops, R2) := rec_parts budget rels M rest R1 in (option_map (cons p) ops, R2)
      | None => (None, R1)
      end
  end.

Lemma rec_parts_spec : forall budget rels M pairs R ps R',
  rec_parts budget rels M pairs R = (Some ps, R') ->
  map rp_rel ps = map fst pairs /\ map rp_rows ps = map (fun ri => iget M (snd ri)) pairs.
Proof.
  intros budget rels M. induction pairs as [|[r i] pairs IH]; intros R ps R' E.
  - injection E as <- _. split; reflexivity.
  - cbn [rec_parts] in E. destruct (rpart_get budget R i r (iget M i) (mem r rels)) as [[p|] R1] eqn:G; [| discriminate].
    destruct (rec_parts budget rels M pairs R1) as [[qs|] R2] eqn:P; [| discriminate].
    injection E as <- _. destruct (rpart_get_spec _ _ _ _ _ _ _ _ G) as [A B].
    destruct (IH R1 qs R2 P) as [C D]. cbn [map fst snd]. rewrite A, B, C, D. split; reflexivity.
Qed.

Lemma rec_parts_bounded : forall budget rels M pairs R,
  rec_bounded budget R -> rec_bounded budget (snd (rec_parts budget rels M pairs R)).
Proof.
  intros budget rels M. induction pairs as [|[r i] pairs IH]; intros R H; [exact H |].
  cbn [rec_parts]. pose proof (rpart_get_bounded budget R i r (iget M i) (mem r rels) H) as B.
  destruct (rpart_get budget R i r (iget M i) (mem r rels)) as [[p|] R1]; [| exact B]. cbn [snd] in B.
  pose proof (IH R1 B) as B2. destruct (rec_parts budget rels M pairs R1) as [ops R2]. exact B2.
Qed.

(** Strictly increasing names ([Incr.sort_rels] lists a stratum's relations
    so): no repeats, checked in one pass. *)
Fixpoint rels_inc (l : list rel) : bool :=
  match l with
  | x :: ((y :: _) as t) => match str_cmp x y with Lt => rels_inc t | _ => false end
  | _ => true
  end.

Lemma rels_inc_ok : forall l, rels_inc l = true -> NoDup l.
Proof.
  intros l H.
  assert (S : StronglySorted (fun a b => str_cmp a b = Lt) l).
  { apply Sorted_StronglySorted; [intros a b c; apply str_cmp_trans |].
    induction l as [|x l IH]; [constructor |]. destruct l as [|y l]; [repeat constructor |].
    cbn [rels_inc] in H. destruct (str_cmp x y) eqn:E; try discriminate. constructor; [apply IH, H | constructor; exact E]. }
  clear H. induction S as [|x l S IH F]; constructor; [| exact IH].
  intros I. rewrite Forall_forall in F. specialize (F x I). rewrite str_cmp_refl in F. discriminate.
Qed.

Fixpoint rels_eqb (a b : list rel) : bool :=
  match a, b with
  | [], [] => true
  | x :: a', y :: b' => String.eqb x y && rels_eqb a' b'
  | _, _ => false
  end.

Lemma rels_eqb_eq : forall a b, rels_eqb a b = true -> a = b.
Proof.
  induction a as [|x a IH]; intros [|y b] H; try reflexivity; try discriminate.
  cbn [rels_eqb] in H. apply andb_true_iff in H as [E H]. apply String.eqb_eq in E. subst. f_equal. apply IH, H.
Qed.

Local Lemma combine_fst : forall {A B} (a : list A) (b : list B), List.length a = List.length b -> map fst (combine a b) = a.
Proof.
  intros A B. induction a as [|x a IH]; intros [|y b] H; try reflexivity; try discriminate.
  cbn [combine map fst]. f_equal. apply IH. injection H as H. exact H.
Qed.

Local Lemma combine_snd : forall {A B} (a : list A) (b : list B), List.length a = List.length b -> map snd (combine a b) = b.
Proof.
  intros A B. induction a as [|x a IH]; intros [|y b] H; try reflexivity; try discriminate.
  cbn [combine map snd]. f_equal. apply IH. injection H as H. exact H.
Qed.

Lemma filter_merge_frz : forall (p : fact -> bool) o frz, StronglySorted flt o -> StronglySorted flt frz ->
  (forall f, In f frz -> p f = false) -> filter p (fst (merge o frz)) = filter p o.
Proof.
  intros p o frz So Sf H. apply fsorted_unique; [apply sorted_filter, merge_sorted; assumption | apply sorted_filter, So |].
  intros x. rewrite !filter_In, (proj1 (merge_spec o frz)). split.
  - intros [[I | I] P]; [split; assumption |]. rewrite (H x I) in P. discriminate.
  - intros [I P]. split; [left; exact I | exact P].
Qed.

(** ** A recursive stratum on parts *)

(** What must hold of the stratum's plan for this path (it always does for
    plans [Incr.splan_of] builds; checked, so that no fact about where the
    plan came from is needed). *)
Definition rec_static (isp : isplan) (srs : list srule) : bool :=
  let sp := is_sp isp in
  sp_own sp && reads_own (sp_rules sp) && Nat.eqb (List.length (sp_all sp)) (List.length (is_all isp))
  && rels_inc (sp_all sp) && rels_eqb (sp_heads sp) (heads (sp_rules sp))
  && forallb sr_lean srs.

(** [None]: this path does not apply (the caller saturates as before). *)
Definition istratum_rec (budget fuel : nat) (isp : isplan) (T : itab) (M : imap) (R : rec_cache)
  : option (option (itab * imap)) * rec_cache :=
  let sp := is_sp isp in
  let rs := sp_rules sp in
  let rels := stratum_ix_rels rs in
  let srels := stratum_rd_rels rs in
  let srs := map (scompile rs rels srels) rs in
  if rec_static isp srs then
    let (ops, R') := rec_parts budget rels M (combine (sp_all sp) (is_all isp)) R in
    match ops with
    | Some ps =>
        let own := norm (flat_map rp_rows (filter (fun p => negb (frozen_rel rs (rp_rel p))) ps)) in
        (Some (match sat_own fuel (rec_index rels srels ps) srs None own with
               | Some o => Some (iadd (filter_rel (fun x => mem x (sp_heads sp)) (fun _ => true) o) (T, M))
               | None => None
               end), R')
    | None => (None, R')
    end
  else (None, R).

Theorem istratum_rec_eq : forall budget fuel isp T M R res R',
  istratum_rec budget fuel isp T M R = (Some res, R') -> res = istratum fuel isp T M.
Proof.
  intros budget fuel isp T M R res R' E. unfold istratum_rec in E. cbv zeta in E.
  set (sp := is_sp isp) in *. set (rs := sp_rules sp) in *.
  set (rels := stratum_ix_rels rs) in *. set (srels := stratum_rd_rels rs) in *.
  set (srs := map (scompile rs rels srels) rs) in *.
  destruct (rec_static isp srs) eqn:St; [| discriminate].
  unfold rec_static in St. fold sp in St. fold rs in St.
  apply andb_true_iff in St as [St Hlean]. apply andb_true_iff in St as [St Hheads].
  apply andb_true_iff in St as [St Hnd]. apply andb_true_iff in St as [St Hlen].
  apply andb_true_iff in St as [Hown Hreads]. apply Nat.eqb_eq in Hlen. apply rels_inc_ok in Hnd.
  apply rels_eqb_eq in Hheads.
  destruct (rec_parts budget rels M (combine (sp_all sp) (is_all isp)) R) as [[ps|] R1] eqn:P; [| discriminate].
  injection E as <- _.
  destruct (rec_parts_spec _ _ _ _ _ _ _ P) as [Hn Hr].
  rewrite (combine_fst _ _ Hlen) in Hn.
  assert (N : NoDup (map rp_rel ps)) by (rewrite Hn; exact Hnd).
  assert (Hd : flat_map (iget M) (is_all isp) = flat_map rp_rows ps).
  { rewrite !flat_map_concat_map, Hr, <- (combine_snd _ _ Hlen) at 1. rewrite map_map. reflexivity. }
  unfold istratum. fold sp. rewrite Hown. fold rs. rewrite Hd.
  set (d := norm (flat_map rp_rows ps)).
  unfold saturate_x. cbv zeta. fold rels. fold srels. rewrite Hreads.
  rewrite (sorted_sorted_b d) by apply norm_spec.
  change (ix_srels (build_index rels srels d)) with srels. fold srs.
  rewrite (sat_own_split fuel _ srs _ None _ Hlean).
  rewrite <- (sat_own_same fuel (rec_index rels srels ps) (build_index rels srels d) srs None _ (rec_index_same rels srels ps N)).
  rewrite (filter_rel_eq1 (fun x => negb (frozen_rel rs x)) d).
  unfold d at 2. rewrite (parts_filter (fun x => negb (frozen_rel rs x)) ps).
  set (own := norm (flat_map rp_rows (filter (fun p => negb (frozen_rel rs (rp_rel p))) ps))).
  destruct (sat_own fuel (rec_index rels srels ps) srs None own) as [o|] eqn:So; [| reflexivity].
  cbn [option_map]. do 2 f_equal. rewrite !filter_rel_eq1.
  symmetry. apply filter_merge_frz.
  - apply (sat_own_sorted _ _ _ _ _ _ (proj2 (norm_spec _)) So).
  - apply sorted_filter. unfold d. apply norm_spec.
  - intros f If. apply filter_In in If as [_ Hf].
    unfold frozen_rel in Hf. apply negb_true_iff in Hf.
    rewrite Hheads. exact Hf.
Qed.

Theorem istratum_rec_bounded : forall budget fuel isp T M R,
  rec_bounded budget R -> rec_bounded budget (snd (istratum_rec budget fuel isp T M R)).
Proof.
  intros budget fuel isp T M R H. unfold istratum_rec. cbv zeta.
  destruct (rec_static _ _); [| exact H].
  pose proof (rec_parts_bounded budget (stratum_ix_rels (sp_rules (is_sp isp))) M
    (combine (sp_all (is_sp isp)) (is_all isp)) R H) as B.
  destruct (rec_parts _ _ _ _ _) as [[ps|] R1]; exact B.
Qed.

Print Assumptions istratum_rec_eq.
Print Assumptions istratum_rec_bounded.
