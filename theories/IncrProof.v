(** * Incremental ticks compute [tick]

    Main result ([itick_spec]): from a [pstate] that stands for a state [s]
    ([pst_ok]), [itick] gives exactly [tick]'s next state and outputs, the
    facts the state gained and lost, and a [pstate] standing for the next
    state. *)

From Stdlib Require Import String List Bool.
From Stdlib Require Import Arith Lia Sorting.Sorted Sorting.Permutation SetoidList.
From Stdlib Require Import MSets FMapFacts.
From OC Require Import Types Order Expr Rules Safety Incr.
Import ListNotations.

(** ** Relation maps, relation by relation *)

(** [m] holds the facts of [d] for every relation [P] accepts. *)
Definition agree_on (P : rel -> Prop) (m : rmap) (d : db) : Prop :=
  forall r f, P r -> (In f (rm_get m (VStr r)) <-> In f d /\ fst f = r).

(** [d1] and [d2] have the same facts of every relation [P] accepts. *)
Definition same_on (P : rel -> Prop) (d1 d2 : db) : Prop :=
  forall x vs, P x -> (In (x, vs) d1 <-> In (x, vs) d2).

Lemma agree_on_weaken : forall (P Q : rel -> Prop) m d, (forall x, Q x -> P x) -> agree_on P m d -> agree_on Q m d.
Proof. intros P Q m d H A r f Hq. apply A, H, Hq. Qed.

Lemma agree_same : forall P m d1 d2, agree_on P m d1 -> same_on P d1 d2 -> agree_on P m d2.
Proof.
  intros P m d1 d2 A S r [x vs] Hr. rewrite (A r (x, vs) Hr). cbn [fst].
  split; intros [Hf Hx]; subst x; split; auto; apply (S r vs Hr); auto.
Qed.

Lemma rm_ok_agree : forall m d, rm_ok m d -> rm_wf m /\ agree_on (fun _ => True) m d.
Proof. intros m d [W H]. split; [exact W |]. intros r f _. apply H. Qed.

Lemma agree_rm_ok : forall m d, rm_wf m -> agree_on (fun _ => True) m d -> rm_ok m d.
Proof. intros m d W A. split; [exact W |]. intros r f. apply A. exact I. Qed.

Lemma rm_get_index1 : forall m r k, rm_get (rm_index1 m r) k = rm_get m k.
Proof.
  intros m r k. unfold rm_index1.
  destruct (VMap.find (VStr r) m) as [[fs [ki|]]|] eqn:He; try reflexivity.
  unfold rm_get. rewrite VMapF.add_o. destruct (VMap.E.eq_dec (VStr r) k) as [E|E]; [| reflexivity].
  unfold VMap.E.eq, ValueOTF.eq in E. subst k. rewrite He. reflexivity.
Qed.

Lemma rm_get_index : forall rels m k, rm_get (rm_index rels m) k = rm_get m k.
Proof.
  intros rels. unfold rm_index. induction rels as [|r rels IH]; intros m k; cbn [fold_left]; [reflexivity |].
  rewrite IH. apply rm_get_index1.
Qed.

Lemma rm_wf_index1 : forall m r, rm_wf m -> rm_wf (rm_index1 m r).
Proof.
  intros m r W. unfold rm_index1.
  destruct (VMap.find (VStr r) m) as [[fs [ki|]]|] eqn:He; try exact W.
  intros k fs' ki'. rewrite VMapF.add_o. destruct (VMap.E.eq_dec (VStr r) k).
  - intros E. injection E as <- <-. reflexivity.
  - apply W.
Qed.

Lemma rm_wf_index : forall rels m, rm_wf m -> rm_wf (rm_index rels m).
Proof.
  intros rels. unfold rm_index. induction rels as [|r rels IH]; intros m W; cbn [fold_left]; [exact W |].
  apply IH, rm_wf_index1, W.
Qed.

Lemma rm_get_set : forall m r fs r',
  rm_get (rm_set m r fs) (VStr r') = if String.eqb r r' then fs else rm_get m (VStr r').
Proof.
  intros m r fs r'. unfold rm_set, rm_get. rewrite VMapF.add_o.
  destruct (VMap.E.eq_dec (VStr r) (VStr r')) as [E|E]; destruct (String.eqb r r') eqn:Er.
  - reflexivity.
  - unfold VMap.E.eq, ValueOTF.eq in E. injection E as E. subst. rewrite String.eqb_refl in Er. discriminate.
  - apply String.eqb_eq in Er. subst. exfalso. apply E. reflexivity.
  - reflexivity.
Qed.

Lemma rm_wf_set : forall m r fs, rm_wf m -> rm_wf (rm_set m r fs).
Proof. intros. unfold rm_set. apply rm_wf_none. auto. Qed.

Lemma rm_get_clear : forall rs m r',
  rm_get (rm_clear rs m) (VStr r') = if mem r' rs then [] else rm_get m (VStr r').
Proof.
  intros rs. unfold rm_clear. induction rs as [|r rs IH]; intros m r'; cbn [fold_left]; [reflexivity |].
  rewrite IH, rm_get_set. unfold mem. cbn [existsb]. rewrite (String.eqb_sym r' r).
  destruct (existsb (String.eqb r') rs); destruct (String.eqb r r'); reflexivity.
Qed.

Lemma rm_wf_clear : forall rs m, rm_wf m -> rm_wf (rm_clear rs m).
Proof.
  intros rs. unfold rm_clear. induction rs as [|r rs IH]; intros m W; cbn [fold_left]; [exact W |].
  apply IH, rm_wf_set, W.
Qed.

Lemma in_rm_add : forall nd m r f, rm_wf m ->
  (In f (rm_get (rm_add nd m) (VStr r)) <-> In f (rm_get m (VStr r)) \/ (In f nd /\ fst f = r)).
Proof.
  intros nd m r f W. unfold rm_add.
  destruct (rm_fold_merge (key_runs rel_key (norm nd)) m W) as [_ I].
  rewrite I, key_runs_spec, (proj1 (norm_spec nd)). unfold rel_key. split.
  - intros [[Hf Hk] | H]; [right; split; [exact Hf |]; injection Hk as Hk; exact Hk | left; exact H].
  - intros [H | [Hf Hr]]; [right; exact H | left; split; [exact Hf |]; rewrite Hr; reflexivity].
Qed.

Lemma rm_wf_add : forall nd m, rm_wf m -> rm_wf (rm_add nd m).
Proof. intros nd m W. unfold rm_add. apply (proj1 (rm_fold_merge _ m W)). Qed.

(** ** Rules over a map that is right about the relations they read *)

Lemma ix_ok_agree : forall rels srels srels0 m d, rm_wf m ->
  (forall x, mem x rels = true -> mem x srels = true) ->
  agree_on (fun x => mem x srels = true) m d -> ix_ok2 rels srels (mk_index m srels0) d.
Proof.
  intros rels srels srels0 m d W Hsub A. split.
  - intros r v f Hm. unfold ix_find. cbn [ix_map]. rewrite (rm_first_spec m r v f W), (A r f (Hsub r Hm)).
    split; [intros [[Hf _] Hk]; auto |].
    intros [Hf Hk]. split; [| exact Hk]. split; [exact Hf |].
    destruct f as [fr fvs]. unfold first_key in Hk. simpl in Hk. injection Hk as Hr _. exact Hr.
  - intros r f Hm. unfold rel_find. cbn [ix_map]. apply A, Hm.
Qed.

Definition rule_rels (r : rule) (x : rel) : Prop := In x (body_rels (body r)).

Lemma copy_of_body : forall r x n, copy_of r = Some (x, n) -> exists ps, body r = [LPos x ps].
Proof.
  intros r x n H. unfold copy_of in H.
  destruct (ragg r); [discriminate |].
  destruct (body r) as [|[y ps| | | |] [|l ls]]; try discriminate.
  destruct (pvars ps) as [xs|]; [| discriminate]. destruct (evars (head_args r)) as [ys|]; [| discriminate].
  destruct (String.eqb (head r) y && distinct xs && (if list_eq_dec string_dec xs ys then true else false));
    [| discriminate].
  injection H as <- _. exists ps. reflexivity.
Qed.

Lemma flat_out_agree : forall m d r f, rm_wf m -> agree_on (rule_rels r) m d ->
  (In f (flat_out m r) <-> In f (rule_out d r)).
Proof.
  intros m d r f W A. unfold flat_out, rule_out. destruct (copy_of r) as [[x n]|] eqn:Hc.
  - unfold copy_out. rewrite filter_In, filter_rel_eq, filter_In.
    assert (Hx : rule_rels r x).
    { destruct (copy_of_body r x n Hc) as [ps Hb]. unfold rule_rels. rewrite Hb. simpl. left. reflexivity. }
    rewrite (A x f Hx). rewrite andb_true_iff, String.eqb_eq. tauto.
  - rewrite apply_rule_of. apply rule_of_ext. intros E.
    rewrite (eval_body_ix_cov _ _ _ [] d) by (intros x Hx; apply mem_iff; exact Hx).
    rewrite (eval_body_ix_iff (ix_rels [] (body r)) (body_rels (body r)) (mk_index m []) d).
    + symmetry. apply sols_iff.
    + apply ix_ok_agree; [exact W | |].
      * intros x Hx. apply mem_iff. apply mem_iff in Hx. eapply ix_rels_body. exact Hx.
      * intros x f' Hx. apply A. unfold rule_rels. apply mem_iff. exact Hx.
Qed.

(** ** Small facts *)

Lemma body_rels_lit : forall ls x ps, In (LPos x ps) ls \/ In (LNeg x ps) ls -> In x (body_rels ls).
Proof.
  induction ls as [|l ls IH]; intros x ps H; [simpl in H; tauto |].
  destruct H as [[H|H] | [H|H]]; try subst l; simpl; auto;
    destruct l; simpl; eauto.
Qed.

Lemma facts_eqb_eq : forall a b, facts_eqb a b = true -> a = b.
Proof.
  induction a as [|x a IH]; destruct b as [|y b]; simpl; intros H; try discriminate; auto.
  destruct (fact_cmp x y) eqn:E; try discriminate. apply fact_cmp_eq in E. subst. f_equal. auto.
Qed.

Lemma ins_rel_In : forall x l y, In y (ins_rel x l) <-> x = y \/ In y l.
Proof.
  intros x. induction l as [|z l IH]; intros y; simpl; [tauto |].
  destruct (str_cmp x z) eqn:E; simpl.
  - apply str_cmp_eq in E. subst. tauto.
  - tauto.
  - rewrite IH. tauto.
Qed.

Lemma sort_rels_In : forall l y, In y (sort_rels l) <-> In y l.
Proof.
  intros l. unfold sort_rels.
  assert (G : forall acc y, In y (fold_left (fun acc x => ins_rel x acc) l acc) <-> In y acc \/ In y l).
  { induction l as [|x l IH]; intros acc y; simpl; [tauto |]. rewrite IH, ins_rel_In. tauto. }
  intros y. rewrite G. simpl. tauto.
Qed.

Lemma rs_add_all_spec : forall l s x, ValueSet.In (VStr x) (rs_add_all l s) <-> ValueSet.In (VStr x) s \/ In x l.
Proof.
  induction l as [|y l IH]; intros s x; simpl; [tauto |].
  rewrite IH, ValueSet.add_spec. unfold ValueOT.eq. split.
  - intros [[H | H] | H]; auto. injection H as ->. auto.
  - intros [H | [H | H]]; auto. subst. auto.
Qed.

Lemma rs_mem_spec : forall x s, rs_mem x s = true <-> ValueSet.In (VStr x) s.
Proof. intros x s. unfold rs_mem. apply ValueSet.mem_spec. Qed.

Lemma in_heads : forall r rs, In r rs -> In (head r) (heads rs).
Proof. intros r rs H. unfold heads. apply in_map. exact H. Qed.

Lemma in_reads : forall r s x, In r s -> In x (body_rels (body r)) -> In x (sp_reads (splan_of s)).
Proof. intros r s x Hr Hx. cbn [sp_reads splan_of]. apply in_flat_map. eauto. Qed.

Lemma strata_sep_cons : forall s ss nh, strata_sep (s :: ss) nh = true ->
  (forall h, In h (heads s) -> ~ In h (flat_map heads ss) /\ ~ In h nh) /\
  (forall x, In x (sp_reads (splan_of s)) -> ~ In x (flat_map heads ss)) /\
  strata_sep ss nh = true.
Proof.
  intros s ss nh H. cbn [strata_sep] in H. apply andb_true_iff in H as [[H1 H2]%andb_true_iff H3].
  rewrite forallb_forall in H1, H2. split; [| split; [| exact H3]].
  - intros h Hh. specialize (H1 h Hh). apply andb_true_iff in H1 as [A B].
    apply negb_true_iff in A, B. split; intros C; apply mem_iff in C; congruence.
  - intros x Hx. specialize (H2 x Hx). apply negb_true_iff in H2. intros C. apply mem_iff in C. congruence.
Qed.

(** ** Saturation depends only on the relations a stratum reads and defines *)

Definition rs_rels (rs : list rule) (x : rel) : Prop :=
  In x (flat_map (fun r => body_rels (body r)) rs ++ heads rs).

Lemma apply_rule_same : forall d1 d2 r f, same_on (rule_rels r) d1 d2 ->
  (In f (apply_rule d1 r) <-> In f (apply_rule d2 r)).
Proof.
  intros d1 d2 r f S. rewrite !apply_rule_of. apply rule_of_ext. intros E. rewrite !sols_iff.
  apply eval_body_ext. intros x ps vs H. apply S. unfold rule_rels. eapply body_rels_lit. exact H.
Qed.

Lemma apply_all_ch : forall src rs acc, StronglySorted flt acc ->
  (snd (apply_all src rs acc) = true <-> exists x, In x (flat_map (apply_rule src) rs) /\ ~ In x acc).
Proof.
  intros src rs acc Sa. destruct (apply_all_spec src rs acc) as [A [B [C [_ L]]]]. split.
  - intros Hc. specialize (L Hc). apply not_all_in. intros Hall.
    assert (E : fst (apply_all src rs acc) = acc).
    { apply fsorted_unique; [apply C, Sa | exact Sa |]. intros x. rewrite A. split; [| auto].
      intros [H | H]; auto. }
    rewrite E in L. lia.
  - intros [x [Hx Hn]]. destruct (snd (apply_all src rs acc)) eqn:E; [reflexivity |].
    exfalso. apply Hn. apply (B eq_refl). exact Hx.
Qed.

Lemma new_heads : forall src rs f, In f (flat_map (apply_rule src) rs) -> In (fst f) (heads rs).
Proof.
  intros src rs f H. apply in_flat_map in H as [r [Hr Hf]]. rewrite (apply_rule_head _ _ _ Hf).
  apply in_heads. exact Hr.
Qed.

Theorem saturate_ref_frame : forall fuel rs d1 d2,
  StronglySorted flt d1 -> StronglySorted flt d2 -> same_on (rs_rels rs) d1 d2 ->
  match saturate_ref fuel rs d1, saturate_ref fuel rs d2 with
  | Some e1, Some e2 => same_on (rs_rels rs) e1 e2
  | None, None => True
  | _, _ => False
  end.
Proof.
  induction fuel as [|n IH]; intros rs d1 d2 S1 S2 Hs; cbn [saturate_ref]; [exact I |].
  assert (HN : forall f, In f (flat_map (apply_rule d1) rs) <-> In f (flat_map (apply_rule d2) rs)).
  { intros f. rewrite !in_flat_map. split; intros [r [Hr Hf]]; exists r; split; auto;
      [rewrite <- apply_rule_same | rewrite apply_rule_same]; eauto;
      intros x vs Hx; apply Hs; unfold rs_rels; apply in_app_iff; left; apply in_flat_map; eauto. }
  assert (HH : forall f, In f (flat_map (apply_rule d1) rs) -> (In f d1 <-> In f d2)).
  { intros [x vs] Hf. apply Hs. unfold rs_rels. apply in_app_iff. right. apply (new_heads d1 rs (x, vs) Hf). }
  pose proof (apply_all_ch d1 rs d1 S1) as C1. pose proof (apply_all_ch d2 rs d2 S2) as C2.
  destruct (apply_all_spec d1 rs d1) as [A1 [_ [B1 _]]]. destruct (apply_all_spec d2 rs d2) as [A2 [_ [B2 _]]].
  destruct (apply_all d1 rs d1) as [e1 c1]. destruct (apply_all d2 rs d2) as [e2 c2]. cbn [fst snd] in *.
  assert (Hc : c1 = c2).
  { destruct c1, c2; auto; exfalso.
    - destruct (proj1 C1 eq_refl) as [x [Hx Hn]].
      assert (false = true) by (apply C2; exists x; split; [apply HN; exact Hx | rewrite <- (HH x Hx); exact Hn]). discriminate.
    - destruct (proj1 C2 eq_refl) as [x [Hx Hn]]. apply HN in Hx as Hx1.
      assert (false = true) by (apply C1; exists x; split; [exact Hx1 | rewrite (HH x Hx1); exact Hn]). discriminate. }
  subst c2.
  assert (He : same_on (rs_rels rs) e1 e2).
  { intros x vs Hx. rewrite A1, A2, HN, (Hs x vs Hx). tauto. }
  destruct (negb (reads_own rs)); [exact He |].
  destruct c1; [apply IH; auto | exact Hs].
Qed.

Lemma run_strata_frozen : forall fuel ss d d', run_strata fuel ss d = Some d' ->
  (forall f, In f d -> In f d') /\ same_on (fun x => ~ In x (flat_map heads ss)) d d'.
Proof.
  induction ss as [|s ss IH]; intros d d' H; cbn [run_strata] in H.
  - injection H as <-. split; [auto | intros x vs _; tauto].
  - destruct (saturate fuel s d) as [d1|] eqn:Hs; [| discriminate].
    rewrite saturate_eq in Hs. destruct (saturate_ref_grow fuel s d d1 Hs) as [G F].
    destruct (IH d1 d' H) as [G' F']. split; [auto |].
    intros x vs Hx. cbn [flat_map] in Hx. rewrite in_app_iff in Hx.
    rewrite <- (F' x vs) by tauto. split; [apply G | apply F].
    unfold frozen_rel. apply negb_true_iff. destruct (mem x (heads s)) eqn:E; [| reflexivity].
    apply mem_iff in E. tauto.
Qed.

Lemma saturate_sorted' : forall fuel rs d d', StronglySorted flt d -> saturate fuel rs d = Some d' -> StronglySorted flt d'.
Proof. intros fuel rs d d' S H. rewrite saturate_eq in H. eapply saturate_ref_sorted; eauto. Qed.

(** A saturated stratum's result: the old facts, and new facts of its own relations. *)
Lemma saturate_parts : forall fuel rs d d', saturate fuel rs d = Some d' ->
  forall f, In f d' <-> In f d \/ (In f d' /\ In (fst f) (heads rs)).
Proof.
  intros fuel rs d d' H f. rewrite saturate_eq in H. destruct (saturate_ref_grow fuel rs d d' H) as [G F].
  split; [| intros [Hf | [Hf _]]; auto].
  intros Hf. destruct f as [x vs]. cbn [fst]. destruct (mem x (heads rs)) eqn:E.
  - right. split; [exact Hf | apply mem_iff, E].
  - left. apply F; [unfold frozen_rel; rewrite E; reflexivity | exact Hf].
Qed.

(** ** One stratum on a map *)

Lemma stratum_m_spec : forall fuel s m d, rm_wf m -> StronglySorted flt d -> agree_on (rs_rels s) m d ->
  match stratum_m fuel (splan_of s) m with
  | Some m1 => exists d1, saturate fuel s d = Some d1 /\ rm_wf m1 /\
      (forall r f, In f (rm_get m1 (VStr r)) <->
                   In f (rm_get m (VStr r)) \/ (In f d1 /\ fst f = r /\ In r (heads s)))
  | None => saturate fuel s d = None
  end.
Proof.
  intros fuel s m d W Sd A. unfold stratum_m. cbn [sp_own sp_rules sp_all sp_heads sp_ix splan_of].
  assert (Hrs : forall x, In x (heads s) -> rs_rels s x) by (intros x Hx; unfold rs_rels; apply in_app_iff; auto).
  destruct (reads_own s) eqn:Ho.
  - set (ds := norm (flat_map (rfacts m) (sort_rels (flat_map (fun r => body_rels (body r)) s ++ heads s)))).
    assert (Hds : forall f, In f ds <-> In f d /\ rs_rels s (fst f)).
    { intros f. unfold ds. rewrite (proj1 (norm_spec _)), in_flat_map. split.
      - intros [x [Hx Hf]]. rewrite sort_rels_In in Hx. unfold rfacts in Hf. apply A in Hf as [Hf Hfx]; [| exact Hx].
        rewrite Hfx. auto.
      - intros [Hf Hx]. exists (fst f). split; [apply sort_rels_In, Hx |]. unfold rfacts. apply A; auto. }
    assert (Sds : StronglySorted flt ds) by apply norm_spec.
    assert (Hsm : same_on (rs_rels s) ds d) by (intros x vs Hx; rewrite Hds; cbn [fst]; tauto).
    pose proof (saturate_ref_frame fuel s ds d Sds Sd Hsm) as Fr. rewrite !saturate_eq.
    destruct (saturate_ref fuel s ds) as [ds'|], (saturate_ref fuel s d) as [d1|]; try contradiction; [| reflexivity].
    exists d1. split; [reflexivity |]. split; [apply rm_wf_add, W |].
    intros r f. rewrite (in_rm_add _ m r f W), filter_rel_eq1, filter_In. destruct f as [x vs]. cbn [fst].
    split; intros [H | H]; auto; right.
    + destruct H as [[Hf Hm] <-]. apply mem_iff in Hm. split; [apply (Fr x vs (Hrs x Hm)); exact Hf | auto].
    + destruct H as [Hf [<- Hm]]. split; [split; [apply (Fr x vs (Hrs x Hm)); exact Hf | apply mem_iff, Hm] | reflexivity].
  - destruct fuel as [|n]; [rewrite saturate_eq; reflexivity |].
    rewrite saturate_eq. cbn [saturate_ref].
    destruct (apply_all_spec d s d) as [A1 _]. destruct (apply_all d s d) as [d1 c]. cbn [fst] in A1.
    rewrite Ho. cbn [negb]. exists d1. split; [reflexivity |].
    set (m1 := rm_index (rules_ix_rels s) m).
    assert (W1 : rm_wf m1) by (apply rm_wf_index, W).
    assert (A1m : agree_on (rs_rels s) m1 d) by (intros r f Hr; unfold m1; rewrite rm_get_index; apply A, Hr).
    assert (Hout : forall f, In f (flat_map (flat_out m1) s) <-> In f (flat_map (apply_rule d) s)).
    { intros f. rewrite !in_flat_map. split; intros [r [Hr Hf]]; exists r; split; auto.
      - apply rule_out_iff. apply (flat_out_agree m1 d r f W1); [| exact Hf].
        intros x g Hx. apply A1m. unfold rs_rels. apply in_app_iff. left. apply in_flat_map. eauto.
      - apply (flat_out_agree m1 d r f W1); [| apply rule_out_iff; exact Hf].
        intros x g Hx. apply A1m. unfold rs_rels. apply in_app_iff. left. apply in_flat_map. eauto. }
    split; [apply rm_wf_add, W1 |].
    intros r f. rewrite (in_rm_add _ m1 r f W1). unfold m1. rewrite rm_get_index. fold m1. rewrite Hout.
    split; intros [H | H]; auto.
    + right. destruct H as [Hf Hr]. split; [apply A1; right; exact Hf |]. split; [exact Hr |].
      rewrite <- Hr. apply (new_heads d s f Hf).
    + destruct H as [Hf [Hr Hh]]. apply A1 in Hf as [Hf | Hf].
      * left. apply A; [rewrite <- Hr in Hh |- *; apply Hrs, Hh | auto].
      * right. auto.
Qed.

(** ** Strata re-evaluated only when what they read changed *)

(** What the map and the dirty set say about the previous tick: [dq] was
    its database before the strata, [dp] after; the map holds [dp]'s facts
    of the relations the strata still to run define, and every relation
    outside [D] has the same facts in [d] as in [dq]. *)
Definition cache_inv (fuel : nat) (ss : list (list rule)) (D : rset) (m : rmap) (d : db) : Prop :=
  exists dq dp, run_strata fuel ss dq = Some dp /\ StronglySorted flt dq /\
    (forall f, In f dq -> ~ In (fst f) (flat_map heads ss)) /\
    agree_on (fun x => In x (flat_map heads ss)) m dp /\
    same_on (fun x => ~ ValueSet.In (VStr x) D /\ ~ In x (flat_map heads ss)) d dq.

Lemma heads_cons : forall s ss x, In x (flat_map heads (s :: ss)) <-> In x (heads s) \/ In x (flat_map heads ss).
Proof. intros s ss x. cbn [flat_map]. apply in_app_iff. Qed.

Theorem run_strata_c_spec : forall fuel nh ss dirty m d,
  strata_sep ss nh = true -> rm_wf m -> StronglySorted flt d ->
  agree_on (fun x => ~ In x (flat_map heads ss)) m d ->
  (forall f, In f d -> ~ In (fst f) (flat_map heads ss)) ->
  match dirty with Some D => cache_inv fuel ss D m d | None => True end ->
  match run_strata_c fuel (map splan_of ss) dirty m with
  | Some m' => exists d', run_strata fuel ss d = Some d' /\ rm_wf m' /\ agree_on (fun _ => True) m' d'
  | None => run_strata fuel ss d = None
  end.
Proof.
  intros fuel nh. induction ss as [|s ss IH]; intros dirty m d Hsep W Sd A Hnh Hc.
  - cbn [map run_strata_c run_strata]. exists d. split; [reflexivity |]. split; [exact W |].
    intros r f _. apply A. simpl. tauto.
  - destruct (strata_sep_cons s ss nh Hsep) as [Hh [Hr Hsep']].
    cbn [map run_strata_c run_strata].
    replace (sp_heads (splan_of s)) with (heads s) by reflexivity.
    assert (Hrd : forall x, rs_rels s x -> ~ In x (heads s) -> In x (sp_reads (splan_of s))).
    { intros x Hx Hn. unfold rs_rels in Hx. apply in_app_iff in Hx as [Hx | Hx]; [exact Hx | contradiction]. }
    assert (Hrsh : forall x, In x (heads s) -> rs_rels s x) by (intros x Hx; unfold rs_rels; apply in_app_iff; auto).
    destruct (dirty_in dirty (sp_reads (splan_of s))) eqn:Hdi.
    + set (m0 := rm_clear (heads s) m).
      assert (W0 : rm_wf m0) by (apply rm_wf_clear, W).
      assert (Hm0 : forall r, rm_get m0 (VStr r) = if mem r (heads s) then [] else rm_get m (VStr r))
        by (intros r; apply rm_get_clear).
      assert (A0 : agree_on (rs_rels s) m0 d).
      { intros r f Hrr. rewrite Hm0. destruct (mem r (heads s)) eqn:E.
        - apply mem_iff in E. split; [intros [] |]. intros [Hf Hfr]. apply (Hnh f Hf). rewrite Hfr. apply heads_cons. auto.
        - apply A. rewrite heads_cons. intros [H | H]; [apply mem_iff in H; congruence |].
          apply (Hr r); [apply Hrd; [exact Hrr | intros H'; apply mem_iff in H'; congruence] | exact H]. }
      pose proof (stratum_m_spec fuel s m0 d W0 Sd A0) as Hst.
      destruct (stratum_m fuel (splan_of s) m0) as [m1|] eqn:Esm; [| rewrite Hst; reflexivity].
      destruct Hst as [d1 [Hs1 [W1 Hm1]]]. rewrite Hs1.
      assert (S1 : StronglySorted flt d1) by (eapply saturate_sorted'; eauto).
      pose proof (saturate_parts fuel s d d1 Hs1) as P1.
      apply (IH _ m1 d1 Hsep' W1 S1).
      * intros r f Hrr. rewrite Hm1, Hm0. destruct (mem r (heads s)) eqn:E.
        -- apply mem_iff in E. split; [intros [[] | [Hf [Hfr _]]]; auto | intros [Hf Hfr]; right; auto].
        -- assert (Hn : ~ In r (heads s)) by (intros H'; apply mem_iff in H'; congruence).
           rewrite (A r f) by (rewrite heads_cons; tauto). split.
           ++ intros [[Hf Hfr] | [_ [_ Hin]]]; [| contradiction]. split; [apply P1; left; exact Hf | exact Hfr].
           ++ intros [Hf Hfr]. left. split; [| exact Hfr]. apply P1 in Hf as [Hf | [_ Hin]]; [exact Hf |].
              rewrite Hfr in Hin. contradiction.
      * intros f Hf. apply P1 in Hf as [Hf | [_ Hin]].
        -- intros C. apply (Hnh f Hf). apply heads_cons. auto.
        -- apply (proj1 (Hh _ Hin)).
      * destruct dirty as [D|]; [| exact I]. cbn [option_map].
        destruct Hc as [dq [dp [Hq [Sq [Hnq [Adp Sdq]]]]]]. cbn [run_strata] in Hq.
        destruct (saturate fuel s dq) as [dq1|] eqn:Hsq; [| discriminate].
        pose proof (saturate_parts fuel s dq dq1 Hsq) as Pq.
        destruct (run_strata_frozen fuel ss dq1 dp Hq) as [_ Fz].
        exists dq1, dp. split; [exact Hq |]. split; [exact (saturate_sorted' fuel s dq dq1 Sq Hsq) |].
        split; [| split].
        -- intros f Hf. apply Pq in Hf as [Hf | [_ Hin]].
           ++ intros C. apply (Hnq f Hf). apply heads_cons. auto.
           ++ apply (proj1 (Hh _ Hin)).
        -- intros r f Hrr. assert (Hn : ~ In r (heads s)) by (intros H'; apply (proj1 (Hh r H')); exact Hrr).
           rewrite Hm1, Hm0. destruct (mem r (heads s)) eqn:E; [apply mem_iff in E; contradiction |].
           rewrite (Adp r f) by (apply heads_cons; auto). split; [intros [H | [_ [_ H]]]; [exact H | contradiction] | auto].
        -- intros x vs [HD Hx]. rewrite rs_add_all_spec in HD.
           destruct (in_dec string_dec x (heads s)) as [Hxs | Hxs].
           ++ assert (Heq : facts_eqb (rfacts m x) (rfacts m1 x) = true).
              { destruct (facts_eqb (rfacts m x) (rfacts m1 x)) eqn:E; [reflexivity |].
                exfalso. apply HD. right. apply filter_In. rewrite E. auto. }
              apply facts_eqb_eq in Heq. unfold rfacts in Heq.
              assert (L1 : In (x, vs) (rm_get m1 (VStr x)) <-> In (x, vs) d1).
              { rewrite Hm1, Hm0. assert (E : mem x (heads s) = true) by (apply mem_iff, Hxs). rewrite E.
                split; [intros [[] | [H _]]; exact H | intros H; right; auto]. }
              rewrite <- L1, <- Heq, (Adp x (x, vs)) by (apply heads_cons; auto). cbn [fst].
              rewrite <- (Fz x vs) by (apply (proj1 (Hh x Hxs))). tauto.
           ++ split; intros H.
              ** apply Pq. left. apply Sdq; [split; [tauto | rewrite heads_cons; tauto] |].
                 apply P1 in H as [H | [_ H]]; [exact H | contradiction].
              ** apply P1. left. apply Sdq; [split; [tauto | rewrite heads_cons; tauto] |].
                 apply Pq in H as [H | [_ H]]; [exact H | contradiction].
    + destruct dirty as [D|]; [| discriminate].
      destruct Hc as [dq [dp [Hq [Sq [Hnq [Adp Sdq]]]]]]. cbn [run_strata] in Hq.
      destruct (saturate fuel s dq) as [dq1|] eqn:Hsq; [| discriminate].
      assert (Hcl : forall x, In x (sp_reads (splan_of s)) -> ~ ValueSet.In (VStr x) D).
      { intros x Hx HD. cbn [dirty_in] in Hdi. assert (C : existsb (fun x => rs_mem x D) (sp_reads (splan_of s)) = true)
          by (apply existsb_exists; exists x; split; [exact Hx | apply rs_mem_spec, HD]).
        congruence. }
      assert (Hsame : same_on (rs_rels s) d dq).
      { intros x vs Hx. destruct (in_dec string_dec x (heads s)) as [Hxs | Hxs].
        - split; intros H; exfalso; [apply (Hnh _ H) | apply (Hnq _ H)]; apply heads_cons; auto.
        - apply Sdq. specialize (Hrd x Hx Hxs). split; [apply Hcl, Hrd |]. rewrite heads_cons.
          intros [H | H]; [contradiction | apply (Hr x Hrd H)]. }
      pose proof (saturate_ref_frame fuel s d dq Sd Sq Hsame) as Fr.
      rewrite saturate_eq in Hsq |- *. rewrite Hsq in Fr.
      destruct (saturate_ref fuel s d) as [d1|] eqn:Hs1; [| contradiction].
      rewrite <- saturate_eq in Hs1, Hsq.
      assert (S1 : StronglySorted flt d1) by exact (saturate_sorted' fuel s d d1 Sd Hs1).
      pose proof (saturate_parts fuel s d d1 Hs1) as P1. pose proof (saturate_parts fuel s dq dq1 Hsq) as Pq.
      destruct (run_strata_frozen fuel ss dq1 dp Hq) as [_ Fz].
      apply (IH (Some D) m d1 Hsep' W S1).
      * intros r f Hrr. destruct (in_dec string_dec r (heads s)) as [Hrs | Hrs].
        -- rewrite (Adp r f) by (apply heads_cons; auto). destruct f as [x vs]. cbn [fst].
           split; intros [Hf Hx]; subst x; (split; [| reflexivity]).
           ++ apply (Fr r vs (Hrsh r Hrs)). apply (Fz r vs Hrr). exact Hf.
           ++ apply (Fz r vs Hrr). apply (Fr r vs (Hrsh r Hrs)). exact Hf.
        -- rewrite (A r f) by (rewrite heads_cons; tauto). destruct f as [x vs]. cbn [fst].
           split; intros [Hf Hx]; subst x; (split; [| reflexivity]).
           ++ apply P1. left. exact Hf.
           ++ apply P1 in Hf as [Hf | [_ Hf]]; [exact Hf | contradiction].
      * intros f Hf. apply P1 in Hf as [Hf | [_ Hin]].
        -- intros C. apply (Hnh f Hf). apply heads_cons. auto.
        -- apply (proj1 (Hh _ Hin)).
      * exists dq1, dp. split; [exact Hq |]. split; [exact (saturate_sorted' fuel s dq dq1 Sq Hsq) |]. split; [| split].
        -- intros f Hf. apply Pq in Hf as [Hf | [_ Hin]].
           ++ intros C. apply (Hnq f Hf). apply heads_cons. auto.
           ++ apply (proj1 (Hh _ Hin)).
        -- intros r f Hrr. apply Adp. apply heads_cons. auto.
        -- intros x vs [HD Hx]. destruct (in_dec string_dec x (heads s)) as [Hxs | Hxs].
           ++ apply (Fr x vs (Hrsh x Hxs)).
           ++ split; intros H.
              ** apply Pq. left. apply Sdq; [split; [tauto | rewrite heads_cons; tauto] |].
                 apply P1 in H as [H | [_ H]]; [exact H | contradiction].
              ** apply P1. left. apply Sdq; [split; [tauto | rewrite heads_cons; tauto] |].
                 apply Pq in H as [H | [_ H]]; [exact H | contradiction].
Qed.

(** ** Environments *)

Lemma veqb_refl : forall v, value_eqb v v = true.
Proof. intros v. unfold value_eqb. destruct (value_eq_dec v v); congruence. Qed.

Definition sub_env (E1 E2 : env) : Prop := forall z w, lookup E1 z = Some w -> lookup E2 z = Some w.

Lemma match_pats_weaken : forall ps vs E E' E0, match_pats E ps vs = Some E' -> sub_env E0 E ->
  exists E0', match_pats E0 ps vs = Some E0' /\ sub_env E0' E'.
Proof.
  induction ps as [|p ps IH]; intros vs E E' E0 H S; destruct vs as [|v vs]; simpl in H |- *; try discriminate.
  - injection H as <-. eauto.
  - destruct p as [x| |c].
    + destruct (lookup E x) as [v'|] eqn:Ex.
      * destruct (value_eqb v' v) eqn:Ev; [| discriminate]. apply value_eqb_eq in Ev. subst v'.
        destruct (lookup E0 x) as [w|] eqn:E0x.
        -- rewrite (S x w E0x) in Ex. injection Ex as ->. rewrite veqb_refl. eapply IH; eauto.
        -- apply (IH vs E E' ((x, v) :: E0) H). intros z w Hz. simpl in Hz.
           destruct (String.eqb z x) eqn:Ezx; [apply String.eqb_eq in Ezx; subst; injection Hz as <-; exact Ex | auto].
      * destruct (lookup E0 x) as [w|] eqn:E0x; [rewrite (S x w E0x) in Ex; discriminate |].
        apply (IH vs ((x, v) :: E) E' ((x, v) :: E0) H). intros z w Hz. simpl in Hz |- *.
        destruct (String.eqb z x); auto.
    + eapply IH; eauto.
    + destruct (value_eqb c v); [eapply IH; eauto | discriminate].
Qed.

Lemma eval_body_sub : forall d b E E', existsb is_bind b = false -> In E' (eval_body d b E) -> sub_env E E'.
Proof.
  intros d. induction b as [|l b IH]; intros E E' Hb H; simpl in H.
  - destruct H as [<- | []]. intros z w Hz. exact Hz.
  - cbn [existsb] in Hb. apply orb_false_iff in Hb as [Hl Hb].
    destruct l as [r ps | r ps | x e | e | x e]; try discriminate.
    + apply in_flat_map in H as [g [_ Hg]]. destruct (String.eqb (fst g) r); [| contradiction].
      destruct (match_pats E ps (snd g)) as [E1|] eqn:Hm; [| contradiction].
      intros z w Hz. apply (IH E1 E' Hb Hg). eapply match_pats_ext; eauto.
    + destruct (existsb (matches E r ps) d); [contradiction | eapply IH; eauto].
    + destruct (eval E e) as [[]|]; try contradiction. destruct b0; [eapply IH; eauto | contradiction].
Qed.

Lemma eval_vars_sub : forall xs E E2 vs, eval_exprs E (map EVar xs) = Some vs -> sub_env E E2 ->
  eval_exprs E2 (map EVar xs) = Some vs.
Proof.
  induction xs as [|x xs IH]; intros E E2 vs H S; simpl in H |- *; [exact H |].
  destruct (lookup E x) as [v|] eqn:Ex; [| discriminate].
  destruct (eval_exprs E (map EVar xs)) as [ws|] eqn:Ew; [| discriminate].
  rewrite (S x v Ex), (IH E E2 ws Ew S). exact H.
Qed.

Lemma eval_vars_lookup : forall xs E vs, eval_exprs E (map EVar xs) = Some vs ->
  Forall2 (fun x v => lookup E x = Some v) xs vs.
Proof.
  induction xs as [|x xs IH]; intros E vs H; simpl in H.
  - injection H as <-. constructor.
  - destruct (lookup E x) as [v|] eqn:Ex; [| discriminate].
    destruct (eval_exprs E (map EVar xs)) as [ws|] eqn:Ew; [| discriminate].
    injection H as <-. constructor; auto.
Qed.

Lemma forall2_shift : forall (x : string) (v : value) (E : env) (xs : list string) (vs : list value), ~ In x xs ->
  Forall2 (fun z w => lookup E z = None \/ lookup E z = Some w) xs vs ->
  Forall2 (fun z w => lookup ((x, v) :: E) z = None \/ lookup ((x, v) :: E) z = Some w) xs vs.
Proof.
  intros x v E xs vs Hn H. induction H as [|z w zs ws Hz Hr IH]; constructor.
  - simpl. destruct (String.eqb z x) eqn:E1; [| exact Hz]. apply String.eqb_eq in E1. subst. exfalso. apply Hn. left. auto.
  - apply IH. intros C. apply Hn. right. exact C.
Qed.

Lemma distinct_cons : forall x xs, distinct (x :: xs) = true -> ~ In x xs /\ distinct xs = true.
Proof.
  intros x xs H. cbn [distinct] in H. apply andb_true_iff in H as [H1 H2]. split; [| exact H2].
  intros C. apply negb_true_iff in H1. assert (existsb (String.eqb x) xs = true).
  { apply existsb_exists. exists x. split; [exact C | apply String.eqb_refl]. }
  congruence.
Qed.

Lemma match_vars_ok : forall (xs : list string) (vs : list value) (E : env), distinct xs = true ->
  Forall2 (fun x v => lookup E x = None \/ lookup E x = Some v) xs vs ->
  exists E', match_pats E (map PVar xs) vs = Some E'.
Proof.
  induction xs as [|x xs IH]; intros vs E Hd H; inversion H as [|x' v vs' xs' Hx Hr]; subst; simpl; [eauto |].
  destruct (distinct_cons x xs Hd) as [Hn Hd'].
  destruct Hx as [Hx | Hx]; rewrite Hx.
  - apply IH; [exact Hd' |]. apply forall2_shift; auto.
  - rewrite veqb_refl. apply IH; auto.
Qed.

(** ** Keep rules *)

Definition keep_sem (d : db) (xs : list string) (b : list literal) (f : fact) : Prop :=
  exists E, match_pats [] (map PVar xs) (snd f) = Some E /\ exists E', In E' (eval_body d b E).

Lemma keep_of_parts : forall r xs b, keep_of r = Some (xs, b) ->
  ragg r = None /\ body r = LPos (head r) (map PVar xs) :: b /\ head_args r = map EVar xs /\
  distinct xs = true /\ existsb is_bind b = false.
Proof.
  intros r xs b H. unfold keep_of in H. destruct (ragg r) eqn:Ha; [discriminate |].
  destruct (body r) as [|[x ps | | | |] b'] eqn:Hb; try discriminate.
  destruct (pvars ps) as [xs'|] eqn:Hp; [| discriminate]. destruct (evars (head_args r)) as [ys|] eqn:He; [| discriminate].
  destruct (String.eqb (head r) x) eqn:Hx; [| discriminate]. destruct (distinct xs') eqn:Hd; [| discriminate].
  destruct (existsb is_bind b') eqn:Hi; [discriminate |].
  destruct (list_eq_dec string_dec xs' ys) as [<-|]; [| discriminate]. cbn in H. injection H as <- <-.
  apply String.eqb_eq in Hx. subst x. rewrite (pvars_map _ _ Hp), (evars_map _ _ He). auto.
Qed.

Lemma keep_rule_iff : forall d r xs b f, keep_of r = Some (xs, b) ->
  (In f (apply_rule d r) <-> In f d /\ fst f = head r /\ keep_sem d xs b f).
Proof.
  intros d r xs b f Hk. destruct (keep_of_parts r xs b Hk) as [Ha [Hb [He [Hd Hi]]]].
  rewrite (plain_rule_iff d r f Ha), Hb, He. cbn [eval_body]. split.
  - intros [E [HE Hf]]. apply in_flat_map in HE as [g [Hg HE]].
    destruct (String.eqb (fst g) (head r)) eqn:Eg; [| contradiction]. apply String.eqb_eq in Eg.
    destruct (match_pats [] (map PVar xs) (snd g)) as [E1|] eqn:Hm; [| contradiction].
    rewrite (eval_vars_sub xs E1 E (snd g) (match_vars_eval xs (snd g) [] E1 Hm) (eval_body_sub d b E1 E Hi HE)) in Hf.
    destruct Hf as [<- | []]. destruct g as [gr gv]. cbn [fst snd] in *. subst gr.
    split; [exact Hg |]. split; [reflexivity |]. exists E1. split; [exact Hm | eauto].
  - destruct f as [fr fv]. intros [Hf [Hr [E1 [Hm [E HE]]]]]. cbn [fst snd] in Hr, Hm. subst fr.
    exists E. split.
    + apply in_flat_map. exists (head r, fv). split; [exact Hf |].
      cbv beta. cbn [fst snd]. rewrite String.eqb_refl, Hm. exact HE.
    + rewrite (eval_vars_sub xs E1 E fv (match_vars_eval xs fv [] E1 Hm) (eval_body_sub d b E1 E Hi HE)).
      left. reflexivity.
Qed.

Lemma keep_holds_iff : forall m d f xs b, rm_ok m d ->
  (keep_holds m f (xs, b) = true <-> keep_sem d xs b f).
Proof.
  intros m d f xs b Hm. unfold keep_holds, keep_sem. cbn [fst snd].
  destruct (match_pats [] (map PVar xs) (snd f)) as [E|] eqn:HE.
  - rewrite (eval_body_ix_cov _ _ _ [] d) by (intros x Hx; apply mem_iff; exact Hx).
    assert (Hix : ix_ok2 (ix_rels xs b) (body_rels b) (mk_index m []) d) by (apply rm_ix_ok; exact Hm).
    split.
    + intros H. exists E. split; [reflexivity |].
      destruct (eval_body_ix (ix_rels xs b) (body_rels b) (mk_index m []) d b E) as [|E' l] eqn:Hl; [discriminate |].
      exists E'. apply (eval_body_ix_iff _ _ _ _ Hix). rewrite Hl. left. reflexivity.
    + intros [E0 [HE0 [E' HE']]]. injection HE0 as <-. apply (eval_body_ix_iff _ _ _ _ Hix) in HE'.
      destruct (eval_body_ix (ix_rels xs b) (body_rels b) (mk_index m []) d b E); [contradiction | reflexivity].
  - split; [discriminate | intros [E0 [HE0 _]]; discriminate].
Qed.

(** A body of negated literals holds unless one of them matches. *)
Lemma neg_body_iff : forall d b E, forallb is_neg b = true ->
  ((exists E', In E' (eval_body d b E)) <-> forall y ps, In (LNeg y ps) b -> existsb (matches E y ps) d = false).
Proof.
  intros d. induction b as [|l b IH]; intros E Hb; simpl.
  - split; [intros _ y ps [] | intros _; exists E; left; reflexivity].
  - apply andb_true_iff in Hb as [Hl Hb]. destruct l as [r ps | r ps | x e | e | x e]; try discriminate.
    destruct (existsb (matches E r ps) d) eqn:Ee.
    + split; [intros [E' []] |]. intros H. specialize (H r ps (or_introl eq_refl)). congruence.
    + rewrite (IH E Hb). split.
      * intros H y ps' [Heq | Hin]; [injection Heq as <- <-; exact Ee | apply H, Hin].
      * intros H y ps' Hin. apply H. right. exact Hin.
Qed.

Lemma cand_sound : forall d x xs b r f, In r (cand_rules x xs b) -> In f (apply_rule d r) -> In f d /\ fst f = x.
Proof.
  intros d x xs b r f Hr Hf. unfold cand_rules in Hr. apply in_flat_map in Hr as [l [_ Hl]].
  destruct l as [| y ps | | |]; try contradiction. destruct Hl as [<- | []].
  rewrite plain_rule_iff in Hf by reflexivity. destruct Hf as [E [HE Hf]]. cbn [body head_args head mkRule] in *.
  cbn [eval_body] in HE. apply in_flat_map in HE as [g [_ HE]].
  destruct (String.eqb (fst g) y); [| contradiction].
  destruct (match_pats [] ps (snd g)) as [E1|]; [| contradiction].
  apply in_flat_map in HE as [h [Hh HE]].
  destruct (String.eqb (fst h) x) eqn:Ex; [| contradiction]. apply String.eqb_eq in Ex.
  destruct (match_pats E1 (map PVar xs) (snd h)) as [E2|] eqn:Hm; [| contradiction].
  destruct HE as [<- | []]. rewrite (match_vars_eval xs (snd h) E1 E2 Hm) in Hf. destruct Hf as [<- | []].
  destruct h as [hr hv]. cbn [fst snd] in *. subst. auto.
Qed.

Lemma cand_complete : forall d x xs b y ps f E, distinct xs = true -> In (LNeg y ps) b ->
  In f d -> fst f = x -> match_pats [] (map PVar xs) (snd f) = Some E ->
  existsb (matches E y ps) d = true ->
  exists r, In r (cand_rules x xs b) /\ In f (apply_rule d r).
Proof.
  intros d x xs b y ps f E Hd Hl Hf Hx HE Hex.
  exists (mkRule x (map EVar xs) Next [LPos y ps; LPos x (map PVar xs)]). split.
  { unfold cand_rules. apply in_flat_map. exists (LNeg y ps). split; [exact Hl | left; reflexivity]. }
  apply existsb_exists in Hex as [g [Hg Hmg]]. unfold matches in Hmg. apply andb_true_iff in Hmg as [Hgy Hmg].
  destruct (match_pats E ps (snd g)) as [E'|] eqn:HE'; [| discriminate].
  destruct (match_pats_weaken ps (snd g) E E' [] HE' (fun z w (H : lookup [] z = Some w) => match H with eq_refl => I end))
    as [E1 [HE1 S1]].
  assert (Hok : exists E2, match_pats E1 (map PVar xs) (snd f) = Some E2).
  { apply match_vars_ok; [exact Hd |].
    pose proof (eval_vars_lookup xs E (snd f) (match_vars_eval xs (snd f) [] E HE)) as F.
    clear - F S1 HE'. induction F as [|z w zs ws Hz Fr IH]; constructor; [| exact IH].
    destruct (lookup E1 z) as [u|] eqn:Ez; [right | left; reflexivity].
    pose proof (S1 z u Ez) as H1. pose proof (match_pats_ext ps (snd g) E E' HE' z w Hz) as H2. congruence. }
  destruct Hok as [E2 HE2].
  destruct g as [gr gv]. destruct f as [fr fv]. cbn [fst snd] in *. subst fr.
  rewrite plain_rule_iff by reflexivity. cbn [body head_args head mkRule]. exists E2. split.
  - cbn [eval_body]. apply in_flat_map. exists (gr, gv). split; [exact Hg |]. cbv beta. cbn [fst snd].
    rewrite Hgy, HE1.
    apply in_flat_map. exists (x, fv). split; [exact Hf |]. cbv beta. cbn [fst snd].
    rewrite String.eqb_refl, HE2. left. reflexivity.
  - rewrite (match_vars_eval xs fv E1 E2 HE2). left. reflexivity.
Qed.

(** ** The next state, relation by relation *)

(** [f] is a next-state fact of relation [x]. *)
Definition next_of (d : db) (rs : list rule) (x : rel) (f : fact) : Prop :=
  exists r, In r rs /\ head r = x /\ In f (apply_rule d r).

Lemma next_of_list : forall d rs x f,
  next_of d rs x f <-> In f (flat_map (apply_rule d) (filter (fun r => String.eqb (head r) x) rs)).
Proof.
  intros d rs x f. unfold next_of. rewrite in_flat_map. split.
  - intros [r [Hr [Hx Hf]]]. exists r. rewrite filter_In, Hx, String.eqb_refl. auto.
  - intros [r [Hr Hf]]. apply filter_In in Hr as [Hr Hx]. apply String.eqb_eq in Hx. eauto.
Qed.

Lemma next_of_dec : forall d rs x f, next_of d rs x f \/ ~ next_of d rs x f.
Proof.
  intros d rs x f. rewrite next_of_list. destruct (in_dec fact_eq_dec f (flat_map (apply_rule d) (filter (fun r => String.eqb (head r) x) rs))); auto.
Qed.

Lemma next_of_rel : forall d rs x f, next_of d rs x f -> fst f = x.
Proof. intros d rs x f [r [_ [<- Hf]]]. apply (apply_rule_head _ _ _ Hf). Qed.

Lemma np_keeps_iff : forall rs x k, In k (np_keeps (nplan_of rs x)) <->
  exists r, In r rs /\ head r = x /\ keep_of r = Some k.
Proof.
  intros rs x k. cbn [np_keeps nplan_of]. rewrite in_flat_map. split.
  - intros [r [Hr Hk]]. apply filter_In in Hr as [Hr Hx]. apply String.eqb_eq in Hx.
    destruct (keep_of r) as [k'|] eqn:E; [destruct Hk as [<- | []]; eauto | contradiction].
  - intros [r [Hr [Hx Hk]]]. exists r. rewrite filter_In, Hx, String.eqb_refl, Hk. split; [auto | left; reflexivity].
Qed.

Lemma np_gens_iff : forall rs x r, In r (np_gens (nplan_of rs x)) <-> In r rs /\ head r = x /\ keep_of r = None.
Proof.
  intros rs x r. cbn [np_gens nplan_of]. rewrite !filter_In, String.eqb_eq.
  destruct (keep_of r); split; intros H; intuition discriminate.
Qed.

Lemma next_of_split : forall d rs x f, next_of d rs x f <->
  (In f d /\ fst f = x /\ exists k, In k (np_keeps (nplan_of rs x)) /\ keep_sem d (fst k) (snd k) f) \/
  (exists g, In g (np_gens (nplan_of rs x)) /\ In f (apply_rule d g)).
Proof.
  intros d rs x f. split.
  - intros [r [Hr [Hx Hf]]]. destruct (keep_of r) as [[xs b]|] eqn:Hk.
    + left. destruct (proj1 (keep_rule_iff d r xs b f Hk) Hf) as [Hd [Hfx Hs]]. rewrite Hfx. split; [exact Hd |]. split; [exact Hx |].
      exists (xs, b). split; [apply np_keeps_iff; eauto | exact Hs].
    + right. exists r. split; [apply np_gens_iff; auto | exact Hf].
  - intros [[Hf [Hfx [[xs b] [Hk Hs]]]] | [g [Hg Hf]]].
    + apply np_keeps_iff in Hk as [r [Hr [Hx Hk]]]. exists r. split; [exact Hr |]. split; [exact Hx |].
      apply (keep_rule_iff d r xs b f Hk). split; [exact Hf |]. split; [rewrite Hx; exact Hfx | exact Hs].
    + apply np_gens_iff in Hg as [Hg [Hx _]]. exists g. split; [exact Hg |]. split; [exact Hx | exact Hf].
Qed.

Lemma fresh_sorted : forall a b, StronglySorted flt a -> StronglySorted flt (fresh a b).
Proof.
  induction a as [|x a IH]; intros b Sa; [constructor |].
  inversion Sa as [|x' a' Sa' Fa]; subst.
  induction b as [|y b IHb]; cbn [fresh]; [exact Sa |].
  destruct (fact_cmp x y).
  - apply IH, Sa'.
  - constructor; [apply IH, Sa' |]. apply Forall_forall. intros z Hz. apply fresh_incl in Hz.
    rewrite Forall_forall in Fa. apply Fa, Hz.
  - exact IHb.
Qed.

Lemma in_rmap_iff : forall m d f, rm_ok m d -> (in_rmap m f = true <-> In f d).
Proof.
  intros m d f [W H]. unfold in_rmap. rewrite existsb_exists. unfold first_key.
  split.
  - intros [g [Hg Heq]]. unfold fact_eqb in Heq. destruct (fact_eq_dec f g) as [<-|]; [| discriminate].
    apply (rm_first_spec m (fst f) _ f W) in Hg as [Hg _]. apply H in Hg as [Hg _]. exact Hg.
  - intros Hf. exists f. split; [| unfold fact_eqb; destruct (fact_eq_dec f f); congruence].
    apply (rm_first_spec m (fst f) _ f W). split; [apply H; auto | reflexivity].
Qed.

Lemma lost_iff : forall m d f ks, rm_ok m d ->
  (negb (existsb (keep_holds m f) ks) = true <-> ~ exists k, In k ks /\ keep_sem d (fst k) (snd k) f).
Proof.
  intros m d f ks Hm. rewrite negb_true_iff. split.
  - intros H [[xs b] [Hk Hs]]. assert (existsb (keep_holds m f) ks = true).
    { apply existsb_exists. exists (xs, b). split; [exact Hk | apply (keep_holds_iff m d f xs b Hm), Hs]. }
    congruence.
  - intros H. destruct (existsb (keep_holds m f) ks) eqn:E; [| reflexivity]. exfalso. apply H.
    apply existsb_exists in E as [[xs b] [Hk Hs]]. exists (xs, b). split; [exact Hk | apply (keep_holds_iff m d f xs b Hm), Hs].
Qed.

(** Every fact of [x] in [d] has the arity of [x]'s keep rules. *)
Definition arity_ok (d : db) (rs : list rule) (x : rel) : Prop :=
  forall k f, In k (np_keeps (nplan_of rs x)) -> In f d -> fst f = x -> length (snd f) = length (fst k).

Lemma keep_match : forall rs x k f d, In k (np_keeps (nplan_of rs x)) -> arity_ok d rs x -> In f d -> fst f = x ->
  exists E, match_pats [] (map PVar (fst k)) (snd f) = Some E.
Proof.
  intros rs x k f d Hk Ha Hf Hx. apply match_vars_exists.
  - apply np_keeps_iff in Hk as [r [_ [_ Hr]]]. destruct k as [xs b]. apply (keep_of_parts r xs b Hr).
  - intros z _. reflexivity.
  - apply (Ha k f Hk Hf Hx).
Qed.

Theorem rel_delta_spec : forall m d rs x, rm_ok m d -> arity_ok d rs x ->
  let (a, r) := rel_delta m (nplan_of rs x) in
  (forall f, In f a <-> next_of d rs x f /\ ~ In f d) /\
  (forall f, In f r <-> In f d /\ fst f = x /\ ~ next_of d rs x f) /\
  StronglySorted flt a /\ StronglySorted flt r.
Proof.
  intros m d rs x Hm Ha. unfold rel_delta.
  set (np := nplan_of rs x).
  set (gen := norm (flat_map (flat_out m) (np_gens np))).
  assert (Hgen : forall f, In f gen <-> exists g, In g (np_gens np) /\ In f (apply_rule d g)).
  { intros f. unfold gen. rewrite (proj1 (norm_spec _)), in_flat_map.
    split; intros [g [Hg Hf]]; exists g; split; auto; [apply rule_out_iff, (flat_out_iff m d) | apply (flat_out_iff m d), rule_out_iff]; auto. }
  assert (Sgen : StronglySorted flt gen) by apply norm_spec.
  assert (Hlost : forall f, negb (existsb (keep_holds m f) (np_keeps np)) = true <->
                       ~ exists k, In k (np_keeps np) /\ keep_sem d (fst k) (snd k) f) by (intros f; apply lost_iff, Hm).
  assert (Hrem : forall l, StronglySorted flt l -> (forall f, In f l -> In f d /\ fst f = x) ->
            (forall f, In f d -> fst f = x -> ~ next_of d rs x f -> In f l) ->
            (forall f, In f (fresh (filter (fun f => negb (existsb (keep_holds m f) (np_keeps np))) l) gen) <->
                       In f d /\ fst f = x /\ ~ next_of d rs x f) /\
            StronglySorted flt (fresh (filter (fun f => negb (existsb (keep_holds m f) (np_keeps np))) l) gen)).
  { intros l Sl Hl1 Hl2. split; [| apply fresh_sorted, sorted_filter, Sl].
    intros f. rewrite (fresh_iff _ _ f (sorted_filter _ _ Sl) Sgen), filter_In, Hlost, Hgen. split.
    - intros [[Hf Hk] Hg]. destruct (Hl1 f Hf) as [Hfd Hfx]. split; [exact Hfd |]. split; [exact Hfx |].
      intros Hn. apply next_of_split in Hn as [[_ [_ Hk']] | Hg']; [apply Hk, Hk' | apply Hg, Hg'].
    - intros [Hfd [Hfx Hn]]. split; [split |].
      + apply Hl2; auto.
      + intros Hk. apply Hn. apply next_of_split. left. auto.
      + intros Hg. apply Hn. apply next_of_split. right. exact Hg. }
  split; [| split; [| split]].
  - intros f. rewrite filter_In, negb_true_iff, Hgen. split.
    + intros [Hg Hd]. split; [apply next_of_split; right; exact Hg |].
      intros Hf. apply (in_rmap_iff m d f Hm) in Hf. congruence.
    + intros [Hn Hd]. split.
      * apply next_of_split in Hn as [[Hf _] | Hg]; [contradiction | exact Hg].
      * destruct (in_rmap m f) eqn:E; [apply (in_rmap_iff m d f Hm) in E; contradiction | reflexivity].
  - replace (np_mode np) with (mode_of x (np_keeps np)) by reflexivity.
    unfold mode_of. destruct (existsb (fun k => negb (nonempty (snd k))) (np_keeps np)) eqn:Eall; cbv iota beta.
    + intros f. split; [intros [] |]. intros [Hfd [Hfx Hn]]. apply Hn. apply next_of_split. left.
      split; [exact Hfd |]. split; [exact Hfx |].
      apply existsb_exists in Eall as [[xs b] [Hk Hb]]. destruct b; [| discriminate].
      exists (xs, []). split; [exact Hk |]. destruct (keep_match rs x (xs, []) f d Hk Ha Hfd Hfx) as [E HE].
      exists E. split; [exact HE | exists E; left; reflexivity].
    + destruct (find (fun k => forallb is_neg (snd k)) (np_keeps np)) as [[xs0 b0]|] eqn:Ef; cbv iota beta.
      * apply find_some in Ef as [Hk0 Hneg]. cbn [snd] in Hneg.
        apply Hrem; [apply norm_spec | |].
        -- intros f Hf. apply (proj1 (norm_spec _)), in_flat_map in Hf as [cr [Hcr Hf]].
           apply (cand_sound d x xs0 b0 cr f Hcr). apply rule_out_iff, (flat_out_iff m d); auto.
        -- intros f Hfd Hfx Hn. apply (proj1 (norm_spec _)). apply in_flat_map.
           destruct (keep_match rs x (xs0, b0) f d Hk0 Ha Hfd Hfx) as [E HE]. cbn [fst] in HE.
           destruct (existsb (fun l => match l with LNeg y ps => existsb (matches E y ps) d | _ => false end) b0) eqn:Ew.
           ++ apply existsb_exists in Ew as [l [Hl Hw]]. destruct l as [| y ps | | |]; try discriminate.
              assert (Hd0 : distinct xs0 = true).
              { apply np_keeps_iff in Hk0 as [r [_ [_ Hr]]]. apply (keep_of_parts r xs0 b0 Hr). }
              destruct (cand_complete d x xs0 b0 y ps f E Hd0 Hl Hfd Hfx HE Hw) as [cr [Hcr Hf]].
              exists cr. split; [exact Hcr | apply (flat_out_iff m d); [exact Hm | apply rule_out_iff, Hf]].
           ++ exfalso. apply Hn. apply next_of_split. left. split; [exact Hfd |]. split; [exact Hfx |].
              exists (xs0, b0). split; [exact Hk0 |]. exists E. split; [exact HE |].
              apply (neg_body_iff d b0 E Hneg). intros y ps Hl.
              destruct (existsb (matches E y ps) d) eqn:Em; [| reflexivity].
              assert (existsb (fun l => match l with LNeg y ps => existsb (matches E y ps) d | _ => false end) b0 = true)
                by (apply existsb_exists; exists (LNeg y ps); split; [exact Hl | exact Em]).
              congruence.
      * replace (np_rel np) with x by reflexivity. apply Hrem; [apply norm_spec | |].
        -- intros f Hf. rewrite (proj1 (norm_spec _)) in Hf. unfold rfacts in Hf. apply (proj2 Hm) in Hf. exact Hf.
        -- intros f Hfd Hfx _. rewrite (proj1 (norm_spec _)). unfold rfacts. apply (proj2 Hm). auto.
  - apply sorted_filter, Sgen.
  - replace (np_mode np) with (mode_of x (np_keeps np)) by reflexivity. unfold mode_of.
    destruct (existsb (fun k => negb (nonempty (snd k))) (np_keeps np)); [constructor |].
    destruct (find (fun k => forallb is_neg (snd k)) (np_keeps np)) as [[xs0 b0]|];
      apply fresh_sorted, sorted_filter, norm_spec.
Qed.

Lemma next_new_iff : forall m d rs y a r f, rm_ok m d ->
  (forall f, In f a <-> next_of d rs y f /\ ~ In f d) ->
  (forall f, In f r <-> In f d /\ fst f = y /\ ~ next_of d rs y f) -> StronglySorted flt r ->
  (In f (fst (merge a (fresh (norm (rfacts m y)) r))) <-> next_of d rs y f).
Proof.
  intros m d rs y a r f Hm Ha Hr Sr.
  rewrite (proj1 (merge_spec _ _)), (fresh_iff _ _ f (proj2 (norm_spec _)) Sr), (proj1 (norm_spec _)).
  unfold rfacts. rewrite (proj2 Hm), Ha, Hr. destruct (next_of_dec d rs y f) as [Hn | Hn].
  - split; [tauto |]. intros _. destruct (in_dec fact_eq_dec f d); [right | left]; [| tauto].
    split; [split; [auto | apply (next_of_rel d rs y f Hn)] | tauto].
  - tauto.
Qed.

Lemma next_one_spec : forall m d rs y acc ad rm ch, rm_ok m d -> arity_ok d rs y ->
  let '(acc', ad', rm', ch') := next_one m (acc, ad, rm, ch) (nplan_of rs y) in
  (rm_wf acc -> rm_wf acc') /\
  (forall z f, z <> y -> (In f (rm_get acc' (VStr z)) <-> In f (rm_get acc (VStr z)))) /\
  ((forall f, In f (rm_get acc (VStr y)) <-> In f (rm_get m (VStr y))) ->
   forall f, In f (rm_get acc' (VStr y)) <-> next_of d rs y f) /\
  (forall f, In f ad' <-> In f ad \/ (next_of d rs y f /\ ~ In f d)) /\
  (forall f, In f rm' <-> In f rm \/ (In f d /\ fst f = y /\ ~ next_of d rs y f)) /\
  (forall z, In z ch' -> In z ch \/ z = y) /\ (forall z, In z ch -> In z ch') /\
  (~ In y ch' -> forall f, next_of d rs y f <-> In f d /\ fst f = y).
Proof.
  intros m d rs y acc ad rm ch Hm Har. unfold next_one.
  pose proof (rel_delta_spec m d rs y Hm Har) as Hd.
  destruct (rel_delta m (nplan_of rs y)) as [a r]. destruct Hd as [Ha [Hr [Sa Sr]]].
  replace (np_rel (nplan_of rs y)) with y by reflexivity.
  destruct (nonempty a || nonempty r) eqn:Ec.
  - split; [apply rm_wf_set |]. split; [| split; [| split; [| split; [| split; [| split]]]]].
    + intros z f Hz. rewrite rm_get_set. destruct (String.eqb y z) eqn:E; [apply String.eqb_eq in E; congruence | tauto].
    + intros _ f. rewrite rm_get_set, String.eqb_refl. apply (next_new_iff m d rs y a r f Hm Ha Hr Sr).
    + intros f. rewrite in_app_iff, Ha. tauto.
    + intros f. rewrite in_app_iff, Hr. tauto.
    + intros z [Hz | Hz]; auto.
    + intros z Hz. right. exact Hz.
    + intros Hn. exfalso. apply Hn. left. reflexivity.
  - apply orb_false_iff in Ec as [Ea Er]. destruct a; [| discriminate]. destruct r; [| discriminate].
    split; [auto |]. split; [| split; [| split; [| split; [| split; [| split]]]]].
    + intros z f _. tauto.
    + intros Hacc f. rewrite Hacc. rewrite (proj2 Hm). split.
      * intros [Hf Hfy]. destruct (next_of_dec d rs y f) as [Hn | Hn]; [exact Hn |].
        exfalso. apply (proj2 (Hr f)). auto.
      * intros Hn. split; [| apply (next_of_rel d rs y f Hn)].
        destruct (in_dec fact_eq_dec f d) as [Hf | Hf]; [exact Hf |]. exfalso. apply (proj2 (Ha f)). auto.
    + intros f. specialize (Ha f). simpl in Ha. tauto.
    + intros f. specialize (Hr f). simpl in Hr. tauto.
    + intros z Hz. auto.
    + auto.
    + intros _ f. split.
      * intros Hn. split; [| apply (next_of_rel d rs y f Hn)].
        destruct (in_dec fact_eq_dec f d) as [Hf | Hf]; [exact Hf |]. exfalso. apply (proj2 (Ha f)). auto.
      * intros [Hf Hfy]. destruct (next_of_dec d rs y f) as [Hn | Hn]; [exact Hn |].
        exfalso. apply (proj2 (Hr f)). auto.
Qed.

Theorem next_fold_spec : forall m d rs nh (acc : rmap) (ad rm : db) (ch : list rel) acc2 ad2 rm2 ch2, rm_ok m d -> NoDup nh ->
  (forall y, In y nh -> arity_ok d rs y) -> rm_wf acc ->
  (forall y f, In y nh -> (In f (rm_get acc (VStr y)) <-> In f (rm_get m (VStr y)))) ->
  fold_left (next_one m) (map (nplan_of rs) nh) (acc, ad, rm, ch) = (acc2, ad2, rm2, ch2) ->
  rm_wf acc2 /\
  (forall y f, In y nh -> (In f (rm_get acc2 (VStr y)) <-> next_of d rs y f)) /\
  (forall y f, ~ In y nh -> (In f (rm_get acc2 (VStr y)) <-> In f (rm_get acc (VStr y)))) /\
  (forall f, In f ad2 <-> In f ad \/ exists y, In y nh /\ next_of d rs y f /\ ~ In f d) /\
  (forall f, In f rm2 <-> In f rm \/ exists y, In y nh /\ In f d /\ fst f = y /\ ~ next_of d rs y f) /\
  (forall z, In z ch2 -> In z ch \/ In z nh) /\ (forall z, In z ch -> In z ch2) /\
  (forall y, In y nh -> ~ In y ch2 -> forall f, next_of d rs y f <-> In f d /\ fst f = y).
Proof.
  intros m d rs nh. induction nh as [|y nh IH]; intros acc ad rm ch acc2 ad2 rm2 ch2 Hm Hnd Har W Hacc Hf; cbn [map fold_left] in Hf.
  - injection Hf as <- <- <- <-. split; [exact W |]. split; [intros y f [] |]. split; [tauto |].
    split; [intros f; split; [auto | intros [H | [y [[] _]]]; exact H] |].
    split; [intros f; split; [auto | intros [H | [y [[] _]]]; exact H] |].
    split; [auto |]. split; [auto | intros y []].
  - inversion Hnd as [|y' nh' Hny Hnd']; subst.
    pose proof (next_one_spec m d rs y acc ad rm ch Hm (Har y (or_introl eq_refl))) as H1.
    destruct (next_one m (acc, ad, rm, ch) (nplan_of rs y)) as [[[acc1 ad1] rm1] ch1].
    destruct H1 as [W1 [O1 [Y1 [A1 [R1 [C1 [M1 N1]]]]]]].
    assert (Hacc1 : forall z f, In z nh -> (In f (rm_get acc1 (VStr z)) <-> In f (rm_get m (VStr z)))).
    { intros z f Hz. rewrite (O1 z f) by (intros E; subst; contradiction). apply Hacc. right. exact Hz. }
    specialize (IH acc1 ad1 rm1 ch1 acc2 ad2 rm2 ch2 Hm Hnd' (fun z Hz => Har z (or_intror Hz)) (W1 W) Hacc1 Hf).
    destruct IH as [W2 [Y2 [O2 [A2 [R2 [C2 [M2 N2]]]]]]].
    split; [exact W2 |]. split; [| split; [| split; [| split; [| split; [| split]]]]].
    + intros z f [Ez | Hz]; [subst z | apply Y2, Hz]. rewrite (O2 y f Hny). apply Y1. intros g. apply Hacc. left. reflexivity.
    + intros z f Hz. rewrite (O2 z f) by (intros C; apply Hz; right; exact C). apply O1. intros E. apply Hz. left. auto.
    + intros f. rewrite A2, A1. split.
      * intros [[H | H] | [z [Hz H]]]; [left; exact H | right; exists y; split; [left; reflexivity | exact H] | right; exists z; split; [right; exact Hz | exact H]].
      * intros [H | [z [[Ez | Hz] H]]]; [left; left; exact H | subst z; left; right; exact H | right; exists z; split; [exact Hz | exact H]].
    + intros f. rewrite R2, R1. split.
      * intros [[H | H] | [z [Hz H]]]; [left; exact H | right; exists y; split; [left; reflexivity | exact H] | right; exists z; split; [right; exact Hz | exact H]].
      * intros [H | [z [[Ez | Hz] H]]]; [left; left; exact H | subst z; left; right; exact H | right; exists z; split; [exact Hz | exact H]].
    + intros z Hz. apply C2 in Hz as [Hz | Hz].
      * apply C1 in Hz as [Hz | Ez]; [auto | subst z; right; left; reflexivity].
      * right. right. exact Hz.
    + intros z Hz. apply M2, M1, Hz.
    + intros z [Ez | Hz] Hn; [subst z |].
      * apply N1. intros C. apply Hn. apply M2, C.
      * apply (N2 z Hz Hn).
Qed.

(** ** Map keys, relation sets, and other glue *)

Lemma in_elements : forall (m : rmap) k e, In (k, e) (VMap.elements m) <-> VMap.find k m = Some e.
Proof.
  intros m k e. rewrite <- VMapF.find_mapsto_iff, VMapF.elements_mapsto_iff, InA_alt. split.
  - intros H. exists (k, e). split; [split; reflexivity | exact H].
  - intros [[k' e'] [[Hk He] Hin]]. cbn [fst snd] in Hk, He. unfold VMap.E.eq, ValueOTF.eq in Hk. subst. exact Hin.
Qed.

Lemma fold_keys_gen : forall (l : list (value * rentry)) acc x,
  In x (fold_left (fun a p => match fst p with VStr r => r :: a | _ => a end) l acc) <->
  In x acc \/ exists e, In (VStr x, e) l.
Proof.
  induction l as [|[k e] l IH]; intros acc x; simpl; [split; [auto | intros [H | [e []]]; exact H] |].
  rewrite IH. destruct k; simpl; split;
    try solve [intros [H | [e' H]]; [auto | right; exists e'; auto]];
    try solve [intros [H | [e' [H | H]]]; [auto | discriminate | right; exists e'; auto]].
  - intros [[H | H] | [e' H]]; [right; exists e; subst; auto | auto | right; exists e'; auto].
  - intros [H | [e' [H | H]]]; [auto | injection H as -> _; left; left; reflexivity | right; exists e'; auto].
Qed.

Lemma fold_keys_in : forall (m : rmap) x, rm_get m (VStr x) <> [] ->
  In x (VMap.fold (fun k _ acc => match k with VStr r => r :: acc | _ => acc end) m []).
Proof.
  intros m x H. rewrite VMap.fold_1, fold_keys_gen. right. unfold rm_get in H.
  destruct (VMap.find (VStr x) m) as [e|] eqn:E; [| contradiction]. exists e. apply in_elements, E.
Qed.

Lemma fold_facts_gen : forall (keep : rel -> bool) (l : list (value * rentry)) acc f,
  In f (fold_left (fun a p => (fun k e acc => match k with VStr r => if keep r then fst e ++ acc else acc | _ => acc end)
                                (fst p) (snd p) a) l acc) <->
  In f acc \/ exists r e, In (VStr r, e) l /\ keep r = true /\ In f (fst e).
Proof.
  intros keep. induction l as [|[k e] l IH]; intros acc f; simpl.
  - split; [auto | intros [H | [r [e [[] _]]]]; exact H].
  - rewrite IH. split.
    + intros [H | [r [e' [H1 H2]]]]; [| right; exists r, e'; auto].
      destruct k; try (left; exact H). destruct (keep s) eqn:Ek; [| left; exact H].
      apply in_app_iff in H as [H | H]; [right; exists s, e; auto | left; exact H].
    + intros [H | [r [e' [[H1 | H1] [H2 H3]]]]].
      * left. destruct k; try exact H. destruct (keep s); [apply in_app_iff; right |]; exact H.
      * injection H1 as -> ->. left. cbn. rewrite H2. apply in_app_iff. left. exact H3.
      * right. exists r, e'. auto.
Qed.

Lemma rm_facts_in : forall keep m f, In f (rm_facts keep m) <-> exists r, keep r = true /\ In f (rm_get m (VStr r)).
Proof.
  intros keep m f. unfold rm_facts. rewrite (proj1 (norm_spec _)), VMap.fold_1, fold_facts_gen. split.
  - intros [[] | [r [e [H1 [H2 H3]]]]]. exists r. split; [exact H2 |]. unfold rm_get. apply in_elements in H1. rewrite H1. exact H3.
  - intros [r [H1 H2]]. right. unfold rm_get in H2. destruct (VMap.find (VStr r) m) as [e|] eqn:E; [| contradiction].
    exists r, e. split; [apply in_elements, E |]. auto.
Qed.

Lemma uniq_In : forall l x, In x (uniq l) <-> In x l.
Proof.
  induction l as [|y l IH]; intros x; simpl; [tauto |].
  destruct (mem y l) eqn:E; simpl; rewrite IH; [| tauto].
  apply mem_iff in E. split; [auto | intros [<- | H]; auto].
Qed.

Lemma uniq_NoDup : forall l, NoDup (uniq l).
Proof.
  induction l as [|y l IH]; simpl; [constructor |].
  destruct (mem y l) eqn:E; [exact IH |]. constructor; [| exact IH].
  rewrite uniq_In. intros C. apply mem_iff in C. congruence.
Qed.

Lemma rs_of_In : forall l x, ValueSet.In (VStr x) (rs_of l) <-> In x l.
Proof.
  intros l x. unfold rs_of. rewrite rs_add_all_spec. split; [intros [H | H]; [| exact H] | auto].
  exfalso. apply (ValueSet.empty_spec H).
Qed.

Lemma fact_rels_In : forall fs x, In x (fact_rels fs) <-> exists f, In f fs /\ fst f = x.
Proof.
  intros fs x. unfold fact_rels. rewrite uniq_In, in_map_iff. split; intros [f [H1 H2]]; eauto.
Qed.

Lemma strata_sep_nh : forall ss nh x, strata_sep ss nh = true -> In x (flat_map heads ss) -> ~ In x nh.
Proof.
  induction ss as [|s ss IH]; intros nh x H Hx; [destruct Hx |].
  destruct (strata_sep_cons s ss nh H) as [Hh [_ H']]. apply heads_cons in Hx as [Hx | Hx].
  - apply (Hh x Hx).
  - apply (IH nh x H' Hx).
Qed.

Lemma run_strata_sorted : forall fuel ss d d', StronglySorted flt d -> run_strata fuel ss d = Some d' -> StronglySorted flt d'.
Proof.
  induction ss as [|s ss IH]; intros d d' Sd H; cbn [run_strata] in H; [injection H as <-; exact Sd |].
  destruct (saturate fuel s d) as [d1|] eqn:Hs; [| discriminate].
  apply (IH d1); [exact (saturate_sorted' fuel s d d1 Sd Hs) | exact H].
Qed.

(** Next-state facts of a relation are exactly what [apply_all] collects. *)
Lemma next_state_iff : forall d rs f,
  In f (fst (apply_all d rs [])) <-> In (fst f) (uniq (heads rs)) /\ next_of d rs (fst f) f.
Proof.
  intros d rs f. rewrite (proj1 (apply_all_spec d rs [])), uniq_In, in_flat_map. split.
  - intros [[] | [r [Hr Hf]]]. rewrite (apply_rule_head _ _ _ Hf). split; [apply in_heads, Hr |].
    exists r. auto.
  - intros [_ [r [Hr [_ Hf]]]]. right. eauto.
Qed.

(** Arity of state facts, from typing. *)
Lemma check_values_length : forall vs ts, check_values vs ts = true -> length vs = length ts.
Proof. induction vs as [|v vs IH]; destruct ts as [|t ts]; simpl; intros H; try discriminate; auto.
  apply andb_true_iff in H as [_ H]. f_equal. auto. Qed.

Lemma check_pats_length : forall ps ts G G', check_pats G ps ts = Some G' -> length ps = length ts.
Proof.
  induction ps as [|p ps IH]; destruct ts as [|t ts]; simpl; intros G G' H; try discriminate; auto.
  destruct p as [x| |c].
  - destruct (lookup G x) as [t'|]; [destruct (ty_eqb t' t); [| discriminate] |]; f_equal; eapply IH; eauto.
  - f_equal. eapply IH; eauto.
  - destruct (check_value c t); [| discriminate]. f_equal. eapply IH; eauto.
Qed.

Lemma arity_from_types : forall p d s y, wf_prog p = true -> db_ok (decls p) s ->
  (forall f, In f d -> fst f = y -> In f s) -> arity_ok d (next_rules p) y.
Proof.
  intros p d s y Hwf Hdb Hds k f Hk Hf Hfy. apply np_keeps_iff in Hk as [r [Hr [Hry Hkr]]].
  destruct k as [xs b]. destruct (keep_of_parts r xs b Hkr) as [_ [Hb _]]. cbn [fst].
  unfold wf_prog in Hwf. repeat rewrite andb_true_iff in Hwf. destruct Hwf as [[[[_ _] Hnext] _] _].
  rewrite forallb_forall in Hnext. specialize (Hnext r Hr). unfold check_rule in Hnext.
  destruct (find_decl (decls p) (head r)) as [dcl|] eqn:Hd; [| discriminate].
  destruct (check_body (decls p) [] (body r)) as [G|] eqn:Hcb; [| discriminate].
  rewrite Hb in Hcb. cbn [check_body] in Hcb.
  destruct (cols (decls p) (head r)) as [ts|] eqn:Hc; [| discriminate].
  destruct (check_pats [] (map PVar xs) ts) as [G1|] eqn:Hp; [| discriminate].
  apply check_pats_length in Hp. rewrite length_map in Hp.
  destruct (Hdb f (Hds f Hf Hfy)) as [ts' [Hc' Hv]]. rewrite Hfy, <- Hry, Hc in Hc'. injection Hc' as <-.
  rewrite (check_values_length _ _ Hv). symmetry. exact Hp.
Qed.

Corollary next_step_spec : forall m d rs nh acc' ad' rm' ch', rm_ok m d -> NoDup nh -> (forall y, In y nh -> arity_ok d rs y) ->
  next_step m (map (nplan_of rs) nh) m = (acc', ad', rm', ch') ->
  rm_wf acc' /\
  (forall y f, In y nh -> (In f (rm_get acc' (VStr y)) <-> next_of d rs y f)) /\
  (forall y f, ~ In y nh -> (In f (rm_get acc' (VStr y)) <-> In f (rm_get m (VStr y)))) /\
  (forall f, In f ad' <-> exists y, In y nh /\ next_of d rs y f /\ ~ In f d) /\
  (forall f, In f rm' <-> exists y, In y nh /\ In f d /\ fst f = y /\ ~ next_of d rs y f) /\
  (forall y, In y nh -> ~ In y ch' -> forall f, next_of d rs y f <-> In f d /\ fst f = y).
Proof.
  intros m d rs nh acc' ad' rm' ch' Hm Hnd Har Hf. unfold next_step in Hf.
  pose proof (next_fold_spec m d rs nh m [] [] [] acc' ad' rm' ch' Hm Hnd Har (proj1 Hm) (fun y f _ => iff_refl _) Hf) as H.
  destruct H as [W [Y [O [A [R [_ [_ N]]]]]]].
  split; [exact W |]. split; [exact Y |]. split; [exact O |]. split; [| split; [| exact N]].
  - intros f. rewrite A. simpl. tauto.
  - intros f. rewrite R. simpl. tauto.
Qed.

Lemma has_role_fst : forall D ro f, has_role D ro f = has_role D ro (fst f, []).
Proof. reflexivity. Qed.

Lemma find_decl_name : forall D x dcl, find_decl D x = Some dcl -> In x (map rname D).
Proof.
  induction D as [|d D IH]; intros x dcl H; simpl in H; [discriminate |].
  destruct (String.eqb (rname d) x) eqn:E; [apply String.eqb_eq in E; left; exact E | right; eapply IH; eauto].
Qed.

Lemma outputs_m : forall D m d, rm_ok m d -> StronglySorted flt d ->
  norm (flat_map (rfacts m) (filter (fun x => has_role D Output (x, [])) (map rname D))) = outputs D d.
Proof.
  intros D m d Hm Sd. rewrite outputs_eq. apply fsorted_unique; [apply norm_spec | apply sorted_filter, Sd |].
  intros f. rewrite (proj1 (norm_spec _)), in_flat_map, filter_In. split.
  - intros [x [Hx Hf]]. apply filter_In in Hx as [Hx Hr]. unfold rfacts in Hf.
    apply (proj2 Hm) in Hf as [Hf Hfx]. split; [exact Hf |]. rewrite has_role_fst, Hfx. exact Hr.
  - intros [Hf Hr]. exists (fst f). split; [| unfold rfacts; apply (proj2 Hm); auto].
    rewrite has_role_fst in Hr. apply filter_In. split; [| exact Hr].
    unfold has_role in Hr. destruct (find_decl D (fst (fst f, @nil value))) as [dcl|] eqn:E; [| discriminate].
    apply find_decl_name in E. exact E.
Qed.

(** ** The main theorem *)

(** A [pstate] stands for the state [s]. Without a previous tick its map
    holds exactly [s]. With one, it holds [s] for the relations no stratum
    defines, and for those the strata define, the facts of [dp], the
    database a previous run of the strata reached from some [dq]; [s] has
    only facts of next-rule relations, and outside [ch] the same facts as
    [dq]. *)
Definition pst_ok (fuel : nat) (p : prog) (ps : pstate) (s : db) : Prop :=
  StronglySorted flt s /\ rm_wf (ps_map ps) /\
  match ps_dirty ps with
  | None => agree_on (fun _ => True) (ps_map ps) s
  | Some ch =>
      strata_sep (strata p) (ip_nh (iplan_of p)) = true /\
      agree_on (fun x => ~ In x (flat_map heads (strata p))) (ps_map ps) s /\
      (forall f, In f s -> In (fst f) (ip_nh (iplan_of p))) /\
      exists dq dp, run_strata fuel (strata p) dq = Some dp /\ StronglySorted flt dq /\
        (forall f, In f dq -> ~ In (fst f) (flat_map heads (strata p))) /\
        agree_on (fun x => In x (flat_map heads (strata p))) (ps_map ps) dp /\
        same_on (fun x => ~ In x ch /\ ~ In x (flat_map heads (strata p))) s dq
  end.

Lemma pst_init_ok : forall fuel p s, StronglySorted flt s -> pst_ok fuel p (pst_init s) s.
Proof.
  intros fuel p s Ss. unfold pst_ok, pst_init. cbn [ps_map ps_dirty]. destruct (build_rmap_ok s) as [W A].
  split; [exact Ss |]. split; [exact W |]. intros r f _. apply A.
Qed.

Theorem pst_db_spec : forall fuel p ps s, pst_ok fuel p ps s -> pst_db (iplan_of p) ps = s.
Proof.
  intros fuel p [m dty] s [Ss [W Hc]]. unfold pst_db. cbn [ps_map ps_dirty] in *.
  destruct dty as [ch|].
  - destruct Hc as [Hsep [A [Hnh _]]]. apply fsorted_unique; [apply norm_spec | exact Ss |].
    intros f. rewrite rm_facts_in. split.
    + intros [r [Hr Hf]]. apply negb_true_iff in Hr. apply A in Hf as [Hf _]; [exact Hf |].
      intros C. apply mem_iff in C. cbn [ip_hs iplan_of] in Hr. congruence.
    + intros Hf. exists (fst f). split.
      * apply negb_true_iff. destruct (mem (fst f) (ip_hs (iplan_of p))) eqn:E; [| reflexivity].
        apply mem_iff in E. exfalso. apply (strata_sep_nh _ _ _ Hsep E). apply Hnh, Hf.
      * apply A; [| auto]. intros C. apply (strata_sep_nh _ _ _ Hsep C). apply Hnh, Hf.
  - apply fsorted_unique; [apply norm_spec | exact Ss |].
    intros f. rewrite rm_facts_in. split.
    + intros [r [_ Hf]]. apply Hc in Hf as [Hf _]; [exact Hf | exact I].
    + intros Hf. exists (fst f). split; [reflexivity |]. apply Hc; [exact I | auto].
Qed.

Lemma tick_sorted' : forall fuel p s inputs s' outs, tick fuel p s inputs = Some (s', outs) -> StronglySorted flt s'.
Proof.
  intros fuel p s inputs s' outs H. rewrite tick_eq in H.
  destruct (run_strata fuel (strata p) (add_facts inputs s)) as [d|]; [| discriminate].
  injection H as <- _. apply (proj1 (proj2 (proj2 (apply_all_spec d (next_rules p) [])))). constructor.
Qed.

(** [itick] computes [tick]: the same next state and outputs, the facts the
    state gained and lost, and a [pstate] that stands for the next state. *)
Theorem itick_spec : forall fuel p ps s inputs,
  wf_prog p = true -> db_ok (decls p) s -> pst_ok fuel p ps s ->
  match itick (iplan_of p) fuel ps inputs with
  | Some (ps', adds, dels, outs) =>
      exists s', tick fuel p s inputs = Some (s', outs) /\ pst_ok fuel p ps' s' /\
                 adds = fresh s' s /\ dels = fresh s s'
  | None => tick fuel p s inputs = None
  end.
Proof.
  intros fuel p ps s inputs Hwf Hdb Hok.
  pose proof (pst_db_spec fuel p ps s Hok) as Hdbs.
  unfold itick. destruct (itick_ok (iplan_of p) ps inputs) eqn:Hik.
  2: { unfold itick_full. rewrite Hdbs. change (ip_prog (iplan_of p)) with p.
       destruct (tick fuel p s inputs) as [[s' outs]|] eqn:Ht; [| reflexivity].
       exists s'. split; [reflexivity |]. split; [| split; reflexivity].
       apply pst_init_ok. eapply tick_sorted'; eauto. }
  destruct ps as [m dty]. destruct Hok as [Ss [W Hc]]. cbn [ps_map ps_dirty] in *.
  unfold itick_ok in Hik. cbn [ps_map ps_dirty] in Hik.
  apply andb_true_iff in Hik as [Hik Hbase]. apply andb_true_iff in Hik as [Hsep Hin].
  change (ip_ok (iplan_of p)) with (strata_sep (strata p) (uniq (heads (next_rules p)))) in Hsep.
  set (hs := flat_map heads (strata p)) in *. set (nh := uniq (heads (next_rules p))) in *.
  set (rs := next_rules p) in *.
  change (ip_hs (iplan_of p)) with hs in *. change (ip_nh (iplan_of p)) with nh in *.
  assert (Hinp : forall f, In f inputs -> ~ In (fst f) hs /\ ~ In (fst f) nh).
  { intros f Hf. apply negb_true_iff in Hin. split; intros C;
      (assert (existsb (fun r => mem r hs || mem r nh) (fact_rels inputs) = true) by
         (apply existsb_exists; exists (fst f); split; [apply fact_rels_In; eauto |];
          apply orb_true_iff; (left + right); apply mem_iff; exact C)); congruence. }
  assert (Hirs : forall x, In x (fact_rels inputs) -> ~ In x hs /\ ~ In x nh).
  { intros x Hx. apply fact_rels_In in Hx as [f [Hf <-]]. apply Hinp, Hf. }
  assert (Hnhhs : forall x, In x nh -> ~ In x hs) by (intros x Hx C; apply (strata_sep_nh _ _ _ Hsep C), Hx).
  (* what holds with and without a previous tick *)
  assert (U1 : agree_on (fun x => ~ In x hs) m s).
  { destruct dty as [ch|]; [apply (proj1 (proj2 Hc)) | intros r f _; apply Hc; exact I]. }
  assert (U2 : forall f, In f s -> ~ In (fst f) hs).
  { intros f Hf C. destruct dty as [ch|].
    - apply (Hnhhs (fst f)); [apply (proj1 (proj2 (proj2 Hc))), Hf | exact C].
    - apply negb_true_iff in Hbase.
      assert (existsb (fun r => nonempty (rfacts m r)) hs = true).
      { apply existsb_exists. exists (fst f). split; [exact C |]. unfold rfacts.
        destruct (rm_get m (VStr (fst f))) eqn:E; [| reflexivity].
        assert (H : In f (rm_get m (VStr (fst f)))) by (apply Hc; auto). rewrite E in H. destruct H. }
      congruence. }
  set (junk := junk_of (iplan_of p) (mk_pst m dty)).
  assert (U3 : forall x, In x junk <-> ~ In x nh /\ exists f, In f s /\ fst f = x).
  { intros x. unfold junk, junk_of. cbn [ps_map ps_dirty]. destruct dty as [ch|].
    - split; [intros [] |]. intros [Hx [f [Hf <-]]]. apply Hx. apply (proj1 (proj2 (proj2 Hc))), Hf.
    - rewrite filter_In, andb_true_iff, negb_true_iff. change (ip_nh (iplan_of p)) with nh. split.
      + intros [_ [Hm Hne]]. split; [intros C; apply mem_iff in C; congruence |].
        unfold rfacts in Hne. destruct (rm_get m (VStr x)) as [|f l] eqn:E; [discriminate |].
        exists f. apply Hc; [exact I |]. rewrite E. left. reflexivity.
      + intros [Hx [f [Hf <-]]]. assert (Hin1 : In f (rm_get m (VStr (fst f)))) by (apply Hc; auto).
        split; [apply fold_keys_in; intros E; rewrite E in Hin1; destruct Hin1 |].
        split; [destruct (mem (fst f) nh) eqn:E; [apply mem_iff in E; contradiction | reflexivity] |].
        unfold rfacts. destruct (rm_get m (VStr (fst f))); [destruct Hin1 | reflexivity]. }
  assert (U4 : forall x f, In x junk -> (In f (rfacts m x) <-> In f s /\ fst f = x)).
  { intros x f Hx. unfold junk, junk_of in Hx. cbn [ps_map ps_dirty] in Hx. destruct dty as [ch|]; [destruct Hx |].
    unfold rfacts. apply Hc. exact I. }
  set (d0 := add_facts inputs s).
  assert (S0 : StronglySorted flt d0) by (apply add_facts_sorted, Ss).
  assert (Hd0 : forall f, In f d0 <-> In f inputs \/ In f s).
  { intros f. unfold d0. split; [apply in_add_facts | intros [H | H]; [apply add_facts_in | apply add_facts_keep]; exact H]. }
  assert (Hd0s : forall f, ~ In (fst f) (fact_rels inputs) -> (In f d0 <-> In f s)).
  { intros f Hn. rewrite Hd0. split; [intros [H | H]; [exfalso; apply Hn, fact_rels_In; eauto | exact H] | auto]. }
  set (m0 := rm_add inputs m).
  assert (W0 : rm_wf m0) by (apply rm_wf_add, W).
  assert (A0 : agree_on (fun x => ~ In x hs) m0 d0).
  { intros r f Hr. unfold m0. rewrite (in_rm_add inputs m r f W), (U1 r f Hr), Hd0. tauto. }
  assert (Hnh0 : forall f, In f d0 -> ~ In (fst f) hs).
  { intros f Hf. apply Hd0 in Hf as [Hf | Hf]; [apply Hinp, Hf | apply U2, Hf]. }
  assert (Hcache : match option_map (fun ch => rs_of (fact_rels inputs ++ ch)) dty with
                   | Some D => cache_inv fuel (strata p) D m0 d0 | None => True end).
  { destruct dty as [ch|]; [| exact I]. cbn [option_map].
    destruct Hc as [_ [_ [_ [dq [dp [Hq [Sq [Hnq [Adp Sdq]]]]]]]]].
    exists dq, dp. split; [exact Hq |]. split; [exact Sq |]. split; [exact Hnq |]. split.
    - intros r f Hr. unfold m0. rewrite (in_rm_add inputs m r f W), (Adp r f Hr). split; [| auto].
      intros [H | [Hf Hfr]]; [exact H | exfalso; apply (proj1 (Hinp f Hf)); rewrite Hfr; exact Hr].
    - intros x vs [HD Hx]. rewrite rs_of_In, in_app_iff in HD.
      rewrite (Hd0s (x, vs)) by (cbn [fst]; tauto). apply Sdq. tauto. }
  pose proof (run_strata_c_spec fuel nh (strata p) _ m0 d0 Hsep W0 S0 A0 Hnh0 Hcache) as Hrs.
  unfold itick_go. cbn [ps_map ps_dirty]. fold m0. fold junk.
  change (ip_strata (iplan_of p)) with (map splan_of (strata p)).
  rewrite tick_eq. fold d0.
  destruct (run_strata_c fuel (map splan_of (strata p)) (option_map (fun ch => rs_of (fact_rels inputs ++ ch)) dty) m0)
    as [mf|] eqn:Erc; [| rewrite Hrs; reflexivity].
  destruct Hrs as [d [Hd [Wf Af]]]. rewrite Hd.
  assert (Sd : StronglySorted flt d) by exact (run_strata_sorted fuel (strata p) d0 d S0 Hd).
  destruct (run_strata_frozen fuel (strata p) d0 d Hd) as [G0 F0].
  assert (Hmf : rm_ok mf d) by (apply agree_rm_ok; auto).
  set (m1 := rm_index (ip_nix (iplan_of p)) mf).
  assert (Hm1 : rm_ok m1 d) by (apply rm_index_ok, Hmf).
  assert (K1 : forall f, In (fst f) nh -> (In f d <-> In f s)).
  { intros [x vs] Hf. cbn [fst] in Hf. rewrite <- (F0 x vs) by (apply Hnhhs, Hf).
    rewrite Hd0. split; [intros [H | H]; [exfalso; apply (proj2 (Hinp _ H)), Hf | exact H] | auto]. }
  assert (Har : forall y, In y nh -> arity_ok d rs y).
  { intros y Hy. apply (arity_from_types p d s y Hwf Hdb). intros f Hf Hfy. apply K1; [rewrite Hfy; exact Hy | exact Hf]. }
  change (ip_next (iplan_of p)) with (map (nplan_of rs) nh).
  destruct (next_step m1 (map (nplan_of rs) nh) m1) as [[[m2 ad] rm] ch] eqn:Ef.
  pose proof (next_step_spec m1 d rs nh m2 ad rm ch Hm1 (uniq_NoDup _) Har Ef) as Hn.
  destruct Hn as [W2 [Y2 [O2 [A2 [R2 N2]]]]].
  set (s' := fst (apply_all d rs [])).
  assert (Hs' : forall f, In f s' <-> In (fst f) nh /\ next_of d rs (fst f) f) by (intros f; apply next_state_iff).
  assert (Ss' : StronglySorted flt s') by (apply (proj1 (proj2 (proj2 (apply_all_spec d rs [])))); constructor).
  assert (Hm1d : forall r f, In f (rm_get m1 (VStr r)) <-> In f d /\ fst f = r) by (intros r f; apply (proj2 Hm1)).
  exists s'. split.
  { change (ip_outs (iplan_of p)) with (filter (fun x => has_role (decls p) Output (x, [])) (map rname (decls p))).
    rewrite (outputs_m (decls p) mf d Hmf Sd). reflexivity. }
  split; [| split].
  - unfold pst_ok. cbn [ps_map ps_dirty]. split; [exact Ss' |]. split; [apply rm_wf_clear, W2 |].
    change (ip_nh (iplan_of p)) with nh. split; [exact Hsep |]. split; [| split].
    + intros r f Hr. rewrite rm_get_clear. destruct (mem r (junk ++ fact_rels inputs)) eqn:Ej.
      * apply mem_iff, in_app_iff in Ej.
        assert (Hrn : ~ In r nh) by (destruct Ej as [Ej | Ej]; [apply U3, Ej | apply Hirs, Ej]).
        split; [intros [] |]. intros [Hf Hfr]. apply Hs' in Hf as [Hf _]. rewrite Hfr in Hf. contradiction.
      * destruct (in_dec string_dec r nh) as [Hrn | Hrn].
        -- rewrite (Y2 r f Hrn). split.
           ++ intros Hn. assert (Hfr : fst f = r) by apply (next_of_rel d rs r f Hn).
              split; [apply Hs'; rewrite Hfr; auto | exact Hfr].
           ++ intros [Hf Hfr]. apply Hs' in Hf as [_ Hf]. rewrite Hfr in Hf. exact Hf.
        -- rewrite (O2 r f Hrn), Hm1d. split.
           ++ intros [Hf Hfr]. exfalso. assert (Hf0 : In f d0) by (destruct f as [x vs]; cbn [fst] in Hfr; subst x; apply (proj2 (F0 r vs Hr)); exact Hf).
              apply Hd0 in Hf0 as [Hf0 | Hf0].
              ** assert (In r (fact_rels inputs)) by (apply fact_rels_In; eauto).
                 assert (mem r (junk ++ fact_rels inputs) = true) by (apply mem_iff, in_app_iff; auto). congruence.
              ** assert (In r junk) by (apply U3; split; [exact Hrn | eauto]).
                 assert (mem r (junk ++ fact_rels inputs) = true) by (apply mem_iff, in_app_iff; auto). congruence.
           ++ intros [Hf Hfr]. apply Hs' in Hf as [Hf _]. rewrite Hfr in Hf. contradiction.
    + intros f Hf. apply Hs' in Hf as [Hf _]. exact Hf.
    + exists d0, d. split; [exact Hd |]. split; [exact S0 |]. split; [exact Hnh0 |]. split.
      * intros r f Hr. rewrite rm_get_clear.
        assert (Ej : mem r (junk ++ fact_rels inputs) = false).
        { destruct (mem r (junk ++ fact_rels inputs)) eqn:E; [| reflexivity]. exfalso.
          apply mem_iff, in_app_iff in E as [E | E].
          - apply U3 in E as [_ [f' [Hf' <-]]]. apply (U2 f' Hf' Hr).
          - apply (proj1 (Hirs r E) Hr). }
        rewrite Ej, (O2 r f) by (intros C; apply (Hnhhs r C Hr)). apply Hm1d.
      * intros x vs [Hx Hxh]. rewrite !in_app_iff in Hx.
        rewrite (Hd0s (x, vs)) by (cbn [fst]; tauto).
        destruct (in_dec string_dec x nh) as [Hxn | Hxn].
        -- rewrite Hs'. cbn [fst]. rewrite (N2 x Hxn) by tauto. cbn [fst].
           rewrite <- (K1 (x, vs)) by exact Hxn. tauto.
        -- rewrite Hs'. cbn [fst]. split; [intros [H _]; contradiction |].
           intros Hf. exfalso. apply Hx. left. apply U3. split; [exact Hxn | exists (x, vs); auto].
  - apply fsorted_unique; [apply norm_spec | apply fresh_sorted, Ss' |].
    intros f. rewrite (proj1 (norm_spec _)), (fresh_iff _ _ f Ss' Ss), A2. split.
    + intros [y [Hy [Hn Hnd]]]. assert (Hfy : fst f = y) by apply (next_of_rel d rs y f Hn).
      split; [apply Hs'; rewrite Hfy; auto |]. intros Hfs. apply Hnd. apply K1; [rewrite Hfy; exact Hy | exact Hfs].
    + intros [Hf Hfs]. apply Hs' in Hf as [Hy Hn]. exists (fst f). split; [exact Hy |]. split; [exact Hn |].
      intros Hfd. apply Hfs. apply K1; [exact Hy | exact Hfd].
  - apply fsorted_unique; [apply norm_spec | apply fresh_sorted, Ss |].
    intros f. rewrite (proj1 (norm_spec _)), in_app_iff, in_flat_map, R2, (fresh_iff _ _ f Ss Ss'). split.
    + intros [[x [Hx Hf]] | [y [Hy [Hfd [Hfy Hn]]]]].
      * apply (U4 x f Hx) in Hf as [Hf Hfx]. split; [exact Hf |]. intros Hs. apply Hs' in Hs as [Hs _].
        apply U3 in Hx as [Hx _]. rewrite Hfx in Hs. contradiction.
      * split; [apply K1; [rewrite Hfy; exact Hy | exact Hfd] |]. intros Hs. apply Hs' in Hs as [_ Hs]. rewrite Hfy in Hs. contradiction.
    + intros [Hf Hfs]. destruct (in_dec string_dec (fst f) nh) as [Hy | Hy].
      * right. exists (fst f). split; [exact Hy |]. split; [apply K1; [exact Hy | exact Hf] |]. split; [reflexivity |].
        intros Hn. apply Hfs. apply Hs'. auto.
      * left. exists (fst f). split; [apply U3; split; [exact Hy | eauto] |]. apply U4; [apply U3; split; [exact Hy | eauto] |]. auto.
Qed.
