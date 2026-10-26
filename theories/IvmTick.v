(** * Incremental ticks that maintain non-recursive strata

    [Ivm.ivm_m_spec] computes a stratum's new output from its old output,
    the previous database and the new one. This file uses it in incremental
    ticks: the carried state keeps the previous tick's final relation map
    [P] (the database its strata were evaluated on); a re-evaluated
    non-recursive stratum whose rules qualify ([sp_ivm]) is maintained
    instead of recomputed ([stratum_ivm]), with exactly the map the
    recomputation gives ([stratum_ivm_eq]). *)

From Stdlib Require Import String List Bool Lia Setoid Sorting.Sorted.
From OC Require Import Types Order Expr Rules Safety Incr IncrProof Plan Ivm.
Import ListNotations.

(** ** Maps whose entries hold facts of their relation *)

Definition keyed (m : rmap) : Prop := forall r f, In f (rm_get m (VStr r)) -> fst f = r.

Lemma keyed_add : forall nd m, rm_wf m -> keyed m -> keyed (rm_add nd m).
Proof.
  intros nd m W K r f H. apply (in_rm_add nd m r f W) in H as [H | [_ H]]; [apply (K r f H) | exact H].
Qed.

Lemma keyed_clear : forall rs m, keyed m -> keyed (rm_clear rs m).
Proof.
  intros rs m K r f H. rewrite rm_get_clear in H. destruct (mem r rs); [destruct H | apply (K r f H)].
Qed.

Lemma keyed_index : forall rels m, keyed m -> keyed (rm_index rels m).
Proof. intros rels m K r f H. rewrite rm_get_index in H. apply (K r f H). Qed.

(** A database with a map's facts of some relations. *)
Definition db_of (m : rmap) (xs : list rel) : db := norm (flat_map (fun x => rm_get m (VStr x)) xs).

Lemma db_of_in : forall m xs f, In f (db_of m xs) <-> exists x, In x xs /\ In f (rm_get m (VStr x)).
Proof. intros m xs f. unfold db_of. rewrite (proj1 (norm_spec _)), in_flat_map. tauto. Qed.

Lemma db_of_sorted : forall m xs, StronglySorted flt (db_of m xs).
Proof. intros m xs. apply norm_spec. Qed.

Lemma db_of_agree : forall m (xs : list rel), keyed m -> agree_on (fun x => In x xs) m (db_of m xs).
Proof.
  intros m xs K r f Hr. rewrite db_of_in. split.
  - intros H. split; [exists r; split; assumption | apply (K r f H)].
  - intros [[x [Hx H]] Hfr]. rewrite <- Hfr. rewrite (K x f H). exact H.
Qed.

(** ** One stratum *)

Definition sp_ivm (sp : splan) : bool := negb (sp_own sp) && forallb ivm_ok (sp_rules sp).

(** The previous map is a model of the stratum: its heads hold exactly
    what the rules derive from its facts. *)
Definition consistent (P : rmap) (sp : splan) : Prop :=
  forall f, In f (flat_map (rfacts P) (sp_heads sp)) <->
            In f (flat_map (rule_out (db_of P (sp_reads sp))) (sp_rules sp)).

(** A stratum that is re-evaluated, given the previous final map [P] and the
    relations [D] that may have changed since it. The map passed in still
    holds the stratum's previous output. *)
Definition stratum_ivm (fuel : nat) (sp : splan) (prs : list prule) (P : rmap) (D : rset) (m : rmap) : option rmap :=
  if sp_ivm sp then
    match fuel with
    | O => None
    | S _ =>
        let m0 := rm_clear (sp_heads sp) m in
        let m1 := rm_index (sp_ix sp) m0 in
        let chs := filter (fun x => rs_mem x D) (sp_reads sp) in
        Some (rm_add (ivm_out_m P m1 chs (sp_rules sp) (flat_map (rfacts m) (sp_heads sp))) m1)
    end
  else stratum_mp fuel sp prs (rm_clear (sp_heads sp) m).

Lemma rm_add_norm : forall nd1 nd2 m, (forall f, In f nd1 <-> In f nd2) -> rm_add nd1 m = rm_add nd2 m.
Proof. intros nd1 nd2 m H. unfold rm_add. rewrite (norm_ext nd1 nd2 H). reflexivity. Qed.

Lemma body_rels_lit_ex : forall ls x, In x (body_rels ls) ->
  exists l, In l ls /\ match l with LPos y _ | LNeg y _ => y = x | _ => False end.
Proof.
  induction ls as [|l ls IH]; intros x Hx; [destruct Hx |].
  destruct l as [y ps | y ps | y e | e | y e]; cbn in Hx.
  - destruct Hx as [<- | Hx]; [exists (LPos y ps); split; [left; reflexivity | reflexivity] |].
    destruct (IH x Hx) as [l' [H1 H2]]. exists l'. split; [right; exact H1 | exact H2].
  - destruct Hx as [<- | Hx]; [exists (LNeg y ps); split; [left; reflexivity | reflexivity] |].
    destruct (IH x Hx) as [l' [H1 H2]]. exists l'. split; [right; exact H1 | exact H2].
  - destruct (IH x Hx) as [l' [H1 H2]]. exists l'. split; [right; exact H1 | exact H2].
  - destruct (IH x Hx) as [l' [H1 H2]]. exists l'. split; [right; exact H1 | exact H2].
  - destruct (IH x Hx) as [l' [H1 H2]]. exists l'. split; [right; exact H1 | exact H2].
Qed.

Lemma reads_not_heads : forall s x, reads_own s = false -> In x (flat_map (fun r => body_rels (body r)) s) ->
  ~ In x (heads s).
Proof.
  intros s x Ho Hx Hh. apply in_flat_map in Hx as [r [Hr Hx]].
  destruct (body_rels_lit_ex (body r) x Hx) as [l [Hl Hlx]].
  assert (existsb (fun r => existsb (fun l => match l with LPos x _ | LNeg x _ => mem x (heads s) | _ => false end) (body r)) s = true).
  { apply existsb_exists. exists r. split; [exact Hr |]. apply existsb_exists. exists l. split; [exact Hl |].
    destruct l as [y ps | y ps | | |]; try contradiction; subst y; apply mem_iff, Hh. }
  unfold reads_own in Ho. congruence.
Qed.

Theorem stratum_ivm_eq : forall fuel s P D m,
  rm_wf P -> rm_wf m -> keyed P -> keyed m ->
  (sp_ivm (splan_of s) = true ->
     consistent P (splan_of s) /\
     (forall x, In x (sp_reads (splan_of s)) -> rs_mem x D = false ->
        forall f, In f (rm_get P (VStr x)) <-> In f (rm_get m (VStr x))) /\
     (forall h f, In h (heads s) -> (In f (rm_get m (VStr h)) <-> In f (rm_get P (VStr h))))) ->
  stratum_ivm fuel (splan_of s) (map compile_rule s) P D m =
  stratum_mp fuel (splan_of s) (map compile_rule s) (rm_clear (heads s) m).
Proof.
  intros fuel s P D m WP Wm KP Km Hc. unfold stratum_ivm.
  destruct (sp_ivm (splan_of s)) eqn:Hiv; [| reflexivity].
  destruct (Hc eq_refl) as [Hcons [Hsame Hheads]]. clear Hc.
  unfold sp_ivm in Hiv. apply andb_true_iff in Hiv as [Hown Hok]. apply negb_true_iff in Hown.
  cbn [sp_own sp_rules sp_heads sp_reads sp_ix splan_of] in *.
  unfold stratum_mp. cbn [sp_own splan_of]. rewrite Hown.
  destruct fuel as [|fuel']; [reflexivity |]. f_equal.
  set (reads := flat_map (fun r => body_rels (body r)) s) in *.
  set (m1 := rm_index (rules_ix_rels s) (rm_clear (heads s) m)).
  assert (W1 : rm_wf m1) by (apply rm_wf_index, rm_wf_clear, Wm).
  assert (K1 : keyed m1) by (apply keyed_index, keyed_clear, Km).
  assert (Hm1 : forall x, In x reads -> rm_get m1 (VStr x) = rm_get m (VStr x)).
  { intros x Hx. unfold m1. rewrite rm_get_index, rm_get_clear.
    destruct (mem x (heads s)) eqn:E; [| reflexivity]. exfalso. apply (reads_not_heads s x Hown Hx), mem_iff, E. }
  set (dnew := db_of m1 reads). set (dold := db_of P reads).
  assert (An : agree_on (fun x => In x reads) m1 dnew) by (apply db_of_agree, K1).
  assert (Ao : agree_on (fun x => In x reads) P dold) by (apply db_of_agree, KP).
  assert (Hq : forall r x, In r s -> In x (body_rels (body r)) -> In x reads) by (intros r x Hr Hx; apply in_flat_map; eauto).
  apply rm_add_norm. intros f.
  rewrite (ivm_m_spec s P m1 dold dnew reads (filter (fun x => rs_mem x D) reads) _ Hok WP W1 Ao An Hq).
  - rewrite flat_map_map, !in_flat_map. split; intros [r [Hr Hf]]; exists r; split; auto.
    + rewrite plan_out_eq. apply (flat_out_agree m1 dnew r f W1); [| exact Hf].
      intros x f' Hx. apply An, (Hq r x Hr Hx).
    + rewrite plan_out_eq in Hf. apply (flat_out_agree m1 dnew r f W1) in Hf; [exact Hf |].
      intros x f' Hx. apply An, (Hq r x Hr Hx).
  - intros x Hx. apply filter_In in Hx. apply Hx.
  - intros x f' Hx Hn. rewrite Hm1 by exact Hx. apply Hsame; [exact Hx |].
    destruct (rs_mem x D) eqn:E; [| reflexivity]. exfalso. apply Hn. apply filter_In. auto.
  - intros f'. transitivity (In f' (flat_map (rfacts P) (heads s))); [| exact (Hcons f')]. rewrite !in_flat_map. unfold rfacts.
    split; intros [h [Hh Hf]]; exists h; split; auto; apply (Hheads h f' Hh); auto.
Qed.

(** ** What one re-evaluated stratum does to the map *)

Lemma stratum_step : forall fuel s m m1, rm_wf m -> keyed m ->
  stratum_m fuel (splan_of s) (rm_clear (heads s) m) = Some m1 ->
  rm_wf m1 /\ keyed m1 /\
  (forall x, ~ In x (heads s) -> forall f, In f (rm_get m1 (VStr x)) <-> In f (rm_get m (VStr x))) /\
  (reads_own s = false -> consistent m1 (splan_of s)).
Proof.
  intros fuel s m m1 W K Hs.
  set (m0 := rm_clear (heads s) m) in *.
  assert (W0 : rm_wf m0) by (apply rm_wf_clear, W).
  assert (K0 : keyed m0) by (apply keyed_clear, K).
  set (reads := flat_map (fun r => body_rels (body r)) s).
  set (d := db_of m0 (reads ++ heads s)).
  assert (A0 : agree_on (rs_rels s) m0 d) by (apply db_of_agree, K0).
  pose proof (stratum_m_spec fuel s m0 d W0 (db_of_sorted _ _) A0) as Hsp. rewrite Hs in Hsp.
  destruct Hsp as [d1 [Hd1 [W1 H1]]].
  assert (Hm0h : forall h, In h (heads s) -> rm_get m0 (VStr h) = []).
  { intros h Hh. unfold m0. rewrite rm_get_clear. destruct (mem h (heads s)) eqn:E; [reflexivity |].
    exfalso. apply mem_iff in Hh. congruence. }
  assert (Hm0x : forall x, ~ In x (heads s) -> rm_get m0 (VStr x) = rm_get m (VStr x)).
  { intros x Hx. unfold m0. rewrite rm_get_clear. destruct (mem x (heads s)) eqn:E; [| reflexivity].
    exfalso. apply Hx, mem_iff, E. }
  assert (K1 : keyed m1).
  { intros r f Hf. apply H1 in Hf as [Hf | [_ [Hfr _]]]; [apply (K0 r f Hf) | exact Hfr]. }
  assert (F1 : forall x, ~ In x (heads s) -> forall f, In f (rm_get m1 (VStr x)) <-> In f (rm_get m (VStr x))).
  { intros x Hx f. rewrite H1, Hm0x by exact Hx. split; [intros [H | [_ [_ H]]]; [exact H | contradiction] | auto]. }
  split; [exact W1 |]. split; [exact K1 |]. split; [exact F1 |].
  intros Hown.
  assert (Hd1s : forall f, In f d1 <-> In f d \/ In f (flat_map (apply_rule d) s)).
  { rewrite saturate_eq in Hd1. destruct fuel as [|n]; [discriminate |]. cbn [saturate_ref] in Hd1.
    destruct (apply_all d s d) as [d' ch] eqn:Ea. rewrite Hown in Hd1. cbn in Hd1. injection Hd1 as <-.
    intros f. pose proof (proj1 (apply_all_spec d s d) f) as H. rewrite Ea in H. exact H. }
  assert (Hsame : forall r, In r s -> same_on (rule_rels r) d (db_of m1 reads)).
  { intros r Hr x vs Hx. assert (Hxr : In x reads) by (apply in_flat_map; exists r; split; [exact Hr | exact Hx]).
    assert (Hxh : ~ In x (heads s)) by (apply (reads_not_heads s x Hown), Hxr).
    assert (E1 : In (x, vs) d <-> In (x, vs) (rm_get m0 (VStr x))).
    { rewrite (A0 x (x, vs)) by (unfold rs_rels; apply in_app_iff; left; exact Hxr). cbn. tauto. }
    assert (E2 : In (x, vs) (db_of m1 reads) <-> In (x, vs) (rm_get m1 (VStr x))).
    { rewrite (db_of_agree m1 reads K1 x (x, vs) Hxr). cbn. tauto. }
    rewrite E1, E2, (F1 x Hxh), (Hm0x x Hxh). reflexivity. }
  intros f. cbn [sp_heads sp_rules sp_reads splan_of]. rewrite !in_flat_map. split.
  - intros [h [Hh Hf]]. unfold rfacts in Hf. apply H1 in Hf. rewrite (Hm0h h Hh) in Hf.
    destruct Hf as [[] | [Hf [Hfh _]]]. apply Hd1s in Hf as [Hf | Hf].
    + exfalso. apply db_of_in in Hf as [y [Hy Hfy]]. pose proof (K0 y f Hfy) as Hy'.
      apply in_app_iff in Hy as [Hy | Hy].
      * apply (reads_not_heads s y Hown Hy). rewrite <- Hy', Hfh. exact Hh.
      * rewrite (Hm0h y Hy) in Hfy. destruct Hfy.
    + apply in_flat_map in Hf as [r [Hr Hf]]. exists r. split; [exact Hr |].
      apply rule_out_iff. apply (apply_rule_same d (db_of m1 reads) r f (Hsame r Hr)), Hf.
  - intros [r [Hr Hf]]. apply rule_out_iff in Hf.
    apply (apply_rule_same d (db_of m1 reads) r f (Hsame r Hr)) in Hf.
    exists (head r). split; [apply in_heads, Hr |]. unfold rfacts. apply H1. right.
    split; [apply Hd1s; right; apply in_flat_map; exists r; split; assumption |].
    split; [apply (apply_rule_head d r f Hf) | apply in_heads, Hr].
Qed.

Lemma consistent_ext : forall s M1 M2, keyed M1 -> keyed M2 ->
  (forall x, In x (heads s) \/ In x (flat_map (fun r => body_rels (body r)) s) ->
     forall f, In f (rm_get M1 (VStr x)) <-> In f (rm_get M2 (VStr x))) ->
  consistent M1 (splan_of s) -> consistent M2 (splan_of s).
Proof.
  intros s M1 M2 K1 K2 H C f. cbn [sp_heads sp_reads sp_rules splan_of] in *.
  set (reads := flat_map (fun r => body_rels (body r)) s) in *.
  assert (Hh : In f (flat_map (rfacts M2) (heads s)) <-> In f (flat_map (rfacts M1) (heads s))).
  { rewrite !in_flat_map. unfold rfacts. split; intros [h [Hh' Hf]]; exists h; split; auto; apply (H h (or_introl Hh')); auto. }
  assert (Hr : In f (flat_map (rule_out (db_of M1 reads)) s) <-> In f (flat_map (rule_out (db_of M2 reads)) s)).
  { rewrite !in_flat_map. split; intros [r [Hr' Hf]]; exists r; split; auto; apply rule_out_iff; apply rule_out_iff in Hf;
      revert Hf; apply apply_rule_same; intros x vs Hx;
      (assert (Hxr : In x reads) by (apply in_flat_map; exists r; split; [exact Hr' | exact Hx]));
      (assert (E1 : In (x, vs) (db_of M1 reads) <-> In (x, vs) (rm_get M1 (VStr x)))
         by (rewrite (db_of_agree M1 reads K1 x (x, vs) Hxr); cbn; tauto));
      (assert (E2 : In (x, vs) (db_of M2 reads) <-> In (x, vs) (rm_get M2 (VStr x)))
         by (rewrite (db_of_agree M2 reads K2 x (x, vs) Hxr); cbn; tauto));
      rewrite E1, E2, (H x (or_intror Hxr)); tauto. }
  rewrite Hh, (C f). exact Hr.
Qed.

(** ** All strata *)

Fixpoint run_strata_ivm (fuel : nat) (sps : list (splan * list prule)) (D : rset) (P m : rmap) : option rmap :=
  match sps with
  | [] => Some m
  | (sp, prs) :: sps' =>
      if dirty_in (Some D) (sp_reads sp) then
        match stratum_ivm fuel sp prs P D m with
        | Some m1 =>
            let ch := filter (fun r => negb (facts_eqb (rfacts m r) (rfacts m1 r))) (sp_heads sp) in
            run_strata_ivm fuel sps' (rs_add_all ch D) P m1
        | None => None
        end
      else run_strata_ivm fuel sps' D P m
  end.

Definition srels (ss : list (list rule)) (x : rel) : Prop :=
  In x (flat_map heads ss) \/ In x (flat_map (fun s => flat_map (fun r => body_rels (body r)) s) ss).

(** What the strata still to run need of the previous map, the dirty set
    and the current map. *)
Definition inv_r (P : rmap) (D : rset) (m : rmap) (ss : list (list rule)) : Prop :=
  rm_wf P /\ rm_wf m /\ keyed P /\ keyed m /\
  (forall s, In s ss -> sp_ivm (splan_of s) = true -> consistent P (splan_of s)) /\
  (forall x, In x (flat_map heads ss) -> ~ ValueSet.In (VStr x) D) /\
  (forall x, srels ss x -> ~ ValueSet.In (VStr x) D ->
     forall f, In f (rm_get m (VStr x)) <-> In f (rm_get P (VStr x))).

Lemma dirty_some : forall D l, dirty_in (Some D) l = false -> forall x, In x l -> ~ ValueSet.In (VStr x) D.
Proof.
  intros D l H x Hx C. cbn in H. assert (existsb (fun y => rs_mem y D) l = true).
  { apply existsb_exists. exists x. split; [exact Hx | apply rs_mem_spec, C]. }
  congruence.
Qed.

Lemma facts_eqb_refl_local : forall a, facts_eqb a a = true.
Proof. induction a as [|x a IH]; [reflexivity |]. cbn. rewrite fact_cmp_refl. exact IH. Qed.

Lemma inv_r_step : forall fuel s ss nh P D m m1,
  strata_sep (s :: ss) nh = true -> inv_r P D m (s :: ss) ->
  stratum_m fuel (splan_of s) (rm_clear (heads s) m) = Some m1 ->
  inv_r P (rs_add_all (filter (fun r => negb (facts_eqb (rfacts m r) (rfacts m1 r))) (heads s)) D) m1 ss.
Proof.
  intros fuel s ss nh P D m m1 Hsep [WP [Wm [KP [Km [Hc [Hh Hx]]]]]] Hs.
  destruct (strata_sep_cons s ss nh Hsep) as [Hsh [Hsr _]].
  destruct (stratum_step fuel s m m1 Wm Km Hs) as [W1 [K1 [F1 _]]].
  set (ch := filter (fun r => negb (facts_eqb (rfacts m r) (rfacts m1 r))) (heads s)).
  split; [exact WP |]. split; [exact W1 |]. split; [exact KP |]. split; [exact K1 |].
  split; [intros s' Hs' Hi; apply Hc; [right; exact Hs' | exact Hi] |].
  split.
  - intros x Hx' C. apply rs_add_all_spec in C as [C | C].
    + apply (Hh x); [cbn [flat_map]; apply in_app_iff; right; exact Hx' | exact C].
    + apply filter_In in C as [C _]. apply (proj1 (Hsh x C)), Hx'.
  - intros x Hx' HD f. rewrite rs_add_all_spec in HD.
    assert (HD0 : ~ ValueSet.In (VStr x) D) by tauto.
    assert (Hrel : srels (s :: ss) x).
    { unfold srels in *. cbn [flat_map]. rewrite !in_app_iff. tauto. }
    destruct (in_dec string_dec x (heads s)) as [Hxs | Hxs].
    + assert (Hnc : ~ In x ch) by tauto.
      assert (He : facts_eqb (rfacts m x) (rfacts m1 x) = true).
      { destruct (facts_eqb (rfacts m x) (rfacts m1 x)) eqn:E; [reflexivity |].
        exfalso. apply Hnc. apply filter_In. rewrite E. auto. }
      apply facts_eqb_eq in He. unfold rfacts in He. rewrite <- He. exact (Hx x Hrel HD0 f).
    + rewrite (F1 x Hxs). exact (Hx x Hrel HD0 f).
Qed.

Theorem run_strata_ivm_eq : forall fuel ss nh D P m, strata_sep ss nh = true -> inv_r P D m ss ->
  run_strata_ivm fuel (plans_of (map splan_of ss)) D P m = run_strata_cp fuel (plans_of (map splan_of ss)) (Some D) m.
Proof.
  intros fuel ss nh. induction ss as [|s ss IH]; intros D P m Hsep Hinv; [reflexivity |].
  cbn [map plans_of run_strata_ivm run_strata_cp]. fold (plans_of (map splan_of ss)).
  replace (map compile_rule (sp_rules (splan_of s))) with (map compile_rule s) by reflexivity.
  destruct (strata_sep_cons s ss nh Hsep) as [Hsh [Hsr Hsep']].
  pose proof Hinv as [WP [Wm [KP [Km [Hc [Hh Hx]]]]]].
  destruct (dirty_in (Some D) (sp_reads (splan_of s))) eqn:Hdi.
  - rewrite (stratum_ivm_eq fuel s P D m WP Wm KP Km).
    + replace (rm_clear (sp_heads (splan_of s)) m) with (rm_clear (heads s) m) by reflexivity.
      rewrite stratum_mp_eq.
      destruct (stratum_m fuel (splan_of s) (rm_clear (heads s) m)) as [m1|] eqn:Hs; [| reflexivity].
      apply (IH _ P m1 Hsep'). exact (inv_r_step fuel s ss nh P D m m1 Hsep Hinv Hs).
    + intros Hiv. split; [apply Hc; [left; reflexivity | exact Hiv] |]. split.
      * intros x Hxr HD f. symmetry. apply Hx.
        -- right. cbn [flat_map]. apply in_app_iff. left. exact Hxr.
        -- intros C. apply rs_mem_spec in C. congruence.
      * intros h f Hh'. apply Hx; [left; cbn [flat_map]; apply in_app_iff; left; exact Hh' |].
        apply Hh. cbn [flat_map]. apply in_app_iff. left. exact Hh'.
  - apply (IH D P m Hsep'). split; [exact WP |]. split; [exact Wm |]. split; [exact KP |]. split; [exact Km |].
    split; [intros s' Hs' Hi; apply Hc; [right; exact Hs' | exact Hi] |].
    split; [intros x Hx'; apply Hh; cbn [flat_map]; apply in_app_iff; right; exact Hx' |].
    intros x Hx' HD. apply Hx; [| exact HD]. unfold srels in *. cbn [flat_map]. rewrite !in_app_iff. tauto.
Qed.

(** After the strata, the final map is a model of every maintained stratum:
    a re-evaluated one was just computed from facts no later stratum
    changes; a skipped one read nothing that changed since [P], of which it
    was a model. *)
Theorem run_cons : forall fuel ss nh Dopt P m mf,
  strata_sep ss nh = true -> rm_wf m -> keyed m ->
  (forall D, Dopt = Some D -> inv_r P D m ss) ->
  run_strata_cp fuel (plans_of (map splan_of ss)) Dopt m = Some mf ->
  rm_wf mf /\ keyed mf /\
  (forall x, ~ In x (flat_map heads ss) -> forall f, In f (rm_get mf (VStr x)) <-> In f (rm_get m (VStr x))) /\
  (forall s, In s ss -> sp_ivm (splan_of s) = true -> consistent mf (splan_of s)).
Proof.
  intros fuel ss nh. induction ss as [|s ss IH]; intros Dopt P m mf Hsep W K Hinv Hr.
  { cbn in Hr. injection Hr as <-. split; [exact W |]. split; [exact K |]. split; [intros; reflexivity | intros s []]. }
  cbn [map plans_of run_strata_cp] in Hr. fold (plans_of (map splan_of ss)) in Hr.
  replace (map compile_rule (sp_rules (splan_of s))) with (map compile_rule s) in Hr by reflexivity.
  destruct (strata_sep_cons s ss nh Hsep) as [Hsh [Hsr Hsep']].
  assert (Hfr : forall x, In x (heads s) \/ In x (flat_map (fun r => body_rels (body r)) s) -> ~ In x (flat_map heads ss)).
  { intros x [Hx | Hx]; [apply (Hsh x Hx) | apply (Hsr x Hx)]. }
  destruct (dirty_in Dopt (sp_reads (splan_of s))) eqn:Hdi.
  - replace (rm_clear (sp_heads (splan_of s)) m) with (rm_clear (heads s) m) in Hr by reflexivity.
    rewrite stratum_mp_eq in Hr.
    destruct (stratum_m fuel (splan_of s) (rm_clear (heads s) m)) as [m1|] eqn:Hs; [| discriminate].
    destruct (stratum_step fuel s m m1 W K Hs) as [W1 [K1 [F1 C1]]].
    destruct (IH (option_map (rs_add_all (filter (fun r => negb (facts_eqb (rfacts m r) (rfacts m1 r))) (heads s))) Dopt) P m1 mf Hsep' W1 K1) as [Wf [Kf [Ff Cf]]]; [| exact Hr |].
    + intros D' HD'. destruct Dopt as [D|]; [| discriminate]. cbn in HD'. injection HD' as <-.
      exact (inv_r_step fuel s ss nh P D m m1 Hsep (Hinv D eq_refl) Hs).
    + split; [exact Wf |]. split; [exact Kf |]. split.
      * intros x Hx f. cbn [flat_map] in Hx. rewrite in_app_iff in Hx.
        rewrite (Ff x) by tauto. apply F1. tauto.
      * intros s' [<- | Hs'] Hiv; [| exact (Cf s' Hs' Hiv)].
        apply (consistent_ext s m1 mf K1 Kf); [| apply C1; unfold sp_ivm in Hiv; apply andb_true_iff in Hiv as [H _];
                                                   apply negb_true_iff in H; exact H].
        intros x Hx f. symmetry. apply Ff, Hfr, Hx.
  - destruct Dopt as [D|]; [| discriminate]. pose proof (Hinv D eq_refl) as Hi.
    pose proof Hi as [WP [_ [KP [_ [Hc [Hh Hx]]]]]].
    destruct (IH (Some D) P m mf Hsep' W K) as [Wf [Kf [Ff Cf]]]; [| exact Hr |].
    + intros D' HD'. injection HD' as <-. split; [exact WP |]. split; [exact W |]. split; [exact KP |]. split; [exact K |].
      split; [intros s' Hs' Hiv; apply Hc; [right; exact Hs' | exact Hiv] |].
      split; [intros x Hx'; apply Hh; cbn [flat_map]; apply in_app_iff; right; exact Hx' |].
      intros x Hx' HD. apply Hx; [| exact HD]. unfold srels in *. cbn [flat_map]. rewrite !in_app_iff. tauto.
    + split; [exact Wf |]. split; [exact Kf |]. split.
      * intros x Hx' f. apply Ff. intros C. apply Hx'. cbn [flat_map]. apply in_app_iff. right. exact C.
      * intros s' [<- | Hs'] Hiv; [| exact (Cf s' Hs' Hiv)].
        apply (consistent_ext s P mf KP Kf); [| apply Hc; [left; reflexivity | exact Hiv]].
        intros x Hx' f. rewrite (Ff x (Hfr x Hx')). symmetry. apply Hx.
        -- unfold srels. cbn [flat_map]. rewrite !in_app_iff. tauto.
        -- destruct Hx' as [Hx' | Hx']; [apply Hh; cbn [flat_map]; apply in_app_iff; left; exact Hx' |].
           apply (dirty_some D _ Hdi x Hx').
Qed.
