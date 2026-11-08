(** * Properties across ticks.

    [always next R(xs) => phi] says: every [R] fact of the next state
    satisfies [phi], with the facts [phi] mentions looked up in the tick that
    produced it (the old state, the inputs, and everything derived from them).
    For example, in the voxel world

      always next cell(x, y, z, k) => cell(x, y, z, k) || edit(_, x, y, z, k).

    says a cell only ever changes through an edit: each cell of the new state
    was a cell before, or an edit of that tick made it.

    Main results:
    - [prove_prop_sound]: the per-rule checker's soundness for a property used
      only as a goal (the [@next] properties are never hypotheses: they say
      something about two consecutive ticks, not about one).
    - [tick_next]: one tick: every fact of the next state satisfies its
      [@next] properties in that tick's facts (the [d] with
      [run_strata fuel (strata p) (add_facts inp st) = Some d]).
    - [reach_next]: for every tick of every run, under no assumptions. *)

From Stdlib Require Import ZArith String List Bool Lia Arith.
From OC Require Import Types Expr Rules Safety Semantics Props Protocol Platform.
Import ListNotations.
Open Scope list_scope.

(** The checker's soundness, for a goal [pr] (with [I] as what is known). *)
Theorem prove_prop_sound : forall D I r G pr dcl P Q s hv,
  check_body D [] (body r) = Some G -> prove_prop D I r G pr = None ->
  find_decl D (head r) = Some dcl -> length (pvars pr) = length (rcols dcl) ->
  pf_wf D (combine (pvars pr) (rcols dcl)) (pbody pr) = true ->
  sub P Q -> typed D Q ->
  Forall (holds P s) (body r) -> body_inv I P Q s (body r) ->
  head_val r s hv -> check_values hv (rcols dcl) = true ->
  prop_holds Q pr hv.
Proof.
  intros D I r G pr dcl P Q s hv Hb Hp Hd Hlen Hpwf HPQ HQ Hall Hinv Hhv Hhvt.
  destruct (insts_facts P s (body r) Hall) as [fs Hfs].
  pose (V := fun a => match a with
                     | AV x => match lookup s x with Some v => v | None => VUnit end
                     | AF j i => nth i (nth j fs []) VUnit
                     | AH i => nth i hv VUnit
                     | _ => VUnit
                     end).
  assert (Hs : forall x v, lookup s x = Some v -> V (AV x) = v).
  { intros x v Hx. simpl. rewrite Hx. reflexivity. }
  assert (HP : typed D P) by (intros f Hf; apply HQ, HPQ, Hf).
  assert (HE : env_ok G s) by (eapply holds_env_ok; eauto; intros x t H; discriminate).
  pose proof (check_values_length _ _ Hhvt) as Hhl.
  assert (HV : vtyped (rule_aenv D G (insts (body r)) (head r)) V).
  { intros a t Ha. destruct a as [x | j i | i | x | k]; simpl in Ha; try discriminate.
    - destruct (HE x t Ha) as [v [Hx Hv]]. simpl. rewrite Hx. exact Hv.
    - destruct (nth_error (insts (body r)) j) as [[r' ps']|] eqn:Hn; try discriminate.
      destruct (cols D r') as [ts'|] eqn:Hc'; try discriminate.
      destruct (Hfs j r' ps' Hn) as [Hf _]. destruct (HP _ Hf) as [ts'' [Hc'' Hv]].
      simpl in Hc'', Hv. rewrite Hc' in Hc''. inversion Hc''; subst ts''.
      simpl. eapply check_values_nth; eauto.
    - unfold cols in Ha. rewrite Hd in Ha. simpl in Ha. simpl. eapply check_values_nth; eauto. }
  assert (Hhyps : Forall (hf_holds V) (body_hyps I 0 (body r) ++ head_eqs 0 (head_args r))).
  { apply Forall_app. split.
    - eapply body_hyps_hold; eauto. intros k r' ps' Hn.
      destruct (Hfs k r' ps' Hn) as [Hf Hm]. exists (nth k fs []). repeat split; auto.
    - unfold head_val in Hhv. destruct (ragg r) as [e|].
      + destruct Hhv as [k [lv [Hk ->]]]. eapply head_eqs_hold; eauto.
        intros n Hn. simpl. rewrite app_nth1 by exact Hn. reflexivity.
      + eapply head_eqs_hold; eauto. }
  assert (HM : matched (col_map AH (pvars pr)) (combine (pvars pr) hv) V).
  { apply (col_matched V AH (pvars pr) hv 0); [lia | intros i; reflexivity]. }
  assert (HEp : env_ok (combine (pvars pr) (rcols dcl)) (combine (pvars pr) hv))
    by (apply env_ok_combine; exact Hhvt).
  assert (Hif : inst_facts V P (insts (body r)) 0).
  { intros k r' ps' Hn. destruct (Hfs k r' ps' Hn) as [Hf Hm].
    exists (nth k fs []). repeat split; auto. eapply Forall2_length; eauto. }
  pose proof (pf_goal_def D _ (pbody pr) _ (insts (body r)) V _ HM HEp Hpwf) as Hdef.
  destruct (gf_dec V _ Hdef) as [Hg | Hng].
  - unfold prop_holds. eapply pf_goal_sound; eauto.
  - exfalso.
    apply (refute_sound refute_fuel (rule_aenv D G (insts (body r)) (head r)) V []
             ((body_hyps I 0 (body r) ++ head_eqs 0 (head_args r))
              ++ [neg_goal (pf_goal (col_map AH (pvars pr)) (insts (body r)) (pbody pr))])
             HV Hp); [constructor |].
    apply Forall_app. split; [exact Hhyps | constructor; [exact Hng | constructor]].
Qed.

(** ** The checker *)

(** A [@next] property is of a state relation, names every column, and its
    conditions are booleans; unlike an invariant of state it may mention the
    other facts of the tick. *)
Definition next_wf (D : list reldecl) (rp : rel * prop) : bool :=
  match find_decl D (fst rp) with
  | Some d =>
      role_eqb (rrole d) State && Nat.eqb (length (pvars (snd rp))) (length (rcols d))
      && pf_wf D (combine (pvars (snd rp)) (rcols d)) (pbody (snd rp))
  | None => false
  end.

(** Every [@next] rule keeps the [@next] properties of its head, knowing the
    invariants [I]. *)
Definition next_ok (p : prog) (I N : props) : bool :=
  forallb (next_wf (decls p)) N
  && forallb (fun r =>
       match check_body (decls p) [] (body r) with
       | Some G =>
           forallb (fun pr => match prove_prop (decls p) I r G pr with None => true | Some _ => false end)
                   (props_of N (head r))
       | None => false
       end) (next_rules p).

(** ** One tick *)

(** The facts of a tick satisfy the invariants (the part of [tick_props]
    about the tick's own facts). *)
Lemma tick_model_inv : forall fuel p I st inp d,
  wf_prog p = true -> props_ok p I = true ->
  db_ok (decls p) st -> db_ok (decls p) inp ->
  (forall f, In f st -> inv_fact I (in_db st) f) ->
  (forall f, In f inp -> inv_fact I (in_db inp) f) ->
  run_strata fuel (strata p) (add_facts inp st) = Some d ->
  db_ok (decls p) d /\ (forall f, In f d -> inv_fact I (in_db d) f).
Proof.
  intros fuel p I st inp d Hwf Hok Hst Hinp Hist Hiinp Hr.
  destruct (props_ok_parts p I Hok) as [Hpw [Hnow _]].
  pose proof Hwf as Hwf'. unfold wf_prog in Hwf'. repeat rewrite andb_true_iff in Hwf'.
  destruct Hwf' as [[[[Hrules _] _] _] _]. rewrite forallb_forall in Hrules.
  assert (Hd : db_ok (decls p) d).
  { eapply run_strata_ok; [exact Hrules | | exact Hr]. apply db_ok_add_facts; auto. }
  split; [exact Hd |].
  assert (Hm : strata_model (strata p) (in_db (add_facts inp st)) (in_db d))
    by (eapply run_strata_model; eauto using wf_strata_ok).
  assert (Hbase : sub (in_db (add_facts inp st)) (in_db d)) by (eapply strata_model_sub; eauto).
  intros f Hf. eapply strata_inv; [exact Hm | exact Hpw | exact Hnow | | | | | exact Hf].
  - eapply strata_frozen. apply wf_strata_ok. exact Hwf.
  - intros g Hg; exact Hg.
  - apply typed_db, Hd.
  - intros g Hg. apply in_add_facts in Hg as [Hg | Hg].
    + eapply inv_fact_mono; [| apply Hiinp, Hg].
      intros h Hh. apply Hbase. apply add_facts_in. exact Hh.
    + eapply inv_fact_mono; [| apply Hist, Hg].
      intros h Hh. apply Hbase. apply add_facts_keep. exact Hh.
Qed.

(** Each fact of the next state satisfies its [@next] properties in [d], the
    facts of the tick that produced it: [d] is what the strata compute from
    the old state and the inputs (the [run_strata] equation pins it), so it
    holds exactly the old state, the inputs and what the rules derive from
    them, and nothing else. *)
Theorem tick_next : forall fuel p I N st inp st' out,
  wf_prog p = true -> props_ok p I = true -> next_ok p I N = true ->
  db_ok (decls p) st -> db_ok (decls p) inp ->
  (forall f, In f st -> inv_fact I (in_db st) f) ->
  (forall f, In f inp -> inv_fact I (in_db inp) f) ->
  tick fuel p st inp = Some (st', out) ->
  exists d, run_strata fuel (strata p) (add_facts inp st) = Some d /\
    (forall f, In f st -> In f d) /\ (forall f, In f inp -> In f d) /\
    (forall f, In f st' -> forall pr, In (fst f, pr) N -> prop_holds (in_db d) pr (snd f)).
Proof.
  intros fuel p I N st inp st' out Hwf Hok Hn Hst Hinp Hist Hiinp Ht.
  destruct (tick_sound fuel p st inp st' out Hwf Hst Hinp Ht) as [Hst' _].
  pose proof Hwf as Hwf'. unfold wf_prog in Hwf'. repeat rewrite andb_true_iff in Hwf'.
  destruct Hwf' as [[[[_ _] Hnextc] _] _]. rewrite forallb_forall in Hnextc.
  rewrite tick_eq in Ht.
  destruct (run_strata fuel (strata p) (add_facts inp st)) as [d|] eqn:Hr; try discriminate.
  injection Ht as Hst'e _.
  destruct (tick_model_inv fuel p I st inp d Hwf Hok Hst Hinp Hist Hiinp Hr) as [Hd Hall].
  assert (Hm : strata_model (strata p) (in_db (add_facts inp st)) (in_db d))
    by (eapply run_strata_model; eauto using wf_strata_ok).
  assert (Hbase : sub (in_db (add_facts inp st)) (in_db d)) by (eapply strata_model_sub; eauto).
  exists d. split; [reflexivity |]. split; [| split].
  - intros f Hf. apply Hbase. apply add_facts_keep. exact Hf.
  - intros f Hf. apply Hbase. apply add_facts_in. exact Hf.
  - intros f Hf pr Hpr. pose proof Hf as Hf0. rewrite <- Hst'e in Hf.
    apply (proj1 (apply_all_spec d (next_rules p) [])) in Hf as [[] | Hf].
    apply in_flat_map in Hf as [r [Hrn Hfr]].
    apply (apply_rule_iff (decls p)) in Hfr; [| apply Hnextc, Hrn].
    pose proof (consequence_head _ _ _ Hfr) as Hh.
    unfold next_ok in Hn. apply andb_true_iff in Hn as [Hnw Hnr].
    rewrite forallb_forall in Hnw, Hnr.
    pose proof (Hnr r Hrn) as Hr1.
    destruct (check_body (decls p) [] (body r)) as [G|] eqn:Hb; try discriminate.
    rewrite forallb_forall in Hr1.
    assert (Hin : In pr (props_of N (head r))) by (apply props_of_In; rewrite <- Hh; exact Hpr).
    specialize (Hr1 pr Hin).
    destruct (prove_prop (decls p) I r G pr) eqn:Hp; try discriminate.
    pose proof (Hnw _ Hpr) as Hw. unfold next_wf in Hw. simpl in Hw.
    destruct (find_decl (decls p) (fst f)) as [dcl|] eqn:Hdc; try discriminate.
    apply andb_true_iff in Hw as [Hw Hpwf]. apply andb_true_iff in Hw as [_ Hlen].
    apply Nat.eqb_eq in Hlen.
    rewrite Hh in Hdc.
    assert (Htf : check_values (snd f) (rcols dcl) = true).
    { destruct (Hst' f Hf0) as [ts [Hc Hv]]. unfold cols in Hc. rewrite Hh, Hdc in Hc.
      simpl in Hc. inversion Hc; subst. exact Hv. }
    assert (Hinv : forall s, body_inv I (in_db d) (in_db d) s (body r))
      by (intros s x ps vs _ Hx _; apply Hall, Hx).
    unfold consequence in Hfr. destruct (ragg r) as [e|] eqn:Hagg.
    + destruct Hfr as [k [l [[v [s [Hbody [Hk Hv]]]] [_ [_ Hfe]]]]].
      rewrite Hfe in Htf |- *. simpl.
      apply (prove_prop_sound (decls p) I r G pr dcl (in_db d) (in_db d) s _ Hb Hp Hdc Hlen Hpwf
               (fun g Hg => Hg) (typed_db _ _ Hd) Hbody (Hinv s)); [| exact Htf].
      unfold head_val. rewrite Hagg. eauto.
    + destruct Hfr as [s [vs [Hbody [Hvs Hfe]]]].
      rewrite Hfe in Htf |- *. simpl.
      apply (prove_prop_sound (decls p) I r G pr dcl (in_db d) (in_db d) s _ Hb Hp Hdc Hlen Hpwf
               (fun g Hg => Hg) (typed_db _ _ Hd) Hbody (Hinv s)); [| exact Htf].
      unfold head_val. rewrite Hagg. exact Hvs.
Qed.

(** ** Whole runs, under no assumptions *)

Theorem reach_next : forall fuel p S U N init st ev st' out,
  let I := (platform_props_for (decls p) ++ contract S ++ U)%list in
  wf_prog p = true -> props_ok p I = true -> next_ok p I N = true ->
  no_input_props (decls p) U = true ->
  db_okb (decls p) init = true -> inv_check I init init = true ->
  reach_ev fuel p S init st -> tick fuel p st (inputs_of (decls p) S ev) = Some (st', out) ->
  exists d, run_strata fuel (strata p) (add_facts (inputs_of (decls p) S ev) st) = Some d /\
    (forall f, In f st -> In f d) /\ (forall f, In f (inputs_of (decls p) S ev) -> In f d) /\
    (forall f, In f st' -> forall pr, In (fst f, pr) N -> prop_holds (in_db d) pr (snd f)).
Proof.
  intros fuel p S U N init st ev st' out I Hwf Hok Hn HU Hdb Hinit Hr Ht.
  destruct (reach_ev_props fuel p S U init st Hwf Hok HU Hdb Hinit Hr) as [Hst Hinv].
  eapply tick_next; eauto.
  - apply inputs_db_ok.
  - intros f Hf. apply inputs_inv; auto.
Qed.
