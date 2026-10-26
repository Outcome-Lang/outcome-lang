(** * Keeping a state relation: what [keep R.] guarantees.

    [keep R.] expands (Elab.desugar_updates) to one next rule

      next R(x1, ..., xn) :- R(x1, ..., xn), not R#updated(K), not R#deleted(K).

    with distinct variables [x1 ... xn] and [K] the key columns among them
    (each [not] only when [update] or [delete] is used for [R]). The
    compiler finds it again in the compiled program with the verified
    [keep_rule] below, and reports [keep R] as proved only then.

    Main result, [tick_keeps]: for a well-formed program and well-typed state
    and inputs, every fact of [R] in the old state is in the next state
    unless one of the rule's [not] literals fails in the tick, that is,
    unless the tick has a fact of [R#updated] or [R#deleted] for its key: an
    accepted update or delete of that key. So a tick in which nothing
    updates or deletes a key keeps its fact, whatever else the program does
    (any other next rules only add facts). *)

From Stdlib Require Import String List Bool Arith Lia.
From OC Require Import Types Order Expr Rules Safety Semantics Partition.
Import ListNotations.

Fixpoint all_pvars (ps : list pat) : option (list string) :=
  match ps with
  | [] => Some []
  | PVar x :: ps' => option_map (cons x) (all_pvars ps')
  | _ => None
  end.

Fixpoint all_evars (es : list expr) : option (list string) :=
  match es with
  | [] => Some []
  | EVar x :: es' => option_map (cons x) (all_evars es')
  | _ => None
  end.

Fixpoint nodupb (xs : list string) : bool :=
  match xs with
  | [] => true
  | x :: xs' => negb (existsb (String.eqb x) xs') && nodupb xs'
  end.

Fixpoint strs_eqb (a b : list string) : bool :=
  match a, b with
  | [], [] => true
  | x :: a', y :: b' => String.eqb x y && strs_eqb a' b'
  | _, _ => false
  end.

Definition is_neg (l : literal) : bool := match l with LNeg _ _ => true | _ => false end.

(** The variables of a copy rule [next R(xs) :- R(xs), not ..., not ...]:
    its head copies its first literal, a fact of its own relation with
    distinct variables, and the rest are [not] literals. *)
Definition keep_vars (r : rule) : option (list string) :=
  match ragg r, body r with
  | None, LPos R ps :: negs =>
      if String.eqb R (head r) then
        match all_pvars ps, all_evars (head_args r) with
        | Some xs, Some ys => if strs_eqb xs ys && nodupb xs && forallb is_neg negs then Some xs else None
        | _, _ => None
        end
      else None
  | _, _ => None
  end.

(** The checker the compiler runs for [keep R.]: a next rule of the program
    copies [R], with [not] literals on exactly the relations [negs] (the
    [R#updated] and [R#deleted] views). *)
Definition keep_rule (p : prog) (R : rel) (negs : list rel) : bool :=
  existsb
    (fun r =>
       String.eqb (head r) R
       && match keep_vars r with
          | Some _ =>
              strs_eqb (map (fun l => match l with LNeg A _ => A | _ => EmptyString end) (tl (body r))) negs
          | None => false
          end)
    (next_rules p).

Lemma all_pvars_spec : forall ps xs, all_pvars ps = Some xs -> ps = map PVar xs.
Proof.
  induction ps as [|p ps IH]; intros xs H; simpl in H.
  - injection H as <-. reflexivity.
  - destruct p as [x| |c]; try discriminate.
    destruct (all_pvars ps) as [ys|] eqn:E; try discriminate. simpl in H. injection H as <-.
    simpl. f_equal. apply IH. reflexivity.
Qed.

Lemma all_evars_spec : forall es xs, all_evars es = Some xs -> es = map EVar xs.
Proof.
  induction es as [|e es IH]; intros xs H; simpl in H.
  - injection H as <-. reflexivity.
  - destruct e; try discriminate.
    destruct (all_evars es) as [ys|] eqn:E; try discriminate. simpl in H. injection H as <-.
    simpl. f_equal. apply IH. reflexivity.
Qed.

Lemma strs_eqb_eq : forall a b, strs_eqb a b = true -> a = b.
Proof.
  induction a as [|x a IH]; intros [|y b] H; simpl in H; try discriminate; auto.
  apply andb_true_iff in H as [H1 H2]. apply String.eqb_eq in H1. subst. f_equal. auto.
Qed.

Lemma nodupb_spec : forall xs, nodupb xs = true -> NoDup xs.
Proof.
  induction xs as [|x xs IH]; intros H; simpl in H; constructor.
  - apply andb_true_iff in H as [H _]. apply negb_true_iff in H. intros Hin.
    assert (existsb (String.eqb x) xs = true) by (apply existsb_exists; exists x; split; [exact Hin | apply String.eqb_refl]).
    congruence.
  - apply andb_true_iff in H as [_ H]. auto.
Qed.

(** With distinct names, [combine xs vs] gives each name its value. *)
Lemma lookup_combine : forall (xs : list string) (vs : list value), NoDup xs -> length xs = length vs ->
  Forall2 (fun x v => lookup (combine xs vs) x = Some v) xs vs.
Proof.
  induction xs as [|x xs IH]; intros [|v vs] Hnd Hl; simpl in Hl; try discriminate; constructor.
  - simpl. rewrite String.eqb_refl. reflexivity.
  - inversion Hnd as [|x' xs' Hx Hnd']; subst.
    specialize (IH vs Hnd' (eq_add_S _ _ Hl)).
    assert (Hgen : forall ys ws, (forall y, In y ys -> In y xs) ->
              Forall2 (fun y w => lookup (combine xs vs) y = Some w) ys ws ->
              Forall2 (fun y w => lookup ((x, v) :: combine xs vs) y = Some w) ys ws).
    { intros ys ws Hsub H. induction H as [|y w ys ws Hyw _ IHf]; constructor.
      - simpl. destruct (String.eqb y x) eqn:E; [| exact Hyw].
        apply String.eqb_eq in E. subst. exfalso. apply Hx. apply Hsub. left. reflexivity.
      - apply IHf. intros z Hz. apply Hsub. right. exact Hz. }
    apply Hgen; [auto | exact IH].
Qed.

Lemma check_pats_length : forall ps ts G G', check_pats G ps ts = Some G' -> length ps = length ts.
Proof.
  induction ps as [|p ps IH]; intros [|t ts] G G' H; simpl in H; try discriminate; auto.
  simpl. f_equal. destruct p as [x| |c].
  - destruct (lookup G x) as [t'|]; [destruct (ty_eqb t' t); [eapply IH; eauto | discriminate] | eapply IH; eauto].
  - eapply IH; eauto.
  - destruct (check_value c t); [eapply IH; eauto | discriminate].
Qed.

Lemma check_values_length : forall vs ts, check_values vs ts = true -> length vs = length ts.
Proof.
  induction vs as [|v vs IH]; intros [|t ts] H; simpl in H; try discriminate; auto.
  apply andb_true_iff in H as [_ H]. simpl. f_equal. auto.
Qed.

Lemma eval_exprs_vars : forall (xs : list string) (vs : list value) (s : env), Forall2 (fun x v => lookup s x = Some v) xs vs ->
  eval_exprs s (map EVar xs) = Some vs.
Proof.
  intros xs vs s H. induction H as [|x v xs vs Hx _ IH]; simpl; [reflexivity |].
  rewrite Hx, IH. reflexivity.
Qed.

Lemma pmatch_vars : forall (xs : list string) (vs : list value) (s : env),
  Forall2 (fun x v => lookup s x = Some v) xs vs -> Forall2 (pmatch s) (map PVar xs) vs.
Proof. intros xs vs s H. induction H; simpl; constructor; auto. Qed.

(** One rule: a copy rule makes the fact it reads, when its [not] literals
    hold. *)
Theorem keep_carries : forall D r d vs xs,
  check_rule D r = true -> db_ok D d -> keep_vars r = Some xs ->
  In (head r, vs) d ->
  Forall (holds (in_db d) (combine xs vs)) (tl (body r)) ->
  In (head r, vs) (apply_rule d r).
Proof.
  intros D r d vs xs Hc Hd Hk Hin Hnegs.
  unfold keep_vars in Hk.
  destruct (ragg r) eqn:Hagg; [discriminate |].
  destruct (body r) as [|l negs] eqn:Hb; [discriminate |].
  destruct l as [R ps| | | |]; try discriminate.
  destruct (String.eqb R (head r)) eqn:HR; [| discriminate]. apply String.eqb_eq in HR. subst R.
  destruct (all_pvars ps) as [xs1|] eqn:Hps; [| discriminate].
  destruct (all_evars (head_args r)) as [ys|] eqn:Hes; [| discriminate].
  destruct (strs_eqb xs1 ys && nodupb xs1 && forallb is_neg negs) eqn:Hok; [| discriminate].
  injection Hk as <-.
  apply andb_true_iff in Hok as [Hok _]. apply andb_true_iff in Hok as [Hxy Hnd].
  apply strs_eqb_eq in Hxy. subst ys. apply nodupb_spec in Hnd.
  apply all_pvars_spec in Hps. apply all_evars_spec in Hes.
  (* the fact's arity is the relation's, which is the pattern's *)
  assert (Hlen : length xs1 = length vs).
  { destruct (Hd _ Hin) as [ts [Hts Hv]]. simpl in Hts, Hv.
    unfold check_rule in Hc. rewrite Hb in Hc. simpl in Hc.
    rewrite Hts in Hc. destruct (check_pats [] ps ts) as [G1|] eqn:Hcp; [| destruct (find_decl D (head r)); discriminate].
    apply check_pats_length in Hcp. apply check_values_length in Hv. subst ps. rewrite length_map in Hcp. lia. }
  pose proof (lookup_combine xs1 vs Hnd Hlen) as Hlk.
  apply (apply_rule_iff D); [exact Hc |].
  unfold consequence. rewrite Hagg. unfold plain_consequence.
  exists (combine xs1 vs), vs. split; [| split; [rewrite Hes; apply eval_exprs_vars; exact Hlk | reflexivity]].
  rewrite Hb. constructor; [| simpl in Hnegs; exact Hnegs].
  simpl. exists vs. split; [exact Hin |]. subst ps.
  apply pmatch_vars. exact Hlk.
Qed.

Lemma strata_model_sub : forall ss B M, strata_model ss B M -> forall f, B f -> M f.
Proof.
  intros ss B M H. induction H as [B M HS | s ss B N1 M Hl Hm IH]; intros f Hf.
  - apply HS. exact Hf.
  - apply IH. destruct Hl as [Hsub _]. apply Hsub. exact Hf.
Qed.

Lemma next_checked : forall p r, wf_prog p = true -> In r (next_rules p) -> check_rule (decls p) r = true.
Proof.
  unfold wf_prog. intros p r Hwf Hr. repeat rewrite andb_true_iff in Hwf.
  destruct Hwf as [[[[_ _] Hn] _] _]. rewrite forallb_forall in Hn. auto.
Qed.

Lemma strata_checked : forall p r, wf_prog p = true -> In r (concat (strata p)) -> check_rule (decls p) r = true.
Proof.
  unfold wf_prog. intros p r Hwf Hr. repeat rewrite andb_true_iff in Hwf.
  destruct Hwf as [[[[Hs _] _] _] _]. rewrite forallb_forall in Hs. auto.
Qed.

(** The tick: a fact of a kept relation in the old state is in the next
    state, unless the tick has a fact the keep rule's [not] literals rule
    out (an [R#updated] or [R#deleted] fact for its key). *)
Theorem tick_keeps : forall fuel p st inp d st' out r xs vs,
  wf_prog p = true -> db_ok (decls p) st -> db_ok (decls p) inp ->
  tick_d fuel p st inp = Some (d, (st', out)) ->
  In r (next_rules p) -> keep_vars r = Some xs ->
  In (head r, vs) st ->
  Forall (holds (in_db d) (combine xs vs)) (tl (body r)) ->
  In (head r, vs) st'.
Proof.
  intros fuel p st inp d st' out r xs vs Hwf Hst Hinp Ht Hr Hk Hin Hnegs.
  unfold tick_d in Ht.
  destruct (run_strata fuel (strata p) (add_facts inp st)) as [d0|] eqn:Hrun; [| discriminate].
  injection Ht as <- <- _.
  assert (Hdok : db_ok (decls p) d0).
  { eapply run_strata_ok; [| | exact Hrun].
    - intros r' Hr'. apply strata_checked; auto.
    - apply db_ok_add_facts; auto. }
  assert (Hind : In (head r, vs) d0).
  { pose proof (run_strata_model (decls p) fuel (strata p) _ _ (wf_strata_ok p Hwf) Hrun) as Hm.
    apply (strata_model_sub _ _ _ Hm). unfold in_db. apply add_facts_keep. exact Hin. }
  destruct (apply_all_spec d0 (next_rules p) []) as [Hiff _].
  apply Hiff. right. apply in_flat_map. exists r. split; [exact Hr |].
  eapply keep_carries; eauto. apply next_checked; auto.
Qed.

(** What the compiler's check gives: [keep_rule p R negs] finds a copy rule
    for [R] whose [not] literals are on [negs]. *)
Lemma keep_rule_spec : forall p R negs, keep_rule p R negs = true ->
  exists r xs, In r (next_rules p) /\ head r = R /\ keep_vars r = Some xs /\
    map (fun l => match l with LNeg A _ => A | _ => EmptyString end) (tl (body r)) = negs.
Proof.
  unfold keep_rule. intros p R negs H. apply existsb_exists in H as [r [Hr H]].
  apply andb_true_iff in H as [Hh H]. apply String.eqb_eq in Hh.
  destruct (keep_vars r) as [xs|] eqn:Hk; [| discriminate].
  exists r, xs. repeat split; auto. apply strs_eqb_eq. exact H.
Qed.
