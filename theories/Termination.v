(** * Termination: every tick of a well-formed program finishes.

    Within a stratum, rules that create values ([x = e], or computed head
    arguments) may only read relations from earlier strata, so they fire a
    fixed, finite number of times. All other rules only copy values that are
    already present or constants from the program. So every fact a stratum can
    derive lies in a finite [universe], and the naive iteration must stop
    growing within [length universe] rounds.

    Main results:
    - [tick_terminates]: some fuel makes [tick] succeed, and every larger fuel
      gives the same result.
    - [tick_fuel_mono]: once [tick] succeeds, more fuel never changes the
      result. *)

From Stdlib Require Import String List Bool Arith Lia Sorting.Sorted.
From OC Require Import Types Expr Rules Safety Semantics.
Import ListNotations.

(** ** A finite universe of derivable facts *)

Definition vals (d : db) : list value := flat_map snd d.

Fixpoint tuples (n : nat) (V : list value) : list (list value) :=
  match n with
  | O => [[]]
  | S k => flat_map (fun v => map (cons v) (tuples k V)) V
  end.

Definition const_of (e : expr) : list value :=
  match e with EConst v _ => [v] | _ => [] end.

Definition consts (rs : list rule) : list value :=
  flat_map (fun r => flat_map const_of (head_args r)) rs.

(** What the value-creating rules derive: fixed by the base [B]. *)
Definition gen_out (rs : list rule) (B : db) : db :=
  flat_map (apply_rule B) (filter generative rs).

Definition universe_vals (rs : list rule) (B : db) : list value :=
  vals B ++ vals (gen_out rs B) ++ consts rs.

Definition universe (rs : list rule) (B : db) : db :=
  B ++ gen_out rs B ++
  flat_map (fun r => map (fun vs => (head r, vs))
                         (tuples (length (head_args r)) (universe_vals rs B)))
           (filter (fun r => negb (generative r)) rs).

(** Value-creating rules read nothing their own stratum defines. *)
Definition gen_isolated (rs : list rule) : Prop :=
  forall r x ps, In r rs -> generative r = true ->
    (In (LPos x ps) (body r) \/ In (LNeg x ps) (body r)) -> ~ In x (heads rs).

Lemma tuples_complete : forall n V vs,
  length vs = n -> (forall v, In v vs -> In v V) -> In vs (tuples n V).
Proof.
  induction n as [|n IH]; intros V vs Hl Hv; destruct vs as [|v vs];
    simpl in *; try discriminate; auto.
  apply in_flat_map. exists v. split; auto.
  apply in_map. apply IH; auto.
Qed.

Lemma tuples_sound : forall n V vs, In vs (tuples n V) -> forall v, In v vs -> In v V.
Proof.
  induction n as [|n IH]; simpl; intros V vs Hin v Hv.
  - destruct Hin as [<- | []]. contradiction.
  - apply in_flat_map in Hin as [w [Hw Hin]].
    apply in_map_iff in Hin as [ws [<- Hws]].
    destruct Hv as [<- | Hv]; eauto.
Qed.

Lemma in_vals : forall d f v, In f d -> In v (snd f) -> In v (vals d).
Proof. intros d f v Hf Hv. apply in_flat_map. eauto. Qed.

Lemma universe_vals_closed : forall rs B f v,
  In f (universe rs B) -> In v (snd f) -> In v (universe_vals rs B).
Proof.
  unfold universe, universe_vals. intros rs B f v Hf Hv.
  apply in_app_or in Hf as [Hf | Hf]; [apply in_or_app; left; eapply in_vals; eauto|].
  apply in_app_or in Hf as [Hf | Hf].
  - apply in_or_app. right. apply in_or_app. left. eapply in_vals; eauto.
  - apply in_flat_map in Hf as [r [_ Hf]].
    apply in_map_iff in Hf as [vs [<- Hvs]].
    eapply tuples_sound; eauto.
Qed.

(** ** Where values in an environment come from *)

Lemma match_pats_vals : forall ps vs E E1,
  match_pats E ps vs = Some E1 ->
  forall x v, lookup E1 x = Some v -> lookup E x = Some v \/ In v vs.
Proof.
  induction ps as [|p ps IH]; intros vs E E1 Hm x v Hx; destruct vs as [|w vs];
    simpl in Hm; try discriminate.
  - inversion Hm; subst. auto.
  - destruct p as [y| |c].
    + destruct (lookup E y) eqn:Hy.
      * destruct (value_eqb v0 w); try discriminate.
        destruct (IH _ _ _ Hm x v Hx); simpl; auto.
      * destruct (IH _ _ _ Hm x v Hx) as [H | H]; simpl; auto.
        simpl in H. destruct (String.eqb x y); [inversion H; subst |]; auto.
    + destruct (IH _ _ _ Hm x v Hx); simpl; auto.
    + destruct (value_eqb c w); try discriminate.
      destruct (IH _ _ _ Hm x v Hx); simpl; auto.
Qed.

Lemma eval_body_vals : forall ls d E E',
  existsb is_bind ls = false ->
  (forall x v, lookup E x = Some v -> In v (vals d)) ->
  In E' (eval_body d ls E) ->
  forall x v, lookup E' x = Some v -> In v (vals d).
Proof.
  induction ls as [|l ls IH]; intros d E E' Hnb HE Hin x v Hx; simpl in *.
  - destruct Hin as [<- | []]. eauto.
  - apply orb_false_iff in Hnb as [Hl Hnb].
    destruct l as [r ps | r ps | y e | e | y e]; simpl in Hl; try discriminate.
    + apply in_flat_map in Hin as [f [Hf Hin]].
      destruct (String.eqb (fst f) r); [|contradiction].
      destruct (match_pats E ps (snd f)) as [E1|] eqn:Hm; [|contradiction].
      eapply (IH d E1 E' Hnb); [| exact Hin | exact Hx].
      intros y w Hy. destruct (match_pats_vals _ _ _ _ Hm y w Hy); eauto using in_vals.
    + destruct (existsb _ d); [contradiction |].
      eapply (IH d E E' Hnb); [exact HE | exact Hin | exact Hx].
    + destruct (eval E e) as [[]|]; try contradiction.
      destruct b; [eapply (IH d E E' Hnb); [exact HE | exact Hin | exact Hx] | contradiction].
Qed.

Lemma eval_exprs_copy : forall es E vs,
  forallb copy_arg es = true -> eval_exprs E es = Some vs ->
  length vs = length es /\
  forall v, In v vs -> (exists x, lookup E x = Some v) \/ In v (flat_map const_of es).
Proof.
  induction es as [|e es IH]; intros E vs Hc He; simpl in *.
  - inversion He; subst. split; [reflexivity | intros v []].
  - apply andb_true_iff in Hc as [Hc Hcs].
    destruct (eval E e) as [v|] eqn:Hv; try discriminate.
    destruct (eval_exprs E es) as [ws|] eqn:Hws; try discriminate.
    inversion He; subst.
    destruct (IH E ws Hcs Hws) as [Hlen Hin].
    split; [simpl; auto |].
    intros w [<- | Hw].
    + destruct e; simpl in Hc; try discriminate; simpl in Hv.
      * left. eauto.
      * inversion Hv; subst. right. simpl. auto.
    + destruct (Hin w Hw) as [H | H]; auto.
      right. apply in_or_app. auto.
Qed.

(** ** One round stays inside the universe *)

Lemma vals_in_universe : forall rs B d v,
  incl d (universe rs B) -> In v (vals d) -> In v (universe_vals rs B).
Proof.
  intros rs B d v Hinc Hv. apply in_flat_map in Hv as [f [Hf Hv]].
  eapply universe_vals_closed; eauto.
Qed.

Lemma step_in_universe : forall D rs B d r f,
  rules_ok D rs -> gen_isolated rs ->
  sub (in_db B) (in_db d) -> framed rs (in_db B) (in_db d) ->
  incl d (universe rs B) ->
  In r rs -> In f (apply_rule d r) -> In f (universe rs B).
Proof.
  intros D rs B d r f Hok Hiso HBd HFd Hinc Hr Hf.
  unfold universe. apply in_or_app. right. apply in_or_app.
  destruct (generative r) eqn:Hg.
  - (* value-creating rule: same result as on the base *)
    left. apply (apply_rule_iff D r d f (Hok r Hr)) in Hf.
    unfold gen_out. apply in_flat_map. exists r. split; [apply filter_In; auto |].
    apply (apply_rule_iff D r B f (Hok r Hr)).
    eapply consequence_transfer; [| | | exact Hf].
    + intros x ps vs Hx Hd. destruct (HFd _ Hd) as [H | H]; auto.
      exfalso. eapply Hiso; eauto.
    + intros x ps vs _ HB. apply HBd. auto.
    + intros _ x ps vs Hx. split; [| apply HBd].
      intros Hd. destruct (HFd _ Hd) as [H | H]; auto.
      exfalso. eapply Hiso; eauto.
  - (* copying rule: every value is already in the universe *)
    right. pose proof Hg as Hg'. unfold generative in Hg'.
    apply orb_false_iff in Hg' as [Hg' Hagg].
    apply orb_false_iff in Hg' as [Hcopy Hnb].
    apply negb_false_iff in Hcopy.
    unfold apply_rule in Hf. destruct (ragg r); try discriminate.
    unfold apply_plain in Hf. apply in_flat_map in Hf as [E [HE Hf]]. apply sols_iff in HE.
    destruct (eval_exprs E (head_args r)) as [vs|] eqn:Hvs; [|contradiction].
    destruct Hf as [<- | []].
    destruct (eval_exprs_copy _ _ _ Hcopy Hvs) as [Hlen Hin].
    apply in_flat_map. exists r. split; [apply filter_In; rewrite Hg; auto |].
    apply in_map. apply tuples_complete; auto.
    intros v Hv. destruct (Hin v Hv) as [[x Hx] | Hc].
    + eapply vals_in_universe; [exact Hinc |].
      eapply (eval_body_vals (body r) d [] E); eauto.
      intros y w Hy. discriminate.
    + unfold universe_vals. apply in_or_app. right. apply in_or_app. right.
      apply in_flat_map. eauto.
Qed.

(** ** Iteration terminates *)



Lemma step_framed : forall rs B d,
  framed rs (in_db B) (in_db d) ->
  framed rs (in_db B) (in_db (fst (apply_all d rs d))).
Proof.
  intros rs B d HF f Hf. apply (proj1 (apply_all_spec d rs d)) in Hf as [Hf | Hf]; auto.
  apply in_flat_map in Hf as [r [Hr Hf]].
  right. rewrite (apply_rule_head _ _ _ Hf). apply in_map. auto.
Qed.

Lemma saturate_ref_terminates : forall D rs B n d,
  rules_ok D rs -> gen_isolated rs -> StronglySorted flt d ->
  sub (in_db B) (in_db d) -> framed rs (in_db B) (in_db d) ->
  incl d (universe rs B) ->
  length (universe rs B) - length d < n ->
  exists M, saturate_ref n rs d = Some M.
Proof.
  intros D rs B n. induction n as [|n IH]; intros d Hok Hiso Hsd HBd HFd Hinc Hlt;
    [lia |].
  simpl.
  pose proof (step_framed rs B d HFd) as HFd'.
  destruct (apply_all_spec d rs d) as [Hall [_ [Hsort [_ Hgrow]]]].
  destruct (apply_all d rs d) as [d' ch]. simpl in *.
  destruct (negb (reads_own rs)); [eauto |].
  destruct ch; [| eauto].
  specialize (Hgrow eq_refl).
  assert (Hsd' : StronglySorted flt d') by auto.
  assert (Hinc' : incl d' (universe rs B)).
  { intros f Hf. apply Hall in Hf as [Hf | Hf]; auto.
    apply in_flat_map in Hf as [r [Hr Hf]]. eapply step_in_universe; eauto. }
  pose proof (NoDup_incl_length (sorted_nodup _ Hsd') Hinc') as Hle.
  apply IH; auto.
  - intros f Hf. apply Hall. left. apply HBd. exact Hf.
  - lia.
Qed.

Lemma saturate_ref_mono : forall n m rs d M,
  saturate_ref n rs d = Some M -> n <= m -> saturate_ref m rs d = Some M.
Proof.
  induction n as [|n IH]; intros m rs d M Hs Hle; simpl in Hs; try discriminate.
  destruct m as [|m]; [lia |]. simpl.
  destruct (apply_all d rs d) as [d' ch].
  destruct (negb (reads_own rs)); auto.
  destruct ch; auto. apply IH; auto. lia.
Qed.

Lemma saturate_ref_sorted : forall n rs d M,
  StronglySorted flt d -> saturate_ref n rs d = Some M -> StronglySorted flt M.
Proof.
  induction n as [|n IH]; intros rs d M Hsd Hs; simpl in Hs; try discriminate.
  destruct (apply_all_spec d rs d) as [_ [_ [Hsort _]]].
  destruct (apply_all d rs d) as [d' ch]. simpl in Hsort.
  destruct (negb (reads_own rs)); [inversion Hs; subst; auto |].
  destruct ch.
  - eapply IH; [| exact Hs]. auto.
  - inversion Hs; subst. auto.
Qed.

Lemma saturate_terminates : forall D rs B n d,
  rules_ok D rs -> gen_isolated rs -> StronglySorted flt d ->
  sub (in_db B) (in_db d) -> framed rs (in_db B) (in_db d) ->
  incl d (universe rs B) ->
  length (universe rs B) - length d < n ->
  exists M, saturate n rs d = Some M.
Proof. intros. rewrite saturate_eq. eapply saturate_ref_terminates; eauto. Qed.

Lemma saturate_mono : forall n m rs d M,
  saturate n rs d = Some M -> n <= m -> saturate m rs d = Some M.
Proof. intros. rewrite saturate_eq in *. eapply saturate_ref_mono; eauto. Qed.

Lemma saturate_sorted : forall n rs d M,
  StronglySorted flt d -> saturate n rs d = Some M -> StronglySorted flt M.
Proof. intros. rewrite saturate_eq in *. eapply saturate_ref_sorted; eauto. Qed.

Lemma run_strata_mono : forall ss n m d M,
  run_strata n ss d = Some M -> n <= m -> run_strata m ss d = Some M.
Proof.
  induction ss as [|s ss IH]; intros n m d M Hr Hle; simpl in *; auto.
  destruct (saturate n s d) as [d1|] eqn:Hs; try discriminate.
  rewrite (saturate_mono n m s d d1 Hs Hle). eauto.
Qed.

Definition strata_term_ok (D : list reldecl) (ss : list (list rule)) : Prop :=
  Forall (fun s => rules_ok D s /\ neg_frozen s /\ gen_isolated s) ss.

Lemma run_strata_terminates : forall D ss B,
  strata_term_ok D ss -> StronglySorted flt B ->
  exists n M, run_strata n ss B = Some M.
Proof.
  intros D ss. induction ss as [|s ss IH]; intros B Hok Hnd.
  - exists 0, B. reflexivity.
  - inversion Hok as [|s' ss' [Hrs [Hfz Hiso]] Hok']; subst.
    destruct (saturate_terminates D s B (S (length (universe s B))) B Hrs Hiso Hnd)
      as [M1 Hs1]; [intros f H; exact H | intros f H; auto | | lia |].
    { intros f Hf. unfold universe. apply in_or_app. auto. }
    destruct (IH M1 Hok' (saturate_sorted _ _ _ _ Hnd Hs1)) as [n2 [M Hr2]].
    set (n := Nat.max (S (length (universe s B))) n2).
    exists n, M. simpl.
    rewrite (saturate_mono _ n _ _ _ Hs1) by lia.
    eapply run_strata_mono; [exact Hr2 | lia].
Qed.

Lemma wf_strata_term_ok : forall p, wf_prog p = true -> strata_term_ok (decls p) (strata p).
Proof.
  intros p Hwf. pose proof (wf_strata_ok p Hwf) as Hsok.
  unfold wf_prog in Hwf. repeat rewrite andb_true_iff in Hwf.
  destruct Hwf as [_ Hstrat].
  unfold strata_ok, strata_term_ok in *.
  induction (strata p) as [|s ss IH]; constructor;
    inversion Hsok as [|s' ss' [Hrs Hfz] Hsok']; subst;
    simpl in Hstrat; apply andb_true_iff in Hstrat as [Hs Hss]; auto.
  repeat split; auto.
  intros r x ps Hr Hg Hl Hx. rewrite forallb_forall in Hs.
  specialize (Hs r Hr). unfold strat_ok_rule in Hs. rewrite forallb_forall in Hs.
  apply mem_In in Hx.
  destruct Hl as [Hl | Hl]; specialize (Hs _ Hl); simpl in Hs;
    apply andb_true_iff in Hs as [_ Hs].
  - rewrite Hg in Hs. simpl in Hs. apply negb_true_iff in Hs. congruence.
  - apply negb_true_iff in Hs. congruence.
Qed.

(** ** Ticks terminate *)

Theorem tick_fuel_mono : forall n m p st inp r,
  tick n p st inp = Some r -> n <= m -> tick m p st inp = Some r.
Proof.
  intros n m p st inp r Ht Hle. rewrite tick_eq in *.
  destruct (run_strata n (strata p) _) as [d|] eqn:Hr; try discriminate.
  rewrite (run_strata_mono _ _ _ _ _ Hr Hle). auto.
Qed.

(** Every state [tick] produces is strictly sorted (so duplicate-free), so
    runs stay in the hypothesis of [tick_terminates]. *)
Theorem tick_state_sorted : forall fuel p st inp st' out,
  tick fuel p st inp = Some (st', out) -> StronglySorted flt st'.
Proof.
  intros fuel p st inp st' out Ht. rewrite tick_eq in Ht.
  destruct (run_strata fuel (strata p) _) as [d|]; try discriminate.
  inversion Ht; subst. apply (proj1 (proj2 (proj2 (apply_all_spec d (next_rules p) [])))).
  constructor.
Qed.

Corollary tick_state_nodup : forall fuel p st inp st' out,
  tick fuel p st inp = Some (st', out) -> NoDup st'.
Proof. intros. eapply sorted_nodup, tick_state_sorted. eauto. Qed.

Theorem tick_terminates : forall p st inp,
  wf_prog p = true -> StronglySorted flt st ->
  exists n st' out, forall m, n <= m -> tick m p st inp = Some (st', out).
Proof.
  intros p st inp Hwf Hst.
  assert (Hnd : StronglySorted flt (add_facts inp st)) by (apply add_facts_sorted; auto).
  destruct (run_strata_terminates _ _ _ (wf_strata_term_ok p Hwf) Hnd) as [n [M Hr]].
  exists n.
  eexists. eexists. intros m Hle. rewrite tick_eq.
  rewrite (run_strata_mono _ _ _ _ _ Hr Hle). reflexivity.
Qed.
