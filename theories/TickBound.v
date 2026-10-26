(** * TickBound: how big the values a tick derives can be.

    [Counts.v] bounds how many facts a tick derives. Here: how big their
    values are. Matched values are values of the base; a variable bound by
    [x = e] is bounded by [e]'s shape ([Bound.ebound]); a value-creating
    rule's head values are bounded by the shapes of its head expressions, and
    an aggregate's list by the number of its body's solutions times its
    element's bound ([rule_hsize_sound]). Copying rules make no new values.
    Over a stratum ([stratum_size]), all strata ([run_strata_size]) and a
    whole tick ([tick_bounds]): computable bounds on the number, width and
    size of the facts of the final database and of the next state, from
    those of the inputs and the state. *)

From Stdlib Require Import String List Bool Arith Lia Sorting.Sorted ZArith.
From OC Require Import Types Order Expr Rules Safety Semantics Termination Counts Cost Bound.
Import ListNotations.

(** ** Sizes of databases *)

Definition vmax (l : list value) : nat := fold_right (fun v m => Nat.max (vsize v) m) 0 l.
Definition dsize (d : db) : nat := vmax (vals d).

Lemma vmax_in : forall l v, In v l -> vsize v <= vmax l.
Proof.
  induction l as [|w l IH]; simpl; intros v H; [contradiction |].
  destruct H as [<- | H]; [lia |]. specialize (IH v H). lia.
Qed.

Lemma vmax_le : forall l k, (forall v, In v l -> vsize v <= k) -> vmax l <= k.
Proof.
  induction l as [|w l IH]; simpl; intros k H; [lia |].
  pose proof (H w (or_introl eq_refl)). pose proof (IH k (fun v Hv => H v (or_intror Hv))). lia.
Qed.

Lemma dsize_in : forall d f v, In f d -> In v (snd f) -> vsize v <= dsize d.
Proof. intros d f v Hf Hv. apply vmax_in. eapply in_vals; eauto. Qed.

Lemma dsize_le : forall d k, (forall f v, In f d -> In v (snd f) -> vsize v <= k) -> dsize d <= k.
Proof.
  intros d k H. apply vmax_le. intros v Hv. apply in_flat_map in Hv as [f [Hf Hv]]. eauto.
Qed.

(** ** Environments along a body *)

Fixpoint lits_shapes (n : nat) (G : list (string * shape)) (ls : list literal)
    : option (list (string * shape)) :=
  match ls with
  | [] => Some G
  | LPos _ ps :: ls' => lits_shapes n (map (fun x => (x, SL (BV 0))) (pat_vars ps) ++ G) ls'
  | LBind x e :: ls' =>
      match ebound n G e with Some (s, _) => lits_shapes n ((x, s) :: G) ls' | None => None end
  | _ :: ls' => lits_shapes n G ls'
  end.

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

Lemma lits_shapes_fresh : forall ls n G G', lits_shapes n G ls = Some G' -> 1 <= n ->
  gfresh n G -> gfresh n G'.
Proof.
  induction ls as [|l ls IH]; simpl; intros n G G' H Hn HG.
  - inversion H; subst. exact HG.
  - destruct l as [r ps | r ps | x e | e].
    + eapply IH; [exact H | exact Hn |]. intros y p Hy. apply in_app_or in Hy as [Hy | Hy].
      * apply in_map_iff in Hy as [z [Ez _]]. inversion Ez; subst. simpl. apply Nat.ltb_lt. lia.
      * eapply HG; eauto.
    + eapply IH; eauto.
    + destruct (ebound n G e) as [[s c]|] eqn:He; [| discriminate].
      eapply IH; [exact H | exact Hn |]. apply gfresh_cons; [exact HG |].
      eapply ebound_fresh; eauto.
    + eapply IH; eauto.
Qed.

Lemma lits_shapes_sound : forall ls n G G' d E E' sg,
  lits_shapes n G ls = Some G' -> 1 <= n -> gfresh n G -> envb G E sg ->
  dsize d <= sg 0 -> In E' (eval_body d ls E) -> envb G' E' sg.
Proof.
  induction ls as [|l ls IH]; simpl; intros n G G' d E E' sg H Hn HG HE Hd Hin.
  - inversion H; subst. destruct Hin as [<- | []]. exact HE.
  - destruct l as [r ps | r ps | x e | e].
    + apply in_flat_map in Hin as [f [Hf Hin]].
      destruct (String.eqb (fst f) r); [| contradiction].
      destruct (match_pats E ps (snd f)) as [E1|] eqn:Hm; [| contradiction].
      eapply IH; [exact H | exact Hn | | | exact Hd | exact Hin].
      * intros y p Hy. apply in_app_or in Hy as [Hy | Hy].
        -- apply in_map_iff in Hy as [z [Ez _]]. inversion Ez; subst. simpl. apply Nat.ltb_lt. lia.
        -- eapply HG; eauto.
      * intros y p Hy. rewrite lookup_app, lookup_const in Hy.
        destruct (existsb (String.eqb y) (pat_vars ps)) eqn:Ey.
        -- inversion Hy; subst. destruct (match_pats_vars _ _ _ _ Hm y Ey) as [v [Hv Hvs]].
           exists v. split; [exact Hv |]. simpl. eapply Nat.le_trans; [| exact Hd]. eapply dsize_in; eauto.
        -- destruct (HE y p Hy) as [v [Hv Hfv]]. exists v. split; [| exact Hfv]. eapply match_pats_ext; eauto.
    + destruct (existsb (matches E r ps) d); [contradiction |]. eapply IH; eauto.
    + destruct (ebound n G e) as [[s c]|] eqn:He; [| discriminate].
      destruct (eval E e) as [v|] eqn:Ev; [| contradiction].
      destruct (ebound_sound e n G s c He HG E sg HE) as [_ Sv].
      eapply IH; [exact H | exact Hn | | | exact Hd | exact Hin].
      * apply gfresh_cons; [exact HG |]. eapply ebound_fresh; eauto.
      * apply envb_cons; [exact HE | apply Sv; exact Ev].
    + destruct (eval E e) as [[]|]; try contradiction. destruct b; [| contradiction]. eapply IH; eauto.
Qed.

(** ** The values a rule creates *)

Fixpoint shapes_of (n : nat) (G : list (string * shape)) (es : list expr) : option (list shape) :=
  match es with
  | [] => Some []
  | e :: es' =>
      match ebound n G e, shapes_of n G es' with
      | Some (s, _), Some ss => Some (s :: ss)
      | _, _ => None
      end
  end.

Definition maxl (l : list bexp) : bexp := fold_right BMax (BC 0) l.

Fixpoint bpow (b : bexp) (k : nat) : bexp := match k with O => BC 1 | S k' => BMul b (bpow b k') end.

Lemma bpow_eval : forall sg b k, beval sg (bpow b k) = beval sg b ^ k.
Proof. induction k; simpl; [reflexivity |]. rewrite IHk. reflexivity. Qed.

(** Symbols: 0 is the size of the base's largest value, 1 its number of facts. *)
Definition rule_hsize (r : rule) : option bexp :=
  match lits_shapes 2 [] (body r) with
  | None => None
  | Some G =>
      match shapes_of 2 G (head_args r) with
      | None => None
      | Some ss =>
          let h := maxl (map flat ss) in
          match ragg r with
          | None => Some h
          | Some e =>
              match ebound 2 G e with
              | Some (se, _) => Some (BMax h (BAdd (BC 1) (BMul (bpow (BV 1) (npos (body r))) (BAdd (BC 1) (flat se)))))
              | None => None
              end
          end
      end
  end.

Lemma maxl_in : forall sg l b, In b l -> beval sg b <= beval sg (maxl l).
Proof.
  induction l as [|c l IH]; simpl; intros b H; [contradiction |].
  destruct H as [<- | H]; [lia |]. specialize (IH b H). lia.
Qed.

Lemma shapes_of_sound : forall es n G ss E sg vs, shapes_of n G es = Some ss -> gfresh n G -> envb G E sg ->
  eval_exprs E es = Some vs -> forall v, In v vs -> vsize v <= beval sg (maxl (map flat ss)).
Proof.
  induction es as [|e es IH]; simpl; intros n G ss E sg vs H HG HE Hv v Hin.
  - inversion Hv; subst. contradiction.
  - destruct (ebound n G e) as [[s c]|] eqn:He; [| discriminate].
    destruct (shapes_of n G es) as [ss'|] eqn:Hs; [| discriminate]. inversion H; subst.
    destruct (eval E e) as [w|] eqn:Ew; [| discriminate].
    destruct (eval_exprs E es) as [ws|] eqn:Ews; [| discriminate]. inversion Hv; subst.
    simpl. destruct Hin as [<- | Hin].
    + destruct (ebound_sound e n G s c He HG E sg HE) as [_ Sw].
      pose proof (fits_flat _ _ _ (Sw w Ew)). lia.
    + specialize (IH n G ss' E sg ws Hs HG HE Ews v Hin). lia.
Qed.

Lemma ss_nodup : forall l, StronglySorted vlt l -> NoDup l.
Proof.
  induction l as [|x l IH]; intros H; [constructor |].
  inversion H; subst. constructor; [| auto].
  intro Hx. rewrite Forall_forall in H3. specialize (H3 x Hx). unfold vlt in H3.
  rewrite value_cmp_refl in H3. discriminate.
Qed.

Lemma list_to_value_size : forall l k, (forall v, In v l -> vsize v <= k) ->
  vsize (list_to_value l) <= 1 + length l * (1 + k).
Proof.
  induction l as [|v l IH]; simpl; intros k H; [lia |].
  pose proof (H v (or_introl eq_refl)). pose proof (IH k (fun w Hw => H w (or_intror Hw))). lia.
Qed.

Theorem rule_hsize_sound : forall r H B sg, rule_hsize r = Some H ->
  dsize B <= sg 0 -> length B <= sg 1 ->
  forall f v, In f (gcover B r) -> In v (snd f) -> vsize v <= beval sg H.
Proof.
  intros r H B sg Hh Hd Hl f v Hf Hv. unfold rule_hsize in Hh.
  destruct (lits_shapes 2 [] (body r)) as [G|] eqn:HG; [| discriminate].
  destruct (shapes_of 2 G (head_args r)) as [ss|] eqn:Hss; [| discriminate].
  assert (FG : gfresh 2 G) by (eapply lits_shapes_fresh; [exact HG | lia | intros x p []]).
  assert (EB : forall E, In E (eval_body B (body r) []) -> envb G E sg).
  { intros E HE. eapply lits_shapes_sound; [exact HG | lia | intros x p [] | | exact Hd | exact HE].
    intros x p Hx. discriminate. }
  unfold gcover in Hf. destruct (ragg r) as [e|].
  - destruct (ebound 2 G e) as [[se ce]|] eqn:He; [| discriminate]. inversion Hh; subst H.
    unfold gagg in Hf. apply in_map_iff in Hf as [k [<- Hk]]. simpl in Hv.
    unfold gkeys in Hk. apply in_flat_map in Hk as [E [HE Hk]].
    destruct (eval_exprs E (head_args r)) as [k'|] eqn:Hke, (eval E e); try contradiction.
    destruct Hk as [<- | []].
    apply in_app_or in Hv as [Hv | [<- | []]].
    + pose proof (shapes_of_sound _ _ _ _ _ _ _ Hss FG (EB E HE) Hke v Hv). simpl. lia.
    + (* the aggregate's list *)
      set (L := flat_map (fun E => match eval E e with Some w => [w] | None => [] end) (eval_body B (body r) [])).
      assert (Hin : incl (group (agg_pairs B r e) k') L).
      { intros w Hw. apply in_group in Hw. unfold agg_pairs in Hw. apply in_flat_map in Hw as [E' [HE' Hw]].
        apply sols_iff in HE'. unfold L. apply in_flat_map. exists E'. split; [exact HE' |].
        destruct (eval_exprs E' (head_args r)), (eval E' e); try contradiction.
        destruct Hw as [Hw | []]. inversion Hw; subst. left. reflexivity. }
      assert (Hlen : length (group (agg_pairs B r e) k') <= sg 1 ^ npos (body r)).
      { assert (LL : length L <= length (eval_body B (body r) [])).
        { unfold L. rewrite <- (Nat.mul_1_r (length (eval_body B (body r) []))). apply flat_map_length_le.
          intros E' _. destruct (eval E' e); simpl; lia. }
        pose proof (eval_body_length (body r) B []) as LE.
        pose proof (Nat.pow_le_mono_l _ _ (npos (body r)) Hl) as LP.
        pose proof (NoDup_incl_length (ss_nodup _ (canon_sorted _)) Hin). unfold group in *. lia. }
      assert (Hw : forall w, In w (group (agg_pairs B r e) k') -> vsize w <= beval sg (flat se)).
      { intros w Hw. specialize (Hin w Hw). unfold L in Hin. apply in_flat_map in Hin as [E' [HE' Hw']].
        destruct (eval E' e) as [w'|] eqn:Ew'; [| contradiction]. destruct Hw' as [<- | []].
        destruct (ebound_sound e 2 G se ce He FG E' sg (EB E' HE')) as [_ Sw].
        apply fits_flat. apply Sw. exact Ew'. }
      pose proof (list_to_value_size _ _ Hw). cbn [beval]. rewrite bpow_eval. cbn [beval].
      assert (length (group (agg_pairs B r e) k') * (1 + beval sg (flat se)) <=
              sg 1 ^ npos (body r) * (1 + beval sg (flat se))) by (apply Nat.mul_le_mono_r; exact Hlen).
      lia.
  - inversion Hh; subst H. unfold gplain in Hf. apply in_flat_map in Hf as [E [HE Hf]].
    destruct (eval_exprs E (head_args r)) as [vs|] eqn:Hvs; [| contradiction].
    destruct Hf as [<- | []]. simpl in Hv.
    exact (shapes_of_sound _ _ _ _ _ _ _ Hss FG (EB E HE) Hvs v Hv).
Qed.

(** ** A stratum *)

(** The bound on the values a stratum's value-creating rules make. *)
Fixpoint gsize (rs : list rule) : option bexp :=
  match rs with
  | [] => Some (BC 0)
  | r :: rs' =>
      match gsize rs' with
      | None => None
      | Some h =>
          if generative r then match rule_hsize r with Some hr => Some (BMax hr h) | None => None end
          else Some h
      end
  end.

Lemma gsize_sound : forall rs H r, gsize rs = Some H -> In r rs -> generative r = true ->
  exists hr, rule_hsize r = Some hr /\ forall sg, beval sg hr <= beval sg H.
Proof.
  induction rs as [|a rs IH]; simpl; intros H r Hg Hr Hgen; [contradiction |].
  destruct (gsize rs) as [h|] eqn:Hh; [| discriminate].
  destruct Hr as [<- | Hr].
  - rewrite Hgen in Hg. destruct (rule_hsize a) as [hr|]; [| discriminate].
    inversion Hg; subst. exists hr. split; [reflexivity | intros; simpl; lia].
  - destruct (IH h r eq_refl Hr Hgen) as [hr [E B]]. exists hr. split; [exact E |].
    intro sg. specialize (B sg). destruct (generative a).
    + destruct (rule_hsize a); [| discriminate]. inversion Hg; subst. simpl. lia.
    + inversion Hg; subst. exact B.
Qed.

Definition sg2 (S n : nat) : nat -> nat := fun i => if Nat.eqb i 0 then S else n.

(** The size of a stratum's largest value, from its base's. *)
Definition usize (rs : list rule) (H : bexp) (S n : nat) : nat :=
  Nat.max S (Nat.max (beval (sg2 S n) H) (vmax (consts rs))).

Theorem stratum_size : forall D rs B n M H S N,
  rules_ok D rs -> gen_isolated rs -> StronglySorted flt B ->
  saturate_ref n rs B = Some M -> gsize rs = Some H ->
  dsize B <= S -> length B <= N -> dsize M <= usize rs H S N.
Proof.
  intros D rs B n M H S N Hok Hiso HsB Hs Hg HS HN.
  destruct (saturate_ref_count D rs B (gens rs B) n M Hok Hiso (gens_covers rs B) HsB Hs) as [Hin _].
  assert (HG : forall f v, In f (gens rs B) -> In v (snd f) -> vsize v <= beval (sg2 S N) H).
  { intros f v Hf Hv. unfold gens in Hf. apply in_flat_map in Hf as [r [Hr Hf]].
    apply filter_In in Hr as [Hr Hgen].
    destruct (gsize_sound rs H r Hg Hr Hgen) as [hr [Ehr Bhr]].
    eapply Nat.le_trans; [| apply Bhr].
    eapply (rule_hsize_sound r hr B (sg2 S N) Ehr); [exact HS | exact HN | exact Hf | exact Hv]. }
  assert (HV : forall v, In v (vals B ++ vals (gens rs B) ++ consts rs) -> vsize v <= usize rs H S N).
  { intros v Hv. unfold usize. apply in_app_or in Hv as [Hv | Hv].
    - apply in_flat_map in Hv as [f [Hf Hv]]. pose proof (dsize_in B f v Hf Hv). lia.
    - apply in_app_or in Hv as [Hv | Hv].
      + apply in_flat_map in Hv as [f [Hf Hv]]. pose proof (HG f v Hf Hv). lia.
      + pose proof (vmax_in _ _ Hv). lia. }
  apply dsize_le. intros f v Hf Hv. specialize (Hin f Hf). unfold universe_with in Hin.
  apply in_app_or in Hin as [Hin | Hin]; [pose proof (dsize_in B f v Hin Hv); unfold usize; lia |].
  apply in_app_or in Hin as [Hin | Hin]; [pose proof (HG f v Hin Hv); unfold usize; lia |].
  apply in_flat_map in Hin as [r [_ Hin]]. apply in_map_iff in Hin as [vs [<- Hvs]].
  apply HV. eapply tuples_sound; eauto.
Qed.

Lemma usize_mono : forall rs H S S' n n', S <= S' -> n <= n' -> usize rs H S n <= usize rs H S' n'.
Proof.
  intros rs H S S' n n' HS Hn. unfold usize.
  assert (beval (sg2 S n) H <= beval (sg2 S' n') H).
  { apply beval_mono. intro i. unfold sg2. destruct (Nat.eqb i 0); lia. }
  lia.
Qed.

(** ** All strata *)

(** The number, width and largest value of each stratum's database. *)
Fixpoint sbound (ss : list (list rule)) (n a S : nat) : option (nat * nat * nat) :=
  match ss with
  | [] => Some (n, a, S)
  | s :: ss' =>
      match gsize s with
      | None => None
      | Some H => sbound ss' (ucount s n a) (Nat.max a (hmax s)) (usize s H S n)
      end
  end.

Theorem run_strata_size : forall D ss B fuel M n a S n' a' S',
  strata_term_ok D ss -> StronglySorted flt B ->
  length B <= n -> amax B <= a -> dsize B <= S ->
  sbound ss n a S = Some (n', a', S') -> run_strata fuel ss B = Some M ->
  length M <= n' /\ amax M <= a' /\ dsize M <= S'.
Proof.
  intros D ss. induction ss as [|s ss IH]; intros B fuel M n a S n' a' S' Hok HsB Hn Ha HS Hb Hr;
    simpl in Hb, Hr.
  - inversion Hb; inversion Hr; subst. auto.
  - inversion Hok as [|s0 ss0 [Hrs [Hfz Hiso]] Hok']; subst.
    destruct (gsize s) as [H|] eqn:Hg; [| discriminate].
    destruct (saturate fuel s B) as [M1|] eqn:Hs; [| discriminate].
    rewrite saturate_eq in Hs.
    destruct (stratum_count D s B fuel M1 Hrs Hiso HsB Hs) as [C1 A1].
    pose proof (stratum_size D s B fuel M1 H S n Hrs Hiso HsB Hs Hg HS Hn) as S1.
    assert (Hs1 : StronglySorted flt M1) by (eapply saturate_ref_sorted; eauto).
    eapply (IH M1 fuel M (ucount s n a) (Nat.max a (hmax s)) (usize s H S n)); eauto.
    + eapply Nat.le_trans; [exact C1 | apply ucount_mono; auto].
    + lia.
Qed.

(** ** A tick *)

(** The next state's values, from the final database's. *)
Fixpoint nsize (rs : list rule) : option bexp :=
  match rs with
  | [] => Some (BC 0)
  | r :: rs' =>
      match rule_hsize r, nsize rs' with
      | Some hr, Some h => Some (BMax hr h)
      | _, _ => None
      end
  end.

Lemma nsize_sound : forall rs H r, nsize rs = Some H -> In r rs ->
  exists hr, rule_hsize r = Some hr /\ forall sg, beval sg hr <= beval sg H.
Proof.
  induction rs as [|a rs IH]; simpl; intros H r Hg Hr; [contradiction |].
  destruct (rule_hsize a) as [ha|] eqn:Ha; [| discriminate].
  destruct (nsize rs) as [h|] eqn:Hh; [| discriminate]. inversion Hg; subst.
  destruct Hr as [<- | Hr].
  - exists ha. split; [exact Ha | intros; simpl; lia].
  - destruct (IH h r eq_refl Hr) as [hr [E B]]. exists hr. split; [exact E | intros sg; specialize (B sg); simpl; lia].
Qed.

Definition tick_bound (p : prog) (N A S : nat) : option (nat * nat * nat * nat * nat) :=
  match sbound (strata p) N A S, nsize (next_rules p) with
  | Some (n, a, s), Some H =>
      Some (n, a, s, ncount (next_rules p) n, beval (sg2 s n) H)
  | _, _ => None
  end.

(** A tick of a checked program on inputs and a state of [N] facts in all,
    none wider than [A] and no value bigger than [S], has a final database
    of at most [n] facts, none wider than [a] and no value bigger than [s];
    a next state of at most [n'] facts with no value bigger than [s']; and
    outputs among the final database's facts. *)
Theorem tick_bounds : forall fuel p st inp st' out N A S n a s n' s',
  wf_prog p = true -> StronglySorted flt st ->
  length inp + length st <= N -> amax inp <= A -> amax st <= A -> dsize inp <= S -> dsize st <= S ->
  tick_bound p N A S = Some (n, a, s, n', s') ->
  tick fuel p st inp = Some (st', out) ->
  exists M, length M <= n /\ amax M <= a /\ dsize M <= s /\
    length st' <= n' /\ dsize st' <= s' /\ incl out M.
Proof.
  intros fuel p st inp st' out N A S n a s n' s' Hwf Hst HN HA1 HA2 HS1 HS2 Hb Ht.
  unfold tick_bound in Hb.
  destruct (sbound (strata p) N A S) as [[[n0 a0] s0]|] eqn:Hsb; [| discriminate].
  destruct (nsize (next_rules p)) as [H|] eqn:Hns; [| discriminate].
  inversion Hb; subst n0 a0 s0 n' s'. clear Hb.
  rewrite tick_eq in Ht.
  destruct (run_strata fuel (strata p) (add_facts inp st)) as [M|] eqn:Hr; [| discriminate].
  inversion Ht; subst st' out; clear Ht.
  destruct (add_facts_count inp st Hst) as [C0 A0].
  assert (S0 : dsize (add_facts inp st) <= S).
  { apply dsize_le. intros f v Hf Hv. apply in_add_facts in Hf as [Hf | Hf].
    - pose proof (dsize_in _ _ _ Hf Hv). lia.
    - pose proof (dsize_in _ _ _ Hf Hv). lia. }
  assert (L0 : length (add_facts inp st) <= N) by lia.
  assert (W0 : amax (add_facts inp st) <= A) by lia.
  destruct (run_strata_size _ _ _ _ _ _ _ _ _ _ _ (wf_strata_term_ok p Hwf) (add_facts_sorted inp st Hst)
              L0 W0 S0 Hsb Hr) as [CM [AM SM]].
  exists M. split; [exact CM |]. split; [exact AM |]. split; [exact SM |]. split; [| split].
  - eapply Nat.le_trans; [apply apply_all_count |].
    unfold ncount. apply list_sum_map_le. intros r _. apply Nat.pow_le_mono_l. exact CM.
  - destruct (apply_all_spec M (next_rules p) []) as [Hall _].
    apply dsize_le. intros f v Hf Hv. apply Hall in Hf as [[] | Hf].
    apply in_flat_map in Hf as [r [Hr' Hf]].
    destruct (nsize_sound _ _ _ Hns Hr') as [hr [Ehr Bhr]].
    eapply Nat.le_trans; [| apply Bhr].
    eapply (rule_hsize_sound r hr M (sg2 s n) Ehr); [unfold sg2; simpl; exact SM | unfold sg2; simpl; exact CM | |].
    + apply gcover_incl. exact Hf.
    + exact Hv.
  - intros f Hf. rewrite outputs_eq in Hf. apply filter_In in Hf as [Hf _]. exact Hf.
Qed.
