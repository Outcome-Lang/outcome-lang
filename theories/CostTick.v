(** * CostTick: a whole tick, paid for step by step.

    [tick_b] computes exactly [Rules.tick] ([tick_b_le]): each round of a
    stratum derives every rule's facts ([CostRule.gcover_b]) and adds them by
    insertion ([CostEval.ins_all_b]), which is what [apply_all] does
    ([ins_all_apply_all]); a stratum runs rounds until nothing changes, as
    [saturate_ref] does. Its cost has a bound computed from the program and
    the number, width and size of the inputs and state ([tick_cost]),
    because every database a stratum goes through stays inside the countable
    universe of [Counts.v], whose values [TickBound.v] bounds. *)

From Stdlib Require Import ZArith String List Bool Arith Lia Sorting.Sorted.
From OC Require Import Types Order Expr Rules Safety Semantics Termination Counts Cost Bound TickBound
  CostEval CostBody CostRule.
Import ListNotations.

(** ** One rule, all rules *)

Definition gcover_b (B : db) (r : rule) (b : nat) : res db :=
  match ragg r with None => gplain_b B r b | Some e => gagg_b B r e b end.

Definition rule_cost (r : rule) : option bexp :=
  match ragg r with None => plain_cost r | Some e => agg_cost r e end.

Lemma gcover_b_le : forall r c B sg, rule_cost r = Some c -> dsize B <= sg 0 -> length B <= sg 1 ->
  costs_le (gcover_b B r) (Some (gcover B r)) (beval sg c).
Proof.
  intros r c B sg Hc Hd Hl. unfold rule_cost, gcover_b, gcover in *.
  destruct (ragg r) as [e|]; [apply gagg_b_le | apply gplain_b_le]; assumption.
Qed.

Lemma gcover_iff : forall B r f, In f (gcover B r) <-> In f (apply_rule B r).
Proof.
  intros B r f. split; [| apply gcover_incl].
  unfold gcover, apply_rule. destruct (ragg r) as [e|].
  - rewrite gagg_eq. intros Hf. apply in_flat_map in Hf as [k [Hk [<- | []]]].
    apply in_apply_agg. exists k. split.
    + apply in_map_iff in Hk as [kv [<- Hkv]]. apply in_map. apply gpairs_iff. exact Hkv.
    + rewrite group_gpairs. reflexivity.
  - intros Hf. unfold gplain in Hf. apply in_flat_map in Hf as [E [HE Hf]].
    unfold apply_plain. apply in_flat_map. exists E. split; [apply sols_iff; exact HE | exact Hf].
Qed.

Definition rules_b (rs : list rule) (d : db) (b : nat) : res db := fm_b (fun r b => gcover_b d r b) rs b.

Fixpoint rules_cost (rs : list rule) : option (list bexp) :=
  match rs with
  | [] => Some []
  | r :: rs' => match rule_cost r, rules_cost rs' with Some c, Some cs => Some (c :: cs) | _, _ => None end
  end.

(** All a stratum's rules: their costs, and the facts they derive. *)
Definition rsum (sg : nat -> nat) (cs : list bexp) : nat := list_sum (map (beval sg) cs).

Lemma rules_b_le : forall rs cs d sg, rules_cost rs = Some cs -> dsize d <= sg 0 -> length d <= sg 1 ->
  costs_le (rules_b rs d) (Some (flat_map (gcover d) rs)) (rsum sg cs + ncount rs (sg 1)).
Proof.
  induction rs as [|r rs IH]; intros cs d sg Hc Hd Hl; simpl in Hc.
  - inversion Hc; subst. unfold rules_b. cbn [fm_b]. eapply le_weaken; [bstep | lia].
  - destruct (rule_cost r) as [c|] eqn:Hr; [| discriminate].
    destruct (rules_cost rs) as [cs'|] eqn:Hrs; [| discriminate]. inversion Hc; subst cs.
    pose proof (gcover_b_le r c d sg Hr Hd Hl) as H1.
    specialize (IH cs' d sg eq_refl Hd Hl).
    unfold rules_b in *. cbn [fm_b flat_map].
    eapply le_weaken; [eapply rbind_some_le; [exact H1 |]; eapply rbind_some_le; [exact IH |]; bstep; bstep |].
    unfold rsum, ncount. simpl.
    pose proof (gcover_length d r). pose proof (Nat.pow_le_mono_l _ _ (npos (body r)) Hl). lia.
Qed.

Lemma rules_iff : forall rs d f, In f (flat_map (gcover d) rs) <-> In f (flat_map (apply_rule d) rs).
Proof.
  intros. rewrite !in_flat_map. split; intros [r [Hr Hf]]; exists r; split; auto; apply gcover_iff; auto.
Qed.

(** ** A round *)

Definition round_b (rs : list rule) (d : db) (b : nat) : res (db * bool) :=
  rbind (rules_b rs d b) (fun X b =>
  rbind (ins_all_b X d b) (fun d' b =>
    spend (length d' + length d) b (fun b => ROk (d', negb (Nat.eqb (length d') (length d))) b))).

(** The largest fact, for comparisons: a relation name of at most [L] bytes
    and at most [A] values of at most [S] each. *)
Definition fbound (L A sz : nat) : nat := L + (1 + A * (1 + sz)).

Lemma fsize_le : forall f L A sz, String.length (fst f) <= L -> length (snd f) <= A ->
  (forall v, In v (snd f) -> vsize v <= sz) -> fsize f <= fbound L A sz.
Proof.
  intros [fr fvs] L A sz HL HA HS. unfold fsize, fbound. cbn [fst snd] in *.
  pose proof (lsize_bound fvs sz HS).
  assert (length fvs * sz <= A * sz) by (apply Nat.mul_le_mono_r; exact HA). lia.
Qed.

Definition round_cost (rs : list rule) (cs : list bexp) (L A sz N : nat) : nat :=
  rsum (sg2 sz N) cs + ncount rs N +
  ncount rs N * (1 + (ncount rs N + N) * (1 + fbound L A sz)) + (ncount rs N + N + N).

(** The longest relation name among a list of facts. *)
Definition nmax (d : db) : nat := fold_right (fun f m => Nat.max (String.length (fst f)) m) 0 d.

Lemma nmax_in : forall d f, In f d -> String.length (fst f) <= nmax d.
Proof.
  induction d as [|g d IH]; simpl; intros f H; [contradiction |].
  destruct H as [<- | H]; [lia |]. specialize (IH f H). lia.
Qed.

Lemma nmax_le : forall d k, (forall f, In f d -> String.length (fst f) <= k) -> nmax d <= k.
Proof.
  induction d as [|g d IH]; simpl; intros k H; [lia |].
  pose proof (H g (or_introl eq_refl)). pose proof (IH k (fun f Hf => H f (or_intror Hf))). lia.
Qed.

(** The longest head relation name of a list of rules. *)
Definition hname (rs : list rule) : nat := fold_right (fun r m => Nat.max (String.length (head r)) m) 0 rs.

Lemma hname_in : forall rs r, In r rs -> String.length (head r) <= hname rs.
Proof.
  induction rs as [|a rs IH]; simpl; intros r H; [contradiction |].
  destruct H as [<- | H]; [lia |]. specialize (IH r H). lia.
Qed.

Lemma gcover_head : forall B r f, In f (gcover B r) -> fst f = head r.
Proof. intros B r f Hf. apply gcover_iff in Hf. eapply apply_rule_head; eauto. Qed.

Lemma round_b_le : forall rs cs d Sz N L A,
  rules_cost rs = Some cs -> StronglySorted flt d ->
  dsize d <= Sz -> length d <= N -> nmax d <= L -> amax d <= A ->
  hname rs <= L -> hmax rs <= A ->
  (forall f v, In f (flat_map (gcover d) rs) -> In v (snd f) -> vsize v <= Sz) ->
  costs_le (round_b rs d) (Some (apply_all d rs d)) (round_cost rs cs L A Sz N).
Proof.
  intros rs cs d Sz N L A Hc Hs Hd Hl HL HA HhL HhA HX.
  set (sg := sg2 Sz N).
  assert (E0 : sg 0 = Sz) by reflexivity. assert (E1 : sg 1 = N) by reflexivity.
  rewrite <- E0 in Hd, HX. rewrite <- E1 in Hl.
  set (X := flat_map (gcover d) rs).
  rewrite (ins_all_apply_all X d rs d Hs (rules_iff rs d)).
  pose proof (rules_b_le rs cs d sg Hc Hd Hl) as Hr.
  assert (LX : length X <= ncount rs (sg 1)).
  { unfold X, ncount. rewrite length_flat_map. apply list_sum_map_le. intros r _.
    eapply Nat.le_trans; [apply gcover_length | apply Nat.pow_le_mono_l; exact Hl]. }
  assert (FX : forall f, In f X -> fsize f <= fbound L A (sg 0)).
  { intros [fr fvs] Hf. apply fsize_le; cbn [fst snd].
    - unfold X in Hf. apply in_flat_map in Hf as [r [Hr' Hf]].
      pose proof (gcover_head _ _ _ Hf) as Eh. cbn [fst] in Eh. rewrite Eh.
      pose proof (hname_in rs r Hr'). lia.
    - unfold X in Hf. apply in_flat_map in Hf as [r [Hr' Hf]].
      pose proof (hmax_in rs r Hr') as Hh. unfold harity in Hh.
      unfold gcover in Hf. destruct (ragg r) as [e|].
      + unfold gagg in Hf. apply in_map_iff in Hf as [k [Ek Hk]]. injection Ek as _ Efv. rewrite <- Efv.
        unfold gkeys in Hk. apply in_flat_map in Hk as [E [_ Hk]].
        destruct (eval_exprs E (head_args r)) as [k'|] eqn:He, (eval E e); try contradiction.
        destruct Hk as [<- | []]. apply eval_exprs_length in He. rewrite length_app. simpl. lia.
      + unfold gplain in Hf. apply in_flat_map in Hf as [E [_ Hf]].
        destruct (eval_exprs E (head_args r)) as [vs|] eqn:He; [| contradiction].
        destruct Hf as [Hf | []]. injection Hf as _ Efv. rewrite <- Efv. apply eval_exprs_length in He. lia.
    - intros v Hv. apply (HX (fr, fvs) v Hf Hv). }
  pose proof (ins_all_b_le X d (length X + length d) (fbound L A (sg 0)) ltac:(lia) FX) as Hi.
  unfold round_b.
  eapply le_weaken; [eapply rbind_some_le; [exact Hr |]; eapply rbind_some_le; [exact Hi |]; bstep; bstep |].
  pose proof (ins_all_length X d).
  assert (length X * (1 + (length X + length d) * (1 + fbound L A (sg 0))) <=
          ncount rs (sg 1) * (1 + (ncount rs (sg 1) + sg 1) * (1 + fbound L A (sg 0)))).
  { apply Nat.mul_le_mono; [exact LX |]. apply Nat.add_le_mono_l. apply Nat.mul_le_mono_r. lia. }
  unfold round_cost. fold sg. rewrite E0, E1 in *. lia.
Qed.

(** ** What the universe holds *)

Lemma universe_vsize : forall rs B H Sb Nb f v, gsize rs = Some H -> dsize B <= Sb -> length B <= Nb ->
  In f (universe_with (gens rs B) rs B) -> In v (snd f) -> vsize v <= usize rs H Sb Nb.
Proof.
  intros rs B H Sb Nb f v Hg HS HN Hin Hv.
  assert (HG : forall f v, In f (gens rs B) -> In v (snd f) -> vsize v <= beval (sg2 Sb Nb) H).
  { intros g w Hf Hw. unfold gens in Hf. apply in_flat_map in Hf as [r [Hr Hf]].
    apply filter_In in Hr as [Hr Hgen].
    destruct (gsize_sound rs H r Hg Hr Hgen) as [hr [Ehr Bhr]].
    eapply Nat.le_trans; [| apply Bhr].
    eapply (rule_hsize_sound r hr B (sg2 Sb Nb) Ehr); [exact HS | exact HN | exact Hf | exact Hw]. }
  unfold universe_with in Hin. unfold usize.
  apply in_app_or in Hin as [Hin | Hin]; [pose proof (dsize_in B f v Hin Hv); lia |].
  apply in_app_or in Hin as [Hin | Hin]; [pose proof (HG f v Hin Hv); lia |].
  apply in_flat_map in Hin as [r [_ Hin]]. apply in_map_iff in Hin as [vs [<- Hvs]].
  pose proof (tuples_sound _ _ _ Hvs v Hv) as Hvv.
  apply in_app_or in Hvv as [Hvv | Hvv].
  - apply in_flat_map in Hvv as [g [Hg' Hw]]. pose proof (dsize_in B g v Hg' Hw). lia.
  - apply in_app_or in Hvv as [Hvv | Hvv].
    + apply in_flat_map in Hvv as [g [Hg' Hw]]. pose proof (HG g v Hg' Hw). lia.
    + pose proof (vmax_in _ _ Hvv). lia.
Qed.

Lemma universe_width : forall rs B f, In f (universe_with (gens rs B) rs B) ->
  length (snd f) <= Nat.max (amax B) (hmax rs).
Proof.
  intros rs B f Hin. unfold universe_with in Hin.
  apply in_app_or in Hin as [Hin | Hin]; [pose proof (amax_in B f Hin); lia |].
  apply in_app_or in Hin as [Hin | Hin]; [pose proof (amax_in _ f Hin); pose proof (gens_amax rs B); lia |].
  apply in_flat_map in Hin as [r [Hr Hin]]. apply filter_In in Hr as [Hr _].
  apply in_map_iff in Hin as [vs [<- Hvs]]. simpl.
  pose proof (hmax_in rs r Hr) as Hh. unfold harity in Hh. rewrite (tuples_len _ _ _ Hvs). lia.
Qed.

Lemma gens_head : forall rs B f, In f (gens rs B) -> exists r, In r rs /\ fst f = head r.
Proof.
  intros rs B f Hf. unfold gens in Hf. apply in_flat_map in Hf as [r [Hr Hf]].
  apply filter_In in Hr as [Hr _]. exists r. split; [exact Hr | eapply gcover_head; eauto].
Qed.

Lemma universe_name : forall rs B f, In f (universe_with (gens rs B) rs B) ->
  String.length (fst f) <= Nat.max (nmax B) (hname rs).
Proof.
  intros rs B [fr fvs] Hin. cbn [fst]. unfold universe_with in Hin.
  apply in_app_or in Hin as [Hin | Hin]; [pose proof (nmax_in B _ Hin); simpl in *; lia |].
  apply in_app_or in Hin as [Hin | Hin].
  - destruct (gens_head rs B _ Hin) as [r [Hr Eh]]. simpl in Eh. rewrite Eh.
    pose proof (hname_in rs r Hr). lia.
  - apply in_flat_map in Hin as [r [Hr Hin]]. apply filter_In in Hr as [Hr _].
    apply in_map_iff in Hin as [vs [Ev _]]. injection Ev as Er _. rewrite <- Er.
    pose proof (hname_in rs r Hr). lia.
Qed.

(** ** A stratum *)

Lemma le_mul_l : forall k R, 1 <= k -> R <= k * R.
Proof. intros k R H. rewrite <- (Nat.mul_1_l R) at 1. apply Nat.mul_le_mono_r. exact H. Qed.

Fixpoint sat_b (fuel : nat) (ro : bool) (rs : list rule) (d : db) (b : nat) : res (option db) :=
  match fuel with
  | O => ROk None b
  | S n =>
      rbind (round_b rs d b) (fun dc b =>
        if negb ro then ROk (Some (fst dc)) b
        else if snd dc then sat_b n ro rs (fst dc) b else ROk (Some d) b)
  end.

Lemma sat_b_le : forall D rs B cs H fuel d,
  rules_ok D rs -> gen_isolated rs -> rules_cost rs = Some cs -> gsize rs = Some H ->
  StronglySorted flt d -> sub (in_db B) (in_db d) -> framed rs (in_db B) (in_db d) ->
  incl d (universe_with (gens rs B) rs B) ->
  let U := ucount rs (length B) (amax B) in
  let Su := usize rs H (dsize B) (length B) in
  let R := round_cost rs cs (Nat.max (nmax B) (hname rs)) (Nat.max (amax B) (hmax rs)) Su U in
  costs_le (sat_b fuel (reads_own rs) rs d) (Some (saturate_ref fuel rs d)) ((S U - length d) * R).
Proof.
  intros D rs B cs H fuel. induction fuel as [|fuel IH]; intros d Hok Hiso Hc Hg Hs HBd HFd Hinc U Su R.
  - cbn [sat_b saturate_ref]. eapply le_weaken; [bstep | apply Nat.le_0_l].
  - cbn [sat_b saturate_ref].
    assert (LU : length d <= U).
    { eapply Nat.le_trans; [apply NoDup_incl_length; [apply sorted_nodup; exact Hs | exact Hinc] |].
      apply universe_with_length. }
    assert (Hround : costs_le (round_b rs d) (Some (apply_all d rs d)) R).
    { apply round_b_le; [exact Hc | exact Hs | | exact LU | | | | | ].
      - apply dsize_le. intros f v Hf Hv. eapply universe_vsize; [exact Hg | apply le_n | apply le_n | apply Hinc; exact Hf | exact Hv].
      - apply nmax_le. intros f Hf. apply universe_name. apply Hinc. exact Hf.
      - apply amax_le. intros f Hf. apply universe_width. apply Hinc. exact Hf.
      - lia.
      - lia.
      - intros f v Hf Hv. apply rules_iff in Hf. apply in_flat_map in Hf as [r [Hr Hf]].
        eapply universe_vsize; [exact Hg | apply le_n | apply le_n | | exact Hv].
        eapply step_in_universe_with; eauto. apply gens_covers. }
    pose proof (step_framed rs B d HFd) as HFd'.
    destruct (apply_all_spec d rs d) as [Hall [_ [Hsort [_ Hgrow]]]].
    destruct (apply_all d rs d) as [d' ch] eqn:Ea. simpl in Hall, Hsort, Hgrow, HFd'.
    destruct (negb (reads_own rs)) eqn:Ero.
    + pose proof (le_mul_l (S U - length d) R ltac:(lia)).
      eapply le_weaken; [eapply rbind_some_le; [exact Hround | bstep] | lia].
    + destruct ch.
      * specialize (Hgrow eq_refl).
        assert (Hinc' : incl d' (universe_with (gens rs B) rs B)).
        { intros f Hf. apply Hall in Hf as [Hf | Hf]; auto.
          apply in_flat_map in Hf as [r [Hr Hf]]. eapply step_in_universe_with; eauto. apply gens_covers. }
        assert (HBd' : sub (in_db B) (in_db d')) by (intros f Hf; apply Hall; left; apply HBd; exact Hf).
        pose proof (IH d' Hok Hiso Hc Hg (Hsort Hs) HBd' HFd' Hinc') as Hr.
        fold U Su R in Hr.
        assert (LU' : length d' <= U).
        { eapply Nat.le_trans; [apply NoDup_incl_length; [apply sorted_nodup; apply Hsort; exact Hs | exact Hinc'] |].
          apply universe_with_length. }
        eapply le_weaken; [eapply rbind_some_le; [exact Hround | exact Hr] |].
        assert ((S U - length d') * R + R <= (S U - length d) * R).
        { replace ((S U - length d) * R) with ((S U - length d') * R + (length d' - length d) * R)
            by (rewrite <- Nat.mul_add_distr_r; f_equal; lia).
          apply Nat.add_le_mono_l. rewrite <- (Nat.mul_1_l R) at 1. apply Nat.mul_le_mono_r. lia. }
        lia.
      * pose proof (le_mul_l (S U - length d) R ltac:(lia)).
        eapply le_weaken; [eapply rbind_some_le; [exact Hround | bstep] | lia].
Qed.

(** ** All strata *)

(** Deciding whether a stratum reads its own relations: every literal of
    every rule against every head. *)
Definition ro_cost (rs : list rule) : nat :=
  1 + list_sum (map (fun r => length (body r)) rs) * (1 + length rs * (1 + hname rs)).

Fixpoint strata_b (fuel : nat) (ss : list (list rule)) (d : db) (b : nat) : res (option db) :=
  match ss with
  | [] => ROk (Some d) b
  | s :: ss' =>
      spend (ro_cost s) b (fun b =>
      rbind (sat_b fuel (reads_own s) s d b) (fun o b =>
        match o with Some d' => strata_b fuel ss' d' b | None => ROk None b end))
  end.

Lemma rsum_mono : forall cs sz sz' n n', sz <= sz' -> n <= n' -> rsum (sg2 sz n) cs <= rsum (sg2 sz' n') cs.
Proof.
  intros cs sz sz' n n' Hs Hn. unfold rsum. apply list_sum_map_le. intros c _. apply beval_mono.
  intro i. unfold sg2. destruct (Nat.eqb i 0); lia.
Qed.

Lemma ncount_mono : forall rs n n', n <= n' -> ncount rs n <= ncount rs n'.
Proof. intros rs n n' H. unfold ncount. apply list_sum_map_le. intros r _. apply Nat.pow_le_mono_l. exact H. Qed.

Lemma fbound_mono : forall L L' A A' sz sz', L <= L' -> A <= A' -> sz <= sz' -> fbound L A sz <= fbound L' A' sz'.
Proof. intros. unfold fbound. assert (A * (1 + sz) <= A' * (1 + sz')) by (apply Nat.mul_le_mono; lia). lia. Qed.

Lemma round_cost_mono : forall rs cs L L' A A' sz sz' N N',
  L <= L' -> A <= A' -> sz <= sz' -> N <= N' -> round_cost rs cs L A sz N <= round_cost rs cs L' A' sz' N'.
Proof.
  intros. unfold round_cost.
  pose proof (rsum_mono cs sz sz' N N' H1 H2). pose proof (ncount_mono rs N N' H2).
  pose proof (fbound_mono L L' A A' sz sz' H H0 H1).
  assert ((ncount rs N + N) * (1 + fbound L A sz) <= (ncount rs N' + N') * (1 + fbound L' A' sz'))
    by (apply Nat.mul_le_mono; lia).
  assert (ncount rs N * (1 + (ncount rs N + N) * (1 + fbound L A sz)) <=
          ncount rs N' * (1 + (ncount rs N' + N') * (1 + fbound L' A' sz'))) by (apply Nat.mul_le_mono; lia).
  lia.
Qed.

(** The cost of all strata, from the base's number, width, size and longest
    name. *)
Fixpoint scost (ss : list (list rule)) (n a sz L : nat) : option nat :=
  match ss with
  | [] => Some 0
  | s :: ss' =>
      match rules_cost s, gsize s with
      | Some cs, Some H =>
          let U := ucount s n a in
          let Su := usize s H sz n in
          let R := round_cost s cs (Nat.max L (hname s)) (Nat.max a (hmax s)) Su U in
          match scost ss' U (Nat.max a (hmax s)) Su (Nat.max L (hname s)) with
          | Some t => Some (ro_cost s + S U * R + t)
          | None => None
          end
      | _, _ => None
      end
  end.

Theorem strata_b_le : forall D ss fuel d n a sz L T,
  strata_term_ok D ss -> StronglySorted flt d ->
  length d <= n -> amax d <= a -> dsize d <= sz -> nmax d <= L ->
  scost ss n a sz L = Some T ->
  costs_le (strata_b fuel ss d) (Some (run_strata fuel ss d)) T.
Proof.
  intros D ss. induction ss as [|s ss IH]; intros fuel d n a sz L T Hok Hs Hn Ha Hsz HL Hc; simpl in Hc.
  - inversion Hc; subst. cbn [strata_b run_strata]. eapply le_weaken; [bstep | lia].
  - inversion Hok as [|s0 ss0 [Hrs [Hfz Hiso]] Hok']; subst.
    destruct (rules_cost s) as [cs|] eqn:Hcs; [| discriminate].
    destruct (gsize s) as [H|] eqn:Hg; [| discriminate].
    destruct (scost ss (ucount s n a) (Nat.max a (hmax s)) (usize s H sz n) (Nat.max L (hname s))) as [t|] eqn:Ht;
      [| discriminate].
    inversion Hc; subst T. clear Hc.
    cbn [strata_b run_strata]. rewrite saturate_eq.
    pose proof (sat_b_le D s d cs H fuel d Hrs Hiso Hcs Hg Hs ltac:(intros f Hf; exact Hf)
                  ltac:(intros f Hf; auto) ltac:(intros f Hf; unfold universe_with; apply in_or_app; auto)) as Hsat.
    cbv zeta in Hsat.
    set (U := ucount s n a). set (Su := usize s H sz n).
    set (R := round_cost s cs (Nat.max L (hname s)) (Nat.max a (hmax s)) Su U).
    assert (Cs : (S (ucount s (length d) (amax d)) - length d) *
                 round_cost s cs (Nat.max (nmax d) (hname s)) (Nat.max (amax d) (hmax s))
                   (usize s H (dsize d) (length d)) (ucount s (length d) (amax d)) <= S U * R).
    { apply Nat.mul_le_mono.
      - pose proof (ucount_mono s (length d) n (amax d) a Hn Ha). unfold U. lia.
      - unfold R. apply round_cost_mono; try lia.
        + apply usize_mono; lia.
        + apply ucount_mono; lia. }
    destruct (saturate_ref fuel s d) as [M|] eqn:Hsr.
    + destruct (saturate_ref_count D s d (gens s d) fuel M Hrs Hiso (gens_covers s d) Hs Hsr) as [Hin _].
      destruct (stratum_count D s d fuel M Hrs Hiso Hs Hsr) as [CM AM].
      pose proof (stratum_size D s d fuel M H (dsize d) (length d) Hrs Hiso Hs Hsr Hg (le_n _) (le_n _)) as SM.
      assert (Hs' : StronglySorted flt M) by (eapply saturate_ref_sorted; eauto).
      assert (NM : nmax M <= Nat.max L (hname s)).
      { apply nmax_le. intros [fr fvs] Hf. pose proof (universe_name s d (fr, fvs) (Hin _ Hf)). simpl in *. lia. }
      pose proof (IH fuel M U (Nat.max a (hmax s)) Su (Nat.max L (hname s)) t Hok' Hs'
                    ltac:(eapply Nat.le_trans; [exact CM | apply ucount_mono; lia])
                    ltac:(lia) ltac:(eapply Nat.le_trans; [exact SM | apply usize_mono; lia]) NM Ht) as Hr.
      eapply le_weaken; [bstep; eapply rbind_some_le; [exact Hsat | exact Hr] | unfold ro_cost in *; lia].
    + eapply le_weaken; [bstep; eapply rbind_some_le; [exact Hsat | bstep] | unfold ro_cost in *; lia].
Qed.

(** ** A tick *)

Definition dname (D : list reldecl) : nat := fold_right (fun dc m => Nat.max (String.length (rname dc)) m) 0 D.

(** Looking a fact's relation up among the declarations. *)
Definition role_cost (D : list reldecl) : nat := 1 + length D * (1 + dname D).

Definition outputs_b (D : list reldecl) (d : db) (b : nat) : res db :=
  fm_b (fun f b => spend (role_cost D) b (fun b => ROk (if has_role D Output f then [f] else []) b)) d b.

Lemma outputs_b_le : forall D d, costs_le (outputs_b D d) (Some (outputs D d)) (length d * (role_cost D + 1)).
Proof.
  intros D d. rewrite outputs_eq.
  replace (filter (has_role D Output) d) with (flat_map (fun f => if has_role D Output f then [f] else []) d).
  - apply fm_b_le.
    + intros f _. cbv beta. eapply le_weaken; [bstep; bstep | lia].
    + intros f _. destruct (has_role D Output f); simpl; lia.
  - induction d as [|f d IH]; [reflexivity |]. simpl. rewrite IH. destruct (has_role D Output f); reflexivity.
Qed.

Definition tick_b (fuel : nat) (p : prog) (st inp : db) (b : nat) : res (option (db * db)) :=
  rbind (ins_all_b inp st b) (fun base b =>
  rbind (strata_b fuel (strata p) base b) (fun o b =>
    match o with
    | None => ROk None b
    | Some d =>
        rbind (outputs_b (decls p) d b) (fun outs b =>
        rbind (rules_b (next_rules p) d b) (fun X b =>
        rbind (ins_all_b X [] b) (fun st' b => ROk (Some (st', outs)) b)))
    end)).

Fixpoint snames (ss : list (list rule)) (L : nat) : nat :=
  match ss with [] => L | s :: ss' => snames ss' (Nat.max L (hname s)) end.

Lemma snames_mono : forall ss L L', L <= L' -> snames ss L <= snames ss L'.
Proof. induction ss as [|s ss IH]; simpl; intros L L' H; [exact H | apply IH; lia]. Qed.

Lemma run_strata_names : forall D ss fuel B M, strata_term_ok D ss -> StronglySorted flt B ->
  run_strata fuel ss B = Some M -> nmax M <= snames ss (nmax B).
Proof.
  intros D ss. induction ss as [|s ss IH]; intros fuel B M Hok Hs Hr; simpl in Hr.
  - inversion Hr; subst. simpl. lia.
  - inversion Hok as [|s0 ss0 [Hrs [Hfz Hiso]] Hok']; subst.
    destruct (saturate fuel s B) as [M1|] eqn:Hsat; [| discriminate]. rewrite saturate_eq in Hsat.
    destruct (saturate_ref_count D s B (gens s B) fuel M1 Hrs Hiso (gens_covers s B) Hs Hsat) as [Hin _].
    assert (N1 : nmax M1 <= Nat.max (nmax B) (hname s)).
    { apply nmax_le. intros [fr fvs] Hf. pose proof (universe_name s B (fr, fvs) (Hin _ Hf)). simpl in *. lia. }
    assert (Hs1 : StronglySorted flt M1) by (eapply saturate_ref_sorted; eauto).
    pose proof (IH fuel M1 M Hok' Hs1 Hr) as H2.
    simpl. eapply Nat.le_trans; [exact H2 | apply snames_mono; exact N1].
Qed.

(** What a tick costs, from the number, width and size of its inputs and
    state and their longest relation name. *)
Definition tick_cost (p : prog) (N A S L : nat) : option nat :=
  match scost (strata p) N A S L, sbound (strata p) N A S, rules_cost (next_rules p), nsize (next_rules p) with
  | Some T, Some (n, a, s), Some cs, Some Hn =>
      let L' := snames (strata p) L in
      let X := ncount (next_rules p) n in
      Some (N * (1 + N * (1 + fbound L A S)) + T + n * (role_cost (decls p) + 1) +
            (rsum (sg2 s n) cs + ncount (next_rules p) n) +
            X * (1 + X * (1 + fbound (hname (next_rules p)) (hmax (next_rules p)) (beval (sg2 s n) Hn))))
  | _, _, _, _ => None
  end.

Lemma add_facts_ins_all : forall inp st, StronglySorted flt st -> add_facts inp st = ins_all inp st.
Proof.
  intros inp st Hs. apply sorted_uniq; [apply add_facts_sorted, Hs | apply ins_all_sorted, Hs |].
  intros f. rewrite ins_all_in. split.
  - intros Hf. apply in_add_facts in Hf. exact Hf.
  - intros [Hf | Hf]; [apply add_facts_in | apply add_facts_keep]; exact Hf.
Qed.

(** [tick_b] computes exactly [tick], at a cost no more than [tick_cost]. *)
Theorem tick_b_le : forall fuel p st inp N A S L W,
  wf_prog p = true -> StronglySorted flt st ->
  length inp + length st <= N -> amax inp <= A -> amax st <= A -> dsize inp <= S -> dsize st <= S ->
  nmax inp <= L -> nmax st <= L ->
  tick_cost p N A S L = Some W ->
  costs_le (tick_b fuel p st inp) (Some (tick fuel p st inp)) W.
Proof.
  intros fuel p st inp N A S L W Hwf Hst HN HA1 HA2 HS1 HS2 HL1 HL2 Hc.
  unfold tick_cost in Hc.
  destruct (scost (strata p) N A S L) as [T|] eqn:HT; [| discriminate].
  destruct (sbound (strata p) N A S) as [[[n a] s]|] eqn:Hsb; [| discriminate].
  destruct (rules_cost (next_rules p)) as [cs|] eqn:Hcs; [| discriminate].
  destruct (nsize (next_rules p)) as [Hn|] eqn:Hns; [| discriminate].
  inversion Hc; subst W. clear Hc.
  rewrite tick_eq. rewrite (add_facts_ins_all inp st Hst).
  set (base := ins_all inp st).
  assert (Sb : StronglySorted flt base) by (apply ins_all_sorted, Hst).
  assert (Lb : length base <= N) by (pose proof (ins_all_length inp st); unfold base; lia).
  assert (Ab : amax base <= A).
  { apply amax_le. intros f Hf. apply ins_all_in in Hf as [Hf | Hf]; [pose proof (amax_in _ _ Hf) | pose proof (amax_in _ _ Hf)]; lia. }
  assert (Zb : dsize base <= S).
  { apply dsize_le. intros f v Hf Hv. apply ins_all_in in Hf as [Hf | Hf];
      [pose proof (dsize_in _ _ _ Hf Hv) | pose proof (dsize_in _ _ _ Hf Hv)]; lia. }
  assert (Nb : nmax base <= L).
  { apply nmax_le. intros [fr fvs] Hf. apply ins_all_in in Hf as [Hf | Hf];
      [pose proof (nmax_in _ _ Hf) | pose proof (nmax_in _ _ Hf)]; simpl in *; lia. }
  (* the inputs *)
  assert (Hi : costs_le (ins_all_b inp st) (Some base) (N * (1 + N * (1 + fbound L A S)))).
  { eapply le_weaken; [apply (ins_all_b_le inp st N (fbound L A S) HN) |].
    - intros [fr fvs] Hf. apply fsize_le; simpl.
      + pose proof (nmax_in _ _ Hf). simpl in *. lia.
      + pose proof (amax_in _ _ Hf). simpl in *. lia.
      + intros v Hv. pose proof (dsize_in _ _ v Hf Hv). lia.
    - apply Nat.mul_le_mono_r. lia. }
  (* the strata *)
  pose proof (strata_b_le _ _ fuel base N A S L T (wf_strata_term_ok p Hwf) Sb Lb Ab Zb Nb HT) as Hs.
  unfold tick_b.
  destruct (run_strata fuel (strata p) base) as [M|] eqn:Hr.
  - destruct (run_strata_size _ _ _ _ _ _ _ _ _ _ _ (wf_strata_term_ok p Hwf) Sb Lb Ab Zb Hsb Hr) as [CM [AM SM]].
    pose proof (run_strata_names _ _ _ _ _ (wf_strata_term_ok p Hwf) Sb Hr) as NM.
    pose proof (outputs_b_le (decls p) M) as Ho.
    pose proof (rules_b_le (next_rules p) cs M (sg2 s n) Hcs SM CM) as Hx.
    set (X := flat_map (gcover M) (next_rules p)).
    assert (LX : length X <= ncount (next_rules p) n).
    { unfold X, ncount. rewrite length_flat_map. apply list_sum_map_le. intros r _.
      eapply Nat.le_trans; [apply gcover_length | apply Nat.pow_le_mono_l; exact CM]. }
    assert (FX : forall f, In f X -> fsize f <= fbound (hname (next_rules p)) (hmax (next_rules p)) (beval (sg2 s n) Hn)).
    { intros [fr fvs] Hf. unfold X in Hf. apply in_flat_map in Hf as [r [Hr' Hf]].
      apply fsize_le; simpl.
      - pose proof (gcover_head _ _ _ Hf) as Eh. simpl in Eh. rewrite Eh. apply hname_in. exact Hr'.
      - pose proof (hmax_in _ r Hr') as Hh. unfold harity in Hh.
        unfold gcover in Hf. destruct (ragg r) as [e|].
        + unfold gagg in Hf. apply in_map_iff in Hf as [k [Ek Hk]]. injection Ek as _ Efv. rewrite <- Efv.
          unfold gkeys in Hk. apply in_flat_map in Hk as [E [_ Hk]].
          destruct (eval_exprs E (head_args r)) as [k'|] eqn:He, (eval E e); try contradiction.
          destruct Hk as [<- | []]. apply eval_exprs_length in He. rewrite length_app. simpl. lia.
        + unfold gplain in Hf. apply in_flat_map in Hf as [E [_ Hf]].
          destruct (eval_exprs E (head_args r)) as [vs|] eqn:He; [| contradiction].
          destruct Hf as [Hf | []]. injection Hf as _ Efv. rewrite <- Efv. apply eval_exprs_length in He. lia.
      - intros v Hv. destruct (nsize_sound _ _ _ Hns Hr') as [hr [Ehr Bhr]].
        eapply Nat.le_trans; [| apply Bhr].
        eapply (rule_hsize_sound r hr M (sg2 s n) Ehr); [unfold sg2; simpl; exact SM | unfold sg2; simpl; exact CM | exact Hf | exact Hv]. }
    pose proof (ins_all_b_le X [] (length X) _ ltac:(simpl; lia) FX) as Hn'.
    rewrite (ins_all_apply_all X M (next_rules p) [] (SSorted_nil _) (rules_iff (next_rules p) M)).
    simpl.
    eapply le_weaken; [eapply rbind_some_le; [exact Hi |]; eapply rbind_some_le; [exact Hs |];
                       eapply rbind_some_le; [exact Ho |]; eapply rbind_some_le; [exact Hx |];
                       eapply rbind_some_le; [exact Hn' | bstep] |].
    assert (length M * (role_cost (decls p) + 1) <= n * (role_cost (decls p) + 1)) by (apply Nat.mul_le_mono_r; exact CM).
    assert (length X * (1 + length X * (1 + fbound (hname (next_rules p)) (hmax (next_rules p)) (beval (sg2 s n) Hn))) <=
            ncount (next_rules p) n * (1 + ncount (next_rules p) n *
              (1 + fbound (hname (next_rules p)) (hmax (next_rules p)) (beval (sg2 s n) Hn))))
      by (apply Nat.mul_le_mono; [exact LX | apply Nat.add_le_mono_l; apply Nat.mul_le_mono_r; exact LX]).
    change (sg2 s n 1) with n. unfold role_cost in *. lia.
  - eapply le_weaken; [eapply rbind_some_le; [exact Hi |]; eapply rbind_some_le; [exact Hs | bstep] | lia].
Qed.
