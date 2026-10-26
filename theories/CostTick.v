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
Set Default Timeout 120.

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
