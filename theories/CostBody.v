(** * CostBody: a rule body's solutions, paid for step by step.

    [eval_body_b] computes exactly [Rules.eval_body] ([eval_body_b_le]),
    paying for every fact it looks at, every pattern it matches, every
    expression it evaluates and every solution it collects. Its cost is
    bounded statically ([lits_cost]): a bound over the size of the
    database's largest value (symbol 0) and its number of facts (symbol 1). *)

From Stdlib Require Import ZArith String List Bool Arith Lia Sorting.Sorted.
From OC Require Import Types Order Expr Rules Safety Termination Counts Cost Bound TickBound CostEval.
Import ListNotations.

(** ** Lists *)

Fixpoint fm_b {A B} (g : A -> nat -> res (list B)) (l : list A) (b : nat) : res (list B) :=
  match l with
  | [] => ROk [] b
  | a :: l' =>
      rbind (g a b) (fun xs b => rbind (fm_b g l' b) (fun ys b => spend (length xs) b (fun b => ROk (xs ++ ys) b)))
  end.

Lemma fm_b_le : forall A B (g : A -> nat -> res (list B)) (G : A -> list B) l K L,
  (forall a, In a l -> costs_le (g a) (Some (G a)) K) -> (forall a, In a l -> length (G a) <= L) ->
  costs_le (fm_b g l) (Some (flat_map G l)) (length l * (K + L)).
Proof.
  induction l as [|a l IH]; intros K L Hg HL; cbn [fm_b flat_map].
  - eapply le_weaken; [bstep | simpl; lia].
  - pose proof (Hg a (or_introl eq_refl)) as H1. pose proof (HL a (or_introl eq_refl)) as L1.
    specialize (IH K L (fun b Hb => Hg b (or_intror Hb)) (fun b Hb => HL b (or_intror Hb))).
    eapply le_weaken; [eapply rbind_some_le; [exact H1 |]; eapply rbind_some_le; [exact IH |]; bstep; bstep |].
    simpl. lia.
Qed.

Fixpoint ex_b {A} (p : A -> nat -> res bool) (l : list A) (b : nat) : res bool :=
  match l with
  | [] => ROk false b
  | a :: l' => rbind (p a b) (fun t b => if t then ROk true b else ex_b p l' b)
  end.

Lemma ex_b_le : forall A (p : A -> nat -> res bool) (P : A -> bool) l K,
  (forall a, In a l -> costs_le (p a) (Some (P a)) K) ->
  costs_le (ex_b p l) (Some (existsb P l)) (length l * K).
Proof.
  induction l as [|a l IH]; intros K Hp; cbn [ex_b existsb].
  - eapply le_weaken; [bstep | lia].
  - pose proof (Hp a (or_introl eq_refl)) as H1.
    specialize (IH K (fun b Hb => Hp b (or_intror Hb))).
    destruct (P a).
    + eapply le_weaken; [eapply rbind_some_le; [exact H1 | bstep] | simpl; lia].
    + eapply le_weaken; [eapply rbind_some_le; [exact H1 | exact IH] | simpl; lia].
Qed.

(** ** Patterns *)

Fixpoint lookup_b (E : env) (x : string) (b : nat) : res (option value) :=
  spend (1 + String.length x) b (fun b =>
  match E with
  | [] => ROk None b
  | (y, v) :: E' => if String.eqb x y then ROk (Some v) b else lookup_b E' x b
  end).

Lemma lookup_b_le : forall E x, costs_le (lookup_b E x) (Some (lookup E x)) ((1 + length E) * (1 + String.length x)).
Proof.
  induction E as [|[y v] E IH]; intros x; cbn [lookup_b lookup].
  - eapply le_weaken; [bstep; bstep | simpl; lia].
  - destruct (String.eqb x y).
    + eapply le_weaken; [bstep; bstep | simpl; lia].
    + eapply le_weaken; [bstep; exact (IH x) | simpl; lia].
Qed.

Fixpoint mp_b (E : env) (ps : list pat) (vs : list value) (b : nat) : res (option env) :=
  spend 1 b (fun b =>
  match ps, vs with
  | [], [] => ROk (Some E) b
  | p :: ps', v :: vs' =>
      match p with
      | PWild => mp_b E ps' vs' b
      | PConst c => rbind (veq_b v c b) (fun t b => if t then mp_b E ps' vs' b else ROk None b)
      | PVar x =>
          rbind (lookup_b E x b) (fun o b =>
            match o with
            | Some v' => rbind (veq_b v v' b) (fun t b => if t then mp_b E ps' vs' b else ROk None b)
            | None => mp_b ((x, v) :: E) ps' vs' b
            end)
      end
  | _, _ => ROk None b
  end).

Fixpoint plen (ps : list pat) : nat :=
  match ps with [] => 0 | PVar x :: ps' => Nat.max (String.length x) (plen ps') | _ :: ps' => plen ps' end.

Lemma value_eqb_sym : forall a b, value_eqb a b = value_eqb b a.
Proof.
  intros a b. destruct (value_eqb a b) eqn:E1, (value_eqb b a) eqn:E2; auto.
  - apply value_eqb_eq in E1. subst. rewrite value_eqb_refl in E2. discriminate.
  - apply value_eqb_eq in E2. subst. rewrite value_eqb_refl in E1. discriminate.
Qed.

Definition mp_bound (k : nat) (ps : list pat) (sz : nat) : nat :=
  1 + length ps * (2 + (1 + k + length ps) * (1 + plen ps) + sz).

Lemma mp_b_le : forall ps E vs sz, (forall v, In v vs -> vsize v <= sz) ->
  costs_le (mp_b E ps vs) (Some (match_pats E ps vs)) (mp_bound (length E) ps sz).
Proof.
  unfold mp_bound.
  induction ps as [|p ps IH]; intros E vs sz Hv; destruct vs as [|w vs]; cbn [mp_b match_pats];
    try (eapply le_weaken; [bstep; bstep | simpl; lia]; fail).
  pose proof (Hv w (or_introl eq_refl)) as Hw.
  assert (Hvs : forall v, In v vs -> vsize v <= sz) by (intros v Hv'; apply Hv; right; exact Hv').
  destruct p as [x | | c]; cbn [plen length] in *.
  - pose proof (lookup_b_le E x) as Hl.
    destruct (lookup E x) as [v'|] eqn:Ex.
    + pose proof (veq_b_le w v') as Hq. rewrite value_eqb_sym in Hq.
      destruct (value_eqb v' w).
      * specialize (IH E vs sz Hvs).
        eapply le_weaken; [bstep; eapply rbind_some_le; [exact Hl |]; eapply rbind_some_le; [exact Hq | exact IH] |].
        assert ((1 + length E) * (1 + String.length x) <= (1 + length E + S (length ps)) * (1 + Nat.max (String.length x) (plen ps)))
          by (apply Nat.mul_le_mono; lia).
        assert ((1 + length E + length ps) * (1 + plen ps) <= (1 + length E + S (length ps)) * (1 + Nat.max (String.length x) (plen ps)))
          by (apply Nat.mul_le_mono; lia).
        nia.
      * eapply le_weaken; [bstep; eapply rbind_some_le; [exact Hl |]; eapply rbind_some_le; [exact Hq | bstep] |].
        assert ((1 + length E) * (1 + String.length x) <= (1 + length E + S (length ps)) * (1 + Nat.max (String.length x) (plen ps)))
          by (apply Nat.mul_le_mono; lia).
        nia.
    + specialize (IH ((x, w) :: E) vs sz Hvs). cbn [length] in IH.
      eapply le_weaken; [bstep; eapply rbind_some_le; [exact Hl | exact IH] |].
      assert ((1 + length E) * (1 + String.length x) <= (1 + length E + S (length ps)) * (1 + Nat.max (String.length x) (plen ps)))
        by (apply Nat.mul_le_mono; lia).
      assert ((1 + S (length E) + length ps) * (1 + plen ps) <= (1 + length E + S (length ps)) * (1 + Nat.max (String.length x) (plen ps)))
        by (apply Nat.mul_le_mono; lia).
      nia.
  - specialize (IH E vs sz Hvs).
    eapply le_weaken; [bstep; exact IH |].
    assert ((1 + length E + length ps) * (1 + plen ps) <= (1 + length E + S (length ps)) * (1 + plen ps))
      by (apply Nat.mul_le_mono; lia).
    nia.
  - pose proof (veq_b_le w c) as Hq. rewrite value_eqb_sym in Hq.
    destruct (value_eqb c w).
    + specialize (IH E vs sz Hvs).
      eapply le_weaken; [bstep; eapply rbind_some_le; [exact Hq | exact IH] |].
      assert ((1 + length E + length ps) * (1 + plen ps) <= (1 + length E + S (length ps)) * (1 + plen ps))
        by (apply Nat.mul_le_mono; lia).
      nia.
    + eapply le_weaken; [bstep; eapply rbind_some_le; [exact Hq | bstep] |]. nia.
Qed.

(** ** Bodies *)

(** An expression's value, if it has one. *)
Definition eopt_b (E : env) (e : expr) (b : nat) : res (option value) :=
  match eval_b E e b with
  | ROk v b' => ROk (Some v) b'
  | RStuck b' => ROk None b'
  | ROver => ROver
  end.

Lemma eopt_b_le : forall E e C, costs_le (eval_b E e) (eval E e) C -> costs_le (eopt_b E e) (Some (eval E e)) C.
Proof.
  intros E e C [c [Hc Hle]]. exists c. split; [| exact Hle].
  intro b. unfold eopt_b. rewrite Hc. unfold run.
  destruct (Nat.leb c b); [destruct (eval E e); reflexivity | reflexivity].
Qed.

Fixpoint eval_body_b (d : db) (ls : list literal) (E : env) (b : nat) : res (list env) :=
  match ls with
  | [] => spend 1 b (fun b => ROk [E] b)
  | LPos r ps :: ls' =>
      fm_b (fun f b =>
              spend (1 + String.length r) b (fun b =>
                if String.eqb (fst f) r then
                  rbind (mp_b E ps (snd f) b) (fun o b =>
                    match o with Some E' => eval_body_b d ls' E' b | None => ROk [] b end)
                else ROk [] b)) d b
  | LNeg r ps :: ls' =>
      rbind (ex_b (fun f b =>
                     spend (1 + String.length r) b (fun b =>
                       if String.eqb (fst f) r then
                         rbind (mp_b E ps (snd f) b) (fun o b => ROk match o with Some _ => true | None => false end b)
                       else ROk false b)) d b)
            (fun t b => if t then ROk [] b else eval_body_b d ls' E b)
  | LBind x e :: ls' =>
      rbind (eopt_b E e b) (fun o b =>
        match o with Some v => eval_body_b d ls' ((x, v) :: E) b | None => ROk [] b end)
  | LGuard e :: ls' =>
      rbind (eopt_b E e b) (fun o b =>
        match o with Some (VBool true) => eval_body_b d ls' E b | _ => ROk [] b end)
  end.

(** What matching a pattern list against a fact of at most [Sz]-sized
    values costs, with an environment of at most [k] variables, as a bound
    over symbol 0 ([Sz]). *)
Definition mp_cost (k : nat) (ps : list pat) : bexp :=
  BAdd (BC (1 + length ps * (2 + (1 + k + length ps) * (1 + plen ps)))) (BMul (BC (length ps)) (BV 0)).

Lemma mp_cost_eval : forall sg k ps, beval sg (mp_cost k ps) = mp_bound k ps (sg 0).
Proof. intros. unfold mp_cost, mp_bound. simpl. lia. Qed.

Fixpoint lits_cost (n : nat) (G : list (string * shape)) (ls : list literal) : option bexp :=
  match ls with
  | [] => Some (BC 1)
  | LPos r ps :: ls' =>
      match lits_cost n (map (fun x => (x, SL (BV 0))) (pat_vars ps) ++ G) ls' with
      | Some c => Some (BMul (BV 1) (BAdd (BC (1 + String.length r))
                                          (BAdd (mp_cost (length G) ps) (BAdd c (bpow (BV 1) (npos ls'))))))
      | None => None
      end
  | LNeg r ps :: ls' =>
      match lits_cost n G ls' with
      | Some c => Some (BAdd (BMul (BV 1) (BAdd (BC (1 + String.length r)) (mp_cost (length G) ps))) c)
      | None => None
      end
  | LBind x e :: ls' =>
      match ebound n G e with
      | Some (s, ce) => match lits_cost n ((x, s) :: G) ls' with Some c => Some (BAdd ce c) | None => None end
      | None => None
      end
  | LGuard e :: ls' =>
      match ebound n G e, lits_cost n G ls' with
      | Some (_, ce), Some c => Some (BAdd ce c)
      | _, _ => None
      end
  end.

Lemma match_pats_length : forall ps vs E E1, match_pats E ps vs = Some E1 ->
  length E1 <= length E + length (pat_vars ps).
Proof.
  induction ps as [|p ps IH]; intros vs E E1 Hm; destruct vs as [|w vs]; simpl in Hm; try discriminate.
  - inversion Hm; subst. simpl. lia.
  - destruct p as [y| |c]; simpl.
    + destruct (lookup E y).
      * destruct (value_eqb v w); [| discriminate]. specialize (IH _ _ _ Hm). lia.
      * specialize (IH _ _ _ Hm). simpl in IH. lia.
    + apply (IH _ _ _ Hm).
    + destruct (value_eqb c w); [| discriminate]. apply (IH _ _ _ Hm).
Qed.

Lemma pat_vars_length : forall ps, length (pat_vars ps) <= length ps.
Proof. induction ps as [|p ps IH]; simpl; [lia |]. destruct p; simpl; lia. Qed.

(** [eval_body_b] computes [eval_body] at a cost no more than [lits_cost]. *)
Theorem eval_body_b_le : forall ls n G c d E sg,
  lits_cost n G ls = Some c -> 1 <= n -> gfresh n G -> envb G E sg -> length E <= length G ->
  dsize d <= sg 0 -> length d <= sg 1 ->
  costs_le (eval_body_b d ls E) (Some (eval_body d ls E)) (beval sg c).
Proof.
  induction ls as [|l ls IH]; intros n G c d E sg Hc Hn HG HE HL Hd Hl; simpl in Hc.
  - inversion Hc; subst. cbn [eval_body_b eval_body]. eapply le_weaken; [bstep; bstep | simpl; lia].
  - destruct l as [r ps | r ps | x e | e]; cbn [eval_body_b eval_body].
    + (* positive literal *)
      set (G' := map (fun x => (x, SL (BV 0))) (pat_vars ps) ++ G) in *.
      destruct (lits_cost n G' ls) as [c'|] eqn:Hc'; [| discriminate]. inversion Hc; subst c. clear Hc.
      assert (HG' : gfresh n G').
      { intros y p Hy. apply in_app_or in Hy as [Hy | Hy].
        - apply in_map_iff in Hy as [z [Ez _]]. inversion Ez; subst. simpl. apply Nat.ltb_lt. lia.
        - eapply HG; eauto. }
      set (K := 1 + String.length r + mp_bound (length G) ps (sg 0) + beval sg c').
      set (Lm := sg 1 ^ npos ls).
      eapply le_weaken; [apply (fm_b_le _ _ _ _ d K Lm) |].
      * intros f Hf. unfold K. cbv beta.
        match goal with |- context [if ?cnd then _ else _] => destruct cnd eqn:Er end.
        -- pose proof (mp_b_le ps E (@snd string (list value) f) (sg 0)
                         (fun v Hv => Nat.le_trans _ _ _ (dsize_in d f v Hf Hv) Hd)) as Hm.
           assert (Hmb : mp_bound (length E) ps (sg 0) <= mp_bound (length G) ps (sg 0)).
           { unfold mp_bound. apply Nat.add_le_mono_l. apply Nat.mul_le_mono_l.
             apply Nat.add_le_mono_r. apply Nat.add_le_mono_l. apply Nat.mul_le_mono_r. lia. }
           destruct (match_pats E ps (@snd string (list value) f)) as [E1|] eqn:Em.
           ++ assert (HE1 : envb G' E1 sg).
              { intros y p Hy. unfold G' in Hy. rewrite lookup_app, lookup_const in Hy.
                destruct (existsb (String.eqb y) (pat_vars ps)) eqn:Ey.
                - inversion Hy; subst. destruct (match_pats_vars _ _ _ _ Em y Ey) as [v [Hv Hvs]].
                  exists v. split; [exact Hv |]. simpl. eapply Nat.le_trans; [| exact Hd]. eapply dsize_in; eauto.
                - destruct (HE y p Hy) as [v [Hv Hfv]]. exists v. split; [| exact Hfv]. eapply match_pats_ext; eauto. }
              assert (HL1 : length E1 <= length G').
              { pose proof (match_pats_length _ _ _ _ Em). unfold G'. rewrite length_app, length_map. lia. }
              pose proof (IH n G' c' d E1 sg Hc' Hn HG' HE1 HL1 Hd Hl) as Hr.
              eapply le_weaken; [bstep; eapply rbind_some_le; [exact Hm | exact Hr] | lia].
           ++ eapply le_weaken; [bstep; eapply rbind_some_le; [exact Hm | bstep] | lia].
        -- eapply le_weaken; [bstep; bstep | lia].
      * intros f _. cbv beta. destruct (String.eqb (@fst string (list value) f) r); [| simpl; lia].
        destruct (match_pats E ps (@snd string (list value) f)); [| simpl; lia].
        eapply Nat.le_trans; [apply eval_body_length | apply Nat.pow_le_mono_l; exact Hl].
      * cbn [beval]. rewrite bpow_eval. rewrite mp_cost_eval. fold Lm.
        assert (length d * (K + Lm) <= sg 1 * (K + Lm)) by (apply Nat.mul_le_mono_r; exact Hl).
        unfold K in *. cbn [beval] in *. lia.
    + (* negated literal *)
      destruct (lits_cost n G ls) as [c'|] eqn:Hc'; [| discriminate]. inversion Hc; subst c. clear Hc.
      set (K := 1 + String.length r + mp_bound (length G) ps (sg 0)).
      assert (Hx : costs_le
        (ex_b (fun f b => spend (1 + String.length r) b (fun b =>
                 if String.eqb (fst f) r then
                   rbind (mp_b E ps (snd f) b) (fun o b => ROk match o with Some _ => true | None => false end b)
                 else ROk false b)) d)
        (Some (existsb (matches E r ps) d)) (length d * K)).
      { apply ex_b_le. intros [fr fvs] Hf. cbv beta. unfold matches. cbn [fst snd].
        destruct (String.eqb fr r) eqn:Er; simpl andb.
        - pose proof (mp_b_le ps E fvs (sg 0)
                         (fun v Hv => Nat.le_trans _ _ _ (dsize_in d (fr, fvs) v Hf Hv) Hd)) as Hm.
          assert (Hmb : mp_bound (length E) ps (sg 0) <= mp_bound (length G) ps (sg 0)).
          { unfold mp_bound. apply Nat.add_le_mono_l. apply Nat.mul_le_mono_l.
            apply Nat.add_le_mono_r. apply Nat.add_le_mono_l. apply Nat.mul_le_mono_r. lia. }
          destruct (match_pats E ps fvs) as [E1|] eqn:Em;
            (eapply le_weaken; [bstep; eapply rbind_some_le; [exact Hm | bstep] | unfold K; lia]).
        - eapply le_weaken; [bstep; bstep | unfold K; lia]. }
      pose proof (IH n G c' d E sg Hc' Hn HG HE HL Hd Hl) as Hr.
      destruct (existsb (matches E r ps) d).
      * eapply le_weaken; [eapply rbind_some_le; [exact Hx | bstep] |].
        cbn [beval]. rewrite mp_cost_eval.
        assert (length d * K <= sg 1 * K) by (apply Nat.mul_le_mono_r; exact Hl). unfold K in *. lia.
      * eapply le_weaken; [eapply rbind_some_le; [exact Hx | exact Hr] |].
        cbn [beval]. rewrite mp_cost_eval.
        assert (length d * K <= sg 1 * K) by (apply Nat.mul_le_mono_r; exact Hl). unfold K in *. lia.
    + (* binding *)
      destruct (ebound n G e) as [[s ce]|] eqn:He; [| discriminate].
      destruct (lits_cost n ((x, s) :: G) ls) as [c'|] eqn:Hc'; [| discriminate].
      inversion Hc; subst c. clear Hc.
      destruct (ebound_sound e n G s ce He HG E sg HE) as [Ce Se].
      pose proof (eopt_b_le E e _ Ce) as Co.
      destruct (eval E e) as [v|] eqn:Ev.
      * assert (HG' : gfresh n ((x, s) :: G)) by (apply gfresh_cons; [exact HG | eapply ebound_fresh; eauto]).
        pose proof (IH n ((x, s) :: G) c' d ((x, v) :: E) sg Hc' Hn HG'
                      (envb_cons _ _ _ _ _ _ HE (Se v eq_refl)) ltac:(simpl; lia) Hd Hl) as Hr.
        eapply le_weaken; [eapply rbind_some_le; [exact Co | exact Hr] | cbn [beval]; lia].
      * eapply le_weaken; [eapply rbind_some_le; [exact Co | bstep] | cbn [beval]; lia].
    + (* guard *)
      destruct (ebound n G e) as [[s ce]|] eqn:He; [| discriminate].
      destruct (lits_cost n G ls) as [c'|] eqn:Hc'; [| discriminate].
      inversion Hc; subst c. clear Hc.
      destruct (ebound_sound e n G s ce He HG E sg HE) as [Ce _].
      pose proof (eopt_b_le E e _ Ce) as Co.
      pose proof (IH n G c' d E sg Hc' Hn HG HE HL Hd Hl) as Hr.
      destruct (eval E e) as [[| [|] | | | | | | |]|] eqn:Ev;
        try (eapply le_weaken; [eapply rbind_some_le; [exact Co | bstep] | cbn [beval]; lia]; fail).
      eapply le_weaken; [eapply rbind_some_le; [exact Co | exact Hr] | cbn [beval]; lia].
Qed.
