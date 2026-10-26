(** * CostPlan: what running a compiled rule body costs

    [rexec_c] is the cost of [Plan.rexec], the join that runs a rule's
    compiled body over a relation map: for each atom, finding its candidate
    facts (through the relation's first-key index when it has one) and
    matching each; for each other step, evaluating its expression.

    [lbound] bounds it from the rule's body, given bounds on the map: each
    relation [r] has at most [ct r] facts, of values of size at most [sz r]
    (both [bexp]s, so the bounds are polynomials in a few symbols). The
    bound is a product over the body's atoms of their relations' counts,
    each multiplied by the cost of what follows ([rexec_c_le]). *)

From Stdlib Require Import String List Arith Lia Sorting.Sorted.
From OC Require Import Types Order Expr Rules Safety Cost Bound Incr Plan CostBase CostMap CostRmap CostExpr.
Import ListNotations.
Set Default Timeout 120.

(** ** Matching patterns *)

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

Lemma ccols_length : forall ps cx, length (snd (ccols cx ps)) <= length cx + length (pat_vars ps).
Proof.
  induction ps as [|p ps IH]; intros cx; [cbn; lia |].
  destruct p as [x | | c]; cbn [ccols pat_vars].
  - destruct (slot_of cx x).
    + specialize (IH cx). destruct (ccols cx ps). cbn [snd length] in *. lia.
    + specialize (IH (x :: cx)). destruct (ccols (x :: cx) ps). cbn [snd length] in *. lia.
  - specialize (IH cx). destruct (ccols cx ps). cbn [snd] in *. lia.
  - specialize (IH cx). destruct (ccols cx ps). cbn [snd] in *. lia.
Qed.

(** ** Lists of values *)

Lemma elems_size : forall l v, In v (elems l) -> vsize v <= vsize l.
Proof.
  induction l as [| | | | | | | | h IHh t IHt]; intros v H; cbn [elems] in H; try contradiction.
  cbn [vsize]. destruct H as [<- | H]; [lia | specialize (IHt v H); lia].
Qed.

Lemma elems_length : forall l, length (elems l) <= vsize l.
Proof.
  induction l as [| | | | | | | | h IHh t IHt]; cbn [elems length vsize]; lia.
Qed.

(** ** Candidates *)

Lemma kix_find_length : forall key d k, length (kix_find k (build_kindex key d)) <= length d.
Proof.
  intros key d k. unfold build_kindex. rewrite <- (run_facts_key_runs key d).
  assert (R : forall l, length (runs_find k l) <= run_facts l).
  { induction l as [|[k' fs] l IH]; cbn [runs_find]; [cbn; lia |]. unfold run_facts in *. cbn [map].
    rewrite lsum_cons. cbn [snd]. destruct (value_cmp k k'); [rewrite length_app; lia | lia | lia]. }
  destruct (keys_sorted (key_runs key d)); [| apply R].
  pose proof (ixt_mk_inorder (length (key_runs key d)) (length (key_runs key d)) (key_runs key d)) as Hin.
  destruct (ixt_mk (length (key_runs key d)) (length (key_runs key d)) (key_runs key d)) as [t rest].
  cbn [fst snd] in Hin. cbn [kix_find]. rewrite length_app, <- Hin, run_facts_app.
  pose proof (R rest).
  destruct (ixt_find_in k t) as [E | [k' Hk]]; [rewrite E; cbn; lia |].
  pose proof (run_facts_in _ _ _ Hk). lia.
Qed.

(** The index lookup, bounded by the stored keys' size. *)
Lemma ixt_find_c_le' : forall k t V, (forall k' fs, In (k', fs) (inorder t) -> vsize k' <= V) ->
  ixt_find_c k t <= (length (inorder t) + 1) * (V + 1).
Proof.
  intros k. induction t as [|l IHl k' fs r IHr]; intros V H; cbn [ixt_find_c inorder] in *; [cbn; lia |].
  rewrite length_app. cbn [length].
  assert (Hk : vsize k' <= V) by (apply (H k' fs), in_or_app; right; left; reflexivity).
  pose proof (IHl V (fun a b Hab => H a b (in_or_app _ _ _ (or_introl Hab)))).
  pose proof (IHr V (fun a b Hab => H a b (in_or_app _ _ _ (or_intror (in_cons _ _ _ Hab))))).
  unfold vcmp_c. destruct (value_cmp k k'); nia.
Qed.

Lemma runs_find_c_le' : forall k l V, (forall k' fs, In (k', fs) l -> vsize k' <= V) ->
  runs_find_c k l <= (length l + 1) * (V + 2) + run_facts l.
Proof.
  intros k. induction l as [|[k' fs] l IH]; intros V H; cbn [runs_find_c length]; unfold run_facts in *; cbn [map];
    [cbn; lia |].
  rewrite lsum_cons. cbn [snd]. pose proof (H k' fs (or_introl eq_refl)).
  pose proof (IH V (fun a b Hab => H a b (or_intror Hab))).
  unfold vcmp_c. destruct (value_cmp k k'); nia.
Qed.

Lemma kix_find_c_le' : forall key d k V, (forall f, In f d -> vsize (key f) <= V) ->
  kix_find_c k (build_kindex key d) <= 3 * (length d + 1) * (V + 2).
Proof.
  intros key d k V Hd. unfold build_kindex.
  assert (Hk : forall k' fs, In (k', fs) (key_runs key d) -> vsize k' <= V).
  { intros k' fs Hin. destruct (key_runs_keys key d k' fs Hin) as [g [_ [Hg Eg]]]. rewrite <- Eg. apply Hd, Hg. }
  pose proof (key_runs_length key d) as Lr. pose proof (run_facts_key_runs key d) as Rf.
  destruct (keys_sorted (key_runs key d)).
  - pose proof (ixt_mk_inorder (length (key_runs key d)) (length (key_runs key d)) (key_runs key d)) as Hin.
    destruct (ixt_mk (length (key_runs key d)) (length (key_runs key d)) (key_runs key d)) as [t rest].
    cbn [fst snd] in Hin. cbn [kix_find_c].
    pose proof (ixt_find_c_le' k t V (fun a b Hab => Hk a b ltac:(rewrite <- Hin; apply in_or_app; left; exact Hab))).
    pose proof (runs_find_c_le' k rest V (fun a b Hab => Hk a b ltac:(rewrite <- Hin; apply in_or_app; right; exact Hab))).
    assert (L1 : length (inorder t) + length rest <= length d) by (rewrite <- length_app, Hin; exact Lr).
    assert (R1 : run_facts rest <= length d) by (rewrite <- Rf, <- Hin, run_facts_app; lia).
    assert (F1 : length (ixt_find k t) <= length d).
    { destruct (ixt_find_in k t) as [E | [k' Hk']]; [rewrite E; cbn; lia |].
      rewrite <- Rf, <- Hin, run_facts_app. pose proof (run_facts_in _ _ _ Hk'). lia. }
    nia.
  - cbn [kix_find_c]. pose proof (runs_find_c_le' k (key_runs key d) V Hk). nia.
Qed.

Definition kval_c (sv : list value) (k : kref) : nat := match k with KSlot i => 1 + Nat.min i (length sv) | _ => 1 end.

Definition ecands_c (e : option rentry) (sv : list value) (r : rel) (k : kref) : nat :=
  1 + kval_c sv k +
  match kval sv k with
  | Some v =>
      match e with
      | Some (_, Some ki) => kix_find_c (VPair (VStr r) v) ki
      | Some (fs, None) => 1 + list_sum (map (fun f => 3 + vcmp_c (first_key f) (VPair (VStr r) v)) fs)
      | None => 1
      end
  | None => 1
  end.

Lemma ecands_sub : forall m sv r k f, rm_wf m ->
  In f (ecands (VMap.find (VStr r) m) sv r k) -> In f (rm_get m (VStr r)).
Proof.
  intros m sv r k f W H. rewrite ecands_find in H. unfold pcands in H.
  destruct (kval sv k) as [v|]; [| exact H].
  apply (rm_first_spec m r v f W) in H. apply H.
Qed.

Lemma ecands_length : forall m sv r k, rm_wf m ->
  length (ecands (VMap.find (VStr r) m) sv r k) <= length (rm_get m (VStr r)).
Proof.
  intros m sv r k W. unfold ecands, rm_get.
  destruct (VMap.find (VStr r) m) as [[fs [ki|]]|] eqn:E; destruct (kval sv k); cbn [fst]; try lia.
  - rewrite (W _ _ _ E). apply kix_find_length.
  - apply filter_length_le.
Qed.

Lemma first_key_size : forall f A L Z, length (snd f) <= A -> String.length (fst f) <= L ->
  (forall v, In v (snd f) -> vsize v <= Z) -> vsize (first_key f) <= 3 + L + Z.
Proof.
  intros [r vs] A L Z HA HL HZ. unfold first_key. cbn [fst snd vsize] in *.
  destruct vs as [|v vs]; cbn [vsize]; [lia |]. pose proof (HZ v (or_introl eq_refl)). lia.
Qed.

(** ** Matching a fact *)

Fixpoint exec_cols_c (os : list colop) (sv : list value) (vs : list value) : nat :=
  match os, vs with
  | o :: os', v :: vs' =>
      1 + match o with
          | OSkip => exec_cols_c os' sv vs'
          | OConst c => vcmp_c c v + if value_eqb c v then exec_cols_c os' sv vs' else 0
          | OSlot i =>
              1 + Nat.min i (length sv) + match nth_error sv i with
                      | Some v' => vcmp_c v' v + if value_eqb v' v then exec_cols_c os' sv vs' else 0
                      | None => 0
                      end
          | OBind => exec_cols_c os' (v :: sv) vs'
          end
  | _, _ => 1
  end.

Lemma exec_cols_c_le : forall os vs sv Z, (forall v, In v vs -> vsize v <= Z) ->
  exec_cols_c os sv vs <= (length vs + 1) * (length sv + length vs + Z + 2).
Proof.
  induction os as [|o os IH]; intros vs sv Z HZ; [destruct vs; cbn; lia |].
  destruct vs as [|v vs]; [cbn; lia |]. cbn [exec_cols_c length].
  pose proof (HZ v (or_introl eq_refl)) as Hv. assert (HZ' : forall w, In w vs -> vsize w <= Z) by (intros; apply HZ; right; auto).
  destruct o as [| c | i |].
  - pose proof (IH vs sv Z HZ'). nia.
  - pose proof (IH vs sv Z HZ'). unfold vcmp_c. destruct (value_eqb c v); nia.
  - pose proof (Nat.le_min_r i (length sv)).
    destruct (nth_error sv i) as [v'|] eqn:En; [| nia].
    pose proof (IH vs sv Z HZ'). unfold vcmp_c. destruct (value_eqb v' v); nia.
  - pose proof (IH vs (v :: sv) Z HZ'). cbn [length] in *. nia.
Qed.

(** ** The join *)

Fixpoint rexec_c (p : list rstep) (sv : list value) : nat :=
  match p with
  | [] => 1
  | RScan r e k os :: p' =>
      1 + ecands_c e sv r k +
      list_sum (map (fun f => 2 + scmp_c (fst f) r +
                      if String.eqb (fst f) r then
                        exec_cols_c os sv (snd f) +
                        match exec_cols os sv (snd f) with
                        | Some sv' => rexec_c p' sv' + length (rexec p' sv')
                        | None => 0
                        end
                      else 0) (ecands e sv r k))
  | RNot r e k os :: p' =>
      1 + ecands_c e sv r k +
      list_sum (map (fun f => 2 + scmp_c (fst f) r + exec_cols_c os sv (snd f)) (ecands e sv r k)) +
      if existsb (matches_c r os sv) (ecands e sv r k) then 0 else rexec_c p' sv
  | RLet ce :: p' => 1 + ccost sv ce + match ceval sv ce with Some v => rexec_c p' (v :: sv) | None => 0 end
  | RIf ce :: p' => 1 + ccost sv ce + match ceval sv ce with Some (VBool true) => rexec_c p' sv | _ => 0 end
  | RIn ce :: p' =>
      1 + ccost sv ce +
      match ceval sv ce with
      | Some l => 1 + length (elems l) + list_sum (map (fun v => 1 + rexec_c p' (v :: sv) + length (rexec p' (v :: sv))) (elems l))
      | None => 0
      end
  end.

(** ** The bound *)

Section Bound.
  (** Bounds on the map's relations, as [bexp]s, and the program's widest
      fact [A], longest name [L], longest slot list [K], one map operation
      [MCc]; [n] is the first symbol the bounds do not use. *)
  Variable ct sz : rel -> bexp.
  Variables A L K MCc n : nat.

  Definition FZ (r : rel) : bexp := BAdd (BC (3 + L)) (sz r).

  Definition EC (r : rel) : bexp :=
    BAdd (BC (K + 4 + MCc)) (BMul (BC 3) (BMul (BAdd (ct r) (BC 1)) (BAdd (FZ r) (BC 6)))).

  Definition ROW (r : rel) : bexp :=
    BAdd (BC (3 + L)) (BMul (BC (A + 1)) (BAdd (BC (K + A + 2)) (sz r))).

  Fixpoint lbound (G : list (string * shape)) (ls : list literal) : option (bexp * bexp) :=
    match ls with
    | [] => Some (BC 1, BC 1)
    | LPos r ps :: ls' =>
        match lbound (map (fun x => (x, SL (sz r))) (pat_vars ps) ++ G) ls' with
        | Some (cb, sb) =>
            Some (BAdd (BC 1) (BAdd (EC r) (BMul (ct r) (BAdd (ROW r) (BAdd cb sb)))), BMul (ct r) sb)
        | None => None
        end
    | LNeg r ps :: ls' =>
        match lbound G ls' with
        | Some (cb, sb) => Some (BAdd (BC 1) (BAdd (EC r) (BAdd (BMul (ct r) (ROW r)) cb)), sb)
        | None => None
        end
    | LBind x e :: ls' =>
        match ebound n G e with
        | Some (s, ce) =>
            match lbound ((x, s) :: G) ls' with
            | Some (cb, sb) => Some (BAdd (BC 1) (BAdd (BMul (BC K) ce) cb), sb)
            | None => None
            end
        | None => None
        end
    | LGuard e :: ls' =>
        match ebound n G e with
        | Some (_, ce) =>
            match lbound G ls' with
            | Some (cb, sb) => Some (BAdd (BC 1) (BAdd (BMul (BC K) ce) cb), sb)
            | None => None
            end
        | None => None
        end
    | LIn x e :: ls' =>
        match ebound n G e with
        | Some (s, ce) =>
            match lbound ((x, SL (flat s)) :: G) ls' with
            | Some (cb, sb) =>
                Some (BAdd (BC 2) (BAdd (BMul (BC K) ce) (BMul (flat s) (BAdd (BC 2) (BAdd cb sb)))),
                      BMul (flat s) sb)
            | None => None
            end
        | None => None
        end
    end.

  (** What a body may add to the slot list, and how deeply its expressions
      bind. *)
  Fixpoint lvars (ls : list literal) : nat :=
    match ls with
    | [] => 0
    | LPos _ ps :: ls' => length (pat_vars ps) + lvars ls'
    | (LBind _ e | LIn _ e) :: ls' => 1 + bdepth e + lvars ls'
    | LGuard e :: ls' => bdepth e + lvars ls'
    | LNeg _ _ :: ls' => lvars ls'
    end.

  Variable sg : nat -> nat.

  (** The map's relations within the bounds. *)
  Definition mbd (KS : list value) (m : rmap) : Prop :=
    keys_in KS m /\ rm_wf m /\ MC KS L <= MCc /\
    forall r, length (rm_get m (VStr r)) <= beval sg (ct r) /\
      forall f, In f (rm_get m (VStr r)) ->
        fst f = r /\ length (snd f) <= A /\ String.length r <= L /\
        forall v, In v (snd f) -> vsize v <= beval sg (sz r).

  Lemma ecands_c_le : forall KS m sv r k, mbd KS m -> In (VStr r) KS -> length sv <= K ->
    ecands_c (VMap.find (VStr r) m) sv r k <= beval sg (EC r).
  Proof.
    intros KS m sv r k [Hk [W [HM Hb]]] Hr Hkv.
    assert (Hkc : kval_c sv k <= K + 1) by (unfold kval_c; destruct k; lia).
    unfold ecands_c, EC, FZ. cbn [beval].
    destruct (Hb r) as [Hn Hf]. unfold rm_get in Hn, Hf.
    destruct (kval sv k) as [v|]; [| lia].
    destruct (VMap.find (VStr r) m) as [[fs [ki|]]|] eqn:E; cbn [fst] in Hn, Hf; [| | lia].
    - rewrite (W _ _ _ E).
      assert (Hv : forall f, In f fs -> vsize (first_key f) <= 3 + L + beval sg (sz r)).
      { intros f Hin. destruct (Hf f Hin) as [Ef [HA [HL HZ]]]. rewrite <- Ef in HL. eapply first_key_size; eauto. }
      pose proof (kix_find_c_le' first_key fs (VPair (VStr r) v) _ Hv). nia.
    - assert (list_sum (map (fun f => 3 + vcmp_c (first_key f) (VPair (VStr r) v)) fs) <=
              length fs * (6 + L + beval sg (sz r))).
      { rewrite <- list_sum_const. apply list_sum_le. intros f Hin. destruct (Hf f Hin) as [Ef [HA [HL HZ]]].
        rewrite <- Ef in HL. pose proof (first_key_size f A L _ HA HL HZ). unfold vcmp_c. lia. }
      nia.
  Qed.
  Lemma gfresh_pats : forall r ps G, gfresh n G -> bfresh n (sz r) = true ->
    gfresh n (map (fun x => (x, SL (sz r))) (pat_vars ps) ++ G).
  Proof.
    intros r ps G HG Hz x p Hin. apply in_app_or in Hin as [Hin | Hin]; [| eapply HG; eauto].
    apply in_map_iff in Hin as [y [Ey _]]. injection Ey as _ <-. exact Hz.
  Qed.

  Lemma envb_pats : forall r ps G E E1 vs, envb G E sg -> match_pats E ps vs = Some E1 ->
    (forall v, In v vs -> vsize v <= beval sg (sz r)) ->
    envb (map (fun x => (x, SL (sz r))) (pat_vars ps) ++ G) E1 sg.
  Proof.
    intros r ps G E E1 vs HE Hm Hv y p Hy. rewrite lookup_app, lookup_const in Hy.
    destruct (existsb (String.eqb y) (pat_vars ps)) eqn:Ey.
    - injection Hy as <-. destruct (match_pats_vars _ _ _ _ Hm y Ey) as [v [Hl Hin]].
      exists v. split; [exact Hl | cbn [fits]; apply Hv, Hin].
    - destruct (HE y p Hy) as [v [Hl Hf]]. exists v. split; [eapply match_pats_ext; eauto | exact Hf].
  Qed.

  Lemma list_sum_mul_le : forall {X : Type} (g : X -> nat) (l : list X) k, (forall x, In x l -> g x <= k) ->
    list_sum (map g l) <= length l * k.
  Proof. intros. rewrite <- list_sum_const. apply list_sum_le. exact H. Qed.

  Lemma length_flat_map_le : forall {X Y : Type} (g : X -> list Y) (l : list X) k, (forall x, In x l -> length (g x) <= k) ->
    length (flat_map g l) <= length l * k.
  Proof.
    intros X Y g l k H. rewrite length_flat_map. apply list_sum_mul_le. exact H.
  Qed.

  Theorem rexec_c_le : forall ls KS rels cx sv m G cb sb,
    lbound G ls = Some (cb, sb) -> gfresh n G -> envb G (combine cx sv) sg -> length sv = length cx ->
    mbd KS m -> (forall r, In r (body_rels ls) -> In (VStr r) KS) -> (forall r, bfresh n (sz r) = true) ->
    1 + length cx + lvars ls <= K ->
    rexec_c (resolve_plan m (fst (cbody rels cx ls))) sv <= beval sg cb /\
    length (rexec (resolve_plan m (fst (cbody rels cx ls))) sv) <= beval sg sb.
  Proof.
    induction ls as [|l ls IH]; intros KS rels cx sv m G cb sb Hb HG HE Hl Hm HKS Hz HK.
    - cbn in Hb. injection Hb as <- <-. cbn. lia.
    - pose proof Hm as Hm0. destruct Hm0 as [Hk [W [HMC Hrel]]].
      destruct l as [r ps | r ps | x e | e | x e]; cbn [lbound lvars body_rels] in Hb, HK, HKS.
      + (* a positive atom *)
        destruct (lbound (map (fun x => (x, SL (sz r))) (pat_vars ps) ++ G) ls) as [[cb' sb']|] eqn:Hb'; [| discriminate].
        injection Hb as <- <-. cbn [cbody].
        destruct (ccols cx ps) as [os cx1] eqn:Hc. destruct (cbody rels cx1 ls) as [p cx2] eqn:Hp.
        cbn [fst resolve_plan map rexec_c rexec]. fold (resolve_plan m p).
        pose proof (ccols_length ps cx) as Lc. rewrite Hc in Lc. cbn [snd] in Lc.
        destruct (Hrel r) as [Hn Hf].
        pose proof (ecands_c_le KS m sv r (ckey rels cx r ps) Hm (HKS r (or_introl eq_refl)) ltac:(lia)) as He.
        set (cs := ecands (VMap.find (VStr r) m) sv r (ckey rels cx r ps)) in *.
        assert (Lcs : length cs <= beval sg (ct r)) by (eapply Nat.le_trans; [apply ecands_length; exact W | exact Hn]).
        assert (Hcs : forall f, In f cs -> In f (rm_get m (VStr r))) by (intros f Hin; eapply ecands_sub; eauto).
        (* each candidate *)
        assert (Hf1 : forall f, In f cs ->
          (2 + scmp_c (fst f) r +
           if String.eqb (fst f) r then
             exec_cols_c os sv (snd f) +
             match exec_cols os sv (snd f) with Some sv' => rexec_c (resolve_plan m p) sv' + length (rexec (resolve_plan m p) sv') | None => 0 end
           else 0) <= beval sg (ROW r) + beval sg cb' + beval sg sb' /\
          length (if String.eqb (fst f) r then
                    match exec_cols os sv (snd f) with Some sv' => rexec (resolve_plan m p) sv' | None => [] end
                  else []) <= beval sg sb').
        { intros f Hin. destruct (Hf f (Hcs f Hin)) as [Ef [HA [HL HZ]]].
          assert (Sc : scmp_c (fst f) r <= 1 + L) by (unfold scmp_c; pose proof (Nat.le_min_r (String.length (fst f)) (String.length r)); lia).
          pose proof (exec_cols_c_le os (snd f) sv _ HZ) as Ec.
          assert (Ec' : exec_cols_c os sv (snd f) <= (A + 1) * (K + A + 2 + beval sg (sz r))) by
            (eapply Nat.le_trans; [exact Ec | apply Nat.mul_le_mono; lia]).
          unfold ROW. cbn [beval].
          destruct (String.eqb (fst f) r); [| split; [nia | cbn; lia]].
          destruct (ccols_correct ps cx sv (snd f) Hl) as [Cm Cl]. rewrite Hc in Cm, Cl. cbn [fst snd] in Cm, Cl.
          destruct (exec_cols os sv (snd f)) as [sv'|] eqn:Ex; [| split; [nia | cbn; lia]].
          specialize (Cl sv' eq_refl). cbn [option_map] in Cm.
          destruct (IH KS rels cx1 sv' m _ cb' sb' Hb' (gfresh_pats r ps G HG (Hz r))
                      (envb_pats r ps G _ _ _ HE Cm HZ) Cl Hm (fun r' Hr' => HKS r' (or_intror Hr')) Hz ltac:(lia))
            as [I1 I2].
          rewrite Hp in I1, I2. cbn [fst] in I1, I2. split; nia. }
        split.
        * assert (Hs : list_sum (map (fun f => 2 + scmp_c (fst f) r +
                    if String.eqb (fst f) r then
                      exec_cols_c os sv (snd f) +
                      match exec_cols os sv (snd f) with Some sv' => rexec_c (resolve_plan m p) sv' + length (rexec (resolve_plan m p) sv') | None => 0 end
                    else 0) cs) <= length cs * (beval sg (ROW r) + beval sg cb' + beval sg sb'))
            by (apply list_sum_mul_le; intros f Hin; apply (Hf1 f Hin)).
          assert (length cs * (beval sg (ROW r) + beval sg cb' + beval sg sb') <=
                  beval sg (ct r) * (beval sg (ROW r) + beval sg cb' + beval sg sb')) by (apply Nat.mul_le_mono_r; exact Lcs).
          cbn [beval]. lia.
        * assert (Hs : length (flat_map (fun f => if String.eqb (fst f) r then
                    match exec_cols os sv (snd f) with Some sv' => rexec (resolve_plan m p) sv' | None => [] end
                  else []) cs) <= length cs * beval sg sb') by (apply length_flat_map_le; intros f Hin; apply (Hf1 f Hin)).
          assert (length cs * beval sg sb' <= beval sg (ct r) * beval sg sb') by (apply Nat.mul_le_mono_r; exact Lcs).
          cbn [beval]. lia.
      + (* a negated atom *)
        destruct (lbound G ls) as [[cb' sb']|] eqn:Hb'; [| discriminate].
        injection Hb as <- <-. cbn [cbody].
        destruct (cbody rels cx ls) as [p cx2] eqn:Hp.
        cbn [fst resolve_plan map rexec_c rexec]. fold (resolve_plan m p).
        destruct (Hrel r) as [Hn Hf].
        pose proof (ecands_c_le KS m sv r (ckey rels cx r ps) Hm (HKS r (or_introl eq_refl)) ltac:(lia)) as He.
        set (cs := ecands (VMap.find (VStr r) m) sv r (ckey rels cx r ps)) in *.
        assert (Lcs : length cs <= beval sg (ct r)) by (eapply Nat.le_trans; [apply ecands_length; exact W | exact Hn]).
        assert (Hcs : forall f, In f cs -> In f (rm_get m (VStr r))) by (intros f Hin; eapply ecands_sub; eauto).
        destruct (IH KS rels cx sv m G cb' sb' Hb' HG HE Hl Hm (fun r' Hr' => HKS r' (or_intror Hr')) Hz ltac:(lia))
          as [I1 I2]. rewrite Hp in I1, I2. cbn [fst] in I1, I2.
        assert (Hs : list_sum (map (fun f => 2 + scmp_c (fst f) r + exec_cols_c (fst (ccols cx ps)) sv (snd f)) cs) <=
                     length cs * beval sg (ROW r)).
        { apply list_sum_mul_le. intros [fr fvs] Hin. destruct (Hf (fr, fvs) (Hcs _ Hin)) as [Ef [HA [HL HZ]]].
          cbn [fst snd] in *.
          assert (Sc : scmp_c fr r <= 1 + L) by (unfold scmp_c; pose proof (Nat.le_min_r (String.length fr) (String.length r)); lia).
          pose proof (exec_cols_c_le (fst (ccols cx ps)) fvs sv _ HZ) as Ec.
          assert (exec_cols_c (fst (ccols cx ps)) sv fvs <= (A + 1) * (K + A + 2 + beval sg (sz r))) by
            (eapply Nat.le_trans; [exact Ec | apply Nat.mul_le_mono; lia]).
          unfold ROW. cbn [beval]. lia. }
        assert (length cs * beval sg (ROW r) <= beval sg (ct r) * beval sg (ROW r)) by (apply Nat.mul_le_mono_r; exact Lcs).
        cbn [beval]. destruct (existsb (matches_c r (fst (ccols cx ps)) sv) cs); cbn [length]; split; lia.
      + (* x = e *)
        destruct (ebound n G e) as [[s ce]|] eqn:He; [| discriminate].
        destruct (lbound ((x, s) :: G) ls) as [[cb' sb']|] eqn:Hb'; [| discriminate].
        injection Hb as <- <-. cbn [cbody].
        destruct (cbody rels (x :: cx) ls) as [p cx2] eqn:Hp.
        cbn [fst resolve_plan map rexec_c rexec]. fold (resolve_plan m p).
        destruct (ecost_ebound e n G s ce (combine cx sv) sg He HG HE) as [Ce Se].
        pose proof (ccost_cexp e cx sv K Hl ltac:(lia)) as Cc.
        rewrite cexp_correct by exact Hl.
        destruct (eval (combine cx sv) e) as [v|] eqn:Ev.
        * destruct (IH KS rels (x :: cx) (v :: sv) m ((x, s) :: G) cb' sb' Hb'
                      (gfresh_cons n G x s HG (proj1 (ebound_fresh e n G s ce He HG)))
                      (envb_cons G (combine cx sv) sg x s v HE (Se v eq_refl)) ltac:(cbn; lia) Hm
                      (fun r' Hr' => HKS r' Hr') Hz ltac:(cbn [length]; lia)) as [I1 I2].
          rewrite Hp in I1, I2. cbn [fst] in I1, I2.
          assert (K * ecost (combine cx sv) e <= K * beval sg ce) by (apply Nat.mul_le_mono_l; exact Ce).
          cbn [beval]. split; lia.
        * assert (K * ecost (combine cx sv) e <= K * beval sg ce) by (apply Nat.mul_le_mono_l; exact Ce).
          cbn [beval length]. split; lia.
      + (* guard e *)
        destruct (ebound n G e) as [[s ce]|] eqn:He; [| discriminate].
        destruct (lbound G ls) as [[cb' sb']|] eqn:Hb'; [| discriminate].
        injection Hb as <- <-. cbn [cbody].
        destruct (cbody rels cx ls) as [p cx2] eqn:Hp.
        cbn [fst resolve_plan map rexec_c rexec]. fold (resolve_plan m p).
        destruct (ecost_ebound e n G s ce (combine cx sv) sg He HG HE) as [Ce _].
        pose proof (ccost_cexp e cx sv K Hl ltac:(lia)) as Cc.
        destruct (IH KS rels cx sv m G cb' sb' Hb' HG HE Hl Hm (fun r' Hr' => HKS r' Hr') Hz ltac:(lia)) as [I1 I2].
        rewrite Hp in I1, I2. cbn [fst] in I1, I2.
        assert (K * ecost (combine cx sv) e <= K * beval sg ce) by (apply Nat.mul_le_mono_l; exact Ce).
        cbn [beval]. destruct (ceval sv (cexp cx e)) as [[| [|] | | | | | | |]|]; cbn [length]; split; lia.
      + (* x in e *)
        destruct (ebound n G e) as [[s ce]|] eqn:He; [| discriminate].
        destruct (lbound ((x, SL (flat s)) :: G) ls) as [[cb' sb']|] eqn:Hb'; [| discriminate].
        injection Hb as <- <-. cbn [cbody].
        destruct (cbody rels (x :: cx) ls) as [p cx2] eqn:Hp.
        cbn [fst resolve_plan map rexec_c rexec]. fold (resolve_plan m p).
        destruct (ecost_ebound e n G s ce (combine cx sv) sg He HG HE) as [Ce Se].
        pose proof (ccost_cexp e cx sv K Hl ltac:(lia)) as Cc.
        assert (KC : K * ecost (combine cx sv) e <= K * beval sg ce) by (apply Nat.mul_le_mono_l; exact Ce).
        rewrite cexp_correct by exact Hl.
        destruct (eval (combine cx sv) e) as [lv|] eqn:Ev; [| cbn [beval length]; split; lia].
        pose proof (fits_flat s lv sg (Se lv eq_refl)) as Fl.
        assert (Hel : forall v, In v (elems lv) ->
          1 + rexec_c (resolve_plan m p) (v :: sv) + length (rexec (resolve_plan m p) (v :: sv)) <= 1 + beval sg cb' + beval sg sb' /\
          length (rexec (resolve_plan m p) (v :: sv)) <= beval sg sb').
        { intros v Hin. pose proof (elems_size lv v Hin) as Sv.
          destruct (IH KS rels (x :: cx) (v :: sv) m ((x, SL (flat s)) :: G) cb' sb' Hb'
                      (gfresh_cons n G x (SL (flat s)) HG (flat_fresh s n (proj1 (ebound_fresh e n G s ce He HG))))
                      (envb_cons G (combine cx sv) sg x (SL (flat s)) v HE ltac:(cbn [fits]; lia)) ltac:(cbn; lia) Hm
                      (fun r' Hr' => HKS r' Hr') Hz ltac:(cbn [length]; lia)) as [I1 I2].
          rewrite Hp in I1, I2. cbn [fst] in I1, I2. split; lia. }
        pose proof (elems_length lv) as Le.
        assert (S1 : list_sum (map (fun v => 1 + rexec_c (resolve_plan m p) (v :: sv) + length (rexec (resolve_plan m p) (v :: sv))) (elems lv))
                     <= length (elems lv) * (1 + beval sg cb' + beval sg sb')) by (apply list_sum_mul_le; intros v Hin; apply Hel, Hin).
        assert (S2 : length (flat_map (fun v => rexec (resolve_plan m p) (v :: sv)) (elems lv)) <= length (elems lv) * beval sg sb')
          by (apply length_flat_map_le; intros v Hin; apply Hel, Hin).
        assert (length (elems lv) * (1 + beval sg cb' + beval sg sb') <= beval sg (flat s) * (1 + beval sg cb' + beval sg sb'))
          by (apply Nat.mul_le_mono_r; lia).
        assert (length (elems lv) * beval sg sb' <= beval sg (flat s) * beval sg sb') by (apply Nat.mul_le_mono_r; lia).
        cbn [beval]. split; nia.
  Qed.
  (** The shapes of the slots at the body's end. *)
  Fixpoint lgamma (G : list (string * shape)) (ls : list literal) : option (list (string * shape)) :=
    match ls with
    | [] => Some G
    | LPos r ps :: ls' => lgamma (map (fun x => (x, SL (sz r))) (pat_vars ps) ++ G) ls'
    | LNeg _ _ :: ls' | LGuard _ :: ls' => lgamma G ls'
    | LBind x e :: ls' => match ebound n G e with Some (s, _) => lgamma ((x, s) :: G) ls' | None => None end
    | LIn x e :: ls' => match ebound n G e with Some (s, _) => lgamma ((x, SL (flat s)) :: G) ls' | None => None end
    end.

  Theorem rexec_env : forall ls KS rels cx sv m G Gf sv',
    lgamma G ls = Some Gf -> gfresh n G -> envb G (combine cx sv) sg -> length sv = length cx ->
    mbd KS m -> (forall r, bfresh n (sz r) = true) ->
    In sv' (rexec (resolve_plan m (fst (cbody rels cx ls))) sv) ->
    envb Gf (combine (snd (cbody rels cx ls)) sv') sg /\ length sv' = length (snd (cbody rels cx ls)) /\ gfresh n Gf.
  Proof.
    induction ls as [|l ls IH]; intros KS rels cx sv m G Gf sv' Hg HG HE Hl Hm Hz Hin.
    - cbn in Hg. injection Hg as <-. cbn in Hin. destruct Hin as [<- | []]. cbn. auto.
    - pose proof Hm as Hm0. destruct Hm0 as [Hk [W [HMC Hrel]]].
      destruct l as [r ps | r ps | x e | e | x e]; cbn [lgamma] in Hg; cbn [cbody] in *.
      + destruct (ccols cx ps) as [os cx1] eqn:Hc. destruct (cbody rels cx1 ls) as [p cx2] eqn:Hp.
        cbn [fst snd resolve_plan map rexec] in *. fold (resolve_plan m p) in Hin.
        apply in_flat_map in Hin as [f [Hf Hin]].
        destruct (String.eqb (fst f) r); [| contradiction].
        destruct (Hrel r) as [_ Hfr]. destruct (Hfr f (ecands_sub m sv r _ f W Hf)) as [_ [_ [_ HZ]]].
        destruct (ccols_correct ps cx sv (snd f) Hl) as [Cm Cl]. rewrite Hc in Cm, Cl. cbn [fst snd] in Cm, Cl.
        destruct (exec_cols os sv (snd f)) as [s1|] eqn:Ex; [| contradiction].
        specialize (Cl s1 eq_refl). cbn [option_map] in Cm.
        pose proof (IH KS rels cx1 s1 m _ Gf sv' Hg (gfresh_pats r ps G HG (Hz r)) (envb_pats r ps G _ _ _ HE Cm HZ) Cl Hm Hz)
          as HI. rewrite Hp in HI. apply HI, Hin.
      + destruct (cbody rels cx ls) as [p cx2] eqn:Hp.
        cbn [fst snd resolve_plan map rexec] in *. fold (resolve_plan m p) in Hin.
        destruct (existsb _ _); [contradiction |].
        pose proof (IH KS rels cx sv m G Gf sv' Hg HG HE Hl Hm Hz) as HI. rewrite Hp in HI. apply HI, Hin.
      + destruct (ebound n G e) as [[s ce]|] eqn:He; [| discriminate].
        destruct (cbody rels (x :: cx) ls) as [p cx2] eqn:Hp.
        cbn [fst snd resolve_plan map rexec] in *. fold (resolve_plan m p) in Hin.
        rewrite cexp_correct in Hin by exact Hl.
        destruct (ecost_ebound e n G s ce (combine cx sv) sg He HG HE) as [_ Se].
        destruct (eval (combine cx sv) e) as [v|] eqn:Ev; [| contradiction].
        pose proof (IH KS rels (x :: cx) (v :: sv) m ((x, s) :: G) Gf sv' Hg
                      (gfresh_cons n G x s HG (proj1 (ebound_fresh e n G s ce He HG)))
                      (envb_cons G (combine cx sv) sg x s v HE (Se v eq_refl)) ltac:(cbn; lia) Hm Hz) as HI.
        rewrite Hp in HI. apply HI, Hin.
      + destruct (cbody rels cx ls) as [p cx2] eqn:Hp.
        cbn [fst snd resolve_plan map rexec] in *. fold (resolve_plan m p) in Hin.
        destruct (ceval sv (cexp cx e)) as [[| [|] | | | | | | |]|]; try contradiction.
        pose proof (IH KS rels cx sv m G Gf sv' Hg HG HE Hl Hm Hz) as HI. rewrite Hp in HI. apply HI, Hin.
      + destruct (ebound n G e) as [[s ce]|] eqn:He; [| discriminate].
        destruct (cbody rels (x :: cx) ls) as [p cx2] eqn:Hp.
        cbn [fst snd resolve_plan map rexec] in *. fold (resolve_plan m p) in Hin.
        rewrite cexp_correct in Hin by exact Hl.
        destruct (ecost_ebound e n G s ce (combine cx sv) sg He HG HE) as [_ Se].
        destruct (eval (combine cx sv) e) as [lv|] eqn:Ev; [| contradiction].
        apply in_flat_map in Hin as [v [Hv Hin]].
        pose proof (fits_flat s lv sg (Se lv eq_refl)) as Fl. pose proof (elems_size lv v Hv).
        pose proof (IH KS rels (x :: cx) (v :: sv) m ((x, SL (flat s)) :: G) Gf sv' Hg
                      (gfresh_cons n G x (SL (flat s)) HG (flat_fresh s n (proj1 (ebound_fresh e n G s ce He HG))))
                      (envb_cons G (combine cx sv) sg x (SL (flat s)) v HE ltac:(cbn [fits]; lia)) ltac:(cbn; lia) Hm Hz) as HI.
        rewrite Hp in HI. apply HI, Hin.
  Qed.
End Bound.
