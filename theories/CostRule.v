(** * CostRule: what a compiled rule's output costs, and how big it is

    [plan_out_c m pr] is the cost of [Plan.plan_out m pr]: a copy rule
    filters its relation's facts; another rule looks its atoms' relations
    up once ([resolve_plan]), runs its body ([rexec]) and evaluates its head
    on each solution ([heads_out]), grouping them when it aggregates.

    [rbound] bounds a rule from the bounds on the map's relations: the cost
    of its output, the number of facts and the size of their values
    ([plan_out_le]). *)

From Stdlib Require Import String List Arith Lia Bool Sorting.Sorted Permutation.
From OC Require Import Types Order Expr Rules Safety Cost Bound Incr Plan CostBase CostMap CostRmap CostExpr CostPlan CostAgg CostIx.
Import ListNotations.
Set Default Timeout 120.

(** ** Costs *)

Definition ceval_list_c (sv : list value) (es : list cexpr) : nat :=
  1 + list_sum (map (fun e => 1 + ccost sv e) es).

Definition heads_out_c (pr : prule) (sl : list (list value)) : nat :=
  match pr_agg pr with
  | None => 1 + list_sum (map (fun sv => 2 + ceval_list_c sv (pr_args pr)) sl)
  | Some ce =>
      1 + list_sum (map (fun sv => 3 + ceval_list_c sv (pr_args pr) + ccost sv ce) sl) +
      apply_agg_c (flat_map (fun sv => match ceval_list sv (pr_args pr), ceval sv ce with
                                       | Some k, Some v => [(k, v)]
                                       | _, _ => []
                                       end) sl)
  end.

Definition resolve_c (m : rmap) (p : pplan) : nat :=
  1 + list_sum (map (fun st => 1 + match st with PScan r _ _ | PNot r _ _ => find_c (VStr r) m | _ => 0 end) p).

Definition plan_out_c (m : rmap) (pr : prule) : nat :=
  match pr_copy pr with
  | Some (x, _) => rm_get_c m (VStr x) + 1 + list_sum (map (fun f => 2 + length (snd f)) (rm_get m (VStr x)))
  | None =>
      let rp := resolve_plan m (pr_plan pr) in
      resolve_c m (pr_plan pr) + 1 + length rp +
      if rp_empty rp then 0 else rexec_c rp [] + heads_out_c pr (rexec rp [])
  end.

(** ** Bounds *)

Fixpoint maxb (l : list bexp) : bexp := match l with [] => BC 0 | b :: l' => BMax b (maxb l') end.
Fixpoint sumb (l : list bexp) : bexp := match l with [] => BC 0 | b :: l' => BAdd b (sumb l') end.

Fixpoint ebounds (n : nat) (G : list (string * shape)) (es : list expr) : option (list (shape * bexp)) :=
  match es with
  | [] => Some []
  | e :: es' =>
      match ebound n G e, ebounds n G es' with
      | Some p, Some ps => Some (p :: ps)
      | _, _ => None
      end
  end.

(** The slots a rule's compiled body reads and its head's expressions bind. *)
Definition rule_K (r : rule) : nat :=
  2 + lvars (body r) + list_sum (map bdepth (head_args r)) + match ragg r with Some e => bdepth e | None => 0 end.

(** An aggregate's groups: when every group key of an aggregate rule is a
    variable that one positive literal [x(ps)] of its body binds, and no
    [y = e] or [y in e] of the body binds it again, a group's key is a
    function of the fact of [x] the literal matched, so the rule makes at
    most as many facts as [x] has ([agg_count_le]). *)
Definition pis (y : string) (p : pat) : bool := match p with PVar z => String.eqb z y | _ => false end.

Fixpoint key_lit (ys : list string) (ls : list literal) : option (rel * list pat) :=
  match ls with
  | [] => None
  | LPos x ps :: ls' =>
      if forallb (fun y => existsb (pis y) ps) ys then
        match key_lit ys ls' with
        | Some (r, qs) => if length qs <=? length ps then Some (r, qs) else Some (x, ps)
        | None => Some (x, ps)
        end
      else key_lit ys ls'
  | _ :: ls' => key_lit ys ls'
  end.

Definition key_src (r : rule) : option rel :=
  match evars (head_args r) with
  | Some ys =>
      if forallb (fun l => forallb (fun y => negb (existsb (String.eqb y) (lbinds l))) ys) (body r)
      then option_map fst (key_lit ys (body r)) else None
  | None => None
  end.

Fixpoint pidx (y : string) (ps : list pat) : nat :=
  match ps with [] => 0 | p :: ps' => if pis y p then 0 else S (pidx y ps') end.

(** The body literal and column a variable comes from (when no [x = e] or
    [x in e] binds it), and a head column's source: its argument's, or a
    copy's column. *)
Definition vsrc (r : rule) (y : string) : option (rel * nat) :=
  if forallb (fun l => negb (existsb (String.eqb y) (lbinds l))) (body r) then
    match key_lit [y] (body r) with Some (x, ps) => Some (x, pidx y ps) | None => None end
  else None.

Definition csrc (r : rule) (k : nat) : option (rel * nat) :=
  match copy_of r with
  | Some (x, _) => Some (x, k)
  | None => match nth_error (head_args r) k with Some (EVar y) => vsrc r y | _ => None end
  end.

Section Rule.
  Variable ct sz : rel -> bexp.
  Variable kz : rel -> list (list nat).
  Variable cols : rel -> nat -> shape.
  (** Bounds on the distinct values of each column. *)
  Variable dm : rel -> nat -> bexp.
  Variables A L MCc n : nat.

  (** A rule's cost, number of facts and largest row ([vlsize]); [lg] bounds
      [logk] of its number of solutions (for an aggregate's sort). *)
  Definition rbound (lg : bexp) (r : rule) : option (bexp * bexp * bexp) :=
    let K := rule_K r in
    match copy_of r with
    | Some (x, _) =>
        Some (BAdd (BC (MCc + 3)) (BMul (ct x) (BC (A + 2))), ct x, sz x)
    | None =>
        match lbound ct sz kz cols A L K MCc n [] (body r), lgamma cols n [] (body r) with
        | Some (cb, sb), Some Gf =>
            match ebounds n Gf (head_args r) with
            | Some hs =>
                let argc := sumb (map (fun p => BAdd (BC 1) (BMul (BC K) (snd p))) hs) in
                let argz := BAdd (BC 1) (sumb (map (fun p => BAdd (BC 1) (flat (fst p))) hs)) in
                let res := BC (2 + 2 * length (body r) * (MCc + 2)) in
                match ragg r with
                | None =>
                    Some (BAdd res (BAdd cb (BAdd (BC 1) (BMul sb (BAdd (BC 3) argc)))), sb, argz)
                | Some e =>
                    match ebound n Gf e with
                    | Some (se, ce) =>
                        let kzb := BAdd (BC 1) (sumb (map (fun p => BAdd (BC 1) (flat (fst p))) hs)) in
                        let vz := flat se in
                        Some (BAdd res (BAdd cb (BAdd (BC 1) (BAdd (BMul sb (BAdd (BC 4) (BAdd argc (BMul (BC K) ce))))
                                (BMul (BC 20) (BMul (BAdd kzb (BAdd vz (BC 2))) (BMul lg (BAdd sb (BC 1)))))))),
                              match head_args r with
                              | [] => BC 1
                              | [_] => match csrc r 0 with
                                       | Some (x, j) => dm x j
                                       | None => match key_src r with Some x => ct x | None => sb end
                                       end
                              | _ => match key_src r with Some x => ct x | None => sb end
                              end,
                              BAdd argz (BAdd (BC 1) (BAdd (BC 1) (BMul sb (BAdd (BC 1) vz)))))
                    | None => None
                    end
                end
            | None => None
            end
        | _, _ => None
        end
    end.
End Rule.

(** ** Helpers *)

Lemma evars_length : forall es xs, evars es = Some xs -> length xs = length es.
Proof.
  induction es as [|e es IH]; intros xs H; cbn [evars] in H; [injection H as <-; reflexivity |].
  destruct e; try discriminate. destruct (evars es) as [ys|] eqn:E; [| discriminate].
  injection H as <-. cbn. f_equal. apply IH. reflexivity.
Qed.

Lemma copy_of_spec : forall r x k, copy_of r = Some (x, k) ->
  ragg r = None /\ head r = x /\ k = length (head_args r) /\ exists ps, body r = [LPos x ps].
Proof.
  intros r x k H. unfold copy_of in H.
  destruct (ragg r); [discriminate |]. destruct (body r) as [|[y ps| | | |] [|]] eqn:Eb; try discriminate.
  destruct (pvars ps) as [xs|]; [| discriminate]. destruct (evars (head_args r)) as [ys|] eqn:Ee; [| discriminate].
  destruct (String.eqb (head r) y && distinct xs && (if list_eq_dec string_dec xs ys then true else false)) eqn:C;
    [| discriminate].
  injection H as <- <-. apply andb_true_iff in C as [C C3]. apply andb_true_iff in C as [C1 _].
  apply String.eqb_eq in C1. destruct (list_eq_dec string_dec xs ys) as [<- |]; [| discriminate].
  split; [reflexivity |]. split; [exact C1 |]. split; [apply evars_length, Ee |]. exists ps. reflexivity.
Qed.

Lemma cbody_plan_length : forall ls rels cx, length (fst (cbody rels cx ls)) = length ls.
Proof.
  induction ls as [|l ls IH]; intros rels cx; [reflexivity |].
  destruct l as [r ps | r ps | x e | e | x e]; cbn [cbody].
  - destruct (ccols cx ps) as [os cx1]. specialize (IH rels cx1). destruct (cbody rels cx1 ls). cbn in *. lia.
  - specialize (IH rels cx). destruct (cbody rels cx ls). cbn in *. lia.
  - specialize (IH rels (x :: cx)). destruct (cbody rels (x :: cx) ls). cbn in *. lia.
  - specialize (IH rels cx). destruct (cbody rels cx ls). cbn in *. lia.
  - specialize (IH rels (x :: cx)). destruct (cbody rels (x :: cx) ls). cbn in *. lia.
Qed.

Lemma cbody_length : forall ls rels cx, length (snd (cbody rels cx ls)) <= length cx + lvars ls.
Proof.
  induction ls as [|l ls IH]; intros rels cx; [cbn; lia |].
  destruct l as [r ps | r ps | x e | e | x e]; cbn [cbody lvars].
  - pose proof (ccols_length ps cx). destruct (ccols cx ps) as [os cx1]. cbn [snd] in *.
    specialize (IH rels cx1). destruct (cbody rels cx1 ls). cbn in *. lia.
  - specialize (IH rels cx). destruct (cbody rels cx ls). cbn in *. lia.
  - specialize (IH rels (x :: cx)). destruct (cbody rels (x :: cx) ls). cbn in *. lia.
  - specialize (IH rels cx). destruct (cbody rels cx ls). cbn in *. lia.
  - specialize (IH rels (x :: cx)). destruct (cbody rels (x :: cx) ls). cbn in *. lia.
Qed.

Lemma apply_agg_length : forall h ps, length (apply_agg_ps h ps) <= length ps.
Proof.
  intros h ps. unfold apply_agg_ps. destruct ps as [|[k0 v0] ps']; [cbn; lia |].
  destruct (forallb _ _); [cbn; lia |]. rewrite length_map.
  destruct (runs_parts (ksort ((k0, v0) :: ps'))) as [_ [_ RL]]. rewrite (Permutation_length (ksort_perm _)) in RL. exact RL.
Qed.


Lemma pidx_spec : forall y ps, existsb (pis y) ps = true -> nth_error ps (pidx y ps) = Some (PVar y).
Proof.
  intros y. induction ps as [|p ps IH]; intros H; [discriminate |]. cbn [existsb] in H. cbn [pidx].
  destruct (pis y p) eqn:E.
  - destruct p; cbn in E; try discriminate. apply String.eqb_eq in E. subst. reflexivity.
  - cbn [orb] in H. apply IH, H.
Qed.





(** A solution's values of a positive literal's variables are those of a fact it matched. *)
Lemma ebix_src : forall rels srels ix d ls E E' x ps, In E' (eval_body_ix rels srels ix d ls E) -> In (LPos x ps) ls ->
  exists Ef f, In f (cands rels srels ix d Ef x ps) /\
    forall j y, nth_error ps j = Some (PVar y) -> (forall l, In l ls -> ~ In y (lbinds l)) ->
      exists v, nth_error (snd f) j = Some v /\ lookup E' y = Some v.
Proof.
  induction ls as [|l ls IH]; intros E E' x ps Hin Hl; [destruct Hl |]. cbn [eval_body_ix] in Hin.
  assert (Tail : forall E1, In E' (eval_body_ix rels srels ix d ls E1) -> In (LPos x ps) ls ->
            exists Ef f, In f (cands rels srels ix d Ef x ps) /\
              forall j y, nth_error ps j = Some (PVar y) -> (forall l', In l' (l :: ls) -> ~ In y (lbinds l')) ->
                exists v, nth_error (snd f) j = Some v /\ lookup E' y = Some v).
  { intros E1 H1 H2. destruct (IH E1 E' x ps H1 H2) as [Ef [f [Hf Hv]]]. exists Ef, f. split; [exact Hf |].
    intros j y Hj Hb. apply Hv; [exact Hj | intros l' H'; apply Hb; right; exact H']. }
  destruct l as [r qs | r qs | z e | e | z e].
  - apply in_flat_map in Hin as [f [Hf Hin]]. destruct (String.eqb (fst f) r); [| contradiction].
    destruct (match_pats E qs (snd f)) as [E1|] eqn:Em; [| contradiction].
    destruct Hl as [El | Hl]; [| exact (Tail E1 Hin Hl)].
    injection El as -> ->. exists E, f. split; [exact Hf |]. intros j y Hj Hb.
    destruct (match_pats_at ps (snd f) E E1 Em j y Hj) as [v [Hv Hl1]]. exists v. split; [exact Hv |].
    exact (ebix_keep rels srels ix d ls E1 E' Hin y v (fun l' H' => Hb l' (or_intror H')) Hl1).
  - destruct Hl as [El | Hl]; [discriminate |].
    destruct (existsb _ _); [contradiction | exact (Tail E Hin Hl)].
  - destruct Hl as [El | Hl]; [discriminate |].
    destruct (eval E e) as [w|]; [exact (Tail _ Hin Hl) | contradiction].
  - destruct Hl as [El | Hl]; [discriminate |].
    destruct (eval E e) as [w|]; [| contradiction]. destruct w; try contradiction.
    destruct b; [exact (Tail E Hin Hl) | contradiction].
  - destruct Hl as [El | Hl]; [discriminate |].
    destruct (eval E e) as [w|]; [| contradiction]. apply in_flat_map in Hin as [u [_ Hin]]. exact (Tail _ Hin Hl).
Qed.

Lemma runs_keys_nodup : forall l, StronglySorted run_lt l -> NoDup (map fst l).
Proof.
  induction l as [|a l IH]; intros H; [constructor |]. inversion H as [|a' l' H1 F]; subst. cbn [map]. constructor; [| apply IH, H1].
  intros Hin. apply in_map_iff in Hin as [b [Eb Hb]]. rewrite Forall_forall in F. specialize (F b Hb). unfold run_lt in F.
  rewrite Eb, value_cmp_refl in F. discriminate.
Qed.

(** An aggregate makes one fact per key: no more than a list each key is a function of an element of. *)
Lemma apply_agg_src_le : forall {X : Type} h ps (D : list X) (g : X -> list value),
  (forall k v, In (k, v) ps -> exists d, In d D /\ k = g d) -> length (apply_agg_ps h ps) <= length D.
Proof.
  intros X h ps D g H. unfold apply_agg_ps. destruct ps as [|[k0 v0] ps']; [cbn; lia |].
  destruct (forallb _ _).
  - destruct (H k0 v0 (or_introl eq_refl)) as [d [Hd _]]. destruct D; [destruct Hd | cbn; lia].
  - rewrite length_map. set (ps := (k0, v0) :: ps') in *.
    assert (Hs : StronglySorted key_le (ksort ps)) by (apply Sorted_StronglySorted; [intros a b c; apply key_le_trans | apply ksort_sorted]).
    destruct (runs_spec _ Hs) as [Hrun [_ [Hlt _]]].
    rewrite <- (length_map fst (runs (ksort ps))), <- (length_map g D).
    apply NoDup_incl_length; [apply runs_keys_nodup, Hlt |].
    intros k Hk. apply in_map_iff in Hk as [[k1 vs] [<- Hin]]. cbn [fst].
    destruct (Hrun k1 vs Hin) as [Hne Hvs]. destruct vs as [|v vs']; [exfalso; apply Hne; reflexivity |].
    assert (Hkv : In (k1, v) ps) by (eapply Permutation_in; [apply ksort_perm | apply Hvs; left; reflexivity]).
    destruct (H k1 v Hkv) as [d [Hd ->]]. apply in_map, Hd.
Qed.

Lemma evars_spec : forall es ys, evars es = Some ys -> es = map EVar ys.
Proof.
  induction es as [|e es IH]; intros ys H; cbn [evars] in H; [injection H as <-; reflexivity |].
  destruct e; try discriminate. destruct (evars es) as [zs|] eqn:E; [| discriminate]. injection H as <-.
  cbn [map]. f_equal. exact (IH zs eq_refl).
Qed.

Lemma eval_evars_eq : forall E ys k (h : string -> value), eval_exprs E (map EVar ys) = Some k ->
  (forall y, In y ys -> lookup E y = Some (h y)) -> k = map h ys.
Proof.
  intros E. induction ys as [|y ys IH]; intros k h He Hh; cbn [map eval_exprs] in He.
  - injection He as <-. reflexivity.
  - cbn [eval] in He. rewrite (Hh y (or_introl eq_refl)) in He.
    destruct (eval_exprs E (map EVar ys)) as [k'|] eqn:Ek; [| discriminate]. injection He as <-.
    cbn [map]. f_equal. apply IH; [reflexivity | intros z Hz; apply Hh; right; exact Hz].
Qed.

Lemma key_lit_spec : forall ys ls x ps, key_lit ys ls = Some (x, ps) ->
  In (LPos x ps) ls /\ forall y, In y ys -> existsb (pis y) ps = true.
Proof.
  intros ys. induction ls as [|l ls IH]; intros x ps H; cbn [key_lit] in H; [discriminate |].
  destruct l as [r qs | r qs | z e | e | z e]; try (destruct (IH x ps H) as [A B]; split; [right; exact A | exact B]).
  destruct (forallb (fun y => existsb (pis y) qs) ys) eqn:Ef.
  - assert (Here : forall x ps, Some (r, qs) = Some (x, ps) ->
        In (LPos x ps) (LPos r qs :: ls) /\ forall y, In y ys -> existsb (pis y) ps = true).
    { intros x' ps' Eq. injection Eq as <- <-. split; [left; reflexivity |].
      intros y Hy. rewrite forallb_forall in Ef. apply Ef, Hy. }
    destruct (key_lit ys ls) as [[r' qs']|] eqn:Et; [|apply Here, H].
    destruct (length qs' <=? length qs) eqn:El; [|apply Here, H].
    destruct (IH x ps H) as [A B]. split; [right; exact A | exact B].
  - destruct (IH x ps H) as [A B]. split; [right; exact A | exact B].
Qed.

Lemma body_rels_pos : forall ls x ps, In (LPos x ps) ls -> In x (body_rels ls).
Proof.
  induction ls as [|l ls IH]; intros x ps H; [destruct H |].
  destruct H as [-> | H]; [cbn [body_rels]; left; reflexivity |]. destruct l; cbn [body_rels]; try right; eapply IH; eauto.
Qed.

(** With no group keys, one group. *)
Lemma agg_count_one : forall r m e, copy_of r = None -> ragg r = Some e -> head_args r = [] ->
  length (plan_out m (compile_rule r)) <= 1.
Proof.
  intros r m e Hcp Ha Hn. rewrite plan_out_eq. unfold flat_out. rewrite Hcp. unfold rule_of. rewrite Ha.
  apply (apply_agg_src_le (head r) _ [tt] (fun _ => [])).
  intros k v Hkv. exists tt. split; [left; reflexivity |].
  unfold pairs_of in Hkv. apply in_flat_map in Hkv as [E [_ Hkv]]. rewrite Hn in Hkv. cbn [eval_exprs] in Hkv.
  destruct (eval E e); [| contradiction]. destruct Hkv as [Eq | []]. injection Eq as <- _. reflexivity.
Qed.

Lemma eval_exprs_len : forall E es vs, eval_exprs E es = Some vs -> length vs = length es.
Proof.
  intros E. induction es as [|a es IH]; intros vs H; cbn [eval_exprs] in H; [injection H as <-; reflexivity |].
  destruct (eval E a); [| discriminate]. destruct (eval_exprs E es) as [vs'|] eqn:E'; [| discriminate].
  injection H as <-. cbn. f_equal. apply IH. reflexivity.
Qed.

Lemma eval_exprs_nth : forall E es vs k e w, eval_exprs E es = Some vs -> nth_error es k = Some e -> nth_error vs k = Some w ->
  eval E e = Some w.
Proof.
  intros E. induction es as [|a es IH]; intros vs k e w H He Hw; cbn [eval_exprs] in H; [destruct k; discriminate |].
  destruct (eval E a) as [x|] eqn:Ea; [| discriminate]. destruct (eval_exprs E es) as [vs'|] eqn:Es; [| discriminate].
  injection H as <-. destruct k as [|k]; cbn [nth_error] in He, Hw.
  - injection He as <-. injection Hw as <-. exact Ea.
  - exact (IH vs' k e w eq_refl He Hw).
Qed.

(** A column's source is a body relation. *)
Lemma csrc_in : forall r k x j, csrc r k = Some (x, j) -> In x (body_rels (body r)).
Proof.
  intros r k x j H. unfold csrc in H. destruct (copy_of r) as [[y n]|] eqn:Hc.
  - injection H as <- _. destruct (copy_of_spec r y n Hc) as [_ [_ [_ [ps Eb]]]]. rewrite Eb. eapply body_rels_pos. left. reflexivity.
  - destruct (nth_error (head_args r) k) as [e|]; [| discriminate]. destruct e as [y | | | | | | | | | | | | | | ]; try discriminate.
    unfold vsrc in H. destruct (forallb _ (body r)); [| discriminate].
    destruct (key_lit [y] (body r)) as [[x' ps]|] eqn:Hkl; [| discriminate]. injection H as <- _.
    destruct (key_lit_spec [y] (body r) x' ps Hkl) as [Hl _]. eapply body_rels_pos. exact Hl.
Qed.

(** The domains a rule's bound reads: its source's. *)
Lemma rbound_dm_ext : forall ct sz kz cols dm1 dm2 A L MCc n lg r,
  (forall x j, In x (body_rels (body r)) -> dm1 x j = dm2 x j) ->
  rbound ct sz kz cols dm1 A L MCc n lg r = rbound ct sz kz cols dm2 A L MCc n lg r.
Proof.
  intros ct sz kz cols dm1 dm2 A L MCc n lg r H. unfold rbound.
  destruct (csrc r 0) as [[x j]|] eqn:E; [| reflexivity].
  cbv iota. rewrite (H x j (csrc_in r 0 x j E)). reflexivity.
Qed.

(** A solution's value of a source variable is a value of the source column. *)
Lemma vsrc_val : forall r m y x j E', rm_wfs m -> vsrc r y = Some (x, j) ->
  In E' (eval_body_ix (ix_rels [] (body r)) (body_rels (body r)) (mk_index m []) [] (body r) []) ->
  forall w, lookup E' y = Some w -> exists g, In g (rm_get m (VStr x)) /\ nth_error (snd g) j = Some w.
Proof.
  intros r m y x j E' W Hv HE w Hw. unfold vsrc in Hv.
  destruct (forallb _ (body r)) eqn:Hnb; [| discriminate].
  destruct (key_lit [y] (body r)) as [[x' ps]|] eqn:Hkl; [| discriminate]. injection Hv as <- <-.
  destruct (key_lit_spec [y] (body r) x' ps Hkl) as [Hl Hps].
  assert (Hb : forall l, In l (body r) -> ~ In y (lbinds l)).
  { intros l Hl' Hin. rewrite forallb_forall in Hnb. specialize (Hnb l Hl'). apply negb_true_iff in Hnb.
    assert (existsb (String.eqb y) (lbinds l) = true) by (apply existsb_exists; exists y; split; [exact Hin | apply String.eqb_refl]).
    congruence. }
  destruct (ebix_src _ _ _ _ _ _ _ x' ps HE Hl) as [Ef [f [Hf Hvf]]].
  destruct (Hvf (pidx y ps) y (pidx_spec y ps (Hps y (or_introl eq_refl))) Hb) as [v [Hv1 Hv2]].
  rewrite Hw in Hv2. injection Hv2 as <-. exists f. split; [| exact Hv1].
  eapply cands_sub; [exact W | apply mem_iff; eapply body_rels_pos; exact Hl | exact Hf].
Qed.

(** A rule's output in a column with a source: a value of the source column. *)
Lemma csrc_ok : forall r m k x j f v, rm_wfs m -> csrc r k = Some (x, j) -> In f (plan_out m (compile_rule r)) ->
  nth_error (snd f) k = Some v -> exists g, In g (rm_get m (VStr x)) /\ nth_error (snd g) j = Some v.
Proof.
  intros r m k x j f v W Hc Hf Hv. rewrite plan_out_eq in Hf. unfold flat_out in Hf. unfold csrc in Hc.
  destruct (copy_of r) as [[x' n']|] eqn:Hcp.
  - injection Hc as <- <-. apply filter_In in Hf as [Hf _]. exists f. auto.
  - destruct (nth_error (head_args r) k) as [e|] eqn:Hk; [| discriminate]. destruct e as [y | | | | | | | | | | | | | | ]; try discriminate.
    unfold rule_of in Hf. destruct (ragg r) as [ea|] eqn:Ha.
    + destruct (apply_agg_out (head r) _ f Hf) as [_ [k0 [l0 [Es [[v0 Hk0] _]]]]].
      unfold pairs_of in Hk0. apply in_flat_map in Hk0 as [E' [HE Hk0]].
      destruct (eval_exprs E' (head_args r)) as [k1|] eqn:Ek; [| contradiction].
      destruct (eval E' ea) as [v1|]; [| contradiction]. destruct Hk0 as [Eq | []]. injection Eq as <- _.
      assert (Lk : k < length k1) by (rewrite (eval_exprs_len _ _ _ Ek); apply nth_error_Some; rewrite Hk; discriminate).
      rewrite Es, nth_error_app1 in Hv by exact Lk.
      pose proof (eval_exprs_nth _ _ _ _ _ _ Ek Hk Hv) as Ev. cbn [eval] in Ev.
      exact (vsrc_val r m y x j E' W Hc HE v Ev).
    + apply in_flat_map in Hf as [E' [HE Hf]].
      destruct (eval_exprs E' (head_args r)) as [vs|] eqn:Ek; [| contradiction]. destruct Hf as [<- | []].
      cbn [snd] in Hv. pose proof (eval_exprs_nth _ _ _ _ _ _ Ek Hk Hv) as Ev. cbn [eval] in Ev.
      exact (vsrc_val r m y x j E' W Hc HE v Ev).
Qed.

(** An aggregate with one group key from a source column: no more facts than
    that column has values. *)
Lemma agg_count_src : forall r m e x j (Lv : list value), rm_wfs m -> copy_of r = None -> ragg r = Some e ->
  length (head_args r) = 1 -> csrc r 0 = Some (x, j) ->
  (forall g v, In g (rm_get m (VStr x)) -> nth_error (snd g) j = Some v -> In v Lv) ->
  length (plan_out m (compile_rule r)) <= length Lv.
Proof.
  intros r m e x j Lv W Hcp Ha Hn Hc HL. rewrite plan_out_eq. unfold flat_out. rewrite Hcp. unfold rule_of. rewrite Ha.
  unfold csrc in Hc. rewrite Hcp in Hc.
  destruct (head_args r) as [|e0 [|e1 l]] eqn:Hh; cbn [length] in Hn; try lia. cbn [nth_error] in Hc.
  destruct e0 as [y | | | | | | | | | | | | | | ]; try discriminate.
  apply (apply_agg_src_le (head r) _ Lv (fun v => [v])).
  intros k v Hkv. unfold pairs_of in Hkv. apply in_flat_map in Hkv as [E' [HE Hkv]]. rewrite Hh in Hkv.
  cbn [eval_exprs eval] in Hkv. destruct (lookup E' y) as [w|] eqn:Hw; [| contradiction].
  destruct (eval E' e) as [v1|]; [| contradiction]. destruct Hkv as [Eq | []]. injection Eq as <- _.
  destruct (vsrc_val r m y x j E' W Hc HE w Hw) as [g [Hg Hgj]]. exists w. split; [exact (HL g w Hg Hgj) | reflexivity].
Qed.

Lemma agg_count_le : forall r m x e, rm_wfs m -> copy_of r = None -> ragg r = Some e -> key_src r = Some x ->
  length (plan_out m (compile_rule r)) <= length (rm_get m (VStr x)).
Proof.
  intros r m x e W Hcp Ha Hk. rewrite plan_out_eq. unfold flat_out. rewrite Hcp. unfold rule_of. rewrite Ha.
  unfold key_src in Hk. destruct (evars (head_args r)) as [ys|] eqn:Hys; [| discriminate].
  destruct (forallb _ (body r)) eqn:Hnb; [| discriminate].
  destruct (key_lit ys (body r)) as [[x' ps]|] eqn:Hkl; [| discriminate]. cbn [option_map fst] in Hk. injection Hk as <-.
  destruct (key_lit_spec ys (body r) x' ps Hkl) as [Hl Hps].
  apply (apply_agg_src_le (head r) _ (rm_get m (VStr x')) (fun f => map (fun y => nth (pidx y ps) (snd f) VUnit) ys)).
  intros k v Hkv. unfold pairs_of in Hkv. apply in_flat_map in Hkv as [E' [HE Hkv]].
  destruct (eval_exprs E' (head_args r)) as [k1|] eqn:Ek; [| contradiction].
  destruct (eval E' e) as [v1|]; [| contradiction]. destruct Hkv as [Eq | []]. injection Eq as <- <-.
  destruct (ebix_src _ _ _ _ _ _ _ x' ps HE Hl) as [Ef [f [Hf Hv]]].
  exists f. split.
  - eapply cands_sub; [exact W | apply mem_iff; eapply body_rels_pos; exact Hl | exact Hf].
  - rewrite (evars_spec _ _ Hys) in Ek. apply (eval_evars_eq E' ys k1 _ Ek).
    intros y Hy.
    assert (Hb : forall l, In l (body r) -> ~ In y (lbinds l)).
    { intros l Hl' Hin. rewrite forallb_forall in Hnb. specialize (Hnb l Hl'). rewrite forallb_forall in Hnb.
      specialize (Hnb y Hy). apply negb_true_iff in Hnb.
      assert (existsb (String.eqb y) (lbinds l) = true) by (apply existsb_exists; exists y; split; [exact Hin | apply String.eqb_refl]).
      congruence. }
    destruct (Hv (pidx y ps) y (pidx_spec y ps (Hps y Hy)) Hb) as [w [Hw Hl1]].
    rewrite Hl1. f_equal. symmetry. apply nth_error_nth, Hw.
Qed.

Lemma beval_sumb : forall sg l, beval sg (sumb l) = list_sum (map (beval sg) l).
Proof. intros sg l. induction l as [|b l IH]; cbn [sumb beval map]; [reflexivity |]. rewrite lsum_cons, IH. reflexivity. Qed.

Lemma maxb_in : forall sg l b, In b l -> beval sg b <= beval sg (maxb l).
Proof. intros sg l. induction l as [|c l IH]; intros b H; [contradiction |]. cbn [maxb beval]. destruct H as [<- | H]; [lia |]. specialize (IH b H). lia. Qed.

(** Head expressions: their cost compiled, their values' sizes. *)
Lemma ebounds_sound : forall es n G hs cx sv sg K, ebounds n G es = Some hs -> gfresh n G ->
  envb G (combine cx sv) sg -> length sv = length cx -> 1 + length cx + list_sum (map bdepth es) <= K ->
  list_sum (map (fun e => 1 + ccost sv e) (map (cexp cx) es)) <= beval sg (sumb (map (fun p => BAdd (BC 1) (BMul (BC K) (snd p))) hs)) /\
  forall vs, eval_exprs (combine cx sv) es = Some vs ->
    (forall v, In v vs -> vsize v <= beval sg (maxb (map (fun p => flat (fst p)) hs))) /\
    vlsize vs <= beval sg (BAdd (BC 1) (sumb (map (fun p => BAdd (BC 1) (flat (fst p))) hs))).
Proof.
  induction es as [|e es IH]; intros n G hs cx sv sg K Hb HG HE Hl HK; cbn [ebounds] in Hb.
  - injection Hb as <-. cbn. split; [lia |]. intros vs Hv. injection Hv as <-. unfold vlsize. cbn. split; [tauto | lia].
  - destruct (ebound n G e) as [[s c]|] eqn:He; [| discriminate].
    destruct (ebounds n G es) as [hs'|] eqn:Hs; [| discriminate]. injection Hb as <-.
    cbn [map list_sum] in HK |- *. rewrite lsum_cons in HK |- *.
    destruct (IH n G hs' cx sv sg K Hs HG HE Hl ltac:(lia)) as [C1 C2].
    destruct (ecost_ebound e n G s c (combine cx sv) sg He HG HE) as [Ce Se].
    pose proof (ccost_cexp e cx sv K Hl ltac:(lia)) as Cc.
    assert (K * ecost (combine cx sv) e <= K * beval sg c) by (apply Nat.mul_le_mono_l; exact Ce).
    cbn [sumb beval snd fst]. split; [lia |].
    intros vs Hv. cbn [eval_exprs] in Hv.
    destruct (eval (combine cx sv) e) as [v|] eqn:Ev; [| discriminate].
    destruct (eval_exprs (combine cx sv) es) as [vs'|] eqn:Evs; [| discriminate]. injection Hv as <-.
    destruct (C2 vs' eq_refl) as [V1 V2]. pose proof (fits_flat s v sg (Se v eq_refl)) as Fv.
    split.
    + intros w [<- | Hw]; cbn [maxb map beval]; [lia | specialize (V1 w Hw); cbn [maxb map beval] in V1; lia].
    + unfold vlsize in *. cbn [map] in *. rewrite lsum_cons. cbn [beval] in *. lia.
Qed.

Lemma ebounds_fits : forall es n G hs E sg, ebounds n G es = Some hs -> gfresh n G -> envb G E sg ->
  forall vs, eval_exprs E es = Some vs -> forall k v, nth_error vs k = Some v ->
  exists s c, nth_error hs k = Some (s, c) /\ fits sg v s.
Proof.
  induction es as [|e es IH]; intros n G hs E sg Hb HG HE vs Hv k v Hk; cbn [ebounds] in Hb.
  - injection Hb as <-. cbn in Hv. injection Hv as <-. destruct k; discriminate.
  - destruct (ebound n G e) as [[s c]|] eqn:He; [| discriminate].
    destruct (ebounds n G es) as [hs'|] eqn:Hs; [| discriminate]. injection Hb as <-.
    cbn [eval_exprs] in Hv. destruct (eval E e) as [w|] eqn:Ew; [| discriminate].
    destruct (eval_exprs E es) as [vs'|] eqn:Evs; [| discriminate]. injection Hv as <-.
    destruct k as [|k]; cbn [nth_error] in *.
    + injection Hk as <-. exists s, c. split; [reflexivity |]. apply (proj2 (ecost_ebound e n G s c E sg He HG HE)), Ew.
    + exact (IH n G hs' E sg Hs HG HE vs' Evs k v Hk).
Qed.

Section RuleProof.
  Variable ct sz : rel -> bexp.
  Variable kz : rel -> list (list nat).
  Variable cols : rel -> nat -> shape.
  Variables A L MCc n : nat.
  Variable sg : nat -> nat.

  Definition rcol (r : rule) (k : nat) : shape :=
    match copy_of r with
    | Some (x, _) => cols x k
    | None =>
        match lgamma cols n [] (body r) with
        | Some Gf => match ebounds n Gf (head_args r) with
                     | Some hs => match nth_error hs k with Some (s, _) => s | None => SL (BC 0) end
                     | None => SL (BC 0)
                     end
        | None => SL (BC 0)
        end
    end.

  Definition rsols (r : rule) : bexp :=
    match lbound ct sz kz cols A L (rule_K r) MCc n [] (body r) with Some (_, sb) => sb | None => BC 0 end.

  (** An aggregate's last column: a list of at most a value per solution. *)
  Definition racol (r : rule) : shape :=
    match ragg r, lgamma cols n [] (body r) with
    | Some e, Some Gf => match ebound n Gf e with Some (se, _) => SV (rsols r) se | None => SL (BC 0) end
    | _, _ => SL (BC 0)
    end.

End RuleProof.

Lemma vlist_ltv : forall l, vlist (list_to_value l) = Some l.
Proof. induction l as [|v l IH]; [reflexivity |]. cbn [list_to_value vlist]. rewrite IH. reflexivity. Qed.

(** An aggregate's group keys are a key of what it makes: one fact per group. *)
Lemma nodup_fst_eq : forall {A B : Type} (l : list (A * B)) a b, NoDup (map fst l) -> In a l -> In b l -> fst a = fst b -> a = b.
Proof.
  intros A B. induction l as [|c l IH]; intros a b Hn Ha Hb Hab; [destruct Ha |]. cbn [map] in Hn. inversion Hn as [|x y Hc Hl]; subst.
  destruct Ha as [<- | Ha], Hb as [<- | Hb]; [reflexivity | | | exact (IH a b Hl Ha Hb Hab)].
  - exfalso. apply Hc. rewrite Hab. apply in_map, Hb.
  - exfalso. apply Hc. rewrite <- Hab. apply in_map, Ha.
Qed.

Lemma kproj_seq_app : forall k l, kproj (seq 0 (length k)) (k ++ l) = map Some k.
Proof.
  intros k l. unfold kproj. induction k as [|a k IH]; [reflexivity |].
  cbn [length seq map app nth_error]. f_equal. rewrite <- seq_shift, map_map. cbn [nth_error]. exact IH.
Qed.

Lemma map_some_inj : forall {A : Type} (a b : list A), map Some a = map Some b -> a = b.
Proof.
  intros A. induction a as [|x a IH]; intros [|y b] H; cbn [map] in H; try discriminate; [reflexivity |].
  injection H as -> H. f_equal. apply IH, H.
Qed.

Lemma apply_agg_key_fun : forall h ps n, (forall k v, In (k, v) ps -> length k = n) ->
  forall f g, In f (apply_agg_ps h ps) -> In g (apply_agg_ps h ps) -> kproj (seq 0 n) (snd f) = kproj (seq 0 n) (snd g) -> f = g.
Proof.
  intros h ps n Hn f g Hf Hg Hp. unfold apply_agg_ps in Hf, Hg. destruct ps as [|[k0 v0] ps']; [destruct Hf |].
  destruct (forallb _ _).
  - destruct Hf as [<- | []], Hg as [<- | []]. reflexivity.
  - set (ps := (k0, v0) :: ps') in *.
    assert (Hs : StronglySorted key_le (ksort ps)) by (apply Sorted_StronglySorted; [intros a b c; apply key_le_trans | apply ksort_sorted]).
    destruct (runs_spec _ Hs) as [_ [_ [Hlt _]]]. destruct (runs_parts (ksort ps)) as [RK _].
    apply in_map_iff in Hf as [[k1 vs1] [<- Hf]]. apply in_map_iff in Hg as [[k2 vs2] [<- Hg]]. cbn [snd fst] in Hp.
    assert (L : forall k vs, In (k, vs) (runs (ksort ps)) -> length k = n).
    { intros k vs H. destruct (RK _ H) as [v Hv]. cbn [fst] in Hv. apply (Hn k v). eapply Permutation_in; [apply ksort_perm | exact Hv]. }
    rewrite <- (L k1 vs1 Hf), kproj_seq_app in Hp. rewrite (L k1 vs1 Hf), <- (L k2 vs2 Hg), kproj_seq_app in Hp.
    apply map_some_inj in Hp. subst k2.
    assert (E : (k1, vs1) = (k1, vs2)) by (apply (nodup_fst_eq _ _ _ (runs_keys_nodup _ Hlt) Hf Hg); reflexivity).
    injection E as <-. reflexivity.
Qed.

Lemma agg_key_fun : forall r m e, copy_of r = None -> ragg r = Some e ->
  forall f g, In f (plan_out m (compile_rule r)) -> In g (plan_out m (compile_rule r)) ->
  kproj (seq 0 (length (head_args r))) (snd f) = kproj (seq 0 (length (head_args r))) (snd g) -> f = g.
Proof.
  intros r m e Hcp Ha f g Hf Hg Hp. rewrite plan_out_eq in Hf, Hg. unfold flat_out in Hf, Hg. rewrite Hcp in Hf, Hg.
  unfold rule_of in Hf, Hg. rewrite Ha in Hf, Hg.
  refine (apply_agg_key_fun (head r) (pairs_of (eval_body_ix (ix_rels [] (body r)) (body_rels (body r)) (mk_index m []) [] (body r) []) r e) (length (head_args r)) _ f g Hf Hg Hp).
  intros k v Hkv. unfold pairs_of in Hkv. apply in_flat_map in Hkv as [E [_ Hkv]].
  destruct (eval_exprs E (head_args r)) as [k1|] eqn:Ek; [| contradiction].
  destruct (eval E e) as [v1|]; [| contradiction]. destruct Hkv as [Eq | []]. injection Eq as <- <-.
  exact (eval_exprs_len _ _ _ Ek).
Qed.


Lemma cbody_rels : forall ls rels cx st, In st (fst (cbody rels cx ls)) ->
  match st with PScan r _ _ | PNot r _ _ => In r (body_rels ls) | _ => True end.
Proof.
  induction ls as [|l ls IH]; intros rels cx st Hin; [contradiction |].
  destruct l as [r ps | r ps | x e | e | x e]; cbn [cbody body_rels] in *.
  - destruct (ccols cx ps) as [os cx1]. destruct (cbody rels cx1 ls) as [p cx2] eqn:Hp. cbn [fst] in Hin.
    destruct Hin as [<- | Hin]; [left; reflexivity |]. pose proof (IH rels cx1 st) as H. rewrite Hp in H.
    specialize (H Hin). destruct st; auto; right; exact H.
  - destruct (cbody rels cx ls) as [p cx2] eqn:Hp. cbn [fst] in Hin.
    destruct Hin as [<- | Hin]; [left; reflexivity |]. pose proof (IH rels cx st) as H. rewrite Hp in H.
    specialize (H Hin). destruct st; auto; right; exact H.
  - destruct (cbody rels (x :: cx) ls) as [p cx2] eqn:Hp. cbn [fst] in Hin.
    destruct Hin as [<- | Hin]; [exact I |]. pose proof (IH rels (x :: cx) st) as H. rewrite Hp in H. exact (H Hin).
  - destruct (cbody rels cx ls) as [p cx2] eqn:Hp. cbn [fst] in Hin.
    destruct Hin as [<- | Hin]; [exact I |]. pose proof (IH rels cx st) as H. rewrite Hp in H. exact (H Hin).
  - destruct (cbody rels (x :: cx) ls) as [p cx2] eqn:Hp. cbn [fst] in Hin.
    destruct Hin as [<- | Hin]; [exact I |]. pose proof (IH rels (x :: cx) st) as H. rewrite Hp in H. exact (H Hin).
Qed.

Section RuleThm.
  Variable ct sz : rel -> bexp.
  Variable kz : rel -> list (list nat).
  Variable cols : rel -> nat -> shape.
  Variable dm : rel -> nat -> bexp.
  Variables A L MCc n : nat.
  Variable sg : nat -> nat.

  Theorem plan_out_le : forall r KS m lg c cnt z,
    rbound ct sz kz cols dm A L MCc n lg r = Some (c, cnt, z) ->
    mbd ct sz A L MCc sg KS m -> (forall x, NoDup (rm_get m (VStr x))) -> kfun kz m -> cfits cols sg m -> dfits dm sg m ->
    (forall k, In k KS -> vsize k <= L) ->
    (forall x, In x (body_rels (body r)) -> In (VStr x) KS) ->
    (forall x, bfresh n (sz x) = true) -> (forall x k, sfresh n (cols x k) = true) ->
    logk (beval sg (rsols ct sz kz cols A L MCc n r)) <= beval sg lg ->
    plan_out_c m (compile_rule r) <= beval sg c /\
    length (plan_out m (compile_rule r)) <= beval sg cnt /\
    forall f, In f (plan_out m (compile_rule r)) ->
      fst f = head r /\ length (snd f) <= length (head_args r) + 1 /\ vlsize (snd f) <= beval sg z /\
      (forall k v, nth_error (snd f) k = Some v -> k < length (head_args r) -> fits sg v (rcol cols n r k)) /\
      (ragg r = None -> length (snd f) = length (head_args r)) /\
      forall v, nth_error (snd f) (length (head_args r)) = Some v -> fits sg v (racol ct sz kz cols A L MCc n r).
  Proof.
    intros r KS m lg c cnt z Hb Hm Hnd Hkf Hcf Hdf HKL HKS Hz Hcsf Hlg.
    pose proof Hm as Hm0. destruct Hm0 as [Hk [W [HMC Hrel]]].
    assert (Hgc : forall x e, copy_of r = None -> ragg r = Some e -> key_src r = Some x ->
              length (plan_out m (compile_rule r)) <= beval sg (ct x)).
    { intros x e H1 H2 H3. eapply Nat.le_trans; [exact (agg_count_le r m x e W H1 H2 H3) | exact (proj1 (Hrel x))]. }
    assert (Hg0 : forall e, copy_of r = None -> ragg r = Some e -> head_args r = [] -> length (plan_out m (compile_rule r)) <= 1)
      by (intros e H1 H2 H3; exact (agg_count_one r m e H1 H2 H3)).
    assert (Hgd : forall e x j, copy_of r = None -> ragg r = Some e -> length (head_args r) = 1 -> csrc r 0 = Some (x, j) ->
              length (plan_out m (compile_rule r)) <= beval sg (dm x j)).
    { intros e x j H1 H2 H3 H4. destruct (Hdf x j) as [Lv [Ll Hv]].
      eapply Nat.le_trans; [exact (agg_count_src r m e x j Lv W H1 H2 H3 H4 Hv) | exact Ll]. }
    unfold rbound in Hb. unfold compile_rule.
    destruct (cbody (ix_rels [] (body r)) [] (body r)) as [p cx] eqn:Hcb.
    unfold plan_out, plan_out_c. cbn [pr_copy pr_plan pr_args pr_agg pr_head].
    destruct (copy_of r) as [[x k]|] eqn:Hcp.
    - (* a copy rule *)
      injection Hb as <- <- <-. destruct (copy_of_spec r x k Hcp) as [Ha [Hh [Hk' [ps Hbd]]]].
      assert (Kx : In (VStr x) KS) by (apply HKS; rewrite Hbd; left; reflexivity).
      destruct (Hrel x) as [Hn Hf].
      pose proof (rm_get_c_le KS L m (VStr x) Hk (HKL _ Kx)) as Hg.
      assert (S1 : list_sum (map (fun f => 2 + length (snd f)) (rm_get m (VStr x))) <= length (rm_get m (VStr x)) * (A + 2)).
      { apply list_sum_mul_le. intros f Hin. destruct (Hf f Hin) as [_ [HA _]]. lia. }
      assert (length (rm_get m (VStr x)) * (A + 2) <= beval sg (ct x) * (A + 2)) by (apply Nat.mul_le_mono_r; exact Hn).
      cbn [beval]. split; [lia |]. split.
      + eapply Nat.le_trans; [apply filter_length_le | exact Hn].
      + intros f Hin. apply filter_In in Hin as [Hin Hl]. apply Nat.eqb_eq in Hl.
        destruct (Hf f Hin) as [Ef [_ [_ HZ]]]. split; [rewrite Ef; symmetry; exact Hh |].
        split; [lia |]. split; [exact HZ |].
        split; [intros k0 v Hk0 _; unfold rcol; rewrite Hcp; apply (Hcf x f Hin k0 v Hk0) |].
        split; [intros _; rewrite Hl; exact Hk' |].
        intros v Hv. rewrite <- Hk', <- Hl, (proj2 (nth_error_None _ _) (le_n _)) in Hv. discriminate.
    - set (K := rule_K r) in *.
      destruct (lbound ct sz kz cols A L K MCc n [] (body r)) as [[cb sb]|] eqn:Hl1; [| discriminate].
      destruct (lgamma cols n [] (body r)) as [Gf|] eqn:Hg1; [| discriminate].
      destruct (ebounds n Gf (head_args r)) as [hs|] eqn:Hh; [| discriminate].
      assert (Hrs : rsols ct sz kz cols A L MCc n r = sb) by (unfold rsols; fold K; rewrite Hl1; reflexivity).
      rewrite Hrs in Hlg.
      assert (G0 : gfresh n []) by (intros y q []).
      assert (E0 : envb [] (combine [] []) sg) by (intros y q Hy; discriminate).
      assert (HK0 : 1 + length (@nil string) + lvars (body r) <= K) by (unfold K, rule_K; cbn; lia).
      destruct (rexec_c_le ct sz kz cols A L K MCc n sg (body r) KS (ix_rels [] (body r)) [] [] m [] cb sb Hl1 G0 E0 eq_refl Hm Hnd Hkf Hcf HKS Hz Hcsf HK0 (fun x Hx => proj2 (mem_iff x _) Hx))
        as [Rc Rl].
      rewrite Hcb in Rc, Rl. cbn [fst] in Rc, Rl.
      assert (Env : forall sv, In sv (rexec (resolve_plan m p) []) ->
                envb Gf (combine cx sv) sg /\ length sv = length cx /\ gfresh n Gf).
      { intros sv Hin. pose proof (rexec_env ct sz cols A L MCc n sg (body r) KS (ix_rels [] (body r)) [] [] m [] Gf sv Hg1 G0 E0 eq_refl Hm Hcf Hcsf) as H.
        rewrite Hcb in H. apply H, Hin. }
      assert (Lcx : length cx <= lvars (body r)).
      { pose proof (cbody_length (body r) (ix_rels [] (body r)) []) as H. rewrite Hcb in H. cbn in H. lia. }
      assert (Kh : 1 + length cx + list_sum (map bdepth (head_args r)) <= K) by (unfold K, rule_K; lia).
      (* the lookups *)
      assert (Lp : length p = length (body r)).
      { pose proof (cbody_plan_length (body r) (ix_rels [] (body r)) []) as H. rewrite Hcb in H. exact H. }
      assert (Rv : resolve_c m p <= 1 + length p * (1 + MCc)).
      { unfold resolve_c. apply Nat.add_le_mono_l. apply list_sum_mul_le. intros st Hin.
        pose proof (cbody_rels (body r) (ix_rels [] (body r)) [] st) as Hr. rewrite Hcb in Hr. specialize (Hr Hin).
        destruct st as [r0 k0 os | r0 k0 os | e | e | e]; try lia;
          pose proof (find_mc KS L m (VStr r0) Hk (HKL _ (HKS r0 Hr))); lia. }
      assert (Lrp : length (resolve_plan m p) = length p) by (unfold resolve_plan; apply length_map).
      set (sl := rexec (resolve_plan m p) []) in *.
      (* each solution's head *)
      assert (Hd : forall sv, In sv sl ->
        list_sum (map (fun e => 1 + ccost sv e) (map (cexp cx) (head_args r))) <=
          beval sg (sumb (map (fun p => BAdd (BC 1) (BMul (BC K) (snd p))) hs)) /\
        forall vs, ceval_list sv (map (cexp cx) (head_args r)) = Some vs ->
          length vs = length (head_args r) /\
          (forall v, In v vs -> vsize v <= beval sg (maxb (map (fun p => flat (fst p)) hs))) /\
          vlsize vs <= beval sg (BAdd (BC 1) (sumb (map (fun p => BAdd (BC 1) (flat (fst p))) hs)))).
      { intros sv Hin. destruct (Env sv Hin) as [HE [Hl HGf]].
        destruct (ebounds_sound (head_args r) n Gf hs cx sv sg K Hh HGf HE Hl Kh) as [C1 C2].
        split; [exact C1 |]. intros vs Hv. rewrite ceval_list_correct in Hv by exact Hl.
        split; [eapply eval_exprs_len; eauto | apply C2, Hv]. }
      (* each head argument's value fits its column's shape *)
      assert (Hcol : forall sv, In sv sl -> forall vs, ceval_list sv (map (cexp cx) (head_args r)) = Some vs ->
                forall k v, nth_error vs k = Some v -> fits sg v (rcol cols n r k)).
      { intros sv Hin vs Hv k v Hkk. destruct (Env sv Hin) as [HE [Hl HGf]]. rewrite ceval_list_correct in Hv by exact Hl.
        destruct (ebounds_fits _ _ _ _ _ _ Hh HGf HE vs Hv k v Hkk) as [s0 [c0 [Hs0 Fs0]]].
        unfold rcol. rewrite Hcp, Hg1, Hh, Hs0. exact Fs0. }
      set (argc := sumb (map (fun p => BAdd (BC 1) (BMul (BC K) (snd p))) hs)) in *.
      set (kzb := BAdd (BC 1) (sumb (map (fun p => BAdd (BC 1) (flat (fst p))) hs))) in *.
      destruct (ragg r) as [e|] eqn:Ha.
      + destruct (ebound n Gf e) as [[se ce]|] eqn:He; [| discriminate]. injection Hb as <- <- <-.
        cbn [option_map].
        assert (Ke : 1 + length cx + bdepth e <= K) by (unfold K, rule_K; rewrite Ha; lia).
        assert (He2 : forall sv, In sv sl -> ccost sv (cexp cx e) <= K * beval sg ce /\
                  forall v, ceval sv (cexp cx e) = Some v -> vsize v <= beval sg (flat se)).
        { intros sv Hin. destruct (Env sv Hin) as [HE [Hl HGf]].
          destruct (ecost_ebound e n Gf se ce (combine cx sv) sg He HGf HE) as [Ce Se].
          pose proof (ccost_cexp e cx sv K Hl Ke) as Cc.
          split; [assert (K * ecost (combine cx sv) e <= K * beval sg ce) by (apply Nat.mul_le_mono_l; exact Ce); lia |].
          intros v Hv. rewrite cexp_correct in Hv by exact Hl. apply fits_flat, Se, Hv. }
        assert (He3 : forall sv, In sv sl -> forall v, ceval sv (cexp cx e) = Some v -> fits sg v se).
        { intros sv Hin v Hv. destruct (Env sv Hin) as [HE [Hl HGf]].
          destruct (ecost_ebound e n Gf se ce (combine cx sv) sg He HGf HE) as [_ Se].
          rewrite cexp_correct in Hv by exact Hl. apply Se, Hv. }
        set (pairs := flat_map (fun sv => match ceval_list sv (map (cexp cx) (head_args r)), ceval sv (cexp cx e) with
                                          | Some k, Some v => [(k, v)] | _, _ => [] end) sl).
        assert (Lpairs : length pairs <= length sl).
        { unfold pairs. rewrite length_flat_map. eapply Nat.le_trans; [apply list_sum_mul_le with (k := 1) | lia].
          intros sv _. destruct (ceval_list sv (map (cexp cx) (head_args r))), (ceval sv (cexp cx e)); cbn; lia. }
        assert (Bp : kvbd (beval sg kzb) (beval sg (flat se)) pairs).
        { intros [k0 v0] Hin. unfold pairs in Hin. apply in_flat_map in Hin as [sv [Hsv Hin]].
          destruct (ceval_list sv (map (cexp cx) (head_args r))) as [k1|] eqn:E1; [| contradiction].
          destruct (ceval sv (cexp cx e)) as [v1|] eqn:E2; [| contradiction].
          destruct Hin as [Eq | []]. injection Eq as <- <-. cbn [fst snd].
          split; [apply (proj2 (Hd sv Hsv) k1 E1) | apply (proj2 (He2 sv Hsv) v1 E2)]. }
        assert (Lg : logk (length pairs) <= beval sg lg).
        { eapply Nat.le_trans; [apply logk_mono; eapply Nat.le_trans; [exact Lpairs | exact Rl] | exact Hlg]. }
        pose proof (apply_agg_c_le _ _ pairs Bp) as Ag.
        assert (Ag' : apply_agg_c pairs <= 20 * (beval sg kzb + beval sg (flat se) + 2) * beval sg lg * (beval sg sb + 1)).
        { eapply Nat.le_trans; [exact Ag |].
          apply Nat.mul_le_mono; [apply Nat.mul_le_mono_l; exact Lg | lia]. }
        assert (Hsum : list_sum (map (fun sv => 3 + ceval_list_c sv (map (cexp cx) (head_args r)) + ccost sv (cexp cx e)) sl) <=
                       length sl * (4 + beval sg argc + K * beval sg ce)).
        { apply list_sum_mul_le. intros sv Hin. unfold ceval_list_c.
          pose proof (proj1 (Hd sv Hin)). pose proof (proj1 (He2 sv Hin)). lia. }
        assert (length sl * (4 + beval sg argc + K * beval sg ce) <= beval sg sb * (4 + beval sg argc + K * beval sg ce))
          by (apply Nat.mul_le_mono_r; exact Rl).
        split; [| split].
        * unfold heads_out_c. cbn [pr_agg pr_args]. fold pairs.
          cbn [beval]. destruct (rp_empty (resolve_plan m p)); lia.
        * destruct (head_args r) as [|a0 l0] eqn:Hha.
          { unfold compile_rule in Hg0. rewrite Hcb in Hg0. unfold plan_out in Hg0. rewrite Hcp, Ha in Hg0.
            try rewrite Hha in Hg0. cbn [beval]. exact (Hg0 e eq_refl eq_refl eq_refl). }
          match goal with |- length ?X <= _ =>
            assert (Hks2 : forall x, key_src r = Some x -> length X <= beval sg (ct x)) end.
          { intros x Hks. unfold compile_rule in Hgc. rewrite Hcb in Hgc. unfold plan_out in Hgc. rewrite Hcp, Ha in Hgc.
            try rewrite Hha in Hgc. first [exact (Hgc x e eq_refl eq_refl Hks) | exact (Hgc x e eq_refl Hks eq_refl) | exact (Hgc x e Hks eq_refl eq_refl)]. }
          destruct l0 as [|a1 l1].
          { destruct (csrc r 0) as [[x j]|] eqn:Hcs.
            { unfold compile_rule in Hgd. rewrite Hcb in Hgd. unfold plan_out in Hgd. rewrite Hcp, Ha in Hgd.
              try rewrite Hha in Hgd. first [exact (Hgd e x j eq_refl eq_refl eq_refl Hcs) | exact (Hgd e x j eq_refl eq_refl eq_refl eq_refl)]. }
            destruct (key_src r) as [x|] eqn:Hks; [first [exact (Hks2 x Hks) | exact (Hks2 x eq_refl)] |].
            destruct (rp_empty (resolve_plan m p)); [cbn; lia |]. unfold heads_out. cbn [pr_agg pr_args pr_head].
            fold pairs. pose proof (apply_agg_length (head r) pairs). lia. }
          destruct (key_src r) as [x|] eqn:Hks; [first [exact (Hks2 x Hks) | exact (Hks2 x eq_refl)] |].
          destruct (rp_empty (resolve_plan m p)); [cbn; lia |]. unfold heads_out. cbn [pr_agg pr_args pr_head].
          fold pairs. pose proof (apply_agg_length (head r) pairs). lia.
        * intros f Hin. destruct (rp_empty (resolve_plan m p)); [contradiction |].
          unfold heads_out in Hin. cbn [pr_agg pr_args pr_head] in Hin. fold pairs in Hin.
          destruct (apply_agg_out (head r) pairs f Hin) as [Ef [k0 [l0 [Es [[v0 Hk0] [Hl0 Ll0]]]]]].
          split; [exact Ef |]. rewrite Es. rewrite length_app. cbn [length].
          unfold pairs in Hk0. apply in_flat_map in Hk0 as [sv [Hsv Hk0]].
          destruct (ceval_list sv (map (cexp cx) (head_args r))) as [k1|] eqn:E1; [| contradiction].
          destruct (ceval sv (cexp cx e)) as [v1|] eqn:E2; [| contradiction].
          destruct Hk0 as [Eq | []]. injection Eq as <- <-.
          destruct (proj2 (Hd sv Hsv) k1 E1) as [Lk [Vk _]].
          split; [lia |].
          split; [| split; [intros k v Hkk Hlt; rewrite nth_error_app1 in Hkk by lia; exact (Hcol sv Hsv k1 E1 k v Hkk) |
                            split; [intros Hn; try rewrite Ha in Hn; discriminate |]]].
          2: { intros v Hv. rewrite nth_error_app2 in Hv by lia. rewrite <- Lk, Nat.sub_diag in Hv. cbn [nth_error] in Hv.
               injection Hv as <-. unfold racol. rewrite Ha, Hg1, He. cbn [fits]. rewrite vlist_ltv. split; [rewrite Hrs; lia |].
               intros w Hw. apply Hl0 in Hw. apply in_map_iff in Hw as [[kk vv] [<- Hw]]. cbn [snd].
               unfold pairs in Hw. apply in_flat_map in Hw as [sv' [Hsv' Hw]].
               destruct (ceval_list sv' (map (cexp cx) (head_args r))); [| contradiction].
               destruct (ceval sv' (cexp cx e)) as [v3|] eqn:E3; [| contradiction].
               destruct Hw as [Eq | []]. injection Eq as _ <-. exact (He3 sv' Hsv' v3 E3). }
          rewrite vlsize_app1. destruct (proj2 (Hd sv Hsv) k1 E1) as [_ [_ Rk]].
          assert (Vl : vbd (beval sg (flat se)) l0).
          { intros w Hw. apply Hl0 in Hw. apply in_map_iff in Hw as [[kk vv] [<- Hw]]. apply (Bp _ Hw). }
          pose proof (list_to_value_size _ l0 Vl).
          assert (length l0 * (beval sg (flat se) + 1) <= beval sg sb * (1 + beval sg (flat se)))
            by (rewrite Nat.add_comm; apply Nat.mul_le_mono_r; lia).
          cbn [beval] in *. lia.
      + injection Hb as <- <- <-. cbn [option_map].
        assert (Hsum : list_sum (map (fun sv => 2 + ceval_list_c sv (map (cexp cx) (head_args r))) sl) <=
                       length sl * (3 + beval sg argc)).
        { apply list_sum_mul_le. intros sv Hin. unfold ceval_list_c. pose proof (proj1 (Hd sv Hin)). lia. }
        assert (length sl * (3 + beval sg argc) <= beval sg sb * (3 + beval sg argc)) by (apply Nat.mul_le_mono_r; exact Rl).
        split; [| split].
        * unfold heads_out_c. cbn [pr_agg pr_args]. cbn [beval]. destruct (rp_empty (resolve_plan m p)); lia.
        * destruct (rp_empty (resolve_plan m p)); [cbn; lia |]. unfold heads_out. cbn [pr_agg pr_args pr_head].
          rewrite length_flat_map. eapply Nat.le_trans; [apply list_sum_mul_le with (k := 1) | lia].
          intros sv _. destruct (ceval_list sv (map (cexp cx) (head_args r))); cbn; lia.
        * intros f Hin. destruct (rp_empty (resolve_plan m p)); [contradiction |].
          unfold heads_out in Hin. cbn [pr_agg pr_args pr_head] in Hin.
          apply in_flat_map in Hin as [sv [Hsv Hin]].
          destruct (ceval_list sv (map (cexp cx) (head_args r))) as [vs|] eqn:E1; [| contradiction].
          destruct Hin as [<- | []]. cbn [fst snd].
          destruct (proj2 (Hd sv Hsv) vs E1) as [Lv [_ Vv]]. split; [reflexivity |]. split; [lia |].
          split; [exact Vv | split; [intros k v Hkk _; exact (Hcol sv Hsv vs E1 k v Hkk) | split; [intros _; exact Lv |]]].
          intros v Hv. rewrite <- Lv, (proj2 (nth_error_None _ _) (le_n _)) in Hv. discriminate.
  Qed.
End RuleThm.
