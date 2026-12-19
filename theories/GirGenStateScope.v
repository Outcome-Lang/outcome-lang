(** * Global scope of generated replacement-state computations *)
From Stdlib Require Import List Bool Lia PeanoNat.
From OC Require Import Types Order Expr Rules Plan Gir GirGen GirFuseView GirWasmGlobalFrame.
Import ListNotations.
Set Default Timeout 30.

Definition scoped_ctx limit C :=
  forall r i, tabof C r = Some i -> Nat.ltb i limit = true.

Section Scope.
Variable limit : nat.

Lemma scope_bin : forall o a b, (globals_below limit) a = true -> (globals_below limit) b = true ->
  (globals_below limit) (XPrim (PBin o) [a; b]) = true.
Proof. intros o a b A B. destruct o; cbn [globals_below gok  forallb]; rewrite A, B; reflexivity. Qed.

Lemma scope_arith_part : forall e, (globals_below limit) e = true ->
  forallb (globals_below limit) (snd (arith_part e)) = true.
Proof.
  intros e H. unfold arith_part, as_arith.
  destruct e; try (cbn [snd forallb]; rewrite H; reflexivity).
  destruct p; try (cbn [snd forallb]; rewrite H; reflexivity).
  - match type of H with context [XPrim _ ?es] => destruct es as [|a [|b [|z es]]] end;
      try (cbn [snd forallb]; rewrite H; reflexivity).
    match goal with |- context [is_arith ?o] => destruct (is_arith o) eqn:E;
      [destruct o | cbn [snd forallb]; rewrite H; reflexivity] end;
      cbn [is_arith] in E; try discriminate;
      cbn [globals_below gok  forallb] in H |- *; exact H.
  - exact H.
Qed.

Lemma cg_expr_scope : forall e ns pos x,
  cg_expr ns pos e = Some x -> (globals_below limit) x = true.
Proof.
  induction e as [i| |v|o a IHa|o a IHa b IHb|a IHa b IHb|a IHa|a IHa|a IHa|a IHa|
    a IHa l IHl r IHr|a IHa b IHb c IHc|a IHa b IHb| |a IHa b IHb|a IHa b IHb c IHc];
    intros ns pos x H; cbn [cg_expr] in H;
    repeat match type of H with
    | context [cg_expr ?ns ?pos ?e] =>
        let E := fresh "E" in destruct (cg_expr ns pos e) eqn:E; [| discriminate]
    | context [enc ?v] => destruct (enc v); [| discriminate]
    end; cbn [obind] in H; injection H as <-;
    try (cbn [globals_below gok  forallb]; rewrite ?andb_true_r; eauto);
    try solve [repeat rewrite andb_true_iff; repeat split; eauto].
  - destruct (Nat.ltb i ns); reflexivity.
  - assert (A : (globals_below limit) g = true) by (eapply IHa; eassumption).
    assert (B : (globals_below limit) g0 = true) by (eapply IHb; eassumption).
    destruct (is_arith o); [destruct (as_arith g), (as_arith g0) |];
      try (apply scope_bin; assumption);
      cbn [globals_below gok ]; rewrite forallb_app;
      rewrite (scope_arith_part _ A), (scope_arith_part _ B); reflexivity.
Qed.

Lemma cg_ce_scope : forall ns pos e x, cg_ce ns pos e = Some x -> (globals_below limit) x = true.
Proof. intros. eapply cg_expr_scope; exact H. Qed.

Lemma scope_all_some : forall A (f : A -> option ge) xs es,
  (forall x e, f x = Some e -> (globals_below limit) e = true) ->
  all_some (map f xs) = Some es -> forallb (globals_below limit) es = true.
Proof.
  intros A f xs. induction xs as [|x xs IH]; intros es Good H; cbn in H.
  - injection H as <-. reflexivity.
  - destruct (f x) as [e|] eqn:E; [| discriminate].
    destruct (all_some (map f xs)) as [ys|] eqn:Ey; [| discriminate].
    injection H as <-. cbn [forallb]. rewrite (Good _ _ E), (IH _ Good eq_refl). reflexivity.
Qed.

Lemma key_code_scope : forall ns ks k, key_code ns ks = Some (Some k) -> (globals_below limit) k = true.
Proof.
  intros ns [|[i key] ks] k H; [discriminate |].
  destruct i; destruct key; destruct ks; cbn [key_code] in H; try discriminate.
  - match type of H with context [enc ?v] => destruct (enc v) end;
      [injection H as <-; reflexivity | discriminate].
  - injection H as <-. match goal with |- context [Nat.ltb ?j ns] => destruct (Nat.ltb j ns) end; reflexivity.
Qed.

Lemma cg_cols_scope : forall os n i nb ns off fl sc x,
  (forall j, (globals_below limit) (fl j) = true) -> (forall j, (globals_below limit) (sc j) = true) ->
  cg_cols n i nb ns off os fl sc = Some x -> (globals_below limit) x = true.
Proof.
  induction os as [|o os IH]; intros n i nb ns off fl sc x F C H.
  - cbn [cg_cols] in H. injection H as <-. apply C.
  - destruct o; cbn [cg_cols] in H;
      repeat match type of H with
      | context [enc ?v] => destruct (enc v); [| discriminate]
      | context [cg_cols ?n ?i ?nb ?ns ?off ?os ?fl ?sc] =>
          let E := fresh "E" in let A := fresh "A" in
          destruct (cg_cols n i nb ns off os fl sc) as [xr|] eqn:E;
          [pose proof (IH _ _ _ _ _ _ _ _ F C E) as A | discriminate]
      end; cbn [obind] in H; injection H as <-.
    all: repeat match goal with |- context [if ?b then _ else _] => destruct b end;
      cbn [globals_below gok  forallb]; rewrite ?F, ?andb_true_r;
      repeat rewrite andb_true_iff; repeat split; eauto.
Qed.

Lemma scope_vars : forall A (f : A -> nat) xs, forallb (globals_below limit) (map (fun x => XVar (f x)) xs) = true.
Proof. intros A f xs. induction xs; cbn; auto. Qed.

Lemma cg_plan_scope : forall p C ns hd x,
  scoped_ctx limit C ->
  (forall n e, hd n = Some e -> (globals_below limit) e = true) ->
  cg_plan C ns p hd = Some x -> (globals_below limit) x = true.
Proof.
  induction p as [|a p IH]; intros C ns hd x Cscope Good H.
  - exact (Good _ _ H).
  - destruct a; cbn [cg_plan] in H;
      repeat (cbn [obind] in H; match type of H with
      | context [tabof ?C ?r] => let E := fresh "Et" in destruct (tabof C r) eqn:E; [pose proof (Cscope _ _ E) | discriminate]
      | context [tyof ?C ?r] => destruct (tyof C r); [| discriminate]
      | context [if ?b then None else _] => destruct b; [discriminate |]
      | context [cg_plan ?C ?n ?p ?hd] =>
          let E := fresh "Ep" in let A := fresh "Ap" in
          destruct (cg_plan C n p hd) eqn:E; [pose proof (IH _ _ _ _ Cscope Good E) as A | discriminate]
      | context [cg_ce ?n ?pos ?e] =>
          let E := fresh "Ee" in let A := fresh "Ae" in
          destruct (cg_ce n pos e) eqn:E; [pose proof (cg_ce_scope _ _ _ _ E) as A | discriminate]
      | context [cg_cols ?n ?i ?nb ?ns ?off ?os ?fl ?sc] =>
          let E := fresh "Ec" in let A := fresh "Ac" in
          destruct (cg_cols n i nb ns off os fl sc) as [xc|] eqn:E;
          [assert (A : (globals_below limit) xc = true) by
             (apply (cg_cols_scope os n i nb ns off fl sc xc); [intros; reflexivity |
                intros j; cbn [globals_below gok forallb]; rewrite ?forallb_app;
                repeat rewrite andb_true_iff; repeat split; try assumption; try reflexivity;
                apply forallb_forall; intros e He; apply in_map_iff in He as [z [<- _]]; reflexivity |
                exact E]) | discriminate]
      | context [key_code ?ns ?ks] =>
          let E := fresh "Ek" in destruct (key_code ns ks) as [[k|]|] eqn:E;
          [pose proof (key_code_scope _ _ _ E) | | discriminate]
      end); cbn [obind] in H.
    all: injection H as <-;
      cbn [cand_range bsearch globals_below gok forallb];
      rewrite ?scope_vars, ?andb_true_r; repeat rewrite andb_true_iff; auto.
Qed.

Timeout 300 Print Assumptions cg_expr_scope.
Timeout 300 Print Assumptions cg_cols_scope.
Timeout 300 Print Assumptions cg_plan_scope.

Lemma cg_rule_scope : forall C r e, scoped_ctx limit C -> cg_rule C r = Some e -> (globals_below limit) e = true.
Proof.
  intros C r e Cscope H. unfold cg_rule in H.
  destruct (gbody sel0 [] (body r)) as [p cx].
  destruct (tyof C (head r)) as [ts|]; [| discriminate]. cbn [obind] in H.
  destruct (ragg r) as [v|].
  - destruct (negb (Nat.eqb (S (List.length (head_args r))) (List.length ts))); [discriminate |].
    destruct (cg_plan C 0 p _) as [pc|] eqn:Ep; [| discriminate].
    assert (P : (globals_below limit) pc = true).
    { eapply cg_plan_scope; [exact Cscope | | exact Ep]. intros n x E.
      cbn beta in E. match type of E with context [all_some ?xs] =>
        destruct (all_some xs) as [ks|] eqn:Ek end; [| discriminate].
      destruct (cg_ce n S (Plan.cexp cx v)) as [vv|] eqn:Ev; [| discriminate].
      cbn [obind] in E. injection E as <-.
      cbn [globals_below gok forallb]. rewrite (cg_ce_scope _ _ _ _ Ev), !andb_true_r.
      eapply scope_all_some; [intros; eapply cg_ce_scope; eassumption | exact Ek]. }
    cbn [obind] in H. injection H as <-.
    cbn [rows_of_groups group_code globals_below gok forallb].
    rewrite P. cbn. rewrite forallb_app. cbn.
    rewrite !andb_true_r. apply forallb_forall. intros x Hx.
    apply in_map_iff in Hx as [i [<- _]]. reflexivity.
  - destruct (negb (Nat.eqb (List.length (head_args r)) (List.length ts))); [discriminate |].
    eapply cg_plan_scope; [exact Cscope | | exact H]. intros n x E.
    cbn beta in E. match type of E with context [all_some ?xs] =>
      destruct (all_some xs) as [args|] eqn:Ea end; [| discriminate].
    cbn [obind] in E. injection E as <-. cbn [globals_below gok forallb]. rewrite andb_true_r.
    eapply scope_all_some; [intros; eapply cg_ce_scope; eassumption | exact Ea].
Qed.

Lemma cg_merge_scope : forall rs ctx ts base e, (forall r, scoped_ctx limit (ctx r)) -> (globals_below limit) base = true ->
  cg_merge ctx ts rs base = Some e -> (globals_below limit) e = true.
Proof.
  induction rs as [|r rs IH]; intros ctx ts base e Cscope B H; cbn [cg_merge] in H.
  - injection H as <-. exact B.
  - destruct (cg_rule (ctx r) r) as [x|] eqn:E; [| discriminate]. cbn [obind] in H.
    eapply IH; [exact Cscope | | exact H]. cbn [globals_below gok  forallb].
    rewrite B, (cg_rule_scope _ _ _ (Cscope _) E). reflexivity.
Qed.

Lemma cg_head_scope : forall C rs h base e, scoped_ctx limit C -> (globals_below limit) base = true ->
  cg_head C rs h base = Some e -> (globals_below limit) e = true.
Proof.
  intros C rs h base e Cscope B H. unfold cg_head in H.
  destruct (tyof C h); [| discriminate]. cbn [obind] in H.
  destruct (cg_merge _ _ _ _) as [m|] eqn:E; [| discriminate].
  cbn [obind] in H. injection H as <-. cbn [globals_below gok  forallb].
  assert (Typed : globals_below limit (typed_empty_rows l m) = globals_below limit m)
    by (destruct m; reflexivity).
  rewrite Typed.
  rewrite (cg_merge_scope _ _ _ _ _ (fun _ => Cscope) B E). reflexivity.
Qed.


End Scope.

(** Context entries always name an already allocated global. The bodies
    of recursive strata may contain local global bindings; only the
    context exported to subsequent strata is needed here. *)
Lemma scoped_ctx_mono : forall n m C, n <= m ->
  scoped_ctx n C -> scoped_ctx m C.
Proof.
  intros n m C Le Bound r i E. apply Nat.ltb_lt.
  specialize (Bound r i E). apply Nat.ltb_lt in Bound. lia.
Qed.

Lemma scoped_ctx_set : forall n C r,
  scoped_ctx n C -> scoped_ctx (S n) (set_tab C r n).
Proof.
  intros n C r Bound x i E. cbn [tabof set_tab cc_tab lookup] in E.
  destruct (String.eqb x r).
  - injection E as <-. apply Nat.ltb_lt; lia.
  - exact (scoped_ctx_mono n (S n) C ltac:(lia) Bound x i E).
Qed.

Lemma cg_heads_context : forall hs C rs s s',
  scoped_ctx (gs_ng s) (gs_ctx s) ->
  cg_heads C rs hs s = Some s' ->
  scoped_ctx (gs_ng s') (gs_ctx s').
Proof.
  induction hs as [|h hs IH]; intros C rs s s' Bound Run; cbn [cg_heads] in Run.
  - injection Run as <-. exact Bound.
  - destruct (tabof C h); [| discriminate]. cbn [obind] in Run.
    destruct (cg_head _ _ _ _) as [d|]; [| discriminate]. cbn [obind] in Run.
    eapply IH; [| exact Run]. cbn [gs_ng gs_ctx]. apply scoped_ctx_set; exact Bound.
Qed.

Lemma cg_rec_context : forall fuel rs hs s s',
  scoped_ctx (gs_ng s) (gs_ctx s) ->
  cg_rec fuel rs hs s = Some s' ->
  scoped_ctx (gs_ng s') (gs_ctx s').
Proof.
  intros fuel rs hs s s' Bound Run. unfold cg_rec in Run.
  repeat (cbn [obind] in Run; match type of Run with
  | context [all_some ?xs] => destruct (all_some xs); [| discriminate]
  | context [sn_news ?a ?b ?c ?d ?e ?f] =>
      destruct (sn_news a b c d e f); [| discriminate]
  end).
  injection Run as <-.
  match goal with |- scoped_ctx (gs_ng (fold_left _ ?xs ?st)) _ =>
    assert (B : scoped_ctx (gs_ng st) (gs_ctx st))
      by (cbn [add_def gs_ng gs_ctx]; eapply scoped_ctx_mono; [| exact Bound]; lia);
    generalize B; generalize st; generalize xs
  end.
  intros entries. induction entries as [|hi rest IH]; intros st B0; cbn [fold_left]; [exact B0 |].
  apply IH. cbn [gs_ng gs_ctx]. apply scoped_ctx_set; exact B0.
Qed.

Lemma cg_strata_context : forall ss fuel s s',
  scoped_ctx (gs_ng s) (gs_ctx s) ->
  cg_strata fuel s ss = Some s' ->
  scoped_ctx (gs_ng s') (gs_ctx s').
Proof.
  induction ss as [|rs ss IH]; intros fuel s s' Bound Run; cbn [cg_strata] in Run.
  - injection Run as <-. exact Bound.
  - destruct (cg_stratum _ _ _) as [mid|] eqn:E; [| discriminate].
    cbn [obind] in Run. apply (IH fuel mid s'); [| exact Run].
    unfold cg_stratum in E. destruct (reads_own rs);
      [eapply cg_rec_context | eapply cg_heads_context]; eauto.
Qed.

Lemma lookup_value_in : forall A (xs : list (String.string * A)) r v,
  lookup xs r = Some v -> In v (map snd xs).
Proof.
  intros A xs. induction xs as [|[r0 v0] xs IH]; intros r v E; [discriminate |].
  cbn [lookup] in E. destruct (String.eqb r r0).
  - injection E as <-. left; reflexivity.
  - right; eapply IH; exact E.
Qed.

Lemma initial_context_scope : forall R tys start,
  scoped_ctx (start + List.length R) (mk_cctx (combine R (seq start (List.length R))) tys).
Proof.
  intros R tys start r i E. apply Nat.ltb_lt.
  apply lookup_value_in in E. cbn [cc_tab] in E.
  assert (In i (seq start (List.length R))).
  { apply in_map_iff in E as [[x y] [Eq InPair]]. cbn in Eq. subst y.
    apply in_combine_r in InPair. exact InPair. }
  apply in_seq in H. lia.
Qed.

Timeout 300 Print Assumptions cg_head_scope.
Timeout 300 Print Assumptions cg_strata_context.

Definition next_is_global (x : ge * (ge * ge)) : Prop :=
  match fst x with XGlob _ => True | _ => False end.

Definition replacement_def C rs i d (x : ge * (ge * ge)) : Prop :=
  exists h old ts, tyof C h = Some ts /\ cg_head C rs h XNil = Some d /\
    x = (XGlob i,
      (dec_rows (XPrim (PMinusRows ts) [XPrim PToList [XGlob i]; XPrim PToList [XGlob old]]) ts,
       dec_rows (XPrim (PMinusRows ts) [XPrim PToList [XGlob old]; XPrim PToList [XGlob i]]) ts)).

Inductive replacement_defs C rs : nat -> list ge -> list (ge * (ge * ge)) -> Prop :=
| replacement_nil : forall i, replacement_defs C rs i [] []
| replacement_cons : forall i d ds x xs,
    replacement_def C rs i d x ->
    replacement_defs C rs (S i) ds xs ->
    replacement_defs C rs i (d :: ds) (x :: xs).

Lemma cgh_next_b_acc_prefix : forall use_ins hs C rs s acc s' nexts,
  cgh_next_b use_ins C rs hs s acc = Some (s', nexts) ->
  exists more, nexts = acc ++ more.
Proof.
  intros use_ins.
  induction hs as [|[h [old input]] hs IH]; intros C rs s acc s' nexts Run;
    cbn [cgh_next_b] in Run.
  - injection Run as <- <-. exists []; now rewrite app_nil_r.
  - destruct (tyof C h) as [ts|]; [| discriminate]. cbn [obind] in Run.
    destruct (use_ins && existsb (copy_n (List.length ts)) (rules_of rs h)).
    + destruct (cg_merge _ _ _ _) as [d|]; [| discriminate]. cbn [obind] in Run.
      destruct (IH _ _ _ _ _ _ Run) as [more E].
      rewrite <- app_assoc in E. eauto.
    + destruct (cg_head _ _ _ _) as [d|]; [| discriminate]. cbn [obind] in Run.
      destruct (IH _ _ _ _ _ _ Run) as [more E].
      rewrite <- app_assoc in E. eauto.
Qed.

Lemma cgh_next_acc_prefix : forall hs C rs s acc s' nexts,
  cgh_next C rs hs s acc = Some (s', nexts) ->
  exists more, nexts = acc ++ more.
Proof. exact (cgh_next_b_acc_prefix true). Qed.

(** A successful next-table list consisting only of globals cannot have
    taken an insertion branch. Each result names its own new definition. *)
Theorem cgh_next_b_replacements : forall use_ins hs C rs s acc s' nexts,
  cgh_next_b use_ins C rs hs s acc = Some (s', nexts) ->
  Forall next_is_global nexts ->
  exists ds xs,
    gs_defs s' = gs_defs s ++ ds /\
    gs_ng s' = gs_ng s + List.length ds /\
    gs_ctx s' = gs_ctx s /\ nexts = acc ++ xs /\
    replacement_defs C rs (gs_ng s) ds xs.
Proof.
  intros use_ins.
  induction hs as [|[h [old input]] hs IH]; intros C rs s acc s' nexts Run Globals;
    cbn [cgh_next_b] in Run.
  - injection Run as <- <-. exists [], []. rewrite !app_nil_r, Nat.add_0_r.
    repeat split; try reflexivity. constructor.
  - destruct (tyof C h) as [ts|] eqn:Ty; [| discriminate]. cbn [obind] in Run.
    destruct (use_ins && existsb (copy_n (List.length ts)) (rules_of rs h)).
    + destruct (cg_merge _ _ _ _) as [d|]; [| discriminate]. cbn [obind] in Run.
      destruct (cgh_next_b_acc_prefix _ _ _ _ _ _ _ _ Run) as [more E].
      rewrite E, Forall_app in Globals. destruct Globals as [Globals _].
      rewrite Forall_app in Globals. destruct Globals as [_ Globals].
      inversion Globals as [|x xs Bad _]. contradiction Bad.
    + destruct (cg_head C rs h XNil) as [d|] eqn:Def; [| discriminate]. cbn [obind] in Run.
      destruct (IH _ _ _ _ _ _ Run Globals) as (ds & xs & Ds & Ng & Ctx & Next & Defs).
      eexists (d :: ds), (_ :: xs). cbn [add_def gs_defs gs_ng gs_ctx] in *.
      split; [rewrite Ds, <- app_assoc; reflexivity |].
      split; [cbn; lia |]. split; [exact Ctx |].
      split; [rewrite Next, <- app_assoc; reflexivity |].
      constructor; [exists h, old, ts; auto | exact Defs].
Qed.

Theorem cgh_next_replacements : forall hs C rs s acc s' nexts,
  cgh_next C rs hs s acc = Some (s', nexts) ->
  Forall next_is_global nexts ->
  exists ds xs,
    gs_defs s' = gs_defs s ++ ds /\
    gs_ng s' = gs_ng s + List.length ds /\
    gs_ctx s' = gs_ctx s /\ nexts = acc ++ xs /\
    replacement_defs C rs (gs_ng s) ds xs.
Proof. exact (cgh_next_b_replacements true). Qed.

Lemma replacement_defs_scope : forall limit C rs start ds xs,
  scoped_ctx limit C -> replacement_defs C rs start ds xs ->
  forallb (globals_below limit) ds = true.
Proof.
  intros limit C rs start ds xs Scope Defs. induction Defs as [i|i d ds x xs Def Defs IH].
  - reflexivity.
  - destruct Def as (h & old & ts & Ty & Hd & Ex).
    cbn [forallb]. rewrite IH, (cg_head_scope limit C rs h XNil d Scope eq_refl Hd). reflexivity.
Qed.

Lemma replacement_defs_tables : forall C rs start ds xs,
  replacement_defs C rs start ds xs ->
  map fst xs = map XGlob (seq start (List.length ds)).
Proof.
  intros C rs start ds xs Defs. induction Defs as [i|i d ds x xs Def Defs IH].
  - reflexivity.
  - destruct Def as (h & old & ts & Ty & Hd & ->). cbn [map fst List.length seq].
    rewrite IH. reflexivity.
Qed.

Timeout 300 Print Assumptions cgh_next_replacements.
Timeout 300 Print Assumptions replacement_defs_scope.


