(** * Discharging the carried step obligations

    Generator and compiler facts live here independently of the assembly
    Section, so that the assembly can consume them without an import cycle. *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From OC Require Import Types Order Expr Rules Plan Gir GirGen GirCarried
  GirFrame WasmSub WasmCodec GirWasm GirWasmProof GirWasmFrag GirWasmSim
  GirWasmSimAll GirWasmPrimAll GirWasmCons.
Import ListNotations.
Set Default Timeout 20.

Lemma okA_bin : forall o a b, okA a = true -> okA b = true ->
  okA (XPrim (PBin o) [a; b]) = true.
Proof. intros o a b A B. destruct o; cbn [okA prim_okA2 prim_okA forallb]; rewrite A, B; reflexivity. Qed.

Lemma okA_arith_part : forall e, okA e = true ->
  forallb okA (snd (arith_part e)) = true.
Proof.
  intros e H. unfold arith_part, as_arith.
  destruct e; try (cbn [snd forallb]; rewrite H; reflexivity).
  destruct p; try (cbn [snd forallb]; rewrite H; reflexivity).
  - match type of H with context [XPrim _ ?es] => destruct es as [|a [|b [|z es]]] end;
      try (cbn [snd forallb]; rewrite H; reflexivity).
    match goal with |- context [is_arith ?o] => destruct (is_arith o) eqn:E;
      [destruct o | cbn [snd forallb]; rewrite H; reflexivity] end;
      cbn [is_arith] in E; try discriminate;
      cbn [okA prim_okA2 prim_okA forallb] in H |- *; exact H.
  - exact H.
Qed.

Lemma cg_expr_okA : forall e ns pos x,
  cg_expr ns pos e = Some x -> okA x = true.
Proof.
  induction e as [i| |v|o a IHa|o a IHa b IHb|a IHa b IHb|a IHa|a IHa|a IHa|a IHa|
    a IHa l IHl r IHr|a IHa b IHb c IHc|a IHa b IHb| |a IHa b IHb|a IHa b IHb c IHc];
    intros ns pos x H; cbn [cg_expr] in H;
    repeat match type of H with
    | context [cg_expr ?ns ?pos ?e] =>
        let E := fresh "E" in destruct (cg_expr ns pos e) eqn:E; [| discriminate]
    | context [enc ?v] => destruct (enc v); [| discriminate]
    end; cbn [obind] in H; injection H as <-;
    try (cbn [okA prim_okA2 prim_okA forallb]; rewrite ?andb_true_r; eauto);
    try solve [repeat rewrite andb_true_iff; repeat split; eauto].
  - destruct (Nat.ltb i ns); reflexivity.
  - assert (A : okA g = true) by (eapply IHa; eassumption).
    assert (B : okA g0 = true) by (eapply IHb; eassumption).
    destruct (is_arith o); [destruct (as_arith g), (as_arith g0) |];
      try (apply okA_bin; assumption);
      cbn [okA prim_okA2 prim_okA]; rewrite forallb_app;
      rewrite (okA_arith_part _ A), (okA_arith_part _ B); reflexivity.
Qed.

Lemma cg_ce_okA : forall ns pos e x, cg_ce ns pos e = Some x -> okA x = true.
Proof. intros. eapply cg_expr_okA; exact H. Qed.

Lemma okA_all_some : forall A (f : A -> option ge) xs es,
  (forall x e, f x = Some e -> okA e = true) ->
  all_some (map f xs) = Some es -> forallb okA es = true.
Proof.
  intros A f xs. induction xs as [|x xs IH]; intros es Good H; cbn in H.
  - injection H as <-. reflexivity.
  - destruct (f x) as [e|] eqn:E; [| discriminate].
    destruct (all_some (map f xs)) as [ys|] eqn:Ey; [| discriminate].
    injection H as <-. cbn [forallb]. rewrite (Good _ _ E), (IH _ Good eq_refl). reflexivity.
Qed.

Lemma key_code_okA : forall ns ks k, key_code ns ks = Some (Some k) -> okA k = true.
Proof.
  intros ns [|[i key] ks] k H; [discriminate |].
  destruct i; destruct key; destruct ks; cbn [key_code] in H; try discriminate.
  - match type of H with context [enc ?v] => destruct (enc v) end;
      [injection H as <-; reflexivity | discriminate].
  - injection H as <-. match goal with |- context [Nat.ltb ?j ns] => destruct (Nat.ltb j ns) end; reflexivity.
Qed.

Lemma cg_cols_okA : forall os n i nb ns off fl sc x,
  (forall j, okA (fl j) = true) -> (forall j, okA (sc j) = true) ->
  cg_cols n i nb ns off os fl sc = Some x -> okA x = true.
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
      cbn [okA prim_okA2 prim_okA forallb]; rewrite ?F, ?andb_true_r;
      repeat rewrite andb_true_iff; repeat split; eauto.
Qed.

Lemma okA_vars : forall A (f : A -> nat) xs, forallb okA (map (fun x => XVar (f x)) xs) = true.
Proof. intros A f xs. induction xs; cbn; auto. Qed.

Lemma cg_plan_okA : forall p C ns hd x,
  (forall n e, hd n = Some e -> okA e = true) ->
  cg_plan C ns p hd = Some x -> okA x = true.
Proof.
  induction p as [|a p IH]; intros C ns hd x Good H.
  - exact (Good _ _ H).
  - destruct a; cbn [cg_plan] in H;
      repeat (cbn [obind] in H; match type of H with
      | context [tabof ?C ?r] => destruct (tabof C r); [| discriminate]
      | context [tyof ?C ?r] => destruct (tyof C r); [| discriminate]
      | context [if ?b then None else _] => destruct b; [discriminate |]
      | context [cg_plan ?C ?n ?p ?hd] =>
          let E := fresh "Ep" in let A := fresh "Ap" in
          destruct (cg_plan C n p hd) eqn:E; [pose proof (IH _ _ _ _ Good E) as A | discriminate]
      | context [cg_ce ?n ?pos ?e] =>
          let E := fresh "Ee" in let A := fresh "Ae" in
          destruct (cg_ce n pos e) eqn:E; [pose proof (cg_ce_okA _ _ _ _ E) as A | discriminate]
      | context [cg_cols ?n ?i ?nb ?ns ?off ?os ?fl ?sc] =>
          let E := fresh "Ec" in let A := fresh "Ac" in
          destruct (cg_cols n i nb ns off os fl sc) as [xc|] eqn:E;
          [assert (A : okA xc = true) by
             (apply (cg_cols_okA os n i nb ns off fl sc xc); [intros; reflexivity |
                intros j; cbn [okA forallb]; rewrite ?forallb_app;
                repeat rewrite andb_true_iff; repeat split; try assumption; try reflexivity;
                apply forallb_forall; intros e He; apply in_map_iff in He as [z [<- _]]; reflexivity |
                exact E]) | discriminate]
      | context [key_code ?ns ?ks] =>
          let E := fresh "Ek" in destruct (key_code ns ks) as [[k|]|] eqn:E;
          [pose proof (key_code_okA _ _ _ E) | | discriminate]
      end); cbn [obind] in H.
    all: injection H as <-;
      cbn [cand_range bsearch okA prim_okA2 prim_okA forallb];
      rewrite ?okA_vars, ?andb_true_r; repeat rewrite andb_true_iff; auto.
Qed.

Timeout 300 Print Assumptions cg_expr_okA.
Timeout 300 Print Assumptions cg_cols_okA.
Timeout 300 Print Assumptions cg_plan_okA.

Lemma cg_rule_okA : forall C r e, cg_rule C r = Some e -> okA e = true.
Proof.
  intros C r e H. unfold cg_rule in H.
  destruct (gbody sel0 [] (body r)) as [p cx].
  destruct (tyof C (head r)) as [ts|]; [| discriminate]. cbn [obind] in H.
  destruct (ragg r) as [v|].
  - destruct (negb (Nat.eqb (S (List.length (head_args r))) (List.length ts))); [discriminate |].
    destruct (cg_plan C 0 p _) as [pc|] eqn:Ep; [| discriminate].
    assert (P : okA pc = true).
    { eapply cg_plan_okA; [| exact Ep]. intros n x E.
      cbn beta in E. match type of E with context [all_some ?xs] =>
        destruct (all_some xs) as [ks|] eqn:Ek end; [| discriminate].
      destruct (cg_ce n S (Plan.cexp cx v)) as [vv|] eqn:Ev; [| discriminate].
      cbn [obind] in E. injection E as <-.
      cbn [okA forallb]. rewrite (cg_ce_okA _ _ _ _ Ev), !andb_true_r.
      eapply okA_all_some; [intros; eapply cg_ce_okA; eassumption | exact Ek]. }
    cbn [obind] in H. injection H as <-.
    cbn [rows_of_groups group_code okA prim_okA2 prim_okA forallb].
    rewrite P. cbn. rewrite forallb_app. cbn.
    rewrite !andb_true_r. apply forallb_forall. intros x Hx.
    apply in_map_iff in Hx as [i [<- _]]. reflexivity.
  - destruct (negb (Nat.eqb (List.length (head_args r)) (List.length ts))); [discriminate |].
    eapply cg_plan_okA; [| exact H]. intros n x E.
    cbn beta in E. match type of E with context [all_some ?xs] =>
      destruct (all_some xs) as [args|] eqn:Ea end; [| discriminate].
    cbn [obind] in E. injection E as <-. cbn [okA forallb]. rewrite andb_true_r.
    eapply okA_all_some; [intros; eapply cg_ce_okA; eassumption | exact Ea].
Qed.

Lemma cg_merge_okA : forall rs ctx ts base e, okA base = true ->
  cg_merge ctx ts rs base = Some e -> okA e = true.
Proof.
  induction rs as [|r rs IH]; intros ctx ts base e B H; cbn [cg_merge] in H.
  - injection H as <-. exact B.
  - destruct (cg_rule (ctx r) r) as [x|] eqn:E; [| discriminate]. cbn [obind] in H.
    eapply IH; [| exact H]. cbn [okA prim_okA2 prim_okA forallb].
    rewrite B, (cg_rule_okA _ _ _ E). reflexivity.
Qed.

Lemma cg_head_okA : forall C rs h base e, okA base = true ->
  cg_head C rs h base = Some e -> okA e = true.
Proof.
  intros C rs h base e B H. unfold cg_head in H.
  destruct (tyof C h); [| discriminate]. cbn [obind] in H.
  destruct (cg_merge _ _ _ _) as [m|] eqn:E; [| discriminate].
  cbn [obind] in H. injection H as <-. cbn [okA prim_okA2 prim_okA forallb].
  assert (Typed : okA (typed_empty_rows l m) = okA m) by (destruct m; reflexivity).
  rewrite Typed.
  rewrite (cg_merge_okA _ _ _ _ _ B E). reflexivity.
Qed.

Lemma cg_heads_okA : forall hs C rs s s', forallb okA (gs_defs s) = true ->
  cg_heads C rs hs s = Some s' -> forallb okA (gs_defs s') = true.
Proof.
  induction hs as [|h hs IH]; intros C rs s s' Good H; cbn [cg_heads] in H.
  - injection H as <-. exact Good.
  - destruct (tabof C h); [| discriminate]. cbn [obind] in H.
    destruct (cg_head _ _ _ _) as [d|] eqn:E; [| discriminate]. cbn [obind] in H.
    eapply IH; [| exact H]. cbn [gs_defs]. rewrite forallb_app, Good.
    cbn [forallb]. rewrite (cg_head_okA _ _ _ (XPrim PToList [XGlob n]) _ eq_refl E). reflexivity.
Qed.

Lemma sn_news_okA : forall hs Cl Cn rs tabs first es,
  sn_news Cl Cn rs hs tabs first = Some es -> forallb okA es = true.
Proof.
  induction hs as [|h hs IH]; intros Cl Cn rs [|t tabs] first es H; cbn [sn_news] in H; try discriminate.
  - injection H as <-. reflexivity.
  - destruct (tyof Cn h); [| discriminate]. cbn [obind] in H.
    destruct (cg_merge _ _ _ _) as [outs|] eqn:E; [| discriminate]. cbn [obind] in H.
    destruct (sn_news _ _ _ _ _ _) as [rest|] eqn:Er; [| discriminate].
    cbn [obind] in H. injection H as <-.
    cbn [okA prim_okA2 prim_okA forallb]. rewrite (cg_merge_okA _ _ _ XNil _ eq_refl E), (IH _ _ _ _ _ _ Er). reflexivity.
Qed.

Lemma lets_okA : forall ds b, forallb okA ds = true -> okA b = true -> okA (lets ds b) = true.
Proof.
  induction ds; intros b D B; cbn [lets okA forallb] in *; [exact B |].
  apply andb_true_iff in D as [A D]. rewrite A, (IHds b D B). reflexivity.
Qed.

Lemma any_new_okA : forall k j, okA (any_new k j) = true.
Proof. intros k j. induction j; cbn [any_new okA]; [reflexivity | rewrite IHj; reflexivity]. Qed.

Lemma round_tup_okA : forall k ts tabs, okA (round_tup k ts tabs) = true.
Proof.
  intros. cbn [round_tup okA forallb]. rewrite any_new_okA, forallb_app. cbn [andb].
  apply andb_true_iff. split; apply forallb_forall; intros x Hx;
    apply in_map_iff in Hx as [i [<- _]]; reflexivity.
Qed.

Lemma xglets_okA : forall n i b, okA b = true -> okA (xglets n i b) = true.
Proof. intros n i. induction i; intros b B; cbn [xglets okA]; [exact B | exact (IHi b B)]. Qed.

Lemma add_def_okA : forall s e, forallb okA (gs_defs s) = true -> okA e = true ->
  forallb okA (gs_defs (add_def s e)) = true.
Proof. intros s e D E. cbn [add_def gs_defs]. rewrite forallb_app, D. cbn [forallb]. rewrite E. reflexivity. Qed.

Lemma cg_rec_okA : forall fuel rs hs s s', forallb okA (gs_defs s) = true ->
  cg_rec fuel rs hs s = Some s' -> forallb okA (gs_defs s') = true.
Proof.
  intros fuel rs hs s s' Good H. unfold cg_rec in H.
  match type of H with context [all_some ?xs] => destruct (all_some xs) as [tabs|] end;
    [| discriminate]. cbn [obind] in H.
  match type of H with context [all_some ?xs] => destruct (all_some xs) as [tss|] end;
    [| discriminate]. cbn [obind] in H.
  match type of H with context [sn_news ?a ?b ?c ?d ?e ?f] =>
    destruct (sn_news a b c d e f) as [news1|] eqn:E1 end;
    [| discriminate]. cbn [obind] in H.
  match type of H with context [sn_news ?a ?b ?c ?d ?e ?f] =>
    destruct (sn_news a b c d e f) as [news|] eqn:E end;
    [| discriminate]. cbn [obind] in H.
  injection H as <-.
  assert (B : forallb okA (gs_defs (add_def (add_def s (lets news1 (round_tup (List.length hs) tss tabs)))
    (XWhile (XConst (GI (Z.of_nat (fuel - 1)))) (XGlob (gs_ng s))
      (XProj (S (List.length hs + List.length hs)) 0 (XVar 0))
      (xglets (List.length hs + List.length hs) (List.length hs + List.length hs)
        (lets news (round_tup (List.length hs) tss (List.seq (S (gs_ng s)) (List.length hs)))))))) = true).
  { apply add_def_okA.
    - apply add_def_okA; [exact Good |]. apply lets_okA; [eapply sn_news_okA; exact E1 | apply round_tup_okA].
    - cbn [okA]. apply xglets_okA, lets_okA; [eapply sn_news_okA; exact E | apply round_tup_okA]. }
  generalize B. match type of B with forallb okA (gs_defs ?st) = true => generalize st end.
  generalize (combine hs (List.seq 0 (List.length hs))).
  induction l as [|hi l IH]; intros st A; cbn [fold_left]; [exact A |].
  apply IH. cbn [gs_defs]. rewrite forallb_app, A. reflexivity.
Qed.

Lemma cg_strata_okA : forall ss fuel s s', forallb okA (gs_defs s) = true ->
  cg_strata fuel s ss = Some s' -> forallb okA (gs_defs s') = true.
Proof.
  induction ss as [|rs ss IH]; intros fuel s s' Good H; cbn [cg_strata] in H.
  - injection H as <-. exact Good.
  - destruct (cg_stratum _ _ _) as [sx|] eqn:E; [| discriminate]. cbn [obind] in H.
    apply (IH fuel sx s'); [| exact H]. unfold cg_stratum in E.
    destruct (reads_own rs); [eapply cg_rec_okA | eapply cg_heads_okA]; eauto.
Qed.

Timeout 300 Print Assumptions cg_strata_okA.

Definition next_okA (x : ge * (ge * ge)) := okA (fst x) && okA (fst (snd x)) && okA (snd (snd x)).

Lemma cgh_next_b_okA : forall use_ins hs C rs s acc s' nexts,
  forallb okA (gs_defs s) = true -> forallb next_okA acc = true ->
  cgh_next_b use_ins C rs hs s acc = Some (s', nexts) ->
  forallb okA (gs_defs s') = true /\ forallb next_okA nexts = true.
Proof.
  intros use_ins.
  induction hs as [|[h [c i]] hs IH]; intros C rs s acc s' nexts D A H.
  - cbn [cgh_next_b] in H. injection H as <- <-. auto.
  - cbn [cgh_next_b] in H. destruct (tyof C h) as [ts|]; [| discriminate]. cbn [obind] in H.
    destruct (use_ins && existsb (copy_n (List.length ts)) (rules_of rs h)).
    + destruct (cg_merge _ _ _ _) as [da|] eqn:E; [| discriminate]. cbn [obind] in H.
      eapply IH; [| | exact H].
      * apply add_def_okA; [exact D |].
        cbn [not_in mem_row rbsearch enc_rows okA prim_okA2 prim_okA forallb].
        rewrite (cg_merge_okA _ _ _ XNil _ eq_refl E). reflexivity.
      * rewrite forallb_app, A. reflexivity.
    + destruct (cg_head _ _ _ _) as [d|] eqn:E; [| discriminate]. cbn [obind] in H.
      eapply IH; [| | exact H].
      * apply add_def_okA; [exact D |]. exact (cg_head_okA _ _ _ XNil _ eq_refl E).
      * rewrite forallb_app, A. reflexivity.
Qed.

Lemma cgh_next_okA : forall hs C rs s acc s' nexts,
  forallb okA (gs_defs s) = true -> forallb next_okA acc = true ->
  cgh_next C rs hs s acc = Some (s', nexts) ->
  forallb okA (gs_defs s') = true /\ forallb next_okA nexts = true.
Proof. exact (cgh_next_b_okA true). Qed.

(** The generator never produces a malformed concatenation application.
    No semantic library premise is required for this syntactic fact. *)
Theorem genh_b_okA : forall use_ins fuel p g, genh_b use_ins fuel p = Some g ->
  forallb okA (gp_defs (gk_step g)) = true /\ okA (gp_main (gk_step g)) = true /\
  forallb okA (gp_defs (gk_load g)) = true /\ okA (gp_main (gk_load g)) = true /\
  forallb okA (gp_defs (gk_dump g)) = true /\ okA (gp_main (gk_dump g)) = true.
Proof.
  intros use_ins fuel p g H. unfold genh_b in H.
  destruct (negb _); [discriminate |].
  match type of H with context [all_some ?xs] => destruct (all_some xs) as [tys|] end;
    [| discriminate]. cbn [obind] in H.
  match type of H with context [all_some ?xs] => destruct (all_some xs) as [stys|] end;
    [| discriminate]. cbn [obind] in H.
  match type of H with context [all_some ?xs] => destruct (all_some xs) as [sins|] end;
    [| discriminate]. cbn [obind] in H.
  match type of H with context [cg_strata ?f ?s0 ?ss] =>
    assert (D0 : forallb okA (gs_defs s0) = true) by
      (cbn [gs_defs]; apply forallb_forall; intros e E;
       apply in_map_iff in E as [[r i] [<- _]];
       cbn [fst snd]; destruct (lookup tys r);
       [match goal with |- context [lookup ?idx r] => destruct (lookup idx r) end |]; reflexivity);
    destruct (cg_strata f s0 ss) as [s1|] eqn:Es; [| discriminate]
  end. cbn [obind] in H.
  pose proof (cg_strata_okA _ _ _ _ D0 Es) as D1.
  destruct (cgh_next_b _ _ _ _ _ _) as [[s2 nexts]|] eqn:En; [| discriminate]. cbn [obind] in H.
  match type of H with context [all_some ?xs] => destruct (all_some xs) as [outt|] end;
    [| discriminate]. cbn [obind] in H.
  injection H as <-. cbn [gk_step gk_load gk_dump gp_defs gp_main].
  destruct (cgh_next_b_okA _ _ _ _ _ [] _ _ D1 eq_refl En) as [D2 An].
  split; [exact D2 |]. split.
  - cbn [okA]. rewrite !forallb_app. repeat rewrite andb_true_iff; repeat split;
      apply forallb_forall; intros e E; apply in_map_iff in E as [x [<- Hx]].
    + reflexivity.
    + pose proof (proj1 (forallb_forall _ _) An x Hx) as Ax.
      unfold next_okA in Ax. apply andb_true_iff in Ax as [Ax _]. exact (proj2 (proj1 (andb_true_iff _ _) Ax)).
    + pose proof (proj1 (forallb_forall _ _) An x Hx) as Ax.
      exact (proj2 (proj1 (andb_true_iff _ _) Ax)).
    + pose proof (proj1 (forallb_forall _ _) An x Hx) as Ax.
      unfold next_okA in Ax. apply andb_true_iff in Ax as [Ax _]. exact (proj1 (proj1 (andb_true_iff _ _) Ax)).
  - split.
    + apply forallb_forall. intros e E. apply in_map_iff in E as [x [<- _]]. reflexivity.
    + split.
      * cbn [okA]. apply forallb_forall. intros e E. apply in_map_iff in E as [x [<- _]]. reflexivity.
      * split; [reflexivity |]. cbn [okA]. apply forallb_forall. intros e E.
        apply in_map_iff in E as [x [<- _]]. reflexivity.
Qed.

Theorem genh_okA : forall fuel p g, genh fuel p = Some g ->
  forallb okA (gp_defs (gk_step g)) = true /\ okA (gp_main (gk_step g)) = true /\
  forallb okA (gp_defs (gk_load g)) = true /\ okA (gp_main (gk_load g)) = true /\
  forallb okA (gp_defs (gk_dump g)) = true /\ okA (gp_main (gk_dump g)) = true.
Proof. exact (genh_b_okA true). Qed.

Corollary genh_checked_b_okA : forall use_ins fuel p g, genh_checked_b use_ins fuel p = Some g ->
  forallb okA (gp_defs (gk_step g)) = true /\ okA (gp_main (gk_step g)) = true /\
  forallb okA (gp_defs (gk_load g)) = true /\ okA (gp_main (gk_load g)) = true /\
  forallb okA (gp_defs (gk_dump g)) = true /\ okA (gp_main (gk_dump g)) = true.
Proof.
  intros use_ins fuel p g H. unfold genh_checked_b in H.
  destruct (genh_b use_ins fuel p) as [g'|] eqn:E; [| discriminate].
  destruct (_ && _); [| discriminate]. injection H as <-. exact (genh_b_okA _ _ _ _ E).
Qed.

Corollary genh_checked_okA : forall fuel p g, genh_checked fuel p = Some g ->
  forallb okA (gp_defs (gk_step g)) = true /\ okA (gp_main (gk_step g)) = true /\
  forallb okA (gp_defs (gk_load g)) = true /\ okA (gp_main (gk_load g)) = true /\
  forallb okA (gp_defs (gk_dump g)) = true /\ okA (gp_main (gk_dump g)) = true.
Proof. exact (genh_checked_b_okA true). Qed.

Timeout 300 Print Assumptions genh_okA.
Timeout 300 Print Assumptions genh_checked_okA.

From OC Require Import GirWasmTick GirWasmTickOut GirWasmFoot GirWasmCarried
  GirWasmCarriedTail GirWasmCarriedPrefix GirWasmCarriedEntry GirWasmCarriedLoad.

Lemma cexps_length : forall L db Gs Rs es c ts code c',
  cexps L db Gs Rs es c = Some (ts, code, c') -> List.length ts = List.length es.
Proof.
  intros L db Gs Rs es. induction es as [|e es IH]; intros c ts code c' H; cbn [cexps] in H.
  - injection H as <- <- <-. reflexivity.
  - destruct (GirWasm.cexp _ _ _ _ _ _) as [[[t ce] cx]|]; [| discriminate].
    destruct (cexps _ _ _ _ _ _) as [[[tr cr] cy]|] eqn:E; [| discriminate].
    injection H as <- <- <-. cbn. f_equal. exact (IH _ _ _ _ E).
Qed.

Lemma cdefs_ext_okA : forall L, lib_ok alloc L -> forall ds db Gs c Gs' code c',
  forallb okA ds = true -> cdefs L db Gs ds c = Some (Gs', code, c') -> ext c c'.
Proof.
  intros L Lib ds. induction ds as [|e ds IH]; intros db Gs c Gs' code c' Good H; cbn [cdefs] in H.
  - injection H as <- <- <-. apply ext_refl.
  - apply andb_true_iff in Good as [A Good].
    destruct (GirWasm.cexp _ _ _ _ _ _) as [[[t ce] cx]|] eqn:E; [| discriminate].
    destruct (fresh t cx) as [k cy] eqn:F.
    destruct (cdefs _ _ _ _ _) as [[[Gr cr] cz]|] eqn:Er; [| discriminate].
    injection H as <- <- <-.
    eapply ext_trans; [exact (proj1 (sim_all_ok L Lib db e A _ _ _ _ _ _ E)) |].
    eapply ext_trans; [| exact (IH _ _ _ _ _ _ Good Er)].
    unfold fresh in F. injection F as <- <-. apply ext_fresh.
Qed.

Lemma cexps_ext_okA : forall L, lib_ok alloc L -> forall es db Gs Rs c ts code c',
  forallb okA es = true -> cexps L db Gs Rs es c = Some (ts, code, c') -> ext c c'.
Proof.
  intros L Lib es. induction es as [|e es IH]; intros db Gs Rs c ts code c' Good H; cbn [cexps] in H.
  - injection H as <- <- <-. apply ext_refl.
  - apply andb_true_iff in Good as [A Good].
    destruct (GirWasm.cexp _ _ _ _ _ _) as [[[t ce] cx]|] eqn:E; [| discriminate].
    destruct (cexps _ _ _ _ _ _) as [[[tr cr] cy]|] eqn:Er; [| discriminate].
    injection H as <- <- <-.
    eapply ext_trans; [exact (proj1 (sim_all_ok L Lib db e A _ _ _ _ _ _ E)) |].
    exact (IH _ _ _ _ _ _ _ Good Er).
Qed.

(** Exact compiler equations, including the record construction and all
    scratch locals; this is a syntactic inversion, with no run premise. *)
Theorem cstep_split_code : forall L db pr ins sts outs es tables fn cE,
  gp_main pr = XTup (es ++ tables) -> List.length es = List.length outs ->
  GirWasm.cstep L db pr ins sts outs (mk_cst [] [] []) = Some (fn, cE) ->
  exists Gi ip c0 Gt tp ct ks c Gs cd c1 ts ce c2 tc cc cx mk cr kr c3 kf c4 epi kh c5 te
    kp c6 ke c7 kscan c8 kl c9 kd c10 kq,
  in_globals 0 ins (mk_cst [I32] [] []) = (Gi, ip, c0) /\
  tab_globals 0 sts c0 = (Gt, tp, ct) /\ fresh_i32s (List.length sts) ct = (ks, c) /\
  cdefs L db (Gi ++ Gt) (gp_defs pr) c = Some (Gs, cd, c1) /\
  cexps L db Gs [] es c1 = Some (ts, ce, c2) /\
  cexps L db Gs [] tables c2 = Some (tc, cc, cx) /\
  mk_record (ts ++ tc) cx = (mk, cr) /\
  fresh_vt I32 cr = (kr, c3) /\ fresh_vt I32 c3 = (kf, c4) /\
  rows_epi kr (ts ++ tc) outs c4 = Some (epi, kh, c5) /\
  tabs_out kr kf 0 tc (skipn (List.length outs) (offsets 0 (ts ++ tc))) = Some te /\
  fresh_vt I32 c5 = (kp, c6) /\ fresh_vt I32 c6 = (ke, c7) /\
  fresh_vt I32 c7 = (kscan, c8) /\ fresh_vt I32 c8 = (kl, c9) /\
  fresh_vt I32 c9 = (kd, c10) /\ fresh_vt I32 c10 = (kq, cE) /\
  List.length ts = List.length outs /\ List.length tc = List.length sts /\
  forallb (forallb flat_col) outs = true /\
  forallb tab_type_ok (combine tc sts) = true /\ forallb row_size_ok sts = true /\
  fn = mk_func [I32] [I32] (skipn 1 (c_locals cE))
    (ip ++ (tp ++ counts_pro 0 ks) ++ (cd ++ ce) ++
     (cc ++ mk ++ [ILocalSet kr; IConst I32 0; ILocalSet kf] ++ epi ++ te) ++
     [IGlobalGet 1; ILocalSet kd; IConst I32 0; ILocalSet kf;
      IGlobalGet 1; ILocalGet 0; IRel I32 RGtU; IIf None [IConst I32 1; ILocalSet kf] [];
      ILocalGet kf; IEqz I32;
      IIf None (keep_tabs kp ke kscan kl kd kf kq 0 tc sts) []] ++
     [ILocalGet kf; IIf None [IGlobalGet 0; IGlobalSet 1] [ILocalGet kd; IGlobalSet 1]; ILocalGet kh]).
Proof.
  intros L db pr ins sts outs es tables fn cE Main Len H. unfold GirWasm.cstep in H.
  cbn [c_data c_insts] in H.
  destruct (forallb (forallb flat_col) outs) eqn:Flat; [| discriminate].
  destruct (in_globals 0 ins (mk_cst [I32] [] [])) as [[Gi ip] c0] eqn:Ei.
  destruct (tab_globals 0 sts c0) as [[Gt tp] ct] eqn:Et.
  destruct (fresh_i32s (List.length sts) ct) as [ks c] eqn:Ek.
  destruct (cdefs _ _ _ _ _) as [[[Gs cd] c1]|] eqn:Ed; [| discriminate].
  rewrite Main in H. rewrite GirWasmWrites.cexp_tup in H.
  destruct (cexps _ _ _ _ _ _) as [[[allts allcode] cx]|] eqn:Ex; [| discriminate].
  destruct (mk_record allts cx) as [mk cr] eqn:Em.
  cbn beta iota zeta in H.
  destruct (Nat.eqb (List.length allts) (List.length outs + List.length sts) &&
    forallb tab_type_ok (combine (skipn (List.length outs) allts) sts) && forallb row_size_ok sts) eqn:Eq;
    [| discriminate].
  apply andb_true_iff in Eq as [Eq Rsz]. apply andb_true_iff in Eq as [Eq Tty].
  apply Nat.eqb_eq in Eq.
  destruct (fresh_vt I32 cr) as [kr c3] eqn:E3.
  destruct (fresh_vt I32 c3) as [kf c4] eqn:E4.
  destruct (rows_epi _ _ _ _) as [[[epi kh] c5]|] eqn:E5; [| discriminate].
  destruct (tabs_out _ _ _ _ _) as [te|] eqn:Ete; [| discriminate].
  destruct (fresh_vt I32 c5) as [kp c6] eqn:E6.
  destruct (fresh_vt I32 c6) as [ke c7] eqn:E7.
  destruct (fresh_vt I32 c7) as [kscan c8] eqn:E8.
  destruct (fresh_vt I32 c8) as [kl c9] eqn:E9.
  destruct (fresh_vt I32 c9) as [kd c10] eqn:E10.
  destruct (fresh_vt I32 c10) as [kq c11] eqn:E11.
  injection H as <- <-.
  destruct (cexps_app_inv _ _ _ _ _ _ _ _ _ _ Ex)
    as (ts & ce & c2 & tc & cc & Ee & Ec & -> & ->).
  assert (Lt : List.length ts = List.length outs) by (rewrite <- Len; exact (cexps_length _ _ _ _ _ _ _ _ _ Ee)).
  rewrite length_app in Eq.
  assert (Ltc : List.length tc = List.length sts) by lia.
  assert (Skip : skipn (List.length outs) (ts ++ tc) = tc).
  { rewrite <- Lt, skipn_app, skipn_all, Nat.sub_diag. reflexivity. }
  rewrite Skip in Ete, Tty |- *.
  exists Gi, ip, c0, Gt, tp, ct, ks, c, Gs, cd, c1, ts, ce, c2, tc, cc, cx,
    mk, cr, kr, c3, kf, c4, epi, kh, c5, te, kp, c6, ke, c7, kscan, c8, kl, c9, kd, c10, kq.
  repeat split; try eassumption.
  f_equal. rewrite <- !app_assoc. reflexivity.
Qed.

Timeout 300 Print Assumptions cstep_split_code.

Lemma cload_static_growth : forall L, lib_ok alloc L -> forall db pr sts c00 fn cE,
  forallb okA (gp_defs pr) = true -> okA (gp_main pr) = true ->
  cload L db pr sts c00 = Some (fn, cE) ->
  (exists ds, c_data cE = c_data c00 ++ ds) /\
  (exists fs, c_insts cE = c_insts c00 ++ fs).
Proof.
  intros L Lib db pr sts c00 fn cE D A H.
  destruct (cload_inv _ _ _ _ _ _ _ H)
    as (Gi & pro & c0 & Gs & cd & c1 & ts & cm & c2 & te & Ei & Ed & Em & Len & Types & Te & Ec & Ef).
  pose proof (proj1 (in_globals_static _ _ _ _ _ _ Ei)) as E0.
  pose proof (cdefs_ext_okA L Lib _ _ _ _ _ _ _ D Ed) as X1.
  pose proof (proj1 (sim_all_ok L Lib db _ A _ _ _ _ _ _ Em)) as X2.
  destruct (ext_trans _ _ _ X1 X2) as [_ [[ds Ds] [fs Fs]]].
  rewrite Ec, E0 in *. cbn [c_data c_insts] in *.
  split; eauto.
Qed.

Theorem compile_carried_step_context : forall L, lib_ok alloc L ->
  forall step load dump ins sts outs M entry fn cE,
  forallb okA (gp_defs load) = true -> okA (gp_main load) = true ->
  forallb okA (gp_defs dump) = true -> okA (gp_main dump) = true ->
  compile_carried L step load dump ins sts outs = Some M ->
  find_export step_name (wm_exports M) = Some (EFunc entry) ->
  GirWasm.cstep L (heap_base (List.length sts)) step ins sts outs (mk_cst [] [] []) = Some (fn, cE) ->
  nth_error (wm_funcs M) entry = Some fn /\ mod_ok L M cE /\
  Forall (fun d => (heap_base (List.length sts) <= d_offset d)%N) (wm_data M) /\
  exists tail, In (mk_data (heap_base (List.length sts)) (c_data cE ++ tail)) (wm_data M).
Proof.
  intros L Lib step load dump ins sts outs M entry fn cE Ld Lm Dd Dm C E Cs.
  destruct (compile_carried_inv _ _ _ _ _ _ _ _ C)
    as (fs & c1 & fl & c2 & fd & c3 & Es & El & Ed & Funcs & Globals & Data & Er & Ec & Elo & Est & Edu).
  rewrite Cs in Es. injection Es as <- <-.
  rewrite Est in E. injection E as <-.
  destruct (cload_static_growth L Lib _ _ _ _ _ _ Ld Lm El) as [[ds Ds] [is Is]].
  destruct (cdump_grows L okA (fun e db H => sim_all_ok L Lib db e H)
    _ _ _ _ _ _ Dd Dm Ed) as [[dt Dt] [[it It] Flat]].
  split; [rewrite Funcs; apply funcs_at; reflexivity |].
  split.
  - exists (is ++ it ++ [reset_carried; clear_func (ctop sts c3); fl; fn; fd]).
    rewrite Funcs, It, Is, <- !app_assoc. reflexivity.
  - rewrite Data. split; [constructor; [cbn; lia | constructor] |].
    exists (ds ++ dt). rewrite Dt, Ds, app_assoc. left. reflexivity.
Qed.

Timeout 300 Print Assumptions cdefs_ext_okA.
Timeout 300 Print Assumptions cexps_ext_okA.
Timeout 300 Print Assumptions cload_static_growth.
Timeout 300 Print Assumptions compile_carried_step_context.

Lemma fresh_vt_ext : forall t c k c', fresh_vt t c = (k, c') -> ext c c'.
Proof. intros t c k c' H. unfold fresh_vt in H. injection H as <- <-. apply ext_fresh. Qed.

Lemma rows_epi_ext : forall kr ts outs c epi kh c',
  rows_epi kr ts outs c = Some (epi, kh, c') -> ext c c'.
Proof.
  intros kr ts outs c epi kh c' H. unfold rows_epi in H.
  destruct (_ && _); [| discriminate].
  cbv beta iota zeta delta [fresh_vt c_locals c_data c_insts] in H.
  injection H as <- <- <-.
  unfold ext. split.
  - exists [I32; I32; I32; I32; I32; I64; I64]. cbn [c_locals].
    rewrite <- !app_assoc. reflexivity.
  - split; exists []; cbn [c_data c_insts]; rewrite app_nil_r; reflexivity.
Qed.

Lemma in_globals_plan_static : forall ins Gi ip c0,
  in_globals 0 ins (mk_cst [I32] [] []) = (Gi, ip, c0) ->
  mbound (List.length (c_locals c0)) Gi /\ Forall (fun e => yfree (fst e) = true) Gi.
Proof.
  intros ins Gi ip c0 H. destruct (in_globals_static _ _ _ _ _ _ H) as [Ec [Len Nth]].
  split; apply Forall_forall; intros e E; apply In_nth_error in E as [j Ej].
  all: assert (J : (j < List.length ins)%nat) by (rewrite <- Len; apply nth_error_Some; congruence).
  all: destruct (nth_error ins j) as [tys|] eqn:Et; [| apply nth_error_None in Et; lia].
  all: rewrite (Nth j tys Et) in Ej; injection Ej as <-.
  - rewrite Ec. cbn [c_locals fst snd]. unfold nflat. cbn [flat List.length].
    rewrite ?length_app, ?repeat_length. cbn [List.length]. lia.
  - reflexivity.
Qed.

Timeout 300 Print Assumptions fresh_vt_ext.
Timeout 300 Print Assumptions rows_epi_ext.
Timeout 300 Print Assumptions in_globals_plan_static.

Lemma cstep_main_length : forall L db pr ins sts outs es fn cE,
  gp_main pr = XTup es ->
  GirWasm.cstep L db pr ins sts outs (mk_cst [] [] []) = Some (fn, cE) ->
  List.length es = (List.length outs + List.length sts)%nat.
Proof.
  intros L db pr ins sts outs es fn cE Main H. unfold GirWasm.cstep in H.
  cbn [c_data c_insts] in H.
  destruct (forallb (forallb flat_col) outs); [| discriminate].
  destruct (in_globals 0 ins (mk_cst [I32] [] [])) as [[Gi ip] c0].
  destruct (tab_globals 0 sts c0) as [[Gt tp] ct].
  destruct (fresh_i32s (List.length sts) ct) as [ks c].
  destruct (cdefs _ _ _ _ _) as [[[Gs cd] c1]|]; [| discriminate].
  rewrite Main, GirWasmWrites.cexp_tup in H.
  destruct (cexps _ _ _ _ _ _) as [[[ts code] cx]|] eqn:Ex; [| discriminate].
  destruct (mk_record ts cx). cbn beta iota zeta in H.
  destruct (Nat.eqb (List.length ts) (List.length outs + List.length sts) && _ && _) eqn:Len; [| discriminate].
  apply andb_true_iff in Len as [Len _]. apply andb_true_iff in Len as [Len _].
  apply Nat.eqb_eq in Len. rewrite <- (cexps_length _ _ _ _ _ _ _ _ _ Ex). exact Len.
Qed.

Timeout 300 Print Assumptions cstep_main_length.
