(** * The generator applies in-place insertion only in the next tables

    [genh]'s step program puts [PInsRows] only in the last [k] fields of its
    main tuple (the next carried tables of the [k] state relations, built by
    [GirGen.cgh_next] for a state relation with a copy rule): its
    definitions, its outputs and its added/removed rows apply none, and its
    load and dump programs apply none. Same proof shape as
    [GirWasmCarriedStepObl.genh_okA]. With [GirWasmLibCongr], the step's
    prefix compiles at a library with an insertion instance exactly as at
    the library without it. *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From OC Require Import Types Order Expr Rules Plan Gir GirGen GirCarried
  GirFrame WasmSub WasmCodec GirWasm GirWasmProof GirWasmFrag GirWasmSim
  GirWasmLibCongr GirWasmCarriedTail GirProof GirWasmSimAll GirWasmCarried GirWasmCarriedLoad
  GirWasmCarriedStepObl GirWasmWrites GirWasmLibFoot GirWasmFoot GirWasmFootAll.
Import ListNotations.
Set Default Timeout 20.

Lemma no_ins_bin : forall o a b, no_ins a = true -> no_ins b = true ->
  no_ins (XPrim (PBin o) [a; b]) = true.
Proof. intros o a b A B. destruct o; cbn [no_ins ins_prim negb forallb]; rewrite A, B; reflexivity. Qed.

Lemma no_ins_arith_part : forall e, no_ins e = true ->
  forallb no_ins (snd (arith_part e)) = true.
Proof.
  intros e H. unfold arith_part, as_arith.
  destruct e; try (cbn [snd forallb]; rewrite H; reflexivity).
  destruct p; try (cbn [snd forallb]; rewrite H; reflexivity).
  - match type of H with context [XPrim _ ?es] => destruct es as [|a [|b [|z es]]] end;
      try (cbn [snd forallb]; rewrite H; reflexivity).
    match goal with |- context [is_arith ?o] => destruct (is_arith o) eqn:E;
      [destruct o | cbn [snd forallb]; rewrite H; reflexivity] end;
      cbn [is_arith] in E; try discriminate;
      cbn [no_ins ins_prim negb forallb] in H |- *; exact H.
  - exact H.
Qed.

Lemma cg_expr_no_ins : forall e ns pos x,
  cg_expr ns pos e = Some x -> no_ins x = true.
Proof.
  induction e as [i| |v|o a IHa|o a IHa b IHb|a IHa b IHb|a IHa|a IHa|a IHa|a IHa|
    a IHa l IHl r IHr|a IHa b IHb c IHc|a IHa b IHb| |a IHa b IHb|a IHa b IHb c IHc];
    intros ns pos x H; cbn [cg_expr] in H;
    repeat match type of H with
    | context [cg_expr ?ns ?pos ?e] =>
        let E := fresh "E" in destruct (cg_expr ns pos e) eqn:E; [| discriminate]
    | context [enc ?v] => destruct (enc v); [| discriminate]
    end; cbn [obind] in H; injection H as <-;
    try (cbn [no_ins ins_prim negb forallb]; rewrite ?andb_true_r; eauto);
    try solve [repeat rewrite andb_true_iff; repeat split; eauto].
  - destruct (Nat.ltb i ns); reflexivity.
  - assert (A : no_ins g = true) by (eapply IHa; eassumption).
    assert (B : no_ins g0 = true) by (eapply IHb; eassumption).
    destruct (is_arith o); [destruct (as_arith g), (as_arith g0) |];
      try (apply no_ins_bin; assumption);
      cbn [no_ins ins_prim negb]; rewrite forallb_app;
      rewrite (no_ins_arith_part _ A), (no_ins_arith_part _ B); reflexivity.
Qed.

Lemma cg_ce_no_ins : forall ns pos e x, cg_ce ns pos e = Some x -> no_ins x = true.
Proof. intros. eapply cg_expr_no_ins; exact H. Qed.

Lemma no_ins_all_some : forall A (f : A -> option ge) xs es,
  (forall x e, f x = Some e -> no_ins e = true) ->
  all_some (map f xs) = Some es -> forallb no_ins es = true.
Proof.
  intros A f xs. induction xs as [|x xs IH]; intros es Good H; cbn in H.
  - injection H as <-. reflexivity.
  - destruct (f x) as [e|] eqn:E; [| discriminate].
    destruct (all_some (map f xs)) as [ys|] eqn:Ey; [| discriminate].
    injection H as <-. cbn [forallb]. rewrite (Good _ _ E), (IH _ Good eq_refl). reflexivity.
Qed.

Lemma key_code_no_ins : forall ns ks k, key_code ns ks = Some (Some k) -> no_ins k = true.
Proof.
  intros ns [|[i key] ks] k H; [discriminate |].
  destruct i; destruct key; destruct ks; cbn [key_code] in H; try discriminate.
  - match type of H with context [enc ?v] => destruct (enc v) end;
      [injection H as <-; reflexivity | discriminate].
  - injection H as <-. match goal with |- context [Nat.ltb ?j ns] => destruct (Nat.ltb j ns) end; reflexivity.
Qed.

Lemma cg_cols_no_ins : forall os n i nb ns off fl sc x,
  (forall j, no_ins (fl j) = true) -> (forall j, no_ins (sc j) = true) ->
  cg_cols n i nb ns off os fl sc = Some x -> no_ins x = true.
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
      cbn [no_ins ins_prim negb forallb]; rewrite ?F, ?andb_true_r;
      repeat rewrite andb_true_iff; repeat split; eauto.
Qed.

Lemma no_ins_vars : forall A (f : A -> nat) xs, forallb no_ins (map (fun x => XVar (f x)) xs) = true.
Proof. intros A f xs. induction xs; cbn; auto. Qed.

Lemma cg_plan_no_ins : forall p C ns hd x,
  (forall n e, hd n = Some e -> no_ins e = true) ->
  cg_plan C ns p hd = Some x -> no_ins x = true.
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
          destruct (cg_ce n pos e) eqn:E; [pose proof (cg_ce_no_ins _ _ _ _ E) as A | discriminate]
      | context [cg_cols ?n ?i ?nb ?ns ?off ?os ?fl ?sc] =>
          let E := fresh "Ec" in let A := fresh "Ac" in
          destruct (cg_cols n i nb ns off os fl sc) as [xc|] eqn:E;
          [assert (A : no_ins xc = true) by
             (apply (cg_cols_no_ins os n i nb ns off fl sc xc); [intros; reflexivity |
                intros j; cbn [no_ins forallb]; rewrite ?forallb_app;
                repeat rewrite andb_true_iff; repeat split; try assumption; try reflexivity;
                apply forallb_forall; intros e He; apply in_map_iff in He as [z [<- _]]; reflexivity |
                exact E]) | discriminate]
      | context [key_code ?ns ?ks] =>
          let E := fresh "Ek" in destruct (key_code ns ks) as [[k|]|] eqn:E;
          [pose proof (key_code_no_ins _ _ _ E) | | discriminate]
      end); cbn [obind] in H.
    all: injection H as <-;
      cbn [cand_range bsearch no_ins ins_prim negb forallb];
      rewrite ?no_ins_vars, ?andb_true_r; repeat rewrite andb_true_iff; auto.
Qed.

Timeout 300 Print Assumptions cg_expr_no_ins.
Timeout 300 Print Assumptions cg_cols_no_ins.
Timeout 300 Print Assumptions cg_plan_no_ins.

Lemma cg_rule_no_ins : forall C r e, cg_rule C r = Some e -> no_ins e = true.
Proof.
  intros C r e H. unfold cg_rule in H.
  destruct (gbody sel0 [] (body r)) as [p cx].
  destruct (tyof C (head r)) as [ts|]; [| discriminate]. cbn [obind] in H.
  destruct (ragg r) as [v|].
  - destruct (negb (Nat.eqb (S (List.length (head_args r))) (List.length ts))); [discriminate |].
    destruct (cg_plan C 0 p _) as [pc|] eqn:Ep; [| discriminate].
    assert (P : no_ins pc = true).
    { eapply cg_plan_no_ins; [| exact Ep]. intros n x E.
      cbn beta in E. match type of E with context [all_some ?xs] =>
        destruct (all_some xs) as [ks|] eqn:Ek end; [| discriminate].
      destruct (cg_ce n S (Plan.cexp cx v)) as [vv|] eqn:Ev; [| discriminate].
      cbn [obind] in E. injection E as <-.
      cbn [no_ins forallb]. rewrite (cg_ce_no_ins _ _ _ _ Ev), !andb_true_r.
      eapply no_ins_all_some; [intros; eapply cg_ce_no_ins; eassumption | exact Ek]. }
    cbn [obind] in H. injection H as <-.
    cbn [rows_of_groups group_code no_ins ins_prim negb forallb].
    rewrite P. cbn. rewrite forallb_app. cbn.
    rewrite !andb_true_r. apply forallb_forall. intros x Hx.
    apply in_map_iff in Hx as [i [<- _]]. reflexivity.
  - destruct (negb (Nat.eqb (List.length (head_args r)) (List.length ts))); [discriminate |].
    eapply cg_plan_no_ins; [| exact H]. intros n x E.
    cbn beta in E. match type of E with context [all_some ?xs] =>
      destruct (all_some xs) as [args|] eqn:Ea end; [| discriminate].
    cbn [obind] in E. injection E as <-. cbn [no_ins forallb]. rewrite andb_true_r.
    eapply no_ins_all_some; [intros; eapply cg_ce_no_ins; eassumption | exact Ea].
Qed.

Lemma cg_merge_no_ins : forall rs ctx ts base e, no_ins base = true ->
  cg_merge ctx ts rs base = Some e -> no_ins e = true.
Proof.
  induction rs as [|r rs IH]; intros ctx ts base e B H; cbn [cg_merge] in H.
  - injection H as <-. exact B.
  - destruct (cg_rule (ctx r) r) as [x|] eqn:E; [| discriminate]. cbn [obind] in H.
    eapply IH; [| exact H]. cbn [no_ins ins_prim negb forallb].
    rewrite B, (cg_rule_no_ins _ _ _ E). reflexivity.
Qed.

Lemma cg_head_no_ins : forall C rs h base e, no_ins base = true ->
  cg_head C rs h base = Some e -> no_ins e = true.
Proof.
  intros C rs h base e B H. unfold cg_head in H.
  destruct (tyof C h); [| discriminate]. cbn [obind] in H.
  destruct (cg_merge _ _ _ _) as [m|] eqn:E; [| discriminate].
  cbn [obind] in H. injection H as <-. cbn [no_ins ins_prim negb forallb].
  assert (Typed : no_ins (typed_empty_rows l m) = no_ins m) by (destruct m; reflexivity).
  rewrite Typed.
  rewrite (cg_merge_no_ins _ _ _ _ _ B E). reflexivity.
Qed.

Lemma cg_heads_no_ins : forall hs C rs s s', forallb no_ins (gs_defs s) = true ->
  cg_heads C rs hs s = Some s' -> forallb no_ins (gs_defs s') = true.
Proof.
  induction hs as [|h hs IH]; intros C rs s s' Good H; cbn [cg_heads] in H.
  - injection H as <-. exact Good.
  - destruct (tabof C h); [| discriminate]. cbn [obind] in H.
    destruct (cg_head _ _ _ _) as [d|] eqn:E; [| discriminate]. cbn [obind] in H.
    eapply IH; [| exact H]. cbn [gs_defs]. rewrite forallb_app, Good.
    cbn [forallb]. rewrite (cg_head_no_ins _ _ _ (XPrim PToList [XGlob n]) _ eq_refl E). reflexivity.
Qed.

Lemma sn_news_no_ins : forall hs Cl Cn rs tabs first es,
  sn_news Cl Cn rs hs tabs first = Some es -> forallb no_ins es = true.
Proof.
  induction hs as [|h hs IH]; intros Cl Cn rs [|t tabs] first es H; cbn [sn_news] in H; try discriminate.
  - injection H as <-. reflexivity.
  - destruct (tyof Cn h); [| discriminate]. cbn [obind] in H.
    destruct (cg_merge _ _ _ _) as [outs|] eqn:E; [| discriminate]. cbn [obind] in H.
    destruct (sn_news _ _ _ _ _ _) as [rest|] eqn:Er; [| discriminate].
    cbn [obind] in H. injection H as <-.
    cbn [no_ins ins_prim negb forallb]. rewrite (cg_merge_no_ins _ _ _ XNil _ eq_refl E), (IH _ _ _ _ _ _ Er). reflexivity.
Qed.

Lemma lets_no_ins : forall ds b, forallb no_ins ds = true -> no_ins b = true -> no_ins (lets ds b) = true.
Proof.
  induction ds; intros b D B; cbn [lets no_ins forallb] in *; [exact B |].
  apply andb_true_iff in D as [A D]. rewrite A, (IHds b D B). reflexivity.
Qed.

Lemma any_new_no_ins : forall k j, no_ins (any_new k j) = true.
Proof. intros k j. induction j; cbn [any_new no_ins]; [reflexivity | rewrite IHj; reflexivity]. Qed.

Lemma round_tup_no_ins : forall k ts tabs, no_ins (round_tup k ts tabs) = true.
Proof.
  intros. cbn [round_tup no_ins forallb]. rewrite any_new_no_ins, forallb_app. cbn [andb].
  apply andb_true_iff. split; apply forallb_forall; intros x Hx;
    apply in_map_iff in Hx as [i [<- _]]; reflexivity.
Qed.

Lemma xglets_no_ins : forall n i b, no_ins b = true -> no_ins (xglets n i b) = true.
Proof. intros n i. induction i; intros b B; cbn [xglets no_ins]; [exact B | exact (IHi b B)]. Qed.

Lemma add_def_no_ins : forall s e, forallb no_ins (gs_defs s) = true -> no_ins e = true ->
  forallb no_ins (gs_defs (add_def s e)) = true.
Proof. intros s e D E. cbn [add_def gs_defs]. rewrite forallb_app, D. cbn [forallb]. rewrite E. reflexivity. Qed.

Lemma cg_rec_no_ins : forall fuel rs hs s s', forallb no_ins (gs_defs s) = true ->
  cg_rec fuel rs hs s = Some s' -> forallb no_ins (gs_defs s') = true.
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
  assert (B : forallb no_ins (gs_defs (add_def (add_def s (lets news1 (round_tup (List.length hs) tss tabs)))
    (XWhile (XConst (GI (Z.of_nat (fuel - 1)))) (XGlob (gs_ng s))
      (XProj (S (List.length hs + List.length hs)) 0 (XVar 0))
      (xglets (List.length hs + List.length hs) (List.length hs + List.length hs)
        (lets news (round_tup (List.length hs) tss (List.seq (S (gs_ng s)) (List.length hs)))))))) = true).
  { apply add_def_no_ins.
    - apply add_def_no_ins; [exact Good |]. apply lets_no_ins; [eapply sn_news_no_ins; exact E1 | apply round_tup_no_ins].
    - cbn [no_ins]. apply xglets_no_ins, lets_no_ins; [eapply sn_news_no_ins; exact E | apply round_tup_no_ins]. }
  generalize B. match type of B with forallb no_ins (gs_defs ?st) = true => generalize st end.
  generalize (combine hs (List.seq 0 (List.length hs))).
  induction l as [|hi l IH]; intros st A; cbn [fold_left]; [exact A |].
  apply IH. cbn [gs_defs]. rewrite forallb_app, A. reflexivity.
Qed.

Lemma cg_strata_no_ins : forall ss fuel s s', forallb no_ins (gs_defs s) = true ->
  cg_strata fuel s ss = Some s' -> forallb no_ins (gs_defs s') = true.
Proof.
  induction ss as [|rs ss IH]; intros fuel s s' Good H; cbn [cg_strata] in H.
  - injection H as <-. exact Good.
  - destruct (cg_stratum _ _ _) as [sx|] eqn:E; [| discriminate]. cbn [obind] in H.
    apply (IH fuel sx s'); [| exact H]. unfold cg_stratum in E.
    destruct (reads_own rs); [eapply cg_rec_no_ins | eapply cg_heads_no_ins]; eauto.
Qed.

Timeout 300 Print Assumptions cg_strata_no_ins.

Definition next_no_ins (x : ge * (ge * ge)) := no_ins (fst (snd x)) && no_ins (snd (snd x)).

Lemma cgh_next_b_no_ins : forall use_ins hs C rs s acc s' nexts,
  forallb no_ins (gs_defs s) = true -> forallb next_no_ins acc = true ->
  cgh_next_b use_ins C rs hs s acc = Some (s', nexts) ->
  forallb no_ins (gs_defs s') = true /\ forallb next_no_ins nexts = true.
Proof.
  intros use_ins.
  induction hs as [|[h [c i]] hs IH]; intros C rs s acc s' nexts D A H.
  - cbn [cgh_next_b] in H. injection H as <- <-. auto.
  - cbn [cgh_next_b] in H. destruct (tyof C h) as [ts|]; [| discriminate]. cbn [obind] in H.
    destruct (use_ins && existsb (copy_n (List.length ts)) (rules_of rs h)).
    + destruct (cg_merge _ _ _ _) as [da|] eqn:E; [| discriminate]. cbn [obind] in H.
      eapply IH; [| | exact H].
      * apply add_def_no_ins; [exact D |].
        cbn [not_in mem_row rbsearch enc_rows no_ins ins_prim negb forallb].
        rewrite (cg_merge_no_ins _ _ _ XNil _ eq_refl E). reflexivity.
      * rewrite forallb_app, A. reflexivity.
    + destruct (cg_head _ _ _ _) as [d|] eqn:E; [| discriminate]. cbn [obind] in H.
      eapply IH; [| | exact H].
      * apply add_def_no_ins; [exact D |]. exact (cg_head_no_ins _ _ _ XNil _ eq_refl E).
      * rewrite forallb_app, A. reflexivity.
Qed.

Lemma cgh_next_no_ins : forall hs C rs s acc s' nexts,
  forallb no_ins (gs_defs s) = true -> forallb next_no_ins acc = true ->
  cgh_next C rs hs s acc = Some (s', nexts) ->
  forallb no_ins (gs_defs s') = true /\ forallb next_no_ins nexts = true.
Proof. exact (cgh_next_b_no_ins true). Qed.

Lemma firstn_app_len : forall {A : Type} (l1 l2 : list A) n, List.length l2 = n ->
  firstn (List.length (l1 ++ l2) - n) (l1 ++ l2) = l1.
Proof.
  intros A l1 l2 n E. rewrite length_app, <- E, Nat.add_sub.
  rewrite firstn_app, firstn_all, Nat.sub_diag, firstn_O, app_nil_r. reflexivity.
Qed.

(** The step's definitions and every field of its main tuple but the last
    [k] (the next tables) apply no insertion; nor do the load and dump. *)
Theorem genh_b_no_ins : forall use_ins fuel p g, genh_b use_ins fuel p = Some g ->
  forallb no_ins (gp_defs (gk_step g)) = true /\
  (forall l, gp_main (gk_step g) = XTup l ->
     forallb no_ins (firstn (List.length l - List.length (gk_states g)) l) = true) /\
  prog_no_ins (gk_load g) = true /\ prog_no_ins (gk_dump g) = true.
Proof.
  intros use_ins fuel p g H. unfold genh_b in H.
  destruct (negb _); [discriminate |].
  match type of H with context [all_some ?xs] => destruct (all_some xs) as [tys|] end;
    [| discriminate]. cbn [obind] in H.
  match type of H with context [all_some (map (lookup tys) ?st)] =>
    set (states := st) in *; destruct (all_some (map (lookup tys) states)) as [stys|]; [| discriminate] end.
  cbn [obind] in H.
  match type of H with context [all_some (map (lookup ?ridx) states)] =>
    destruct (all_some (map (lookup ridx) states)) as [sins|] eqn:Esins; [| discriminate] end.
  cbn [obind] in H.
  match type of H with context [cg_strata ?f ?s0 ?ss] =>
    assert (D0 : forallb no_ins (gs_defs s0) = true) by
      (cbn [gs_defs]; apply forallb_forall; intros e E;
       apply in_map_iff in E as [[r i] [<- _]];
       cbn [fst snd]; destruct (lookup tys r);
       [match goal with |- context [lookup ?idx r] => destruct (lookup idx r) end |]; reflexivity);
    destruct (cg_strata f s0 ss) as [s1|] eqn:Es; [| discriminate]
  end. cbn [obind] in H.
  pose proof (cg_strata_no_ins _ _ _ _ D0 Es) as D1.
  destruct (cgh_next_b _ _ _ _ _ _) as [[s2 nexts]|] eqn:En; [| discriminate]. cbn [obind] in H.
  match type of H with context [all_some ?xs] => destruct (all_some xs) as [outt|] end;
    [| discriminate]. cbn [obind] in H.
  injection H as <-. cbn [gk_step gk_load gk_dump gk_states gp_defs gp_main].
  destruct (cgh_next_b_no_ins _ _ _ _ _ [] _ _ D1 eq_refl En) as [D2 An].
  destruct (cgh_next_b_tail _ _ _ _ _ _ _ _ (Forall_nil _) En) as [_ Ln].
  split; [exact D2 |]. split; [| split].
  - intros l El. injection El as <-.
    rewrite !app_assoc. rewrite firstn_app_len.
    + rewrite !forallb_app. repeat rewrite andb_true_iff; repeat split;
        apply forallb_forall; intros e E; apply in_map_iff in E as [x [<- Hx]].
      * reflexivity.
      * pose proof (proj1 (forallb_forall _ _) An x Hx) as Ax.
        unfold next_no_ins in Ax. exact (proj1 (proj1 (andb_true_iff _ _) Ax)).
      * pose proof (proj1 (forallb_forall _ _) An x Hx) as Ax.
        unfold next_no_ins in Ax. exact (proj2 (proj1 (andb_true_iff _ _) Ax)).
    + rewrite length_map. cbn [List.length Nat.add] in Ln. rewrite Ln, !length_combine, length_seq.
      rewrite (GirProof.all_some_length' _ _ _ Esins). rewrite !Nat.min_id. reflexivity.
  - unfold prog_no_ins. cbn [gp_defs gp_main no_ins]. apply andb_true_iff. split;
      apply forallb_forall; intros e E; apply in_map_iff in E as [x [<- _]]; reflexivity.
  - unfold prog_no_ins. cbn [gp_defs gp_main no_ins forallb andb].
    apply forallb_forall. intros e E. apply in_map_iff in E as [x [<- _]]. reflexivity.
Qed.

Theorem genh_no_ins : forall fuel p g, genh fuel p = Some g ->
  forallb no_ins (gp_defs (gk_step g)) = true /\
  (forall l, gp_main (gk_step g) = XTup l ->
     forallb no_ins (firstn (List.length l - List.length (gk_states g)) l) = true) /\
  prog_no_ins (gk_load g) = true /\ prog_no_ins (gk_dump g) = true.
Proof. exact (genh_b_no_ins true). Qed.

Corollary genh_checked_b_no_ins : forall use_ins fuel p g, genh_checked_b use_ins fuel p = Some g ->
  forallb no_ins (gp_defs (gk_step g)) = true /\
  (forall l, gp_main (gk_step g) = XTup l ->
     forallb no_ins (firstn (List.length l - List.length (gk_states g)) l) = true) /\
  prog_no_ins (gk_load g) = true /\ prog_no_ins (gk_dump g) = true.
Proof.
  intros use_ins fuel p g H. unfold genh_checked_b in H.
  destruct (genh_b use_ins fuel p) as [g'|] eqn:E; [| discriminate].
  destruct (_ && _); [| discriminate]. injection H as <-. exact (genh_b_no_ins _ _ _ _ E).
Qed.

Corollary genh_checked_no_ins : forall fuel p g, genh_checked fuel p = Some g ->
  forallb no_ins (gp_defs (gk_step g)) = true /\
  (forall l, gp_main (gk_step g) = XTup l ->
     forallb no_ins (firstn (List.length l - List.length (gk_states g)) l) = true) /\
  prog_no_ins (gk_load g) = true /\ prog_no_ins (gk_dump g) = true.
Proof. exact (genh_checked_b_no_ins true). Qed.

(** In the shape the carried step uses ([genh_checked_step_parts]): the
    fields before the [k] next tables apply no insertion. *)
Corollary genh_checked_b_es_no_ins : forall use_ins fuel p g es tables, genh_checked_b use_ins fuel p = Some g ->
  gp_main (gk_step g) = XTup (es ++ tables) -> List.length tables = List.length (gk_states g) ->
  forallb no_ins es = true.
Proof.
  intros use_ins fuel p g es tables H Main Len.
  destruct (genh_checked_b_no_ins _ _ _ _ H) as (_ & Es & _).
  pose proof (Es _ Main) as E. rewrite <- Len, firstn_app_len in E by reflexivity. exact E.
Qed.

Corollary genh_checked_es_no_ins : forall fuel p g es tables, genh_checked fuel p = Some g ->
  gp_main (gk_step g) = XTup (es ++ tables) -> List.length tables = List.length (gk_states g) ->
  forallb no_ins es = true.
Proof. exact (genh_checked_b_es_no_ins true). Qed.

Timeout 300 Print Assumptions genh_no_ins.
Timeout 300 Print Assumptions genh_checked_no_ins.
Timeout 300 Print Assumptions genh_checked_es_no_ins.

(** ** The step's compile-time context at a library with insertion *)

(** A next-table expression (a global, or an insertion on two globals)
    compiles at any library to code that only adds instances. *)
Lemma carried_tail_cases : forall e, carried_tail_expr e ->
  (exists i, e = XGlob i) \/ (exists ts a b, e = XPrim (PInsRows ts) [XGlob a; XGlob b]).
Proof.
  intros e H. destruct e as [| | | | | | | | | | | | | | | | | | p es |]; try exact (False_ind _ H); [left; eauto |].
  destruct p; try exact (False_ind _ H).
  destruct es as [|x es]; try exact (False_ind _ H). destruct x; try exact (False_ind _ H).
  destruct es as [|y es]; try exact (False_ind _ H). destruct y; try exact (False_ind _ H).
  destruct es; try exact (False_ind _ H). right. eauto.
Qed.

Lemma tail_cexp_ext : forall L db Gs Rs e c t code c', carried_tail_expr e ->
  cexp L db Gs Rs e c = Some (t, code, c') -> ext c c'.
Proof.
  intros L db Gs Rs e c t code c' Te H.
  destruct (carried_tail_cases e Te) as [[i ->] | (ts & ga & gb & ->)].
  - cbn [cexp] in H. destruct (nth_error Gs i) as [[ti ki]|]; [| discriminate].
    injection H as _ _ <-. apply ext_refl.
  - rewrite cexp_prim_gen in H by (intros a1 b1 [E0 _]; discriminate E0).
    cbn [cexps cexp] in H.
    repeat match type of H with
      | context [nth_error Gs ?i] => let E := fresh "Eg" in
          destruct (nth_error Gs i) as [[? ?]|] eqn:E; [| discriminate]
      end.
    cbn beta iota in H.
    match type of H with context [cprim L (PInsRows ts) ?ats c] =>
      destruct (cprim L (PInsRows ts) ats c) as [[[rt cp] c2]|] eqn:Ec; [| discriminate] end.
    injection H as _ _ <-.
    unfold cprim in Ec. cbn [reads_tables andb] in Ec. unfold cprim0 in Ec.
    match type of Ec with context [existsb ?f ?l] => destruct (existsb f l) end.
    + injection Ec as _ _ <-. apply ext_refl.
    + unfold lib_call in Ec.
      match type of Ec with context [pl_inst L ?p ?l] => destruct (pl_inst L p l) as [[rt0 f]|]; [| discriminate] end.
      injection Ec as _ _ <-. unfold add_inst, ext. cbn [c_locals c_data c_insts].
      split; [exists []; rewrite app_nil_r; reflexivity |].
      split; [exists []; rewrite app_nil_r; reflexivity | exists [f]; reflexivity].
Qed.

Lemma tables_ext : forall L db Gs Rs tables c tc cc cx, Forall carried_tail_expr tables ->
  cexps L db Gs Rs tables c = Some (tc, cc, cx) -> ext c cx.
Proof.
  intros L db Gs Rs tables. induction tables as [|e es IH]; intros c tc cc cx Ft H; cbn [cexps] in H.
  - injection H as <- <- <-. apply ext_refl.
  - inversion Ft as [| e0 es0 Te Fes]; subst.
    destruct (GirWasm.cexp _ _ _ _ _ _) as [[[t ce] c1]|] eqn:E; [| discriminate].
    destruct (cexps _ _ _ _ _ _) as [[[tr cr] cy]|] eqn:Er; [| discriminate].
    injection H as <- <- <-.
    exact (ext_trans _ _ _ (tail_cexp_ext _ _ _ _ _ _ _ _ _ Te E) (IH _ _ _ _ Fes Er)).
Qed.

(** [GirWasmCarriedStepObl.compile_carried_step_context] for a library
    whose instances meet [inst_ok] off insertion, and load and dump
    programs that apply no insertion. *)
Theorem compile_carried_step_context_ni : forall L, lib_ok_ni alloc L ->
  forall step load dump ins sts outs M entry fn cE,
  forallb okA (gp_defs load) = true -> okA (gp_main load) = true ->
  forallb okA (gp_defs dump) = true -> okA (gp_main dump) = true ->
  prog_no_ins load = true -> prog_no_ins dump = true ->
  compile_carried L step load dump ins sts outs = Some M ->
  find_export step_name (wm_exports M) = Some (EFunc entry) ->
  GirWasm.cstep L (heap_base (List.length sts)) step ins sts outs (mk_cst [] [] []) = Some (fn, cE) ->
  nth_error (wm_funcs M) entry = Some fn /\ mod_ok L M cE /\
  Forall (fun d => (heap_base (List.length sts) <= d_offset d)%N) (wm_data M) /\
  exists tail, In (mk_data (heap_base (List.length sts)) (c_data cE ++ tail)) (wm_data M).
Proof.
  intros L Lib step load dump ins sts outs M entry fn cE Ld Lm Dd Dm Nl Nd C E Cs.
  pose proof (lib_ok_ni_lib _ _ Lib) as Lib0.
  destruct (compile_carried_inv _ _ _ _ _ _ _ _ C)
    as (fs & c1 & fl & c2 & fd & c3 & Es & El & Ed & Funcs & Globals & Data & Er & Ec & Elo & Est & Edu).
  rewrite Cs in Es. injection Es as <- <-.
  rewrite Est in E. injection E as <-.
  rewrite (cload_lib_congr L (no_ins_lib L) _ _ _ _ (no_ins_lib_agree L) Nl) in El.
  rewrite (cdump_lib_congr L (no_ins_lib L) _ _ _ _ (no_ins_lib_agree L) Nd) in Ed.
  destruct (cload_static_growth (no_ins_lib L) Lib0 _ _ _ _ _ _ Ld Lm El) as [[ds Ds] [is Is]].
  destruct (cdump_grows (no_ins_lib L) okA (fun e db H => sim_all_ok (no_ins_lib L) Lib0 db e H)
    _ _ _ _ _ _ Dd Dm Ed) as [[dt Dt] [[it It] Flat]].
  split; [rewrite Funcs; apply funcs_at; reflexivity |].
  split.
  - exists (is ++ it ++ [reset_carried; clear_func (ctop sts c3); fl; fn; fd]).
    rewrite Funcs, It, Is, <- !app_assoc. reflexivity.
  - rewrite Data. split; [constructor; [cbn; lia | constructor] |].
    exists (ds ++ dt). rewrite Dt, Ds, app_assoc. left. reflexivity.
Qed.

Timeout 300 Print Assumptions tail_cexp_ext.
Timeout 300 Print Assumptions tables_ext.
Timeout 300 Print Assumptions compile_carried_step_context_ni.

(** ** The footprint simulations at a library with insertion *)

(** The expressions the existing simulations cover ([okA]) that apply no
    insertion. *)
Definition okN (e : ge) : bool := okA e && no_ins e.

Lemma forallb_okN : forall es, forallb okA es = true -> forallb no_ins es = true -> forallb okN es = true.
Proof.
  induction es as [|e es IH]; intros A N; [reflexivity |].
  cbn [forallb] in A, N |- *. apply andb_true_iff in A as [A1 A2]. apply andb_true_iff in N as [N1 N2].
  rewrite (IH A2 N2). unfold okN. rewrite A1, N1. reflexivity.
Qed.

Lemma okN_intro : forall e, okA e = true -> no_ins e = true -> okN e = true.
Proof. intros e A N. unfold okN. rewrite A, N. reflexivity. Qed.

(** [sime_f] at a library whose instances meet the contracts off insertion,
    for an expression that applies none: it compiles as at [no_ins_lib L],
    where [sime_f_all] holds, and the simulation's invariants read [L] only
    through its functions, which are the same. *)
Lemma sime_f_ni : forall L db e, lib_ok_ni alloc L -> lib_okF_ni alloc L ->
  okN e = true -> sime_f L db e.
Proof.
  intros L db e Lv Lf H. unfold okN in H. apply andb_true_iff in H as [A N].
  destruct (sime_f_all (no_ins_lib L) db e (lib_ok_ni_lib _ _ Lv) (lib_okF_ni_lib _ _ Lf) A) as [S0 F0].
  split.
  - intros Gs Rs c t code c' Hc.
    rewrite (cexp_lib_congr L (no_ins_lib L) db Gs Rs e c (no_ins_lib_agree L) N) in Hc.
    exact (S0 _ _ _ _ _ _ Hc).
  - intros Gs Rs c t code c' Hc.
    rewrite (cexp_lib_congr L (no_ins_lib L) db Gs Rs e c (no_ins_lib_agree L) N) in Hc.
    exact (F0 _ _ _ _ _ _ Hc).
Qed.

(** A library without insertion instances meets the full contracts when it
    meets them off insertion. *)
Lemma lib_ok_ni_none : forall alloc L, lib_ok_ni alloc L ->
  (forall ts ats, pl_inst L (PInsRows ts) ats = None) -> lib_ok alloc L.
Proof.
  intros alloc L H N p ats rt f E. destruct (ins_prim p) eqn:Ep.
  - destruct p; try discriminate Ep. rewrite N in E. discriminate E.
  - exact (H p ats rt f Ep E).
Qed.

Lemma lib_okF_ni_none : forall alloc L, lib_okF_ni alloc L ->
  (forall ts ats, pl_inst L (PInsRows ts) ats = None) -> lib_okF alloc L.
Proof.
  intros alloc L H N p ats rt f E. destruct (ins_prim p) eqn:Ep.
  - destruct p; try discriminate Ep. rewrite N in E. discriminate E.
  - exact (H p ats rt f Ep E).
Qed.

(** The generated load's definitions and main apply no insertion. *)
Lemma load_shape_no_ins : forall (stys : list (list ty)),
  forallb no_ins (map (fun jt => XPrim PArr [GirGen.enc_rows (fst jt) (snd jt)])
    (combine (List.seq 0 (List.length stys)) stys)) = true /\
  no_ins (XTup (map XGlob (List.seq (List.length stys) (List.length stys)))) = true.
Proof.
  intros stys. split.
  - apply forallb_forall. intros e E. apply in_map_iff in E as [x [<- _]]. reflexivity.
  - cbn [no_ins]. apply forallb_forall. intros e E. apply in_map_iff in E as [x [<- _]]. reflexivity.
Qed.

Timeout 300 Print Assumptions sime_f_ni.
Timeout 300 Print Assumptions lib_ok_ni_none.
Timeout 300 Print Assumptions load_shape_no_ins.
