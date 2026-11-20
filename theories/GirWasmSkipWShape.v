(** * genw's code in the fragment the carried step's proofs take (#257)

    The carried step's prefix simulation takes the step's definitions and
    outputs in [okA] (no malformed concatenation) and, at a library with an
    insertion instance, applying no insertion ([no_ins]); the load and the
    dump likewise. GirWasmCarriedStepObl ([genh_okA]) and GirWasmNoIns
    ([genh_no_ins]) prove both of genh's code. Here both of
    [GirSkipW.genw]'s code, and so of [GirIndex.genwx]'s: [genw_okN],
    [genwx_okN] ([okN] is both at once). Its [XGLet]s are those of
    [skip_stratum] and [skip_next] ([glets]), its [PTabEq]s those of
    [head_flag]; genw applies no insertion at all. And the step's
    next tables are globals ([genw_tables_globs]: the flags row is its
    last definition), as [GirWasmCarriedStep.plan_static] has them. *)
From Stdlib Require Import List Bool Lia.
From OC Require Import Types Order Expr Rules Plan Incr Gir GirGen GirProof GirCarried GirSkip GirSkipW GirIndex
  GirWasmSimAll GirWasmPrimAll GirWasmLibCongr GirWasmCarriedStepObl GirWasmNoIns GirWasmCarriedTail.
Import ListNotations.
Set Default Timeout 60.

(** ** [okN], compositionally *)

Lemma okN_and : forall e, okN e = true -> okA e = true /\ no_ins e = true.
Proof. intros e H. unfold okN in H. apply andb_true_iff in H. exact H. Qed.

Lemma forallb_okN_and : forall es, forallb okN es = true -> forallb okA es = true /\ forallb no_ins es = true.
Proof.
  induction es as [|e es IH]; intros H; [split; reflexivity |].
  cbn [forallb] in H |- *. apply andb_true_iff in H as [H1 H2].
  destruct (okN_and e H1) as [A N]. destruct (IH H2) as [As Ns]. rewrite A, N, As, Ns. split; reflexivity.
Qed.

Ltac okn_split := repeat match goal with
  | H : okN _ = true |- _ => apply okN_and in H as [? ?]
  | H : forallb okN _ = true |- _ => apply forallb_okN_and in H as [? ?]
  end.

Lemma okN_leaf_glob : forall i, okN (XGlob i) = true. Proof. reflexivity. Qed.
Lemma okN_leaf_var : forall i, okN (XVar i) = true. Proof. reflexivity. Qed.
Lemma okN_leaf_const : forall c, okN (XConst c) = true. Proof. reflexivity. Qed.
Lemma okN_leaf_nil : okN XNil = true. Proof. reflexivity. Qed.
Lemma okN_leaf_bail : okN XBail = true. Proof. reflexivity. Qed.

Lemma okN_if : forall a b c, okN a = true -> okN b = true -> okN c = true -> okN (XIf a b c) = true.
Proof. intros. okn_split. apply okN_intro; cbn [okA no_ins]; repeat (apply andb_true_iff; split); assumption. Qed.
Lemma okN_matchl : forall a b c, okN a = true -> okN b = true -> okN c = true -> okN (XMatchL a b c) = true.
Proof. intros. okn_split. apply okN_intro; cbn [okA no_ins]; repeat (apply andb_true_iff; split); assumption. Qed.
Lemma okN_glet : forall a b, okN a = true -> okN b = true -> okN (XGLet a b) = true.
Proof. intros. okn_split. apply okN_intro; cbn [okA no_ins]; repeat (apply andb_true_iff; split); assumption. Qed.
Lemma okN_let : forall a b, okN a = true -> okN b = true -> okN (XLet a b) = true.
Proof. intros. okn_split. apply okN_intro; cbn [okA no_ins]; repeat (apply andb_true_iff; split); assumption. Qed.
Lemma okN_cons : forall a b, okN a = true -> okN b = true -> okN (XCons a b) = true.
Proof. intros. okn_split. apply okN_intro; cbn [okA no_ins]; repeat (apply andb_true_iff; split); assumption. Qed.
Lemma okN_proj : forall n i a, okN a = true -> okN (XProj n i a) = true.
Proof. intros. okn_split. apply okN_intro; cbn [okA no_ins]; assumption. Qed.
Lemma okN_foldr : forall a b c, okN a = true -> okN b = true -> okN c = true -> okN (XFoldR a b c) = true.
Proof. intros. okn_split. apply okN_intro; cbn [okA no_ins]; repeat (apply andb_true_iff; split); assumption. Qed.
Lemma okN_range : forall a b c d, okN a = true -> okN b = true -> okN c = true -> okN d = true ->
  okN (XRange a b c d) = true.
Proof. intros. okn_split. apply okN_intro; cbn [okA no_ins]; repeat (apply andb_true_iff; split); assumption. Qed.
Lemma okN_tup : forall es, forallb okN es = true -> okN (XTup es) = true.
Proof. intros. okn_split. apply okN_intro; cbn [okA no_ins]; assumption. Qed.
Lemma okN_prim : forall p es, prim_okA2 p es = true -> ins_prim p = false -> forallb okN es = true ->
  okN (XPrim p es) = true.
Proof.
  intros p es P I H. okn_split. apply okN_intro; cbn [okA no_ins].
  - rewrite P. assumption.
  - rewrite I. assumption.
Qed.
Lemma forallb_okN_nil : forallb okN [] = true. Proof. reflexivity. Qed.
Lemma forallb_okN_cons : forall e es, okN e = true -> forallb okN es = true -> forallb okN (e :: es) = true.
Proof. intros e es A B. cbn [forallb]. rewrite A, B. reflexivity. Qed.
Lemma forallb_okN_app : forall a b, forallb okN a = true -> forallb okN b = true -> forallb okN (a ++ b) = true.
Proof. intros a b A B. rewrite forallb_app, A, B. reflexivity. Qed.
Lemma forallb_okN_map : forall {A : Type} (f : A -> ge) l, (forall x, okN (f x) = true) -> forallb okN (map f l) = true.
Proof. intros A f l H. apply forallb_forall. intros e Hin. apply in_map_iff in Hin as [x [<- _]]. apply H. Qed.

#[local] Hint Resolve okN_leaf_glob okN_leaf_var okN_leaf_const okN_leaf_nil okN_leaf_bail okN_if okN_matchl
  okN_glet okN_let okN_cons okN_proj okN_foldr okN_range okN_tup forallb_okN_nil forallb_okN_cons
  forallb_okN_app forallb_okN_map : okn.
#[local] Hint Extern 2 (okN (XPrim _ _) = true) => apply okN_prim; [reflexivity | reflexivity |] : okn.

Ltac okn := unfold gor, gtrue, gfalse, nonempty_in, view, one_row, dec_table, dec_rows, enc_rows, not_in,
  mem_row, rbsearch, head_flag in *; eauto 20 with okn.

(** ** The pieces genw adds to GirGen's *)

Lemma enc_c_okN : forall tys cidx ir, okN (enc_c tys cidx ir) = true.
Proof.
  intros tys cidx ir. unfold enc_c. destruct (lookup tys (fst ir)); [| okn].
  destruct (lookup cidx (fst ir)); okn.
Qed.

Lemma flag_of_okN : forall F x, okN (flag_of F x) = true.
Proof. intros F x. unfold flag_of. destruct (lookup F x); okn. Qed.

Lemma any_flag_okN : forall F xs, okN (any_flag F xs) = true.
Proof.
  intros F xs. unfold any_flag. induction xs as [|x xs IH]; cbn [fold_right]; [okn |].
  pose proof (flag_of_okN F x). okn.
Qed.
#[local] Hint Resolve flag_of_okN any_flag_okN enc_c_okN : okn.

Lemma glets_okN : forall ds b, forallb okN ds = true -> okN b = true -> okN (glets ds b) = true.
Proof.
  induction ds as [|d ds IH]; intros b D B; cbn [glets]; [exact B |].
  cbn [forallb] in D. apply andb_true_iff in D as [D1 D2]. apply okN_glet; [exact D1 | exact (IH b D2 B)].
Qed.

Lemma add_def_okN : forall s e, forallb okN (gs_defs s) = true -> okN e = true ->
  forallb okN (gs_defs (add_def s e)) = true.
Proof. intros s e D E. cbn [add_def gs_defs]. apply forallb_okN_app; [exact D |]. okn. Qed.

Lemma skipn_okN : forall n ds, forallb okN ds = true -> forallb okN (skipn n ds) = true.
Proof.
  intros n ds H. rewrite <- (firstn_skipn n ds), forallb_app in H. apply andb_true_iff in H as [_ H]. exact H.
Qed.

Lemma cg_merge_okN : forall rs ctx ts base e, okN base = true ->
  cg_merge ctx ts rs base = Some e -> okN e = true.
Proof.
  intros rs ctx ts base e B H. apply okN_and in B as [BA BN].
  apply okN_intro; [exact (cg_merge_okA _ _ _ _ _ BA H) | exact (cg_merge_no_ins _ _ _ _ _ BN H)].
Qed.

Lemma cg_head_okN : forall C rs h base e, okN base = true ->
  cg_head C rs h base = Some e -> okN e = true.
Proof.
  intros C rs h base e B H. apply okN_and in B as [BA BN].
  apply okN_intro; [exact (cg_head_okA _ _ _ _ _ BA H) | exact (cg_head_no_ins _ _ _ _ _ BN H)].
Qed.

Lemma cg_stratum_okN : forall fuel s rs s', forallb okN (gs_defs s) = true ->
  cg_stratum fuel s rs = Some s' -> forallb okN (gs_defs s') = true.
Proof.
  intros fuel s rs s' D H. okn_split. apply forallb_okN; unfold cg_stratum in H; destruct (reads_own rs).
  - eapply cg_rec_okA; eassumption.
  - eapply cg_heads_okA; eassumption.
  - eapply cg_rec_no_ins; eassumption.
  - eapply cg_heads_no_ins; eassumption.
Qed.

Lemma proj_defs_okN : forall n g, forallb okN (proj_defs n g) = true.
Proof. intros n g. unfold proj_defs. apply forallb_okN_map. intros j. okn. Qed.

Lemma skip_stratum_okN : forall fuel ms rs ms', forallb okN (gs_defs (ms_g ms)) = true ->
  skip_stratum fuel ms rs = Some ms' -> forallb okN (gs_defs (ms_g ms')) = true.
Proof.
  intros fuel ms rs ms' D H. unfold skip_stratum in H.
  match type of H with context [cg_stratum ?f ?s1 rs] =>
    assert (D1 : forallb okN (gs_defs s1) = true) by (apply add_def_okN; [exact D | okn]);
    destruct (cg_stratum f s1 rs) as [s2|] eqn:E2; [| discriminate] end.
  cbn [obind] in H.
  pose proof (cg_stratum_okN _ _ _ _ D1 E2) as D2.
  destruct (head_tup _ _) as [run|] eqn:Er; [| discriminate]. cbn [obind] in H.
  destruct (all_some (map (lookup (ms_cache ms)) _)) as [Cs|]; [| discriminate]. cbn [obind] in H.
  destruct (all_some (map (tyof _) _)) as [tss|]; [| discriminate]. cbn [obind] in H.
  injection H as <-. cbn [ms_g gs_defs].
  assert (Run : okN run = true).
  { unfold head_tup in Er. destruct (all_some _) as [Ts|]; [| discriminate]. cbn [obind] in Er.
    injection Er as <-. apply okN_tup, forallb_okN_map. intros x. okn. }
  apply forallb_okN_app; [apply forallb_okN_app |].
  - apply forallb_okN_app; [exact D1 |]. apply forallb_okN_cons; [| reflexivity]. apply okN_if; [okn | | okn].
    apply glets_okN; [apply skipn_okN; exact D2 | exact Run].
  - apply proj_defs_okN.
  - apply forallb_okN_map. intros j. okn.
Qed.

Lemma plain_stratum_okN : forall fuel ms rs ms', forallb okN (gs_defs (ms_g ms)) = true ->
  plain_stratum fuel ms rs = Some ms' -> forallb okN (gs_defs (ms_g ms')) = true.
Proof.
  intros fuel ms rs ms' D H. unfold plain_stratum in H.
  match type of H with context [cg_stratum ?f ?s1 rs] =>
    assert (D1 : forallb okN (gs_defs s1) = true) by (apply add_def_okN; [exact D | okn]);
    destruct (cg_stratum f s1 rs) as [s2|] eqn:E2; [| discriminate] end.
  cbn [obind] in H. injection H as <-. cbn [ms_g]. exact (cg_stratum_okN _ _ _ _ D1 E2).
Qed.

Lemma wstrata_okN : forall fuel D ss ms ms', forallb okN (gs_defs (ms_g ms)) = true ->
  wstrata fuel D ms ss = Some ms' -> forallb okN (gs_defs (ms_g ms')) = true.
Proof.
  intros fuel D ss. induction ss as [|rs ss IH]; intros ms ms' Dm H; cbn [wstrata] in H.
  - injection H as <-. exact Dm.
  - destruct (wstratum fuel D ms rs) as [mx|] eqn:E; [| discriminate]. cbn [obind] in H.
    apply (IH mx ms'); [| exact H]. unfold wstratum in E.
    destruct (cacheable D rs); [eapply skip_stratum_okN | eapply plain_stratum_okN]; eassumption.
Qed.

Definition entry_okN (x : nat * (ge * ge)) : bool := okN (fst (snd x)) && okN (snd (snd x)).

Lemma cgc_next_okN : forall hs C rs s acc s' nexts,
  forallb okN (gs_defs s) = true -> forallb entry_okN acc = true ->
  cgc_next C rs hs s acc = Some (s', nexts) ->
  forallb okN (gs_defs s') = true /\ forallb entry_okN nexts = true.
Proof.
  induction hs as [|[h [c i]] hs IH]; intros C rs s acc s' nexts D A H; cbn [cgc_next] in H.
  - injection H as <- <-. auto.
  - destruct (tyof C h) as [ts|]; [| discriminate]. cbn [obind] in H.
    destruct (tabof C h) as [T|]; [| discriminate]. cbn [obind] in H.
    destruct (existsb (copy_n (length ts)) (rules_of rs h)).
    + destruct (cg_merge _ _ _ _) as [da|] eqn:E; [| discriminate]. cbn [obind] in H.
      pose proof (cg_merge_okN _ _ _ XNil _ eq_refl E) as Da.
      eapply IH; [| | exact H].
      * apply add_def_okN; [apply add_def_okN; [exact D | exact Da] | okn].
      * rewrite forallb_app, A. unfold entry_okN, okN, dec_rows. cbn. reflexivity.
    + destruct (cg_head _ _ _ _) as [d|] eqn:E; [| discriminate]. cbn [obind] in H.
      eapply IH; [| | exact H].
      * apply add_def_okN; [exact D | exact (cg_head_okN _ _ _ XNil _ eq_refl E)].
      * rewrite forallb_app, A. unfold entry_okN, okN, dec_rows. cbn. reflexivity.
Qed.

Lemma cgk_one_okN : forall C rs h c i s s' xs, forallb okN (gs_defs s) = true ->
  cgk_one C rs h c i s = Some (s', xs) -> forallb okN (gs_defs s') = true /\ forallb entry_okN xs = true.
Proof.
  intros C rs h c i s s' xs D H. unfold cgk_one in H. cbv zeta in H.
  destruct (np_mode (nplan_of rs h)) as [| cs |];
    [(eapply cgc_next_okN; [exact D | | exact H]; reflexivity) | | (eapply cgc_next_okN; [exact D | | exact H]; reflexivity)].
  destruct (tyof C h) as [ts|]; [| (eapply cgc_next_okN; [exact D | | exact H]; reflexivity)].
  destruct (anti_ok h (length ts) (np_keeps (nplan_of rs h))); [| (eapply cgc_next_okN; [exact D | | exact H]; reflexivity)].
  destruct (tabof C h) as [T|]; [| discriminate]. cbn [obind] in H.
  match type of H with context [cg_merge ?f ts (np_gens (nplan_of rs h)) XNil] =>
    destruct (cg_merge f ts (np_gens (nplan_of rs h)) XNil) as [eG|] eqn:EG; [| discriminate] end.
  cbn [obind] in H.
  match type of H with context [cg_merge ?f ts cs XNil] =>
    destruct (cg_merge f ts cs XNil) as [eC|] eqn:EC; [| discriminate] end.
  cbn [obind] in H.
  match type of H with context [cg_merge ?f ts (keep_rules rs h) XNil] =>
    destruct (cg_merge f ts (keep_rules rs h) XNil) as [eK|] eqn:EK; [| discriminate] end.
  cbn [obind] in H.
  injection H as <- <-.
  pose proof (cg_merge_okN _ _ _ XNil _ eq_refl EG) as OG.
  pose proof (cg_merge_okN _ _ _ XNil _ eq_refl EC) as OC.
  pose proof (cg_merge_okN _ _ _ XNil _ eq_refl EK) as OK.
  split.
  - cbn [gs_defs]. apply forallb_okN_app; [exact D |].
    repeat apply forallb_okN_cons; try reflexivity; try assumption; okn.
  - unfold entry_okN, okN, dec_rows. cbn. reflexivity.
Qed.

Lemma skip_next_okN : forall C gvalid F rs hs s acc s' nexts,
  forallb okN (gs_defs s) = true -> skip_next C gvalid F rs hs s acc = Some (s', nexts) ->
  forallb okN (gs_defs s') = true.
Proof.
  intros C gvalid F rs hs. induction hs as [|[h [c i]] hs IH]; intros s acc s' nexts D H; cbn [skip_next] in H.
  - injection H as <- <-. exact D.
  - match type of H with context [cgk_one C rs h c i ?s1] =>
      assert (D1 : forallb okN (gs_defs s1) = true) by (apply add_def_okN; [exact D | okn]);
      destruct (cgk_one C rs h c i s1) as [[s2 xs]|] eqn:E; [| discriminate] end.
    cbn [obind] in H.
    destruct (cgk_one_okN _ _ _ _ _ _ _ _ D1 E) as [D2 X2].
    destruct xs as [|[gN [ad dl]] [|]]; try discriminate.
    cbn [forallb entry_okN fst snd] in X2. rewrite andb_true_r in X2. apply andb_true_iff in X2 as [Ad Dl].
    eapply IH; [| exact H]. cbn [gs_defs]. apply forallb_okN_app; [| apply proj_defs_okN].
    apply forallb_okN_app; [exact D1 |]. apply forallb_okN_cons; [| reflexivity]. apply okN_if; [okn | | okn].
    apply glets_okN; [apply skipn_okN; exact D2 |]. okn.
Qed.

(** ** genw's code *)

Theorem genw_okN : forall fuel p g, genw fuel p = Some g ->
  forallb okN (gp_defs (gk_step g)) = true /\ okN (gp_main (gk_step g)) = true /\
  forallb okN (gp_defs (gk_load g)) = true /\ okN (gp_main (gk_load g)) = true /\
  forallb okN (gp_defs (gk_dump g)) = true /\ okN (gp_main (gk_dump g)) = true.
Proof.
  intros fuel p g Hg. unfold genw in Hg.
  destruct (negb _); [discriminate |].
  destruct (all_some _) as [tys|]; [| discriminate]. cbn [obind] in Hg.
  match type of Hg with context [rstrict ?K] =>
    match K with _ ++ _ => destruct (rstrict K); [| discriminate] end end.
  cbn [negb] in Hg.
  match type of Hg with context [all_some (map (lookup tys) ?st)] =>
    destruct (all_some (map (lookup tys) st)) as [stys|]; [| discriminate] end. cbn [obind] in Hg.
  match type of Hg with context [all_some (map (lookup tys) ?st)] =>
    destruct (all_some (map (lookup tys) st)) as [htys|]; [| discriminate] end. cbn [obind] in Hg.
  match type of Hg with context [all_some ?l] =>
    match l with map (lookup _) _ => destruct (all_some l) as [sins|]; [| discriminate] end end.
  cbn [obind] in Hg.
  match type of Hg with context [wstrata ?f ?D ?m0 ?ss] =>
    assert (D0 : forallb okN (gs_defs (ms_g m0)) = true);
    [| destruct (wstrata f D m0 ss) as [ms1|] eqn:E1; [| discriminate]] end.
  { cbn [ms_g gs_defs]. repeat apply forallb_okN_app.
    - apply forallb_okN_map. intros x. apply enc_c_okN.
    - apply forallb_okN_map. intros x. okn.
    - okn.
    - apply forallb_okN_map. intros x. okn. }
  cbn [obind] in Hg.
  pose proof (wstrata_okN _ _ _ _ _ D0 E1) as D1.
  match type of Hg with context [skip_next ?C ?gv ?F ?rs ?hs ?s ?a] =>
    destruct (skip_next C gv F rs hs s a) as [[s2 nexts]|] eqn:E2; [| discriminate] end.
  cbn [obind] in Hg.
  pose proof (skip_next_okN _ _ _ _ _ _ _ _ _ D1 E2) as D2.
  destruct (all_some _) as [outt|]; [| discriminate]. cbn [obind] in Hg.
  destruct (all_some _) as [hT|]; [| discriminate]. cbn [obind] in Hg.
  injection Hg as <-. cbn [gk_step gk_load gk_dump gp_defs gp_main].
  assert (Flags : forall (l : list (rel * nat)) (sidx : list (rel * (nat * nat * nat))),
    forallb okN (map (fun ir => match lookup sidx (fst ir) with
                                | Some (_, ga, gl) => gor (nonempty_in (snd ir))
                                                        (gor (XMatchL (XGlob ga) gfalse gtrue) (XMatchL (XGlob gl) gfalse gtrue))
                                | None => nonempty_in (snd ir)
                                end) l) = true).
  { intros l sidx. apply forallb_okN_map. intros ir. destruct (lookup sidx (fst ir)) as [[[? ?] ?]|]; okn. }
  repeat split.
  - apply forallb_okN_app; [exact D2 |]. apply forallb_okN_cons; [| reflexivity].
    unfold one_row. apply okN_prim; [reflexivity | reflexivity |]. apply forallb_okN_cons; [| reflexivity].
    apply okN_cons; [| okn]. apply okN_tup. apply forallb_okN_app; [apply Flags | okn].
  - apply okN_tup. repeat apply forallb_okN_app; try (apply forallb_okN_map; intros; okn).
    all: try okn.
    all: unfold nils; apply forallb_okN_map; intros; okn.
  - repeat apply forallb_okN_app; try (apply forallb_okN_map; intros; okn).
    apply forallb_okN_cons; [| reflexivity]. unfold one_row. apply okN_prim; [reflexivity | reflexivity |].
    apply forallb_okN_cons; [| reflexivity]. apply okN_cons; [| okn]. apply okN_tup.
    apply forallb_okN_app; [apply forallb_okN_map; intros; okn | okn].
  - apply okN_tup, forallb_okN_map. intros. okn.
  - apply okN_tup. apply forallb_okN_app; [apply forallb_okN_map; intros; okn |].
    unfold nils; apply forallb_okN_map; intros; okn.
Qed.

Corollary genw_okA_no_ins : forall fuel p g, genw fuel p = Some g ->
  forallb okA (gp_defs (gk_step g)) = true /\ okA (gp_main (gk_step g)) = true /\
  forallb okA (gp_defs (gk_load g)) = true /\ okA (gp_main (gk_load g)) = true /\
  forallb okA (gp_defs (gk_dump g)) = true /\ okA (gp_main (gk_dump g)) = true /\
  forallb no_ins (gp_defs (gk_step g)) = true /\ no_ins (gp_main (gk_step g)) = true /\
  prog_no_ins (gk_load g) = true /\ prog_no_ins (gk_dump g) = true.
Proof.
  intros fuel p g H. destruct (genw_okN fuel p g H) as (Sd & Sm & Ld & Lm & Dd & Dm).
  okn_split. unfold prog_no_ins. repeat split; try assumption.
  all: apply andb_true_iff; split; assumption.
Qed.

Corollary genwx_okN : forall fuel p g, genwx fuel p = Some g ->
  forallb okN (gp_defs (gk_step g)) = true /\ okN (gp_main (gk_step g)) = true /\
  forallb okN (gp_defs (gk_load g)) = true /\ okN (gp_main (gk_load g)) = true /\
  forallb okN (gp_defs (gk_dump g)) = true /\ okN (gp_main (gk_dump g)) = true.
Proof.
  intros fuel p g H. unfold genwx, genwx_by in H. destruct (ix_hyg p); [| discriminate].
  exact (genw_okN _ _ _ H).
Qed.

(** ** The next tables are globals *)

Theorem genw_tables_globs : forall fuel p g, genw fuel p = Some g ->
  exists es gl, gp_main (gk_step g) = XTup (es ++ map XGlob gl) /\
    List.length gl = List.length (gk_states g) /\ Forall carried_tail_expr (map XGlob gl).
Proof.
  intros fuel p g Hg.
  destruct (genw_shape fuel p g Hg) as [tys [stys [htys [_ [_ [_ [Hst _]]]]]]].
  unfold genw in Hg.
  destruct (negb _); [discriminate |].
  destruct (all_some _) as [tys'|]; [| discriminate]. cbn [obind] in Hg.
  match type of Hg with context [rstrict ?K] =>
    match K with _ ++ _ => destruct (rstrict K); [| discriminate] end end.
  cbn [negb] in Hg.
  match type of Hg with context [all_some (map (lookup tys') ?st)] =>
    destruct (all_some (map (lookup tys') st)) as [stys'|]; [| discriminate] end. cbn [obind] in Hg.
  match type of Hg with context [all_some (map (lookup tys') ?st)] =>
    destruct (all_some (map (lookup tys') st)) as [htys'|] eqn:Eh; [| discriminate] end. cbn [obind] in Hg.
  match type of Hg with context [all_some ?l] =>
    match l with map (lookup _) _ => destruct (all_some l) as [sins|] eqn:Es; [| discriminate] end end.
  cbn [obind] in Hg.
  match type of Hg with context [wstrata ?f ?D ?m0 ?ss] =>
    destruct (wstrata f D m0 ss) as [ms1|] eqn:E1; [| discriminate] end.
  cbn [obind] in Hg.
  match type of Hg with context [skip_next ?C ?gv ?F ?rs ?hs ?s ?a] =>
    destruct (skip_next C gv F rs hs s a) as [[s2 nexts]|] eqn:E2; [| discriminate] end.
  cbn [obind] in Hg.
  destruct (skip_next_ok _ _ _ _ _ _ _ _ _ E2) as [ds2 [tl [_ [_ [_ [Hn [Ltl _]]]]]]].
  cbn [app] in Hn. subst nexts.
  match type of Hg with obind (all_some ?l) _ = _ => destruct (all_some l) as [outt|]; [| discriminate] end. cbn [obind] in Hg.
  match type of Hg with obind (all_some ?l) _ = _ => destruct (all_some l) as [hT|] eqn:EhT; [| discriminate] end. cbn [obind] in Hg.
  injection Hg as <-. cbn [gk_step gk_states gp_main] in *.
  match goal with |- context [XTup (?a ++ ?b ++ ?c ++ ?d)] => exists (a ++ b ++ c) end.
  exists (map (fun x => fst (fst x)) tl ++ hT ++ [gs_ng s2]). split.
  - rewrite !map_app, map_map, <- !app_assoc. reflexivity.
  - split.
    + rewrite !length_app, length_map, Ltl, !length_combine, length_seq.
      rewrite (all_some_length' _ _ _ Es), (all_some_length' _ _ _ EhT), wnames_length. cbn. repeat rewrite PeanoNat.Nat.min_id. unfold rel in *. lia.
    + apply Forall_forall. intros e He. apply in_map_iff in He as [i [<- _]]. exact I.
Qed.

Timeout 300 Print Assumptions genw_okN.
Timeout 300 Print Assumptions genw_okA_no_ins.
Timeout 300 Print Assumptions genwx_okN.
Timeout 300 Print Assumptions genw_tables_globs.
