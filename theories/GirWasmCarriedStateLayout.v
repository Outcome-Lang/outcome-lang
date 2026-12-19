(** * The stateful plan's replacement definitions and output scope *)
From Stdlib Require Import List Bool Lia PeanoNat.
From OC Require Import Types Order Expr Rules Plan Gir GirGen GirProof GirInPlace GirFrame GirFuseView
  GirWasm WasmSub WasmLib GirWasmSim GirWasmCons GirWasmTick GirWasmCarried GirWasmCarriedKeepRun
  GirCarried GirWasmCarriedStep GirWasmCarriedStepObl GirWasmCarriedProvedStep GirWasmCarriedSuffixTab GirWasmCarriedStateful
  GirWasmGlobalFrame GirGenStateScope GirWasmCarriedTail GirWasmCarriedStateShape.
Import ListNotations.
Set Default Timeout 30.

Definition table_global e : Prop := exists i, e = XGlob i.

Lemma generated_outputs_scope : forall rels C tys outt limit,
  scoped_ctx limit C ->
  all_some (map (fun r => match tabof C r, lookup tys r with
    Some T, Some ts => Some (T, ts) | _, _ => None end) rels) = Some outt ->
  forallb (globals_below limit) (map (fun tt => dec_table (fst tt) (snd tt)) outt) = true.
Proof.
  induction rels as [|r rels IH]; intros C tys outt limit Scope Comp.
  - cbn in Comp. injection Comp as <-. reflexivity.
  - cbn [map all_some] in Comp.
    destruct (tabof C r) as [T|] eqn:Tab; [| discriminate].
    destruct (lookup tys r) as [ts|]; [| discriminate].
    destruct (all_some _) as [rest|] eqn:Rest; [| discriminate].
    injection Comp as <-. cbn [map forallb fst snd dec_table globals_below gok].
    rewrite (Scope _ _ Tab), (IH _ _ _ _ Scope Rest). reflexivity.
Qed.


(** Old-table operands in the deltas also belong to the earlier context. *)
Definition next_old_before limit (x : ge * (ge * ge)) : Prop :=
  exists i old ts, old < limit /\
    x = (XGlob i,
      (dec_rows (XPrim (PMinusRows ts) [XPrim PToList [XGlob i]; XPrim PToList [XGlob old]]) ts,
       dec_rows (XPrim (PMinusRows ts) [XPrim PToList [XGlob old]; XPrim PToList [XGlob i]]) ts)).

Lemma cgh_next_b_old_before : forall use_ins hs C rs s acc s' nexts limit,
  cgh_next_b use_ins C rs hs s acc = Some (s', nexts) ->
  Forall next_is_global nexts ->
  Forall (fun x => fst (snd x) < limit) hs ->
  Forall (next_old_before limit) acc ->
  Forall (next_old_before limit) nexts.
Proof.
  intros use_ins.
  induction hs as [|[h [old input]] hs IH]; intros C rs s acc s' nexts limit Run Globals Bounds Acc;
    cbn [cgh_next_b] in Run.
  - injection Run as <- <-. exact Acc.
  - inversion Bounds as [|x xs Bound Rest]; subst. cbn [fst snd] in Bound.
    destruct (tyof C h) as [ts|]; [| discriminate]. cbn [obind] in Run.
    destruct (use_ins && existsb (copy_n (List.length ts)) (rules_of rs h)).
    + destruct (cg_merge _ _ _ _) as [d|]; [| discriminate]. cbn [obind] in Run.
      destruct (cgh_next_b_acc_prefix _ _ _ _ _ _ _ _ Run) as [more E].
      rewrite E, Forall_app in Globals. destruct Globals as [Globals _].
      rewrite Forall_app in Globals. destruct Globals as [_ Globals].
      inversion Globals as [|x xs Bad _]. contradiction Bad.
    + destruct (cg_head C rs h XNil) as [d|]; [| discriminate]. cbn [obind] in Run.
      eapply IH; [exact Run | exact Globals | exact Rest |].
      apply Forall_app. split; [exact Acc |]. constructor; [| constructor].
      exists (gs_ng s), old, ts. auto.
Qed.

Lemma cgh_next_old_before : forall hs C rs s acc s' nexts limit,
  cgh_next C rs hs s acc = Some (s', nexts) ->
  Forall next_is_global nexts ->
  Forall (fun x => fst (snd x) < limit) hs ->
  Forall (next_old_before limit) acc ->
  Forall (next_old_before limit) nexts.
Proof. exact (cgh_next_b_old_before true). Qed.

Theorem genh_b_replacement_layout : forall use_ins fuel src g before tables,
  genh_b use_ins fuel src = Some g ->
  gp_main (gk_step g) = XTup (before ++ tables) ->
  List.length tables = List.length (gk_states g) ->
  Forall table_global tables ->
  exists C n earlier ds xs outs,
    gp_defs (gk_step g) = earlier ++ ds /\
    n = List.length (gk_rels g) + List.length (gk_states g) + List.length earlier /\
    scoped_ctx n C /\
    replacement_defs C (next_rules src) n ds xs /\
    Forall (next_old_before n) xs /\
    forallb (globals_below n) ds = true /\
    forallb (globals_below n) outs = true /\
    tables = map XGlob (List.seq n (List.length ds)) /\
    before = outs ++ map (fun x => fst (snd x)) xs ++ map (fun x => snd (snd x)) xs.
Proof.
  intros use_ins fuel src g before tables Gen Main Len Globals. unfold genh_b in Gen.
  destruct (negb (wf_prog src && rstrict (rsort (map rname (decls src))) && Nat.ltb 0 fuel)) eqn:Ok;
    [discriminate |].
  assert (Fuel : 0 < fuel).
  { apply negb_false_iff in Ok. apply andb_true_iff in Ok as [_ Ok]. apply Nat.ltb_lt; exact Ok. }
  destruct (all_some (map (fun r => option_map (fun ts => (r, ts)) (cols (decls src) r))
    (rsort (map rname (decls src))))) as [tys|]; [| discriminate]. cbn [obind] in Gen.
  match type of Gen with context [all_some (map (lookup tys) ?st)] =>
    set (states := st) in *; destruct (all_some (map (lookup tys) states)) as [stys|]; [| discriminate] end.
  cbn [obind] in Gen.
  match type of Gen with context [all_some (map (lookup ?ridx) states)] =>
    destruct (all_some (map (lookup ridx) states)) as [sins|] eqn:Sins; [| discriminate] end.
  cbn [obind] in Gen.
  match type of Gen with context [cg_strata ?f ?s0 ?ss] =>
    destruct (cg_strata f s0 ss) as [s1|] eqn:Strata; [| discriminate] end.
  cbn [obind] in Gen.
  match type of Gen with context [cgh_next_b ?u ?C ?rs ?hs s1 []] =>
    destruct (cgh_next_b u C rs hs s1 []) as [[s2 nexts]|] eqn:Next; [| discriminate] end.
  cbn [obind] in Gen.
  match type of Gen with context [all_some ?outl] =>
    destruct (all_some outl) as [outt|] eqn:Outs; [| discriminate] end.
  cbn [obind] in Gen. injection Gen as <-.
  cbn [gk_step gp_main gp_defs gk_rels gk_states] in Main, Len |- *.
  injection Main as Main.
  destruct (cgh_next_b_tail _ _ _ _ _ _ _ _ (Forall_nil _) Next) as [_ Lnext].
  assert (Lnext' : List.length nexts = List.length states).
  { cbn [List.length Nat.add] in Lnext. rewrite !length_combine, length_seq in Lnext.
    pose proof (all_some_length' _ _ _ Sins) as Lsins.
    rewrite Lsins, !Nat.min_id in Lnext. exact Lnext. }
  assert (Tabs : map fst nexts = tables).
  { eapply equal_app_suffix; [| rewrite length_map, Lnext', Len; reflexivity].
    rewrite <- Main. rewrite !app_assoc. reflexivity. }
  assert (NextGlobals : Forall next_is_global nexts).
  { rewrite <- Tabs in Globals. rewrite Forall_map in Globals.
    eapply Forall_impl; [| exact Globals]. intros x [i E]. unfold next_is_global. rewrite E. exact I. }
  destruct (cgh_next_b_replacements _ _ _ _ _ _ _ _ Next NextGlobals)
    as (ds & xs & Defs & Ng & Ctx & Nexts & Replacements).
  cbn [app] in Nexts. subst xs.
  assert (Scope : scoped_ctx (gs_ng s1) (gs_ctx s1)).
  { eapply cg_strata_context; [| exact Strata]. cbn [gs_ng gs_ctx]. apply initial_context_scope. }
  destruct (cg_strata_ok _ _ _ _ Fuel Strata) as (ds0 & Ds0 & Ng0 & _).
  assert (Olds : Forall (next_old_before (gs_ng s1)) nexts).
  { eapply cgh_next_b_old_before; [exact Next | exact NextGlobals | | constructor].
    apply Forall_forall. intros [r [old input]] InHs. cbn [fst snd].
    apply in_combine_r in InHs. apply in_combine_l in InHs. apply in_seq in InHs.
    rewrite Ng0. cbn [gs_ng]. lia. }
  exists (gs_ctx s1), (gs_ng s1), (gs_defs s1), ds, nexts,
    (map (fun tt => dec_table (fst tt) (snd tt)) outt).
  split; [exact Defs |]. split.
  { rewrite Ng0, Ds0. cbn [gs_ng gs_defs]. rewrite length_app, length_map, length_combine, length_seq, Nat.min_id. lia. }
  split; [exact Scope |]. split; [exact Replacements |].
  split; [exact Olds |].
  split; [eapply replacement_defs_scope; eassumption |].
  split.
  { eapply generated_outputs_scope; [| exact Outs]. rewrite Ctx. exact Scope. }
  split.
  - rewrite <- Tabs. exact (replacement_defs_tables _ _ _ _ _ Replacements).
  - apply (app_inv_tail (map fst nexts)).
    rewrite Tabs. symmetry. rewrite <- Main, <- Tabs. rewrite !app_assoc. reflexivity.
Qed.

Theorem genh_replacement_layout : forall fuel src g before tables,
  genh fuel src = Some g ->
  gp_main (gk_step g) = XTup (before ++ tables) ->
  List.length tables = List.length (gk_states g) ->
  Forall table_global tables ->
  exists C n earlier ds xs outs,
    gp_defs (gk_step g) = earlier ++ ds /\
    n = List.length (gk_rels g) + List.length (gk_states g) + List.length earlier /\
    scoped_ctx n C /\
    replacement_defs C (next_rules src) n ds xs /\
    Forall (next_old_before n) xs /\
    forallb (globals_below n) ds = true /\
    forallb (globals_below n) outs = true /\
    tables = map XGlob (List.seq n (List.length ds)) /\
    before = outs ++ map (fun x => fst (snd x)) xs ++ map (fun x => snd (snd x)) xs.
Proof. exact (genh_b_replacement_layout true). Qed.

Timeout 300 Print Assumptions genh_replacement_layout.

Theorem proved_st_replacement_layout_b : forall use_ins q p,
  GirWasmCarriedStep.step_pre_b use_ins WasmLib.proved_lib_st q ->
  GirWasmCarriedStep.plan_static WasmLib.proved_lib_st q p ->
  exists C n earlier ds xs outs,
    gp_defs (gk_step (si_gc q)) = earlier ++ ds /\
    n = List.length (cp_Gi p ++ cp_Gt p) + List.length earlier /\
    scoped_ctx n C /\ replacement_defs C (next_rules (si_prog q)) n ds xs /\
    Forall (next_old_before n) xs /\
    forallb (globals_below n) ds = true /\ forallb (globals_below n) outs = true /\
    cp_tables p = map XGlob (List.seq n (List.length ds)) /\
    cp_es p = outs ++ map (fun x => fst (snd x)) xs ++ map (fun x => snd (snd x)) xs.
Proof.
  intros use_ins q p Pre Static.
  pose proof Pre as (Gen & _ & _ & [[Cinv _] _] & _ & Enc & _ & _ & _ & state & inputs & Rep & Facts).
  destruct Cinv as (hp0 & g10 & tail & _ & _ & _ & _ & LenRows & _).
  destruct Rep as [LenStates _]. rewrite length_map in LenStates.
  unfold genh_checked_b in Gen.
  destruct (genh_b use_ins (si_fuel q) (si_prog q)) as [g|] eqn:Eg; [| discriminate].
  destruct (_ && _); [| discriminate]. injection Gen as Eqg. subst g.
  assert (States : List.length (gk_states (si_gc q)) = List.length (si_sts q)).
  { rewrite (proj2 (proj2 (genh_b_rels _ _ _ _ Eg))). lia. }
  assert (Inputs : List.length (si_ins q) = List.length (gk_rels (si_gc q))).
  { rewrite (encode_rels_length _ _ _ _ Enc), Facts, length_split_rels. reflexivity. }
  pose proof Static as (_ & _ & _ & _ & Main & Tail & Tabs & _ & _ & _ & _ & _ & Defs & _ & _ & _ & _ & _ & _ & Code & _).
  pose proof Code as (_ & Input & tc & cc & cx & mk & cr & kr & c3 & c4 & epi & c5 & te & c6 & c7 & c8 & c9 & c10 &
    Ec & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Tg & _ & Ltc & _).
  assert (Ty : forallb is_tab_ty tc = true).
  { pose proof (proved_st_tables_arrays_b use_ins q p Pre Static) as Ya. rewrite Tg in Ya.
    apply forallb_forall. intros t InT.
    pose proof (proj1 (forallb_forall _ _) Ya t InT) as Y.
    destruct t; try discriminate Y; reflexivity. }
  destruct (tables_globs _ _ _ _ _ _ _ _ proved_lib_st_no_insertion Tail Ec Ty) as [indices Tables].
  assert (Globals : Forall table_global (cp_tables p)).
  { rewrite Tables, Forall_map. apply Forall_forall. intros i _. exists i; reflexivity. }
  assert (Len : List.length (cp_tables p) = List.length (gk_states (si_gc q))).
  { rewrite States, <- Ltc. symmetry. exact (cexps_length _ _ _ _ _ _ _ _ _ Ec). }
  assert (LG : List.length (cp_Gi p ++ cp_Gt p) =
    List.length (gk_rels (si_gc q)) + List.length (gk_states (si_gc q))).
  { destruct (in_globals_static _ _ _ _ _ _ Input) as [_ [Li _]].
    destruct (tab_globals_static _ _ _ _ _ _ Tabs) as [_ [Lt _]].
    rewrite length_app, Li, Lt, Inputs, States. reflexivity. }
  destruct (genh_b_replacement_layout _ _ _ _ _ _ Eg Main Len Globals)
    as (C & n & earlier & ds & xs & outs & D & N & Rest).
  exists C, n, earlier, ds, xs, outs. split; [exact D |]. split; [rewrite LG; exact N | exact Rest].
Qed.

Theorem proved_st_replacement_layout : forall q p,
  GirWasmCarriedStep.step_pre WasmLib.proved_lib_st q ->
  GirWasmCarriedStep.plan_static WasmLib.proved_lib_st q p ->
  exists C n earlier ds xs outs,
    gp_defs (gk_step (si_gc q)) = earlier ++ ds /\
    n = List.length (cp_Gi p ++ cp_Gt p) + List.length earlier /\
    scoped_ctx n C /\ replacement_defs C (next_rules (si_prog q)) n ds xs /\
    Forall (next_old_before n) xs /\
    forallb (globals_below n) ds = true /\ forallb (globals_below n) outs = true /\
    cp_tables p = map XGlob (List.seq n (List.length ds)) /\
    cp_es p = outs ++ map (fun x => fst (snd x)) xs ++ map (fun x => snd (snd x)) xs.
Proof. exact (proved_st_replacement_layout_b true). Qed.

Timeout 300 Print Assumptions proved_st_replacement_layout_b.
Timeout 300 Print Assumptions proved_st_replacement_layout.
