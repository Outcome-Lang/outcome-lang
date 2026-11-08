(** * The simulation for every construct proved so far

    One induction over GIR expressions combining the cases:
    - [GirWasmSim]: variables, globals, [XLet], [XIf], [XBail], [not] and
      the comparison/boolean operators ([prim_simx]);
    - [GirWasmCons]: constants ([cconst_sim]), sums ([XInl], [XInr],
      [XCase]), lists ([XNil], [XCons], [XMatchL]), records ([XTup],
      [XProj]), [XWith], [XGLet];
    - [GirWasmLoopCases], [GirWasmFoldL] (agent B): [XWhile], [XRange] and
      [XFoldR] (over cells, arrays, and [YBot]) except the map shapes.

    [okA] is the fragment: every construct but the map shapes of
    [XRange]/[XFoldR] (whose [map_code] needs the footprint argument),
    string concatenation, and the primitives other than [not] and the
    operators of [fop]. [compile_value_sound_all] is the program-level
    statement for it. *)

From Stdlib Require Import ZArith NArith List Bool Lia.
From OC Require Import Types Order Expr Plan Gir WasmSub GirWasm GirWasmAlloc GirWasmProof GirWasmFrag GirWasmMem
  GirWasmSim GirWasmCons GirWasmLoop GirWasmLoopSim GirWasmWrites GirWasmLoopCases GirWasmFoldL.
Import ListNotations.

Local Open Scope Z_scope.

Definition is_map (i b : ge) : bool :=
  match i, b with XNil, XCons _ (XVar 1) => true | _, _ => false end.

Lemma is_map_false : forall i b, is_map i b = false -> ~ map_shape i b.
Proof. intros i b H [h [-> ->]]. discriminate H. Qed.

Fixpoint okA (e : ge) : bool :=
  match e with
  | XVar _ | XGlob _ | XConst _ | XNil | XBail => true
  | XLet a b | XGLet a b | XCons a b => okA a && okA b
  | XWith es b => forallb okA es && okA b
  | XIf a b c | XCase a b c | XMatchL a b c => okA a && okA b && okA c
  | XTup es => forallb okA es
  | XProj _ _ a | XInl a | XInr a => okA a
  | XFoldR l i b => okA l && okA i && okA b && negb (is_map i b)
  | XRange lo hi i b => okA lo && okA hi && okA i && okA b && negb (is_map i b)
  | XWhile n s c b => okA n && okA s && okA c && okA b
  | XPrim (PUn ONot) es => forallb okA es
  | XPrim (PBin o) es => fop o && forallb okA es
  | XPrim _ _ => false
  end.

Lemma sime_all : forall L db e, sime L db e -> sim_all L db e.
Proof. intros L db e H. exact H. Qed.

Lemma inl_sim : forall L db a, sime L db a -> sime L db (XInl a).
Proof.
  intros L db a IHa Gs Rs c t code c' Hc. cbn [cexp] in Hc.
  destruct (cexp L db Gs Rs a c) as [[[ta ca] c1]|] eqn:E1; [| discriminate].
  destruct (mk_sum 0 ta c1) as [mk c2] eqn:Em. injection Hc as <- <- <-.
  eapply inl_gen; [exact (IHa _ _ _ _ _ _ E1) | exact Em |]. intros G rho x Ex. cbn [geval]. rewrite Ex. reflexivity.
Qed.

Lemma inr_sim : forall L db a, sime L db a -> sime L db (XInr a).
Proof.
  intros L db a IHa Gs Rs c t code c' Hc. cbn [cexp] in Hc.
  destruct (cexp L db Gs Rs a c) as [[[ta ca] c1]|] eqn:E1; [| discriminate].
  destruct (mk_sum 1 ta c1) as [mk c2] eqn:Em. injection Hc as <- <- <-.
  eapply inr_gen; [exact (IHa _ _ _ _ _ _ E1) | exact Em |]. intros G rho x Ex. cbn [geval]. rewrite Ex. reflexivity.
Qed.

(** [XFoldR] by the type of the list: cells, an array, or [YBot]. *)
Lemma fold_sim : forall L db el ei eb, sime L db el -> sime L db ei -> sime L db eb -> ~ map_shape ei eb ->
  sime L db (XFoldR el ei eb).
Proof.
  intros L db el ei eb IHl IHi IHb Hnm Gs Rs c t code c' Hc.
  destruct (cexp L db Gs Rs el c) as [[[tl cl] c1]|] eqn:El;
    [| cbn [cexp] in Hc; rewrite El in Hc; discriminate].
  destruct tl as [| | | | |xs|a1 a2|te|x|te|x|xs];
    try (cbn [cexp] in Hc; rewrite El in Hc; discriminate).
  - eapply foldr_bot_sim; [apply sime_all, IHl | exact El | exact Hc].
  - eapply foldl_sim; [apply sime_all, IHl | apply sime_all, IHi | apply sime_all, IHb | exact El | exact Hc].
  - eapply foldv_sim_nomap; [apply sime_all, IHl | apply sime_all, IHi | apply sime_all, IHb | exact Hnm | exact El | exact Hc].
Qed.

Lemma all_sime : forall L db es, Forall (fun e => okA e = true -> sime L db e) es -> forallb okA es = true ->
  Forall (sime L db) es.
Proof.
  intros L db es H. induction H as [|x l Hx Hl IH]; intros Ha; constructor; cbn [forallb] in Ha;
    apply andb_true_iff in Ha as [H1 H2]; auto.
Qed.

Ltac andb_split :=
  repeat match goal with H : _ && _ = true |- _ => apply andb_true_iff in H as [? ?] end;
  repeat match goal with H : negb _ = true |- _ => apply negb_true_iff in H end.

Theorem sim_all_ok : forall L, lib_ok alloc L -> forall db e, okA e = true -> sime L db e.
Proof.
  intros L Hlib db. apply (ge_ind' (fun e => okA e = true -> sime L db e)).
  - intros i _. apply var_simx.
  - intros i _. apply glob_simx.
  - intros g _ Gs Rs c t code c' Hc. exact (cconst_sim L db Gs Rs g c t code c' Hc).
  - intros a b IHa IHb H. cbn [okA] in H. andb_split. apply let_sim; auto.
  - intros es b IHes IHb H. cbn [okA] in H. andb_split. apply with_sim; [apply all_sime |]; auto.
  - intros a b c IHa IHb IHc H. cbn [okA] in H. andb_split. apply if_sim; auto.
  - intros es IHes H. cbn [okA] in H. apply tup_sim, all_sime; auto.
  - intros n i a IHa H. cbn [okA] in H. apply proj_sim; auto.
  - intros a IHa H. cbn [okA] in H. apply inl_sim; auto.
  - intros a IHa H. cbn [okA] in H. apply inr_sim; auto.
  - intros a l r IHa IHl IHr H. cbn [okA] in H. andb_split. apply case_sim; auto.
  - intros _. apply nil_sim.
  - intros h t IHh IHt H. cbn [okA] in H. andb_split. apply cons_sim; auto.
  - intros l i b IHl IHi IHb H. cbn [okA] in H. andb_split. apply fold_sim; auto. apply is_map_false; assumption.
  - intros lo hi i b IHlo IHhi IHi IHb H. cbn [okA] in H. andb_split.
    apply range_sim_nomap; try (apply sime_all; auto). apply is_map_false; assumption.
  - intros n s c b IHn IHs IHc IHb H. cbn [okA] in H. andb_split. apply while_sim; apply sime_all; auto.
  - intros a b IHa IHb H. cbn [okA] in H. andb_split. apply glet_sim; auto.
  - intros l n c IHl IHn IHc H. cbn [okA] in H. andb_split. apply matchl_sim; auto.
  - intros p es IHes H. destruct p; cbn [okA] in H; try discriminate.
    + destruct o; try discriminate. apply (prim_simx L Hlib db); [left; reflexivity | apply all_sime; auto].
    + apply andb_true_iff in H as [Ho Hes]. apply (prim_simx L Hlib db); [right; exists o; auto | apply all_sime; auto].
  - intros _. apply bail_simx.
Qed.

(** A compiled program of the constructs of [okA], called with a memory
    holding the static data below the arena's top, returns normally only
    with [run_prog]'s value, laid out at its type below the new top. *)
Theorem compile_value_sound_all : forall L p M rt F g m hp s st,
  lib_ok alloc L -> forallb okA (gp_defs p) = true -> okA (gp_main p) = true ->
  compile_value L p = Some (M, rt) ->
  arena g m hp -> Forall (fun d => data_ok (d_offset d) (d_bytes d) (mem_bytes m) hp) (wm_data M) ->
  invoke F M (entry_index M) [] g m = ONormal s st ->
  exists v hp', run_prog p [] = Some v /\ arena (s_globals s) (s_mem s) hp' /\ (hp <= hp')%N /\
    rflat (mem_bytes (s_mem s)) hp' rt (rev st) v.
Proof.
  intros L p M rt F g m hp s st Hlib. apply (compile_value_sound L okA).
  intros e db H. exact (sim_all_ok L Hlib db e H).
Qed.

Print Assumptions sim_all_ok.
Print Assumptions compile_value_sound_all.
