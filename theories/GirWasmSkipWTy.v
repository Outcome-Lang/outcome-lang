(** * The types of genw's encoded tables (#257)

    The provenance lemmas of [GirWasmSkipWOuter] take a relation's
    encoded table (the table a head's or a state's next table is computed
    from) at the carried table's type [YA (tab_ty tk)]. Here those types,
    from the code ([GirWasmSkipWGen]'s [enc_st], [enc_hd]):

    - [enc_rows_ty]: a relation's input rows encoded are a list of rows of
      its columns, exactly ([GirWasmCarriedLoadPath.enc_rows_list] gives
      only a list);
    - [enc_st_ty]: a state relation's encoded table has its carried
      table's type (the merge's result is its first argument's);
    - [enc_hd_ty]: another relation's is an array of its columns' rows;
    - [load_head_ty]: the load's empty head table, checked against the
      carried schema, ties a head's columns to its carried table's. Closed. *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From OC Require Import Types Order Expr Plan Gir GirProof GirGen GirSkip GirSkipW
  WasmSub GirWasm GirWasmProof GirWasmSim GirWasmSimAll GirWasmPrimAll GirWasmTick GirWasmCarriedSuffixTab
  WasmLib WasmLibStFoot GirWasmWrites GirWasmCarried GirWasmCarriedStateAlloc GirWasmCarriedLoadPath GirWasmCarriedLoadObl
  GirWasmPipe GirWasmPipeT GirWasmSkipWTables GirWasmSkipWGen.
Import ListNotations.
Set Default Timeout 60.

Lemma sub_self : forall t, sub t t = true.
Proof. intros t. unfold sub. rewrite load_join_self. apply GirWasmProof.gty_eqb_refl. Qed.

Lemma acc_fix_two : forall n body x y r, body x = Some y -> sub y x = false -> join x y = Some y -> body y = Some y ->
  acc_fix n body x = Some r -> r = y.
Proof.
  intros [|[|n]] body x y r B1 S1 J1 B2 H; cbn [acc_fix] in H; [discriminate | |].
  - rewrite B1 in H. cbn [obind] in H. rewrite S1, J1 in H. cbn [obind acc_fix] in H. discriminate.
  - rewrite B1 in H. cbn [obind] in H. rewrite S1, J1 in H. cbn [obind acc_fix] in H.
    rewrite B2 in H. cbn [obind] in H. rewrite sub_self in H. injection H as <-. reflexivity.
Qed.

Lemma enc_rows_ty : forall L db Gs Rs i tys its loc c t code c',
  nth_error Gs i = Some (YV (YRaw its), loc) ->
  cexp L db Gs Rs (enc_rows i tys) c = Some (t, code, c') -> t = YL (YT (map ty_gty tys)).
Proof.
  intros L db Gs Rs i tys its loc c t code c' Gi H.
  assert (Cp : forall c0, cprim L (PRowEnc tys) [YRaw its] c0 =
    if tys_eqb tys its then Some (YT (map ty_gty tys), [], c0) else None).
  { intros c0. unfold cprim, cprim0. cbn [reads_tables existsb gty_eqb andb]. reflexivity. }
  cbn [enc_rows cexp] in H. unfold memo_body in H. rewrite Gi in H.
  repeat progress cbn [obind fst snd uses Nat.eqb orb nth_error fresh_vt fresh] in H.
  rewrite ?Cp in H.
  destruct (tys_eqb tys its) eqn:Types;
    repeat progress cbn [obind fst snd is_scalar negb] in H; [| discriminate].
  lazymatch type of H with context [acc_fix ?n ?body (YL ?te)] =>
    destruct (acc_fix n body (YL te)) as [ta|] eqn:EA; cbn [obind] in H; [| discriminate];
    assert (T : ta = YL (YT (map ty_gty tys)))
  end.
  { assert (JL : join_list join (map ty_gty tys) (map ty_gty tys) = Some (map ty_gty tys)).
    { pose proof (load_join_self (YT (map ty_gty tys))) as J. cbn [join] in J.
      destruct (join_list join (map ty_gty tys) (map ty_gty tys)); [injection J as ->; reflexivity | discriminate]. }
    eapply acc_fix_two; [| | | | exact EA].
    - cbn. rewrite ?Cp, ?Types. cbn. reflexivity.
    - cbn. reflexivity.
    - cbn. reflexivity.
    - cbn. rewrite ?Cp, ?Types. cbn. rewrite JL. cbn. reflexivity. }
  subst ta.
  repeat first [progress cbn [obind fst snd option_map fst4] in H | match type of H with
    | context [match ?q with _ => _ end] => destruct q eqn:?Eq; try discriminate
    | context [if ?q then _ else _] => destruct q eqn:?Eq; try discriminate
  end].
  injection H as <- _ _. reflexivity.
Qed.

Timeout 300 Print Assumptions enc_rows_ty.

(** A carried or array table's rows as a vector. *)
Lemma tolist_ty : forall db Gs Rs g a kg c t code c',
  nth_error Gs g = Some (YRef (YT a), kg) \/ nth_error Gs g = Some (YA (YT a), kg) ->
  cexp proved_lib_st db Gs Rs (XPrim PToList [XGlob g]) c = Some (t, code, c') -> t = YV (YT a).
Proof.
  intros db Gs Rs g a kg c t code c' Eg Comp.
  rewrite cexp_prim_gen in Comp by (intros x y [E _]; discriminate E).
  cbn [cexps cexp] in Comp.
  destruct Eg as [Eg | Eg]; rewrite Eg in Comp; cbn [obind] in Comp;
    unfold cprim in Comp; cbn [reads_tables andb existsb orb is_ref] in Comp.
  - destruct (view_args [YRef (YT a)] c) as [vc c1]. unfold cprim0 in Comp. cbn [map as_arr existsb gty_eqb orb] in Comp.
    unfold lib_call in Comp.
    destruct (pl_inst proved_lib_st PToList [YA (YT a)]) as [[rt f]|] eqn:I; [| discriminate].
    destruct (tolist_inst _ _ _ I) as (x & Ex & -> & _). injection Ex as <-. injection Comp as <- _ _. reflexivity.
  - unfold cprim0 in Comp. cbn [existsb gty_eqb orb] in Comp. unfold lib_call in Comp.
    destruct (pl_inst proved_lib_st PToList [YA (YT a)]) as [[rt f]|] eqn:I; [| discriminate].
    destruct (tolist_inst _ _ _ I) as (x & Ex & -> & _). injection Ex as <-. injection Comp as <- _ _. reflexivity.
Qed.

(** A state relation's encoded table has its carried table's type. *)
Lemma enc_st_ty : forall db Gs Rs r gk ts its lr a lk c t code c',
  nth_error Gs r = Some (YV (YRaw its), lr) -> nth_error Gs gk = Some (YRef (YT a), lk) ->
  forallb WasmRows.flat_col a = true ->
  cexp proved_lib_st db Gs Rs (XMatchL (XGlob r) (XGlob gk)
    (XPrim PArr [XPrim (PMergeRows ts) [XPrim PToList [XGlob gk]; enc_rows r ts]])) c = Some (t, code, c') ->
  t = YA (YT a).
Proof.
  intros db Gs Rs r gk ts its lr a lk c t code c' Er Ek Fl H.
  remember (XPrim PArr [XPrim (PMergeRows ts) [XPrim PToList [XGlob gk]; enc_rows r ts]]) as cb eqn:Ecb.
  cbn [cexp] in H. rewrite Er in H. cbn [obind] in H.
  destruct (fresh_vt I32 c) as [kp c2]. destruct (fresh_vt I32 c2) as [kn c3].
  destruct (fresh (YRaw its) c3) as [kh c4]. destruct (fresh (YV (YRaw its)) c4) as [kt c5].
  rewrite Ek in H. cbn [obind] in H.
  set (Rs' := (YRaw its, kh) :: (YV (YRaw its), kt) :: Rs) in H.
  set (m := XPrim (PMergeRows ts) [XPrim PToList [XGlob gk]; enc_rows r ts]) in Ecb.
  destruct (cexp proved_lib_st db Gs Rs' cb c5) as [[[t2 cc] c6]|] eqn:E2; [| discriminate].
  subst cb.
  destruct (jc (YRef (YT a)) t2) as [t0|] eqn:J; [| discriminate].
  destruct (fresh t0 c6) as [k c7]. injection H as <- _ _.
  (* the merge's type: its first argument's *)
  rewrite cexp_prim_gen in E2 by (intros x y [E _]; discriminate E). cbn [cexps] in E2.
  destruct (cexp proved_lib_st db Gs Rs' m c5) as [[[tm cm] c8]|] eqn:Em; [| discriminate].
  cbn beta iota in E2.
  unfold m in Em. rewrite cexp_prim_gen in Em by (intros x y [E _]; discriminate E). cbn [cexps] in Em.
  destruct (cexp proved_lib_st db Gs Rs' (XPrim PToList [XGlob gk]) c5) as [[[ta ca] c9]|] eqn:Ea; [| discriminate].
  destruct (cexp proved_lib_st db Gs Rs' (enc_rows r ts) c9) as [[[tb cb] c10]|] eqn:Eb; [| discriminate].
  cbn beta iota in Em.
  rewrite (tolist_ty _ _ _ _ _ _ _ _ _ _ (or_introl Ek) Ea) in Em.
  rewrite (enc_rows_ty _ _ _ _ _ _ _ _ _ _ _ _ Er Eb) in Em.
  unfold cprim, cprim0 in Em. cbn [reads_tables andb existsb gty_eqb orb] in Em. unfold lib_call in Em.
  destruct (pl_inst proved_lib_st (PMergeRows ts) [YV (YT a); YL (YT (map ty_gty ts))]) as [[rt f]|] eqn:I; [| discriminate].
  change (PMergeRows ts) with (WasmMergeV.mv_prim false ts) in I.
  rewrite (merge_vec_rt _ _ _ _ _ _ I) in Em. injection Em as <- _ _.
  unfold cprim, cprim0 in E2. cbn [reads_tables andb existsb gty_eqb orb] in E2. unfold lib_call in E2.
  change (pl_inst proved_lib_st PArr [YV (YT a)]) with (proved_inst_st PArr [YV (YT a)]) in E2.
  unfold proved_inst_st, proved_inst in E2. injection E2 as <- _ _.
  cbn [jc] in J. rewrite load_join_self in J. injection J as <-. reflexivity.
Qed.

(** Another relation's encoded table: an array of its columns' rows. *)
Lemma enc_hd_ty : forall L db Gs Rs r ts its lr c t code c',
  (forall x rt f, pl_inst L PArr [YL x] = Some (rt, f) -> rt = YA x) ->
  nth_error Gs r = Some (YV (YRaw its), lr) ->
  cexp L db Gs Rs (XPrim PArr [enc_rows r ts]) c = Some (t, code, c') -> t = YA (YT (map ty_gty ts)).
Proof.
  intros L db Gs Rs r ts its lr c t code c' Arr Er H.
  rewrite cexp_prim_gen in H by (intros x y [E _]; discriminate E). cbn [cexps] in H.
  destruct (cexp L db Gs Rs (enc_rows r ts) c) as [[[te ce] c1]|] eqn:Ee; [| discriminate].
  cbn beta iota in H. rewrite (enc_rows_ty _ _ _ _ _ _ _ _ _ _ _ _ Er Ee) in H.
  unfold cprim, cprim0 in H. cbn [reads_tables andb existsb gty_eqb orb] in H. unfold lib_call in H.
  destruct (pl_inst L PArr [YL (YT (map ty_gty ts))]) as [[rt f]|] eqn:I; [| discriminate].
  rewrite (Arr _ _ _ I) in H. injection H as <- _ _. reflexivity.
Qed.

(** The load's empty head table: an array of the head's columns' rows. *)
Lemma load_head_ty : forall db Gs Rs ts c t code c',
  cexp proved_lib_st db Gs Rs (XPrim PArr [XPrim (PSortRows ts) [XNil]]) c = Some (t, code, c') ->
  t = YA (YT (map ty_gty ts)).
Proof.
  intros db Gs Rs ts c t code c' H.
  rewrite cexp_prim_gen in H by (intros x y [E _]; discriminate E). cbn [cexps] in H.
  destruct (cexp proved_lib_st db Gs Rs (XPrim (PSortRows ts) [XNil]) c) as [[[ts0 cs] c1]|] eqn:Es; [| discriminate].
  cbn beta iota in H.
  rewrite cexp_prim_gen in Es by (intros x y [E _]; discriminate E). cbn [cexps cexp] in Es.
  unfold cprim, cprim0 in Es. cbn [reads_tables andb existsb gty_eqb orb] in Es. unfold lib_call in Es.
  change (pl_inst proved_lib_st (PSortRows ts) [YL YBot]) with (proved_inst_st (PSortRows ts) [YL YBot]) in Es.
  unfold proved_inst_st, proved_inst, st_inst in Es. cbn beta iota in Es. injection Es as <- _ _.
  unfold cprim, cprim0 in H. cbn [reads_tables andb existsb gty_eqb orb] in H. unfold lib_call in H.
  change (pl_inst proved_lib_st PArr [YV (YT (map ty_gty ts))]) with (proved_inst_st PArr [YV (YT (map ty_gty ts))]) in H.
  unfold proved_inst_st, proved_inst in H. injection H as <- _ _. reflexivity.
Qed.

Timeout 300 Print Assumptions enc_st_ty.
Timeout 300 Print Assumptions enc_hd_ty.
Timeout 300 Print Assumptions load_head_ty.

(** A table the load leaves, of an array type: the carried schema's rows. *)
Lemma load_tab_ty : forall L db load sts c0 fl c1 j e tys te,
  cload L db load sts c0 = Some (fl, c1) ->
  gp_main load = XTup (map XGlob (List.seq (length sts) (length sts))) ->
  nth_error (gp_defs load) j = Some e -> nth_error sts j = Some tys ->
  (forall Gs Rs c t code c', cexp L db Gs Rs e c = Some (t, code, c') -> t = YA te) ->
  te = YT (map ty_gty tys).
Proof.
  intros L db load sts c0 fl c1 j e tys te H Main Ej Es Te.
  unfold cload in H.
  destruct (in_globals 0 sts (mk_cst [I32] (c_data c0) (c_insts c0))) as [[Gi pro] cg] eqn:Ein.
  destruct (cdefs L db Gi (gp_defs load) cg) as [[[Gs cd] c2]|] eqn:Ed; [| discriminate]. cbn [obind] in H.
  destruct (cexp L db Gs [] (gp_main load) c2) as [[[rt cm] c3]|] eqn:Em; [| discriminate]. cbn [obind] in H.
  destruct rt as [| | | | |ts| | | | | |]; try discriminate.
  destruct (Nat.eqb (length ts) (length sts) && forallb tab_type_ok (combine ts sts)) eqn:Ck; [| discriminate].
  apply andb_true_iff in Ck as [Lk Ok]. apply PeanoNat.Nat.eqb_eq in Lk.
  destruct (in_globals_static _ _ _ _ _ _ Ein) as [_ [LGi _]].
  rewrite Main in Em.
  destruct (cexp_tup_types L _ _ _ _ _ _ _ _ Em) as (ts' & codes & c4 & Ets & Ety). injection Ety as <-.
  assert (Lj : j < length sts) by (apply nth_error_Some; congruence).
  destruct (cexps_nth_glob L _ _ _ _ _ _ _ _ j (length sts + j) Ets
    ltac:(rewrite nth_error_map, nth_error_seq' by exact Lj; reflexivity)) as (t & k & Eg & Etj).
  destruct (cdefs_env _ _ _ _ _ _ _ _ _ _ Ed Ej) as (ci & t' & ce & c5 & k' & Ec & Et').
  rewrite LGi, Eg in Et'. injection Et' as <- <-.
  rewrite (Te _ _ _ _ _ _ Ec) in Etj.
  destruct (tab_type_ok_nth ts sts j (YA te) tys Ok Lk Etj Es) as [E | E]; [| discriminate E].
  injection E as ->. reflexivity.
Qed.

Timeout 300 Print Assumptions load_tab_ty.
