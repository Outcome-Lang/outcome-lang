(** * A recursive cached stratum's next tables (#257, H2)

    genw's [skip_stratum] over [GirGen.cg_rec]: the computed side of the
    skip tuple is the first round, the loop over the later rounds, and
    the loop's tables projected; the record's field of a head is the
    head's table before (its encoding's), or an array born in the first
    round or in the loop ([rec_then], the hypothesis
    [GirWasmSkipWOuter.skip_proj_tout] asks of a computed side). *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Order Expr Plan Gir GirProof GirGen GirSkip GirSkipW
  WasmSub GirWasm GirWasmProof GirWasmFrag GirWasmMem GirWasmSim GirWasmSimAll GirWasmCons GirWasmFoot GirWasmWrites
  WasmPrims WasmBridge WasmRows WasmMerge WasmMergeV WasmSortCall WasmRowOrigin WasmOrigin WasmRowFoot WasmArrList
  WasmPrimToList WasmPrimNil WasmPrimMergeL WasmPrimMergeLL WasmPrimSortL WasmPrimArrPtr WasmRowsList
  GirWasmCarried GirWasmCarriedStateOrigin GirWasmCarriedStateAlloc GirWasmPrimAll
  WasmLib WasmLibStFoot GirWasmFootSim GirWasmRFoot GirWasmRFootSim GirWasmRFootAll GirWasmRFootCons
  GirWasmRLibFoot GirWasmSkipWProv GirWasmBirth GirWasmCarriedStateShape GirWasmCarriedLoadX WasmLibStRAll GirWasmDefinitionTrace GirWasmBorn GirWasmCarriedLoadClose
  GirWasmPipe GirWasmPipeT GirWasmPipeV GirWasmCarriedSuffixTab GirWasmCarriedLoadObl GirWasmSkipWTables
  GirWasmTickOut GirWasmCarriedLoad GirWasmCarriedPrefix GirWasmCarriedStepObl GirFuse GirWasmLoop GirWasmLoopSim
  GirWasmRFootLoop GirWasmSkipWOuter GirWasmBornLoop.
Import GirWasm GirWasmProof.
Import ListNotations.
Local Open Scope N_scope.
Set Default Timeout 60.

(** A loop started from a global: that global's type is below the loop's state's. *)
Lemma while_sub_start : forall L db Gs Rs en g0 ec eb c ta code c' t0 k0,
  cexp L db Gs Rs (XWhile en (XGlob g0) ec eb) c = Some (ta, code, c') -> nth_error Gs g0 = Some (t0, k0) ->
  sub t0 ta = true.
Proof.
  intros L db Gs Rs en g0 ec eb c ta code c' t0 k0 Hc Eg0.
  cbn [cexp] in Hc.
  destruct (cexp L db Gs Rs en c) as [[[tn cn] c1]|] eqn:E1; [| discriminate].
  rewrite Eg0 in Hc. cbn [obind] in Hc.
  unfold memo_body, fresh, fresh_vt in Hc. cbn [fst snd] in Hc.
  match type of Hc with context [acc_fix ?n ?f ?x] => destruct (acc_fix n f x) as [ta'|] eqn:Ea; [| discriminate] end.
  cbv beta iota zeta in Hc.
  match type of Hc with context [cexp L db Gs ?R ec ?cc] =>
    destruct (cexp L db Gs R ec cc) as [[[tc cc0] c5]|] eqn:Ec; [| discriminate] end.
  match type of Hc with context [cexp L db Gs ?R eb ?cc] =>
    destruct (cexp L db Gs R eb cc) as [[[tb cb] c6]|] eqn:Eb; [| discriminate] end.
  cbv beta iota zeta in Hc.
  destruct (sub tn YI && sub t0 ta' && sub tb ta' && sub tc YB) eqn:Hs; [| discriminate].
  apply andb_true_iff in Hs as [Hs _]. apply andb_true_iff in Hs as [Hs _]. apply andb_true_iff in Hs as [_ S2].
  injection Hc as <- _ _. exact S2.
Qed.

(** The definitions [GirGen.cg_rec] makes, the first round's global at [n]. *)
Definition rec_ds (kr : nat) (tss : list (list ty)) (tabs : list nat) (news news1 : list ge) (fuel : Z)
    (projs : list ge) (n : nat) : list ge :=
  lets news1 (round_tup kr tss tabs)
  :: XWhile (XConst (GI fuel)) (XGlob n) (XProj (S (kr + kr)) 0 (XVar 0))
       (xglets (kr + kr) (kr + kr) (lets news (round_tup kr tss (List.seq (S n) kr))))
  :: projs.

(** A round tuple's component types, at a table component. *)
Lemma round_comp_type : forall k tss tabs j T ts db Gs Rs c tr code c' a kT,
  List.length tabs = k -> List.length tss = k -> nth_error tabs j = Some T -> nth_error tss j = Some ts ->
  nth_error Gs T = Some (YA (YT a), kT) -> forallb WasmRows.flat_col a = true ->
  cexp proved_lib_st db Gs Rs (round_tup k tss tabs) c = Some (YT tr, code, c') ->
  nth_error tr (S j) = Some YBot \/ nth_error tr (S j) = Some (YA (YT a)).
Proof.
  intros k tss tabs j T ts db Gs Rs c tr code c' a kT Lt Ls Et Es EgT Fl Comp.
  destruct (round_tup_split k tss tabs j T ts Lt Ls Et Es) as (es1 & es2 & Esp & Les1).
  rewrite Esp in Comp. rewrite cexp_tup in Comp.
  destruct (cexps proved_lib_st db Gs Rs (es1 ++ round_comp ts T (k - S j) :: es2) c) as [[[ts0 codes] c1]|] eqn:Ecs;
    [| discriminate].
  cbn beta iota in Comp. destruct (mk_record ts0 c1) as [mk c3]. injection Comp as -> _ _.
  destruct (cexps_app_inv _ _ _ _ _ _ _ _ _ _ Ecs) as (ts1 & codes1 & c2 & ts2' & codes2' & E1 & E2' & -> & _).
  rewrite cexps_cons in E2'.
  destruct (cexp proved_lib_st db Gs Rs (round_comp ts T (k - S j)) c2) as [[[te ce] c4]|] eqn:Ee; [| discriminate].
  cbn beta iota in E2'.
  destruct (cexps proved_lib_st db Gs Rs es2 c4) as [[[ts2 codes2] c5]|]; [| discriminate].
  injection E2' as <- _ _.
  pose proof (cexps_length _ _ _ _ _ _ _ _ _ E1) as L1.
  assert (Ej : nth_error (ts1 ++ te :: ts2) (S j) = Some te).
  { rewrite nth_error_app2 by lia. replace (S j - List.length ts1)%nat with O by lia. reflexivity. }
  rewrite Ej.
  assert (TyA : gtypedA Gs a [T]) by (intros g [<- | []]; exists kT; exact EgT).
  destruct (tsf_ty_A _ _ _ (round_comp_tsf ts T (k - S j)) _ _ _ _ _ _ _ Fl TyA Ee) as [-> | ->]; auto.
Qed.


(** A body run after definitions, against a region every global avoids:
    the region avoids the body's value too ([glets_birth]'s end). *)
Lemma body_fsR : forall L, lib_ok alloc L -> lib_okR alloc L ->
  forall body db Gs c t cb c' M F cE G s hp sf ws a b hpf v,
  okA body = true -> cexp L db Gs [] body c = Some (t, cb, c') -> ext c' cE ->
  fpreR a b L db M cE Gs [] G [] (length (c_locals c)) hp s ->
  seq (step M (exec F M)) cb s [] = ONormal sf (rev ws) ->
  arena (s_globals sf) (s_mem sf) hpf -> geval G [] body = Some v -> rflat (mem_bytes (s_mem sf)) hpf t ws v ->
  b <= hpf /\ fsR a b (mem_bytes (s_mem sf)) hpf t ws v.
Proof.
  intros L Lib LibR body db Gs c t cb c' M F cE G s hp sf ws a b hpf v Gb Eb Ext PreF Rb Arf Ev Rv.
  destruct (sim_all_ok L Lib db body Gb _ _ _ _ _ _ Eb) as [Xb Wb].
  pose proof PreF as (InvF & Bh & Dat & FG & FR).
  pose proof (proj2 (sime_r_all L db body Lib LibR Gb) Gs [] c t cb c' Eb) as SR.
  pose proof (SR M F G [] s [] hp cE a b Ext InvF Bh Dat FG FR) as WR.
  pose proof (Wb M F G [] s [] hp cE Ext InvF) as WS.
  destruct (cl_wp_run _ _ _ _ _ _ _ _ WS Rb) as (_ & hp' & Gr & v' & ws' & Ev' & St & Rv').
  pose proof (cl_wp_run _ _ _ _ _ _ _ _ WR Rb) as Post.
  assert (Eh : hp' = hpf) by (eapply GirWasmFootSim.arena_top; [exact (proj1 (proj2 (proj2 Gr))) | exact Arf]).
  subst hp'.
  rewrite Ev in Ev'. injection Ev' as <-.
  rewrite app_nil_r in St. apply (f_equal (@rev val)) in St. rewrite !rev_involutive in St. subst ws'.
  split; [destruct Gr as (_ & _ & _ & [_ Le]); lia |].
  apply (Post hpf v ws Gr); [rewrite app_nil_r; reflexivity | exact Ev | exact Rv].
Qed.

(** [fwords_mono], the record read in the later memory. *)
Lemma fwords_mono_r : forall m m' lim lim' tsa i te off ws v,
  nth_error tsa i = Some (YA te) -> nth_error (offsets 0 tsa) i = Some off ->
  rflat m' lim (YT tsa) ws v -> mono m m' lim lim' -> fwords m' ws off = fwords m ws off.
Proof.
  intros m m' lim lim' tsa i te off ws v Ei Eo R [Sb _].
  destruct (rflat_rec _ _ _ _ _ R) as (p & l & -> & _ & _ & _).
  pose proof (rec_field_bound _ _ _ _ _ _ _ _ R Ei Eo) as B.
  cbn [fwords]. f_equal; [| f_equal]; f_equal; apply ld_ext; intros x Hx; apply (Sb x); lia.
Qed.

Lemma okA_globs : forall gl, forallb okA (map XGlob gl) = true.
Proof. induction gl as [|g gl IH]; [reflexivity | exact IH]. Qed.

(** ** Inside the skip tuple's definitions *)

Section RecInner.
Variables (db : N) (M : wmodule) (F : nat) (cE : cst) (dsi : list ge) (Gs1 : list (gty * nat)) (G1 : list gv)
  (c : cst) (Gsx : list (gty * nat)) (cdc : list instr) (cx : cst) (s1 sx : state) (h1 hx : N) (Gx : list gv).
Hypothesis Good : forallb okA dsi = true.
Hypothesis Comp : cdefs proved_lib_st db Gs1 dsi c = Some (Gsx, cdc, cx).
Hypothesis Ext : ext cx cE.
Hypothesis Inv0 : minv proved_lib_st db M cE Gs1 [] G1 [] (List.length (c_locals c)) h1 s1.
Hypothesis Run : seq (step M (exec F M)) cdc s1 [] = ONormal sx [].
Hypothesis RD : run_defs G1 dsi = Some Gx.
Hypothesis InvF : minv proved_lib_st db M cE Gsx [] Gx [] (List.length (c_locals cx)) hx sx.

Local Notation iexists := (dev_exists db M F cE dsi Gs1 G1 c Gsx cdc cx s1 sx h1 Good Comp Ext Inv0 Run).
Local Notation ifinal := (dev_final db M F cE dsi Gs1 G1 c Gsx cx s1 sx h1 hx Gx Good Ext Inv0 RD InvF
  _ _ _ _ _ _ _ _ _ _ _ _ _ _).
Local Notation iparts := (dev_parts db M F cE dsi Gs1 G1 c Gsx cx s1 sx h1 _ _ _ _ _ _ _ _ _ _ _ _ _ _).
Local Notation islot := (dev_slot db M F cE dsi Gs1 G1 c Gsx cx s1 sx h1 hx Gx Good Ext Inv0 RD InvF
  _ _ _ _ _ _ _ _ _ _ _ _ _ _).
Local Notation ibelow := (dev_below db M F cE dsi Gs1 G1 c Gsx cx s1 sx h1 hx Gx Good Ext Inv0 RD InvF
  _ _ _ _ _ _ _ _ _ _ _ _ _ _).
Local Notation igsf := (dev_gsf db M F cE dsi Gs1 G1 c Gsx cdc cx s1 sx h1 hx Gx Good Comp Ext Inv0 RD InvF
  _ _ _ _ _ _ _ _ _ _ _ _ _ _).
Local Notation ibirth := (dev_birth db M F cE dsi Gs1 G1 c Gsx cx s1 sx h1 hx Gx Good Ext RD InvF
  _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).

(** The record of the heads' tables after [cg_rec]'s definitions: a
    head's field is its table before, or an array born in the first round
    or in the loop. *)
Theorem rec_inner : forall kr tss tabs news news1 fuel projs idx T tk kT ts_idx Ts cb c2 s3 hp3 ws v tst off,
  dsi = rec_ds kr tss tabs news news1 fuel projs (List.length Gs1) ->
  List.length tabs = kr -> List.length tss = kr -> (idx < kr)%nat ->
  nth_error tabs idx = Some T -> nth_error tss idx = Some ts_idx ->
  nth_error projs idx = Some (XProj (S (kr + kr)) (S idx) (XGlob (S (List.length Gs1)))) ->
  nth_error Gs1 T = Some (YA (tab_ty tk), kT) -> forallb GirWasm.flat_col tk = true ->
  nth_error Ts idx = Some (List.length Gs1 + S (S idx))%nat ->
  cexp proved_lib_st db Gsx [] (XTup (map XGlob Ts)) cx = Some (YT tst, cb, c2) -> ext c2 cE ->
  seq (step M (exec F M)) cb sx [] = ONormal s3 (rev ws) ->
  arena (s_globals s3) (s_mem s3) hp3 -> geval Gx [] (XTup (map XGlob Ts)) = Some v ->
  rflat (mem_bytes (s_mem s3)) hp3 (YT tst) ws v ->
  nth_error (offsets 0 tst) idx = Some off ->
  Forall (fun t => exists te, t = YA te) tst ->
  (forall tx, nth_error tst idx = Some tx -> join tx (YA (tab_ty tk)) = Some (YA (tab_ty tk))) ->
  fwords (mem_bytes (s_mem s3)) ws off = lslice (s_locals s1) kT 2 \/
  born_in (rlo (fwords (mem_bytes (s_mem s3)) ws off)) (rhi (msize (tab_ty tk)) (fwords (mem_bytes (s_mem s3)) ws off))
    h1 hp3 (mem_bytes (s_mem s3)) (YT tst) ws v.
Proof.
  intros kr tss tabs news news1 fuel projs idx T tk kT ts_idx Ts cb c2 s3 hp3 ws v tst off
    Edsi Ltabs Ltss Lidx Etab Etss Eproj ET Fl ETs Ebody Ext2 Rbody Ar3 Evb Rv Eoff TstA JxT.
  assert (Fla : forallb WasmRows.flat_col (map ty_gty tk) = true) by exact (tab_ty_flat_cols' _ Fl).
  change (tab_ty tk) with (YT (map ty_gty tk)) in ET, JxT |- *.
  set (a := map ty_gty tk) in *.
  assert (LG0 : List.length Gs1 = List.length G1) by exact (minv_globals_length _ _ _ _ _ _ _ _ _ _ _ Inv0).
  (* the definitions *)
  assert (E0 : nth_error dsi 0 = Some (lets news1 (round_tup kr tss tabs))) by (rewrite Edsi; reflexivity).
  assert (E1 : nth_error dsi 1 = Some (XWhile (XConst (GI fuel)) (XGlob (List.length Gs1)) (XProj (S (kr + kr)) 0 (XVar 0))
    (xglets (kr + kr) (kr + kr) (lets news (round_tup kr tss (List.seq (S (List.length Gs1)) kr)))))) by (rewrite Edsi; reflexivity).
  assert (Ep : nth_error dsi (S (S idx)) = Some (XProj (S (kr + kr)) (S idx) (XGlob (S (List.length Gs1)))))
    by (rewrite Edsi; exact Eproj).
  pose proof Good as Gd. rewrite Edsi in Gd. cbn [rec_ds forallb] in Gd.
  apply andb_true_iff in Gd as [Gr1 Gd]. apply andb_true_iff in Gd as [Gwl _].
  cbn [okA andb] in Gwl.
  destruct (iexists 0 _ E0) as (Gsr & cr1 & Gr & sr1 & hr1 & tr & cdr & cr2 & sr2 & hr2 & wsr & vr & Devr).
  destruct (iexists 1 _ E1) as (Gsl & cl1 & Gl1 & sl1 & hl1 & tl & cdl & cl2 & sl2 & hl2 & wsl & vl & Devl).
  destruct (iexists (S (S idx)) _ Ep) as (Gsp & cp1 & Gp1 & sp1 & hp1 & tp & cdp & cp2 & sp2 & hp2 & wsp & vp & Devp).
  assert (Er0 : Gsr = Gs1 /\ cr1 = c /\ Gr = G1 /\ sr1 = s1).
  { destruct Devr as (ds1 & ds2 & code1 & ls3 & code2 & _ & L1 & Cd & Rn & Rd & _).
    destruct ds1; [| discriminate L1]. cbn [cdefs] in Cd. cbn [run_defs] in Rd.
    injection Cd as Q1 Q2 Q3. subst code1. cbn in Rn.
    split; [congruence | split; [congruence | split; congruence]]. }
  destruct Er0 as (Er1 & Er2 & Er3 & Er4). subst Gsr cr1 Gr sr1.
  destruct (ifinal Devr) as (LGsr & _ & EGr & EGvr & _ & _ & Wsr & MoR2 & _ & _ & _ & Le0r & Ler & _).
  destruct (ifinal Devl) as (LGsl & _ & EGl & EGvl & _ & _ & Wsl & MoL2 & MoL1 & _ & _ & Le0l & Lel & _).
  destruct (ifinal Devp) as (LGsp & _ & EGp & _ & _ & _ & Wsp & _ & MoP1 & _ & _ & Le0p & Lep & _).
  rewrite Nat.add_0_r in EGr. rewrite Nat.add_0_r, <- LG0 in EGvr.
  rewrite Nat.add_1_r in EGl. rewrite Nat.add_1_r, <- LG0 in EGvl.
  destruct (iparts Devr) as (Compr & X2r & Inv1r & Runr & Grr & Evr & Rvr & _).
  destruct (iparts Devl) as (Compl & X2l & Inv1l & Runl & Grl & Evl & Rvl & _).
  destruct (iparts Devp) as (Compp & X2p & Inv1p & Runp & _ & _ & _ & _).
  (* the body: the record of the heads' tables *)
  assert (Gbody : okA (XTup (map XGlob Ts)) = true) by exact (okA_globs Ts).
  destruct (cexp_tup_types _ _ _ _ _ _ _ _ _ Ebody) as (tst2 & codesb & cb2 & Etst2 & Ett).
  injection Ett as <-.
  destruct (cexps_globs _ _ _ _ _ _ _ _ _ Etst2) as (_ & Ltst & kkst & Lkkst & Fkst & _).
  assert (TsA : forall g, In g Ts -> exists te kg, nth_error Gsx g = Some (YA te, kg)).
  { intros g Hg. apply In_nth_error in Hg as [d Ed].
    destruct (nth_error tst d) as [x|] eqn:Ex; [| apply nth_error_None in Ex; apply nth_error_Some_length' in Ed; lia].
    destruct (nth_error kkst d) as [kd|] eqn:Ekd; [| apply nth_error_None in Ekd; apply nth_error_Some_length' in Ed; lia].
    pose proof (cl_Forall2_nth _ _ _ _ _ _ Fkst Ed (nth_error_combine' tst kkst d x kd Ex Ekd)) as Gg. cbv beta in Gg.
    rewrite Forall_forall in TstA. destruct (TstA x (nth_error_In _ _ Ex)) as [w ->]. eauto. }
  destruct (glob_record_ready _ _ _ _ _ _ _ _ _ Ts InvF TsA) as (kl & ptr & cnt & vals & Glob).
  pose proof (minv_mod _ _ _ _ _ _ _ _ _ _ _ InvF) as Mod.
  destruct (tup_globs_run proved_lib_st db Gsx Ts cx tst cb c2 M F cE sx [] s3 (rev ws) hx
    kl ptr cnt vals Ebody Ext2 (mod_ok_alloc _ _ _ Mod) (minv_types _ _ _ _ _ _ _ _ _ _ _ InvF)
    (minv_arena _ _ _ _ _ _ _ _ _ _ _ InvF)
    ltac:(intros d g Ed; destruct (Glob d g Ed) as (te & Q1 & Q2 & Q3 & _); exists te; auto) Rbody)
    as (Out & _ & _ & _ & Fld).
  apply (f_equal (@rev val)) in Out. rewrite rev_involutive in Out. cbn [rev app] in Out. subst ws.
  destruct (Glob idx _ ETs) as (te & Ete & Sl & _ & _).
  rewrite EGp in Ete. injection Ete as Etp Ekl. subst tp.
  destruct (Fld idx _ te ETs ltac:(rewrite <- Ekl; exact EGp)) as (off' & Etst & Eoff' & L0 & L4).
  rewrite Eoff in Eoff'. injection Eoff' as <-.
  assert (HR : fwords (mem_bytes (s_mem s3)) [V32 (Z.of_N hx)] off = wsp).
  { cbn [fwords]. rewrite N2Z.id, L0, L4. rewrite <- Sl, <- Ekl. exact Wsp. }
  (* the projection: the loop's field *)
  destruct (proj_glob_inv _ _ _ _ _ _ _ _ (YA te) _ _ ltac:(discriminate) Compp) as (tsl & kgl & Egl & Etsl).
  rewrite (igsf Devp (S (List.length Gs1)) ltac:(lia)), EGl in Egl.
  injection Egl as Etl Ekgl. subst tl kgl.
  destruct (proj_glob_run proved_lib_st db Gsp [] (S (kr + kr)) (S idx) (S (List.length Gs1)) tsl (List.length (c_locals cl2))
    cp1 te cdp cp2 M F cE Gp1 [] sp1 [] hp1 sp2 (rev wsp)
    ltac:(rewrite (igsf Devp (S (List.length Gs1)) ltac:(lia)); exact EGl) Compp X2p Inv1p Runp)
    as (precl & offP & Sprecl & _ & EoffP & _ & Wd).
  rewrite app_nil_r in Wd. apply (f_equal (@rev val)) in Wd. rewrite !rev_involutive in Wd.
  assert (EGl' : nth_error Gsp (S (List.length Gs1)) = Some (YT tsl, List.length (c_locals cl2)))
    by (rewrite (igsf Devp (S (List.length Gs1)) ltac:(lia)); exact EGl).
  pose proof (islot Devp _ _ _ EGl') as Sl2. change (nflat (YT tsl)) with 1%nat in Sl2, Wsl.
  rewrite Sprecl in Sl2.
  assert (Ewsl : wsl = [V32 precl]) by (rewrite <- Wsl; exact (eq_sym Sl2)). clear Wsl.
  subst wsl.
  assert (HP : wsp = fwords (mem_bytes (s_mem sx)) [V32 precl] offP).
  { rewrite Wd.
    pose proof (ibelow Devp (S (List.length Gs1)) (YT tsl) (List.length (c_locals cl2)) vl ltac:(lia) EGl EGvl) as Rb.
    change (nflat (YT tsl)) with 1%nat in Rb.
    rewrite <- Sl2 in Rb. (* the loop's record, by the projection's start *)
    rewrite (fwords_mono_r _ _ _ _ _ _ _ _ _ _ Etsl EoffP Rb MoP1). cbn [fwords]. rewrite N.add_assoc. reflexivity. }
  assert (HL : fwords (mem_bytes (s_mem sx)) [V32 precl] offP = fwords (mem_bytes (s_mem sl2)) [V32 precl] offP)
    by exact (fwords_mono _ _ _ _ _ _ _ _ _ _ Etsl EoffP Rvl MoL2).
  (* the first round's type *)
  destruct (lets_type _ _ _ _ _ _ _ _ _ _ Compr) as (Rs' & c4 & cb4 & Et4).
  assert (Et4' := Et4). unfold round_tup in Et4'.
  destruct (cexp_tup_types _ _ _ _ _ _ _ _ _ Et4') as (tr1 & _ & _ & _ & Etr). subst tr. clear Et4'.
  pose proof (rflat_nobot_fields _ _ _ _ _ Rvr) as Nbr.
  assert (Etr1 : nth_error tr1 (S idx) = Some (YA (YT a))).
  { destruct (round_comp_type _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ltabs Ltss Etab Etss ET Fla Et4) as [Eb | Eb]; [| exact Eb].
    rewrite Forall_forall in Nbr. exfalso. exact (Nbr YBot (nth_error_In _ _ Eb) eq_refl). }
  pose proof (round_tup_types _ _ _ _ _ _ _ _ _ _ Et4) as Ybb.
  assert (Ya : Forall ybya tr1).
  { rewrite Forall_forall in Ybb, Nbr |- *. intros t Ht. exact (ybb_ybya t (Ybb t Ht) (Nbr t Ht)). }
  (* the loop starts from the first round: its fields' types are above *)
  assert (EGr' : nth_error Gsl (List.length Gs1) = Some (YT tr1, List.length (c_locals cr2)))
    by (rewrite (igsf Devl (List.length Gs1) ltac:(lia)); exact EGr).
  pose proof (while_sub_start _ _ _ _ _ _ _ _ _ _ _ _ _ _ Compl EGr') as Sub0.
  apply sub_join in Sub0. cbn [GirWasm.join] in Sub0.
  destruct (join_list join tr1 tsl) as [l|] eqn:Jl; [| discriminate Sub0].
  injection Sub0 as El. subst l.
  pose proof (join_list_nth3 _ _ _ (S idx) _ _ _ Jl Etr1 Etsl Etsl) as J1.
  pose proof (JxT _ Etst) as J2. rewrite join_comm, J1 in J2. injection J2 as Ete. subst te.
  pose proof (sub_offsets _ _ Ya Jl) as Eofs.
  (* the loop *)
  assert (Eseq : S (List.length Gs1) = List.length Gsl) by lia.
  rewrite Eseq in Compl, Gwl, Evl.
  destruct (while_birth_c proved_lib_st proved_lib_st_ok proved_lib_st_okR db Gsl [] (XConst (GI fuel)) (List.length Gs1)
    (XProj (S (kr + kr)) 0 (XVar 0)) _ cl1 (YT tsl) cdl cl2 tsl (S idx) (YT a) offP (msize (YT a))
    eq_refl eq_refl Gwl Compl eq_refl Etsl EoffP
    (fun c5 tb cb' c6 ks Hc Sub M' F' cE' G' rho s1' hp1' acc s2' wb hp2' vb =>
       rec_body_step kr tss news idx ts_idx a db Gsl [] (YT tsl) ks c5 tb cb' c6 M' F' cE' G' acc rho s1' hp1' s2' wb hp2' vb
         tsl offP Lidx Ltss Etss Fla eq_refl Etsl EoffP Sub Gwl Hc)
    M F Gl1 [] sl1 [] hl1 cE sl2 (rev [V32 precl]) X2l Inv1l Runl)
    as (t0 & k0 & hpf & vl' & wsl' & Eg0 & _ & Stf & Grw & Evw & _ & Lp).
  rewrite EGr' in Eg0. injection Eg0 as <- <-.
  rewrite app_nil_r in Stf. apply (f_equal (@rev val)) in Stf. rewrite !rev_involutive in Stf. subst wsl'.
  rewrite Evl in Evw. injection Evw as <-.
  assert (Eh : hpf = hl2) by (eapply GirWasmFootSim.arena_top; [exact (proj1 (proj2 (proj2 Grw))) | exact (proj1 (proj2 (proj2 Grl)))]).
  subst hpf.
  (* the loop's start: the first round's record *)
  pose proof (islot Devl _ _ _ EGr') as Sl0. change (nflat (YT tr1)) with 1%nat in Sl0, Wsr, Lp.
  rewrite Wsr in Sl0. rewrite Sl0 in Lp.
  assert (HW0 : fwords (mem_bytes (s_mem sl1)) wsr offP = fwords (mem_bytes (s_mem sx)) wsr offP).
  { pose proof (ibelow Devl (List.length Gs1) (YT tr1) (List.length (c_locals cr2)) vr ltac:(lia) EGr EGvr) as Rb.
    change (nflat (YT tr1)) with 1%nat in Rb. rewrite Wsr in Rb.
    assert (Eo1 : nth_error (offsets 0 tr1) (S idx) = Some offP) by (rewrite Eofs; exact EoffP).
    exact (eq_sym (fwords_mono_r _ _ _ _ _ _ _ _ _ _ Etr1 Eo1 Rb MoL1)). }
  assert (HRr : fwords (mem_bytes (s_mem sr2)) wsr offP = fwords (mem_bytes (s_mem sx)) wsr offP).
  { assert (Eo1 : nth_error (offsets 0 tr1) (S idx) = Some offP) by (rewrite Eofs; exact EoffP).
    exact (eq_sym (fwords_mono _ _ _ _ _ _ _ _ _ _ Etr1 Eo1 Rvr MoR2)). }
  (* the first round *)
  destruct (round_tup_split kr tss tabs idx T ts_idx Ltabs Ltss Etab Etss) as (es1 & es2 & Esplit & Les1).
  destruct (lets_okA_inv _ _ Gr1) as [Gnews Gtup]. rewrite Esplit in Gtup. cbn [okA] in Gtup.
  rewrite forallb_app in Gtup. cbn [forallb] in Gtup.
  apply andb_true_iff in Gtup as [Ga Gtup]. apply andb_true_iff in Gtup as [_ Gb2].
  assert (Ges : forallb okA (es1 ++ es2) = true) by (rewrite forallb_app, Ga, Gb2; reflexivity).
  assert (Compr' := Compr). rewrite Esplit in Compr'.
  assert (Evr' := Evr). rewrite Esplit in Evr'.
  assert (Fb : Forall (fun t => fb_indep t = true) tr1) by (eapply Forall_impl; [exact ybya_fb | exact Ya]).
  assert (Eo1 : nth_error (offsets 0 tr1) (List.length es1) = Some offP) by (rewrite Les1, Eofs; exact EoffP).
  destruct (lets_round news1 es1 ts_idx T (kr - S idx) es2 db Gs1 [] c (YT tr1) cdr cr2 M F cE G1 [] s1 [] hr1 sr2
    (rev wsr) a kT tr1 offP Gnews Ges ET Fla Compr' X2r Inv1r Runr eq_refl Fb Eo1 hr2 wsr vr
    (proj1 (proj2 (proj2 Grr))) (eq_sym (app_nil_r _)) Evr') as [KeepR | [BornR _]].
  - (* the first round kept the table before *)
    destruct Lp as [KeepL | BornL].
    + left. rewrite HR, HP, HL, KeepL, HW0, <- HRr. exact KeepR.
    + right. rewrite HR, HP, HL.
      assert (Data : GirWasmFoot.outs (rlo (fwords (mem_bytes (s_mem sl2)) [V32 precl] offP))
          (rhi (msize (YT a)) (fwords (mem_bytes (s_mem sl2)) [V32 precl] offP)) db (N.of_nat (List.length (c_data cE)))).
      { pose proof Inv0 as (_ & _ & _ & [DB _] & _). destruct BornL as (Lo & _). intros y Hy1 Hy2. left. lia. }
      pose proof (ibirth Devl Data BornL) as Pre.
      destruct (body_fsR proved_lib_st proved_lib_st_ok proved_lib_st_okR _ db Gsx cx (YT tst) cb c2 M F cE Gx sx hx s3
        [V32 (Z.of_N hx)] _ _ hp3 v Gbody Ebody Ext2 Pre Rbody Ar3 Evb Rv) as [Bh Fs].
      destruct BornL as (Lo & _). split; [lia |]. split; [exact Bh | exact Fs].
  - (* born in the first round *)
    destruct Lp as [KeepL | BornL].
    + right. rewrite HR, HP, HL, KeepL, HW0, <- HRr.
      assert (Data : GirWasmFoot.outs (rlo (fwords (mem_bytes (s_mem sr2)) wsr offP))
          (rhi (msize (YT a)) (fwords (mem_bytes (s_mem sr2)) wsr offP)) db (N.of_nat (List.length (c_data cE)))).
      { pose proof Inv0 as (_ & _ & _ & [DB _] & _). destruct BornR as (Lo & _). intros y Hy1 Hy2. left. lia. }
      pose proof (ibirth Devr Data BornR) as Pre.
      destruct (body_fsR proved_lib_st proved_lib_st_ok proved_lib_st_okR _ db Gsx cx (YT tst) cb c2 M F cE Gx sx hx s3
        [V32 (Z.of_N hx)] _ _ hp3 v Gbody Ebody Ext2 Pre Rbody Ar3 Evb Rv) as [Bh Fs].
      destruct BornR as (Lo & _). split; [lia |]. split; [exact Bh | exact Fs].
    + right. rewrite HR, HP, HL.
      assert (Data : GirWasmFoot.outs (rlo (fwords (mem_bytes (s_mem sl2)) [V32 precl] offP))
          (rhi (msize (YT a)) (fwords (mem_bytes (s_mem sl2)) [V32 precl] offP)) db (N.of_nat (List.length (c_data cE)))).
      { pose proof Inv0 as (_ & _ & _ & [DB _] & _). destruct BornL as (Lo & _). intros y Hy1 Hy2. left. lia. }
      pose proof (ibirth Devl Data BornL) as Pre.
      destruct (body_fsR proved_lib_st proved_lib_st_ok proved_lib_st_okR _ db Gsx cx (YT tst) cb c2 M F cE Gx sx hx s3
        [V32 (Z.of_N hx)] _ _ hp3 v Gbody Ebody Ext2 Pre Rbody Ar3 Evb Rv) as [Bh Fs].
      destruct BornL as (Lo & _). split; [lia |]. split; [exact Bh | exact Fs].
Qed.

End RecInner.

(** What [GirWasmSkipWOuter.skip_proj_tout] asks of a skip tuple's
    computed side, for a recursive stratum's ([GirGen.cg_rec]'s) definitions. *)
Theorem rec_then : forall db M F cE kr tss tabs news news1 fuel projs idx T tk kT ts_idx Ts gb,
  List.length tabs = kr -> List.length tss = kr -> (idx < kr)%nat ->
  nth_error tabs idx = Some T -> nth_error tss idx = Some ts_idx ->
  nth_error projs idx = Some (XProj (S (kr + kr)) (S idx) (XGlob (S gb))) ->
  nth_error Ts idx = Some (gb + S (S idx))%nat ->
  forallb okA (rec_ds kr tss tabs news news1 fuel projs gb) = true ->
  forallb GirWasm.flat_col tk = true ->
  forall c tst ca c2 Gs1 G1 s1 h1 s3 hp3 ws v off,
  List.length Gs1 = gb -> nth_error Gs1 T = Some (YA (tab_ty tk), kT) ->
  cexp proved_lib_st db Gs1 [] (glets (rec_ds kr tss tabs news news1 fuel projs gb) (XTup (map XGlob Ts))) c =
    Some (YT tst, ca, c2) ->
  ext c2 cE ->
  minv proved_lib_st db M cE Gs1 [] G1 [] (List.length (c_locals c)) h1 s1 ->
  seq (step M (exec F M)) ca s1 [] = ONormal s3 (rev ws) ->
  arena (s_globals s3) (s_mem s3) hp3 ->
  geval G1 [] (glets (rec_ds kr tss tabs news news1 fuel projs gb) (XTup (map XGlob Ts))) = Some v ->
  rflat (mem_bytes (s_mem s3)) hp3 (YT tst) ws v ->
  nth_error (offsets 0 tst) idx = Some off ->
  Forall (fun t => exists te, t = YA te) tst ->
  (forall tx, nth_error tst idx = Some tx -> join tx (YA (tab_ty tk)) = Some (YA (tab_ty tk))) ->
  fwords (mem_bytes (s_mem s3)) ws off = lslice (s_locals s1) kT 2 \/
  born_in (rlo (fwords (mem_bytes (s_mem s3)) ws off)) (rhi (msize (tab_ty tk)) (fwords (mem_bytes (s_mem s3)) ws off))
    h1 hp3 (mem_bytes (s_mem s3)) (YT tst) ws v.
Proof.
  intros db M F cE kr tss tabs news news1 fuel projs idx T tk kT ts_idx Ts gb Ltabs Ltss Lidx Etab Etss Eproj ETs Gd Fl
    c tst ca c2 Gs1 G1 s1 h1 s3 hp3 ws v off LGs ET Comp Ext Inv Run Ar3 Ev Rv Eoff TstA JxT.
  subst gb.
  destruct (glets_run proved_lib_st proved_lib_st_ok _ (XTup (map XGlob Ts)) _ _ _ _ _ _ _ _ _ _ _ _ _ _ Gd (okA_globs Ts) Comp Ext Inv Run)
    as (Gsx & cdc & cx & cb & Gx & sx & hx & Ed & Eb & Rd & RD & InvF & Grx & Rb).
  destruct (sim_all_ok proved_lib_st proved_lib_st_ok db (XTup (map XGlob Ts)) (okA_globs Ts) _ _ _ _ _ _ Eb) as [Xb _].
  assert (Extx : ext cx cE) by (eapply ext_trans; eassumption).
  rewrite glets_ok, RD in Ev.
  exact (rec_inner db M F cE _ Gs1 G1 c Gsx cdc cx s1 sx h1 hx Gx Gd Ed Extx Inv Rd RD InvF
    kr tss tabs news news1 fuel projs idx T tk kT ts_idx Ts cb c2 s3 hp3 ws v tst off eq_refl
    Ltabs Ltss Lidx Etab Etss Eproj ET Fl ETs Eb Ext Rb Ar3 Ev Rv Eoff TstA JxT).
Qed.

Timeout 300 Print Assumptions rec_then.
