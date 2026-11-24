(** * Births of genw's next tables (#257, H2)

    A table born during a run (a vector of copied rows made an array) is
    [fsR] against its own rows ([born_in_vector]); a birth inside a
    definition of a [glets] makes the [glets]' value [fsR] against it
    ([glets_birth]), and a birth inside the taken branch of an [XIf] on a
    global flag the [XIf]'s ([if_birth]). *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Order Expr Plan Gir GirProof GirGen GirSkip GirSkipW
  WasmSub GirWasm GirWasmProof GirWasmFrag GirWasmMem GirWasmSim GirWasmSimAll GirWasmCons GirWasmFoot GirWasmWrites
  WasmPrims WasmBridge WasmRows WasmMerge WasmMergeV WasmSortCall WasmRowOrigin WasmOrigin WasmRowFoot WasmArrList
  WasmPrimToList WasmPrimNil WasmPrimMergeL WasmPrimMergeLL WasmPrimSortL WasmPrimArrPtr WasmRowsList WasmLib WasmLibStFoot
  GirWasmCarried GirWasmCarriedLoadClose GirWasmCarriedLoadX GirWasmCarriedStateOrigin GirWasmCarriedStateAlloc
  GirWasmPrimAll GirWasmFootSim GirWasmRFoot GirWasmRFootSim GirWasmRFootAll GirWasmRFootCons GirWasmRFootLoop
  GirWasmRLibFoot GirWasmSkipWProv GirWasmBirth GirWasmPipe GirWasmPipeT GirWasmPipeV.
From OC Require GirWasmCarriedStep GirWasmLoopSim.
From OC Require Import GirWasmAlloc GirWasmCarriedLoadObl GirWasmCarriedSuffixTab.
Import GirWasm GirWasmProof.
Import ListNotations.
Local Open Scope N_scope.
Set Default Timeout 60.

(** ** A born vector, as an array, against its own rows *)

Lemma flds_copy_sfld : forall a b m m0 hp0 ts q src off l bound,
  forallb WasmRows.flat_col ts = true ->
  flds (rmem m0 hp0) ts src off l ->
  fend ts off <= bound ->
  (forall j, j < bound -> src + j < hp0 -> m (q + j) = m0 (src + j)) ->
  hp0 <= a ->
  flds (sfld a b m) ts q off l.
Proof.
  intros a b m m0 hp0 ts. induction ts as [|t ts IH]; intros q src off l bound Fl R Bd Copy Lo;
    destruct l as [|x l]; cbn [flds] in *; try contradiction; try exact I.
  cbn [forallb] in Fl. apply andb_true_iff in Fl as [Ft Fl].
  destruct R as [Rx Rl].
  cbn [fend fold_left] in Bd. fold (fend ts (up (galign t) off + msize t)) in Bd.
  pose proof (GirWasmMem.fend_ge ts (up (galign t) off + msize t)) as End.
  split; [| exact (IH q src _ l bound Fl Rl Bd Copy Lo)].
  destruct t; try discriminate; destruct x; cbn [sfld]; try exact I.
  cbn [rmem] in Rx. destruct Rx as (Ib & [Ib2 _] & _). unfold inb in Ib, Ib2.
  cbn [msize] in Bd, End.
  assert (Eq : ldN m (q + up (galign YS) off) = ldN m0 (src + up (galign YS) off)).
  { unfold ldN. f_equal. apply ld_shift. intros i Hi. cbn in Hi.
    replace (q + up (galign YS) off + i) with (q + (up (galign YS) off + i)) by lia.
    replace (src + up (galign YS) off + i) with (src + (up (galign YS) off + i)) by lia.
    apply Copy; lia. }
  rewrite Eq. intros y H1 H2. left. lia.
Qed.

Lemma flds_and : forall (R1 R2 : gty -> N -> gv -> Prop) ts p off l,
  flds R1 ts p off l -> flds R2 ts p off l -> flds (fun t q v => R1 t q v /\ R2 t q v) ts p off l.
Proof.
  intros R1 R2 ts. induction ts as [|t ts IH]; intros p off l H1 H2; destruct l as [|x l]; cbn [flds] in *; auto.
  destruct H1 as [A1 B1], H2 as [A2 B2]. split; [split; assumption | exact (IH _ _ _ B1 B2)].
Qed.

Lemma flat_row_YT : forall a, forallb WasmRows.flat_col a = true -> GirWasmRFoot.flat_row (YT a) = true.
Proof.
  intros a H. cbn [GirWasmRFoot.flat_row]. rewrite forallb_forall in H |- *. intros t Hin.
  specialize (H t Hin). destruct t; try discriminate; reflexivity.
Qed.

Theorem born_in_vector : forall lo m hp a p cnt v,
  forallb WasmRows.flat_col a = true ->
  born_vector lo m hp (YV (YT a)) [V32 p; V32 cnt] (GL (vrows v)) ->
  rflat m hp (YA (YT a)) [V32 p; V32 cnt] v ->
  born_in (Z.to_N p) (Z.to_N p + msize (YT a) * Z.to_N cnt) lo hp m (YA (YT a)) [V32 p; V32 cnt] v.
Proof.
  intros lo m hp a p cnt v Fl Birth Rv.
  destruct Birth as (te & p0 & c0 & rows & m0 & hp0 & Et & Ew & Ev & Lo & Hi & Fresh & Same & Copies).
  injection Et as <-. injection Ew as <- <-. injection Ev as Erows.
  split; [exact Lo |]. split; [exact Hi |].
  assert (Rv' := Rv).
  destruct (rflat_YA _ _ _ _ _ Rv') as (p' & c' & l & Ew & Ev & Pp & Ar). injection Ew as <- <-.
  assert (El : vrows v = l) by (destruct Ev as [-> | [loc ->]]; reflexivity).
  rewrite El in Erows. subst rows.
  assert (Cnt : (0 <= cnt < 2 ^ 32)%Z).
  { destruct Ar as [[Ec C32] _]. lia. }
  assert (Rows : arr (relt (Z.to_N p) (Z.to_N p + msize (YT a) * Z.to_N cnt) m hp (YT a)
                   (rR (Z.to_N p) (Z.to_N p + msize (YT a) * Z.to_N cnt) m hp (YT a)))
                   (msize (YT a)) hp (Z.to_N p) cnt l).
  { destruct Ar as [Hc [Ib E]]. split; [exact Hc |]. split; [exact Ib |].
    apply WasmMergeV.elems_intro. intros j x Ej.
    pose proof (GirWasmLoopSim.elems_nth _ _ _ _ _ _ E Ej) as Rx.
    pose proof (GirWasmLoopSim.elems_nth _ _ _ _ _ _ Copies Ej) as (src & R0 & _ & Copy).
    unfold relt. rewrite (flat_row_YT _ Fl).
    destruct x; cbn [rmem] in Rx, R0; try contradiction. cbn [rrow].
    apply flds_and; [exact Rx |].
    apply (flds_copy_sfld _ _ _ m0 hp0 a _ src 0 l0 (msize (YT a)) Fl R0 (WasmMerge.msize_YT_fend a)).
    - intros j0 Hj0 Hs. exact (Copy j0 Hj0 Hs).
    - exact Fresh. }
  destruct Ev as [-> | [loc ->]]; cbn [fsR]; (split; [exact Pp |]); (split; [exact Cnt | exact Rows]).
Qed.

Timeout 300 Print Assumptions born_in_vector.

(** ** [glets]: a birth in one of its definitions *)

Lemma glets_okA : forall ds b, okA (glets ds b) = true -> forallb okA ds = true /\ okA b = true.
Proof.
  induction ds as [|d ds IH]; intros b H; [split; [reflexivity | exact H] |].
  cbn [glets okA] in H. apply andb_true_iff in H as [Hd Hr]. destruct (IH b Hr) as [H1 H2].
  split; [cbn [forallb]; rewrite Hd, H1; reflexivity | exact H2].
Qed.

Theorem glets_run : forall L, lib_ok alloc L ->
  forall ds body db Gs c t code c' M F cE G s hp sf st,
  forallb okA ds = true -> okA body = true ->
  cexp L db Gs [] (glets ds body) c = Some (t, code, c') -> ext c' cE ->
  minv L db M cE Gs [] G [] (length (c_locals c)) hp s ->
  seq (step M (exec F M)) code s [] = ONormal sf st ->
  exists Gs' cdc c1 cb G' s1 h1,
    cdefs L db Gs ds c = Some (Gs', cdc, c1) /\ cexp L db Gs' [] body c1 = Some (t, cb, c') /\
    seq (step M (exec F M)) cdc s [] = ONormal s1 [] /\
    run_defs G ds = Some G' /\ minv L db M cE Gs' [] G' [] (length (c_locals c1)) h1 s1 /\
    grown (length (c_locals c)) hp s h1 s1 /\
    seq (step M (exec F M)) cb s1 [] = ONormal sf st.
Proof.
  intros L Lib ds body db Gs c t code c' M F cE G s hp sf st Gd Gb Comp Ext Inv Run.
  rewrite cexp_glets in Comp.
  destruct (cdefs L db Gs ds c) as [[[Gs' cdc] c1]|] eqn:Ed; [| discriminate].
  destruct (cexp L db Gs' [] body c1) as [[[tb cb] c2]|] eqn:Eb; [| discriminate].
  injection Comp as <- <- <-.
  assert (BG : mbound (length (c_locals c)) Gs) by exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Inv))))))).
  destruct (cdefs_sim L okA (fun e db H => sim_all_ok L Lib db e H) _ _ _ _ _ _ _ Gd BG Ed) as [_ [X1 W1]].
  destruct (sim_all_ok L Lib db body Gb _ _ _ _ _ _ Eb) as [Xb _].
  assert (Ext1 : ext c1 cE) by (eapply ext_trans; eassumption).
  destruct (cl_run_app _ _ _ _ _ _ _ _ Run) as (s1 & st1 & R1 & R2).
  destruct (cl_wp_run _ _ _ _ _ _ _ _ (W1 M F G s [] hp cE Ext1 Inv) R1) as (-> & h1 & Gr1 & G' & RD & Inv1).
  exists Gs', cdc, c1, cb, G', s1, h1. auto 8.
Qed.

Lemma run_defs_split : forall G ds1 d ds2 G1 Gf vd, run_defs G (ds1 ++ d :: ds2) = Some Gf ->
  run_defs G ds1 = Some G1 -> geval G1 [] d = Some vd -> run_defs (G1 ++ [vd]) ds2 = Some Gf.
Proof.
  intros G ds1 d ds2 G1 Gf vd H H1 Hd. rewrite run_defs_app, H1 in H. cbn [run_defs] in H. rewrite Hd in H. exact H.
Qed.

Theorem glets_birth : forall L, lib_ok alloc L -> lib_okR alloc L ->
  forall ds1 d ds2 body db Gs c t code c' M F cE G s hp sf ws,
  forallb okA (ds1 ++ d :: ds2) = true -> okA body = true ->
  cexp L db Gs [] (glets (ds1 ++ d :: ds2) body) c = Some (t, code, c') -> ext c' cE ->
  minv L db M cE Gs [] G [] (length (c_locals c)) hp s ->
  seq (step M (exec F M)) code s [] = ONormal sf (rev ws) ->
  exists Gs1 code1 c1 G1 s1 h1 td cd c2 s2 h2 wsd vd,
    cdefs L db Gs ds1 c = Some (Gs1, code1, c1) /\
    seq (step M (exec F M)) code1 s [] = ONormal s1 [] /\
    run_defs G ds1 = Some G1 /\
    minv L db M cE Gs1 [] G1 [] (length (c_locals c1)) h1 s1 /\
    grown (length (c_locals c)) hp s h1 s1 /\
    cexp L db Gs1 [] d c1 = Some (td, cd, c2) /\ ext c2 cE /\
    seq (step M (exec F M)) cd s1 [] = ONormal s2 (rev wsd) /\
    grown (length (c_locals c1)) h1 s1 h2 s2 /\
    geval G1 [] d = Some vd /\ rflat (mem_bytes (s_mem s2)) h2 td wsd vd /\
    forall a b, outs a b db (N.of_nat (length (c_data cE))) -> born_in a b h1 h2 (mem_bytes (s_mem s2)) td wsd vd ->
      forall hpf v, arena (s_globals sf) (s_mem sf) hpf -> geval G [] (glets (ds1 ++ d :: ds2) body) = Some v ->
        rflat (mem_bytes (s_mem sf)) hpf t ws v -> b <= hpf /\ fsR a b (mem_bytes (s_mem sf)) hpf t ws v.
Proof.
  intros L Lib LibR ds1 d ds2 body db Gs c t code c' M F cE G s hp sf ws Gd Gb Comp Ext Inv Run.
  destruct (glets_run L Lib _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Gd Gb Comp Ext Inv Run)
    as (Gs' & cdc & c1' & cb & G' & s1' & h1' & Ed & Eb & Rd & RD & Inv1' & Gr1' & Rb).
  destruct (sim_all_ok L Lib db body Gb _ _ _ _ _ _ Eb) as [Xb Wb].
  assert (Ext1' : ext c1' cE) by (eapply ext_trans; eassumption).
  destruct (cdefs_split_run L Lib ds1 d ds2 db Gs c Gs' cdc c1' M F cE G s hp s1' Gd Ed Ext1' Inv Rd)
    as (Gs1 & code1 & c1 & G1 & s1 & h1 & td & cd & c2 & s2 & h2 & wsd & vd & ls3 & code2 &
        E1 & R1 & RD1 & Inv1 & Gr1 & Edd & X2 & R2 & Ty2 & Gr2 & Evd & Rvd & T3 & F3 & S3 & E2 & R3).
  exists Gs1, code1, c1, G1, s1, h1, td, cd, c2, s2, h2, wsd, vd.
  do 11 (split; [assumption |]).
  intros a b Data Born hpf v Arf Ev Rv.
  rewrite forallb_app in Gd. apply andb_true_iff in Gd as [_ Gd2]. cbn [forallb] in Gd2.
  apply andb_true_iff in Gd2 as [Goodd Good2].
  destruct (sim_all_ok L Lib db d Goodd _ _ _ _ _ _ Edd) as [X12 _].
  destruct (cdefs_birth_after L Lib LibR ds2 db Gs1 c1 G1 s1 h1 td c2 s2 h2 wsd vd ls3 Gs' code2 c1' M F cE s1' a b
    Good2 Inv1 X12 Ext1' Ty2 Gr2 Rvd T3 F3 S3 E2 R3 Data Born) as (hpf' & Gf & RDf & PreF).
  assert (EG : Gf = G').
  { pose proof (run_defs_split _ _ _ _ _ _ _ RD RD1 Evd) as RD'. congruence. }
  subst Gf.
  pose proof PreF as (InvF & Bh & Dat & FG & FR).
  pose proof (proj2 (sime_r_all L db body Lib LibR Gb) Gs' [] c1' t cb c' Eb) as SR.
  pose proof (SR M F G' [] s1' [] hpf' cE a b Ext InvF Bh Dat FG FR) as WR.
  pose proof (Wb M F G' [] s1' [] hpf' cE Ext InvF) as WS.
  destruct (cl_wp_run _ _ _ _ _ _ _ _ WS Rb) as (_ & hp' & Gr & v' & ws' & Ev' & St & Rv').
  pose proof (cl_wp_run _ _ _ _ _ _ _ _ WR Rb) as Post.
  assert (Eh : hp' = hpf) by (eapply GirWasmFootSim.arena_top; [exact (proj1 (proj2 (proj2 Gr))) | exact Arf]).
  subst hp'.
  rewrite glets_ok, RD in Ev. rewrite Ev in Ev'. injection Ev' as <-.
  rewrite app_nil_r in St. apply (f_equal (@rev val)) in St. rewrite !rev_involutive in St. subst ws'.
  split; [destruct Gr as (_ & _ & _ & [_ Le]); lia |].
  apply (Post hpf v ws Gr); [rewrite app_nil_r; reflexivity | exact Ev | exact Rv].
Qed.

Timeout 300 Print Assumptions glets_run.
Timeout 300 Print Assumptions glets_birth.
