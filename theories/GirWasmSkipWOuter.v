(** * The definitions' run, one definition at a time (#257, H2)

    For the step's definitions, run from [s0] to [sd]: each definition's
    own run, with what it starts from and what it leaves in the final
    state ([dev], [dev_exists], [dev_final]); a birth during one of them
    gives the footprint against the born rows at the end ([dev_birth]),
    and a footprint at the start lasts to the end ([defs_fpreR_after]). *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Order Expr Plan Gir GirProof GirGen GirSkip GirSkipW
  WasmSub GirWasm GirWasmProof GirWasmFrag GirWasmMem GirWasmSim GirWasmSimAll GirWasmCons GirWasmFoot
  WasmLib WasmLibStFoot GirWasmFootSim GirWasmRFoot GirWasmRFootSim GirWasmRFootAll GirWasmRFootCons
  GirWasmRLibFoot GirWasmSkipWProv GirWasmBirth GirWasmCarriedStateShape GirWasmCarriedLoadX WasmLibStRAll GirWasmDefinitionTrace GirWasmBorn GirWasmCarriedLoadClose.
Import GirWasm GirWasmProof.
Import ListNotations.
Local Open Scope N_scope.
Set Default Timeout 60.

Lemma cdefs_len : forall L db ds Gs c Gs' code c', cdefs L db Gs ds c = Some (Gs', code, c') ->
  List.length Gs' = (List.length Gs + List.length ds)%nat.
Proof.
  intros L db ds. induction ds as [|d ds IH]; intros Gs c Gs' code c' H.
  - cbn [cdefs] in H. injection H as <- <- <-. cbn. lia.
  - cbn [cdefs] in H. destruct (cexp L db Gs [] d c) as [[[t cd] c1]|]; [| discriminate].
    destruct (fresh t c1) as [k c2].
    destruct (cdefs L db (Gs ++ [(t, k)]) ds c2) as [[[G2 codes] c3]|] eqn:E2; [| discriminate].
    injection H as <- <- <-. rewrite (IH _ _ _ _ _ E2), length_app. cbn. lia.
Qed.

Lemma frame_trans : forall n n' l1 l2 l3, (n <= n')%nat -> frame n l1 l2 -> frame n' l2 l3 -> frame n l1 l3.
Proof. intros n n' l1 l2 l3 L F1 F2 i Hi. rewrite F2 by lia. apply F1. lia. Qed.


(** [glets_birth] with the body's run and where the definition's words are then. *)
Theorem glets_split : forall L, lib_ok alloc L -> lib_okR alloc L ->
  forall ds1 d ds2 body db Gs c t code c' M F cE G s hp sf ws,
  forallb okA (ds1 ++ d :: ds2) = true -> okA body = true ->
  cexp L db Gs [] (glets (ds1 ++ d :: ds2) body) c = Some (t, code, c') -> ext c' cE ->
  minv L db M cE Gs [] G [] (length (c_locals c)) hp s ->
  seq (step M (exec F M)) code s [] = ONormal sf (rev ws) ->
  exists Gs1 code1 c1 G1 s1 h1 td cd c2 s2 h2 wsd vd Gs' c1' cb G' sb hb,
    cdefs L db Gs ds1 c = Some (Gs1, code1, c1) /\
    run_defs G ds1 = Some G1 /\
    minv L db M cE Gs1 [] G1 [] (length (c_locals c1)) h1 s1 /\
    grown (length (c_locals c)) hp s h1 s1 /\
    cexp L db Gs1 [] d c1 = Some (td, cd, c2) /\ ext c2 cE /\
    seq (step M (exec F M)) cd s1 [] = ONormal s2 (rev wsd) /\
    grown (length (c_locals c1)) h1 s1 h2 s2 /\
    geval G1 [] d = Some vd /\ rflat (mem_bytes (s_mem s2)) h2 td wsd vd /\
    cexp L db Gs' [] body c1' = Some (t, cb, c') /\
    seq (step M (exec F M)) cb sb [] = ONormal sf (rev ws) /\
    run_defs G (ds1 ++ d :: ds2) = Some G' /\
    minv L db M cE Gs' [] G' [] (length (c_locals c1')) hb sb /\
    grown (length (c_locals c)) hp s hb sb /\
    List.length Gs1 = (List.length Gs + List.length ds1)%nat /\
    (exists more, Gs1 = Gs ++ more) /\ (exists more, Gs' = Gs1 ++ more) /\
    nth_error Gs' (List.length Gs1) = Some (td, length (c_locals c2)) /\
    lslice (s_locals sb) (length (c_locals c2)) (nflat td) = wsd /\
    mono (mem_bytes (s_mem s2)) (mem_bytes (s_mem sb)) h2 hb /\
    frame (length (c_locals c1)) (s_locals s1) (s_locals sb) /\
    forall a b, outs a b db (N.of_nat (length (c_data cE))) -> born_in a b h1 h2 (mem_bytes (s_mem s2)) td wsd vd ->
      forall hpf v, arena (s_globals sf) (s_mem sf) hpf -> geval G [] (glets (ds1 ++ d :: ds2) body) = Some v ->
        rflat (mem_bytes (s_mem sf)) hpf t ws v -> b <= hpf /\ fsR a b (mem_bytes (s_mem sf)) hpf t ws v.
Proof.
  intros L Lib LibR ds1 d ds2 body db Gs c t code c' M F cE G s hp sf ws Gd Gb Comp Ext Inv Run.
  destruct (glets_birth L Lib LibR ds1 d ds2 body db Gs c t code c' M F cE G s hp sf ws Gd Gb Comp Ext Inv Run)
    as (Gs1 & code1 & c1 & G1 & s1 & h1 & td & cd & c2 & s2 & h2 & wsd & vd &
        E1 & R1 & RD1 & Inv1 & Gr1 & Edd & X2 & R2 & Gr2 & Evd & Rvd & Birth).
  destruct (glets_run L Lib _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Gd Gb Comp Ext Inv Run)
    as (Gs' & cdc & c1' & cb & G' & s1' & h1' & Ed & Eb & Rd & RD & Inv1' & Gr1' & Rb).
  destruct (sim_all_ok L Lib db body Gb _ _ _ _ _ _ Eb) as [Xb Wb].
  assert (Ext1' : ext c1' cE) by (eapply ext_trans; eassumption).
  destruct (cdefs_split_run L Lib ds1 d ds2 db Gs c Gs' cdc c1' M F cE G s hp s1' Gd Ed Ext1' Inv Rd)
    as (Gs1x & code1x & c1x & G1x & s1x & h1x & tdx & cdx & c2x & s2x & h2x & wsdx & vdx & ls3 & code2 &
        E1x & R1x & RD1x & Inv1x & Gr1x & Eddx & X2x & R2x & Ty2 & Gr2x & Evdx & Rvdx & T3 & F3 & S3 & E2 & R3).
  rewrite E1 in E1x. injection E1x as <- <- <-.
  rewrite R1 in R1x. injection R1x as <-.
  rewrite RD1 in RD1x. injection RD1x as <-.
  rewrite Edd in Eddx. injection Eddx as <- <- <-.
  rewrite R2 in R2x. injection R2x as <- Ew. apply (f_equal (@rev val)) in Ew. rewrite !rev_involutive in Ew. subst wsdx.
  assert (Eh1 : h1x = h1) by (eapply GirWasmFootSim.arena_top; [exact (minv_arena _ _ _ _ _ _ _ _ _ _ _ Inv1x) |
     exact (minv_arena _ _ _ _ _ _ _ _ _ _ _ Inv1)]).
  subst h1x.
  assert (Eh2 : h2x = h2) by (eapply GirWasmFootSim.arena_top; [exact (proj1 (proj2 (proj2 Gr2x))) | exact (proj1 (proj2 (proj2 Gr2)))]).
  subst h2x.
  rewrite Evd in Evdx. injection Evdx as <-.
  rewrite forallb_app in Gd. apply andb_true_iff in Gd as [Good1 Gd2]. cbn [forallb] in Gd2.
  apply andb_true_iff in Gd2 as [Goodd Good2].
  destruct (sim_all_ok L Lib db d Goodd _ _ _ _ _ _ Edd) as [X12 _].
  pose proof (ext_length _ _ X12) as L12.
  assert (BG1 : mbound (length (c_locals c1)) Gs1) by exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Inv1))))))).
  assert (BG2 : mbound (length (c_locals (mk_cst (c_locals c2 ++ flat td) (c_data c2) (c_insts c2))))
                       (Gs1 ++ [(td, length (c_locals c2))])).
  { cbn. rewrite length_app. apply mbound_app; [eapply mbound_mono; [| exact BG1]; lia |
      constructor; [cbn; unfold nflat; lia | constructor]]. }
  destruct (cdefs_sim L okA (fun e db H => sim_all_ok L Lib db e H) _ _ _ _ _ _ _ Good2 BG2 E2) as [_ [X3 W3]].
  assert (Inv2 : minv L db M cE Gs1 [] G1 [] (length (c_locals c2)) h2 s2)
    by (eapply minv_after; [exact Inv1 | exact L12 | exact Ty2 | exact Gr2]).
  assert (Inv3 : minv L db M cE (Gs1 ++ [(td, length (c_locals c2))]) [] (G1 ++ [vd]) []
     (length (c_locals (mk_cst (c_locals c2 ++ flat td) (c_data c2) (c_insts c2)))) h2 (with_locals s2 ls3)).
  { replace (length (c_locals (mk_cst (c_locals c2 ++ flat td) (c_data c2) (c_insts c2))))
      with (length (c_locals c2) + nflat td)%nat by (cbn; rewrite length_app; reflexivity).
    eapply minv_bindg'; [exact Inv2 | lia | exact T3 | exact F3 |]. unfold gloc. rewrite S3. exact Rvd. }
  destruct (cl_wp_run _ _ _ _ _ _ _ _ (W3 M F (G1 ++ [vd]) (with_locals s2 ls3) [] h2 cE Ext1' Inv3) R3)
    as (_ & hpf & Gr3 & Gf' & _ & InvF').
  assert (Eh : hpf = h1') by (eapply GirWasmFootSim.arena_top; [exact (minv_arena _ _ _ _ _ _ _ _ _ _ _ InvF') |
     exact (minv_arena _ _ _ _ _ _ _ _ _ _ _ Inv1')]).
  subst hpf.
  destruct Gr3 as (Fr3 & _ & _ & Mo3). cbn [with_locals s_locals s_mem] in Fr3, Mo3.
  destruct Gr2 as (Fr2 & T2' & A2' & Mo2).
  destruct (cdefs_prefix _ _ _ _ _ _ _ _ E1) as [m1 Em1].
  destruct (cdefs_prefix _ _ _ _ _ _ _ _ E2) as [m2 Em2].
  assert (LGs1 : List.length Gs1 = (List.length Gs + List.length ds1)%nat).
  { rewrite (cdefs_len _ _ _ _ _ _ _ _ E1). reflexivity. }
  exists Gs1, code1, c1, G1, s1, h1, td, cd, c2, s2, h2, wsd, vd, Gs', c1', cb, G', s1', h1'.
  do 10 (split; [assumption |]).
  split; [exact Eb |]. split; [exact Rb |]. split; [exact RD |]. split; [exact Inv1' |]. split; [exact Gr1' |].
  split; [exact LGs1 |]. split; [exists m1; exact Em1 |].
  split; [exists ((td, length (c_locals c2)) :: m2); rewrite Em2, <- app_assoc; reflexivity |].
  split; [rewrite Em2, <- app_assoc, nth_error_app2, Nat.sub_diag by lia; reflexivity |].
  split.
  { rewrite <- S3. apply (lslice_frame (length (c_locals (mk_cst (c_locals c2 ++ flat td) (c_data c2) (c_insts c2))))).
    - exact Fr3.
    - cbn [c_locals]. rewrite length_app. unfold nflat. lia. }
  split; [exact Mo3 |].
  split.
  { eapply frame_trans; [exact L12 | exact Fr2 |].
    eapply frame_trans; [| exact F3 | exact Fr3]. cbn. rewrite length_app. lia. }
  exact Birth.
Qed.

Timeout 300 Print Assumptions glets_split.
Section Outer.
Variables (db : N) (M : wmodule) (F : nat) (cE : cst) (ds : list ge) (Gs0 : list (gty * nat)) (G0 : list gv)
  (c0 : cst) (Gsf : list (gty * nat)) (code : list instr) (cf : cst) (s0 sd : state) (h0 hd : N) (Gf : list gv).
Hypothesis Good : forallb okA ds = true.
Hypothesis Comp : cdefs proved_lib_st db Gs0 ds c0 = Some (Gsf, code, cf).
Hypothesis Ext : ext cf cE.
Hypothesis Inv0 : minv proved_lib_st db M cE Gs0 [] G0 [] (List.length (c_locals c0)) h0 s0.
Hypothesis Run : seq (step M (exec F M)) code s0 [] = ONormal sd [].
Hypothesis RD : run_defs G0 ds = Some Gf.
Hypothesis InvF : minv proved_lib_st db M cE Gsf [] Gf [] (List.length (c_locals cf)) hd sd.

(** Definition [j] ([d]): it starts in [s1] (top [h1]) with globals [Gs1]
    / [G1] and leaves [ws] (value [v], type [t]) in [s2] (top [h2]). *)
Definition dev (j : nat) (d : ge) (Gs1 : list (gty * nat)) (c1 : cst) (G1 : list gv) (s1 : state) (h1 : N)
    (t : gty) (cd : list instr) (c2 : cst) (s2 : state) (h2 : N) (ws : list val) (v : gv) : Prop :=
  exists ds1 ds2 code1 ls3 code2,
    ds = ds1 ++ d :: ds2 /\ List.length ds1 = j /\
    cdefs proved_lib_st db Gs0 ds1 c0 = Some (Gs1, code1, c1) /\
    seq (step M (exec F M)) code1 s0 [] = ONormal s1 [] /\
    run_defs G0 ds1 = Some G1 /\
    minv proved_lib_st db M cE Gs1 [] G1 [] (List.length (c_locals c1)) h1 s1 /\
    grown (List.length (c_locals c0)) h0 s0 h1 s1 /\
    cexp proved_lib_st db Gs1 [] d c1 = Some (t, cd, c2) /\ ext c2 cE /\
    seq (step M (exec F M)) cd s1 [] = ONormal s2 (rev ws) /\
    map typeof (s_locals s2) = c_locals cE /\
    grown (List.length (c_locals c1)) h1 s1 h2 s2 /\
    geval G1 [] d = Some v /\ rflat (mem_bytes (s_mem s2)) h2 t ws v /\
    map typeof ls3 = map typeof (s_locals s2) /\ frame (List.length (c_locals c2)) (s_locals s2) ls3 /\
    lslice ls3 (List.length (c_locals c2)) (nflat t) = ws /\
    cdefs proved_lib_st db (Gs1 ++ [(t, List.length (c_locals c2))]) ds2
      (mk_cst (c_locals c2 ++ flat t) (c_data c2) (c_insts c2)) = Some (Gsf, code2, cf) /\
    seq (step M (exec F M)) code2 (with_locals s2 ls3) [] = ONormal sd [].

Lemma dev_exists : forall j d, nth_error ds j = Some d ->
  exists Gs1 c1 G1 s1 h1 t cd c2 s2 h2 ws v, dev j d Gs1 c1 G1 s1 h1 t cd c2 s2 h2 ws v.
Proof.
  intros j d Ej.
  destruct (nth_error_split ds j Ej) as (ds1 & ds2 & Eds & Lds1).
  pose proof Good as Good'. pose proof Comp as Comp'. rewrite Eds in Good', Comp'.
  destruct (cdefs_split_run proved_lib_st proved_lib_st_ok ds1 d ds2 db Gs0 c0 Gsf code cf M F cE G0 s0 h0 sd
    Good' Comp' Ext Inv0 Run)
    as (Gs1 & code1 & c1 & G1 & s1 & h1 & t & cd & c2 & s2 & h2 & ws & v & ls3 & code2 & P).
  exists Gs1, c1, G1, s1, h1, t, cd, c2, s2, h2, ws, v, ds1, ds2, code1, ls3, code2. auto.
Qed.

Lemma dev_final : forall j d Gs1 c1 G1 s1 h1 t cd c2 s2 h2 ws v,
  dev j d Gs1 c1 G1 s1 h1 t cd c2 s2 h2 ws v ->
  List.length Gs1 = (List.length Gs0 + j)%nat /\ List.length G1 = (List.length G0 + j)%nat /\
  nth_error Gsf (List.length Gs0 + j) = Some (t, List.length (c_locals c2)) /\
  nth_error Gf (List.length G0 + j) = Some v /\
  (exists more, Gsf = Gs1 ++ more) /\ (exists more, Gf = G1 ++ more) /\
  lslice (s_locals sd) (List.length (c_locals c2)) (nflat t) = ws /\
  mono (mem_bytes (s_mem s2)) (mem_bytes (s_mem sd)) h2 hd /\
  mono (mem_bytes (s_mem s1)) (mem_bytes (s_mem sd)) h1 hd /\
  frame (List.length (c_locals c1)) (s_locals s1) (s_locals sd) /\
  frame (List.length (c_locals c2)) (s_locals s2) (s_locals sd) /\ h0 <= h1 /\ h1 <= h2 /\
  (List.length (c_locals c1) <= List.length (c_locals c2))%nat.
Proof.
  intros j d Gs1 c1 G1 s1 h1 t cd c2 s2 h2 ws v
    (ds1 & ds2 & code1 & ls3 & code2 & Eds & Lj & E1 & R1 & RD1 & Inv1 & Gr1 & Ed & X2 & R2 & Ty2 & Gr2 &
     Ev & Rv & T3 & F3 & S3 & E2 & R3).
  pose proof Good as Good'. rewrite Eds, forallb_app in Good'. apply andb_true_iff in Good' as [_ Good2].
  cbn [forallb] in Good2. apply andb_true_iff in Good2 as [Gd Good2].
  destruct (sim_all_ok proved_lib_st proved_lib_st_ok db d Gd _ _ _ _ _ _ Ed) as [X12 _].
  pose proof (ext_length _ _ X12) as L12.
  assert (LGs1 : List.length Gs1 = (List.length Gs0 + j)%nat) by (rewrite (cdefs_len _ _ _ _ _ _ _ _ E1); lia).
  assert (LG1 : List.length G1 = (List.length G0 + j)%nat) by (rewrite (run_defs_length _ _ _ RD1); lia).
  assert (LG0 : List.length Gs0 = List.length G0) by exact (minv_globals_length _ _ _ _ _ _ _ _ _ _ _ Inv0).
  destruct (cdefs_prefix _ _ _ _ _ _ _ _ E2) as [more Emore].
  assert (RD2 : run_defs (G1 ++ [v]) ds2 = Some Gf).
  { rewrite Eds in RD. exact (run_defs_split _ _ _ _ _ _ _ RD RD1 Ev). }
  destruct (run_defs_prefix _ _ _ RD2) as [moreG EmoreG].
  (* the rest of the definitions *)
  assert (BG1 : mbound (List.length (c_locals c1)) Gs1) by exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Inv1))))))).
  assert (BG2 : mbound (List.length (c_locals (mk_cst (c_locals c2 ++ flat t) (c_data c2) (c_insts c2))))
                       (Gs1 ++ [(t, List.length (c_locals c2))])).
  { cbn. rewrite length_app. apply mbound_app; [eapply mbound_mono; [| exact BG1]; lia |
      constructor; [cbn; unfold nflat; lia | constructor]]. }
  destruct (cdefs_sim proved_lib_st okA (fun e db H => sim_all_ok proved_lib_st proved_lib_st_ok db e H)
    _ _ _ _ _ _ _ Good2 BG2 E2) as [_ [X3 W3]].
  assert (Inv2 : minv proved_lib_st db M cE Gs1 [] G1 [] (List.length (c_locals c2)) h2 s2)
    by (eapply minv_after; [exact Inv1 | exact L12 | exact Ty2 | exact Gr2]).
  assert (Inv3 : minv proved_lib_st db M cE (Gs1 ++ [(t, List.length (c_locals c2))]) [] (G1 ++ [v]) []
     (List.length (c_locals (mk_cst (c_locals c2 ++ flat t) (c_data c2) (c_insts c2)))) h2 (with_locals s2 ls3)).
  { replace (List.length (c_locals (mk_cst (c_locals c2 ++ flat t) (c_data c2) (c_insts c2))))
      with (List.length (c_locals c2) + nflat t)%nat by (cbn; rewrite length_app; reflexivity).
    eapply minv_bindg'; [exact Inv2 | lia | exact T3 | exact F3 |]. unfold gloc. rewrite S3. exact Rv. }
  destruct (cl_wp_run _ _ _ _ _ _ _ _ (W3 M F (G1 ++ [v]) (with_locals s2 ls3) [] h2 cE Ext Inv3) R3)
    as (_ & hpf & Gr3 & Gf' & _ & InvF').
  assert (Eh : hpf = hd) by (eapply GirWasmFootSim.arena_top; [exact (minv_arena _ _ _ _ _ _ _ _ _ _ _ InvF') | exact (minv_arena _ _ _ _ _ _ _ _ _ _ _ InvF)]).
  subst hpf.
  destruct Gr3 as (Fr3 & _ & _ & Mo3). cbn [with_locals s_locals s_mem] in Fr3, Mo3.
  destruct Gr2 as (Fr2 & _ & _ & Mo2). destruct Gr1 as (_ & _ & _ & [_ Le1]).
  assert (Fr23 : frame (List.length (c_locals c2)) (s_locals s2) (s_locals sd)).
  { eapply frame_trans; [| exact F3 | exact Fr3]. cbn. rewrite length_app. lia. }
  split; [exact LGs1 |]. split; [exact LG1 |].
  split; [rewrite Emore, <- app_assoc, nth_error_app2, LGs1, Nat.sub_diag by lia; reflexivity |].
  split; [rewrite EmoreG, <- app_assoc, nth_error_app2, LG1, Nat.sub_diag by lia; reflexivity |].
  split; [exists ((t, List.length (c_locals c2)) :: more); rewrite Emore, <- app_assoc; reflexivity |].
  split; [exists (v :: moreG); rewrite EmoreG, <- app_assoc; reflexivity |].
  split.
  { rewrite <- S3. apply (lslice_frame (List.length (c_locals (mk_cst (c_locals c2 ++ flat t) (c_data c2) (c_insts c2))))).
    - exact Fr3.
    - cbn [c_locals]. rewrite length_app. unfold nflat. lia. }
  split; [exact Mo3 |].
  split; [eapply mono_trans; [exact Mo2 | exact Mo3] |].
  split; [eapply frame_trans; [exact L12 | exact Fr2 | exact Fr23] |].
  split; [exact Fr23 |]. split; [exact Le1 |]. split; [destruct Mo2 as [_ Le2]; exact Le2 | exact L12].
Qed.

(** A birth during definition [j]: the footprint against it at the end. *)
Theorem dev_birth : forall j d Gs1 c1 G1 s1 h1 t cd c2 s2 h2 ws v a b,
  dev j d Gs1 c1 G1 s1 h1 t cd c2 s2 h2 ws v ->
  outs a b db (N.of_nat (List.length (c_data cE))) ->
  born_in a b h1 h2 (mem_bytes (s_mem s2)) t ws v ->
  fpreR a b proved_lib_st db M cE Gsf [] Gf [] (List.length (c_locals cf)) hd sd.
Proof.
  intros j d Gs1 c1 G1 s1 h1 t cd c2 s2 h2 ws v a b
    (ds1 & ds2 & code1 & ls3 & code2 & Eds & Lj & E1 & R1 & RD1 & Inv1 & Gr1 & Ed & X2 & R2 & Ty2 & Gr2 &
     Ev & Rv & T3 & F3 & S3 & E2 & R3) Data Born.
  pose proof Good as Good'. rewrite Eds, forallb_app in Good'. apply andb_true_iff in Good' as [_ Good2].
  cbn [forallb] in Good2. apply andb_true_iff in Good2 as [Gd Good2].
  destruct (sim_all_ok proved_lib_st proved_lib_st_ok db d Gd _ _ _ _ _ _ Ed) as [X12 _].
  destruct (cdefs_birth_after proved_lib_st proved_lib_st_ok proved_lib_st_okR ds2 db Gs1 c1 G1 s1 h1 t c2 s2 h2 ws v
    ls3 Gsf code2 cf M F cE sd a b Good2 Inv1 X12 Ext Ty2 Gr2 Rv T3 F3 S3 E2 R3 Data Born) as (hpf & Gf' & RDf & PreF).
  assert (EG : Gf' = Gf).
  { rewrite Eds in RD. pose proof (run_defs_split _ _ _ _ _ _ _ RD RD1 Ev) as RD'. congruence. }
  subst Gf'.
  assert (Eh : hpf = hd).
  { eapply GirWasmFootSim.arena_top; [exact (fpreR_arena _ _ _ _ _ _ _ _ _ _ _ _ _ PreF) |
      exact (minv_arena _ _ _ _ _ _ _ _ _ _ _ InvF)]. }
  subst hpf. exact PreF.
Qed.

(** A footprint at the definitions' start lasts to their end. *)
Theorem defs_fpreR_after : forall a b,
  fpreR a b proved_lib_st db M cE Gs0 [] G0 [] (List.length (c_locals c0)) h0 s0 ->
  fpreR a b proved_lib_st db M cE Gsf [] Gf [] (List.length (c_locals cf)) hd sd.
Proof.
  intros a b Pre.
  assert (Sims : Forall (sime_r proved_lib_st db) ds).
  { apply Forall_forall. intros e He. apply sime_r_all; [exact proved_lib_st_ok | exact proved_lib_st_okR |].
    exact (proj1 (forallb_forall _ _) Good e He). }
  assert (BG : mbound (List.length (c_locals c0)) Gs0) by exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Inv0))))))).
  destruct (cdefs_simR proved_lib_st _ _ _ _ _ _ _ Sims BG Comp) as [_ [_ W]].
  destruct (cl_wp_run _ _ _ _ _ _ _ _ (W M F G0 s0 [] h0 cE a b Ext Pre) Run) as (_ & hpf & _ & Gf' & RD' & PreF).
  assert (EG : Gf' = Gf) by congruence. subst Gf'.
  assert (Eh : hpf = hd).
  { eapply GirWasmFootSim.arena_top; [exact (fpreR_arena _ _ _ _ _ _ _ _ _ _ _ _ _ PreF) |
      exact (minv_arena _ _ _ _ _ _ _ _ _ _ _ InvF)]. }
  subst hpf. exact PreF.
Qed.

(** The globals before definition [j], in the final state: below its start top. *)
Theorem dev_below : forall j d Gs1 c1 G1 s1 h1 t cd c2 s2 h2 ws v,
  dev j d Gs1 c1 G1 s1 h1 t cd c2 s2 h2 ws v ->
  forall g tg kg vg, (g < List.length Gs0 + j)%nat -> nth_error Gsf g = Some (tg, kg) -> nth_error Gf g = Some vg ->
  rflat (mem_bytes (s_mem sd)) h1 tg (lslice (s_locals sd) kg (nflat tg)) vg.
Proof.
  intros j d Gs1 c1 G1 s1 h1 t cd c2 s2 h2 ws v Dev g tg kg vg Lg Eg Evg.
  pose proof Dev as Dev'.
  destruct (dev_final _ _ _ _ _ _ _ _ _ _ _ _ _ _ Dev')
    as (LGs1 & LG1 & _ & _ & [more Emore] & [moreG EmoreG] & _ & _ & Mo1 & Fr1 & _).
  destruct Dev as (ds1 & ds2 & code1 & ls3 & code2 & _ & _ & _ & _ & _ & Inv1 & _).
  assert (LG0 : List.length Gs0 = List.length G0) by exact (minv_globals_length _ _ _ _ _ _ _ _ _ _ _ Inv0).
  rewrite Emore, nth_error_app1 in Eg by lia. rewrite EmoreG, nth_error_app1 in Evg by lia.
  pose proof Inv1 as (_ & _ & _ & _ & Env & _ & BG & _).
  destruct (menv_nth _ _ _ _ _ _ _ Env Eg) as (vg' & Evg' & Rg). rewrite Evg in Evg'. injection Evg' as <-.
  unfold gloc in Rg. cbn [fst snd] in Rg.
  unfold mbound in BG. rewrite Forall_forall in BG. pose proof (BG _ (nth_error_In _ _ Eg)) as B0. cbn [fst snd] in B0.
  rewrite (lslice_frame _ _ _ _ _ Fr1 B0).
  eapply rflat_mono; [| exact Rg]. destruct Mo1 as [Sb _]. split; [exact Sb | lia].
Qed.
End Outer.
Timeout 300 Print Assumptions dev_birth.
Timeout 300 Print Assumptions defs_fpreR_after.
Timeout 300 Print Assumptions dev_below.
