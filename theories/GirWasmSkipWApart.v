(** * Apart next tables over genw's definitions (#257, H3)

    Over the step's definitions ([GirWasmSkipWOuter]'s Section Outer):
    a definition's run ends at or below a later one's start
    ([dev_order]), so arrays born during different definitions are
    apart; a projection of a record global reads its field in the final
    memory ([proj_words]); and a skip tuple keeps two heads' fields apart
    ([gb_pair]: its computed side does, or its kept side's views are), so
    two heads of one stratum get apart tables ([heads_pair]). *)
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
  GirWasmRFootLoop GirWasmSkipWOuter GirWasmBornLoop GirWasmSkipWRec GirWasmBornApart.
Import GirWasm GirWasmProof.
Import ListNotations.
Local Open Scope N_scope.
Set Default Timeout 60.

Section OuterApart.
Variables (db : N) (M : wmodule) (F : nat) (cE : cst) (ds : list ge) (Gs0 : list (gty * nat)) (G0 : list gv)
  (c0 : cst) (Gsf : list (gty * nat)) (code : list instr) (cf : cst) (s0 sd : state) (h0 hd : N) (Gf : list gv).
Hypothesis Good : forallb okA ds = true.
Hypothesis Comp : cdefs proved_lib_st db Gs0 ds c0 = Some (Gsf, code, cf).
Hypothesis Ext : ext cf cE.
Hypothesis Inv0 : minv proved_lib_st db M cE Gs0 [] G0 [] (List.length (c_locals c0)) h0 s0.
Hypothesis Run : seq (step M (exec F M)) code s0 [] = ONormal sd [].
Hypothesis RD : run_defs G0 ds = Some Gf.
Hypothesis InvF : minv proved_lib_st db M cE Gsf [] Gf [] (List.length (c_locals cf)) hd sd.

Local Notation odev := (dev db M F cE ds Gs0 G0 c0 Gsf cf s0 sd h0).
Local Notation ofinal := (dev_final db M F cE ds Gs0 G0 c0 Gsf cf s0 sd h0 hd Gf Good Ext Inv0 RD InvF
  _ _ _ _ _ _ _ _ _ _ _ _ _ _).
Local Notation oparts := (dev_parts db M F cE ds Gs0 G0 c0 Gsf cf s0 sd h0 _ _ _ _ _ _ _ _ _ _ _ _ _ _).
Local Notation oslot := (dev_slot db M F cE ds Gs0 G0 c0 Gsf cf s0 sd h0 hd Gf Good Ext Inv0 RD InvF
  _ _ _ _ _ _ _ _ _ _ _ _ _ _).
Local Notation obelow := (dev_below db M F cE ds Gs0 G0 c0 Gsf cf s0 sd h0 hd Gf Good Ext Inv0 RD InvF
  _ _ _ _ _ _ _ _ _ _ _ _ _ _).
Local Notation ogsf := (dev_gsf db M F cE ds Gs0 G0 c0 Gsf code cf s0 sd h0 hd Gf Good Comp Ext Inv0 RD InvF
  _ _ _ _ _ _ _ _ _ _ _ _ _ _).

Lemma dev_nth : forall j d Gs1 c1 G1 s1 h1 t cd c2 s2 h2 ws v,
  odev j d Gs1 c1 G1 s1 h1 t cd c2 s2 h2 ws v -> nth_error ds j = Some d.
Proof.
  intros j d Gs1 c1 G1 s1 h1 t cd c2 s2 h2 ws v (ds1 & ds2 & _ & _ & _ & Eds & Lj & _).
  rewrite Eds, nth_error_app2 by lia. rewrite Lj, Nat.sub_diag. reflexivity.
Qed.

(** A definition's run ends at or below a later definition's start. *)
Theorem dev_order : forall j d Gs1 c1 G1 s1 h1 t cd c2 s2 h2 ws v j' d' Gs1' c1' G1' s1' h1' t' cd' c2' s2' h2' ws' v',
  odev j d Gs1 c1 G1 s1 h1 t cd c2 s2 h2 ws v -> odev j' d' Gs1' c1' G1' s1' h1' t' cd' c2' s2' h2' ws' v' ->
  (j < j')%nat -> h2 <= h1'.
Proof.
  intros j d Gs1 c1 G1 s1 h1 t cd c2 s2 h2 ws v j' d' Gs1' c1' G1' s1' h1' t' cd' c2' s2' h2' ws' v' Dev Dev' Ljj.
  destruct Dev as (ds1 & ds2 & code1 & ls3 & code2 & Eds & Lj & E1 & R1 & RD1 & Inv1 & Gr1 & Ed & X2 & R2 & Ty2 & Gr2 &
     Ev & Rv & _).
  destruct Dev' as (ds1' & ds2' & code1' & ls3' & code2' & Eds' & Lj' & E1' & R1' & RD1' & Inv1' & Gr1' & Ed' & X2' & _).
  assert (F1 : firstn j' ds = ds1').
  { rewrite Eds', firstn_app, <- Lj', Nat.sub_diag, firstn_all. cbn [firstn]. apply app_nil_r. }
  assert (F2 : firstn j' ds = ds1 ++ d :: firstn (j' - S j) ds2).
  { rewrite Eds, firstn_app, firstn_all2 by lia. rewrite Lj.
    replace (j' - j)%nat with (S (j' - S j)) by lia. reflexivity. }
  rewrite F1 in F2. clear F1. subst ds1'. set (dsm := firstn (j' - S j) ds2) in *.
  assert (Gpre : forallb okA (ds1 ++ d :: dsm) = true).
  { pose proof Good as G'. rewrite Eds', forallb_app in G'. apply andb_true_iff in G' as [G' _]. exact G'. }
  assert (Gd' : okA d' = true).
  { pose proof Good as G'. rewrite Eds', forallb_app in G'. apply andb_true_iff in G' as [_ G'].
    cbn [forallb] in G'. apply andb_true_iff in G' as [G' _]. exact G'. }
  destruct (sim_all_ok proved_lib_st proved_lib_st_ok db d' Gd' _ _ _ _ _ _ Ed') as [X12' _].
  assert (Ext1' : ext c1' cE) by (eapply ext_trans; eassumption).
  destruct (cdefs_split_run proved_lib_st proved_lib_st_ok ds1 d dsm db Gs0 c0 Gs1' code1' c1' M F cE G0 s0 h0 s1'
    Gpre E1' Ext1' Inv0 R1')
    as (Gs1x & code1x & c1x & G1x & s1x & h1x & tx & cdx & c2x & s2x & h2x & wsx & vx & ls3x & code2x &
        E1x & R1x & RD1x & Inv1x & Gr1x & Edx & X2x & R2x & Ty2x & Gr2x & Evx & Rvx & T3x & F3x & S3x & E2x & R3x).
  rewrite E1 in E1x. injection E1x as <- <- <-.
  rewrite R1 in R1x. injection R1x as <-.
  rewrite RD1 in RD1x. injection RD1x as <-.
  rewrite Ed in Edx. injection Edx as <- <- <-.
  rewrite R2 in R2x. injection R2x as <- Ews.
  assert (Eh2 : h2x = h2) by (eapply GirWasmFootSim.arena_top;
    [exact (proj1 (proj2 (proj2 Gr2x))) | exact (proj1 (proj2 (proj2 Gr2)))]).
  subst h2x.
  rewrite Ev in Evx. injection Evx as <-.
  apply (f_equal (@rev val)) in Ews. rewrite !rev_involutive in Ews. subst wsx.
  (* the definitions between, from the end of [d] *)
  assert (Gm : forallb okA dsm = true).
  { rewrite forallb_app in Gpre. apply andb_true_iff in Gpre as [_ Gpre]. cbn [forallb] in Gpre.
    apply andb_true_iff in Gpre as [_ Gpre]. exact Gpre. }
  assert (Gdd : okA d = true).
  { rewrite forallb_app in Gpre. apply andb_true_iff in Gpre as [_ Gpre]. cbn [forallb] in Gpre.
    apply andb_true_iff in Gpre as [Gpre _]. exact Gpre. }
  destruct (sim_all_ok proved_lib_st proved_lib_st_ok db d Gdd _ _ _ _ _ _ Ed) as [X12 _].
  pose proof (ext_length _ _ X12) as L12.
  assert (BG1 : mbound (List.length (c_locals c1)) Gs1) by exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Inv1))))))).
  assert (BG2 : mbound (List.length (c_locals (mk_cst (c_locals c2 ++ flat t) (c_data c2) (c_insts c2))))
                       (Gs1 ++ [(t, List.length (c_locals c2))])).
  { cbn. rewrite length_app. apply mbound_app; [eapply mbound_mono; [| exact BG1]; lia |
      constructor; [cbn; unfold nflat; lia | constructor]]. }
  destruct (cdefs_sim proved_lib_st okA (fun e db H => sim_all_ok proved_lib_st proved_lib_st_ok db e H)
    _ _ _ _ _ _ _ Gm BG2 E2x) as [_ [_ W3]].
  assert (Inv2 : minv proved_lib_st db M cE Gs1 [] G1 [] (List.length (c_locals c2)) h2 s2)
    by (eapply minv_after; [exact Inv1 | exact L12 | exact Ty2 | exact Gr2]).
  assert (Inv3 : minv proved_lib_st db M cE (Gs1 ++ [(t, List.length (c_locals c2))]) [] (G1 ++ [v]) []
     (List.length (c_locals (mk_cst (c_locals c2 ++ flat t) (c_data c2) (c_insts c2)))) h2 (with_locals s2 ls3x)).
  { replace (List.length (c_locals (mk_cst (c_locals c2 ++ flat t) (c_data c2) (c_insts c2))))
      with (List.length (c_locals c2) + nflat t)%nat by (cbn; rewrite length_app; reflexivity).
    eapply minv_bindg'; [exact Inv2 | lia | exact T3x | exact F3x |]. unfold gloc. rewrite S3x. exact Rv. }
  destruct (cl_wp_run _ _ _ _ _ _ _ _ (W3 M F (G1 ++ [v]) (with_locals s2 ls3x) [] h2 cE Ext1' Inv3) R3x)
    as (_ & hpf & Gr3 & _ & _ & _).
  assert (Eh : hpf = h1') by (eapply GirWasmFootSim.arena_top;
    [exact (proj1 (proj2 (proj2 Gr3))) | exact (minv_arena _ _ _ _ _ _ _ _ _ _ _ Inv1')]).
  subst hpf. destruct Gr3 as (_ & _ & _ & [_ Le]). exact Le.
Qed.

(** A projection of an earlier record global: its words are the field's
    in the final memory. *)
Theorem proj_words : forall ji jb n i d Gs1 c1 G1 s1 h1 t cd c2 s2 h2 ws v
    Gs1' c1' G1' s1' h1' cd' c2' s2' h2' ws' v' tsb te,
  odev ji (XProj n i (XGlob (List.length Gs0 + jb))) Gs1' c1' G1' s1' h1' (YA te) cd' c2' s2' h2' ws' v' ->
  odev jb d Gs1 c1 G1 s1 h1 t cd c2 s2 h2 ws v -> (jb < ji)%nat -> t = YT tsb ->
  exists off, nth_error (offsets 0 tsb) i = Some off /\
    nth_error tsb i = Some (YA te) /\ ws' = fwords (mem_bytes (s_mem sd)) ws off.
Proof.
  intros ji jb n i d Gs1 c1 G1 s1 h1 t cd c2 s2 h2 ws v Gs1' c1' G1' s1' h1' cd' c2' s2' h2' ws' v' tsb te
    Devi Devb Lbi Et.
  subst t.
  assert (LG0 : List.length Gs0 = List.length G0) by exact (minv_globals_length _ _ _ _ _ _ _ _ _ _ _ Inv0).
  destruct (ofinal Devb) as (_ & _ & EGb & EGvb & _ & _ & Wsb & _).
  destruct (ofinal Devi) as (_ & _ & _ & _ & _ & _ & _ & _ & Mo1i & _).
  destruct (oparts Devi) as (Compi & X2i & Inv1i & Runi & _).
  assert (EGb' : nth_error Gs1' (List.length Gs0 + jb) = Some (YT tsb, List.length (c_locals c2)))
    by (rewrite (ogsf Devi (List.length Gs0 + jb) ltac:(lia)); exact EGb).
  destruct (proj_glob_run proved_lib_st db Gs1' [] n i (List.length Gs0 + jb) tsb (List.length (c_locals c2)) c1' te cd' c2'
    M F cE G1' [] s1' [] h1' s2' (rev ws') EGb' Compi X2i Inv1i Runi) as (prec & off & Sprec & Ete & Eoff & _ & Wd).
  exists off. split; [exact Eoff |]. split; [exact Ete |].
  rewrite app_nil_r in Wd. apply (f_equal (@rev val)) in Wd. rewrite !rev_involutive in Wd.
  pose proof (obelow Devi (List.length Gs0 + jb) (YT tsb) (List.length (c_locals c2)) v ltac:(lia) EGb
    ltac:(rewrite LG0; exact EGvb)) as Rb.
  change (nflat (YT tsb)) with 1%nat in Rb, Wsb. rewrite Wsb in Rb.
  pose proof (oslot Devi _ _ _ EGb') as Sl. change (nflat (YT tsb)) with 1%nat in Sl.
  rewrite Sprec, Wsb in Sl. clear Wsb. subst ws.
  rewrite Wd, (fwords_mono_r _ _ _ _ _ _ _ _ _ _ Ete Eoff Rb Mo1i). cbn [fwords]. rewrite N.add_assoc. reflexivity.
Qed.


(** A skip tuple keeps two heads' fields apart: its computed side does,
    or the kept side's two globals are apart. *)
Theorem gb_pair : forall jb gd dsi Ts Cs Gs1b c1b G1b s1b h1b tb cdb c2b s2b h2b wsb vb tsb idx idx' tk tk' gC gC' kC kC'
    off off',
  odev jb (XIf (XGlob gd) (glets dsi (XTup (map XGlob Ts))) (XTup (map XGlob Cs))) Gs1b c1b G1b s1b h1b tb cdb c2b s2b h2b
    wsb vb ->
  tb = YT tsb -> nth_error tsb idx = Some (YA (tab_ty tk)) -> nth_error tsb idx' = Some (YA (tab_ty tk')) ->
  nth_error (offsets 0 tsb) idx = Some off -> nth_error (offsets 0 tsb) idx' = Some off' ->
  (forall g, In g Cs -> exists te kg, nth_error Gs1b g = Some (YA te, kg)) ->
  nth_error Cs idx = Some gC -> nth_error Cs idx' = Some gC' ->
  nth_error Gs1b gC = Some (YA (tab_ty tk), kC) -> nth_error Gs1b gC' = Some (YA (tab_ty tk'), kC') ->
  (forall c tst ca c2 s3 hp3 ws v offT offT',
     cexp proved_lib_st db Gs1b [] (glets dsi (XTup (map XGlob Ts))) c = Some (YT tst, ca, c2) -> ext c2 cE ->
     minv proved_lib_st db M cE Gs1b [] G1b [] (List.length (c_locals c)) h1b s1b ->
     seq (step M (exec F M)) ca s1b [] = ONormal s3 (rev ws) ->
     arena (s_globals s3) (s_mem s3) hp3 -> geval G1b [] (glets dsi (XTup (map XGlob Ts))) = Some v ->
     rflat (mem_bytes (s_mem s3)) hp3 (YT tst) ws v ->
     nth_error (offsets 0 tst) idx = Some offT -> nth_error (offsets 0 tst) idx' = Some offT' ->
     Forall (fun t => exists te, t = YA te) tst ->
     (forall tx, nth_error tst idx = Some tx -> join tx (YA (tab_ty tk)) = Some (YA (tab_ty tk))) ->
     (forall tx, nth_error tst idx' = Some tx -> join tx (YA (tab_ty tk')) = Some (YA (tab_ty tk'))) ->
     fapart (msize (tab_ty tk)) (msize (tab_ty tk')) offT offT' (mem_bytes (s_mem s3)) ws) ->
  iapart (rlo (lslice (s_locals s1b) kC 2)) (rhi (msize (tab_ty tk)) (lslice (s_locals s1b) kC 2))
    (rlo (lslice (s_locals s1b) kC' 2)) (rhi (msize (tab_ty tk')) (lslice (s_locals s1b) kC' 2)) ->
  fapart (msize (tab_ty tk)) (msize (tab_ty tk')) off off' (mem_bytes (s_mem s2b)) wsb.
Proof.
  intros jb gd dsi Ts Cs Gs1b c1b G1b s1b h1b tb cdb c2b s2b h2b wsb vb tsb idx idx' tk tk' gC gC' kC kC' off off'
    Devb Etb Etsb Etsb' Eoff Eoff' HCs ECs ECs' EgC EgC' HThen Kept.
  subst tb.
  destruct (oparts Devb) as (Compb & X2b & Inv1b & Runb & Gr1b & Evb & Rvb & _).
  pose proof (dev_nth _ _ _ _ _ _ _ _ _ _ _ _ _ _ Devb) as Eb.
  assert (GoodB : okA (XIf (XGlob gd) (glets dsi (XTup (map XGlob Ts))) (XTup (map XGlob Cs))) = true).
  { pose proof Good as Gd. rewrite forallb_forall in Gd. exact (Gd _ (nth_error_In _ _ Eb)). }
  cbn [okA] in GoodB. apply andb_true_iff in GoodB as [GoodB GoodE]. apply andb_true_iff in GoodB as [_ GoodT].
  change (okA (XTup (map XGlob Cs)) = true) in GoodE.
  destruct (if_glob_run proved_lib_st proved_lib_st_ok db Gs1b gd _ _ c1b _ cdb c2b GoodT GoodE Compb
    M F G1b s1b h1b cE s2b wsb X2b Inv1b Runb)
    as (ta & ca & c2' & te0 & cbe & c3 & bc & Ea & Ee & J & Egd & X3 & Br).
  destruct (sim_all_ok proved_lib_st proved_lib_st_ok db _ GoodT _ _ _ _ _ _ Ea) as [Xa Wa].
  destruct (sim_all_ok proved_lib_st proved_lib_st_ok db _ GoodE _ _ _ _ _ _ Ee) as [Xe We].
  assert (Ext3 : ext c3 cE) by (eapply ext_trans; eassumption).
  assert (Ext2' : ext c2' cE) by (eapply ext_trans; eassumption).
  (* the kept side: arrays *)
  destruct (cexp_tup_types _ _ _ _ _ _ _ _ _ Ee) as (tse & codese & c1e & Etse & ->).
  destruct (cexps_globs _ _ _ _ _ _ _ _ _ Etse) as (_ & Ltse & kkse & Lkkse & Fkse & _).
  assert (TseA : forall d t, nth_error tse d = Some t -> exists te, t = YA te).
  { intros d t Et. destruct (nth_error Cs d) as [g|] eqn:Eg;
      [| apply nth_error_None in Eg; apply nth_error_Some_length' in Et; lia].
    destruct (nth_error kkse d) as [kd|] eqn:Ekd; [| apply nth_error_None in Ekd; apply nth_error_Some_length' in Et; lia].
    pose proof (cl_Forall2_nth _ _ _ _ _ _ Fkse Eg (nth_error_combine' tse kkse d t kd Et Ekd)) as Gg. cbv beta in Gg.
    destruct (HCs g (nth_error_In _ _ Eg)) as (te & kg & Eg'). rewrite Eg' in Gg. injection Gg as <- _. eauto. }
  assert (Ese : forall d g tk0 k0, nth_error Cs d = Some g -> nth_error Gs1b g = Some (YA (tab_ty tk0), k0) ->
    nth_error tse d = Some (YA (tab_ty tk0))).
  { intros d g tk0 k0 Eg Eg'.
    destruct (nth_error kkse d) as [kd|] eqn:Ekd; [| apply nth_error_None in Ekd; apply nth_error_Some_length' in Eg; lia].
    destruct (nth_error tse d) as [y|] eqn:Ey; [| apply nth_error_None in Ey; apply nth_error_Some_length' in Eg; lia].
    pose proof (cl_Forall2_nth _ _ _ _ _ _ Fkse Eg (nth_error_combine' tse kkse d y kd Ey Ekd)) as Gg. cbv beta in Gg.
    rewrite Eg' in Gg. injection Gg as <- _. reflexivity. }
  (* the computed side's type: a record *)
  pose proof Ea as Ea0. rewrite cexp_glets in Ea0.
  destruct (cdefs proved_lib_st db Gs1b dsi c1b) as [[[Gsx cdx] c1x]|] eqn:Edx; [| discriminate].
  destruct (cexp proved_lib_st db Gsx [] (XTup (map XGlob Ts)) c1x) as [[[tx cx] cx']|] eqn:Ebx; [| discriminate].
  injection Ea0 as Etx _ _. subst tx.
  destruct (cexp_tup_types _ _ _ _ _ _ _ _ _ Ebx) as (tst & codest & c1t & Etst & ->).
  cbn [GirWasm.jc GirWasm.join] in J.
  destruct (join_list join tst tse) as [zs|] eqn:Jl; [| discriminate].
  injection J as Ezs. subst zs.
  pose proof (join_list_length _ _ _ Jl) as Lst. pose proof (join_list_length_z _ _ _ Jl) as Lsb.
  assert (TsbA : Forall (fun t => exists te, t = YA te) tsb).
  { apply Forall_forall. intros t Ht. apply In_nth_error in Ht as [d Ed].
    destruct (join_list_nth_r _ _ _ _ _ Jl Ed) as (x & y & _ & Ey & Jxy).
    destruct (TseA _ _ Ey) as [te ->]. exact (join_ya_r _ _ _ Jxy). }
  assert (TseA' : Forall (fun t => exists te, t = YA te) tse).
  { apply Forall_forall. intros t Ht. apply In_nth_error in Ht as [d Ed]. exact (TseA _ _ Ed). }
  assert (TstA : forall d x, nth_error tst d = Some x -> x = YBot \/ exists w, x = YA w).
  { intros d x Ex. destruct (nth_error tse d) as [y|] eqn:Ey; [| apply nth_error_None in Ey; apply nth_error_Some_length' in Ex; lia].
    destruct (TseA _ _ Ey) as [te ->].
    destruct (join_list_nth3' _ _ _ _ _ _ Jl Ex Ey) as [z Jz]. exact (join_ya_l _ _ _ Jz). }
  assert (OffT : forall ts1 i o, Forall (fun t => exists te, t = YA te) ts1 -> List.length ts1 = List.length tsb ->
    nth_error (offsets 0 tsb) i = Some o -> nth_error (offsets 0 ts1) i = Some o).
  { intros ts1 i o A1 L1 Eo. rewrite (offsets_ya ts1 tsb 0 A1 TsbA L1). exact Eo. }
  pose proof (Ese idx gC tk kC ECs EgC) as Es1. pose proof (Ese idx' gC' tk' kC' ECs' EgC') as Es2.
  destruct bc.
  - (* computed *)
    assert (NR : forall x, (if true then YT tst else YT tse) <> YRef x) by (intros x E; discriminate E).
    destruct (Br NR) as (s3 & R3 & M3 & G3 & F3 & T3). cbn in R3.
    assert (Ar3 : arena (s_globals s3) (s_mem s3) h2b).
    { rewrite <- G3, <- M3. exact (proj1 (proj2 (proj2 Gr1b))). }
    assert (Evt : geval G1b [] (glets dsi (XTup (map XGlob Ts))) = Some vb)
      by (rewrite <- (geval_xif_true G1b [] (XGlob gd) _ (XTup (map XGlob Cs)) Egd); exact Evb).
    destruct (cl_wp_run _ _ _ _ _ _ _ _ (Wa M F G1b [] s1b [] h1b cE Ext2' Inv1b) R3)
      as (_ & hpv & Grv & vv & wsv & Evv & Stv & Rvv).
    rewrite Evt in Evv. injection Evv as <-.
    rewrite app_nil_r in Stv. apply (f_equal (@rev val)) in Stv. rewrite !rev_involutive in Stv. subst wsv.
    assert (Eh : hpv = h2b) by (eapply GirWasmFootSim.arena_top; [exact (proj1 (proj2 (proj2 Grv))) | exact Ar3]).
    subst hpv.
    pose proof (rflat_nobot_fields _ _ _ _ _ Rvv) as NbT.
    assert (TstA' : Forall (fun t => exists te, t = YA te) tst).
    { apply Forall_forall. intros t Ht. apply In_nth_error in Ht as [d Ed].
      rewrite Forall_forall in NbT. pose proof (NbT t (nth_error_In _ _ Ed)) as Nt.
      destruct (TstA d t Ed) as [-> | Hw]; [contradiction | exact Hw]. }
    rewrite M3.
    apply (HThen c1b tst ca c2' s3 h2b wsb vb off off' Ea Ext2' Inv1b R3 Ar3 Evt Rvv
      (OffT tst idx off TstA' ltac:(lia) Eoff) (OffT tst idx' off' TstA' ltac:(lia) Eoff') TstA').
    + intros tx Etx. exact (join_list_nth3 _ _ _ idx _ _ _ Jl Etx Es1 Etsb).
    + intros tx Etx. exact (join_list_nth3 _ _ _ idx' _ _ _ Jl Etx Es2 Etsb').
  - (* kept: the two globals *)
    assert (NR : forall x, (if false then YT tst else YT tse) <> YRef x) by (intros x E; discriminate E).
    destruct (Br NR) as (s3 & R3 & M3 & G3 & F3 & T3). cbn in R3.
    assert (L1b2 : (List.length (c_locals c1b) <= List.length (c_locals c2'))%nat) by exact (ext_length _ _ Xa).
    assert (Inv1b' : minv proved_lib_st db M cE Gs1b [] G1b [] (List.length (c_locals c2')) h1b s1b).
    { eapply minv_after; [exact Inv1b | exact L1b2 | exact (minv_types _ _ _ _ _ _ _ _ _ _ _ Inv1b) |].
      apply grown_refl. exact (minv_arena _ _ _ _ _ _ _ _ _ _ _ Inv1b). }
    pose proof (minv_mod _ _ _ _ _ _ _ _ _ _ _ Inv1b) as Mod.
    destruct (glob_record_ready _ _ _ _ _ _ _ _ _ Cs Inv1b' HCs) as (kl & ptr & cnt & vals & Glob).
    destruct (tup_globs_run proved_lib_st db Gs1b Cs c2' tse cbe c3 M F cE s1b [] s3 (rev wsb) h1b
      kl ptr cnt vals Ee Ext3 (mod_ok_alloc _ _ _ Mod) (minv_types _ _ _ _ _ _ _ _ _ _ _ Inv1b)
      (minv_arena _ _ _ _ _ _ _ _ _ _ _ Inv1b)
      ltac:(intros d g Ed; destruct (Glob d g Ed) as (te & E1 & E2 & E3 & _); exists te; auto) R3)
      as (Out & _ & _ & _ & Fld).
    apply (f_equal (@rev val)) in Out. rewrite rev_involutive in Out. cbn [rev app] in Out. subst wsb.
    destruct (Glob idx _ ECs) as (te & Ete & Sl & _ & _).
    rewrite EgC in Ete. injection Ete as <- Ekl.
    destruct (Fld idx _ (tab_ty tk) ECs ltac:(rewrite EgC, Ekl; reflexivity)) as (o1 & _ & Eo1 & L0 & L4).
    rewrite (OffT tse idx off TseA' ltac:(lia) Eoff) in Eo1. injection Eo1 as <-.
    destruct (Glob idx' _ ECs') as (te' & Ete' & Sl' & _ & _).
    rewrite EgC' in Ete'. injection Ete' as <- Ekl'.
    destruct (Fld idx' _ (tab_ty tk') ECs' ltac:(rewrite EgC', Ekl'; reflexivity)) as (o2 & _ & Eo2 & L0' & L4').
    rewrite (OffT tse idx' off' TseA' ltac:(lia) Eoff') in Eo2. injection Eo2 as <-.
    unfold fapart. rewrite M3. cbn [fwords]. rewrite N2Z.id, L0, L4, L0', L4'.
    rewrite <- Ekl in Sl. rewrite <- Ekl' in Sl'. rewrite <- Sl, <- Sl'. exact Kept.
Qed.

(** Two heads of one stratum get apart tables. *)
Theorem heads_pair : forall ji ji' jb nh idx idx' gd dsi Ts Cs tk tk' gC gC' kC kC' li li' pt ct pt' ct',
  nth_error ds ji = Some (XProj nh idx (XGlob (List.length Gs0 + jb))) -> (jb < ji)%nat ->
  nth_error ds ji' = Some (XProj nh idx' (XGlob (List.length Gs0 + jb))) -> (jb < ji')%nat ->
  nth_error ds jb = Some (XIf (XGlob gd) (glets dsi (XTup (map XGlob Ts))) (XTup (map XGlob Cs))) ->
  (forall g, In g Cs -> (g < List.length Gs0 + jb)%nat /\ exists te kg, nth_error Gsf g = Some (YA te, kg)) ->
  nth_error Cs idx = Some gC -> nth_error Cs idx' = Some gC' ->
  nth_error Gsf gC = Some (YA (tab_ty tk), kC) -> nth_error Gsf gC' = Some (YA (tab_ty tk'), kC') ->
  iapart (rlo (lslice (s_locals sd) kC 2)) (rhi (msize (tab_ty tk)) (lslice (s_locals sd) kC 2))
    (rlo (lslice (s_locals sd) kC' 2)) (rhi (msize (tab_ty tk')) (lslice (s_locals sd) kC' 2)) ->
  (forall c tst ca c2 Gs1 G1 s1 h1 s3 hp3 ws v offT offT',
     List.length Gs1 = (List.length Gs0 + jb)%nat ->
     (forall g, (g < List.length Gs1)%nat -> nth_error Gs1 g = nth_error Gsf g) ->
     (forall g t k, nth_error Gs1 g = Some (t, k) -> lslice (s_locals s1) k (nflat t) = lslice (s_locals sd) k (nflat t)) ->
     cexp proved_lib_st db Gs1 [] (glets dsi (XTup (map XGlob Ts))) c = Some (YT tst, ca, c2) -> ext c2 cE ->
     minv proved_lib_st db M cE Gs1 [] G1 [] (List.length (c_locals c)) h1 s1 ->
     seq (step M (exec F M)) ca s1 [] = ONormal s3 (rev ws) ->
     arena (s_globals s3) (s_mem s3) hp3 -> geval G1 [] (glets dsi (XTup (map XGlob Ts))) = Some v ->
     rflat (mem_bytes (s_mem s3)) hp3 (YT tst) ws v ->
     nth_error (offsets 0 tst) idx = Some offT -> nth_error (offsets 0 tst) idx' = Some offT' ->
     Forall (fun t => exists te, t = YA te) tst ->
     (forall tx, nth_error tst idx = Some tx -> join tx (YA (tab_ty tk)) = Some (YA (tab_ty tk))) ->
     (forall tx, nth_error tst idx' = Some tx -> join tx (YA (tab_ty tk')) = Some (YA (tab_ty tk'))) ->
     fapart (msize (tab_ty tk)) (msize (tab_ty tk')) offT offT' (mem_bytes (s_mem s3)) ws) ->
  nth_error Gsf (List.length Gs0 + ji) = Some (YA (tab_ty tk), li) -> lslice (s_locals sd) li 2 = [V32 pt; V32 ct] ->
  nth_error Gsf (List.length Gs0 + ji') = Some (YA (tab_ty tk'), li') -> lslice (s_locals sd) li' 2 = [V32 pt'; V32 ct'] ->
  iapart (Z.to_N pt) (cap_hi tk pt ct) (Z.to_N pt') (cap_hi tk' pt' ct').
Proof.
  intros ji ji' jb nh idx idx' gd dsi Ts Cs tk tk' gC gC' kC kC' li li' pt ct pt' ct'
    Ei Lbi Ei' Lbi' Eb HCs ECs ECs' EgC EgC' Kept HThen Eti Wi Eti' Wi'.
  destruct (dev_exists db M F cE ds Gs0 G0 c0 Gsf code cf s0 sd h0 Good Comp Ext Inv0 Run ji _ Ei)
    as (Gs1i & c1i & G1i & s1i & h1i & ti & cdi & c2i & s2i & h2i & wsi & vi & Devi).
  destruct (dev_exists db M F cE ds Gs0 G0 c0 Gsf code cf s0 sd h0 Good Comp Ext Inv0 Run ji' _ Ei')
    as (Gs1j & c1j & G1j & s1j & h1j & tj & cdj & c2j & s2j & h2j & wsj & vj & Devj).
  destruct (dev_exists db M F cE ds Gs0 G0 c0 Gsf code cf s0 sd h0 Good Comp Ext Inv0 Run jb _ Eb)
    as (Gs1b & c1b & G1b & s1b & h1b & tb & cdb & c2b & s2b & h2b & wsb & vb & Devb).
  destruct (ofinal Devi) as (_ & _ & EGsi & _ & _ & _ & Wsi & _).
  rewrite Eti in EGsi. injection EGsi as <- Eli. subst li.
  change (nflat (YA (tab_ty tk))) with 2%nat in Wsi. rewrite Wi in Wsi. subst wsi.
  destruct (ofinal Devj) as (_ & _ & EGsj & _ & _ & _ & Wsj & _).
  rewrite Eti' in EGsj. injection EGsj as <- Elj. subst li'.
  change (nflat (YA (tab_ty tk'))) with 2%nat in Wsj. rewrite Wi' in Wsj. subst wsj.
  destruct (ofinal Devb) as (LGsb & _ & EGsb & _ & _ & _ & _ & Mo2b & _).
  destruct (oparts Devb) as (_ & _ & _ & _ & _ & _ & Rvb & _).
  destruct (oparts Devi) as (Compi & _).
  destruct (proj_glob_inv _ _ _ _ _ _ _ _ (YA (tab_ty tk)) _ _ ltac:(discriminate) Compi) as (tsb & kb & Ebi & _).
  rewrite (ogsf Devi (List.length Gs0 + jb) ltac:(lia)), EGsb in Ebi. injection Ebi as Etb _. subst tb.
  destruct (proj_words _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Devi Devb Lbi eq_refl)
    as (off & Eoff & Etsb & Ew).
  destruct (proj_words _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Devj Devb Lbi' eq_refl)
    as (off' & Eoff' & Etsb' & Ew').
  assert (HCsb : forall g, In g Cs -> exists te kg, nth_error Gs1b g = Some (YA te, kg)).
  { intros g Hg. destruct (HCs g Hg) as (Lg & te & kg & Eg). exists te, kg.
    rewrite (ogsf Devb g Lg). exact Eg. }
  assert (EgCb : nth_error Gs1b gC = Some (YA (tab_ty tk), kC)).
  { destruct (HCs gC (nth_error_In _ _ ECs)) as (Lg & _). rewrite (ogsf Devb gC Lg). exact EgC. }
  assert (EgCb' : nth_error Gs1b gC' = Some (YA (tab_ty tk'), kC')).
  { destruct (HCs gC' (nth_error_In _ _ ECs')) as (Lg & _). rewrite (ogsf Devb gC' Lg). exact EgC'. }
  pose proof (oslot Devb _ _ _ EgCb) as S1. pose proof (oslot Devb _ _ _ EgCb') as S2.
  change (nflat (YA (tab_ty tk))) with 2%nat in S1. change (nflat (YA (tab_ty tk'))) with 2%nat in S2.
  pose proof (gb_pair jb gd dsi Ts Cs Gs1b c1b G1b s1b h1b (YT tsb) cdb c2b s2b h2b wsb vb tsb idx idx' tk tk' gC gC' kC kC'
    off off' Devb eq_refl Etsb Etsb' Eoff Eoff' HCsb ECs ECs' EgCb EgCb') as Gp.
  assert (Ap : fapart (msize (tab_ty tk)) (msize (tab_ty tk')) off off' (mem_bytes (s_mem s2b)) wsb).
  { apply Gp; [| rewrite S1, S2; exact Kept].
    intros c tst ca c2 s3 hp3 ws v offT offT'.
    apply (HThen c tst ca c2 Gs1b G1b s1b h1b s3 hp3 ws v offT offT' LGsb).
    - intros g Lg. exact (ogsf Devb g ltac:(lia)).
    - intros g t k Eg. exact (oslot Devb _ _ _ Eg). }
  pose proof (fapart_mono _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Etsb Eoff Etsb' Eoff' Rvb Mo2b Ap) as Apd.
  unfold fapart in Apd. rewrite <- Ew, <- Ew' in Apd. cbn [rlo rhi] in Apd. unfold cap_hi. exact Apd.
Qed.


Local Notation otout := (tout db M F cE ds Gs0 G0 c0 Gsf cf s0 sd h0).

(** Two next tables of different owners (their births at definitions
    in disjoint sets) are apart: carried tables by the carried tables'
    own separation, a carried one and a born one by the start's top, two
    born ones by [dev_order]. *)
Theorem tout_apart : forall (J J' : nat -> Prop) k k' tk tk' pt ct pt' ct',
  otout J k tk pt ct -> otout J' k' tk' pt' ct' -> (forall j, J j -> J' j -> False) ->
  ((Z.to_N pt = ldN (mem_bytes (s_mem sd)) (tab_hdr k) /\ ct = ld (mem_bytes (s_mem sd)) (tab_hdr k + 4) 4) ->
   (Z.to_N pt' = ldN (mem_bytes (s_mem sd)) (tab_hdr k') /\ ct' = ld (mem_bytes (s_mem sd)) (tab_hdr k' + 4) 4) ->
   iapart (Z.to_N pt) (cap_hi tk pt ct) (Z.to_N pt') (cap_hi tk' pt' ct')) ->
  ((Z.to_N pt = ldN (mem_bytes (s_mem sd)) (tab_hdr k) /\ ct = ld (mem_bytes (s_mem sd)) (tab_hdr k + 4) 4) ->
   cap_hi tk pt ct <= h0) ->
  ((Z.to_N pt' = ldN (mem_bytes (s_mem sd)) (tab_hdr k') /\ ct' = ld (mem_bytes (s_mem sd)) (tab_hdr k' + 4) 4) ->
   cap_hi tk' pt' ct' <= h0) ->
  iapart (Z.to_N pt) (cap_hi tk pt ct) (Z.to_N pt') (cap_hi tk' pt' ct').
Proof.
  intros J J' k k' tk tk' pt ct pt' ct'
    [C1 | (j & d & Gs1 & c1 & G1 & s1 & h1 & t & cd & c2 & s2 & h2 & ws & v & Jj & Dev & Lo & Hi & _)]
    [C2 | (j' & d' & Gs1' & c1' & G1' & s1' & h1' & t' & cd' & c2' & s2' & h2' & ws' & v' & Jj' & Dev' & Lo' & Hi' & _)]
    Dis CC B1 B2.
  - exact (CC C1 C2).
  - pose proof (B1 C1) as Bc.
    destruct (ofinal Dev') as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & L01 & _).
    unfold iapart. lia.
  - pose proof (B2 C2) as Bc.
    destruct (ofinal Dev) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & L01 & _).
    unfold iapart. lia.
  - destruct (Nat.lt_total j j') as [Ljj | [Ejj | Ljj]].
    + pose proof (dev_order _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Dev Dev' Ljj) as O.
      unfold iapart. lia.
    + subst j'. exfalso. exact (Dis j Jj Jj').
    + pose proof (dev_order _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Dev' Dev Ljj) as O.
      unfold iapart. lia.
Qed.

End OuterApart.

Timeout 300 Print Assumptions dev_order.
Timeout 300 Print Assumptions heads_pair.
Timeout 300 Print Assumptions tout_apart.

(** ** A plain cached stratum ([GirGen.cg_heads]): two heads apart *)

Section HeadsPair.
Variables (db : N) (M : wmodule) (F : nat) (cE : cst) (dsi : list ge) (Gs1 : list (gty * nat)) (G1 : list gv)
  (c : cst) (Gsx : list (gty * nat)) (cdc : list instr) (cx : cst) (s1 sx : state) (h1 hx : N) (Gx : list gv).
Hypothesis Good : forallb okA dsi = true.
Hypothesis Comp : cdefs proved_lib_st db Gs1 dsi c = Some (Gsx, cdc, cx).
Hypothesis Ext : ext cx cE.
Hypothesis Inv0 : minv proved_lib_st db M cE Gs1 [] G1 [] (List.length (c_locals c)) h1 s1.
Hypothesis Run : seq (step M (exec F M)) cdc s1 [] = ONormal sx [].
Hypothesis RD : run_defs G1 dsi = Some Gx.
Hypothesis InvF : minv proved_lib_st db M cE Gsx [] Gx [] (List.length (c_locals cx)) hx sx.

Local Notation idev := (dev db M F cE dsi Gs1 G1 c Gsx cx s1 sx h1).
Local Notation iexists := (dev_exists db M F cE dsi Gs1 G1 c Gsx cdc cx s1 sx h1 Good Comp Ext Inv0 Run).
Local Notation ifinal := (dev_final db M F cE dsi Gs1 G1 c Gsx cx s1 sx h1 hx Gx Good Ext Inv0 RD InvF
  _ _ _ _ _ _ _ _ _ _ _ _ _ _).
Local Notation iparts := (dev_parts db M F cE dsi Gs1 G1 c Gsx cx s1 sx h1 _ _ _ _ _ _ _ _ _ _ _ _ _ _).
Local Notation igs0 := (dev_gs0 db M F cE dsi Gs1 G1 c Gsx cx s1 sx h1 _ _ _ _ _ _ _ _ _ _ _ _ _ _).
Local Notation iorder := (dev_order db M F cE dsi Gs1 G1 c Gsx cx s1 sx h1 Good Inv0
  _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).

(** A head's field of the record: its table before, or born during the
    head's definition. *)
Lemma head_field : forall idx jn dN T tk kT Ts cb c2 s3 hp3 ws v tst off,
  nth_error Ts idx = Some (List.length Gs1 + jn)%nat -> nth_error dsi jn = Some dN -> tsf [T] dN ->
  (T < List.length Gs1)%nat -> nth_error Gs1 T = Some (YA (tab_ty tk), kT) -> forallb GirWasm.flat_col tk = true ->
  cexp proved_lib_st db Gsx [] (XTup (map XGlob Ts)) cx = Some (YT tst, cb, c2) -> ext c2 cE ->
  seq (step M (exec F M)) cb sx [] = ONormal s3 (rev ws) ->
  rflat (mem_bytes (s_mem s3)) hp3 (YT tst) ws v ->
  nth_error (offsets 0 tst) idx = Some off ->
  Forall (fun t => exists te, t = YA te) tst ->
  fwords (mem_bytes (s_mem s3)) ws off = lslice (s_locals s1) kT 2 \/
  exists d Gs1' c1' G1' s1' h1' t cd c2' s2' h2' wsd vd, idev jn d Gs1' c1' G1' s1' h1' t cd c2' s2' h2' wsd vd /\
    h1' <= rlo (fwords (mem_bytes (s_mem s3)) ws off) /\
    rhi (msize (tab_ty tk)) (fwords (mem_bytes (s_mem s3)) ws off) <= h2'.
Proof.
  intros idx jn dN T tk kT Ts cb c2 s3 hp3 ws v tst off ETs EdN PT LT ET Fl Ebody Ext2 Rbody Rv Eoff TstA.
  assert (Fla : forallb WasmRows.flat_col (map ty_gty tk) = true) by exact (tab_ty_flat_cols' _ Fl).
  (* the record *)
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
  destruct (Fld idx _ te ETs Ete) as (o1 & _ & Eo1 & L0 & L4).
  rewrite Eoff in Eo1. injection Eo1 as <-.
  assert (HF : fwords (mem_bytes (s_mem s3)) [V32 (Z.of_N hx)] off = lslice (s_locals sx) (kl idx) 2).
  { cbn [fwords]. rewrite N2Z.id, L0, L4. symmetry. exact Sl. }
  rewrite HF. clear HF.
  (* the head's definition *)
  destruct (iexists jn dN EdN) as (Gs1n & c1n & G1n & s1n & h1n & tn & cdn & c2n & s2n & h2n & wsn & vn & Devn).
  destruct (ifinal Devn) as (_ & _ & EGn & _ & _ & _ & Wsn & _ & _ & _ & _ & L01n & _).
  rewrite EGn in Ete. injection Ete as -> Ekl. rewrite <- Ekl.
  change (nflat (YA te)) with 2%nat in Wsn. rewrite Wsn. clear Wsn.
  destruct (iparts Devn) as (Compn & X2n & Inv1n & Runn & Grn & Evn & Rvn & Gr0n).
  assert (ETn : nth_error Gs1n T = Some (YA (tab_ty tk), kT)) by (rewrite (igs0 Devn T LT); exact ET).
  assert (TyA : gtypedA Gs1n (map ty_gty tk) [T]) by (intros g [<- | []]; exists kT; exact ETn).
  destruct (tsf_ty_A _ _ _ PT _ _ _ _ _ _ _ Fla TyA Compn) as [E | E].
  { discriminate E. }
  injection E as E. subst te.
  destruct (tsf_prov db [T] dN PT Gs1n [] c1n (map ty_gty tk) (YA (tab_ty tk)) cdn c2n M F cE G1n [] s1n [] h1n s2n
    (rev wsn) Fla (gtypedA_gtyped _ _ _ TyA) Compn X2n Inv1n Runn)
    as (hp' & v' & ws' & Gr' & St' & Ev' & Rv' & TP).
  rewrite app_nil_r in St'. apply (f_equal (@rev val)) in St'. rewrite !rev_involutive in St'. subst ws'.
  rewrite Evn in Ev'. injection Ev' as <-.
  assert (Eh : hp' = h2n) by (eapply GirWasmFootSim.arena_top; [exact (proj1 (proj2 (proj2 Gr'))) | exact (proj1 (proj2 (proj2 Grn)))]).
  subst hp'.
  cbn [tprov tab_ty] in TP.
  destruct TP as [Bv | (g & [<- | []] & [(t' & k' & Eg & Ew) | (te' & k' & p & Eg & Ep & Ew)])].
  - right. destruct (rflat_YA _ _ _ _ _ Rvn) as (x & y & l & Ewe & _). subst wsn.
    pose proof (born_in_vector _ _ _ _ _ _ _ Fla Bv Rvn) as (Lo & Hi & _).
    exists dN, Gs1n, c1n, G1n, s1n, h1n, (YA (YT (map ty_gty tk))), cdn, c2n, s2n, h2n, [V32 x; V32 y], vn.
    split; [exact Devn |]. cbn [rlo rhi]. split; [exact Lo | exact Hi].
  - left. rewrite ETn in Eg. injection Eg as <- <-.
    rewrite Ew. pose proof Inv0 as (_ & _ & _ & _ & _ & _ & BG & _).
    unfold mbound in BG. rewrite Forall_forall in BG. pose proof (BG _ (nth_error_In _ _ ET)) as B0. cbn [fst snd] in B0.
    exact (lslice_frame _ _ _ _ _ (proj1 Gr0n) B0).
  - rewrite ETn in Eg. discriminate Eg.
Qed.

Theorem heads_inner_pair : forall idx idx' jn jn' dN dN' T T' tk tk' kT kT' Ts cb c2 s3 hp3 ws v tst off off',
  jn <> jn' ->
  nth_error Ts idx = Some (List.length Gs1 + jn)%nat -> nth_error Ts idx' = Some (List.length Gs1 + jn')%nat ->
  nth_error dsi jn = Some dN -> nth_error dsi jn' = Some dN' -> tsf [T] dN -> tsf [T'] dN' ->
  (T < List.length Gs1)%nat -> (T' < List.length Gs1)%nat ->
  nth_error Gs1 T = Some (YA (tab_ty tk), kT) -> nth_error Gs1 T' = Some (YA (tab_ty tk'), kT') ->
  forallb GirWasm.flat_col tk = true -> forallb GirWasm.flat_col tk' = true ->
  cexp proved_lib_st db Gsx [] (XTup (map XGlob Ts)) cx = Some (YT tst, cb, c2) -> ext c2 cE ->
  seq (step M (exec F M)) cb sx [] = ONormal s3 (rev ws) ->
  rflat (mem_bytes (s_mem s3)) hp3 (YT tst) ws v ->
  nth_error (offsets 0 tst) idx = Some off -> nth_error (offsets 0 tst) idx' = Some off' ->
  Forall (fun t => exists te, t = YA te) tst ->
  iapart (rlo (lslice (s_locals s1) kT 2)) (rhi (msize (tab_ty tk)) (lslice (s_locals s1) kT 2))
    (rlo (lslice (s_locals s1) kT' 2)) (rhi (msize (tab_ty tk')) (lslice (s_locals s1) kT' 2)) ->
  fapart (msize (tab_ty tk)) (msize (tab_ty tk')) off off' (mem_bytes (s_mem s3)) ws.
Proof.
  intros idx idx' jn jn' dN dN' T T' tk tk' kT kT' Ts cb c2 s3 hp3 ws v tst off off' Njn ETs ETs' EdN EdN' PT PT'
    LT LT' ET ET' Fl Fl' Ebody Ext2 Rbody Rv Eoff Eoff' TstA Before.
  pose proof (glob_arr_rhi _ _ _ _ _ _ _ _ _ _ _ _ _ _ Inv0 ET) as BT.
  pose proof (glob_arr_rhi _ _ _ _ _ _ _ _ _ _ _ _ _ _ Inv0 ET') as BT'.
  unfold fapart.
  destruct (head_field idx jn dN T tk kT Ts cb c2 s3 hp3 ws v tst off ETs EdN PT LT ET Fl Ebody Ext2 Rbody Rv Eoff TstA)
    as [K1 | (d1 & Gsa & ca & Ga & sa & ha & ta & cda & c2a & s2a & h2a & wsa & va & D1 & Lo1 & Hi1)];
  destruct (head_field idx' jn' dN' T' tk' kT' Ts cb c2 s3 hp3 ws v tst off' ETs' EdN' PT' LT' ET' Fl' Ebody Ext2 Rbody Rv
    Eoff' TstA)
    as [K2 | (d2 & Gsb & cb' & Gb & sb & hb & tb & cdb & c2b & s2b & h2b & wsb & vb & D2 & Lo2 & Hi2)].
  - rewrite K1, K2. exact Before.
  - destruct (ifinal D2) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & L0b & _).
    rewrite K1. unfold iapart. lia.
  - destruct (ifinal D1) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & L0a & _).
    rewrite K2. unfold iapart. lia.
  - destruct (Nat.lt_total jn jn') as [Lj | [Ej | Lj]]; [| contradiction |].
    + pose proof (iorder D1 D2 Lj) as O. unfold iapart. lia.
    + pose proof (iorder D2 D1 Lj) as O. unfold iapart. lia.
Qed.

End HeadsPair.

(** [heads_inner_pair] from the skip tuple's computed side. *)
Theorem heads_then_pair : forall db M F cE dsi Ts idx idx' jn jn' dN dN' T T' tk tk' kT kT' gb,
  jn <> jn' -> nth_error Ts idx = Some (gb + jn)%nat -> nth_error Ts idx' = Some (gb + jn')%nat ->
  nth_error dsi jn = Some dN -> nth_error dsi jn' = Some dN' -> tsf [T] dN -> tsf [T'] dN' ->
  forallb okA dsi = true -> forallb GirWasm.flat_col tk = true -> forallb GirWasm.flat_col tk' = true ->
  forall c tst ca c2 Gs1 G1 s1 h1 s3 hp3 ws v off off',
  List.length Gs1 = gb -> (T < gb)%nat -> (T' < gb)%nat ->
  nth_error Gs1 T = Some (YA (tab_ty tk), kT) -> nth_error Gs1 T' = Some (YA (tab_ty tk'), kT') ->
  cexp proved_lib_st db Gs1 [] (glets dsi (XTup (map XGlob Ts))) c = Some (YT tst, ca, c2) -> ext c2 cE ->
  minv proved_lib_st db M cE Gs1 [] G1 [] (List.length (c_locals c)) h1 s1 ->
  seq (step M (exec F M)) ca s1 [] = ONormal s3 (rev ws) ->
  rflat (mem_bytes (s_mem s3)) hp3 (YT tst) ws v ->
  nth_error (offsets 0 tst) idx = Some off -> nth_error (offsets 0 tst) idx' = Some off' ->
  Forall (fun t => exists te, t = YA te) tst ->
  iapart (rlo (lslice (s_locals s1) kT 2)) (rhi (msize (tab_ty tk)) (lslice (s_locals s1) kT 2))
    (rlo (lslice (s_locals s1) kT' 2)) (rhi (msize (tab_ty tk')) (lslice (s_locals s1) kT' 2)) ->
  fapart (msize (tab_ty tk)) (msize (tab_ty tk')) off off' (mem_bytes (s_mem s3)) ws.
Proof.
  intros db M F cE dsi Ts idx idx' jn jn' dN dN' T T' tk tk' kT kT' gb Njn ETs ETs' EdN EdN' PT PT' Gd Fl Fl'
    c tst ca c2 Gs1 G1 s1 h1 s3 hp3 ws v off off' LGs LT LT' ET ET' Comp Ext Inv Run Rv Eoff Eoff' TstA Before.
  subst gb.
  destruct (glets_run proved_lib_st proved_lib_st_ok _ (XTup (map XGlob Ts)) _ _ _ _ _ _ _ _ _ _ _ _ _ _ Gd (okA_globs Ts)
    Comp Ext Inv Run) as (Gsx & cdc & cx & cb & Gx & sx & hx & Ed & Eb & Rd & RD & InvF & Grx & Rb).
  destruct (sim_all_ok proved_lib_st proved_lib_st_ok db (XTup (map XGlob Ts)) (okA_globs Ts) _ _ _ _ _ _ Eb) as [Xb _].
  assert (Extx : ext cx cE) by (eapply ext_trans; eassumption).
  exact (heads_inner_pair db M F cE dsi Gs1 G1 c Gsx cdc cx s1 sx h1 hx Gx Gd Ed Extx Inv Rd RD InvF
    idx idx' jn jn' dN dN' T T' tk tk' kT kT' Ts cb c2 s3 hp3 ws v tst off off' Njn ETs ETs' EdN EdN' PT PT'
    LT LT' ET ET' Fl Fl' Eb Ext Rb Rv Eoff Eoff' TstA Before).
Qed.

Timeout 300 Print Assumptions heads_then_pair.
