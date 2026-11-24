(** * Views, records and projections on genw's skip path (#257, H2)

    The runs of the pieces genw's next tables are made of, as words: a
    carried table's view leaves its header's pointer and count
    ([view_run]). *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Order Expr Plan Gir GirGen
  WasmSub GirWasm GirWasmProof GirWasmFrag GirWasmMem GirWasmSim GirWasmSimAll GirWasmCons GirWasmFoot GirWasmWrites
  WasmPrims WasmBridge WasmRows WasmMerge WasmMergeV WasmSortCall WasmRowOrigin WasmOrigin WasmRowFoot WasmArrList
  WasmPrimToList WasmPrimNil WasmPrimMergeL WasmPrimMergeLL WasmPrimSortL WasmPrimArrPtr WasmRowsList WasmLib WasmLibStFoot
  GirWasmCarried GirWasmCarriedLoadClose GirWasmCarriedLoadX GirWasmCarriedStateOrigin GirWasmCarriedStateAlloc
  GirWasmPrimAll GirWasmFootSim GirWasmBirth GirWasmPipe GirWasmPipeT.
From OC Require GirWasmCarriedStep.
From OC Require Import GirWasmAlloc GirWasmCarriedLoadObl GirWasmCarriedSuffixTab.
Import GirWasm GirWasmProof.
Import ListNotations.
Local Open Scope N_scope.
Set Default Timeout 60.

Local Notation "'do' ' p <- a ; b" := (match a with Some p => b | None => None end)
  (at level 200, p pattern, a at level 100, b at level 200).

Lemma cexp_if_eq : forall L db Gs Rs e0 a b c, cexp L db Gs Rs (XIf e0 a b) c =
  (do '(tc, cc, c1) <- cexp L db Gs Rs e0 c;
   if gty_eqb tc YBot then Some (YBot, cc ++ [IUnreachable], c1) else
   do '(ta, ca, c2) <- cexp L db Gs Rs a c1;
   do '(tb, cb, c3) <- cexp L db Gs Rs b c2;
   do 't <- jc ta tb;
   let (k, c4) := fresh t c3 in
   if sub tc YB then
     Some (t, cc ++ [IIf None (ca ++ coerce ta t k ++ set_vars k (nflat t))
                              (cb ++ coerce tb t k ++ set_vars k (nflat t))] ++ get_vars k (nflat t), c4)
   else None).
Proof. reflexivity. Qed.

Lemma parr_nil_type : forall db Gs Rs c tb cb c3,
  cexp proved_lib_st db Gs Rs (XPrim PArr [XNil]) c = Some (tb, cb, c3) -> tb = YA YBot.
Proof.
  intros db Gs Rs c tb cb c3 H.
  rewrite cexp_prim_gen in H by (intros a0 b0 [E0 _]; discriminate E0).
  rewrite cexps_cons in H. cbn [cexp] in H. rewrite cexps_nil in H. cbn beta iota in H.
  unfold cprim, cprim0 in H. cbn [reads_tables andb existsb gty_eqb orb] in H. unfold lib_call in H.
  change (pl_inst proved_lib_st PArr [YL YBot]) with (proved_inst_st PArr [YL YBot]) in H.
  unfold proved_inst_st, proved_inst, st_inst in H. cbn [arr_list_ready inline_tree andb] in H.
  injection H as <- _ _. reflexivity.
Qed.

(** A carried table's view ([GirSkipW.view]): its header's pointer and count. *)
Theorem view_run : forall db Gs g te kg c t code c' M F cE G s hp sf ws,
  nth_error Gs g = Some (YRef te, kg) ->
  cexp proved_lib_st db Gs [] (XIf (XConst (GB true)) (XGlob g) (XPrim PArr [XNil])) c = Some (t, code, c') -> ext c' cE ->
  minv proved_lib_st db M cE Gs [] G [] (length (c_locals c)) hp s ->
  seq (step M (exec F M)) code s [] = ONormal sf (rev ws) ->
  t = YA te /\ s_mem sf = s_mem s /\ exists p, lslice (s_locals s) kg 1 = [V32 p] /\
    ws = [V32 (ld (mem_bytes (s_mem s)) (Z.to_N p) 4); V32 (ld (mem_bytes (s_mem s)) (Z.to_N p + 4) 4)].
Proof.
  intros db Gs g te kg c t code c' M F cE G s hp sf ws Eg Comp Ext Inv Run.
  rewrite cexp_if_eq in Comp.
  change (cexp proved_lib_st db Gs [] (XConst (GB true)) c) with (Some (YB, [IConst I32 1], c)) in Comp.
  change (gty_eqb YB YBot) with false in Comp. cbn iota beta in Comp.
  rewrite cl_cexp_glob, Eg in Comp. cbn iota beta in Comp.
  destruct (cexp proved_lib_st db Gs [] (XPrim PArr [XNil]) c) as [[[tb cb] c3]|] eqn:Eb; [| discriminate].
  cbn iota beta in Comp.
  rewrite (parr_nil_type _ _ _ _ _ _ _ Eb) in Comp.
  assert (Jb : join te YBot = Some te) by (destruct te; reflexivity).
  change (jc (YRef te) (YA YBot)) with (option_map YA (join te YBot)) in Comp.
  rewrite Jb in Comp. cbn [option_map] in Comp.
  change (sub YB YB) with true in Comp.
  unfold fresh in Comp. cbn iota beta zeta in Comp.
  injection Comp as <- <- <-.
  split; [reflexivity |].
  pose proof Inv as (Mod & Ty & Ar & _ & Env & _ & BG & _).
  destruct (menv_nth _ _ _ _ _ _ _ Env Eg) as (vg & Evg & Rg). unfold gloc in Rg. cbn [fst snd] in Rg.
  set (k := length (c_locals c3)).
  assert (Kg : (kg + nflat (YRef te) <= length (s_locals s))%nat).
  { unfold mbound in BG. rewrite Forall_forall in BG. pose proof (BG _ (nth_error_In _ _ Eg)) as B0. cbn [fst snd] in B0.
    pose proof (ext_length _ _ Ext) as Lc. cbn [c_locals] in Lc. rewrite length_app in Lc.
    assert (Lcc : (length (c_locals c) <= length (c_locals c3))%nat).
    { destruct (proj1 (sim_all_ok proved_lib_st proved_lib_st_ok db (XPrim PArr [XNil]) eq_refl _ _ _ _ _ _ Eb)) as [[x Ex] _].
      rewrite Ex, length_app. lia. }
    rewrite <- (length_map typeof (s_locals s)), Ty. lia. }
  set (Info := fun (sx : state) (stx : list val) => s_mem sx = s_mem s /\ exists p, lslice (s_locals s) kg 1 = [V32 p] /\
    stx = rev [V32 (ld (mem_bytes (s_mem s)) (Z.to_N p) 4); V32 (ld (mem_bytes (s_mem s)) (Z.to_N p + 4) 4)] ++ []).
  assert (W : wp M (exec F M) ([IConst I32 1] ++ [IIf None (get_vars kg (nflat (YRef te)) ++ coerce (YRef te) (YA te) k ++
      set_vars k (nflat (YA te))) (cb ++ coerce (YA YBot) (YA te) k ++ set_vars k (nflat (YA te)))] ++
      get_vars k (nflat (YA te))) s [] Info).
  { cbn [app]. apply wp_cons. cbn [step exec_basic].
    apply wp_if. change (wrap I32 1 =? 0)%Z with false.
    apply wp_get_vars; [exact Kg |].
    change (nflat (YRef te)) with 1%nat in Rg |- *.
    destruct (lslice (s_locals s) kg 1) as [|[p|p] [|]] eqn:Sl; destruct vg; cbn [rflat] in Rg; try contradiction.
    cbn [rev app].
    change [V32 p] with (rev [V32 p] ++ []).
    eapply (branch_words M F cE (YRef te) (YA YBot) (YA te) c3 s hp [V32 p] (GRef loc l) []);
      [cbn [jc]; rewrite Jb; reflexivity | exact Ext | exact Ty | exact Ar | cbn [rflat]; exact Rg |].
    intros ls' T' O'. cbn [cwords with_locals s_mem]. split; [reflexivity |]. exists p. split; [reflexivity |].
    reflexivity. }
  unfold Info in W.
  destruct (cl_wp_run _ _ _ _ _ _ _ _ W Run) as (Ms & p & Sl & Out).
  split; [exact Ms |]. exists p. split; [exact Sl |].
  rewrite app_nil_r in Out.
  apply (f_equal (@rev val)) in Out. rewrite !rev_involutive in Out. exact Out.
Qed.

Timeout 300 Print Assumptions view_run.
