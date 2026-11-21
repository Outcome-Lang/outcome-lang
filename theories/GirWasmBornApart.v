(** * Apart next tables in a recursive stratum (#257, H3)

    Two table fields of [GirGen.cg_rec]'s loop state stay apart: the
    first round's fields are apart (the tables before are apart, and a
    born field lies above every field before it), each round keeps that
    ([lets_round]'s bound on the fields before a birth), and a loop
    keeps any invariant its rounds and growth keep ([while_inv]). *)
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
  GirWasmRFootLoop GirWasmSkipWOuter GirWasmBornLoop GirWasmSkipWRec.
Import GirWasm GirWasmProof.
Import ListNotations.
Local Open Scope N_scope.
Set Default Timeout 60.

(** The loop with any invariant of its state that growth keeps and
    each round keeps. *)
Theorem while_inv : forall L, lib_ok alloc L ->
  forall db Gs Rs en g0 ec eb c c1 c2 c4 c5 c6 tn ts ta tc tb cn cc cb kn ks k0
    (P : (N -> byte) -> N -> list val -> gv -> Prop),
  kn = length (c_locals c2) -> ks = S kn ->
  sim L db Gs Rs en c tn cn c1 ->
  nth_error Gs g0 = Some (ts, k0) -> c2 = c1 ->
  ext c2 c4 -> c_locals c4 = c_locals c2 ++ [I64] ++ flat ta ->
  sim L db Gs ((ta, ks) :: Rs) ec c4 tc cc c5 -> sim L db Gs ((ta, ks) :: Rs) eb c5 tb cb c6 ->
  simR L db Gs ((ta, ks) :: Rs) eb c5 tb cb c6 ->
  sub tn YI = true -> sub ts ta = true -> sub tb ta = true -> sub tc YB = true ->
  (forall m m' hp hp' ws v, rflat m hp ta ws v -> mono m m' hp hp' -> P m hp ws v -> P m' hp' ws v) ->
  (forall M F cE G rho s1 hp1 acc s2 wb hp2 vb, ext c6 cE ->
     minv L db M cE Gs ((ta, ks) :: Rs) G (acc :: rho) (length (c_locals c5)) hp1 s1 ->
     seq (step M (exec F M)) cb s1 [] = ONormal s2 (rev wb) ->
     arena (s_globals s2) (s_mem s2) hp2 -> geval G (acc :: rho) eb = Some vb ->
     rflat (mem_bytes (s_mem s2)) hp2 tb wb vb ->
     P (mem_bytes (s_mem s1)) hp1 (lslice (s_locals s1) ks (nflat ta)) acc ->
     P (mem_bytes (s_mem s2)) hp2 wb vb) ->
  forall M F G rho s st hp cE, ext c6 cE -> minv L db M cE Gs Rs G rho (length (c_locals c)) hp s ->
  (forall v0, nth_error G g0 = Some v0 -> P (mem_bytes (s_mem s)) hp (lslice (s_locals s) k0 (nflat ts)) v0) ->
  wp M (exec F M)
    (cn ++ [ILocalSet kn] ++ get_vars k0 (nflat ts) ++ set_vars ks (nflat ta) ++
     [IBlock None [ILoop None (
        [ILocalGet kn; IConst I64 0; IRel I64 RLeS; IIf None [IUnreachable] []] ++
        cc ++ [IEqz I32; IBrIf 1] ++
        cb ++ set_vars ks (nflat ta) ++
        [ILocalGet kn; IConst I64 1; IBin I64 BSub; ILocalSet kn; IBr 0])]] ++
     get_vars ks (nflat ta)) s st
    (fun sf stf => exists hpf v ws, stf = rev ws ++ st /\ grown (length (c_locals c)) hp s hpf sf /\
       geval G rho (XWhile en (XGlob g0) ec eb) = Some v /\ rflat (mem_bytes (s_mem sf)) hpf ta ws v /\
       P (mem_bytes (s_mem sf)) hpf ws v).
Proof.
  intros L Lib db Gs Rs en g0 ec eb c c1 c2 c4 c5 c6 tn ts ta tc tb cn cc cb kn ks k0 P Ekn Eks
    Sn Eg0 Ec12 X24 L4 Sc Sb SbR Su1 Su2 Su3 Su4 PMono HB.
  subst c2.
  pose proof (proj1 Sn) as X1. pose proof (proj1 Sc) as X5. pose proof (proj1 Sb) as X6.
  intros M F G rho s st hp cE He Hi PInit.
  assert (He5 : ext c5 cE) by (eapply ext_trans; [exact X6 | exact He]).
  assert (He4 : ext c4 cE) by (eapply ext_trans; [exact X5 | exact He5]).
  assert (He1 : ext c1 cE) by (eapply ext_trans; [exact X24 | exact He4]).
  assert (L01 : (length (c_locals c) <= length (c_locals c1))%nat) by (apply ext_length, X1).
  assert (L45 : (length (c_locals c4) <= length (c_locals c5))%nat) by (apply ext_length, X5).
  assert (L4' : length (c_locals c4) = (ks + nflat ta)%nat) by (rewrite L4, !length_app; unfold nflat; cbn; lia).
  set (n0 := length (c_locals c)) in *.
  assert (Tkn : forall ls, map typeof ls = c_locals cE -> exists w, nth_error ls kn = Some w /\ typeof w = I64).
  { intros ls T. apply (loc_at ls c4 cE kn I64 T He4). rewrite L4, Ekn, nth_error_app2, Nat.sub_diag by lia. reflexivity. }
  assert (Lks : c_locals c4 = (c_locals c1 ++ [I64]) ++ flat ta ++ []) by (rewrite L4, app_nil_r, <- app_assoc; reflexivity).
  assert (Eks' : ks = length (c_locals c1 ++ [I64])) by (rewrite length_app; cbn; lia).
  pose proof Hi as (Mod0 & Ty0 & Ar0 & Dat0 & Env0 & EnvR0 & BG0 & BR0).
  (* the start's record and its field *)
  destruct (menv_nth _ _ _ _ _ _ _ Env0 Eg0) as (v0 & Ev0 & R0). unfold gloc in R0. cbn [fst snd] in R0.
  set (ws0 := lslice (s_locals s) k0 (nflat ts)) in *.
  assert (Kg0 : (k0 + nflat ts <= n0)%nat).
  { unfold mbound in BG0. rewrite Forall_forall in BG0. exact (BG0 _ (nth_error_In _ _ Eg0)). }
  (* the bound *)
  apply wp_app. apply (sim_run0 _ _ _ _ _ _ _ _ _ M F G rho s st hp cE _ Sn He1 Hi).
  intros s1 hp1 vn wsn T1 Gr1 En R1.
  apply (rflat_sub _ _ _ _ _ _ Su1) in R1. apply rflat_YI in R1 as [Kb [-> [-> HK]]]. cbn [rev app].
  destruct (Tkn _ T1) as [w1 [Ew1 Tw1]].
  apply (wp_lset' M _ kn _ s1 st _ (V64 (wrap I64 Kb)) w1 Ew1 ltac:(rewrite Tw1; reflexivity)).
  assert (T1' : map typeof (s_locals (setl s1 kn (V64 (wrap I64 Kb)))) = c_locals cE)
    by (apply (typeof_setl' _ _ _ w1); [exact Ew1 | rewrite Tw1; reflexivity | exact T1]).
  assert (Gr1' : grown n0 hp s hp1 (setl s1 kn (V64 (wrap I64 Kb)))) by (eapply grown_then_setl; [exact Gr1 | lia | exact Ew1]).
  assert (K1 : lv (setl s1 kn (V64 (wrap I64 Kb))) kn (V64 (wrap I64 Kb))) by (eapply lv_setl_same; exact Ew1).
  pose proof (minv_after _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hi L01 T1' Gr1') as Hi1.
  (* the initial state: global [g0] *)
  set (s2 := setl s1 kn (V64 (wrap I64 Kb))) in *.
  assert (Sl2 : lslice (s_locals s2) k0 (nflat ts) = ws0).
  { unfold ws0. apply (lslice_frame n0); [exact (proj1 Gr1') | exact Kg0]. }
  apply wp_get_vars; [rewrite <- (length_map typeof (s_locals s2)), T1'; pose proof (ext_length _ _ He1); lia |].
  rewrite Sl2.
  assert (R2 : rflat (mem_bytes (s_mem s2)) hp1 ta ws0 v0).
  { apply (rflat_sub _ _ _ _ _ _ Su2). eapply rflat_mono; [exact (proj2 (proj2 (proj2 Gr1'))) | exact R0]. }
  apply wp_app. rewrite Eks'.
  apply (wp_store_acc' M _ c4 cE _ ta [] ws0 v0 s2 st hp1 _ T1' He4 Lks R2).
  rewrite <- Eks'. intros ls3 T3 O3 G3 S3. cbv beta.
  rewrite (app_assoc cb).
  change (IBlock None [ILoop None ?b0]) with (loop b0).
  set (N := Z.to_nat Kb).
  pose proof Dat0 as [DB _].
  (* the environment before the loop, against a region above its start *)
  assert (EnvAt : forall a b sx hx, hp <= a -> frame n0 (s_locals s) (s_locals sx) ->
    mono (mem_bytes (s_mem s)) (mem_bytes (s_mem sx)) hp hx ->
    fenvR a b (mem_bytes (s_mem sx)) hx (s_locals sx) Gs G /\ fenvR a b (mem_bytes (s_mem sx)) hx (s_locals sx) Rs rho).
  { intros a b sx hx La Fx Mx. split.
    - eapply fenvR_after; [exact (fenvR_below a b _ hp _ _ _ La Env0) | exact BG0 | exact Fx | exact Mx].
    - eapply fenvR_after; [exact (fenvR_below a b _ hp _ _ _ La EnvR0) | exact BR0 | exact Fx | exact Mx]. }
  apply (wp_while_loop M kn Kb cc (cb ++ set_vars ks (nflat ta))
           (fun j s' => exists acc hp', while_go G rho ec eb (N - j) acc = while_go G rho ec eb N v0 /\
              map typeof (s_locals s') = c_locals cE /\ grown n0 hp s hp' s' /\
              gloc (mem_bytes (s_mem s')) hp' (s_locals s') ta ks acc /\
              P (mem_bytes (s_mem s')) hp' (lslice (s_locals s') ks (nflat ta)) acc)
           (fun j s' => exists acc hp', while_go G rho ec eb (N - j) acc = while_go G rho ec eb N v0 /\
              geval G (acc :: rho) ec = Some (GB false) /\
              map typeof (s_locals s') = c_locals cE /\ grown n0 hp s hp' s' /\
              gloc (mem_bytes (s_mem s')) hp' (s_locals s') ta ks acc /\
              P (mem_bytes (s_mem s')) hp' (lslice (s_locals s') ks (nflat ta)) acc)
           F (with_locals s2 ls3) st (get_vars ks (nflat ta)) _ HK).
  - (* one round *)
    intros F' j s' Hj [acc [hp' [Ew [Ts [Grs [Gls Lp]]]]]] Hk'.
    assert (Hb0 : minv L db M cE Gs Rs G rho n0 hp' s') by (eapply minv_after; [exact Hi | lia | exact Ts | exact Grs]).
    assert (Hic : minv L db M cE Gs ((ta, ks) :: Rs) G (acc :: rho) (length (c_locals c4)) hp' s')
      by (apply (minv_cons _ _ _ _ _ _ _ _ n0); [exact Hb0 | exact Gls | lia | lia]).
    eapply wp_mono; [| apply (proj2 Sc M F' G (acc :: rho) s' [] hp' cE He5 Hic)].
    intros s1c st1 [T1c [hp1c [Gr1c [vc [wsc [Evc [-> Rc]]]]]]].
    apply (rflat_sub _ _ _ _ _ _ Su4) in Rc. apply rflat_YB in Rc as [bc [-> ->]].
    assert (Kc : lv s1c kn (V64 (wrap I64 (Kb - Z.of_nat j)))) by (eapply lv_frame; [exact (proj1 Gr1c) | lia | exact Hk']).
    exists bc. split; [reflexivity |]. split; [exact Kc |].
    (* the state after the condition *)
    assert (Sl1c : lslice (s_locals s1c) ks (nflat ta) = lslice (s_locals s') ks (nflat ta))
      by (apply (lslice_frame (length (c_locals c4))); [exact (proj1 Gr1c) | lia]).
    assert (Gl1c : gloc (mem_bytes (s_mem s1c)) hp1c (s_locals s1c) ta ks acc)
      by (eapply gloc_after; [exact Gls | exact (proj1 Gr1c) | lia | exact (proj2 (proj2 (proj2 Gr1c)))]).
    assert (Lp1c : P (mem_bytes (s_mem s1c)) hp1c (lslice (s_locals s1c) ks (nflat ta)) acc).
    { rewrite Sl1c. eapply PMono; [exact Gls | exact (proj2 (proj2 (proj2 Gr1c))) | exact Lp]. }
    destruct bc.
    + assert (Hib : minv L db M cE Gs ((ta, ks) :: Rs) G (acc :: rho) (length (c_locals c5)) hp1c s1c)
        by (eapply minv_after; [exact Hic | exact L45 | exact T1c | exact Gr1c]).
      apply wp_app. eapply wp_mono; [| apply GirWasmCarriedStep.wp_record_run; apply (proj2 Sb M F' G (acc :: rho) s1c [] hp1c cE He Hib)].
      intros s2b st2 [Rn2 [T2b [hp2b [Gr2b [vb [wsb [Evb [-> Rb]]]]]]]].
      rewrite app_nil_r in Rn2.
      assert (Grb : grown n0 hp s hp2b s2b)
        by (apply (grown_trans n0 (length (c_locals c5)) _ _ _ _ _ _ ltac:(lia)
                 (grown_trans n0 (length (c_locals c4)) _ _ _ _ _ _ ltac:(lia) Grs Gr1c) Gr2b)).
      (* the round's record: the field kept or born *)
      assert (Lpb : P (mem_bytes (s_mem s2b)) hp2b wsb vb)
        by exact (HB M F' cE G rho s1c hp1c acc s2b wsb hp2b vb He Hib Rn2 (proj1 (proj2 (proj2 Gr2b))) Evb Rb Lp1c).
      apply (rflat_sub _ _ _ _ _ _ Su3) in Rb.
      rewrite Eks'. apply (wp_store_acc' M _ c4 cE _ ta [] wsb vb s2b [] hp2b _ T2b He4 Lks Rb).
      rewrite <- Eks'. intros ls4 T4 O4 G4 S4. cbv beta.
      assert (K4 : lv (with_locals s2b ls4) kn (V64 (wrap I64 (Kb - Z.of_nat j)))).
      { unfold lv. cbn [s_locals with_locals]. rewrite O4 by lia. eapply lv_frame; [exact (proj1 Gr2b) | lia | exact Kc]. }
      split; [exact K4 |].
      exists vb, hp2b. split.
      { rewrite <- Ew. replace (N - j)%nat with (S (N - S j)) by lia. cbn [while_go]. rewrite Evc, Evb. reflexivity. }
      split; [apply (typeof_setl' _ _ _ _ _ K4); [reflexivity | cbn [s_locals with_locals]; rewrite T4; exact T2b] |].
      assert (Sset : lslice (s_locals (setl (with_locals s2b ls4) kn (V64 (wrap I64 (Kb - Z.of_nat (S j)))))) ks (nflat ta) = wsb).
      { rewrite <- S4. unfold setl. cbn [s_locals with_locals]. apply lslice_ext. intros i0 Hi0.
        apply nth_error_lset1_other; [eapply (lv_length (with_locals s2b ls4)); exact K4 | lia]. }
      split.
      * eapply grown_then_setl; [| lia | exact K4].
        apply grown_then_locals; [exact Grb | intros i0 Hi0; apply O4; lia].
      * split.
        -- apply (gloc_frame _ _ ls4); [exact G4 |]. intros i0 Hi0. unfold setl. cbn [s_locals with_locals].
           apply nth_error_lset1_other; [eapply (lv_length (with_locals s2b ls4)); exact K4 | lia].
        -- rewrite Sset. cbn [s_mem setl with_locals]. exact Lpb.
    + exists acc, hp1c. split; [exact Ew |]. split; [exact Evc |]. split; [exact T1c |].
      split; [exact (grown_trans n0 (length (c_locals c4)) _ _ _ _ _ _ ltac:(lia) Grs Gr1c) |].
      split; [exact Gl1c | exact Lp1c].
  - (* before the first round *)
    exists v0, hp1. split; [rewrite Nat.sub_0_r; reflexivity |].
    split; [cbn [s_locals with_locals]; rewrite T3; exact T1' |].
    split; [apply grown_then_locals; [exact Gr1' | intros i0 Hi0; apply O3; lia] |].
    split; [exact G3 |].
    cbn [s_locals s_mem with_locals]. rewrite S3.
    eapply PMono; [exact (rflat_sub _ _ _ _ _ _ Su2 R0) | exact (proj2 (proj2 (proj2 Gr1'))) | exact (PInit v0 Ev0)].
  - unfold lv. cbn [s_locals with_locals]. rewrite O3 by lia. exact K1.
  - (* the condition false at round [j] *)
    intros j sf Hj [acc [hpf [Ew [Ec [Tf [Grf [Gf Lpf]]]]]]].
    rewrite <- (app_nil_r (get_vars ks (nflat ta))). apply wp_get_vars.
    { rewrite <- (length_map typeof (s_locals sf)), Tf. pose proof (ext_length _ _ He4). lia. }
    apply wp_nil. exists hpf, acc, (lslice (s_locals sf) ks (nflat ta)).
    split; [reflexivity |]. split; [exact Grf |].
    split.
    { rewrite geval_while, En. change (geval G rho (XGlob g0)) with (nth_error G g0). rewrite Ev0. fold N. rewrite <- Ew. replace (N - j)%nat with (S (N - S j)) by lia.
      cbn [while_go]. rewrite Ec. reflexivity. }
    split; [exact Gf | exact Lpf].
Qed.

Timeout 300 Print Assumptions while_inv.

(** ** Apart regions *)

(** [[a, b)] and [[c, d)] share no address. *)
Definition iapart (a b c d : N) : Prop := b <= a \/ d <= c \/ b <= c \/ d <= a.

Lemma iapart_outs : forall a b c d, iapart a b c d -> outs a b c (d - c).
Proof. intros a b c d H x Hx1 Hx2. unfold iapart in H. lia. Qed.

Lemma iapart_sym : forall a b c d, iapart a b c d -> iapart c d a b.
Proof. intros a b c d H. unfold iapart in *. lia. Qed.

(** Two array fields of a record apart: at offsets [off] and [off'],
    rows of [sz] and [sz'] bytes. *)
Definition fapart (sz sz' off off' : N) (m : N -> byte) (ws : list val) : Prop :=
  iapart (rlo (fwords m ws off)) (rhi sz (fwords m ws off)) (rlo (fwords m ws off')) (rhi sz' (fwords m ws off')).

Lemma fapart_mono : forall sz sz' off off' m m' lim lim' tsa i i' te te' ws v,
  nth_error tsa i = Some (YA te) -> nth_error (offsets 0 tsa) i = Some off ->
  nth_error tsa i' = Some (YA te') -> nth_error (offsets 0 tsa) i' = Some off' ->
  rflat m lim (YT tsa) ws v -> mono m m' lim lim' -> fapart sz sz' off off' m ws -> fapart sz sz' off off' m' ws.
Proof.
  intros sz sz' off off' m m' lim lim' tsa i i' te te' ws v Ei Eo Ei' Eo' R Mo H. unfold fapart in *.
  rewrite (fwords_mono _ _ _ _ _ _ _ _ _ _ Ei Eo R Mo), (fwords_mono _ _ _ _ _ _ _ _ _ _ Ei' Eo' R Mo). exact H.
Qed.

(** An array field of a record ends below the record's limit. *)
Lemma rec_field_rhi : forall m lim ts ws v i te off, rflat m lim (YT ts) ws v ->
  nth_error ts i = Some (YA te) -> nth_error (offsets 0 ts) i = Some off -> rhi (msize te) (fwords m ws off) <= lim.
Proof.
  intros m lim ts ws v i te off R Ei Eo. destruct (rflat_rec _ _ _ _ _ R) as (p & l & -> & _ & _ & Fl).
  destruct (flds_nth _ _ _ _ _ _ _ _ Fl Ei Eo) as (x & _ & Rx).
  destruct x; cbn [rmem] in Rx; try contradiction; destruct Rx as [_ ((Cy & _) & Ib & _)]; unfold inb in Ib;
    cbn [fwords rhi]; unfold ldN in Ib; rewrite Cy; replace (Z.to_N (Z.of_nat (length l0))) with (N.of_nat (length l0)) by lia; exact Ib.
Qed.

(** An array global ends below the top. *)
Lemma glob_arr_rhi : forall L db M cE Gs Rs G rho n hp s g te kg,
  minv L db M cE Gs Rs G rho n hp s -> nth_error Gs g = Some (YA te, kg) ->
  rhi (msize te) (lslice (s_locals s) kg 2) <= hp.
Proof.
  intros L db M cE Gs Rs G rho n hp s g te kg Inv Eg.
  pose proof Inv as (_ & _ & _ & _ & Env & _).
  destruct (menv_nth _ _ _ _ _ _ _ Env Eg) as (v & _ & R). unfold gloc in R. cbn [fst snd] in R.
  change (nflat (YA te)) with 2%nat in R.
  destruct (rflat_YA _ _ _ _ _ R) as (p & c & l & Ew & _ & _ & (Cy & _) & Ib & _).
  rewrite Ew. cbn [rhi]. unfold inb in Ib. rewrite Cy.
  replace (Z.to_N (Z.of_nat (length l))) with (N.of_nat (length l)) by lia. exact Ib.
Qed.

(** [while_birth_c] for any invariant. *)
Theorem while_inv_c : forall L, lib_ok alloc L -> lib_okR alloc L ->
  forall db Gs Rs en g0 ec eb c ta code c' (P : (N -> byte) -> N -> list val -> gv -> Prop),
  okA en = true -> okA ec = true -> okA eb = true ->
  cexp L db Gs Rs (XWhile en (XGlob g0) ec eb) c = Some (ta, code, c') ->
  (forall m m' hp hp' ws v, rflat m hp ta ws v -> mono m m' hp hp' -> P m hp ws v -> P m' hp' ws v) ->
  (forall c5 tb cb c6 ks, cexp L db Gs ((ta, ks) :: Rs) eb c5 = Some (tb, cb, c6) -> sub tb ta = true ->
     forall M F cE G rho s1 hp1 acc s2 wb hp2 vb, ext c6 cE ->
     minv L db M cE Gs ((ta, ks) :: Rs) G (acc :: rho) (length (c_locals c5)) hp1 s1 ->
     seq (step M (exec F M)) cb s1 [] = ONormal s2 (rev wb) ->
     arena (s_globals s2) (s_mem s2) hp2 -> geval G (acc :: rho) eb = Some vb ->
     rflat (mem_bytes (s_mem s2)) hp2 tb wb vb ->
     P (mem_bytes (s_mem s1)) hp1 (lslice (s_locals s1) ks (nflat ta)) acc ->
     P (mem_bytes (s_mem s2)) hp2 wb vb) ->
  forall M F G rho s st hp cE sf stf, ext c' cE -> minv L db M cE Gs Rs G rho (length (c_locals c)) hp s ->
  (forall t0 k0 v0, nth_error Gs g0 = Some (t0, k0) -> nth_error G g0 = Some v0 ->
     P (mem_bytes (s_mem s)) hp (lslice (s_locals s) k0 (nflat t0)) v0) ->
  seq (step M (exec F M)) code s st = ONormal sf stf ->
  exists hpf v ws, stf = rev ws ++ st /\ grown (length (c_locals c)) hp s hpf sf /\
    geval G rho (XWhile en (XGlob g0) ec eb) = Some v /\ rflat (mem_bytes (s_mem sf)) hpf ta ws v /\
    P (mem_bytes (s_mem sf)) hpf ws v.
Proof.
  intros L Lib LibR db Gs Rs en g0 ec eb c ta code c' P Gn Gc Gb Hc PMono HB
    M F G rho s st hp cE sf stf Ext Inv PInit Run.
  cbn [cexp] in Hc.
  destruct (cexp L db Gs Rs en c) as [[[tn cn] c1]|] eqn:E1; [| discriminate].
  destruct (nth_error Gs g0) as [[ts k0]|] eqn:Eg0; [| discriminate]. cbn [obind] in Hc.
  unfold memo_body, fresh, fresh_vt in Hc. cbn [fst snd] in Hc.
  match type of Hc with context [acc_fix ?n ?f ?x] => destruct (acc_fix n f x) as [ta'|] eqn:Ea; [| discriminate] end.
  cbv beta iota zeta in Hc.
  match type of Hc with context [cexp L db Gs ?R ec ?cc] =>
    destruct (cexp L db Gs R ec cc) as [[[tc cc0] c5]|] eqn:Ec; [| discriminate] end.
  match type of Hc with context [cexp L db Gs ?R eb ?cc] =>
    destruct (cexp L db Gs R eb cc) as [[[tb cb] c6]|] eqn:Eb; [| discriminate] end.
  cbv beta iota zeta in Hc.
  destruct (sub tn YI && sub ts ta' && sub tb ta' && sub tc YB) eqn:Hs; [| discriminate].
  apply andb_true_iff in Hs as [Hs S4]. apply andb_true_iff in Hs as [Hs S3]. apply andb_true_iff in Hs as [S1 S2].
  injection Hc as Eta' <- <-. subst ta'.
  pose proof (while_inv L Lib db Gs Rs en g0 ec eb c c1 c1
    (mk_cst ((c_locals c1 ++ [I64]) ++ flat ta) (c_data c1) (c_insts c1)) c5 c6 tn ts ta tc tb cn cc0 cb
    (length (c_locals c1)) (length (c_locals c1 ++ [I64])) k0 P
    eq_refl ltac:(rewrite length_app; cbn; lia)
    (sim_all_ok L Lib db en Gn _ _ _ _ _ _ E1) Eg0 eq_refl
    ltac:(split; [exists ([I64] ++ flat ta); cbn; rewrite <- app_assoc; reflexivity |
                  split; exists []; cbn; rewrite app_nil_r; reflexivity])
    ltac:(cbn; rewrite <- app_assoc; reflexivity)
    (sim_all_ok L Lib db ec Gc _ _ _ _ _ _ Ec) (sim_all_ok L Lib db eb Gb _ _ _ _ _ _ Eb)
    (proj2 (sime_r_all L db eb Lib LibR Gb) _ _ _ _ _ _ Eb)
    S1 S2 S3 S4 PMono
    ltac:(intros M0 F0 cE0 G0 rho0 s1 hp1 acc s2 wb hp2 vb; apply (HB _ _ _ _ _ Eb S3))
    M F G rho s st hp cE Ext Inv (fun v0 E => PInit ts k0 v0 eq_refl E)) as W.
  destruct (cl_wp_run _ _ _ _ _ _ _ _ W Run) as (hpf & v & ws & St & Gr & Ev & Rv & Lp).
  exists hpf, v, ws. auto 8.
Qed.

(** ** A round: two table fields apart *)

(** A round's tuple ([GirGen.round_tup] under news' lets): fields [S j]
    and [S j'] are apart when the tables before them are. *)
Theorem round_pair : forall ds k tss tabs j j' T T' ts_j ts_j' a a' kT kT' db Gs Rs c t code c' M F cE G rho s st hp
    sf stf tst off off',
  (j < j')%nat -> List.length tabs = k -> List.length tss = k ->
  nth_error tabs j = Some T -> nth_error tabs j' = Some T' -> nth_error tss j = Some ts_j -> nth_error tss j' = Some ts_j' ->
  nth_error Gs T = Some (YA (YT a), kT) -> nth_error Gs T' = Some (YA (YT a'), kT') ->
  forallb WasmRows.flat_col a = true -> forallb WasmRows.flat_col a' = true ->
  okA (lets ds (round_tup k tss tabs)) = true ->
  cexp proved_lib_st db Gs Rs (lets ds (round_tup k tss tabs)) c = Some (t, code, c') -> ext c' cE ->
  minv proved_lib_st db M cE Gs Rs G rho (length (c_locals c)) hp s ->
  seq (step M (exec F M)) code s st = ONormal sf stf ->
  t = YT tst -> nth_error (offsets 0 tst) (S j) = Some off -> nth_error (offsets 0 tst) (S j') = Some off' ->
  forall hpf ws v, arena (s_globals sf) (s_mem sf) hpf -> stf = rev ws ++ st ->
  geval G rho (lets ds (round_tup k tss tabs)) = Some v -> rflat (mem_bytes (s_mem sf)) hpf t ws v ->
  iapart (rlo (lslice (s_locals s) kT 2)) (rhi (msize (YT a)) (lslice (s_locals s) kT 2))
    (rlo (lslice (s_locals s) kT' 2)) (rhi (msize (YT a')) (lslice (s_locals s) kT' 2)) ->
  fapart (msize (YT a)) (msize (YT a')) off off' (mem_bytes (s_mem sf)) ws.
Proof.
  intros ds k tss tabs j j' T T' ts_j ts_j' a a' kT kT' db Gs Rs c t code c' M F cE G rho s st hp sf stf tst off off'
    Ljj Ltabs Ltss Et Et' Es Es' ET ET' Fl Fl' Gd Comp Ext Inv Run Ett Eo Eo' hpf ws v Arf Stf Ev Rv Before.
  subst t.
  destruct (lets_okA_inv _ _ Gd) as [Gnews Gtup].
  destruct (lets_type _ _ _ _ _ _ _ _ _ _ Comp) as (Rs' & c4 & cb4 & Et4).
  pose proof (round_tup_types _ _ _ _ _ _ _ _ _ _ Et4) as Ty.
  pose proof (rflat_nobot_fields _ _ _ _ _ Rv) as Nb.
  assert (TyA : Forall ybya tst).
  { rewrite Forall_forall in Ty, Nb |- *. intros t Ht. exact (ybb_ybya t (Ty t Ht) (Nb t Ht)). }
  assert (Fb : Forall (fun t => fb_indep t = true) tst).
  { eapply Forall_impl; [| exact TyA]. intros t H. exact (ybya_fb t H). }
  assert (Etj : nth_error tst (S j) = Some (YA (YT a))).
  { destruct (round_comp_type _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ltabs Ltss Et Es ET Fl Et4) as [Eb | Eb]; [| exact Eb].
    rewrite Forall_forall in Nb. exfalso. exact (Nb YBot (nth_error_In _ _ Eb) eq_refl). }
  (* field [j] *)
  destruct (round_tup_split k tss tabs j T ts_j Ltabs Ltss Et Es) as (es1 & es2 & Esplit & Les1).
  assert (Ges : forallb okA (es1 ++ es2) = true).
  { rewrite Esplit in Gtup. cbn [okA] in Gtup. rewrite forallb_app in Gtup |- *.
    apply andb_true_iff in Gtup as [G1 G2]. cbn [forallb] in G2. apply andb_true_iff in G2 as [_ G2].
    rewrite G1, G2. reflexivity. }
  assert (Comp1 := Comp). rewrite Esplit in Comp1. assert (Ev1 := Ev). rewrite Esplit in Ev1.
  destruct (lets_round ds es1 ts_j T (k - S j) es2 db Gs Rs c (YT tst) code c' M F cE G rho s st hp sf stf a kT tst off
    Gnews Ges ET Fl Comp1 Ext Inv Run eq_refl Fb ltac:(rewrite Les1; exact Eo) hpf ws v Arf Stf Ev1) as [K1 | [B1 _]].
  (* field [j'] *)
  - destruct (round_tup_split k tss tabs j' T' ts_j' Ltabs Ltss Et' Es') as (es1' & es2' & Esplit' & Les1').
    assert (Ges' : forallb okA (es1' ++ es2') = true).
    { rewrite Esplit' in Gtup. cbn [okA] in Gtup. rewrite forallb_app in Gtup |- *.
      apply andb_true_iff in Gtup as [G1 G2]. cbn [forallb] in G2. apply andb_true_iff in G2 as [_ G2].
      rewrite G1, G2. reflexivity. }
    assert (Comp2 := Comp). rewrite Esplit' in Comp2. assert (Ev2 := Ev). rewrite Esplit' in Ev2.
    destruct (lets_round ds es1' ts_j' T' (k - S j') es2' db Gs Rs c (YT tst) code c' M F cE G rho s st hp sf stf a' kT'
      tst off' Gnews Ges' ET' Fl' Comp2 Ext Inv Run eq_refl Fb ltac:(rewrite Les1'; exact Eo') hpf ws v Arf Stf Ev2)
      as [K2 | [B2 P2]].
    + unfold fapart. rewrite K1, K2. exact Before.
    + unfold fapart. right; right; left.
      exact (P2 (S j) (YT a) off ltac:(lia) Etj Eo).
  - destruct (round_tup_split k tss tabs j' T' ts_j' Ltabs Ltss Et' Es') as (es1' & es2' & Esplit' & Les1').
    assert (Ges' : forallb okA (es1' ++ es2') = true).
    { rewrite Esplit' in Gtup. cbn [okA] in Gtup. rewrite forallb_app in Gtup |- *.
      apply andb_true_iff in Gtup as [G1 G2]. cbn [forallb] in G2. apply andb_true_iff in G2 as [_ G2].
      rewrite G1, G2. reflexivity. }
    assert (Comp2 := Comp). rewrite Esplit' in Comp2. assert (Ev2 := Ev). rewrite Esplit' in Ev2.
    destruct (lets_round ds es1' ts_j' T' (k - S j') es2' db Gs Rs c (YT tst) code c' M F cE G rho s st hp sf stf a' kT'
      tst off' Gnews Ges' ET' Fl' Comp2 Ext Inv Run eq_refl Fb ltac:(rewrite Les1'; exact Eo') hpf ws v Arf Stf Ev2)
      as [K2 | [B2 P2]].
    + (* born, against a table before: that one ends below the round's start *)
      unfold fapart. rewrite K2. right; right; right.
      pose proof (glob_arr_rhi _ _ _ _ _ _ _ _ _ _ _ _ _ _ Inv ET') as Hb.
      destruct B1 as (Lo & _). lia.
    + unfold fapart. right; right; left.
      exact (P2 (S j) (YT a) off ltac:(lia) Etj Eo).
Qed.

Timeout 300 Print Assumptions round_pair.

(** ** The loop's rounds keep two table fields apart *)

Theorem rec_body_pair : forall k tss news j j' ts_j ts_j' a a' db Gs Rs0 ta ks c tb cb c' M F cE G acc rho s1 hp1 s2 wb
    hp2 vb tsa off off',
  (j < j')%nat -> (j' < k)%nat -> List.length tss = k -> nth_error tss j = Some ts_j -> nth_error tss j' = Some ts_j' ->
  forallb WasmRows.flat_col a = true -> forallb WasmRows.flat_col a' = true ->
  ta = YT tsa -> nth_error tsa (S j) = Some (YA (YT a)) -> nth_error (offsets 0 tsa) (S j) = Some off ->
  nth_error tsa (S j') = Some (YA (YT a')) -> nth_error (offsets 0 tsa) (S j') = Some off' ->
  sub tb ta = true ->
  okA (xglets (k + k) (k + k) (lets news (round_tup k tss (List.seq (List.length Gs) k)))) = true ->
  cexp proved_lib_st db Gs ((ta, ks) :: Rs0)
    (xglets (k + k) (k + k) (lets news (round_tup k tss (List.seq (List.length Gs) k)))) c = Some (tb, cb, c') ->
  ext c' cE ->
  minv proved_lib_st db M cE Gs ((ta, ks) :: Rs0) G (acc :: rho) (length (c_locals c)) hp1 s1 ->
  seq (step M (exec F M)) cb s1 [] = ONormal s2 (rev wb) ->
  arena (s_globals s2) (s_mem s2) hp2 ->
  geval G (acc :: rho) (xglets (k + k) (k + k) (lets news (round_tup k tss (List.seq (List.length Gs) k)))) = Some vb ->
  rflat (mem_bytes (s_mem s2)) hp2 tb wb vb ->
  fapart (msize (YT a)) (msize (YT a')) off off' (mem_bytes (s_mem s1)) (lslice (s_locals s1) ks (nflat ta)) ->
  fapart (msize (YT a)) (msize (YT a')) off off' (mem_bytes (s_mem s2)) wb.
Proof.
  intros k tss news j j' ts_j ts_j' a a' db Gs Rs0 ta ks c tb cb c' M F cE G acc rho s1 hp1 s2 wb hp2 vb tsa off off'
    Ljj Lk Ltss Etj Etj' Fl Fl' Eta Etsa Eoff Etsa' Eoff' Sub Gb Comp Ext Inv Run Ar2 Ev Rv Old.
  subst ta.
  pose proof (xglets_okA_inv _ _ _ Gb) as Gl.
  destruct (xglets_run (k + k) (k + k) _ db Gs ((YT tsa, ks) :: Rs0) c tb cb c' M F cE G (acc :: rho) s1 [] hp1 s2
    (rev wb) tsa ks ltac:(lia) Gl eq_refl Comp Ext Inv Run)
    as (Gs' & c2 & cbb & G' & sb & hb & Eb & Invb & Grb & Lc & Rb & LGs' & [more Emore] & Evb & Flds).
  destruct (Flds j (YT a) off ltac:(lia) ltac:(replace (k + k - (k + k) + 1 + j)%nat with (S j) by lia; exact Etsa)
    ltac:(replace (k + k - (k + k) + 1 + j)%nat with (S j) by lia; exact Eoff)) as (km & Ekm & Skm).
  destruct (Flds j' (YT a') off' ltac:(lia) ltac:(replace (k + k - (k + k) + 1 + j')%nat with (S j') by lia; exact Etsa')
    ltac:(replace (k + k - (k + k) + 1 + j')%nat with (S j') by lia; exact Eoff')) as (km' & Ekm' & Skm').
  assert (Etb : exists tst, tb = YT tst).
  { apply sub_join in Sub. destruct tb; cbn [join] in Sub; try discriminate; eauto.
    exfalso. exact (rflat_bot _ _ _ _ Rv). }
  destruct Etb as [tst ->].
  destruct (lets_type _ _ _ _ _ _ _ _ _ _ Eb) as (Rs' & c4 & cb4 & Et4).
  pose proof (round_tup_types _ _ _ _ _ _ _ _ _ _ Et4) as Ty.
  pose proof (rflat_nobot_fields _ _ _ _ _ Rv) as Nb.
  assert (TyA : Forall ybya tst).
  { rewrite Forall_forall in Ty, Nb |- *. intros t Ht. exact (ybb_ybya t (Ty t Ht) (Nb t Ht)). }
  assert (Eoffs : offsets 0 tst = offsets 0 tsa).
  { apply sub_join in Sub. cbn [join] in Sub.
    destruct (join_list join tst tsa) as [zs|] eqn:Jl; [| discriminate]. injection Sub as Ezs. subst zs.
    exact (sub_offsets _ _ TyA Jl). }
  apply (round_pair news k tss (List.seq (List.length Gs) k) j j' (List.length Gs + j) (List.length Gs + j') ts_j ts_j'
    a a' km km' db Gs' ((YT tsa, ks) :: Rs0) c2 (YT tst) cbb c' M F cE G' (acc :: rho) sb [] hb s2 (rev wb) tst off off'
    Ljj ltac:(rewrite length_seq; reflexivity) Ltss ltac:(apply nth_error_seq'; lia) ltac:(apply nth_error_seq'; lia)
    Etj Etj' Ekm Ekm' Fl Fl' (xglets_okA_inv _ _ _ Gb) Eb Ext Invb Rb eq_refl
    ltac:(rewrite Eoffs; exact Eoff) ltac:(rewrite Eoffs; exact Eoff') hp2 wb vb Ar2 ltac:(rewrite app_nil_r; reflexivity)
    ltac:(rewrite <- Evb; exact Ev) Rv).
  rewrite Skm, Skm'. exact Old.
Qed.

(** ** Inside the skip tuple's definitions: two heads' fields apart *)

Section RecPair.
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

Theorem rec_inner_pair : forall kr tss tabs news news1 fuel projs idx idx' T T' tk tk' kT kT' ts_idx ts_idx' Ts cb c2 s3 hp3
    ws v tst off off',
  dsi = rec_ds kr tss tabs news news1 fuel projs (List.length Gs1) ->
  List.length tabs = kr -> List.length tss = kr -> (idx < idx')%nat -> (idx' < kr)%nat ->
  nth_error tabs idx = Some T -> nth_error tss idx = Some ts_idx ->
  nth_error tabs idx' = Some T' -> nth_error tss idx' = Some ts_idx' ->
  nth_error projs idx = Some (XProj (S (kr + kr)) (S idx) (XGlob (S (List.length Gs1)))) ->
  nth_error projs idx' = Some (XProj (S (kr + kr)) (S idx') (XGlob (S (List.length Gs1)))) ->
  nth_error Gs1 T = Some (YA (tab_ty tk), kT) -> forallb GirWasm.flat_col tk = true ->
  nth_error Gs1 T' = Some (YA (tab_ty tk'), kT') -> forallb GirWasm.flat_col tk' = true ->
  nth_error Ts idx = Some (List.length Gs1 + S (S idx))%nat ->
  nth_error Ts idx' = Some (List.length Gs1 + S (S idx'))%nat ->
  cexp proved_lib_st db Gsx [] (XTup (map XGlob Ts)) cx = Some (YT tst, cb, c2) -> ext c2 cE ->
  seq (step M (exec F M)) cb sx [] = ONormal s3 (rev ws) ->
  arena (s_globals s3) (s_mem s3) hp3 -> geval Gx [] (XTup (map XGlob Ts)) = Some v ->
  rflat (mem_bytes (s_mem s3)) hp3 (YT tst) ws v ->
  nth_error (offsets 0 tst) idx = Some off -> nth_error (offsets 0 tst) idx' = Some off' ->
  Forall (fun t => exists te, t = YA te) tst ->
  (forall tx, nth_error tst idx = Some tx -> join tx (YA (tab_ty tk)) = Some (YA (tab_ty tk))) ->
  (forall tx, nth_error tst idx' = Some tx -> join tx (YA (tab_ty tk')) = Some (YA (tab_ty tk'))) ->
  iapart (rlo (lslice (s_locals s1) kT 2)) (rhi (msize (tab_ty tk)) (lslice (s_locals s1) kT 2))
    (rlo (lslice (s_locals s1) kT' 2)) (rhi (msize (tab_ty tk')) (lslice (s_locals s1) kT' 2)) ->
  fapart (msize (tab_ty tk)) (msize (tab_ty tk')) off off' (mem_bytes (s_mem s3)) ws.
Proof.
  intros kr tss tabs news news1 fuel projs idx idx' T T' tk tk' kT kT' ts_idx ts_idx' Ts cb c2 s3 hp3 ws v tst off off'
    Edsi Ltabs Ltss Lii Lidx' Etab Etss Etab' Etss' Eproj Eproj' ET Fl ET' Fl' ETs ETs' Ebody Ext2 Rbody Ar3 Evb Rv
    Eoff Eoff' TstA JxT JxT' Before.
  assert (Fla : forallb WasmRows.flat_col (map ty_gty tk) = true) by exact (tab_ty_flat_cols' _ Fl).
  assert (Fla' : forallb WasmRows.flat_col (map ty_gty tk') = true) by exact (tab_ty_flat_cols' _ Fl').
  change (tab_ty tk) with (YT (map ty_gty tk)) in ET, JxT, Before |- *.
  change (tab_ty tk') with (YT (map ty_gty tk')) in ET', JxT', Before |- *.
  set (a := map ty_gty tk) in *. set (a' := map ty_gty tk') in *.
  assert (LG0 : List.length Gs1 = List.length G1) by exact (minv_globals_length _ _ _ _ _ _ _ _ _ _ _ Inv0).
  assert (E0 : nth_error dsi 0 = Some (lets news1 (round_tup kr tss tabs))) by (rewrite Edsi; reflexivity).
  assert (E1 : nth_error dsi 1 = Some (XWhile (XConst (GI fuel)) (XGlob (List.length Gs1)) (XProj (S (kr + kr)) 0 (XVar 0))
    (xglets (kr + kr) (kr + kr) (lets news (round_tup kr tss (List.seq (S (List.length Gs1)) kr)))))) by (rewrite Edsi; reflexivity).
  assert (Ep : nth_error dsi (S (S idx)) = Some (XProj (S (kr + kr)) (S idx) (XGlob (S (List.length Gs1)))))
    by (rewrite Edsi; exact Eproj).
  assert (Ep' : nth_error dsi (S (S idx')) = Some (XProj (S (kr + kr)) (S idx') (XGlob (S (List.length Gs1)))))
    by (rewrite Edsi; exact Eproj').
  pose proof Good as Gd. rewrite Edsi in Gd. cbn [rec_ds forallb] in Gd.
  apply andb_true_iff in Gd as [Gr1 Gd]. apply andb_true_iff in Gd as [Gwl _].
  cbn [okA andb] in Gwl.
  destruct (iexists 0 _ E0) as (Gsr & cr1 & Gr & sr1 & hr1 & tr & cdr & cr2 & sr2 & hr2 & wsr & vr & Devr).
  destruct (iexists 1 _ E1) as (Gsl & cl1 & Gl1 & sl1 & hl1 & tl & cdl & cl2 & sl2 & hl2 & wsl & vl & Devl).
  destruct (iexists (S (S idx)) _ Ep) as (Gsp & cp1 & Gp1 & sp1 & hp1 & tp & cdp & cp2 & sp2 & hp2 & wsp & vp & Devp).
  destruct (iexists (S (S idx')) _ Ep') as (Gsq & cq1 & Gq1 & sq1 & hq1 & tq & cdq & cq2 & sq2 & hq2 & wsq & vq & Devq).
  assert (Er0 : Gsr = Gs1 /\ cr1 = c /\ Gr = G1 /\ sr1 = s1).
  { destruct Devr as (ds1 & ds2 & code1 & ls3 & code2 & _ & L1 & Cd & Rn & Rd & _).
    destruct ds1; [| discriminate L1]. cbn [cdefs] in Cd. cbn [run_defs] in Rd.
    injection Cd as Q1 Q2 Q3. subst code1. cbn in Rn.
    split; [congruence | split; [congruence | split; congruence]]. }
  destruct Er0 as (Er1 & Er2 & Er3 & Er4). subst Gsr cr1 Gr sr1.
  destruct (ifinal Devr) as (LGsr & _ & EGr & EGvr & _ & _ & Wsr & MoR2 & _ & _ & _ & Le0r & Ler & _).
  destruct (ifinal Devl) as (LGsl & _ & EGl & EGvl & _ & _ & Wsl & MoL2 & MoL1 & _ & _ & Le0l & Lel & _).
  destruct (ifinal Devp) as (LGsp & _ & EGp & _ & _ & _ & Wsp & _ & MoP1 & _ & _ & Le0p & Lep & _).
  destruct (ifinal Devq) as (LGsq & _ & EGq & _ & _ & _ & Wsq & _ & MoQ1 & _ & _ & Le0q & Leq & _).
  rewrite Nat.add_0_r in EGr. rewrite Nat.add_0_r, <- LG0 in EGvr.
  rewrite Nat.add_1_r in EGl. rewrite Nat.add_1_r, <- LG0 in EGvl.
  destruct (iparts Devr) as (Compr & X2r & Inv1r & Runr & Grr & Evr & Rvr & _).
  destruct (iparts Devl) as (Compl & X2l & Inv1l & Runl & Grl & Evl & Rvl & _).
  destruct (iparts Devp) as (Compp & X2p & Inv1p & Runp & _ & _ & _ & _).
  destruct (iparts Devq) as (Compq & X2q & Inv1q & Runq & _ & _ & _ & _).
  (* the body: the record of the heads' tables *)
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
  (* head [idx] *)
  destruct (Glob idx _ ETs) as (te & Ete & Sl & _ & _).
  rewrite EGp in Ete. injection Ete as Etp Ekl. subst tp.
  destruct (Fld idx _ te ETs ltac:(rewrite <- Ekl; exact EGp)) as (o1 & Etst & Eo1 & L0 & L4).
  rewrite Eoff in Eo1. injection Eo1 as <-.
  assert (HR : fwords (mem_bytes (s_mem s3)) [V32 (Z.of_N hx)] off = wsp).
  { cbn [fwords]. rewrite N2Z.id, L0, L4. rewrite <- Sl, <- Ekl. exact Wsp. }
  (* head [idx'] *)
  destruct (Glob idx' _ ETs') as (te' & Ete' & Sl' & _ & _).
  rewrite EGq in Ete'. injection Ete' as Etq Ekl'. subst tq.
  destruct (Fld idx' _ te' ETs' ltac:(rewrite <- Ekl'; exact EGq)) as (o2 & Etst' & Eo2 & L0' & L4').
  rewrite Eoff' in Eo2. injection Eo2 as <-.
  assert (HR' : fwords (mem_bytes (s_mem s3)) [V32 (Z.of_N hx)] off' = wsq).
  { cbn [fwords]. rewrite N2Z.id, L0', L4'. rewrite <- Sl', <- Ekl'. exact Wsq. }
  (* the projections: the loop's fields *)
  destruct (proj_glob_inv _ _ _ _ _ _ _ _ (YA te) _ _ ltac:(discriminate) Compp) as (tsl & kgl & Egl & Etsl).
  rewrite (igsf Devp (S (List.length Gs1)) ltac:(lia)), EGl in Egl.
  injection Egl as Etl Ekgl. subst tl kgl.
  destruct (proj_glob_inv _ _ _ _ _ _ _ _ (YA te') _ _ ltac:(discriminate) Compq) as (tsl' & kgl' & Egq & Etsl').
  rewrite (igsf Devq (S (List.length Gs1)) ltac:(lia)), EGl in Egq.
  injection Egq as Etl' Ekgl'. subst tsl' kgl'.
  assert (EGlp : nth_error Gsp (S (List.length Gs1)) = Some (YT tsl, List.length (c_locals cl2)))
    by (rewrite (igsf Devp (S (List.length Gs1)) ltac:(lia)); exact EGl).
  assert (EGlq : nth_error Gsq (S (List.length Gs1)) = Some (YT tsl, List.length (c_locals cl2)))
    by (rewrite (igsf Devq (S (List.length Gs1)) ltac:(lia)); exact EGl).
  destruct (proj_glob_run proved_lib_st db Gsp [] (S (kr + kr)) (S idx) (S (List.length Gs1)) tsl (List.length (c_locals cl2))
    cp1 te cdp cp2 M F cE Gp1 [] sp1 [] hp1 sp2 (rev wsp) EGlp Compp X2p Inv1p Runp)
    as (precl & offP & Sprecl & _ & EoffP & _ & Wd).
  rewrite app_nil_r in Wd. apply (f_equal (@rev val)) in Wd. rewrite !rev_involutive in Wd.
  destruct (proj_glob_run proved_lib_st db Gsq [] (S (kr + kr)) (S idx') (S (List.length Gs1)) tsl (List.length (c_locals cl2))
    cq1 te' cdq cq2 M F cE Gq1 [] sq1 [] hq1 sq2 (rev wsq) EGlq Compq X2q Inv1q Runq)
    as (precl' & offQ & Sprecl' & _ & EoffQ & _ & Wd').
  rewrite app_nil_r in Wd'. apply (f_equal (@rev val)) in Wd'. rewrite !rev_involutive in Wd'.
  pose proof (islot Devp _ _ _ EGlp) as Sl2. pose proof (islot Devq _ _ _ EGlq) as Sl2'.
  change (nflat (YT tsl)) with 1%nat in Sl2, Sl2', Wsl.
  rewrite Sprecl in Sl2. rewrite Sprecl' in Sl2'.
  assert (Ewsl : wsl = [V32 precl]) by (rewrite <- Wsl; exact (eq_sym Sl2)).
  assert (Epq : precl' = precl) by (rewrite <- Sl2 in Sl2'; injection Sl2' as E; exact E).
  subst precl'. clear Wsl. subst wsl.
  assert (Rbl : rflat (mem_bytes (s_mem sx)) hp1 (YT tsl) [V32 precl] vl).
  { pose proof (ibelow Devp (S (List.length Gs1)) (YT tsl) (List.length (c_locals cl2)) vl ltac:(lia) EGl EGvl) as Rb.
    change (nflat (YT tsl)) with 1%nat in Rb. rewrite <- Sl2 in Rb. exact Rb. }
  assert (Rbl' : rflat (mem_bytes (s_mem sx)) hq1 (YT tsl) [V32 precl] vl).
  { pose proof (ibelow Devq (S (List.length Gs1)) (YT tsl) (List.length (c_locals cl2)) vl ltac:(lia) EGl EGvl) as Rb.
    change (nflat (YT tsl)) with 1%nat in Rb. rewrite <- Sl2 in Rb. exact Rb. }
  assert (HP : wsp = fwords (mem_bytes (s_mem sx)) [V32 precl] offP).
  { rewrite Wd, (fwords_mono_r _ _ _ _ _ _ _ _ _ _ Etsl EoffP Rbl MoP1). cbn [fwords]. rewrite N.add_assoc. reflexivity. }
  assert (HP' : wsq = fwords (mem_bytes (s_mem sx)) [V32 precl] offQ).
  { rewrite Wd', (fwords_mono_r _ _ _ _ _ _ _ _ _ _ Etsl' EoffQ Rbl' MoQ1). cbn [fwords]. rewrite N.add_assoc. reflexivity. }
  assert (HL : fwords (mem_bytes (s_mem sx)) [V32 precl] offP = fwords (mem_bytes (s_mem sl2)) [V32 precl] offP)
    by exact (fwords_mono _ _ _ _ _ _ _ _ _ _ Etsl EoffP Rvl MoL2).
  assert (HL' : fwords (mem_bytes (s_mem sx)) [V32 precl] offQ = fwords (mem_bytes (s_mem sl2)) [V32 precl] offQ)
    by exact (fwords_mono _ _ _ _ _ _ _ _ _ _ Etsl' EoffQ Rvl MoL2).
  (* the first round's type *)
  destruct (lets_type _ _ _ _ _ _ _ _ _ _ Compr) as (Rs' & c4 & cb4 & Et4).
  assert (Et4' := Et4). unfold round_tup in Et4'.
  destruct (cexp_tup_types _ _ _ _ _ _ _ _ _ Et4') as (tr1 & _ & _ & _ & Etr). subst tr. clear Et4'.
  pose proof (rflat_nobot_fields _ _ _ _ _ Rvr) as Nbr.
  assert (Etr1 : nth_error tr1 (S idx) = Some (YA (YT a))).
  { destruct (round_comp_type _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ltabs Ltss Etab Etss ET Fla Et4) as [Eb | Eb]; [| exact Eb].
    rewrite Forall_forall in Nbr. exfalso. exact (Nbr YBot (nth_error_In _ _ Eb) eq_refl). }
  assert (Etr1' : nth_error tr1 (S idx') = Some (YA (YT a'))).
  { destruct (round_comp_type _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ltabs Ltss Etab' Etss' ET' Fla' Et4) as [Eb | Eb]; [| exact Eb].
    rewrite Forall_forall in Nbr. exfalso. exact (Nbr YBot (nth_error_In _ _ Eb) eq_refl). }
  pose proof (round_tup_types _ _ _ _ _ _ _ _ _ _ Et4) as Ybb.
  assert (Ya : Forall ybya tr1).
  { rewrite Forall_forall in Ybb, Nbr |- *. intros t Ht. exact (ybb_ybya t (Ybb t Ht) (Nbr t Ht)). }
  assert (EGr' : nth_error Gsl (List.length Gs1) = Some (YT tr1, List.length (c_locals cr2)))
    by (rewrite (igsf Devl (List.length Gs1) ltac:(lia)); exact EGr).
  pose proof (while_sub_start _ _ _ _ _ _ _ _ _ _ _ _ _ _ Compl EGr') as Sub0.
  apply sub_join in Sub0. cbn [GirWasm.join] in Sub0.
  destruct (join_list join tr1 tsl) as [l|] eqn:Jl; [| discriminate Sub0].
  injection Sub0 as El. subst l.
  pose proof (join_list_nth3 _ _ _ (S idx) _ _ _ Jl Etr1 Etsl Etsl) as J1.
  pose proof (JxT _ Etst) as J2. rewrite join_comm, J1 in J2. injection J2 as Ete. subst te.
  pose proof (join_list_nth3 _ _ _ (S idx') _ _ _ Jl Etr1' Etsl' Etsl') as J1'.
  pose proof (JxT' _ Etst') as J2'. rewrite join_comm, J1' in J2'. injection J2' as Ete'. subst te'.
  pose proof (sub_offsets _ _ Ya Jl) as Eofs.
  assert (Eo1 : nth_error (offsets 0 tr1) (S idx) = Some offP) by (rewrite Eofs; exact EoffP).
  assert (Eo1' : nth_error (offsets 0 tr1) (S idx') = Some offQ) by (rewrite Eofs; exact EoffQ).
  (* the first round: the two fields apart *)
  pose proof (round_pair news1 kr tss tabs idx idx' T T' ts_idx ts_idx' a a' kT kT' db Gs1 [] c (YT tr1) cdr cr2 M F cE G1 []
    s1 [] hr1 sr2 (rev wsr) tr1 offP offQ Lii Ltabs Ltss Etab Etab' Etss Etss' ET ET' Fla Fla' Gr1 Compr X2r Inv1r Runr
    eq_refl Eo1 Eo1' hr2 wsr vr (proj1 (proj2 (proj2 Grr))) (eq_sym (app_nil_r _)) Evr Rvr Before) as Ap1.
  (* the loop keeps them apart *)
  assert (Eseq : S (List.length Gs1) = List.length Gsl) by lia.
  rewrite Eseq in Compl, Gwl, Evl.
  destruct (while_inv_c proved_lib_st proved_lib_st_ok proved_lib_st_okR db Gsl [] (XConst (GI fuel)) (List.length Gs1)
    (XProj (S (kr + kr)) 0 (XVar 0)) _ cl1 (YT tsl) cdl cl2
    (fun m _ ws _ => fapart (msize (YT a)) (msize (YT a')) offP offQ m ws)
    eq_refl eq_refl Gwl Compl
    (fun m m' hp hp' ws v R Mo H => fapart_mono _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Etsl EoffP Etsl' EoffQ R Mo H)
    (fun c5 tb cb' c6 ks Hc Sub M' F' cE' G' rho s1' hp1' acc s2' wb hp2' vb =>
       rec_body_pair kr tss news idx idx' ts_idx ts_idx' a a' db Gsl [] (YT tsl) ks c5 tb cb' c6 M' F' cE' G' acc rho s1' hp1'
         s2' wb hp2' vb tsl offP offQ Lii Lidx' Ltss Etss Etss' Fla Fla' eq_refl Etsl EoffP Etsl' EoffQ Sub Gwl Hc)
    M F Gl1 [] sl1 [] hl1 cE sl2 (rev [V32 precl]) X2l Inv1l)
    as (hpf & vl' & wsl' & Stf & Grw & Evw & _ & Apl).
  { intros t0 k0 v0 Eg0 _. rewrite EGr' in Eg0. injection Eg0 as <- <-.
    pose proof (islot Devl _ _ _ EGr') as Sl0. change (nflat (YT tr1)) with 1%nat in Sl0, Wsr |- *.
    rewrite Wsr in Sl0. rewrite Sl0.
    pose proof (ibelow Devl (List.length Gs1) (YT tr1) (List.length (c_locals cr2)) vr ltac:(lia) EGr EGvr) as Rb.
    change (nflat (YT tr1)) with 1%nat in Rb. rewrite Wsr in Rb.
    unfold fapart.
    rewrite <- (fwords_mono_r _ _ _ _ _ _ _ _ _ _ Etr1 Eo1 Rb MoL1), <- (fwords_mono_r _ _ _ _ _ _ _ _ _ _ Etr1' Eo1' Rb MoL1).
    rewrite (fwords_mono _ _ _ _ _ _ _ _ _ _ Etr1 Eo1 Rvr MoR2), (fwords_mono _ _ _ _ _ _ _ _ _ _ Etr1' Eo1' Rvr MoR2).
    exact Ap1. }
  { exact Runl. }
  rewrite app_nil_r in Stf. apply (f_equal (@rev val)) in Stf. rewrite !rev_involutive in Stf. subst wsl'.
  unfold fapart. rewrite HR, HP, HL, HR', HP', HL'. exact Apl.
Qed.

End RecPair.

Timeout 300 Print Assumptions rec_inner_pair.

(** [rec_inner_pair] from the skip tuple's computed side. *)
Theorem rec_then_pair : forall db M F cE kr tss tabs news news1 fuel projs idx idx' T T' tk tk' kT kT' ts_idx ts_idx' Ts gb,
  List.length tabs = kr -> List.length tss = kr -> (idx < idx')%nat -> (idx' < kr)%nat ->
  nth_error tabs idx = Some T -> nth_error tss idx = Some ts_idx ->
  nth_error tabs idx' = Some T' -> nth_error tss idx' = Some ts_idx' ->
  nth_error projs idx = Some (XProj (S (kr + kr)) (S idx) (XGlob (S gb))) ->
  nth_error projs idx' = Some (XProj (S (kr + kr)) (S idx') (XGlob (S gb))) ->
  nth_error Ts idx = Some (gb + S (S idx))%nat -> nth_error Ts idx' = Some (gb + S (S idx'))%nat ->
  forallb okA (rec_ds kr tss tabs news news1 fuel projs gb) = true ->
  forallb GirWasm.flat_col tk = true -> forallb GirWasm.flat_col tk' = true ->
  forall c tst ca c2 Gs1 G1 s1 h1 s3 hp3 ws v off off',
  List.length Gs1 = gb -> nth_error Gs1 T = Some (YA (tab_ty tk), kT) -> nth_error Gs1 T' = Some (YA (tab_ty tk'), kT') ->
  cexp proved_lib_st db Gs1 [] (glets (rec_ds kr tss tabs news news1 fuel projs gb) (XTup (map XGlob Ts))) c =
    Some (YT tst, ca, c2) ->
  ext c2 cE ->
  minv proved_lib_st db M cE Gs1 [] G1 [] (List.length (c_locals c)) h1 s1 ->
  seq (step M (exec F M)) ca s1 [] = ONormal s3 (rev ws) ->
  arena (s_globals s3) (s_mem s3) hp3 ->
  geval G1 [] (glets (rec_ds kr tss tabs news news1 fuel projs gb) (XTup (map XGlob Ts))) = Some v ->
  rflat (mem_bytes (s_mem s3)) hp3 (YT tst) ws v ->
  nth_error (offsets 0 tst) idx = Some off -> nth_error (offsets 0 tst) idx' = Some off' ->
  Forall (fun t => exists te, t = YA te) tst ->
  (forall tx, nth_error tst idx = Some tx -> join tx (YA (tab_ty tk)) = Some (YA (tab_ty tk))) ->
  (forall tx, nth_error tst idx' = Some tx -> join tx (YA (tab_ty tk')) = Some (YA (tab_ty tk'))) ->
  iapart (rlo (lslice (s_locals s1) kT 2)) (rhi (msize (tab_ty tk)) (lslice (s_locals s1) kT 2))
    (rlo (lslice (s_locals s1) kT' 2)) (rhi (msize (tab_ty tk')) (lslice (s_locals s1) kT' 2)) ->
  fapart (msize (tab_ty tk)) (msize (tab_ty tk')) off off' (mem_bytes (s_mem s3)) ws.
Proof.
  intros db M F cE kr tss tabs news news1 fuel projs idx idx' T T' tk tk' kT kT' ts_idx ts_idx' Ts gb Ltabs Ltss Lii Lidx'
    Etab Etss Etab' Etss' Eproj Eproj' ETs ETs' Gd Fl Fl'
    c tst ca c2 Gs1 G1 s1 h1 s3 hp3 ws v off off' LGs ET ET' Comp Ext Inv Run Ar3 Ev Rv Eoff Eoff' TstA JxT JxT' Before.
  subst gb.
  destruct (glets_run proved_lib_st proved_lib_st_ok _ (XTup (map XGlob Ts)) _ _ _ _ _ _ _ _ _ _ _ _ _ _ Gd (okA_globs Ts)
    Comp Ext Inv Run) as (Gsx & cdc & cx & cb & Gx & sx & hx & Ed & Eb & Rd & RD & InvF & Grx & Rb).
  destruct (sim_all_ok proved_lib_st proved_lib_st_ok db (XTup (map XGlob Ts)) (okA_globs Ts) _ _ _ _ _ _ Eb) as [Xb _].
  assert (Extx : ext cx cE) by (eapply ext_trans; eassumption).
  rewrite glets_ok, RD in Ev.
  exact (rec_inner_pair db M F cE _ Gs1 G1 c Gsx cdc cx s1 sx h1 hx Gx Gd Ed Extx Inv Rd RD InvF
    kr tss tabs news news1 fuel projs idx idx' T T' tk tk' kT kT' ts_idx ts_idx' Ts cb c2 s3 hp3 ws v tst off off' eq_refl
    Ltabs Ltss Lii Lidx' Etab Etss Etab' Etss' Eproj Eproj' ET Fl ET' Fl' ETs ETs' Eb Ext Rb Ar3 Ev Rv Eoff Eoff'
    TstA JxT JxT' Before).
Qed.

Timeout 300 Print Assumptions rec_then_pair.
