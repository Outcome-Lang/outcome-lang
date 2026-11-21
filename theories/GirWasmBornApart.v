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
  WasmLib WasmLibStFoot GirWasmFootSim GirWasmRFoot GirWasmRFootSim GirWasmRFootAll GirWasmRFootCons
  GirWasmRLibFoot GirWasmSkipWProv GirWasmBirth GirWasmBorn GirWasmCarriedLoadClose GirWasmCarriedPrefix
  GirWasmCarriedStepObl GirWasmSkipWOuter GirFuse GirWasmLoop GirWasmLoopSim GirWasmRFootLoop
  GirWasmCarriedSuffixTab GirWasmPipeT WasmMerge WasmMergeV GirWasmPipe WasmLibStRAll WasmArrList WasmPrimArrPtr
  GirWasmSkipWTables GirWasmBornLoop GirWasmSkipWRec.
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
