(** * Footprint preservation for the linked-list fold.
    The pointer stack is fresh; cells carry [rR] through memory growth. *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Order Expr Plan Gir WasmSub GirWasm GirWasmAlloc GirWasmProof GirWasmFrag GirWasmMem
  GirWasmSim GirWasmLoop GirWasmLoopSim GirWasmFoldL GirWasmFoot GirWasmRFoot GirWasmRFootMem GirWasmRFootSim GirWasmRFootLoop.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 20.

Lemma foldl_gen_simR : forall L db Gs Rs el ei eb c c1 c2 c7 c8 te ti ta tb cl ci cb kq kb kn kc ke ka,
  kq = length (c_locals c2) -> kb = S kq -> kn = S kb -> kc = S kn -> ke = S kc -> ka = (ke + nflat te)%nat ->
  sim L db Gs Rs el c (YL te) cl c1 -> sim L db Gs Rs ei c1 ti ci c2 ->
  simFullR L db Gs Rs el c (YL te) cl c1 -> simFullR L db Gs Rs ei c1 ti ci c2 ->
  forallb (wbelow (length (c_locals c2))) ci = true ->
  ext c2 c7 -> c_locals c7 = c_locals c2 ++ [I32; I32; I32; I32] ++ flat te ++ flat ta ->
  sim L db Gs ((te, ke) :: (ta, ka) :: Rs) eb c7 tb cb c8 ->
  simFullR L db Gs ((te, ke) :: (ta, ka) :: Rs) eb c7 tb cb c8 ->
  sub ti ta = true -> sub tb ta = true ->
  simFullR L db Gs Rs (XFoldR el ei eb) c ta
    (cl ++ [ILocalSet kq] ++ ci ++ set_vars ka (nflat ta) ++
     [IGlobalGet 0; ILocalSet kb; IConst I32 0; ILocalSet kn;
      IBlock None [ILoop None (
        [ILocalGet kq; IEqz I32; IBrIf 1] ++
        alloc_into 4 kc ++ [ILocalGet kc; ILocalGet kq; IStore I32 None 0;
        ILocalGet kn; IConst I32 1; IBin I32 BAdd; ILocalSet kn;
        ILocalGet kq; ILoad I32 None 0; ILocalSet kq;
        IBr 0])];
      IBlock None [ILoop None (
        [ILocalGet kn; IEqz I32; IBrIf 1;
         ILocalGet kn; IConst I32 1; IBin I32 BSub; ILocalSet kn;
         ILocalGet kb; ILocalGet kn; IConst I32 4; IBin I32 BMul; IBin I32 BAdd;
         ILoad I32 None 0; ILocalSet kc] ++
        load_at kc payload te ++ set_vars ke (nflat te) ++ cb ++ set_vars ka (nflat ta) ++ [IBr 0])]] ++
     get_vars ka (nflat ta)) c8.
Proof.
  intros L db Gs Rs el ei eb c c1 c2 c7 c8 te ti ta tb cl ci cb kq kb kn kc ke ka Ekq Ekb Ekn Ekc Eke Eka
    Sl Si Fl Fi Wci X27 L7 Sb Fb Su1 Su2.
  pose proof (proj1 Sl) as X1. pose proof (proj1 Si) as X2. pose proof (proj1 Sb) as X8.
  intros M F G rho s st hp cE a0 b0 He Hi.
  assert (Hf : nth_error (wm_funcs M) 0 = Some alloc) by exact (mod_ok_alloc _ _ _ (minv_mod _ _ _ _ _ _ _ _ _ _ _ (proj1 Hi))).
  assert (He7 : ext c7 cE) by (eapply ext_trans; [exact X8 | exact He]).
  assert (He2 : ext c2 cE) by (eapply ext_trans; [exact X27 | exact He7]).
  assert (He1 : ext c1 cE) by (eapply ext_trans; [exact X2 | exact He2]).
  assert (L01 : (length (c_locals c) <= length (c_locals c1))%nat) by (apply ext_length, X1).
  assert (L12 : (length (c_locals c1) <= length (c_locals c2))%nat) by (apply ext_length, X2).
  assert (L7' : length (c_locals c7) = (ka + nflat ta)%nat) by (rewrite L7, !length_app, Eka; unfold nflat; cbn; lia).
  set (n0 := length (c_locals c)) in *.
  assert (Ty : forall k, (kq <= k < ke)%nat -> forall ls, map typeof ls = c_locals cE ->
                 exists w, nth_error ls k = Some w /\ typeof w = I32).
  { intros k Hk ls T. apply (loc_at ls c7 cE k I32 T He7). rewrite L7, nth_error_app2 by lia.
    rewrite <- Ekq. destruct (k - kq)%nat as [|[|[|[|j]]]] eqn:Ej; [reflexivity | reflexivity | reflexivity | reflexivity | lia]. }
  assert (Lke : c_locals c7 = (c_locals c2 ++ [I32; I32; I32; I32]) ++ flat te ++ flat ta) by (rewrite L7, <- app_assoc; reflexivity).
  assert (Eke' : ke = length (c_locals c2 ++ [I32; I32; I32; I32])) by (rewrite length_app; cbn; lia).
  assert (Lka : c_locals c7 = (c_locals c2 ++ [I32; I32; I32; I32] ++ flat te) ++ flat ta ++ [])
    by (rewrite L7, app_nil_r, <- !app_assoc; reflexivity).
  assert (Eka' : ka = length (c_locals c2 ++ [I32; I32; I32; I32] ++ flat te))
    by (rewrite !length_app, Eka; unfold nflat; cbn; lia).
  (* the list *)
  apply wp_app. apply (full_run0 _ _ _ _ _ _ _ _ _ M F G rho s st hp cE a0 b0 _ Fl He1 Hi).
  intros s1 hp1 vl wsl T1 Gr1 El R1.
  destruct wsl as [|[p|?] [|]]; destruct vl; cbn [fsR] in R1; try contradiction.
  rename l into xs. destruct R1 as [[Hp Hcl] Oc]. cbn [rev app].
  destruct (Ty kq ltac:(lia) _ T1) as [w1 [Ew1 Tw1]].
  apply (wp_lset' M _ kq _ s1 _ _ (V32 p) w1 Ew1 ltac:(rewrite Tw1; reflexivity)).
  set (s1a := setl s1 kq (V32 p)).
  assert (T1a : map typeof (s_locals s1a) = c_locals cE)
    by (apply (typeof_setl' _ _ _ w1); [exact Ew1 | rewrite Tw1; reflexivity | exact T1]).
  assert (Gr1a : grown n0 hp s hp1 s1a) by (eapply grown_then_setl; [exact Gr1 | lia | exact Ew1]).
  assert (Kq1 : lv s1a kq (V32 p)) by (eapply lv_setl_same; exact Ew1).
  pose proof (fpreR_after _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hi L01 T1a Gr1a) as Hi1.
  (* the initial value *)
  apply wp_app. apply (full_run _ _ _ _ _ _ _ _ _ M F G rho _ st hp1 cE a0 b0 _ Fi He2 Hi1 Wci).
  intros s2 hp2 vi wsi T2 Gr2 Ab2 Ei R2.
  apply (fsR_sub _ _ _ _ _ _ _ _ Su1) in R2.
  assert (Kq2 : lv s2 kq (V32 p)) by (eapply above_lv; [exact Ab2 | lia | exact Kq1]).
  assert (Gr2' : grown n0 hp s hp2 s2) by (apply (grown_trans n0 (length (c_locals c1)) _ _ _ _ _ _ ltac:(lia) Gr1a Gr2)).
  set (mc := mem_bytes (s_mem s2)).
  assert (Hc2 : cells (rR a0 b0 mc hp2 te) mc hp2 (Z.to_N p) xs).
  { eapply cells_mono; [exact (proj2 (proj2 (proj2 Gr2))) | intros a x Ha; eapply rR_mono; [exact (proj2 (proj2 (proj2 Gr2))) | exact Ha] | exact Hcl]. }
  pose proof (grown_arena _ _ _ _ _ Gr2) as A2.
  pose proof A2 as [g2 [Eg2 [Hle2 [_ [H322 _]]]]].
  apply wp_app. rewrite Eka'.
  apply (wp_store_accR M _ a0 b0 c7 cE _ ta [] wsi vi s2 st hp2 _ T2 He7 Lka R2).
  rewrite <- Eka'. intros ls3 T3 O3 G3. cbv beta.
  set (s3 := with_locals s2 ls3).
  assert (T3' : map typeof (s_locals s3) = c_locals cE) by (unfold s3; cbn [s_locals with_locals]; rewrite T3; exact T2).
  (* kb := hp; kn := 0 *)
  apply wp_cons. cbn [step exec_basic]. replace (nth_error (s_globals s3) 0) with (Some (V32 (Z.of_N hp2))) by (cbn; rewrite Eg2; reflexivity).
  destruct (Ty kb ltac:(lia) _ T3') as [w3 [Ew3 Tw3]].
  apply (wp_lset' M _ kb _ s3 _ _ (V32 (Z.of_N hp2)) w3 Ew3 ltac:(rewrite Tw3; reflexivity)).
  set (s3a := setl s3 kb (V32 (Z.of_N hp2))).
  assert (T3a : map typeof (s_locals s3a) = c_locals cE)
    by (apply (typeof_setl' _ _ _ w3); [exact Ew3 | rewrite Tw3; reflexivity | exact T3']).
  apply wp_cons. cbn [step exec_basic mkval]. change (wrap I32 0) with 0.
  destruct (Ty kn ltac:(lia) _ T3a) as [w4 [Ew4 Tw4]].
  apply (wp_lset' M _ kn _ s3a _ _ (V32 0) w4 Ew4 ltac:(rewrite Tw4; reflexivity)).
  set (s4 := setl s3a kn (V32 0)).
  assert (T4 : map typeof (s_locals s4) = c_locals cE)
    by (apply (typeof_setl' _ _ _ w4); [exact Ew4 | rewrite Tw4; reflexivity | exact T3a]).
  assert (L4 : forall i, i <> kb -> i <> kn -> nth_error (s_locals s4) i = nth_error (s_locals s3) i).
  { intros i D1 D2. unfold s4, s3a, setl. cbn [s_locals with_locals].
    rewrite nth_error_lset1_other by (try exact D2; eapply (lv_length s3a); exact Ew4).
    apply nth_error_lset1_other; [eapply lv_length; exact Ew3 | exact D1]. }
  assert (Kb4 : lv s4 kb (V32 (Z.of_N hp2))).
  { apply lv_setl_ne; [eapply lv_setl_same; exact Ew3 | lia | eapply lv_length; exact Ew4]. }
  assert (Kn4 : lv s4 kn (V32 0)) by (eapply lv_setl_same; exact Ew4).
  assert (Kq4 : lv s4 kq (V32 (Z.of_N (Z.to_N p)))).
  { rewrite Z2N.id by lia. unfold lv. rewrite L4 by lia. unfold s3. cbn [s_locals with_locals]. rewrite O3 by lia. exact Kq2. }
  assert (Kc4 : exists w, lv s4 kc w /\ typeof w = I32) by (apply (Ty kc ltac:(lia) _ T4)).
  assert (Gr4 : grown n0 hp s hp2 s4).
  { unfold s4. eapply grown_then_setl; [| lia | exact Ew4]. unfold s3a. eapply grown_then_setl; [| lia | exact Ew3].
    unfold s3. apply grown_then_locals; [exact Gr2' | intros i0 Hi0; apply O3; lia]. }
  (* the pointer stack *)
  apply (wp_push_loop M F kq kn kc (rR a0 b0 mc hp2 te) xs (Z.to_N p) hp2 s4 st _ _ Hf ltac:(lia) ltac:(lia) ltac:(lia)
           A2 Hc2 Kq4 Kn4 Kc4).
  intros s5 [Hn5 [T5 [O5 [Tl5 [A5 [Sb5 [Kn5 [Kq5 Sl5]]]]]]]].
  set (n := length xs) in *.
  set (m5 := mem_bytes (s_mem s5)).
  pose proof A5 as [g5 [_ [Hle5 [_ [H325 _]]]]].
  assert (Hn : Z.of_nat n < 2 ^ 32) by lia.
  assert (Gr5 : grown n0 hp s (hp2 + 4 * N.of_nat n) s5).
  { apply (grown_trans n0 n0 _ _ _ _ _ _ ltac:(lia) Gr4).
    split; [intros i0 Hi0; apply O5; lia |]. split; [exact Tl5 |]. split; [exact A5 |].
    split; [exact Sb5 | lia]. }
  assert (O45 : forall i, (ke <= i)%nat -> nth_error (s_locals s5) i = nth_error (s_locals s3) i).
  { intros i Hi0. rewrite O5 by lia. apply L4; lia. }
  set (body2 := [ILocalGet kb; ILocalGet kn; IConst I32 4; IBin I32 BMul; IBin I32 BAdd; ILoad I32 None 0; ILocalSet kc] ++
                 load_at kc payload te ++ set_vars ke (nflat te) ++ cb ++ set_vars ka (nflat ta)).
  match goal with |- wp _ _ (IBlock None [ILoop None ?loopbody] :: _) _ _ _ =>
    replace loopbody with ([ILocalGet kn; IEqz I32; IBrIf 1;
                      ILocalGet kn; IConst I32 1; IBin I32 BSub; ILocalSet kn] ++ body2 ++ [IBr 0])
      by (unfold body2; cbn; rewrite <- !app_assoc; reflexivity) end.
  change (IBlock None [ILoop None ?loopbody]) with (loop loopbody).
  apply (wp_down_loop M kn n body2
           (fun j s' => exists acc hp', foldr_go G rho eb vi (skipn (n - j) xs) = Some acc /\
              map typeof (s_locals s') = c_locals cE /\ grown n0 hp s hp' s' /\
              gfl a0 b0 (mem_bytes (s_mem s')) hp' (s_locals s') ta ka acc /\
              mono m5 (mem_bytes (s_mem s')) (hp2 + 4 * N.of_nat n) hp' /\
              lv s' kb (V32 (Z.of_N hp2)))
           F s5 st (get_vars ka (nflat ta)) _ Hn).
  - (* one round: element [k] *)
    intros F' j s' Hj [acc [hp' [Ef [Ts [Grs [Gls [Ms Kb']]]]]]] Kn'.
    set (k := (n - S j)%nat).
    destruct (nth_error xs k) as [x|] eqn:Hx; [| apply nth_error_None in Hx; unfold k, n in Hx; lia].
    destruct (grown_arena _ _ _ _ _ Grs) as [g' [_ [Hle [_ [H32 _]]]]].
    set (m' := mem_bytes (s_mem s')) in *.
    assert (Mc : mono mc m' hp2 hp').
    { destruct Ms as [Ms1 Ms2]. split; [intros y Hy; rewrite Ms1 by lia; apply Sb5; exact Hy | lia]. }
    assert (Hhp : (hp2 + 4 * N.of_nat n <= hp')%N) by (destruct Ms; lia).
    assert (Hc' : cells (rR a0 b0 m' hp' te) m' hp' (Z.to_N p) xs)
      by (eapply cells_mono; [exact Mc | intros a y Ha; eapply rR_mono; [exact Mc | exact Ha] | exact Hc2]).
    assert (Ecp : cptr m' (Z.to_N p) k = cptr mc (Z.to_N p) k)
      by (apply (cptr_same _ _ _ _ _ _ _ Hc2 (proj1 Mc)); unfold k, n; lia).
    destruct (cells_at _ _ _ _ _ _ _ Hc' Hx) as [Hc0 [Hcb Hrx]]. rewrite Ecp in Hc0, Hcb, Hrx.
    set (cp := cptr mc (Z.to_N p) k) in *. unfold inb, payload in Hcb.
    set (s'' := setl s' kn (V32 (Z.of_nat k))).
    assert (Ts'' : map typeof (s_locals s'') = c_locals cE) by (apply (typeof_setl' _ _ _ _ _ Kn'); [reflexivity | exact Ts]).
    assert (Kn'' : lv s'' kn (V32 (Z.of_nat k))) by (eapply lv_setl_same; exact Kn').
    assert (Kb'' : lv s'' kb (V32 (Z.of_N hp2))) by (apply lv_setl_ne; [exact Kb' | lia | eapply lv_length; exact Kn']).
    destruct (Ty kc ltac:(lia) _ Ts'') as [wc [Ewc Twc]].
    assert (Eslot : ld (mem_bytes (s_mem s'')) (Z.to_N (Z.of_N hp2 + Z.of_nat k * 4) + 0) 4 = Z.of_N cp).
    { replace (Z.to_N (Z.of_N hp2 + Z.of_nat k * 4) + 0)%N with (hp2 + 4 * N.of_nat k)%N by lia.
      change (mem_bytes (s_mem s'')) with m'.
      rewrite (mono_ld m5 m' (hp2 + 4 * N.of_nat n) hp') by (exact Ms || lia).
      apply Sl5. unfold k, n. lia. }
    apply (wp_slot_load M _ kb kn kc (Z.of_N hp2) (Z.of_nat k) wc _ s'' [] _ Kb'' Kn'' Ewc Twc ltac:(lia)
             ltac:(change (mem_size (s_mem s'')) with (mem_size (s_mem s')); lia)).
    rewrite Eslot.
    set (s3r := setl s'' kc (V32 (Z.of_N cp))).
    assert (Kc3 : lv s3r kc (V32 (Z.of_N cp))) by (eapply lv_setl_same; exact Ewc).
    assert (Hrx' : rR a0 b0 (mem_bytes (s_mem s3r)) hp' te (Z.to_N (Z.of_N cp) + payload) x) by (rewrite N2Z.id; exact Hrx).
    apply (wp_load_atR M _ kc (Z.of_N cp) payload te x s3r [] _ _ hp' a0 b0 Kc3 ltac:(lia) ltac:(rewrite N2Z.id; unfold payload; lia) Hle H32 Hrx').
    intros wsx Rx.
    assert (T3r : map typeof (s_locals s3r) = c_locals cE) by (apply (typeof_setl' _ _ _ _ _ Ewc); [rewrite Twc; reflexivity | exact Ts'']).
    apply wp_app. rewrite Eke'.
    apply (wp_store_accR M _ a0 b0 c7 cE _ te (flat ta) wsx x s3r [] hp' _ T3r He7 Lke Rx).
    rewrite <- Eke'. intros ls4 T4' O4 G4. cbv beta.
    set (s6 := with_locals s3r ls4).
    assert (T6 : map typeof (s_locals s6) = c_locals cE) by (unfold s6; cbn [s_locals with_locals]; rewrite T4'; exact T3r).
    assert (Gr6 : grown n0 hp s hp' s6).
    { apply grown_then_locals; [| intros i0 Hi0; apply O4; lia].
      eapply grown_then_setl; [eapply grown_then_setl; [exact Grs | lia | exact Kn'] | lia | exact Ewc]. }
    assert (Gacc : gfl a0 b0 (mem_bytes (s_mem s6)) hp' (s_locals s6) ta ka acc).
    { apply (gfl_frame _ _ _ _ (s_locals s')); [exact Gls |]. intros i0 Hi0. unfold s6. cbn [s_locals with_locals].
      rewrite O4 by lia. unfold s3r, s'', setl. cbn [s_locals with_locals].
      rewrite nth_error_lset1_other; [| eapply (lv_length s''); exact Ewc | lia].
      apply nth_error_lset1_other; [eapply lv_length; exact Kn' | lia]. }
    assert (Kb6 : lv s6 kb (V32 (Z.of_N hp2))).
    { unfold lv, s6. cbn [s_locals with_locals]. rewrite O4 by lia. apply lv_setl_ne; [exact Kb'' | lia | eapply lv_length; exact Ewc]. }
    assert (Kn6 : lv s6 kn (V32 (Z.of_nat k))).
    { unfold lv, s6. cbn [s_locals with_locals]. rewrite O4 by lia. apply lv_setl_ne; [exact Kn'' | lia | eapply lv_length; exact Ewc]. }
    assert (Hb0 : fpreR a0 b0 L db M cE Gs Rs G rho n0 hp' s6) by (eapply fpreR_after; [exact Hi | lia | exact T6 | exact Gr6]).
    assert (Hib : fpreR a0 b0 L db M cE Gs ((te, ke) :: (ta, ka) :: Rs) G (x :: acc :: rho) (length (c_locals c7)) hp' s6).
    { apply (fpreR_cons _ _ _ _ _ _ _ _ _ _ (length (c_locals c7))); [| exact G4 | lia | lia].
      apply (fpreR_cons _ _ _ _ _ _ _ _ _ _ n0); [exact Hb0 | exact Gacc | lia | lia]. }
    apply wp_app. eapply wp_mono; [| apply (Fb M F' G (x :: acc :: rho) s6 [] hp' cE a0 b0 He Hib)].
    intros s7 st7 [T7 [hp7 [Gr7 [vb [wsb [Evb [-> Rb]]]]]]].
    apply (fsR_sub _ _ _ _ _ _ _ _ Su2) in Rb.
    rewrite Eka'. apply (wp_store_accR M _ a0 b0 c7 cE _ ta [] wsb vb s7 [] hp7 _ T7 He7 Lka Rb).
    rewrite <- Eka'. intros ls8 T8 O8 G8. cbv beta.
    assert (F7 : frame (length (c_locals c7)) (s_locals s6) (s_locals s7)) by exact (proj1 Gr7).
    split.
    + exists vb, hp7. split.
      { rewrite (foldr_go_skipn G rho eb vi xs k x Hx). replace (S k) with (n - j)%nat by (unfold k; lia).
        rewrite Ef. exact Evb. }
      split; [cbn [s_locals with_locals]; rewrite T8; exact T7 |].
      split; [apply grown_then_locals; [exact (grown_trans n0 (length (c_locals c7)) _ _ _ _ _ _ ltac:(lia) Gr6 Gr7) | intros i0 Hi0; apply O8; lia] |].
      split; [exact G8 |].
      split; [eapply mono_trans; [exact Ms | exact (proj2 (proj2 (proj2 Gr7)))] |].
      unfold lv. cbn [s_locals with_locals]. rewrite O8 by lia. eapply lv_frame; [exact F7 | lia | exact Kb6].
    + unfold lv. cbn [s_locals with_locals]. rewrite O8 by lia. eapply lv_frame; [exact F7 | lia | exact Kn6].
  - (* before the first round *)
    exists vi, (hp2 + 4 * N.of_nat n)%N. split; [rewrite Nat.sub_0_r; apply foldr_go_all |].
    split; [rewrite T5; exact T4 |].
    split; [exact Gr5 |].
    split.
    { unfold gfl. rewrite (lslice_ext (s_locals s5) ls3); [| intros i0 Hi0; rewrite O45 by lia; reflexivity].
      eapply fsR_mono; [| exact G3]. split; [exact Sb5 | lia]. }
    split; [apply mono_refl |].
    unfold lv. rewrite O5 by lia. exact Kb4.
  - exact Kn5.
  - (* after the last round *)
    intros sf [acc [hpf [Ef [Tf [Grf [Gf _]]]]]].
    apply (wp_get_endR M _ a0 b0 G rho _ ta _ n0 hp s st ka hpf sf acc Tf Grf Gf).
    rewrite geval_foldr, El, Ei. rewrite Nat.sub_diag in Ef. exact Ef.
Qed.

Timeout 300 Print Assumptions foldl_gen_simR.
