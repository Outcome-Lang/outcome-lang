(** * Running a vector fold after its source computation

    Stateful delta expressions obtain the vector's footprint from byte-copy
    provenance. The ordinary fold invariant applies from that boundary. *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Order Expr Plan Gir WasmSub GirWasm GirWasmAlloc GirWasmProof GirWasmFrag GirWasmMem
  GirWasmSim GirWasmLoop GirWasmLoopSim GirWasmFoot GirWasmRFoot GirWasmRFootMem GirWasmRFootSim GirWasmRFootLoop.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 30.

Lemma foldv_tail_simR : forall L db Gs Rs ei eb c1 c2 c7 c8 te ti ta tb ci cb kp kn kc ke ka,
  kp = length (c_locals c2) -> kn = S kp -> kc = S kn -> ke = S kc -> ka = (ke + nflat te)%nat ->
  sim L db Gs Rs ei c1 ti ci c2 ->
  simFullR L db Gs Rs ei c1 ti ci c2 ->
  forallb (wbelow (length (c_locals c2))) ci = true ->
  ext c2 c7 -> c_locals c7 = c_locals c2 ++ [I32; I32; I32] ++ flat te ++ flat ta ->
  sim L db Gs ((te, ke) :: (ta, ka) :: Rs) eb c7 tb cb c8 ->
  simFullR L db Gs ((te, ke) :: (ta, ka) :: Rs) eb c7 tb cb c8 ->
  sub ti ta = true -> sub tb ta = true ->
  forall M F G rho s st hp cE a0 b0 vl wsl,
  ext c8 cE ->
  fpreR a0 b0 L db M cE Gs Rs G rho (length (c_locals c1)) hp s ->
  fsR a0 b0 (mem_bytes (s_mem s)) hp (YV te) wsl vl ->
  wp M (exec F M)
    ([ILocalSet kn; ILocalSet kp] ++ ci ++ set_vars ka (nflat ta) ++
     [IBlock None [ILoop None (
        [ILocalGet kn; IEqz I32; IBrIf 1;
         ILocalGet kn; IConst I32 1; IBin I32 BSub; ILocalSet kn;
         ILocalGet kp; ILocalGet kn; IConst I32 (Z.of_N (msize te)); IBin I32 BMul; IBin I32 BAdd;
         ILocalSet kc] ++
        load_at kc 0 te ++ set_vars ke (nflat te) ++ cb ++ set_vars ka (nflat ta) ++ [IBr 0])]] ++
     get_vars ka (nflat ta)) s (rev wsl ++ st)
    (fun sf stf => map typeof (s_locals sf) = c_locals cE /\
      exists hpf, grown (length (c_locals c1)) hp s hpf sf /\
      exists v ws, (exists vi, geval G rho ei = Some vi /\
        match vl with GL xs => foldr_go G rho eb vi xs = Some v | _ => False end) /\
        stf = rev ws ++ st /\ fsR a0 b0 (mem_bytes (s_mem sf)) hpf ta ws v).
Proof.
  intros L db Gs Rs ei eb c1 c2 c7 c8 te ti ta tb ci cb kp kn kc ke ka Ekp Ekn Ekc Eke Eka
    Si Fi Wci X27 L7 Sb Fb Su1 Su2.
  pose proof (proj1 Si) as X2. pose proof (proj1 Sb) as X8.
  intros M F G rho s st hp cE a0 b0 vl wsl He Hi R1.
  assert (He7 : ext c7 cE) by (eapply ext_trans; [exact X8 | exact He]).
  assert (He2 : ext c2 cE) by (eapply ext_trans; [exact X27 | exact He7]).
  assert (He1 : ext c1 cE) by (eapply ext_trans; [exact X2 | exact He2]).
  assert (L01 : (length (c_locals c1) <= length (c_locals c1))%nat) by lia.
  assert (L12 : (length (c_locals c1) <= length (c_locals c2))%nat) by (apply ext_length, X2).
  assert (L7' : length (c_locals c7) = (ka + nflat ta)%nat) by (rewrite L7, !length_app, Eka; unfold nflat; cbn; lia).
  set (n0 := length (c_locals c1)) in *.
  assert (Ty : forall k, (kp <= k < ke)%nat -> forall ls, map typeof ls = c_locals cE ->
                 exists w, nth_error ls k = Some w /\ typeof w = I32).
  { intros k Hk ls T. apply (loc_at ls c7 cE k I32 T He7). rewrite L7, nth_error_app2 by lia.
    rewrite <- Ekp. destruct (k - kp)%nat as [|[|[|j]]] eqn:Ej; [reflexivity | reflexivity | reflexivity | lia]. }
  assert (Lke : c_locals c7 = (c_locals c2 ++ [I32; I32; I32]) ++ flat te ++ flat ta) by (rewrite L7, <- app_assoc; reflexivity).
  assert (Eke' : ke = length (c_locals c2 ++ [I32; I32; I32])) by (rewrite length_app; cbn; lia).
  assert (Lka : c_locals c7 = (c_locals c2 ++ [I32; I32; I32] ++ flat te) ++ flat ta ++ [])
    by (rewrite L7, app_nil_r, <- !app_assoc; reflexivity).
  assert (Eka' : ka = length (c_locals c2 ++ [I32; I32; I32] ++ flat te))
    by (rewrite !length_app, Eka; unfold nflat; cbn; lia).
  (* the array *)
  pose proof (proj1 (proj2 (proj1 Hi))) as T1.
  assert (Gr1 : grown n0 hp s hp s).
  { apply grown_refl. exact (minv_arena _ _ _ _ _ _ _ _ _ _ _ (proj1 Hi)). }
  set (s1 := s) in *.
  set (hp1 := hp) in *.
  destruct wsl as [|[p|?] [|[cnt|?] [|]]]; destruct vl; cbn [fsR] in R1; try contradiction.
  rename l into xs. destruct R1 as [Hp [Hc32 [[Ecnt _] [Hin Hel]]]]. subst cnt. cbn [rev app].
  destruct (Ty kn ltac:(lia) _ T1) as [w1 [Ew1 Tw1]].
  apply (wp_lset' M _ kn _ s1 _ _ (V32 (Z.of_nat (length xs))) w1 Ew1 ltac:(rewrite Tw1; reflexivity)).
  set (s1a := setl s1 kn (V32 (Z.of_nat (length xs)))).
  assert (T1a : map typeof (s_locals s1a) = c_locals cE)
    by (apply (typeof_setl' _ _ _ w1); [exact Ew1 | rewrite Tw1; reflexivity | exact T1]).
  destruct (Ty kp ltac:(lia) _ T1a) as [w1' [Ew1' Tw1']].
  apply (wp_lset' M _ kp _ s1a _ _ (V32 p) w1' Ew1' ltac:(rewrite Tw1'; reflexivity)).
  set (s1b := setl s1a kp (V32 p)).
  assert (T1b : map typeof (s_locals s1b) = c_locals cE)
    by (apply (typeof_setl' _ _ _ w1'); [exact Ew1' | rewrite Tw1'; reflexivity | exact T1a]).
  assert (Gr1b : grown n0 hp s hp1 s1b).
  { eapply grown_then_setl; [eapply grown_then_setl; [exact Gr1 | lia | exact Ew1] | lia | exact Ew1']. }
  assert (Kn1 : lv s1b kn (V32 (Z.of_nat (length xs)))).
  { apply lv_setl_ne; [eapply lv_setl_same; exact Ew1 | lia | eapply lv_length; exact Ew1']. }
  assert (Kp1 : lv s1b kp (V32 p)) by (eapply lv_setl_same; exact Ew1').
  pose proof (fpreR_after _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hi L01 T1b Gr1b) as Hi1.
  (* the initial value *)
  apply wp_app. apply (full_run _ _ _ _ _ _ _ _ _ M F G rho _ st hp1 cE a0 b0 _ Fi He2 Hi1 Wci).
  intros s2 hp2 vi wsi T2 Gr2 Ab2 Ei R2.
  apply (fsR_sub _ _ _ _ _ _ _ _ Su1) in R2.
  assert (Kn2 : lv s2 kn (V32 (Z.of_nat (length xs)))) by (eapply above_lv; [exact Ab2 | lia | exact Kn1]).
  assert (Kp2 : lv s2 kp (V32 p)) by (eapply above_lv; [exact Ab2 | lia | exact Kp1]).
  assert (Gr2' : grown n0 hp s hp2 s2) by (apply (grown_trans n0 (length (c_locals c1)) _ _ _ _ _ _ ltac:(lia) Gr1b Gr2)).
  assert (Rxs2 : fsR a0 b0 (mem_bytes (s_mem s2)) hp2 (YV te) [V32 p; V32 (Z.of_nat (length xs))] (GL xs)).
  { eapply fsR_mono; [exact (proj2 (proj2 (proj2 Gr2))) |]. cbn [fsR]. split; [exact Hp |]. split; [exact Hc32 |]. split; [split; [reflexivity | lia] |]. auto. }
  apply wp_app. rewrite Eka'.
  apply (wp_store_accR M _ a0 b0 c7 cE _ ta [] wsi vi s2 st hp2 _ T2 He7 Lka R2).
  rewrite <- Eka'. intros ls3 T3 O3 G3. cbv beta.
  set (body_rest := [ILocalGet kp; ILocalGet kn; IConst I32 (Z.of_N (msize te)); IBin I32 BMul; IBin I32 BAdd;
                     ILocalSet kc] ++ load_at kc 0 te ++ set_vars ke (nflat te) ++ cb ++ set_vars ka (nflat ta)).
  match goal with |- context [ILoop None ?loopbody] =>
    replace loopbody with ([ILocalGet kn; IEqz I32; IBrIf 1;
                      ILocalGet kn; IConst I32 1; IBin I32 BSub; ILocalSet kn] ++ body_rest ++ [IBr 0])
      by (unfold body_rest; cbn; rewrite <- !app_assoc; reflexivity) end.
  change (IBlock None [ILoop None ?loopbody]) with (loop loopbody).
  assert (Hn : Z.of_nat (length xs) < 2 ^ 32) by lia.
  apply (wp_down_loop M kn (length xs) body_rest
           (fun j s' => exists acc hp', foldr_go G rho eb vi (skipn (length xs - j) xs) = Some acc /\
              map typeof (s_locals s') = c_locals cE /\ grown n0 hp s hp' s' /\
              gfl a0 b0 (mem_bytes (s_mem s')) hp' (s_locals s') ta ka acc /\
              fsR a0 b0 (mem_bytes (s_mem s')) hp' (YV te) [V32 p; V32 (Z.of_nat (length xs))] (GL xs) /\
              lv s' kp (V32 p))
           F (with_locals s2 ls3) st (get_vars ka (nflat ta)) _ Hn).
  - (* one round: element [k] *)
    intros F' j s' Hj [acc [hp' [Ef [Ts [Grs [Gls [Rxs Kp']]]]]]] Kn'.
    set (k := (length xs - S j)%nat).
    destruct (nth_error xs k) as [x|] eqn:Hx; [| apply nth_error_None in Hx; unfold k in Hx; lia].
    destruct (grown_arena _ _ _ _ _ Grs) as [g' [_ [Hle [_ [H32 _]]]]].
    pose proof Rxs as Rxs0. destruct Rxs0 as [_ [_ [_ [Hin' Hel']]]]. unfold inb in Hin'.
    assert (Hkx : (N.of_nat k * msize te <= msize te * N.of_nat (length xs))%N).
    { rewrite N.mul_comm. apply N.mul_le_mono_l. unfold k. lia. }
    set (s'' := setl s' kn (V32 (Z.of_nat k))).
    assert (Ts'' : map typeof (s_locals s'') = c_locals cE) by (apply (typeof_setl' _ _ _ _ _ Kn'); [reflexivity | exact Ts]).
    assert (Kn'' : lv s'' kn (V32 (Z.of_nat k))) by (eapply lv_setl_same; exact Kn').
    assert (Kp'' : lv s'' kp (V32 p)) by (apply lv_setl_ne; [exact Kp' | lia | eapply lv_length; exact Kn']).
    destruct (Ty kc ltac:(lia) _ Ts'') as [wc [Ewc Twc]].
    apply (wp_elem_addr M _ kp kn kc p (Z.of_nat k) (Z.of_N (msize te)) wc _ s'' [] _ Kp'' Kn'' Ewc Twc ltac:(lia)).
    set (q := p + Z.of_nat k * Z.of_N (msize te)).
    set (s3 := setl s'' kc (V32 q)).
    assert (Kc3 : lv s3 kc (V32 q)) by (eapply lv_setl_same; exact Ewc).
    assert (Hrx : relt a0 b0 (mem_bytes (s_mem s3)) hp' te (rR a0 b0 (mem_bytes (s_mem s3)) hp' te) (Z.to_N q + 0) x).
    { replace (Z.to_N q + 0)%N with (Z.to_N p + N.of_nat k * msize te)%N by (unfold q; lia).
      exact (elems_nth _ _ _ _ _ _ Hel' Hx). }
    apply (wp_load_atR_elt M _ kc q 0 te x s3 [] _ _ hp' a0 b0 Kc3 ltac:(unfold q; lia) ltac:(unfold q; lia) Hle H32 Hrx).
    intros wsx Rx.
    assert (T3r : map typeof (s_locals s3) = c_locals cE) by (apply (typeof_setl' _ _ _ _ _ Ewc); [rewrite Twc; reflexivity | exact Ts'']).
    apply wp_app. rewrite Eke'.
    apply (wp_store_accR M _ a0 b0 c7 cE _ te (flat ta) wsx x s3 [] hp' _ T3r He7 Lke Rx).
    rewrite <- Eke'. intros ls4 T4 O4 G4. cbv beta.
    set (s4 := with_locals s3 ls4).
    assert (T4' : map typeof (s_locals s4) = c_locals cE) by (unfold s4; cbn [s_locals with_locals]; rewrite T4; exact T3r).
    assert (Gr4 : grown n0 hp s hp' s4).
    { apply grown_then_locals; [| intros i0 Hi0; apply O4; lia].
      eapply grown_then_setl; [eapply grown_then_setl; [exact Grs | lia | exact Kn'] | lia | exact Ewc]. }
    assert (Gacc : gfl a0 b0 (mem_bytes (s_mem s4)) hp' (s_locals s4) ta ka acc).
    { apply (gfl_frame _ _ _ _ (s_locals s')); [exact Gls |]. intros i0 Hi0. unfold s4. cbn [s_locals with_locals].
      rewrite O4 by lia. unfold s3, s'', setl. cbn [s_locals with_locals].
      rewrite nth_error_lset1_other; [| eapply (lv_length s''); exact Ewc | lia].
      apply nth_error_lset1_other; [eapply lv_length; exact Kn' | lia]. }
    assert (Kp4 : lv s4 kp (V32 p)).
    { unfold lv, s4. cbn [s_locals with_locals]. rewrite O4 by lia. apply lv_setl_ne; [exact Kp'' | lia | eapply lv_length; exact Ewc]. }
    assert (Kn4 : lv s4 kn (V32 (Z.of_nat k))).
    { unfold lv, s4. cbn [s_locals with_locals]. rewrite O4 by lia. apply lv_setl_ne; [exact Kn'' | lia | eapply lv_length; exact Ewc]. }
    assert (Hb0 : fpreR a0 b0 L db M cE Gs Rs G rho n0 hp' s4) by (eapply fpreR_after; [exact Hi | lia | exact T4' | exact Gr4]).
    assert (Hib : fpreR a0 b0 L db M cE Gs ((te, ke) :: (ta, ka) :: Rs) G (x :: acc :: rho) (length (c_locals c7)) hp' s4).
    { apply (fpreR_cons _ _ _ _ _ _ _ _ _ _ (length (c_locals c7))); [| exact G4 | lia | lia].
      apply (fpreR_cons _ _ _ _ _ _ _ _ _ _ n0); [exact Hb0 | exact Gacc | lia | lia]. }
    apply wp_app. eapply wp_mono; [| apply (Fb M F' G (x :: acc :: rho) s4 [] hp' cE a0 b0 He Hib)].
    intros s5 st5 [T5 [hp5 [Gr5 [vb [wsb [Evb [-> Rb]]]]]]].
    apply (fsR_sub _ _ _ _ _ _ _ _ Su2) in Rb.
    rewrite Eka'. apply (wp_store_accR M _ a0 b0 c7 cE _ ta [] wsb vb s5 [] hp5 _ T5 He7 Lka Rb).
    rewrite <- Eka'. intros ls6 T6 O6 G6. cbv beta.
    assert (F5 : frame (length (c_locals c7)) (s_locals s4) (s_locals s5)) by exact (proj1 Gr5).
    split.
    + exists vb, hp5. split.
      { rewrite (foldr_go_skipn G rho eb vi xs k x Hx). replace (S k) with (length xs - j)%nat by (unfold k; lia).
        rewrite Ef. exact Evb. }
      split; [cbn [s_locals with_locals]; rewrite T6; exact T5 |].
      split; [apply grown_then_locals; [exact (grown_trans n0 (length (c_locals c7)) _ _ _ _ _ _ ltac:(lia) Gr4 Gr5) | intros i0 Hi0; apply O6; lia] |].
      split; [exact G6 |].
      split; [eapply fsR_mono; [exact (proj2 (proj2 (proj2 Gr5))) | exact Rxs] |].
      unfold lv. cbn [s_locals with_locals]. rewrite O6 by lia. eapply lv_frame; [exact F5 | lia | exact Kp4].
    + unfold lv. cbn [s_locals with_locals]. rewrite O6 by lia. eapply lv_frame; [exact F5 | lia | exact Kn4].
  - (* before the first round *)
    exists vi, hp2. split; [rewrite Nat.sub_0_r; apply foldr_go_all |].
    split; [cbn [s_locals with_locals]; rewrite T3; exact T2 |].
    split; [apply grown_then_locals; [exact Gr2' | intros i0 Hi0; apply O3; lia] |].
    split; [exact G3 |]. split; [exact Rxs2 |].
    unfold lv. cbn [s_locals with_locals]. rewrite O3 by lia. exact Kp2.
  - unfold lv. cbn [s_locals with_locals]. rewrite O3 by lia. exact Kn2.
  - (* after the last round *)
    intros sf [acc [hpf [Ef [Tf [Grf [Gf _]]]]]].
    unfold gfl in Gf. rewrite <- (app_nil_r (get_vars ka (nflat ta))).
    apply wp_get_slice; [exact (rflat_length _ _ _ _ _ (fsR_rflat _ _ _ _ _ _ _ Gf)) |].
    apply wp_nil. split; [exact Tf |]. exists hpf. split; [exact Grf |].
    exists acc, (lslice (s_locals sf) ka (nflat ta)). split; [| auto].
    exists vi. split; [exact Ei |]. rewrite Nat.sub_diag in Ef. exact Ef.
Qed.

Timeout 300 Print Assumptions foldv_tail_simR.
