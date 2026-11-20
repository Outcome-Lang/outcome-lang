(** * Footprint preservation for scalar array maps. *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Order Expr Plan Gir WasmSub GirWasm GirWasmAlloc GirWasmProof GirWasmFrag GirWasmMem
  GirWasmSim GirWasmPrim GirWasmLoop GirWasmLoopSim GirWasmMap GirWasmFoot GirWasmRFoot GirWasmRFootMem GirWasmRFootSim GirWasmRFootCons GirWasmRFootLoop.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 20.

Lemma scalar_not_flat : forall t, is_scalar t = true -> flat_row t = false.
Proof. intros t H. destruct t; try discriminate H; reflexivity. Qed.

Lemma elems_scalar_aboveR : forall t a b m lim sz p xs,
  is_scalar t = true -> (b <= p)%N -> elems (rmem m lim t) sz p xs ->
  elems (rR a b m lim t) sz p xs.
Proof.
  intros t a b m lim sz p xs Sc. revert p.
  induction xs as [|x xs IH]; intros p Hb H; cbn [elems] in *; [exact I |].
  destruct H as [Hx Hxs]. split.
  - destruct t; cbn [is_scalar] in Sc; try discriminate;
      destruct x; cbn [rmem rR] in *; try contradiction; try exact I;
      (split; [exact Hx | apply outs_above; exact Hb]).
  - apply IH; [lia | exact Hxs].
Qed.

Lemma gfl_YU : forall a b m lim ls k, gfl a b m lim ls YU k GU.
Proof. intros. unfold gfl, lslice, nflat. cbn. exact I. Qed.

Lemma map_loopR : forall L db M cE Gs Rs G rho n0 kf F s0 st d n th kn ki kd kq kv kb ka tx kx pre ch c9 c10 c11
    (arg : nat -> gv) h a0 b0,
  is_scalar th = true ->
  sim L db Gs ((tx, kx) :: (YU, ka) :: Rs) h c9 th ch c10 ->
  simFullR L db Gs ((tx, kx) :: (YU, ka) :: Rs) h c9 th ch c10 ->
  ext c10 cE -> ext c11 cE -> c_locals c11 = c_locals c10 ++ flat th ++ [] -> kv = length (c_locals c10) ->
  ki = S kn -> kd = S ki -> kq = S kd -> kb = S kq -> (n0 <= kf)%nat -> (kf <= kn)%nat -> (kb < length (c_locals c9))%nat ->
  nth_error (c_locals cE) ki = Some I32 -> nth_error (c_locals cE) kd = Some I32 -> nth_error (c_locals cE) kq = Some I32 ->
  nth_error (c_locals cE) kb = Some I64 ->
  fpreR a0 b0 L db M cE Gs Rs G rho n0 d s0 -> lv s0 kn (V32 (Z.of_nat n)) -> Z.of_nat n < 2 ^ 32 ->
  (forall F' j s' hp', (j < n)%nat -> map typeof (s_locals s') = c_locals cE -> grown kf d s0 hp' s' ->
     fpreR a0 b0 L db M cE Gs Rs G rho n0 hp' s' ->
     lv s' ki (V32 (Z.of_nat j)) -> lv s' kn (V32 (Z.of_nat n)) -> lv s' kd (V32 (Z.of_N d)) ->
     wp M (exec F' M) pre s' []
       (fun s'' st'' => st'' = [] /\ s_mem s'' = s_mem s' /\ s_globals s'' = s_globals s' /\
          map typeof (s_locals s'') = c_locals cE /\ frame kf (s_locals s') (s_locals s'') /\
          lv s'' ki (V32 (Z.of_nat j)) /\ lv s'' kn (V32 (Z.of_nat n)) /\ lv s'' kd (V32 (Z.of_N d)) /\
          fpreR a0 b0 L db M cE Gs ((tx, kx) :: (YU, ka) :: Rs) G (arg j :: GU :: rho) (length (c_locals c9)) hp' s'')) ->
  wp M (exec F M) (map_code th kn ki kd kq kv kb pre ch) s0 st
    (fun s' st' => map typeof (s_locals s') = c_locals cE /\ exists hp' vs, grown kf d s0 hp' s' /\
       st' = [V32 (Z.of_nat n); V32 (Z.of_N d)] ++ st /\ length vs = n /\
       (forall i v, nth_error vs i = Some v -> geval G (arg i :: GU :: rho) h = Some v) /\
       fsR a0 b0 (mem_bytes (s_mem s')) hp' (YV th) [V32 (Z.of_N d); V32 (Z.of_nat n)] (GL vs)).
Proof.
  intros L db M cE Gs Rs G rho n0 kf F s0 st d n th kn ki kd kq kv kb ka tx kx pre ch c9 c10 c11 arg h a0 b0
    Sc Sh Fh He10 He11 L11 Ekv Eki Ekd Ekq Ekb Ln0 Lkf Lkb Ti Td Tq Tb Hi0 Kn0 Hn32 HPre.
  pose proof (ext_length _ _ (proj1 Sh)) as L9.
  pose proof (minv_types _ _ _ _ _ _ _ _ _ _ _ (proj1 Hi0)) as T0.
  pose proof (minv_arena _ _ _ _ _ _ _ _ _ _ _ (proj1 Hi0)) as A0.
  pose proof (mod_ok_alloc _ _ _ (minv_mod _ _ _ _ _ _ _ _ _ _ _ (proj1 Hi0))) as Hal.
  pose proof (scalar_msize th Sc) as Hsz.
  pose proof A0 as [g0 [_ [_ [_ [Hd32 _]]]]].
  unfold map_code.
  (* the size *)
  destruct (loc_typ _ _ kb I64 T0 Tb) as [wb [Eb Tb']]. destruct (loc_typ _ _ kq I32 T0 Tq) as [wq [Eq Tq']].
  apply (wp_map_size M _ kn kb kq n (Z.of_N (msize th)) s0 st _ _ wb wq Kn0 Hn32 ltac:(lia) Eb Tb' Eq Tq' ltac:(lia)).
  intros Hsm.
  set (s1 := setl (setl s0 kb (V64 (Z.of_nat n * Z.of_N (msize th)))) kq (V32 (Z.of_nat n * Z.of_N (msize th)))).
  assert (T1 : map typeof (s_locals s1) = c_locals cE).
  { apply (typeof_setl' _ _ _ wq); [apply lv_setl_ne; [exact Eq | lia | eapply lv_length; exact Eb] | rewrite Tq'; reflexivity |].
    apply (typeof_setl' _ _ _ wb); [exact Eb | rewrite Tb'; reflexivity | exact T0]. }
  assert (Kq1 : nth_error (s_locals s1) kq = Some (V32 (Z.of_N (N.of_nat n * msize th)))).
  { replace (Z.of_N (N.of_nat n * msize th)) with (Z.of_nat n * Z.of_N (msize th)) by lia.
    apply (lv_setl_same _ _ _ wq). apply lv_setl_ne; [exact Eq | lia | eapply lv_length; exact Eb]. }
  (* the allocation *)
  apply wp_app.
  destruct (loc_typ _ _ kd I32 T1 Td) as [wd [Ed Td']].
  apply (alloc_dyn_wp M F s1 _ kq kd (N.of_nat n * msize th) d wd _ Hal A0 ltac:(lia) Kq1 ltac:(lia) Ed Td').
  intros s2 L2 A2 Tg2 Sb2.
  assert (T2 : map typeof (s_locals s2) = c_locals cE).
  { rewrite L2. rewrite (typeof_lset _ _ (V32 (Z.of_N d)) wd Ed ltac:(rewrite Td'; reflexivity)). exact T1. }
  assert (Kd2 : lv s2 kd (V32 (Z.of_N d))) by (unfold lv; rewrite L2; apply nth_error_lset1_same; eapply lv_length; exact Ed).
  assert (Kn2 : lv s2 kn (V32 (Z.of_nat n))).
  { unfold lv. rewrite L2. rewrite nth_error_lset1_other; [| eapply lv_length; exact Ed | lia].
    apply lv_setl_ne; [apply lv_setl_ne; [exact Kn0 | lia | eapply lv_length; exact Eb] | lia |].
    eapply lv_length; apply lv_setl_ne; [exact Eq | lia | eapply lv_length; exact Eb]. }
  assert (Gr2 : grown kf d s0 (d + N.of_nat n * msize th) s2).
  { split; [| split; [exact Tg2 | split; [exact A2 | split; [| lia]]]].
    - intros i Hi. rewrite L2. rewrite nth_error_lset1_other; [| eapply lv_length; exact Ed | lia].
      unfold s1, setl. cbn [s_locals with_locals].
      rewrite !nth_error_lset1_other by (rewrite ?lset1_length; first [lia | eapply lv_length; first [exact Eq | exact Eb]]).
      reflexivity.
    - intros x Hx. rewrite Sb2 by exact Hx. reflexivity. }
  (* the counter *)
  cbn [app]. apply wp_cons. cbn [step exec_basic mkval]. change (wrap I32 0) with 0.
  destruct (loc_typ _ _ ki I32 T2 Ti) as [wi [Ei Ti']].
  apply (wp_lset' M _ ki _ s2 _ _ (V32 0) wi Ei ltac:(rewrite Ti'; reflexivity)).
  set (s3 := setl s2 ki (V32 0)).
  set (body_rest := pre ++ ch ++ set_vars kv (nflat th) ++
                    [ILocalGet kd; ILocalGet ki; IConst I32 (Z.of_N (msize th)); IBin I32 BMul; IBin I32 BAdd; ILocalSet kq] ++
                    store_at kq 0 th kv).
  match goal with |- context [ILoop None ?b0] =>
    replace b0 with ([ILocalGet ki; ILocalGet kn; IRel I32 REq; IBrIf 1] ++ body_rest ++
                     [ILocalGet ki; IConst I32 1; IBin I32 BAdd; ILocalSet ki; IBr 0])
      by (unfold body_rest; cbn; rewrite <- !app_assoc; reflexivity) end.
  change (IBlock None [ILoop None ?b0]) with (loop b0).
  apply (wp_up_loop M ki kn n body_rest
           (fun j s => exists hp' vs, length vs = j /\
              (forall i v, nth_error vs i = Some v -> geval G (arg i :: GU :: rho) h = Some v) /\
              map typeof (s_locals s) = c_locals cE /\ grown kf d s0 hp' s /\ (d + N.of_nat n * msize th <= hp')%N /\
              elems (rmem (mem_bytes (s_mem s)) hp' th) (msize th) d vs /\
              lv s kd (V32 (Z.of_N d)) /\ lv s kn (V32 (Z.of_nat n)))
           F s3 st [ILocalGet kd; ILocalGet kn] _ Hn32 ltac:(lia)).
  - (* round [j] *)
    intros F' j s' Hj [hp' [vs [Lvs [Gvs [Ts [Grs [Hle [Els [Kd' _]]]]]]]]] Ki' Kn'.
    pose proof (grown_arena _ _ _ _ _ Grs) as As.
    pose proof As as [g' [_ [Hms [_ [H32 _]]]]].
    assert (Hi' : fpreR a0 b0 L db M cE Gs Rs G rho n0 hp' s')
      by (eapply fpreR_after; [exact Hi0 | lia | exact Ts | eapply grown_mono; [exact Ln0 | exact Grs]]).
    unfold body_rest. apply wp_app. eapply wp_mono; [| apply (HPre F' j s' hp' Hj Ts Grs Hi' Ki' Kn' Kd')].
    intros s'' st'' [-> [Me [Ge [T'' [Fr'' [Ki'' [Kn'' [Kd'' Hib]]]]]]]].
    apply wp_app. eapply wp_mono; [| apply (Fh M F' G (arg j :: GU :: rho) s'' [] hp' cE a0 b0 He10 Hib)].
    intros s5 st5 [T5 [hp5 [Gr5 [v [wsb [Ev [-> Rb]]]]]]]. apply fsR_rflat in Rb.
    pose proof (grown_arena _ _ _ _ _ Gr5) as A5.
    pose proof A5 as [g5 [_ [Hms5 [_ [H325 _]]]]].
    assert (F5 : frame (length (c_locals c9)) (s_locals s'') (s_locals s5)) by exact (proj1 Gr5).
    assert (Mo5 : mono (mem_bytes (s_mem s'')) (mem_bytes (s_mem s5)) hp' hp5) by exact (proj2 (proj2 (proj2 Gr5))).
    assert (L910 : (length (c_locals c9) <= kv)%nat) by lia.
    apply wp_app. rewrite Ekv.
    apply (wp_store_acc M _ c11 cE (c_locals c10) th [] wsb v s5 [] hp5 _ T5 He11 L11 Rb).
    rewrite <- Ekv. intros ls6 T6 O6 G6. cbv beta.
    set (s6 := with_locals s5 ls6).
    assert (T6' : map typeof (s_locals s6) = c_locals cE) by (unfold s6; cbn [s_locals with_locals]; rewrite T6; exact T5).
    assert (Lv6 : forall k w, (k < length (c_locals c9))%nat -> lv s'' k w -> lv s6 k w).
    { intros k w Hk Hw. unfold lv, s6. cbn [s_locals with_locals]. rewrite O6 by lia. eapply lv_frame; [exact F5 | exact Hk | exact Hw]. }
    pose proof (Lv6 kd _ ltac:(lia) Kd'') as Kd6. pose proof (Lv6 ki _ ltac:(lia) Ki'') as Ki6. pose proof (Lv6 kn _ ltac:(lia) Kn'') as Kn6.
    destruct (loc_typ _ _ kq I32 T6' Tq) as [wq6 [Eq6 Tq6]].
    assert (Hjn : (N.of_nat j * msize th + msize th <= N.of_nat n * msize th)%N) by nia.
    apply (wp_elem_addr M _ kd ki kq (Z.of_N d) (Z.of_nat j) (Z.of_N (msize th)) wq6 _ s6 [] _ Kd6 Ki6 Eq6 Tq6 ltac:(nia)).
    set (q := Z.of_N d + Z.of_nat j * Z.of_N (msize th)).
    set (s7 := setl s6 kq (V32 q)).
    assert (Eq7 : nth_error (s_locals s7) kq = Some (V32 (Z.of_N (Z.to_N q)))).
    { rewrite Z2N.id by (unfold q; lia). exact (lv_setl_same _ _ _ _ Eq6). }
    assert (Ws7 : lslice (s_locals s7) kv (nflat th) = lslice ls6 kv (nflat th)).
    { apply lslice_ext. intros i Hi. unfold s7, s6, setl. cbn [s_locals with_locals].
      rewrite nth_error_lset1_other; [reflexivity | exact (lv_length _ _ _ Eq6) | lia]. }
    apply (store_at_cont M _ kq 0 th kv s7 [] _ v hp5 (Z.to_N q) hp5 _ Eq7 eq_refl).
    { rewrite Ws7. exact G6. }
    { destruct Mo5 as [_ Hm5]. unfold q. nia. }
    { exact Hms5. }
    { exact H325. }
    intros m' Pg Out Rd. cbv beta.
    assert (Ki7 : lv (with_mem s7 m') ki (V32 (Z.of_nat j))).
    { unfold lv. cbn [s_locals with_mem]. apply lv_setl_ne; [exact Ki6 | lia | eapply lv_length; exact Eq6]. }
    assert (Kn7 : lv (with_mem s7 m') kn (V32 (Z.of_nat n))).
    { unfold lv. cbn [s_locals with_mem]. apply lv_setl_ne; [exact Kn6 | lia | eapply lv_length; exact Eq6]. }
    assert (Kd7 : lv (with_mem s7 m') kd (V32 (Z.of_N d))).
    { unfold lv. cbn [s_locals with_mem]. apply lv_setl_ne; [exact Kd6 | lia | eapply lv_length; exact Eq6]. }
    split; [exact Ki7 |]. split; [exact Kn7 |].
    exists hp5, (vs ++ [v]).
    split; [rewrite length_app; cbn; lia |].
    split.
    { intros i x Hx. destruct (Nat.lt_ge_cases i (length vs)) as [Li | Li].
      - rewrite nth_error_app1 in Hx by exact Li. exact (Gvs i x Hx).
      - rewrite nth_error_app2 in Hx by exact Li. destruct (i - length vs)%nat as [|k] eqn:Ek; cbn in Hx; [| destruct k; discriminate].
        injection Hx as <-. replace i with j by lia. exact Ev. }
    split.
    { apply (typeof_setl' _ ki (V32 (Z.of_nat (S j))) (V32 (Z.of_nat j)) _ Ki7 eq_refl).
      exact (typeof_setl' s6 kq (V32 q) wq6 _ Eq6 ltac:(rewrite Tq6; reflexivity) T6'). }
    split.
    { assert (gr1 : grown kf d s0 hp' s'').
      { eapply (grown_trans kf kf); [lia | exact Grs |].
        split; [exact Fr'' |]. split; [rewrite Ge; reflexivity |].
        split; [rewrite Ge, Me; exact As | rewrite Me; apply mono_refl]. }
      assert (gr2 : grown kf d s0 hp5 s5) by (eapply (grown_trans kf (length (c_locals c9))); [lia | exact gr1 | exact Gr5]).
      assert (gr3 : grown kf d s0 hp5 s6) by (apply grown_then_locals; [exact gr2 | intros i0 Hi00; apply O6; lia]).
      assert (gr4 : grown kf d s0 hp5 s7) by (eapply grown_then_setl; [exact gr3 | lia | exact Eq6]).
      assert (gr5 : grown kf d s0 hp5 (with_mem s7 m')).
      { apply grown_mem; [exact gr4 | exact Pg |]. intros x Hx. apply Out. left. unfold q. lia. }
      eapply grown_then_setl; [exact gr5 | lia | exact Ki7]. }
    split; [eapply N.le_trans; [exact Hle | destruct Mo5; lia] |].
    split.
    { cbn [s_mem with_locals with_mem setl]. apply elems_app1.
      - apply (elems_scalar_ext th (mem_bytes (s_mem s5))); [exact Sc | |].
        + eapply elems_mono_s; [| exact Els]. rewrite <- Me. exact Mo5.
        + intros x Hx. apply Out. left. rewrite Lvs in Hx. unfold q. lia.
      - rewrite Lvs. apply (rmem_bytes th (mem_bytes (s_mem s7)) (mem_bytes m') 0 hp5 _ (lslice (s_locals s7) kv (nflat th)) v).
        + rewrite Ws7. exact (rflat_scalar _ _ _ _ _ _ _ Sc G6).
        + intros x Hx. lia.
        + lia.
        + exact H325.
        + destruct Mo5 as [_ Hm5]. unfold q in *. nia.
        + replace (d + N.of_nat j * msize th)%N with (Z.to_N q + 0)%N by (unfold q; lia). exact Rd. }
    split; apply lv_setl_ne; first [exact Kd7 | exact Kn7 | lia | eapply lv_length; exact Ki7].
  - (* before the first round *)
    exists (d + N.of_nat n * msize th)%N, []. split; [reflexivity |]. split; [intros i v Hv; destruct i; discriminate |].
    split; [apply (typeof_setl' _ _ _ wi); [exact Ei | rewrite Ti'; reflexivity | exact T2] |].
    split; [eapply grown_then_setl; [exact Gr2 | lia | exact Ei] |].
    split; [lia |]. split; [exact I |].
    split; [apply lv_setl_ne; [exact Kd2 | lia | eapply lv_length; exact Ei] |].
    apply lv_setl_ne; [exact Kn2 | lia | eapply lv_length; exact Ei].
  - exact (lv_setl_same _ _ _ _ Ei).
  - apply lv_setl_ne; [exact Kn2 | lia | eapply lv_length; exact Ei].
  - (* after the last round *)
    intros sf [hpf [vs [Lvs [Gvs [Tf [Grf [Hlef [Elsf [Kdf Knf]]]]]]]]].
    pose proof (grown_arena _ _ _ _ _ Grf) as [gf [_ [_ [_ [H32f _]]]]].
    apply wp_lget with (w := V32 (Z.of_N d)); [exact Kdf |].
    apply wp_lget with (w := V32 (Z.of_nat n)); [exact Knf |].
    apply wp_nil. split; [exact Tf |]. exists hpf, vs. split; [exact Grf |]. split; [reflexivity |].
    split; [exact Lvs |]. split; [exact Gvs |].
    cbn [fsR]. rewrite N2Z.id. split; [lia |]. split; [lia |].
    split; [split; [rewrite Lvs; reflexivity | lia] |]. split; [unfold inb; rewrite Lvs; lia |].
    eapply elems_mono; [| eapply elems_scalar_aboveR; [exact Sc | exact (proj1 (proj2 Hi0)) | exact Elsf]].
    intros q x Hq. unfold relt. rewrite (scalar_not_flat _ Sc). exact Hq.
Qed.

Timeout 300 Print Assumptions map_loopR.

Lemma range_map_genR : forall L db Gs Rs lo hi h c c1 c2 c10 c11 c12 tlo thi th clo chi ch klo kk kn ki kd kq kb ka kv,
  klo = length (c_locals c2) -> kk = S klo -> kn = S kk -> ki = S kn -> kd = S ki -> kq = S kd -> kb = S kq ->
  ka = S kb -> kv = length (c_locals c11) ->
  sim L db Gs Rs lo c tlo clo c1 -> sim L db Gs Rs hi c1 thi chi c2 ->
  simFullR L db Gs Rs lo c tlo clo c1 -> simFullR L db Gs Rs hi c1 thi chi c2 ->
  forallb (wbelow (length (c_locals c2))) chi = true ->
  ext c2 c10 -> c_locals c10 = c_locals c2 ++ [I64; I64; I32; I32; I32; I32; I64] ->
  sim L db Gs ((YI, kk) :: (YU, ka) :: Rs) h c10 th ch c11 ->
  simFullR L db Gs ((YI, kk) :: (YU, ka) :: Rs) h c10 th ch c11 ->
  ext c11 c12 -> c_locals c12 = c_locals c11 ++ flat th ++ [] ->
  sub tlo YI = true -> sub thi YI = true -> uses 1 h = false -> is_scalar th = true ->
  simFullR L db Gs Rs (XRange lo hi XNil (XCons h (XVar 1))) c (YV th)
    (clo ++ [ILocalSet klo] ++ chi ++ [ILocalSet kk;
       ILocalGet kk; ILocalGet klo; IBin I64 BSub; IConst I64 0;
       ILocalGet kk; ILocalGet klo; IRel I64 RGtS; ISelect; ILocalTee kb;
       IConst I64 (2 ^ 31); IRel I64 RGeU; IIf None [IUnreachable] [];
       ILocalGet kb; IWrap; ILocalSet kn] ++
     map_code th kn ki kd kq kv kb [ILocalGet klo; ILocalGet ki; IExtendU; IBin I64 BAdd; ILocalSet kk] ch) c12.
Proof.
  intros L db Gs Rs lo hi h c c1 c2 c10 c11 c12 tlo thi th clo chi ch klo kk kn ki kd kq kb ka kv
    Eklo Ekk Ekn Eki Ekd Ekq Ekb Eka Ekv Slo Shi Flo Fhi Wchi X10 L10 Sh Fh X12 L12 Su1 Su2 U Sc.
  pose proof (proj1 Slo) as X1. pose proof (proj1 Shi) as X2. pose proof (proj1 Sh) as X11.
  intros M F G rho s st hp cE a0 b0 He Hi.
  assert (He11 : ext c11 cE) by (eapply ext_trans; [exact X12 | exact He]).
  assert (He10 : ext c10 cE) by (eapply ext_trans; [exact X11 | exact He11]).
  assert (He2 : ext c2 cE) by (eapply ext_trans; [exact X10 | exact He10]).
  assert (He1 : ext c1 cE) by (eapply ext_trans; [exact X2 | exact He2]).
  assert (L01 : (length (c_locals c) <= length (c_locals c1))%nat) by (apply ext_length, X1).
  assert (L12' : (length (c_locals c1) <= length (c_locals c2))%nat) by (apply ext_length, X2).
  assert (L10' : length (c_locals c10) = (ka + 0)%nat) by (rewrite L10, length_app; cbn; lia).
  set (n0 := length (c_locals c)) in *.
  assert (TyE : forall k ty, (klo <= k)%nat -> nth_error [I64; I64; I32; I32; I32; I32; I64] (k - klo) = Some ty ->
                  nth_error (c_locals cE) k = Some ty).
  { intros k ty Hk E. apply (ext_nth c10 cE k ty He10). rewrite L10, nth_error_app2 by lia. rewrite <- Eklo. exact E. }
  assert (Ty : forall k ty, (klo <= k)%nat -> nth_error [I64; I64; I32; I32; I32; I32; I64] (k - klo) = Some ty ->
                 forall ls, map typeof ls = c_locals cE -> exists w, nth_error ls k = Some w /\ typeof w = ty).
  { intros k ty Hk E ls T. apply (loc_typ ls cE k ty T). apply TyE; assumption. }
  (* lo *)
  apply wp_app. apply (full_run0 _ _ _ _ _ _ _ _ _ M F G rho s st hp cE a0 b0 _ Flo He1 Hi).
  intros s1 hp1 vlo wslo T1 Gr1 Elo R1. apply fsR_rflat in R1.
  apply (rflat_sub _ _ _ _ _ _ Su1) in R1. destruct (rflat_YI _ _ _ _ R1) as [lo' [-> [-> Rlo]]]. cbn [rev app].
  destruct (Ty klo I64 ltac:(lia) ltac:(rewrite Nat.sub_diag; reflexivity) _ T1) as [w1 [Ew1 Tw1]].
  apply (wp_lset' M _ klo _ s1 _ _ (V64 (wrap I64 lo')) w1 Ew1 ltac:(rewrite Tw1; reflexivity)).
  set (s1a := setl s1 klo (V64 (wrap I64 lo'))).
  assert (T1a : map typeof (s_locals s1a) = c_locals cE)
    by (apply (typeof_setl' _ _ _ w1); [exact Ew1 | rewrite Tw1; reflexivity | exact T1]).
  assert (Gr1a : grown n0 hp s hp1 s1a) by (eapply grown_then_setl; [exact Gr1 | lia | exact Ew1]).
  assert (Klo1 : lv s1a klo (V64 (wrap I64 lo'))) by exact (lv_setl_same _ _ _ _ Ew1).
  pose proof (fpreR_after _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hi L01 T1a Gr1a) as Hi1.
  (* hi *)
  apply wp_app. apply (full_run _ _ _ _ _ _ _ _ _ M F G rho _ st hp1 cE a0 b0 _ Fhi He2 Hi1 Wchi).
  intros s2 hp2 vhi wshi T2 Gr2 Ab2 Ehi R2. apply fsR_rflat in R2.
  apply (rflat_sub _ _ _ _ _ _ Su2) in R2. destruct (rflat_YI _ _ _ _ R2) as [hi' [-> [-> Rhi]]]. cbn [rev app].
  assert (Klo2 : lv s2 klo (V64 (wrap I64 lo'))) by (eapply above_lv; [exact Ab2 | lia | exact Klo1]).
  assert (Gr2' : grown n0 hp s hp2 s2) by (apply (grown_trans n0 (length (c_locals c1)) _ _ _ _ _ _ ltac:(lia) Gr1a Gr2)).
  (* the count *)
  destruct (Ty kk I64 ltac:(lia) ltac:(replace (kk - klo)%nat with 1%nat by lia; reflexivity) _ T2) as [wk [Ek Tk]].
  destruct (Ty kb I64 ltac:(lia) ltac:(replace (kb - klo)%nat with 6%nat by lia; reflexivity) _ T2) as [wb [Eb Tb]].
  destruct (Ty kn I32 ltac:(lia) ltac:(replace (kn - klo)%nat with 2%nat by lia; reflexivity) _ T2) as [wn [En Tn]].
  apply (wp_range_count M _ klo kk kb kn lo' hi' s2 st _ _ wk wb wn Rlo Rhi Klo2 Ek Tk Eb Tb En Tn
           ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
  intros Hc31. set (N := Z.to_nat (hi' - lo')) in *.
  set (s3 := setl (setl (setl s2 kk (V64 (wrap I64 hi'))) kb (V64 (Z.of_nat N))) kn (V32 (Z.of_nat N))).
  assert (Ek' : lv (setl s2 kk (V64 (wrap I64 hi'))) kb wb) by (apply lv_setl_ne; [exact Eb | lia | eapply lv_length; exact Ek]).
  assert (En' : lv (setl (setl s2 kk (V64 (wrap I64 hi'))) kb (V64 (Z.of_nat N))) kn wn).
  { apply lv_setl_ne; [apply lv_setl_ne; [exact En | lia | eapply lv_length; exact Ek] | lia | eapply lv_length; exact Ek']. }
  assert (T3 : map typeof (s_locals s3) = c_locals cE).
  { apply (typeof_setl' _ _ _ wn); [exact En' | rewrite Tn; reflexivity |].
    apply (typeof_setl' _ _ _ wb); [exact Ek' | rewrite Tb; reflexivity |].
    apply (typeof_setl' _ _ _ wk); [exact Ek | rewrite Tk; reflexivity | exact T2]. }
  assert (Gr3 : grown n0 hp s hp2 s3).
  { eapply grown_then_setl; [eapply grown_then_setl; [eapply grown_then_setl; [exact Gr2' | lia | exact Ek] | lia | exact Ek'] | lia | exact En']. }
  assert (Kn3 : lv s3 kn (V32 (Z.of_nat N))) by exact (lv_setl_same _ _ _ _ En').
  assert (Klo3 : lv s3 klo (V64 (wrap I64 lo'))).
  { apply lv_setl_ne; [| lia | eapply lv_length; exact En'].
    apply lv_setl_ne; [| lia | eapply lv_length; exact Ek'].
    apply lv_setl_ne; [exact Klo2 | lia | eapply lv_length; exact Ek]. }
  pose proof (fpreR_after _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hi (le_n n0) T3 Gr3) as Hi3.
  pose proof (in_range_bounds lo' Rlo) as Blo. pose proof (in_range_bounds hi' Rhi) as Bhi.
  (* the map *)
  eapply wp_mono; [| apply (map_loopR L db M cE Gs Rs G rho n0 kk F s3 st hp2 N th kn ki kd kq kv kb ka YI kk _ ch c10 c11 c12
                             (fun i => GI (lo' + Z.of_nat i)) h a0 b0 Sc Sh Fh He11 He
                             L12 Ekv Eki Ekd Ekq Ekb ltac:(lia) ltac:(lia) ltac:(lia)
                             ltac:(apply TyE; [lia | replace (ki - klo)%nat with 3%nat by lia; reflexivity])
                             ltac:(apply TyE; [lia | replace (kd - klo)%nat with 4%nat by lia; reflexivity])
                             ltac:(apply TyE; [lia | replace (kq - klo)%nat with 5%nat by lia; reflexivity])
                             ltac:(apply TyE; [lia | replace (kb - klo)%nat with 6%nat by lia; reflexivity])
                             Hi3 Kn3 ltac:(lia))].
  2: { (* the element's index into [kk] *)
    intros F' j s' hp' Hj T' Gr' Hi' Ki' Kn' Kd'.
    assert (Klo' : lv s' klo (V64 (wrap I64 lo'))) by (eapply lv_frame; [exact (proj1 Gr') | lia | exact Klo3]).
    apply wp_lget with (w := V64 (wrap I64 lo')); [exact Klo' |].
    apply wp_lget with (w := V32 (Z.of_nat j)); [exact Ki' |].
    apply wp_cons. cbn [step exec_basic]. rewrite (wrap_small I32 (Z.of_nat j)) by (rewrite modulus32; lia).
    apply wp_cons. cbn [step exec_basic as_t eval_bin mkval]. rewrite !wrap_wrap, wrap_add_l, wrap_add_r.
    destruct (Ty kk I64 ltac:(lia) ltac:(replace (kk - klo)%nat with 1%nat by lia; reflexivity) _ T') as [wk' [Ek'' Tk']].
    apply (wp_lset' M _ kk [] s' [] _ (V64 (wrap I64 (lo' + Z.of_nat j))) wk' Ek'' ltac:(rewrite Tk'; reflexivity)).
    apply wp_nil.
    split; [reflexivity |]. split; [reflexivity |]. split; [reflexivity |].
    split; [apply (typeof_setl' _ _ _ wk'); [exact Ek'' | rewrite Tk'; reflexivity | exact T'] |].
    split; [eapply frame_setl; [apply le_n | exact Ek''] |].
    split; [apply lv_setl_ne; [exact Ki' | lia | eapply lv_length; exact Ek''] |].
    split; [apply lv_setl_ne; [exact Kn' | lia | eapply lv_length; exact Ek''] |].
    split; [apply lv_setl_ne; [exact Kd' | lia | eapply lv_length; exact Ek''] |].
    assert (Hr : in_range (lo' + Z.of_nat j) = true) by (apply in_range_iff; lia).
    pose proof (fpreR_setl _ _ _ _ _ _ _ _ _ _ n0 hp' s' kk (V64 (wrap I64 (lo' + Z.of_nat j))) wk' Hi' ltac:(lia) Ek''
                  ltac:(rewrite Tk'; reflexivity)) as Hs.
    apply (fpreR_cons _ _ _ _ _ _ _ _ _ _ (length (c_locals c10)) (length (c_locals c10))); [| apply gfl_YI; [exact Hr | exact (lv_setl_same _ _ _ _ Ek'')] | first [lia | unfold nflat; cbn [flat length]; lia] | lia].
    apply (fpreR_cons _ _ _ _ _ _ _ _ _ _ n0 (length (c_locals c10))); [exact Hs | apply gfl_YU | first [lia | unfold nflat; cbn [flat length]; lia] | lia]. }
  intros sf stf [Tf [hpf [vs [Grf [-> [Lvs [Gvs Rf]]]]]]].
  split; [exact Tf |]. exists hpf.
  split; [eapply (grown_trans n0 kk); [lia | exact Gr3 | exact Grf] |].
  exists (GL vs), [V32 (Z.of_N hp2); V32 (Z.of_nat N)]. split; [| split; [reflexivity | exact Rf]].
  rewrite geval_range, Elo, Ehi. cbn [geval].
  unfold N in *. rewrite (range_go_map G rho h lo' hi' vs U Lvs Gvs _ (le_n _)), Nat.sub_diag. reflexivity.
Qed.

Timeout 300 Print Assumptions range_map_genR.

(** ** [XFoldR]'s map over an input array, from its pieces *)

Lemma foldv_map_genR : forall L db Gs Rs el h c c1 c9 c10 c11 te th cl ch kp kn ki kd kq kb ke ka kv,
  kp = length (c_locals c1) -> kn = S kp -> ki = S kn -> kd = S ki -> kq = S kd -> kb = S kq -> ke = S kb ->
  ka = (ke + nflat te)%nat -> kv = length (c_locals c10) ->
  sim L db Gs Rs el c (YV te) cl c1 ->
  simFullR L db Gs Rs el c (YV te) cl c1 ->
  ext c1 c9 -> c_locals c9 = (c_locals c1 ++ [I32; I32; I32; I32; I32; I64]) ++ flat te ++ [] ->
  sim L db Gs ((te, ke) :: (YU, ka) :: Rs) h c9 th ch c10 ->
  simFullR L db Gs ((te, ke) :: (YU, ka) :: Rs) h c9 th ch c10 ->
  ext c10 c11 -> c_locals c11 = c_locals c10 ++ flat th ++ [] ->
  uses 1 h = false -> is_scalar th = true ->
  simFullR L db Gs Rs (XFoldR el XNil (XCons h (XVar 1))) c (YV th)
    (cl ++ [ILocalSet kn; ILocalSet kp] ++
     map_code th kn ki kd kq kv kb
       ([ILocalGet kp; ILocalGet ki; IConst I32 (Z.of_N (msize te)); IBin I32 BMul; IBin I32 BAdd;
         ILocalSet kq] ++ load_at kq 0 te ++ set_vars ke (nflat te)) ch) c11.
Proof.
  intros L db Gs Rs el h c c1 c9 c10 c11 te th cl ch kp kn ki kd kq kb ke ka kv
    Ekp Ekn Eki Ekd Ekq Ekb Eke Eka Ekv Sl Fl X9 L9 Sh Fh X11 L11 U Sc.
  pose proof (proj1 Sl) as X1. pose proof (proj1 Sh) as X10.
  intros M F G rho s st hp cE a0 b0 He Hi.
  assert (He10 : ext c10 cE) by (eapply ext_trans; [exact X11 | exact He]).
  assert (He9 : ext c9 cE) by (eapply ext_trans; [exact X10 | exact He10]).
  assert (He1 : ext c1 cE) by (eapply ext_trans; [exact X9 | exact He9]).
  assert (L01 : (length (c_locals c) <= length (c_locals c1))%nat) by (apply ext_length, X1).
  assert (L9' : length (c_locals c9) = ka) by (rewrite L9, !length_app, Eka; unfold nflat; cbn; lia).
  set (n0 := length (c_locals c)) in *.
  assert (TyE : forall k ty, (kp <= k)%nat -> nth_error [I32; I32; I32; I32; I32; I64] (k - kp) = Some ty ->
                  nth_error (c_locals cE) k = Some ty).
  { intros k ty Hk E. apply (ext_nth c9 cE k ty He9). rewrite L9, <- app_assoc, nth_error_app2 by lia. rewrite <- Ekp.
    rewrite nth_error_app1; [exact E |]. apply nth_error_Some. congruence. }
  (* the array *)
  apply wp_app. apply (full_run0 _ _ _ _ _ _ _ _ _ M F G rho s st hp cE a0 b0 _ Fl He1 Hi).
  intros s1 hp1 vl wsl T1 Gr1 El R1.
  destruct wsl as [|[p|?] [|[cnt|?] [|]]]; destruct vl; cbn [fsR] in R1; try contradiction.
  rename l into xs. destruct R1 as [Hp [Hc32 Har]].
  pose proof Har as [[Ecnt _] _]. subst cnt. cbn [rev app].
  destruct (loc_typ _ _ kn I32 T1 (TyE kn I32 ltac:(lia) ltac:(replace (kn - kp)%nat with 1%nat by lia; reflexivity))) as [w1 [Ew1 Tw1]].
  apply (wp_lset' M _ kn _ s1 _ _ (V32 (Z.of_nat (length xs))) w1 Ew1 ltac:(rewrite Tw1; reflexivity)).
  set (s1a := setl s1 kn (V32 (Z.of_nat (length xs)))).
  assert (T1a : map typeof (s_locals s1a) = c_locals cE)
    by (apply (typeof_setl' _ _ _ w1); [exact Ew1 | rewrite Tw1; reflexivity | exact T1]).
  destruct (loc_typ _ _ kp I32 T1a (TyE kp I32 ltac:(lia) ltac:(rewrite Nat.sub_diag; reflexivity))) as [w1' [Ew1' Tw1']].
  apply (wp_lset' M _ kp _ s1a _ _ (V32 p) w1' Ew1' ltac:(rewrite Tw1'; reflexivity)).
  set (s1b := setl s1a kp (V32 p)).
  assert (T1b : map typeof (s_locals s1b) = c_locals cE)
    by (apply (typeof_setl' _ _ _ w1'); [exact Ew1' | rewrite Tw1'; reflexivity | exact T1a]).
  assert (Gr1b : grown n0 hp s hp1 s1b).
  { eapply grown_then_setl; [eapply grown_then_setl; [exact Gr1 | lia | exact Ew1] | lia | exact Ew1']. }
  assert (Kn1 : lv s1b kn (V32 (Z.of_nat (length xs)))).
  { apply lv_setl_ne; [eapply lv_setl_same; exact Ew1 | lia | eapply lv_length; exact Ew1']. }
  assert (Kp1 : lv s1b kp (V32 p)) by (eapply lv_setl_same; exact Ew1').
  pose proof (fpreR_after _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hi (le_n n0) T1b Gr1b) as Hi1.
  assert (Rxs1 : fsR a0 b0 (mem_bytes (s_mem s1b)) hp1 (YV te) [V32 p; V32 (Z.of_nat (length xs))] (GL xs))
    by (cbn [fsR]; auto).
  (* the map *)
  eapply wp_mono; [| apply (map_loopR L db M cE Gs Rs G rho n0 kn F s1b st hp1 (length xs) th kn ki kd kq kv kb ka te ke _ ch c9 c10 c11
                             (fun i => nth i xs GU) h a0 b0 Sc Sh Fh He10 He L11 Ekv Eki Ekd Ekq Ekb ltac:(lia) ltac:(lia) ltac:(lia)
                             (TyE ki I32 ltac:(lia) ltac:(replace (ki - kp)%nat with 2%nat by lia; reflexivity))
                             (TyE kd I32 ltac:(lia) ltac:(replace (kd - kp)%nat with 3%nat by lia; reflexivity))
                             (TyE kq I32 ltac:(lia) ltac:(replace (kq - kp)%nat with 4%nat by lia; reflexivity))
                             (TyE kb I64 ltac:(lia) ltac:(replace (kb - kp)%nat with 5%nat by lia; reflexivity))
                             Hi1 Kn1 ltac:(lia))].
  2: { (* element [j] into [ke] *)
    intros F' j s' hp' Hj T' Gr' Hi' Ki' Kn' Kd'.
    assert (Kp' : lv s' kp (V32 p)) by (eapply lv_frame; [exact (proj1 Gr') | lia | exact Kp1]).
    destruct (grown_arena _ _ _ _ _ Gr') as [g' [_ [Hle [_ [H32 _]]]]].
    assert (Rxs' : fsR a0 b0 (mem_bytes (s_mem s')) hp' (YV te) [V32 p; V32 (Z.of_nat (length xs))] (GL xs))
      by (eapply fsR_mono; [exact (proj2 (proj2 (proj2 Gr'))) | exact Rxs1]).
    destruct Rxs' as [_ [_ [_ [Hin' Hel']]]]. unfold inb in Hin'.
    destruct (nth_error xs j) as [x|] eqn:Hx; [| apply nth_error_None in Hx; lia].
    assert (Hkx : (N.of_nat j * msize te + msize te <= msize te * N.of_nat (length xs))%N) by nia.
    destruct (loc_typ _ _ kq I32 T' (TyE kq I32 ltac:(lia) ltac:(replace (kq - kp)%nat with 4%nat by lia; reflexivity))) as [wq [Eq Tq]].
    apply (wp_elem_addr M _ kp ki kq p (Z.of_nat j) (Z.of_N (msize te)) wq _ s' [] _ Kp' Ki' Eq Tq ltac:(lia)).
    set (q := p + Z.of_nat j * Z.of_N (msize te)).
    set (s4 := setl s' kq (V32 q)).
    assert (Kq4 : lv s4 kq (V32 q)) by (eapply lv_setl_same; exact Eq).
    assert (Hrx : relt a0 b0 (mem_bytes (s_mem s4)) hp' te (rR a0 b0 (mem_bytes (s_mem s4)) hp' te) (Z.to_N q + 0) x).
    { replace (Z.to_N q + 0)%N with (Z.to_N p + N.of_nat j * msize te)%N by (unfold q; lia).
      exact (elems_nth _ _ _ _ _ _ Hel' Hx). }
    apply (wp_load_atR_elt M _ kq q 0 te x s4 [] _ _ hp' a0 b0 Kq4 ltac:(unfold q; lia) ltac:(unfold q; lia) Hle H32 Hrx).
    intros wsx Rx.
    assert (T4 : map typeof (s_locals s4) = c_locals cE) by (apply (typeof_setl' _ _ _ wq); [exact Eq | rewrite Tq; reflexivity | exact T']).
    assert (Eke' : ke = length (c_locals c1 ++ [I32; I32; I32; I32; I32; I64])) by (rewrite length_app; cbn; lia).
    rewrite Eke'.
    apply (wp_store_accR M _ a0 b0 c9 cE _ te [] wsx x s4 [] hp' _ T4 He9 L9 Rx).
    rewrite <- Eke'. intros ls5 T5 O5 G5.
    set (s5 := with_locals s4 ls5).
    assert (Fr5 : frame kn (s_locals s') (s_locals s5)).
    { intros i Hi0. unfold s5. cbn [s_locals with_locals]. rewrite O5 by lia. unfold s4, setl. cbn [s_locals with_locals].
      apply nth_error_lset1_other; [eapply lv_length; exact Eq | lia]. }
    assert (Lv5 : forall k w, k <> kq -> (k < ke)%nat -> lv s' k w -> lv s5 k w).
    { intros k w D Hk H. unfold lv, s5. cbn [s_locals with_locals]. rewrite O5 by lia.
      apply lv_setl_ne; [exact H | exact D | eapply lv_length; exact Eq]. }
    cbv beta.
    split; [reflexivity |]. split; [reflexivity |]. split; [reflexivity |].
    split; [unfold s5; cbn [s_locals with_locals]; rewrite T5; exact T4 |].
    split; [exact Fr5 |].
    split; [apply Lv5; [lia | lia | exact Ki'] |]. split; [apply Lv5; [lia | lia | exact Kn'] |].
    split; [apply Lv5; [lia | lia | exact Kd'] |].
    assert (Hs : fpreR a0 b0 L db M cE Gs Rs G rho n0 hp' s5).
    { eapply fpreR_after; [exact Hi' | apply le_n | unfold s5; cbn [s_locals with_locals]; rewrite T5; exact T4 |].
      apply grown_steps; [exact (minv_arena _ _ _ _ _ _ _ _ _ _ _ (proj1 Hi')) | reflexivity | reflexivity |].
      eapply frame_mono; [| exact Fr5]. lia. }
    replace (nth j xs GU) with x by (symmetry; apply nth_error_nth; exact Hx).
    apply (fpreR_cons _ _ _ _ _ _ _ _ _ _ (length (c_locals c9)) (length (c_locals c9))); [| exact G5 | first [lia | unfold nflat; cbn [flat length]; lia] | lia].
    apply (fpreR_cons _ _ _ _ _ _ _ _ _ _ n0 (length (c_locals c9))); [exact Hs | apply gfl_YU | first [lia | unfold nflat; cbn [flat length]; lia] | lia]. }
  intros sf stf [Tf [hpf [vs [Grf [-> [Lvs [Gvs Rf]]]]]]].
  split; [exact Tf |]. exists hpf.
  split; [eapply (grown_trans n0 kn); [lia | exact Gr1b | exact Grf] |].
  exists (GL vs), [V32 (Z.of_N hp1); V32 (Z.of_nat (length xs))]. split; [| split; [reflexivity | exact Rf]].
  rewrite geval_foldr, El. cbn [geval].
  apply (foldr_go_map G rho h xs vs U Lvs Gvs).
Qed.

Timeout 300 Print Assumptions foldv_map_genR.
Timeout 300 Print Assumptions elems_scalar_aboveR.
Timeout 300 Print Assumptions gfl_YU.
