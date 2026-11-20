(** * The footprint companion: blocks (item 8a, F1)

    [blk_ok], [mk_sum_ok], [mk_cell_ok] with [fsR]: a block built at the
    old top [hp >= b] is outside [[a, b)], its payload is [rR] (from the
    [fsR] words stored, [rR_bytes]). Then the constructors and
    destructors of [GirWasmCons] with [simFullR]. *)

From Stdlib Require Import ZArith NArith List Bool Lia.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Order Expr Plan Gir GirFacts WasmSub GirWasm GirWasmAlloc GirWasmProof GirWasmFrag GirWasmMem
  GirWasmSim GirWasmCons GirWasmSimAll GirWasmFoot GirWasmRFoot GirWasmRFootMem GirWasmRFootSim.
Import ListNotations.

Local Open Scope Z_scope.

Local Notation "'do' ' p <- a ; b" := (match a with Some p => b | None => None end)
  (at level 200, p pattern, a at level 100, b at level 200).

Ltac liaR := unfold nflat in *; rewrite ?length_app in *; cbn [length c_locals] in *; lia.

(** ** A block at the old top *)

Lemma blk_okR : forall M run kp k t i z s st ws v hp a b (Q : state -> list val -> Prop),
  nth_error (s_locals s) kp = Some (V32 (Z.of_N hp)) ->
  step M run i s (V32 (Z.of_N hp) :: st) = ONormal s (V32 z :: V32 (Z.of_N hp) :: st) -> 0 <= z < 2 ^ 32 ->
  lslice (s_locals s) k (nflat t) = ws -> fsR a b (mem_bytes (s_mem s)) hp t ws v -> (b <= hp)%N ->
  arena (s_globals s) (s_mem s) (hp + (payload + msize t)) ->
  (forall m', mem_pages m' = mem_pages (s_mem s) -> (forall x, (x < hp)%N -> mem_bytes m' x = mem_bytes (s_mem s) x) ->
     ld (mem_bytes m') hp 4 = z -> rR a b (mem_bytes m') (hp + (payload + msize t)) t (hp + payload) v ->
     Q (with_mem s m') (V32 (Z.of_N hp) :: st)) ->
  wp M run ([ILocalGet kp; i; IStore I32 None 0] ++ store_at kp payload t k ++ [ILocalGet kp]) s st Q.
Proof.
  intros M run kp k t i z [ls g m] st ws v hp a b Q Hkp Hi Hz Hws Hr Hbh A HQ. cbn [s_locals s_globals s_mem] in *.
  pose proof A as [g' [Eg [Hle [H8 [H32 Hpg]]]]]. unfold payload in *.
  cbn [app]. apply wp_lget with (w := V32 (Z.of_N hp)); [exact Hkp |].
  apply wp_cons. rewrite Hi.
  apply wp_store32; [lia | cbn [s_mem]; rewrite N2Z.id; lia |]. rewrite N2Z.id, N.add_0_r.
  set (m1 := mk_mem (write_bytes (mem_bytes m) hp (le_bytes 4 (wrap I32 z))) (mem_pages m)).
  assert (S1 : forall x, (x < hp)%N -> mem_bytes m1 x = mem_bytes m x)
    by (intros x Hx; apply write_bytes_out; left; exact Hx).
  assert (Hr1 : fsR a b (mem_bytes m1) hp t ws v)
    by (eapply fsR_mono; [| exact Hr]; split; [intros x Hx; apply S1, Hx | lia]).
  rewrite <- app_nil_r with (l := store_at kp 8 t k ++ [ILocalGet kp]), <- app_assoc. cbn [app].
  apply wp_app.
  eapply store_at_cont with (p := hp) (lim := (hp + (8 + msize t))%N) (hp := hp) (v := v) (ws := ws).
  - exact Hkp.
  - exact Hws.
  - exact (fsR_rflat _ _ _ _ _ _ _ Hr1).
  - lia.
  - cbn [with_mem s_mem]. unfold m1, mem_size in *. cbn [mem_pages]. lia.
  - exact H32.
  - intros m' Hp' Ho Hrd. cbn [with_mem s_mem s_locals] in *.
    apply wp_lget with (w := V32 (Z.of_N hp)); [exact Hkp |]. apply wp_nil.
    replace (with_mem (with_mem (mk_state ls g m) m1) m') with (with_mem (mk_state ls g m) m') by reflexivity.
    apply HQ.
    + rewrite Hp'. reflexivity.
    + intros x Hx. rewrite Ho by lia. apply S1, Hx.
    + rewrite (ld_ext _ (mem_bytes m1)) by (intros j Hj; apply Ho; lia).
      unfold m1. cbn [mem_bytes]. rewrite ld_write. rewrite (wrap_small I32 z) by (rewrite modulus32; lia).
      apply Z.mod_small. cbn. lia.
    + eapply rR_bytes with (hp := hp); [exact Hr1 | | | | | exact Hrd |].
      * intros x Hx. apply Ho. lia.
      * lia.
      * lia.
      * lia.
      * apply outs_above. lia.
Qed.

Lemma mk_sum_okR : forall tag t c mk c', mk_sum tag t c = (mk, c') -> 0 <= tag < 2 ^ 32 ->
  forall M F s st hp cE ws v a b, ext c' cE -> nth_error (wm_funcs M) 0 = Some alloc ->
    map typeof (s_locals s) = c_locals cE -> arena (s_globals s) (s_mem s) hp ->
    fsR a b (mem_bytes (s_mem s)) hp t ws v -> (b <= hp)%N ->
    wp M (exec F M) mk s (rev ws ++ st) (fun s' st' => map typeof (s_locals s') = c_locals cE /\
      exists hp', grown (length (c_locals c)) hp s hp' s' /\ st' = V32 (Z.of_N hp) :: st /\ (hp < 2 ^ 32)%N /\
        (hp + payload + msize t <= hp')%N /\ ld (mem_bytes (s_mem s')) hp 4 = tag /\
        rR a b (mem_bytes (s_mem s')) hp' t (hp + payload) v).
Proof.
  intros tag t c mk c' H Htag. unfold mk_sum, fresh, fresh_vt in H. cbn [fst snd c_locals c_data c_insts] in H.
  injection H as <- <-.
  set (c1 := mk_cst (c_locals c ++ flat t) (c_data c) (c_insts c)).
  assert (X1 : ext c c1) by apply ext_fresh.
  assert (X2 : ext c1 (mk_cst (c_locals c1 ++ [I32]) (c_data c1) (c_insts c1))) by apply ext_fresh.
  intros M F s st hp cE ws v a b He Hf Ht0 A Hr Hbh.
  pose proof (fsR_rflat _ _ _ _ _ _ _ Hr) as Hr'.
  destruct (fresh_at (s_locals s) c (flat t) cE Ht0 (ext_trans _ _ _ X2 He)) as [Lk Tk].
  apply wp_app.
  apply (wp_bind M (exec F M) (nflat t) (length (c_locals c)) ws s st);
    [exact (rflat_length _ _ _ _ _ Hr') | exact Lk | unfold nflat; rewrite Tk; symmetry; exact (rflat_shape _ _ _ _ _ Hr') |].
  intros ls1 T1 O1 S1.
  destruct (fresh_vt_at ls1 c1 I32 cE ltac:(rewrite T1; exact Ht0) He) as [w [Ew Tw]].
  assert (Hk1 : (length (c_locals c1) < length ls1)%nat) by (apply nth_error_Some; congruence).
  assert (Lc1 : length (c_locals c1) = (length (c_locals c) + nflat t)%nat)
    by (unfold c1, nflat; cbn [c_locals]; rewrite length_app; reflexivity).
  apply wp_app. eapply alloc_into_wp; [exact Hf | exact A | exact Ew | exact Tw |].
  intros s2 Hl2 A2 T2 Sb2.
  eapply blk_okR with (z := tag) (ws := ws) (v := v) (hp := hp).
  - rewrite Hl2. apply nth_error_lset1_same. exact Hk1.
  - cbn [step exec_basic mkval]. rewrite (wrap_small I32 tag) by (rewrite modulus32; lia). reflexivity.
  - exact Htag.
  - rewrite Hl2. rewrite (lslice_frame (length (c_locals c1)) ls1); [exact S1 | apply frame_lset; [unfold c1 in *; cbn [c_locals] in *; lia | exact Hk1] | unfold c1, nflat in *; cbn [c_locals] in *; rewrite ?length_app in *; lia].
  - eapply fsR_mono; [split; [exact Sb2 | lia] | exact Hr].
  - exact Hbh.
  - exact A2.
  - intros m' Hp' Hs' Hld Hrm. cbn [s_locals s_globals s_mem with_locals with_mem] in *.
    pose proof A as [g0 [Eg [Hle [H8 [H32 Hpg]]]]].
    split.
    + rewrite Hl2, (typeof_lset ls1 _ _ w Ew) by (rewrite Tw; reflexivity). rewrite T1. exact Ht0.
    + exists (hp + (payload + msize t))%N. split.
      * split; [| split; [| split]].
        -- intros i Hi. cbn [s_locals with_mem]. rewrite Hl2, nth_error_lset1_other by (exact Hk1 || (unfold c1 in *; cbn [c_locals] in *; rewrite ?length_app in *; lia)). apply O1. lia.
        -- cbn [s_globals with_mem with_locals]. rewrite T2. reflexivity.
        -- eapply arena_pages; [exact A2 | exact Hp'].
        -- split; [intros x Hx; rewrite Hs' by exact Hx; apply Sb2, Hx | lia].
      * split; [reflexivity |]. split; [lia |]. split; [lia |]. split; [exact Hld | exact Hrm].
Qed.

Lemma mk_cell_okR : forall t c mk c', mk_cell t c = (mk, c') ->
  forall M F s st hp cE ws v q a b, ext c' cE -> nth_error (wm_funcs M) 0 = Some alloc ->
    map typeof (s_locals s) = c_locals cE -> arena (s_globals s) (s_mem s) hp ->
    fsR a b (mem_bytes (s_mem s)) hp t ws v -> 0 <= q < 2 ^ 32 -> (b <= hp)%N ->
    wp M (exec F M) mk s (V32 q :: rev ws ++ st) (fun s' st' => map typeof (s_locals s') = c_locals cE /\
      exists hp', grown (length (c_locals c)) hp s hp' s' /\ st' = V32 (Z.of_N hp) :: st /\ (hp < 2 ^ 32)%N /\
        (8 <= hp)%N /\ (hp + payload + msize t <= hp')%N /\ ld (mem_bytes (s_mem s')) hp 4 = q /\
        rR a b (mem_bytes (s_mem s')) hp' t (hp + payload) v).
Proof.
  intros t c mk c' H. unfold mk_cell, fresh, fresh_vt in H. cbn [fst snd c_locals c_data c_insts] in H.
  injection H as <- <-.
  set (c0 := mk_cst (c_locals c ++ [I32]) (c_data c) (c_insts c)).
  set (c1 := mk_cst (c_locals c0 ++ flat t) (c_data c0) (c_insts c0)).
  assert (X0 : ext c c0) by apply ext_fresh.
  assert (X1 : ext c0 c1) by apply ext_fresh.
  assert (X2 : ext c1 (mk_cst (c_locals c1 ++ [I32]) (c_data c1) (c_insts c1))) by apply ext_fresh.
  intros M F s st hp cE ws v q a b He Hf Ht0 A Hr Hq Hbh.
  pose proof (fsR_rflat _ _ _ _ _ _ _ Hr) as Hr'.
  assert (He1 : ext c1 cE) by exact (ext_trans _ _ _ X2 He).
  assert (He0 : ext c0 cE) by exact (ext_trans _ _ _ X1 He1).
  destruct (fresh_vt_at (s_locals s) c I32 cE Ht0 He0) as [w0 [Ew0 Tw0]].
  assert (Hk0 : (length (c_locals c) < length (s_locals s))%nat) by (apply nth_error_Some; congruence).
  assert (Lc0 : length (c_locals c0) = S (length (c_locals c))) by (unfold c0; cbn [c_locals]; rewrite length_app; cbn; lia).
  assert (Lc1 : length (c_locals c1) = (length (c_locals c0) + nflat t)%nat)
    by (unfold c1, nflat; cbn [c_locals]; rewrite length_app; reflexivity).
  apply wp_lset with (w := w0); [exact Ew0 | exact Tw0 |].
  set (s0 := with_locals s (lset (s_locals s) (length (c_locals c)) [V32 q])).
  assert (T0 : map typeof (s_locals s0) = c_locals cE)
    by (unfold s0; cbn [s_locals with_locals]; rewrite (typeof_lset _ _ _ w0 Ew0) by (rewrite Tw0; reflexivity); exact Ht0).
  destruct (fresh_at (s_locals s0) c0 (flat t) cE T0 He1) as [Lk Tk].
  apply wp_app.
  apply (wp_bind M (exec F M) (nflat t) (length (c_locals c0)) ws s0 st);
    [exact (rflat_length _ _ _ _ _ Hr') | exact Lk | unfold nflat; rewrite Tk; symmetry; exact (rflat_shape _ _ _ _ _ Hr') |].
  intros ls1 T1 O1 S1.
  destruct (fresh_vt_at ls1 c1 I32 cE ltac:(rewrite T1; exact T0) He) as [w [Ew Tw]].
  assert (Hk1 : (length (c_locals c1) < length ls1)%nat) by (apply nth_error_Some; congruence).
  assert (Eq1 : nth_error ls1 (length (c_locals c)) = Some (V32 q)).
  { rewrite O1 by liaR. unfold s0. cbn [s_locals with_locals]. apply nth_error_lset1_same, Hk0. }
  apply wp_app. eapply alloc_into_wp; [exact Hf | exact A | exact Ew | exact Tw |].
  intros s2 Hl2 A2 T2 Sb2.
  eapply blk_okR with (z := q) (ws := ws) (v := v) (hp := hp).
  - rewrite Hl2. apply nth_error_lset1_same. exact Hk1.
  - apply step_lget. rewrite Hl2, nth_error_lset1_other by (exact Hk1 || liaR). exact Eq1.
  - exact Hq.
  - rewrite Hl2. rewrite (lslice_frame (length (c_locals c1)) ls1); [exact S1 | apply frame_lset; [liaR | exact Hk1] | liaR].
  - eapply fsR_mono; [split; [exact Sb2 | lia] | exact Hr].
  - exact Hbh.
  - exact A2.
  - intros m' Hp' Hs' Hld Hrm. cbn [s_locals s_globals s_mem with_locals with_mem] in *.
    pose proof A as [g0 [Eg [Hle [H8 [H32 Hpg]]]]].
    split.
    + rewrite Hl2, (typeof_lset ls1 _ _ w Ew) by (rewrite Tw; reflexivity). rewrite T1. exact T0.
    + exists (hp + (payload + msize t))%N. split.
      * split; [| split; [| split]].
        -- intros i Hi. cbn [s_locals with_mem]. rewrite Hl2, nth_error_lset1_other by (exact Hk1 || liaR).
           rewrite O1 by liaR. unfold s0. cbn [s_locals with_locals]. apply nth_error_lset1_other; [exact Hk0 | liaR].
        -- cbn [s_globals with_mem with_locals]. rewrite T2. reflexivity.
        -- eapply arena_pages; [exact A2 | exact Hp'].
        -- split; [intros x Hx; rewrite Hs' by exact Hx; apply Sb2, Hx | lia].
      * split; [reflexivity |]. split; [lia |]. split; [lia |]. split; [lia |]. split; [exact Hld | exact Hrm].
Qed.

(** ** The precondition kept *)

Lemma fpreR_types : forall a b L db M cE Gs Rs G rho n hp s, fpreR a b L db M cE Gs Rs G rho n hp s ->
  map typeof (s_locals s) = c_locals cE.
Proof. intros. apply (minv_types _ _ _ _ _ _ _ _ _ _ _ (fpreR_minv _ _ _ _ _ _ _ _ _ _ _ _ _ H)). Qed.

Lemma fpreR_arena : forall a b L db M cE Gs Rs G rho n hp s, fpreR a b L db M cE Gs Rs G rho n hp s ->
  arena (s_globals s) (s_mem s) hp.
Proof. intros. apply (minv_arena _ _ _ _ _ _ _ _ _ _ _ (fpreR_minv _ _ _ _ _ _ _ _ _ _ _ _ _ H)). Qed.

Lemma fpreR_bh : forall a b L db M cE Gs Rs G rho n hp s, fpreR a b L db M cE Gs Rs G rho n hp s -> (b <= hp)%N.
Proof. intros. apply H. Qed.

Lemma fpreR_setl : forall a b L db M cE Gs Rs G rho n hp s k v w,
  fpreR a b L db M cE Gs Rs G rho n hp s -> (n <= k)%nat -> nth_error (s_locals s) k = Some w -> typeof w = typeof v ->
  fpreR a b L db M cE Gs Rs G rho n hp (with_locals s (lset (s_locals s) k [v])).
Proof.
  intros a b L db M cE Gs Rs G rho n hp s k v w Hi Lk Ew Tw.
  assert (Hk : (k < length (s_locals s))%nat) by (apply nth_error_Some; congruence).
  eapply fpreR_after; [exact Hi | apply le_n | | apply grown_locals; [exact (fpreR_arena _ _ _ _ _ _ _ _ _ _ _ _ _ Hi) | apply frame_lset; [exact Lk | exact Hk]]].
  cbn [s_locals with_locals]. rewrite (typeof_lset _ _ _ w Ew Tw). exact (fpreR_types _ _ _ _ _ _ _ _ _ _ _ _ _ Hi).
Qed.

Lemma fpreR_raise : forall a b L db M cE Gs Rs G rho n n' hp s,
  fpreR a b L db M cE Gs Rs G rho n hp s -> (n <= n')%nat -> fpreR a b L db M cE Gs Rs G rho n' hp s.
Proof.
  intros. eapply fpreR_after; [exact H | exact H0 | exact (fpreR_types _ _ _ _ _ _ _ _ _ _ _ _ _ H) |].
  apply grown_refl, (fpreR_arena _ _ _ _ _ _ _ _ _ _ _ _ _ H).
Qed.

Lemma fpreR_bind_at : forall a b L db M cE Gs Rs G rho n n' hp s t k v ls',
  fpreR a b L db M cE Gs Rs G rho n hp s -> (n <= k)%nat -> (k + nflat t <= n')%nat ->
  map typeof ls' = map typeof (s_locals s) -> frame k (s_locals s) ls' ->
  fsR a b (mem_bytes (s_mem s)) hp t (lslice ls' k (nflat t)) v ->
  fpreR a b L db M cE Gs ((t, k) :: Rs) G (v :: rho) n' hp (with_locals s ls').
Proof.
  intros. eapply fpreR_raise; [eapply fpreR_bind; eauto | exact H1].
Qed.

Lemma fsR_sum : forall a b m lim ta tb ws v, fsR a b m lim (YSum ta tb) ws v ->
  exists p, ws = [V32 p] /\ 0 <= p < 2 ^ 32 /\ sumb (rR a b m lim ta) (rR a b m lim tb) m lim (Z.to_N p) v /\
    outs a b (Z.to_N p) 4.
Proof.
  intros a b m lim ta tb ws v H. destruct ws as [|[p|p] [|]]; destruct v; cbn [fsR] in H; try contradiction;
    destruct H as [[Hp Hs] O]; exists p; auto.
Qed.

Lemma branch_postR : forall M F cE G rho e t0 tx tz c6 n hp s st s2 hp2 vx ws a b,
  jc tx tz = Some t0 -> ext (mk_cst (c_locals c6 ++ flat t0) (c_data c6) (c_insts c6)) cE ->
  (n <= length (c_locals c6))%nat ->
  map typeof (s_locals s2) = c_locals cE -> grown n hp s hp2 s2 ->
  geval G rho e = Some vx -> fsR a b (mem_bytes (s_mem s2)) hp2 tx ws vx ->
  wp M (exec F M) (coerce tx t0 (length (c_locals c6)) ++ set_vars (length (c_locals c6)) (nflat t0)) s2 (rev ws ++ [])
    (fun s3 st3 => st3 = [] /\ wp M (exec F M) (get_vars (length (c_locals c6)) (nflat t0)) s3 st
       (mpostR a b G rho e t0 (c_locals cE) n hp s st)).
Proof.
  intros M F cE G rho e t0 tx tz c6 n hp s st s2 hp2 vx ws a b J He Ln Ht2 Gr2 Ev Rx.
  destruct (fresh_at (s_locals s2) c6 (flat t0) cE Ht2 He) as [Lk Tk].
  pose proof Gr2 as [_ [_ [A2 _]]].
  eapply branch_okR; [exact J | exact Rx | exact A2 | exact Lk | exact Tk |].
  intros ls3 ws3 T3 F3 R3.
  split; [cbn [s_locals with_locals]; rewrite T3; exact Ht2 |]. exists hp2. split.
  - eapply grown_trans; [| exact Gr2 | apply grown_locals; [exact A2 | exact F3]]. exact Ln.
  - exists vx, ws3. auto.
Qed.

(** ** Lists of cells *)

Lemma nil_simR : forall L db, sime_r L db XNil.
Proof.
  intros L db. split; [apply nil_sim |]. intros Gs Rs c t code c' Hc. cbn [cexp] in Hc. injection Hc as <- <- <-.
  apply full_simR. intros M F G rho s st hp cE a b He Hi.
  apply wp_cons. cbn [step exec_basic mkval]. apply wp_nil.
  split; [exact (fpreR_types _ _ _ _ _ _ _ _ _ _ _ _ _ Hi) |].
  exists hp. split; [apply grown_refl, (fpreR_arena _ _ _ _ _ _ _ _ _ _ _ _ _ Hi) |].
  exists (GL []), [V32 0]. split; [reflexivity |]. split; [reflexivity |].
  cbn [fsR cells cellsO]. split; [split; [lia | reflexivity] | exact I].
Qed.

Lemma cons_genR : forall L db Gs Rs eh et e c th ch c1 ttl ct c2 te te' mk c3,
  simFullR L db Gs Rs eh c th ch c1 -> ext c c1 -> simFullR L db Gs Rs et c1 ttl ct c2 -> ext c1 c2 ->
  elem ttl = Some te -> join th te = Some te' -> mk_cell te' c2 = (mk, c3) ->
  (forall G rho x l, geval G rho eh = Some x -> geval G rho et = Some (GL l) -> geval G rho e = Some (GL (x :: l))) ->
  simFullR L db Gs Rs e c (YL te') (ch ++ ct ++ mk) c3.
Proof.
  intros L db Gs Rs h tl e c th ch c1 ttl ct c2 te te' mk c3 W1 X1 W2 X2 Ee J Em Hg.
  destruct (mk_cell_ok te' c2 mk c3 Em) as [X3 _].
  intros M F G rho s st hp cE a b He Hi.
  assert (He2 : ext c2 cE) by (eapply ext_trans; [exact X3 | exact He]).
  assert (He1 : ext c1 cE) by (eapply ext_trans; [exact X2 | exact He2]).
  assert (L01 : (length (c_locals c) <= length (c_locals c1))%nat) by (apply ext_length, X1).
  assert (L12 : (length (c_locals c1) <= length (c_locals c2))%nat) by (apply ext_length, X2).
  apply wp_app. eapply wp_mono; [| apply (W1 M F G rho s st hp cE a b He1 Hi)].
  intros s1 st1 [Ht1 [hp1 [Gr1 [vh [wsh [Evh [-> Rh]]]]]]].
  pose proof (fpreR_after _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hi L01 Ht1 Gr1) as Hi1.
  apply wp_app. eapply wp_mono; [| apply (W2 M F G rho s1 (rev wsh ++ st) hp1 cE a b He2 Hi1)].
  intros s2 st2 [Ht2 [hp2 [Gr2 [vt [wst [Evt [-> Rt]]]]]]].
  pose proof (fpreR_bh _ _ _ _ _ _ _ _ _ _ _ _ _ Hi) as Hbh.
  destruct ttl; cbn [elem] in Ee; try discriminate; [exfalso; exact (fsR_bot _ _ _ _ _ _ Rt) |].
  injection Ee as ->.
  destruct wst as [|[q|q] [|]]; destruct vt; cbn [fsR] in Rt; try contradiction.
  destruct Rt as [[Hq Hcl] Ocl]. cbn [rev app].
  pose proof Gr2 as [_ [_ [A2 Mo2]]]. pose proof Gr1 as [_ [_ [_ Mo1]]].
  assert (Rh2 : fsR a b (mem_bytes (s_mem s2)) hp2 te' wsh vh)
    by (eapply fsR_join; [exact J | eapply fsR_mono; [exact Mo2 | exact Rh]]).
  assert (Hb2 : (b <= hp2)%N) by (destruct Mo1, Mo2; lia).
  eapply wp_mono; [| apply (mk_cell_okR te' c2 mk c3 Em M F s2 st hp2 cE wsh vh q a b He
                               (mod_ok_alloc _ _ _ (minv_mod _ _ _ _ _ _ _ _ _ _ _ (fpreR_minv _ _ _ _ _ _ _ _ _ _ _ _ _ Hi)))
                               Ht2 A2 Rh2 Hq Hb2)].
  intros s3 st3 [Ht3 [hp3 [Gr3 [-> [Hp [H8 [Hb [Hld Hrm]]]]]]]].
  split; [exact Ht3 |]. exists hp3.
  split; [eapply grown_trans; [exact L01 | exact Gr1 | eapply grown_trans; [exact L12 | exact Gr2 | exact Gr3]] |].
  exists (GL (vh :: l)), [V32 (Z.of_N hp2)]. split; [exact (Hg G rho vh l Evh Evt) |].
  split; [reflexivity |].
  pose proof Gr3 as [_ [_ [_ Mo3]]].
  cbn [fsR cells cellsO]. rewrite N2Z.id. split; [split; [lia |] |].
  - split; [lia |]. split; [unfold inb, payload in *; lia |].
    split; [exact Hrm |]. unfold ldN. rewrite Hld.
    eapply cells_mono; [exact Mo3 | | exact Hcl].
    intros a0 x Hx. eapply rR_join; [rewrite join_comm; exact J |]. eapply rR_mono; [exact Mo3 | exact Hx].
  - split; [apply outs_above; lia |]. split; [exact I |]. unfold ldN. rewrite Hld.
    eapply cellsO_mono; [exact Mo3 | | exact Hcl | exact Ocl]. intros; exact I.
Qed.

Lemma cons_simR : forall L db h tl, sime_r L db h -> sime_r L db tl -> sime_r L db (XCons h tl).
Proof.
  intros L db h tl IHh IHt. split; [apply cons_sim; [apply IHh | apply IHt] |].
  intros Gs Rs c t code c' Hc. apply full_simR. cbn [cexp] in Hc.
  destruct (cexp L db Gs Rs h c) as [[[th ch] c1]|] eqn:E1; [| discriminate].
  destruct (cexp L db Gs Rs tl c1) as [[[ttl ct] c2]|] eqn:E2; [| discriminate].
  destruct (elem ttl) as [te|] eqn:Ee; [| discriminate].
  destruct (join th te) as [te'|] eqn:J; [| discriminate].
  destruct (mk_cell te' c2) as [mk c3] eqn:Em. injection Hc as <- <- <-.
  eapply cons_genR; [exact (sime_f_full _ _ _ _ _ _ _ _ _ IHh E1) | exact (proj1 (proj1 IHh _ _ _ _ _ _ E1))
                    | exact (sime_f_full _ _ _ _ _ _ _ _ _ IHt E2) | exact (proj1 (proj1 IHt _ _ _ _ _ _ E2))
                    | exact Ee | exact J | exact Em |].
  intros G rho x l Ex El. cbn [geval]. rewrite Ex, El. reflexivity.
Qed.

(** ** Sums *)

Lemma case_simR : forall L db a l r, sime_r L db a -> sime_r L db l -> sime_r L db r -> sime_r L db (XCase a l r).
Proof.
  intros L db a l r IHa IHl IHr. split; [apply case_sim; [apply IHa | apply IHl | apply IHr] |].
  intros Gs Rs c t code c' Hc. apply full_simR. cbn [cexp] in Hc.
  destruct (cexp L db Gs Rs a c) as [[[ta ca] c1]|] eqn:E1; [| discriminate].
  pose proof (sime_f_full _ _ _ _ _ _ _ _ _ IHa E1) as W1.
  destruct (proj1 IHa _ _ _ _ _ _ E1) as [X1 _].
  destruct ta as [| | | | |xs|tl0 tr0|x|x|x|x|xs]; try discriminate.
  { injection Hc as <- <- <-. intros M F G rho s st hp cE a0 b0 He Hi.
    apply wp_app. eapply wp_mono; [| apply (W1 M F G rho s st hp cE a0 b0 He Hi)].
    intros s1 st1 [_ [hp1 [_ [v [ws [_ [-> Rv]]]]]]]. exfalso. exact (fsR_bot _ _ _ _ _ _ Rv). }
  destruct (fresh_vt I32 c1) as [kp c2] eqn:F2.
  destruct (fresh tl0 c2) as [kl c3] eqn:F3.
  destruct (fresh tr0 c3) as [kr c4] eqn:F4.
  destruct (cexp L db Gs ((tl0, kl) :: Rs) l c4) as [[[t1 cl] c5]|] eqn:El; [| discriminate].
  destruct (cexp L db Gs ((tr0, kr) :: Rs) r c5) as [[[t2 cr] c6]|] eqn:Er; [| discriminate].
  destruct (jc t1 t2) as [t0|] eqn:J; [| discriminate].
  destruct (fresh t0 c6) as [k c7] eqn:F7.
  injection Hc as <- <- <-.
  unfold fresh_vt in F2. injection F2 as <- E2.
  unfold fresh in F3. injection F3 as <- E3.
  unfold fresh in F4. injection F4 as <- E4.
  unfold fresh in F7. injection F7 as <- E7.
  assert (X2 : ext c1 c2) by (rewrite <- E2; apply ext_fresh).
  assert (X3 : ext c2 c3) by (rewrite <- E3; apply ext_fresh).
  assert (X4 : ext c3 c4) by (rewrite <- E4; apply ext_fresh).
  assert (X7 : ext c6 c7) by (rewrite <- E7; apply ext_fresh).
  pose proof (sime_f_full _ _ _ _ _ _ _ _ _ IHl El) as Wl.
  pose proof (sime_f_full _ _ _ _ _ _ _ _ _ IHr Er) as Wr.
  destruct (proj1 IHl _ _ _ _ _ _ El) as [Xl _]. destruct (proj1 IHr _ _ _ _ _ _ Er) as [Xr _].
  assert (L2 : length (c_locals c2) = S (length (c_locals c1))) by (rewrite <- E2; cbn; rewrite length_app; cbn; lia).
  assert (L3 : length (c_locals c3) = (length (c_locals c2) + nflat tl0)%nat) by (rewrite <- E3; cbn; rewrite length_app; reflexivity).
  assert (L4 : length (c_locals c4) = (length (c_locals c3) + nflat tr0)%nat) by (rewrite <- E4; cbn; rewrite length_app; reflexivity).
  pose proof (ext_length _ _ X1) as L01. pose proof (ext_length _ _ Xl) as L45. pose proof (ext_length _ _ Xr) as L56.
  intros M F G rho s st hp cE a0 b0 He Hi.
  assert (He6 : ext c6 cE) by (eapply ext_trans; eauto).
  assert (He5 : ext c5 cE) by (eapply ext_trans; eauto).
  assert (He4 : ext c4 cE) by (eapply ext_trans; eauto).
  assert (He3 : ext c3 cE) by (eapply ext_trans; eauto).
  assert (He2 : ext c2 cE) by (eapply ext_trans; eauto).
  assert (He1 : ext c1 cE) by (eapply ext_trans; eauto).
  apply wp_app. eapply wp_mono; [| apply (W1 M F G rho s st hp cE a0 b0 He1 Hi)].
  intros s1 st1 [Ht1 [hp1 [Gr1 [va [wsa [Eva [-> Ra]]]]]]].
  pose proof (fpreR_after _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hi L01 Ht1 Gr1) as Hi1.
  pose proof Gr1 as [_ [_ [A1 _]]]. pose proof A1 as [g1 [_ [Hm1 [H81 [H321 _]]]]].
  destruct (fsR_sum _ _ _ _ _ _ _ _ Ra) as [p [-> [Hp [Hsb _]]]].
  destruct (fresh_vt_at (s_locals s1) c1 I32 cE Ht1 ltac:(rewrite E2; exact He2)) as [w0 [Ew0 Tw0]].
  assert (Hk0 : (length (c_locals c1) < length (s_locals s1))%nat) by (apply nth_error_Some; congruence).
  cbn [rev app]. apply wp_lset with (w := w0); [exact Ew0 | exact Tw0 |].
  set (s1' := with_locals s1 (lset (s_locals s1) (length (c_locals c1)) [V32 p])).
  assert (Hi1' : fpreR a0 b0 L db M cE Gs Rs G rho (length (c_locals c1)) hp1 s1')
    by (eapply fpreR_setl; [exact Hi1 | lia | exact Ew0 | exact Tw0]).
  assert (Ekp : nth_error (s_locals s1') (length (c_locals c1)) = Some (V32 (Z.of_N (Z.to_N p))))
    by (rewrite Z2N.id by lia; apply nth_error_lset1_same, Hk0).
  assert (Gl1 : grown (length (c_locals c1)) hp1 s1 hp1 s1')
    by (apply grown_locals; [exact A1 | apply frame_lset; [lia | exact Hk0]]).
  pose proof (fpreR_types _ _ _ _ _ _ _ _ _ _ _ _ _ Hi1') as Ht1'.
  destruct Hsb as [Hin Hv]. unfold inb, payload in Hin.
  apply wp_lget with (w := V32 (Z.of_N (Z.to_N p))); [exact Ekp |]. rewrite Z2N.id by lia.
  apply wp_load32; [exact Hp | change (s_mem s1') with (s_mem s1); lia |]. rewrite N.add_0_r.
  apply wp_if.
  change (s_mem s1') with (s_mem s1).
  destruct va as [|b1|n0|s0|l0|x|x|l0|l0|wv|n0 l0]; try contradiction; destruct Hv as [Htag Hx]; rewrite Htag.
  - change (wrap I32 0 =? 0) with true. cbv iota.
    apply wp_app. eapply load_at_wpR; [exact Ekp | lia | exact Hx | exact Hm1 | exact H321 |].
    intros wsx Rx. pose proof (fsR_rflat _ _ _ _ _ _ _ Rx) as Rx'.
    destruct (fresh_at (s_locals s1') c2 (flat tl0) cE Ht1' ltac:(rewrite E3; exact He3)) as [Lk Tk].
    apply wp_app.
    apply (wp_bind M (exec F M) (nflat tl0) (length (c_locals c2)) wsx s1' []);
      [exact (rflat_length _ _ _ _ _ Rx') | exact Lk | unfold nflat; rewrite Tk; symmetry; exact (rflat_shape _ _ _ _ _ Rx') |].
    intros ls2 T2 O2 S2.
    assert (F2' : frame (length (c_locals c2)) (s_locals s1') ls2) by (intros i Hi'; apply O2; lia).
    assert (Hil : fpreR a0 b0 L db M cE Gs ((tl0, length (c_locals c2)) :: Rs) G (x :: rho) (length (c_locals c4)) hp1 (with_locals s1' ls2)).
    { eapply fpreR_bind_at; [exact Hi1' | lia | lia | exact T2 | exact F2' |]. rewrite S2. exact Rx. }
    apply wp_app. eapply wp_mono; [| apply (Wl M F G (x :: rho) (with_locals s1' ls2) [] hp1 cE a0 b0 He5 Hil)].
    intros s3 st3 [Ht3 [hp3 [Gr3 [v3 [ws3 [Ev3 [-> R3]]]]]]].
    eapply branch_postR; [exact J | rewrite E7; exact He | lia | exact Ht3 | | cbn [geval]; rewrite Eva; exact Ev3 | exact R3].
    eapply grown_trans; [exact L01 | exact Gr1 |].
    eapply grown_trans; [apply le_n | exact Gl1 |].
    eapply grown_trans; [| apply grown_locals; [exact A1 | eapply frame_mono; [| exact F2']; lia] | exact Gr3]. lia.
  - change (wrap I32 1 =? 0) with false. cbv iota.
    apply wp_app. eapply load_at_wpR; [exact Ekp | lia | exact Hx | exact Hm1 | exact H321 |].
    intros wsx Rx. pose proof (fsR_rflat _ _ _ _ _ _ _ Rx) as Rx'.
    destruct (fresh_at (s_locals s1') c3 (flat tr0) cE Ht1' ltac:(rewrite E4; exact He4)) as [Lk Tk].
    apply wp_app.
    apply (wp_bind M (exec F M) (nflat tr0) (length (c_locals c3)) wsx s1' []);
      [exact (rflat_length _ _ _ _ _ Rx') | exact Lk | unfold nflat; rewrite Tk; symmetry; exact (rflat_shape _ _ _ _ _ Rx') |].
    intros ls2 T2 O2 S2.
    assert (F2' : frame (length (c_locals c3)) (s_locals s1') ls2) by (intros i Hi'; apply O2; lia).
    assert (Hir : fpreR a0 b0 L db M cE Gs ((tr0, length (c_locals c3)) :: Rs) G (x :: rho) (length (c_locals c5)) hp1 (with_locals s1' ls2)).
    { eapply fpreR_bind_at; [exact Hi1' | lia | lia | exact T2 | exact F2' |]. rewrite S2. exact Rx. }
    apply wp_app. eapply wp_mono; [| apply (Wr M F G (x :: rho) (with_locals s1' ls2) [] hp1 cE a0 b0 He6 Hir)].
    intros s3 st3 [Ht3 [hp3 [Gr3 [v3 [ws3 [Ev3 [-> R3]]]]]]].
    eapply branch_postR; [rewrite jc_comm; exact J | rewrite E7; exact He | lia | exact Ht3 | | cbn [geval]; rewrite Eva; exact Ev3 | exact R3].
    eapply grown_trans; [exact L01 | exact Gr1 |].
    eapply grown_trans; [apply le_n | exact Gl1 |].
    eapply grown_trans; [| apply grown_locals; [exact A1 | eapply frame_mono; [| exact F2']; lia] | exact Gr3]. lia.
Qed.

(** ** Sum blocks *)

Lemma sum_genR : forall L db Gs Rs ea e c ta ca c1 mk c2 tag tl tr (inj : gv -> gv),
  simFullR L db Gs Rs ea c ta ca c1 -> ext c c1 -> mk_sum tag ta c1 = (mk, c2) -> 0 <= tag < 2 ^ 32 ->
  (forall G rho x, geval G rho ea = Some x -> geval G rho e = Some (inj x)) ->
  (forall a b m lim p x, (p < 2 ^ 32)%N -> inb lim p payload -> ld m p 4 = tag -> rR a b m lim ta (p + payload) x ->
     outs a b p 4 -> fsR a b m lim (YSum tl tr) [V32 (Z.of_N p)] (inj x)) ->
  simFullR L db Gs Rs e c (YSum tl tr) (ca ++ mk) c2.
Proof.
  intros L db Gs Rs ea e c ta ca c1 mk c2 tag tl tr inj W1 X1 Em Htag Hg Hs.
  destruct (mk_sum_ok tag ta c1 mk c2 Em Htag) as [X2 _].
  intros M F G rho s st hp cE a b He Hi.
  apply wp_app. eapply wp_mono; [| apply (W1 M F G rho s st hp cE a b (ext_trans _ _ _ X2 He) Hi)].
  intros s1 st1 [Ht1 [hp1 [Gr1 [va [wsa [Eva [-> Ra]]]]]]].
  assert (Hb1 : (b <= hp1)%N) by (pose proof (fpreR_bh _ _ _ _ _ _ _ _ _ _ _ _ _ Hi); destruct Gr1 as [_ [_ [_ [_ Lh]]]]; lia).
  eapply wp_mono; [| apply (mk_sum_okR tag ta c1 mk c2 Em Htag M F s1 st hp1 cE wsa va a b He
                               (mod_ok_alloc _ _ _ (minv_mod _ _ _ _ _ _ _ _ _ _ _ (fpreR_minv _ _ _ _ _ _ _ _ _ _ _ _ _ Hi))) Ht1
                               (proj1 (proj2 (proj2 Gr1))) Ra Hb1)].
  intros s2 st2 [Ht2 [hp2 [Gr2 [-> [Hp [Hb [Htg Hrm]]]]]]].
  split; [exact Ht2 |]. exists hp2. split; [eapply grown_trans; [apply ext_length, X1 | exact Gr1 | exact Gr2] |].
  exists (inj va), [V32 (Z.of_N hp1)]. split; [exact (Hg G rho va Eva) |]. split; [reflexivity |].
  apply Hs; [exact Hp | unfold inb, payload in *; lia | exact Htg | exact Hrm | apply outs_above; lia].
Qed.

Lemma inl_simR : forall L db ea, sime_r L db ea -> sime_r L db (XInl ea).
Proof.
  intros L db ea IH. split; [apply inl_sim, IH |].
  intros Gs Rs c t code c' Hc. apply full_simR. cbn [cexp] in Hc.
  destruct (cexp L db Gs Rs ea c) as [[[ta ca] c1]|] eqn:E1; [| discriminate].
  destruct (mk_sum 0 ta c1) as [mk c2] eqn:Em. injection Hc as <- <- <-.
  eapply (sum_genR _ _ _ _ _ _ _ _ _ _ _ _ 0 ta YBot GInl);
    [exact (sime_f_full _ _ _ _ _ _ _ _ _ IH E1) | exact (proj1 (proj1 IH _ _ _ _ _ _ E1)) | exact Em | lia | |].
  - intros G rho x Ex. cbn [geval]. rewrite Ex. reflexivity.
  - intros a b m lim p x Hp Hi Ht Hx O. cbn [fsR]. rewrite N2Z.id. split; [| exact O]. split; [lia |].
    split; [exact Hi |]. split; [exact Ht | exact Hx].
Qed.

Lemma inr_simR : forall L db ea, sime_r L db ea -> sime_r L db (XInr ea).
Proof.
  intros L db ea IH. split; [apply inr_sim, IH |].
  intros Gs Rs c t code c' Hc. apply full_simR. cbn [cexp] in Hc.
  destruct (cexp L db Gs Rs ea c) as [[[ta ca] c1]|] eqn:E1; [| discriminate].
  destruct (mk_sum 1 ta c1) as [mk c2] eqn:Em. injection Hc as <- <- <-.
  eapply (sum_genR _ _ _ _ _ _ _ _ _ _ _ _ 1 YBot ta GInr);
    [exact (sime_f_full _ _ _ _ _ _ _ _ _ IH E1) | exact (proj1 (proj1 IH _ _ _ _ _ _ E1)) | exact Em | lia | |].
  - intros G rho x Ex. cbn [geval]. rewrite Ex. reflexivity.
  - intros a b m lim p x Hp Hi Ht Hx O. cbn [fsR]. rewrite N2Z.id. split; [| exact O]. split; [lia |].
    split; [exact Hi |]. split; [exact Ht | exact Hx].
Qed.

(** ** Lists of operands, records *)

Fixpoint fsRs (a b : N) (m : N -> byte) (lim : N) (ts : list gty) (ws : list val) (vs : list gv) : Prop :=
  match ts, vs with
  | [], [] => ws = []
  | t :: ts', v :: vs' =>
      fsR a b m lim t (firstn (length (flat t)) ws) v /\ fsRs a b m lim ts' (skipn (length (flat t)) ws) vs'
  | _, _ => False
  end.

Lemma fsRs_rflats : forall a b m lim ts ws vs, fsRs a b m lim ts ws vs -> rflats m lim ts ws vs.
Proof.
  intros a b m lim ts. induction ts as [|t ts IH]; intros ws vs H; destruct vs as [|v vs]; cbn [fsRs rflats] in *; auto.
  destruct H as [A B]. split; [eapply fsR_rflat; eauto | apply IH; auto].
Qed.

Lemma fsRs_mono : forall a b m m' lim lim' ts ws vs, mono m m' lim lim' -> fsRs a b m lim ts ws vs -> fsRs a b m' lim' ts ws vs.
Proof.
  intros a b m m' lim lim' ts. induction ts as [|t ts IH]; intros ws vs Hm H; destruct vs as [|v vs]; cbn [fsRs] in *; auto.
  destruct H as [A B]. split; [eapply fsR_mono; eauto | apply IH; auto].
Qed.

Lemma cexps_simR : forall L db Gs Rs es c ts codes c',
  Forall (sime_r L db) es -> cexps L db Gs Rs es c = Some (ts, codes, c') ->
  ext c c' /\
  forall M F G rho s st hp cE a b, ext c' cE -> fpreR a b L db M cE Gs Rs G rho (length (c_locals c)) hp s ->
    wp M (exec F M) codes s st (fun s' st' => map typeof (s_locals s') = c_locals cE /\
      exists hp', grown (length (c_locals c)) hp s hp' s' /\
      exists vs wss, gevals G rho es = Some vs /\ st' = rev wss ++ st /\ fsRs a b (mem_bytes (s_mem s')) hp' ts wss vs).
Proof.
  intros L db Gs Rs es. induction es as [|e es IH]; intros c ts codes c' Hf Hc; cbn [cexps] in Hc.
  - injection Hc as <- <- <-. split; [apply ext_refl |]. intros M F G rho s st hp cE a b He Hi.
    apply wp_nil. split; [exact (fpreR_types _ _ _ _ _ _ _ _ _ _ _ _ _ Hi) |]. exists hp.
    split; [apply grown_refl, (fpreR_arena _ _ _ _ _ _ _ _ _ _ _ _ _ Hi) |]. exists [], [].
    split; [reflexivity |]. split; reflexivity.
  - inversion Hf as [| ? ? He Hes]; subst.
    destruct (cexp L db Gs Rs e c) as [[[t code] c1]|] eqn:E1; [| discriminate].
    destruct (cexps L db Gs Rs es c1) as [[[ts' codes'] c2]|] eqn:E2; [| discriminate].
    injection Hc as <- <- <-.
    pose proof (sime_f_full _ _ _ _ _ _ _ _ _ He E1) as W1. destruct (proj1 He _ _ _ _ _ _ E1) as [X1 _].
    destruct (IH _ _ _ _ Hes E2) as [X2 W2].
    split; [eapply ext_trans; eauto |].
    intros M F G rho s st hp cE a b He' Hi.
    apply wp_app. eapply wp_mono; [| apply (W1 M F G rho s st hp cE a b (ext_trans _ _ _ X2 He') Hi)].
    intros s1 st1 [Ht1 [hp1 [Gr1 [v [ws [Ev [-> Rv]]]]]]].
    eapply wp_mono; [| apply (W2 M F G rho s1 (rev ws ++ st) hp1 cE a b He'
                                (fpreR_after _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hi (ext_length _ _ X1) Ht1 Gr1))].
    intros s2 st2 [Ht2 [hp2 [Gr2 [vs [wss [Evs [-> Rvs]]]]]]].
    split; [exact Ht2 |]. exists hp2. split; [eapply grown_trans; [apply ext_length, X1 | exact Gr1 | exact Gr2] |].
    exists (v :: vs), (ws ++ wss). split; [cbn [gevals]; rewrite Ev, Evs; reflexivity |].
    split; [rewrite rev_app_distr, <- app_assoc; reflexivity |].
    cbn [fsRs]. pose proof (rflat_length _ _ _ _ _ (fsR_rflat _ _ _ _ _ _ _ Rv)) as Lw. unfold nflat in Lw. rewrite <- Lw.
    rewrite firstn_app_exact, skipn_app_exact. split; [| exact Rvs].
    destruct Gr2 as [_ [_ [_ Mo]]]. eapply fsR_mono; eauto.
Qed.

Lemma fenvR_above : forall a b m lim ls ls' Es vs n, fenvR a b m lim ls Es vs -> Forall (fun e => (n <= snd e)%nat) Es ->
  (forall i, (n <= i)%nat -> nth_error ls' i = nth_error ls i) -> fenvR a b m lim ls' Es vs.
Proof.
  intros a b m lim ls ls' Es vs n H. induction H as [|e v Es vs He Hr IH]; intros B F; constructor.
  - inversion B; subst. rewrite (lslice_ext ls' ls); [exact He |]. intros i _. apply F. lia.
  - apply IH; [inversion B; auto | exact F].
Qed.

Lemma set_all_okR : forall M run ts c ks c1 cE s wss vs st m hp a b (P : state -> list val -> Prop),
  fresh_many ts c = (ks, c1) -> ext c1 cE -> map typeof (s_locals s) = c_locals cE ->
  fsRs a b m hp ts wss vs ->
  (forall ls', map typeof ls' = map typeof (s_locals s) ->
     (forall i, (i < length (c_locals c) \/ length (c_locals c1) <= i)%nat -> nth_error ls' i = nth_error (s_locals s) i) ->
     fenvR a b m hp ls' (combine ts ks) vs -> P (with_locals s ls') st) ->
  wp M run (set_all ts ks) s (rev wss ++ st) P.
Proof.
  intros M run ts. induction ts as [|t ts IH]; intros c ks c1 cE s wss vs st m hp a b P Hf He Ht Hr HP.
  - cbn in Hf. injection Hf as <- <-. destruct vs; cbn [fsRs] in Hr; [| contradiction]. subst wss.
    destruct s as [ls g mm]. apply wp_nil. exact (HP ls eq_refl (fun _ _ => eq_refl) (Forall2_nil _)).
  - cbn in Hf. destruct (fresh_many ts (mk_cst (c_locals c ++ flat t) (c_data c) (c_insts c))) as [ks' c2] eqn:E.
    injection Hf as <- <-.
    destruct vs as [|v vs]; cbn [fsRs] in Hr; [contradiction |]. destruct Hr as [Rv Rvs].
    pose proof (fsR_rflat _ _ _ _ _ _ _ Rv) as Rv'.
    destruct (fresh_many_ext _ _ _ _ E) as [X2 [_ Fb]].
    pose proof (ext_length _ _ X2) as Lx. cbn [c_locals] in Lx. rewrite length_app in Lx.
    rewrite <- (firstn_skipn (length (flat t)) wss), rev_app_distr, <- app_assoc.
    cbn [set_all]. apply wp_app.
    eapply (IH _ _ _ cE s _ vs _ m hp a b); [exact E | exact He | exact Ht | exact Rvs |].
    intros ls' T' O' Me'.
    destruct (fresh_at ls' c (flat t) cE ltac:(rewrite T'; exact Ht) (ext_trans _ _ _ X2 He)) as [Lk Tk].
    apply (wp_bind M run (nflat t) (length (c_locals c)) _ (with_locals s ls') st);
      [exact (rflat_length _ _ _ _ _ Rv') | exact Lk | cbn [s_locals with_locals]; unfold nflat; rewrite Tk; symmetry; exact (rflat_shape _ _ _ _ _ Rv') |].
    intros ls'' T'' O'' S''. cbn [s_locals with_locals] in T'', O''.
    change (with_locals (with_locals s ls') ls'') with (with_locals s ls'').
    apply HP.
    + rewrite T''. exact T'.
    + intros i Hi. rewrite O'' by (unfold nflat; lia). apply O'. cbn [c_locals]. rewrite length_app. lia.
    + constructor.
      * cbn [fst snd]. rewrite S''. exact Rv.
      * eapply fenvR_above; [exact Me' | | intros i Hi; apply O''; right; exact Hi].
        eapply Forall_impl; [| exact Fb]. intros e [H1 _]. cbn [c_locals] in H1. rewrite length_app in H1. unfold nflat. lia.
Qed.

Lemma fenvR_mem : forall a b m m' lim ls Es vs, fenvR a b m lim ls Es vs -> mono m m' lim lim -> fenvR a b m' lim ls Es vs.
Proof. intros a b m m' lim ls Es vs H Hm. eapply Forall2_impl; [| exact H]. intros e v He. eapply fsR_mono; eauto. Qed.

Lemma store_fields_okR : forall M run kp ts ks vs off s st p hp lim a b (Q : state -> list val -> Prop),
  nth_error (s_locals s) kp = Some (V32 (Z.of_N p)) -> length ks = length ts ->
  fenvR a b (mem_bytes (s_mem s)) hp (s_locals s) (combine ts ks) vs -> (b <= hp)%N ->
  (hp <= p + off)%N -> (p + fend ts off <= lim)%N -> (lim <= mem_size (s_mem s))%N -> (lim < 2 ^ 32)%N ->
  (forall m', mem_pages m' = mem_pages (s_mem s) ->
     (forall x, (x < p + off)%N -> mem_bytes m' x = mem_bytes (s_mem s) x) ->
     flds (rR a b (mem_bytes m') lim) ts p off vs -> Q (with_mem s m') st) ->
  wp M run (store_fields kp off ts ks) s st Q.
Proof.
  intros M run kp ts. induction ts as [|t ts IH]; intros ks vs off s st p hp lim a b Q Hkp Lks Hm Hbh Hh Hl Hms H32 HQ.
  - destruct vs; [| inversion Hm]. cbn [store_fields]. destruct s as [ls g m]. apply wp_nil.
    exact (HQ m eq_refl (fun _ _ => eq_refl) I).
  - destruct ks as [|k ks]; [discriminate |]. injection Lks as Lks.
    destruct vs as [|v vs]; [inversion Hm |]. cbn [combine] in Hm. apply Forall2_cons_inv in Hm as [He Hr].
    cbn [fst snd] in He.
    cbn [store_fields]. apply wp_app.
    set (off' := up (galign t) off).
    pose proof (up_ge (galign t) off (galign_pos t)) as Hup.
    change (fend (t :: ts) off) with (fend ts (off' + msize t)) in Hl.
    pose proof (fend_ge ts (off' + msize t)) as Hfe.
    eapply store_at_cont with (p := p) (lim := lim) (hp := hp) (v := v);
      [exact Hkp | reflexivity | exact (fsR_rflat _ _ _ _ _ _ _ He) | lia | exact Hms | exact H32 |].
    intros m1 Hp1 Ho1 Hrd1.
    apply (IH ks vs (off' + msize t)%N (with_mem s m1) st p hp lim a b).
    + exact Hkp.
    + exact Lks.
    + eapply fenvR_mem; [exact Hr |]. split; [| lia]. intros x Hx. apply Ho1. lia.
    + exact Hbh.
    + lia.
    + exact Hl.
    + unfold mem_size in *. cbn [s_mem with_mem]. rewrite Hp1. exact Hms.
    + exact H32.
    + intros m' Hp' Ho' Hf'. cbn [s_mem with_mem] in Hp', Ho'.
      change (with_mem (with_mem s m1) m') with (with_mem s m').
      apply HQ.
      * rewrite Hp', Hp1. reflexivity.
      * intros x Hx. rewrite Ho' by lia. apply Ho1. lia.
      * cbn [flds]. split; [| exact Hf'].
        eapply rR_bytes with (hp := hp); [exact He | | | exact H32 | | | apply outs_above; lia].
        -- intros x Hx. rewrite Ho' by lia. apply Ho1. lia.
        -- lia.
        -- lia.
        -- rewrite (read_bytes_ext _ (mem_bytes m1)); [exact Hrd1 |]. intros i Hi. apply Ho'. lia.
Qed.

Lemma mk_record_okR : forall ts c mk c', mk_record ts c = (mk, c') ->
  forall M F s st hp cE wss vs a b, ext c' cE -> nth_error (wm_funcs M) 0 = Some alloc ->
    map typeof (s_locals s) = c_locals cE -> arena (s_globals s) (s_mem s) hp ->
    fsRs a b (mem_bytes (s_mem s)) hp ts wss vs -> (b <= hp)%N ->
    wp M (exec F M) mk s (rev wss ++ st) (fun s' st' => map typeof (s_locals s') = c_locals cE /\
      exists hp', grown (length (c_locals c)) hp s hp' s' /\
      exists ws, st' = rev ws ++ st /\ fsR a b (mem_bytes (s_mem s')) hp' (YT ts) ws (GT vs)).
Proof.
  intros ts c mk c' H. unfold mk_record in H. destruct (fresh_many ts c) as [ks c1] eqn:Ef.
  unfold fresh_vt in H. injection H as <- <-.
  destruct (fresh_many_ext _ _ _ _ Ef) as [X1 [Lks Fb]].
  assert (X2 : ext c1 (mk_cst (c_locals c1 ++ [I32]) (c_data c1) (c_insts c1))) by apply ext_fresh.
  intros M F s st hp cE wss vs a b He Hf Ht A Hr Hbh.
  pose proof (ext_length _ _ X1) as L01.
  apply wp_app. apply (set_all_okR M (exec F M) ts c ks c1 cE s wss vs st (mem_bytes (s_mem s)) hp a b);
    [exact Ef | exact (ext_trans _ _ _ X2 He) | exact Ht | exact Hr |].
  intros ls1 T1 O1 Me1.
  destruct (fresh_vt_at ls1 c1 I32 cE ltac:(rewrite T1; exact Ht) He) as [w [Ew Tw]].
  assert (Hk1 : (length (c_locals c1) < length ls1)%nat) by (apply nth_error_Some; congruence).
  apply wp_app. eapply alloc_into_wp; [exact Hf | exact A | exact Ew | exact Tw |].
  intros s2 Hl2 A2 T2 Sb2.
  pose proof A as [g0 [_ [_ [H8 [H32 _]]]]]. pose proof A2 as [g2 [_ [Hm2 [_ [H322 _]]]]].
  assert (Hfe : (fend ts 0 <= msize (YT ts))%N) by (change (msize (YT ts)) with (up 8 (fend ts 0)); apply up_ge; lia).
  apply wp_app. eapply store_fields_okR with (p := hp) (hp := hp) (lim := (hp + msize (YT ts))%N) (a := a) (b := b).
  - rewrite Hl2. apply nth_error_lset1_same; exact Hk1.
  - exact Lks.
  - rewrite Hl2. eapply fenvR_after with (n := length (c_locals c1)); [exact Me1 | | apply frame_lset; [lia | exact Hk1] | split; [exact Sb2 | lia]].
    eapply Forall_impl; [| exact Fb]. intros e [_ H2]. exact H2.
  - exact Hbh.
  - lia.
  - lia.
  - exact Hm2.
  - exact H322.
  - intros m' Hp' Ho' Hfl.
    apply wp_lget with (w := V32 (Z.of_N hp)); [cbn [s_locals with_mem]; rewrite Hl2; apply nth_error_lset1_same; exact Hk1 |].
    apply wp_nil. cbn [s_locals s_globals s_mem with_mem].
    split; [rewrite Hl2, (typeof_lset ls1 _ _ w Ew) by (rewrite Tw; reflexivity); rewrite T1; exact Ht |].
    exists (hp + msize (YT ts))%N. split.
    + split; [| split; [| split]].
      * intros i Hi. cbn [s_locals with_mem]. rewrite Hl2, nth_error_lset1_other by (exact Hk1 || lia). apply O1. lia.
      * cbn [s_globals with_mem]. rewrite T2. reflexivity.
      * eapply arena_pages; [exact A2 | exact Hp'].
      * split; [intros x Hx; cbn [s_mem with_mem]; rewrite Ho' by lia; apply Sb2, Hx | lia].
    + exists [V32 (Z.of_N hp)]. split; [reflexivity |]. cbn [fsR]. rewrite N2Z.id. split; [lia |].
      exact (relt_of_rR a b _ _ (YT ts) _ (GT vs) Hfl).
Qed.

Lemma rec_genR : forall L db Gs Rs es e c ts codes c1 mk c2,
  Forall (sime_r L db) es -> cexps L db Gs Rs es c = Some (ts, codes, c1) -> mk_record ts c1 = (mk, c2) ->
  (forall G rho vs, gevals G rho es = Some vs -> geval G rho e = Some (GT vs)) ->
  simFullR L db Gs Rs e c (YT ts) (codes ++ mk) c2.
Proof.
  intros L db Gs Rs es e c ts codes c1 mk c2 IH E1 Em Hg.
  destruct (cexps_simR _ _ _ _ _ _ _ _ _ IH E1) as [X1 W1].
  destruct (mk_record_ok ts c1 mk c2 Em) as [X2 _].
  intros M F G rho s st hp cE a b He Hi.
  apply wp_app. eapply wp_mono; [| apply (W1 M F G rho s st hp cE a b (ext_trans _ _ _ X2 He) Hi)].
  intros s1 st1 [Ht1 [hp1 [Gr1 [vs [wss [Evs [-> Rs1]]]]]]].
  assert (Hb1 : (b <= hp1)%N) by (pose proof (fpreR_bh _ _ _ _ _ _ _ _ _ _ _ _ _ Hi); destruct Gr1 as [_ [_ [_ [_ Lh]]]]; lia).
  eapply wp_mono; [| apply (mk_record_okR ts c1 mk c2 Em M F s1 st hp1 cE wss vs a b He
                               (mod_ok_alloc _ _ _ (minv_mod _ _ _ _ _ _ _ _ _ _ _ (fpreR_minv _ _ _ _ _ _ _ _ _ _ _ _ _ Hi))) Ht1
                               (proj1 (proj2 (proj2 Gr1))) Rs1 Hb1)].
  intros s2 st2 [Ht2 [hp2 [Gr2 [ws [-> Rw]]]]].
  split; [exact Ht2 |]. exists hp2. split; [eapply grown_trans; [apply ext_length, X1 | exact Gr1 | exact Gr2] |].
  exists (GT vs), ws. split; [exact (Hg G rho vs Evs) | auto].
Qed.

Lemma tup_simR : forall L db es, Forall (sime_r L db) es -> sime_r L db (XTup es).
Proof.
  intros L db es IH. split; [apply tup_sim; eapply Forall_impl; [| exact IH]; intros e He; apply He |].
  intros Gs Rs c t code c' Hc. apply full_simR.
  assert (Ec : cexp L db Gs Rs (XTup es) c =
                 (do '(ts, codes, c1) <- cexps L db Gs Rs es c;
                  let (mk, c2) := mk_record ts c1 in Some (YT ts, codes ++ mk, c2)))
    by (cbn [cexp]; fold_cexps L db Gs Rs; reflexivity).
  rewrite Ec in Hc. clear Ec.
  destruct (cexps L db Gs Rs es c) as [[[ts codes] c1]|] eqn:E1; [| discriminate].
  destruct (mk_record ts c1) as [mk c2] eqn:Em. injection Hc as <- <- <-.
  eapply rec_genR; [exact IH | exact E1 | exact Em |].
  intros G rho vs Evs. rewrite geval_tup, Evs. reflexivity.
Qed.

(** A record's fields: [rR], or, in an exempt flat row, the field's value
    with its payload outside. *)
Lemma fsR_rec : forall a b m lim ts ws v, fsR a b m lim (YT ts) ws v ->
  exists p l, ws = [V32 p] /\ v = GT l /\ 0 <= p < 2 ^ 32 /\
    flds (fun t q x => rR a b m lim t q x \/ (flat_fld t = true /\ rmem m lim t q x /\ sfld a b m t q x)) ts (Z.to_N p) 0 l.
Proof.
  intros a b m lim ts ws v H. destruct ws as [|[p|p] [|]]; destruct v; cbn [fsR] in H; try contradiction.
  destruct H as [Hp Hf]. exists p, l. split; [reflexivity |]. split; [reflexivity |]. split; [exact Hp |].
  unfold relt in Hf. destruct (flat_row (YT ts)) eqn:Fl.
  - cbn [rrow flat_row] in Hf, Fl. clear Hp. revert l Fl Hf. generalize (Z.to_N p) as q. generalize 0%N as off.
    induction ts as [|t ts IH]; intros off q l0 Fl Hf; destruct l0; cbn [flds forallb] in *; auto.
    apply andb_true_iff in Fl as [Ft Fl]. destruct Hf as [[Hx Hs] Hl]. split; [right; auto | exact (IH _ _ _ Fl Hl)].
  - cbv beta iota in Hf. eapply flds_impl2; [| exact Hf]. intros t q x _ H; left; exact H.
Qed.

Lemma proj_simR : forall L db n i ea, sime_r L db ea -> sime_r L db (XProj n i ea).
Proof.
  intros L db n i ea IHa. split; [apply proj_sim, IHa |].
  intros Gs Rs c t code c' Hc. apply full_simR. cbn [cexp] in Hc.
  destruct (cexp L db Gs Rs ea c) as [[[ta ca] c1]|] eqn:E1; [| discriminate].
  pose proof (sime_f_full _ _ _ _ _ _ _ _ _ IHa E1) as W1. destruct (proj1 IHa _ _ _ _ _ _ E1) as [X1 _].
  destruct ta as [| | | | |ts|a1 a2|x|x|x|x|xs]; try discriminate.
  { injection Hc as <- <- <-. intros M F G rho s st hp cE a b He Hi.
    apply wp_app. eapply wp_mono; [| apply (W1 M F G rho s st hp cE a b He Hi)].
    intros s1 st1 [_ [hp1 [_ [v [ws [_ [-> Rv]]]]]]]. exfalso. exact (fsR_bot _ _ _ _ _ _ Rv). }
  destruct (Nat.eqb_spec (length ts) n) as [<- |]; [| discriminate].
  destruct (nth_error ts i) as [ti|] eqn:Eti; [| discriminate].
  destruct (nth_error (offsets 0 ts) i) as [off|] eqn:Eoff; [| discriminate].
  unfold fresh_vt in Hc. injection Hc as <- <- <-.
  intros M F G rho s st hp cE a b He Hi.
  assert (X2 : ext c1 (mk_cst (c_locals c1 ++ [I32]) (c_data c1) (c_insts c1))) by apply ext_fresh.
  assert (He1 : ext c1 cE) by (eapply ext_trans; eauto).
  pose proof (ext_length _ _ X1) as L01.
  apply wp_app. eapply wp_mono; [| apply (W1 M F G rho s st hp cE a b He1 Hi)].
  intros s1 st1 [Ht1 [hp1 [Gr1 [va [wsa [Eva [-> Ra]]]]]]].
  pose proof Gr1 as [_ [_ [A1 _]]]. pose proof A1 as [g1 [_ [Hm1 [H81 [H321 _]]]]].
  destruct (fsR_rec _ _ _ _ _ _ _ Ra) as [p [l [-> [-> [Hp Hf]]]]].
  destruct (flds_nth _ _ _ _ _ _ _ _ Hf Eti Eoff) as [vi [Evi Hvi]].
  pose proof (flds_length _ _ _ _ _ Hf) as Ll.
  destruct (fresh_vt_at (s_locals s1) c1 I32 cE Ht1 He) as [w0 [Ew0 Tw0]].
  assert (Hk0 : (length (c_locals c1) < length (s_locals s1))%nat) by (apply nth_error_Some; congruence).
  cbn [rev app]. apply wp_lset with (w := w0); [exact Ew0 | exact Tw0 |].
  eapply load_at_wpR_or with (p := Z.to_N p) (lim := hp1); [| lia | exact Hvi | exact Hm1 | exact H321 |].
  { cbn [s_locals with_locals]. rewrite Z2N.id by lia. apply nth_error_lset1_same, Hk0. }
  intros ws Rw. split; [cbn [s_locals with_locals]; rewrite (typeof_lset _ _ _ w0 Ew0) by (rewrite Tw0; reflexivity); exact Ht1 |].
  exists hp1. split.
  - eapply grown_trans; [exact L01 | exact Gr1 |]. apply grown_locals; [exact A1 | apply frame_lset; [lia | exact Hk0]].
  - exists vi, ws. split; [cbn [geval]; rewrite Eva, Ll, Nat.eqb_refl; exact Evi |]. split; [reflexivity | exact Rw].
Qed.

(** ** Constants *)

Lemma const_full : forall L db g Gs Rs c t code c',
  cexp L db Gs Rs (XConst g) c = Some (t, code, c') -> simFullR L db Gs Rs (XConst g) c t code c'.
Proof.
  intros L db g.
  induction g as [| bb | n | s0 | l IH | x IH | x IH | l IH | l IH | w | rn rl IHr] using gv_ind'; intros Gs Rs c t code c' Hc.
  - cbn [cexp cconst] in Hc. injection Hc as <- <- <-. intros M F G rho s st hp cE a b He Hi.
    apply wp_nil. split; [exact (fpreR_types _ _ _ _ _ _ _ _ _ _ _ _ _ Hi) |].
    exists hp. split; [apply grown_refl, (fpreR_arena _ _ _ _ _ _ _ _ _ _ _ _ _ Hi) |].
    exists GU, []. split; [reflexivity |]. split; [reflexivity | exact I].
  - cbn [cexp cconst] in Hc. injection Hc as <- <- <-. intros M F G rho s st hp cE a b He Hi.
    apply wp_cons. cbn [step exec_basic mkval]. apply wp_nil.
    split; [exact (fpreR_types _ _ _ _ _ _ _ _ _ _ _ _ _ Hi) |].
    exists hp. split; [apply grown_refl, (fpreR_arena _ _ _ _ _ _ _ _ _ _ _ _ _ Hi) |].
    exists (GB bb), [V32 (wrap I32 (if bb then 1 else 0))]. split; [reflexivity |]. split; [reflexivity |].
    destruct bb; reflexivity.
  - cbn [cexp cconst] in Hc. destruct (in_range n) eqn:R; [| discriminate]. injection Hc as <- <- <-.
    intros M F G rho s st hp cE a b He Hi.
    apply wp_cons. cbn [step exec_basic mkval]. apply wp_nil.
    split; [exact (fpreR_types _ _ _ _ _ _ _ _ _ _ _ _ _ Hi) |].
    exists hp. split; [apply grown_refl, (fpreR_arena _ _ _ _ _ _ _ _ _ _ _ _ _ Hi) |].
    exists (GI n), [V64 (wrap I64 n)]. split; [reflexivity |]. split; [reflexivity |]. split; [exact R | reflexivity].
  - cbn [cexp cconst] in Hc. destruct (N.of_nat (String.length s0) <? 2 ^ 31)%N eqn:Hlen; [| discriminate].
    apply N.ltb_lt in Hlen. injection Hc as <- <- <-.
    intros M F G rho s st hp cE a b He Hi.
    destruct Hi as [[_ [Ht [A [[Hdb Hdr] _]]]] [_ [Hd _]]]. pose proof A as [g0 [_ [_ [_ [H32 _]]]]].
    destruct He as [_ [[d Ed] _]]. cbn [c_data add_data] in Ed. rewrite <- app_assoc in Ed.
    rewrite Ed in Hdb, Hdr, Hd. rewrite !length_app, str_bytes_length in Hdb, Hd.
    pose proof (read_mid _ _ _ _ _ Hdr) as Hs. rewrite str_bytes_length in Hs.
    unfold data_at.
    apply wp_cons. cbn [step exec_basic mkval]. apply wp_cons. cbn [step exec_basic mkval]. apply wp_nil.
    split; [exact Ht |]. exists hp. split; [apply grown_refl, A |].
    exists (GS s0), [V32 (wrap I32 (Z.of_N (db + N.of_nat (length (c_data c)))));
                     V32 (wrap I32 (Z.of_nat (String.length s0)))].
    split; [reflexivity |]. split; [reflexivity |].
    rewrite !(wrap_small I32) by (rewrite modulus32; lia).
    cbn [fsR]. rewrite N2Z.id. split; [split; [lia |]; split; [reflexivity |]; split; [unfold inb; lia | exact Hs] |].
    eapply outs_sub; [| | exact Hd]; lia.
  - cbn [cexp cconst] in Hc.
    match type of Hc with context [?F l c] =>
      match type of F with list gv -> cst -> _ =>
        assert (E : forall l0 c0, F l0 c0 = cexps L db Gs Rs (map XConst l0) c0);
        [ let l1 := fresh "l1" in let IHl := fresh "IHl" in let x := fresh "x" in
          intros l1; induction l1 as [|x l1 IHl]; intros c0; [reflexivity |];
          cbn [cexps map cexp]; destruct (cconst db x c0) as [[[? ?] ?]|]; [rewrite IHl; reflexivity | reflexivity]
        | rewrite E in Hc; clear E ]
      end
    end.
    destruct (cexps L db Gs Rs (map XConst l) c) as [[[ts codes] c1]|] eqn:E1; [| discriminate].
    destruct (mk_record ts c1) as [mk c2] eqn:Em. injection Hc as <- <- <-.
    eapply rec_genR; [| exact E1 | exact Em |].
    + apply Forall_map. eapply Forall_impl; [| exact IH]. intros x Hx. split.
      * intros Gs' Rs' c0 t0 code0 c0' Hc0. exact (cconst_sim L db Gs' Rs' x c0 t0 code0 c0' Hc0).
      * intros Gs' Rs' c0 t0 code0 c0' Hc0. apply full_simR, Hx, Hc0.
    + intros G rho vs Evs. rewrite gevals_const in Evs. injection Evs as <-. reflexivity.
  - cbn [cexp cconst] in Hc. destruct (cconst db x c) as [[[ta ca] c1]|] eqn:E1; [| discriminate].
    destruct (mk_sum 0 ta c1) as [mk c2] eqn:Em. injection Hc as <- <- <-.
    eapply (sum_genR _ _ _ _ _ _ _ _ _ _ _ _ 0 ta YBot GInl);
      [exact (IH _ _ _ _ _ _ E1) | exact (proj1 (cconst_sim L db Gs Rs x c _ _ _ E1)) | exact Em | lia | |].
    + intros G rho x0 Ex. cbn [geval] in Ex |- *. injection Ex as <-. reflexivity.
    + intros a b m lim p x0 Hp Hi Ht Hx O. cbn [fsR]. rewrite N2Z.id. split; [| exact O]. split; [lia |].
      split; [exact Hi |]. split; [exact Ht | exact Hx].
  - cbn [cexp cconst] in Hc. destruct (cconst db x c) as [[[ta ca] c1]|] eqn:E1; [| discriminate].
    destruct (mk_sum 1 ta c1) as [mk c2] eqn:Em. injection Hc as <- <- <-.
    eapply (sum_genR _ _ _ _ _ _ _ _ _ _ _ _ 1 YBot ta GInr);
      [exact (IH _ _ _ _ _ _ E1) | exact (proj1 (cconst_sim L db Gs Rs x c _ _ _ E1)) | exact Em | lia | |].
    + intros G rho x0 Ex. cbn [geval] in Ex |- *. injection Ex as <-. reflexivity.
    + intros a b m lim p x0 Hp Hi Ht Hx O. cbn [fsR]. rewrite N2Z.id. split; [| exact O]. split; [lia |].
      split; [exact Hi |]. split; [exact Ht | exact Hx].
  - revert c t code c' Hc. induction IH as [|x l Hx Hl IHl]; intros c t code c' Hc.
    + cbn [cexp cconst] in Hc. injection Hc as <- <- <-. intros M F G rho s st hp cE a b He Hi.
      apply wp_cons. cbn [step exec_basic mkval]. apply wp_nil.
      split; [exact (fpreR_types _ _ _ _ _ _ _ _ _ _ _ _ _ Hi) |].
      exists hp. split; [apply grown_refl, (fpreR_arena _ _ _ _ _ _ _ _ _ _ _ _ _ Hi) |].
      exists (GL []), [V32 0]. split; [reflexivity |]. split; [reflexivity |].
      cbn [fsR cells cellsO]. split; [split; [lia | reflexivity] | exact I].
    + assert (Eq : cexp L db Gs Rs (XConst (GL (x :: l))) c =
                     (do '(tx, cx, c1) <- cexp L db Gs Rs (XConst x) c;
                      do '(tr, cr, c2) <- cexp L db Gs Rs (XConst (GL l)) c1;
                      do 'te <- elem tr;
                      do 'te' <- join tx te;
                      let (mk, c3) := mk_cell te' c2 in Some (YL te', cx ++ cr ++ mk, c3))) by reflexivity.
      rewrite Eq in Hc. clear Eq.
      destruct (cexp L db Gs Rs (XConst x) c) as [[[tx cx] c1]|] eqn:E1; [| discriminate].
      destruct (cexp L db Gs Rs (XConst (GL l)) c1) as [[[tr cr] c2]|] eqn:E2; [| discriminate].
      destruct (elem tr) as [te|] eqn:Ee; [| discriminate].
      destruct (join tx te) as [te'|] eqn:J; [| discriminate].
      destruct (mk_cell te' c2) as [mk c3] eqn:Em. injection Hc as <- <- <-.
      eapply cons_genR; [exact (Hx _ _ _ _ _ _ E1) | exact (proj1 (cconst_sim L db Gs Rs x c _ _ _ E1))
                        | exact (IHl _ _ _ _ E2) | exact (proj1 (cconst_sim L db Gs Rs (GL l) c1 _ _ _ E2))
                        | exact Ee | exact J | exact Em |].
      intros G rho x0 l0 E3 E4. cbn [geval] in E3, E4 |- *. injection E3 as <-. injection E4 as <-. reflexivity.
  - cbn [cexp cconst] in Hc. discriminate.
  - cbn [cexp cconst] in Hc. discriminate.
  - cbn [cexp cconst] in Hc. discriminate.
Qed.

Lemma const_simR : forall L db g, sime_r L db (XConst g).
Proof.
  intros L db g. split.
  - intros Gs Rs c t code c' Hc. exact (cconst_sim L db Gs Rs g c t code c' Hc).
  - intros Gs Rs c t code c' Hc. apply full_simR, const_full, Hc.
Qed.

(** ** Binding forms: [XWith], [XGLet] *)

Lemma fpreR_set : forall a b L db M cE Gs Rs G rho n hp s Es vs ls' n',
  fpreR a b L db M cE Gs Rs G rho n hp s -> map typeof ls' = map typeof (s_locals s) -> frame n (s_locals s) ls' ->
  fenvR a b (mem_bytes (s_mem s)) hp ls' Es vs -> menv (mem_bytes (s_mem s)) hp ls' Es vs -> mbound n' Es -> (n <= n')%nat ->
  fpreR a b L db M cE Gs Es G vs n' hp (with_locals s ls').
Proof.
  intros a b L db M cE Gs Rs G rho n hp s Es vs ls' n' [Hi [Hb [Hd [HG HR]]]] T F Fe Me B Ln.
  pose proof Hi as [_ [_ [_ [_ [_ [_ [BG _]]]]]]].
  split; [eapply minv_set; eauto |]. split; [exact Hb |]. split; [exact Hd |]. cbn [s_mem s_locals with_locals].
  split; [eapply fenvR_after; [exact HG | exact BG | exact F | apply mono_refl] | exact Fe].
Qed.

Lemma fenvR_menv : forall a b m lim ls Es vs, fenvR a b m lim ls Es vs -> menv m lim ls Es vs.
Proof.
  intros a b m lim ls Es vs H. eapply Forall2_impl; [| exact H]. intros e v He. unfold gloc. exact (fsR_rflat _ _ _ _ _ _ _ He).
Qed.

Lemma with_simR : forall L db es b, Forall (sime_r L db) es -> sime_r L db b -> sime_r L db (XWith es b).
Proof.
  intros L db es eb IH IHb. split; [apply with_sim; [eapply Forall_impl; [| exact IH]; intros e He; apply He | apply IHb] |].
  intros Gs Rs c t code c' Hc. apply full_simR.
  assert (Ec : cexp L db Gs Rs (XWith es eb) c =
                 (do '(ts, codes, c1) <- cexps L db Gs Rs es c;
                  let (ks, c2) := fresh_many ts c1 in
                  do '(tb, cb, c3) <- cexp L db Gs (combine ts ks) eb c2;
                  Some (tb, codes ++ set_all ts ks ++ cb, c3)))
    by (cbn [cexp]; fold_cexps L db Gs Rs; reflexivity).
  rewrite Ec in Hc. clear Ec.
  destruct (cexps L db Gs Rs es c) as [[[ts codes] c1]|] eqn:E1; [| discriminate].
  destruct (fresh_many ts c1) as [ks c2] eqn:Ef.
  destruct (cexp L db Gs (combine ts ks) eb c2) as [[[tb cb] c3]|] eqn:E2; [| discriminate].
  injection Hc as <- <- <-.
  destruct (cexps_simR _ _ _ _ _ _ _ _ _ IH E1) as [X1 W1].
  destruct (fresh_many_ext _ _ _ _ Ef) as [X2 [Lks Fb]].
  pose proof (sime_f_full _ _ _ _ _ _ _ _ _ IHb E2) as W3. destruct (proj1 IHb _ _ _ _ _ _ E2) as [X3 _].
  intros M F G rho s st hp cE a b He Hi.
  assert (He2 : ext c2 cE) by (eapply ext_trans; [exact X3 | exact He]).
  assert (He1 : ext c1 cE) by (eapply ext_trans; [exact X2 | exact He2]).
  pose proof (ext_length _ _ X1) as L01. pose proof (ext_length _ _ X2) as L12.
  apply wp_app. eapply wp_mono; [| apply (W1 M F G rho s st hp cE a b He1 Hi)].
  intros s1 st1 [Ht1 [hp1 [Gr1 [vs [wss [Evs [-> Rs1]]]]]]].
  pose proof (fpreR_after _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hi L01 Ht1 Gr1) as Hi1.
  pose proof Gr1 as [_ [_ [A1 _]]].
  apply wp_app. apply (set_all_okR M (exec F M) ts c1 ks c2 cE s1 wss vs st (mem_bytes (s_mem s1)) hp1 a b);
    [exact Ef | exact He2 | exact Ht1 | exact Rs1 |].
  intros ls' T' O' Me'.
  assert (F' : frame (length (c_locals c1)) (s_locals s1) ls') by (intros i Hi'; apply O'; left; exact Hi').
  assert (Hib : fpreR a b L db M cE Gs (combine ts ks) G vs (length (c_locals c2)) hp1 (with_locals s1 ls')).
  { eapply fpreR_set; [exact Hi1 | exact T' | exact F' | exact Me' | eapply fenvR_menv; exact Me' | | exact L12].
    eapply Forall_impl; [| exact Fb]. intros e [_ H2]. exact H2. }
  eapply wp_mono; [| apply (W3 M F G vs (with_locals s1 ls') st hp1 cE a b He Hib)].
  intros s3 st3 [Ht3 [hp3 [Gr3 [v [ws [Ev [-> Rv]]]]]]].
  split; [exact Ht3 |]. exists hp3. split.
  - eapply grown_trans; [exact L01 | exact Gr1 |].
    eapply grown_trans; [exact L12 | apply grown_locals; [exact A1 | exact F'] | exact Gr3].
  - exists v, ws. split; [rewrite geval_with, Evs; exact Ev | auto].
Qed.

Lemma fpreR_bindg' : forall a b L db M cE Gs Rs G rho n hp s t k v ls',
  fpreR a b L db M cE Gs Rs G rho n hp s -> (n <= k)%nat ->
  map typeof ls' = map typeof (s_locals s) -> frame k (s_locals s) ls' ->
  fsR a b (mem_bytes (s_mem s)) hp t (lslice ls' k (nflat t)) v ->
  fpreR a b L db M cE (Gs ++ [(t, k)]) Rs (G ++ [v]) rho (k + nflat t) hp (with_locals s ls').
Proof.
  intros a b L db M cE Gs Rs G rho n hp s t k v ls' [Hi [Hb [Hd [HG HR]]]] Lk T F Hl.
  pose proof Hi as [_ [_ [_ [_ [_ [_ [BG BR]]]]]]].
  split; [eapply minv_bindg'; [exact Hi | exact Lk | exact T | exact F | unfold gloc; eapply fsR_rflat; eauto] |].
  split; [exact Hb |]. split; [exact Hd |]. cbn [s_mem s_locals with_locals].
  split; [apply Forall2_app; [eapply (fenvR_after _ _ _ _ _ _ _ _ k); [exact HG | eapply mbound_mono; [| exact BG]; lia | exact F | apply mono_refl] | constructor; [exact Hl | constructor]] |].
  eapply (fenvR_after _ _ _ _ _ _ _ _ k); [exact HR | eapply mbound_mono; [| exact BR]; lia | exact F | apply mono_refl].
Qed.

Lemma glet_simR : forall L db ea eb, sime_r L db ea -> sime_r L db eb -> sime_r L db (XGLet ea eb).
Proof.
  intros L db ea eb IHa IHb. split; [apply glet_sim; [apply IHa | apply IHb] |].
  intros Gs Rs cc t code c' Hc. apply full_simR. cbn [cexp] in Hc.
  destruct (cexp L db Gs Rs ea cc) as [[[ta ca] c1]|] eqn:E1; [| discriminate].
  unfold fresh in Hc. cbn [fst snd] in Hc.
  destruct (cexp L db (Gs ++ [(ta, length (c_locals c1))]) Rs eb
             (mk_cst (c_locals c1 ++ flat ta) (c_data c1) (c_insts c1))) as [[[tb cb] c3]|] eqn:E2;
    [| discriminate].
  injection Hc as <- <- <-.
  pose proof (sime_f_full _ _ _ _ _ _ _ _ _ IHa E1) as W1. destruct (proj1 IHa _ _ _ _ _ _ E1) as [X1 _].
  pose proof (sime_f_full _ _ _ _ _ _ _ _ _ IHb E2) as W2. destruct (proj1 IHb _ _ _ _ _ _ E2) as [X2 _].
  assert (X12 : ext c1 (mk_cst (c_locals c1 ++ flat ta) (c_data c1) (c_insts c1))) by apply ext_fresh.
  intros M F G rho s st hp cE a b He Hi.
  assert (He2 : ext (mk_cst (c_locals c1 ++ flat ta) (c_data c1) (c_insts c1)) cE)
    by (eapply ext_trans; [exact X2 | exact He]).
  assert (He1 : ext c1 cE) by (eapply ext_trans; [exact X12 | exact He2]).
  assert (L01 : (length (c_locals cc) <= length (c_locals c1))%nat) by (apply ext_length, X1).
  apply wp_app. eapply wp_mono; [| apply (W1 M F G rho s st hp cE a b He1 Hi)].
  intros s1 st1 [Ht1 [hp1 [Gr1 [va [wsa [Eva [-> Ra]]]]]]].
  pose proof (fpreR_after _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hi L01 Ht1 Gr1) as Hi1.
  pose proof (fsR_rflat _ _ _ _ _ _ _ Ra) as Ra'.
  destruct (fresh_at (s_locals s1) c1 (flat ta) cE Ht1 He2) as [Lk Tk].
  apply wp_app.
  apply (wp_bind M (exec F M) (nflat ta) (length (c_locals c1)) wsa s1 st);
    [exact (rflat_length _ _ _ _ _ Ra') | exact Lk | unfold nflat; rewrite Tk; symmetry; exact (rflat_shape _ _ _ _ _ Ra') |].
  intros ls2 T2 O2 S2.
  assert (F2 : frame (length (c_locals c1)) (s_locals s1) ls2) by (intros i Hi'; apply O2; lia).
  assert (Hi2 : fpreR a b L db M cE (Gs ++ [(ta, length (c_locals c1))]) Rs (G ++ [va]) rho
                  (length (c_locals (mk_cst (c_locals c1 ++ flat ta) (c_data c1) (c_insts c1)))) hp1 (with_locals s1 ls2)).
  { replace (length (c_locals (mk_cst (c_locals c1 ++ flat ta) (c_data c1) (c_insts c1))))
      with (length (c_locals c1) + nflat ta)%nat by (cbn; rewrite length_app; reflexivity).
    apply fpreR_bindg' with (n := length (c_locals c1)); [exact Hi1 | lia | exact T2 | exact F2 |].
    rewrite S2. exact Ra. }
  eapply wp_mono; [| apply (W2 M F (G ++ [va]) rho (with_locals s1 ls2) st hp1 cE a b He Hi2)].
  intros s3 st3 [Ht3 [hp3 [Gr3 [vb [wsb [Evb [-> Rb]]]]]]].
  split; [exact Ht3 |]. exists hp3.
  split.
  { eapply grown_trans; [exact L01 | exact Gr1 |].
    eapply grown_trans; [| apply grown_locals; [exact (fpreR_arena _ _ _ _ _ _ _ _ _ _ _ _ _ Hi1) | exact F2] | exact Gr3].
    cbn. rewrite length_app. lia. }
  exists vb, wsb. split; [cbn [geval]; rewrite Eva; exact Evb | auto].
Qed.

Print Assumptions mk_cell_okR.
Print Assumptions const_simR.
Print Assumptions with_simR.
Print Assumptions glet_simR.
Print Assumptions cons_simR.
Print Assumptions case_simR.
Print Assumptions inl_simR.
Print Assumptions tup_simR.
Print Assumptions proj_simR.
