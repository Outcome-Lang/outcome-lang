(** * The tick theorem: the epilogue's list outputs, and the entry

    Continues [GirWasmTick] (the boundary, the prologue, the loops, the
    epilogue's invariant [oinv]): [outl_wp] ([out_code] on a list of rows),
    [outs_code_wp] (every output), [compile_tick_sound]. *)

From Stdlib Require Import Ascii String ZArith NArith List Bool Lia.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Order Expr Plan Gir WasmSub GirWasm GirWasmAlloc GirWasmProof GirWasmFrag GirWasmMem
  GirWasmSim GirWasmLoop GirWasmLoopSim GirWasmFoldL GirWasmMap GirWasmArith WasmCodec GirWasmTick.
Import ListNotations.

Local Open Scope Z_scope.

(** Distinct locals, from a [NoDup] list of them (kept folded: [lia] would
    split on every disequality). *)
Ltac dk := match goal with Nd : NoDup _ |- ?x <> ?y =>
  let E := fresh "E" in intro E; rewrite E in Nd; clear -Nd;
  repeat match goal with H : NoDup (_ :: _) |- _ => apply NoDup_cons_iff in H; destruct H end;
  cbn [In] in *; tauto end.

Ltac sne := match goal with |- context [nth_error (s_locals (setl ?s ?k ?v)) ?x] =>
  match goal with H : lv _ k _ |- _ => rewrite (setl_ne s k v x _ H) by (first [assumption | dk]) end end.

(** An output that is a list of rows ([YL (YRaw tys)]): [out_code] counts
    its cells, allocates an array, copies each row's bytes into it, and
    writes the array's (ptr, count) into the header. *)

Lemma lv_typed : forall s s0 k w0, map typeof (s_locals s) = map typeof (s_locals s0) -> lv s0 k w0 ->
  exists w, lv s k w /\ typeof w = typeof w0.
Proof. intros s s0 k w0 T H. exact (typeof_at _ _ k w0 T H). Qed.

Lemma wp_tee : forall M run k rest s v st P w, lv s k w -> typeof w = typeof v ->
  wp M run rest (setl s k v) (v :: st) P -> wp M run (ILocalTee k :: rest) s (v :: st) P.
Proof.
  intros M run k rest s v st P w H T W. apply wp_cons. cbn [step exec_basic]. unfold lv in H.
  rewrite (set_val_lset _ _ _ _ H T). exact W.
Qed.

Lemma up_1 : forall x, up 1 x = x.
Proof. intros x. unfold up. rewrite N.sub_diag, N.add_0_r, N.div_1_r, N.mul_1_r. reflexivity. Qed.

Lemma up_le : forall k x, (k <> 0)%N -> (up k x <= x + k - 1)%N.
Proof. intros k x Hk. unfold up. pose proof (N.mul_div_le (x + (k - 1)) k Hk). lia. Qed.

(** A row of flat columns read below [lim] ends below [lim]. *)
Lemma flds_ty_end : forall m lim tys a off gs, forallb wc_flat tys = true -> flds_ty m lim tys a off gs ->
  (a + off <= lim)%N -> (a + ty_end tys off <= lim)%N.
Proof.
  induction tys as [|t tys IH]; intros a off gs Fl H Ho; [exact Ho |].
  cbn [forallb] in Fl. apply andb_true_iff in Fl as [Ft Fs].
  destruct gs as [|g gs]; cbn [flds_ty] in H; [contradiction |]. destruct H as [Hg Hr].
  unfold ty_end. cbn [fold_left]. fold (ty_end tys (up (talign t) off + msize_ty t)%N).
  apply (IH a _ gs Fs Hr).
  destruct t; try discriminate; destruct g; cbn [rmem_ty] in Hg; try contradiction; cbn [talign msize_ty] in *; unfold inb in *.
  all: first [rewrite up_1; lia | lia].
Qed.

Lemma wrap_mul_l : forall t x y, wrap t (wrap t x * y) = wrap t (x * y).
Proof. intros. unfold wrap. rewrite Z.mul_mod_idemp_l by (pose proof (modulus_pos t); lia). reflexivity. Qed.

Lemma wrap_mul_r : forall t x y, wrap t (x * wrap t y) = wrap t (x * y).
Proof. intros. unfold wrap. rewrite Z.mul_mod_idemp_r by (pose proof (modulus_pos t); lia). reflexivity. Qed.

Lemma wp_if_skip : forall M run a rest s st P, wp M run rest s st P -> wp M run (IIf None a [] :: rest) s (V32 0 :: st) P.
Proof. intros M run a rest s st P H. apply wp_if. rewrite if_wrap0. apply wp_nil. split; [reflexivity | exact H]. Qed.

Lemma wp_if_trap : forall M run rest s z st P, wrap I32 z <> 0 -> wp M run (IIf None [IUnreachable] [] :: rest) s (V32 z :: st) P.
Proof.
  intros M run rest s z st P H. apply wp_if. destruct (Z.eqb_spec (wrap I32 z) 0) as [E | _]; [contradiction |].
  apply wp_trap.
Qed.

Lemma outl_wp : forall M F kr kh kq kc kd ki kn kb j off tys m0 hp0 h n pre rd pz a l s hp st rest
    (P : state -> list val -> Prop) wq wc wd wi wn wb,
  nth_error (wm_funcs M) 0 = Some alloc ->
  NoDup [kr; kh; kq; kc; kd; ki; kn; kb] ->
  lv s kr (V32 pz) -> lv s kh (V32 (Z.of_N h)) ->
  lv s kq wq -> lv s kc wc -> lv s kd wd -> lv s ki wi -> lv s kn wn -> lv s kb wb ->
  typeof wq = I32 -> typeof wc = I32 -> typeof wd = I32 -> typeof wi = I32 -> typeof wn = I64 -> typeof wb = I64 ->
  0 <= pz < 2 ^ 32 -> a = (Z.to_N pz + off)%N ->
  rmem m0 hp0 (YL (YRaw tys)) a (GL l) -> forallb wc_flat tys = true ->
  oinv m0 hp0 h n pre rd s hp -> length pre = j -> (j < n)%nat -> (hp0 <= hp)%N ->
  (forall s' hp' rows, oinv m0 hp0 h n (pre ++ [tys]) (rd ++ [rows]) s' hp' -> unrows_w (GL l) = Some rows ->
     map typeof (s_locals s') = map typeof (s_locals s) -> lv s' kr (V32 pz) -> lv s' kh (V32 (Z.of_N h)) ->
     tl (s_globals s') = tl (s_globals s) -> (hp <= hp')%N -> wp M (exec F M) rest s' st P) ->
  wp M (exec F M) (out_code kr kh kq kc kd ki kn kb j off (msize (YRaw tys)) ++ rest) s st P.
Proof.
  intros M F kr kh kq kc kd ki kn kb j off tys m0 hp0 h n pre rd pz a l s hp st rest P wq wc wd wi wn wb
    Hf Nd Kr Kh Kq Kc Kd Ki Kn Kb Tq Tc Td Ti Tn Tb Rp Ea Hv Fl Hi Lj Hj Lh HQ.
  pose proof Hi as [A [H1 [H2 [Sb [Lr [Lp Ho]]]]]].
  pose proof A as [g' [Eg [Hle [H8 [H32 Hpg]]]]].
  set (rs := msize (YRaw tys)) in *.
  destruct Hv as [Hb Hcl]. unfold inb in Hb. set (c0 := ldN m0 a) in *.
  set (len := length l).
  assert (Ll : Z.of_nat len < 2 ^ 32) by (apply (cells_len _ m0 hp0 c0 l Hcl); lia).
  destruct (all_some_intro unrow l) as [rows [Erows _]].
  { intros x Hx. destruct (cells_in _ _ _ _ _ x Hcl Hx) as [b Hb']. exact (raw_unrow _ _ _ _ _ Hb'). }
  assert (Ec0 : ld (mem_bytes (s_mem s)) a 4 = Z.of_N c0).
  { unfold c0, ldN. rewrite Z2N.id by apply ld4_range. apply ld_ext. intros y Hy. apply Sb. lia. }
  assert (Hc32 : (c0 < 2 ^ 32)%N) by (unfold c0, ldN; pose proof (ld4_range m0 a); lia).
  unfold out_code. cbn [app].
  (* kq := the first cell; kn := 0; kc := kq *)
  apply wp_lget with (w := V32 pz); [exact Kr |].
  apply wp_load32; [exact Rp | rewrite <- Ea; lia |]. rewrite <- Ea, Ec0.
  apply (wp_lset' M _ kq _ s st _ (V32 (Z.of_N c0)) wq Kq Tq).
  set (s1 := setl s kq (V32 (Z.of_N c0))).
  assert (L1 : forall k, k <> kq -> nth_error (s_locals s1) k = nth_error (s_locals s) k) by (intros; unfold s1; sne; reflexivity).
  assert (Kn1 : lv s1 kn wn) by (unfold lv; rewrite L1 by (first [assumption | dk]); exact Kn).
  apply wp_cons. cbn [step exec_basic mkval]. change (wrap I64 0) with 0.
  apply (wp_lset' M _ kn _ s1 st _ (V64 0) wn) ; [unfold lv; rewrite L1 by (first [assumption | dk]); exact Kn | exact Tn |].
  set (s2 := setl s1 kn (V64 0)).
  assert (L2 : forall k, k <> kq -> k <> kn -> nth_error (s_locals s2) k = nth_error (s_locals s) k)
    by (intros; unfold s2; sne; apply L1; auto).
  assert (Kc2w : lv s2 kc wc) by (unfold lv; rewrite L2 by (first [assumption | dk]); exact Kc).
  assert (Kq2 : lv s2 kq (V32 (Z.of_N c0))) by (unfold s2, lv; sne; eapply lv_setl_same; exact Kq).
  apply wp_lget with (w := V32 (Z.of_N c0)); [exact Kq2 |].
  apply (wp_lset' M _ kc _ s2 st _ (V32 (Z.of_N c0)) wc) ; [unfold lv; rewrite L2 by (first [assumption | dk]); exact Kc | exact Tc |].
  set (s3 := setl s2 kc (V32 (Z.of_N c0))).
  assert (T3 : map typeof (s_locals s3) = map typeof (s_locals s)).
  { unfold s3. rewrite (typeof_setl s2 kc _ wc) by (try (unfold lv; rewrite L2 by (first [assumption | dk]); exact Kc); exact Tc).
    unfold s2. rewrite (typeof_setl s1 kn _ wn) by (try (unfold lv; rewrite L1 by (first [assumption | dk]); exact Kn); exact Tn).
    unfold s1. apply (typeof_setl s kq (V32 (Z.of_N c0)) wq Kq Tq). }
  assert (L3 : forall k, k <> kq -> k <> kn -> k <> kc -> nth_error (s_locals s3) k = nth_error (s_locals s) k)
    by (intros; unfold s3; sne; apply L2; auto).
  assert (Mem3 : s_mem s3 = s_mem s) by (unfold s3, s2, s1; rewrite !setl_mem; reflexivity).
  assert (Glob3 : s_globals s3 = s_globals s) by (unfold s3, s2, s1; rewrite !setl_globals; reflexivity).
  (* the count *)
  apply (count_loop_wp M F kc kn (rmem m0 hp0 (YRaw tys)) m0 hp0 l c0 s3 st _ P ltac:(dk) Hcl ltac:(lia)).
  { rewrite Mem3. exact Sb. }
  { rewrite Mem3. lia. }
  { eapply lv_setl_same. unfold lv. rewrite L2 by (first [assumption | dk]). exact Kc. }
  { unfold s3, lv. sne. eapply lv_setl_same. unfold lv. rewrite L1 by (first [assumption | dk]). exact Kn. }
  intros s4 T4 G4 M4 O4 Kn4. fold len in Kn4.
  assert (T4s : map typeof (s_locals s4) = map typeof (s_locals s)) by (rewrite T4; exact T3).
  assert (L4 : forall k, k <> kq -> k <> kn -> k <> kc -> nth_error (s_locals s4) k = nth_error (s_locals s) k)
    by (intros; rewrite O4 by (first [assumption | dk]); apply L3; auto).
  assert (Kq4 : lv s4 kq (V32 (Z.of_N c0))) by (unfold lv; rewrite O4 by (first [assumption | dk]); unfold s3; sne; exact Kq2).
  (* rs * len fits: the wraps are exact *)
  assert (Hrs : len = 0%nat \/ (rs < 2 ^ 32)%N).
  { destruct l as [|x l'] eqn:El; [left; reflexivity | right].
    destruct (cells_at _ m0 hp0 (x :: l') c0 0 x Hcl eq_refl) as [_ [Hib Hx]]. cbn [cptr] in Hib, Hx.
    unfold inb, payload in Hib. destruct x; cbn [rmem] in Hx; try contradiction.
    destruct Hx as [gs [_ Hfl]]. pose proof (flds_ty_end _ _ _ _ _ _ Fl Hfl ltac:(unfold payload in *; lia)) as He.
    pose proof (up_le 8 (ty_end tys 0) ltac:(lia)). unfold rs. cbn [msize]. lia. }
  assert (Hprod : Z.of_N (rs * N.of_nat len) < 2 ^ 64)
    by (destruct Hrs as [Z0 | Hrs]; [rewrite Z0; cbn; lia |];
        assert (Z.of_N rs * Z.of_nat len < 2 ^ 32 * 2 ^ 32) by (apply Z.mul_lt_mono_nonneg; lia); lia).
  (* the count's bound check *)
  apply wp_lget with (w := V64 (Z.of_nat len)); [exact Kn4 |].
  apply wp_cons. cbn [step exec_basic mkval].
  apply wp_cons. cbn [step exec_basic as_t eval_rel bool_val].
  rewrite (wrap64_small (Z.of_nat len)) by lia. rewrite !wrap64_wrap.
  change (wrap I64 (2 ^ 32 - 1)) with (2 ^ 32 - 1).
  replace (2 ^ 32 - 1 <? Z.of_nat len) with false by (symmetry; apply Z.ltb_ge; lia).
  apply wp_if_skip.
  (* the size, and its bound check *)
  apply wp_lget with (w := V64 (Z.of_nat len)); [exact Kn4 |].
  apply wp_cons. cbn [step exec_basic mkval].
  apply wp_cons. cbn [step exec_basic as_t eval_bin mkval].
  match goal with |- wp _ _ _ _ (V64 ?x :: _) _ => replace x with (Z.of_N (rs * N.of_nat len))
    by (rewrite ?wrap64_wrap, ?wrap_mul_l, ?wrap_mul_r; rewrite wrap64_small by lia; lia) end.
  destruct (lv_typed s4 s kb wb T4s Kb) as [wb4 [Kb4 Tb4]].
  apply (wp_tee M _ kb _ s4 (V64 (Z.of_N (rs * N.of_nat len))) st _ wb4 Kb4 ltac:(rewrite Tb4, Tb; reflexivity)).
  set (s5 := setl s4 kb (V64 (Z.of_N (rs * N.of_nat len)))).
  apply wp_cons. cbn [step exec_basic mkval].
  apply wp_cons. cbn [step exec_basic as_t eval_rel bool_val].
  rewrite (wrap64_small (Z.of_N (rs * N.of_nat len))) by lia. rewrite !wrap64_wrap.
  change (wrap I64 (2 ^ 32 - 1)) with (2 ^ 32 - 1).
  destruct (Z.ltb_spec (2 ^ 32 - 1) (Z.of_N (rs * N.of_nat len))) as [Big | Small].
  { apply wp_if_trap. intro E. vm_compute in E. discriminate. }
  apply wp_if_skip.
  assert (Small' : (rs * N.of_nat len <= 2 ^ 32 - 1)%N) by lia.
  assert (Kb5 : lv s5 kb (V64 (Z.of_N (rs * N.of_nat len)))) by (eapply lv_setl_same; exact Kb4).
  apply wp_lget with (w := V64 (Z.of_N (rs * N.of_nat len))); [exact Kb5 |].
  apply wp_cons. cbn [step exec_basic]. rewrite wrap32_small by lia.
  (* the array: [alloc (rs * len)] *)
  assert (A5 : arena (s_globals s5) (s_mem s5) hp) by (unfold s5; rewrite setl_globals, setl_mem, G4, M4, Glob3, Mem3; exact A).
  apply wp_cons.
  pose proof (alloc_spec M F s5 (Z.of_N (rs * N.of_nat len)) st hp Hf A5 ltac:(lia)) as Ha.
  destruct (step M (exec F M) (ICall 0) s5 (V32 (Z.of_N (rs * N.of_nat len)) :: st)) as [s6 st6 | | | |];
    try exact I; try contradiction.
  destruct Ha as [-> [Ls6 [A6 [Tg6 [Sb6 Ms6]]]]]. rewrite N2Z.id in A6.
  set (d := hp) in *.
  assert (T5 : map typeof (s_locals s5) = map typeof (s_locals s))
    by (unfold s5; rewrite (typeof_setl s4 kb _ wb4 Kb4) by (rewrite Tb4, Tb; reflexivity); exact T4s).
  assert (L5 : forall k, k <> kq -> k <> kn -> k <> kc -> k <> kb -> nth_error (s_locals s5) k = nth_error (s_locals s) k)
    by (intros; unfold s5; sne; apply L4; auto).
  destruct (lv_typed s6 s kd wd ltac:(rewrite Ls6; exact T5) Kd) as [wd6 [Kd6 Td6]].
  apply (wp_lset' M _ kd _ s6 st _ (V32 (Z.of_N d)) wd6 Kd6 ltac:(rewrite Td6, Td; reflexivity)).
  set (s7 := setl s6 kd (V32 (Z.of_N d))).
  assert (Kq7 : lv s7 kq (V32 (Z.of_N c0)))
    by (unfold s7, lv; sne; rewrite Ls6; unfold s5; sne; exact Kq4).
  apply wp_lget with (w := V32 (Z.of_N c0)); [exact Kq7 |].
  destruct (lv_typed s7 s kc wc ltac:(unfold s7; rewrite (typeof_setl s6 kd _ wd6 Kd6) by (rewrite Td6, Td; reflexivity); rewrite Ls6; exact T5) Kc)
    as [wc7 [Kc7 Tc7]].
  apply (wp_lset' M _ kc _ s7 st _ (V32 (Z.of_N c0)) wc7 Kc7 ltac:(rewrite Tc7, Tc; reflexivity)).
  set (s8 := setl s7 kc (V32 (Z.of_N c0))).
  assert (Kd8 : lv s8 kd (V32 (Z.of_N d))) by (unfold s8, lv; sne; eapply lv_setl_same; exact Kd6).
  apply wp_lget with (w := V32 (Z.of_N d)); [exact Kd8 |].
  assert (T8 : map typeof (s_locals s8) = map typeof (s_locals s)).
  { unfold s8. rewrite (typeof_setl s7 kc _ wc7 Kc7) by (rewrite Tc7, Tc; reflexivity).
    unfold s7. rewrite (typeof_setl s6 kd _ wd6 Kd6) by (rewrite Td6, Td; reflexivity). rewrite Ls6. exact T5. }
  destruct (lv_typed s8 s ki wi T8 Ki) as [wi8 [Ki8 Ti8]].
  apply (wp_lset' M _ ki _ s8 st _ (V32 (Z.of_N d)) wi8 Ki8 ltac:(rewrite Ti8, Ti; reflexivity)).
  set (s9 := setl s8 ki (V32 (Z.of_N d))).
  assert (T9 : map typeof (s_locals s9) = map typeof (s_locals s))
    by (unfold s9; rewrite (typeof_setl s8 ki _ wi8 Ki8) by (rewrite Ti8, Ti; reflexivity); exact T8).
  assert (L9 : forall k, k <> kq -> k <> kn -> k <> kc -> k <> kb -> k <> kd -> k <> ki ->
                 nth_error (s_locals s9) k = nth_error (s_locals s) k).
  { intros. unfold s9, s8, s7. repeat sne. rewrite Ls6. apply L5; auto. }
  assert (Mem9 : s_mem s9 = s_mem s6) by (unfold s9, s8, s7; rewrite !setl_mem; reflexivity).
  assert (Glob9 : s_globals s9 = s_globals s6) by (unfold s9, s8, s7; rewrite !setl_globals; reflexivity).
  assert (Mem5 : s_mem s5 = s_mem s) by (unfold s5; rewrite setl_mem, M4, Mem3; reflexivity).
  assert (Glob5 : s_globals s5 = s_globals s) by (unfold s5; rewrite setl_globals, G4, Glob3; reflexivity).
  pose proof A6 as [g6 [Eg6 [Hle6 [_ [H326 Hpg6]]]]].
  assert (Sb9 : same_below hp0 m0 (mem_bytes (s_mem s9))).
  { intros x Hx. rewrite Mem9, Sb6 by (rewrite Mem5; lia). rewrite Mem5. apply Sb, Hx. }
  (* the copy *)
  apply (copy_loop_wp M F kc ki (rmem m0 hp0 (YRaw tys)) m0 hp0 l c0 d rs s9 st _ P ltac:(dk) Hcl ltac:(lia) Sb9).
  { rewrite Mem9. unfold mem_size in *. lia. }
  { lia. }
  { rewrite Mem9. lia. }
  { lia. }
  { unfold s9, lv. sne. eapply lv_setl_same. exact Kc7. }
  { eapply lv_setl_same. exact Ki8. }
  intros s10 T10 G10 P10 O10 Mo10 Sh10. fold len in Mo10, Sh10.
  assert (Kh10 : lv s10 kh (V32 (Z.of_N h))) by (unfold lv; rewrite O10 by (first [assumption | dk]); rewrite L9 by (first [assumption | dk]); exact Kh).
  assert (Kd10 : lv s10 kd (V32 (Z.of_N d))) by (unfold lv; rewrite O10 by (first [assumption | dk]); unfold s9; sne; exact Kd8).
  assert (Kn10 : lv s10 kn (V64 (Z.of_nat len))).
  { unfold lv. rewrite O10 by (first [assumption | dk]). unfold s9, s8, s7. repeat sne. rewrite Ls6. unfold s5.
    sne. exact Kn4. }
  (* the header slot *)
  apply wp_lget with (w := V32 (Z.of_N h)); [exact Kh10 |].
  apply wp_lget with (w := V32 (Z.of_N d)); [exact Kd10 |].
  assert (Ms10 : mem_size (s_mem s10) = mem_size (s_mem s6)) by (unfold mem_size; rewrite P10, Mem9; reflexivity).
  apply wp_store32; [lia | rewrite N2Z.id, Ms10; lia |]. rewrite N2Z.id, (wrap32_small (Z.of_N d)) by lia.
  set (m11 := write_bytes (mem_bytes (s_mem s10)) (h + N.of_nat (8 * j)) (WasmSub.le_bytes 4 (Z.of_N d))).
  set (s11 := with_mem s10 (mk_mem m11 (mem_pages (s_mem s10)))).
  apply wp_lget with (w := V32 (Z.of_N h)); [exact Kh10 |].
  apply wp_lget with (w := V64 (Z.of_nat len)); [exact Kn10 |].
  apply wp_cons. cbn [step exec_basic]. rewrite (wrap32_small (Z.of_nat len)) by lia.
  apply wp_store32; [lia | rewrite N2Z.id; cbn [s11 with_mem s_mem];
                           change (mem_size (mk_mem m11 (mem_pages (s_mem s10)))) with (mem_size (s_mem s10)); rewrite Ms10; lia |].
  rewrite N2Z.id, (wrap32_small (Z.of_nat len)) by lia.
  set (m12 := write_bytes (mem_bytes (s_mem s11)) (h + N.of_nat (8 * j + 4)) (WasmSub.le_bytes 4 (Z.of_nat len))).
  set (s12 := with_mem s11 (mk_mem m12 (mem_pages (s_mem s11)))).
  assert (M12out : forall x, (x < h + 8 * N.of_nat j \/ h + 8 * N.of_nat j + 8 <= x)%N -> m12 x = mem_bytes (s_mem s10) x).
  { intros x Hx. unfold m12. rewrite write_bytes_out by (rewrite GirWasmProof.le_bytes_length; cbn [length]; lia).
    cbn [s11 with_mem s_mem mem_bytes]. unfold m11. apply write_bytes_out. rewrite GirWasmProof.le_bytes_length. cbn [length]. lia. }
  assert (M12q : ld m12 (h + 8 * N.of_nat j) 4 = Z.of_N d).
  { unfold m12. rewrite ld_write_out by (rewrite GirWasmProof.le_bytes_length; cbn [length]; lia).
    cbn [s11 with_mem s_mem mem_bytes]. unfold m11. replace (h + 8 * N.of_nat j)%N with (h + N.of_nat (8 * j))%N by lia.
    rewrite ld_write. apply Z.mod_small. change (2 ^ (8 * Z.of_nat 4)) with (2 ^ 32). lia. }
  assert (M12c : ld m12 (h + 8 * N.of_nat j + 4) 4 = Z.of_nat len).
  { unfold m12. replace (h + 8 * N.of_nat j + 4)%N with (h + N.of_nat (8 * j + 4))%N by lia.
    rewrite ld_write. apply Z.mod_small. change (2 ^ (8 * Z.of_nat 4)) with (2 ^ 32). lia. }
  assert (A12 : arena (s_globals s12) (s_mem s12) (d + rs * N.of_nat len)).
  { cbn [s12 s11 with_mem s_globals s_mem]. rewrite G10, Glob9. apply (arena_pages _ (s_mem s6)); [| cbn; rewrite P10, Mem9; reflexivity].
    exact A6. }
  (* the frame of this output: memory below [hp] kept but its slot *)
  assert (Keep : forall x, (x < hp)%N -> ~ (h + 8 * N.of_nat (length pre) <= x < h + 8 * N.of_nat n)%N ->
                   mem_bytes (s_mem s12) x = mem_bytes (s_mem s) x).
  { intros x Hx Hn. cbn [s12 with_mem s_mem mem_bytes]. rewrite M12out by (rewrite Lj in Hn; lia).
    rewrite Mo10 by (left; exact Hx). rewrite Mem9, Sb6 by (rewrite Mem5; lia). rewrite Mem5. reflexivity. }
  apply (HQ _ (d + rs * N.of_nat len)%N rows).
  - eapply oinv_snoc with (q := d) (c := (rs * N.of_nat len)%N) (L := (d + rs * N.of_nat len)%N).
    + eapply oinv_frame; [exact Hi | exact A12 | lia | exact Keep].
    + lia.
    + lia.
    + right. lia.
    + lia.
    + lia.
    + intros m' lim HL Hm. rewrite Lj. split; [unfold inb; lia |]. exists l.
      assert (Hm12 : forall x, (h + 8 * N.of_nat j <= x < h + 8 * N.of_nat j + 8)%N -> m' x = m12 x)
        by (intros x Hx; rewrite Hm by (right; left; rewrite Lj; exact Hx); reflexivity).
      assert (Hmd : forall x, (d <= x < d + rs * N.of_nat len)%N -> m' x = mem_bytes (s_mem s10) x)
        by (intros x Hx; rewrite Hm by (right; right; exact Hx); cbn [s12 with_mem s_mem mem_bytes]; apply M12out; lia).
      assert (Hm0 : forall x, (x < hp0)%N -> m' x = m0 x).
      { intros x Hx. rewrite Hm by (left; exact Hx). rewrite Keep by (try lia; rewrite Lj; lia). apply Sb, Hx. }
      assert (Eq' : ldN m' (h + 8 * N.of_nat j) = d).
      { unfold ldN. rewrite (ld_ext m' m12) by (intros y Hy; apply Hm12; lia). rewrite M12q. apply N2Z.id. }
      split; [rewrite (ld_ext m' m12) by (intros y Hy; apply Hm12; lia); rewrite M12c; reflexivity |].
      rewrite Eq'. split; [unfold inb; fold rs; lia |]. split; [| exact Erows].
      apply elems_intro. intros i x Ex.
      assert (Hil : (i < len)%nat) by (apply nth_error_Some; congruence).
      destruct (cells_at _ m0 hp0 l c0 i x Hcl Ex) as [_ [Hib Hx]]. unfold inb, payload in Hib.
      destruct (Sh10 i Hil) as [mc [Smc Shc]].
      assert (Hi1 : ((N.of_nat i + 1) * rs <= N.of_nat len * rs)%N) by (apply N.mul_le_mono_r; lia).
      eapply (rmem_reloc (YRaw tys) mc m' hp0 lim).
      * eapply rmem_mono; [| exact Hx]. split; [exact Smc | lia].
      * split; [intros y Hy; rewrite Hm0 by exact Hy; symmetry; apply Smc, Hy | lia].
      * intros y Hy. rewrite Hmd by lia. apply Shc. exact Hy.
      * fold rs. lia.
  - cbn [unrows_w]. exact Erows.
  - cbn [s12 s11 with_mem s_locals]. rewrite T10. exact T9.
  - unfold lv. cbn [s12 s11 with_mem s_locals]. rewrite O10 by (first [assumption | dk]). rewrite L9 by (first [assumption | dk]). exact Kr.
  - exact Kh10.
  - cbn [s12 s11 with_mem s_globals]. rewrite G10, Glob9, Tg6, Glob5. reflexivity.
  - lia.
Qed.

Print Assumptions outl_wp.

(** Every output, in order. *)

Lemma ltyp : forall s cF k t, map typeof (s_locals s) = cF -> nth_error cF k = Some t ->
  exists w, lv s k w /\ typeof w = t.
Proof.
  intros s cF k t E H. rewrite <- E, nth_error_map in H. unfold lv.
  destruct (nth_error (s_locals s) k) as [w|]; [| discriminate]. injection H as H. eauto.
Qed.

Lemma out_ok_yv : forall x tys, out_ok (YV x, tys) = true -> x = YRaw tys.
Proof.
  intros x tys H. unfold out_ok in H. cbn [fst snd] in H. apply orb_true_iff in H as [H | H].
  - unfold sub in H. cbn [join] in H. discriminate.
  - apply gty_eqb_eq in H. injection H as ->. reflexivity.
Qed.

Lemma out_ok_list : forall t tys, (forall x, t <> YV x) -> out_ok (t, tys) = true -> join t (YL (YRaw tys)) = Some (YL (YRaw tys)).
Proof.
  intros t tys Nv H. unfold out_ok in H. cbn [fst snd] in H. apply orb_true_iff in H as [H | H].
  - apply sub_join, H.
  - apply gty_eqb_eq in H. exfalso. exact (Nv _ H).
Qed.

Lemma yv_dec : forall t, (exists x, t = YV x) \/ (forall x, t <> YV x).
Proof. destruct t; try (right; intros x E; discriminate E). left. eauto. Qed.

Lemma outs_code_wp : forall M F kr kh kq kc kd ki kn kb cF m0 hp0 h n pz ts off l outs j pre rd s hp st rest
    (P : state -> list val -> Prop),
  nth_error (wm_funcs M) 0 = Some alloc -> NoDup [kr; kh; kq; kc; kd; ki; kn; kb] ->
  map typeof (s_locals s) = cF ->
  nth_error cF kq = Some I32 -> nth_error cF kc = Some I32 -> nth_error cF kd = Some I32 -> nth_error cF ki = Some I32 ->
  nth_error cF kn = Some I64 -> nth_error cF kb = Some I64 ->
  lv s kr (V32 pz) -> lv s kh (V32 (Z.of_N h)) -> 0 <= pz < 2 ^ 32 ->
  flds (rmem m0 hp0) ts (Z.to_N pz) off l ->
  length ts = length outs -> forallb out_ok (combine ts outs) = true -> forallb (forallb flat_col) outs = true ->
  oinv m0 hp0 h n pre rd s hp -> length pre = j -> (j + length outs = n)%nat -> (hp0 <= hp)%N ->
  (forall s' hp' rd', oinv m0 hp0 h n (pre ++ outs) (rd ++ rd') s' hp' -> all_some (map unrows_w l) = Some rd' ->
     lv s' kh (V32 (Z.of_N h)) -> tl (s_globals s') = tl (s_globals s) -> wp M (exec F M) rest s' st P) ->
  wp M (exec F M) (outs_code kr kh kq kc kd ki kn kb j ts (offsets off ts) outs ++ rest) s st P.
Proof.
  intros M F kr kh kq kc kd ki kn kb cF m0 hp0 h n pz ts. induction ts as [|t ts IH];
    intros off l outs j pre rd s hp st rest P Hf Nd Tl Eq Ec Ed Ei En Eb Kr Kh Rp Hfl Lo Ok Fo Hi Lj Ln Lh HQ.
  - destruct outs; [| discriminate]. destruct l; cbn in Hfl; [| contradiction]. cbn [outs_code app offsets].
    apply (HQ s hp []); [rewrite !app_nil_r; exact Hi | reflexivity | exact Kh | reflexivity].
  - destruct outs as [|tys outs]; [discriminate |]. destruct l as [|v l]; cbn in Hfl; [contradiction |].
    destruct Hfl as [Hv Hl]. cbn [length] in Lo. injection Lo as Lo.
    cbn [combine forallb] in Ok. apply andb_true_iff in Ok as [Ok1 Ok].
    cbn [forallb] in Fo. apply andb_true_iff in Fo as [Fo1 Fo]. rewrite flat_col_wc in Fo1.
    cbn [offsets outs_code]. rewrite <- app_assoc.
    set (a := (Z.to_N pz + up (galign t) off)%N) in *.
    pose proof Hi as [_ [_ [_ [_ [_ [Lp _]]]]]].
    assert (Hjn : (j < n)%nat) by (cbn [length] in Ln; lia).
    (* the rest, after this output *)
    assert (Cont : forall s' hp' rows, oinv m0 hp0 h n (pre ++ [tys]) (rd ++ [rows]) s' hp' -> unrows_w v = Some rows ->
                     map typeof (s_locals s') = cF -> lv s' kr (V32 pz) -> lv s' kh (V32 (Z.of_N h)) ->
                     tl (s_globals s') = tl (s_globals s) -> (hp <= hp')%N ->
                     wp M (exec F M) (outs_code kr kh kq kc kd ki kn kb (S j) ts
                                        (offsets (up (galign t) off + msize t) ts) outs ++ rest) s' st P).
    { intros s' hp' rows Hi' Er T' Kr' Kh' G' Le'.
      apply (IH _ l outs (S j) (pre ++ [tys]) (rd ++ [rows]) s' hp' st rest P Hf Nd T' Eq Ec Ed Ei En Eb Kr' Kh' Rp Hl Lo Ok Fo Hi');
        [rewrite length_app; cbn; lia | cbn [length] in Ln; lia | lia |].
      intros s2 hp2 rd2 Hi2 Er2 Kh2 G2. apply (HQ s2 hp2 (rows :: rd2)).
      - rewrite <- !app_assoc in Hi2. exact Hi2.
      - cbn [map all_some]. rewrite Er, Er2. reflexivity.
      - exact Kh2.
      - rewrite G2, G'. reflexivity. }
    destruct (yv_dec t) as [[x ->] | Nv].
    + apply out_ok_yv in Ok1. subst x.
      apply (outv_wp M F kr kh j (up (galign (YV (YRaw tys))) off) tys m0 hp0 h n pre rd pz a v s hp st _ P);
        try assumption; try reflexivity.
      { apply NoDup_cons_iff in Nd as [N1 _]. cbn in N1. auto. }
      intros s' rows Hi' Er Ls Gs. apply (Cont s' hp rows Hi' Er).
      * rewrite Ls. exact Tl.
      * unfold lv. rewrite Ls. exact Kr.
      * unfold lv. rewrite Ls. exact Kh.
      * rewrite Gs. reflexivity.
      * lia.
    + assert (Hj : join t (YL (YRaw tys)) = Some (YL (YRaw tys))) by (apply out_ok_list; assumption).
      destruct (join_rmem _ _ _ _ _ _ _ Hj Hv) as [Hv' _].
      destruct v as [| | | | | | | lv0 | | | ]; cbn [rmem] in Hv'; try (destruct Hv'; contradiction); try contradiction.
      assert (Ecode : match t with YV _ => [ILocalGet kh; ILocalGet kr; ILoad I32 None (up (galign t) off); IStore I32 None (N.of_nat (8 * j));
                                             ILocalGet kh; ILocalGet kr; ILoad I32 None (up (galign t) off + 4); IStore I32 None (N.of_nat (8 * j + 4))]
                      | _ => out_code kr kh kq kc kd ki kn kb j (up (galign t) off) (msize (YRaw tys)) end
                      = out_code kr kh kq kc kd ki kn kb j (up (galign t) off) (msize (YRaw tys)))
        by (destruct t; try reflexivity; exfalso; eapply Nv; reflexivity).
      rewrite Ecode.
      destruct (ltyp s cF kq I32 Tl Eq) as [wq [Kq Tq]]. destruct (ltyp s cF kc I32 Tl Ec) as [wc [Kc Tc]].
      destruct (ltyp s cF kd I32 Tl Ed) as [wd [Kd Td]]. destruct (ltyp s cF ki I32 Tl Ei) as [wi [Ki Ti]].
      destruct (ltyp s cF kn I64 Tl En) as [wn [Kn Tn]]. destruct (ltyp s cF kb I64 Tl Eb) as [wb [Kb Tb]].
      apply (outl_wp M F kr kh kq kc kd ki kn kb j (up (galign t) off) tys m0 hp0 h n pre rd pz a lv0 s hp st _ P
               wq wc wd wi wn wb Hf Nd Kr Kh Kq Kc Kd Ki Kn Kb Tq Tc Td Ti Tn Tb Rp eq_refl Hv' Fo1 Hi Lj Hjn Lh).
      intros s' hp' rows Hi' Er T' Kr' Kh' G' Le'. apply (Cont s' hp' rows Hi' Er); auto. rewrite T'. exact Tl.
Qed.

Print Assumptions outs_code_wp.

(** ** The tick entry *)

Lemma Forall2_nth_intro : forall {A B} (R : A -> B -> Prop) l1 l2, length l1 = length l2 ->
  (forall i x y, nth_error l1 i = Some x -> nth_error l2 i = Some y -> R x y) -> Forall2 R l1 l2.
Proof.
  intros A B R l1. induction l1 as [|x l1 IH]; intros [|y l2] L H; cbn in L; try discriminate; constructor.
  - apply (H 0%nat); reflexivity.
  - apply IH; [lia |]. intros i a b E1 E2. apply (H (S i)); assumption.
Qed.

Lemma nth_app_len : forall {A} (l x : list A) i, nth_error (l ++ x) (length l + i) = nth_error x i.
Proof. intros. rewrite nth_error_app2 by lia. f_equal. lia. Qed.

Lemma flat_cols_wc : forall outs, forallb (forallb flat_col) outs = forallb (forallb wc_flat) outs.
Proof. induction outs as [|ts outs IH]; [reflexivity |]. cbn. rewrite flat_col_wc, IH. reflexivity. Qed.

(** The epilogue of [ctick], at the first scratch local [k]. *)
Definition tick_epi (k : nat) (ts : list gty) (outs : list (list ty)) : list instr :=
  [ILocalSet k] ++ alloc_into (8 * N.of_nat (length outs)) (k + 1) ++
  outs_code k (k + 1) (k + 2) (k + 3) (k + 4) (k + 5) (k + 6) (k + 7) 0 ts (offsets 0 ts) outs ++ [ILocalGet (k + 1)].

Definition scratch : list vt := [I32; I32; I32; I32; I32; I32; I64; I64].

Lemma ctick_inv : forall L db p ins outs f c, ctick L db p ins outs = Some (f, c) ->
  exists Gs0 pro c0 Gs cd c1 ts cm c2,
    in_globals 0 ins (mk_cst [I32] [] []) = (Gs0, pro, c0) /\
    cdefs L db Gs0 (gp_defs p) c0 = Some (Gs, cd, c1) /\
    cexp L db Gs [] (gp_main p) c1 = Some (YT ts, cm, c2) /\
    length ts = length outs /\ forallb out_ok (combine ts outs) = true /\ forallb (forallb flat_col) outs = true /\
    c = mk_cst (c_locals c2 ++ scratch) (c_data c2) (c_insts c2) /\
    f = mk_func [I32] [I32] (skipn 1 (c_locals c2 ++ scratch)) (pro ++ cd ++ cm ++ tick_epi (length (c_locals c2)) ts outs).
Proof.
  intros L db p ins outs f c H. unfold ctick in H.
  destruct (forallb (forallb flat_col) outs) eqn:Fo; [| discriminate].
  destruct (in_globals 0 ins (mk_cst [I32] [] [])) as [[Gs0 pro] c0] eqn:Ein.
  destruct (cdefs L db Gs0 (gp_defs p) c0) as [[[Gs cd] c1]|] eqn:E1; [| discriminate].
  destruct (cexp L db Gs [] (gp_main p) c1) as [[[rt cm] c2]|] eqn:E2; [| discriminate].
  destruct rt as [| | | | | ts | | | | | | ]; try discriminate.
  destruct (Nat.eqb (length ts) (length outs) && forallb out_ok (combine ts outs)) eqn:Eok; [| discriminate].
  apply andb_true_iff in Eok as [Elen Eok]. apply Nat.eqb_eq in Elen.
  cbv beta iota zeta delta [fresh_vt c_locals c_data c_insts] in H.
  injection H as <- <-.
  exists Gs0, pro, c0, Gs, cd, c1, ts, cm, c2. repeat split; try assumption.
  - unfold scratch. rewrite <- !app_assoc. reflexivity.
  - unfold scratch, tick_epi. rewrite <- !app_assoc. cbn [app].
    rewrite !length_app. cbn [length]. repeat rewrite <- Nat.add_assoc. reflexivity.
Qed.

Definition tick_rows (v : gv) : option (list (list (list value))) :=
  match v with GT outs => all_some (map unrows_w outs) | _ => None end.

(** The tick theorem, for the programs of any fragment [P] whose
    expressions the simulation covers ([sime]): the host writes the
    inputs' image at [b] (below the arena's top [hp], the static data in
    place), calls the entry on [b]; a normal return [h] means GIR's
    [run_prog] on the boxed facts has a value whose output relations'
    rows are [rows], and the host's decode of the header at [h] is exactly
    [rows] (or the decoder's refusal, when a relation of rows without
    bytes would have two rows: [wc_oks]). *)
Theorem compile_tick_sound : forall L (P : ge -> bool), (forall e db, P e = true -> sime L db e) ->
  forall nt p ins outs M facts b img F g m hp s st,
  forallb P (gp_defs p) = true -> P (gp_main p) = true ->
  compile_tick L nt p ins outs = Some M ->
  arena g m hp -> Forall (fun d => data_ok (d_offset d) (d_bytes d) (mem_bytes m) hp) (wm_data M) ->
  encode_rels ins facts b = Some img -> wc_agrees (getm m) b img -> (N.of_nat (b + length img) <= hp)%N ->
  invoke F M (entry_index M) [V32 (Z.of_nat b)] g m = ONormal s st ->
  exists v rows h, run_prog p (map raw_rel facts) = Some v /\ tick_rows v = Some rows /\ st = [V32 h] /\
    decode_rels (getm (s_mem s)) outs (Z.to_nat h) = if wc_oks outs rows then Some rows else None.
Proof.
  intros L P HP nt p ins outs M facts b img F g m hp s st Hd Hmn Hc A Hdat He Hag Hb Hi.
  unfold compile_tick in Hc.
  set (db := heap_base nt) in *.
  destruct (ctick L db p ins outs) as [[f c]|] eqn:Ect; [| discriminate].
  destruct (ctick_inv L db p ins outs f c Ect) as (Gs0 & pro & c0 & Gs & cd & c1 & ts & cm & c2 & Ein & E1 & E2 & Lts & Eok & Fo & Ec & Ef).
  injection Hc as HM.
  set (k := length (c_locals c2)) in *.
  destruct (in_globals_static _ _ _ _ _ _ Ein) as [Ec0 [LG0 NG0]].
  set (n0 := length (c_locals c0)).
  assert (Ln0 : n0 = (1 + 2 * length ins)%nat) by (unfold n0; rewrite Ec0; cbn; rewrite repeat_length; reflexivity).
  assert (B0 : mbound n0 Gs0).
  { apply Forall_forall. intros e Hin. apply In_nth_error in Hin as [j Ej].
    assert (Hj : (j < length ins)%nat) by (rewrite <- LG0; apply nth_error_Some; congruence).
    destruct (nth_error ins j) as [tys|] eqn:Et; [| apply nth_error_None in Et; lia].
    rewrite (NG0 j tys Et) in Ej. injection Ej as <-. cbn. unfold nflat. cbn. lia. }
  destruct (cdefs_sim L P HP _ _ _ _ _ _ _ Hd B0 E1) as [B1 [X1 W1]].
  destruct (HP _ db Hmn _ _ _ _ _ _ E2) as [X2 W2].
  set (cE := mk_cst (c_locals c2 ++ scratch) (c_data c2) (c_insts c2)) in *.
  assert (X3 : ext c2 cE) by apply ext_fresh.
  assert (X13 : ext c1 cE) by (eapply ext_trans; [exact X2 | exact X3]).
  assert (X03 : ext c0 cE) by (eapply ext_trans; [exact X1 | exact X13]).
  subst c. subst M.
  set (top := round8 (db + N.of_nat (length (c_data cE)))) in *.
  set (M := mk_wmodule _ _ _ _ _ _) in *.
  assert (Eent : nth_error (wm_funcs M) (entry_index M) = Some f).
  { unfold entry_index. subst M. cbn [wm_funcs].
    replace (alloc :: pl_funcs L ++ c_insts cE ++ [reset_func top; f])
      with ((alloc :: pl_funcs L ++ c_insts cE ++ [reset_func top]) ++ [f]) by (cbn; rewrite <- !app_assoc; reflexivity).
    rewrite length_app. cbn [length]. rewrite Nat.add_1_r. cbn [pred]. apply nth_error_last. }
  assert (Hmo : mod_ok L M cE) by (exists [reset_func top; f]; reflexivity).
  assert (Hdo : data_ok db (c_data cE) (mem_bytes m) hp) by (subst M; cbn [wm_data] in Hdat; inversion Hdat; assumption).
  (* the locals at the call *)
  assert (LcE : exists a, c_locals cE = I32 :: a).
  { destruct X03 as [[a Ea] _]. rewrite Ea, Ec0. cbn. eexists; reflexivity. }
  destruct LcE as [aL EaL].
  assert (Ef' : fn_locals f = aL) by (rewrite Ef; cbn [fn_locals]; change (c_locals c2 ++ scratch) with (c_locals cE); rewrite EaL; reflexivity).
  (* the inputs *)
  assert (Hbl : (b + length img <= N.to_nat hp)%nat) by lia.
  destruct (enc_rels_rflat m (N.to_nat hp) ins facts b img He Hag Hbl) as (hsc & Lh & Lf & Hh & Hr).
  rewrite N2Nat.id in Hr.
  destruct (encode_rels_bounds _ _ _ _ He) as [Limg _].
  pose proof A as [g' [Eg [Hle [H8 [H32 Hpg]]]]].
  set (hs := map (fun pc => (Z.of_nat (fst pc), Z.of_nat (snd pc))) hsc).
  set (G0 := map raw_rel facts).
  set (Post := fun (s' : state) (st' : list val) => exists v rows hz, run_prog p G0 = Some v /\ tick_rows v = Some rows /\
                 st' = [V32 hz] /\ decode_rels (getm (s_mem s')) outs (Z.to_nat hz) = if wc_oks outs rows then Some rows else None).
  set (s0 := mk_state (V32 (Z.of_nat b) :: map default_val aL) g m).
  assert (T0 : map typeof (s_locals s0) = c_locals cE) by (rewrite EaL; unfold s0; cbn [s_locals map typeof]; rewrite typeof_defaults; reflexivity).
  destruct F as [|F].
  { unfold invoke in Hi. cbn [step] in Hi. rewrite Eent in Hi. rewrite Ef in Hi. cbn in Hi. discriminate. }
  assert (W : wp M (exec F M) (pro ++ cd ++ cm ++ tick_epi k ts outs) s0 [] Post).
  { apply wp_app.
    destruct X03 as [[sfx Esfx] _].
    rewrite Ec0 in Esfx. cbn [c_locals] in Esfx.
    assert (Ty0 : map typeof (s_locals s0) = c_locals (mk_cst [I32] [] []) ++ repeat I32 (2 * length ins) ++ sfx)
      by (rewrite T0, Esfx; cbn; reflexivity).
    destruct (fresh_types (s_locals s0) (mk_cst [I32] [] []) (repeat I32 (2 * length ins)) sfx Ty0) as [Ls0 Tsl].
    rewrite repeat_length in Ls0, Tsl.
    apply (in_globals_wp M (exec F M) ins 0 (mk_cst [I32] [] []) Gs0 pro c0 s0 [] _ (Z.of_nat b) hs Ein).
    - reflexivity.
    - lia.
    - cbn. lia.
    - exact Ls0.
    - exact Tsl.
    - unfold hs. rewrite length_map. exact Lh.
    - intros j pc Ej. unfold hs in Ej. rewrite nth_error_map in Ej.
      destruct (nth_error hsc j) as [pcn|] eqn:Ejn; [| discriminate]. injection Ej as <-.
      assert (Hjl : (j < length ins)%nat) by (rewrite <- Lh; apply nth_error_Some; congruence).
      destruct (Hh j pcn Ejn) as [E1a [E1b _]]. cbn [s0 s_mem fst snd].
      replace (Z.to_N (Z.of_nat b) + N.of_nat (8 * (0 + j)))%N with (N.of_nat (b + 8 * j)) by lia.
      replace (Z.to_N (Z.of_nat b) + N.of_nat (8 * (0 + j) + 4))%N with (N.of_nat (b + 8 * j + 4)) by lia.
      split; [unfold mem_size in *; lia |]. split; [exact E1a | exact E1b].
    - intros ls1 T1 O1 S1.
      set (s1 := with_locals s0 ls1).
      assert (Hi1 : minv L db M cE Gs0 [] G0 [] n0 hp s1).
      { split; [exact Hmo |]. split; [cbn; rewrite T1; exact T0 |]. split; [exact A |]. split; [exact Hdo |].
        split; [| split; [constructor |]; split; [exact B0 | constructor]].
        apply Forall2_nth_intro; [unfold G0; rewrite length_map; lia |].
        intros j e v Ee Ev. assert (Hjl : (j < length ins)%nat) by (rewrite <- LG0; apply nth_error_Some; congruence).
        destruct (nth_error ins j) as [tys|] eqn:Et; [| apply nth_error_None in Et; lia].
        destruct (nth_error facts j) as [rows|] eqn:Er; [| apply nth_error_None in Er; lia].
        destruct (nth_error hsc j) as [pcn|] eqn:Ejn; [| apply nth_error_None in Ejn; lia].
        rewrite (NG0 j tys Et) in Ee. injection Ee as <-. unfold G0 in Ev. rewrite nth_error_map, Er in Ev. injection Ev as <-.
        unfold gloc. cbn [fst snd s1 with_locals s_locals s_mem]. unfold nflat. cbn [flat length].
        assert (Es : lslice ls1 (1 + 2 * j) 2 = [V32 (Z.of_nat (fst pcn)); V32 (Z.of_nat (snd pcn))]).
        { assert (Ej' : nth_error hs j = Some (Z.of_nat (fst pcn), Z.of_nat (snd pcn))) by (unfold hs; rewrite nth_error_map, Ejn; reflexivity).
          exact (S1 j _ Ej'). }
        match goal with |- context [lslice ls1 ?k0 ?n2] => replace k0 with (1 + 2 * j)%nat by (cbn; lia);
          replace n2 with 2%nat by reflexivity end.
        rewrite Es. exact (Hr j tys rows pcn Et Er Ejn). }
      apply wp_app. eapply wp_mono; [| apply (W1 M F G0 s1 [] hp cE X13 Hi1)].
      intros s2 st2 [-> [hp1 [Gr1 [G' [Ed Hi2]]]]].
      apply wp_app. eapply wp_mono; [| apply (W2 M F G' [] s2 [] hp1 cE X3 Hi2)].
      intros s3 st3 [T3 [hp3 [Gr3 [v [ws [Ev [-> Rv]]]]]]].
      destruct ws as [|w ws]; [destruct v; contradiction |]. destruct w as [pz|]; [| destruct v; contradiction].
      destruct ws; [| destruct v; contradiction]. destruct v as [| | | | lvs | | | | | | ]; try contradiction.
      destruct Rv as [Rp Hfl]. cbn [rev app].
      pose proof Gr3 as [_ [_ [A3 _]]].
      unfold tick_epi. cbn [app].
      assert (Nk : forall i t, nth_error scratch i = Some t -> nth_error (c_locals cE) (k + i) = Some t)
        by (intros i t Ei; unfold cE, k; cbn [c_locals]; rewrite nth_app_len; exact Ei).
      assert (Nk0 : nth_error (c_locals cE) k = Some I32) by (rewrite <- (Nat.add_0_r k); exact (Nk 0%nat I32 eq_refl)).
      destruct (ltyp s3 (c_locals cE) k I32 T3 Nk0) as [w0 [K0 Tw0]].
      apply (wp_lset' M _ k _ s3 [] _ (V32 pz) w0 K0 Tw0).
      set (s4 := setl s3 k (V32 pz)).
      assert (T4 : map typeof (s_locals s4) = c_locals cE) by (eapply typeof_setl'; [exact K0 | exact Tw0 | exact T3]).
      destruct (ltyp s4 (c_locals cE) (k + 1) I32 T4 (Nk 1%nat I32 eq_refl)) as [w1 [K1 Tw1]].
      assert (A4 : arena (s_globals s4) (s_mem s4) hp3) by (unfold s4; rewrite setl_globals, setl_mem; exact A3).
      apply wp_app. apply (alloc_into_wp M F s4 [] (k + 1) (8 * N.of_nat (length outs)) hp3 w1 _ (mod_ok_alloc _ _ _ Hmo) A4 K1 Tw1).
      intros s5 L5 A5 Tg5 Sb5.
      assert (Hk1 : (k + 1 < length (s_locals s4))%nat) by (eapply lv_length; exact K1).
      assert (T5 : map typeof (s_locals s5) = c_locals cE) by (rewrite L5, (typeof_lset _ _ _ w1 K1) by (rewrite Tw1; reflexivity); exact T4).
      assert (Kr5 : lv s5 k (V32 pz)).
      { unfold lv. rewrite L5, nth_error_lset1_other by (try exact Hk1; lia). eapply lv_setl_same. exact K0. }
      assert (Kh5 : lv s5 (k + 1) (V32 (Z.of_N hp3))) by (unfold lv; rewrite L5; apply nth_error_lset1_same; exact Hk1).
      assert (Hi5 : oinv (mem_bytes (s_mem s3)) hp3 hp3 (length outs) [] [] s5 (hp3 + 8 * N.of_nat (length outs))).
      { split; [exact A5 |]. split; [lia |]. split; [lia |].
        split; [intros x Hx; rewrite Sb5 by exact Hx; unfold s4; rewrite setl_mem; reflexivity |].
        split; [reflexivity |]. split; [cbn; lia |]. intros [|i]; discriminate. }
      apply (outs_code_wp M F k (k + 1) (k + 2) (k + 3) (k + 4) (k + 5) (k + 6) (k + 7) (c_locals cE)
               (mem_bytes (s_mem s3)) hp3 hp3 (length outs) pz ts 0%N lvs outs 0%nat [] [] s5 (hp3 + 8 * N.of_nat (length outs))%N [] _ Post
               (mod_ok_alloc _ _ _ Hmo)).
      + repeat constructor; cbn; lia.
      + exact T5.
      + exact (Nk 2%nat I32 eq_refl).
      + exact (Nk 3%nat I32 eq_refl).
      + exact (Nk 4%nat I32 eq_refl).
      + exact (Nk 5%nat I32 eq_refl).
      + exact (Nk 6%nat I64 eq_refl).
      + exact (Nk 7%nat I64 eq_refl).
      + exact Kr5.
      + exact Kh5.
      + exact Rp.
      + exact Hfl.
      + exact Lts.
      + exact Eok.
      + exact Fo.
      + exact Hi5.
      + reflexivity.
      + reflexivity.
      + lia.
      + intros s6 hp6 rd6 Hi6 Er6 Kh6 Tg6.
        apply wp_lget with (w := V32 (Z.of_N hp3)); [exact Kh6 |]. apply wp_nil.
        exists (GT lvs), rd6, (Z.of_N hp3). split; [unfold run_prog; rewrite Ed; exact Ev |].
        split; [exact Er6 |]. split; [reflexivity |].
        destruct Hi6 as [A6 [_ [_ [_ [Lr6 [_ Ho6]]]]]]. cbn [app] in Lr6, Ho6.
        pose proof A6 as [g6 [_ [Hle6 _]]].
        replace (Z.to_nat (Z.of_N hp3)) with (N.to_nat hp3) by lia.
        apply (decode_outs (s_mem s6) hp6); [rewrite <- flat_cols_wc; exact Fo | exact Lr6 | exact Hle6 |].
        intros j tys rows Ej Er. destruct (Ho6 j tys rows Ej Er) as [q [cq [Lq [_ [_ [_ [HL Hq]]]]]]].
        apply Hq; [exact HL | intros; reflexivity]. }
  (* the call *)
  unfold invoke in Hi. cbn [step] in Hi. rewrite Eent in Hi.
  rewrite Ef in Hi. cbn [fn_params fn_results fn_body length Nat.leb firstn rev app args_ok typeof vt_eqb andb skipn] in Hi.
  unfold call_locals in Hi. cbn [fn_params fn_locals app] in Hi.
  replace (match c_locals c2 ++ scratch with [] => [] | _ :: l => l end) with aL in Hi
    by (change (c_locals c2 ++ scratch) with (c_locals cE); rewrite EaL; reflexivity).
  cbn [s_globals s_mem] in Hi.
  rewrite exec_S in Hi.
  fold s0 in Hi.
  unfold wp in W.
  destruct (seq (step M (exec F M)) (pro ++ cd ++ cm ++ tick_epi k ts outs) s0 []) as [s1 st1 | [|j] s1 st1 | s1 st1 | |] eqn:Es;
    cbn [call_out] in Hi; try discriminate; try contradiction.
  destruct W as [v [rows [hz [Er [Et [-> Ed]]]]]].
  cbn [length Nat.eqb] in Hi. injection Hi as <- <-. exists v, rows, hz. cbn [s_mem app]. auto.
Qed.

Print Assumptions compile_tick_sound.
