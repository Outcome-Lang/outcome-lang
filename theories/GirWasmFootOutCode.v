(** * The epilogue's output code with footprints: [oinvF]

    Companions of [GirWasmTick.outv_wp], [GirWasmTickOut.outl_wp] and
    [GirWasmTickOut.outs_code_wp] that keep the footprints of two regions
    [[a0, b0)] and [[a1, b1)] below the record's top: a vector output is
    the record field's own rows; a list output is copied into a fresh
    array above the top, row by row ([rY_reloc]). The execution parts are
    those of the originals; only the final invariant step differs. *)
From Stdlib Require Import Ascii String ZArith NArith List Bool Lia.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Order Expr Plan Gir WasmSub GirWasm GirWasmAlloc GirWasmProof GirWasmFrag GirWasmMem
  GirWasmSim GirWasmLoop GirWasmLoopSim GirWasmFoldL GirWasmMap GirWasmArith WasmCodec GirWasmTick GirWasmTickOut
  GirWasmFoot GirWasmFootMem GirWasmFootUnion GirWasmFootOut GirWasmFootSim.
Import ListNotations.

Local Open Scope Z_scope.
Set Default Timeout 20.

Lemma elems_rY_mono : forall a b m m' lim lim' t sz p l, mono m m' lim lim' ->
  elems (rY a b m lim t) sz p l -> elems (rY a b m' lim' t) sz p l.
Proof.
  intros a b m m' lim lim' t sz p l Hm. revert p. induction l as [|x l IH]; intros p H; [exact I |].
  destruct H as [Hx Hl]. split; [exact (rY_mono _ _ _ _ _ _ _ _ _ Hm Hx) | exact (IH _ Hl)].
Qed.

(** A vector output: its (ptr, count) into the header slot. *)
Lemma outvF_wp : forall M F kr kh j off tys a0 b0 a1 b1 m0 hp0 h n pre rd pz a v s hp st rest (P : state -> list val -> Prop),
  kr <> kh -> lv s kr (V32 pz) -> lv s kh (V32 (Z.of_N h)) -> 0 <= pz < 2 ^ 32 -> a = (Z.to_N pz + off)%N ->
  rmem m0 hp0 (YV (YRaw tys)) a v -> rY a0 b0 m0 hp0 (YV (YRaw tys)) a v -> rY a1 b1 m0 hp0 (YV (YRaw tys)) a v ->
  forallb wc_flat tys = true ->
  oinvF a0 b0 a1 b1 m0 hp0 h n pre rd s hp -> length pre = j -> (j < n)%nat -> (hp0 <= hp)%N ->
  (forall s' rows, oinvF a0 b0 a1 b1 m0 hp0 h n (pre ++ [tys]) (rd ++ [rows]) s' hp -> unrows_w v = Some rows ->
     s_locals s' = s_locals s -> s_globals s' = s_globals s -> wp M (exec F M) rest s' st P) ->
  wp M (exec F M) ([ILocalGet kh; ILocalGet kr; ILoad I32 None off; IStore I32 None (N.of_nat (8 * j));
                    ILocalGet kh; ILocalGet kr; ILoad I32 None (off + 4); IStore I32 None (N.of_nat (8 * j + 4))] ++ rest) s st P.
Proof.
  intros M F kr kh j off tys a0 b0 a1 b1 m0 hp0 h n pre rd pz a v s hp st rest P Dk Kr Kh Rp Ea Hv Hv0 Hv1 Fl Hi Lj Hj Lh HQ.
  pose proof Hi as [A [H1 [H2 [Sb [Lr [Lp Ho]]]]]].
  pose proof A as [g' [_ [Hle [_ [H32 _]]]]].
  destruct v as [| | | | | | | l | | | ]; cbn [rmem] in Hv; try contradiction.
  destruct Hv0 as [[_ Arr0] _]. destruct Hv1 as [[_ Arr1] _].
  destruct Hv as [Hb [[Ec Ec32] [Hin He]]]. unfold inb in Hb, Hin.
  set (q := ldN m0 a) in *. set (cnt := ld m0 (a + 4) 4) in *.
  assert (Eq : ld (mem_bytes (s_mem s)) a 4 = Z.of_N q).
  { unfold q, ldN. rewrite Z2N.id by apply ld4_range. apply ld_ext. intros y Hy. apply Sb. lia. }
  assert (Ecn : ld (mem_bytes (s_mem s)) (a + 4) 4 = cnt).
  { unfold cnt. apply ld_ext. intros y Hy. apply Sb. lia. }
  assert (Hq32 : (q < 2 ^ 32)%N) by (unfold q, ldN; pose proof (ld4_range m0 a); lia).
  destruct (all_some_intro unrow l) as [rows [Erows _]].
  { intros x Hx. destruct (elems_in _ _ _ _ x He Hx) as [b Hb']. exact (raw_unrow _ _ _ _ _ Hb'). }
  cbn [app].
  apply wp_lget with (w := V32 (Z.of_N h)); [exact Kh |].
  apply wp_lget with (w := V32 pz); [exact Kr |].
  apply wp_load32; [exact Rp | rewrite <- Ea; lia |]. rewrite <- Ea, Eq.
  apply wp_store32; [lia | rewrite N2Z.id; lia |]. rewrite N2Z.id, wrap32_small by lia.
  set (m1 := write_bytes (mem_bytes (s_mem s)) (h + N.of_nat (8 * j)) (WasmSub.le_bytes 4 (Z.of_N q))).
  set (s1 := with_mem s (mk_mem m1 (mem_pages (s_mem s)))).
  apply wp_lget with (w := V32 (Z.of_N h)); [exact Kh |].
  apply wp_lget with (w := V32 pz); [exact Kr |].
  assert (Ecn1 : ld (mem_bytes (s_mem s1)) (Z.to_N pz + (off + 4)) 4 = cnt).
  { rewrite N.add_assoc, <- Ea. cbn [s1 with_mem s_mem mem_bytes]. unfold m1.
    rewrite ld_write_out by (rewrite GirWasmProof.le_bytes_length; cbn [length]; lia). exact Ecn. }
  apply wp_load32; [exact Rp | cbn [s1 with_mem s_mem]; unfold mem_size in *; cbn [mem_pages]; lia |]. rewrite Ecn1.
  apply wp_store32; [lia | rewrite N2Z.id; cbn [s1 with_mem s_mem]; unfold mem_size in *; cbn [mem_pages]; lia |].
  rewrite N2Z.id, (wrap32_small cnt) by (unfold cnt; apply ld4_range).
  set (m2 := write_bytes (mem_bytes (s_mem s1)) (h + N.of_nat (8 * j + 4)) (WasmSub.le_bytes 4 cnt)).
  set (s2 := with_mem s1 (mk_mem m2 (mem_pages (s_mem s1)))).
  assert (M2out : forall x, (x < h + 8 * N.of_nat j \/ h + 8 * N.of_nat j + 8 <= x)%N -> m2 x = mem_bytes (s_mem s) x).
  { intros x Hx. unfold m2. rewrite write_bytes_out by (rewrite GirWasmProof.le_bytes_length; cbn [length]; lia).
    cbn [s1 with_mem s_mem mem_bytes]. unfold m1. apply write_bytes_out. rewrite GirWasmProof.le_bytes_length. cbn [length]. lia. }
  assert (M2q : ld m2 (h + 8 * N.of_nat j) 4 = Z.of_N q).
  { unfold m2. rewrite ld_write_out by (rewrite GirWasmProof.le_bytes_length; cbn [length]; lia).
    cbn [s1 with_mem s_mem mem_bytes]. unfold m1. replace (h + 8 * N.of_nat j)%N with (h + N.of_nat (8 * j))%N by lia.
    rewrite ld_write. apply Z.mod_small. change (2 ^ (8 * Z.of_nat 4)) with (2 ^ 32). lia. }
  assert (M2c : ld m2 (h + 8 * N.of_nat j + 4) 4 = cnt).
  { unfold m2. replace (h + 8 * N.of_nat j + 4)%N with (h + N.of_nat (8 * j + 4))%N by lia.
    rewrite ld_write. apply Z.mod_small. pose proof (ld4_range m0 (a + 4)). unfold cnt. change (2 ^ (8 * Z.of_nat 4)) with (2 ^ 32). lia. }
  assert (A2 : arena (s_globals s2) (s_mem s2) hp) by (apply (arena_pages _ (s_mem s)); [exact A | reflexivity]).
  apply HQ with (rows := rows).
  - eapply oinvF_snoc with (q := q) (c := (msize (YRaw tys) * N.of_nat (length l))%N) (L := hp).
    + eapply oinvF_frame; [exact Hi | exact A2 | lia |]. intros x Hx Hn. cbn [s2 with_mem s_mem mem_bytes].
      apply M2out. rewrite Lj in Hn. lia.
    + lia.
    + lia.
    + left. lia.
    + exact H2.
    + lia.
    + intros m' lim HL Hm. rewrite Lj. split; [unfold inb; lia |]. exists l.
      assert (Hm2 : forall x, (h + 8 * N.of_nat j <= x < h + 8 * N.of_nat j + 8)%N -> m' x = m2 x)
        by (intros x Hx; rewrite Hm by (right; left; rewrite Lj; exact Hx); reflexivity).
      assert (Hm0 : forall x, (x < hp0)%N -> m' x = m0 x)
        by (intros x Hx; rewrite Hm by (left; exact Hx); cbn [s2 with_mem s_mem mem_bytes]; rewrite M2out by lia; apply Sb, Hx).
      assert (Eptr : ld m' (h + 8 * N.of_nat j) 4 = Z.of_N q)
        by (rewrite (ld_ext m' m2) by (intros y Hy; apply Hm2; lia); exact M2q).
      assert (Ecnt : ld m' (h + 8 * N.of_nat j + 4) 4 = cnt)
        by (rewrite (ld_ext m' m2) by (intros y Hy; apply Hm2; lia); exact M2c).
      rewrite Eptr, Ecnt.
      assert (Mo : mono m0 m' hp0 lim) by (split; [intros x Hx; apply Hm0, Hx | lia]).
      assert (R32 : 0 <= cnt < 2 ^ 32) by (unfold cnt; apply ld4_range).
      split; [| exact Erows]. split.
      * cbn [fsY]. split; [lia |]. split; [exact R32 |]. rewrite N2Z.id.
        destruct Arr0 as [Ec0 [Hin0 He0]]. split; [exact Ec0 |]. split; [unfold inb in *; lia |].
        exact (elems_rY_mono a0 b0 m0 m' hp0 lim (YRaw tys) _ _ _ Mo He0).
      * cbn [fsY]. split; [lia |]. split; [exact R32 |]. rewrite N2Z.id.
        destruct Arr1 as [Ec1 [Hin1 He1]]. split; [exact Ec1 |]. split; [unfold inb in *; lia |].
        exact (elems_rY_mono a1 b1 m0 m' hp0 lim (YRaw tys) _ _ _ Mo He1).
  - exact Erows.
  - reflexivity.
  - reflexivity.
Qed.

(** A list output: counted, copied into a fresh array, its (ptr, count)
    into the header slot. *)
Lemma outlF_wp : forall M F kr kh kq kc kd ki kn kb j off tys a0 b0 a1 b1 m0 hp0 h n pre rd pz a l s hp st rest
    (P : state -> list val -> Prop) wq wc wd wi wn wb,
  nth_error (wm_funcs M) 0 = Some alloc ->
  NoDup [kr; kh; kq; kc; kd; ki; kn; kb] ->
  lv s kr (V32 pz) -> lv s kh (V32 (Z.of_N h)) ->
  lv s kq wq -> lv s kc wc -> lv s kd wd -> lv s ki wi -> lv s kn wn -> lv s kb wb ->
  typeof wq = I32 -> typeof wc = I32 -> typeof wd = I32 -> typeof wi = I32 -> typeof wn = I64 -> typeof wb = I64 ->
  0 <= pz < 2 ^ 32 -> a = (Z.to_N pz + off)%N ->
  rmem m0 hp0 (YL (YRaw tys)) a (GL l) ->
  rY a0 b0 m0 hp0 (YL (YRaw tys)) a (GL l) -> rY a1 b1 m0 hp0 (YL (YRaw tys)) a (GL l) ->
  (b0 <= hp0)%N -> (b1 <= hp0)%N -> forallb wc_flat tys = true ->
  oinvF a0 b0 a1 b1 m0 hp0 h n pre rd s hp -> length pre = j -> (j < n)%nat -> (hp0 <= hp)%N ->
  (forall s' hp' rows, oinvF a0 b0 a1 b1 m0 hp0 h n (pre ++ [tys]) (rd ++ [rows]) s' hp' -> unrows_w (GL l) = Some rows ->
     map typeof (s_locals s') = map typeof (s_locals s) -> lv s' kr (V32 pz) -> lv s' kh (V32 (Z.of_N h)) ->
     tl (s_globals s') = tl (s_globals s) -> (hp <= hp')%N ->
     (forall x, x <> kq -> x <> kn -> x <> kc -> x <> kb -> x <> kd -> x <> ki ->
        nth_error (s_locals s') x = nth_error (s_locals s) x) ->
     wp M (exec F M) rest s' st P) ->
  wp M (exec F M) (out_code kr kh kq kc kd ki kn kb j off (msize (YRaw tys)) ++ rest) s st P.
Proof.
  intros M F kr kh kq kc kd ki kn kb j off tys a0 b0 a1 b1 m0 hp0 h n pre rd pz a l s hp st rest P wq wc wd wi wn wb
    Hf Nd Kr Kh Kq Kc Kd Ki Kn Kb Tq Tc Td Ti Tn Tb Rp Ea Hv HvF0 HvF1 Hb0 Hb1 Fl Hi Lj Hj Lh HQ.
  pose proof Hi as [A [H1 [H2 [Sb [Lr [Lp Ho]]]]]].
  pose proof A as [g' [Eg [Hle [H8 [H32 Hpg]]]]].
  set (rs := msize (YRaw tys)) in *.
  destruct HvF0 as [[_ Hc0] _]. destruct HvF1 as [[_ Hc1] _].
  destruct Hv as [Hb Hcl]. unfold inb in Hb. set (c0 := ldN m0 a) in *.
  set (len := length l).
  assert (Ll : Z.of_nat len < 2 ^ 32) by (apply (cells_len _ m0 hp0 c0 l Hcl); lia).
  destruct (all_some_intro unrow l) as [rows [Erows _]].
  { intros x Hx. destruct (cells_in _ _ _ _ _ x Hcl Hx) as [b Hb']. exact (raw_unrow _ _ _ _ _ Hb'). }
  assert (Ec0 : ld (mem_bytes (s_mem s)) a 4 = Z.of_N c0).
  { unfold c0, ldN. rewrite Z2N.id by apply ld4_range. apply ld_ext. intros y Hy. apply Sb. lia. }
  assert (Hc32 : (c0 < 2 ^ 32)%N) by (unfold c0, ldN; pose proof (ld4_range m0 a); lia).
  unfold out_code. cbn [app].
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
  assert (Hrs : len = 0%nat \/ (rs < 2 ^ 32)%N).
  { destruct l as [|x l'] eqn:El; [left; reflexivity | right].
    destruct (cells_at _ m0 hp0 (x :: l') c0 0 x Hcl eq_refl) as [_ [Hib Hx]]. cbn [cptr] in Hib, Hx.
    unfold inb, payload in Hib. destruct x; cbn [rmem] in Hx; try contradiction.
    destruct Hx as [gs [_ Hfl]]. pose proof (flds_ty_end _ _ _ _ _ _ Fl Hfl ltac:(unfold payload in *; lia)) as He.
    pose proof (up_le 8 (ty_end tys 0) ltac:(lia)). unfold rs. cbn [msize]. lia. }
  assert (Hprod : Z.of_N (rs * N.of_nat len) < 2 ^ 64)
    by (destruct Hrs as [Z0 | Hrs]; [rewrite Z0; cbn; lia |];
        assert (Z.of_N rs * Z.of_nat len < 2 ^ 32 * 2 ^ 32) by (apply Z.mul_lt_mono_nonneg; lia); lia).
  apply wp_lget with (w := V64 (Z.of_nat len)); [exact Kn4 |].
  apply wp_cons. cbn [step exec_basic mkval].
  apply wp_cons. cbn [step exec_basic as_t eval_rel bool_val].
  rewrite (wrap64_small (Z.of_nat len)) by lia. rewrite !wrap64_wrap.
  change (wrap I64 (2 ^ 32 - 1)) with (2 ^ 32 - 1).
  replace (2 ^ 32 - 1 <? Z.of_nat len) with false by (symmetry; apply Z.ltb_ge; lia).
  apply wp_if_skip.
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
  assert (Keep : forall x, (x < hp)%N -> ~ (h + 8 * N.of_nat (length pre) <= x < h + 8 * N.of_nat n)%N ->
                   mem_bytes (s_mem s12) x = mem_bytes (s_mem s) x).
  { intros x Hx Hn. cbn [s12 with_mem s_mem mem_bytes]. rewrite M12out by (rewrite Lj in Hn; lia).
    rewrite Mo10 by (left; exact Hx). rewrite Mem9, Sb6 by (rewrite Mem5; lia). rewrite Mem5. reflexivity. }
  apply (HQ _ (d + rs * N.of_nat len)%N rows).
  - eapply oinvF_snoc with (q := d) (c := (rs * N.of_nat len)%N) (L := (d + rs * N.of_nat len)%N).
    + eapply oinvF_frame; [exact Hi | exact A12 | lia | exact Keep].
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
      assert (Eptr : ld m' (h + 8 * N.of_nat j) 4 = Z.of_N d)
        by (rewrite (ld_ext m' m12) by (intros y Hy; apply Hm12; lia); exact M12q).
      assert (Ecnt : ld m' (h + 8 * N.of_nat j + 4) 4 = Z.of_nat len)
        by (rewrite (ld_ext m' m12) by (intros y Hy; apply Hm12; lia); exact M12c).
      rewrite Eptr, Ecnt.
      assert (Row : forall aa bb, (bb <= hp0)%N -> cells (rY aa bb m0 hp0 (YRaw tys)) m0 hp0 c0 l ->
        fsY aa bb m' lim (YV (YRaw tys)) [V32 (Z.of_N d); V32 (Z.of_nat len)] (GL l)).
      { intros aa bb Hbb Hca. cbn [fsY]. split; [lia |]. split; [lia |].
        rewrite N2Z.id. split; [split; [reflexivity | lia] |]. split; [unfold inb; fold rs; lia |].
        apply elems_intro. intros i x Ex.
        assert (Hil : (i < len)%nat) by (apply nth_error_Some; congruence).
        destruct (cells_at _ m0 hp0 l c0 i x Hca Ex) as [_ [Hib Hx]]. unfold inb, payload in Hib.
        destruct (Sh10 i Hil) as [mc [Smc Shc]].
        assert (Hi1 : ((N.of_nat i + 1) * rs <= N.of_nat len * rs)%N) by (apply N.mul_le_mono_r; lia).
        eapply (rY_reloc (YRaw tys) aa bb mc m' hp0 lim).
        * eapply rY_mono; [| exact Hx]. split; [exact Smc | lia].
        * split; [intros y Hy; rewrite Hm0 by exact Hy; symmetry; apply Smc, Hy | lia].
        * intros y Hy. rewrite Hmd by lia. apply Shc. exact Hy.
        * fold rs. lia.
        * intros y Ly Hy. right. lia. }
      split; [split; [exact (Row a0 b0 Hb0 Hc0) | exact (Row a1 b1 Hb1 Hc1)] | exact Erows].
  - cbn [unrows_w]. exact Erows.
  - cbn [s12 s11 with_mem s_locals]. rewrite T10. exact T9.
  - unfold lv. cbn [s12 s11 with_mem s_locals]. rewrite O10 by (first [assumption | dk]). rewrite L9 by (first [assumption | dk]). exact Kr.
  - exact Kh10.
  - cbn [s12 s11 with_mem s_globals]. rewrite G10, Glob9, Tg6, Glob5. reflexivity.
  - lia.
  - intros x N1 N2 N3 N4 N5 N6. cbn [s12 s11 with_mem s_locals]. rewrite O10 by assumption. apply L9; assumption.
Qed.

(** Every output, in order, with footprints. *)
Lemma outs_codeF_wp : forall M F kr kh kq kc kd ki kn kb cF a0 b0 a1 b1 m0 hp0 h n pz ts off l outs j pre rd s hp st rest
    (P : state -> list val -> Prop),
  nth_error (wm_funcs M) 0 = Some alloc -> NoDup [kr; kh; kq; kc; kd; ki; kn; kb] ->
  map typeof (s_locals s) = cF ->
  nth_error cF kq = Some I32 -> nth_error cF kc = Some I32 -> nth_error cF kd = Some I32 -> nth_error cF ki = Some I32 ->
  nth_error cF kn = Some I64 -> nth_error cF kb = Some I64 ->
  lv s kr (V32 pz) -> lv s kh (V32 (Z.of_N h)) -> 0 <= pz < 2 ^ 32 ->
  flds (rmem m0 hp0) ts (Z.to_N pz) off l ->
  flds (rY a0 b0 m0 hp0) ts (Z.to_N pz) off l -> flds (rY a1 b1 m0 hp0) ts (Z.to_N pz) off l ->
  (b0 <= hp0)%N -> (b1 <= hp0)%N ->
  length ts = length outs -> forallb out_ok (combine ts outs) = true -> forallb (forallb flat_col) outs = true ->
  oinvF a0 b0 a1 b1 m0 hp0 h n pre rd s hp -> length pre = j -> (j + length outs = n)%nat -> (hp0 <= hp)%N ->
  (forall s' hp' rd', oinvF a0 b0 a1 b1 m0 hp0 h n (pre ++ outs) (rd ++ rd') s' hp' -> all_some (map unrows_w l) = Some rd' ->
     lv s' kh (V32 (Z.of_N h)) -> tl (s_globals s') = tl (s_globals s) -> (hp <= hp')%N ->
     map typeof (s_locals s') = cF ->
     (forall x, x <> kq -> x <> kn -> x <> kc -> x <> kb -> x <> kd -> x <> ki ->
        nth_error (s_locals s') x = nth_error (s_locals s) x) ->
     wp M (exec F M) rest s' st P) ->
  wp M (exec F M) (outs_code kr kh kq kc kd ki kn kb j ts (offsets off ts) outs ++ rest) s st P.
Proof.
  intros M F kr kh kq kc kd ki kn kb cF a0 b0 a1 b1 m0 hp0 h n pz ts. induction ts as [|t ts IH];
    intros off l outs j pre rd s hp st rest P Hf Nd Tl Eq Ec Ed Ei En Eb Kr Kh Rp Hfl HF0 HF1 Hb0 Hb1 Lo Ok Fo Hi Lj Ln Lh HQ.
  - destruct outs; [| discriminate]. destruct l; cbn in Hfl; [| contradiction]. cbn [outs_code app offsets].
    apply (HQ s hp []); [rewrite !app_nil_r; exact Hi | reflexivity | exact Kh | reflexivity | lia | exact Tl |].
    intros; reflexivity.
  - destruct outs as [|tys outs]; [discriminate |]. destruct l as [|v l]; cbn in Hfl; [contradiction |].
    destruct Hfl as [Hv Hl]. destruct HF0 as [Hv0 Hl0]. destruct HF1 as [Hv1 Hl1].
    cbn [length] in Lo. injection Lo as Lo.
    cbn [combine forallb] in Ok. apply andb_true_iff in Ok as [Ok1 Ok].
    cbn [forallb] in Fo. apply andb_true_iff in Fo as [Fo1 Fo]. rewrite flat_col_wc in Fo1.
    cbn [offsets outs_code]. rewrite <- app_assoc.
    set (a := (Z.to_N pz + up (galign t) off)%N) in *.
    pose proof Hi as [_ [_ [_ [_ [_ [Lp _]]]]]].
    assert (Hjn : (j < n)%nat) by (cbn [length] in Ln; lia).
    assert (Cont : forall s' hp' rows, oinvF a0 b0 a1 b1 m0 hp0 h n (pre ++ [tys]) (rd ++ [rows]) s' hp' -> unrows_w v = Some rows ->
                     map typeof (s_locals s') = cF -> lv s' kr (V32 pz) -> lv s' kh (V32 (Z.of_N h)) ->
                     tl (s_globals s') = tl (s_globals s) -> (hp <= hp')%N ->
                     (forall x, x <> kq -> x <> kn -> x <> kc -> x <> kb -> x <> kd -> x <> ki ->
                        nth_error (s_locals s') x = nth_error (s_locals s) x) ->
                     wp M (exec F M) (outs_code kr kh kq kc kd ki kn kb (S j) ts
                                        (offsets (up (galign t) off + msize t) ts) outs ++ rest) s' st P).
    { intros s' hp' rows Hi' Er T' Kr' Kh' G' Le' Fr'.
      apply (IH _ l outs (S j) (pre ++ [tys]) (rd ++ [rows]) s' hp' st rest P Hf Nd T' Eq Ec Ed Ei En Eb Kr' Kh' Rp Hl Hl0 Hl1
        Hb0 Hb1 Lo Ok Fo Hi');
        [rewrite length_app; cbn; lia | cbn [length] in Ln; lia | lia |].
      intros s2 hp2 rd2 Hi2 Er2 Kh2 G2 Le2 T2 Fr2. apply (HQ s2 hp2 (rows :: rd2)).
      - rewrite <- !app_assoc in Hi2. exact Hi2.
      - cbn [map all_some]. rewrite Er, Er2. reflexivity.
      - exact Kh2.
      - rewrite G2, G'. reflexivity.
      - lia.
      - exact T2.
      - intros x N1 N2 N3 N4 N5 N6. rewrite (Fr2 x N1 N2 N3 N4 N5 N6). exact (Fr' x N1 N2 N3 N4 N5 N6). }
    destruct (yv_dec t) as [[x ->] | Nv].
    + apply out_ok_yv in Ok1. subst x.
      apply (outvF_wp M F kr kh j (up (galign (YV (YRaw tys))) off) tys a0 b0 a1 b1 m0 hp0 h n pre rd pz a v s hp st _ P);
        try assumption; try reflexivity.
      { apply NoDup_cons_iff in Nd as [N1 _]. cbn in N1. auto. }
      intros s' rows Hi' Er Ls Gs. apply (Cont s' hp rows Hi' Er).
      * rewrite Ls. exact Tl.
      * unfold lv. rewrite Ls. exact Kr.
      * unfold lv. rewrite Ls. exact Kh.
      * rewrite Gs. reflexivity.
      * lia.
      * intros x _ _ _ _ _ _. rewrite Ls. reflexivity.
    + assert (Hj : join t (YL (YRaw tys)) = Some (YL (YRaw tys))) by (apply out_ok_list; assumption).
      destruct (join_rmem _ _ _ _ _ _ _ Hj Hv) as [Hv' _].
      pose proof (proj1 (rY_join _ _ _ _ _ _ _ _ _ Hj Hv0)) as Hw0.
      pose proof (proj1 (rY_join _ _ _ _ _ _ _ _ _ Hj Hv1)) as Hw1.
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
      apply (outlF_wp M F kr kh kq kc kd ki kn kb j (up (galign t) off) tys a0 b0 a1 b1 m0 hp0 h n pre rd pz a lv0 s hp st _ P
               wq wc wd wi wn wb Hf Nd Kr Kh Kq Kc Kd Ki Kn Kb Tq Tc Td Ti Tn Tb Rp eq_refl Hv' Hw0 Hw1 Hb0 Hb1 Fo1 Hi Lj Hjn Lh).
      intros s' hp' rows Hi' Er T' Kr' Kh' G' Le' Fr'. apply (Cont s' hp' rows Hi' Er); auto. rewrite T'. exact Tl.
Qed.

Timeout 300 Print Assumptions outvF_wp.
Timeout 300 Print Assumptions outlF_wp.
Timeout 300 Print Assumptions outs_codeF_wp.
