(** * Moving a next table into the gap preserves its row values

    Row descriptors move; string payloads stay where they are until the
    scan. The two original footprints keep those payloads readable. *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From OC Require Import Types Gir WasmSub GirWasm GirWasmProof GirWasmFrag
  GirWasmMem GirWasmFoot GirWasmFootUnion GirWasmCarried GirWasmCarriedLayout
  GirWasmCarriedOwn GirWasmCarriedHdr GirWasmCarriedMove GirWasmCarriedLoadOwn
  GirWasmSim GirWasmLoop GirWasmTick WasmMergeV.
Import ListNotations.
Local Open Scope N_scope.
Set Default Timeout 20.

Theorem moved_ctabF : forall nt j tys rows m hp gaplo gaphi dst,
  (j < nt)%nat -> forallb flat_col tys = true -> hp < 2 ^ 32 ->
  heap_base nt <= gaplo -> gaplo <= dst -> gaphi <= hp ->
  gaphi <= ldN m (tab_hdr j) ->
  dst + msize (tab_ty tys) * Z.to_N (ld m (tab_hdr j + 8) 4) <= gaphi ->
  ctabF tab_base (heap_base nt) m hp j tys rows ->
  ctabF gaplo gaphi m hp j tys rows ->
  ctabF tab_base (heap_base nt)
    (moved_bytes m j dst (ldN m (tab_hdr j))
      (msize (tab_ty tys) * N.of_nat (List.length rows))) hp j tys rows.
Proof.
  intros nt j tys rows m hp gaplo gaphi dst J Flat U32 Hdr Dst Gap Src Fit H G.
  set (sz := msize (tab_ty tys)) in *.
  set (src := ldN m (tab_hdr j)) in *.
  set (len := sz * N.of_nat (List.length rows)).
  set (mf := moved_bytes m j dst src len).
  unfold ctabF, fsY in H, G |- *. rewrite N2Z.id in H, G |- *.
  destruct H as [H32 [He [Hb [Cap [Buf [[Count C32] [Ib Rh]]]]]]].
  destruct G as [_ [_ [_ [_ [_ [_ [_ Rg]]]]]]].
  fold sz src in Rh, Rg, Ib, Buf.
  assert (CountCap : N.of_nat (List.length rows) <= Z.to_N (ld m (tab_hdr j + 8) 4)) by lia.
  assert (LenCap : len <= sz * Z.to_N (ld m (tab_hdr j + 8) 4))
    by (unfold len; apply N.mul_le_mono_l; exact CountCap).
  assert (End : dst + len <= gaphi) by lia.
  assert (Hd : tab_hdr j + 16 <= dst) by (unfold heap_base, tab_hdr, tab_base in *; lia).
  assert (Ag : agree_union tab_base (heap_base nt) gaplo gaphi hp m mf).
  { intros x Hx Hh Hg. unfold mf. apply moved_bytes_out.
    - unfold heap_base, tab_hdr, tab_base in *. lia.
    - lia. }
  assert (Old : elems (rY tab_base (heap_base nt) mf hp (tab_ty tys)) sz src rows).
  { eapply elems_zipF; [| exact Rh | exact Rg]. intros p v Hr Gr.
    exact (rY_union_left (tab_ty tys) tab_base (heap_base nt) gaplo gaphi hp m mf p v
      (tab_ty_yfree tys Flat) Ag Hr Gr). }
  assert (Bytes : forall k, k < len -> mf (dst + k) = mf (src + k)).
  { intros k Hk.
    assert (Es : mf (src + k) = m (src + k)).
    { unfold mf. apply moved_bytes_out; [unfold heap_base, tab_hdr, tab_base in * |]; lia. }
    rewrite Es. unfold mf, moved_bytes.
    rewrite !write4_out by lia. unfold copy_bytes.
    replace ((dst <=? dst + k) && (dst + k <? dst + len)) with true
      by (symmetry; apply andb_true_iff; split; [apply N.leb_le | apply N.ltb_lt]; lia).
    f_equal. lia. }
  destruct (moved_bytes_header m j dst src len ltac:(lia) ltac:(lia)) as [E0 [E4 [E8 E12]]].
  fold mf in E0, E4, E8, E12.
  split; [exact H32 |]. cbn [hdr]. rewrite E0, E4, E8.
  split; [exact He |]. split; [exact Hb |]. split; [exact Cap |].
  split; [unfold inb; lia |]. split; [auto |]. split; [unfold inb; lia |].
  apply elems_intro. intros i v Ei.
  assert (Hi : (i < List.length rows)%nat) by (apply nth_error_Some; congruence).
  assert (RowEnd : N.of_nat i * sz + sz <= len).
  { unfold len. rewrite N.mul_comm. rewrite <- N.mul_succ_r.
    apply N.mul_le_mono_l. lia. }
  eapply (rY_inline_reloc_out tab_base (heap_base nt) mf mf hp hp).
  - intros x Hx. reflexivity.
  - lia.
  - apply tab_ty_inline. exact Flat.
  - exact (elems_nth' _ _ _ _ _ _ Old Ei).
  - intros k Hk Hs. rewrite <- !N.add_assoc. apply Bytes. fold sz in Hk. lia.
  - fold sz. lia.
  - apply outs_above. lia.
Qed.

Corollary moved_ctab_values : forall nt j tys rows m hp gaplo gaphi dst,
  (j < nt)%nat -> forallb flat_col tys = true -> hp < 2 ^ 32 ->
  heap_base nt <= gaplo -> gaplo <= dst -> gaphi <= hp ->
  gaphi <= ldN m (tab_hdr j) ->
  dst + msize (tab_ty tys) * Z.to_N (ld m (tab_hdr j + 8) 4) <= gaphi ->
  ctabF tab_base (heap_base nt) m hp j tys rows ->
  ctabF gaplo gaphi m hp j tys rows ->
  ctab (moved_bytes m j dst (ldN m (tab_hdr j))
    (msize (tab_ty tys) * N.of_nat (List.length rows))) hp j tys rows.
Proof. intros. eapply ctabF_ctab. eapply moved_ctabF; eauto. Qed.

(** All branches of the exact state transformer: a retained buffer, a
    successful move, or an insufficient-gap fallback. The source may not
    lie inside the unused gap; this is a precondition, not inferred from
    value correctness. *)
Theorem move_tab_state_values : forall nt j tys rows s hp g1 b d kp kq kd kf,
  (j < nt)%nat -> forallb flat_col tys = true -> hp < 2 ^ 32 ->
  heap_base nt <= g1 -> g1 <= d <= b -> b <= hp ->
  (ldN (mem_bytes (s_mem s)) (tab_hdr j) < g1 \/
    b <= ldN (mem_bytes (s_mem s)) (tab_hdr j)) ->
  ctabF tab_base (heap_base nt) (mem_bytes (s_mem s)) hp j tys rows ->
  ctabF g1 b (mem_bytes (s_mem s)) hp j tys rows ->
  ctabF tab_base (heap_base nt)
    (mem_bytes (s_mem (move_tab_state kp kq kd kf j tys
      (Z.of_N d) (Z.of_N b) (Z.of_N g1) s))) hp j tys rows.
Proof.
  intros nt j tys rows s hp g1 b d kp kq kd kf J Flat U32 Hdr Db Bh Src H G.
  rewrite move_tab_state_mem by lia. cbv zeta.
  set (m := mem_bytes (s_mem s)) in *.
  set (p := ld m (tab_hdr j) 4).
  set (cap := ld m (tab_hdr j + 8) 4).
  set (cnt := ld m (tab_hdr j + 4) 4).
  set (sz := msize (tab_ty tys)).
  change (msize (YT (map ty_gty tys))) with sz. fold p cap cnt.
  destruct ((Z.of_N g1 <=? p)%Z && (cap * Z.of_N sz <=? Z.of_N b - Z.of_N d)%Z) eqn:E; [| exact H].
  apply andb_true_iff in E as [Active Fits]. apply Z.leb_le in Active, Fits.
  pose proof (ld4_range m (tab_hdr j)) as Rp. fold p in Rp.
  pose proof (ld4_range m (tab_hdr j + 8)) as Rc. fold cap in Rc.
  assert (Sbase : b <= Z.to_N p) by (unfold ldN in Src; fold p in Src; lia).
  assert (Fit : d + sz * Z.to_N cap <= b).
  { assert (Prod : Z.to_N (cap * Z.of_N sz) = sz * Z.to_N cap)
      by (rewrite Z2N.inj_mul by lia; rewrite N2Z.id, N.mul_comm; reflexivity).
    assert (Nonneg : (0 <= cap * Z.of_N sz)%Z) by (apply Z.mul_nonneg_nonneg; lia).
    lia. }
  assert (Count : cnt = Z.of_nat (List.length rows)).
  { unfold ctabF, fsY in H. rewrite N2Z.id in H.
    exact (proj1 (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 H))))))). }
  rewrite Count, Z2N.inj_mul by lia. rewrite ZN_nat, !N2Z.id, N.mul_comm.
  exact (moved_ctabF nt j tys rows m hp g1 b d J Flat U32 Hdr
    (proj1 Db) Bh Sbase Fit H G).
Qed.

(** Semantic continuation rule for the actual move_tab instructions. *)
Theorem move_tab_values_wp : forall M run nt j tys rows s st hp g1 b d kp kq kd kf zp zq zf,
  NoDup [0%nat; kp; kq; kd; kf] ->
  lv s 0 (V32 (Z.of_N b)) -> lv s kp (V32 zp) -> lv s kq (V32 zq) ->
  lv s kd (V32 (Z.of_N d)) -> lv s kf (V32 zf) ->
  nth_error (s_globals s) 1 = Some (V32 (Z.of_N g1)) ->
  (j < nt)%nat -> forallb flat_col tys = true -> hp < 2 ^ 32 -> hp <= mem_size (s_mem s) ->
  msize (tab_ty tys) < 2 ^ 32 ->
  heap_base nt <= g1 -> g1 <= d <= b -> b <= hp ->
  (ldN (mem_bytes (s_mem s)) (tab_hdr j) < g1 \/
    b <= ldN (mem_bytes (s_mem s)) (tab_hdr j)) ->
  ctabF tab_base (heap_base nt) (mem_bytes (s_mem s)) hp j tys rows ->
  ctabF g1 b (mem_bytes (s_mem s)) hp j tys rows ->
  wp M run (move_tab kp kq kd kf j tys) s st (fun s' st' =>
    st' = st /\ ctabF tab_base (heap_base nt) (mem_bytes (s_mem s')) hp j tys rows).
Proof.
  intros M run nt j tys rows s st hp g1 b d kp kq kd kf zp zq zf
    Nd K0 Kp Kq Kd Kf G1 J Flat U32 Mem Sz Hdr Db Bh Src H G.
  assert (Hb : tab_hdr j + 16 <= mem_size (s_mem s))
    by (unfold heap_base, tab_hdr, tab_base in *; lia).
  assert (Rh : tab_hdr j < 2 ^ 32)
    by (unfold heap_base, tab_hdr, tab_base in *; lia).
  assert (Cc : (ld (mem_bytes (s_mem s)) (tab_hdr j + 4) 4 <=
    ld (mem_bytes (s_mem s)) (tab_hdr j + 8) 4)%Z).
  { unfold ctabF, fsY in H. rewrite N2Z.id in H.
    destruct H as [_ [_ [_ [Cap [_ [[Count _] _]]]]]]. rewrite Count. exact Cap. }
  rewrite <- (app_nil_r (move_tab kp kq kd kf j tys)).
  eapply (move_tab_wp M run kp kq kd kf j tys (Z.of_N d) (Z.of_N b) (Z.of_N g1)
    s st [] _ zp zq zf Nd K0 Kp Kq Kd Kf G1);
    [lia | lia | lia | exact Hb | exact Rh | exact Sz | exact Cc |].
  apply wp_nil. split; [reflexivity |].
  exact (move_tab_state_values nt j tys rows s hp g1 b d kp kq kd kf
    J Flat U32 Hdr Db Bh Src H G).
Qed.

Timeout 300 Print Assumptions moved_ctabF.
Timeout 300 Print Assumptions moved_ctab_values.
Timeout 300 Print Assumptions move_tab_state_values.
Timeout 300 Print Assumptions move_tab_values_wp.
