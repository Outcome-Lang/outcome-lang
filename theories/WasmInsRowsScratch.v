(** * Installing a merged scratch array in an owned carried buffer *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From OC Require Import Types Gir WasmSub GirWasm GirWasmProof GirWasmFoot
  GirWasmCarried GirWasmCarriedIns GirWasmCarriedInsFoot GirWasmCarriedOwn
  WasmPrims WasmBridge WasmRows WasmMerge WasmMergeV WasmRowOrigin WasmInsRows WasmInsRowsCopy
  WasmInsRowsReloc WasmInsRowsOrigin WasmInsRowsHeader.
Import ListNotations.
Local Open Scope N_scope.
Local Notation ld := GirWasm.ld.
Set Default Timeout 20.

Definition pins_install (m0 mk : N -> Byte.byte) (j : nat) (tys : list ty)
    (src : N) (count : nat) : N -> Byte.byte :=
  pins_header (copy_bytes mk (ldN m0 (tab_hdr j)) src
    (N.of_nat count * msize (tab_ty tys))) j (Z.of_nat count) 0.

Theorem pins_scratch_post : forall ls gs m hp j tys tl ws old ins mk top src,
  arena (V32 (Z.of_N hp) :: gs) m hp ->
  pins_pre (mem_bytes m) hp j tys tl ws old ins ->
  arena (V32 (Z.of_N top) :: gs) mk top -> hp <= top ->
  same_below hp (mem_bytes m) (mem_bytes mk) ->
  N.of_nat (List.length old + List.length ins) <= Z.to_N (ld (mem_bytes m) (tab_hdr j + 8) 4) ->
  elems (RowOrigin.good (origin := ins_origin (mem_bytes m) j tys tl ws old ins)
    (tab_ty tys) (mem_bytes m) hp (mem_bytes mk)) (msize (tab_ty tys)) src
    (gmerge row_cmp old ins) ->
  let mf := mk_mem (pins_install (mem_bytes m) (mem_bytes mk) j tys src
    (List.length (gmerge row_cmp old ins))) (mem_pages mk) in
  pins_post (mk_state ls (V32 (Z.of_N hp) :: gs) m) hp j tys old ins
    (mk_state ls (V32 (Z.of_N top) :: gs) mf) /\
  ins_result_copies (mem_bytes m) (mem_bytes mf) hp j tys tl ws old ins.
Proof.
  intros ls gs m hp j tys tl ws old ins mk top src Ar Pre Ar1 Grow Sb Fit Copies mf.
  pose proof Pre as (Ft & Sz & Tl & Tab & Hb & Disj & Input & Rest).
  pose proof (pins_result_length _ _ _ _ _ _ _ _ Pre) as Len.
  pose proof (arena_facts _ _ _ Ar) as [Hm [H8 H32]].
  pose proof (arena_facts _ _ _ Ar1) as [Hm1 [H81 H321]].
  set (p := ldN (mem_bytes m) (tab_hdr j)) in *.
  set (cap := Z.to_N (ld (mem_bytes m) (tab_hdr j + 8) 4)) in *.
  set (sz := msize (tab_ty tys)) in *.
  set (rows := gmerge row_cmp old ins) in *.
  set (n := List.length rows) in *.
  assert (Nc : N.of_nat n <= cap) by (rewrite Len; exact Fit).
  pose proof Tab as Tab0. unfold ctab in Tab0. cbn [rflat] in Tab0.
  rewrite N2Z.id in Tab0.
  destruct Tab0 as (Ptr & Hdr & Hbound & Cap & Cbound & Count & Rbound & OldRows).
  fold p cap sz in Cbound, Rbound, OldRows.
  assert (Buffer : p + sz * cap <= hp) by (unfold inb in Cbound; exact Cbound).
  assert (N32 : (0 <= Z.of_nat n < 2 ^ 32)%Z).
  { clear - Sz Nc Buffer H32. assert (Nle : N.of_nat n <= sz * cap) by nia. lia. }
  set (mc := copy_bytes (mem_bytes mk) p src (N.of_nat n * sz)).
  assert (HdrSame : forall x, tab_hdr j <= x < tab_hdr j + 16 -> mc x = mem_bytes m x).
  { intros x Hx. unfold mc, copy_bytes.
    destruct (N.leb_spec p x) as [HD|HD]; destruct (N.ltb_spec x (p + N.of_nat n * sz)) as [HE|HE];
      cbn [andb]; try (apply Sb; lia); exfalso; clear - Disj Nc Hx HD HE; nia. }
  assert (Ld : forall off, off + 4 <= 16 -> ld mc (tab_hdr j + off) 4 = ld (mem_bytes m) (tab_hdr j + off) 4).
  { intros off Ho. apply ld_ext. intros x Hx. apply HdrSame. change (N.of_nat 4) with 4 in Hx. lia. }
  assert (Pmc : ldN mc (tab_hdr j) = p).
  { unfold ldN, p. rewrite <- (N.add_0_r (tab_hdr j)) at 1. rewrite Ld by lia. now rewrite N.add_0_r. }
  assert (Frame : same_below_except hp (ins_write (mem_bytes m) j tys)
    (mem_bytes m) (pins_header mc j (Z.of_nat n) 0)).
  { apply pins_header_frame. unfold mc. apply ins_copy_frame.
    - intros x Hx Out. apply Sb; exact Hx.
    - intros x Hx Hhp. right. fold p cap sz. clear - Hx Nc. nia. }
  destruct (pins_header_words mc j (Z.of_nat n) 0 N32 ltac:(lia)) as (Pw & Cw & Kw & Lw).
  rewrite Pmc in Pw. rewrite Ld in Kw by lia.
  assert (Mf : mem_bytes mf = pins_header mc j (Z.of_nat n) 0) by reflexivity.
  assert (ResultCopies : elems (RowOrigin.good
    (origin := ins_origin (mem_bytes m) j tys tl ws old ins)
    (tab_ty tys) (mem_bytes m) hp (mem_bytes mf)) sz p rows).
  { rewrite Mf. eapply RowOrigin.elems_good_frame.
    - exact (RowOrigin.elems_good_copy (tab_ty tys) (mem_bytes m) hp
        (mem_bytes mk) rows src p (N.of_nat n * sz) Copies eq_refl).
    - intros x Hx. apply (pins_header_buffer (mem_bytes m) mc j tys (Z.of_nat n) 0 x Disj).
      fold p cap sz. clear - Hx Nc. nia. }
  assert (Flat : forallb WasmRows.flat_col (map ty_gty tys) = true).
  { clear - Ft. induction tys as [|t tys IH]; [reflexivity |].
    apply andb_true_iff in Ft as [F1 F2]. cbn [map forallb]. rewrite IH by exact F2.
    destruct t; try discriminate; reflexivity. }
  assert (NewRows : elems (rmem (mem_bytes mf) top (tab_ty tys)) sz p rows).
  { apply elems_intro. intros i v Ei.
    assert (Hi : (i < n)%nat) by (apply nth_error_Some; congruence).
    destruct (elems_nth' _ _ _ _ _ _ ResultCopies Ei) as [s0 [Row [Origin Copy]]].
    apply (rY_rmem (tab_ty tys) hp hp).
    apply (pins_row_relocF hp hp (mem_bytes m) (mem_bytes mf) hp top j tys s0 _ v Flat Grow).
    - rewrite Mf. exact Frame.
    - exact (rmem_rY_below (tab_ty tys) hp hp _ hp s0 v (N.le_refl _) Row).
    - exact (ins_origin_safe _ _ _ _ _ _ _ _ _ _ Pre Origin).
    - exact Copy.
    - fold sz. clear - Hi Nc Buffer Grow. nia.
    - unfold outs. lia. }
  split.
  - exists top. split.
    + apply (arena_pages _ mk); [exact Ar1 | reflexivity].
    + split; [exact Grow |]. split; [reflexivity |]. split; [reflexivity |].
      split; [exact Frame |]. split.
      * unfold ctab. cbn [rflat s_mem hdr arr]. rewrite N2Z.id, Mf, Pw, Cw, Kw.
        fold rows n sz p cap.
        split; [exact Ptr |]. split; [exact Hdr |]. split; [unfold inb in *; lia |].
        split; [unfold cap in Nc; lia |]. split; [unfold inb; fold p cap sz; lia |].
        split; [split; [reflexivity | lia] |].
        split; [unfold inb; fold p sz; clear - Nc Buffer Grow; nia |]. exact NewRows.
      * split; [exact (pins_result_sorted _ _ _ _ _ _ _ _ Pre) |].
        cbn [s_mem]. fold cap p sz.
        rewrite (proj2 (N.leb_le _ _) Fit), Mf, Pw, Kw, Lw.
        split; [reflexivity |]. split; [reflexivity |]. split; [lia |]. cbn. intros x Hx. lia.
  - unfold ins_result_copies. rewrite Mf, Pw. exact ResultCopies.
Qed.

Timeout 300 Print Assumptions pins_scratch_post.
