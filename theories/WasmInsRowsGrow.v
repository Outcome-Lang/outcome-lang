(** * Publishing a doubled fresh insertion buffer *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From OC Require Import Types Gir WasmSub GirWasm GirWasmProof GirWasmFoot
  GirWasmCarried GirWasmCarriedIns GirWasmCarriedInsFoot WasmRows WasmMerge
  WasmMergeV WasmRowOrigin WasmInsRows WasmInsRowsReloc WasmInsRowsOrigin.
Import ListNotations.
Local Open Scope N_scope.
Local Notation ld := GirWasm.ld.
Set Default Timeout 20.

Definition pins_grow_header (m : N -> Byte.byte) (j : nat) (ptr count cap : Z) :=
  write_bytes (write_bytes (write_bytes m (tab_hdr j) (le_bytes 4 ptr))
    (tab_hdr j + 4) (le_bytes 4 count)) (tab_hdr j + 8) (le_bytes 4 cap).

Lemma pins_grow_words : forall m j p n c,
  (0 <= p < 2 ^ 32)%Z -> (0 <= n < 2 ^ 32)%Z -> (0 <= c < 2 ^ 32)%Z ->
  ldN (pins_grow_header m j p n c) (tab_hdr j) = Z.to_N p /\
  ld (pins_grow_header m j p n c) (tab_hdr j + 4) 4 = n /\
  ld (pins_grow_header m j p n c) (tab_hdr j + 8) 4 = c /\
  ld (pins_grow_header m j p n c) (tab_hdr j + 12) 4 = ld m (tab_hdr j + 12) 4.
Proof.
  intros m j p n c P C K. unfold pins_grow_header, ldN. repeat split;
    repeat rewrite ld_write_out by (rewrite ?le_bytes_length; cbn; lia);
    try rewrite ld_write;
    try change (2 ^ (8 * Z.of_nat 4))%Z with (2 ^ 32)%Z;
    try rewrite Z.mod_small by lia; reflexivity.
Qed.

Lemma pins_grow_out : forall m j p n c x,
  ~ (tab_hdr j <= x < tab_hdr j + 12) -> pins_grow_header m j p n c x = m x.
Proof.
  intros. unfold pins_grow_header.
  rewrite !GirWasmProof.write_bytes_out by
    (rewrite GirWasmProof.le_bytes_length; change (N.of_nat 4) with 4; lia).
  reflexivity.
Qed.

Theorem pins_grow_post : forall ls gs m hp j tys tl ws old ins mk top src,
  arena (V32 (Z.of_N hp) :: gs) m hp ->
  pins_pre (mem_bytes m) hp j tys tl ws old ins ->
  arena (V32 (Z.of_N top) :: gs) mk top -> hp <= src ->
  src + 2 * N.of_nat (List.length (gmerge row_cmp old ins)) * msize (tab_ty tys) <= top ->
  same_below hp (mem_bytes m) (mem_bytes mk) ->
  Z.to_N (ld (mem_bytes m) (tab_hdr j + 8) 4) < N.of_nat (List.length old + List.length ins) ->
  elems (RowOrigin.good (origin := ins_origin (mem_bytes m) j tys tl ws old ins)
    (tab_ty tys) (mem_bytes m) hp (mem_bytes mk)) (msize (tab_ty tys)) src
    (gmerge row_cmp old ins) ->
  let n := List.length (gmerge row_cmp old ins) in
  let mf := mk_mem (pins_grow_header (mem_bytes mk) j (Z.of_N src) (Z.of_nat n)
    (2 * Z.of_nat n)) (mem_pages mk) in
  pins_post (mk_state ls (V32 (Z.of_N hp) :: gs) m) hp j tys old ins
    (mk_state ls (V32 (Z.of_N top) :: gs) mf) /\
  ins_result_copies (mem_bytes m) (mem_bytes mf) hp j tys tl ws old ins.
Proof.
  intros ls gs m hp j tys tl ws old ins mk top src Ar Pre Ar1 Fresh Space Same Large Copies n mf.
  pose proof Pre as (Ft & Sz & Tl & Tab & Hb & Disj & Input & Payloads & So & Si & Sem & Low & C32 & T32 & I32).
  pose proof (pins_result_length _ _ _ _ _ _ _ _ Pre) as Len.
  fold n in Len.
  pose proof (arena_facts _ _ _ Ar1) as [Hm [H8 H32]].
  assert (Grow : hp <= top) by lia.
  assert (N32 : (0 <= Z.of_nat n < 2 ^ 32)%Z) by (rewrite Len; lia).
  assert (D32 : (0 <= 2 * Z.of_nat n < 2 ^ 32)%Z) by (rewrite Len; lia).
  assert (P32 : (0 <= Z.of_N src < 2 ^ 32)%Z) by lia.
  destruct (pins_grow_words (mem_bytes mk) j (Z.of_N src) (Z.of_nat n)
    (2 * Z.of_nat n) P32 N32 D32) as (Pw & Cw & Kw & Lw).
  rewrite N2Z.id in Pw.
  assert (Ld : ld (mem_bytes mk) (tab_hdr j + 12) 4 = ld (mem_bytes m) (tab_hdr j + 12) 4).
  { apply ld_ext. intros x Hx. apply Same. change (N.of_nat 4) with 4 in Hx. lia. }
  rewrite Ld in Lw.
  assert (Mf : mem_bytes mf = pins_grow_header (mem_bytes mk) j (Z.of_N src) (Z.of_nat n) (2 * Z.of_nat n)) by reflexivity.
  assert (Frame : same_below_except hp (ins_write (mem_bytes m) j tys) (mem_bytes m) (mem_bytes mf)).
  { intros x Hx Out. rewrite Mf, pins_grow_out; [apply Same; exact Hx |].
    unfold ins_write in Out. intros Range. apply Out. left. lia. }
  assert (ResultCopies : elems (RowOrigin.good
    (origin := ins_origin (mem_bytes m) j tys tl ws old ins)
    (tab_ty tys) (mem_bytes m) hp (mem_bytes mf)) (msize (tab_ty tys)) src (gmerge row_cmp old ins)).
  { eapply RowOrigin.elems_good_frame; [exact Copies |]. intros x Hx.
    rewrite Mf. apply pins_grow_out. lia. }
  assert (Flat : forallb WasmRows.flat_col (map ty_gty tys) = true).
  { clear - Ft. induction tys as [|t tys IH]; [reflexivity |].
    apply andb_true_iff in Ft as [F1 F2]. cbn [map forallb]. rewrite IH by exact F2.
    destruct t; try discriminate; reflexivity. }
  assert (NewRows : elems (rmem (mem_bytes mf) top (tab_ty tys)) (msize (tab_ty tys)) src (gmerge row_cmp old ins)).
  { apply elems_intro. intros i v E.
    assert (Hi : (i < n)%nat) by (apply nth_error_Some; congruence).
    destruct (elems_nth' _ _ _ _ _ _ ResultCopies E) as [s0 [Row [Origin Copy]]].
    apply (rY_rmem (tab_ty tys) hp hp).
    apply (pins_row_relocF hp hp (mem_bytes m) (mem_bytes mf) hp top j tys s0 _ v Flat Grow Frame).
    - exact (rmem_rY_below (tab_ty tys) hp hp _ hp s0 v (N.le_refl _) Row).
    - exact (ins_origin_safe _ _ _ _ _ _ _ _ _ _ Pre Origin).
    - exact Copy.
    - fold n in Space. clear - Hi Space. nia.
    - unfold outs. lia. }
  split.
  - exists top. split; [apply (arena_pages _ mk); [exact Ar1 | reflexivity] |].
    split; [exact Grow |]. split; [reflexivity |]. split; [reflexivity |].
    split; [exact Frame |]. split.
    + unfold ctab. cbn [rflat s_mem hdr arr]. rewrite N2Z.id, Mf, Pw, Cw, Kw. fold n.
      split; [lia |]. split; [reflexivity |]. split; [unfold inb; lia |].
      split; [lia |]. split; [unfold inb; fold n in Space; clear - Space; nia |].
      split; [split; [reflexivity | lia] |].
      split; [unfold inb; fold n in Space; clear - Space; nia |]. exact NewRows.
    + split; [exact (pins_result_sorted _ _ _ _ _ _ _ _ Pre) |].
      cbn [s_mem]. rewrite (proj2 (N.leb_gt _ _) Large), Mf, Pw, Lw.
      split; [exact Fresh |]. split; [reflexivity |]. intros x Hx.
      rewrite pins_grow_out.
      * apply Same. unfold ctab in Tab. cbn [rflat hdr arr] in Tab. rewrite N2Z.id in Tab.
        destruct Tab as (_ & _ & _ & _ & Bound & _). unfold inb in Bound. lia.
      * lia.
  - unfold ins_result_copies. rewrite Mf, Pw. exact ResultCopies.
Qed.

Timeout 300 Print Assumptions pins_grow_words.
Timeout 300 Print Assumptions pins_grow_out.
Timeout 300 Print Assumptions pins_grow_post.
