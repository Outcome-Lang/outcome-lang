(** * Executing insertion's fresh forward merge with source witnesses *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From OC Require Import Types Gir WasmSub GirWasm GirWasmProof WasmPrims
  WasmBridge WasmRows WasmMerge WasmMergeV WasmSortV WasmSortCall
  WasmCopy WasmRowOrigin WasmInsRowsCode.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 20.

Section Merge.
  Context {origin : N -> gv -> Prop}.
  Variables (M : wmodule) (ts : list gty).
  Let te := YT ts.
  Let szN := msize te.
  Let sz := Z.of_N szN.
  Hypothesis Ft : forallb flat_col ts = true.
  Hypothesis Sz : (0 < szN)%N.
  Hypothesis Sb : (szN < 2 ^ 31)%N.

  Theorem ins_merge_scratch : forall m0 hp0 m hp g a b pa ca pb cb
    X d ea0 eb0 kt r tot0 hdr eX sg c u F,
    nth_error (wm_funcs M) 0 = Some GirWasm.alloc ->
    nth_error (wm_funcs M) 1 = Some f_strcmp ->
    arena (V32 (Z.of_N hp) :: g) m hp -> (hp0 <= hp)%N ->
    same_below hp0 m0 (mem_bytes m) ->
    0 <= pa -> 0 <= pb ->
    ca = Z.of_nat (List.length a) -> cb = Z.of_nat (List.length b) ->
    pa + ca * sz <= Z.of_N hp -> pb + cb * sz <= Z.of_N hp ->
    (ca + cb) * sz < 2 ^ 32 ->
    elems (RowOrigin.good (origin := origin) te m0 hp0 (mem_bytes m)) szN (Z.to_N pa) a ->
    elems (RowOrigin.good (origin := origin) te m0 hp0 (mem_bytes m)) szN (Z.to_N pb) b ->
    (List.length a + List.length b + big + 6 <= F)%nat ->
    let code := mv_pre sz ++
      (IBlock None [ILoop None (mvg sz (cmpb 1 0 2 8 ts) false)] :: mtail false) in
    let L0 := SL pa ca pb cb X d ea0 eb0 kt r tot0 hdr eX sg c u in
    seq (step M (exec F M)) code (mk_state L0 (V32 (Z.of_N hp) :: g) m) [] = OTrap \/
    exists mk top pa' pb' kt' r',
      seq (step M (exec F M)) code (mk_state L0 (V32 (Z.of_N hp) :: g) m) [] =
      ONormal (mk_state (SL pa' ca pb' cb (Z.of_N hp)
        (Z.of_N hp + Z.of_nat (List.length (gmerge row_cmp a b)) * sz)
        (pa + ca * sz) (pb + cb * sz) kt' r' ((ca + cb) * sz) hdr eX sg c u)
        (V32 (Z.of_N top) :: g) mk) [] /\
      arena (V32 (Z.of_N top) :: g) mk top /\ (hp <= top)%N /\
      same_below hp0 m0 (mem_bytes mk) /\
      (hp + N.of_nat (List.length a + List.length b) * szN <= top)%N /\
      elems (RowOrigin.good (origin := origin) te m0 hp0 (mem_bytes mk)) szN hp (gmerge row_cmp a b) /\
      top = (hp + Z.to_N ((ca + cb) * sz))%N.
  Proof.
    intros m0 hp0 m hp g a b pa ca pb cb X d ea0 eb0 kt r tot0 hdr eX sg c u F
      H0 Hstr Ar Hh0 S0 Pa Pb Ca Cb Ea Eb Tot Ra Rb HF code L0.
    pose proof (arena_facts _ _ _ Ar) as [Hm [H8 H32]].
    pose proof (big_gt hp H32) as Bh.
    assert (Sz0 : 0 < sz) by (unfold sz; lia).
    assert (Sz32 : sz < 2 ^ 32) by (unfold sz; lia).
    assert (Ca0 : 0 <= ca) by (rewrite Ca; lia).
    assert (Cb0 : 0 <= cb) by (rewrite Cb; lia).
    assert (Cas : 0 <= ca * sz) by (apply Z.mul_nonneg_nonneg; lia).
    assert (Cbs : 0 <= cb * sz) by (apply Z.mul_nonneg_nonneg; lia).
    assert (Cas32 : ca * sz < 2 ^ 32) by lia.
    assert (Cbs32 : cb * sz < 2 ^ 32) by lia.
    assert (Ca32 : ca < 2 ^ 32).
    { assert (H : ca <= ca * sz) by (clear - Ca0 Sz0; nia). lia. }
    assert (Cb32 : cb < 2 ^ 32).
    { assert (H : cb <= cb * sz) by (clear - Cb0 Sz0; nia). lia. }
    set (total := (ca + cb) * sz).
    assert (Tot0 : 0 <= total) by (unfold total; rewrite Z.mul_add_distr_r; lia).
    assert (Wca : wrap I64 ca = ca) by (apply w64s; lia).
    assert (Wcb : wrap I64 cb = cb) by (apply w64s; lia).
    assert (Wca32 : wrap I32 ca = ca) by (apply wrap_small; lia).
    assert (Wcb32 : wrap I32 cb = cb) by (apply wrap_small; lia).
    assert (Wsum : wrap I64 (ca + cb) = ca + cb) by (apply w64s; lia).
    assert (Wsz : wrap I64 sz = sz) by (apply w64s; lia).
    assert (Wtot : wrap I64 ((ca + cb) * sz) = total) by (apply w64s; unfold total in *; lia).
    assert (Wtot32 : wrap I32 total = total) by (apply wrap_small; unfold total in *; lia).
    assert (Wmax : wrap I64 (2 ^ 32 - 1) = 2 ^ 32 - 1) by reflexivity.
    assert (Lt : (2 ^ 32 - 1 <? total) = false) by (apply Z.ltb_ge; unfold total; lia).
    set (L1 := SL pa ca pb cb X d ea0 eb0 kt r total hdr eX sg c u).
    assert (P1 : seq (step M (exec F M)) (mv_pre1 sz)
      (mk_state L0 (V32 (Z.of_N hp) :: g) m) [] =
      ONormal (mk_state L1 (V32 (Z.of_N hp) :: g) m) [V32 total]).
    { unfold mv_pre1, L0, L1, SL. gq. reflexivity. }
    unfold code. rewrite mv_pre_split, <- app_assoc, seq_app, P1. cbn [seq List.app].
    destruct (alloc_step M F L1 g m hp total [] H0 ltac:(lia) Ar ltac:(unfold total in *; lia))
      as [Et | [m1 [Ea1 [Ar1 Same1]]]]; [rewrite Et; left; reflexivity |].
    rewrite Ea1. set (top := (hp + Z.to_N total)%N) in *.
    pose proof (arena_facts _ _ _ Ar1) as [Hm1 [H81 H321]].
    assert (Wpa : wrap I32 pa = pa) by (apply wrap_small; lia).
    assert (Wpb : wrap I32 pb = pb) by (apply wrap_small; lia).
    assert (Ws32 : wrap I32 sz = sz) by (apply wrap_small; lia).
    assert (Wcas : wrap I32 (ca * sz) = ca * sz) by (apply wrap_small; lia).
    assert (Wcbs : wrap I32 (cb * sz) = cb * sz) by (apply wrap_small; lia).
    assert (Wea : wrap I32 (pa + ca * sz) = pa + ca * sz) by (apply wrap_small; lia).
    assert (Web : wrap I32 (pb + cb * sz) = pb + cb * sz) by (apply wrap_small; lia).
    set (L2 := SL pa ca pb cb (Z.of_N hp) (Z.of_N hp)
      (pa + ca * sz) (pb + cb * sz) kt r total hdr eX sg c u).
    assert (P2 : seq (step M (exec F M)) (mv_pre2 sz)
      (mk_state L1 (V32 (Z.of_N top) :: g) m1) [V32 (Z.of_N hp)] =
      ONormal (mk_state L2 (V32 (Z.of_N top) :: g) m1) []).
    { unfold mv_pre2, L1, L2, SL. gq. reflexivity. }
    rewrite seq_app, P2.
    assert (HL : Z.of_nat (List.length a + List.length b) * sz = total)
      by (rewrite Nat2Z.inj_add, <- Ca, <- Cb; reflexivity).
    assert (Hmem : Z.of_N hp + Z.of_nat (List.length a + List.length b) * sz <=
      Z.of_N (mem_pages m1 * page_size)).
    { rewrite HL. unfold mem_size in Hm1. unfold top in Hm1. lia. }
    assert (Htop : Z.of_N hp + Z.of_nat (List.length a + List.length b) * sz < 2 ^ 32).
    { rewrite HL. unfold top in H321. lia. }
    assert (Sa : same_below hp0 m0 (mem_bytes m1)).
    { intros x Hx. rewrite Same1 by lia. exact (S0 x Hx). }
    assert (Raf : elems (RowOrigin.good (origin := origin) te m0 hp0 (mem_bytes m1)) szN (Z.to_N pa) a).
    { eapply RowOrigin.elems_good_frame; [exact Ra |]. intros x Hx.
      apply Same1. rewrite Ca in Ea. unfold sz in Ea. clear - Pa Ea Hx. nia. }
    assert (Rbf : elems (RowOrigin.good (origin := origin) te m0 hp0 (mem_bytes m1)) szN (Z.to_N pb) b).
    { eapply RowOrigin.elems_good_frame; [exact Rb |]. intros x Hx.
      apply Same1. rewrite Cb in Eb. unfold sz in Eb. clear - Pb Eb Hx. nia. }
    assert (Inv : RowOrigin.MINV (origin := origin) te row_cmp m0 hp0 false a b
      (Z.of_N hp) (pa + ca * sz) (pb + cb * sz) (mem_pages m1) (mem_bytes m1) m1 a b [] pa pb).
    { split; [exact Pa |]. split; [rewrite <- Ca; reflexivity |]. split; [exact Raf |].
      split; [exact Pb |]. split; [rewrite <- Cb; reflexivity |]. split; [exact Rbf |].
      split; [exact I |]. split; [reflexivity |]. split; [cbn; lia |].
      split; [exact Sa |]. split; [intros x Hx; reflexivity | reflexivity]. }
    destruct (RowOrigin.mergeg M te (cmpb 1 0 2 8 ts) row_cmp Sz Sb
      (msize_YT_mod8 ts) (rows_cmp ts Ft M Hstr) (rows_reloc ts Ft)
      m0 hp0 false a b (Z.of_N hp) (pa + ca * sz) (pb + cb * sz)
      (V32 ca) (V32 cb) (V32 (Z.of_N hp))
      [V64 total; V32 hdr; V32 eX; V32 sg; V32 c; V32 u]
      (V32 (Z.of_N top) :: g) (mem_pages m1) (mem_bytes m1)
      Ea Eb ltac:(lia) Hmem Htop F m1 pa pb kt r Inv ltac:(rewrite N2Z.id; lia))
      as [mk [pa' [pb' [kt' [r' [Run [Good [Same [Fresh Pg]]]]]]]]].
    change (gmc row_cmp false a b) with (gmerge row_cmp a b) in Run, Good.
    unfold RowOrigin.mgl in Run. cbn [List.app] in Run.
    change (Z.of_N (msize te)) with sz in Run. fold L2 in Run.
    cbn beta iota. unfold L2, SL. rewrite Run.
    right. exists mk, top, pa', pb', kt', r'. split; [reflexivity |].
    split; [apply (arena_pages _ m1); [exact Ar1 | exact Pg] |].
    split; [unfold top; lia |]. split; [exact Same |].
    split.
    - unfold top. rewrite <- HL. unfold sz. lia.
    - split; [rewrite N2Z.id in Good; exact Good | reflexivity].
  Qed.
End Merge.

Timeout 300 Print Assumptions ins_merge_scratch.
