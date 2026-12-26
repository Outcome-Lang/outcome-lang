(** * The scratch insertion call and its owned-buffer postcondition *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From OC Require Import Types Gir WasmSub GirWasm GirWasmProof GirWasmFoot
  GirWasmFoldL GirWasmCarried GirWasmCarriedIns GirWasmCarriedInsFoot
  WasmPrims WasmBridge WasmRows WasmMerge WasmMergeV WasmSortV WasmSortCall
  WasmCopy WasmRowOrigin WasmInsRows WasmInsRowsOrigin WasmInsRowsHeader
  WasmInsRowsScratch WasmInsRowsCode WasmInsRowsSetup WasmInsRowsMerge WasmInsRowsFinish
  WasmInsRowsGrow WasmInsRowsGrowRun WasmInsRowsTail WasmLib.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation ld := GirWasm.ld.
Set Default Timeout 20.

Lemma cells_index_intro : forall (R P : N -> gv -> Prop) m hp p l,
  cells R m hp p l ->
  (forall i v, nth_error l i = Some v -> P (cptr m p i + payload)%N v) ->
  cells P m hp p l.
Proof.
  intros R P m hp p l. revert p. induction l as [|v l IH]; intros p H All.
  - exact H.
  - destruct H as [P0 [B [V C]]]. split; [exact P0 |]. split; [exact B |].
    split; [exact (All 0%nat v eq_refl) |]. apply (IH _ C).
    intros i x E. exact (All (S i) x E).
Qed.

Theorem ins_after_setup : forall M ls g m hp j tys tl ws old ins mk top
    pa0 p0 pb cb X d ea eb kt r tot eX sg c u F,
  nth_error (wm_funcs M) 0 = Some GirWasm.alloc ->
  nth_error (wm_funcs M) 1 = Some f_strcmp ->
  arena (V32 (Z.of_N hp) :: g) m hp -> pins_pre (mem_bytes m) hp j tys tl ws old ins ->
  (msize (tab_ty tys) < 2 ^ 31)%N ->
  arena (V32 (Z.of_N top) :: g) mk top -> (hp <= top)%N ->
  same_below hp (mem_bytes m) (mem_bytes mk) ->
  0 <= pb -> cb = Z.of_nat (List.length ins) ->
  pb + cb * Z.of_N (msize (tab_ty tys)) <= Z.of_N top ->
  elems (RowOrigin.good (origin := ins_origin (mem_bytes m) j tys tl ws old ins)
    (tab_ty tys) (mem_bytes m) hp (mem_bytes mk)) (msize (tab_ty tys)) (Z.to_N pb) ins ->
  (List.length old + List.length ins + big + 6 <= F)%nat ->
  let body := ins_load ++ ins_merge (map ty_gty tys) in
  let L0 := SL pa0 p0 pb cb X d ea eb kt r tot (Z.of_N (tab_hdr j)) eX sg c u in
  seq (step M (exec F M)) body (mk_state L0 (V32 (Z.of_N top) :: g) mk) [] = OTrap \/
  exists Lf mf topf,
    seq (step M (exec F M)) body (mk_state L0 (V32 (Z.of_N top) :: g) mk) [] =
      ONormal (mk_state Lf (V32 (Z.of_N topf) :: g) mf) [V32 (Z.of_N (tab_hdr j))] /\
    pins_post (mk_state ls (V32 (Z.of_N hp) :: g) m) hp j tys old ins
      (mk_state ls (V32 (Z.of_N topf) :: g) mf) /\
    ins_result_copies (mem_bytes m) (mem_bytes mf) hp j tys tl ws old ins.
Proof.
  intros M ls g m hp j tys tl ws old ins mk top pa0 p0 pb cb X d ea eb kt r tot eX sg c u F
    H0 Hstr Ar Pre SzB Ar1 Grow Same Pb Cb Eb New HF body L0.
  pose proof Pre as (Ft & Sz & Tl & Tab & Hb & Disj & Input & Payloads & So & Si & Sem & Low & C32 & T32 & Icnt).
  pose proof (arena_facts _ _ _ Ar) as [Hm [H8 H32]].
  pose proof (arena_facts _ _ _ Ar1) as [Hm1 [H81 H321]].
  assert (Hdr : (tab_hdr j < 2 ^ 32)%N) by lia.
  assert (HdrMem : (tab_hdr j + 16 <= mem_size mk)%N) by lia.
  assert (Keep : forall off, (off + 4 <= 16)%N ->
    ld (mem_bytes mk) (tab_hdr j + off) 4 = ld (mem_bytes m) (tab_hdr j + off) 4).
  { intros off Ho. apply ld_ext. intros x Hx. apply Same. change (N.of_nat 4) with (4%N) in Hx. lia. }
  pose proof Tab as T0. unfold ctab in T0. cbn [rflat hdr arr] in T0. rewrite N2Z.id in T0.
  destruct T0 as (Ptr & Hdr0 & Hbd & Cap & Cbound & [Count Cnt32] & Rbound & Old).
  set (pa := ld (mem_bytes m) (tab_hdr j) 4).
  set (ca := Z.of_nat (List.length old)).
  set (sz := Z.of_N (msize (tab_ty tys))) in *.
  assert (Flat : forallb WasmRows.flat_col (map ty_gty tys) = true).
  { clear - Ft. induction tys as [|t tys IH]; [reflexivity |].
    apply andb_true_iff in Ft as [F1 F2]. cbn [map forallb]. rewrite IH by exact F2.
    destruct t; try discriminate; reflexivity. }
  assert (Pa32 : 0 <= pa < 2 ^ 32).
  { unfold pa. exact (ld_range (mem_bytes m) (tab_hdr j) 4). }
  assert (Sz0 : 0 < sz < 2 ^ 32) by (unfold sz; lia).
  assert (Sum : 0 <= ca + cb < 2 ^ 32).
  { unfold ca. rewrite Cb. clear - C32. lia. }
  assert (Tot : 0 <= (ca + cb) * sz < 2 ^ 32).
  { unfold ca, sz. rewrite Cb. clear - T32. nia. }
  assert (Eold : pa + ca * sz <= Z.of_N top).
  { unfold inb in Rbound. unfold ldN in Rbound. fold pa in Rbound.
    unfold ca, sz. clear - Rbound Grow Pa32. nia. }
  assert (OldG : elems (RowOrigin.good (origin := ins_origin (mem_bytes m) j tys tl ws old ins)
    (tab_ty tys) (mem_bytes m) hp (mem_bytes mk)) (msize (tab_ty tys)) (Z.to_N pa) old).
  { eapply RowOrigin.elems_good_frame; [exact (ins_old_good _ _ _ _ _ _ _ _ Pre) |].
    intros x Hx. apply Same. unfold inb, ldN in Rbound. fold pa in Rbound.
    clear - Rbound Hx. nia. }
  pose proof (ins_load_run M F mk (V32 (Z.of_N top) :: g) j pa0 p0 pb cb X d ea eb kt r tot eX sg c u HdrMem Hdr) as Load.
  rewrite Keep in Load by lia. rewrite <- (N.add_0_r (tab_hdr j)) in Load at 2.
  rewrite Keep in Load by lia. rewrite N.add_0_r, Count in Load. fold pa ca in Load.
  unfold body, L0. rewrite seq_app, Load. cbn beta iota.
  unfold ins_merge. change (Z.of_N (msize (YT (map ty_gty tys)))) with sz.
  rewrite app_assoc, seq_app.
  destruct (ins_merge_scratch M (map ty_gty tys) Flat Sz SzB (mem_bytes m) hp mk top g old ins
    pa ca pb cb X d ea eb kt r tot (Z.of_N (tab_hdr j)) eX sg c u F H0 Hstr Ar1 Grow Same
    (proj1 Pa32) Pb eq_refl Cb Eold Eb (proj2 Tot) OldG New HF)
    as [Trap | [m2 [top2 [pa2 [pb2 [kt2 [r2 [Merge [Ar2 [Grow2 [Same2 [Bound2 [Copies TopEq]]]]]]]]]]]]];
    change (Z.of_N (msize (YT (map ty_gty tys)))) with sz in *;
    [rewrite Trap; left; reflexivity |].
  rewrite Merge. cbn beta iota.
  pose proof (arena_facts _ _ _ Ar2) as [Hm2 [H82 H322]].
  assert (Keep2 : ld (mem_bytes m2) (tab_hdr j) 4 = pa).
  { unfold pa. apply ld_ext. intros x Hx. apply Same2. change (N.of_nat 4) with (4%N) in Hx. lia. }
  pose proof (pins_result_length _ _ _ _ _ _ _ _ Pre) as Len.
  assert (LenZ : Z.of_nat (List.length (gmerge row_cmp old ins)) = ca + cb).
  { rewrite Len, Nat2Z.inj_add, <- Cb. reflexivity. }
  assert (Bytes : Z.to_N ((ca + cb) * sz) =
    (N.of_nat (List.length (gmerge row_cmp old ins)) * msize (tab_ty tys))%N).
  { rewrite <- LenZ. unfold sz. lia. }
  assert (KeepCap : ld (mem_bytes m2) (tab_hdr j + 8) 4 = ld (mem_bytes m) (tab_hdr j + 8) 4).
  { apply ld_ext. intros x Hx. apply Same2. change (N.of_nat 4) with (4%N) in Hx. lia. }
  rewrite (ins_choose_run M F m2 (V32 (Z.of_N top2) :: g) j pa2 ca pb2 cb (Z.of_N top)
    (Z.of_N top + Z.of_nat (List.length (gmerge row_cmp old ins)) * sz)
    (pa + ca * sz) (pb + cb * sz) kt2 r2 ((ca + cb) * sz) eX sg c u sz
    ltac:(lia) Hdr ltac:(unfold ca; lia) ltac:(rewrite Cb; lia) ltac:(lia)).
  rewrite KeepCap. destruct (ld (mem_bytes m) (tab_hdr j + 8) 4 <? ca + cb) eqn:Fit.
  - apply Z.ltb_lt in Fit.
    assert (Double : 2 * (ca + cb) < 2 ^ 32) by (unfold ca; rewrite Cb; clear - C32; lia).
    destruct (ins_grow_run M F m2 g top2 j pa2 ca pb2 cb (Z.of_N top)
      (Z.of_N top + Z.of_nat (List.length (gmerge row_cmp old ins)) * sz)
      (pa + ca * sz) (pb + cb * sz) kt2 r2 ((ca + cb) * sz) eX sg c u sz
      H0 ltac:(lia) Ar2 ltac:(lia) ltac:(unfold ca; lia) ltac:(rewrite Cb; lia)
      Double ltac:(lia) Sz0 Tot)
      as [Trap | [m3 [RunGrow [Ar3 Same3]]]].
    + rewrite Trap. left. reflexivity.
    + rewrite RunGrow. cbn [block_out Nat.leb Datatypes.length firstn List.app].
      assert (Sb3 : same_below hp (mem_bytes m) (mem_bytes m3)).
      { intros x Hx. rewrite Same3 by lia. exact (Same2 x Hx). }
      assert (Good3 : elems (RowOrigin.good
        (origin := ins_origin (mem_bytes m) j tys tl ws old ins)
        (tab_ty tys) (mem_bytes m) hp (mem_bytes m3)) (msize (tab_ty tys)) top (gmerge row_cmp old ins)).
      { eapply RowOrigin.elems_good_frame; [exact Copies |]. intros x Hx. apply Same3.
        rewrite Len in Hx. unfold tab_ty in Hx. clear - Bound2 Hx. lia. }
      assert (Large : (Z.to_N (ld (mem_bytes m) (tab_hdr j + 8) 4) <
        N.of_nat (List.length old + List.length ins))%N).
      { unfold ca in Fit. rewrite Cb in Fit. lia. }
      assert (Space : (top + 2 * N.of_nat (List.length (gmerge row_cmp old ins)) * msize (tab_ty tys) <=
        top2 + Z.to_N ((ca + cb) * sz))%N).
      { rewrite TopEq, Bytes. clear. nia. }
      right. eexists. eexists. exists (top2 + Z.to_N ((ca + cb) * sz))%N.
      split; [reflexivity |]. rewrite <- LenZ.
      exact (pins_grow_post ls g m hp j tys tl ws old ins m3
        (top2 + Z.to_N (Z.of_nat (List.length (gmerge row_cmp old ins)) * sz))%N top
        Ar Pre ltac:(rewrite LenZ; exact Ar3) Grow ltac:(rewrite LenZ; exact Space) Sb3 Large Good3).
  - apply Z.ltb_ge in Fit.
    assert (FitN : (N.of_nat (List.length old + List.length ins) <=
      Z.to_N (ld (mem_bytes m) (tab_hdr j + 8) 4))%N).
    { unfold ca in Fit. rewrite Cb in Fit. lia. }
    assert (Dest : (Z.to_N pa + Z.to_N ((ca + cb) * sz) <= mem_size m2)%N).
    { rewrite Bytes. unfold inb, ldN in Cbound. fold pa in Cbound.
      rewrite Len. clear - Cbound FitN Grow Grow2 Hm2. nia. }
    assert (Source : (Z.to_N (Z.of_N top) + Z.to_N ((ca + cb) * sz) <= mem_size m2)%N).
    { rewrite N2Z.id, Bytes, Len. unfold tab_ty. clear - Bound2 Hm2. lia. }
    rewrite (ins_back_run M F m2 (V32 (Z.of_N top2) :: g) j pa2 ca pb2 cb (Z.of_N top)
      (Z.of_N top + Z.of_nat (List.length (gmerge row_cmp old ins)) * sz)
      (pa + ca * sz) (pb + cb * sz) kt2 r2 ((ca + cb) * sz) eX sg c u sz pa
      ltac:(lia) Hdr ltac:(unfold ca; lia) ltac:(rewrite Cb; lia) ltac:(lia)
      Sz0 Pa32 ltac:(lia) Tot Keep2 Dest Source).
    cbn [block_out Nat.leb Datatypes.length firstn List.app].
    right. eexists. eexists. exists top2. split; [reflexivity |].
    rewrite Bytes, N2Z.id, <- LenZ.
    exact (pins_scratch_post ls g m hp j tys tl ws old ins m2 top2 top Ar Pre Ar2
      ltac:(lia) Same2 FitN Copies).
Qed.

Timeout 300 Print Assumptions cells_index_intro.
Timeout 300 Print Assumptions ins_after_setup.

(** The body: nothing for no new row, the whole merge when the capacity is
    passed ([ins_after_setup]), else the rows from the new ones' place on. *)
Theorem ins_body_after : forall M ls g m hp j tys tl ws old ins mk top
    pa0 p0 pb cb X d ea eb kt r tot eX sg c u F,
  nth_error (wm_funcs M) 0 = Some GirWasm.alloc ->
  nth_error (wm_funcs M) 1 = Some f_strcmp ->
  arena (V32 (Z.of_N hp) :: g) m hp -> pins_pre (mem_bytes m) hp j tys tl ws old ins ->
  (msize (tab_ty tys) < 2 ^ 31)%N ->
  arena (V32 (Z.of_N top) :: g) mk top -> (hp <= top)%N ->
  same_below hp (mem_bytes m) (mem_bytes mk) ->
  0 <= pb -> cb = Z.of_nat (List.length ins) ->
  pb + cb * Z.of_N (msize (tab_ty tys)) <= Z.of_N top ->
  elems (RowOrigin.good (origin := ins_origin (mem_bytes m) j tys tl ws old ins)
    (tab_ty tys) (mem_bytes m) hp (mem_bytes mk)) (msize (tab_ty tys)) (Z.to_N pb) ins ->
  (List.length old + List.length ins + big + 6 <= F)%nat ->
  let body := ins_load ++ ins_body (map ty_gty tys) in
  let L0 := SL pa0 p0 pb cb X d ea eb kt r tot (Z.of_N (tab_hdr j)) eX sg c u in
  seq (step M (exec F M)) body (mk_state L0 (V32 (Z.of_N top) :: g) mk) [] = OTrap \/
  exists Lf mf topf,
    seq (step M (exec F M)) body (mk_state L0 (V32 (Z.of_N top) :: g) mk) [] =
      ONormal (mk_state Lf (V32 (Z.of_N topf) :: g) mf) [V32 (Z.of_N (tab_hdr j))] /\
    pins_post (mk_state ls (V32 (Z.of_N hp) :: g) m) hp j tys old ins
      (mk_state ls (V32 (Z.of_N topf) :: g) mf) /\
    ins_result_copies (mem_bytes m) (mem_bytes mf) hp j tys tl ws old ins.
Proof.
  intros M ls g m hp j tys tl ws old ins mk top pa0 p0 pb cb X d ea eb kt r tot eX sg c u F
    H0 Hstr Ar Pre SzB Ar1 Grow Same Pb Cb Eb New HF body L0.
  pose proof Pre as (Ft & Sz & Tl & Tab & Hb & Disj & Input & Payloads & So & Si & Sem & Low & C32 & T32 & Icnt).
  pose proof (arena_facts _ _ _ Ar) as [Hm [H8 H32]].
  pose proof (arena_facts _ _ _ Ar1) as [Hm1 [H81 H321]].
  assert (Hdr : (tab_hdr j < 2 ^ 32)%N) by lia.
  assert (HdrMem : (tab_hdr j + 16 <= mem_size mk)%N) by lia.
  assert (Keep : forall off, (off + 4 <= 16)%N ->
    ld (mem_bytes mk) (tab_hdr j + off) 4 = ld (mem_bytes m) (tab_hdr j + off) 4).
  { intros off Ho. apply ld_ext. intros x Hx. apply Same. change (N.of_nat 4) with (4%N) in Hx. lia. }
  pose proof Tab as T0. unfold ctab in T0. cbn [rflat hdr arr] in T0. rewrite N2Z.id in T0.
  destruct T0 as (Ptr & Hdr0 & Hbd & Cap & Cbound & [Count Cnt32] & Rbound & Old).
  set (pa := ld (mem_bytes m) (tab_hdr j) 4).
  set (ca := Z.of_nat (List.length old)).
  set (sz := Z.of_N (msize (tab_ty tys))) in *.
  pose proof (tys_flat tys Ft) as Flat.
  assert (Pa32 : 0 <= pa < 2 ^ 32).
  { unfold pa. exact (ld_range (mem_bytes m) (tab_hdr j) 4). }
  assert (Sz0 : 0 < sz < 2 ^ 32) by (unfold sz; lia).
  assert (Sum : 0 <= ca + cb < 2 ^ 32).
  { unfold ca. rewrite Cb. clear - C32. lia. }
  assert (Tot : 0 <= (ca + cb) * sz < 2 ^ 32).
  { unfold ca, sz. rewrite Cb. clear - T32. nia. }
  assert (Eold : pa + ca * sz <= Z.of_N top).
  { unfold inb in Rbound. unfold ldN in Rbound. fold pa in Rbound.
    unfold ca, sz. clear - Rbound Grow Pa32. nia. }
  assert (OldG : elems (RowOrigin.good (origin := ins_origin (mem_bytes m) j tys tl ws old ins)
    (tab_ty tys) (mem_bytes m) hp (mem_bytes mk)) (msize (tab_ty tys)) (Z.to_N pa) old).
  { eapply RowOrigin.elems_good_frame; [exact (ins_old_good _ _ _ _ _ _ _ _ Pre) |].
    intros x Hx. apply Same. unfold inb, ldN in Rbound. fold pa in Rbound.
    clear - Rbound Hx. nia. }
  pose proof (ins_load_run M F mk (V32 (Z.of_N top) :: g) j pa0 p0 pb cb X d ea eb kt r tot eX sg c u HdrMem Hdr) as Load.
  rewrite Keep in Load by lia. rewrite <- (N.add_0_r (tab_hdr j)) in Load at 2.
  rewrite Keep in Load by lia. rewrite N.add_0_r, Count in Load. fold pa ca in Load.
  unfold body, L0. rewrite seq_app, Load. cbn beta iota.
  destruct ins as [|y ins'].
  { (* no new row *)
    cbn [List.length] in Cb. change (Z.of_nat 0) with 0 in Cb. rewrite Cb.
    right. eexists. exists mk, top. split.
    - unfold ins_body, SL. gq. reflexivity.
    - exact (pins_none_post ls g m hp j tys tl ws old mk top Pre Ar1 Grow Same). }
  set (ins := y :: ins') in *.
  assert (Cb0 : 0 < cb) by (rewrite Cb; unfold ins; cbn [List.length]; lia).
  assert (Wcb : wrap I32 cb = cb) by (apply wrap_small; lia).
  assert (Wca : wrap I32 ca = ca) by (apply wrap_small; unfold ca in *; lia).
  assert (Wsum : wrap I32 (ca + cb) = ca + cb) by (apply wrap_small; lia).
  assert (Wh : wrap I32 (Z.of_N (tab_hdr j)) = Z.of_N (tab_hdr j)) by (apply wrap_small; lia).
  assert (Ncb : (cb =? 0) = false) by (apply Z.eqb_neq; lia).
  assert (B8 : WasmSub.in_bounds mk (tab_hdr j + 8) 4 = true) by (apply N.leb_le; unfold mem_size in *; lia).
  set (Ls := SL pa ca pb cb X d ea eb kt r tot (Z.of_N (tab_hdr j)) eX sg c u).
  set (cap := ld (mem_bytes m) (tab_hdr j + 8) 4) in *.
  assert (KeepCap : ld (mem_bytes mk) (tab_hdr j + 8) 4 = cap) by (apply Keep; lia).
  assert (Choose : forall A B,
    seq (step M (exec F M))
      [ILocalGet 3; IEqz I32;
       IIf (Some I32) [ILocalGet 11]
         [ILocalGet 1; ILocalGet 3; IBin I32 BAdd; ILocalGet 11; ILoad I32 None 8; IRel I32 RGtU;
          IIf (Some I32) A B]] (mk_state Ls (V32 (Z.of_N top) :: g) mk) [] =
    match block_out 1 [] (block_out 1 [] (seq (step M (exec F M)) (if cap <? ca + cb then A else B)
      (mk_state Ls (V32 (Z.of_N top) :: g) mk) [])) with
    | ONormal s st => ONormal s st | o => o end).
  { intros A B. unfold Ls, SL. ig. rewrite ?Ncb. ig. rewrite ?KeepCap. ig.
    destruct (cap <? ca + cb); ig;
      match goal with |- context [block_out 1 [] (block_out 1 [] ?q)] => destruct (block_out 1 [] q) end; reflexivity. }
  unfold ins_body. rewrite Choose. clear Choose.
  destruct (cap <? ca + cb) eqn:Fit.
  - pose proof (ins_after_setup M ls g m hp j tys tl ws old ins mk top
      pa ca pb cb X d ea eb kt r tot eX sg c u F H0 Hstr Ar Pre SzB Ar1 Grow Same Pb Cb Eb New HF) as After.
    cbv zeta in After. fold Ls in After.
    destruct After as [Trap | (Lf & mf & topf & Run & Post & Copies)].
    + rewrite Trap. left. reflexivity.
    + rewrite Run. right. exists Lf, mf, topf. split; [reflexivity | exact (conj Post Copies)].
  - apply Z.ltb_ge in Fit.
    assert (FitN : (N.of_nat (List.length old + List.length ins) <= Z.to_N cap)%N).
    { unfold ca in Fit. rewrite Cb in Fit. lia. }
    pose proof (big_gt top H321) as Bt.
    assert (Rel : forall dst v, RowOrigin.good (origin := ins_origin (mem_bytes m) j tys tl ws old ins)
        (tab_ty tys) (mem_bytes m) hp (mem_bytes mk) dst v ->
      (dst + msize (tab_ty tys) <= top)%N -> rmem (mem_bytes mk) top (tab_ty tys) dst v).
    { intros dst v G Hd.
      exact (RowOrigin.good_rmem (tab_ty tys) (rows_reloc (map ty_gty tys) Flat)
        (mem_bytes m) hp (mem_bytes mk) top dst v Same G Grow Hd). }
    assert (OldR : elems (rmem (mem_bytes mk) top (tab_ty tys)) (msize (tab_ty tys)) (Z.to_N pa) old).
    { apply elems_intro. intros i v E.
      assert (Hi : (i < List.length old)%nat) by (apply nth_error_Some; congruence).
      apply Rel; [exact (elems_nth' _ _ _ _ _ _ OldG E) |].
      unfold ca, sz in Eold. clear - Eold Hi Pa32. nia. }
    assert (Ry : rmem (mem_bytes mk) top (tab_ty tys) (Z.to_N pb) y).
    { apply Rel; [exact (proj1 New) |]. unfold ins in Cb. cbn [List.length] in Cb.
      unfold sz in Eb. clear - Eb Cb Pb. nia. }
    assert (Pb32 : 0 <= pb < 2 ^ 32) by (clear - Pb Eb Cb0 Sz0 H321; nia).
    destruct (ins_find_run M (map ty_gty tys) mk top (V32 (Z.of_N top) :: g) old y pa pb cb X d ea eb kt r tot
      (Z.of_N (tab_hdr j)) eX sg c u F Flat Sz SzB Hstr ltac:(lia) H321 (proj1 Pa32) Eold
      ltac:(clear - C32; lia) Pb32 OldR Ry ltac:(lia))
      as (lo & kt1 & sg1 & c1 & Find & Hlo & Place).
    change (Z.of_N (msize (YT (map ty_gty tys)))) with sz in Find. fold ca in Find. fold Ls in Find.
    unfold ins_tail. change (Z.of_N (msize (YT (map ty_gty tys)))) with sz.
    rewrite seq_app, Find, seq_app.
    set (pt := pa + Z.of_nat lo * sz) in *.
    set (ct := Z.of_nat (List.length old - lo)) in *.
    assert (Ect : ct = ca - Z.of_nat lo) by (unfold ct, ca; lia).
    assert (Pt : pt + ct * sz = pa + ca * sz) by (unfold pt; rewrite Ect; ring).
    assert (Pt0 : 0 <= Z.of_nat lo * sz) by (clear - Sz0; nia).
    assert (Ct0 : 0 <= ct * sz) by (unfold ct; clear - Sz0; nia).
    assert (Lts : List.length (skipn lo old) = (List.length old - lo)%nat) by apply length_skipn.
    assert (TailG : elems (RowOrigin.good (origin := ins_origin (mem_bytes m) j tys tl ws old ins)
      (tab_ty tys) (mem_bytes m) hp (mem_bytes mk)) (msize (tab_ty tys)) (Z.to_N pt) (skipn lo old)).
    { apply elems_intro. intros i v E. rewrite nth_error_skipn in E.
      pose proof (elems_nth' _ _ _ _ _ _ OldG E) as G.
      replace (Z.to_N pt + N.of_nat i * msize (tab_ty tys))%N with
        (Z.to_N pa + N.of_nat (lo + i) * msize (tab_ty tys))%N; [exact G |].
      unfold pt, sz. clear - Pa32. nia. }
    assert (Etail : pt + ct * sz <= Z.of_N top) by (rewrite Pt; exact Eold).
    assert (TotT : (ct + cb) * sz < 2 ^ 32) by (rewrite Ect; clear - Tot Pt0; nia).
    destruct (ins_merge_scratch M (map ty_gty tys) Flat Sz SzB (mem_bytes m) hp mk top g (skipn lo old) ins
      pt ct pb cb X d ea eb kt1 r tot (Z.of_N (tab_hdr j)) (Z.of_nat lo) sg1 c1 pt F H0 Hstr Ar1 Grow Same
      ltac:(unfold pt; lia) Pb ltac:(rewrite Lts; reflexivity) Cb Etail Eb TotT TailG New ltac:(rewrite Lts; lia))
      as [Trap | [m2 [top2 [pa2 [pb2 [kt2 [r2 [Merge [Ar2 [Grow2 [Same2 [Bound2 [Copies TopEq]]]]]]]]]]]]];
      change (Z.of_N (msize (YT (map ty_gty tys)))) with sz in *;
      [rewrite Trap; left; reflexivity |].
    rewrite Merge.
    pose proof (arena_facts _ _ _ Ar2) as [Hm2 [H82 H322]].
    assert (Goods := pins_pre_good_rows _ _ _ _ _ _ _ _ Pre). destruct Goods as [Go Gi].
    pose proof (gmerge_split row_cmp lo old ins y ins' eq_refl Hlo
      (below_place old y lo Go (Forall_inv Gi) So Hlo Place)) as Split.
    pose proof (pins_result_length _ _ _ _ _ _ _ _ Pre) as Len.
    assert (Lpart : Z.of_nat (List.length (gmerge row_cmp (skipn lo old) ins)) = ct + cb).
    { assert (L2 := f_equal (@List.length gv) Split). rewrite length_app, firstn_length_le, Len in L2 by exact Hlo.
      rewrite Ect, Cb. unfold ca. lia. }
    set (part := gmerge row_cmp (skipn lo old) ins) in *.
    assert (Bytes : Z.to_N ((ct + cb) * sz) = (N.of_nat (List.length part) * msize (tab_ty tys))%N).
    { rewrite <- Lpart. unfold sz. lia. }
    assert (Dst : Z.to_N pt = (ldN (mem_bytes m) (tab_hdr j) + N.of_nat lo * msize (tab_ty tys))%N).
    { unfold pt, ldN, sz. fold pa. clear - Pa32. lia. }
    assert (Room : (Z.to_N pt + Z.to_N ((ct + cb) * sz) <= hp)%N).
    { unfold inb, ldN in Cbound. fold pa cap in Cbound.
      assert (E1 : pt + (ct + cb) * sz = pa + (ca + cb) * sz) by (unfold pt; rewrite Ect; ring).
      clearbody pt. unfold sz in E1. clear - Cbound FitN E1 Pa32 Cb Tot Ct0 Cb0 Sz0 Ect Hlo Pt Pt0.
      subst ca cb sz. nia. }
    set (lw := ld (mem_bytes m) (tab_hdr j + 12) 4) in *.
    assert (Lw32 : 0 <= lw < 2 ^ 32) by exact (ld_range (mem_bytes m) (tab_hdr j + 12) 4).
    rewrite (ins_tail_copy_run M F m2 (V32 (Z.of_N top2) :: g) j pa2 ct pb2 cb (Z.of_N top)
      (Z.of_N top + Z.of_nat (List.length part) * sz) (pt + ct * sz) (pb + cb * sz) kt2 r2 ((ct + cb) * sz)
      (Z.of_nat lo) sg1 c1 pt sz lw ltac:(lia) Hdr ltac:(unfold ct; lia) ltac:(lia) ltac:(lia)
      ltac:(rewrite Ect; lia) Sz0 ltac:(unfold pt in *; lia) ltac:(lia) ltac:(split; [lia | exact TotT]) Lw32).
    + cbn [block_out Nat.leb Nat.eqb Datatypes.length firstn List.app].
      right. eexists. eexists. exists top2. split; [reflexivity |].
      rewrite Bytes, N2Z.id, Dst.
      replace (Z.of_nat lo + ct + cb) with (Z.of_nat (List.length (gmerge row_cmp old ins))) by
        (rewrite Len, Ect, Cb; unfold ca; lia).
      exact (pins_tail_post ls g m hp j tys tl ws old ins m2 top2 top lo (Z.min (Z.of_nat lo) lw)
        Ar Pre Ar2 ltac:(lia) Same2 FitN Hlo Split ltac:(lia) ltac:(lia) ltac:(lia) Copies).
    + unfold lw. apply ld_ext. intros x Hx. change (N.of_nat 4) with (4%N) in Hx.
      rewrite <- (Same2 x) by lia. unfold copy_bytes.
      destruct (N.leb_spec (Z.to_N pt) x) as [HD|HD];
        destruct (N.ltb_spec x (Z.to_N pt + Z.to_N ((ct + cb) * sz))) as [HE|HE]; cbn [andb]; try reflexivity.
      exfalso. assert (In0 : (ldN (mem_bytes m) (tab_hdr j) <= x <
        ldN (mem_bytes m) (tab_hdr j) + msize (tab_ty tys) * Z.to_N cap)%N).
      { rewrite Dst in HD, HE. rewrite Bytes in HE.
        assert (Np : (lo + List.length part <= Z.to_nat cap)%nat).
        { clear - Lpart Ect FitN Cb Hlo. unfold ca in *. lia. }
        clear - HD HE Np. nia. }
      clear - In0 Disj Hx. lia.
    + lia.
    + rewrite N2Z.id, Bytes. rewrite Lts in Bound2. unfold tab_ty.
      assert (Np : List.length part = (List.length old - lo + List.length ins)%nat) by
        (clear - Lpart Cb; unfold ct in Lpart; lia).
      rewrite Np. clear - Bound2 Hm2. lia.
Qed.

Timeout 300 Print Assumptions ins_body_after.

Theorem f_insrows_frame : forall tys tl M k F s st hp j ws old ins s' st',
  nth_error (wm_funcs M) 0 = Some GirWasm.alloc ->
  nth_error (wm_funcs M) 1 = Some f_strcmp ->
  nth_error (wm_funcs M) k = Some (f_insrows tl (map ty_gty tys)) ->
  arena (s_globals s) (s_mem s) hp -> pins_pre (mem_bytes (s_mem s)) hp j tys tl ws old ins ->
  step M (exec F M) (ICall k) s (rev (V32 (Z.of_N (tab_hdr j)) :: ws) ++ st) = ONormal s' st' ->
  st' = V32 (Z.of_N (tab_hdr j)) :: st /\ pins_post s hp j tys old ins s' /\
  ins_result_copies (mem_bytes (s_mem s)) (mem_bytes (s_mem s')) hp j tys tl ws old ins.
Proof.
  intros tys tl M k F s st hp j ws old ins s' st' H0 Hstr Hk Ar Pre Run.
  set (B := (2 * (List.length old + List.length ins) + big + 60)%nat).
  set (Fbig := Nat.max F B).
  assert (HF : (B <= Fbig)%nat) by (apply Nat.le_max_r).
  assert (RunBig : step M (exec Fbig M) (ICall k) s
    (rev (V32 (Z.of_N (tab_hdr j)) :: ws) ++ st) = ONormal s' st').
  { rewrite (step_mono F Fbig) by (unfold Fbig; lia || (rewrite Run; discriminate)). exact Run. }
  destruct Fbig as [|f]; [unfold B in HF; lia |].
  destruct s as [ls gs m].
  destruct Ar as [g [Eg Arest]]. cbn [s_globals] in Eg. subst gs.
  assert (Ar : arena (V32 (Z.of_N hp) :: g) m hp) by (exists g; auto).
  cbn [s_globals s_mem s_locals] in Pre, RunBig |- *.
  pose proof Pre as (Ft & Sz & Tl & Tab & Hb & Disj & Input & Rest).
  pose proof (fsY_rflat _ _ _ _ _ _ _ (proj1 Input)) as Rinput.
  assert (FB : (List.length old + List.length ins + big + 6 <= f)%nat) by (unfold B in HF; lia).
  assert (FL : (2 * List.length ins + big + 40 <= f)%nat) by (unfold B in HF; lia).
  destruct Tl as [-> | ->].
  - destruct (rflat_YL _ _ _ _ _ Rinput) as [pl [l [Ew [Ev [Pl Cells]]]]].
    injection Ev as <-. subst ws.
    assert (Origins : cells (ins_origin (mem_bytes m) j tys (YL (tab_ty tys)) [V32 pl] old ins)
      (mem_bytes m) hp (Z.to_N pl) ins).
    { apply (cells_index_intro _ _ _ _ _ _ Cells). intros i v E.
      right. exists i. split; [exact E | reflexivity]. }
    unfold f_insrows, ins_types in Hk. cbn [flat skipn List.length] in Hk.
    cbn [rev List.app step] in RunBig. rewrite Hk in RunBig.
    cbn [fn_params fn_results fn_locals fn_body List.length Nat.leb firstn rev
      List.app args_ok vt_eqb typeof andb skipn call_locals map default_val mkval s_globals s_mem] in RunBig.
    change (wrap I32 0) with 0 in RunBig. change (wrap I64 0) with 0 in RunBig.
    destruct (msize (YT (map ty_gty tys)) <? 2 ^ 31)%N eqn:Size;
      [apply N.ltb_lt in Size | cbn [exec seq step exec_basic call_out] in RunBig; discriminate].
    rewrite exec_S, seq_app in RunBig.
    destruct (ins_list_setup_run (origin := ins_origin (mem_bytes m) j tys (YL (tab_ty tys)) [V32 pl] old ins)
      M (tab_ty tys) Sz Size (msize_YT_mod8 _) g m hp pl ins (Z.of_N (tab_hdr j)) f
      H0 Ar Pl Cells Origins FL)
      as [Trap | [mk [top [pa [kt [d [prev [Setup [Ar1 [Grow [Same [Bound Good]]]]]]]]]]]].
    + unfold SL in Trap. change (Z.of_N (msize (tab_ty tys))) with
        (Z.of_N (msize (YT (map ty_gty tys)))) in Trap.
      rewrite Trap in RunBig. discriminate.
    + unfold SL in Setup. change (Z.of_N (msize (tab_ty tys))) with
        (Z.of_N (msize (YT (map ty_gty tys)))) in Setup.
      rewrite Setup in RunBig. cbn beta iota in RunBig.
      destruct (ins_body_after M ls g m hp j tys (YL (tab_ty tys)) [V32 pl] old ins mk top
        pa pl (Z.of_N hp) (Z.of_nat (List.length ins)) (Z.of_N hp) d 0 0 kt 0
        (Z.of_nat (List.length ins) * Z.of_N (msize (tab_ty tys))) 0 prev 0 0 f
        H0 Hstr Ar Pre Size Ar1 Grow Same ltac:(lia) eq_refl ltac:(clear - Bound; nia)
        ltac:(rewrite N2Z.id; exact Good) FB)
        as [Trap | [Lf [mf [topf [Finish [Post Copies]]]]]].
      * unfold SL in Trap. unfold tab_ty in Trap. rewrite Trap in RunBig. discriminate.
      * unfold SL in Finish. unfold tab_ty in Finish. rewrite Finish in RunBig.
        cbn [call_out Datatypes.length Nat.leb firstn List.app with_locals s_locals s_globals s_mem] in RunBig.
        injection RunBig as <- <-. split; [reflexivity |]. exact (conj Post Copies).
  - destruct (rflat_YV' _ _ _ _ _ Rinput) as [pb [cb [l [Ew [Ev [Pb [[Cb Cb32] [Eb Rows]]]]]]]].
    injection Ev as <-. subst ws.
    assert (Good : elems (RowOrigin.good
      (origin := ins_origin (mem_bytes m) j tys (YV (tab_ty tys)) [V32 pb; V32 cb] old ins)
      (tab_ty tys) (mem_bytes m) hp (mem_bytes m)) (msize (tab_ty tys)) (Z.to_N pb) ins).
    { apply elems_intro. intros i v E. apply RowOrigin.good_self.
      - exact (elems_nth' _ _ _ _ _ _ Rows E).
      - right. exists i. split; [exact E |]. cbn [ins_input_address]. f_equal. apply N.mul_comm. }
    unfold f_insrows, ins_types in Hk. cbn [flat skipn List.length] in Hk.
    cbn [rev List.app step] in RunBig. rewrite Hk in RunBig.
    cbn [fn_params fn_results fn_locals fn_body List.length Nat.leb firstn rev
      List.app args_ok vt_eqb typeof andb skipn call_locals map default_val mkval s_globals s_mem] in RunBig.
    change (wrap I32 0) with 0 in RunBig. change (wrap I64 0) with 0 in RunBig.
    destruct (msize (YT (map ty_gty tys)) <? 2 ^ 31)%N eqn:Size;
      [apply N.ltb_lt in Size | cbn [exec seq step exec_basic call_out] in RunBig; discriminate].
    rewrite exec_S, seq_app in RunBig.
    assert (Setup : seq (step M (exec f M)) ins_vec_setup
      (mk_state (SL (Z.of_N (tab_hdr j)) pb cb 0 0 0 0 0 0 0 0 0 0 0 0 0)
        (V32 (Z.of_N hp) :: g) m) [] =
      ONormal (mk_state (SL (Z.of_N (tab_hdr j)) pb pb cb 0 0 0 0 0 0 0
        (Z.of_N (tab_hdr j)) 0 0 0 0) (V32 (Z.of_N hp) :: g) m) []).
    { unfold ins_vec_setup, SL. gq. reflexivity. }
    unfold SL in Setup. rewrite Setup in RunBig. cbn beta iota in RunBig.
    destruct (ins_body_after M ls g m hp j tys (YV (tab_ty tys)) [V32 pb; V32 cb] old ins m hp
      (Z.of_N (tab_hdr j)) pb pb cb 0 0 0 0 0 0 0 0 0 0 0 f H0 Hstr Ar Pre Size Ar
      (N.le_refl _) ltac:(intros x Hx; reflexivity) (proj1 Pb) Cb
      ltac:(unfold inb in Eb; rewrite Cb; clear - Eb Pb; nia) Good FB)
      as [Trap | [Lf [mf [topf [Finish [Post Copies]]]]]].
    + unfold SL in Trap. rewrite Trap in RunBig. discriminate.
    + unfold SL in Finish. rewrite Finish in RunBig.
      cbn [call_out Datatypes.length Nat.leb firstn List.app with_locals s_locals s_globals s_mem] in RunBig.
      injection RunBig as <- <-. split; [reflexivity |]. exact (conj Post Copies).
Qed.

Timeout 300 Print Assumptions f_insrows_frame.

Lemma mixed_f_insrows_selected : forall tys tl fn,
  (tl = YL (tab_ty tys) \/ tl = YV (tab_ty tys)) ->
  pl_inst mixed_lib (PInsRows tys) [YRef (tab_ty tys); tl] = Some (YRef (tab_ty tys), fn) ->
  fn = f_insrows tl (map ty_gty tys).
Proof.
  intros tys tl fn Tl H. destruct Tl as [-> | ->]; cbn [mixed_lib pl_inst tab_ty] in H; congruence.
Qed.

Lemma mixed_f_insrows_list : forall tys,
  pl_inst mixed_lib (PInsRows tys) [YRef (tab_ty tys); YL (tab_ty tys)] =
    Some (YRef (tab_ty tys), f_insrows (YL (tab_ty tys)) (map ty_gty tys)).
Proof. reflexivity. Qed.

Lemma mixed_f_insrows_vec : forall tys,
  pl_inst mixed_lib (PInsRows tys) [YRef (tab_ty tys); YV (tab_ty tys)] =
    Some (YRef (tab_ty tys), f_insrows (YV (tab_ty tys)) (map ty_gty tys)).
Proof. reflexivity. Qed.

Theorem mixed_pinsrows_frame : pinsrows_frame mixed_lib.
Proof.
  intros tys tl fn M k F s st hp j ws old ins s' st' Inst Prefix Hk Ar Pre Run.
  pose proof (mixed_f_insrows_selected tys tl fn (proj1 (proj2 (proj2 Pre))) Inst) as Ef.
  subst fn.
  destruct (f_insrows_frame tys tl M k F s st hp j ws old ins s' st'
    (lib_prefix_alloc _ _ Prefix)
    (lib_prefix_funcs mixed_lib M 0 f_strcmp Prefix eq_refl) Hk Ar Pre Run)
    as [Stack [Post Copies]]. exact (conj Stack Post).
Qed.

Theorem mixed_pinsrows_frameF : pinsrows_frameF mixed_lib.
Proof.
  intros tys tl fn M k F s st hp j ws old ins s' st' Inst Prefix Hk Ar Pre Run hp' Ar'.
  pose proof (mixed_f_insrows_selected tys tl fn (proj1 (proj2 (proj2 Pre))) Inst) as Ef.
  subst fn.
  destruct (f_insrows_frame tys tl M k F s st hp j ws old ins s' st'
    (lib_prefix_alloc _ _ Prefix)
    (lib_prefix_funcs mixed_lib M 0 f_strcmp Prefix eq_refl) Hk Ar Pre Run)
    as [Stack [Post Copies]]. split; [| split].
  - exact (pins_origin_foot_post _ _ _ _ _ _ _ _ _ _ Pre Post Ar' Copies).
  - exact (pins_origin_payloads_out _ _ _ _ _ _ _ _ _ Pre Post Copies).
  - exact Copies.
Qed.

Timeout 300 Print Assumptions mixed_f_insrows_selected.
Timeout 300 Print Assumptions mixed_f_insrows_list.
Timeout 300 Print Assumptions mixed_f_insrows_vec.
Timeout 300 Print Assumptions mixed_pinsrows_frame.
Timeout 300 Print Assumptions mixed_pinsrows_frameF.
