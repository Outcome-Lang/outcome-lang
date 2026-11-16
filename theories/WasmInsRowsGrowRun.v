(** * Reserving the second half of a fresh buffer and publishing its header *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From OC Require Import Types Gir WasmSub GirWasm GirWasmProof WasmPrims
  WasmBridge WasmMerge WasmMergeV WasmSortV WasmSortCall
  WasmInsRowsCode WasmInsRowsGrow WasmInsRowsFinish.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 20.

Lemma ins_grow_stores_run : forall M F m gs j pa ca pb cb out d ea eb kt r tot eX sg c u,
  (tab_hdr j + 16 <= mem_size m)%N -> (tab_hdr j < 2 ^ 32)%N ->
  0 <= ca -> 0 <= cb -> 2 * (ca + cb) < 2 ^ 32 -> 0 <= out < 2 ^ 32 ->
  let L0 := SL pa ca pb cb out d ea eb kt r tot (Z.of_N (tab_hdr j)) eX sg c u in
  seq (step M (exec F M)) ins_grow_stores (mk_state L0 gs m) [] =
  ONormal (mk_state L0 gs (mk_mem
    (pins_grow_header (mem_bytes m) j out (ca + cb) (2 * (ca + cb))) (mem_pages m)))
    [V32 (Z.of_N (tab_hdr j))].
Proof.
  intros M F m gs j pa ca pb cb out d ea eb kt r tot eX sg c u Hm H32 Ca Cb Sum Out L0.
  assert (Wa : wrap I32 ca = ca) by (apply wrap_small; lia).
  assert (Wb : wrap I32 cb = cb) by (apply wrap_small; lia).
  assert (Ws : wrap I32 (ca + cb) = ca + cb) by (apply wrap_small; lia).
  assert (Wd : wrap I32 ((ca + cb) * 2) = 2 * (ca + cb)) by (rewrite Z.mul_comm; apply wrap_small; lia).
  assert (Wd' : wrap I32 (2 * (ca + cb)) = 2 * (ca + cb)) by (apply wrap_small; lia).
  assert (Wo : wrap I32 out = out) by (apply wrap_small; lia).
  assert (Wh : wrap I32 (Z.of_N (tab_hdr j)) = Z.of_N (tab_hdr j)) by (apply wrap_small; lia).
  assert (W2 : wrap I32 2 = 2) by reflexivity.
  assert (B0 : (tab_hdr j + 4 <=? mem_pages m * page_size)%N = true) by (apply N.leb_le; unfold mem_size in Hm; lia).
  assert (B4 : (tab_hdr j + 4 + 4 <=? mem_pages m * page_size)%N = true) by (apply N.leb_le; unfold mem_size in Hm; lia).
  assert (B8 : (tab_hdr j + 8 + 4 <=? mem_pages m * page_size)%N = true) by (apply N.leb_le; unfold mem_size in Hm; lia).
  unfold ins_grow_stores, L0, SL, pins_grow_header.
  repeat (progress (
    cbn [seq step exec_basic exec_store nth_error s_locals s_globals s_mem as_t access_width
      option_map mkval eval_bin with_mem mem_bytes mem_pages WasmSub.in_bounds];
    unfold WasmSub.in_bounds, mem_size; cbn [mem_pages];
    try change (N.of_nat 4) with (4%N);
    rewrite ?Wa, ?Wb, ?Ws, ?Wd, ?Wd', ?Wo, ?Wh, ?W2, ?N2Z.id, ?N.add_0_r, ?B0, ?B4, ?B8)).
  reflexivity.
Qed.

Lemma ins_choose_run : forall M F m gs j pa ca pb cb out d ea eb kt r tot eX sg c u sz,
  (tab_hdr j + 16 <= mem_size m)%N -> (tab_hdr j < 2 ^ 32)%N ->
  0 <= ca -> 0 <= cb -> ca + cb < 2 ^ 32 ->
  let s0 := mk_state (SL pa ca pb cb out d ea eb kt r tot (Z.of_N (tab_hdr j)) eX sg c u) gs m in
  seq (step M (exec F M)) (ins_choose sz) s0 [] =
    block_out 1 [] (seq (step M (exec F M))
      (if GirWasm.ld (mem_bytes m) (tab_hdr j + 8) 4 <? ca + cb then ins_grow sz else ins_back sz) s0 []).
Proof.
  intros M F m gs j pa ca pb cb out d ea eb kt r tot eX sg c u sz Hm H32 Ca Cb Sum s0.
  assert (Wa : wrap I32 ca = ca) by (apply wrap_small; lia).
  assert (Wb : wrap I32 cb = cb) by (apply wrap_small; lia).
  assert (Ws : wrap I32 (ca + cb) = ca + cb) by (apply wrap_small; lia).
  assert (Wh : wrap I32 (Z.of_N (tab_hdr j)) = Z.of_N (tab_hdr j)) by (apply wrap_small; lia).
  assert (B8 : WasmSub.in_bounds m (tab_hdr j + 8) 4 = true) by (apply N.leb_le; unfold mem_size in *; lia).
  unfold ins_choose, s0, SL. ig.
  destruct (GirWasm.ld (mem_bytes m) (tab_hdr j + 8) 4 <? ca + cb); ig;
    destruct (block_out _ _ _); reflexivity.
Qed.

Theorem ins_grow_run : forall M F m g top j pa ca pb cb out d ea eb kt r tot eX sg c u sz,
  nth_error (wm_funcs M) 0 = Some GirWasm.alloc -> (3 <= F)%nat ->
  arena (V32 (Z.of_N top) :: g) m top ->
  (tab_hdr j + 16 <= top)%N ->
  0 <= ca -> 0 <= cb -> 2 * (ca + cb) < 2 ^ 32 -> 0 <= out < 2 ^ 32 ->
  0 < sz < 2 ^ 32 -> 0 <= (ca + cb) * sz < 2 ^ 32 ->
  let L0 := SL pa ca pb cb out d ea eb kt r tot (Z.of_N (tab_hdr j)) eX sg c u in
  seq (step M (exec F M)) (ins_grow sz) (mk_state L0 (V32 (Z.of_N top) :: g) m) [] = OTrap \/
  exists mk,
    let top' := (top + Z.to_N ((ca + cb) * sz))%N in
    seq (step M (exec F M)) (ins_grow sz) (mk_state L0 (V32 (Z.of_N top) :: g) m) [] =
    ONormal (mk_state L0 (V32 (Z.of_N top') :: g)
      (mk_mem (pins_grow_header (mem_bytes mk) j out (ca + cb) (2 * (ca + cb))) (mem_pages mk)))
      [V32 (Z.of_N (tab_hdr j))] /\
    arena (V32 (Z.of_N top') :: g) mk top' /\ same_below top (mem_bytes m) (mem_bytes mk).
Proof.
  intros M F m g top j pa ca pb cb out d ea eb kt r tot eX sg c u sz H0 HF Ar Hb Ca Cb Sum Out Sz Tot L0.
  pose proof (arena_facts _ _ _ Ar) as [Hm [H8 H32]].
  assert (Wa : wrap I32 ca = ca) by (apply wrap_small; lia).
  assert (Wb : wrap I32 cb = cb) by (apply wrap_small; lia).
  assert (Ws : wrap I32 (ca + cb) = ca + cb) by (apply wrap_small; lia).
  assert (Wsz : wrap I32 sz = sz) by (apply wrap_small; lia).
  assert (Wt : wrap I32 ((ca + cb) * sz) = (ca + cb) * sz) by (apply wrap_small; lia).
  unfold ins_grow. cbn [List.app]. unfold L0, SL. gq.
  destruct (alloc_step M F (SL pa ca pb cb out d ea eb kt r tot (Z.of_N (tab_hdr j)) eX sg c u)
    g m top ((ca + cb) * sz) [] H0 ltac:(lia) Ar Tot) as [Trap | [mk [Alloc [Ar1 Same]]]].
  - unfold SL in Trap. cbn [step nth_error s_locals s_globals s_mem Datatypes.length] in Trap. rewrite Trap. left. reflexivity.
  - unfold SL in Alloc. cbn [step nth_error s_locals s_globals s_mem Datatypes.length] in Alloc. rewrite Alloc. gq.
    pose proof (arena_facts _ _ _ Ar1) as [Hm1 [H81 H321]].
    pose proof (ins_grow_stores_run M F mk (V32 (Z.of_N (top + Z.to_N ((ca + cb) * sz))) :: g)
      j pa ca pb cb out d ea eb kt r tot eX sg c u ltac:(lia) ltac:(lia) Ca Cb Sum Out) as Stores.
    unfold SL in Stores. rewrite Stores. right. exists mk. auto.
Qed.

Timeout 300 Print Assumptions ins_grow_stores_run.
Timeout 300 Print Assumptions ins_choose_run.
Timeout 300 Print Assumptions ins_grow_run.
