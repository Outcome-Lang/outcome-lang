(** * Header loads, capacity guard, and scratch copy-back execution *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From OC Require Import Types Gir WasmSub GirWasm GirWasmProof
  GirWasmCarriedHdr WasmPrims WasmBridge WasmMerge WasmMergeV WasmSortV
  WasmSortCall WasmInsRowsCode WasmInsRowsHeader.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation ld := GirWasm.ld.
Local Notation in_bounds := WasmSub.in_bounds.
Set Default Timeout 20.

Ltac ig := repeat (progress (
  gq; try change (N.of_nat 4) with (4%N);
  repeat match goal with H : WasmSub.in_bounds _ _ _ = true |- _ => rewrite H end;
  repeat match goal with |- context [le_Z (read_bytes ?mm ?aa 4)] =>
    change (le_Z (read_bytes mm aa 4)) with (ld mm aa 4) end;
  rewrite ?wrap32_ld)).

Lemma ins_load_run : forall M F m gs j pa p pb n X d ea eb kt r tot eX sg c u,
  (tab_hdr j + 16 <= mem_size m)%N -> (tab_hdr j < 2 ^ 32)%N ->
  seq (step M (exec F M)) ins_load
    (mk_state (SL pa p pb n X d ea eb kt r tot (Z.of_N (tab_hdr j)) eX sg c u) gs m) [] =
  ONormal (mk_state
    (SL (ld (mem_bytes m) (tab_hdr j) 4) (ld (mem_bytes m) (tab_hdr j + 4) 4)
      pb n X d ea eb kt r tot (Z.of_N (tab_hdr j)) eX sg c u) gs m) [].
Proof.
  intros M F m gs j pa p pb n X d ea eb kt r tot eX sg c u Hm H32.
  assert (W : wrap I32 (Z.of_N (tab_hdr j)) = Z.of_N (tab_hdr j)) by (apply wrap_small; lia).
  assert (B0 : in_bounds m (tab_hdr j) 4 = true) by (apply N.leb_le; unfold mem_size in *; lia).
  assert (B4 : in_bounds m (tab_hdr j + 4) 4 = true) by (apply N.leb_le; unfold mem_size in *; lia).
  unfold ins_load, SL. ig. reflexivity.
Qed.

Lemma ins_guard_run : forall M F m gs j pa ca pb cb X d ea eb kt r tot eX sg c u,
  (tab_hdr j + 16 <= mem_size m)%N -> (tab_hdr j < 2 ^ 32)%N ->
  0 <= ca -> 0 <= cb -> ca + cb < 2 ^ 32 ->
  let L0 := SL pa ca pb cb X d ea eb kt r tot (Z.of_N (tab_hdr j)) eX sg c u in
  seq (step M (exec F M)) ins_guard (mk_state L0 gs m) [] =
  if ld (mem_bytes m) (tab_hdr j + 8) 4 <? ca + cb then OTrap
  else ONormal (mk_state L0 gs m) [].
Proof.
  intros M F m gs j pa ca pb cb X d ea eb kt r tot eX sg c u Hm H32 Ca Cb Sum L0.
  assert (Wa : wrap I32 ca = ca) by (apply wrap_small; lia).
  assert (Wb : wrap I32 cb = cb) by (apply wrap_small; lia).
  assert (W : wrap I32 (Z.of_N (tab_hdr j)) = Z.of_N (tab_hdr j)) by (apply wrap_small; lia).
  assert (Ws : wrap I32 (ca + cb) = ca + cb) by (apply wrap_small; lia).
  assert (B8 : in_bounds m (tab_hdr j + 8) 4 = true) by (apply N.leb_le; unfold mem_size in *; lia).
  unfold ins_guard, L0, SL. ig.
  destruct (ld (mem_bytes m) (tab_hdr j + 8) 4 <? ca + cb); ig; reflexivity.
Qed.

Lemma ins_back_run : forall M F m gs j pa ca pb cb out d ea eb kt r tot eX sg c u sz p,
  (tab_hdr j + 16 <= mem_size m)%N -> (tab_hdr j < 2 ^ 32)%N ->
  0 <= ca -> 0 <= cb -> ca + cb < 2 ^ 32 -> 0 < sz < 2 ^ 32 ->
  0 <= p < 2 ^ 32 -> 0 <= out < 2 ^ 32 ->
  0 <= (ca + cb) * sz < 2 ^ 32 ->
  ld (mem_bytes m) (tab_hdr j) 4 = p ->
  (Z.to_N p + Z.to_N ((ca + cb) * sz) <= mem_size m)%N ->
  (Z.to_N out + Z.to_N ((ca + cb) * sz) <= mem_size m)%N ->
  seq (step M (exec F M)) (ins_back sz)
    (mk_state (SL pa ca pb cb out d ea eb kt r tot (Z.of_N (tab_hdr j)) eX sg c u) gs m) [] =
  ONormal (mk_state (SL (Z.of_N (tab_hdr j)) (ca + cb) 0 cb out d ea eb kt r tot
      (Z.of_N (tab_hdr j)) eX sg c u) gs
    (mk_mem (pins_header (copy_bytes (mem_bytes m) (Z.to_N p) (Z.to_N out)
      (Z.to_N ((ca + cb) * sz))) j (ca + cb) 0) (mem_pages m)))
    [V32 (Z.of_N (tab_hdr j))].
Proof.
  intros M F m gs j pa ca pb cb out d ea eb kt r tot eX sg c u sz p
    Hm H32 Ca Cb Sum Sz P O Tot Load Bd Bs.
  assert (Wa : wrap I32 ca = ca) by (apply wrap_small; lia).
  assert (Wb : wrap I32 cb = cb) by (apply wrap_small; lia).
  assert (W : wrap I32 (Z.of_N (tab_hdr j)) = Z.of_N (tab_hdr j)) by (apply wrap_small; lia).
  assert (Ws : wrap I32 (ca + cb) = ca + cb) by (apply wrap_small; lia).
  assert (Wsz : wrap I32 sz = sz) by (apply wrap_small; lia).
  assert (Wtot : wrap I32 ((ca + cb) * sz) = (ca + cb) * sz) by (apply wrap_small; lia).
  assert (Wp : wrap I32 p = p) by (apply wrap_small; lia).
  assert (Wo : wrap I32 out = out) by (apply wrap_small; lia).
  assert (B0 : in_bounds m (tab_hdr j) 4 = true) by (apply N.leb_le; unfold mem_size in *; lia).
  assert (BD : in_bounds m (Z.to_N p) (Z.to_N ((ca + cb) * sz)) = true) by (apply N.leb_le; exact Bd).
  assert (BS : in_bounds m (Z.to_N out) (Z.to_N ((ca + cb) * sz)) = true) by (apply N.leb_le; exact Bs).
  assert (Split : ins_back sz =
    [ILocalGet 11; ILoad I32 None 0; ILocalGet 4;
     ILocalGet 1; ILocalGet 3; IBin I32 BAdd; IConst I32 sz; IBin I32 BMul; IMemCopy;
     ILocalGet 11; ILocalSet 0;
     ILocalGet 1; ILocalGet 3; IBin I32 BAdd; ILocalSet 1;
     IConst I32 0; ILocalSet 2] ++ pins_header_code) by reflexivity.
  rewrite Split, seq_app. unfold SL. ig. rewrite Load. ig.
  exact (pins_header_run M (exec F M) j (ca + cb) 0
    [V32 cb; V32 out; V32 d; V32 ea; V32 eb; V32 kt; V64 r; V64 tot;
     V32 (Z.of_N (tab_hdr j)); V32 eX; V32 sg; V32 c; V32 u] gs
    (mk_mem (copy_bytes (mem_bytes m) (Z.to_N p) (Z.to_N out)
      (Z.to_N ((ca + cb) * sz))) (mem_pages m)) [] Hm H32 ltac:(lia) ltac:(lia)).
Qed.

Timeout 300 Print Assumptions ins_load_run.
Timeout 300 Print Assumptions ins_guard_run.
Timeout 300 Print Assumptions ins_back_run.
