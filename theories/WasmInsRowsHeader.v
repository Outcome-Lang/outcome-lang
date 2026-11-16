(** * Insertion's final in-capacity header writes

    These lemmas cover the actual stores, including the fourth word.
    They do not assert that the merge loop has established its row invariant. *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From OC Require Import Types Gir WasmSub GirWasm GirWasmProof
  GirWasmCarried GirWasmCarriedIns WasmPrims WasmBridge WasmSortV
  WasmInsRows WasmInsRowsCopy.
Import ListNotations.
Local Notation ld := GirWasm.ld.
Local Notation in_bounds := WasmSub.in_bounds.
Local Open Scope N_scope.
Set Default Timeout 20.

Definition pins_header (m : N -> Byte.byte) (j : nat) (count low : Z) :=
  write_bytes (write_bytes m (tab_hdr j + 4) (le_bytes 4 count))
    (tab_hdr j + 12) (le_bytes 4 low).

Lemma pins_header_words : forall m j count low,
  (0 <= count < 2 ^ 32)%Z -> (0 <= low < 2 ^ 32)%Z ->
  ldN (pins_header m j count low) (tab_hdr j) = ldN m (tab_hdr j) /\
  ld (pins_header m j count low) (tab_hdr j + 4) 4 = count /\
  ld (pins_header m j count low) (tab_hdr j + 8) 4 = ld m (tab_hdr j + 8) 4 /\
  ld (pins_header m j count low) (tab_hdr j + 12) 4 = low.
Proof.
  intros m j count low C L. unfold pins_header, ldN.
  repeat split; unfold ldN;
    repeat rewrite ld_write_out by (rewrite ?le_bytes_length; cbn; lia);
    try rewrite ld_write;
    try change (2 ^ (8 * Z.of_nat 4))%Z with (2 ^ 32)%Z;
    try rewrite Z.mod_small by lia; reflexivity.
Qed.

Lemma pins_header_out : forall m j count low x,
  ~ (tab_hdr j <= x < tab_hdr j + 16) -> pins_header m j count low x = m x.
Proof.
  intros m j count low x H. unfold pins_header.
  rewrite !GirWasmProof.write_bytes_out by
    (rewrite GirWasmProof.le_bytes_length; change (N.of_nat 4) with 4; lia).
  reflexivity.
Qed.

Lemma pins_header_frame : forall hp j tys m mk count low,
  same_below_except hp (ins_write m j tys) m mk ->
  same_below_except hp (ins_write m j tys) m (pins_header mk j count low).
Proof.
  intros hp j tys m mk count low Frame x Hx Out.
  rewrite pins_header_out; [exact (Frame x Hx Out) |].
  unfold ins_write in Out. tauto.
Qed.

(** Header stores cannot alter any reserved row byte, including padding. *)
Lemma pins_header_buffer : forall m mk j tys count low x,
  (tab_hdr j + 16 <= ldN m (tab_hdr j) \/
    ldN m (tab_hdr j) + msize (tab_ty tys) * Z.to_N (ld m (tab_hdr j + 8) 4) <= tab_hdr j) ->
  ldN m (tab_hdr j) <= x <
    ldN m (tab_hdr j) + msize (tab_ty tys) * Z.to_N (ld m (tab_hdr j + 8) 4) ->
  pins_header mk j count low x = mk x.
Proof. intros. apply pins_header_out. lia. Qed.

(** The final stores used by an insertion implementation which has already
    computed its merged count and minimum low-water index. *)
Definition pins_header_code : list instr :=
  [ILocalGet 0; ILocalGet 1; IStore I32 None 4;
   ILocalGet 0; ILocalGet 2; IStore I32 None 12; ILocalGet 0].

Theorem pins_header_run : forall M run j count low ls gs m st,
  (tab_hdr j + 16 <= mem_size m)%N -> (tab_hdr j < 2 ^ 32)%N ->
  (0 <= count < 2 ^ 32)%Z -> (0 <= low < 2 ^ 32)%Z ->
  seq (step M run) pins_header_code
    (mk_state (V32 (Z.of_N (tab_hdr j)) :: V32 count :: V32 low :: ls) gs m) st =
  ONormal (mk_state (V32 (Z.of_N (tab_hdr j)) :: V32 count :: V32 low :: ls) gs
    (mk_mem (pins_header (mem_bytes m) j count low) (mem_pages m)))
    (V32 (Z.of_N (tab_hdr j)) :: st).
Proof.
  intros M run j count low ls gs m st Bound Ptr Count Low.
  assert (W : wrap I32 (Z.of_N (tab_hdr j)) = Z.of_N (tab_hdr j))
    by (apply wrap_small; lia).
  assert (C : wrap I32 count = count) by (apply wrap_small; lia).
  assert (L : wrap I32 low = low) by (apply wrap_small; lia).
  assert (B4 : in_bounds m (tab_hdr j + 4) 4 = true)
    by (apply N.leb_le; unfold mem_size in *; lia).
  assert (B12 : in_bounds m (tab_hdr j + 12) 4 = true)
    by (apply N.leb_le; unfold mem_size in *; lia).
  unfold pins_header_code.
  cbn [seq step exec_basic exec_store nth_error s_locals s_mem s_globals
    as_t access_width option_map mkval].
  rewrite W, N2Z.id. change (N.of_nat 4) with 4.
  rewrite B4, C.
  cbn [seq step exec_basic exec_store nth_error s_locals s_mem s_globals
    as_t access_width option_map mkval with_mem].
  rewrite W, N2Z.id. change (N.of_nat 4) with 4.
  change (in_bounds (mk_mem _ (mem_pages m)) _ _) with
    (in_bounds m (tab_hdr j + 12) 4).
  rewrite B12, L. reflexivity.
Qed.

Timeout 300 Print Assumptions pins_header_words.
Timeout 300 Print Assumptions pins_header_out.
Timeout 300 Print Assumptions pins_header_frame.
Timeout 300 Print Assumptions pins_header_buffer.
Timeout 300 Print Assumptions pins_header_run.
