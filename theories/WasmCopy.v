(** * WasmCopy: copying a fixed number of 8-byte words inline

    [copy_words d s k off]: [k] pairs of [i64.load]/[i64.store] at the
    constant offsets [off], [off + 8], ... from the address in local [s]
    to the address in local [d]. On two disjoint regions inside the memory
    it has the effect of [memory.copy] of [8 k] bytes ([copy_words_run]),
    without the call into the engine that [memory.copy] costs; rows have a
    constant size, a multiple of 8, so the merge and sort steps copy them
    this way. *)

From Stdlib Require Import ZArith NArith List Bool Lia.
From Stdlib Require Import Strings.Byte.
From OC Require Import WasmSub.
From OC Require GirWasmProof.
Import ListNotations.

Local Open Scope Z_scope.

Definition cw1 (d s : nat) (off : N) : list instr :=
  [ILocalGet d; ILocalGet s; ILoad I64 None off; IStore I64 None off].

Fixpoint copy_words (d s : nat) (k : nat) (off : N) : list instr :=
  match k with O => [] | S k' => cw1 d s off ++ copy_words d s k' (off + 8) end.

Lemma le_bytes_le_Z : forall bs, le_bytes (List.length bs) (le_Z bs) = bs.
Proof.
  induction bs as [|b bs IH]; [reflexivity |]. cbn [List.length le_bytes le_Z].
  pose proof (Byte.to_N_bounded b) as Bb. unfold Z_of_byte.
  f_equal.
  - unfold byte_of_Z. rewrite Z.mul_comm, Z_mod_plus_full, Z.mod_small by lia.
    rewrite N2Z.id, Byte.of_to_N. reflexivity.
  - rewrite Z.add_comm, Z.mul_comm, Z_div_plus_full_l by lia. rewrite Z.div_small by lia. rewrite Z.add_0_r. exact IH.
Qed.

Section CW.
  Variables (M : wmodule) (run : list instr -> state -> list val -> outcome) (d s : nat).

  Lemma cw1_run : forall off L gs m st Da Sa,
    nth_error L d = Some (V32 (Z.of_N Da)) -> nth_error L s = Some (V32 (Z.of_N Sa)) ->
    (Da < 2 ^ 32)%N -> (Sa < 2 ^ 32)%N ->
    (Da + off + 8 <= mem_size m)%N -> (Sa + off + 8 <= mem_size m)%N ->
    seq (step M run) (cw1 d s off) (mk_state L gs m) st =
    ONormal (mk_state L gs (mk_mem (write_bytes (mem_bytes m) (Da + off) (read_bytes (mem_bytes m) (Sa + off) 8))
                                   (mem_pages m))) st.
  Proof.
    intros off L gs m st Da Sa Ld Ls HD HS Bd Bs.
    assert (WD : wrap I32 (Z.of_N Da) = Z.of_N Da) by (unfold wrap, modulus, width; apply Z.mod_small; lia).
    assert (WS : wrap I32 (Z.of_N Sa) = Z.of_N Sa) by (unfold wrap, modulus, width; apply Z.mod_small; lia).
    assert (Ib1 : in_bounds m (Sa + off) (N.of_nat 8) = true) by (unfold in_bounds; apply N.leb_le; cbn; lia).
    assert (Ib2 : in_bounds m (Da + off) (N.of_nat 8) = true) by (unfold in_bounds; apply N.leb_le; cbn; lia).
    pose proof (GirWasmProof.le_Z_range (read_bytes (mem_bytes m) (Sa + off) 8)) as R.
    rewrite GirWasmProof.read_bytes_length in R.
    assert (Wu : wrap I64 (le_Z (read_bytes (mem_bytes m) (Sa + off) 8)) = le_Z (read_bytes (mem_bytes m) (Sa + off) 8))
      by (unfold wrap, modulus, width; apply Z.mod_small; exact R).
    unfold cw1. cbn [seq step exec_basic exec_load exec_store nth_error as_t access_width option_map mkval s_locals s_mem s_globals].
    rewrite Ld. cbn [seq step exec_basic exec_load exec_store nth_error as_t access_width option_map mkval s_locals s_mem s_globals].
    rewrite Ls. cbn [seq step exec_basic exec_load exec_store nth_error as_t access_width option_map mkval s_locals s_mem s_globals].
    rewrite WS, N2Z.id. rewrite Ib1. cbn [seq step exec_basic exec_load exec_store nth_error as_t access_width option_map mkval s_locals s_mem s_globals]. rewrite !Wu, WD, N2Z.id, Ib2. cbn [with_mem s_mem s_locals s_globals seq].
    rewrite <- (GirWasmProof.read_bytes_length (mem_bytes m) (Sa + off) 8) at 1. rewrite le_bytes_le_Z. reflexivity.
  Qed.

  (** The memory after [copy_words]: one 8-byte write per word. *)
  Fixpoint cwm (m : mem) (Da Sa : N) (k : nat) (off : N) : mem :=
    match k with
    | O => m
    | S k' => cwm (mk_mem (write_bytes (mem_bytes m) (Da + off) (read_bytes (mem_bytes m) (Sa + off) 8)) (mem_pages m))
                  Da Sa k' (off + 8)
    end.

  Lemma cwm_pages : forall k m Da Sa off, mem_pages (cwm m Da Sa k off) = mem_pages m.
  Proof. induction k as [|k IH]; intros; [reflexivity | cbn [cwm]; rewrite IH; reflexivity]. Qed.

  Lemma cwm_size : forall k m Da Sa off, mem_size (cwm m Da Sa k off) = mem_size m.
  Proof. intros. unfold mem_size. rewrite cwm_pages. reflexivity. Qed.

  Lemma cwm_bytes : forall k off m Da Sa,
    (Da + off + N.of_nat (8 * k) <= Sa + off \/ Sa + off + N.of_nat (8 * k) <= Da + off)%N ->
    forall x, mem_bytes (cwm m Da Sa k off) x = copy_bytes (mem_bytes m) (Da + off) (Sa + off) (N.of_nat (8 * k)) x.
  Proof.
    induction k as [|k IH]; intros off m Da Sa Dj x.
    - cbn [cwm]. unfold copy_bytes.
      destruct (N.leb_spec (Da + off) x); destruct (N.ltb_spec x (Da + off + N.of_nat (8 * 0))); cbn [andb]; try reflexivity; cbn in *; lia.
    - cbn [cwm]. rewrite IH by lia. cbn [mem_bytes]. unfold copy_bytes, write_bytes.
      rewrite GirWasmProof.read_bytes_length.
      destruct (N.leb_spec (Da + (off + 8)) x) as [A1 | A1]; destruct (N.ltb_spec x (Da + (off + 8) + N.of_nat (8 * k))) as [A2 | A2];
      destruct (N.leb_spec (Da + off) x) as [A3 | A3]; destruct (N.ltb_spec x (Da + off + N.of_nat (8 * S k))) as [A4 | A4];
      destruct (N.leb_spec (Da + off) (Sa + (off + 8) + (x - (Da + (off + 8))))) as [A5 | A5];
      destruct (N.ltb_spec (Sa + (off + 8) + (x - (Da + (off + 8)))) (Da + off + N.of_nat 8)) as [A6 | A6];
      destruct (N.ltb_spec x (Da + off + N.of_nat 8)) as [A7 | A7];
      cbn [andb]; try lia; try (f_equal; lia); rewrite GirWasmProof.read_bytes_nth by lia; f_equal; lia.
  Qed.

  (** The run, with the addresses as the locals hold them. *)
  Lemma copy_words_eq : forall k off L gs m st Dz Sz,
    nth_error L d = Some (V32 Dz) -> nth_error L s = Some (V32 Sz) ->
    0 <= Dz < 2 ^ 32 -> 0 <= Sz < 2 ^ 32 ->
    (Z.to_N Dz + off + N.of_nat (8 * k) <= mem_size m)%N -> (Z.to_N Sz + off + N.of_nat (8 * k) <= mem_size m)%N ->
    seq (step M run) (copy_words d s k off) (mk_state L gs m) st =
    ONormal (mk_state L gs (cwm m (Z.to_N Dz) (Z.to_N Sz) k off)) st.
  Proof.
    induction k as [|k IH]; intros off L gs m st Dz Sz Ld Ls HD HS Bd Bs; [reflexivity |].
    cbn [copy_words cwm]. rewrite seq_app.
    rewrite (cw1_run off L gs m st (Z.to_N Dz) (Z.to_N Sz) ltac:(rewrite Z2N.id by lia; exact Ld)
               ltac:(rewrite Z2N.id by lia; exact Ls) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
    apply IH; try assumption; unfold mem_size in *; cbn [mem_pages]; lia.
  Qed.

  Lemma copy_words_run : forall k off L gs m st Da Sa,
    nth_error L d = Some (V32 (Z.of_N Da)) -> nth_error L s = Some (V32 (Z.of_N Sa)) ->
    (Da < 2 ^ 32)%N -> (Sa < 2 ^ 32)%N ->
    (Da + off + N.of_nat (8 * k) <= mem_size m)%N -> (Sa + off + N.of_nat (8 * k) <= mem_size m)%N ->
    (Da + off + N.of_nat (8 * k) <= Sa + off \/ Sa + off + N.of_nat (8 * k) <= Da + off)%N ->
    exists m', seq (step M run) (copy_words d s k off) (mk_state L gs m) st = ONormal (mk_state L gs m') st /\
      mem_pages m' = mem_pages m /\
      forall x, mem_bytes m' x = copy_bytes (mem_bytes m) (Da + off) (Sa + off) (N.of_nat (8 * k)) x.
  Proof.
    intros k off L gs m st Da Sa Ld Ls HD HS Bd Bs Dj.
    exists (cwm m Da Sa k off). split; [| split; [apply cwm_pages | apply cwm_bytes; exact Dj]].
    rewrite (copy_words_eq k off L gs m st (Z.of_N Da) (Z.of_N Sa)) by (try assumption; rewrite ?N2Z.id; lia).
    rewrite !N2Z.id. reflexivity.
  Qed.
End CW.

(** ** Rows: [sz] bytes, a multiple of 8 *)

Definition copy_row_w (sz : Z) (d s : nat) : list instr := copy_words d s (Z.to_nat (sz / 8)) 0.

Lemma row_words : forall sz, 0 <= sz -> sz mod 8 = 0 -> N.of_nat (8 * Z.to_nat (sz / 8)) = Z.to_N sz.
Proof. intros sz H0 H8. pose proof (Z.div_mod sz 8 ltac:(lia)). rewrite H8 in *. lia. Qed.

Lemma msize_YT_mod8 : forall ts, (GirWasm.msize (GirWasm.YT ts) mod 8 = 0)%N.
Proof. intros ts. cbn [GirWasm.msize]. unfold GirWasm.up. apply N.Div0.mod_mul. Qed.

Lemma msize_YT_mod8_Z : forall ts, Z.of_N (GirWasm.msize (GirWasm.YT ts)) mod 8 = 0.
Proof. intros ts. change 8 with (Z.of_N 8). rewrite <- N2Z.inj_mod, msize_YT_mod8. reflexivity. Qed.
