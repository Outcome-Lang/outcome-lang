(** * WasmCopy: copying a fixed number of 8-byte words inline

    [copy_words d s k off]: [k] pairs of [i64.load]/[i64.store] at the
    constant offsets [off], [off + 8], ... from the address in local [s]
    to the address in local [d]. On two disjoint regions inside the memory
    it has the effect of [memory.copy] of [8 k] bytes ([cwm_bytes], [cwm_row]),
    without the call into the engine that [memory.copy] costs; rows have a
    constant size, a multiple of 8, so the merge and sort steps copy them
    this way. *)

From Stdlib Require Import ZArith NArith List Bool Lia.
From Stdlib Require Import Strings.Byte.
From OC Require Import WasmSub.
From OC Require GirWasmProof.
Import ListNotations.

Local Open Scope Z_scope.

Definition cw1 (d s : nat) (off ds : N) : list instr :=
  [ILocalGet d; ILocalGet s; ILoad I64 None (off + ds); IStore I64 None off].

(** [ds]: the source's words start [ds] bytes further than the
    destination's (a list cell's element is at +8). *)
Fixpoint copy_words (d s : nat) (k : nat) (off ds : N) : list instr :=
  match k with O => [] | S k' => cw1 d s off ds ++ copy_words d s k' (off + 8) ds end.

(** A row of [sz] bytes (a multiple of 8), from [s + ds] to [d]. *)
Definition copy_row_w (sz : Z) (d s : nat) (ds : N) : list instr := copy_words d s (Z.to_nat (sz / 8)) 0 ds.

Lemma row_words : forall sz, 0 <= sz -> sz mod 8 = 0 -> N.of_nat (8 * Z.to_nat (sz / 8)) = Z.to_N sz.
Proof. intros sz H0 H8. pose proof (Z.div_mod sz 8 ltac:(lia)). rewrite H8 in *. lia. Qed.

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

  Lemma cw1_run : forall off ds L gs m st Da Sa,
    nth_error L d = Some (V32 (Z.of_N Da)) -> nth_error L s = Some (V32 (Z.of_N Sa)) ->
    (Da < 2 ^ 32)%N -> (Sa < 2 ^ 32)%N ->
    (Da + off + 8 <= mem_size m)%N -> (Sa + (off + ds) + 8 <= mem_size m)%N ->
    seq (step M run) (cw1 d s off ds) (mk_state L gs m) st =
    ONormal (mk_state L gs (mk_mem (write_bytes (mem_bytes m) (Da + off) (read_bytes (mem_bytes m) (Sa + (off + ds)) 8))
                                   (mem_pages m))) st.
  Proof.
    intros off ds L gs m st Da Sa Ld Ls HD HS Bd Bs.
    assert (WD : wrap I32 (Z.of_N Da) = Z.of_N Da) by (unfold wrap, modulus, width; apply Z.mod_small; lia).
    assert (WS : wrap I32 (Z.of_N Sa) = Z.of_N Sa) by (unfold wrap, modulus, width; apply Z.mod_small; lia).
    assert (Ib1 : in_bounds m (Sa + (off + ds)) (N.of_nat 8) = true) by (unfold in_bounds; apply N.leb_le; cbn; lia).
    assert (Ib2 : in_bounds m (Da + off) (N.of_nat 8) = true) by (unfold in_bounds; apply N.leb_le; cbn; lia).
    pose proof (GirWasmProof.le_Z_range (read_bytes (mem_bytes m) (Sa + (off + ds)) 8)) as R.
    rewrite GirWasmProof.read_bytes_length in R.
    assert (Wu : wrap I64 (le_Z (read_bytes (mem_bytes m) (Sa + (off + ds)) 8)) = le_Z (read_bytes (mem_bytes m) (Sa + (off + ds)) 8))
      by (unfold wrap, modulus, width; apply Z.mod_small; exact R).
    unfold cw1. cbn [seq step exec_basic exec_load exec_store nth_error as_t access_width option_map mkval s_locals s_mem s_globals].
    rewrite Ld. cbn [seq step exec_basic exec_load exec_store nth_error as_t access_width option_map mkval s_locals s_mem s_globals].
    rewrite Ls. cbn [seq step exec_basic exec_load exec_store nth_error as_t access_width option_map mkval s_locals s_mem s_globals].
    rewrite WS, N2Z.id. rewrite Ib1. cbn [seq step exec_basic exec_load exec_store nth_error as_t access_width option_map mkval s_locals s_mem s_globals]. rewrite !Wu, WD, N2Z.id, Ib2. cbn [with_mem s_mem s_locals s_globals seq].
    rewrite <- (GirWasmProof.read_bytes_length (mem_bytes m) (Sa + (off + ds)) 8) at 1. rewrite le_bytes_le_Z. reflexivity.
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
  Lemma copy_words_eq : forall k off ds L gs m st Dz Sz,
    nth_error L d = Some (V32 Dz) -> nth_error L s = Some (V32 Sz) ->
    0 <= Dz < 2 ^ 32 -> 0 <= Sz < 2 ^ 32 ->
    (Z.to_N Dz + off + N.of_nat (8 * k) <= mem_size m)%N -> (Z.to_N Sz + ds + off + N.of_nat (8 * k) <= mem_size m)%N ->
    seq (step M run) (copy_words d s k off ds) (mk_state L gs m) st =
    ONormal (mk_state L gs (cwm m (Z.to_N Dz) (Z.to_N Sz + ds) k off)) st.
  Proof.
    induction k as [|k IH]; intros off ds L gs m st Dz Sz Ld Ls HD HS Bd Bs; [reflexivity |].
    cbn [copy_words cwm]. rewrite seq_app.
    rewrite (cw1_run off ds L gs m st (Z.to_N Dz) (Z.to_N Sz) ltac:(rewrite Z2N.id by lia; exact Ld)
               ltac:(rewrite Z2N.id by lia; exact Ls) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
    replace (Z.to_N Sz + (off + ds))%N with (Z.to_N Sz + ds + off)%N by lia.
    apply IH; try assumption; unfold mem_size in *; cbn [mem_pages]; lia.
  Qed.

  Lemma copy_row_w_eq : forall sz ds L gs m st Dz Sz,
    nth_error L d = Some (V32 Dz) -> nth_error L s = Some (V32 Sz) ->
    0 <= Dz < 2 ^ 32 -> 0 <= Sz < 2 ^ 32 -> 0 <= sz -> sz mod 8 = 0 ->
    (Z.to_N Dz + Z.to_N sz <= mem_size m)%N -> (Z.to_N Sz + ds + Z.to_N sz <= mem_size m)%N ->
    seq (step M run) (copy_row_w sz d s ds) (mk_state L gs m) st =
    ONormal (mk_state L gs (cwm m (Z.to_N Dz) (Z.to_N Sz + ds) (Z.to_nat (sz / 8)) 0)) st.
  Proof.
    intros sz ds L gs m st Dz Sz Ld Ls HD HS H0 H8 Bd Bs. unfold copy_row_w.
    apply copy_words_eq; try assumption; rewrite row_words by assumption; lia.
  Qed.
End CW.

Lemma cwm_row : forall sz m Da Sa, 0 <= sz -> sz mod 8 = 0 ->
  (Da + Z.to_N sz <= Sa \/ Sa + Z.to_N sz <= Da)%N ->
  forall x, mem_bytes (cwm m Da Sa (Z.to_nat (sz / 8)) 0) x = copy_bytes (mem_bytes m) Da Sa (Z.to_N sz) x.
Proof.
  intros sz m Da Sa H0 H8 Dj x. rewrite cwm_bytes; rewrite ?row_words by assumption; rewrite ?N.add_0_r; [reflexivity | lia].
Qed.

(** ** Rows: [sz] bytes, a multiple of 8 *)

Lemma msize_YT_mod8 : forall ts, (GirWasm.msize (GirWasm.YT ts) mod 8 = 0)%N.
Proof. intros ts. cbn [GirWasm.msize]. unfold GirWasm.up. apply N.Div0.mod_mul. Qed.

Lemma msize_YT_mod8_Z : forall ts, Z.of_N (GirWasm.msize (GirWasm.YT ts)) mod 8 = 0.
Proof. intros ts. change 8 with (Z.of_N 8). rewrite <- N2Z.inj_mod, msize_YT_mod8. reflexivity. Qed.

(** Without disjointness: below the destination nothing changes, and a
    destination byte whose source byte is below the destination is that
    source byte (the case of a list cell's element copied above the arena
    top, whose padding may reach past it). *)
Lemma cwm_lo : forall k off m Da Sa x, (x < Da + off)%N -> mem_bytes (cwm m Da Sa k off) x = mem_bytes m x.
Proof.
  induction k as [|k IH]; intros off m Da Sa x Hx; [reflexivity |].
  cbn [cwm]. rewrite IH by lia. cbn [mem_bytes]. unfold write_bytes.
  destruct (N.leb_spec (Da + off) x); [lia | reflexivity].
Qed.

Lemma cwm_in : forall k off m Da Sa j, (j < N.of_nat (8 * k))%N -> (Sa + j < Da)%N ->
  mem_bytes (cwm m Da Sa k off) (Da + off + j)%N = mem_bytes m (Sa + off + j)%N.
Proof.
  induction k as [|k IH]; intros off m Da Sa j Hj Hs; [cbn in Hj; lia |].
  cbn [cwm]. destruct (N.ltb_spec j 8) as [J | J].
  - rewrite cwm_lo by lia. cbn [mem_bytes]. unfold write_bytes. rewrite GirWasmProof.read_bytes_length.
    destruct (N.leb_spec (Da + off) (Da + off + j)); [| lia].
    destruct (N.ltb_spec (Da + off + j) (Da + off + N.of_nat 8)); [| cbn in *; lia]. cbn [andb].
    rewrite GirWasmProof.read_bytes_nth by lia. f_equal. lia.
  - replace (Da + off + j)%N with (Da + (off + 8) + (j - 8))%N by lia.
    rewrite IH by lia. cbn [mem_bytes]. unfold write_bytes. rewrite GirWasmProof.read_bytes_length.
    destruct (N.leb_spec (Da + off) (Sa + (off + 8) + (j - 8))); [lia |]. cbn [andb]. f_equal. lia.
Qed.

Section CWT.
  Variables (M : wmodule) (run : list instr -> state -> list val -> outcome) (d s : nat).

  (** A source word outside the memory traps (the destination inside). *)
  Lemma copy_words_trap : forall k off ds L gs m st Dz Sz,
    nth_error L d = Some (V32 Dz) -> nth_error L s = Some (V32 Sz) ->
    0 <= Dz < 2 ^ 32 -> 0 <= Sz < 2 ^ 32 -> (0 < k)%nat ->
    (Z.to_N Dz + off + N.of_nat (8 * k) <= mem_size m)%N -> (mem_size m < Z.to_N Sz + ds + off + N.of_nat (8 * k))%N ->
    seq (step M run) (copy_words d s k off ds) (mk_state L gs m) st = OTrap.
  Proof.
    induction k as [|k IH]; intros off ds L gs m st Dz Sz Ld Ls HD HS Hk Bd Bs; [lia |].
    cbn [copy_words]. rewrite seq_app.
    destruct (N.leb_spec (Z.to_N Sz + (off + ds) + 8) (mem_size m)) as [In | Out].
    - rewrite (cw1_run M run d s off ds L gs m st (Z.to_N Dz) (Z.to_N Sz) ltac:(rewrite Z2N.id by lia; exact Ld)
                 ltac:(rewrite Z2N.id by lia; exact Ls) ltac:(lia) ltac:(lia) ltac:(lia) In).
      destruct k as [|k']; [cbn in Bs; lia |].
      apply (IH (off + 8)%N ds L gs _ st Dz Sz); try assumption; [lia | |]; unfold mem_size in *; cbn [mem_pages]; lia.
    - unfold cw1. cbn [seq step exec_basic exec_load nth_error as_t access_width option_map mkval s_locals s_mem s_globals].
      rewrite Ld. cbn [seq step exec_basic exec_load nth_error as_t access_width option_map mkval s_locals s_mem s_globals].
      rewrite Ls. cbn [seq step exec_basic exec_load nth_error as_t access_width option_map mkval s_locals s_mem s_globals].
      assert (WS : wrap I32 Sz = Sz) by (unfold wrap, modulus, width; apply Z.mod_small; lia).
      rewrite WS. replace (in_bounds m (Z.to_N Sz + (off + ds)) (N.of_nat 8)) with false; [reflexivity |].
      symmetry. unfold in_bounds. apply N.leb_gt. cbn. lia.
  Qed.

  Lemma copy_row_w_trap : forall sz ds L gs m st Dz Sz,
    nth_error L d = Some (V32 Dz) -> nth_error L s = Some (V32 Sz) ->
    0 <= Dz < 2 ^ 32 -> 0 <= Sz < 2 ^ 32 -> 0 < sz -> sz mod 8 = 0 ->
    (Z.to_N Dz + Z.to_N sz <= mem_size m)%N -> (mem_size m < Z.to_N Sz + ds + Z.to_N sz)%N ->
    seq (step M run) (copy_row_w sz d s ds) (mk_state L gs m) st = OTrap.
  Proof.
    intros sz ds L gs m st Dz Sz Ld Ls HD HS H0 H8 Bd Bs. unfold copy_row_w.
    pose proof (row_words sz ltac:(lia) H8) as Rw.
    apply copy_words_trap with (Dz := Dz) (Sz := Sz); try assumption; lia.
  Qed.
End CWT.
