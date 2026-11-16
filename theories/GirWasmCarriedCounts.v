(** * The carried step's low-water prologue

    The fourth word is bookkeeping, distinct from the three words read
    by [hdr]. The frame below states exactly which bytes it changes; a
    table's row representation must avoid those bytes to survive it. *)

From Stdlib Require Import ZArith NArith List Bool Lia.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Gir WasmSub GirWasm GirWasmAlloc GirWasmProof GirWasmFrag
  GirWasmMem GirWasmSim GirWasmLoop GirWasmLoopSim GirWasmArith GirWasmCarried GirWasmCarriedHdr.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 20.

Definition mark_count (j : nat) (m : N -> byte) : N -> byte :=
  write_bytes m (tab_hdr j + 12) (le_bytes 4 (ld m (tab_hdr j + 4) 4)).

Fixpoint mark_counts (j n : nat) (m : N -> byte) : N -> byte :=
  match n with
  | O => m
  | S n' => mark_counts (S j) n' (mark_count j m)
  end.

Lemma mark_count_out : forall j m x,
  (x < tab_hdr j + 12 \/ tab_hdr j + 16 <= x)%N -> mark_count j m x = m x.
Proof.
  intros j m x H. unfold mark_count. apply write4_out. lia.
Qed.

Lemma mark_count_lowwater : forall j m,
  ld (mark_count j m) (tab_hdr j + 12) 4 = ld m (tab_hdr j + 4) 4.
Proof.
  intros j m. unfold mark_count. apply ld_write4. apply ld4_range.
Qed.

(** All ordinary header fields, including those of other tables, survive. *)
Lemma mark_count_header : forall j i m x,
  (tab_hdr i <= x < tab_hdr i + 12)%N -> mark_count j m x = m x.
Proof.
  intros j i m x H. apply mark_count_out. unfold tab_hdr, tab_base in *. lia.
Qed.

Lemma mark_counts_out : forall n j m x,
  (x < tab_hdr j + 12 \/ tab_hdr (j + n) <= x)%N -> mark_counts j n m x = m x.
Proof.
  induction n as [|n IH]; intros j m x H; [reflexivity |].
  cbn [mark_counts]. rewrite IH.
  - apply mark_count_out. unfold tab_hdr, tab_base in *. lia.
  - unfold tab_hdr, tab_base in *. lia.
Qed.

Lemma mark_counts_header : forall n j i m x,
  (tab_hdr i <= x < tab_hdr i + 12)%N -> mark_counts j n m x = m x.
Proof.
  induction n as [|n IH]; intros j i m x H; [reflexivity |].
  cbn [mark_counts]. rewrite (IH (S j) i _ x H). apply mark_count_header with (i := i). exact H.
Qed.

Lemma mark_counts_lowwater : forall n j m i, (i < n)%nat ->
  ld (mark_counts j n m) (tab_hdr (j + i) + 12) 4 = ld m (tab_hdr (j + i) + 4) 4.
Proof.
  induction n as [|n IH]; intros j m i Hi; [lia |]. cbn [mark_counts].
  destruct i as [|i].
  - rewrite Nat.add_0_r. transitivity (ld (mark_count j m) (tab_hdr j + 12) 4).
    + apply ld_ext. intros x Hx. apply mark_counts_out. left. rewrite tab_hdr_S. lia.
    + apply mark_count_lowwater.
  - replace (j + S i)%nat with (S j + i)%nat by lia. rewrite IH by lia.
    apply ld_ext. intros x Hx. apply mark_count_header with (i := (S j + i)%nat). lia.
Qed.

Definition count_state (j k : nat) (s : state) : state :=
  with_mem (setl s k (V32 (ld (mem_bytes (s_mem s)) (tab_hdr j + 4) 4)))
    (mk_mem (mark_count j (mem_bytes (s_mem s))) (mem_pages (s_mem s))).

Fixpoint counts_state (j : nat) (ks : list nat) (s : state) : state :=
  match ks with
  | [] => s
  | k :: rest => counts_state (S j) rest (count_state j k s)
  end.

Lemma counts_state_mem : forall ks j s,
  mem_bytes (s_mem (counts_state j ks s)) = mark_counts j (List.length ks) (mem_bytes (s_mem s)).
Proof.
  induction ks as [|k ks IH]; intros j s; [reflexivity |].
  cbn [counts_state length mark_counts]. rewrite IH. reflexivity.
Qed.

Lemma counts_state_globals : forall ks j s, s_globals (counts_state j ks s) = s_globals s.
Proof.
  induction ks as [|k ks IH]; intros j s; [reflexivity |].
  cbn [counts_state]. rewrite IH. unfold count_state, with_mem. cbn [s_globals]. apply setl_globals.
Qed.

Lemma counts_state_pages : forall ks j s,
  mem_pages (s_mem (counts_state j ks s)) = mem_pages (s_mem s).
Proof.
  induction ks as [|k ks IH]; intros j s; [reflexivity |].
  cbn [counts_state]. rewrite IH. reflexivity.
Qed.

Lemma count_state_typed : forall j k s ks,
  (exists z, lv s k (V32 z)) ->
  (forall i, In i ks -> exists z, lv s i (V32 z)) ->
  forall i, In i ks -> exists z, lv (count_state j k s) i (V32 z).
Proof.
  intros j k s ks [z K] H i Hi. destruct (Nat.eq_dec i k) as [->|Ne].
  - exists (ld (mem_bytes (s_mem s)) (tab_hdr j + 4) 4).
    unfold count_state, lv, with_mem. cbn [s_locals]. eapply lv_setl_same. exact K.
  - destruct (H i Hi) as [v V]. exists v. unfold count_state, lv, with_mem. cbn [s_locals].
    eapply lv_setl_other; [exact K | exact Ne | exact V].
Qed.

(** An exact operational specification, hence usable with any later
    epilogue postcondition. No table representation is silently assumed
    to survive the low-water stores. *)
Lemma counts_pro_wp : forall ks j M run rest s st P,
  (tab_hdr (j + List.length ks) <= mem_size (s_mem s))%N ->
  (tab_hdr (j + List.length ks) < 2 ^ 32)%N ->
  (forall k, In k ks -> exists z, lv s k (V32 z)) ->
  wp M run rest (counts_state j ks s) st P ->
  wp M run (counts_pro j ks ++ rest) s st P.
Proof.
  induction ks as [|k ks IH]; intros j M run rest s st P Hb H32 Hks W; [exact W |].
  destruct (Hks k (or_introl eq_refl)) as [z K].
  assert (Hj : (tab_hdr j + 16 <= mem_size (s_mem s))%N).
  { unfold tab_hdr, tab_base in *. cbn [length] in Hb. lia. }
  assert (Rj : 0 <= Z.of_N (tab_hdr j) < 2 ^ 32).
  { unfold tab_hdr, tab_base in *. cbn [length] in H32. lia. }
  cbn [counts_pro app].
  apply wp_cons. cbn [step exec_basic mkval]. rewrite (wrap_small I32) by (rewrite modulus32; exact Rj).
  apply wp_load32; [exact Rj | rewrite N2Z.id; lia |]. rewrite N2Z.id.
  apply (wp_lset' M run k _ s st P (V32 (ld (mem_bytes (s_mem s)) (tab_hdr j + 4) 4)) (V32 z) K eq_refl).
  apply wp_cons. cbn [step exec_basic mkval]. rewrite (wrap_small I32) by (rewrite modulus32; exact Rj).
  apply wp_lget with (w := V32 (ld (mem_bytes (s_mem s)) (tab_hdr j + 4) 4)).
  - eapply lv_setl_same. exact K.
  - apply wp_store32; [exact Rj | rewrite N2Z.id, setl_mem; lia |].
    rewrite N2Z.id, wrap32_ld, setl_mem.
    change (wp M run (counts_pro (S j) ks ++ rest) (count_state j k s) st P).
    apply IH.
    + unfold count_state, mem_size, with_mem. cbn [s_mem mem_pages].
      replace (S j + List.length ks)%nat with (j + List.length (k :: ks))%nat by (cbn; lia). exact Hb.
    + replace (S j + List.length ks)%nat with (j + List.length (k :: ks))%nat by (cbn; lia). exact H32.
    + apply count_state_typed; [exists z; exact K |]. intros i Hi. apply Hks. right. exact Hi.
    + exact W.
Qed.

Timeout 300 Print Assumptions mark_counts_header.
Timeout 300 Print Assumptions mark_counts_lowwater.
Timeout 300 Print Assumptions counts_pro_wp.

(** The old [ctab] bound alone permits a row to overlap a fourth word.
    This is why the step proof also needs a layout invariant. Here the
    integer row occupies bytes 20..27, and table 0's low-water word is at
    20. The prologue changes the represented integer from 7 to 1. *)
Definition overlapping_row : N -> byte :=
  write_bytes
    (write_bytes
      (write_bytes
        (write_bytes (fun _ => x00) 8 (WasmSub.le_bytes 4 20))
        12 (WasmSub.le_bytes 4 1))
      16 (WasmSub.le_bytes 4 1))
    20 (WasmSub.le_bytes 8 7).

Example counts_need_layout :
  ctab overlapping_row 40 0 [TInt] [GT [GI 7]] /\
  ~ ctab (mark_count 0 overlapping_row) 40 0 [TInt] [GT [GI 7]].
Proof. vm_compute. intuition discriminate. Qed.

Timeout 300 Print Assumptions counts_need_layout.

Lemma cinv_counts_need_layout : forall M, wm_data M = [] ->
  cinv M [[TInt]] [[GT [GI 7]]] [V32 40; V32 40] (mk_mem overlapping_row 1) /\
  ~ cinv M [[TInt]] [[GT [GI 7]]] [V32 40; V32 40] (mk_mem (mark_count 0 overlapping_row) 1).
Proof.
  intros M Ed. split.
  - exists 40%N, 40%N, []. split; [reflexivity |].
    split.
    { exists [V32 40]. vm_compute. intuition discriminate. }
    split; [vm_compute; intuition discriminate |]. split.
    { rewrite Ed. constructor. }
    split; [reflexivity |]. intros [|j] tys rows Et Er; [| destruct j; discriminate].
    injection Et as <-. injection Er as <-. exact (proj1 counts_need_layout).
  - intros (hp & g1 & tail & Eg & _ & _ & _ & _ & Htabs).
    injection Eg as Ehp Eg1 Etail.
    assert (E1 : g1 = 40%N) by lia. subst g1.
    exact (proj2 counts_need_layout (Htabs 0%nat [TInt] [GT [GI 7]] eq_refl eq_refl)).
Qed.

Timeout 300 Print Assumptions cinv_counts_need_layout.
Timeout 300 Print Assumptions mark_count_out.
Timeout 300 Print Assumptions mark_count_lowwater.
Timeout 300 Print Assumptions mark_count_header.
Timeout 300 Print Assumptions mark_counts_out.
Timeout 300 Print Assumptions counts_state_mem.
Timeout 300 Print Assumptions counts_state_globals.
Timeout 300 Print Assumptions counts_state_pages.
Timeout 300 Print Assumptions count_state_typed.

(** The saved local is the count in the original memory. Distinctness
    matters: a repeated local would retain the last table's count. *)
Lemma counts_state_local_other : forall ks j s x,
  (forall k, In k ks -> exists z, lv s k (V32 z)) ->
  ~ In x ks -> nth_error (s_locals (counts_state j ks s)) x = nth_error (s_locals s) x.
Proof.
  induction ks as [|k ks IH]; intros j s x Hks H; [reflexivity |].
  destruct (Hks k (or_introl eq_refl)) as [z K].
  cbn [counts_state]. rewrite IH.
  2: { apply count_state_typed; [exists z; exact K |]. intros i Hi. apply Hks. right. exact Hi. }
  2: { intro Hi. apply H. right. exact Hi. }
  unfold count_state, with_mem, setl. cbn [s_locals with_locals].
  apply nth_error_lset1_other; [apply nth_error_Some; unfold lv in K; congruence |].
  intro Ek. apply H. left. symmetry. exact Ek.
Qed.

Lemma counts_state_local : forall ks j s i k,
  NoDup ks -> (forall x, In x ks -> exists z, lv s x (V32 z)) ->
  nth_error ks i = Some k ->
  lv (counts_state j ks s) k (V32 (ld (mem_bytes (s_mem s)) (tab_hdr (j + i) + 4) 4)).
Proof.
  induction ks as [|x ks IH]; intros j s i k Nd Hks E; [destruct i; discriminate |].
  inversion Nd as [|x' ks' Nx Nr]; subst x' ks'.
  destruct (Hks x (or_introl eq_refl)) as [z K].
  assert (Ht : forall k, In k ks -> exists z, lv (count_state j x s) k (V32 z)).
  { apply count_state_typed; [exists z; exact K |]. intros q Hq. apply Hks. right. exact Hq. }
  destruct i as [|i].
  - injection E as <-. cbn [counts_state]. unfold lv.
    rewrite counts_state_local_other by assumption. rewrite Nat.add_0_r.
    unfold count_state, with_mem. cbn [s_locals]. eapply lv_setl_same. exact K.
  - cbn [counts_state]. specialize (IH (S j) (count_state j x s) i k Nr Ht E).
    unfold count_state, with_mem in IH. cbn [s_mem mem_bytes] in IH.
    replace (j + S i)%nat with (S j + i)%nat by lia.
    replace (ld (mark_count j (mem_bytes (s_mem s))) (tab_hdr (S j + i) + 4) 4)
      with (ld (mem_bytes (s_mem s)) (tab_hdr (S j + i) + 4) 4) in IH.
    + exact IH.
    + symmetry. apply ld_ext. intros q Hq. apply mark_count_header with (i := (S j + i)%nat). lia.
Qed.

Timeout 300 Print Assumptions counts_state_local_other.
Timeout 300 Print Assumptions counts_state_local.
