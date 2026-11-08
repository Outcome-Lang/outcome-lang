(** * WasmMergeV: merging and subtracting sorted row arrays in one pass

    [f_mergev minus ts]: two arrays of records of flat fields [ts]
    ([YV (YT ts)]: (ptr, count) over contiguous rows) to the array of
    [gmerge row_cmp a b] (or [gminus row_cmp a b] when [minus]), in one
    pass: the output is allocated once for [ca + cb] rows (a trap when
    that is 2^32 bytes or more), each output row is a byte copy of an input
    row ([memory.copy]), and when one input ends what remains of the other
    is copied in one [memory.copy].

    Parameters: 0 pa, 1 ca, 2 pb, 3 cb. Locals: 4 out, 5 d (the next output
    row), 6 ea, 7 eb (the inputs' ends), 8 scratch, 9 r (the comparison,
    i64), 10 tot (the output's bytes, i64). Results: out and the number of
    rows written. *)

From Stdlib Require Import ZArith NArith List Bool String Lia.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Order Rules Expr Gir WasmSub WasmPrims GirWasm WasmBridge WasmRows WasmMerge.
From OC Require GirWasmProof.
Import ListNotations.

Local Open Scope Z_scope.

(** ** The code *)

Definition copy_row (sz : Z) (src : nat) : list instr :=
  [ILocalGet 5; ILocalGet src; IConst I32 sz; IMemCopy;
   ILocalGet 5; IConst I32 sz; IBin I32 BAdd; ILocalSet 5].

Definition adv (sz : Z) (k : nat) : list instr := [ILocalGet k; IConst I32 sz; IBin I32 BAdd; ILocalSet k].

Definition mv_body (minus : bool) (ts : list gty) : list instr :=
  let sz := Z.of_N (msize (YT ts)) in
  [ILocalGet 0; ILocalGet 6; IRel I32 REq; IBrIf 1;
   ILocalGet 2; ILocalGet 7; IRel I32 REq; IBrIf 1;
   cmpb 1 0 2 8 ts; ILocalTee 9; IConst I64 0; IRel I64 RLtS;
   IIf None (copy_row sz 0 ++ adv sz 0)
     [ILocalGet 9; IEqz I64;
      IIf None ((if minus then [] else copy_row sz 0) ++ adv sz 0 ++ adv sz 2)
               ((if minus then [] else copy_row sz 2) ++ adv sz 2)];
   IBr 0].

Definition mv_pre (sz : Z) : list instr :=
  [ILocalGet 1; IExtendU; ILocalGet 3; IExtendU; IBin I64 BAdd; IConst I64 sz; IBin I64 BMul; ILocalSet 10;
   ILocalGet 10; IConst I64 (2 ^ 32 - 1); IRel I64 RGtU; IIf None [IUnreachable] [];
   ILocalGet 10; IWrap; ICall 0; ILocalTee 4; ILocalSet 5;
   ILocalGet 0; ILocalGet 1; IConst I32 sz; IBin I32 BMul; IBin I32 BAdd; ILocalSet 6;
   ILocalGet 2; ILocalGet 3; IConst I32 sz; IBin I32 BMul; IBin I32 BAdd; ILocalSet 7].

(** The rest of [a] (for both), then the rest of [b] (merge only); one of
    them is empty. *)
Definition copy_rest (ks ke : nat) : list instr :=
  [ILocalGet 5; ILocalGet ks; ILocalGet ke; ILocalGet ks; IBin I32 BSub; IMemCopy;
   ILocalGet 5; ILocalGet ke; ILocalGet ks; IBin I32 BSub; IBin I32 BAdd; ILocalSet 5].

Definition mv_tail (minus : bool) (sz : Z) : list instr :=
  copy_rest 0 6 ++ (if minus then [] else copy_rest 2 7) ++
  [ILocalGet 4; ILocalGet 5; ILocalGet 4; IBin I32 BSub; IConst I32 sz; IBin I32 BDivU].

Definition f_mergev (minus : bool) (ts : list gty) : func :=
  mk_func [I32; I32; I32; I32] [I32; I32] [I32; I32; I32; I32; I32; I64; I64]
    (mv_pre (Z.of_N (msize (YT ts))) ++ [IBlock None [ILoop None (mv_body minus ts)]] ++
     mv_tail minus (Z.of_N (msize (YT ts)))).

(** ** Rows copied byte for byte *)

(** [v] at [dst] in [mk] is a copy of a row [v] at some [src] of [m0]
    (below [hp]). *)
Definition crow (m0 : N -> byte) (hp : N) (ts : list gty) (mk : N -> byte) (dst : N) (v : gv) : Prop :=
  exists src, rmem m0 hp (YT ts) src v /\
    forall j, (j < msize (YT ts))%N -> (src + j < hp)%N -> mk (dst + j)%N = m0 (src + j)%N.

Lemma elems_intro : forall (R : N -> gv -> Prop) sz l p,
  (forall q x, nth_error l q = Some x -> R (p + N.of_nat q * sz)%N x) -> elems R sz p l.
Proof.
  intros R sz. induction l as [|y l IH]; intros p H; cbn [elems]; [exact I |]. split.
  - specialize (H 0%nat y eq_refl). rewrite N.add_0_r in H. exact H.
  - apply IH. intros q x E. specialize (H (S q) x E).
    replace (p + sz + N.of_nat q * sz)%N with (p + N.of_nat (S q) * sz)%N by lia. exact H.
Qed.

Lemma elems_nth' : forall (R : N -> gv -> Prop) sz l p q x, elems R sz p l -> nth_error l q = Some x ->
  R (p + N.of_nat q * sz)%N x.
Proof.
  intros R sz. induction l as [|y l IH]; intros p [|q] x H E; cbn in E; try discriminate.
  - injection E as <-. destruct H as [H _]. rewrite N.add_0_r. exact H.
  - destruct H as [_ H]. specialize (IH _ q x H E).
    replace (p + N.of_nat (S q) * sz)%N with (p + sz + N.of_nat q * sz)%N by lia. exact IH.
Qed.

Lemma elems_snoc : forall (R : N -> gv -> Prop) sz l p x,
  elems R sz p l -> R (p + N.of_nat (List.length l) * sz)%N x -> elems R sz p (l ++ [x]).
Proof.
  intros R sz. induction l as [|y l IH]; intros p x H Hx; cbn [elems List.app List.length] in *.
  - rewrite N.add_0_r in Hx. split; [exact Hx | exact I].
  - destruct H as [Hy H]. split; [exact Hy |]. apply IH; [exact H |].
    replace (p + sz + N.of_nat (List.length l) * sz)%N with (p + N.of_nat (S (List.length l)) * sz)%N by lia.
    exact Hx.
Qed.

Lemma elems_app : forall (R : N -> gv -> Prop) sz l1 l2 p,
  elems R sz p l1 -> elems R sz (p + N.of_nat (List.length l1) * sz)%N l2 -> elems R sz p (l1 ++ l2).
Proof.
  intros R sz. induction l1 as [|y l IH]; intros l2 p H1 H2; cbn [elems List.app List.length] in *.
  - rewrite N.add_0_r in H2. exact H2.
  - destruct H1 as [Hy H1]. split; [exact Hy |]. apply IH; [exact H1 |].
    replace (p + sz + N.of_nat (List.length l) * sz)%N with (p + N.of_nat (S (List.length l)) * sz)%N by lia.
    exact H2.
Qed.

Section Crow.
  Variables (m0 : N -> byte) (hp : N) (ts : list gty).
  Let sz := msize (YT ts).

  Lemma crow_frame : forall mk mk' l p, elems (crow m0 hp ts mk) sz p l ->
    (forall x, (p <= x < p + N.of_nat (List.length l) * sz)%N -> mk' x = mk x) ->
    elems (crow m0 hp ts mk') sz p l.
  Proof.
    intros mk mk' l p H Hf. apply elems_intro. intros q x E.
    assert (Hq : (q < List.length l)%nat) by (apply nth_error_Some; congruence).
    destruct (elems_nth' _ _ _ _ _ _ H E) as [src [Hs Hb]].
    exists src. split; [exact Hs |]. intros j Hj Hh. rewrite Hf; [apply Hb; assumption |].
    split; [lia |]. fold sz in Hj. nia.
  Qed.

  (** [n] rows copied from [src] (below [hp]) to [dst]. *)
  Lemma copy_rows : forall mk l src dst,
    elems (rmem m0 hp (YT ts)) sz src l -> (src + N.of_nat (List.length l) * sz <= hp)%N ->
    same_below hp m0 mk ->
    elems (crow m0 hp ts (copy_bytes mk dst src (N.of_nat (List.length l) * sz))) sz dst l.
  Proof.
    intros mk l src dst H Hb Hs. apply elems_intro. intros q x E.
    assert (Hq : (q < List.length l)%nat) by (apply nth_error_Some; congruence).
    exists (src + N.of_nat q * sz)%N. split; [exact (elems_nth' _ _ _ _ _ _ H E) |].
    intros j Hj Hh. unfold copy_bytes.
    replace ((dst <=? dst + N.of_nat q * sz + j)%N && (dst + N.of_nat q * sz + j <? dst + N.of_nat (List.length l) * sz)%N)
      with true.
    - rewrite Hs by lia. f_equal. lia.
    - symmetry. apply andb_true_iff. split; [apply N.leb_le; lia | apply N.ltb_lt]. fold sz in Hj. nia.
  Qed.

  (** At the end: the copies are the rows, laid out below [lim1]. *)
  Lemma crow_final : forall mk lim1 l p, forallb flat_col ts = true ->
    elems (crow m0 hp ts mk) sz p l -> same_below hp m0 mk -> (hp <= lim1)%N ->
    (p + N.of_nat (List.length l) * sz <= lim1)%N ->
    elems (rmem mk lim1 (YT ts)) sz p l.
  Proof.
    intros mk lim1 l p Hts H Hs Hl Hend. apply elems_intro. intros q x E.
    assert (Hq : (q < List.length l)%nat) by (apply nth_error_Some; congruence).
    destruct (elems_nth' _ _ _ _ _ _ H E) as [src [Hr Hb]].
    apply (row_reloc m0 mk hp lim1 Hs Hl ts src _ x Hts Hr); [exact Hb |]. fold sz. nia.
  Qed.
End Crow.
