(** * WasmMerge: merging and subtracting sorted lists of rows ([PMergeRows], [PMinusRows])

    [f_merge minus ts]: two lists of cells of records of flat fields [ts]
    (GirWasm's layout: a cell is its next pointer, then the record at +8)
    to the list [gmerge row_cmp a b] (or [gminus row_cmp a b] when
    [minus]). Two passes, so that no cell is written after it is made:

    1. the merge itself walks both lists comparing rows ([WasmRows.cmpb])
       and appends the address of each row of the result to a buffer in
       the arena (4 bytes each, from [alloc]; consecutive allocations are
       contiguous); when one list ends, what remains of the result is a
       tail of an input (shared, as [gmerge] shares it) or nil;
    2. the cells are built from the buffer's last entry down, each new
       cell pointing to the previous one and holding a copy of its row,
       starting from that tail.

    Locals: 0 a, 1 b (the lists), 2 buf, 3 k (entries), 4 x, 5 y (row
    addresses), 6 scratch, 7 rest (the shared tail), 8 r (the comparison),
    9 acc, 10 c (the new cell). *)

From Stdlib Require Import ZArith NArith List Bool String Lia.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Order Rules Expr Gir WasmSub WasmPrims GirWasm WasmBridge WasmRows.
From OC Require GirWasmAlloc.
From OC Require GirWasmProof.
Import ListNotations.

Local Open Scope Z_scope.

(** ** Copying a row *)

Lemma galign_pos : forall t, (1 <= galign t)%N.
Proof. intros []; cbn; lia. Qed.

Lemma up_ge : forall k off, (1 <= k)%N -> (off <= up k off)%N.
Proof.
  intros k off Hk. unfold up.
  pose proof (N.div_mod (off + (k - 1)) k ltac:(lia)) as D.
  pose proof (N.mod_lt (off + (k - 1)) k ltac:(lia)) as R.
  rewrite N.mul_comm. lia.
Qed.

Definition fend (ts : list gty) (off : N) : N := fold_left (fun o x => (up (galign x) o + msize x)%N) ts off.

Lemma fend_ge : forall ts off, (off <= fend ts off)%N.
Proof.
  induction ts as [|t ts IH]; intros off; cbn [fend fold_left]; [lia |].
  fold (fend ts (up (galign t) off + msize t)%N).
  pose proof (up_ge (galign t) off (galign_pos t)). specialize (IH (up (galign t) off + msize t)%N). lia.
Qed.

Lemma msize_YT_fend : forall ts, (fend ts 0 <= msize (YT ts))%N.
Proof. intros ts. cbn [msize]. fold (fend ts 0). apply up_ge. lia. Qed.

Lemma read_bytes_shift : forall f g a b k, (forall j, (j < N.of_nat k)%N -> f (a + j)%N = g (b + j)%N) ->
  read_bytes f a k = read_bytes g b k.
Proof.
  intros f g a b k. revert a b. induction k as [|k IH]; intros a b H; cbn [read_bytes]; [reflexivity |].
  f_equal.
  - specialize (H 0%N ltac:(lia)). rewrite !N.add_0_r in H. exact H.
  - apply IH. intros j Hj. specialize (H (N.succ j) ltac:(lia)).
    replace (N.succ a + j)%N with (a + N.succ j)%N by lia.
    replace (N.succ b + j)%N with (b + N.succ j)%N by lia. exact H.
Qed.

Lemma ld_shift : forall f g a b k, (forall j, (j < N.of_nat k)%N -> f (a + j)%N = g (b + j)%N) ->
  GirWasm.ld f a k = GirWasm.ld g b k.
Proof. intros. unfold GirWasm.ld. erewrite read_bytes_shift; [reflexivity | exact H]. Qed.

Section Reloc.
  Variables (m0 m1 : N -> byte) (hp lim1 : N).
  Hypothesis Hsame : same_below hp m0 m1.
  Hypothesis Hlim : (hp <= lim1)%N.

  Lemma field_reloc : forall t src dst x, flat_col t = true ->
    rmem m0 hp t src x ->
    (forall j, (j < msize t)%N -> (src + j < hp)%N -> m1 (dst + j)%N = m0 (src + j)%N) ->
    (dst + msize t <= lim1)%N ->
    rmem m1 lim1 t dst x.
  Proof.
    intros t src dst x Ht H Hb Hd.
    destruct t; try discriminate; destruct x; cbn [rmem msize] in *; try contradiction; try exact I.
    - destruct H as [I L]. unfold inb in I. split; [unfold inb; lia |].
      rewrite <- L. apply ld_shift. intros j Hj. apply Hb; cbn in Hj; lia.
    - destruct H as [R [I L]]. unfold inb in I. split; [exact R |]. split; [unfold inb; lia |].
      rewrite <- L. apply ld_shift. intros j Hj. apply Hb; cbn in Hj; lia.
    - destruct H as [I [S L]]. unfold inb in I. unfold ldN in *.
      assert (E1 : GirWasm.ld m1 dst 4 = GirWasm.ld m0 src 4)
        by (apply ld_shift; intros j Hj; apply Hb; cbn in Hj; lia).
      assert (E2 : GirWasm.ld m1 (dst + 4) 4 = GirWasm.ld m0 (src + 4) 4).
      { apply ld_shift. intros j Hj. rewrite <- !N.add_assoc. apply Hb; cbn in Hj; lia. }
      split; [unfold inb; lia |]. rewrite E1, E2. split; [| exact L].
      eapply GirWasmProof.str_at_mono; [split; [exact Hsame | exact Hlim] | exact S].
  Qed.

  Lemma flds_reloc : forall ts off src dst l, forallb flat_col ts = true ->
    flds (rmem m0 hp) ts src off l ->
    (forall j, (off <= j < fend ts off)%N -> (src + j < hp)%N -> m1 (dst + j)%N = m0 (src + j)%N) ->
    (dst + fend ts off <= lim1)%N ->
    flds (rmem m1 lim1) ts dst off l.
  Proof.
    induction ts as [|t ts IH]; intros off src dst l Hts H Hb Hd; destruct l as [|x l]; cbn [flds] in *; auto.
    cbn [forallb] in Hts. apply andb_true_iff in Hts as [Ht Hts]. destruct H as [Hx Hl].
    cbn [fend fold_left] in Hb, Hd. fold (fend ts (up (galign t) off + msize t)%N) in Hb, Hd.
    pose proof (fend_ge ts (up (galign t) off + msize t)%N) as Fe.
    pose proof (up_ge (galign t) off (galign_pos t)) as Up.
    split.
    - apply (field_reloc t (src + up (galign t) off) (dst + up (galign t) off) x Ht Hx); [| lia].
      intros j Hj Hh. rewrite <- !N.add_assoc. apply Hb; lia.
    - apply (IH _ src dst l Hts Hl); [| exact Hd]. intros j Hj Hh. apply Hb; lia.
  Qed.

  Theorem row_reloc : forall ts src dst v, forallb flat_col ts = true ->
    rmem m0 hp (YT ts) src v ->
    (forall j, (j < msize (YT ts))%N -> (src + j < hp)%N -> m1 (dst + j)%N = m0 (src + j)%N) ->
    (dst + msize (YT ts) <= lim1)%N ->
    rmem m1 lim1 (YT ts) dst v.
  Proof.
    intros ts src dst v Hts H Hb Hd. destruct v; cbn [rmem] in H |- *; try contradiction.
    pose proof (msize_YT_fend ts).
    apply (flds_reloc ts 0 src dst l Hts H); [| lia]. intros j Hj Hh. apply Hb; lia.
  Qed.
End Reloc.

(** ** The value: [gmerge] or [gminus] *)

Definition gm (minus : bool) : list gv -> list gv -> list gv :=
  if minus then gminus row_cmp else gmerge row_cmp.

Lemma gm_nil_l : forall minus b, gm minus [] b = if minus then [] else b.
Proof. intros [] b; reflexivity. Qed.

Lemma gm_nil_r : forall minus x a, gm minus (x :: a) [] = x :: a.
Proof. intros [] x a; reflexivity. Qed.

Lemma gm_cons : forall minus x a y b, gm minus (x :: a) (y :: b) =
  match row_cmp x y with
  | Lt => x :: gm minus a (y :: b)
  | Eq => if minus then gm minus a b else x :: gm minus a b
  | Gt => if minus then gm minus (x :: a) b else y :: gm minus (x :: a) b
  end.
Proof. intros [] x a y b; cbn; destruct (row_cmp x y); reflexivity. Qed.

(** ** Steps used by both passes *)

Lemma seq1 : forall e i s st, seq e [i] s st = e i s st.
Proof. intros e i s st. cbn [seq]. destruct (e i s st); reflexivity. Qed.

Lemma step_block : forall M run bt body s st,
  step M run (IBlock bt body) s st = block_out (bt_arity bt) st (seq (step M run) body s []).
Proof. reflexivity. Qed.

Lemma arena_tl : forall t g' m t' g, arena g m t' -> tl g = g' -> t = t' ->
  g = V32 (Z.of_N t) :: g'.
Proof. intros t g' m t' g [g'' [E _]] Etl ->. subst g. cbn in Etl. subst. reflexivity. Qed.

(** The allocator, called with the arena top [t] in global 0. *)
Lemma alloc_step : forall M F L g' m t n st,
  nth_error (wm_funcs M) 0 = Some GirWasm.alloc -> F <> O ->
  arena (V32 (Z.of_N t) :: g') m t -> 0 <= n < 2 ^ 32 ->
  step M (exec F M) (ICall 0) (mk_state L (V32 (Z.of_N t) :: g') m) (V32 n :: st) = OTrap \/
  exists m', step M (exec F M) (ICall 0) (mk_state L (V32 (Z.of_N t) :: g') m) (V32 n :: st) =
    ONormal (mk_state L (V32 (Z.of_N (t + Z.to_N n)) :: g') m') (V32 (Z.of_N t) :: st) /\
    arena (V32 (Z.of_N (t + Z.to_N n)) :: g') m' (t + Z.to_N n) /\
    same_below t (mem_bytes m) (mem_bytes m').
Proof.
  intros M F L g' m t n st Hf HF Har Hn.
  pose proof (GirWasmAlloc.alloc_spec M F (mk_state L (V32 (Z.of_N t) :: g') m) n st t Hf Har Hn) as H.
  pose proof (GirWasmAlloc.alloc_fuel M F (mk_state L (V32 (Z.of_N t) :: g') m) n st Hf HF) as Hfu.
  destruct (step M (exec F M) (ICall 0) (mk_state L (V32 (Z.of_N t) :: g') m) (V32 n :: st)) as [[l' g'' m'] st'| | | |];
    try contradiction; try (left; reflexivity).
  destruct H as [Est [Hloc [Har' [Htl [Hsame Hsz]]]]]. cbn [s_locals s_globals s_mem tl] in *. subst st' l'.
  pose proof (arena_tl (t + Z.to_N n) g' m' (t + Z.to_N n) g'' Har' Htl eq_refl) as Eg. subst g''.
  right. exists m'.
  split; [reflexivity |]. split; [exact Har' |].
  intros x Hx. apply Hsame. destruct Har as [? [_ [Hle _]]]. lia.
Qed.

Lemma arena_facts : forall g m t, arena g m t -> (t <= mem_size m)%N /\ (8 <= t)%N /\ (t < 2 ^ 32)%N.
Proof. intros g m t [g' [_ [A [B [C _]]]]]. auto. Qed.

Lemma store4 : forall m a v, (a + 4 <= mem_size m)%N -> 0 <= v < 2 ^ 32 ->
  GirWasm.ld (write_bytes (mem_bytes m) a (le_bytes 4 v)) a 4 = v.
Proof.
  intros m a v Hb Hv. rewrite GirWasmProof.ld_write. apply Z.mod_small. change (8 * Z.of_nat 4) with 32. lia.
Qed.

Lemma arena_pages : forall g m m' t, arena g m t -> mem_pages m' = mem_pages m -> arena g m' t.
Proof.
  intros g m m' t [g' [E [A [B [C D]]]]] P. exists g'. unfold mem_size in *. rewrite P. auto.
Qed.

Lemma firstn_S_nth : forall {A} (l : list A) k d, (k < List.length l)%nat ->
  firstn (S k) l = firstn k l ++ [nth k l d].
Proof.
  intros A l. induction l as [|x l IH]; intros [|k] d H; cbn in *; try lia; [reflexivity |].
  rewrite (IH k d) by lia. reflexivity.
Qed.

(** ** The code *)

Section Code.
  Variables (minus : bool) (ts : list gty).

  Definition sz : Z := Z.of_N (msize (YT ts)).

  Definition push (kx : nat) : list instr :=
    [IConst I32 4] ++ [ICall 0] ++ [ILocalGet kx; IStore I32 None 0; ILocalGet 3; IConst I32 1; IBin I32 BAdd; ILocalSet 3].

  Definition adv (k : nat) : list instr := [ILocalGet k; ILoad I32 None 0; ILocalSet k].

  Definition pre1 : list instr :=
    [ILocalGet 0; IEqz I32; IIf None [if minus then IConst I32 0 else ILocalGet 1; ILocalSet 7; IBr 2] [];
     ILocalGet 1; IEqz I32; IIf None [ILocalGet 0; ILocalSet 7; IBr 2] [];
     ILocalGet 0; IConst I32 8; IBin I32 BAdd; ILocalSet 4;
     ILocalGet 1; IConst I32 8; IBin I32 BAdd; ILocalSet 5].

  Definition post1 : list instr :=
    [ILocalSet 8; ILocalGet 8; IConst I64 0; IRel I64 RLtS;
     IIf None (push 4 ++ adv 0)
       [ILocalGet 8; IEqz I64;
        IIf None ((if minus then [] else push 4) ++ adv 0 ++ adv 1)
                 ((if minus then [] else push 5) ++ adv 1)];
     IBr 0].

  Definition body1 : list instr := pre1 ++ [cmpb 1 4 5 6 ts] ++ post1.

  Definition pre2 : list instr :=
    [ILocalGet 3; IEqz I32; IBrIf 1; ILocalGet 3; IConst I32 1; IBin I32 BSub; ILocalSet 3; IConst I32 (8 + sz)].

  Definition post2 : list instr :=
    [ILocalSet 10; ILocalGet 10; ILocalGet 9; IStore I32 None 0;
     ILocalGet 10; IConst I32 8; IBin I32 BAdd;
     ILocalGet 2; ILocalGet 3; IConst I32 4; IBin I32 BMul; IBin I32 BAdd; ILoad I32 None 0;
     IConst I32 sz; IMemCopy; ILocalGet 10; ILocalSet 9; IBr 0].

  Definition body2 : list instr := pre2 ++ [ICall 0] ++ post2.

  Definition merge_body : list instr :=
    [IConst I32 0] ++ [ICall 0] ++
    [ILocalSet 2; IBlock None [ILoop None body1]; ILocalGet 7; ILocalSet 9; IBlock None [ILoop None body2]; ILocalGet 9].

  Definition f_merge : func := mk_func [I32; I32] [I32] [I32; I32; I32; I32; I32; I32; I64; I32; I32] merge_body.
End Code.

Definition mst (a b buf k x y kt rest r acc c : Z) (g : list val) (m : mem) : state :=
  mk_state [V32 a; V32 b; V32 buf; V32 k; V32 x; V32 y; V32 kt; V32 rest; V64 r; V32 acc; V32 c] g m.

Ltac gm1 := repeat (progress (
  cbn [seq step exec_basic nth_error as_t eval_rel eval_bin bool_val set_val typeof vt_eqb
       block_out bt_arity exec_load exec_store access_width option_map fst snd with_locals with_mem
       mkval s_locals s_mem s_globals Z.eqb Z.ltb Z.compare Pos.compare Pos.compare_cont
       Nat.eqb Nat.leb Datatypes.length firstn mst];
  rewrite ?Nof4, ?wrap_wrap, ?wrap1, ?wrap0;
  repeat match goal with H : wrap _ _ = _ |- _ => rewrite H end;
  repeat match goal with H : in_bounds _ _ _ = true |- _ => rewrite H end)).

(** ** Pass 2: cells from the buffer *)

Section Pass2.
  Variables (M : wmodule) (ts : list gty).
  Hypothesis Hf : nth_error (wm_funcs M) 0 = Some GirWasm.alloc.
  Hypothesis Hts : forallb flat_col ts = true.
  Variables (m0 : mem) (hp buf : N) (g' : list val) (a b x y kt rest r : Z).
  Variables (Srcs : list Z) (P : list gv).
  Hypothesis HSP : List.length Srcs = List.length P.
  Hypothesis Hsrc : forall i, (i < List.length P)%nat ->
    0 <= nth i Srcs 0 < 2 ^ 32 /\ rmem (mem_bytes m0) hp (YT ts) (Z.to_N (nth i Srcs 0)) (nth i P GU).
  Hypothesis Hbuf : (hp <= buf)%N.
  Hypothesis Hsz8 : (8 + msize (YT ts) < 2 ^ 32)%N.

  Definition inv2 (k : nat) (acc : Z) (Q : list gv) (m : mem) (t : N) : Prop :=
    (k <= List.length P)%nat /\ arena (V32 (Z.of_N t) :: g') m t /\ (buf + 4 * N.of_nat k <= t)%N /\
    (forall i, (i < k)%nat -> GirWasm.ld (mem_bytes m) (buf + 4 * N.of_nat i) 4 = nth i Srcs 0) /\
    same_below hp (mem_bytes m0) (mem_bytes m) /\
    0 <= acc < 2 ^ 32 /\ cells (rmem (mem_bytes m) t (YT ts)) (mem_bytes m) t (Z.to_N acc) Q.

  Lemma p2_loop : forall k acc Q m t c F, (k + 2 <= F)%nat -> inv2 k acc Q m t ->
    let o := step M (exec F M) (ILoop None (body2 ts)) (mst a b (Z.of_N buf) (Z.of_nat k) x y kt rest r acc c (V32 (Z.of_N t) :: g') m) [] in
    o = OTrap \/
    exists acc' c' m' t', o = OBranch 0 (mst a b (Z.of_N buf) 0 x y kt rest r acc' c' (V32 (Z.of_N t') :: g') m') [] /\
      arena (V32 (Z.of_N t') :: g') m' t' /\ (t <= t')%N /\ same_below t (mem_bytes m) (mem_bytes m') /\
      0 <= acc' < 2 ^ 32 /\ cells (rmem (mem_bytes m') t' (YT ts)) (mem_bytes m') t' (Z.to_N acc') (firstn k P ++ Q).
  Proof.
    induction k as [|k IH]; intros acc Q m t c F HF [Hk [Har [Hbt [Hb [Hs [Hacc Hc]]]]]] o; subst o.
    - (* done *)
      destruct F as [|F]; [lia |].
      cbn [step]. unfold body2. rewrite seq_app. unfold pre2. gm1.
      right. exists acc, c, m, t. split; [reflexivity |].
      split; [exact Har |]. split; [lia |]. split; [intros z _; reflexivity |]. split; [exact Hacc | exact Hc].
    - rewrite (firstn_S_nth P k GU) by lia. rewrite <- app_assoc.
      destruct (arena_facts _ _ _ Har) as [Hsz [H8 H32]].
      assert (Wk : wrap I32 (Z.of_nat (S k)) = Z.of_nat (S k)) by (apply wrap_small; lia).
      assert (Wk1 : wrap I32 (Z.of_nat (S k) - 1) = Z.of_nat k) by (rewrite wrap_small by lia; lia).
      assert (Wsz : wrap I32 (8 + sz ts) = 8 + sz ts) by (unfold sz; apply wrap_small; lia).
      destruct F as [|F]; [lia |].
      cbn [step]. unfold body2. rewrite seq_app. unfold pre2. gm1.
      replace (Z.of_nat (S k) =? 0) with false by (symmetry; apply Z.eqb_neq; lia). gm1.
      rewrite seq_app, seq1. unfold with_locals, mst. cbn [s_globals s_mem].
      destruct (alloc_step M (S F) [V32 a; V32 b; V32 (Z.of_N buf); V32 (Z.of_nat k); V32 x; V32 y; V32 kt; V32 rest; V64 r; V32 acc; V32 c]
                  g' m t (8 + sz ts) [] Hf ltac:(lia) Har ltac:(unfold sz; lia))
        as [Et | [m1 [Ea [Har1 Hs1]]]]; [rewrite Et; left; reflexivity |].
      rewrite Ea. clear Ea.
      set (t1 := (t + Z.to_N (8 + sz ts))%N) in *.
      destruct (arena_facts _ _ _ Har1) as [Hsz1 [_ H32']].
      assert (Wt : wrap I32 (Z.of_N t) = Z.of_N t) by (apply wrap_small; lia).
      assert (Wt8 : wrap I32 (Z.of_N t + 8) = Z.of_N t + 8) by (apply wrap_small; unfold t1, sz in *; lia).
      assert (Wacc : wrap I32 acc = acc) by (apply wrap_small; lia).
      assert (Wb4 : wrap I32 (Z.of_nat k * 4) = Z.of_nat k * 4) by (apply wrap_small; lia).
      assert (Wbk : wrap I32 (Z.of_N buf + Z.of_nat k * 4) = Z.of_N buf + Z.of_nat k * 4) by (apply wrap_small; lia).
      assert (Wbuf : wrap I32 (Z.of_N buf) = Z.of_N buf) by (apply wrap_small; lia).
      assert (W4 : wrap I32 4 = 4) by reflexivity.
      assert (W8 : wrap I32 8 = 8) by reflexivity.
      assert (Wk0 : wrap I32 (Z.of_nat k) = Z.of_nat k) by (apply wrap_small; lia).
      assert (Wszz : wrap I32 (sz ts) = sz ts) by (unfold sz; apply wrap_small; lia).
      assert (Ib1 : in_bounds m1 (Z.to_N (Z.of_N t) + 0) 4 = true)
        by (unfold in_bounds; apply N.leb_le; unfold t1, sz in *; lia).
      unfold post2. gm1.
      set (m2 := {| mem_bytes := write_bytes (mem_bytes m1) (Z.to_N (Z.of_N t) + 0) (le_bytes 4 acc); mem_pages := mem_pages m1 |}).
      assert (Ib2 : in_bounds m2 (Z.to_N (Z.of_N buf + Z.of_nat k * 4) + 0) 4 = true)
        by (unfold in_bounds, m2, mem_size in *; cbn [mem_pages]; apply N.leb_le; lia).
      gm1.
      (* the source row's address, from the buffer *)
      assert (Ls : le_Z (read_bytes (mem_bytes m2) (Z.to_N (Z.of_N buf + Z.of_nat k * 4) + 0) 4) = nth k Srcs 0).
      { change (le_Z (read_bytes (mem_bytes m2) (Z.to_N (Z.of_N buf + Z.of_nat k * 4) + 0) 4))
          with (GirWasm.ld (mem_bytes m2) (Z.to_N (Z.of_N buf + Z.of_nat k * 4) + 0) 4).
        replace (Z.to_N (Z.of_N buf + Z.of_nat k * 4) + 0)%N with (buf + 4 * N.of_nat k)%N by lia.
        unfold m2. cbn [mem_bytes]. rewrite GirWasmProof.ld_write_out by (cbn [Datatypes.length le_bytes]; lia).
        rewrite <- (Hb k) by lia. apply GirWasmProof.ld_ext. intros z Hz.
        apply Hs1. lia. }
      rewrite Ls.
      destruct (Hsrc k ltac:(lia)) as [Hsr Hrow].
      assert (Wsr : wrap I32 (nth k Srcs 0) = nth k Srcs 0) by (apply wrap_small; lia).
      gm1.
      destruct (in_bounds m2 (Z.to_N (Z.of_N t + 8)) (Z.to_N (sz ts)) && in_bounds m2 (Z.to_N (nth k Srcs 0)) (Z.to_N (sz ts)))
        eqn:Ic; [| left; reflexivity].
      gm1.
      set (m3 := {| mem_bytes := copy_bytes (mem_bytes m2) (Z.to_N (Z.of_N t + 8)) (Z.to_N (nth k Srcs 0)) (Z.to_N (sz ts));
                    mem_pages := mem_pages m2 |}).
      rewrite exec_S, seq1.
      assert (Hs13 : same_below t (mem_bytes m) (mem_bytes m3)).
      { intros z Hz. unfold m3, m2. cbn [mem_bytes]. unfold copy_bytes.
        destruct ((Z.to_N (Z.of_N t + 8) <=? z)%N && _)%bool eqn:C1.
        { apply andb_true_iff in C1 as [C1 _]. apply N.leb_le in C1. lia. }
        rewrite GirWasmProof.write_bytes_out by (left; lia). apply Hs1. exact Hz. }
      assert (Inv : inv2 k (Z.of_N t) (nth k P GU :: Q) m3 t1).
      { split; [lia |].
        split; [apply (arena_pages _ m1); [exact Har1 | reflexivity] |].
        split; [unfold t1, sz in *; lia |].
        split.
        { intros i Hi. rewrite <- (Hb i) by lia. apply GirWasmProof.ld_ext. intros z Hz. apply Hs13. lia. }
        split.
        { intros z Hz. rewrite Hs13 by lia. apply Hs. exact Hz. }
        split; [lia |].
        cbn [cells]. rewrite N2Z.id.
        split; [lia |]. split; [unfold inb, payload, t1, sz in *; lia |].
        split.
        - (* the copied row *)
          assert (S03 : same_below hp (mem_bytes m0) (mem_bytes m3)).
          { intros z Hz. rewrite Hs13 by lia. apply Hs. exact Hz. }
          apply (row_reloc (mem_bytes m0) (mem_bytes m3) hp t1 S03 ltac:(unfold t1 in *; lia) ts
                   (Z.to_N (nth k Srcs 0)) (t + payload)%N (nth k P GU) Hts Hrow).
          + intros j Hj Hh. unfold m3. cbn [mem_bytes]. unfold copy_bytes.
            replace ((Z.to_N (Z.of_N t + 8) <=? t + payload + j)%N && (t + payload + j <? Z.to_N (Z.of_N t + 8) + Z.to_N (sz ts))%N)%bool
              with true by (symmetry; apply andb_true_iff; unfold payload, sz in *; split; [apply N.leb_le | apply N.ltb_lt]; lia).
            replace (Z.to_N (nth k Srcs 0%Z) + (t + payload + j - Z.to_N (Z.of_N t + 8)))%N
              with (Z.to_N (nth k Srcs 0%Z) + j)%N by (unfold payload; lia).
            unfold m2. cbn [mem_bytes]. rewrite GirWasmProof.write_bytes_out by (left; lia).
            rewrite Hs1 by lia. apply Hs. exact Hh.
          + unfold payload, t1, sz. lia.
        - (* its tail *)
          assert (Lt : ldN (mem_bytes m3) t = Z.to_N acc).
          { unfold ldN. f_equal.
            transitivity (GirWasm.ld (mem_bytes m2) t 4).
            - apply GirWasmProof.ld_ext. intros z Hz. unfold m3. cbn [mem_bytes]. unfold copy_bytes.
              destruct ((Z.to_N (Z.of_N t + 8) <=? z)%N && _)%bool eqn:C1; [| reflexivity].
              apply andb_true_iff in C1 as [C1 _]. apply N.leb_le in C1. lia.
            - unfold m2. cbn [mem_bytes]. replace (Z.to_N (Z.of_N t) + 0)%N with t by lia.
              apply (store4 m1); [unfold t1, sz in *; lia | exact Hacc]. }
          rewrite Lt.
          eapply GirWasmProof.cells_mono; [| | exact Hc].
          + split; [exact Hs13 | unfold t1; lia].
          + intros z v Hz. eapply GirWasmProof.rmem_mono; [| exact Hz]. split; [exact Hs13 | unfold t1; lia]. }
      destruct (IH (Z.of_N t) (nth k P GU :: Q) m3 t1 (Z.of_N t) F ltac:(lia) Inv) as [Et | [acc' [c' [m' [t' [Eo R]]]]]].
      + left. unfold with_locals, with_mem. cbn [s_globals s_mem s_locals].
        unfold mst, body2, pre2, post2 in Et. rewrite Et. reflexivity.
      + right. exists acc', c', m', t'. unfold with_locals, with_mem. cbn [s_globals s_mem s_locals].
        unfold mst, body2, pre2, post2 in Eo. rewrite Eo. split; [reflexivity |].
        destruct R as [Har' [Ht' [Hs' [Hacc' Hc']]]].
        split; [exact Har' |]. split; [unfold t1 in *; lia |].
        split.
        * intros z Hz. rewrite Hs' by (unfold t1 in *; lia). apply Hs13. exact Hz.
        * split; [exact Hacc' | exact Hc'].
  Qed.
End Pass2.

(** ** Pass 1: the merge into a buffer of row addresses *)

Lemma push_spec : forall M F a b buf k x y kt rest r acc c g' m t kx v,
  nth_error (wm_funcs M) 0 = Some GirWasm.alloc -> F <> O ->
  nth_error [V32 a; V32 b; V32 buf; V32 k; V32 x; V32 y; V32 kt; V32 rest; V64 r; V32 acc; V32 c] kx = Some (V32 v) ->
  arena (V32 (Z.of_N t) :: g') m t -> 0 <= v < 2 ^ 32 -> 0 <= k -> k + 1 < 2 ^ 32 ->
  seq (step M (exec F M)) (push kx) (mst a b buf k x y kt rest r acc c (V32 (Z.of_N t) :: g') m) [] = OTrap \/
  exists m', seq (step M (exec F M)) (push kx) (mst a b buf k x y kt rest r acc c (V32 (Z.of_N t) :: g') m) [] =
    ONormal (mst a b buf (k + 1) x y kt rest r acc c (V32 (Z.of_N (t + 4)) :: g') m') [] /\
    arena (V32 (Z.of_N (t + 4)) :: g') m' (t + 4) /\ same_below t (mem_bytes m) (mem_bytes m') /\
    GirWasm.ld (mem_bytes m') t 4 = v.
Proof.
  intros M F a b buf k x y kt rest r acc c g' m t kx v Hf HF Hkx Har Hv Hk Hk1.
  unfold push. rewrite seq_app. cbn [seq step exec_basic mkval]. rewrite seq_app, seq1. unfold mst.
  change (wrap I32 4) with 4.
  destruct (alloc_step M F [V32 a; V32 b; V32 buf; V32 k; V32 x; V32 y; V32 kt; V32 rest; V64 r; V32 acc; V32 c] g' m t 4 [] Hf HF Har ltac:(lia)) as [Et | [m1 [Ea [Har1 Hs1]]]];
    [rewrite Et; left; reflexivity |].
  rewrite Ea. change (Z.to_N 4) with 4%N in *.
  destruct (arena_facts _ _ _ Har1) as [Hsz1 [_ H32']].
  assert (Wt : wrap I32 (Z.of_N t) = Z.of_N t) by (apply wrap_small; lia).
  assert (Wv : wrap I32 v = v) by (apply wrap_small; lia).
  assert (Wk : wrap I32 k = k) by (apply wrap_small; lia).
  assert (Wk1 : wrap I32 (k + 1) = k + 1) by (apply wrap_small; lia).
  assert (Ib : in_bounds m1 (Z.to_N (Z.of_N t) + 0) (N.of_nat 4) = true)
    by (unfold in_bounds; apply N.leb_le; lia).
  cbn [seq step exec_basic nth_error as_t eval_bin set_val typeof vt_eqb exec_store access_width option_map
       with_locals with_mem mkval s_locals s_mem s_globals].
  rewrite Hkx. cbn [seq step exec_basic nth_error as_t eval_bin set_val typeof vt_eqb exec_store access_width option_map
       with_locals with_mem mkval s_locals s_mem s_globals].
  rewrite Wv, Wt, Ib. cbn [seq step exec_basic nth_error as_t eval_bin set_val typeof vt_eqb exec_store access_width
       option_map with_locals with_mem mkval s_locals s_mem s_globals].
  gm1.
  right. eexists. split; [reflexivity |].
  split; [apply (arena_pages _ m1); [exact Har1 | unfold with_mem; cbn [s_mem mem_pages]; reflexivity] |].
  split.
  - intros z Hz. unfold with_mem; cbn [mem_bytes s_mem]. rewrite GirWasmProof.write_bytes_out by (left; lia). apply Hs1. exact Hz.
  - unfold with_mem; cbn [mem_bytes s_mem]. replace (Z.to_N (Z.of_N t) + 0)%N with t by lia. apply (store4 m1); [lia | exact Hv].
Qed.

Lemma adv0_spec : forall M F a b buf k x y kt rest r acc c g m,
  0 <= a < 2 ^ 32 -> in_bounds m (Z.to_N a) 4 = true ->
  seq (step M (exec F M)) (adv 0) (mst a b buf k x y kt rest r acc c g m) [] =
  ONormal (mst (GirWasm.ld (mem_bytes m) (Z.to_N a) 4) b buf k x y kt rest r acc c g m) [].
Proof.
  intros M F a b buf k x y kt rest r acc c g m Ha Ib.
  assert (Wa : wrap I32 a = a) by (apply wrap_small; lia).
  unfold adv. gm1. rewrite N.add_0_r, Ib. gm1. rewrite wrap_le4. reflexivity.
Qed.

Lemma adv1_spec : forall M F a b buf k x y kt rest r acc c g m,
  0 <= b < 2 ^ 32 -> in_bounds m (Z.to_N b) 4 = true ->
  seq (step M (exec F M)) (adv 1) (mst a b buf k x y kt rest r acc c g m) [] =
  ONormal (mst a (GirWasm.ld (mem_bytes m) (Z.to_N b) 4) buf k x y kt rest r acc c g m) [].
Proof.
  intros M F a b buf k x y kt rest r acc c g m Hb Ib.
  assert (Wb : wrap I32 b = b) by (apply wrap_small; lia).
  unfold adv. gm1. rewrite N.add_0_r, Ib. gm1. rewrite wrap_le4. reflexivity.
Qed.

Lemma rel_lt_c : forall c, eval_rel I64 RLtS (wrap I64 (cmp_int c)) (wrap I64 0) = match c with Lt => true | _ => false end.
Proof. intros []; reflexivity. Qed.

Lemma eqz_c : forall c, (wrap I64 (cmp_int c) =? 0) = match c with Eq => true | _ => false end.
Proof. intros []; reflexivity. Qed.

Lemma row_cmp_decs : forall xs ys u w, decs xs = Some u -> decs ys = Some w -> row_cmp (GT xs) (GT ys) = vals_cmp u w.
Proof. intros xs ys u w Du Dw. unfold row_cmp. rewrite Du, Dw. reflexivity. Qed.

Ltac gm2 := repeat (progress (
  cbn [seq step exec_basic nth_error as_t eval_bin bool_val set_val typeof vt_eqb
       block_out bt_arity exec_load exec_store access_width option_map fst snd with_locals with_mem
       mkval s_locals s_mem s_globals Z.eqb Z.ltb Z.compare Pos.compare Pos.compare_cont
       Nat.eqb Nat.leb Datatypes.length firstn mst upd List.app];
  rewrite ?Nof4, ?wrap_wrap, ?wrap1, ?wrap0, ?rel_lt_c, ?eqz_c;
  repeat match goal with H : wrap _ _ = _ |- _ => rewrite H end;
  repeat match goal with H : in_bounds _ _ _ = true |- _ => rewrite H end)).

Section Pass1.
  Variables (M : wmodule) (ts : list gty) (minus : bool).
  Hypothesis Hf : nth_error (wm_funcs M) 0 = Some GirWasm.alloc.
  Hypothesis Hstr : nth_error (wm_funcs M) 1 = Some f_strcmp.
  Hypothesis Hts : forallb flat_col ts = true.
  Variables (m0 : mem) (hp buf : N) (g' : list val) (acc c : Z).
  Hypothesis Hbuf : (hp <= buf)%N.

  Definition buf_ok (Srcs : list Z) (P : list gv) (m : mem) (t : N) : Prop :=
    arena (V32 (Z.of_N t) :: g') m t /\ t = (buf + 4 * N.of_nat (List.length Srcs))%N /\
    List.length Srcs = List.length P /\
    (forall i, (i < List.length Srcs)%nat -> GirWasm.ld (mem_bytes m) (buf + 4 * N.of_nat i) 4 = nth i Srcs 0) /\
    (forall i, (i < List.length P)%nat ->
       0 <= nth i Srcs 0 < 2 ^ 32 /\ rmem (mem_bytes m0) hp (YT ts) (Z.to_N (nth i Srcs 0)) (nth i P GU)) /\
    same_below hp (mem_bytes m0) (mem_bytes m).

  Definition inv1 (A B : list gv) (pa pb : Z) (Srcs : list Z) (P : list gv) (m : mem) (t : N) : Prop :=
    0 <= pa < 2 ^ 32 /\ 0 <= pb < 2 ^ 32 /\
    cells (rmem (mem_bytes m0) hp (YT ts)) (mem_bytes m0) hp (Z.to_N pa) A /\
    cells (rmem (mem_bytes m0) hp (YT ts)) (mem_bytes m0) hp (Z.to_N pb) B /\
    buf_ok Srcs P m t.

  Definition exit_ok (A B : list gv) (Srcs : list Z) (P : list gv) (o : outcome) : Prop :=
    exists rest' R x y kt r m t pa pb,
      o = OBranch 1 (mst pa pb (Z.of_N buf) (Z.of_nat (List.length Srcs)) x y kt rest' r acc c (V32 (Z.of_N t) :: g') m) [] /\
      buf_ok Srcs P m t /\ R = gm minus A B /\ 0 <= rest' < 2 ^ 32 /\
      cells (rmem (mem_bytes m0) hp (YT ts)) (mem_bytes m0) hp (Z.to_N rest') R.

  Lemma cells_nil : forall R m lim p, cells R m lim (Z.to_N p) [] -> 0 <= p -> p = 0.
  Proof. intros R m lim p H Hp. cbn [cells] in H. lia. Qed.

  (** A list ended: the rest of the result is a tail of an input, or nil. *)
  Lemma exit_spec : forall F A B pa pb Srcs P m t x y kt rest r, inv1 A B pa pb Srcs P m t -> (A = [] \/ B = []) ->
    exit_ok A B Srcs P (seq (step M (exec F M)) (body1 minus ts)
      (mst pa pb (Z.of_N buf) (Z.of_nat (List.length Srcs)) x y kt rest r acc c (V32 (Z.of_N t) :: g') m) []).
  Proof.
    intros F A B pa pb Srcs P m t x y kt rest r [Pa [Pb [Ca [Cb Hb]]]] HAB.
    unfold exit_ok, body1. rewrite seq_app. unfold pre1.
    destruct A as [|xa A'].
    - pose proof (cells_nil _ _ _ _ Ca ltac:(lia)) as ->.
      destruct minus; gm2.
      + exists 0, [], x, y, kt, r, m, t, 0, pb.
        split; [reflexivity |]. split; [exact Hb |]. split; [reflexivity |].
        split; [lia |]. reflexivity.
      + assert (Wb : wrap I32 pb = pb) by (apply wrap_small; lia). gm2.
        exists pb, B, x, y, kt, r, m, t, 0, pb.
        split; [reflexivity |]. split; [exact Hb |]. split; [reflexivity |].
        split; [lia |]. exact Cb.
    - destruct HAB as [HA | ->]; [discriminate |].
      pose proof (cells_nil _ _ _ _ Cb ltac:(lia)) as ->.
      assert (Wa : wrap I32 pa = pa) by (apply wrap_small; lia).
      destruct Ca as [Na Ca'].
      assert (E0 : (pa =? 0) = false) by (apply Z.eqb_neq; lia).
      gm2. rewrite E0. gm2.
      exists pa, (xa :: A'), x, y, kt, r, m, t, pa, 0.
      split; [reflexivity |]. split; [exact Hb |]. split; [rewrite gm_nil_r; reflexivity |].
      split; [lia |]. split; [exact Na | exact Ca'].
  Qed.
End Pass1.
