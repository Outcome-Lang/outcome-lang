(** * WasmPrimMergeL: merging a row vector with a row list, proved

    The generator's carried step merges each state relation's carried
    table with the rows of the tick's input facts of that relation
    ([GirGen.genh]'s [encs]: [PMergeRows ts [PToList [XGlob c]; enc_rows i
    ts]]): a vector ([YV (YT ts)], the table read as an array) with a list
    ([YL (YT ts)], [enc_rows] is a fold to cells). [f_mergevl minus ts]
    (and [f_mergelv] for the arguments the other way round) is
    [gmerge row_cmp] (or [gminus] when [minus]) of the two, as a fresh
    vector:

    1. [l2a]: the list's rows copied into a fresh array X, in order (the
       count and copy passes of [WasmSortV.f_sortv] with a constant
       comparison, as [WasmArrList.f_arr_list]: [WasmSortCall.ph1_loop],
       [WasmSortCall.pha1_run], [WasmRowOrigin.RowOrigin.ph2_loop]);
    2. [mg]: [WasmMergeV]'s allocation and its merge pass on the two
       arrays ([WasmRowOrigin.RowOrigin.mergeg]: the merge step and tails
       on rows that are byte copies of rows of the call's memory, with any
       locals after the merge's own).

    Locals: the sort kernel's 16 ([WasmSortV.SL]); the vector's (ptr,
    count) are kept in locals 11 and 12 while the list is copied. The run
    lemmas carry a predicate [origin] of the source rows, so one proof
    gives the representation ([inst_ok]: [origin] = the rows' [rmem]) and
    the footprint ([inst_okF]: [origin] = [GirWasmFoot.rY]).

    This file depends on Stdlib, the language's theories, [WasmSub],
    [GirWasm] and the proved merge/sort/copy kernels. *)

From Stdlib Require Import ZArith NArith List Bool String Lia.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Order Rules Expr Gir GirFacts WasmSub WasmPrims GirWasm GirWasmProof GirWasmFoot
  GirWasmFootCons GirWasmLibFoot WasmBridge WasmRows WasmMerge WasmMergeV WasmSortV WasmSortCall WasmCopy
  WasmRowOrigin WasmRowFoot WasmArrList.
Import ListNotations.

Local Open Scope Z_scope.

(** ** The code *)

(** The list at local 0 to the array X (local 4) of its count (local 3)
    rows; locals 0, 1, 2, 5, 8, 10, 13, 14 are scratch. *)
Definition l2a (sz : Z) : list instr :=
  [ILocalGet 0; ILocalSet 1; ILocalGet 0; ILocalSet 14; ph1blk (IConst I64 (-1))] ++ ph_alloc sz ++
  [ILocalGet 1; ILocalSet 14; ph2blk sz].

(** The merge of (pa, ca) at locals 0, 1 and (pb, cb) at 2, 3: one
    allocation for both, the merge step, the tails; (out, count) on the
    stack. *)
Definition mg (minus : bool) (ts : list gty) : list instr :=
  mv_pre (Z.of_N (msize (YT ts))) ++
  IBlock None [ILoop None (mvg (Z.of_N (msize (YT ts))) (cmpb 1 0 2 8 ts) minus)] :: mtail minus ++
  [ILocalGet 4; ILocalGet 5; ILocalGet 4; IBin I32 BSub; IConst I32 (Z.of_N (msize (YT ts))); IBin I32 BDivU].

Definition ml_locals : list vt := [I32; I32; I32; I32; I32; I32; I64; I64; I32; I32; I32; I32; I32].

(** Parameters: 0 pa, 1 ca (the vector), 2 the list. *)
Definition f_mergevl (minus : bool) (ts : list gty) : func :=
  mk_func [I32; I32; I32] [I32; I32] ml_locals
    ([ILocalGet 0; ILocalSet 11; ILocalGet 1; ILocalSet 12; ILocalGet 2; ILocalSet 0] ++
     l2a (Z.of_N (msize (YT ts))) ++
     [ILocalGet 11; ILocalSet 0; ILocalGet 12; ILocalSet 1; ILocalGet 4; ILocalSet 2] ++ mg minus ts).

(** Parameters: 0 the list, 1 pb, 2 cb (the vector). *)
Definition f_mergelv (minus : bool) (ts : list gty) : func :=
  mk_func [I32; I32; I32] [I32; I32] ml_locals
    ([ILocalGet 1; ILocalSet 11; ILocalGet 2; ILocalSet 12] ++
     l2a (Z.of_N (msize (YT ts))) ++
     [ILocalGet 4; ILocalSet 0; ILocalGet 3; ILocalSet 1; ILocalGet 11; ILocalSet 2; ILocalGet 12; ILocalSet 3] ++
     mg minus ts).

(** The instances' gate: rows of flat columns, nonempty, below 2^31 bytes. *)
Definition ml_ready (a b : list gty) : bool :=
  gty_eqb (YT a) (YT b) && forallb flat_col a && (0 <? msize (YT a))%N && (msize (YT a) <? 2 ^ 31)%N.

Lemma ml_ready_spec : forall a b, ml_ready a b = true ->
  b = a /\ forallb flat_col a = true /\ (0 < msize (YT a))%N /\ (msize (YT a) < 2 ^ 31)%N.
Proof.
  intros a b H. unfold ml_ready in H. repeat rewrite andb_true_iff in H.
  destruct H as [[[E F] P] B]. apply GirWasmProof.gty_eqb_eq in E. injection E as <-.
  apply N.ltb_lt in P, B. auto.
Qed.

(** ** Facts *)

Lemma gm_gmc : forall minus a b, gm minus a b = gmc row_cmp minus a b.
Proof. intros [] a b; reflexivity. Qed.

Lemma ml_sem : forall minus n a b, prim_sem (mv_prim minus n) [GL a; GL b] = Some (GL (gm minus a b)).
Proof. intros [] n a b; reflexivity. Qed.

Lemma gm_length : forall minus a b, (List.length (gm minus a b) <= List.length a + List.length b)%nat.
Proof.
  intros minus.
  assert (H : forall n a b, (List.length a + List.length b <= n)%nat ->
            (List.length (gm minus a b) <= List.length a + List.length b)%nat).
  { induction n as [|n IH]; intros a b Hn.
    - destruct a as [|x a]; [| cbn [List.length] in Hn; lia].
      rewrite gm_nil_l. destruct minus; cbn [List.length]; lia.
    - destruct a as [|x a]; [rewrite gm_nil_l; destruct minus; cbn [List.length]; lia |].
      destruct b as [|y b]; [rewrite gm_nil_r; cbn [List.length]; lia |].
      rewrite gm_cons. cbn [List.length] in *.
      destruct (row_cmp x y); destruct minus; cbn [List.length];
        first [ specialize (IH a b ltac:(lia)); lia
              | specialize (IH a (y :: b) ltac:(cbn [List.length]; lia)); cbn [List.length] in IH; lia
              | specialize (IH (x :: a) b ltac:(cbn [List.length]; lia)); cbn [List.length] in IH; lia ]. }
  intros a b. apply (H (List.length a + List.length b)%nat). lia.
Qed.

Section Good.
  Context {origin : N -> gv -> Prop}.

  Lemma elems_good_self : forall te m0 hp0 p l,
    elems (rmem m0 hp0 te) (msize te) p l -> elems origin (msize te) p l ->
    elems (RowOrigin.good (origin := origin) te m0 hp0 m0) (msize te) p l.
  Proof.
    intros te m0 hp0 p l. revert p. induction l as [|v l IH]; intros p H O; [exact I |].
    destruct H as [H Hr]. destruct O as [O Or].
    split; [exact (RowOrigin.good_self te m0 hp0 p v H O) | exact (IH _ Hr Or)].
  Qed.
End Good.

(** ** The list to an array *)

Section L2A.
  Context {origin : N -> gv -> Prop}.
  Variables (M : wmodule) (te : gty).
  Let szN := msize te.
  Let sz := Z.of_N szN.
  Hypothesis Hsz : (0 < szN)%N.
  Hypothesis Hszb : (szN < 2 ^ 31)%N.
  Hypothesis Hm8 : (szN mod 8 = 0)%N.
  Hypothesis H0 : nth_error (wm_funcs M) 0 = Some GirWasm.alloc.

  Lemma l2a_run : forall F g' m hp c0 l p pb X d ea eb kt r tot Y eX sg c,
    arena (V32 (Z.of_N hp) :: g') m hp -> (Z.of_N c0 < 2 ^ 32) ->
    cells (rmem (mem_bytes m) hp te) (mem_bytes m) hp c0 l ->
    cells origin (mem_bytes m) hp c0 l ->
    (List.length l + N.to_nat hp + 2 < F)%nat ->
    seq (step M (exec F M)) (l2a sz)
      (mk_state (SL (Z.of_N c0) p pb 0 X d ea eb kt r tot Y eX sg c 0) (V32 (Z.of_N hp) :: g') m) [] = OTrap \/
    exists m' hp' pa1 pb1 kt1 prev1,
      seq (step M (exec F M)) (l2a sz)
        (mk_state (SL (Z.of_N c0) p pb 0 X d ea eb kt r tot Y eX sg c 0) (V32 (Z.of_N hp) :: g') m) [] =
      ONormal (mk_state (SL pa1 (Z.of_N c0) pb1 (Z.of_nat (List.length l)) (Z.of_N hp)
                 (Z.of_N hp + Z.of_nat (List.length l) * sz) ea eb kt1 r (Z.of_nat (List.length l) * sz * 1)
                 Y eX prev1 0 0) (V32 (Z.of_N hp') :: g') m') [] /\
      arena (V32 (Z.of_N hp') :: g') m' hp' /\
      (hp + N.of_nat (List.length l) * szN <= hp')%N /\
      same_below hp (mem_bytes m) (mem_bytes m') /\
      elems (RowOrigin.good (origin := origin) te (mem_bytes m) hp (mem_bytes m')) szN hp l /\
      Z.of_nat (List.length l) < 2 ^ 32.
  Proof.
    intros F g' m hp c0 l p pb X d ea eb kt r tot Y eX sg c Har Hc32 Hc Ho HF.
    pose proof (arena_facts _ _ _ Har) as [Hle [H8 H32]].
    assert (Wc0 : wrap I32 (Z.of_N c0) = Z.of_N c0) by (apply wrap_small; lia).
    unfold l2a, SL. gq.
    unfold ph1blk. rewrite step_block, seq1.
    destruct (ph1_loop M te (IConst I64 (-1)) (fun _ _ => Lt) (arr_count_cmp M te) m hp (V32 (Z.of_N hp) :: g') Hle H32
                l F (Z.of_N c0) (Z.of_N c0) pb 0 X d ea eb kt r tot Y eX sg c0 false None
                Hc eq_refl ltac:(lia) ltac:(lia))
      as [E1 | [pa1 [pb1 [kt1 [prev1 [n1 [ub1 [E1 [En1 [Hn1 Eu1]]]]]]]]]];
      unfold SL in E1; change (if false then 1 else 0) with 0 in E1; rewrite E1;
      [left; reflexivity |].
    cbn [block_out bt_arity Nat.leb Datatypes.length firstn List.app seq].
    rewrite arr_uns in Eu1. cbn in Eu1. subst ub1.
    rewrite ph_alloc_split, <- app_assoc. cbn [List.app]. rewrite seq_app.
    assert (Hn1' : n1 = Z.of_nat (List.length l)) by lia. clear En1.
    remember (n1 * sz * 1) as t eqn:Etd.
    assert (Ht0 : 0 <= t) by (rewrite Etd; unfold sz; nia).
    pose proof (pha1_run M F (V32 (Z.of_N hp) :: g') m sz pa1 (Z.of_N c0) pb1 n1 X d ea eb kt1 r tot Y eX prev1 0 false t
                  ltac:(lia) ltac:(unfold sz; lia) Etd) as A1.
    unfold SL in A1. rewrite A1.
    destruct (2 ^ 32 - 1 <? t) eqn:Et; [left; reflexivity |].
    apply Z.ltb_ge in Et.
    cbn [seq].
    destruct (alloc_step M F [V32 pa1; V32 (Z.of_N c0); V32 pb1; V32 n1; V32 X; V32 d; V32 ea; V32 eb; V32 kt1; V64 r; V64 t;
                V32 Y; V32 eX; V32 prev1; V32 0; V32 0] g' m hp t [] H0 ltac:(lia) Har ltac:(lia))
      as [Ea | [m' [Ea [Har' Sb']]]]; [rewrite Ea; left; reflexivity |].
    rewrite Ea.
    pose proof (arena_facts _ _ _ Har') as [Hle' [_ H32']].
    set (T := (hp + Z.to_N t)%N) in *.
    assert (Whp : wrap I32 (Z.of_N hp) = Z.of_N hp) by (apply wrap_small; lia).
    gq.
    unfold ph2blk. rewrite step_block, seq1.
    assert (HT : (T <= mem_pages m' * page_size)%N) by exact Hle'.
    assert (HnT : Z.of_N hp + Z.of_nat (List.length l) * sz <= Z.of_N T)
      by (unfold T; rewrite Etd, <- Hn1'; unfold sz in *; nia).
    destruct (RowOrigin.ph2_loop M te Hsz Hszb Hm8 (mem_bytes m) hp (V32 (Z.of_N T) :: g') (mem_pages m') T HT H32'
                ltac:(unfold T; lia)
                l F m' [] (Z.of_N hp) c0 (Z.of_N hp) pa1 (Z.of_N c0) pb1 n1 ea eb kt1 r t Y eX prev1
                0 Hc Ho I Sb' eq_refl ltac:(lia) ltac:(cbn [List.length Z.of_nat]; lia)
                ltac:(cbn [List.app]; exact HnT) ltac:(lia))
      as [E2 | [mk2 [d2 [E2 [Ed2 [He2 [Sb2 Pg2]]]]]]];
      unfold SL in E2; change (Z.of_N (msize te)) with sz in E2; rewrite E2; [left; reflexivity |].
    cbn [List.app] in Ed2, He2.
    cbn [block_out bt_arity Nat.leb Datatypes.length firstn List.app seq].
    subst n1 d2.
    right. exists mk2, T, pa1, pb1, kt1, prev1. split; [rewrite Etd; reflexivity |].
    split; [apply (arena_pages _ m'); [exact Har' | exact Pg2] |].
    split; [unfold T; rewrite Etd; unfold sz in *; nia |].
    split; [exact Sb2 |].
    split; [rewrite N2Z.id in He2; exact He2 | lia].
  Qed.
End L2A.

(** ** The merge *)

Section MG.
  Context {origin : N -> gv -> Prop}.
  Variables (M : wmodule) (ts : list gty) (minus : bool).
  Hypothesis Hstr : nth_error (wm_funcs M) 1 = Some f_strcmp.
  Hypothesis H0 : nth_error (wm_funcs M) 0 = Some GirWasm.alloc.
  Hypothesis Hts : forallb flat_col ts = true.
  Let szN := msize (YT ts).
  Let sz := Z.of_N szN.
  Hypothesis Hsz : (0 < szN)%N.
  Hypothesis Hszb : (szN < 2 ^ 31)%N.

  Local Notation G := (RowOrigin.good (origin := origin) (YT ts)).

  Lemma mg_run : forall F g' mk hp m0 hp0 pa a pb b v4 v5 v6 v7 kt r tot Y eX sg c u,
    arena (V32 (Z.of_N hp) :: g') mk hp -> (hp0 <= hp)%N -> same_below hp0 m0 (mem_bytes mk) ->
    0 <= pa -> pa + Z.of_nat (List.length a) * sz <= Z.of_N hp -> elems (G m0 hp0 (mem_bytes mk)) szN (Z.to_N pa) a ->
    0 <= pb -> pb + Z.of_nat (List.length b) * sz <= Z.of_N hp -> elems (G m0 hp0 (mem_bytes mk)) szN (Z.to_N pb) b ->
    (List.length a + List.length b + big + 4 < F)%nat ->
    seq (step M (exec F M)) (mg minus ts)
      (mk_state (SL pa (Z.of_nat (List.length a)) pb (Z.of_nat (List.length b)) v4 v5 v6 v7 kt r tot Y eX sg c u)
        (V32 (Z.of_N hp) :: g') mk) [] = OTrap \/
    exists mk' hp' L',
      seq (step M (exec F M)) (mg minus ts)
        (mk_state (SL pa (Z.of_nat (List.length a)) pb (Z.of_nat (List.length b)) v4 v5 v6 v7 kt r tot Y eX sg c u)
          (V32 (Z.of_N hp) :: g') mk) [] =
      ONormal (mk_state L' (V32 (Z.of_N hp') :: g') mk')
        [V32 (Z.of_nat (List.length (gm minus a b))); V32 (Z.of_N hp)] /\
      arena (V32 (Z.of_N hp') :: g') mk' hp' /\
      (hp + N.of_nat (List.length (gm minus a b)) * szN <= hp')%N /\
      same_below hp (mem_bytes mk) (mem_bytes mk') /\ same_below hp0 m0 (mem_bytes mk') /\
      elems (G m0 hp0 (mem_bytes mk')) szN hp (gm minus a b).
  Proof.
    intros F g' mk hp m0 hp0 pa a pb b v4 v5 v6 v7 kt r tot Y eX sg c u Har Hh0 Sb0 Pa Ia Ra Pb Ib Rb HF.
    pose proof (arena_facts _ _ _ Har) as [Hle [H8 H32]].
    pose proof (big_gt hp H32) as Bh.
    set (ca := Z.of_nat (List.length a)) in *. set (cb := Z.of_nat (List.length b)) in *.
    assert (Hs0 : 0 < sz) by (unfold sz; lia).
    assert (Hs1 : sz < 2 ^ 31) by (unfold sz; lia).
    assert (Ca0 : 0 <= ca) by (unfold ca; lia).
    assert (Cb0 : 0 <= cb) by (unfold cb; lia).
    assert (A0 : 0 <= ca * sz) by nia.
    assert (B0 : 0 <= cb * sz) by nia.
    assert (Cle : ca <= ca * sz) by nia.
    assert (Dle : cb <= cb * sz) by nia.
    remember ((ca + cb) * sz) as tot1 eqn:Etot.
    assert (HL : Z.of_nat (List.length a + List.length b) * sz = tot1) by (rewrite Etot; unfold ca, cb; nia).
    assert (Htot0 : 0 <= tot1) by (rewrite Etot; nia).
    assert (Hla : ca * sz < 2 ^ 32) by lia.
    assert (Hlb : cb * sz < 2 ^ 32) by lia.
    set (ea := pa + ca * sz). set (eb := pb + cb * sz).
    assert (Hea : ea <= Z.of_N hp) by (unfold ea; lia).
    assert (Heb : eb <= Z.of_N hp) by (unfold eb; lia).
    destruct F as [|F]; [lia |].
    unfold mg. change (Z.of_N (msize (YT ts))) with sz.
    rewrite mv_pre_split, <- !app_assoc, seq_app.
    assert (Wca : wrap I32 ca = ca) by (apply wrap_small; lia).
    assert (Wcb : wrap I32 cb = cb) by (apply wrap_small; lia).
    assert (Wca6 : wrap I64 ca = ca) by (apply w64s; lia).
    assert (Wcb6 : wrap I64 cb = cb) by (apply w64s; lia).
    assert (Wab6 : wrap I64 (ca + cb) = ca + cb) by (apply w64s; lia).
    assert (Wsz6 : wrap I64 sz = sz) by (apply w64s; lia).
    assert (Wt6 : wrap I64 ((ca + cb) * sz) = tot1) by (rewrite Etot; apply w64s; nia).
    assert (Wm6 : wrap I64 (2 ^ 32 - 1) = 2 ^ 32 - 1) by reflexivity.
    destruct (Z.ltb_spec (2 ^ 32 - 1) tot1) as [Big | Small].
    - left.
      assert (HLt : (2 ^ 32 - 1 <? tot1) = true) by (apply Z.ltb_lt; exact Big).
      assert (P1 : seq (step M (exec (S F) M)) (mv_pre1 sz)
                     (mk_state (SL pa ca pb cb v4 v5 v6 v7 kt r tot Y eX sg c u) (V32 (Z.of_N hp) :: g') mk) [] = OTrap).
      { unfold mv_pre1, SL. gw. rewrite ?HLt. gw. reflexivity. }
      rewrite P1. reflexivity.
    - assert (Wt : wrap I32 tot1 = tot1) by (apply wrap_small; lia).
      assert (HLt : (2 ^ 32 - 1 <? tot1) = false) by (apply Z.ltb_ge; exact Small).
      assert (P1 : seq (step M (exec (S F) M)) (mv_pre1 sz)
                     (mk_state (SL pa ca pb cb v4 v5 v6 v7 kt r tot Y eX sg c u) (V32 (Z.of_N hp) :: g') mk) [] =
                   ONormal (mk_state (SL pa ca pb cb v4 v5 v6 v7 kt r tot1 Y eX sg c u) (V32 (Z.of_N hp) :: g') mk)
                     [V32 tot1]).
      { unfold mv_pre1, SL. gw. rewrite ?HLt. gw. reflexivity. }
      rewrite P1. cbn [List.app seq].
      destruct (alloc_step M (S F) (SL pa ca pb cb v4 v5 v6 v7 kt r tot1 Y eX sg c u) g' mk hp tot1 [] H0
                  ltac:(lia) Har ltac:(lia)) as [Et | [m' [Ea' [Har' Sb']]]].
      + left. rewrite Et. reflexivity.
      + right. rewrite Ea'.
        pose proof (arena_facts _ _ _ Har') as [Hle' [_ H32']].
        set (hp' := (hp + Z.to_N tot1)%N) in *.
        assert (Wpa : wrap I32 pa = pa) by (apply wrap_small; lia).
        assert (Wpb : wrap I32 pb = pb) by (apply wrap_small; lia).
        assert (Wsz : wrap I32 sz = sz) by (apply wrap_small; lia).
        assert (Wcs : wrap I32 (ca * sz) = ca * sz) by (apply wrap_small; lia).
        assert (Wds : wrap I32 (cb * sz) = cb * sz) by (apply wrap_small; lia).
        assert (Wea : wrap I32 (pa + ca * sz) = ea) by (apply wrap_small; unfold ea in *; lia).
        assert (Web : wrap I32 (pb + cb * sz) = eb) by (apply wrap_small; unfold eb in *; lia).
        assert (P2 : seq (step M (exec (S F) M)) (mv_pre2 sz)
                       (mk_state (SL pa ca pb cb v4 v5 v6 v7 kt r tot1 Y eX sg c u) (V32 (Z.of_N hp') :: g') m')
                       [V32 (Z.of_N hp)] =
                     ONormal (mk_state (SL pa ca pb cb (Z.of_N hp) (Z.of_N hp) ea eb kt r tot1 Y eX sg c u)
                       (V32 (Z.of_N hp') :: g') m') []).
        { unfold mv_pre2, SL. gw. reflexivity. }
        cbn [seq]. rewrite seq_app, P2. cbn [List.app].
        rewrite app_comm_cons, seq_app.
        set (gs := V32 (Z.of_N hp') :: g').
        assert (Hmem : Z.of_N hp + Z.of_nat (List.length a + List.length b) * sz <= Z.of_N (mem_pages m' * page_size)).
        { rewrite HL. unfold mem_size in Hle'. unfold hp' in Hle'. lia. }
        assert (Htop : Z.of_N hp + Z.of_nat (List.length a + List.length b) * sz < 2 ^ 32)
          by (rewrite HL; unfold hp' in H32'; lia).
        assert (Sb1 : same_below hp0 m0 (mem_bytes m')).
        { intros x Hx. rewrite Sb' by lia. apply Sb0. exact Hx. }
        assert (Ra1 : elems (G m0 hp0 (mem_bytes m')) szN (Z.to_N pa) a).
        { apply (RowOrigin.elems_good_frame (YT ts) m0 hp0 (mem_bytes mk)); [exact Ra |].
          intros x Hx. apply Sb'. unfold ca, sz in *. lia. }
        assert (Rb1 : elems (G m0 hp0 (mem_bytes m')) szN (Z.to_N pb) b).
        { apply (RowOrigin.elems_good_frame (YT ts) m0 hp0 (mem_bytes mk)); [exact Rb |].
          intros x Hx. apply Sb'. unfold cb, sz in *. lia. }
        assert (HI : RowOrigin.MINV (origin := origin) (YT ts) row_cmp m0 hp0 minus a b (Z.of_N hp) ea eb (mem_pages m') (mem_bytes m')
                       m' a b [] pa pb).
        { split; [lia |]. split; [reflexivity |]. split; [exact Ra1 |].
          split; [lia |]. split; [reflexivity |]. split; [exact Rb1 |].
          split; [exact I |]. split; [reflexivity |]. split; [cbn [List.length]; lia |].
          split; [exact Sb1 |]. split; [intros x _; reflexivity | reflexivity]. }
        destruct (RowOrigin.mergeg (origin := origin) M (YT ts) (cmpb 1 0 2 8 ts) row_cmp Hsz Hszb (msize_YT_mod8 ts)
                    (rows_cmp ts Hts M Hstr) (rows_reloc ts Hts) m0 hp0 minus a b (Z.of_N hp) ea eb
                    (V32 ca) (V32 cb) (V32 (Z.of_N hp)) [V64 tot1; V32 Y; V32 eX; V32 sg; V32 c; V32 u] gs
                    (mem_pages m') (mem_bytes m') ltac:(lia) ltac:(lia) ltac:(lia) Hmem Htop
                    (S F) m' pa pb kt r HI ltac:(lia))
          as [mk2 [pa2 [pb2 [kt2 [r2 [E2 [R2 [S2 [S3 P3]]]]]]]]].
        unfold RowOrigin.mgl in E2. cbn [List.app] in E2. change (Z.of_N (msize (YT ts))) with sz in E2.
        rewrite <- gm_gmc in E2, R2.
        assert (Lg : (List.length (gm minus a b) <= List.length a + List.length b)%nat) by apply gm_length.
        set (k := Z.of_nat (List.length (gm minus a b))) in *.
        assert (Hk0 : 0 <= k * sz <= tot1) by (split; [unfold k; nia | rewrite <- HL; unfold k; nia]).
        assert (Hk32 : 0 <= k < 2 ^ 32) by (unfold k in *; nia).
        assert (Wd : wrap I32 (Z.of_N hp + k * sz) = Z.of_N hp + k * sz) by (apply wrap_small; unfold hp' in *; lia).
        assert (Wo : wrap I32 (Z.of_N hp) = Z.of_N hp) by (apply wrap_small; lia).
        assert (Wdo : wrap I32 (Z.of_N hp + k * sz - Z.of_N hp) = k * sz)
          by (rewrite Z.add_simpl_l; apply wrap_small; lia).
        assert (Nz : (sz =? 0) = false) by (apply Z.eqb_neq; lia).
        assert (Wks : wrap I32 (k * sz) = k * sz) by (apply wrap_small; lia).
        assert (Wk : wrap I32 (k * sz / sz) = k) by (rewrite Z.div_mul by lia; apply wrap_small; lia).
        exists mk2, hp'. eexists. split.
        * unfold SL. rewrite E2. gw. rewrite ?Nz. gw. rewrite ?Wk. reflexivity.
        * split; [apply (arena_pages _ m'); [exact Har' | exact P3] |].
          split; [unfold hp', k, sz in *; lia |].
          split; [intros x Hx; rewrite <- (Sb' x Hx); apply S3; lia |].
          split; [exact S2 |].
          rewrite N2Z.id in R2. exact R2.
  Qed.
End MG.

(** ** The calls *)

Lemma ml_inline_row : forall ts, forallb flat_col ts = true -> inline_tree (YT ts) = true.
Proof.
  intros ts H. cbn [inline_tree]. apply forallb_forall.
  intros t Hin. apply flat_col_inline. exact (proj1 (forallb_forall _ _) H t Hin).
Qed.

Section Call.
  Context {origin : N -> gv -> Prop}.
  Variables (M : wmodule) (ts : list gty) (minus : bool).
  Hypothesis Hstr : nth_error (wm_funcs M) 1 = Some f_strcmp.
  Hypothesis H0 : nth_error (wm_funcs M) 0 = Some GirWasm.alloc.
  Hypothesis Hts : forallb flat_col ts = true.
  Let szN := msize (YT ts).
  Let sz := Z.of_N szN.
  Hypothesis Hsz : (0 < szN)%N.
  Hypothesis Hszb : (szN < 2 ^ 31)%N.

  Local Notation G := (RowOrigin.good (origin := origin) (YT ts)).

  Lemma elems_G_rmem : forall m0 hp0 mk lim l p, same_below hp0 m0 mk -> (hp0 <= lim)%N ->
    elems (G m0 hp0 mk) szN p l -> (p + N.of_nat (List.length l) * szN <= lim)%N ->
    elems (rmem mk lim (YT ts)) szN p l.
  Proof.
    intros m0 hp0 mk lim l. induction l as [|x l IH]; intros p Sb Hl He Hb; [exact I |].
    destruct He as [[src [R [_ B]]] He]. cbn [List.length] in Hb. rewrite Nat2N.inj_succ, N.mul_succ_l in Hb.
    split.
    - apply (rows_reloc ts Hts m0 mk hp0 lim src p x Sb Hl R); [| unfold szN in Hb; lia].
      intros j Hj Hh. apply B; assumption.
    - apply IH; [exact Sb | exact Hl | exact He | lia].
  Qed.

  (** The common end: the merged rows at the output, as the result. *)
  Lemma ml_result : forall m hp m1 hp1 mk' hp' res,
    (hp <= hp1)%N -> (hp1 + N.of_nat (List.length res) * szN <= hp')%N -> (hp' < 2 ^ 32)%N ->
    same_below hp (mem_bytes m) (mem_bytes m1) -> same_below hp1 (mem_bytes m1) (mem_bytes mk') ->
    same_below hp (mem_bytes m) (mem_bytes mk') ->
    elems (G (mem_bytes m) hp (mem_bytes mk')) szN hp1 res ->
    rflat (mem_bytes mk') hp' (YV (YT ts)) [V32 (Z.of_N hp1); V32 (Z.of_nat (List.length res))] (GL res).
  Proof.
    intros m hp m1 hp1 mk' hp' res Hh Hend H32 S1 S2 S Re.
    assert (Hs0 : (0 < szN)%N) by exact Hsz.
    cbn [rflat]. split; [lia |]. split; [nia |]. split; [split; [reflexivity | nia] |].
    split; [unfold inb; rewrite N2Z.id; unfold szN in *; lia |].
    rewrite N2Z.id. apply (elems_G_rmem (mem_bytes m) hp); [exact S | lia | exact Re | exact Hend].
  Qed.

  Lemma vl_run : forall k locs g' m hp pa a pl l st F,
    nth_error (wm_funcs M) k = Some (f_mergevl minus ts) ->
    arena (V32 (Z.of_N hp) :: g') m hp ->
    0 <= pa < 2 ^ 32 -> arr (rmem (mem_bytes m) hp (YT ts)) szN hp (Z.to_N pa) (Z.of_nat (List.length a)) a ->
    elems origin szN (Z.to_N pa) a ->
    0 <= pl < 2 ^ 32 -> cells (rmem (mem_bytes m) hp (YT ts)) (mem_bytes m) hp (Z.to_N pl) l ->
    cells origin (mem_bytes m) hp (Z.to_N pl) l ->
    (List.length a + List.length l + big + 10 <= F)%nat ->
    step M (exec F M) (ICall k) (mk_state locs (V32 (Z.of_N hp) :: g') m)
      (V32 pl :: V32 (Z.of_nat (List.length a)) :: V32 pa :: st) = OTrap \/
    exists m' hp' p cnt,
      step M (exec F M) (ICall k) (mk_state locs (V32 (Z.of_N hp) :: g') m)
        (V32 pl :: V32 (Z.of_nat (List.length a)) :: V32 pa :: st) =
      ONormal (mk_state locs (V32 (Z.of_N hp') :: g') m') (V32 cnt :: V32 p :: st) /\
      arena (V32 (Z.of_N hp') :: g') m' hp' /\ (hp <= hp')%N /\ same_below hp (mem_bytes m) (mem_bytes m') /\
      rflat (mem_bytes m') hp' (YV (YT ts)) [V32 p; V32 cnt] (GL (gm minus a l)) /\ (hp <= Z.to_N p)%N /\
      elems (G (mem_bytes m) hp (mem_bytes m')) szN (Z.to_N p) (gm minus a l).
  Proof.
    intros k locs g' m hp pa a pl l st F Hk Har Hpa Aa Oa Hpl Hc Ho HF.
    pose proof (arena_facts _ _ _ Har) as [Hle [H8 H32]].
    pose proof (big_gt hp H32) as Bh.
    pose (c0 := Z.to_N pl). assert (Epl : pl = Z.of_N c0) by (unfold c0; lia). clearbody c0. subst pl.
    rewrite N2Z.id in Hc, Ho.
    destruct Aa as [[_ Ca32] [Ia Ea]].
    destruct F as [|F]; [lia |].
    unfold f_mergevl, ml_locals in Hk. cbn [step]. rewrite Hk.
    cbn [fn_params fn_results fn_locals fn_body Datatypes.length Nat.leb firstn rev
         List.app args_ok vt_eqb typeof andb skipn call_locals map default_val mkval s_globals s_mem].
    change (wrap I32 0) with 0. change (wrap I64 0) with 0. rewrite exec_S.
    gq. rewrite seq_app.
    destruct (l2a_run (origin := origin) M (YT ts) Hsz Hszb (msize_YT_mod8 ts) H0 F g' m hp c0 l
                (Z.of_nat (List.length a)) (Z.of_N c0) 0 0 0 0 0 0 0 pa (Z.of_nat (List.length a)) 0 0
                Har ltac:(lia) Hc Ho ltac:(lia))
      as [E1 | [m1 [hp1 [pa1 [pb1 [kt1 [prev1 [E1 [Har1 [Hh1 [Sb1 [Re1 Hn32]]]]]]]]]]]];
      unfold SL in E1; rewrite E1; [left; reflexivity |].
    gq.
    pose proof (arena_facts _ _ _ Har1) as [Hle1 [_ H32']].
    assert (Ra : elems (G (mem_bytes m) hp (mem_bytes m1)) szN (Z.to_N pa) a).
    { apply (RowOrigin.elems_good_frame (YT ts) (mem_bytes m) hp (mem_bytes m)).
      - exact (elems_good_self (YT ts) (mem_bytes m) hp (Z.to_N pa) a Ea Oa).
      - intros x Hx. apply Sb1. unfold inb, szN in *. lia. }
    assert (Rb : elems (G (mem_bytes m) hp (mem_bytes m1)) szN (Z.to_N (Z.of_N hp)) l) by (rewrite N2Z.id; exact Re1).
    destruct (mg_run (origin := origin) M ts minus Hstr H0 Hts Hsz Hszb F g' m1 hp1 (mem_bytes m) hp pa a (Z.of_N hp) l
                (Z.of_N hp) (Z.of_N hp + Z.of_nat (List.length l) * Z.of_N (msize (YT ts))) 0 0 kt1 0
                (Z.of_nat (List.length l) * Z.of_N (msize (YT ts)) * 1) pa (Z.of_nat (List.length a)) prev1 0 0
                Har1 ltac:(unfold szN in *; lia) Sb1 ltac:(lia) ltac:(unfold inb, sz, szN in *; lia) Ra
                ltac:(lia) ltac:(unfold sz, szN in *; lia) Rb ltac:(lia))
      as [E2 | [mk2 [hp2 [L2 [E2 [Har2 [Hh2 [S2 [S3 R2]]]]]]]]];
      unfold SL in E2; rewrite E2; [left; reflexivity |].
    cbn [call_out Datatypes.length Nat.eqb List.app s_locals s_globals s_mem].
    pose proof (arena_facts _ _ _ Har2) as [_ [_ H32'']].
    right. exists mk2, hp2, (Z.of_N hp1), (Z.of_nat (List.length (gm minus a l))). split; [reflexivity |].
    assert (S4 : same_below hp (mem_bytes m) (mem_bytes mk2)).
    { intros x Hx. rewrite <- (Sb1 x Hx). apply S2. unfold szN in *. lia. }
    split; [exact Har2 |]. split; [unfold szN in *; lia |]. split; [exact S4 |].
    split; [apply (ml_result m hp m1 hp1 mk2 hp2); try assumption; unfold szN in *; lia |].
    split; [rewrite N2Z.id; unfold szN in *; lia |].
    rewrite N2Z.id. exact R2.
  Qed.

  Lemma lv_run : forall k locs g' m hp pl l pb b st F,
    nth_error (wm_funcs M) k = Some (f_mergelv minus ts) ->
    arena (V32 (Z.of_N hp) :: g') m hp ->
    0 <= pl < 2 ^ 32 -> cells (rmem (mem_bytes m) hp (YT ts)) (mem_bytes m) hp (Z.to_N pl) l ->
    cells origin (mem_bytes m) hp (Z.to_N pl) l ->
    0 <= pb < 2 ^ 32 -> arr (rmem (mem_bytes m) hp (YT ts)) szN hp (Z.to_N pb) (Z.of_nat (List.length b)) b ->
    elems origin szN (Z.to_N pb) b ->
    (List.length l + List.length b + big + 10 <= F)%nat ->
    step M (exec F M) (ICall k) (mk_state locs (V32 (Z.of_N hp) :: g') m)
      (V32 (Z.of_nat (List.length b)) :: V32 pb :: V32 pl :: st) = OTrap \/
    exists m' hp' p cnt,
      step M (exec F M) (ICall k) (mk_state locs (V32 (Z.of_N hp) :: g') m)
        (V32 (Z.of_nat (List.length b)) :: V32 pb :: V32 pl :: st) =
      ONormal (mk_state locs (V32 (Z.of_N hp') :: g') m') (V32 cnt :: V32 p :: st) /\
      arena (V32 (Z.of_N hp') :: g') m' hp' /\ (hp <= hp')%N /\ same_below hp (mem_bytes m) (mem_bytes m') /\
      rflat (mem_bytes m') hp' (YV (YT ts)) [V32 p; V32 cnt] (GL (gm minus l b)) /\ (hp <= Z.to_N p)%N /\
      elems (G (mem_bytes m) hp (mem_bytes m')) szN (Z.to_N p) (gm minus l b).
  Proof.
    intros k locs g' m hp pl l pb b st F Hk Har Hpl Hc Ho Hpb Ab Ob HF.
    pose proof (arena_facts _ _ _ Har) as [Hle [H8 H32]].
    pose proof (big_gt hp H32) as Bh.
    pose (c0 := Z.to_N pl). assert (Epl : pl = Z.of_N c0) by (unfold c0; lia). clearbody c0. subst pl.
    rewrite N2Z.id in Hc, Ho.
    destruct Ab as [[_ Cb32] [Ib Eb]].
    destruct F as [|F]; [lia |].
    unfold f_mergelv, ml_locals in Hk. cbn [step]. rewrite Hk.
    cbn [fn_params fn_results fn_locals fn_body Datatypes.length Nat.leb firstn rev
         List.app args_ok vt_eqb typeof andb skipn call_locals map default_val mkval s_globals s_mem].
    change (wrap I32 0) with 0. change (wrap I64 0) with 0. rewrite exec_S.
    gq. rewrite seq_app.
    destruct (l2a_run (origin := origin) M (YT ts) Hsz Hszb (msize_YT_mod8 ts) H0 F g' m hp c0 l
                pb (Z.of_nat (List.length b)) 0 0 0 0 0 0 0 pb (Z.of_nat (List.length b)) 0 0
                Har ltac:(lia) Hc Ho ltac:(lia))
      as [E1 | [m1 [hp1 [pa1 [pb1 [kt1 [prev1 [E1 [Har1 [Hh1 [Sb1 [Re1 Hn32]]]]]]]]]]]];
      unfold SL in E1; rewrite E1; [left; reflexivity |].
    gq.
    pose proof (arena_facts _ _ _ Har1) as [Hle1 [_ H32']].
    assert (Rb : elems (G (mem_bytes m) hp (mem_bytes m1)) szN (Z.to_N pb) b).
    { apply (RowOrigin.elems_good_frame (YT ts) (mem_bytes m) hp (mem_bytes m)).
      - exact (elems_good_self (YT ts) (mem_bytes m) hp (Z.to_N pb) b Eb Ob).
      - intros x Hx. apply Sb1. unfold inb, szN in *. lia. }
    assert (Ra : elems (G (mem_bytes m) hp (mem_bytes m1)) szN (Z.to_N (Z.of_N hp)) l) by (rewrite N2Z.id; exact Re1).
    destruct (mg_run (origin := origin) M ts minus Hstr H0 Hts Hsz Hszb F g' m1 hp1 (mem_bytes m) hp (Z.of_N hp) l pb b
                (Z.of_N hp) (Z.of_N hp + Z.of_nat (List.length l) * Z.of_N (msize (YT ts))) 0 0 kt1 0
                (Z.of_nat (List.length l) * Z.of_N (msize (YT ts)) * 1) pb (Z.of_nat (List.length b)) prev1 0 0
                Har1 ltac:(unfold szN in *; lia) Sb1 ltac:(lia) ltac:(unfold sz, szN in *; lia) Ra
                ltac:(lia) ltac:(unfold inb, sz, szN in *; lia) Rb ltac:(lia))
      as [E2 | [mk2 [hp2 [L2 [E2 [Har2 [Hh2 [S2 [S3 R2]]]]]]]]];
      unfold SL in E2; rewrite E2; [left; reflexivity |].
    cbn [call_out Datatypes.length Nat.eqb List.app s_locals s_globals s_mem].
    pose proof (arena_facts _ _ _ Har2) as [_ [_ H32'']].
    right. exists mk2, hp2, (Z.of_N hp1), (Z.of_nat (List.length (gm minus l b))). split; [reflexivity |].
    assert (S4 : same_below hp (mem_bytes m) (mem_bytes mk2)).
    { intros x Hx. rewrite <- (Sb1 x Hx). apply S2. unfold szN in *. lia. }
    split; [exact Har2 |]. split; [unfold szN in *; lia |]. split; [exact S4 |].
    split; [apply (ml_result m hp m1 hp1 mk2 hp2); try assumption; unfold szN in *; lia |].
    split; [rewrite N2Z.id; unfold szN in *; lia |].
    rewrite N2Z.id. exact R2.
  Qed.
End Call.

(** ** The instances *)

Definition ml_fuel (a b : list gv) : nat := (List.length a + List.length b + big + 10)%nat.

Theorem mergevl_inst : forall L minus ts n, nth_error (pl_funcs L) 0 = Some f_strcmp -> forallb flat_col ts = true ->
  (0 < msize (YT ts))%N -> (msize (YT ts) < 2 ^ 31)%N ->
  inst_ok GirWasm.alloc L (mv_prim minus n) [YV (YT ts); YL (YT ts)] (YV (YT ts)) (f_mergevl minus ts).
Proof.
  intros L minus ts n Hl Hts Hsz Hszb. split; [reflexivity | split; [reflexivity |]].
  intros M k s st hp ws vs Hpre Hk Har Hargs.
  pose proof (lib_prefix_funcs L M 0 f_strcmp Hpre Hl) as Hstr.
  pose proof (lib_prefix_alloc L M Hpre) as H0.
  destruct (rflats2 _ _ _ _ _ _ Hargs) as [w1 [w2 [v1 [v2 [-> [-> [A1 A2]]]]]]].
  destruct (rflat_YV' _ _ _ _ _ A1) as [pa [ca [a [-> [-> [Pa Aa]]]]]].
  destruct (rflat_YL _ _ _ _ _ A2) as [pl [l [-> [-> [Hpl Hc]]]]].
  rewrite ml_sem.
  destruct s as [locs g m].
  pose proof Har as Har0. destruct Har0 as [g' [Eg _]]. cbn [s_globals s_mem s_locals] in *. subst g.
  pose proof Aa as [[Ca _] [_ Ea]]. subst ca.
  pose proof (fun F HF => vl_run (origin := rmem (mem_bytes m) hp (YT ts)) M ts minus Hstr H0 Hts Hsz Hszb
                k locs g' m hp pa a pl l st F Hk Har Pa Aa Ea Hpl Hc Hc HF) as E.
  cbn [rev List.app]. split.
  - apply call_spec_fuel with (N := ml_fuel a l). intros F HF.
    destruct (E F HF) as [Et | [m' [hp' [p [cnt [Eo [Ar [Hh [Sb [R _]]]]]]]]]]; [rewrite Et; exact I |].
    rewrite Eo. cbn [call_spec]. exists (GL (gm minus a l)), hp', [V32 p; V32 cnt].
    cbn [s_locals s_globals s_mem tl rev List.app]. auto 10.
  - intros v _. exists (ml_fuel a l).
    destruct (E (ml_fuel a l) (le_n _)) as [Et | [m' [hp' [p [cnt [Eo _]]]]]]; [rewrite Et | rewrite Eo]; discriminate.
Qed.

Theorem mergelv_inst : forall L minus ts n, nth_error (pl_funcs L) 0 = Some f_strcmp -> forallb flat_col ts = true ->
  (0 < msize (YT ts))%N -> (msize (YT ts) < 2 ^ 31)%N ->
  inst_ok GirWasm.alloc L (mv_prim minus n) [YL (YT ts); YV (YT ts)] (YV (YT ts)) (f_mergelv minus ts).
Proof.
  intros L minus ts n Hl Hts Hsz Hszb. split; [reflexivity | split; [reflexivity |]].
  intros M k s st hp ws vs Hpre Hk Har Hargs.
  pose proof (lib_prefix_funcs L M 0 f_strcmp Hpre Hl) as Hstr.
  pose proof (lib_prefix_alloc L M Hpre) as H0.
  destruct (rflats2 _ _ _ _ _ _ Hargs) as [w1 [w2 [v1 [v2 [-> [-> [A1 A2]]]]]]].
  destruct (rflat_YL _ _ _ _ _ A1) as [pl [l [-> [-> [Hpl Hc]]]]].
  destruct (rflat_YV' _ _ _ _ _ A2) as [pb [cb [b [-> [-> [Pb Ab]]]]]].
  rewrite ml_sem.
  destruct s as [locs g m].
  pose proof Har as Har0. destruct Har0 as [g' [Eg _]]. cbn [s_globals s_mem s_locals] in *. subst g.
  pose proof Ab as [[Cb _] [_ Eb]]. subst cb.
  pose proof (fun F HF => lv_run (origin := rmem (mem_bytes m) hp (YT ts)) M ts minus Hstr H0 Hts Hsz Hszb
                k locs g' m hp pl l pb b st F Hk Har Hpl Hc Hc Pb Ab Eb HF) as E.
  cbn [rev List.app]. split.
  - apply call_spec_fuel with (N := ml_fuel l b). intros F HF.
    destruct (E F HF) as [Et | [m' [hp' [p [cnt [Eo [Ar [Hh [Sb [R _]]]]]]]]]]; [rewrite Et; exact I |].
    rewrite Eo. cbn [call_spec]. exists (GL (gm minus l b)), hp', [V32 p; V32 cnt].
    cbn [s_locals s_globals s_mem tl rev List.app]. auto 10.
  - intros v _. exists (ml_fuel l b).
    destruct (E (ml_fuel l b) (le_n _)) as [Et | [m' [hp' [p [cnt [Eo _]]]]]]; [rewrite Et | rewrite Eo]; discriminate.
Qed.

Theorem mergevl_instF : forall L minus ts n, nth_error (pl_funcs L) 0 = Some f_strcmp -> forallb flat_col ts = true ->
  (0 < msize (YT ts))%N -> (msize (YT ts) < 2 ^ 31)%N ->
  inst_okF GirWasm.alloc L (mv_prim minus n) [YV (YT ts); YL (YT ts)] (YV (YT ts)) (f_mergevl minus ts).
Proof.
  intros L minus ts n Hl Hts Hsz Hszb M k s st hp ws vs a0 b0 Hpre Hk Har Hb Hf.
  pose proof (lib_prefix_funcs L M 0 f_strcmp Hpre Hl) as Hstr.
  pose proof (lib_prefix_alloc L M Hpre) as H0.
  destruct (fsYs2 _ _ _ _ _ _ _ _ Hf) as [w1 [w2 [v1 [v2 [-> [-> [A1 A2]]]]]]].
  destruct (rflat_YV' _ _ _ _ _ (fsY_rflat _ _ _ _ _ _ _ A1)) as [pa [ca [a [-> [-> [Pa Aa]]]]]].
  destruct (rflat_YL _ _ _ _ _ (fsY_rflat _ _ _ _ _ _ _ A2)) as [pl [l [-> [-> [Hpl Hc]]]]].
  pose proof (proj2 (proj1 A2)) as HcF.
  pose proof (proj2 (proj2 (proj2 (proj2 A1)))) as EaF.
  rewrite ml_sem.
  destruct s as [locs g m].
  pose proof Har as Har0. destruct Har0 as [g' [Eg _]]. cbn [s_globals s_mem s_locals] in *. subst g.
  pose proof Aa as [[Ca _] _]. subst ca.
  cbn [rev List.app].
  apply call_specF_fuel with (N := ml_fuel a l). intros F HF.
  destruct (vl_run (origin := rY a0 b0 (mem_bytes m) hp (YT ts)) M ts minus Hstr H0 Hts Hsz Hszb
              k locs g' m hp pa a pl l st F Hk Har Pa Aa EaF Hpl Hc HcF HF)
    as [Et | [m' [hp' [p [cnt [Eo [Ar [Hh [Sb [Rf [Hp Rc]]]]]]]]]]]; [rewrite Et; exact I |].
  rewrite Eo. cbn [call_specF s_globals s_mem]. intros hp2 res v Har2 Est Ev Hr.
  assert (Er : res = [V32 p; V32 cnt]).
  { apply (res_inj _ _ st). rewrite <- Est. reflexivity. }
  subst res. injection Ev as <-.
  pose proof (arena_hp_uniq _ _ _ _ Har2 Ar) as Eh. subst hp2.
  exact (copied_array_fsY a0 b0 (mem_bytes m) (mem_bytes m') hp hp' (YT ts) p cnt _
           (ml_inline_row ts Hts) Hb Hp Hh Sb Rf Rc).
Qed.

Theorem mergelv_instF : forall L minus ts n, nth_error (pl_funcs L) 0 = Some f_strcmp -> forallb flat_col ts = true ->
  (0 < msize (YT ts))%N -> (msize (YT ts) < 2 ^ 31)%N ->
  inst_okF GirWasm.alloc L (mv_prim minus n) [YL (YT ts); YV (YT ts)] (YV (YT ts)) (f_mergelv minus ts).
Proof.
  intros L minus ts n Hl Hts Hsz Hszb M k s st hp ws vs a0 b0 Hpre Hk Har Hb Hf.
  pose proof (lib_prefix_funcs L M 0 f_strcmp Hpre Hl) as Hstr.
  pose proof (lib_prefix_alloc L M Hpre) as H0.
  destruct (fsYs2 _ _ _ _ _ _ _ _ Hf) as [w1 [w2 [v1 [v2 [-> [-> [A1 A2]]]]]]].
  destruct (rflat_YL _ _ _ _ _ (fsY_rflat _ _ _ _ _ _ _ A1)) as [pl [l [-> [-> [Hpl Hc]]]]].
  destruct (rflat_YV' _ _ _ _ _ (fsY_rflat _ _ _ _ _ _ _ A2)) as [pb [cb [b [-> [-> [Pb Ab]]]]]].
  pose proof (proj2 (proj1 A1)) as HcF.
  pose proof (proj2 (proj2 (proj2 (proj2 A2)))) as EbF.
  rewrite ml_sem.
  destruct s as [locs g m].
  pose proof Har as Har0. destruct Har0 as [g' [Eg _]]. cbn [s_globals s_mem s_locals] in *. subst g.
  pose proof Ab as [[Cb _] _]. subst cb.
  cbn [rev List.app].
  apply call_specF_fuel with (N := ml_fuel l b). intros F HF.
  destruct (lv_run (origin := rY a0 b0 (mem_bytes m) hp (YT ts)) M ts minus Hstr H0 Hts Hsz Hszb
              k locs g' m hp pl l pb b st F Hk Har Hpl Hc HcF Pb Ab EbF HF)
    as [Et | [m' [hp' [p [cnt [Eo [Ar [Hh [Sb [Rf [Hp Rc]]]]]]]]]]]; [rewrite Et; exact I |].
  rewrite Eo. cbn [call_specF s_globals s_mem]. intros hp2 res v Har2 Est Ev Hr.
  assert (Er : res = [V32 p; V32 cnt]).
  { apply (res_inj _ _ st). rewrite <- Est. reflexivity. }
  subst res. injection Ev as <-.
  pose proof (arena_hp_uniq _ _ _ _ Har2 Ar) as Eh. subst hp2.
  exact (copied_array_fsY a0 b0 (mem_bytes m) (mem_bytes m') hp hp' (YT ts) p cnt _
           (ml_inline_row ts Hts) Hb Hp Hh Sb Rf Rc).
Qed.

Print Assumptions mergevl_inst.
Print Assumptions mergelv_inst.
Print Assumptions mergevl_instF.
Print Assumptions mergelv_instF.
