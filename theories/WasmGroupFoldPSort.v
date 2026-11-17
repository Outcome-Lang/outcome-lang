(** * WasmGroupFoldPSort: [WasmSortV.f_sortv]'s body run inline

    An instance cannot call another instance (only the allocator and the
    library's own functions have known indices), so [WasmGroupFoldP]'s
    function starts with [f_sortv]'s body itself, on [f_sortv]'s
    parameter and locals. [sortv_body] is [WasmSortCall.sortv_run] for
    that body run in the function's frame instead of called: the same
    proof, the result left on the stack ([V32 cnt] above [V32 p]) and the
    locals still [SL]-shaped, so that code after it can set them. Then
    [gsort_body]: the pairs [((k), (a, b))] ([gpair_ty], [pcmpb],
    [pair_cmp]; [WasmPairs]). *)

From Stdlib Require Import ZArith NArith List Bool String Lia Sorting.Sorted.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Order Rules Expr Gir GirFacts WasmSub WasmPrims GirWasm WasmBridge WasmRows WasmMerge WasmMergeV WasmSortV WasmCopy
  WasmCmpFuel WasmSortCall WasmPairs.
From OC Require GirWasmProof GirProof.
Import ListNotations.

Local Open Scope Z_scope.

Section Body.
  Variables (M : wmodule) (te : gty) (cmpi : instr) (cmp : gv -> gv -> comparison).
  Let szN := msize te.
  Let sz := Z.of_N szN.
  Hypothesis Hsz : (0 < szN)%N.
  Hypothesis Hszb : (szN < 2 ^ 31)%N.
  Hypothesis Hm8 : (szN mod 8 = 0)%N.
  Context {cf : N -> nat} `{Hcfm : cf_mono cf} {B : nat} `{Hcfb : cf_bounded cf B}.
  Hypothesis Hcmp : forall F m lim L gs st pa pb x y, (cf lim + 1 < F)%nat -> (lim <= mem_size m)%N -> (lim < 2 ^ 32)%N ->
    0 <= pa < 2 ^ 32 -> 0 <= pb < 2 ^ 32 ->
    nth_error L 0 = Some (V32 pa) -> nth_error L 2 = Some (V32 pb) -> (exists x0, nth_error L 8 = Some (V32 x0)) ->
    rmem (mem_bytes m) lim te (Z.to_N pa) x -> rmem (mem_bytes m) lim te (Z.to_N pb) y ->
    exists z, step M (exec F M) cmpi (mk_state L gs m) st =
      ONormal (mk_state (upd L 8 (V32 z)) gs m) (V64 (wrap I64 (cmp_int (cmp x y))) :: st).
  Hypothesis Hreloc : forall m0 m1 hp lim1 src dst v, same_below hp m0 m1 -> (hp <= lim1)%N ->
    rmem m0 hp te src v -> (forall j, (j < szN)%N -> (src + j < hp)%N -> m1 (dst + j)%N = m0 (src + j)%N) ->
    (dst + szN <= lim1)%N -> rmem m1 lim1 te dst v.
  Variable P : gv -> Prop.
  Hypothesis Heq : forall a b, P a -> P b -> cmp a b = Eq -> a = b.
  Hypothesis Hrefl : forall a, P a -> cmp a a = Eq.
  Hypothesis Hanti : forall a b, P a -> P b -> cmp b a = CompOpp (cmp a b).
  Hypothesis Htrans : forall a b c, P a -> P b -> P c -> cmp a b = Lt -> cmp b c = Lt -> cmp a c = Lt.
  Hypothesis HP : forall m lim a v, rmem m lim te a v -> P v.

  Lemma sortv_body : forall g' m hp pl l F,
    nth_error (wm_funcs M) 0 = Some GirWasm.alloc ->
    arena (V32 (Z.of_N hp) :: g') m hp -> 0 <= pl < 2 ^ 32 ->
    cells (rmem (mem_bytes m) hp te) (mem_bytes m) hp (Z.to_N pl) l ->
    (2 * List.length l + B + 39 <= F)%nat ->
    let o := seq (step M (exec F M)) (sort_body (Z.of_N (msize te)) cmpi)
               (mk_state (SL pl 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (V32 (Z.of_N hp) :: g') m) [] in
    o = OTrap \/
    exists m' hp' p cnt v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15,
      o = ONormal (mk_state (SL v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15) (V32 (Z.of_N hp') :: g') m')
            [V32 cnt; V32 p] /\
      arena (V32 (Z.of_N hp') :: g') m' hp' /\ (hp <= hp')%N /\ same_below hp (mem_bytes m) (mem_bytes m') /\
      rflat (mem_bytes m') hp' (YV te) [V32 p; V32 cnt] (GL (sort_dedup cmp l)).
  Proof.
    intros g' m hp pl l F H0 Har Hpl Hc HF o.
    pose proof (arena_facts _ _ _ Har) as [Hle [H8 H32]].
    pose (c0 := Z.to_N pl). assert (Epl : pl = Z.of_N c0) by (unfold c0; lia). clearbody c0. subst pl.
    rewrite N2Z.id in Hc.
    pose proof (cells_P te P HP _ _ _ _ Hc) as Pl.
    pose proof (cf_bound hp H32) as Bh.
    unfold o. clear o.
    change (Z.of_N (msize te)) with sz.
    assert (Wc0 : wrap I32 (Z.of_N c0) = Z.of_N c0) by (apply wrap_small; lia).
    unfold sort_body, SL. gq.
    unfold ph1blk. rewrite step_block, seq1.
    destruct (ph1_loop M te cmpi cmp Hcmp m hp (V32 (Z.of_N hp) :: g') Hle H32 l F (Z.of_N c0) (Z.of_N c0) 0 0 0 0 0 0 0 0 0 0 0 0 c0 false None
                Hc eq_refl ltac:(lia) ltac:(lia))
      as [E1 | [pa1 [pb1 [kt1 [prev1 [n1 [ub1 [E1 [En1 [Hn1 Eu1]]]]]]]]]];
      unfold SL in E1; change (if false then 1 else 0) with 0 in E1; rewrite E1;
      [left; reflexivity |].
    cbn [block_out bt_arity Nat.leb Datatypes.length firstn List.app seq].
    cbn [orb uns] in Eu1.
    rewrite ph_alloc_split, <- app_assoc. cbn [List.app]. rewrite seq_app.
    assert (Hn1' : n1 = Z.of_nat (List.length l)) by lia. clear En1.
    set (t := n1 * sz * (if ub1 then 2 else 1)).
    assert (Ht0 : 0 <= t) by (unfold t; destruct ub1; unfold sz; lia).
    pose proof (pha1_run M F (V32 (Z.of_N hp) :: g') m sz pa1 (Z.of_N c0) pb1 n1 0 0 0 0 kt1 0 0 0 0 prev1 0 ub1 t
                  ltac:(lia) ltac:(unfold sz; lia) eq_refl) as A1.
    unfold SL in A1. rewrite A1.
    destruct (2 ^ 32 - 1 <? t) eqn:Et; [left; reflexivity |].
    apply Z.ltb_ge in Et.
    cbn [seq].
    destruct (alloc_step M F [V32 pa1; V32 (Z.of_N c0); V32 pb1; V32 n1; V32 0; V32 0; V32 0; V32 0; V32 kt1; V64 0; V64 t; V32 0; V32 0; V32 prev1; V32 0; V32 (if ub1 then 1 else 0)] g' m hp t [] H0 ltac:(lia) Har ltac:(lia)) as [Ea | [m' [Ea [Har' Sb']]]];
      [rewrite Ea; left; reflexivity |].
    rewrite Ea.
    pose proof (arena_facts _ _ _ Har') as [Hle' [_ H32']].
    set (T := (hp + Z.to_N t)%N) in *.
    assert (Whp : wrap I32 (Z.of_N hp) = Z.of_N hp) by (apply wrap_small; lia).
    gq.
    unfold ph2blk. rewrite step_block, seq1.
    assert (HT : (T <= mem_pages m' * page_size)%N) by exact Hle'.
    assert (HnT : Z.of_N hp + Z.of_nat (List.length l) * sz <= Z.of_N T)
      by (unfold T, t; rewrite <- Hn1'; destruct ub1; unfold sz in *; nia).
    destruct (ph2_loop M te Hsz Hszb Hm8 (mem_bytes m) hp (V32 (Z.of_N T) :: g') (mem_pages m') T HT H32' ltac:(unfold T; lia)
                l F m' [] (Z.of_N hp) c0 (Z.of_N hp) pa1 (Z.of_N c0) pb1 n1 0 0 kt1 0 t 0 0 prev1
                (if ub1 then 1 else 0) Hc I Sb' eq_refl ltac:(lia) ltac:(cbn [List.length Z.of_nat]; lia)
                ltac:(cbn [List.app]; exact HnT) ltac:(lia))
      as [E2 | [mk2 [d2 [E2 [Ed2 [He2 [Sb2 Pg2]]]]]]];
      unfold SL in E2; change (Z.of_N (msize te)) with sz in E2; rewrite E2; [left; reflexivity |].
    cbn [List.app] in Ed2, He2.
    cbn [block_out bt_arity Nat.leb Datatypes.length firstn List.app seq].
    assert (Har2 : arena (V32 (Z.of_N T) :: g') mk2 T) by (apply (arena_pages _ m'); [exact Har' | exact Pg2]).
    destruct ub1.
    - (* unsorted: the passes *)
      assert (Ns : gsorted cmp l = false) by (destruct (gsorted cmp l); [discriminate | reflexivity]).
      assert (Hne : l <> []) by (intros ->; discriminate).
      assert (Wd2 : wrap I32 d2 = d2) by (apply wrap_small; unfold t in *; rewrite Ed2; unfold sz in *; nia).
      gq. unfold ph3. gq. unfold ph3blk. rewrite step_block, seq1.
      pose proof (desc_le cmp l) as Dl.
      pose proof (cf_bound T H32') as BT.
      assert (HYT : d2 + Z.of_nat (List.length l) * sz <= Z.of_N T)
        by (rewrite Ed2; unfold T, t; rewrite <- Hn1'; unfold sz in *; lia).
      destruct (outer_loop M te cmpi cmp Hsz Hszb Hm8 Hcmp Hreloc (mem_bytes m) hp (V32 (Z.of_N T) :: g') (mem_pages m') T HT H32' ltac:(unfold T; lia)
                  P Heq Hanti Htrans (S (List.length l)) l F mk2 (Z.of_N hp) d2 (List.length l) pa1 (Z.of_N c0) pb1 n1 d2
                  0 0 kt1 0 t prev1 0 1 d2 ltac:(lia) Hne Pl He2 Sb2 Pg2 ltac:(lia) ltac:(lia) Ed2 HYT Ed2 ltac:(lia))
        as [mk3 [R [pa' [p' [pb' [d' [ea' [eb' [kt' [r' [eX' [E3 [RY [SR [PR [IR [LR [Sb3 Pg3]]]]]]]]]]]]]]]]]].
      unfold SL in E3. change (Z.of_N (msize te)) with sz in E3. rewrite E3.
      cbn [block_out bt_arity Nat.leb Datatypes.length firstn List.app seq]. gq.
      right. exists mk3, T, d2, (Z.of_nat (List.length R)).
      do 16 eexists. split; [reflexivity |].
      split; [apply (arena_pages _ m'); [exact Har' | exact Pg3] |]. split; [unfold T; lia |].
      split; [exact Sb3 |].
      rewrite <- (sort_dedup_eq cmp P Heq Hrefl Hanti Htrans l R Pl PR SR IR).
      assert (LRs : Z.of_nat (List.length R) * sz <= Z.of_nat (List.length l) * sz)
        by (apply Z.mul_le_mono_nonneg_r; [unfold sz; lia | lia]).
      assert (Hend : (Z.to_N d2 + N.of_nat (List.length R) * szN <= T)%N)
        by (rewrite Ed2; unfold T, t; rewrite <- Hn1'; unfold sz in *; lia).
      cbn [rflat]. split; [rewrite Ed2; unfold T, t in *; unfold sz in *; lia |].
      split; [lia |]. split; [split; lia |].
      split; [unfold inb; lia |].
      apply (elems_good_rmem te Hsz Hszb Hm8 Hreloc (mem_bytes m) hp); [exact Sb3 | unfold T; lia | exact RY | exact Hend].
    - (* sorted: X is the result *)
      assert (Ss : gsorted cmp l = true) by (destruct (gsorted cmp l); [reflexivity | discriminate]).
      gq. right. exists mk2, T, (Z.of_N hp), n1.
      do 16 eexists. split; [reflexivity |].
      split; [exact Har2 |]. split; [unfold T; lia |].
      split; [exact Sb2 |].
      unfold sort_dedup. rewrite Ss. cbn [rflat].
      split; [lia |]. split; [lia |]. split; [split; lia |].
      assert (Hend : (hp + N.of_nat (List.length l) * szN <= T)%N) by (unfold sz in HnT; lia).
      split; [unfold inb; rewrite N2Z.id; lia |].
      rewrite N2Z.id. apply (elems_good_rmem te Hsz Hszb Hm8 Hreloc (mem_bytes m) hp); [exact Sb2 | unfold T; lia | | exact Hend].
      rewrite N2Z.id in He2. exact He2.
  Qed.
End Body.

(** ** The pairs [((k), (a, b))] *)

Definition gpair_ty : gty := YT [YT [YI]; YT [YI; YI]].
Definition gcmpi : instr := pcmpb 1 0 2 8 [YI] (YT [YI; YI]).

Lemma gpair_size : msize gpair_ty = 24%N.
Proof. reflexivity. Qed.

Lemma gsort_body : forall M g' m hp pl l F,
  nth_error (wm_funcs M) 0 = Some GirWasm.alloc -> nth_error (wm_funcs M) 1 = Some f_strcmp ->
  arena (V32 (Z.of_N hp) :: g') m hp -> 0 <= pl < 2 ^ 32 ->
  cells (rmem (mem_bytes m) hp gpair_ty) (mem_bytes m) hp (Z.to_N pl) l ->
  (2 * List.length l + big + 39 <= F)%nat ->
  let o := seq (step M (exec F M)) (sort_body 24 gcmpi)
             (mk_state (SL pl 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (V32 (Z.of_N hp) :: g') m) [] in
  o = OTrap \/
  exists m' hp' p cnt v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15,
    o = ONormal (mk_state (SL v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15) (V32 (Z.of_N hp') :: g') m')
          [V32 cnt; V32 p] /\
    arena (V32 (Z.of_N hp') :: g') m' hp' /\ (hp <= hp')%N /\ same_below hp (mem_bytes m) (mem_bytes m') /\
    rflat (mem_bytes m') hp' (YV gpair_ty) [V32 p; V32 cnt] (GL (sort_dedup pair_cmp l)).
Proof.
  intros M g' m hp pl l F H0 Hstr Har Hpl Hc HF.
  exact (sortv_body M gpair_ty gcmpi pair_cmp ltac:(rewrite gpair_size; lia) ltac:(rewrite gpair_size; lia)
           (WasmCopy.msize_YT_mod8 _) (pairs_cmp [YI] (YT [YI; YI]) eq_refl eq_refl M Hstr)
           (pairs_reloc [YI] (YT [YI; YI]) eq_refl eq_refl) good_pair pair_heq pair_hrefl pair_hanti pair_htrans
           (pairs_good [YI] (YT [YI; YI]) eq_refl eq_refl) g' m hp pl l F H0 Har Hpl Hc HF).
Qed.

Print Assumptions gsort_body.
