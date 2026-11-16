(** * The list-input prefix of the scratch insertion implementation *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From OC Require Import Types Gir WasmSub GirWasm GirWasmProof WasmPrims
  WasmBridge WasmRows WasmMerge WasmMergeV WasmSortV WasmSortCall
  WasmRowOrigin WasmArrList WasmInsRowsCode.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 20.

Section ListSetup.
  Context {origin : N -> gv -> Prop}.
  Variables (M : wmodule) (te : gty).
  Let szN := msize te.
  Let sz := Z.of_N szN.
  Hypothesis Hsz : (0 < szN)%N.
  Hypothesis Hszb : (szN < 2 ^ 31)%N.
  Hypothesis Hm8 : (szN mod 8 = 0)%N.

  Theorem ins_list_setup_run : forall g m hp pl l hdr F,
    nth_error (wm_funcs M) 0 = Some GirWasm.alloc ->
    arena (V32 (Z.of_N hp) :: g) m hp -> 0 <= pl < 2 ^ 32 ->
    cells (rmem (mem_bytes m) hp te) (mem_bytes m) hp (Z.to_N pl) l ->
    cells origin (mem_bytes m) hp (Z.to_N pl) l ->
    (2 * List.length l + big + 40 <= F)%nat ->
    let L0 := SL hdr pl 0 0 0 0 0 0 0 0 0 0 0 0 0 0 in
    seq (step M (exec F M)) (ins_list_setup sz)
      (mk_state L0 (V32 (Z.of_N hp) :: g) m) [] = OTrap \/
    exists mk top pa kt d prev,
      seq (step M (exec F M)) (ins_list_setup sz)
        (mk_state L0 (V32 (Z.of_N hp) :: g) m) [] =
      ONormal (mk_state
        (SL pa pl (Z.of_N hp) (Z.of_nat (List.length l)) (Z.of_N hp) d
          0 0 kt 0 (Z.of_nat (List.length l) * sz) hdr 0 prev 0 0)
        (V32 (Z.of_N top) :: g) mk) [] /\
      arena (V32 (Z.of_N top) :: g) mk top /\ (hp <= top)%N /\
      same_below hp (mem_bytes m) (mem_bytes mk) /\
      (hp + N.of_nat (List.length l) * szN <= top)%N /\
      elems (RowOrigin.good (origin := origin) te (mem_bytes m) hp (mem_bytes mk)) szN hp l.
  Proof.
    intros g m hp pl l hdr F H0 Har Hpl Hc Ho HF L0.
    pose proof (arena_facts _ _ _ Har) as [Hle [H8 H32]].
    pose (c0 := Z.to_N pl). assert (Epl : pl = Z.of_N c0) by (unfold c0; lia).
    clearbody c0. subst pl. rewrite N2Z.id in Hc, Ho.
    pose proof (big_gt hp H32) as Bh.
    assert (Wc0 : wrap I32 (Z.of_N c0) = Z.of_N c0) by (apply wrap_small; lia).
    unfold ins_list_setup, L0, SL. gq.
    unfold ph1blk. rewrite step_block, seq1.
    destruct (ph1_loop M te (IConst I64 (-1)) (fun _ _ => Lt) (arr_count_cmp M te)
      m hp (V32 (Z.of_N hp) :: g) Hle H32 l F (Z.of_N c0) (Z.of_N c0)
      0 0 0 0 0 0 0 0 0 hdr 0 0 c0 false None Hc eq_refl ltac:(lia) ltac:(lia))
      as [E1 | [pa1 [pb1 [kt1 [prev1 [n1 [ub1 [E1 [En1 [Hn1 Eu1]]]]]]]]]];
      unfold SL in E1; change (if false then 1 else 0) with 0 in E1; rewrite E1;
      [left; reflexivity |].
    cbn [block_out bt_arity Nat.leb Datatypes.length firstn List.app seq].
    rewrite arr_uns in Eu1. cbn in Eu1. subst ub1.
    rewrite ph_alloc_split, <- app_assoc. cbn [List.app]. rewrite seq_app.
    assert (Hn1' : n1 = Z.of_nat (List.length l)) by lia. clear En1.
    set (t := n1 * sz * 1).
    pose proof (pha1_run M F (V32 (Z.of_N hp) :: g) m sz pa1 (Z.of_N c0)
      pb1 n1 0 0 0 0 kt1 0 0 hdr 0 prev1 0 false t
      ltac:(lia) ltac:(unfold sz; lia) eq_refl) as A1.
    unfold SL in A1. rewrite A1.
    destruct (2 ^ 32 - 1 <? t) eqn:Et; [left; reflexivity |].
    apply Z.ltb_ge in Et. cbn [seq].
    destruct (alloc_step M F
      [V32 pa1; V32 (Z.of_N c0); V32 pb1; V32 n1; V32 0; V32 0; V32 0; V32 0;
       V32 kt1; V64 0; V64 t; V32 hdr; V32 0; V32 prev1; V32 0; V32 0]
      g m hp t [] H0 ltac:(lia) Har ltac:(unfold t, sz; lia))
      as [Ea | [m' [Ea [Har' Sb']]]]; [rewrite Ea; left; reflexivity |].
    rewrite Ea.
    pose proof (arena_facts _ _ _ Har') as [Hle' [_ H32']].
    set (T := (hp + Z.to_N t)%N) in *.
    assert (Whp : wrap I32 (Z.of_N hp) = Z.of_N hp) by (apply wrap_small; lia).
    gq. unfold ph2blk. rewrite step_block, seq1.
    assert (HT : (T <= mem_pages m' * page_size)%N) by exact Hle'.
    assert (HnT : Z.of_N hp + Z.of_nat (List.length l) * sz <= Z.of_N T)
      by (unfold T, t; rewrite <- Hn1'; unfold sz in *; nia).
    destruct (RowOrigin.ph2_loop M te Hsz Hszb Hm8 (mem_bytes m) hp
      (V32 (Z.of_N T) :: g) (mem_pages m') T HT H32' ltac:(unfold T; lia)
      l F m' [] (Z.of_N hp) c0 (Z.of_N hp) pa1 (Z.of_N c0) pb1 n1
      0 0 kt1 0 t hdr 0 prev1 0 Hc Ho I Sb' eq_refl ltac:(lia)
      ltac:(cbn [List.length Z.of_nat]; lia) ltac:(cbn [List.app]; exact HnT) ltac:(lia))
      as [E2 | [mk2 [d2 [E2 [Ed2 [He2 [Sb2 Pg2]]]]]]];
      unfold SL in E2; change (Z.of_N (msize te)) with sz in E2; rewrite E2;
      [left; reflexivity |].
    cbn [List.app] in Ed2, He2.
    cbn [block_out bt_arity Nat.leb Datatypes.length firstn List.app seq]. gq.
    right. exists mk2, T, pa1, kt1, d2, prev1.
    assert (Et' : t = Z.of_nat (List.length l) * sz) by (unfold t; rewrite Hn1'; ring).
    split; [rewrite Hn1', Et'; reflexivity |].
    split; [apply (arena_pages _ m'); [exact Har' | exact Pg2] |].
    split; [unfold T; lia |]. split; [exact Sb2 |].
    split; [unfold sz in HnT; lia |]. rewrite N2Z.id in He2. exact He2.
  Qed.
End ListSetup.

Timeout 300 Print Assumptions ins_list_setup_run.
