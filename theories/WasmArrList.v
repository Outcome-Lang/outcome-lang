(** * A source-preserving list-to-array instance

    The count/copy phases of the sort kernel, with a constant Lt test,
    preserve the input order and all duplicates. The sorting branch is
    unreachable. The library gate admits inline values with nonzero,
    word-sized layouts below 2^31 bytes. *)
From Stdlib Require Import ZArith NArith List Bool String Lia.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Gir WasmSub GirWasm GirWasmProof GirWasmFoot
  GirWasmLibFoot WasmPrims WasmBridge WasmRows WasmMerge WasmMergeV
  WasmSortV WasmSortCall WasmCopy WasmRowOrigin WasmRowFoot.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 20.

Definition f_arr_list (te : gty) : func := f_sortv te (IConst I64 (-1)).

Definition arr_list_ready (te : gty) : bool :=
  inline_tree te && (0 <? msize te)%N && (msize te <? 2 ^ 31)%N &&
  N.eqb (msize te mod 8) 0.

Lemma arr_list_ready_spec : forall te, arr_list_ready te = true ->
  inline_tree te = true /\ (0 < msize te)%N /\ (msize te < 2 ^ 31)%N /\
  (msize te mod 8 = 0)%N.
Proof.
  intros te H. unfold arr_list_ready in H.
  repeat rewrite andb_true_iff in H.
  destruct H as [[[T P] B] D]. apply N.ltb_lt in P, B. apply N.eqb_eq in D. auto.
Qed.

Lemma arr_uns : forall o l, uns (fun _ _ => Lt) o l = false.
Proof.
  intros o l. revert o. induction l as [|x l IH]; intros o.
  - apply uns_nil.
  - destruct o; [rewrite uns_some | rewrite uns_none]; apply IH.
Qed.

Lemma arr_count_cmp : forall M te F m lim L gs st pa pb x y,
  (N.to_nat lim + 1 < F)%nat -> (lim <= mem_size m)%N -> (lim < 2 ^ 32)%N ->
  0 <= pa < 2 ^ 32 -> 0 <= pb < 2 ^ 32 ->
  nth_error L 0 = Some (V32 pa) -> nth_error L 2 = Some (V32 pb) ->
  (exists x0, nth_error L 8 = Some (V32 x0)) ->
  rmem (mem_bytes m) lim te (Z.to_N pa) x -> rmem (mem_bytes m) lim te (Z.to_N pb) y ->
  exists z, step M (exec F M) (IConst I64 (-1)) (mk_state L gs m) st =
    ONormal (mk_state (upd L 8 (V32 z)) gs m) (V64 (wrap I64 (cmp_int Lt)) :: st).
Proof.
  intros M te F m lim L gs st pa pb x y HF HM HL Pa Pb L0 L2 [z L8] Rx Ry.
  exists z. rewrite (upd_same _ _ _ L8). reflexivity.
Qed.

Lemma arr_inline_reloc : forall te, inline_tree te = true ->
  forall m0 m1 hp lim1 src dst v, same_below hp m0 m1 -> (hp <= lim1)%N ->
  rmem m0 hp te src v ->
  (forall j, (j < msize te)%N -> (src + j < hp)%N -> m1 (dst + j)%N = m0 (src + j)%N) ->
  (dst + msize te <= lim1)%N -> (hp <= dst)%N -> rmem m1 lim1 te dst v.
Proof.
  intros te Ht m0 m1 hp lim1 src dst v Same Grow R Copy Bound Fresh.
  apply (rY_rmem te hp hp).
  exact (rY_inline_reloc hp hp m0 m1 hp lim1 Same Grow te Ht src dst v
    (rmem_rY_below te hp hp m0 hp src v (N.le_refl _) R) Copy Bound Fresh).
Qed.

Section Run.
  Context {origin : N -> gv -> Prop}.
  Variables (M : wmodule) (te : gty).
  Let szN := msize te.
  Let sz := Z.of_N szN.
  Hypothesis Hinline : inline_tree te = true.
  Hypothesis Hsz : (0 < szN)%N.
  Hypothesis Hszb : (szN < 2 ^ 31)%N.
  Hypothesis Hm8 : (szN mod 8 = 0)%N.

  Theorem arr_list_run : forall k locs g' m hp pl l st F,
    nth_error (wm_funcs M) 0 = Some GirWasm.alloc -> nth_error (wm_funcs M) k = Some (f_arr_list te) ->
    arena (V32 (Z.of_N hp) :: g') m hp -> 0 <= pl < 2 ^ 32 ->
    cells (rmem (mem_bytes m) hp te) (mem_bytes m) hp (Z.to_N pl) l ->
    cells origin (mem_bytes m) hp (Z.to_N pl) l ->
    (2 * List.length l + big + 40 <= F)%nat ->
    step M (exec F M) (ICall k) (mk_state locs (V32 (Z.of_N hp) :: g') m) (V32 pl :: st) = OTrap \/
    exists m' hp' p cnt,
      step M (exec F M) (ICall k) (mk_state locs (V32 (Z.of_N hp) :: g') m) (V32 pl :: st) =
      ONormal (mk_state locs (V32 (Z.of_N hp') :: g') m') (V32 cnt :: V32 p :: st) /\
      arena (V32 (Z.of_N hp') :: g') m' hp' /\ (hp <= hp')%N /\ same_below hp (mem_bytes m) (mem_bytes m') /\
      rflat (mem_bytes m') hp' (YV te) [V32 p; V32 cnt] (GL l) /\ (hp <= Z.to_N p)%N /\
      elems (RowOrigin.good (origin := origin) te (mem_bytes m) hp (mem_bytes m'))
        szN (Z.to_N p) l.
  Proof.
    intros k locs g' m hp pl l st F H0 Hk Har Hpl Hc Ho HF.
    pose proof (arena_facts _ _ _ Har) as [Hle [H8 H32]].
    pose (c0 := Z.to_N pl). assert (Epl : pl = Z.of_N c0) by (unfold c0; lia). clearbody c0. subst pl.
    rewrite N2Z.id in Hc, Ho.
    pose proof (big_gt hp H32) as Bh.
    destruct F as [|F]; [lia |].
    unfold f_arr_list, f_sortv in Hk. cbn [step]. rewrite Hk.
    cbn [fn_params fn_results fn_locals fn_body Datatypes.length Nat.leb firstn rev
         List.app args_ok vt_eqb typeof andb skipn call_locals map default_val mkval s_globals s_mem].
    change (wrap I32 0) with 0. change (wrap I64 0) with 0. rewrite exec_S.
    change (Z.of_N (msize te)) with sz.
    assert (Wc0 : wrap I32 (Z.of_N c0) = Z.of_N c0) by (apply wrap_small; lia).
    unfold sort_body. gq.
    unfold ph1blk. rewrite step_block, seq1.
    destruct (ph1_loop M te (IConst I64 (-1)) (fun _ _ => Lt) (arr_count_cmp M te) m hp (V32 (Z.of_N hp) :: g') Hle H32 l F (Z.of_N c0) (Z.of_N c0) 0 0 0 0 0 0 0 0 0 0 0 0 c0 false None
                Hc eq_refl ltac:(lia) ltac:(lia))
      as [E1 | [pa1 [pb1 [kt1 [prev1 [n1 [ub1 [E1 [En1 [Hn1 Eu1]]]]]]]]]];
      unfold SL in E1; change (if false then 1 else 0) with 0 in E1; rewrite E1;
      [left; reflexivity |].
    cbn [block_out bt_arity Nat.leb Datatypes.length firstn List.app seq].
    rewrite arr_uns in Eu1. cbn in Eu1. subst ub1.
    rewrite ph_alloc_split, <- app_assoc. cbn [List.app]. rewrite seq_app.
    assert (Hn1' : n1 = Z.of_nat (List.length l)) by lia. clear En1.
    set (t := n1 * sz * 1).
    assert (Ht0 : 0 <= t) by (unfold t;  unfold sz; lia).
    pose proof (pha1_run M F (V32 (Z.of_N hp) :: g') m sz pa1 (Z.of_N c0) pb1 n1 0 0 0 0 kt1 0 0 0 0 prev1 0 false t
                  ltac:(lia) ltac:(unfold sz; lia) eq_refl) as A1.
    unfold SL in A1. rewrite A1.
    destruct (2 ^ 32 - 1 <? t) eqn:Et; [left; reflexivity |].
    apply Z.ltb_ge in Et.
    cbn [seq].
    destruct (alloc_step M F [V32 pa1; V32 (Z.of_N c0); V32 pb1; V32 n1; V32 0; V32 0; V32 0; V32 0; V32 kt1; V64 0; V64 t; V32 0; V32 0; V32 prev1; V32 0; V32 0] g' m hp t [] H0 ltac:(lia) Har ltac:(lia)) as [Ea | [m' [Ea [Har' Sb']]]];
      [rewrite Ea; left; reflexivity |].
    rewrite Ea.
    pose proof (arena_facts _ _ _ Har') as [Hle' [_ H32']].
    set (T := (hp + Z.to_N t)%N) in *.
    assert (Whp : wrap I32 (Z.of_N hp) = Z.of_N hp) by (apply wrap_small; lia).
    gq.
    unfold ph2blk. rewrite step_block, seq1.
    assert (HT : (T <= mem_pages m' * page_size)%N) by exact Hle'.
    assert (HnT : Z.of_N hp + Z.of_nat (List.length l) * sz <= Z.of_N T)
      by (unfold T, t; rewrite <- Hn1';  unfold sz in *; nia).
    destruct (RowOrigin.ph2_loop M te Hsz Hszb Hm8 (mem_bytes m) hp (V32 (Z.of_N T) :: g') (mem_pages m') T HT H32' ltac:(unfold T; lia)
                l F m' [] (Z.of_N hp) c0 (Z.of_N hp) pa1 (Z.of_N c0) pb1 n1 0 0 kt1 0 t 0 0 prev1
                0 Hc Ho I Sb' eq_refl ltac:(lia) ltac:(cbn [List.length Z.of_nat]; lia)
                ltac:(cbn [List.app]; exact HnT) ltac:(lia))
      as [E2 | [mk2 [d2 [E2 [Ed2 [He2 [Sb2 Pg2]]]]]]];
      unfold SL in E2; change (Z.of_N (msize te)) with sz in E2; rewrite E2; [left; reflexivity |].
    cbn [List.app] in Ed2, He2.
    cbn [block_out bt_arity Nat.leb Datatypes.length firstn List.app seq].
    assert (Har2 : arena (V32 (Z.of_N T) :: g') mk2 T) by (apply (arena_pages _ m'); [exact Har' | exact Pg2]).

    gq. right. exists mk2, T, (Z.of_N hp), n1. split; [reflexivity |].
    split; [exact Har2 |]. split; [unfold T; lia |].
    split; [exact Sb2 |].
    split; [| split; [rewrite N2Z.id; lia | rewrite N2Z.id in He2 |- *; exact He2]].
    cbn [rflat]. split; [lia |]. split; [lia |]. split; [split; lia |].
    assert (Hend : (hp + N.of_nat (List.length l) * szN <= T)%N) by (unfold sz in HnT; lia).
    split; [unfold inb; rewrite N2Z.id; lia |].
    rewrite N2Z.id in He2 |- *. apply WasmMergeV.elems_intro. intros i v Ei.
    assert (Hi : (i < List.length l)%nat) by (apply nth_error_Some; congruence).
    destruct (WasmMergeV.elems_nth' _ _ _ _ _ _ He2 Ei) as [src [R [O B]]].
    apply (arr_inline_reloc te Hinline (mem_bytes m) (mem_bytes mk2) hp T src _ v Sb2).
    - unfold T; lia.
    - exact R.
    - exact B.
    - clear - Hend Hi. unfold szN in Hend. nia.
    - lia.
  Qed.
End Run.

Timeout 300 Print Assumptions arr_list_run.

Theorem arr_list_inst : forall L te,
  inline_tree te = true -> (0 < msize te)%N -> (msize te < 2 ^ 31)%N ->
  (msize te mod 8 = 0)%N ->
  inst_ok GirWasm.alloc L PArr [YL te] (YA te) (f_arr_list te).
Proof.
  intros L te Ht Hsz Hszb Hm8. split; [reflexivity | split; [reflexivity |]].
  intros M k s st hp ws vs Hpre Hk Har Hargs.
  pose proof (lib_prefix_alloc L M Hpre) as H0.
  destruct (rflats1 _ _ _ _ _ Hargs) as [v [-> A]].
  destruct (rflat_YL _ _ _ _ _ A) as [pl [l [-> [-> [Hpl Hc]]]]].
  change (prim_sem PArr [GL l]) with (Some (GA l)).
  destruct s as [locs g m].
  pose proof Har as Har0. destruct Har0 as [g' [Eg _]].
  cbn [s_globals s_mem s_locals] in *. subst g.
  pose proof (fun F HF => arr_list_run (origin := rmem (mem_bytes m) hp te)
    M te Ht Hsz Hszb Hm8 k locs g' m hp pl l st F H0 Hk Har Hpl Hc Hc HF) as E.
  cbn [rev List.app]. split.
  - apply call_spec_fuel with (N := (2 * List.length l + big + 40)%nat). intros F HF.
    destruct (E F HF) as [Et | [m' [hp' [p [cnt [Eo [Ar [Hh [Sb [R Rest]]]]]]]]]];
      [rewrite Et; exact I |].
    rewrite Eo. cbn [call_spec]. exists (GA l), hp', [V32 p; V32 cnt].
    cbn [s_locals s_globals s_mem tl rev List.app]. auto 10.
  - intros v _. exists (2 * List.length l + big + 40)%nat.
    destruct (E _ (le_n _)) as [Et | [m' [hp' [p [cnt [Eo _]]]]]];
      [rewrite Et | rewrite Eo]; discriminate.
Qed.

Theorem arr_list_instF : forall L te,
  inline_tree te = true -> (0 < msize te)%N -> (msize te < 2 ^ 31)%N ->
  (msize te mod 8 = 0)%N ->
  inst_okF GirWasm.alloc L PArr [YL te] (YA te) (f_arr_list te).
Proof.
  intros L te Ht Hsz Hszb Hm8 M k s st hp ws vs a b Hpre Hk Har Hb Hf.
  pose proof (lib_prefix_alloc L M Hpre) as H0.
  destruct (fsYs1 _ _ _ _ _ _ _ Hf) as [v [-> A]].
  destruct (rflat_YL _ _ _ _ _ (fsY_rflat _ _ _ _ _ _ _ A))
    as [pl [l [-> [-> [Hpl Hc]]]]].
  pose proof (proj2 (proj1 A)) as HcF.
  change (prim_sem PArr [GL l]) with (Some (GA l)).
  destruct s as [locs g m].
  pose proof Har as Har0. destruct Har0 as [g' [Eg _]].
  cbn [s_globals s_mem s_locals] in *. subst g.
  cbn [rev List.app].
  apply call_specF_fuel with (N := (2 * List.length l + big + 40)%nat). intros F HF.
  destruct (arr_list_run (origin := rY a b (mem_bytes m) hp te)
    M te Ht Hsz Hszb Hm8 k locs g' m hp pl l st F H0 Hk Har Hpl Hc HcF HF)
    as [Et | [m' [hp' [p [cnt [Eo [Ar [Hh [Sb [Rf [Hp Rc]]]]]]]]]]];
    [rewrite Et; exact I |].
  rewrite Eo. cbn [call_specF s_globals s_mem]. intros hp2 res v Har2 Est Ev Hr.
  assert (Er : res = [V32 p; V32 cnt]).
  { apply (res_inj _ _ st). rewrite <- Est. reflexivity. }
  subst res. injection Ev as <-.
  pose proof (arena_hp_uniq _ _ _ _ Har2 Ar) as Eh. subst hp2.
  change (fsY a b (mem_bytes m') hp' (YV te) [V32 p; V32 cnt] (GL l)).
  exact (copied_array_fsY a b (mem_bytes m) (mem_bytes m') hp hp' te p cnt l
    Ht Hb Hp Hh Sb Rf Rc).
Qed.

Timeout 300 Print Assumptions arr_list_inst.
Timeout 300 Print Assumptions arr_list_instF.
Timeout 300 Print Assumptions arr_list_ready_spec.
Timeout 300 Print Assumptions arr_count_cmp.
Timeout 300 Print Assumptions arr_uns.
Timeout 300 Print Assumptions arr_inline_reloc.
