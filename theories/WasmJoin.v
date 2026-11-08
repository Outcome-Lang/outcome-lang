(** * WasmJoin: concatenating a list of strings ([OJoin])

    [join(l) -> (p, n)]: one pass over the cells adds up the lengths (a
    trap once the sum passes 2^32 - 1), one allocation of [n] bytes, one
    pass that copies each string with [memory.copy]. The theorem
    ([join_call]): the result's bytes are the strings' bytes one after
    another. Carries the provisional [alloc_ok] (WasmArena). *)

From Stdlib Require Import ZArith NArith List Bool String Ascii Lia.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Order Expr WasmSub WasmPrims WasmArena WasmShow WasmMerge WasmBridge WasmEscape.
From OC Require Import Gir GirWasm.
From OC Require WasmSortV.
Import ListNotations.

Local Open Scope Z_scope.

(** Locals: 0 l, 1 q (the cell), 2 n (i64), 3 p (the result), 4 d, 5 len. *)
Definition j1_body : list instr :=
  [ILocalGet 1; IEqz I32; IBrIf 1;
   ILocalGet 2; ILocalGet 1; ILoad I32 None 12; IExtendU; IBin I64 BAdd; ILocalSet 2;
   ILocalGet 2; IConst I64 (2 ^ 32 - 1); IRel I64 RGtU; IIf None [IUnreachable] [];
   ILocalGet 1; ILoad I32 None 0; ILocalSet 1; IBr 0].

Definition j2_body : list instr :=
  [ILocalGet 1; IEqz I32; IBrIf 1;
   ILocalGet 1; ILoad I32 None 12; ILocalSet 5;
   ILocalGet 4; ILocalGet 1; ILoad I32 None 8; ILocalGet 5; IMemCopy;
   ILocalGet 4; ILocalGet 5; IBin I32 BAdd; ILocalSet 4;
   ILocalGet 1; ILoad I32 None 0; ILocalSet 1; IBr 0].

Definition j1blk : instr := IBlock None [ILoop None j1_body].
Definition j2blk : instr := IBlock None [ILoop None j2_body].

Section Code.
  Variable ka : nat.
  Definition j_rest : list instr :=
    [ILocalGet 2; IWrap; ICall ka; ILocalTee 3; ILocalSet 4; ILocalGet 0; ILocalSet 1; j2blk; ILocalGet 3; ILocalGet 2; IWrap].
  Definition f_join : func := mk_func [I32] [I32; I32] [I32; I64; I32; I32; I32] ([ILocalGet 0; ILocalSet 1; j1blk] ++ j_rest).
End Code.

(** ** Values *)

Fixpoint gstrs (l : list gv) : list string :=
  match l with [] => [] | GS s :: r => s :: gstrs r | _ :: r => gstrs r end.

Definition jbytes (l : list gv) : list byte := flat_map list_byte_of_string (gstrs l).

Lemma append_nil_r : forall s, (s ++ "")%string = s.
Proof. induction s as [|c s IH]; cbn; [reflexivity | rewrite IH; reflexivity]. Qed.

Lemma concat_cons : forall s r, String.concat "" (s :: r) = (s ++ String.concat "" r)%string.
Proof. intros s [|x r]; cbn; [rewrite append_nil_r; reflexivity | reflexivity]. Qed.

Lemma jbytes_concat : forall l, jbytes l = list_byte_of_string (String.concat "" (gstrs l)).
Proof.
  unfold jbytes. intros l. induction (gstrs l) as [|s r IH]; [reflexivity |].
  rewrite concat_cons, list_byte_of_string_app. cbn [flat_map]. rewrite IH. reflexivity.
Qed.

Ltac gj := repeat (progress (
  cbn [seq step exec_basic nth_error as_t eval_rel eval_bin WasmSub.bool_val set_val typeof vt_eqb
       block_out bt_arity with_locals with_mem mkval s_locals s_mem s_globals List.app
       Nat.eqb Nat.leb negb Datatypes.length firstn call_out mem_pages mem_bytes andb exec_store exec_load
       access_width option_map fst snd Z.eqb Pos.eqb Z.ltb Z.leb Z.compare Pos.compare Pos.compare_cont];
  try unfold with_locals; try unfold with_mem; cbn [s_locals s_globals s_mem mem_bytes mem_pages];
  rewrite ?wrap_wrap, ?wrap1, ?wrap0;
  repeat match goal with H : wrap _ _ = _ |- _ => rewrite H end;
  repeat match goal with H : in_bounds _ _ _ = true |- _ => rewrite H end)).

Definition JL (l q n p d ln : Z) : list val := [V32 l; V32 q; V64 n; V32 p; V32 d; V32 ln].


Section Pass1.
  Variables (M : wmodule) (gs : list val) (m : mem) (hp : N).
  Hypothesis Hhm : (hp <= mem_size m)%N.
  Hypothesis Hh32 : (hp < 2 ^ 32)%N.

  Lemma j1_loop : forall l c l0 n p d ln F, cells (rmem (mem_bytes m) hp YS) (mem_bytes m) hp c l ->
    0 <= n <= 2 ^ 32 - 1 -> (List.length l < F)%nat ->
    step M (exec F M) (ILoop None j1_body) (mk_state (JL l0 (Z.of_N c) n p d ln) gs m) [] =
    if n + Z.of_nat (List.length (jbytes l)) <=? 2 ^ 32 - 1
    then OBranch 0 (mk_state (JL l0 0 (n + Z.of_nat (List.length (jbytes l))) p d ln) gs m) []
    else OTrap.
  Proof.
    induction l as [|y l IH]; intros c l0 n p d ln F Hc Hn HF.
    - cbn [cells] in Hc. subst c. cbn [jbytes gstrs flat_map List.length Z.of_nat].
      rewrite Z.add_0_r. replace (n <=? 2 ^ 32 - 1) with true by (symmetry; apply Z.leb_le; lia).
      change (Z.of_N 0%N) with 0. cbn [step]. unfold j1_body at 1. unfold JL. gj. reflexivity.
    - cbn [cells] in Hc. destruct Hc as [Hc0 [Hib [Hy Hc]]]. unfold inb, payload in Hib, Hy.
      destruct y as [| | | s | | | | | | |]; cbn [rmem] in Hy; try contradiction.
      destruct Hy as [Hy1 [Hy2 Hy3]]. unfold inb in Hy1.
      destruct F as [|F0]; [lia |]. cbn [List.length] in HF.
      assert (Wc : wrap I32 (Z.of_N c) = Z.of_N c) by (apply wrap_small; lia).
      assert (Ec : (Z.of_N c =? 0) = false) by (apply Z.eqb_neq; lia).
      assert (Ib12 : in_bounds m (Z.to_N (Z.of_N c) + 12) (N.of_nat 4) = true)
        by (unfold in_bounds; apply N.leb_le; cbn [N.of_nat Pos.of_succ_nat]; lia).
      assert (Ib0 : in_bounds m (Z.to_N (Z.of_N c) + 0) (N.of_nat 4) = true)
        by (unfold in_bounds; apply N.leb_le; cbn [N.of_nat Pos.of_succ_nat]; lia).
      set (ls := Z.of_nat (String.length s)).
      assert (Ld : le_Z (read_bytes (mem_bytes m) (Z.to_N (Z.of_N c) + 12) 4) = ls).
      { replace (Z.to_N (Z.of_N c) + 12)%N with (c + 8 + 4)%N by lia. exact Hy3. }
      assert (Wls : wrap I32 ls = ls) by (rewrite <- Ld; apply WasmRows.wrap_ld4').
      assert (Wn : wrap I64 (n + ls) = n + ls) by (apply wrap_small64; destruct Hy2 as [Hin _]; unfold inb in Hin; unfold ls; lia).
      assert (WM : wrap I64 (2 ^ 32 - 1) = 2 ^ 32 - 1) by reflexivity.
      assert (WL : wrap I32 (le_Z (read_bytes (mem_bytes m) (Z.to_N (Z.of_N c) + 0) 4)) = Z.of_N (ldN (mem_bytes m) c)).
      { rewrite N.add_0_r, N2Z.id. unfold ldN. rewrite Z2N.id by apply WasmRows.ld_nonneg. apply WasmRows.wrap_ld4'. }
      assert (Wn0 : wrap I64 n = n) by (apply wrap_small64; lia).
      assert (Wls64 : wrap I64 ls = ls) by (apply wrap_small64; destruct Hy2 as [Hin _]; unfold inb in Hin; unfold ls; lia).
      cbn [step]. unfold j1_body at 1. unfold JL. gj. rewrite Ec. gj. rewrite ?Ld. gj. rewrite ?Wls. gj. rewrite ?Wn. gj.
      assert (EJ : Z.of_nat (List.length (jbytes (GS s :: l))) = ls + Z.of_nat (List.length (jbytes l))).
      { unfold jbytes. cbn [gstrs flat_map]. rewrite length_app, list_byte_of_string_length. unfold ls. lia. }
      rewrite EJ, Z.add_assoc.
      destruct (Z.ltb_spec (2 ^ 32 - 1) (n + ls)) as [Big|Ok]; gj.
      + replace (n + ls + Z.of_nat (List.length (jbytes l)) <=? 2 ^ 32 - 1) with false by (symmetry; apply Z.leb_gt; lia).
        reflexivity.
      + rewrite ?WL. rewrite exec_S. cbn [seq].
        pose proof (IH (ldN (mem_bytes m) c) l0 (n + ls) p d ln F0 Hc ltac:(unfold ls in *; lia) ltac:(lia)) as E.
        unfold JL in E. rewrite E.
        destruct (n + ls + Z.of_nat (List.length (jbytes l)) <=? 2 ^ 32 - 1); reflexivity.
  Qed.
End Pass1.

Section Pass2.
  Variables (M : wmodule) (gs : list val) (m0 : mem) (hp : N) (p : Z).
  Hypothesis Hhm : (hp <= mem_size m0)%N.
  Hypothesis Hh32 : (hp < 2 ^ 32)%N.
  Hypothesis Hp : Z.of_N hp <= p.

  Lemma j2_loop : forall l c acc l0 n ln F mk, cells (rmem (mem_bytes m0) hp YS) (mem_bytes m0) hp c l ->
    (forall x, (x < hp)%N -> mem_bytes mk x = mem_bytes m0 x) ->
    (forall j, (j < List.length acc)%nat -> mem_bytes mk (Z.to_N p + N.of_nat j)%N = nth j acc x00) ->
    p + Z.of_nat (List.length acc + List.length (jbytes l)) <= Z.of_N (mem_size mk) ->
    p + Z.of_nat (List.length acc + List.length (jbytes l)) < 2 ^ 32 -> (List.length l < F)%nat ->
    exists ln' mk', step M (exec F M) (ILoop None j2_body)
        (mk_state (JL l0 (Z.of_N c) n p (p + Z.of_nat (List.length acc)) ln) gs mk) [] =
      OBranch 0 (mk_state (JL l0 0 n p (p + Z.of_nat (List.length (acc ++ jbytes l))) ln') gs mk') [] /\
      mem_pages mk' = mem_pages mk /\ (forall x, (x < hp)%N -> mem_bytes mk' x = mem_bytes m0 x) /\
      (forall j, (j < List.length (acc ++ jbytes l))%nat -> mem_bytes mk' (Z.to_N p + N.of_nat j)%N = nth j (acc ++ jbytes l) x00).
  Proof.
    induction l as [|y l IH]; intros c acc l0 n ln F mk Hc Hlo Hacc Hsz H32 HF.
    - cbn [cells] in Hc. subst c. exists ln, mk.
      change (Z.of_N 0%N) with 0. cbn [step]. unfold j2_body at 1. unfold JL. gj.
      rewrite app_nil_r. split; [reflexivity |]. auto.
    - cbn [cells] in Hc. destruct Hc as [Hc0 [Hib [Hy Hc]]]. unfold inb, payload in Hib, Hy.
      destruct y as [| | | s | | | | | | |]; cbn [rmem] in Hy; try contradiction.
      destruct Hy as [Hy1 [Hy2 Hy3]]. unfold inb in Hy1.
      destruct F as [|F0]; [lia |]. cbn [List.length] in HF.
      assert (Hp0 : 0 <= p) by lia.
      set (ls := Z.of_nat (String.length s)).
      set (ptr := ldN (mem_bytes m0) (c + 8)).
      assert (EJ : jbytes (GS s :: l) = list_byte_of_string s ++ jbytes l) by reflexivity.
      rewrite EJ, length_app in Hsz, H32. rewrite list_byte_of_string_length in Hsz, H32. fold ls in Hsz, H32.
      assert (Hs : bytes_at m0 (Z.of_N ptr) (list_byte_of_string s)) by (apply (str_at_bytes _ hp); assumption).
      pose proof Hs as [S0 [S1 [S2 S3]]]. rewrite list_byte_of_string_length in S1, S2, S3. fold ls in S1, S2.
      destruct Hy2 as [Hin _]. unfold inb in Hin.
      assert (Rd : forall a, (a + 4 <= hp)%N -> read_bytes (mem_bytes mk) a 4 = read_bytes (mem_bytes m0) a 4).
      { intros a Ha. apply GirWasmProof.read_bytes_ext. intros x Hx. apply Hlo. cbn in Hx. lia. }
      assert (Wc : wrap I32 (Z.of_N c) = Z.of_N c) by (apply wrap_small; lia).
      assert (Ec : (Z.of_N c =? 0) = false) by (apply Z.eqb_neq; lia).
      set (d := p + Z.of_nat (List.length acc)).
      assert (Wd : wrap I32 d = d) by (apply wrap_small; unfold d; lia).
      assert (Ib12 : in_bounds mk (Z.to_N (Z.of_N c) + 12) (N.of_nat 4) = true)
        by (unfold in_bounds; apply N.leb_le; cbn [N.of_nat Pos.of_succ_nat]; lia).
      assert (Ib8 : in_bounds mk (Z.to_N (Z.of_N c) + 8) (N.of_nat 4) = true)
        by (unfold in_bounds; apply N.leb_le; cbn [N.of_nat Pos.of_succ_nat]; lia).
      assert (Ib0 : in_bounds mk (Z.to_N (Z.of_N c) + 0) (N.of_nat 4) = true)
        by (unfold in_bounds; apply N.leb_le; cbn [N.of_nat Pos.of_succ_nat]; lia).
      assert (L12 : le_Z (read_bytes (mem_bytes mk) (Z.to_N (Z.of_N c) + 12) 4) = ls).
      { rewrite Rd by lia. replace (Z.to_N (Z.of_N c) + 12)%N with (c + 8 + 4)%N by lia. exact Hy3. }
      assert (L8 : wrap I32 (le_Z (read_bytes (mem_bytes mk) (Z.to_N (Z.of_N c) + 8) 4)) = Z.of_N ptr).
      { rewrite Rd by lia. rewrite N2Z.id. unfold ptr, ldN. rewrite Z2N.id by apply WasmRows.ld_nonneg. apply WasmRows.wrap_ld4'. }
      assert (L0 : wrap I32 (le_Z (read_bytes (mem_bytes mk) (Z.to_N (Z.of_N c) + 0) 4)) = Z.of_N (ldN (mem_bytes m0) c)).
      { rewrite Rd by lia. rewrite N.add_0_r, N2Z.id. unfold ldN. rewrite Z2N.id by apply WasmRows.ld_nonneg. apply WasmRows.wrap_ld4'. }
      assert (Wls : wrap I32 ls = ls) by (apply wrap_small; lia).
      assert (Wptr : wrap I32 (Z.of_N ptr) = Z.of_N ptr) by (apply wrap_small; lia).
      assert (Wdl : wrap I32 (d + ls) = d + ls) by (apply wrap_small; unfold d; lia).
      assert (Ic1 : in_bounds mk (Z.to_N d) (Z.to_N ls) = true) by (unfold in_bounds; apply N.leb_le; unfold d; lia).
      assert (Ic2 : in_bounds mk (Z.to_N (Z.of_N ptr)) (Z.to_N ls) = true) by (unfold in_bounds; apply N.leb_le; lia).
      assert (Ib0' : in_bounds (mk_mem (copy_bytes (mem_bytes mk) (Z.to_N d) (Z.to_N (Z.of_N ptr)) (Z.to_N ls)) (mem_pages mk))
                       (Z.to_N (Z.of_N c) + 0) (N.of_nat 4) = true)
        by (unfold in_bounds, mem_size in *; cbn [mem_pages]; exact Ib0).
      assert (L0' : wrap I32 (le_Z (read_bytes (copy_bytes (mem_bytes mk) (Z.to_N d) (Z.to_N (Z.of_N ptr)) (Z.to_N ls))
                       (Z.to_N (Z.of_N c) + 0) 4)) = Z.of_N (ldN (mem_bytes m0) c)).
      { rewrite <- L0. f_equal. f_equal. apply GirWasmProof.read_bytes_ext. intros x Hx. unfold copy_bytes.
        replace ((Z.to_N d <=? x)%N && _) with false; [reflexivity |].
        symmetry. apply andb_false_iff. left. apply N.leb_gt. cbn in Hx. unfold d. lia. }
      cbn [step]. unfold j2_body at 1. unfold JL. gj. rewrite Ec. gj. rewrite ?L12. gj. rewrite ?Wls, ?L8, ?Wd. gj. rewrite ?Wls. gj.
      rewrite ?L0. rewrite exec_S. cbn [seq].
      set (mk1 := mk_mem (copy_bytes (mem_bytes mk) (Z.to_N d) (Z.to_N (Z.of_N ptr)) (Z.to_N ls)) (mem_pages mk)).
      assert (Lo1 : forall x, (x < hp)%N -> mem_bytes mk1 x = mem_bytes m0 x).
      { intros x Hx. cbn [mk1 mem_bytes]. unfold copy_bytes.
        replace ((Z.to_N d <=? x)%N && _) with false by (symmetry; apply andb_false_iff; left; apply N.leb_gt; unfold d; lia).
        apply Hlo. exact Hx. }
      assert (Acc1 : forall j, (j < List.length (acc ++ list_byte_of_string s))%nat ->
                mem_bytes mk1 (Z.to_N p + N.of_nat j)%N = nth j (acc ++ list_byte_of_string s) x00).
      { intros j Hj. rewrite length_app, list_byte_of_string_length in Hj. cbn [mk1 mem_bytes].
        destruct (Nat.ltb_spec j (List.length acc)) as [J1|J1].
        - unfold copy_bytes. rewrite app_nth1 by exact J1.
          replace ((Z.to_N d <=? Z.to_N p + N.of_nat j)%N && _) with false
            by (symmetry; apply andb_false_iff; left; apply N.leb_gt; unfold d; lia).
          apply Hacc. exact J1.
        - rewrite app_nth2 by exact J1.
          replace (Z.to_N p + N.of_nat j)%N with (Z.to_N d + N.of_nat (j - List.length acc))%N by (unfold d; lia).
          rewrite WasmSortV.copy_bytes_in by lia.
          rewrite Hlo by lia. rewrite N2Z.id.
          replace (ptr + N.of_nat (j - List.length acc))%N with (Z.to_N (Z.of_N ptr) + N.of_nat (j - List.length acc))%N by lia.
          apply S3. lia. }
      destruct (IH (ldN (mem_bytes m0) c) (acc ++ list_byte_of_string s) l0 n ls F0 mk1 Hc Lo1 Acc1
                  ltac:(unfold mk1; rewrite length_app, list_byte_of_string_length; unfold mem_size, ls in *; cbn [mem_pages]; lia)
                  ltac:(rewrite length_app, list_byte_of_string_length; unfold ls in *; lia) ltac:(lia))
        as [ln' [mk' [E [Pg' [Lo' Acc']]]]].
      exists ln', mk'.
      assert (Ed : d + ls = p + Z.of_nat (List.length (acc ++ list_byte_of_string s)))
        by (unfold d; rewrite length_app, list_byte_of_string_length; lia).
      rewrite Ed. unfold JL in E. rewrite E. rewrite <- app_assoc in *.
      split; [reflexivity |]. split; [rewrite Pg'; reflexivity |]. auto.
  Qed.
End Pass2.

Lemma cells_head : forall R m lim c l, cells R m lim c l -> c = 0%N \/ (c + 8 <= lim)%N.
Proof. intros R m lim c [|x l] H; cbn [cells] in H; [left; exact H | right; destruct H as [_ [H _]]; unfold inb, payload in H; exact H]. Qed.

Section JoinCall.
  Variables (M : wmodule) (ka kj : nat).
  Hypothesis Halloc : alloc_ok M ka.
  Hypothesis Hkj : nth_error (wm_funcs M) kj = Some (f_join ka).

  (** Joining the strings of the list at [c] (cells and strings below the
      arena top): a trap, or their bytes one after another in a fresh
      string above the old top. *)
  Theorem join_call : forall F (s : state) st c l hp g',
    s_globals s = V32 hp :: g' -> GirWasm.arena (s_globals s) (s_mem s) (Z.to_N hp) -> 0 <= hp < 2 ^ 32 ->
    cells (rmem (mem_bytes (s_mem s)) (Z.to_N hp) YS) (mem_bytes (s_mem s)) (Z.to_N hp) c l -> (List.length l + 2 < F)%nat ->
    let o := step M (exec (S F) M) (ICall kj) s (V32 (Z.of_N c) :: st) in
    o = OTrap \/
    exists q hp' m', o = ONormal (mk_state (s_locals s) (V32 hp' :: g') m')
        (V32 (Z.of_nat (List.length (jbytes l))) :: V32 q :: st) /\
      bytes_at m' q (jbytes l) /\ hp <= q /\ q + Z.of_nat (List.length (jbytes l)) <= hp' /\
      hp' <= Z.of_N (mem_size m') /\ hp' < 2 ^ 32 /\
      (mem_pages m' <= max_pages)%N /\ agree_below (Z.to_N hp) (s_mem s) m'.
  Proof.
    intros F [locs gs m] st c l hp g' Hg Har Hhp Hc HF o. subst o. cbn [s_globals s_mem s_locals] in *. subst gs. to_app1.
    pose proof Har as Har0. destruct Har0 as [g0 [Eg0 [Hle [H8 [H32 Hpg]]]]].
    assert (Hc32 : (c < 2 ^ 32)%N) by (destruct (cells_head _ _ _ _ _ Hc); lia).
    assert (Wc : wrap I32 (Z.of_N c) = Z.of_N c) by (apply wrap_small; lia).
    cbn [step]. rewrite Hkj.
    cbn [f_join fn_params fn_results fn_locals fn_body Datatypes.length Nat.leb firstn rev
         List.app args_ok vt_eqb typeof andb skipn call_locals map default_val mkval s_globals s_mem].
    rewrite ?Wc, ?wrap0. try change (wrap I64 0) with 0.
    destruct F as [|F']; [lia |]. rewrite exec_S.
    change [V32 (Z.of_N c); V32 0; V64 0; V32 0; V32 0; V32 0] with (JL (Z.of_N c) 0 0 0 0 0).
    unfold JL at 1. gj. fold (JL (Z.of_N c) (Z.of_N c) 0 0 0 0).
    unfold j1blk. rewrite step_block, seq1.
    rewrite (j1_loop M (V32 hp :: g') m (Z.to_N hp) Hle H32 l c (Z.of_N c) 0 0 0 0 (S F') Hc ltac:(lia) ltac:(lia)).
    destruct (0 + Z.of_nat (List.length (jbytes l)) <=? 2 ^ 32 - 1) eqn:Hn; [| fin_app1; left; reflexivity].
    apply Z.leb_le in Hn.
    cbn [block_out bt_arity Nat.leb Datatypes.length firstn List.app seq].
    rewrite Z.add_0_l in Hn |- *.
    set (n := Z.of_nat (List.length (jbytes l))) in *.
    assert (Wn : wrap I32 n = n) by (apply wrap_small; unfold n in *; lia).
    unfold j_rest.
    change (ILocalGet 2 :: IWrap :: ICall ka :: ?r) with ([ILocalGet 2; IWrap] ++ ICall ka :: r).
    rewrite seq_app.
    match goal with |- context [seq ?e (ICall ?k :: ?r)] => remember (seq e (ICall k :: r)) as REST eqn:HR end.
    unfold JL. gj. rewrite ?Wn. subst REST. cbn [seq].
    pose proof (Halloc F' (mk_state (JL (Z.of_N c) 0 n 0 0 0) (V32 hp :: g') m)
                [] n hp g' eq_refl Har Hhp ltac:(unfold n in *; lia)) as Hal.
    unfold alloc_res in Hal.
    destruct Hal as [Et | [q [hp' [m' [Ea [Q1 [Q2 [Q3 [Q4 [Pg [Ag Sz]]]]]]]]]]].
    { unfold JL in Et. rewrite Et. fin_app1. left. reflexivity. }
    unfold JL in Ea. rewrite Ea. cbn [s_locals s_mem].
    assert (Wq : wrap I32 q = q) by (apply wrap_small; lia).
    gj. fold (JL (Z.of_N c) (Z.of_N c) n q q 0).
    unfold j2blk. rewrite step_block, seq1.
    destruct (j2_loop M (V32 hp' :: g') m (Z.to_N hp) q Hle H32 ltac:(lia) l c [] (Z.of_N c) n 0 (S F') m' Hc
                ltac:(intros x Hx; apply Ag; exact Hx) ltac:(intros j Hj; cbn in Hj; lia)
                ltac:(cbn [List.length]; unfold n in *; lia) ltac:(cbn [List.length]; unfold n in *; lia) ltac:(lia))
      as [ln' [mk [E2 [Pg2 [Lo2 Acc2]]]]].
    unfold JL in E2 |- *. replace (q + Z.of_nat (List.length (@nil byte))) with q in E2 by (cbn; lia).
    rewrite E2. cbn [List.app] in Acc2 |- *. fold n.
    cbn [block_out bt_arity Nat.leb Datatypes.length firstn List.app seq]. unfold JL. gj. rewrite ?Wn.
    fin_app1. right. exists q, hp', mk. split; [reflexivity |].
    assert (Smk : mem_size mk = mem_size m') by (unfold mem_size; rewrite Pg2; reflexivity).
    split; [| split; [lia | split; [unfold n in *; lia | split; [rewrite Smk; lia | split; [lia |]]]]].
    - split; [lia |]. split; [rewrite Smk; unfold n in *; lia |]. split; [unfold n in *; lia |].
      intros j Hj. apply Acc2. exact Hj.
    - split; [rewrite Pg2; exact Pg |].
      split; [| rewrite Smk; exact Sz].
      intros x Hx. rewrite Lo2 by lia. reflexivity.
  Qed.
  (** The footprint companion exposes the result address without changing
      [join_call]'s postcondition. *)
  Theorem join_call_origin : forall F (s : state) st c l hp g' s' p n,
    s_globals s = V32 hp :: g' -> GirWasm.arena (s_globals s) (s_mem s) (Z.to_N hp) -> 0 <= hp < 2 ^ 32 ->
    cells (rmem (mem_bytes (s_mem s)) (Z.to_N hp) YS) (mem_bytes (s_mem s)) (Z.to_N hp) c l ->
    (List.length l + 2 < F)%nat ->
    step M (exec (S F) M) (ICall kj) s (V32 (Z.of_N c) :: st) =
      ONormal s' (V32 n :: V32 p :: st) -> (Z.to_N hp <= Z.to_N p)%N.
  Proof.
    intros F s st c l hp g' s' p n Hg Har Hhp Hc HF E.
    destruct (join_call F s st c l hp g' Hg Har Hhp Hc HF)
      as [Et | [q [hp' [m' [Eo [Hb [Hq Hr]]]]]]].
    - rewrite Et in E. discriminate.
    - rewrite Eo in E. assert (Ep : q = p) by congruence. subst p. lia.
  Qed.

End JoinCall.

Print Assumptions join_call_origin.
