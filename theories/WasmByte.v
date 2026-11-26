(** A read-only byte table. The unsigned test rejects negative OL indices
    before narrowing to wasm32. The only in-bounds path performs one load;
    neither path calls another function, allocates, or writes memory. *)
From Stdlib Require Import ZArith NArith List Bool String Ascii Lia.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Expr Gir WasmSub WasmPrims WasmShow WasmEscape WasmParse WasmBridge.
Import ListNotations.
Local Open Scope Z_scope.

Definition f_byte_at := mk_func [I32; I32; I64] [I64] []
  [ILocalGet 2; ILocalGet 1; IExtendU; IRel I64 RLtU;
   IIf (Some I64)
     [ILocalGet 0; ILocalGet 2; IWrap; IBin I32 BAdd;
      ILoad I32 (Some (P8, SX_U)) 0; IExtendU]
     [IConst I64 (-1)]].

Definition at_byte (bs : list byte) (i : Z) :=
  if (0 <=? i) && (i <? Z.of_nat (List.length bs))
  then Z_of_byte (nth (Z.to_nat i) bs x00) else -1.

Lemma byte_ascii_value : forall c,
  Z.of_nat (nat_of_ascii c) = Z_of_byte (byte_of_ascii c).
Proof. intros [[] [] [] [] [] [] [] []]; reflexivity. Qed.

Lemma byte_at_spec : forall s i, str_byte s i = at_byte (list_byte_of_string s) i.
Proof.
  intros s. unfold str_byte. rewrite lbs_ascii.
  induction (list_ascii_of_string s) as [|c l IH]; intro i.
  - unfold at_byte. cbn [map List.length byte_l].
    destruct (0 <=? i) eqn:E; [apply Z.leb_le in E | reflexivity].
    cbn [Z.of_nat]. assert (i <? 0 = false) as D by (apply Z.ltb_ge; lia). now rewrite D.
  - cbn [byte_l map]. destruct (i =? 0) eqn:E.
    + apply Z.eqb_eq in E. subst. apply byte_ascii_value.
    + rewrite IH. unfold at_byte. cbn [List.length]. rewrite Nat2Z.inj_succ.
      apply Z.eqb_neq in E. destruct (Z_lt_ge_dec i 0) as [H|H].
      * assert (0 <=? i - 1 = false) as D by (apply Z.leb_gt; lia).
        rewrite D. assert (0 <=? i = false) as D' by (apply Z.leb_gt; lia). now rewrite D'.
      * assert (0 <=? i - 1 = true) as D by (apply Z.leb_le; lia).
        assert (0 <=? i = true) as D' by (apply Z.leb_le; lia).
        rewrite D, D'. cbn [andb].
        replace (i - 1 <? Z.of_nat (List.length (map byte_of_ascii l)))
          with (i <? Z.succ (Z.of_nat (List.length (map byte_of_ascii l))))
          by (symmetry; apply Bool.eq_true_iff_eq; rewrite !Z.ltb_lt; lia).
        replace (Z.to_nat i) with (S (Z.to_nat (i - 1))) by lia. reflexivity.
Qed.

Lemma at_byte_range : forall bs i, -1 <= at_byte bs i <= 255.
Proof.
  intros. unfold at_byte. pose proof (Z_of_byte_bound (nth (Z.to_nat i) bs x00)).
  destruct (_ && _); lia.
Qed.

Theorem byte_at_call : forall M k, nth_error (wm_funcs M) k = Some f_byte_at ->
  forall F s st p bs i, bytes_at (s_mem s) p bs -> in_range i = true -> (2 <= F)%nat ->
  step M (exec F M) (ICall k) s
    (V64 (wrap I64 i) :: V32 (Z.of_nat (List.length bs)) :: V32 p :: st) =
  ONormal s (V64 (wrap I64 (at_byte bs i)) :: st).
Proof.
  intros M k Hk F [locs gs m] st p bs i B R HF. cbn [s_mem] in B.
  pose proof B as [P0 [P1 [End At]]]. pose proof (in_range_62 _ R) as Ri.
  set (n := Z.of_nat (List.length bs)) in *.
  assert (Wn : wrap I32 n = n) by (apply wrap_small; unfold n in *; lia).
  assert (Wp : wrap I32 p = p) by (apply wrap_small; lia).
  assert (T : (wrap I64 i <? n) = ((0 <=? i) && (i <? n))).
  { destruct (Z_lt_ge_dec i 0) as [Neg|Pos].
    - assert (0 <=? i = false) as D by (apply Z.leb_gt; lia). rewrite D.
      apply Z.ltb_ge. unfold wrap, modulus, width. rewrite Z.mod_eq by lia.
      assert (i / 2 ^ 64 = -1) as Q by (symmetry; apply Z.div_unique with (r := i + 2^64); lia).
      rewrite Q. unfold n in *. lia.
    - rewrite wrap_small64 by lia. assert (0 <=? i = true) as D by (apply Z.leb_le; lia).
      now rewrite D. }
  cbn [step]. rewrite Hk.
  cbn [f_byte_at fn_params fn_results fn_locals fn_body Datatypes.length Nat.leb firstn rev
       List.app args_ok vt_eqb typeof andb skipn call_locals map default_val mkval s_globals s_mem].
  assert (Wn64 : wrap I64 n = n) by (apply wrap_small64; unfold n in *; lia).
  destruct F as [|[|F]]; try lia. rewrite exec_S. ge. rewrite T.
  unfold at_byte. fold n. destruct ((0 <=? i) && (i <? n)) eqn:E.
  - apply andb_true_iff in E as [I0 I1]. apply Z.leb_le in I0. apply Z.ltb_lt in I1.
    assert (Wi : wrap I64 i = i) by (apply wrap_small64; lia).
    assert (Wi32 : wrap I32 i = i) by (apply wrap_small; unfold n in *; lia).
    assert (Wpi : wrap I32 (p+i) = p+i) by (apply wrap_small; unfold n in *; lia).
    assert (Ib : in_bounds m (Z.to_N (p+i)+0) (N.of_nat 1) = true)
      by (unfold in_bounds; apply N.leb_le; unfold n in *; lia).
    set (b := nth (Z.to_nat i) bs x00).
    assert (Eb : mem_bytes m (Z.to_N (p+i)+0)%N = b).
    { replace (Z.to_N (p+i)+0)%N with (Z.to_N p + N.of_nat (Z.to_nat i))%N by lia.
      apply At. unfold n in *; lia. }
    ge. rewrite Eb, Z.mul_0_r, Z.add_0_r, wrap_byte'. ge.
    assert (Wb : wrap I64 (Z_of_byte b) = Z_of_byte b) by (apply wrap_small64; pose proof (Z_of_byte_bound b); lia).
    now rewrite ?wrap_byte', ?Wb.
  - ge. reflexivity.
Qed.
