(** * WasmAppendPShow: the number piece of [WasmAppendP.f_append_p], run

    [show_p]: the sign, then the digit count of the magnitude [n] from its
    comparisons with the powers of ten ([cnt_code]), then the digits
    backwards from the cursor plus the count ([dig_body]), [n / 10] by a
    multiplication and a shift when [n < 2^31] ([div_fast]: exact for every
    [n < 2^32], [magic_div]), by an i64 division otherwise. The bytes are
    [Expr.show_int]'s ([WasmShow.show_int_digits]). *)

From Stdlib Require Import ZArith NArith List Bool String Ascii Lia.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Expr Gir WasmSub GirWasm GirWasmBench WasmPrims WasmArena WasmShow.
From OC Require Import WasmBridge WasmAppendP WasmAppendPRun.
Import ListNotations.

Local Open Scope Z_scope.

(** ** Digits *)

Lemma magic_div : forall x, 0 <= x < 2 ^ 32 -> x * 3435973837 / 34359738368 = x / 10.
Proof.
  intros x Hx. pose proof (Z.div_mod x 10 ltac:(lia)) as E. pose proof (Z.mod_pos_bound x 10 ltac:(lia)) as R.
  set (q := x / 10) in *. set (r := x mod 10) in *.
  assert (Hq : 0 <= q < 429496730) by (unfold q; split; [apply Z.div_pos | apply Z.div_lt_upper_bound]; lia).
  symmetry. apply Z.div_unique with (2 * q + r * 3435973837); lia.
Qed.

Lemma dd_app : forall f n acc, dec_digits f n acc = dec_digits f n [] ++ acc.
Proof.
  induction f as [|f IH]; intros n acc; [reflexivity |].
  rewrite !dec_digits_S. destruct (n <? z_ten); [reflexivity |].
  rewrite (IH _ (_ :: acc)), (IH _ [_]). rewrite <- app_assoc. reflexivity.
Qed.

Fixpoint ge_cnt (ps : list Z) (n : Z) : Z :=
  match ps with [] => 0 | p :: r => (if p <=? n then 1 else 0) + ge_cnt r n end.

Lemma ge_cnt_small : forall K p n, n < p -> 0 < p -> ge_cnt (pw K p) n = 0.
Proof.
  induction K as [|K IH]; intros p n Hn Hp; [reflexivity |]. cbn [pw ge_cnt].
  rewrite IH by lia. destruct (Z.leb_spec p n); lia.
Qed.

Lemma ge_cnt_div : forall K p n, 0 < p -> 0 <= n -> ge_cnt (pw K (10 * p)) n = ge_cnt (pw K p) (n / 10).
Proof.
  induction K as [|K IH]; intros p n Hp Hn; [reflexivity |]. cbn [pw ge_cnt].
  rewrite IH by lia. f_equal.
  destruct (Z.leb_spec (10 * p) n); destruct (Z.leb_spec p (n / 10)); try reflexivity.
  - exfalso. assert (p <= n / 10) by (apply Z.div_le_lower_bound; lia). lia.
  - exfalso. pose proof (Z.mul_div_le n 10 ltac:(lia)). lia.
Qed.

(** The digit count by comparisons. *)
Lemma cnt_digits : forall K f n, (K <= f)%nat -> 0 <= n < 10 ^ Z.of_nat (S K) ->
  Z.of_nat (List.length (dec_digits (S f) n [])) = 1 + ge_cnt (pw K 10) n.
Proof.
  induction K as [|K IH]; intros f n Hf Hn.
  - rewrite dec_digits_S. cbn in Hn. replace (n <? z_ten) with true by (symmetry; apply Z.ltb_lt; unfold z_ten; lia).
    reflexivity.
  - destruct f as [|f]; [lia |]. rewrite dec_digits_S. cbn [pw ge_cnt].
    destruct (Z.ltb_spec n z_ten) as [Lt|Ge]; unfold z_ten in *.
    + rewrite ge_cnt_small by lia. destruct (Z.leb_spec 10 n); [lia |]. reflexivity.
    + rewrite dd_app, length_app. cbn [List.length]. rewrite Nat2Z.inj_add.
      assert (Hd10 : 0 <= n / 10 < 10 ^ Z.of_nat (S K)).
      { split; [apply Z.div_pos; lia |]. apply Z.div_lt_upper_bound; [lia |].
        rewrite Nat2Z.inj_succ, Z.pow_succ_r in Hn by lia. lia. }
      rewrite (IH f (n / 10)) by (exact Hd10 || lia).
      replace (100) with (10 * 10) by reflexivity. rewrite ge_cnt_div by lia.
      destruct (Z.leb_spec 10 n); [| lia]. lia.
Qed.

Lemma dd_len_le : forall f n, (List.length (dec_digits (S f) n []) <= S f)%nat.
Proof. intros f n. pose proof (dec_digits_len_le f n []). cbn [List.length] in H. lia. Qed.

Lemma dd_len_ge : forall f n, (1 <= List.length (dec_digits (S f) n []))%nat.
Proof. intros f n. pose proof (dec_digits_length f n []). cbn [List.length] in H. lia. Qed.

(** ** The code *)

Section Cnt.
  Variables (M : wmodule) (run : list instr -> state -> list val -> outcome).

  Lemma cnt_go : forall ps P w base d xv t cnt q i ch gs m st c,
    0 <= xv < 2 ^ 63 -> forallb (fun p => (0 <=? p) && (p <? 2 ^ 63)) ps = true -> 0 <= c ->
    c + Z.of_nat (List.length ps) < 2 ^ 32 ->
    seq (step M run) (flat_map (fun p => [get (List.length P + 3); i64 p; IRel I64 RGeU; add32]) ps)
      (mk_state (P ++ SL w base d xv t cnt q i ch) gs m) (V32 c :: st) =
    ONormal (mk_state (P ++ SL w base d xv t cnt q i ch) gs m) (V32 (c + ge_cnt ps xv) :: st).
  Proof.
    induction ps as [|p ps IH]; intros P w base d xv t cnt q i ch gs m st c Hx Hf Hc H32.
    - cbn [flat_map seq ge_cnt]. rewrite Z.add_0_r. reflexivity.
    - cbn [forallb] in Hf. apply andb_true_iff in Hf as [Hp Hf]. apply andb_true_iff in Hp as [Hp0 Hp1].
      apply Z.leb_le in Hp0. apply Z.ltb_lt in Hp1. cbn [List.length] in H32.
      cbn [flat_map]. rewrite seq_app.
      assert (Wx : wrap I64 xv = xv) by (apply wrap_small64; lia).
      assert (Wp : wrap I64 p = p) by (apply wrap_small64; lia).
      assert (Wc : wrap I32 c = c) by (apply wrap_small; lia).
      assert (Wc1 : wrap I32 (c + 1) = c + 1) by (apply wrap_small; lia).
      assert (Wc0 : wrap I32 (c + 0) = c + 0) by (apply wrap_small; lia).
      unfold get, i64, add32. ap_red.
      cbn [ge_cnt]. destruct (Z.leb_spec p xv); ap_red.
      + pose proof (IH P w base d xv t cnt q i ch gs m st (c + 1) Hx Hf ltac:(lia) ltac:(lia)) as E.
        unfold SL, get, i64, add32 in E. rewrite E. replace (c + (1 + ge_cnt ps xv)) with (c + 1 + ge_cnt ps xv) by lia. reflexivity.
      + pose proof (IH P w base d xv t cnt q i ch gs m st (c + 0) Hx Hf ltac:(lia) ltac:(lia)) as E.
        unfold SL, get, i64, add32 in E. rewrite E. replace (c + (0 + ge_cnt ps xv)) with (c + 0 + ge_cnt ps xv) by lia. reflexivity.
  Qed.

  Lemma div_fast_run : forall P w base d xv t cnt q i ch gs m st, 0 <= xv < 2 ^ 31 ->
    seq (step M run) (div_fast (List.length P + 3)) (mk_state (P ++ SL w base d xv t cnt q i ch) gs m) st =
      ONormal (mk_state (P ++ SL w base d xv t cnt q i ch) gs m) (V64 (xv / 10) :: st).
  Proof.
    intros P w base d xv t cnt q i ch gs m st Hx.
    assert (Wx : wrap I64 xv = xv) by (apply wrap_small64; lia).
    assert (Wk : wrap I64 3435973837 = 3435973837) by reflexivity.
    assert (W35 : wrap I64 35 = 35) by reflexivity.
    assert (Wm : wrap I64 (xv * 3435973837) = xv * 3435973837) by (apply wrap_small64; lia).
    assert (Wd : wrap I64 (xv / 10) = xv / 10)
      by (apply wrap_small64; split; [apply Z.div_pos | apply Z.div_lt_upper_bound]; lia).
    unfold div_fast, get, i64. ap_red.
    change (35 mod width I64) with 35. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 35) with 34359738368.
    rewrite magic_div by lia. rewrite Wd. reflexivity.
  Qed.

  Lemma div_slow_run : forall P w base d xv t cnt q i ch gs m st, 0 <= xv < 2 ^ 63 ->
    seq (step M run) (div_slow (List.length P + 3)) (mk_state (P ++ SL w base d xv t cnt q i ch) gs m) st =
      ONormal (mk_state (P ++ SL w base d xv t cnt q i ch) gs m) (V64 (xv / 10) :: st).
  Proof.
    intros P w base d xv t cnt q i ch gs m st Hx.
    assert (Wx : wrap I64 xv = xv) by (apply wrap_small64; lia).
    assert (W10 : wrap I64 10 = 10) by reflexivity.
    assert (Wd : wrap I64 (xv / 10) = xv / 10)
      by (apply wrap_small64; split; [apply Z.div_pos | apply Z.div_lt_upper_bound]; lia).
    unfold div_slow, get, i64. ap_red. reflexivity.
  Qed.
End Cnt.

Section Dig.
  Variables (M : wmodule) (dvf : nat -> list instr) (B : Z).
  Hypothesis HB : B <= 2 ^ 63.
  Hypothesis Hdv : forall run P w base d xv t cnt q i ch gs m st, 0 <= xv < B ->
    seq (step M run) (dvf (List.length P + 3)) (mk_state (P ++ SL w base d xv t cnt q i ch) gs m) st =
      ONormal (mk_state (P ++ SL w base d xv t cnt q i ch) gs m) (V64 (xv / 10) :: st).

  Definition dig1 (n : Z) : byte := byte_of_ascii (digit_char_z (n mod 10)).

  (** One digit. *)
  Lemma dig_iter : forall run P w base d n t cnt qv i ch gs m,
    0 <= n < B -> 1 <= qv -> qv <= Z.of_N (mem_size m) -> qv < 2 ^ 32 ->
    seq (step M run) (dig_body (List.length P + 3) (List.length P + 4) (List.length P + 6) (dvf (List.length P + 3)))
      (mk_state (P ++ SL w base d n t cnt qv i ch) gs m) [] =
    (if n / 10 =? 0 then ONormal else OBranch 0)
      (mk_state (P ++ SL w base d (n / 10) (n / 10) cnt (qv - 1) i ch) gs
         (mk_mem (write_bytes (mem_bytes m) (Z.to_N (qv - 1)) [dig1 n]) (mem_pages m))) [].
  Proof.
    intros run P w base d n t cnt qv i ch gs m Hn Hq Hs H32.
    pose proof (Z.mod_pos_bound n 10 ltac:(lia)) as R.
    assert (Wq : wrap I32 qv = qv) by (apply wrap_small; lia).
    assert (Wq1 : wrap I32 (qv - 1) = qv - 1) by (apply wrap_small; lia).
    assert (Wn : wrap I64 n = n) by (apply wrap_small64; lia).
    assert (Wq10 : wrap I64 (n / 10) = n / 10)
      by (apply wrap_small64; split; [apply Z.div_pos | apply Z.div_lt_upper_bound]; lia).
    assert (W10 : wrap I64 10 = 10) by reflexivity.
    assert (W064 : wrap I64 0 = 0) by reflexivity.
    assert (W48 : wrap I32 48 = 48) by reflexivity.
    pose proof (Z.div_mod n 10 ltac:(lia)) as DM.
    assert (Hq0 : 0 <= n / 10) by (apply Z.div_pos; lia).
    assert (Wm : wrap I64 (n / 10 * 10) = n / 10 * 10) by (apply wrap_small64; lia).
    assert (Wsub : wrap I64 (n - n / 10 * 10) = n mod 10)
      by (replace (n - n / 10 * 10) with (n mod 10) by lia; apply wrap_small64; lia).
    assert (Wd32 : wrap I32 (n mod 10) = n mod 10) by (apply wrap_small; lia).
    assert (Wd48 : wrap I32 (n mod 10 + 48) = n mod 10 + 48) by (apply wrap_small; lia).
    assert (Ib : in_bounds m (Z.to_N (qv - 1) + 0) (N.of_nat 1) = true) by (unfold in_bounds; apply N.leb_le; lia).
    unfold dig_body, get, set, i32, i64, sub32, add32. ap_red.
    rewrite seq_app. pose proof (Hdv run P w base d n t cnt (qv - 1) i ch gs m [] Hn) as E. unfold SL in E. rewrite E.
    ap_red. cbn [le_bytes]. rewrite N.add_0_r.
    replace (byte_of_Z (n mod 10 + 48)) with (dig1 n) by (unfold dig1; symmetry; apply digit_byte; lia).
    destruct (Z.eqb_spec (n / 10) 0) as [Z0|Z0]; ap_red; reflexivity.
  Qed.

  Lemma dig_loop : forall k n P w base d t cnt qv i ch gs m F,
    0 <= n < B -> n < 10 ^ Z.of_nat (S k) ->
    0 <= qv - Z.of_nat (List.length (dec_digits (S k) n [])) -> qv <= Z.of_N (mem_size m) -> qv < 2 ^ 32 -> (k < F)%nat ->
    exists t' m', step M (exec F M) (ILoop None (dig_body (List.length P + 3) (List.length P + 4) (List.length P + 6) (dvf (List.length P + 3))))
        (mk_state (P ++ SL w base d n t cnt qv i ch) gs m) [] =
      ONormal (mk_state (P ++ SL w base d 0 t' cnt (qv - Z.of_nat (List.length (dec_digits (S k) n []))) i ch) gs m') [] /\
      wrote m m' (qv - Z.of_nat (List.length (dec_digits (S k) n []))) (map byte_of_ascii (dec_digits (S k) n [])).
  Proof.
    induction k as [|k IH]; intros n P w base d t cnt qv i ch gs m F Hn Hn10 Hq Hs H32 HF.
    all: match goal with |- context [dec_digits (S ?kk) ?nn []] => pose proof (dd_len_ge kk nn) as L1 end.
    all: cbn [step]; rewrite (dig_iter (exec F M) P w base d n t cnt qv i ch gs m Hn ltac:(lia) Hs H32).
    - cbn in Hn10. assert (Z0 : n / 10 = 0) by (apply Z.div_small; lia). rewrite Z0. cbn [Z.eqb block_out bt_arity Nat.eqb List.length List.app].
      rewrite dec_digits_S. replace (n <? z_ten) with true by (symmetry; apply Z.ltb_lt; unfold z_ten; lia).
      cbn [List.length map]. exists 0, (mk_mem (write_bytes (mem_bytes m) (Z.to_N (qv - 1)) [dig1 n]) (mem_pages m)).
      split; [reflexivity |]. apply wrote_write. lia.
    - destruct (Z.eqb_spec (n / 10) 0) as [Z0|Z0].
      + cbn [block_out bt_arity Nat.eqb List.length List.app].
        assert (Lt : n < 10) by (apply Z.div_small_iff in Z0; lia).
        rewrite dec_digits_S. replace (n <? z_ten) with true by (symmetry; apply Z.ltb_lt; unfold z_ten; lia).
        cbn [List.length map]. rewrite Z0.
        exists 0, (mk_mem (write_bytes (mem_bytes m) (Z.to_N (qv - 1)) [dig1 n]) (mem_pages m)).
        split; [reflexivity |]. apply wrote_write. lia.
      + assert (Ge : 10 <= n) by (destruct (Z.ltb_spec n 10); [rewrite Z.div_small in Z0 by lia; lia | lia]).
        assert (Ed : dec_digits (S (S k)) n [] = dec_digits (S k) (n / 10) [] ++ [digit_char_z (n mod 10)]).
        { rewrite dec_digits_S. replace (n <? z_ten) with false by (symmetry; apply Z.ltb_ge; unfold z_ten; lia).
          unfold z_ten. rewrite dd_app. reflexivity. }
        rewrite Ed in Hq |- *. rewrite length_app in Hq |- *. cbn [List.length] in Hq |- *.
        destruct F as [|F]; [lia |]. rewrite exec_S, seq_one0.
        set (m1 := mk_mem (write_bytes (mem_bytes m) (Z.to_N (qv - 1)) [dig1 n]) (mem_pages m)).
        destruct (IH (n / 10) P w base d (n / 10) cnt (qv - 1) i ch gs m1 F) as [t' [m' [E W]]].
        * split; [apply Z.div_pos; lia | apply Z.le_lt_trans with n; [apply Z.div_le_upper_bound; lia | lia]].
        * apply Z.div_lt_upper_bound; [lia |]. rewrite Nat2Z.inj_succ, Z.pow_succ_r in Hn10 by lia. lia.
        * lia.
        * unfold m1, mem_size in *. cbn [mem_pages]. lia.
        * lia.
        * lia.
        * rewrite E. exists t', m'. rewrite Nat2Z.inj_add.
          replace (qv - (Z.of_nat (List.length (dec_digits (S k) (n / 10) [])) + Z.of_nat 1))
            with (qv - 1 - Z.of_nat (List.length (dec_digits (S k) (n / 10) []))) by lia.
          split; [reflexivity |].
          rewrite map_app. cbn [map]. fold (dig1 n).
          apply wrote_app_back with m1; [lia | | exact W].
          rewrite length_map. replace (qv - 1 - Z.of_nat (List.length (dec_digits (S k) (n / 10) [])) +
                                       Z.of_nat (List.length (dec_digits (S k) (n / 10) []))) with (qv - 1) by lia.
          apply wrote_write. lia.
  Qed.

  Lemma dig_code_run : forall K F P w base d1 n t cnt q i ch gs m,
    (K <= 18)%nat -> forallb (fun p => (0 <=? p) && (p <? 2 ^ 63)) (pw K 10) = true ->
    0 <= n < B -> n < 10 ^ Z.of_nat (S K) -> 0 <= d1 -> d1 + 19 <= Z.of_N (mem_size m) -> d1 + 19 < 2 ^ 32 ->
    (19 <= F)%nat ->
    exists t' cnt' q' m', seq (step M (exec F M))
        (dig_code (List.length P + 2) (List.length P + 3) (List.length P + 4) (List.length P + 5) (List.length P + 6) K (dvf (List.length P + 3)))
        (mk_state (P ++ SL w base d1 n t cnt q i ch) gs m) [] =
      ONormal (mk_state (P ++ SL w base (d1 + Z.of_nat (List.length (dec_digits 19 n []))) 0 t' cnt' q' i ch) gs m') [] /\
      wrote m m' d1 (map byte_of_ascii (dec_digits 19 n [])).
  Proof.
    intros K F P w base d1 n t cnt q i ch gs m HK Hpw Hn Hn10 Hd Hs H32 HF.
    assert (Hn19 : n < 10 ^ Z.of_nat 19).
    { apply Z.lt_le_trans with (10 ^ Z.of_nat (S K)); [exact Hn10 | apply Z.pow_le_mono_r; lia]. }
    pose proof (cnt_digits K 18 n ltac:(lia) ltac:(lia)) as C.
    pose proof (dd_len_le 18 n) as Lle. pose proof (dd_len_ge 18 n) as Lge.
    set (L := Z.of_nat (List.length (dec_digits 19 n []))) in *.
    assert (Lpw : forall K', List.length (pw K' 10) = K').
    { intros K'. generalize 10. induction K' as [|K' IH]; intros p; cbn; [reflexivity | rewrite IH; reflexivity]. }
    unfold dig_code, cnt_code. rewrite <- app_assoc. rewrite seq_app.
    assert (W1 : wrap I32 1 = 1) by reflexivity.
    assert (Wd : wrap I32 d1 = d1) by (apply wrap_small; lia).
    assert (WL : wrap I32 L = L) by (apply wrap_small; lia).
    assert (WdL : wrap I32 (d1 + L) = d1 + L) by (apply wrap_small; lia).
    cbn [seq step exec_basic mkval]. unfold i32. cbn [seq step exec_basic mkval]. rewrite W1.
    rewrite seq_app.
    rewrite (cnt_go M (exec F M) (pw K 10) P w base d1 n t cnt q i ch gs m [] 1) by (try lia; exact Hpw || (rewrite Lpw; lia)).
    rewrite <- C. fold L.
    remember (ILoop None (dig_body (List.length P + 3) (List.length P + 4) (List.length P + 6) (dvf (List.length P + 3)))) as LOOP eqn:HL.
    unfold get, set, add32. ap_red. subst LOOP.
    destruct (dig_loop 18 n P w base (d1 + L) t L (d1 + L) i ch gs m F Hn Hn19 ltac:(fold L; lia) ltac:(lia) ltac:(lia) ltac:(lia))
      as [t' [m' [E W]]].
    fold L in E, W. replace (d1 + L - L) with d1 in E, W by lia.
    unfold SL in E. rewrite E. cbn [seq].
    exists t', L, d1, m'. split; [reflexivity | exact W].
  Qed.
End Dig.

Section Show.
  Variable M : wmodule.

  (** The magnitude's digits, by the fast or the slow division. *)
  Lemma show_tail : forall F P w base d1 n t cnt q i ch gs m,
    0 <= n <= 2 ^ 62 -> 0 <= d1 -> d1 + 19 <= Z.of_N (mem_size m) -> d1 + 19 < 2 ^ 32 -> (19 <= F)%nat ->
    exists t' cnt' q' m', seq (step M (exec F M))
       [get (List.length P + 3); i64 (2 ^ 31); IRel I64 RLtU;
        IIf None (dig_code (List.length P + 2) (List.length P + 3) (List.length P + 4) (List.length P + 5)
                    (List.length P + 6) 9 (div_fast (List.length P + 3)))
                 (dig_code (List.length P + 2) (List.length P + 3) (List.length P + 4) (List.length P + 5)
                    (List.length P + 6) 18 (div_slow (List.length P + 3)))]
       (mk_state (P ++ SL w base d1 n t cnt q i ch) gs m) [] =
     ONormal (mk_state (P ++ SL w base (d1 + Z.of_nat (List.length (dec_digits 19 n []))) 0 t' cnt' q' i ch) gs m') [] /\
     wrote m m' d1 (map byte_of_ascii (dec_digits 19 n [])).
  Proof.
    intros F P w base d1 n t cnt q i ch gs m Hn Hd Hs H32 HF.
    assert (Wn : wrap I64 n = n) by (apply wrap_small64; lia).
    assert (W31 : wrap I64 (2 ^ 31) = 2 ^ 31) by reflexivity.
    unfold get, i64. ap_red.
    destruct (Z.ltb_spec n (2 ^ 31)) as [Lt|Ge]; ap_red.
    - destruct (dig_code_run M div_fast (2 ^ 31) ltac:(lia) (div_fast_run M) 9 F P w base d1 n t cnt q i ch gs m
                  ltac:(lia) eq_refl ltac:(lia) ltac:(cbn; lia) Hd Hs H32 HF) as [t' [cnt' [q' [m' [E W]]]]].
      unfold SL in E. rewrite E. ap_red. exists t', cnt', q', m'. split; [reflexivity | exact W].
    - destruct (dig_code_run M div_slow (2 ^ 63) ltac:(lia) (div_slow_run M) 18 F P w base d1 n t cnt q i ch gs m
                  ltac:(lia) eq_refl ltac:(lia) ltac:(cbn; lia) Hd Hs H32 HF) as [t' [cnt' [q' [m' [E W]]]]].
      unfold SL in E. rewrite E. ap_red. exists t', cnt', q', m'. split; [reflexivity | exact W].
  Qed.

  Lemma show_piece : forall F P pk z w base d x t cnt q i ch gs m,
    nth_error P pk = Some (V64 (wrap I64 z)) -> in_range z = true ->
    0 <= d -> d + 20 <= Z.of_N (mem_size m) -> d + 20 < 2 ^ 32 -> (19 <= F)%nat ->
    pdone (seq (step M (exec F M))
             (show_p pk (List.length P + 2) (List.length P + 3) (List.length P + 4) (List.length P + 5) (List.length P + 6))
             (mk_state (P ++ SL w base d x t cnt q i ch) gs m) [])
      P w base d gs m (list_byte_of_string (show_int z)).
  Proof.
    intros F P pk z w base d x t cnt q i ch gs m Hp Hr Hd Hs H32 HF.
    pose proof (in_range_62 z Hr) as Hz.
    rewrite (show_int_digits z Hz).
    unfold show_p.
    remember [get (List.length P + 3); i64 (2 ^ 31); IRel I64 RLtU;
              IIf None (dig_code (List.length P + 2) (List.length P + 3) (List.length P + 4) (List.length P + 5)
                          (List.length P + 6) 9 (div_fast (List.length P + 3)))
                       (dig_code (List.length P + 2) (List.length P + 3) (List.length P + 4) (List.length P + 5)
                          (List.length P + 6) 18 (div_slow (List.length P + 3)))] as TL eqn:HT.
    assert (W064 : wrap I64 0 = 0) by reflexivity.
    assert (Sz : signed I64 (wrap I64 z) = z) by (apply signed_wrap64; lia).
    assert (S0 : signed I64 0 = 0) by reflexivity.
    unfold get, set, i32, i64, add32. ap_red. rewrite Sz, S0.
    destruct (Z.ltb_spec z 0) as [Neg|Pos].
    - assert (Wd : wrap I32 d = d) by (apply wrap_small; lia).
      assert (Wd1 : wrap I32 (d + 1) = d + 1) by (apply wrap_small; lia).
      assert (W45 : wrap I32 45 = 45) by reflexivity.
      assert (Wneg : wrap I64 (0 - wrap I64 z) = - z) by (apply neg_wrap64; lia).
      assert (Wz' : wrap I64 (- z) = - z) by (apply wrap_small64; lia).
      assert (Ib : in_bounds m (Z.to_N d + 0) (N.of_nat 1) = true) by (unfold in_bounds; apply N.leb_le; lia).
      ap_red. cbn [le_bytes]. rewrite N.add_0_r. subst TL.
      set (m1 := mk_mem (write_bytes (mem_bytes m) (Z.to_N d) [byte_of_Z 45]) (mem_pages m)).
      destruct (show_tail F P w base (d + 1) (- z) t cnt q i ch gs m1 ltac:(lia) ltac:(lia)
                  ltac:(rewrite (wrote_size m m1 d [byte_of_Z 45] (wrote_write m d _ Hd)); lia) ltac:(lia) HF) as [t' [cnt' [q' [m' [E W]]]]].
      unfold SL in E. rewrite E. ap_red.
      rewrite Z.abs_neq by lia.
      exists 0, t', cnt', q', i, ch, m'.
      cbn [List.length List.app]. rewrite ?length_app, ?length_map.
      replace (d + Z.of_nat (S (List.length (dec_digits 19 (- z) [])))) with (d + 1 + Z.of_nat (List.length (dec_digits 19 (- z) []))) by lia.
      split; [reflexivity |].
      change (byte_of_ascii "-"%char :: map byte_of_ascii (dec_digits 19 (- z) [])) with ([byte_of_Z 45] ++ map byte_of_ascii (dec_digits 19 (- z) [])).
      apply wrote_app with m1; [lia | apply wrote_write; lia | exact W].
    - assert (Wz : wrap I64 z = z) by (apply wrap_small64; lia).
      ap_red. subst TL.
      destruct (show_tail F P w base d z t cnt q i ch gs m ltac:(lia) Hd ltac:(lia) ltac:(lia) HF) as [t' [cnt' [q' [m' [E W]]]]].
      unfold SL in E. rewrite E. ap_red.
      rewrite Z.abs_eq by lia.
      exists 0, t', cnt', q', i, ch, m'. rewrite ?app_nil_l, ?length_map. split; [reflexivity | exact W].
  Qed.
End Show.
