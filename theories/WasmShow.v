(** * WasmShow: decimal printing of an integer ([OShow])

    [show(z : i64) -> (ptr, len)]: allocates a 20-byte buffer (19 digits and
    a sign: every GIR integer, [|z| < 2^62], has at most 19 digits), writes
    the digits backwards from its end ([n rem 10], [n / 10] until [n] is 0),
    then a ['-'] for a negative [z], and returns the used tail of the buffer.
    The theorem: its bytes are [Expr.show_int z]'s. Carries the provisional
    [alloc_ok] (WasmArena). *)

From Stdlib Require Import ZArith NArith List Bool String Ascii Lia.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Order Expr WasmSub WasmPrims WasmArena.
From OC Require GirWasm.
Import ListNotations.

Local Open Scope Z_scope.

(** Locals: 0 z, 1 q (the buffer), 2 pos, 3 n (the magnitude left), 4 neg. *)
Definition show_loop : list instr := [
  ILocalGet 2; IConst I32 1; IBin I32 BSub; ILocalSet 2;
  ILocalGet 1; ILocalGet 2; IBin I32 BAdd;
  ILocalGet 3; IConst I64 10; IBin I64 BRemU; IWrap; IConst I32 48; IBin I32 BAdd;
  IStore I32 (Some P8) 0;
  ILocalGet 3; IConst I64 10; IBin I64 BDivU; ILocalTee 3;
  IConst I64 0; IRel I64 RNe; IBrIf 0].

Definition show_set : list instr := [
  ILocalSet 1;
  IConst I32 20; ILocalSet 2;
  ILocalGet 0; IConst I64 0; IRel I64 RLtS; ILocalSet 4;
  ILocalGet 4; IIf None [IConst I64 0; ILocalGet 0; IBin I64 BSub; ILocalSet 3] [ILocalGet 0; ILocalSet 3]].

Definition show_end : list instr := [
  ILocalGet 4;
  IIf None [ILocalGet 2; IConst I32 1; IBin I32 BSub; ILocalSet 2;
            ILocalGet 1; ILocalGet 2; IBin I32 BAdd; IConst I32 45; IStore I32 (Some P8) 0] [];
  ILocalGet 1; ILocalGet 2; IBin I32 BAdd; IConst I32 20; ILocalGet 2; IBin I32 BSub].

Definition show_pre : list instr := [IConst I32 20].

Definition f_show (ka : nat) : func :=
  mk_func [I64] [I32; I32] [I32; I32; I64; I32]
    (show_pre ++ [ICall ka] ++ show_set ++ [ILoop None show_loop] ++ show_end).

(** ** Digits *)

Lemma digit_byte : forall d, 0 <= d < 10 -> byte_of_Z (d + 48) = byte_of_ascii (digit_char_z d).
Proof.
  intros d Hd.
  assert (d = 0 \/ d = 1 \/ d = 2 \/ d = 3 \/ d = 4 \/ d = 5 \/ d = 6 \/ d = 7 \/ d = 8 \/ d = 9) as D by lia.
  repeat destruct D as [D|D]; subst; reflexivity.
Qed.

Lemma list_byte_of_string_list_ascii : forall l,
  list_byte_of_string (string_of_list_ascii l) = map byte_of_ascii l.
Proof. induction l as [|c l IH]; cbn; [reflexivity | f_equal; exact IH]. Qed.

Lemma list_byte_of_string_cons : forall c s,
  list_byte_of_string (String c s) = byte_of_ascii c :: list_byte_of_string s.
Proof. reflexivity. Qed.

Lemma show_int_digits : forall z, - 2 ^ 62 <= z < 2 ^ 62 ->
  list_byte_of_string (show_int z) =
  (if z <? 0 then [byte_of_ascii "-"%char] else []) ++ map byte_of_ascii (dec_digits 19 (Z.abs z) []).
Proof.
  intros z Hz. unfold show_int.
  destruct z as [|p|p].
  - reflexivity.
  - unfold show_pos. replace (Z.pos p <? dec_bound) with true
      by (symmetry; apply Z.ltb_lt; unfold dec_bound; lia).
    rewrite list_byte_of_string_list_ascii. reflexivity.
  - unfold show_pos. replace (Z.pos p <? dec_bound) with true
      by (symmetry; apply Z.ltb_lt; unfold dec_bound; lia).
    rewrite list_byte_of_string_cons, list_byte_of_string_list_ascii. reflexivity.
Qed.


Lemma wrap_small64 : forall z, 0 <= z < 2 ^ 64 -> wrap I64 z = z.
Proof. intros z H. unfold wrap, modulus, width. apply Z.mod_small. exact H. Qed.

(** [l] at address [a]. *)
Definition buf_at (m : mem) (a : N) (l : list byte) : Prop :=
  forall j, (j < List.length l)%nat -> mem_bytes m (a + N.of_nat j)%N = nth j l x00.

Lemma dec_digits_S : forall f n acc,
  dec_digits (S f) n acc =
  if n <? z_ten then digit_char_z (n mod 10) :: acc
  else dec_digits f (n / 10) (digit_char_z (n mod 10) :: acc).
Proof.
  intros f n acc. cbn [dec_digits]. change z_ten with 10.
  unfold Z.div, Z.modulo. destruct (Z.div_eucl n 10); reflexivity.
Qed.

Lemma dec_digits_length : forall k n acc, (List.length acc < List.length (dec_digits (S k) n acc))%nat.
Proof.
  induction k as [|k IH]; intros n acc; rewrite dec_digits_S.
  - destruct (n <? z_ten); [cbn; lia |]. cbn. lia.
  - destruct (n <? z_ten); [cbn; lia |].
    specialize (IH (n / 10) (digit_char_z (n mod 10) :: acc)). cbn [List.length] in IH. lia.
Qed.

Ltac gos := repeat (progress (
  cbn [seq step exec_basic nth_error as_t eval_rel eval_bin WasmSub.bool_val set_val typeof vt_eqb
       block_out bt_arity with_locals with_mem mkval s_locals s_mem s_globals List.app
       Z.eqb Z.ltb Z.leb Z.compare Pos.compare Pos.compare_cont Nat.eqb Nat.leb negb
       Datatypes.length firstn call_out mem_pages mem_bytes andb exec_store access_width
       option_map fst snd le_bytes];
  rewrite ?wrap_wrap, ?wrap1, ?wrap0;
  repeat match goal with H : wrap _ _ = _ |- _ => rewrite H end;
  repeat match goal with H : in_bounds _ _ _ = true |- _ => rewrite H end)).

Lemma write1 : forall f a b x,
  write_bytes f a [b] x = if (x =? a)%N then b else f x.
Proof.
  intros f a b x. unfold write_bytes. cbn [List.length].
  destruct (N.eqb_spec x a) as [->|E].
  - rewrite N.leb_refl. cbn. replace (a <? a + 1)%N with true by (symmetry; apply N.ltb_lt; lia).
    rewrite N.sub_diag. reflexivity.
  - destruct ((a <=? x)%N && (x <? a + N.of_nat 1)%N) eqn:C; [| reflexivity].
    exfalso. apply andb_true_iff in C as [C1 C2]. apply N.leb_le in C1. apply N.ltb_lt in C2. lia.
Qed.

Section Show.
  Variables (M : wmodule) (ka : nat).
  Variables (z q : Z) (gs : list val).
  Hypothesis Hq : 0 <= q.
  Hypothesis Hq20 : q + 20 < 2 ^ 32.

  Definition sstate (pos n : Z) (neg : Z) (mm : mem) : state :=
    mk_state [V64 (wrap I64 z); V32 q; V32 pos; V64 n; V32 neg] gs mm.

  (** The loop: from [pos], with the bytes of [acc] at [q + pos], writes the
      digits of [n] before them. *)
  Lemma show_loop_spec : forall k n pos acc neg mm F,
    0 <= n < 10 ^ Z.of_nat (S k) -> n < 2 ^ 63 ->
    Z.of_nat (S k) <= pos <= 20 -> pos + Z.of_nat (List.length acc) <= 20 ->
    q + 20 <= Z.of_N (mem_size mm) ->
    buf_at mm (Z.to_N (q + pos)) (map byte_of_ascii acc) -> (k < F)%nat ->
    exists pos' mm',
      step M (exec F M) (ILoop None show_loop) (sstate pos n neg mm) [] = ONormal (sstate pos' 0 neg mm') [] /\
      buf_at mm' (Z.to_N (q + pos')) (map byte_of_ascii (dec_digits (S k) n acc)) /\
      pos' + Z.of_nat (List.length (dec_digits (S k) n acc)) = pos + Z.of_nat (List.length acc) /\
      0 <= pos' /\ agree_below (Z.to_N (q + pos')) mm mm' /\ mem_pages mm' = mem_pages mm /\
      (forall a, (Z.to_N (q + pos) + N.of_nat (List.length acc) <= a)%N -> mem_bytes mm' a = mem_bytes mm a).
  Proof.
    induction k as [|k IH]; intros n pos acc neg mm F Hn Hn63 Hpos Hacc Hsz Hbuf HF.
    all: cbn [step]; unfold show_loop, sstate.
    all: assert (Wp : wrap I32 pos = pos) by (apply wrap_small; lia).
    all: assert (Wp1 : wrap I32 (pos - 1) = pos - 1) by (apply wrap_small; lia).
    all: assert (Wq : wrap I32 q = q) by (apply wrap_small; lia).
    all: assert (Wqp : wrap I32 (q + (pos - 1)) = q + (pos - 1)) by (apply wrap_small; lia).
    all: assert (Wn : wrap I64 n = n) by (apply wrap_small64; lia).
    all: assert (Wd : wrap I64 (n mod 10) = n mod 10) by (apply wrap_small64; pose proof (Z.mod_pos_bound n 10); lia).
    all: assert (Wd32 : wrap I32 (n mod 10) = n mod 10) by (apply wrap_small; pose proof (Z.mod_pos_bound n 10); lia).
    all: assert (Wd48 : wrap I32 (n mod 10 + 48) = n mod 10 + 48) by (apply wrap_small; pose proof (Z.mod_pos_bound n 10); lia).
    all: assert (Wq10 : wrap I64 (n / 10) = n / 10) by (apply wrap_small64; split; [apply Z.div_pos | apply Z.div_lt_upper_bound]; lia).
    all: assert (Wten : wrap I64 10 = 10) by reflexivity.
    all: assert (Ib : in_bounds mm (Z.to_N (q + (pos - 1)) + 0) (N.of_nat 1) = true)
           by (unfold in_bounds; apply N.leb_le; lia).
    all: assert (W48 : wrap I32 48 = 48) by reflexivity.
    all: assert (W064 : wrap I64 0 = 0) by reflexivity.
    all: gos.
    all: set (dg := digit_char_z (n mod 10)).
    all: assert (Hdg : byte_of_Z (n mod 10 + 48) = byte_of_ascii dg)
           by (apply digit_byte; apply Z.mod_pos_bound; lia).
    all: rewrite Hdg.
    all: set (w := (Z.to_N (q + (pos - 1)) + 0)%N).
    all: set (mm1 := {| mem_bytes := write_bytes (mem_bytes mm) w [byte_of_ascii dg]; mem_pages := mem_pages mm |}).
    all: assert (Buf1 : buf_at mm1 (Z.to_N (q + (pos - 1))) (map byte_of_ascii (dg :: acc)))
           by (intros [|j] Hj; cbn [mem_bytes mm1]; rewrite write1;
              [ replace (Z.to_N (q + (pos - 1)) + N.of_nat 0)%N with w by (unfold w; lia);
                rewrite N.eqb_refl; reflexivity
              | cbn [map List.length] in Hj;
                destruct (N.eqb_spec (Z.to_N (q + (pos - 1)) + N.of_nat (S j)) w) as [E|E];
                [ exfalso; unfold w in E; lia
                | replace (Z.to_N (q + (pos - 1)) + N.of_nat (S j))%N with (Z.to_N (q + pos) + N.of_nat j)%N
                    by lia;
                  rewrite Hbuf by (rewrite length_map in *; lia); reflexivity ] ]).
    all: assert (Above1 : forall a, (Z.to_N (q + pos) <= a)%N -> mem_bytes mm1 a = mem_bytes mm a)
           by (intros a Ha; cbn [mem_bytes mm1]; rewrite write1;
               destruct (N.eqb_spec a w); [exfalso; unfold w in *; lia | reflexivity]).
    all: assert (Ag1 : agree_below (Z.to_N (q + (pos - 1))) mm mm1)
           by (split; [intros a Ha; cbn [mem_bytes mm1]; rewrite write1;
                       destruct (N.eqb_spec a w); [exfalso; unfold w in *; lia | reflexivity]
                      | unfold mem_size; cbn [mem_pages mm1]; lia]).
    all: destruct (Z.ltb_spec n 10) as [Lt10|Ge10].
    1, 3: (* the last digit *)
      assert (Z0 : n / 10 = 0) by (apply Z.div_small; lia);
      rewrite Z0; gos;
      exists (pos - 1), mm1;
      rewrite dec_digits_S; replace (n <? z_ten) with true by (symmetry; apply Z.ltb_lt; exact Lt10);
      fold dg;
      split; [reflexivity |];
      split; [exact Buf1 |];
      split; [cbn [List.length]; lia |];
      split; [lia |];
      split; [exact Ag1 |];
      split; [reflexivity |];
      intros a Ha; apply Above1; lia.
    - (* k = 0 and n >= 10: impossible *)
      exfalso. cbn in Hn. lia.
    - (* more digits *)
      assert (Z0 : (n / 10 =? 0) = false) by (apply Z.eqb_neq; intros E; apply Z.div_small_iff in E; lia).
      rewrite Z0. gos.
      destruct F as [|F']; [lia |].
      unfold with_locals, with_mem. cbn [s_globals s_mem s_locals]. rewrite exec_S. cbn [seq].
      destruct (IH (n / 10) (pos - 1) (dg :: acc) neg mm1 F') as [pos'' [mm'' [E [B [L [P [Ag [Pg Ab]]]]]]]].
      + split; [apply Z.div_pos; lia |]. apply Z.div_lt_upper_bound; [lia |].
        rewrite Nat2Z.inj_succ in Hn. rewrite Z.pow_succ_r in Hn by lia. lia.
      + apply Z.lt_le_trans with n; [apply Z.div_lt; lia | lia].
      + rewrite Nat2Z.inj_succ in Hpos. lia.
      + cbn [List.length]. lia.
      + unfold mm1, mem_size in *. cbn [mem_pages]. lia.
      + exact Buf1.
      + lia.
      + unfold sstate, show_loop in E. rewrite E.
        exists pos'', mm''.
        rewrite (dec_digits_S (S k) n acc). replace (n <? z_ten) with false by (symmetry; apply Z.ltb_ge; exact Ge10).
        fold dg.
        split; [reflexivity |]. split; [exact B |].
        split; [cbn [List.length] in L; lia |]. split; [exact P |].
        split.
        * apply agree_below_trans with mm1; [| exact Ag].
          apply agree_below_mono with (Z.to_N (q + (pos - 1))); [| exact Ag1].
          pose proof (dec_digits_length k (n / 10) (dg :: acc)). cbn [List.length] in *. lia.
        * split; [rewrite Pg; reflexivity |].
          intros a Ha. rewrite Ab by (cbn [List.length]; lia). apply Above1. lia.
  Qed.
End Show.

Lemma neg_wrap64 : forall z, - 2 ^ 63 < z < 0 -> wrap I64 (0 - wrap I64 z) = - z.
Proof.
  intros z Hz. unfold wrap, modulus, width.
  assert (E : z mod 2 ^ 64 = z + 2 ^ 64) by (symmetry; apply Z.mod_unique with (-1); lia).
  rewrite E. replace (0 - (z + 2 ^ 64)) with (- z + (-1) * 2 ^ 64) by lia.
  rewrite Z.mod_add by lia. apply Z.mod_small. lia.
Qed.

Lemma dec_digits_len_le : forall k n acc,
  (List.length (dec_digits (S k) n acc) <= S k + List.length acc)%nat.
Proof.
  induction k as [|k IH]; intros n acc; rewrite dec_digits_S.
  - destruct (n <? z_ten); cbn; lia.
  - destruct (n <? z_ten); [cbn; lia |].
    specialize (IH (n / 10) (digit_char_z (n mod 10) :: acc)). cbn [List.length] in IH. lia.
Qed.

Section ShowCall.
  Variables (M : wmodule) (ka ks : nat).
  Hypothesis Halloc : alloc_ok M ka.
  Hypothesis Hks : nth_error (wm_funcs M) ks = Some (f_show ka).

  (** Printing [z]: a trap, or a fresh string holding [Expr.show_int z]
      above the old arena top. (Carries the provisional [alloc_ok].) *)
  Theorem show_call : forall F (s : state) st z hp g',
    s_globals s = V32 hp :: g' -> GirWasm.arena (s_globals s) (s_mem s) (Z.to_N hp) -> 0 <= hp < 2 ^ 32 -> - 2 ^ 62 <= z < 2 ^ 62 -> (20 <= F)%nat ->
    let o := step M (exec (S F) M) (ICall ks) s (V64 (wrap I64 z) :: st) in
    o = OTrap \/
    exists q hp' m', o = ONormal (mk_state (s_locals s) (V32 hp' :: g') m')
        (V32 (Z.of_nat (List.length (list_byte_of_string (show_int z)))) :: V32 q :: st) /\
      bytes_at m' q (list_byte_of_string (show_int z)) /\ hp <= q /\
      q + Z.of_nat (List.length (list_byte_of_string (show_int z))) <= hp' /\ hp' <= Z.of_N (mem_size m') /\ hp' < 2 ^ 32 /\
      (mem_pages m' <= max_pages)%N /\ agree_below (Z.to_N hp) (s_mem s) m'.
  Proof.
    intros F [locs gs m] st z hp g' Hg Har Hhp Hz HF o. subst o. cbn [s_globals s_mem s_locals] in *. subst gs.
    cbn [step]. rewrite Hks.
    cbn [f_show fn_params fn_results fn_locals fn_body Datatypes.length Nat.leb firstn rev
         List.app args_ok vt_eqb typeof andb skipn call_locals map default_val mkval s_globals s_mem].
    rewrite wrap0. destruct F as [|F']; [lia |]. rewrite exec_S, seq_app.
    match goal with
    | |- context [seq ?e ([ICall ?k] ++ ?r)] => remember (seq e ([ICall k] ++ r)) as REST eqn:HR
    | |- context [seq ?e (ICall ?k :: ?r)] => remember (seq e (ICall k :: r)) as REST eqn:HR
    end.
    unfold show_pre. gos. change (wrap I32 20) with 20. subst REST. cbn [seq].
    pose proof (Halloc F' (mk_state [V64 (wrap I64 z); V32 0; V32 0; V64 (wrap I64 0); V32 0] (V32 hp :: g') m)
                [] 20 hp g' eq_refl Har Hhp ltac:(lia)) as Hal.
    unfold alloc_res in Hal.
    destruct Hal as [Et | [q [hp' [m' [Ea [Q1 [Q2 [Q3 [Q4 [Pg [Ag Sz]]]]]]]]]]].
    { left. rewrite Et. reflexivity. }
    rewrite Ea. cbn [s_locals].
    rewrite seq_app.
    match goal with |- context [seq ?e (ILoop None show_loop :: ?r)] =>
      remember (seq e (ILoop None show_loop :: r)) as REST eqn:HR end.
    assert (Wq : wrap I32 q = q) by (apply wrap_small; lia).
    assert (W064 : wrap I64 0 = 0) by reflexivity.
    assert (W20 : wrap I32 20 = 20) by reflexivity.
    assert (Wz : wrap I64 (wrap I64 z) = wrap I64 z) by apply wrap_wrap.
    assert (Sz' : signed I64 (wrap I64 z) = z) by (apply signed_wrap64; lia).
    assert (S0 : signed I64 0 = 0) by reflexivity.
    unfold show_set. gos. rewrite Sz', S0.
    set (D := dec_digits 19 (Z.abs z) []).
    assert (DL : (1 <= List.length D <= 19)%nat).
    { pose proof (dec_digits_length 18 (Z.abs z) []). pose proof (dec_digits_len_le 18 (Z.abs z) []).
      unfold D. cbn [List.length] in *. lia. }
    destruct (Z.ltb_spec z 0) as [Zn|Zn]; gos; cbn [bool_val].
    1: rewrite neg_wrap64 by lia.
    all: subst REST; cbn [seq].
    all: unfold with_locals; cbn [s_globals s_mem s_locals WasmSub.bool_val].
    all: lazymatch goal with |- context [step _ _ (ILoop None show_loop) ?s0 []] =>
           let n0 := eval cbn in (match s_locals s0 with [_; _; _; V64 n; _] => n | _ => 0 end) in
           let ng := eval cbn in (match s_locals s0 with [_; _; _; _; V32 g] => g | _ => 0 end) in
           assert (Hn0 : n0 = Z.abs z) by (first [lia | rewrite Z.abs_eq by lia; apply wrap_small64; lia]);
           destruct (show_loop_spec M z q (V32 hp' :: g') ltac:(lia) ltac:(lia) 18 n0 20 [] ng m' (S F'))
             as [pos' [mm' [E [B [L [P [Ag' [Pg' Ab]]]]]]]] end.
    all: assert (P19 : 2 ^ 63 <= 10 ^ Z.of_nat 19) by (apply Z.leb_le; reflexivity).
    all: try (rewrite Hn0; lia).
    all: try (cbn; lia).
    all: try (unfold mem_size in *; lia).
    all: try (intros j Hj; cbn in Hj; lia).
    all: rewrite Hn0 in B, L; fold D in B, L; cbn [List.length map] in L.
    all: unfold WasmSub.bool_val.
    all: unfold sstate in E; rewrite E; cbn [seq]; unfold show_end.
    all: assert (Wp' : wrap I32 pos' = pos') by (apply wrap_small; lia).
    all: assert (Wqp : wrap I32 (q + pos') = q + pos') by (apply wrap_small; lia).
    all: assert (Szm : (mem_size m' <= mem_size mm')%N) by (destruct Ag' as [_ X]; exact X).
    - (* negative: a sign before the digits *)
      assert (Wp1 : wrap I32 (pos' - 1) = pos' - 1) by (apply wrap_small; lia).
      assert (Wqp1 : wrap I32 (q + (pos' - 1)) = q + (pos' - 1)) by (apply wrap_small; lia).
      assert (Wl : wrap I32 (20 - (pos' - 1)) = 20 - (pos' - 1)) by (apply wrap_small; lia).
      assert (W45 : wrap I32 45 = 45) by reflexivity.
      assert (Ib : in_bounds mm' (Z.to_N (q + (pos' - 1)) + 0) (N.of_nat 1) = true)
        by (unfold in_bounds; apply N.leb_le; unfold mem_size in *; lia).
      gos.
      set (w := (Z.to_N (q + (pos' - 1)) + 0)%N).
      set (mf := {| mem_bytes := write_bytes (mem_bytes mm') w [byte_of_Z 45]; mem_pages := mem_pages mm' |}).
      assert (Hbytes : list_byte_of_string (show_int z) = byte_of_ascii "-"%char :: map byte_of_ascii D).
      { rewrite show_int_digits by lia. replace (z <? 0) with true by (symmetry; apply Z.ltb_lt; lia). reflexivity. }
      assert (Hlen : Z.of_nat (List.length (list_byte_of_string (show_int z))) = 20 - (pos' - 1)).
      { rewrite Hbytes. cbn [List.length]. rewrite length_map. lia. }
      right. exists (q + (pos' - 1)), hp', mf. rewrite Hlen.
      split; [reflexivity |].
      split; [| split; [lia | split; [lia | split; [unfold mf, mem_size in *; cbn [mem_pages]; lia | split; [lia | split; [unfold mf; cbn [mem_pages]; rewrite Pg'; exact Pg |]]]]]].
      + rewrite Hbytes. repeat split; try lia.
        * cbn [List.length]. rewrite length_map. unfold mf, mem_size in *. cbn [mem_pages]. lia.
        * cbn [List.length]. rewrite length_map. lia.
        * intros [|j] Hj; cbn [mf mem_bytes]; rewrite write1.
          -- replace (Z.to_N (q + (pos' - 1)) + N.of_nat 0)%N with w by (unfold w; lia).
             rewrite N.eqb_refl. reflexivity.
          -- destruct (N.eqb_spec (Z.to_N (q + (pos' - 1)) + N.of_nat (S j)) w) as [Ew|Ew];
               [exfalso; unfold w in Ew; lia |].
             cbn [nth]. cbn [List.length] in Hj. rewrite length_map in Hj.
             replace (Z.to_N (q + (pos' - 1)) + N.of_nat (S j))%N with (Z.to_N (q + pos') + N.of_nat j)%N by lia.
             apply B. rewrite length_map. lia.
      + apply agree_below_trans with m'; [split; [exact Ag | cbn [s_mem] in Sz; exact Sz] |].
        apply agree_below_trans with mm'.
        * apply agree_below_mono with (Z.to_N (q + pos')); [lia | exact Ag'].
        * split.
          -- intros a Ha. cbn [mf mem_bytes]. rewrite write1.
             destruct (N.eqb_spec a w); [exfalso; unfold w in *; lia | reflexivity].
          -- unfold mf, mem_size. cbn [mem_pages]. lia.
    - (* non-negative *)
      assert (Wl : wrap I32 (20 - pos') = 20 - pos') by (apply wrap_small; lia).
      gos.
      assert (Hbytes : list_byte_of_string (show_int z) = map byte_of_ascii D).
      { rewrite show_int_digits by lia. replace (z <? 0) with false by (symmetry; apply Z.ltb_ge; lia). reflexivity. }
      assert (Hlen : Z.of_nat (List.length (list_byte_of_string (show_int z))) = 20 - pos').
      { rewrite Hbytes. rewrite length_map. lia. }
      right. exists (q + pos'), hp', mm'. rewrite Hlen.
      split; [reflexivity |].
      split; [| split; [lia | split; [lia | split; [unfold mem_size in *; lia | split; [lia | split; [rewrite Pg'; exact Pg |]]]]]].
      + rewrite Hbytes. repeat split; try lia.
        * rewrite length_map. unfold mem_size in *. lia.
        * rewrite length_map. lia.
        * intros j Hj. apply B. exact Hj.
      + apply agree_below_trans with m'; [split; [exact Ag | cbn [s_mem] in Sz; exact Sz] |].
        apply agree_below_mono with (Z.to_N (q + pos')); [lia | exact Ag'].
  Qed.
End ShowCall.
