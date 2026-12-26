(** * WasmParse: [OParseInt] on a string

    [parse_int(pa, la) -> i64] as [Expr.parse_int]: an optional ['-'],
    then the leading decimal digits (0 if none). The magnitude is checked
    before each step ([acc > (int_max + neg - d) / 10] traps).
    The extra unit for negative inputs admits [int_min]. No allocation. *)

From Stdlib Require Import ZArith NArith List Bool String Ascii Lia.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Order Expr Gir WasmSub WasmPrims WasmArena WasmShow WasmMerge WasmEscape GirWasm WasmBridge.
Import ListNotations.

Local Open Scope Z_scope.
Set Default Timeout 20.

(** ** Bytes *)

Fixpoint pd (bs : list byte) (acc : Z) : Z :=
  match bs with
  | [] => acc
  | b :: r => if (48 <=? Z_of_byte b) && (Z_of_byte b <=? 57) then pd r (acc * 10 + (Z_of_byte b - 48)) else acc
  end.

Lemma nat_of_ascii_byte : forall c, Z.of_nat (nat_of_ascii c) = Z_of_byte (byte_of_ascii c).
Proof. intros c. destruct c as [[] [] [] [] [] [] [] []]; reflexivity. Qed.

Lemma parse_digits_pd : forall l acc, parse_digits l acc = pd (map byte_of_ascii l) acc.
Proof.
  induction l as [|c l IH]; intros acc; [reflexivity |].
  cbn [parse_digits map pd]. rewrite <- nat_of_ascii_byte.
  destruct (Nat.leb_spec 48 (nat_of_ascii c)) as [A|A];
    destruct (Nat.leb_spec (nat_of_ascii c) 57) as [B|B]; cbn [andb].
  - assert (E1 : (48 <=? Z.of_nat (nat_of_ascii c)) = true) by (apply Z.leb_le; lia).
    assert (E2 : (Z.of_nat (nat_of_ascii c) <=? 57) = true) by (apply Z.leb_le; lia).
    rewrite E1, E2. cbn [andb]. rewrite IH. f_equal. change z_ten with 10.
    rewrite Nat2Z.inj_sub by lia. lia.
  - assert (E2 : (Z.of_nat (nat_of_ascii c) <=? 57) = false) by (apply Z.leb_gt; lia).
    rewrite E2, andb_false_r. reflexivity.
  - assert (E1 : (48 <=? Z.of_nat (nat_of_ascii c)) = false) by (apply Z.leb_gt; lia).
    rewrite E1. reflexivity.
  - assert (E1 : (48 <=? Z.of_nat (nat_of_ascii c)) = false) by (apply Z.leb_gt; lia).
    rewrite E1. reflexivity.
Qed.

Lemma lbs_ascii : forall s, list_byte_of_string s = map byte_of_ascii (list_ascii_of_string s).
Proof. induction s; cbn; congruence. Qed.

(** [parse_int] on the bytes. *)
Definition pint (bs : list byte) : Z :=
  match bs with
  | b :: r => if Z_of_byte b =? 45 then - pd r 0 else pd bs 0
  | [] => 0
  end.

Lemma parse_int_bytes : forall s, parse_int s = pint (list_byte_of_string s).
Proof.
  intros s. rewrite parse_int_eq. unfold parse_int_ref, pint. rewrite lbs_ascii.
  destruct (list_ascii_of_string s) as [|c l]; [reflexivity |]. cbn [map].
  rewrite !parse_digits_pd.
  replace (Ascii.eqb c "-"%char) with (Z_of_byte (byte_of_ascii c) =? 45); [reflexivity |].
  rewrite <- nat_of_ascii_byte.
  destruct (Ascii.eqb_spec c "-"%char) as [->|N]; [reflexivity |].
  apply Z.eqb_neq. intros E. apply N. rewrite <- (ascii_nat_embedding c).
  assert (E' : nat_of_ascii c = 45%nat) by lia. rewrite E'. reflexivity.
Qed.

Lemma pd_mono : forall bs acc, 0 <= acc -> acc <= pd bs acc.
Proof.
  induction bs as [|b r IH]; intros acc H; cbn [pd]; [lia |].
  destruct ((48 <=? Z_of_byte b) && (Z_of_byte b <=? 57)) eqn:D; [| lia].
  apply andb_true_iff in D as [D1 D2]. apply Z.leb_le in D1, D2.
  specialize (IH (acc * 10 + (Z_of_byte b - 48)) ltac:(lia)). lia.
Qed.

(** ** The code

    Locals: 0 pa, 1 la, 2 i, 3 c (the byte minus 48), 4 neg, 5 d (i64),
    6 acc (i64). *)

Definition pi_body : list instr :=
  [ILocalGet 2; ILocalGet 1; IRel I32 REq; IBrIf 1;
   ILocalGet 0; ILocalGet 2; IBin I32 BAdd; ILoad I32 (Some (P8, SX_U)) 0; IConst I32 48; IBin I32 BSub; ILocalSet 3;
   ILocalGet 3; IConst I32 10; IRel I32 RGeU; IBrIf 1;
   ILocalGet 3; IExtendU; ILocalSet 5;
   ILocalGet 6; IConst I64 int_max; ILocalGet 4; IExtendU; IBin I64 BAdd; ILocalGet 5; IBin I64 BSub; IConst I64 10; IBin I64 BDivU; IRel I64 RGtU;
   IIf None [IUnreachable] [];
   ILocalGet 6; IConst I64 10; IBin I64 BMul; ILocalGet 5; IBin I64 BAdd; ILocalSet 6;
   ILocalGet 2; IConst I32 1; IBin I32 BAdd; ILocalSet 2; IBr 0].

Definition piblk : instr := IBlock None [ILoop None pi_body].

Definition pi_sign : list instr :=
  [ILocalGet 1; IEqz I32;
   IIf None [] [ILocalGet 0; ILoad I32 (Some (P8, SX_U)) 0; IConst I32 45; IRel I32 REq;
                IIf None [IConst I32 1; ILocalSet 4; IConst I32 1; ILocalSet 2] []]].

Definition f_parse_int : func :=
  mk_func [I32; I32] [I64] [I32; I32; I32; I64; I64]
    (pi_sign ++ [piblk; ILocalGet 4; IIf (Some I64) [IConst I64 0; ILocalGet 6; IBin I64 BSub] [ILocalGet 6]]).

Definition PL (pa la i c ng d acc : Z) : list val := [V32 pa; V32 la; V32 i; V32 c; V32 ng; V64 d; V64 acc].

Section Loop.
  Variables (M : wmodule) (gs : list val) (m : mem) (pa : Z) (A : list byte).
  Local Notation la := (Z.of_nat (List.length A)).

  Lemma pi_loop : forall k i c ng d acc F, 0 <= pa -> bytes_at m pa A -> (i + k = List.length A)%nat ->
    0 <= ng <= 1 -> 0 <= acc <= int_max + ng -> (k < F)%nat ->
    step M (exec F M) (ILoop None pi_body) (mk_state (PL pa la (Z.of_nat i) c ng d acc) gs m) [] = OTrap \/
    exists i' c' d', pd (skipn i A) acc <= int_max + ng /\
      step M (exec F M) (ILoop None pi_body) (mk_state (PL pa la (Z.of_nat i) c ng d acc) gs m) [] =
      OBranch 0 (mk_state (PL pa la i' c' ng d' (pd (skipn i A) acc)) gs m) [].
  Proof.
    induction k as [|k IH]; intros i c ng d acc F Hpa HA Hk Hng Hacc HF;
      pose proof HA as [B0 [B1 [B2 B3]]].
    - assert (Ei : i = List.length A) by lia. subst i. right. exists la, c, d.
      rewrite skipn_all. cbn [pd]. split; [unfold int_max in *; lia |].
      assert (Wl : wrap I32 la = la) by (apply wrap_small; lia).
      cbn [step]. unfold pi_body at 1. unfold PL. ge. rewrite ?Wl, Z.eqb_refl. ge. reflexivity.
    - assert (Hi : (i < List.length A)%nat) by lia.
      assert (Wl : wrap I32 la = la) by (apply wrap_small; lia).
      assert (Wi : wrap I32 (Z.of_nat i) = Z.of_nat i) by (apply wrap_small; lia).
      assert (Wi1 : wrap I32 (Z.of_nat i + 1) = Z.of_nat i + 1) by (apply wrap_small; lia).
      assert (Ne : (Z.of_nat i =? la) = false) by (apply Z.eqb_neq; lia).
      assert (Wpi : wrap I32 (pa + Z.of_nat i) = pa + Z.of_nat i) by (apply wrap_small; lia).
      assert (Wpa : wrap I32 pa = pa) by (apply wrap_small; lia).
      assert (Ib : in_bounds m (Z.to_N (pa + Z.of_nat i) + 0) (N.of_nat 1) = true)
        by (unfold in_bounds; apply N.leb_le; lia).
      set (b := nth i A x00).
      assert (Eb : mem_bytes m (Z.to_N (pa + Z.of_nat i) + 0)%N = b).
      { replace (Z.to_N (pa + Z.of_nat i) + 0)%N with (Z.to_N pa + N.of_nat i)%N by lia. apply B3. exact Hi. }
      pose proof (Z_of_byte_bound b) as Bb.
      assert (Sk : skipn i A = b :: skipn (S i) A).
      { unfold b. clear -Hi. revert A Hi. induction i as [|i IH]; intros [|x A] H; cbn in *; try lia; [reflexivity |].
        apply IH. lia. }
      assert (W48 : wrap I32 48 = 48) by reflexivity. assert (W10 : wrap I32 10 = 10) by reflexivity.
      to_app1. cbn [step]. unfold pi_body at 1. unfold PL. ge. rewrite Ne. ge. rewrite Eb, Z.mul_0_r, Z.add_0_r, wrap_byte'.
      ge.
      destruct (Z.leb_spec 48 (Z_of_byte b)) as [L48|L48].
      + assert (Wc : wrap I32 (Z_of_byte b - 48) = Z_of_byte b - 48) by (apply wrap_small; lia).
        rewrite Wc.
        destruct (Z.leb_spec 10 (Z_of_byte b - 48)) as [G10|G10]; ge.
        * (* not a digit: done *)
          fin_app1. right. exists (Z.of_nat i), (Z_of_byte b - 48), d. rewrite Sk. cbn [pd].
          replace (Z_of_byte b <=? 57) with false by (symmetry; apply Z.leb_gt; lia). rewrite andb_false_r.
          split; [lia | reflexivity].
        * (* a digit *)
          set (dg := Z_of_byte b - 48).
          assert (Wd : wrap I32 dg = dg) by (apply wrap_small; unfold dg; lia).
          assert (Wd64 : wrap I64 dg = dg) by (apply wrap_small64; unfold dg; lia).
          assert (Wa : wrap I64 acc = acc) by (apply wrap_small64; unfold int_max in *; lia).
          assert (Wm : wrap I64 int_max = int_max) by reflexivity.
          assert (Wng : wrap I32 ng = ng) by (apply wrap_small; lia).
          assert (Wng64 : wrap I64 ng = ng) by (apply wrap_small64; lia).
          assert (Wlim : wrap I64 (int_max + ng) = int_max + ng) by (apply wrap_small64; unfold int_max; lia).
          assert (Wmd : wrap I64 (int_max + ng - dg) = int_max + ng - dg) by (apply wrap_small64; unfold int_max, dg in *; lia).
          assert (W1064 : wrap I64 10 = 10) by reflexivity.
          assert (Nz : (10 =? 0) = false) by reflexivity.
          assert (D0 : 0 <= (int_max + ng - dg) / 10)
            by (apply Z.div_pos; unfold int_max, dg; lia).
          pose proof (Z.mul_div_le (int_max + ng - dg) 10 ltac:(lia)) as Dle.
          assert (Wq : wrap I64 ((int_max + ng - dg) / 10) = (int_max + ng - dg) / 10)
            by (apply wrap_small64; unfold int_max, dg in *; lia).
          ge. rewrite ?Wd64, ?Wa, ?Wmd. ge.
          destruct (Z.ltb_spec ((int_max + ng - dg) / 10) acc) as [Over|Ok]; ge; [fin_app1; left; reflexivity |].
          assert (Hn : 0 <= acc * 10 + dg <= int_max + ng).
          { split; [unfold dg; lia |]. pose proof (Z.mul_div_le (int_max + ng - dg) 10 ltac:(lia)). unfold int_max, dg in *. lia. }
          assert (Wm10 : wrap I64 (acc * 10) = acc * 10) by (apply wrap_small64; unfold int_max in *; lia).
          assert (Wn : wrap I64 (acc * 10 + dg) = acc * 10 + dg) by (apply wrap_small64; unfold int_max in *; lia).
          ge. rewrite ?Wm10, ?Wn. ge.
          destruct F as [|F]; [lia |]. rewrite exec_S. cbn [seq].
          destruct (IH (S i) dg ng dg (acc * 10 + dg) F Hpa HA ltac:(lia) Hng Hn ltac:(lia)) as [E | [i' [c' [d' [Hr E]]]]].
          -- unfold PL in E. rewrite Nat2Z.inj_succ in E. unfold Z.succ in E. rewrite E. fin_app1. left. reflexivity.
          -- fin_app1. right. exists i', c', d'. rewrite Sk. cbn [pd].
             replace ((48 <=? Z_of_byte b) && (Z_of_byte b <=? 57)) with true
               by (symmetry; apply andb_true_iff; split; apply Z.leb_le; lia).
             fold dg. split; [exact Hr |].
             unfold PL in E. rewrite Nat2Z.inj_succ in E. unfold Z.succ in E. rewrite E. reflexivity.
      + (* below '0': the subtraction wraps past 10 *)
        assert (Wc : wrap I32 (Z_of_byte b - 48) = Z_of_byte b - 48 + 2 ^ 32).
        { unfold wrap, modulus, width. rewrite <- (Z.mod_add _ 1) by lia.
          apply Z.mod_small. lia. }
        rewrite Wc. replace (10 <=? Z_of_byte b - 48 + 2 ^ 32) with true by (symmetry; apply Z.leb_le; lia).
        ge. fin_app1. right. exists (Z.of_nat i), (Z_of_byte b - 48 + 2 ^ 32), d. rewrite Sk. cbn [pd].
        replace (48 <=? Z_of_byte b) with false by (symmetry; apply Z.leb_gt; lia). cbn [andb].
        split; [lia | reflexivity].
  Qed.
End Loop.

Section ParseCall.
  Variables (M : wmodule) (kp : nat).
  Hypothesis Hkp : nth_error (wm_funcs M) kp = Some f_parse_int.

  Lemma pint_range : forall A, (0 <= pint A <= int_max \/ int_min <= pint A <= 0) ->
    in_range (pint A) = true.
  Proof. intros A H. unfold in_range, int_min, int_max in *. apply andb_true_iff. split; apply Z.leb_le; lia. Qed.

  Theorem parse_call : forall F (s : state) st pa A,
    bytes_at (s_mem s) pa A -> (List.length A + 2 < F)%nat ->
    let o := step M (exec (S F) M) (ICall kp) s (V32 (Z.of_nat (List.length A)) :: V32 pa :: st) in
    o = OTrap \/
    (0 <= pint A <= int_max \/ int_min <= pint A <= 0) /\
    o = ONormal (mk_state (s_locals s) (s_globals s) (s_mem s)) (V64 (wrap I64 (pint A)) :: st).
  Proof.
    intros F [locs gs m] st pa A HA HF o. subst o. cbn [s_globals s_mem s_locals] in *. to_app1.
    pose proof HA as [B0 [B1 [B2 B3]]].
    assert (Wla : wrap I32 (Z.of_nat (List.length A)) = Z.of_nat (List.length A)) by (apply wrap_small; lia).
    assert (Wpa : wrap I32 pa = pa) by (apply wrap_small; lia).
    cbn [step]. rewrite Hkp.
    cbn [f_parse_int fn_params fn_results fn_locals fn_body Datatypes.length Nat.leb firstn rev
         List.app args_ok vt_eqb typeof andb skipn call_locals map default_val mkval s_globals s_mem].
    rewrite ?Wla, ?Wpa, ?wrap0. try change (wrap I64 0) with 0.
    destruct F as [|F']; [lia |]. rewrite exec_S.
    change [V32 pa; V32 (Z.of_nat (List.length A)); V32 0; V32 0; V32 0; V64 0; V64 0]
      with (PL pa (Z.of_nat (List.length A)) 0 0 0 0 0).
    rewrite seq_app.
    assert (W45 : wrap I32 45 = 45) by reflexivity.
    assert (W064 : wrap I64 0 = 0) by reflexivity.
    destruct A as [|b r] eqn:EA.
    - (* empty: 0 *)
      cbn [List.length Nat2Z.inj_0]. change (Z.of_nat 0) with 0.
      unfold pi_sign, PL. ge. fold (PL pa 0 0 0 0 0 0).
      unfold piblk. rewrite step_block, seq1.
      destruct (pi_loop M gs m pa [] O O 0 0 0 0 (S F') B0 HA eq_refl ltac:(lia) ltac:(unfold int_max; lia) ltac:(lia))
        as [E | [i' [c' [d' [Hr E]]]]]; cbn [List.length] in E; change (Z.of_nat 0) with 0 in E; rewrite E; [fin_app1; left; reflexivity |].
      cbn [block_out bt_arity Nat.leb Datatypes.length firstn List.app seq].
      cbn [skipn pd] in *. fin_app1. right. split; [cbn; unfold int_max; lia |].
      cbn [pint]. unfold PL. ge. reflexivity.
    - pose proof (B3 O ltac:(cbn; lia)) as Eb. cbn [nth] in Eb. rewrite N.add_0_r in Eb.
      assert (Ib : in_bounds m (Z.to_N pa + 0) (N.of_nat 1) = true)
        by (unfold in_bounds; apply N.leb_le; cbn [List.length] in B1; lia).
      assert (Nz : (Z.of_nat (List.length (b :: r)) =? 0) = false) by (apply Z.eqb_neq; cbn [List.length]; lia).
      cbn [List.length] in Wla, Nz.
      pose proof (Z_of_byte_bound b) as Bb.
      unfold pi_sign, PL. ge. rewrite ?Nz. ge. rewrite N.add_0_r, Eb, Z.mul_0_r, Z.add_0_r, wrap_byte'.
      ge. destruct (Z.eqb_spec (Z_of_byte b) 45) as [Em|Nm]; ge.
      + (* a sign: digits from 1 *)
        fold (PL pa (Z.of_nat (List.length (b :: r))) 1 0 1 0 0).
        unfold piblk. rewrite step_block, seq1.
        destruct (pi_loop M gs m pa (b :: r) (List.length r) 1 0 1 0 0 (S F') B0 HA ltac:(cbn; lia) ltac:(lia)
                    ltac:(unfold int_max; lia) ltac:(cbn [List.length] in HF; lia))
          as [E | [i' [c' [d' [Hr E]]]]]; cbn [List.length] in E; change (Z.of_nat 1) with 1 in E; unfold PL in E; rewrite E; [fin_app1; left; reflexivity |].
        cbn [block_out bt_arity Nat.leb Datatypes.length firstn List.app seq].
        cbn [skipn] in Hr, E |- *.
        pose proof (pd_mono r 0 ltac:(lia)) as Hm.
        assert (Wa : wrap I64 (pd r 0) = pd r 0) by (apply wrap_small64; unfold int_max in *; lia).
        assert (Ep : pint (b :: r) = - pd r 0) by (cbn [pint]; rewrite Em; reflexivity).
        fin_app1. right. split; [rewrite Ep; unfold int_min, int_max in *; lia |].
        unfold PL. ge. rewrite Ep. replace (0 - pd r 0) with (- pd r 0) by lia. reflexivity.
      + fold (PL pa (Z.of_nat (List.length (b :: r))) 0 0 0 0 0).
        unfold piblk. rewrite step_block, seq1.
        destruct (pi_loop M gs m pa (b :: r) (S (List.length r)) 0 0 0 0 0 (S F') B0 HA ltac:(cbn; lia) ltac:(lia)
                    ltac:(unfold int_max; lia) ltac:(cbn [List.length] in HF; lia))
          as [E | [i' [c' [d' [Hr E]]]]]; cbn [List.length] in E; change (Z.of_nat 0) with 0 in E; unfold PL in E; rewrite E; [fin_app1; left; reflexivity |].
        cbn [block_out bt_arity Nat.leb Datatypes.length firstn List.app seq].
        cbn [skipn] in Hr, E |- *.
        pose proof (pd_mono (b :: r) 0 ltac:(lia)) as Hm.
        assert (Ep : pint (b :: r) = pd (b :: r) 0)
          by (cbn [pint]; rewrite (proj2 (Z.eqb_neq _ _) Nm); reflexivity).
        assert (Wa : wrap I64 (pd (b :: r) 0) = pd (b :: r) 0) by (apply wrap_small64; unfold int_max in *; lia).
        fin_app1. right. split; [rewrite Ep; unfold int_min, int_max in *; lia |].
        unfold PL. ge. rewrite Ep, Wa. reflexivity.
  Qed.
End ParseCall.

Timeout 300 Print Assumptions parse_int_bytes.
Timeout 300 Print Assumptions parse_call.

