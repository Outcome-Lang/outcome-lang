(** * OCharLen: count bytes which do not continue a UTF-8 character.
    This follows [Expr.char_count], including its behavior on arbitrary
    byte strings. No allocation or Unicode decoding is involved. *)
From Stdlib Require Import ZArith NArith List Bool String Ascii Lia.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Order Expr Gir WasmSub WasmPrims WasmArena WasmShow WasmMerge WasmEscape WasmParse.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 20.

Definition cbeg (b : byte) : Z := if Z.land (Z_of_byte b) 192 =? 128 then 0 else 1.
Fixpoint ccount (bs : list byte) : Z :=
  match bs with [] => 0 | b :: bs => cbeg b + ccount bs end.

Lemma cbeg_bound : forall b, 0 <= cbeg b <= 1.
Proof. intros b. unfold cbeg. destruct (Z.land (Z_of_byte b) 192 =? 128); lia. Qed.

Lemma ccount_bound : forall bs, 0 <= ccount bs <= Z.of_nat (List.length bs).
Proof.
  induction bs as [|b bs IH]; cbn [ccount List.length]; [lia |].
  pose proof (cbeg_bound b). rewrite Nat2Z.inj_succ. lia.
Qed.

Lemma cbeg_ascii : forall c,
  Z.of_nat (if cont c then 0 else 1) = cbeg (byte_of_ascii c).
Proof. intros c. destruct c as [[] [] [] [] [] [] [] []]; reflexivity. Qed.

Lemma char_count_bytes : forall s, Z.of_nat (char_count s) = ccount (list_byte_of_string s).
Proof.
  intros s. rewrite lbs_ascii. unfold char_count. generalize (list_ascii_of_string s).
  intros l. induction l as [|c l IH]; [reflexivity |].
  cbn [char_count_l map ccount]. rewrite Nat2Z.inj_add, cbeg_ascii, IH. reflexivity.
Qed.

Lemma wrap_mask192 : forall b, wrap I32 (Z.land (Z_of_byte b) 192) = Z.land (Z_of_byte b) 192.
Proof. destruct b; reflexivity. Qed.

Definition cl_body : list instr :=
  [ILocalGet 2; ILocalGet 1; IRel I32 REq; IBrIf 1;
   ILocalGet 0; ILocalGet 2; IBin I32 BAdd; ILoad I32 (Some (P8, SX_U)) 0;
   IConst I32 192; IBin I32 BAnd; IConst I32 128; IRel I32 RNe;
   ILocalGet 3; IBin I32 BAdd; ILocalSet 3;
   ILocalGet 2; IConst I32 1; IBin I32 BAdd; ILocalSet 2; IBr 0].
Definition f_charlen : func := mk_func [I32; I32] [I64] [I32; I32]
  [IBlock None [ILoop None cl_body]; ILocalGet 3; IExtendU].
Definition CL (pa la i n : Z) : list val := [V32 pa; V32 la; V32 i; V32 n].

Section Loop.
  Variables (M : wmodule) (gs : list val) (m : mem) (pa : Z) (A : list byte).
  Local Notation la := (Z.of_nat (List.length A)).

  Lemma cl_loop : forall k i n F, bytes_at m pa A -> (i + k = List.length A)%nat ->
    0 <= n <= Z.of_nat i -> (k < F)%nat ->
    step M (exec F M) (ILoop None cl_body) (mk_state (CL pa la (Z.of_nat i) n) gs m) [] =
      OBranch 0 (mk_state (CL pa la la (n + ccount (skipn i A))) gs m) [].
  Proof.
    induction k as [|k IH]; intros i n F HA Hk Hn HF;
      pose proof HA as [B0 [B1 [B2 B3]]].
    - assert (Ei : i = List.length A) by lia. subst i. rewrite skipn_all.
      cbn [ccount]. rewrite Z.add_0_r.
      assert (Wl : wrap I32 la = la) by (apply wrap_small; lia).
      cbn [step]. unfold cl_body at 1. unfold CL. ge. rewrite Z.eqb_refl. ge. reflexivity.
    - assert (Hi : (i < List.length A)%nat) by lia.
      assert (Wl : wrap I32 la = la) by (apply wrap_small; lia).
      assert (Wi : wrap I32 (Z.of_nat i) = Z.of_nat i) by (apply wrap_small; lia).
      assert (Wi1 : wrap I32 (Z.of_nat i + 1) = Z.of_nat i + 1) by (apply wrap_small; lia).
      assert (Ne : (Z.of_nat i =? la) = false) by (apply Z.eqb_neq; lia).
      assert (Wpi : wrap I32 (pa + Z.of_nat i) = pa + Z.of_nat i) by (apply wrap_small; lia).
      assert (Wpa : wrap I32 pa = pa) by (apply wrap_small; lia).
      assert (Wn : wrap I32 n = n) by (apply wrap_small; lia).
      assert (Ib : in_bounds m (Z.to_N (pa + Z.of_nat i) + 0) (N.of_nat 1) = true)
        by (unfold in_bounds; apply N.leb_le; lia).
      set (b := nth i A x00).
      assert (Eb : mem_bytes m (Z.to_N (pa + Z.of_nat i) + 0)%N = b).
      { replace (Z.to_N (pa + Z.of_nat i) + 0)%N with (Z.to_N pa + N.of_nat i)%N by lia. apply B3. exact Hi. }
      assert (Sk : skipn i A = b :: skipn (S i) A).
      { unfold b. clear -Hi. revert A Hi. induction i as [|i IH]; intros [|x A] H; cbn in *; try lia; [reflexivity |].
        apply IH. lia. }
      pose proof (cbeg_bound b) as Hb.
      assert (Wb : wrap I32 (cbeg b) = cbeg b) by (apply wrap_small; lia).
      assert (Wnb : wrap I32 (cbeg b + n) = cbeg b + n) by (apply wrap_small; lia).
      assert (W192 : wrap I32 192 = 192) by reflexivity.
      assert (W128 : wrap I32 128 = 128) by reflexivity.
      cbn [step]. unfold cl_body at 1. unfold CL. ge. rewrite Ne. ge.
      rewrite Eb, Z.mul_0_r, Z.add_0_r, wrap_byte'. ge. rewrite wrap_mask192.
      assert (En : (if negb (Z.land (Z_of_byte b) 192 =? 128) then 1 else 0) = cbeg b).
      { unfold cbeg. destruct (Z.land (Z_of_byte b) 192 =? 128); reflexivity. }
      rewrite En. ge.
      destruct F as [|F]; [lia |]. rewrite exec_S. cbn [seq].
      pose proof (IH (S i) (cbeg b + n) F HA ltac:(lia) ltac:(rewrite Nat2Z.inj_succ; lia) ltac:(lia)) as E.
      unfold CL in E. rewrite Nat2Z.inj_succ in E. unfold Z.succ in E. rewrite E.
      rewrite Sk. cbn [ccount].
      replace (cbeg b + n + ccount (skipn (S i) A)) with (n + (cbeg b + ccount (skipn (S i) A))) by lia.
      reflexivity.
  Qed.
End Loop.

Theorem charlen_call : forall M k, nth_error (wm_funcs M) k = Some f_charlen ->
  forall F (s : state) st pa A, bytes_at (s_mem s) pa A -> (List.length A + 1 < F)%nat ->
  step M (exec (S F) M) (ICall k) s (V32 (Z.of_nat (List.length A)) :: V32 pa :: st) =
    ONormal (mk_state (s_locals s) (s_globals s) (s_mem s)) (V64 (wrap I64 (ccount A)) :: st).
Proof.
  intros M k Hk F [locs gs m] st pa A HA HF. cbn [s_globals s_mem s_locals] in *.
  pose proof HA as [B0 [B1 [B2 B3]]].
  assert (Wla : wrap I32 (Z.of_nat (List.length A)) = Z.of_nat (List.length A)) by (apply wrap_small; lia).
  assert (Wpa : wrap I32 pa = pa) by (apply wrap_small; lia).
  cbn [step]. rewrite Hk.
  cbn [f_charlen fn_params fn_results fn_locals fn_body Datatypes.length Nat.leb firstn rev
       List.app args_ok vt_eqb typeof andb skipn call_locals map default_val mkval s_globals s_mem].
  rewrite ?Wla, ?Wpa, ?wrap0. destruct F as [|F]; [lia |]. rewrite exec_S.
  change [V32 pa; V32 (Z.of_nat (List.length A)); V32 0; V32 0] with (CL pa (Z.of_nat (List.length A)) 0 0).
  cbn [seq]. rewrite step_block, seq1.
  pose proof (cl_loop M gs m pa A (List.length A) 0 0 (S F) HA ltac:(lia) ltac:(cbn; lia) ltac:(lia)) as E.
  change (Z.of_nat 0) with 0 in E. rewrite E.
  cbn [skipn ccount] in *. rewrite Z.add_0_l.
  pose proof (ccount_bound A) as Cb.
  assert (Wc : wrap I32 (ccount A) = ccount A) by (apply wrap_small; lia).
  assert (Wc64 : wrap I64 (ccount A) = ccount A) by (apply wrap_small64; lia).
  unfold CL. ge. reflexivity.
Qed.

Timeout 300 Print Assumptions char_count_bytes.
Timeout 300 Print Assumptions cl_loop.
Timeout 300 Print Assumptions charlen_call.
