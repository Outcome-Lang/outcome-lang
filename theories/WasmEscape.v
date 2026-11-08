(** * WasmEscape: HTML escaping of a string ([OEscape])

    [escape(pa, la) -> (q, n)]: one pass over the bytes counts the extra
    length the five rewritten bytes (less than, greater than, ampersand and
    the two quotes) need; a byte at or above
    64 costs one compare, the others a test against a 64-bit mask. When
    there is none, the argument is the result (no allocation, no copy).
    Otherwise one allocation of [la + extra] bytes (a trap past 2^32 - 1)
    and a second pass that stores each byte, or its entity byte by byte.
    The theorem ([escape_call]): the result's bytes are
    [flat_map esc_b] of the argument's, i.e. [Expr.escape]'s
    ([escape_bytes]). Carries the provisional [alloc_ok] (WasmArena). *)

From Stdlib Require Import ZArith NArith List Bool String Ascii Lia.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Order Expr WasmSub WasmPrims WasmArena WasmShow WasmMerge.
From OC Require GirWasm.
Import ListNotations.

Local Open Scope Z_scope.

(** ** Bytes *)

Definition esc_b (b : byte) : list byte :=
  match esc_char (ascii_of_byte b) with Some t => list_byte_of_string t | None => [b] end.

Lemma sola_app : forall a b, string_of_list_ascii (a ++ b) = (string_of_list_ascii a ++ string_of_list_ascii b)%string.
Proof. induction a as [|c a IH]; intros b; cbn; [reflexivity | rewrite IH; reflexivity]. Qed.


Lemma escape_bytes : forall s, list_byte_of_string (escape s) = flat_map esc_b (list_byte_of_string s).
Proof.
  unfold escape, str_rewrite. induction s as [|c s IH]; [reflexivity |].
  change (list_ascii_of_string (String c s)) with (c :: list_ascii_of_string s).
  change (list_byte_of_string (String c s)) with (byte_of_ascii c :: list_byte_of_string s).
  cbn [flat_map]. rewrite sola_app, list_byte_of_string_app, IH. f_equal.
  unfold esc_b. rewrite ascii_of_byte_of_ascii.
  destruct (esc_char c) as [t |]; [rewrite string_of_list_ascii_of_string; reflexivity | reflexivity].
Qed.

(** The rewritten bytes by value. *)
Definition spc_z (v : Z) : bool := (v =? 60) || (v =? 62) || (v =? 38) || (v =? 34) || (v =? 39).

Definition esc_mask : Z := 2 ^ 34 + 2 ^ 38 + 2 ^ 39 + 2 ^ 60 + 2 ^ 62.

Lemma spc_hi : forall v, 64 <= v -> spc_z v = false.
Proof.
  intros v H. unfold spc_z.
  repeat match goal with |- context [?a =? ?b] => destruct (Z.eqb_spec a b); [lia |] end. reflexivity.
Qed.

Lemma spc_lo : forall b, Z_of_byte b < 64 ->
  wrap I32 (Z.land (wrap I32 (wrap I64 (Z.shiftr (wrap I64 esc_mask) (wrap I64 (Z_of_byte b) mod width I64)))) 1) =
  if spc_z (Z_of_byte b) then 1 else 0.
Proof. intros b H. destruct b; vm_compute in H |- *; first [reflexivity | discriminate H]. Qed.

Lemma esc_len_spc : forall b, spc_z (Z_of_byte b) = true ->
  Z.of_nat (List.length (esc_b b)) =
    (if Z_of_byte b =? 60 then 4 else if Z_of_byte b =? 62 then 4 else if Z_of_byte b =? 34 then 6 else 5).
Proof. intros b H. destruct b; vm_compute in H |- *; first [reflexivity | discriminate H]. Qed.

Lemma esc_ent : forall b, spc_z (Z_of_byte b) = true ->
  esc_b b = (if Z_of_byte b =? 60 then map byte_of_Z [38; 108; 116; 59]
             else if Z_of_byte b =? 62 then map byte_of_Z [38; 103; 116; 59]
             else if Z_of_byte b =? 38 then map byte_of_Z [38; 97; 109; 112; 59]
             else if Z_of_byte b =? 34 then map byte_of_Z [38; 113; 117; 111; 116; 59]
             else map byte_of_Z [38; 35; 51; 57; 59]).
Proof. intros b H. destruct b; vm_compute in H |- *; first [reflexivity | discriminate H]. Qed.

Lemma esc_plain : forall b, spc_z (Z_of_byte b) = false -> esc_b b = [b].
Proof. intros b H. destruct b; vm_compute in H |- *; first [reflexivity | discriminate H]. Qed.

Lemma esc_b_len : forall b, (1 <= List.length (esc_b b) <= 6)%nat.
Proof. intros b. destruct b; vm_compute; lia. Qed.

Lemma Z_of_byte_bound : forall b, 0 <= Z_of_byte b < 256.
Proof. intros b. unfold Z_of_byte. pose proof (Byte.to_N_bounded b). lia. Qed.

Lemma byte_of_Z_of_byte : forall b, byte_of_Z (Z_of_byte b) = b.
Proof. intros b. destruct b; reflexivity. Qed.

(** No rewritten byte: the escape is the string. *)
Lemma flat_esc_id : forall l, List.length (flat_map esc_b l) = List.length l -> flat_map esc_b l = l.
Proof.
  induction l as [|b l IH]; intros H; [reflexivity |].
  cbn [flat_map] in *. rewrite length_app in H. cbn [List.length] in H.
  pose proof (esc_b_len b) as Lb.
  assert (Ll : (List.length l <= List.length (flat_map esc_b l))%nat).
  { clear. induction l as [|x l IH]; [cbn; lia |]. cbn [flat_map]. rewrite length_app. pose proof (esc_b_len x). cbn. lia. }
  assert (L1 : List.length (esc_b b) = 1%nat) by lia.
  destruct (spc_z (Z_of_byte b)) eqn:Sp.
  - exfalso. destruct b; vm_compute in Sp, L1; discriminate.
  - rewrite (esc_plain b Sp). cbn [List.app]. f_equal. apply IH. lia.
Qed.

(** ** Writing bytes one by one *)

Fixpoint wseq (f : N -> byte) (a : N) (bs : list byte) : N -> byte :=
  match bs with [] => f | b :: r => wseq (write_bytes f a [b]) (a + 1) r end.

Lemma wseq_spec : forall bs f a x,
  wseq f a bs x = if (a <=? x)%N && (x <? a + N.of_nat (List.length bs))%N then nth (N.to_nat (x - a)) bs x00 else f x.
Proof.
  induction bs as [|b bs IH]; intros f a x.
  - cbn [wseq List.length]. replace ((a <=? x)%N && (x <? a + N.of_nat 0)%N) with false; [reflexivity |].
    symmetry. apply andb_false_iff. destruct (N.leb_spec a x); [right; apply N.ltb_ge; lia | left; reflexivity].
  - cbn [wseq List.length]. rewrite IH. unfold write_bytes. cbn [List.length].
    destruct (N.eqb_spec x a) as [->|E].
    + replace ((a + 1 <=? a)%N && _) with false by (symmetry; apply andb_false_iff; left; apply N.leb_gt; lia).
      rewrite N.leb_refl. replace (a <? a + N.of_nat 1)%N with true by (symmetry; apply N.ltb_lt; lia).
      replace (a <? a + N.of_nat (S (List.length bs)))%N with true by (symmetry; apply N.ltb_lt; lia).
      rewrite N.sub_diag. reflexivity.
    + destruct ((a + 1 <=? x)%N && (x <? a + 1 + N.of_nat (List.length bs))%N) eqn:C.
      * apply andb_true_iff in C as [C1 C2]. apply N.leb_le in C1. apply N.ltb_lt in C2.
        replace ((a <=? x)%N && (x <? a + N.of_nat (S (List.length bs)))%N) with true
          by (symmetry; apply andb_true_iff; split; [apply N.leb_le | apply N.ltb_lt]; lia).
        replace (N.to_nat (x - a)) with (S (N.to_nat (x - (a + 1)))) by lia. reflexivity.
      * replace ((a <=? x)%N && (x <? a + N.of_nat 1)%N) with false
          by (symmetry; apply andb_false_iff; destruct (N.leb_spec a x); [right; apply N.ltb_ge; lia | left; reflexivity]).
        replace ((a <=? x)%N && (x <? a + N.of_nat (S (List.length bs)))%N) with false; [reflexivity |].
        symmetry. apply andb_false_iff in C. apply andb_false_iff.
        destruct C as [C|C]; [apply N.leb_gt in C | apply N.ltb_ge in C].
        -- destruct (N.leb_spec a x); [right; apply N.ltb_ge; lia | left; reflexivity].
        -- right. apply N.ltb_ge. lia.
Qed.

(** ** The code

    Locals: 0 pa, 1 la, 2 i, 3 c (the byte), 4 e (extra length, i64),
    5 q (the result), 6 d (the output cursor), 7 t (the total, i64). *)

Definition spc_code : list instr :=
  [ILocalGet 3; IConst I32 64; IRel I32 RLtU;
   IIf (Some I32) [IConst I64 esc_mask; ILocalGet 3; IExtendU; IBin I64 BShrU; IWrap; IConst I32 1; IBin I32 BAnd]
                  [IConst I32 0]].

Definition ext_code : list instr :=
  [ILocalGet 4;
   ILocalGet 3; IConst I32 60; IRel I32 REq;
   IIf (Some I64) [IConst I64 3]
     [ILocalGet 3; IConst I32 62; IRel I32 REq;
      IIf (Some I64) [IConst I64 3]
        [ILocalGet 3; IConst I32 34; IRel I32 REq;
         IIf (Some I64) [IConst I64 5] [IConst I64 4]]];
   IBin I64 BAdd; ILocalSet 4].

Definition load_c : list instr :=
  [ILocalGet 0; ILocalGet 2; IBin I32 BAdd; ILoad I32 (Some (P8, SX_U)) 0; ILocalSet 3].

Definition next_i : list instr := [ILocalGet 2; IConst I32 1; IBin I32 BAdd; ILocalSet 2; IBr 0].

Definition p1_body : list instr :=
  [ILocalGet 2; ILocalGet 1; IRel I32 REq; IBrIf 1] ++ load_c ++ (spc_code ++ [IIf None ext_code []]) ++ next_i.

Definition p1blk : instr := IBlock None [ILoop None p1_body].

Fixpoint put_go (bs : list Z) (o : N) : list instr :=
  match bs with [] => [] | b :: r => [ILocalGet 6; IConst I32 b; IStore I32 (Some P8) o] ++ put_go r (o + 1) end.

Definition put (bs : list Z) : list instr :=
  put_go bs 0 ++ [ILocalGet 6; IConst I32 (Z.of_nat (List.length bs)); IBin I32 BAdd; ILocalSet 6].

Definition ent_code : list instr :=
  [ILocalGet 3; IConst I32 60; IRel I32 REq;
   IIf None (put [38; 108; 116; 59])
    [ILocalGet 3; IConst I32 62; IRel I32 REq;
     IIf None (put [38; 103; 116; 59])
      [ILocalGet 3; IConst I32 38; IRel I32 REq;
       IIf None (put [38; 97; 109; 112; 59])
        [ILocalGet 3; IConst I32 34; IRel I32 REq;
         IIf None (put [38; 113; 117; 111; 116; 59]) (put [38; 35; 51; 57; 59])]]]].

Definition plain_code : list instr :=
  [ILocalGet 6; ILocalGet 3; IStore I32 (Some P8) 0; ILocalGet 6; IConst I32 1; IBin I32 BAdd; ILocalSet 6].

Definition p2_body : list instr :=
  [ILocalGet 2; ILocalGet 1; IRel I32 REq; IBrIf 1] ++ load_c ++ (spc_code ++ [IIf None ent_code plain_code]) ++ next_i.

Definition p2blk : instr := IBlock None [ILoop None p2_body].

Section Code.
  Variable ka : nat.
  Definition p2_part : list instr :=
    [ILocalGet 7; IWrap; ICall ka; ILocalTee 5; ILocalSet 6; IConst I32 0; ILocalSet 2; p2blk].

  Definition esc_body : list instr :=
    [IConst I32 0; ILocalSet 2; p1blk;
     ILocalGet 1; IExtendU; ILocalGet 4; IBin I64 BAdd; ILocalSet 7;
     ILocalGet 7; IConst I64 (2 ^ 32 - 1); IRel I64 RGtU; IIf None [IUnreachable] [];
     ILocalGet 4; IEqz I64;
     IIf None [ILocalGet 0; ILocalSet 5] p2_part;
     ILocalGet 5; ILocalGet 7; IWrap].

  Definition f_escape : func := mk_func [I32; I32] [I32; I32] [I32; I32; I64; I32; I32; I64] esc_body.
End Code.

Ltac ge := repeat (progress (
  cbn [seq step exec_basic nth_error as_t eval_rel eval_bin WasmSub.bool_val set_val typeof vt_eqb
       block_out bt_arity with_locals with_mem mkval s_locals s_mem s_globals List.app
       Nat.eqb Nat.leb negb Datatypes.length firstn call_out mem_pages mem_bytes andb exec_store exec_load
       access_width option_map fst snd le_bytes read_bytes le_Z
       Z.eqb Pos.eqb Z.ltb Z.leb Z.compare Pos.compare Pos.compare_cont];
  try unfold with_locals; try unfold with_mem; cbn [s_locals s_globals s_mem mem_bytes mem_pages];
  rewrite ?wrap_wrap, ?wrap1, ?wrap0;
  repeat match goal with H : wrap _ _ = _ |- _ => rewrite H end;
  repeat match goal with H : in_bounds _ _ _ = true |- _ => rewrite H end)).

Definition app1 (f : outcome -> Prop) (o : outcome) : Prop := f o.
Ltac to_app1 := match goal with |- ?S = OTrap \/ _ => pattern S; match goal with |- ?f ?S' => change (app1 f S') end end.
Ltac fin_app1 := unfold app1; cbv beta.

Definition EL (pa la i c e q d t : Z) : list val :=
  [V32 pa; V32 la; V32 i; V32 c; V64 e; V32 q; V32 d; V64 t].

(** ** One byte *)

Section Byte.
  Variables (M : wmodule) (run : list instr -> state -> list val -> outcome) (gs : list val).

  Ltac fin_eq := repeat f_equal; lia.
  Ltac evs := repeat match goal with
    | H : ?x = ?k |- context [?x =? ?k] => rewrite (proj2 (Z.eqb_eq x k) H)
    | H : ?x <> ?k |- context [?x =? ?k] => rewrite (proj2 (Z.eqb_neq x k) H)
    end.

  (** Pass 1: the extra length of a byte. *)
  Lemma byte1 : forall b pa la i e q d t mm, 0 <= e < 2 ^ 40 ->
    seq (step M run) (spc_code ++ [IIf None ext_code []]) (mk_state (EL pa la i (Z_of_byte b) e q d t) gs mm) [] =
    ONormal (mk_state (EL pa la i (Z_of_byte b) (e + (Z.of_nat (List.length (esc_b b)) - 1)) q d t) gs mm) [].
  Proof.
    intros b pa la i e q d t mm He.
    pose proof (esc_plain b) as EP. pose proof (esc_len_spc b) as EL1. pose proof (spc_lo b) as SL.
    pose proof (spc_hi (Z_of_byte b)) as SH. pose proof (Z_of_byte_bound b) as Bv.
    set (v := Z_of_byte b) in *.
    assert (Wv : wrap I32 v = v) by (apply wrap_small; lia).
    assert (W64 : wrap I32 64 = 64) by reflexivity.
    assert (W60 : wrap I32 60 = 60) by reflexivity.
    assert (W62 : wrap I32 62 = 62) by reflexivity.
    assert (W34 : wrap I32 34 = 34) by reflexivity.
    assert (W3 : wrap I64 3 = 3) by reflexivity.
    assert (W4 : wrap I64 4 = 4) by reflexivity.
    assert (W5 : wrap I64 5 = 5) by reflexivity.
    assert (Wk : forall k, 0 <= k <= 5 -> wrap I64 (e + k) = e + k) by (intros k Hk; apply wrap_small64; lia).
    assert (We : wrap I64 e = e) by (apply wrap_small64; lia).
    unfold EL, spc_code. ge.
    destruct (Z.ltb_spec v 64) as [Lo|Hi]; ge.
    - rewrite (SL Lo). destruct (spc_z v) eqn:Sp; ge.
      + unfold ext_code. rewrite (EL1 eq_refl). ge.
        destruct (Z.eqb_spec v 60) as [E60|N60]; ge; [rewrite Wk by lia; reflexivity |].
        destruct (Z.eqb_spec v 62) as [E62|N62]; ge; [rewrite Wk by lia; reflexivity |].
        destruct (Z.eqb_spec v 34) as [E34|N34]; ge; rewrite Wk by lia; reflexivity.
      + rewrite (EP eq_refl). cbn [List.length]. rewrite Z.add_0_r. reflexivity.
    - rewrite (EP (SH Hi)). cbn [List.length]. rewrite Z.add_0_r. reflexivity.
  Qed.

  (** Writing [bs] byte by byte from the address in local 6. *)
  Lemma put_go_run : forall bs o L mm st d, nth_error L 6 = Some (V32 d) -> 0 <= d < 2 ^ 32 ->
    (Z.to_N d + o + N.of_nat (List.length bs) <= mem_size mm)%N -> Forall (fun z => 0 <= z < 256) bs ->
    seq (step M run) (put_go bs o) (mk_state L gs mm) st =
    ONormal (mk_state L gs (mk_mem (wseq (mem_bytes mm) (Z.to_N d + o) (map byte_of_Z bs)) (mem_pages mm))) st.
  Proof.
    induction bs as [|z bs IH]; intros o L mm st d Ld Hd Hb Hz.
    - destruct mm. reflexivity.
    - inversion Hz as [|? ? Hz1 Hz2]; subst.
      cbn [put_go List.length map wseq] in *. rewrite seq_app.
      assert (Wd : wrap I32 d = d) by (apply wrap_small; lia).
      assert (Wz : wrap I32 z = z) by (apply wrap_small; lia).
      assert (Ib : in_bounds mm (Z.to_N d + o) (N.of_nat 1) = true) by (unfold in_bounds; apply N.leb_le; lia).
      cbn [seq step exec_basic s_locals]. rewrite Ld. ge.
      rewrite (IH (o + 1)%N L (mk_mem (write_bytes (mem_bytes mm) (Z.to_N d + o) [byte_of_Z z]) (mem_pages mm)) st d Ld Hd)
        by (unfold mem_size in *; cbn [mem_pages]; lia || exact Hz2).
      cbn [mem_bytes mem_pages]. rewrite N.add_assoc. reflexivity.
  Qed.

  (** Pass 2: a byte or its entity written at the cursor. *)
  Lemma byte2 : forall b pa la i e q d t mm, 0 <= d -> (Z.to_N d + N.of_nat (List.length (esc_b b)) <= mem_size mm)%N ->
    d + Z.of_nat (List.length (esc_b b)) < 2 ^ 32 ->
    seq (step M run) (spc_code ++ [IIf None ent_code plain_code]) (mk_state (EL pa la i (Z_of_byte b) e q d t) gs mm) [] =
    ONormal (mk_state (EL pa la i (Z_of_byte b) e q (d + Z.of_nat (List.length (esc_b b))) t) gs
               (mk_mem (wseq (mem_bytes mm) (Z.to_N d) (esc_b b)) (mem_pages mm))) [].
  Proof.
    intros b pa la i e q d t mm Hd Hb H32.
    pose proof (esc_plain b) as EP. pose proof (esc_ent b) as EE. pose proof (spc_lo b) as SL.
    pose proof (spc_hi (Z_of_byte b)) as SH. pose proof (Z_of_byte_bound b) as Bv. pose proof (byte_of_Z_of_byte b) as BZ.
    set (v := Z_of_byte b) in *.
    assert (Wv : wrap I32 v = v) by (apply wrap_small; lia).
    assert (Wd : wrap I32 d = d) by (apply wrap_small; lia).
    assert (W64 : wrap I32 64 = 64) by reflexivity.
    assert (W60 : wrap I32 60 = 60) by reflexivity.
    assert (W62 : wrap I32 62 = 62) by reflexivity.
    assert (W38 : wrap I32 38 = 38) by reflexivity.
    assert (W34 : wrap I32 34 = 34) by reflexivity.
    assert (Plain : esc_b b = [b] ->
      seq (step M run) plain_code (mk_state (EL pa la i v e q d t) gs mm) [] =
      ONormal (mk_state (EL pa la i v e q (d + Z.of_nat (List.length (esc_b b))) t) gs
               (mk_mem (wseq (mem_bytes mm) (Z.to_N d) (esc_b b)) (mem_pages mm))) []).
    { intros E. rewrite E in *. cbn [List.length Z.of_nat Pos.of_succ_nat N.of_nat Pos.of_nat] in *.
      assert (Wd1 : wrap I32 (d + 1) = d + 1) by (apply wrap_small; lia).
      assert (Ib : in_bounds mm (Z.to_N d + 0) (N.of_nat 1) = true) by (unfold in_bounds; apply N.leb_le; cbn; lia).
      unfold plain_code, EL. ge. rewrite BZ, N.add_0_r. reflexivity. }
    assert (Ent : forall zs, esc_b b = map byte_of_Z zs -> Forall (fun z => 0 <= z < 256) zs ->
      seq (step M run) (put zs) (mk_state (EL pa la i v e q d t) gs mm) [] =
      ONormal (mk_state (EL pa la i v e q (d + Z.of_nat (List.length (esc_b b))) t) gs
               (mk_mem (wseq (mem_bytes mm) (Z.to_N d) (esc_b b)) (mem_pages mm))) []).
    { intros zs E Fz. unfold put. rewrite seq_app.
      rewrite E, length_map in *.
      rewrite (put_go_run zs 0 (EL pa la i v e q d t) mm [] d eq_refl ltac:(lia) ltac:(lia) Fz).
      assert (Wl : wrap I32 (Z.of_nat (List.length zs)) = Z.of_nat (List.length zs)) by (apply wrap_small; lia).
      assert (Wdl : wrap I32 (d + Z.of_nat (List.length zs)) = d + Z.of_nat (List.length zs)) by (apply wrap_small; lia).
      unfold EL. ge. rewrite N.add_0_r. reflexivity. }
    unfold EL, spc_code. ge.
    destruct (Z.ltb_spec v 64) as [Lo|Hi]; ge.
    - rewrite (SL Lo). destruct (spc_z v) eqn:Sp; ge.
      + unfold ent_code. ge.
        destruct (Z.eqb_spec v 60) as [E60|N60]; ge.
        { fold (EL pa la i v e q d t). rewrite (Ent [38; 108; 116; 59]); [reflexivity | | repeat constructor; lia].
          rewrite (EE eq_refl). evs. reflexivity. }
        destruct (Z.eqb_spec v 62) as [E62|N62]; ge.
        { fold (EL pa la i v e q d t). rewrite (Ent [38; 103; 116; 59]); [reflexivity | | repeat constructor; lia].
          rewrite (EE eq_refl). evs. reflexivity. }
        destruct (Z.eqb_spec v 38) as [E38|N38]; ge.
        { fold (EL pa la i v e q d t). rewrite (Ent [38; 97; 109; 112; 59]); [reflexivity | | repeat constructor; lia].
          rewrite (EE eq_refl). evs. reflexivity. }
        destruct (Z.eqb_spec v 34) as [E34|N34]; ge.
        { fold (EL pa la i v e q d t). rewrite (Ent [38; 113; 117; 111; 116; 59]); [reflexivity | | repeat constructor; lia].
          rewrite (EE eq_refl). evs. reflexivity. }
        { fold (EL pa la i v e q d t). rewrite (Ent [38; 35; 51; 57; 59]); [reflexivity | | repeat constructor; lia].
          rewrite (EE eq_refl). evs. reflexivity. }
      + fold (EL pa la i v e q d t). rewrite (Plain (EP eq_refl)). reflexivity.
    - fold (EL pa la i v e q d t). rewrite (Plain (EP (SH Hi))). reflexivity.
  Qed.
End Byte.

(** ** The two passes *)

Definition outp (A : list byte) (i : nat) : list byte := flat_map esc_b (firstn i A).

Lemma outp_S : forall A i, (i < List.length A)%nat -> outp A (S i) = outp A i ++ esc_b (nth i A x00).
Proof.
  intros A i H. unfold outp. rewrite (firstn_S_nth A i x00 H), flat_map_app. cbn [flat_map]. rewrite app_nil_r. reflexivity.
Qed.

Lemma outp_len_le : forall A i, (List.length (outp A i) <= 6 * i)%nat.
Proof.
  intros A i. unfold outp. assert (H : (List.length (firstn i A) <= i)%nat) by (rewrite length_firstn; lia).
  revert H. generalize (firstn i A) as l. intros l H.
  assert (G : (List.length (flat_map esc_b l) <= 6 * List.length l)%nat).
  { clear H. induction l as [|b l IH]; [cbn; lia |]. cbn [flat_map List.length]. rewrite length_app.
    pose proof (esc_b_len b). lia. }
  lia.
Qed.

Lemma outp_len_ge : forall A i, (i <= List.length A)%nat -> (i <= List.length (outp A i))%nat.
Proof.
  intros A i H. unfold outp. assert (E : List.length (firstn i A) = i) by (rewrite length_firstn; lia).
  rewrite <- E at 1. generalize (firstn i A) as l. clear.
  induction l as [|b l IH]; [cbn; lia |]. cbn [flat_map List.length]. rewrite length_app. pose proof (esc_b_len b). lia.
Qed.

Lemma outp_mono : forall A i j, (i <= j)%nat -> (List.length (outp A i) <= List.length (outp A j))%nat.
Proof.
  intros A i j H. induction H as [|m H IH]; [lia |].
  destruct (Nat.lt_ge_cases m (List.length A)) as [Hm|Hm].
  - rewrite (outp_S A m Hm), length_app. lia.
  - unfold outp in *. assert (E1 : firstn (S m) A = A) by (apply firstn_all2; lia).
    assert (E2 : firstn m A = A) by (apply firstn_all2; lia). rewrite E1. rewrite E2 in IH. lia.
Qed.

Lemma outp_all : forall A, outp A (List.length A) = flat_map esc_b A.
Proof. intros A. unfold outp. rewrite firstn_all. reflexivity. Qed.

Section Loops.
  Variables (M : wmodule) (gs : list val) (pa : Z) (A : list byte).
  Local Notation la := (Z.of_nat (List.length A)).

  Lemma load_run : forall run mm i c e q d t, 0 <= pa -> pa + la < 2 ^ 32 -> (i < List.length A)%nat -> bytes_at mm pa A ->
    seq (step M run) load_c (mk_state (EL pa la (Z.of_nat i) c e q d t) gs mm) [] =
    ONormal (mk_state (EL pa la (Z.of_nat i) (Z_of_byte (nth i A x00)) e q d t) gs mm) [].
  Proof.
    intros run mm i c e q d t Hpa H32 Hi [B0 [B1 [B2 B3]]].
    assert (Wpi : wrap I32 (pa + Z.of_nat i) = pa + Z.of_nat i) by (apply wrap_small; lia).
    assert (Wpa : wrap I32 pa = pa) by (apply wrap_small; lia).
    assert (Wi : wrap I32 (Z.of_nat i) = Z.of_nat i) by (apply wrap_small; lia).
    assert (Ib : in_bounds mm (Z.to_N (pa + Z.of_nat i) + 0) (N.of_nat 1) = true)
      by (unfold in_bounds; apply N.leb_le; lia).
    unfold load_c, EL. ge.
    replace (Z.to_N (pa + Z.of_nat i) + 0)%N with (Z.to_N pa + N.of_nat i)%N by lia.
    rewrite (B3 i Hi), Z.mul_0_r, Z.add_0_r, wrap_byte'. reflexivity.
  Qed.

  Lemma p1_loop : forall k i c e q d t F mm, 0 <= pa -> pa + la < 2 ^ 32 -> (i + k = List.length A)%nat -> bytes_at mm pa A ->
    e = Z.of_nat (List.length (outp A i)) - Z.of_nat i -> (k < F)%nat ->
    exists c', step M (exec F M) (ILoop None p1_body) (mk_state (EL pa la (Z.of_nat i) c e q d t) gs mm) [] =
      OBranch 0 (mk_state (EL pa la la c' (Z.of_nat (List.length (outp A (List.length A))) - la) q d t) gs mm) [].
  Proof.
    induction k as [|k IH]; intros i c e q d t F mm Hpa H32 Hk Hb He HF.
    - assert (Ei : i = List.length A) by lia. subst i. exists c.
      assert (Wl : wrap I32 la = la) by (apply wrap_small; lia).
      cbn [step]. unfold p1_body at 1. unfold EL. ge. rewrite ?Wl, Z.eqb_refl. ge. subst e. reflexivity.
    - assert (Hi : (i < List.length A)%nat) by lia.
      assert (Wl : wrap I32 la = la) by (apply wrap_small; lia).
      assert (Wi : wrap I32 (Z.of_nat i) = Z.of_nat i) by (apply wrap_small; lia).
      assert (Wi1 : wrap I32 (Z.of_nat i + 1) = Z.of_nat i + 1) by (apply wrap_small; lia).
      assert (Ne : (Z.of_nat i =? la) = false) by (apply Z.eqb_neq; lia).
      pose proof (outp_len_le A i) as Le6. pose proof (outp_len_ge A i ltac:(lia)) as Ge.
      cbn [step]. unfold p1_body at 1. rewrite seq_app.
      unfold EL at 1. ge. rewrite Ne. ge. fold (EL pa la (Z.of_nat i) c e q d t).
      rewrite seq_app, (load_run _ mm i c e q d t Hpa H32 Hi Hb), seq_app.
      rewrite (byte1 M _ gs (nth i A x00) pa la (Z.of_nat i) e q d t mm) by (lia).
      unfold next_i, EL. ge.
      destruct F as [|F]; [lia |]. rewrite exec_S. cbn [seq].
      destruct (IH (S i) (Z_of_byte (nth i A x00)) (Z.of_nat (List.length (outp A (S i))) - Z.of_nat (S i)) q d t F mm
                  Hpa H32 ltac:(lia) Hb eq_refl ltac:(lia)) as [c' E].
      exists c'. unfold EL in E. rewrite Nat2Z.inj_succ in E. unfold Z.succ in E.
      replace (e + (Z.of_nat (List.length (esc_b (nth i A x00))) - 1))
        with (Z.of_nat (List.length (outp A (S i))) - (Z.of_nat i + 1))
        by (rewrite He, (outp_S A i Hi), length_app; lia).
      rewrite E. reflexivity.
  Qed.

  (** Pass 2: the bytes written so far at [q], the argument intact. *)
  Section P2s.
  Variables (m0 : mem) (q : Z).

  Definition P2 (mk : mem) (i : nat) : Prop :=
    mem_pages mk = mem_pages m0 /\ bytes_at mk pa A /\
    (forall j, (j < List.length (outp A i))%nat -> mem_bytes mk (Z.to_N q + N.of_nat j)%N = nth j (outp A i) x00) /\
    (forall x, (x < Z.to_N q)%N -> mem_bytes mk x = mem_bytes m0 x).

  Lemma P2_step : forall mk i, 0 <= pa -> pa + la <= q -> (i < List.length A)%nat -> P2 mk i ->
    let d := q + Z.of_nat (List.length (outp A i)) in
    P2 (mk_mem (wseq (mem_bytes mk) (Z.to_N d) (esc_b (nth i A x00))) (mem_pages mk)) (S i).
  Proof.
    intros mk i Hpa Hq Hi [Pg [Hb [Hw Hf]]] d.
    assert (Hq0 : 0 <= q) by lia.
    set (b := nth i A x00).
    split; [exact Pg |]. split; [| split].
    - destruct Hb as [B0 [B1 [B2 B3]]]. repeat split; try lia.
      + unfold mem_size in *. cbn [mem_pages]. lia.
      + intros j Hj. cbn [mem_bytes]. rewrite wseq_spec.
        replace ((Z.to_N d <=? Z.to_N pa + N.of_nat j)%N && _) with false; [apply B3; exact Hj |].
        symmetry. apply andb_false_iff. left. apply N.leb_gt. unfold d in *. lia.
    - intros j Hj. cbn [mem_bytes]. rewrite wseq_spec. rewrite (outp_S A i Hi) in *. fold b in Hj |- *.
      rewrite length_app in Hj.
      destruct (Nat.ltb_spec j (List.length (outp A i))) as [J1|J1].
      + rewrite app_nth1 by exact J1.
        replace ((Z.to_N d <=? Z.to_N q + N.of_nat j)%N && _) with false; [apply Hw; exact J1 |].
        symmetry. apply andb_false_iff. left. apply N.leb_gt. unfold d. lia.
      + rewrite app_nth2 by exact J1.
        replace ((Z.to_N d <=? Z.to_N q + N.of_nat j)%N && (Z.to_N q + N.of_nat j <? Z.to_N d + N.of_nat (List.length (esc_b b)))%N)
          with true by (symmetry; apply andb_true_iff; split; [apply N.leb_le | apply N.ltb_lt]; unfold d; lia).
        f_equal. unfold d. lia.
    - intros x Hx. cbn [mem_bytes]. rewrite wseq_spec.
      replace ((Z.to_N d <=? x)%N && _) with false; [apply Hf; exact Hx |].
      symmetry. apply andb_false_iff. left. apply N.leb_gt. unfold d. lia.
  Qed.

  Lemma p2_loop : forall k i c e t F mk, 0 <= pa -> pa + la < 2 ^ 32 -> pa + la <= q ->
    q + Z.of_nat (List.length (outp A (List.length A))) < 2 ^ 32 -> (i + k = List.length A)%nat -> P2 mk i ->
    (Z.to_N q + N.of_nat (List.length (outp A (List.length A))) <= mem_size mk)%N -> (k < F)%nat ->
    exists c' mk', step M (exec F M) (ILoop None p2_body)
      (mk_state (EL pa la (Z.of_nat i) c e q (q + Z.of_nat (List.length (outp A i))) t) gs mk) [] =
      OBranch 0 (mk_state (EL pa la la c' e q (q + Z.of_nat (List.length (outp A (List.length A)))) t) gs mk') [] /\
      P2 mk' (List.length A).
  Proof.
    induction k as [|k IH]; intros i c e t F mk Hpa H32 Hq Hq32 Hk H2 Hsz HF.
    - assert (Ei : i = List.length A) by lia. subst i. exists c, mk.
      assert (Wl : wrap I32 la = la) by (apply wrap_small; lia).
      cbn [step]. unfold p2_body at 1. unfold EL. ge. rewrite ?Wl, Z.eqb_refl. ge. split; [reflexivity | exact H2].
    - assert (Hi : (i < List.length A)%nat) by lia.
      assert (Wl : wrap I32 la = la) by (apply wrap_small; lia).
      assert (Wi : wrap I32 (Z.of_nat i) = Z.of_nat i) by (apply wrap_small; lia).
      assert (Wi1 : wrap I32 (Z.of_nat i + 1) = Z.of_nat i + 1) by (apply wrap_small; lia).
      assert (Ne : (Z.of_nat i =? la) = false) by (apply Z.eqb_neq; lia).
      pose proof (outp_S A i Hi) as OS.
      assert (LS : (List.length (outp A (S i)) <= List.length (outp A (List.length A)))%nat)
        by (apply outp_mono; lia).
      rewrite OS, length_app in LS.
      destruct H2 as [Pg [Hb [Hw Hf]]].
      cbn [step]. unfold p2_body at 1. rewrite seq_app.
      unfold EL at 1. ge. rewrite Ne. ge.
      fold (EL pa la (Z.of_nat i) c e q (q + Z.of_nat (List.length (outp A i))) t).
      rewrite seq_app, (load_run _ mk i c e q _ t Hpa H32 Hi Hb), seq_app.
      rewrite (byte2 M _ gs (nth i A x00) pa la (Z.of_nat i) e q _ t mk) by (lia).
      unfold next_i, EL. ge.
      destruct F as [|F]; [lia |]. rewrite exec_S. cbn [seq].
      pose proof (P2_step mk i Hpa Hq Hi (conj Pg (conj Hb (conj Hw Hf)))) as H2'. cbv zeta in H2'.
      destruct (IH (S i) (Z_of_byte (nth i A x00)) e t F _ Hpa H32 Hq Hq32 ltac:(lia) H2'
                  ltac:(unfold mem_size in *; cbn [mem_pages]; lia) ltac:(lia)) as [c' [mk' [E P']]].
      exists c', mk'. unfold EL in E. rewrite Nat2Z.inj_succ in E. unfold Z.succ in E.
      rewrite OS, length_app, Nat2Z.inj_add in E. rewrite Z.add_assoc in E.
      rewrite E. split; [reflexivity | exact P'].
  Qed.
  End P2s.
End Loops.

(** ** The call *)

Section EscCall.
  Variables (M : wmodule) (ka ke : nat).
  Hypothesis Halloc : alloc_ok M ka.
  Hypothesis Hke : nth_error (wm_funcs M) ke = Some (f_escape ka).

  (** Escaping the bytes [A] below the arena top: a trap, or the bytes
      [flat_map esc_b A] at [q] below the new top, nothing below the old
      top changed (the argument itself when nothing needs escaping). *)
  Theorem escape_call : forall F (s : state) st pa A hp g',
    s_globals s = V32 hp :: g' -> GirWasm.arena (s_globals s) (s_mem s) (Z.to_N hp) -> 0 <= hp < 2 ^ 32 ->
    bytes_at (s_mem s) pa A -> pa + Z.of_nat (List.length A) <= hp -> (List.length A + 2 < F)%nat ->
    let o := step M (exec (S F) M) (ICall ke) s (V32 (Z.of_nat (List.length A)) :: V32 pa :: st) in
    o = OTrap \/
    exists q hp' m', o = ONormal (mk_state (s_locals s) (V32 hp' :: g') m')
        (V32 (Z.of_nat (List.length (flat_map esc_b A))) :: V32 q :: st) /\
      bytes_at m' q (flat_map esc_b A) /\ q + Z.of_nat (List.length (flat_map esc_b A)) <= hp' /\ hp <= hp' /\
      hp' <= Z.of_N (mem_size m') /\ hp' < 2 ^ 32 /\
      (mem_pages m' <= max_pages)%N /\ agree_below (Z.to_N hp) (s_mem s) m'.
  Proof.
    intros F [locs gs m] st pa A hp g' Hg Har Hhp HA HAl HF o. subst o. cbn [s_globals s_mem s_locals] in *. subst gs. to_app1.
    pose proof HA as [A0 [A1 [A2 A3]]].
    pose proof Har as Har0. destruct Har0 as [g0 [Eg0 [Hle [H8 [H32 Hpg]]]]].
    set (la := Z.of_nat (List.length A)) in *.
    assert (Wla : wrap I32 la = la) by (apply wrap_small; unfold la in *; lia).
    assert (Wpa : wrap I32 pa = pa) by (apply wrap_small; lia).
    cbn [step]. rewrite Hke.
    cbn [f_escape fn_params fn_results fn_locals fn_body Datatypes.length Nat.leb firstn rev
         List.app args_ok vt_eqb typeof andb skipn call_locals map default_val mkval s_globals s_mem].
    rewrite ?Wla, ?Wpa, ?wrap0. try change (wrap I64 0) with 0.
    destruct F as [|F']; [lia |]. rewrite exec_S.
    change [V32 pa; V32 la; V32 0; V32 0; V64 0; V32 0; V32 0; V64 0] with (EL pa la 0 0 0 0 0 0).
    unfold esc_body. unfold EL at 1. ge. fold (EL pa la 0 0 0 0 0 0).
    unfold p1blk. rewrite step_block, seq1.
    destruct (p1_loop M (V32 hp :: g') pa A (List.length A) 0 0 0 0 0 0 (S F') m A0 ltac:(unfold la in *; lia)
                ltac:(lia) HA ltac:(cbn; lia) ltac:(lia)) as [c1 E1].
    change (Z.of_nat 0) with 0 in E1. unfold EL in E1 |- *. fold la in E1. rewrite E1.
    set (B := flat_map esc_b A) in *.
    rewrite outp_all. fold B.
    set (nB := Z.of_nat (List.length B)).
    pose proof (outp_len_le A (List.length A)) as Le6. pose proof (outp_len_ge A (List.length A) ltac:(lia)) as Ge.
    rewrite outp_all in Le6, Ge. fold B in Le6, Ge.
    assert (WnB64 : wrap I64 (la + (nB - la)) = nB) by (replace (la + (nB - la)) with nB by lia; apply wrap_small64; unfold nB, la in *; lia).
    assert (EnB' : la + (nB - la) = nB) by lia.
    assert (Wla64 : wrap I32 la = la) by exact Wla.
    assert (Wla6 : wrap I64 la = la) by (apply wrap_small64; unfold la; lia).
    assert (Wd6 : wrap I64 (nB - la) = nB - la) by (apply wrap_small64; unfold nB, la in *; lia).
    rewrite EnB' in WnB64.
    unfold EL. ge. rewrite ?EnB'. ge.
    change (wrap I64 (2 ^ 32 - 1)) with (2 ^ 32 - 1).
    destruct (Z.ltb_spec (2 ^ 32 - 1) nB) as [Big|Small]; ge.
    { fin_app1. left. reflexivity. }
    assert (WnB : wrap I32 nB = nB) by (apply wrap_small; unfold nB in *; lia).
    destruct (Z.eqb_spec (nB - la) 0) as [Z0|NZ]; ge.
    - (* nothing to escape: the argument *)
      assert (EB : B = A) by (apply flat_esc_id; unfold nB, la, B in *; lia).
      rewrite ?WnB. fin_app1. right. exists pa, hp, m.
      assert (EnB : nB = la) by lia. rewrite EnB.
      unfold la. rewrite EB. split; [reflexivity |].
      split; [exact HA |]. split; [lia |]. split; [lia |]. split; [lia |]. split; [lia |].
      split; [exact Hpg | apply agree_below_refl].
    - (* the second pass into a fresh string *)
      unfold p2_part. rewrite ?WnB.
      change (ILocalGet 7 :: IWrap :: ICall ka :: ?r) with ([ILocalGet 7; IWrap] ++ ICall ka :: r).
      rewrite seq_app.
      match goal with |- context [seq ?e (ICall ?k :: ?r)] => remember (seq e (ICall k :: r)) as REST eqn:HR end.
      unfold EL. ge. rewrite ?WnB. subst REST. cbn [seq].
      pose proof (Halloc F' (mk_state (EL pa la la c1 (nB - la) 0 0 nB) (V32 hp :: g') m)
                  [] nB hp g' eq_refl Har Hhp ltac:(unfold nB in *; lia)) as Hal.
      unfold alloc_res in Hal.
      destruct Hal as [Et | [q [hp' [m' [Ea [Q1 [Q2 [Q3 [Q4 [Pg [Ag Sz]]]]]]]]]]].
      { unfold EL in Et. rewrite Et. fin_app1. left. reflexivity. }
      unfold EL in Ea. rewrite Ea. cbn [s_locals s_mem].
      assert (Wq : wrap I32 q = q) by (apply wrap_small; lia).
      ge. fold (EL pa la 0 c1 (nB - la) q q nB).
      unfold p2blk. rewrite step_block, seq1.
      assert (HA' : bytes_at m' pa A).
      { apply (bytes_at_agree (Z.to_N hp) m m'); [split; [exact Ag | exact Sz] | rewrite Z2N.id by lia; exact HAl | exact HA]. }
      assert (P0 : P2 pa A m' q m' 0) by (split; [reflexivity | split; [exact HA' | split; [intros j Hj; cbn in Hj; lia | reflexivity]]]).
      destruct (p2_loop M (V32 hp' :: g') pa A m' q (List.length A) 0 c1 (nB - la) nB (S F') m' A0 ltac:(unfold la in *; lia)
                  ltac:(unfold la in *; lia) ltac:(rewrite outp_all; fold B; unfold nB in *; lia) ltac:(lia) P0
                  ltac:(rewrite outp_all; fold B; unfold nB in *; lia) ltac:(lia))
        as [c2 [mk [E2 [Pg2 [HA2 [Hw2 Hf2]]]]]].
      change (Z.of_nat 0) with 0 in E2. unfold EL in E2 |- *. fold la in E2.
      replace (q + Z.of_nat (List.length (outp A 0))) with q in E2 by (cbn; lia). rewrite E2.
      rewrite outp_all in Hw2 |- *. fold B in Hw2 |- *. fold nB.
      ge. rewrite ?WnB.
      fin_app1. right. exists q, hp', mk. split; [reflexivity |].
      assert (Smk : mem_size mk = mem_size m') by (unfold mem_size; rewrite Pg2; reflexivity).
      split.
      + split; [lia |]. split; [rewrite Smk; unfold nB in *; lia |]. split; [unfold nB in *; lia |].
        intros j Hj. apply Hw2. exact Hj.
      + split; [unfold nB in *; lia |]. split; [lia |]. split; [rewrite Smk; lia |]. split; [lia |].
        split; [rewrite Pg2; exact Pg |].
        split; [| rewrite Smk; exact Sz].
        intros x Hx. rewrite Hf2 by lia. apply Ag. exact Hx.
  Qed.

  (** Companion retaining the allocation-or-identity branch; [escape_call]
      and its clients keep their original statement. *)
  Theorem escape_call_origin : forall F (s : state) st pa A hp g',
    s_globals s = V32 hp :: g' -> GirWasm.arena (s_globals s) (s_mem s) (Z.to_N hp) -> 0 <= hp < 2 ^ 32 ->
    bytes_at (s_mem s) pa A -> pa + Z.of_nat (List.length A) <= hp -> (List.length A + 2 < F)%nat ->
    let o := step M (exec (S F) M) (ICall ke) s (V32 (Z.of_nat (List.length A)) :: V32 pa :: st) in
    o = OTrap \/
    exists q hp' m', o = ONormal (mk_state (s_locals s) (V32 hp' :: g') m')
        (V32 (Z.of_nat (List.length (flat_map esc_b A))) :: V32 q :: st) /\
      bytes_at m' q (flat_map esc_b A) /\ q + Z.of_nat (List.length (flat_map esc_b A)) <= hp' /\ hp <= hp' /\
      hp' <= Z.of_N (mem_size m') /\ hp' < 2 ^ 32 /\
      (mem_pages m' <= max_pages)%N /\ agree_below (Z.to_N hp) (s_mem s) m' /\
      (hp <= q \/ (q = pa /\ flat_map esc_b A = A)).
  Proof.
    intros F [locs gs m] st pa A hp g' Hg Har Hhp HA HAl HF o. subst o. cbn [s_globals s_mem s_locals] in *. subst gs. to_app1.
    pose proof HA as [A0 [A1 [A2 A3]]].
    pose proof Har as Har0. destruct Har0 as [g0 [Eg0 [Hle [H8 [H32 Hpg]]]]].
    set (la := Z.of_nat (List.length A)) in *.
    assert (Wla : wrap I32 la = la) by (apply wrap_small; unfold la in *; lia).
    assert (Wpa : wrap I32 pa = pa) by (apply wrap_small; lia).
    cbn [step]. rewrite Hke.
    cbn [f_escape fn_params fn_results fn_locals fn_body Datatypes.length Nat.leb firstn rev
         List.app args_ok vt_eqb typeof andb skipn call_locals map default_val mkval s_globals s_mem].
    rewrite ?Wla, ?Wpa, ?wrap0. try change (wrap I64 0) with 0.
    destruct F as [|F']; [lia |]. rewrite exec_S.
    change [V32 pa; V32 la; V32 0; V32 0; V64 0; V32 0; V32 0; V64 0] with (EL pa la 0 0 0 0 0 0).
    unfold esc_body. unfold EL at 1. ge. fold (EL pa la 0 0 0 0 0 0).
    unfold p1blk. rewrite step_block, seq1.
    destruct (p1_loop M (V32 hp :: g') pa A (List.length A) 0 0 0 0 0 0 (S F') m A0 ltac:(unfold la in *; lia)
                ltac:(lia) HA ltac:(cbn; lia) ltac:(lia)) as [c1 E1].
    change (Z.of_nat 0) with 0 in E1. unfold EL in E1 |- *. fold la in E1. rewrite E1.
    set (B := flat_map esc_b A) in *.
    rewrite outp_all. fold B.
    set (nB := Z.of_nat (List.length B)).
    pose proof (outp_len_le A (List.length A)) as Le6. pose proof (outp_len_ge A (List.length A) ltac:(lia)) as Ge.
    rewrite outp_all in Le6, Ge. fold B in Le6, Ge.
    assert (WnB64 : wrap I64 (la + (nB - la)) = nB) by (replace (la + (nB - la)) with nB by lia; apply wrap_small64; unfold nB, la in *; lia).
    assert (EnB' : la + (nB - la) = nB) by lia.
    assert (Wla64 : wrap I32 la = la) by exact Wla.
    assert (Wla6 : wrap I64 la = la) by (apply wrap_small64; unfold la; lia).
    assert (Wd6 : wrap I64 (nB - la) = nB - la) by (apply wrap_small64; unfold nB, la in *; lia).
    rewrite EnB' in WnB64.
    unfold EL. ge. rewrite ?EnB'. ge.
    change (wrap I64 (2 ^ 32 - 1)) with (2 ^ 32 - 1).
    destruct (Z.ltb_spec (2 ^ 32 - 1) nB) as [Big|Small]; ge.
    { fin_app1. left. reflexivity. }
    assert (WnB : wrap I32 nB = nB) by (apply wrap_small; unfold nB in *; lia).
    destruct (Z.eqb_spec (nB - la) 0) as [Z0|NZ]; ge.
    - (* nothing to escape: the argument *)
      assert (EB : B = A) by (apply flat_esc_id; unfold nB, la, B in *; lia).
      rewrite ?WnB. fin_app1. right. exists pa, hp, m.
      assert (EnB : nB = la) by lia. rewrite EnB.
      unfold la. rewrite EB. split; [reflexivity |].
      split; [exact HA |]. split; [lia |]. split; [lia |]. split; [lia |]. split; [lia |].
      split; [exact Hpg |]. split; [apply agree_below_refl |].
      right. split; reflexivity.
    - (* the second pass into a fresh string *)
      unfold p2_part. rewrite ?WnB.
      change (ILocalGet 7 :: IWrap :: ICall ka :: ?r) with ([ILocalGet 7; IWrap] ++ ICall ka :: r).
      rewrite seq_app.
      match goal with |- context [seq ?e (ICall ?k :: ?r)] => remember (seq e (ICall k :: r)) as REST eqn:HR end.
      unfold EL. ge. rewrite ?WnB. subst REST. cbn [seq].
      pose proof (Halloc F' (mk_state (EL pa la la c1 (nB - la) 0 0 nB) (V32 hp :: g') m)
                  [] nB hp g' eq_refl Har Hhp ltac:(unfold nB in *; lia)) as Hal.
      unfold alloc_res in Hal.
      destruct Hal as [Et | [q [hp' [m' [Ea [Q1 [Q2 [Q3 [Q4 [Pg [Ag Sz]]]]]]]]]]].
      { unfold EL in Et. rewrite Et. fin_app1. left. reflexivity. }
      unfold EL in Ea. rewrite Ea. cbn [s_locals s_mem].
      assert (Wq : wrap I32 q = q) by (apply wrap_small; lia).
      ge. fold (EL pa la 0 c1 (nB - la) q q nB).
      unfold p2blk. rewrite step_block, seq1.
      assert (HA' : bytes_at m' pa A).
      { apply (bytes_at_agree (Z.to_N hp) m m'); [split; [exact Ag | exact Sz] | rewrite Z2N.id by lia; exact HAl | exact HA]. }
      assert (P0 : P2 pa A m' q m' 0) by (split; [reflexivity | split; [exact HA' | split; [intros j Hj; cbn in Hj; lia | reflexivity]]]).
      destruct (p2_loop M (V32 hp' :: g') pa A m' q (List.length A) 0 c1 (nB - la) nB (S F') m' A0 ltac:(unfold la in *; lia)
                  ltac:(unfold la in *; lia) ltac:(rewrite outp_all; fold B; unfold nB in *; lia) ltac:(lia) P0
                  ltac:(rewrite outp_all; fold B; unfold nB in *; lia) ltac:(lia))
        as [c2 [mk [E2 [Pg2 [HA2 [Hw2 Hf2]]]]]].
      change (Z.of_nat 0) with 0 in E2. unfold EL in E2 |- *. fold la in E2.
      replace (q + Z.of_nat (List.length (outp A 0))) with q in E2 by (cbn; lia). rewrite E2.
      rewrite outp_all in Hw2 |- *. fold B in Hw2 |- *. fold nB.
      ge. rewrite ?WnB.
      fin_app1. right. exists q, hp', mk. split; [reflexivity |].
      assert (Smk : mem_size mk = mem_size m') by (unfold mem_size; rewrite Pg2; reflexivity).
      split.
      + split; [lia |]. split; [rewrite Smk; unfold nB in *; lia |]. split; [unfold nB in *; lia |].
        intros j Hj. apply Hw2. exact Hj.
      + split; [unfold nB in *; lia |]. split; [lia |]. split; [rewrite Smk; lia |]. split; [lia |].
        split; [rewrite Pg2; exact Pg |].
        split; [| left; lia]. split; [| rewrite Smk; exact Sz].
        intros x Hx. rewrite Hf2 by lia. apply Ag. exact Hx.
  Qed.

End EscCall.

Print Assumptions escape_call_origin.
