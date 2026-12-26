(** * WasmPrims: GIR's primitives as WasmSub functions, proved

    Each primitive the compiler calls is a WasmSub function, written here as
    an AST term, with a theorem that calling it computes the primitive's
    meaning on the values its arguments represent in memory. The theorems are
    stated against WasmSub's big-step semantics ([step] on [ICall k] in any
    module whose function [k] is the primitive), so the compiler's proof uses
    them as it uses any other instruction.

    Calling convention (provisional until GirWasm.v states the final one):
    pointers and lengths are [i32]; a table or row list is [(ptr, count)] of
    contiguous rows of [row_size] bytes; a string is [(ptr, len)] of its bytes;
    an integer is an [i64] of its two's complement. Results of comparisons are
    [-1], [0], [1] as an [i32].

    This file depends only on Stdlib and the repository's [Types], [Order]
    and [WasmSub]. *)

From Stdlib Require Import ZArith NArith List Bool String Ascii Lia.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Order WasmSub.
Import ListNotations.

Local Open Scope Z_scope.

(** ** Bytes in memory *)

(** [bs] is at address [p] of [m], and ends below 2^32, so that no address
    computed inside it wraps. *)
Definition bytes_at (m : mem) (p : Z) (bs : list byte) : Prop :=
  0 <= p /\ p + Z.of_nat (List.length bs) <= Z.of_N (mem_size m) /\
  p + Z.of_nat (List.length bs) < 2 ^ 32 /\
  forall j, (j < List.length bs)%nat -> mem_bytes m (Z.to_N p + N.of_nat j)%N = nth j bs x00.

(** Lexicographic comparison of byte lists, by unsigned byte value, a
    proper prefix first. *)
Fixpoint bytes_cmp (a b : list byte) : comparison :=
  match a, b with
  | [], [] => Eq
  | [], _ :: _ => Lt
  | _ :: _, [] => Gt
  | x :: a', y :: b' =>
      match N.compare (Byte.to_N x) (Byte.to_N y) with
      | Eq => bytes_cmp a' b'
      | c => c
      end
  end.

Lemma to_N_byte_of_ascii : forall c, Byte.to_N (byte_of_ascii c) = N_of_ascii c.
Proof.
  intros [[] [] [] [] [] [] [] []]; reflexivity.
Qed.

(** [str_cmp] is [bytes_cmp] on the strings' bytes. *)
Lemma str_cmp_bytes : forall a b,
  str_cmp a b = bytes_cmp (list_byte_of_string a) (list_byte_of_string b).
Proof.
  unfold str_cmp.
  induction a as [|c a IH]; destruct b as [|d b]; try reflexivity.
  simpl. rewrite !to_N_byte_of_ascii.
  destruct (N.compare (N_of_ascii c) (N_of_ascii d)); try reflexivity.
  apply IH.
Qed.

(** ** String comparison *)

(** [str_cmp(pa, la, pb, lb) -> i32]; locals: 4 the index, 5 and 6 the two
    bytes at it. *)
Definition strcmp_loop : list instr := [
  ILocalGet 4; ILocalGet 1; IRel I32 REq;
  IIf None [IConst I32 0; IConst I32 (-1); ILocalGet 4; ILocalGet 3; IRel I32 REq; ISelect; IReturn] [];
  ILocalGet 4; ILocalGet 3; IRel I32 REq;
  IIf None [IConst I32 1; IReturn] [];
  ILocalGet 0; ILocalGet 4; IBin I32 BAdd; ILoad I32 (Some (P8, SX_U)) 0; ILocalSet 5;
  ILocalGet 2; ILocalGet 4; IBin I32 BAdd; ILoad I32 (Some (P8, SX_U)) 0; ILocalSet 6;
  ILocalGet 5; ILocalGet 6; IRel I32 RLtU;
  IIf None [IConst I32 (-1); IReturn] [];
  ILocalGet 5; ILocalGet 6; IRel I32 RGtU;
  IIf None [IConst I32 1; IReturn] [];
  ILocalGet 4; IConst I32 1; IBin I32 BAdd; ILocalSet 4;
  IBr 0].

(** Word at a time first: while both strings have 8 more bytes from the
    index and the two 8-byte words there are equal, skip them (loads need
    no alignment); then the byte loop from the index. *)
Definition word_loop : list instr := [
  ILocalGet 1; ILocalGet 4; IBin I32 BSub; IConst I32 8; IRel I32 RLtU; IBrIf 1;
  ILocalGet 3; ILocalGet 4; IBin I32 BSub; IConst I32 8; IRel I32 RLtU; IBrIf 1;
  ILocalGet 0; ILocalGet 4; IBin I32 BAdd; ILoad I64 None 0;
  ILocalGet 2; ILocalGet 4; IBin I32 BAdd; ILoad I64 None 0;
  IRel I64 RNe; IBrIf 1;
  ILocalGet 4; IConst I32 8; IBin I32 BAdd; ILocalSet 4;
  IBr 0].

(** One four-byte step between the two loops: a short key (a six-letter
    code) never has eight bytes left, and after eight bytes that differ the
    byte loop starts at most four bytes before the difference. *)
Definition four_step : list instr := [
  ILocalGet 1; ILocalGet 4; IBin I32 BSub; IConst I32 4; IRel I32 RLtU; IBrIf 0;
  ILocalGet 3; ILocalGet 4; IBin I32 BSub; IConst I32 4; IRel I32 RLtU; IBrIf 0;
  ILocalGet 0; ILocalGet 4; IBin I32 BAdd; ILoad I32 None 0;
  ILocalGet 2; ILocalGet 4; IBin I32 BAdd; ILoad I32 None 0;
  IRel I32 RNe; IBrIf 0;
  ILocalGet 4; IConst I32 4; IBin I32 BAdd; ILocalSet 4].

(** Two strings at one address (rows copied from one table share their
    strings' bytes): one is a prefix of the other, so their lengths
    decide. *)
Definition same_start : list instr := [
  ILocalGet 0; ILocalGet 2; IRel I32 REq;
  IIf None [IConst I32 (-1); ILocalGet 1; ILocalGet 3; IRel I32 RGtU;
            ILocalGet 1; ILocalGet 3; IRel I32 RLtU; ISelect; IReturn] []].

Definition f_strcmp : func :=
  mk_func [I32; I32; I32; I32] [I32] [I32; I32; I32]
    (same_start ++
     [IBlock None [ILoop None word_loop]; IBlock None four_step; ILoop None strcmp_loop; IUnreachable]).

(** A comparison as [-1], [0], [1] (Gir.cmp_int). *)
Definition cmp_z (c : comparison) : Z := match c with Lt => -1 | Eq => 0 | Gt => 1 end.

Definition cmp_val (c : comparison) : val := V32 (wrap I32 (cmp_z c)).

Lemma wrap_small : forall z, 0 <= z < 2 ^ 32 -> wrap I32 z = z.
Proof. intros z H. unfold wrap, modulus, width. apply Z.mod_small. exact H. Qed.

Lemma byte_lt_256 : forall b, 0 <= Z.of_N (Byte.to_N b) < 256.
Proof.
  intros b. pose proof (Byte.to_N_bounded b). lia.
Qed.

Lemma le_Z_rng : forall bs, 0 <= le_Z bs < 2 ^ (8 * Z.of_nat (List.length bs)).
Proof.
  induction bs as [|b bs IH]; [cbn; lia |]. cbn [le_Z List.length]. unfold Z_of_byte.
  pose proof (byte_lt_256 b). rewrite Nat2Z.inj_succ, Z.mul_succ_r, Z.pow_add_r by lia. lia.
Qed.

Lemma le_Z_inj : forall a b, List.length a = List.length b -> le_Z a = le_Z b -> a = b.
Proof.
  induction a as [|x a IH]; intros [|y b] L E; cbn [List.length] in L; try discriminate; [reflexivity |].
  cbn [le_Z] in E. unfold Z_of_byte in E.
  pose proof (byte_lt_256 x). pose proof (byte_lt_256 y). pose proof (le_Z_rng a). pose proof (le_Z_rng b).
  assert (Ex : Z.of_N (Byte.to_N x) = Z.of_N (Byte.to_N y) /\ le_Z a = le_Z b) by lia.
  destruct Ex as [Ex Er]. f_equal; [| apply IH; [lia | exact Er]].
  apply N2Z.inj in Ex. pose proof (Byte.of_to_N x) as Hx. pose proof (Byte.of_to_N y) as Hy.
  rewrite Ex, Hy in Hx. injection Hx as Hx. symmetry. exact Hx.
Qed.

Lemma bytes_cmp_app : forall l a b, bytes_cmp (l ++ a) (l ++ b) = bytes_cmp a b.
Proof. induction l as [|x l IH]; intros a b; [reflexivity |]. cbn [List.app bytes_cmp]. rewrite N.compare_refl. apply IH. Qed.

Lemma firstn_plus : forall {X} i k (l : list X), firstn (i + k) l = firstn i l ++ firstn k (skipn i l).
Proof.
  induction i as [|i IH]; intros k l; [reflexivity |].
  destruct l as [|x l]; [cbn; rewrite firstn_nil; reflexivity |]. cbn [Nat.add firstn skipn List.app]. f_equal. apply IH.
Qed.

Lemma step_block0 : forall M run bt body s st,
  step M run (IBlock bt body) s st = block_out (bt_arity bt) st (seq (step M run) body s []).
Proof. reflexivity. Qed.

Lemma seq_one0 : forall e i s st, seq e [i] s st = e i s st.
Proof. intros e i s st. cbn [seq]. destruct (e i s st); reflexivity. Qed.

Section StrCmp.
  Variable M : wmodule.
  Variables (pa pb : Z) (A B : list byte) (m : mem).
  Hypothesis HA : bytes_at m pa A.
  Hypothesis HB : bytes_at m pb B.

  Local Notation la := (Z.of_nat (List.length A)).
  Local Notation lb := (Z.of_nat (List.length B)).

  Lemma read1 : forall p bs j, bytes_at m p bs -> (j < List.length bs)%nat ->
    mem_bytes m (Z.to_N (wrap I32 (p + Z.of_nat j)) + 0)%N = nth j bs x00
    /\ in_bounds m (Z.to_N (wrap I32 (p + Z.of_nat j)) + 0)%N 1 = true.
  Proof.
    intros p bs j [H0 [H1 [H2 H3]]] Hj.
    rewrite wrap_small by lia.
    replace (Z.to_N (p + Z.of_nat j) + 0)%N with (Z.to_N p + N.of_nat j)%N by lia.
    split.
    - apply H3. exact Hj.
    - unfold in_bounds. apply N.leb_le. lia.
  Qed.

  Lemma wrap_la : wrap I32 la = la.
  Proof. destruct HA as [? [? [? _]]]. apply wrap_small. lia. Qed.
  Lemma wrap_lb : wrap I32 lb = lb.
  Proof. destruct HB as [? [? [? _]]]. apply wrap_small. lia. Qed.
  Lemma wrap_pa : wrap I32 pa = pa.
  Proof. destruct HA as [? [? [? _]]]. apply wrap_small. lia. Qed.
  Lemma wrap_pb : wrap I32 pb = pb.
  Proof. destruct HB as [? [? [? _]]]. apply wrap_small. lia. Qed.

  Lemma wrap_idx : forall i, (i <= List.length A)%nat -> wrap I32 (Z.of_nat i) = Z.of_nat i.
  Proof.
    intros i Hi. destruct HA as [H0 [H1 [H2 _]]]. apply wrap_small.
    assert (Z.of_nat i <= Z.of_nat (List.length A)) by lia. lia.
  Qed.

  Lemma skipn_nth : forall (l : list byte) i, (i < List.length l)%nat ->
    skipn i l = nth i l x00 :: skipn (S i) l.
  Proof.
    induction l as [|a l IH]; intros [|i] H; cbn in *; try lia; auto.
    apply IH. lia.
  Qed.

  Lemma skipn_len : forall (l : list byte), skipn (List.length l) l = [].
  Proof. intros l. apply skipn_all. Qed.

  Lemma wrap_byte : forall b, wrap I32 (Z_of_byte b + 256 * 0) = Z_of_byte b.
  Proof.
    intros b. unfold Z_of_byte. pose proof (byte_lt_256 b). rewrite wrap_small; lia.
  Qed.

  Lemma wrap_byte' : forall b, wrap I32 (Z_of_byte b) = Z_of_byte b.
  Proof.
    intros b. apply wrap_small. unfold Z_of_byte. pose proof (byte_lt_256 b). lia.
  Qed.

  Lemma wrap_wrap : forall t z, wrap t (wrap t z) = wrap t z.
  Proof. intros t z. unfold wrap. apply Z.mod_mod. unfold modulus. destruct t; cbn; lia. Qed.

  Lemma wrap_byteN : forall b, wrap I32 (Z.of_N (Byte.to_N b)) = Z.of_N (Byte.to_N b).
  Proof. exact wrap_byte'. Qed.

  Lemma wrap1 : wrap I32 1 = 1. Proof. reflexivity. Qed.
  Lemma wrap0 : wrap I32 0 = 0. Proof. reflexivity. Qed.

  Ltac go := repeat (progress (
    cbn [seq step exec_basic nth_error as_t eval_rel eval_bin bool_val set_val typeof vt_eqb
         block_out bt_arity exec_load access_width option_map fst snd with_locals with_mem
         mkval s_locals s_mem s_globals List.app Z.eqb Nat.eqb Datatypes.length N.of_nat
         read_bytes le_Z Pos.of_succ_nat];
    rewrite ?wrap_la, ?wrap_lb, ?wrap_pa, ?wrap_pb, ?wrap_wrap, ?wrap_byte, ?wrap_byte', ?wrap_byteN, ?wrap1, ?wrap0;
    try match goal with H : wrap I32 (Z.of_nat _) = Z.of_nat _ |- _ => rewrite H end;
    try match goal with H : typeof _ = _ |- _ => rewrite H end)).

  Lemma strcmp_loop_spec : forall n i F (s : state) x y,
    s_mem s = m ->
    s_locals s = [V32 pa; V32 la; V32 pb; V32 lb; V32 (Z.of_nat i); x; y] ->
    typeof x = I32 -> typeof y = I32 ->
    (i <= List.length A)%nat -> (i <= List.length B)%nat ->
    (List.length A - i = n)%nat -> (n < F)%nat ->
    exists s', step M (exec F M) (ILoop None strcmp_loop) s [] =
               OReturn s' [cmp_val (bytes_cmp (skipn i A) (skipn i B))]
            /\ s_mem s' = m /\ s_globals s' = s_globals s.
  Proof.
    induction n as [|n IH]; intros i F [locs gs mm] x y Hm Hl Hx Hy HiA HiB Hn HF;
      cbn in Hm, Hl; subst mm locs.
    all: pose proof (wrap_idx i HiA) as Hwi.
    all: cbn [step]; unfold strcmp_loop; go.
    - (* the first string is exhausted *)
      assert (Ei : i = List.length A) by lia. subst i.
      rewrite !Z.eqb_refl. go.
      rewrite skipn_len.
      destruct (Nat.eq_dec (List.length A) (List.length B)) as [E|E].
      + rewrite E, !Z.eqb_refl, skipn_len. go. eexists. split; [reflexivity | auto].
      + assert (Ez : (Z.of_nat (List.length A) =? lb) = false) by (apply Z.eqb_neq; lia).
        rewrite Ez. go.
        rewrite (skipn_nth B (List.length A)) by lia. cbn [bytes_cmp].
        eexists. split; [reflexivity | auto].
    - assert (Ez : (Z.of_nat i =? la) = false) by (apply Z.eqb_neq; lia).
      rewrite Ez. go.
      destruct (Nat.eq_dec i (List.length B)) as [E|E].
      + (* the second string is exhausted *)
        subst i. rewrite !Z.eqb_refl. go.
        rewrite skipn_len, (skipn_nth A (List.length B)) by lia. cbn [bytes_cmp].
        eexists. split; [reflexivity | auto].
      + assert (Ez' : (Z.of_nat i =? lb) = false) by (apply Z.eqb_neq; lia).
        rewrite Ez'. go.
        destruct (read1 pa A i HA ltac:(lia)) as [Ra Ia].
        destruct (read1 pb B i HB ltac:(lia)) as [Rb Ib].
        go. rewrite Ia, Ra. go. rewrite Ib, Rb. go.
        rewrite (skipn_nth A i), (skipn_nth B i) by lia. cbn [bytes_cmp].
        set (a := nth i A x00) in *. set (b := nth i B x00) in *.
        unfold Z_of_byte.
        destruct (N.compare_spec (Byte.to_N a) (Byte.to_N b)) as [Eab|Eab|Eab].
        * assert (L1 : (Z.of_N (Byte.to_N a) <? Z.of_N (Byte.to_N b)) = false) by (apply Z.ltb_ge; lia).
          assert (L2 : (Z.of_N (Byte.to_N b) <? Z.of_N (Byte.to_N a)) = false) by (apply Z.ltb_ge; lia).
          rewrite L1. go. rewrite L2. go.
          assert (Hwi1 : wrap I32 (Z.of_nat i + 1) = Z.of_nat (S i)) by
            (rewrite <- (wrap_idx (S i)) by lia; f_equal; lia).
          rewrite Hwi1.
          destruct F as [|F]; [lia |].
          rewrite exec_S. cbn [seq].
          destruct (IH (S i) F (mk_state [V32 pa; V32 la; V32 pb; V32 lb; V32 (Z.of_nat (S i));
                      V32 (Z.of_N (Byte.to_N a)); V32 (Z.of_N (Byte.to_N b))] gs m)
                      (V32 (Z.of_N (Byte.to_N a))) (V32 (Z.of_N (Byte.to_N b))))
            as [s' [E1 [E2 E3]]]; auto; try lia.
          unfold with_locals; cbn [s_globals s_mem]. unfold strcmp_loop in E1. rewrite E1. eexists. split; [reflexivity | auto].
        * assert (L1 : (Z.of_N (Byte.to_N a) <? Z.of_N (Byte.to_N b)) = true) by (apply Z.ltb_lt; lia).
          rewrite L1. go. eexists. split; [reflexivity | auto].
        * assert (L1 : (Z.of_N (Byte.to_N a) <? Z.of_N (Byte.to_N b)) = false) by (apply Z.ltb_ge; lia).
          assert (L2 : (Z.of_N (Byte.to_N b) <? Z.of_N (Byte.to_N a)) = true) by (apply Z.ltb_lt; lia).
          rewrite L1. go. rewrite L2. go. eexists. split; [reflexivity | auto].
  Qed.

  (** The 8 bytes of [bs] at [p] from index [j]. *)
  Lemma read_skip : forall p bs, bytes_at m p bs -> forall k j, (j + k <= List.length bs)%nat ->
    read_bytes (mem_bytes m) (Z.to_N p + N.of_nat j)%N k = firstn k (skipn j bs).
  Proof.
    intros p bs Hb. induction k as [|k IH]; intros j Hj; [reflexivity |].
    cbn [read_bytes]. destruct Hb as [_ [_ [_ H3]]].
    rewrite (skipn_nth bs j) by lia. cbn [firstn]. rewrite H3 by lia. f_equal.
    replace (N.succ (Z.to_N p + N.of_nat j)) with (Z.to_N p + N.of_nat (S j))%N by lia.
    apply IH. lia.
  Qed.

  Ltac go2 := repeat (progress (
    cbn [seq step exec_basic nth_error as_t eval_rel eval_bin bool_val set_val typeof vt_eqb
         block_out bt_arity exec_load access_width option_map fst snd with_locals with_mem
         mkval s_locals s_mem s_globals List.app Z.eqb Nat.eqb Datatypes.length];
    rewrite ?wrap_la, ?wrap_lb, ?wrap_pa, ?wrap_pb, ?wrap_wrap, ?wrap1, ?wrap0;
    repeat match goal with H : wrap _ _ = _ |- _ => rewrite H end;
    repeat match goal with H : (_ <? _) = _ |- _ => rewrite H end;
    repeat match goal with H : in_bounds _ _ _ = true |- _ => rewrite H end)).

  Lemma word_at : forall p bs i, bytes_at m p bs -> (i + 8 <= List.length bs)%nat ->
    wrap I32 (p + Z.of_nat i) = p + Z.of_nat i /\
    in_bounds m (Z.to_N (p + Z.of_nat i) + 0)%N (N.of_nat 8) = true /\
    wrap I64 (le_Z (read_bytes (mem_bytes m) (Z.to_N (p + Z.of_nat i) + 0)%N 8)) = le_Z (firstn 8 (skipn i bs)).
  Proof.
    intros p bs i Hb Hi. pose proof Hb as [H0 [H1 [H2 _]]].
    split; [apply wrap_small; lia |]. split; [unfold in_bounds; apply N.leb_le; cbn [N.of_nat Pos.of_succ_nat]; lia |].
    replace (Z.to_N (p + Z.of_nat i) + 0)%N with (Z.to_N p + N.of_nat i)%N by lia.
    rewrite (read_skip p bs Hb 8 i Hi). unfold wrap, modulus, width. apply Z.mod_small.
    pose proof (le_Z_rng (firstn 8 (skipn i bs))) as R.
    rewrite length_firstn, length_skipn in R. replace (Nat.min 8 (List.length bs - i)) with 8%nat in R by lia. exact R.
  Qed.

  Lemma word_loop_spec : forall n i F gs x y,
    (i <= List.length A)%nat -> (i <= List.length B)%nat -> firstn i A = firstn i B ->
    (List.length A - i <= 8 * n)%nat -> (n < F)%nat ->
    exists i', step M (exec F M) (ILoop None word_loop) (mk_state [V32 pa; V32 la; V32 pb; V32 lb; V32 (Z.of_nat i); x; y] gs m) [] =
      OBranch 0 (mk_state [V32 pa; V32 la; V32 pb; V32 lb; V32 (Z.of_nat i'); x; y] gs m) [] /\
      (i' <= List.length A)%nat /\ (i' <= List.length B)%nat /\ firstn i' A = firstn i' B.
  Proof.
    induction n as [|n IH]; intros i F gs x y HiA HiB Hpre Hn HF;
      pose proof (wrap_idx i HiA) as Hwi;
      (assert (W8 : wrap I32 8 = 8) by reflexivity);
      (assert (Wa : wrap I32 (la - Z.of_nat i) = la - Z.of_nat i) by (apply wrap_small; destruct HA as [? [? [? _]]]; lia));
      (assert (Wb : wrap I32 (lb - Z.of_nat i) = lb - Z.of_nat i) by (apply wrap_small; destruct HB as [? [? [? _]]]; lia));
      (destruct (Z.ltb_spec (la - Z.of_nat i) 8) as [La | La];
       [ assert (La' : (la - Z.of_nat i <? 8) = true) by (apply Z.ltb_lt; exact La);
         exists i; cbn [step]; unfold word_loop; go2; split; [reflexivity | repeat split; assumption] |
         assert (La' : (la - Z.of_nat i <? 8) = false) by (apply Z.ltb_ge; exact La) ]).
    - lia.
    - destruct (Z.ltb_spec (lb - Z.of_nat i) 8) as [Lb | Lb].
      { assert (Lb' : (lb - Z.of_nat i <? 8) = true) by (apply Z.ltb_lt; exact Lb).
        exists i; cbn [step]; unfold word_loop; go2; split; [reflexivity | repeat split; assumption]. }
      assert (Lb' : (lb - Z.of_nat i <? 8) = false) by (apply Z.ltb_ge; exact Lb).
      destruct (word_at pa A i HA ltac:(lia)) as [Wpa [Ia Ra]].
      destruct (word_at pb B i HB ltac:(lia)) as [Wpb [Ib Rb]].
      assert (WA : wrap I64 (le_Z (firstn 8 (skipn i A))) = le_Z (firstn 8 (skipn i A))) by (rewrite <- Ra; apply wrap_wrap).
      assert (WB : wrap I64 (le_Z (firstn 8 (skipn i B))) = le_Z (firstn 8 (skipn i B))) by (rewrite <- Rb; apply wrap_wrap).
      cbn [step]. unfold word_loop. go2.
      destruct (Z.eqb_spec (le_Z (firstn 8 (skipn i A))) (le_Z (firstn 8 (skipn i B)))) as [Eq | Ne].
      + try rewrite Eq; try rewrite Z.eqb_refl. cbn [negb]. go2.
        assert (Ew : firstn 8 (skipn i A) = firstn 8 (skipn i B)).
        { apply le_Z_inj; [rewrite !length_firstn, !length_skipn; lia | exact Eq]. }
        assert (Wi8 : wrap I32 (Z.of_nat i + 8) = Z.of_nat (i + 8)) by (rewrite <- (wrap_idx (i + 8)) by lia; f_equal; lia).
        rewrite Wi8.
        destruct F as [|F]; [lia |]. rewrite exec_S. cbn [seq].
        destruct (IH (i + 8)%nat F gs x y ltac:(lia) ltac:(lia)
                    ltac:(rewrite !firstn_plus, Hpre, Ew; reflexivity) ltac:(lia) ltac:(lia))
          as [i' [E R]].
        unfold word_loop in E. unfold with_locals. cbn [s_globals s_mem]. rewrite E. exists i'. split; [reflexivity | exact R].
      + assert (Nb : (le_Z (firstn 8 (skipn i A)) =? le_Z (firstn 8 (skipn i B))) = false) by (apply Z.eqb_neq; exact Ne).
        try rewrite WA; try rewrite WB; try rewrite Nb. cbn [negb]. go2. exists i. split; [reflexivity | repeat split; assumption].
  Qed.

  Lemma half_at : forall p bs i, bytes_at m p bs -> (i + 4 <= List.length bs)%nat ->
    wrap I32 (p + Z.of_nat i) = p + Z.of_nat i /\
    in_bounds m (Z.to_N (p + Z.of_nat i) + 0)%N (N.of_nat 4) = true /\
    wrap I32 (le_Z (read_bytes (mem_bytes m) (Z.to_N (p + Z.of_nat i) + 0)%N 4)) = le_Z (firstn 4 (skipn i bs)).
  Proof.
    intros p bs i Hb Hi. pose proof Hb as [H0 [H1 [H2 _]]].
    split; [apply wrap_small; lia |]. split; [unfold in_bounds; apply N.leb_le; cbn [N.of_nat Pos.of_succ_nat]; lia |].
    replace (Z.to_N (p + Z.of_nat i) + 0)%N with (Z.to_N p + N.of_nat i)%N by lia.
    rewrite (read_skip p bs Hb 4 i Hi). unfold wrap, modulus, width. apply Z.mod_small.
    pose proof (le_Z_rng (firstn 4 (skipn i bs))) as R.
    rewrite length_firstn, length_skipn in R. replace (Nat.min 4 (List.length bs - i)) with 4%nat in R by lia. exact R.
  Qed.

  Lemma four_step_spec : forall i F gs x y,
    (i <= List.length A)%nat -> (i <= List.length B)%nat -> firstn i A = firstn i B ->
    exists i', step M (exec F M) (IBlock None four_step) (mk_state [V32 pa; V32 la; V32 pb; V32 lb; V32 (Z.of_nat i); x; y] gs m) [] =
      ONormal (mk_state [V32 pa; V32 la; V32 pb; V32 lb; V32 (Z.of_nat i'); x; y] gs m) [] /\
      (i <= i')%nat /\ (i' <= List.length A)%nat /\ (i' <= List.length B)%nat /\ firstn i' A = firstn i' B.
  Proof.
    intros i F gs x y HiA HiB Hpre.
    pose proof (wrap_idx i HiA) as Hwi.
    assert (W4 : wrap I32 4 = 4) by reflexivity.
    assert (Wa : wrap I32 (la - Z.of_nat i) = la - Z.of_nat i) by (apply wrap_small; destruct HA as [? [? [? _]]]; lia).
    assert (Wb : wrap I32 (lb - Z.of_nat i) = lb - Z.of_nat i) by (apply wrap_small; destruct HB as [? [? [? _]]]; lia).
    destruct (Z.ltb_spec (la - Z.of_nat i) 4) as [La | La].
    { assert (La' : (la - Z.of_nat i <? 4) = true) by (apply Z.ltb_lt; exact La).
      exists i. cbn [step]. unfold four_step. go2. repeat split; auto. }
    assert (La' : (la - Z.of_nat i <? 4) = false) by (apply Z.ltb_ge; exact La).
    destruct (Z.ltb_spec (lb - Z.of_nat i) 4) as [Lb | Lb].
    { assert (Lb' : (lb - Z.of_nat i <? 4) = true) by (apply Z.ltb_lt; exact Lb).
      exists i. cbn [step]. unfold four_step. go2. repeat split; auto. }
    assert (Lb' : (lb - Z.of_nat i <? 4) = false) by (apply Z.ltb_ge; exact Lb).
    destruct (half_at pa A i HA ltac:(lia)) as [Wpa [Ia Ra]].
    destruct (half_at pb B i HB ltac:(lia)) as [Wpb [Ib Rb]].
    assert (WA : wrap I32 (le_Z (firstn 4 (skipn i A))) = le_Z (firstn 4 (skipn i A))) by (rewrite <- Ra; apply wrap_wrap).
    assert (WB : wrap I32 (le_Z (firstn 4 (skipn i B))) = le_Z (firstn 4 (skipn i B))) by (rewrite <- Rb; apply wrap_wrap).
    cbn [step]. unfold four_step. go2.
    destruct (Z.eqb_spec (le_Z (firstn 4 (skipn i A))) (le_Z (firstn 4 (skipn i B)))) as [Eq | Ne].
    - try rewrite Eq; try rewrite Z.eqb_refl. cbn [negb]. go2.
      assert (Ew : firstn 4 (skipn i A) = firstn 4 (skipn i B)).
      { apply le_Z_inj; [rewrite !length_firstn, !length_skipn; lia | exact Eq]. }
      assert (Wi4 : wrap I32 (Z.of_nat i + 4) = Z.of_nat (i + 4)) by (rewrite <- (wrap_idx (i + 4)) by lia; f_equal; lia).
      rewrite Wi4. exists (i + 4)%nat. split; [reflexivity |]. repeat split; try lia.
      rewrite !firstn_plus, Hpre, Ew. reflexivity.
    - assert (Nb : (le_Z (firstn 4 (skipn i A)) =? le_Z (firstn 4 (skipn i B))) = false) by (apply Z.eqb_neq; exact Ne).
      try rewrite WA; try rewrite WB; try rewrite Nb. cbn [negb]. go2. exists i. repeat split; auto.
  Qed.

  (** Two strings at one address: each byte is the same memory byte. *)
  Lemma bytes_cmp_nth : forall a b, (forall i, (i < List.length a)%nat -> (i < List.length b)%nat -> nth i a x00 = nth i b x00) ->
    bytes_cmp a b = Nat.compare (List.length a) (List.length b).
  Proof.
    induction a as [|c a IH]; intros [|d b] H; cbn [bytes_cmp List.length Nat.compare]; try reflexivity.
    pose proof (H 0%nat ltac:(cbn; lia) ltac:(cbn; lia)) as E. cbn [nth] in E. subst d. rewrite N.compare_refl.
    apply IH. intros i Ha Hb. exact (H (S i) ltac:(cbn; lia) ltac:(cbn; lia)).
  Qed.

  Lemma same_start_cmp : pa = pb -> bytes_cmp A B = Nat.compare (List.length A) (List.length B).
  Proof.
    intros E. apply bytes_cmp_nth. intros i Ha Hb.
    destruct HA as [_ [_ [_ RA]]]. destruct HB as [_ [_ [_ RB]]].
    rewrite <- (RA i Ha), <- (RB i Hb), E. reflexivity.
  Qed.

  (** Calling [f_strcmp] on [(pa, la, pb, lb)]. *)
  Theorem strcmp_call : forall F k (s : state) st,
    nth_error (wm_funcs M) k = Some f_strcmp -> s_mem s = m ->
    (List.length A < F)%nat ->
    step M (exec (S F) M) (ICall k) s (V32 lb :: V32 pb :: V32 la :: V32 pa :: st)
    = ONormal s (cmp_val (bytes_cmp A B) :: st).
  Proof.
    intros F k [locs gs mm] st Hk Hm HF. cbn in Hm. subst mm.
    cbn [step]. rewrite Hk.
    cbn [f_strcmp fn_params fn_results fn_locals fn_body Datatypes.length Nat.leb firstn rev
         List.app args_ok vt_eqb typeof andb skipn call_locals map default_val mkval].
    rewrite wrap0. rewrite exec_S. cbn [s_globals s_mem].
    match goal with |- context [same_start ++ ?r] => remember r as rest eqn:Er end.
    unfold same_start. cbn [List.app]. go2.
    destruct (Z.eqb_spec pa pb) as [Same | Other].
    { (* one address: the lengths decide *)
      rewrite (same_start_cmp Same). go2.
      cbn [call_out Datatypes.length Nat.leb firstn List.app skipn s_globals s_mem].
      destruct (Nat.compare_spec (List.length A) (List.length B)) as [E | L | G].
      - assert (L1 : (la <? lb) = false) by (apply Z.ltb_ge; lia).
        assert (L2 : (lb <? la) = false) by (apply Z.ltb_ge; lia).
        rewrite L1, L2. reflexivity.
      - assert (L1 : (la <? lb) = true) by (apply Z.ltb_lt; lia). rewrite L1. reflexivity.
      - assert (L1 : (la <? lb) = false) by (apply Z.ltb_ge; lia).
        assert (L2 : (lb <? la) = true) by (apply Z.ltb_lt; lia).
        rewrite L1, L2. reflexivity. }
    go2. subst rest. cbn [seq].
    destruct (word_loop_spec (List.length A) 0 F gs (V32 0) (V32 0) ltac:(lia) ltac:(lia) eq_refl ltac:(lia) ltac:(lia))
      as [i1 [E0 [Hi1 [Hi2 Hp]]]].
    cbn [Z.of_nat] in E0. rewrite step_block0, seq_one0, E0.
    cbn [block_out bt_arity Nat.leb Datatypes.length firstn List.app seq].
    destruct (four_step_spec i1 F gs (V32 0) (V32 0) Hi1 Hi2 Hp) as [i' [E4 [_ [Hi1' [Hi2' Hp']]]]].
    rewrite E4. cbn [seq].
    destruct (strcmp_loop_spec (List.length A - i') i' F
                (mk_state [V32 pa; V32 la; V32 pb; V32 lb; V32 (Z.of_nat i'); V32 0; V32 0] gs m)
                (V32 0) (V32 0)) as [s' [E1 [E2 E3]]]; auto; try lia.
    assert (Hab : bytes_cmp A B = bytes_cmp (skipn i' A) (skipn i' B)).
    { rewrite <- (firstn_skipn i' A) at 1. rewrite <- (firstn_skipn i' B) at 1. rewrite Hp', bytes_cmp_app. reflexivity. }
    rewrite Hab, E1.
    cbn [call_out Datatypes.length Nat.leb firstn List.app skipn].
    destruct s' as [l' g' m']. cbn in E2, E3. subst. reflexivity.
  Qed.

End StrCmp.

Lemma list_byte_of_string_length : forall s,
  List.length (list_byte_of_string s) = String.length s.
Proof. induction s; cbn; auto. Qed.

(** String comparison of two strings in memory is [Order.str_cmp]. *)
Theorem strcmp_str : forall M F k (s : state) st pa pb sa sb,
  nth_error (wm_funcs M) k = Some f_strcmp ->
  bytes_at (s_mem s) pa (list_byte_of_string sa) ->
  bytes_at (s_mem s) pb (list_byte_of_string sb) ->
  (String.length sa < F)%nat ->
  step M (exec (S F) M) (ICall k) s
    (V32 (Z.of_nat (String.length sb)) :: V32 pb :: V32 (Z.of_nat (String.length sa)) :: V32 pa :: st)
  = ONormal s (cmp_val (str_cmp sa sb) :: st).
Proof.
  intros M F k s st pa pb sa sb Hk Ha Hb HF.
  rewrite str_cmp_bytes.
  rewrite <- !(list_byte_of_string_length).
  apply (strcmp_call M pa pb _ _ (s_mem s)); auto.
  rewrite list_byte_of_string_length. exact HF.
Qed.

(** ** Row comparison

    A row of scalar columns is laid out inline, each column at its offset
    (WasmCodec's [row_layout] gives them): an integer as 8 bytes (two's
    complement, little-endian), a boolean as 4 bytes (0 or 1), a string as
    its pointer and its length (4 bytes each), unit as nothing. [rowcmp(a, b) -> i64]
    compares the rows at [a] and [b] column by column ([Rules.vals_cmp] on
    their values) and returns -1, 0 or 1; string columns call [f_strcmp]
    (module function [kstr]). The code is unrolled over the columns. *)

Inductive fk : Type := FI | FB | FS | FU.

(** The little-endian number of [k] bytes at [a]. *)
Definition ld (m : mem) (a : N) (k : nat) : Z := le_Z (read_bytes (mem_bytes m) a k).

(** A column value at [a]. *)
Definition fval_at (m : mem) (a : N) (k : fk) (v : value) : Prop :=
  match k, v with
  | FI, VInt n => - 2 ^ 63 <= n < 2 ^ 63 /\ in_bounds m a 8 = true /\ ld m a 8 = wrap I64 n
  | FB, VBool b => in_bounds m a 4 = true /\ ld m a 4 = (if b then 1 else 0)
  | FS, VStr s =>
      in_bounds m a 8 = true /\ bytes_at m (ld m a 4) (list_byte_of_string s) /\
      ld m (a + 4) 4 = Z.of_nat (String.length s)
  | FU, VUnit => True
  | _, _ => False
  end.

(** A row at [a]: column [i] of kind [fst (nth i cs)] at offset
    [snd (nth i cs)] (the offsets of WasmCodec's [row_layout]). *)
Fixpoint row_at (m : mem) (a : N) (cs : list (fk * N)) (vs : list value) : Prop :=
  match cs, vs with
  | [], [] => True
  | (k, o) :: cs', v :: vs' => fval_at m (a + o) k v /\ row_at m a cs' vs'
  | _, _ => False
  end.

(** Lexicographic comparison of rows ([Rules.vals_cmp]). *)
Fixpoint rows_cmp (a b : list value) : comparison :=
  match a, b with
  | [], [] => Eq
  | [], _ :: _ => Lt
  | _ :: _, [] => Gt
  | x :: a', y :: b' => match value_cmp x y with Eq => rows_cmp a' b' | c => c end
  end.

Section RowCmp.
  Variable kstr : nat.

  Definition col_code (k : fk) (o : N) : list instr :=
    match k with
    | FI =>
        [ILocalGet 0; ILoad I64 None o; ILocalGet 1; ILoad I64 None o; IRel I64 RLtS;
         IIf None [IConst I64 (-1); IReturn] [];
         ILocalGet 0; ILoad I64 None o; ILocalGet 1; ILoad I64 None o; IRel I64 RGtS;
         IIf None [IConst I64 1; IReturn] []]
    | FB =>
        [ILocalGet 0; ILoad I32 None o; ILocalGet 1; ILoad I32 None o; IRel I32 RLtU;
         IIf None [IConst I64 (-1); IReturn] [];
         ILocalGet 0; ILoad I32 None o; ILocalGet 1; ILoad I32 None o; IRel I32 RGtU;
         IIf None [IConst I64 1; IReturn] []]
    | FS =>
        [ILocalGet 0; ILoad I32 None o; ILocalGet 0; ILoad I32 None (o + 4);
         ILocalGet 1; ILoad I32 None o; ILocalGet 1; ILoad I32 None (o + 4)] ++
        [ICall kstr] ++
        [ILocalTee 2; IIf None [ILocalGet 2; IExtendS; IReturn] []]
    | FU => []
    end.

  Fixpoint cols_code (cs : list (fk * N)) : list instr :=
    match cs with
    | [] => []
    | (k, o) :: cs' => col_code k o ++ cols_code cs'
    end.

  Definition f_rowcmp (cs : list (fk * N)) : func :=
    mk_func [I32; I32] [I64] [I32] (cols_code cs ++ [IConst I64 0]).
End RowCmp.

Lemma le_Z_bound : forall bs, 0 <= le_Z bs < 2 ^ (8 * Z.of_nat (List.length bs)).
Proof.
  induction bs as [|b bs IH]; cbn [le_Z List.length]; [cbn; lia |].
  unfold Z_of_byte. pose proof (byte_lt_256 b).
  rewrite Nat2Z.inj_succ, Z.mul_succ_r, Z.pow_add_r by lia.
  change (2 ^ 8) with 256. nia.
Qed.

Lemma read_bytes_length : forall f a k, List.length (read_bytes f a k) = k.
Proof. intros f a k. revert a. induction k; intros a; cbn; auto. Qed.

Lemma ld_bound : forall m a k, 0 <= ld m a k < 2 ^ (8 * Z.of_nat k).
Proof.
  intros m a k. unfold ld. pose proof (le_Z_bound (read_bytes (mem_bytes m) a k)) as H.
  rewrite read_bytes_length in H. exact H.
Qed.

Lemma wrap_ld4 : forall m a, wrap I32 (ld m a 4) = ld m a 4.
Proof. intros m a. apply wrap_small. pose proof (ld_bound m a 4). change (8 * Z.of_nat 4) with 32 in H. lia. Qed.

Lemma wrap_le4 : forall f a, wrap I32 (le_Z (read_bytes f a 4)) = le_Z (read_bytes f a 4).
Proof. intros f a. exact (wrap_ld4 (mk_mem f 0) a). Qed.

Lemma signed_wrap64 : forall n, - 2 ^ 63 <= n < 2 ^ 63 -> signed I64 (wrap I64 n) = n.
Proof.
  intros n H. unfold signed, wrap, modulus, width. rewrite Z.mod_mod by lia.
  destruct (Z.leb_spec 0 n).
  - rewrite Z.mod_small by lia.
    destruct (Z.ltb_spec n (2 ^ (64 - 1))); lia.
  - assert (E : n mod 2 ^ 64 = n + 2 ^ 64) by (symmetry; apply Z.mod_unique with (-1); lia).
    rewrite E. destruct (Z.ltb_spec (n + 2 ^ 64) (2 ^ (64 - 1))); lia.
Qed.

Lemma wrap64_wrap : forall z, wrap I64 (wrap I64 z) = wrap I64 z.
Proof. intros z. unfold wrap. apply Z.mod_mod. cbn. lia. Qed.

Lemma signed_cmp32 : forall c, signed I32 (wrap I32 (cmp_z c)) = cmp_z c.
Proof. intros []; reflexivity. Qed.

Lemma value_cmp_int : forall a b, value_cmp (VInt a) (VInt b) = Z.compare a b.
Proof. reflexivity. Qed.

Section RowCmpProof.
  Variables (M : wmodule) (kstr : nat) (F : nat).
  Hypothesis Hk : nth_error (wm_funcs M) kstr = Some f_strcmp.
  Variables (pa pb : Z) (m : mem) (gs : list val).
  Hypothesis Hpa : 0 <= pa < 2 ^ 32.
  Hypothesis Hpb : 0 <= pb < 2 ^ 32.

  Definition rstate (l2 : Z) : state := mk_state [V32 pa; V32 pb; V32 l2] gs m.

  (** What running a column's code from [rstate l2] gives, by the
      comparison of the column's values. *)
  Definition col_out (c : comparison) (o : outcome) : Prop :=
    match c with
    | Eq => exists l2, o = ONormal (rstate l2) []
    | _ => exists s', o = OReturn s' [V64 (wrap I64 (cmp_z c))] /\ s_mem s' = m /\ s_globals s' = gs
    end.

  Definition str_ok (v : value) : Prop :=
    match v with VStr s => (String.length s < F)%nat | _ => True end.

  Lemma wrap_pa' : wrap I32 pa = pa. Proof. apply wrap_small. exact Hpa. Qed.
  Lemma wrap_pb' : wrap I32 pb = pb. Proof. apply wrap_small. exact Hpb. Qed.

  Lemma Nof8 : N.of_nat 8 = 8%N. Proof. reflexivity. Qed.
  Lemma Nof4 : N.of_nat 4 = 4%N. Proof. reflexivity. Qed.

  Ltac go2 := repeat (progress (
    cbn [seq step exec_basic nth_error as_t eval_rel bool_val set_val typeof vt_eqb
         block_out bt_arity exec_load access_width option_map fst snd with_locals
         mkval s_locals s_mem s_globals List.app Z.eqb Z.ltb Z.compare Pos.compare Pos.compare_cont Nat.eqb Datatypes.length rstate];
    rewrite ?Nof8, ?Nof4, ?wrap_pa', ?wrap_pb', ?wrap_wrap, ?wrap1, ?wrap0, ?wrap_ld4, ?wrap_le4;
    repeat match goal with H : le_Z _ = _ |- _ => rewrite H end;
    repeat match goal with H : in_bounds _ _ _ = true |- _ => rewrite H end)).

  Lemma col_spec_FI : forall o l2 n1 n2,
    fval_at m (Z.to_N pa + o) FI (VInt n1) -> fval_at m (Z.to_N pb + o) FI (VInt n2) ->
    col_out (value_cmp (VInt n1) (VInt n2))
      (seq (step M (exec (S F) M)) (col_code kstr FI o) (rstate l2) []).
  Proof.
    intros o l2 n1 n2 [R1 [B1 L1]] [R2 [B2 L2]]. unfold ld in L1, L2.
    unfold col_code. go2.
    rewrite !signed_wrap64 by assumption. cbn [value_cmp].
    destruct (Z.ltb_spec n1 n2) as [Lt12|Ge12]; go2.
    - rewrite (proj2 (Z.compare_lt_iff _ _) Lt12). cbn. eexists. auto.
    - rewrite !signed_wrap64 by assumption.
      destruct (Z.ltb_spec n2 n1) as [Lt21|Ge21]; go2.
      + rewrite (proj2 (Z.compare_gt_iff _ _) Lt21). cbn. eexists. auto.
      + replace (n1 ?= n2) with Eq by (symmetry; apply Z.compare_eq_iff; lia).
        cbn. eexists. reflexivity.
  Qed.

  Lemma col_spec_FB : forall o l2 b1 b2,
    fval_at m (Z.to_N pa + o) FB (VBool b1) -> fval_at m (Z.to_N pb + o) FB (VBool b2) ->
    col_out (value_cmp (VBool b1) (VBool b2))
      (seq (step M (exec (S F) M)) (col_code kstr FB o) (rstate l2) []).
  Proof.
    intros o l2 b1 b2 [B1 L1] [B2 L2]. unfold ld in L1, L2.
    unfold col_code. go2.
    destruct b1, b2; go2; cbn; eexists; auto.
  Qed.

  Lemma col_spec_FS : forall o l2 s1 s2,
    fval_at m (Z.to_N pa + o) FS (VStr s1) -> fval_at m (Z.to_N pb + o) FS (VStr s2) ->
    (String.length s1 < F)%nat ->
    col_out (value_cmp (VStr s1) (VStr s2))
      (seq (step M (exec (S F) M)) (col_code kstr FS o) (rstate l2) []).
  Proof.
    intros o l2 s1 s2 [B1 [S1 N1]] [B2 [S2 N2]] HF.
    assert (Ba1 : in_bounds m (Z.to_N pa + o) 4 = true).
    { unfold in_bounds in *. apply N.leb_le. apply N.leb_le in B1. lia. }
    assert (Ba2 : in_bounds m (Z.to_N pb + o) 4 = true).
    { unfold in_bounds in *. apply N.leb_le. apply N.leb_le in B2. lia. }
    assert (Bb1 : in_bounds m (Z.to_N pa + (o + 4)) 4 = true).
    { unfold in_bounds in *. apply N.leb_le. apply N.leb_le in B1. lia. }
    assert (Bb2 : in_bounds m (Z.to_N pb + (o + 4)) 4 = true).
    { unfold in_bounds in *. apply N.leb_le. apply N.leb_le in B2. lia. }
    clear B1 B2.
    rewrite <- N.add_assoc in N1, N2.
    unfold col_code. rewrite !seq_app.
    set (pre := [ILocalGet 0; ILoad I32 None o; ILocalGet 0; ILoad I32 None (o + 4);
         ILocalGet 1; ILoad I32 None o; ILocalGet 1; ILoad I32 None (o + 4)]).
    assert (Hpre : seq (step M (exec (S F) M)) pre (rstate l2) [] =
      ONormal (rstate l2) [V32 (Z.of_nat (String.length s2)); V32 (ld m (Z.to_N pb + o) 4);
                           V32 (Z.of_nat (String.length s1)); V32 (ld m (Z.to_N pa + o) 4)]).
    { unfold pre. unfold ld in *. go2. reflexivity. }
    rewrite Hpre. cbn [seq List.app].
    rewrite (strcmp_str M F kstr (rstate l2) [] _ _ s1 s2 Hk S1 S2 HF).
    unfold cmp_val. go2. cbn [value_cmp].
    destruct (str_cmp s1 s2); go2; cbn; unfold rstate; eexists; repeat split; reflexivity.
  Qed.

  Lemma col_spec : forall k o l2 u w,
    fval_at m (Z.to_N pa + o) k u -> fval_at m (Z.to_N pb + o) k w -> str_ok u ->
    col_out (value_cmp u w) (seq (step M (exec (S F) M)) (col_code kstr k o) (rstate l2) []).
  Proof.
    intros k o l2 u w Hu Hw Hs.
    destruct k, u, w; cbn [fval_at] in Hu, Hw; try contradiction.
    - apply col_spec_FI; assumption.
    - apply col_spec_FB; assumption.
    - apply col_spec_FS; assumption.
    - cbn. eexists. reflexivity.
  Qed.

  Lemma cols_spec : forall cs us ws l2,
    row_at m (Z.to_N pa) cs us -> row_at m (Z.to_N pb) cs ws -> Forall str_ok us ->
    col_out (rows_cmp us ws) (seq (step M (exec (S F) M)) (cols_code kstr cs) (rstate l2) []).
  Proof.
    induction cs as [|[k o] cs IH]; intros [|u us] [|w ws] l2 Hu Hw Hs; cbn [row_at] in Hu, Hw;
      try contradiction.
    - cbn. eexists. reflexivity.
    - destruct Hu as [Hu Hus]. destruct Hw as [Hw Hws]. inversion Hs as [|? ? Hs1 Hss]; subst.
      cbn [cols_code rows_cmp]. rewrite seq_app.
      pose proof (col_spec k o l2 u w Hu Hw Hs1) as C.
      destruct (value_cmp u w); cbn [col_out] in C.
      + destruct C as [l2' E]. rewrite E. apply IH; assumption.
      + destruct C as [s' [E [E1 E2]]]. rewrite E. cbn. eexists. auto.
      + destruct C as [s' [E [E1 E2]]]. rewrite E. cbn. eexists. auto.
  Qed.

End RowCmpProof.

(** Calling [f_rowcmp ks] on two rows of columns [ks] in memory returns their
    [rows_cmp] as an i64 -1, 0 or 1. *)
Theorem rowcmp_call : forall M kstr F k cs (s : state) st pa pb us ws,
  nth_error (wm_funcs M) kstr = Some f_strcmp ->
  nth_error (wm_funcs M) k = Some (f_rowcmp kstr cs) ->
  0 <= pa < 2 ^ 32 -> 0 <= pb < 2 ^ 32 ->
  row_at (s_mem s) (Z.to_N pa) cs us -> row_at (s_mem s) (Z.to_N pb) cs ws ->
  Forall (str_ok F) us ->
  step M (exec (S (S F)) M) (ICall k) s (V32 pb :: V32 pa :: st)
  = ONormal s (V64 (wrap I64 (cmp_z (rows_cmp us ws))) :: st).
Proof.
  intros M kstr F k cs [locs gs m] st pa pb us ws Hstr Hk Hpa Hpb Hu Hw Hs.
  cbn [s_mem] in Hu, Hw.
  cbn [step]. rewrite Hk.
  cbn [f_rowcmp fn_params fn_results fn_locals fn_body Datatypes.length Nat.leb firstn rev
       List.app args_ok vt_eqb typeof andb skipn call_locals map default_val mkval s_globals s_mem].
  change (wrap I32 0) with 0.
  rewrite exec_S, seq_app.
  pose proof (cols_spec M kstr F Hstr pa pb m gs Hpa Hpb cs us ws 0 Hu Hw Hs) as C.
  unfold rstate in C.
  destruct (rows_cmp us ws); cbn [col_out] in C.
  - destruct C as [l2 E]. rewrite E. cbn. reflexivity.
  - destruct C as [[l' g' m'] [E [E1 E2]]]. rewrite E. cbn in E1, E2 |- *. subst. reflexivity.
  - destruct C as [[l' g' m'] [E [E1 E2]]]. rewrite E. cbn in E1, E2 |- *. subst. reflexivity.
Qed.

(** ** Binary search for a row ([PRBsearch])

    [rbsearch(p, n, key) -> i64]: in the table of [n] rows of [rs] bytes at
    [p], the result of [Gir.gbs] with [row_below]: halving [lo, hi) from
    [0, n), going right when the middle row is below [key]. The middle is
    [lo + (hi - lo) / 2], which is [Nat.div2 (lo + hi)] and cannot wrap.
    Locals: 3 lo, 4 hi, 5 mid. *)

Fixpoint rbs (fuel : nat) (key : list value) (t : list (list value)) (lo hi : nat) : option nat :=
  match fuel with
  | O => None
  | S f =>
      if Nat.ltb lo hi then
        let mid := Nat.div2 (lo + hi) in
        match nth_error t mid with
        | Some x =>
            match rows_cmp x key with
            | Lt => rbs f key t (S mid) hi
            | _ => rbs f key t lo mid
            end
        | None => None
        end
      else Some lo
  end.

Section RBsearch.
  Variables (krow : nat) (rs : Z).

  Definition rbs_pre : list instr := [
    ILocalGet 3; ILocalGet 4; IRel I32 RLtU; IEqz I32; IBrIf 1;
    ILocalGet 3; ILocalGet 4; ILocalGet 3; IBin I32 BSub; IConst I32 1; IBin I32 BShrU;
    IBin I32 BAdd; ILocalSet 5;
    ILocalGet 0; ILocalGet 5; IConst I32 rs; IBin I32 BMul; IBin I32 BAdd; ILocalGet 2].

  Definition rbs_post : list instr := [
    IConst I64 0; IRel I64 RLtS;
    IIf None [ILocalGet 5; IConst I32 1; IBin I32 BAdd; ILocalSet 3] [ILocalGet 5; ILocalSet 4];
    IBr 0].

  Definition rbs_loop : list instr := rbs_pre ++ [ICall krow] ++ rbs_post.

  Definition f_rbsearch : func :=
    mk_func [I32; I32; I32] [I64] [I32; I32; I32]
      [ILocalGet 1; ILocalSet 4; IBlock None [ILoop None rbs_loop]; ILocalGet 3; IExtendU].
End RBsearch.

Lemma lt_cmp : forall c,
  (signed I64 (wrap I64 (cmp_z c)) <? signed I64 (wrap I64 0)) = match c with Lt => true | _ => false end.
Proof. intros []; reflexivity. Qed.

Lemma str_ok_mono : forall F F' v, (F <= F')%nat -> str_ok F v -> str_ok F' v.
Proof. intros F F' [] H; cbn; auto; lia. Qed.

Lemma mid_eq : forall lo hi, (lo <= hi)%nat ->
  Z.of_nat lo + (Z.of_nat hi - Z.of_nat lo) / 2 = Z.of_nat (Nat.div2 (lo + hi)).
Proof.
  intros lo hi H. rewrite Nat.div2_div, Nat2Z.inj_div, Nat2Z.inj_add.
  replace (Z.of_nat lo + Z.of_nat hi) with ((Z.of_nat hi - Z.of_nat lo) + Z.of_nat lo * 2) by lia.
  rewrite Z.div_add by lia. cbn. lia.
Qed.

Section RBProof.
  Variables (M : wmodule) (kstr krow : nat) (cs : list (fk * N)) (rs p pk : Z).
  Variables (t : list (list value)) (kv : list value) (m : mem) (gs : list val) (G : nat).
  Hypothesis Hstr : nth_error (wm_funcs M) kstr = Some f_strcmp.
  Hypothesis Hrow : nth_error (wm_funcs M) krow = Some (f_rowcmp kstr cs).
  Hypothesis Hp : 0 <= p.
  Hypothesis Hrs : 0 < rs.
  Hypothesis Hfit : p + Z.of_nat (List.length t) * rs < 2 ^ 32.
  Hypothesis Htab : forall i r, nth_error t i = Some r ->
    row_at m (Z.to_N (p + Z.of_nat i * rs)) cs r /\ Forall (str_ok G) r.
  Hypothesis Hpk : 0 <= pk < 2 ^ 32.
  Hypothesis Hkey : row_at m (Z.to_N pk) cs kv.

  Definition bstate (lo hi : nat) (v5 : Z) : state :=
    mk_state [V32 p; V32 (Z.of_nat (List.length t)); V32 pk; V32 (Z.of_nat lo); V32 (Z.of_nat hi); V32 v5] gs m.

  Lemma len_small : Z.of_nat (List.length t) < 2 ^ 32.
  Proof. nia. Qed.

  Lemma wrap_nat : forall x, (x <= List.length t)%nat -> wrap I32 (Z.of_nat x) = Z.of_nat x.
  Proof. intros x Hx. apply wrap_small. pose proof len_small. lia. Qed.

  Ltac go3 := repeat (progress (
    cbn [seq step exec_basic nth_error as_t eval_rel eval_bin bool_val set_val typeof vt_eqb
         block_out bt_arity with_locals mkval s_locals s_mem s_globals List.app
         Z.eqb Z.ltb Z.compare Pos.compare Pos.compare_cont Nat.eqb Nat.leb Datatypes.length firstn];
    rewrite ?wrap_wrap, ?wrap1, ?wrap0;
    repeat match goal with H : wrap I32 _ = _ |- _ => rewrite H end)).

  Lemma rbs_loop_spec : forall f lo hi v5 F r,
    (lo <= hi)%nat -> (hi <= List.length t)%nat ->
    rbs f kv t lo hi = Some r -> (f + G + 2 <= F)%nat ->
    exists hi' v5', step M (exec F M) (ILoop None (rbs_loop krow rs)) (bstate lo hi v5) [] =
                    OBranch 0 (bstate r hi' v5') [].
  Proof.
    induction f as [|f IH]; intros lo hi v5 F r Hlh Hht Hr HF; [discriminate |].
    cbn [rbs] in Hr.
    cbn [step]. unfold rbs_loop. rewrite seq_app.
    remember (seq (step M (exec F M)) ([ICall krow] ++ rbs_post)) as REST eqn:HREST.
    unfold rbs_pre, bstate.
    pose proof (wrap_nat lo ltac:(lia)) as Wl. pose proof (wrap_nat hi ltac:(lia)) as Wh.
    go3.
    destruct (Nat.ltb_spec lo hi) as [Llh|Llh].
    2: { injection Hr as <-.
         rewrite (proj2 (Z.ltb_ge (Z.of_nat lo) (Z.of_nat hi)) ltac:(lia)). go3.
         exists hi, v5. reflexivity. }
    rewrite (proj2 (Z.ltb_lt (Z.of_nat lo) (Z.of_nat hi)) ltac:(lia)). go3.
    change (1 mod width I32) with 1.
    pose proof len_small as Ls.
    assert (Wp : wrap I32 p = p) by (apply wrap_small; nia). rewrite Wp.
    assert (Wd : wrap I32 (Z.of_nat hi - Z.of_nat lo) = Z.of_nat hi - Z.of_nat lo) by (apply wrap_small; lia).
    rewrite Wd, Z.shiftr_div_pow2 by lia. change (2 ^ 1) with 2.
    assert (Wh2 : wrap I32 ((Z.of_nat hi - Z.of_nat lo) / 2) = (Z.of_nat hi - Z.of_nat lo) / 2).
    { apply wrap_small. split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]. }
    rewrite Wh2, mid_eq by lia. set (mid := Nat.div2 (lo + hi)) in *.
    assert (Hmid : (lo <= mid < hi)%nat) by (unfold mid; rewrite Nat.div2_div;
      split; [apply Nat.div_le_lower_bound | apply Nat.Div0.div_lt_upper_bound]; lia).
    rewrite (wrap_nat mid) by lia.
    assert (Wr : wrap I32 rs = rs) by (apply wrap_small; nia). rewrite Wr.
    assert (Wm : wrap I32 (Z.of_nat mid * rs) = Z.of_nat mid * rs) by (apply wrap_small; nia). rewrite Wm.
    assert (Wa : wrap I32 (p + Z.of_nat mid * rs) = p + Z.of_nat mid * rs) by (apply wrap_small; nia). rewrite Wa.

    destruct (nth_error t mid) as [x|] eqn:Ex; [| discriminate].
    destruct (Htab mid x Ex) as [Hx Hxs].
    subst REST. unfold with_locals. cbn [seq List.app].
    destruct F as [|[|F0]]; [lia | lia |].
    rewrite (rowcmp_call M kstr F0 krow cs _ [] (p + Z.of_nat mid * rs) pk x kv Hstr Hrow) by
      (cbn [s_mem]; first [nia | assumption | (eapply Forall_impl; [| exact Hxs]; intros; eapply str_ok_mono; [| eassumption]; lia)]).
    unfold rbs_post. go3.
    destruct (rows_cmp x kv) eqn:Ec; go3; rewrite lt_cmp; go3.
    - (* not below: hi := mid *)
      unfold with_locals. cbn [s_globals s_mem]. rewrite exec_S. cbn [seq].
      destruct (IH lo mid (Z.of_nat mid) (S F0) r) as [h [v E]]; try lia; [exact Hr |].
      unfold bstate, rbs_loop, rbs_pre, rbs_post in E. cbn [List.app] in E. rewrite E.
      exists h, v. reflexivity.
    - (* below: lo := mid + 1 *)
      rewrite (wrap_nat mid) by lia.
      assert (W1 : wrap I32 (Z.of_nat mid + 1) = Z.of_nat (S mid)) by
        (rewrite <- (wrap_nat (S mid)) by lia; f_equal; lia).
      rewrite W1.
      unfold with_locals. cbn [s_globals s_mem]. rewrite exec_S. cbn [seq].
      destruct (IH (S mid) hi (Z.of_nat mid) (S F0) r) as [h [v E]]; try lia; [exact Hr |].
      unfold bstate, rbs_loop, rbs_pre, rbs_post in E. cbn [List.app] in E. rewrite E.
      exists h, v. reflexivity.
    - unfold with_locals. cbn [s_globals s_mem]. rewrite exec_S. cbn [seq].
      destruct (IH lo mid (Z.of_nat mid) (S F0) r) as [h [v E]]; try lia; [exact Hr |].
      unfold bstate, rbs_loop, rbs_pre, rbs_post in E. cbn [List.app] in E. rewrite E.
      exists h, v. reflexivity.
  Qed.

  Lemma rbs_range : forall f lo hi r, (lo <= hi)%nat -> rbs f kv t lo hi = Some r -> (lo <= r <= hi)%nat.
  Proof.
    induction f as [|f IH]; intros lo hi r Hlh Hr; cbn [rbs] in Hr; [discriminate |].
    destruct (Nat.ltb_spec lo hi) as [L|L]; [| injection Hr as <-; lia].
    assert (Hmid : (lo <= Nat.div2 (lo + hi) < hi)%nat) by (rewrite Nat.div2_div;
      split; [apply Nat.div_le_lower_bound | apply Nat.Div0.div_lt_upper_bound]; lia).
    destruct (nth_error t (Nat.div2 (lo + hi))); [| discriminate].
    destruct (rows_cmp l kv); apply IH in Hr; lia.
  Qed.

  (** Calling [f_rbsearch krow rs] on the table [(p, length t)] and the key
      row at [pk] returns [rbs]'s answer, when [rbs] has one with [f]
      halvings and the call has fuel for them and for the string
      comparisons (strings of the table's rows shorter than [G]). *)
  Theorem rbsearch_call : forall F krb f r (s : state) st,
    nth_error (wm_funcs M) krb = Some (f_rbsearch krow rs) ->
    s_mem s = m -> s_globals s = gs ->
    rbs f kv t 0 (List.length t) = Some r -> (f + G + 2 <= F)%nat ->
    step M (exec (S F) M) (ICall krb) s (V32 pk :: V32 (Z.of_nat (List.length t)) :: V32 p :: st)
    = ONormal s (V64 (Z.of_nat r) :: st).
  Proof.
    intros F krb f r [locs gs' m'] st Hk Hm Hg Hr HF. cbn in Hm, Hg. subst m' gs'.
    cbn [step]. rewrite Hk.
    cbn [f_rbsearch fn_params fn_results fn_locals fn_body Datatypes.length Nat.leb firstn rev
         List.app args_ok vt_eqb typeof andb skipn call_locals map default_val mkval s_globals s_mem].
    rewrite wrap0, exec_S.
    cbn [seq step exec_basic nth_error set_val typeof vt_eqb with_locals s_locals s_globals s_mem].
    destruct (rbs_loop_spec f 0 (List.length t) 0 F r) as [h [v E]]; try lia; [exact Hr |].
    unfold bstate in E. cbn [Z.of_nat] in E. cbn [step] in E. unfold with_locals. cbn [s_globals s_mem]. rewrite E.
    pose proof (rbs_range f 0 (List.length t) r ltac:(lia) Hr) as Rr.
    cbn [block_out bt_arity Nat.leb firstn List.app seq step exec_basic nth_error s_locals
         call_out Datatypes.length Nat.eqb skipn].
    rewrite (wrap_nat r) by lia. reflexivity.
  Qed.
End RBProof.

(** ** Table equality ([PTabEq])

    [tabeq(pa, na, pb, nb) -> i32]: 1 when the two tables of [rs]-byte rows
    hold the same rows in order ([Gir.tabs_eqb] by [row_cmp]), else 0.
    Locals: 4 the index. *)

Fixpoint tabs_eqv (x y : list (list value)) : bool :=
  match x, y with
  | [], [] => true
  | a :: x', b :: y' => match rows_cmp a b with Eq => tabs_eqv x' y' | _ => false end
  | _, _ => false
  end.

Section TabEq.
  Variables (krow : nat) (rs : Z).

  Definition teq_pre : list instr := [
    ILocalGet 4; ILocalGet 1; IRel I32 REq;
    IIf None [IConst I32 1; IReturn] [];
    ILocalGet 0; ILocalGet 4; IConst I32 rs; IBin I32 BMul; IBin I32 BAdd;
    ILocalGet 2; ILocalGet 4; IConst I32 rs; IBin I32 BMul; IBin I32 BAdd].

  Definition teq_post : list instr := [
    IEqz I64; IEqz I32;
    IIf None [IConst I32 0; IReturn] [];
    ILocalGet 4; IConst I32 1; IBin I32 BAdd; ILocalSet 4;
    IBr 0].

  Definition teq_loop : list instr := teq_pre ++ [ICall krow] ++ teq_post.

  Definition f_tabeq : func :=
    mk_func [I32; I32; I32; I32] [I32] [I32]
      [ILocalGet 1; ILocalGet 3; IRel I32 RNe; IIf None [IConst I32 0; IReturn] [];
       ILoop None teq_loop; IUnreachable].
End TabEq.

Lemma skipn_nth_error : forall {A} (l : list A) i a, nth_error l i = Some a ->
  skipn i l = a :: skipn (S i) l.
Proof.
  intros A. induction l as [|b l IH]; intros [|i] a H; cbn in *; try discriminate.
  - injection H as <-. reflexivity.
  - apply IH. exact H.
Qed.

Lemma skipn_len_gen : forall {A} (l : list A), skipn (List.length l) l = [].
Proof. intros A l. apply skipn_all. Qed.

Lemma eqz_cmp : forall c,
  (wrap I32 (if wrap I32 (if wrap I64 (cmp_z c) =? 0 then 1 else 0) =? 0 then 1 else 0) =? 0)
  = match c with Eq => true | _ => false end.
Proof. intros []; reflexivity. Qed.

Section TEProof.
  Variables (M : wmodule) (kstr krow : nat) (cs : list (fk * N)) (rs pa pb : Z).
  Variables (x y : list (list value)) (m : mem) (gs : list val) (G : nat).
  Hypothesis Hstr : nth_error (wm_funcs M) kstr = Some f_strcmp.
  Hypothesis Hrow : nth_error (wm_funcs M) krow = Some (f_rowcmp kstr cs).
  Hypothesis Hrs : 0 < rs.
  Hypothesis Hpa : 0 <= pa.
  Hypothesis Hpb : 0 <= pb.
  Hypothesis Hlen : List.length x = List.length y.
  Hypothesis Hfa : pa + Z.of_nat (List.length x) * rs < 2 ^ 32.
  Hypothesis Hfb : pb + Z.of_nat (List.length y) * rs < 2 ^ 32.
  Hypothesis Hta : forall i r, nth_error x i = Some r ->
    row_at m (Z.to_N (pa + Z.of_nat i * rs)) cs r /\ Forall (str_ok G) r.
  Hypothesis Htb : forall i r, nth_error y i = Some r -> row_at m (Z.to_N (pb + Z.of_nat i * rs)) cs r.

  Local Notation n := (Z.of_nat (List.length x)).

  Definition tstate (i : nat) : state := mk_state [V32 pa; V32 n; V32 pb; V32 n; V32 (Z.of_nat i)] gs m.

  Lemma te_len_small : n < 2 ^ 32.
  Proof. nia. Qed.

  Lemma te_wrap_nat : forall i, (i <= List.length x)%nat -> wrap I32 (Z.of_nat i) = Z.of_nat i.
  Proof. intros i Hi. apply wrap_small. pose proof te_len_small. lia. Qed.

  Ltac go4 := repeat (progress (
    cbn [seq step exec_basic nth_error as_t eval_rel eval_bin bool_val set_val typeof vt_eqb
         block_out bt_arity with_locals mkval s_locals s_mem s_globals List.app
         Z.eqb Z.ltb Z.compare Pos.compare Pos.compare_cont Nat.eqb Nat.leb Datatypes.length firstn];
    rewrite ?wrap_wrap, ?wrap1, ?wrap0;
    repeat match goal with H : wrap I32 _ = _ |- _ => rewrite H end)).

  Lemma teq_loop_spec : forall k i F,
    (List.length x - i = k)%nat -> (i <= List.length x)%nat -> (k + G + 2 <= F)%nat ->
    exists s', step M (exec F M) (ILoop None (teq_loop krow rs)) (tstate i) [] =
               OReturn s' [V32 (if tabs_eqv (skipn i x) (skipn i y) then 1 else 0)]
            /\ s_mem s' = m /\ s_globals s' = gs.
  Proof.
    induction k as [|k IH]; intros i F Hk Hi HF.
    all: cbn [step]; unfold teq_loop; rewrite seq_app.
    all: remember (seq (step M (exec F M)) ([ICall krow] ++ teq_post)) as REST eqn:HREST.
    all: unfold teq_pre, tstate.
    all: pose proof (te_wrap_nat i Hi) as Wi.
    all: pose proof te_len_small as Ls.
    all: assert (Wn : wrap I32 n = n) by (apply wrap_small; lia).
    all: go4.
    - (* the end of the tables *)
      assert (Ei : i = List.length x) by lia. subst i. rewrite Z.eqb_refl. go4.
      rewrite skipn_len_gen, Hlen, skipn_len_gen. cbn. eexists. auto.
    - assert (Ez : (Z.of_nat i =? n) = false) by (apply Z.eqb_neq; lia).
      rewrite Ez. go4.
      assert (Wr : wrap I32 rs = rs) by (apply wrap_small; nia). rewrite Wr.
      assert (Wma : wrap I32 (Z.of_nat i * rs) = Z.of_nat i * rs) by (apply wrap_small; nia). rewrite Wma.
      assert (Wpa : wrap I32 pa = pa) by (apply wrap_small; nia).
      assert (Wpb : wrap I32 pb = pb) by (apply wrap_small; nia).
      rewrite Wpa, Wpb.
      assert (Waa : wrap I32 (pa + Z.of_nat i * rs) = pa + Z.of_nat i * rs) by (apply wrap_small; nia).
      assert (Wab : wrap I32 (pb + Z.of_nat i * rs) = pb + Z.of_nat i * rs) by (apply wrap_small; nia).
      rewrite Waa, Wab.
      destruct (nth_error x i) as [a|] eqn:Ea; [| apply nth_error_None in Ea; lia].
      destruct (nth_error y i) as [b|] eqn:Eb; [| apply nth_error_None in Eb; lia].
      destruct (Hta i a Ea) as [Ha Has]. pose proof (Htb i b Eb) as Hb.
      subst REST. unfold with_locals. cbn [seq List.app s_globals s_mem].
      destruct F as [|[|F0]]; [lia | lia |].
      rewrite (rowcmp_call M kstr F0 krow cs _ [] (pa + Z.of_nat i * rs) (pb + Z.of_nat i * rs) a b Hstr Hrow) by
        (cbn [s_mem]; first [nia | assumption | (eapply Forall_impl; [| exact Has]; intros; eapply str_ok_mono; [| eassumption]; lia)]).
      unfold teq_post. go4. rewrite eqz_cmp.
      rewrite (skipn_nth_error x i a Ea), (skipn_nth_error y i b Eb). cbn [tabs_eqv].
      destruct (rows_cmp a b); go4.
      + assert (W1 : wrap I32 (Z.of_nat i + 1) = Z.of_nat (S i)) by
          (rewrite <- (te_wrap_nat (S i)) by lia; f_equal; lia).
        rewrite W1. unfold with_locals. cbn [s_globals s_mem]. rewrite exec_S. cbn [seq].
        destruct (IH (S i) (S F0)) as [s' [E [E1 E2]]]; try lia.
        unfold tstate, teq_loop, teq_pre, teq_post in E. cbn [List.app] in E. rewrite E.
        eexists. auto.
      + cbn. eexists. auto.
      + cbn. eexists. auto.
  Qed.

  Theorem tabeq_call : forall F kte (s : state) st,
    nth_error (wm_funcs M) kte = Some (f_tabeq krow rs) ->
    s_mem s = m -> s_globals s = gs -> (List.length x + G + 2 <= F)%nat ->
    step M (exec (S F) M) (ICall kte) s
      (V32 (Z.of_nat (List.length y)) :: V32 pb :: V32 n :: V32 pa :: st)
    = ONormal s (V32 (if tabs_eqv x y then 1 else 0) :: st).
  Proof.
    intros F kte [locs gs' m'] st Hk Hm Hg HF. cbn in Hm, Hg. subst m' gs'.
    cbn [step]. rewrite Hk.
    cbn [f_tabeq fn_params fn_results fn_locals fn_body Datatypes.length Nat.leb firstn rev
         List.app args_ok vt_eqb typeof andb skipn call_locals map default_val mkval s_globals s_mem].
    rewrite wrap0, exec_S.
    pose proof te_len_small as Ls.
    assert (Wn : wrap I32 n = n) by (apply wrap_small; lia).
    rewrite <- Hlen. go4. rewrite ?Z.eqb_refl. go4.
    destruct (teq_loop_spec (List.length x) 0 F) as [s' [E [E1 E2]]]; try lia.
    unfold tstate in E. cbn [Z.of_nat skipn] in E. cbn [step block_out bt_arity] in E.
    unfold with_locals. cbn [s_globals s_mem]. rewrite E.
    destruct s' as [l' g' m'']. cbn in E1, E2. subst. reflexivity.
  Qed.
End TEProof.
