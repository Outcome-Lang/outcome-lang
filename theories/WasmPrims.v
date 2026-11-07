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

Definition f_strcmp : func :=
  mk_func [I32; I32; I32; I32] [I32] [I32; I32; I32] [ILoop None strcmp_loop; IUnreachable].

(** A comparison as [-1], [0], [1] (Gir.cmp_int). *)
Definition cmp_z (c : comparison) : Z := match c with Lt => -1 | Eq => 0 | Gt => 1 end.

Definition cmp_val (c : comparison) : val := V32 (wrap I32 (cmp_z c)).

Lemma wrap_small : forall z, 0 <= z < 2 ^ 32 -> wrap I32 z = z.
Proof. intros z H. unfold wrap, modulus, width. apply Z.mod_small. exact H. Qed.

Lemma byte_lt_256 : forall b, 0 <= Z.of_N (Byte.to_N b) < 256.
Proof.
  intros b. pose proof (Byte.to_N_bounded b). lia.
Qed.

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
    rewrite wrap0. rewrite exec_S. cbn [seq s_globals s_mem].
    destruct (strcmp_loop_spec (List.length A) 0 F
                (mk_state [V32 pa; V32 la; V32 pb; V32 lb; V32 (Z.of_nat 0); V32 0; V32 0] gs m)
                (V32 0) (V32 0)) as [s' [E1 [E2 E3]]]; auto; try lia.
    cbn [Z.of_nat] in E1. rewrite E1.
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
