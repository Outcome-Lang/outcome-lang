(** * WasmArena: primitives that allocate in the arena

    Primitives that build new values (strings, lists of rows) take memory
    from the arena through the module's allocator, function [ka] (function 0
    in GirWasm's modules). Until GirWasm.v's allocator and its proof are
    committed, its behaviour is the predicate [alloc_ok M ka] below, taken
    as a hypothesis by every theorem here (each says so). GirWasm's
    allocator (function 0) satisfies it: [WasmArenaAlloc.alloc_ok_0], from
    [GirWasmAlloc.alloc_spec].

    The arena's top is global 0 ([V32 hp]). [alloc(n)] returns a pointer [q]
    to [n] bytes in [[hp, hp')], raises the top to [hp'], changes no byte
    below the old top and does not shrink the memory; or it traps. Everything
    a primitive reads lies below the top it is called with, so it is
    unaffected by what the primitive writes ([agree_below]). *)

From Stdlib Require Import ZArith NArith List Bool String Lia.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Order WasmSub WasmPrims.
From OC Require GirWasm.
Import ListNotations.

Local Open Scope Z_scope.

(** [m'] has [m]'s bytes below [lim] and is no smaller. *)
Definition agree_below (lim : N) (m m' : mem) : Prop :=
  (forall a, (a < lim)%N -> mem_bytes m' a = mem_bytes m a) /\ (mem_size m <= mem_size m')%N.

Lemma agree_below_refl : forall lim m, agree_below lim m m.
Proof. intros lim m. split; [reflexivity | lia]. Qed.

Lemma agree_below_trans : forall lim m1 m2 m3,
  agree_below lim m1 m2 -> agree_below lim m2 m3 -> agree_below lim m1 m3.
Proof.
  intros lim m1 m2 m3 [A1 S1] [A2 S2]. split; [| lia].
  intros a Ha. rewrite A2, A1; auto.
Qed.

Lemma agree_below_mono : forall lim lim' m m', (lim' <= lim)%N ->
  agree_below lim m m' -> agree_below lim' m m'.
Proof. intros lim lim' m m' H [A S]. split; auto. intros a Ha. apply A. lia. Qed.

(** Bytes below [lim] stay where they are. *)
Lemma bytes_at_agree : forall lim m m' p bs,
  agree_below lim m m' -> p + Z.of_nat (List.length bs) <= Z.of_N lim ->
  bytes_at m p bs -> bytes_at m' p bs.
Proof.
  intros lim m m' p bs [A S] Hl [H0 [H1 [H2 H3]]].
  repeat split; try lia.
  intros j Hj. rewrite A by lia. apply H3. exact Hj.
Qed.

(** What a call of the allocator does. *)
Definition alloc_res (s : state) (st : list val) (n hp : Z) (g' : list val) (o : outcome) : Prop :=
  o = OTrap \/
  exists q hp' m', o = ONormal (mk_state (s_locals s) (V32 hp' :: g') m') (V32 q :: st) /\
    hp <= q /\ q + n <= hp' /\ hp' <= Z.of_N (mem_size m') /\ hp' < 2 ^ 32 /\
    (mem_pages m' <= max_pages)%N /\ agree_below (Z.to_N hp) (s_mem s) m'.

Definition alloc_ok (M : wmodule) (ka : nat) : Prop :=
  forall F (s : state) st n hp g',
    s_globals s = V32 hp :: g' -> GirWasm.arena (s_globals s) (s_mem s) (Z.to_N hp) ->
    0 <= hp < 2 ^ 32 -> 0 <= n < 2 ^ 32 ->
    alloc_res s st n hp g' (step M (exec (S F) M) (ICall ka) s (V32 n :: st)).

Lemma list_byte_of_string_app : forall a b,
  list_byte_of_string (a ++ b) = list_byte_of_string a ++ list_byte_of_string b.
Proof.
  intros a b. unfold list_byte_of_string. rewrite <- map_app. f_equal.
  induction a as [|c a IH]; simpl; [reflexivity | f_equal; exact IH].
Qed.

(** ** String concatenation ([OConcat])

    [concat(pa, la, pb, lb) -> (q, la + lb)]: traps when the length does not
    fit 32 bits, allocates [la + lb] bytes and copies both strings there.
    Local 4: [q]. *)

Section Concat.
  Variable ka : nat.

  Definition concat_pre : list instr := [
    ILocalGet 1; ILocalGet 3; IBin I32 BAdd; ILocalGet 1; IRel I32 RLtU;
    IIf None [IUnreachable] [];
    ILocalGet 1; ILocalGet 3; IBin I32 BAdd].

  Definition concat_post : list instr := [
    ILocalSet 4;
    ILocalGet 4; ILocalGet 0; ILocalGet 1; IMemCopy;
    ILocalGet 4; ILocalGet 1; IBin I32 BAdd; ILocalGet 2; ILocalGet 3; IMemCopy;
    ILocalGet 4; ILocalGet 1; ILocalGet 3; IBin I32 BAdd].

  Definition f_concat : func :=
    mk_func [I32; I32; I32; I32] [I32; I32] [I32] (concat_pre ++ [ICall ka] ++ concat_post).
End Concat.

Ltac goa := repeat (progress (
  cbn [seq step exec_basic nth_error as_t eval_rel eval_bin bool_val set_val typeof vt_eqb
       block_out bt_arity with_locals with_mem mkval s_locals s_mem s_globals List.app
       Z.eqb Z.ltb Z.leb Z.compare Pos.compare Pos.compare_cont Nat.eqb Nat.leb
       Datatypes.length firstn call_out mem_pages mem_bytes andb];
  rewrite ?wrap_wrap, ?wrap1, ?wrap0;
  repeat match goal with H : wrap I32 _ = _ |- _ => rewrite H end;
  repeat match goal with H : in_bounds _ _ _ = true |- _ => rewrite H end)).

Section ConcatProof.
  Variables (M : wmodule) (ka kc : nat).
  Hypothesis Halloc : alloc_ok M ka.
  Hypothesis Hkc : nth_error (wm_funcs M) kc = Some (f_concat ka).

  (** Concatenating two strings below the arena top: a trap, or a fresh
      string holding [A ++ B] above the old top, the top raised and nothing
      below the old top changed. (Carries the provisional [alloc_ok].) *)
  Theorem concat_call : forall F (s : state) st pa pb A B hp g',
    s_globals s = V32 hp :: g' -> GirWasm.arena (s_globals s) (s_mem s) (Z.to_N hp) -> 0 <= hp < 2 ^ 32 ->
    bytes_at (s_mem s) pa A -> pa + Z.of_nat (List.length A) <= hp ->
    bytes_at (s_mem s) pb B -> pb + Z.of_nat (List.length B) <= hp ->
    let la := Z.of_nat (List.length A) in
    let lb := Z.of_nat (List.length B) in
    let o := step M (exec (S (S F)) M) (ICall kc) s (V32 lb :: V32 pb :: V32 la :: V32 pa :: st) in
    o = OTrap \/
    exists q hp' m', o = ONormal (mk_state (s_locals s) (V32 hp' :: g') m') (V32 (la + lb) :: V32 q :: st) /\
      bytes_at m' q (A ++ B) /\ hp <= q /\ q + la + lb <= hp' /\ hp' <= Z.of_N (mem_size m') /\ hp' < 2 ^ 32 /\
      (mem_pages m' <= max_pages)%N /\ agree_below (Z.to_N hp) (s_mem s) m'.
  Proof.
    intros F [locs gs m] st pa pb A B hp g' Hg Har Hhp HA HAl HB HBl la lb o. subst o.
    cbn [s_globals s_mem s_locals] in *. subst gs.
    pose proof HA as [A0 [A1 [A2 A3]]]. pose proof HB as [B0 [B1 [B2 B3]]].
    assert (Wla : wrap I32 la = la) by (apply wrap_small; unfold la; lia).
    assert (Wlb : wrap I32 lb = lb) by (apply wrap_small; unfold lb; lia).
    cbn [step]. rewrite Hkc.
    cbn [f_concat fn_params fn_results fn_locals fn_body Datatypes.length Nat.leb firstn rev
         List.app args_ok vt_eqb typeof andb skipn call_locals map default_val mkval s_globals s_mem].
    rewrite wrap0, exec_S, seq_app.
    match goal with
    | |- context [seq ?e ([ICall ?k] ++ ?r)] => remember (seq e ([ICall k] ++ r)) as REST eqn:HR
    | |- context [seq ?e (ICall ?k :: ?r)] => remember (seq e (ICall k :: r)) as REST eqn:HR
    end.
    unfold concat_pre. goa.
    destruct (Z.ltb_spec (la + lb) (2 ^ 32)) as [Fit|Over].
    2: { (* the length overflows: unreachable *)
         left. assert (E : wrap I32 (la + lb) = la + lb - 2 ^ 32).
         { unfold wrap, modulus, width. symmetry. apply Z.mod_unique with 1; unfold la, lb in *; lia. }
         rewrite E. rewrite (proj2 (Z.ltb_lt (la + lb - 2 ^ 32) la) ltac:(unfold la, lb in *; lia)). goa. reflexivity. }
    assert (Wn : wrap I32 (la + lb) = la + lb) by (apply wrap_small; unfold la, lb in *; lia).
    rewrite Wn. rewrite (proj2 (Z.ltb_ge (la + lb) la) ltac:(unfold la, lb in *; lia)). goa.
    subst REST. cbn [seq List.app].
    pose proof (Halloc F (mk_state [V32 pa; V32 la; V32 pb; V32 lb; V32 0] (V32 hp :: g') m)
                [] (la + lb) hp g' eq_refl Har Hhp ltac:(unfold la, lb in *; lia)) as Hal.
    unfold alloc_res in Hal.
    destruct Hal as [Et | [q [hp' [m' [Ea [Q1 [Q2 [Q3 [Q4 [Pg [Ag Sz]]]]]]]]]]].
    { left. rewrite Et. reflexivity. }
    rewrite Ea. cbn [s_locals s_mem].
    assert (Wq : wrap I32 q = q) by (apply wrap_small; unfold la, lb in *; lia).
    assert (Wqa : wrap I32 (q + la) = q + la) by (apply wrap_small; unfold la, lb in *; lia).
    assert (Wpa : wrap I32 pa = pa) by (apply wrap_small; lia).
    assert (Wpb : wrap I32 pb = pb) by (apply wrap_small; lia).
    unfold concat_post. goa.
    assert (I1 : in_bounds m' (Z.to_N q) (Z.to_N la) = true)
      by (unfold in_bounds; apply N.leb_le; unfold la, lb in *; lia).
    assert (I2 : in_bounds m' (Z.to_N pa) (Z.to_N la) = true)
      by (unfold in_bounds; apply N.leb_le; unfold la, lb in *; lia).
    goa.
    set (m1 := mk_mem (copy_bytes (mem_bytes m') (Z.to_N q) (Z.to_N pa) (Z.to_N la)) (mem_pages m')).
    assert (Sz1 : mem_size m1 = mem_size m') by reflexivity.
    assert (I3 : in_bounds m1 (Z.to_N (q + la)) (Z.to_N lb) = true)
      by (unfold in_bounds; rewrite Sz1; apply N.leb_le; unfold la, lb in *; lia).
    assert (I4 : in_bounds m1 (Z.to_N pb) (Z.to_N lb) = true)
      by (unfold in_bounds; rewrite Sz1; apply N.leb_le; unfold la, lb in *; lia).
    goa.
    right. do 3 eexists. split; [reflexivity |].
    split; [| split; [lia | split; [lia | split; [unfold m1, mem_size in *; cbn [mem_pages] in *; lia | split; [lia | split; [exact Pg |]]]]]].
    - (* the bytes *)
      repeat split.
      + lia.
      + rewrite length_app, Nat2Z.inj_add. unfold m1, mem_size in *. cbn [mem_pages] in *. unfold la, lb in *. lia.
      + rewrite length_app, Nat2Z.inj_add. unfold la, lb in *. lia.
      + intros j Hj. rewrite length_app in Hj. cbn [mem_bytes]. unfold copy_bytes, m1. cbn [mem_bytes].
        destruct (Nat.ltb_spec j (List.length A)) as [Ja|Ja].
        * rewrite app_nth1 by lia.
          destruct ((Z.to_N (q + la) <=? Z.to_N q + N.of_nat j)%N && _)%bool eqn:C2.
          { exfalso. apply andb_true_iff in C2. destruct C2 as [C2 _]. apply N.leb_le in C2. unfold la in *. lia. }
          destruct ((Z.to_N q <=? Z.to_N q + N.of_nat j)%N && _)%bool eqn:C1.
          2: { exfalso. apply andb_false_iff in C1. destruct C1 as [C1|C1];
               [apply N.leb_gt in C1 | apply N.ltb_ge in C1]; unfold la in *; lia. }
          replace (Z.to_N pa + (Z.to_N q + N.of_nat j - Z.to_N q))%N with (Z.to_N pa + N.of_nat j)%N by lia.
          rewrite Ag by (unfold la in *; lia). apply A3. exact Ja.
        * rewrite app_nth2 by lia.
          destruct ((Z.to_N (q + la) <=? Z.to_N q + N.of_nat j)%N && _)%bool eqn:C2.
          2: { exfalso. apply andb_false_iff in C2. destruct C2 as [C2|C2];
               [apply N.leb_gt in C2 | apply N.ltb_ge in C2]; unfold la, lb in *; lia. }
          set (k := (j - List.length A)%nat).
          replace (Z.to_N pb + (Z.to_N q + N.of_nat j - Z.to_N (q + la)))%N with (Z.to_N pb + N.of_nat k)%N
            by (unfold k, la in *; lia).
          destruct ((Z.to_N q <=? Z.to_N pb + N.of_nat k)%N && _)%bool eqn:C1.
          { exfalso. apply andb_true_iff in C1. destruct C1 as [C1 _]. apply N.leb_le in C1.
            unfold k, lb in *. lia. }
          rewrite Ag by (unfold k, lb in *; lia). apply B3. unfold k. lia.
    - (* nothing below the old top changed *)
      split.
      + intros a Ha. unfold copy_bytes, m1. cbn [mem_bytes].
        destruct ((Z.to_N (q + la) <=? a)%N && _)%bool eqn:C2.
        { exfalso. apply andb_true_iff in C2. destruct C2 as [C2 _]. apply N.leb_le in C2. unfold la in *. lia. }
        destruct ((Z.to_N q <=? a)%N && _)%bool eqn:C1.
        { exfalso. apply andb_true_iff in C1. destruct C1 as [C1 _]. apply N.leb_le in C1. lia. }
        apply Ag. exact Ha.
      + cbn [mem_size mem_pages]. exact Sz.
  Qed.
End ConcatProof.
