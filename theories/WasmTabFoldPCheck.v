(** * WasmTabFoldPCheck: the order check of [WasmTabFoldP] ([tfd_check], [tfd_cond])

    The rows strictly increasing (a trap otherwise), and the least and the
    greatest key: one pass with a row pointer. *)

From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Sorted.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Gir WasmSub GirWasm WasmTabFold WasmTabFoldDense WasmTabFoldPV WasmTabFoldP.
Import ListNotations.

Local Open Scope Z_scope.

(** The rows' fields in memory. *)
Definition rows_at (m : N -> byte) (p : Z) (R : list r3) : Prop :=
  forall i r, nth_error R i = Some r -> forall j, (j < 3)%nat ->
    ld m (Z.to_N (p + 24 * Z.of_nat i) + N.of_nat (8 * j)) 8 = wrap I64 (fld r j).

Lemma row_ld : forall m p R i r j a off, rows_at m p R -> nth_error R i = Some r -> (j < 3)%nat ->
  0 <= p -> a = p + 24 * Z.of_nat i -> off = N.of_nat (8 * j) -> ld m (Z.to_N a + off) 8 = wrap I64 (fld r j).
Proof. intros m p R i r j a off H E Hj Hp -> ->. exact (H i r E j Hj). Qed.

Definition chk_body (kc : nat) : list instr :=
  [ILocalGet lrow; ILocalGet lend; IRel I32 RGeU; IBrIf 1;
   ILocalGet lrow; ILoad I64 None 0; ILocalSet lx;
   IBlock None
     [ILocalGet lprev; ILocalGet lx; IRel I64 RLtS; IBrIf 0;
      ILocalGet lprev; ILocalGet lx; IRel I64 RNe; IIf None [IUnreachable] [];
      ILocalGet lrow; IConst I32 24; IBin I32 BSub; ILocalSet lj;
      ILocalGet lj; ILoad I64 None 8; ILocalGet lrow; ILoad I64 None 8; IRel I64 RLtS; IBrIf 0;
      ILocalGet lj; ILoad I64 None 8; ILocalGet lrow; ILoad I64 None 8; IRel I64 RNe; IIf None [IUnreachable] [];
      ILocalGet lj; ILoad I64 None 16; ILocalGet lrow; ILoad I64 None 16; IRel I64 RLtS; IBrIf 0;
      IUnreachable];
   ILocalGet lx; ILocalSet lprev;
   ILocalGet lrow; ILoad I64 None (N.of_nat (8 * kc)); ILocalSet lkey;
   ILocalGet lkey; ILocalGet lmin; ILocalGet lkey; ILocalGet lmin; IRel I64 RLtS; ISelect; ILocalSet lmin;
   ILocalGet lkey; ILocalGet lmax; ILocalGet lkey; ILocalGet lmax; IRel I64 RGtS; ISelect; ILocalSet lmax;
   ILocalGet lrow; IConst I32 24; IBin I32 BAdd; ILocalSet lrow; IBr 0].

Definition chk_init (kc : nat) : list instr :=
  [ILocalGet 0; ILocalSet lrow;
   ILocalGet 0; ILocalGet 1; IConst I32 24; IBin I32 BMul; IBin I32 BAdd; ILocalSet lend;
   ILocalGet lrow; ILoad I64 None (N.of_nat (8 * kc)); ILocalSet lmin; ILocalGet lmin; ILocalSet lmax;
   ILocalGet lrow; ILoad I64 None 0; ILocalSet lprev;
   ILocalGet lrow; IConst I32 24; IBin I32 BAdd; ILocalSet lrow].

Lemma tfd_check_eq : forall kc, tfd_check kc =
  [ILocalGet 1; IEqz I32; IIf None [] (chk_init kc ++ [IBlock None [ILoop None (chk_body kc)]])].
Proof. reflexivity. Qed.

Ltac chk_tail b kc mn mx :=
  destruct (Z.ltb_spec (fld b kc) mn); tf_red; destruct (Z.ltb_spec mx (fld b kc)); tf_red;
  right; (split; [unfold rlt; lia | eexists; tf_fin]).

Lemma incr_sorted : forall (l : list r3),
  (forall j c d, nth_error l j = Some c -> nth_error l (S j) = Some d -> rlt c d) -> Sorted rlt l.
Proof.
  induction l as [|x l IH]; intros H; constructor.
  - apply IH. intros j c d Ec Ed. exact (H (S j) c d Ec Ed).
  - destruct l as [|y l]; constructor. exact (H 0%nat x y eq_refl eq_refl).
Qed.

Section Check.
  Variables (M : wmodule) (kc : nat) (R : list r3) (ptr : Z) (m : mem) (g : list val).
  Hypothesis Hkc : (kc < 3)%nat.
  Hypothesis HR : rows_at (mem_bytes m) ptr R.
  Hypothesis Hok : Forall rok R.
  Hypothesis Hp : 0 <= ptr.
  Hypothesis Hsz : ptr + 24 * Z.of_nat (length R) <= Z.of_N (mem_size m).
  Hypothesis H32 : ptr + 24 * Z.of_nat (length R) < 2 ^ 32.

  Lemma rok_nth : forall i r, nth_error R i = Some r -> rok r.
  Proof. intros i r E. exact (proj1 (Forall_forall _ _) Hok r (nth_error_In R i E)). Qed.

  Lemma chk_iter : forall run i a b vi vcap vT vm vk vh vs vx vout vmem vj mn mx,
    nth_error R i = Some a -> nth_error R (S i) = Some b -> in_range mn = true -> in_range mx = true ->
    let o := seq (step M run) (chk_body kc)
      (mk_state (TL ptr (Z.of_nat (length R)) vi vcap vT vm (ptr + 24 * Z.of_nat (S i)) vk vh vs vx vout vmem vj
                    (wrap I64 mn) (wrap I64 mx) (ptr + 24 * Z.of_nat (length R)) (wrap I64 (f0 a))) g m) [] in
    o = OTrap \/
    (rlt a b /\ exists j', o = OBranch 0
      (mk_state (TL ptr (Z.of_nat (length R)) vi vcap vT vm (ptr + 24 * Z.of_nat (S (S i))) (wrap I64 (key kc b)) vh vs
                    (wrap I64 (f0 b)) vout vmem j' (wrap I64 (Z.min (key kc b) mn)) (wrap I64 (Z.max (key kc b) mx))
                    (ptr + 24 * Z.of_nat (length R)) (wrap I64 (f0 b))) g m) []).
  Proof.
    intros run i a b vi vcap vT vm vk vh vs vx vout vmem vj mn mx Ea Eb Hmn Hmx o.
    pose proof (nth_error_Some R (S i)) as Ln. rewrite Eb in Ln. assert (Li : (S i < length R)%nat) by (apply Ln; discriminate).
    destruct (rok_nth i a Ea) as [Ra0 [Ra1 Ra2]]. destruct (rok_nth (S i) b Eb) as [Rb0 [Rb1 Rb2]].
    pose proof (row_ld _ _ _ (S i) b 0 (ptr + 24 * Z.of_nat (S i)) 0 HR Eb ltac:(lia) Hp eq_refl eq_refl) as Lb0.
    pose proof (row_ld _ _ _ (S i) b 1 (ptr + 24 * Z.of_nat (S i)) 8 HR Eb ltac:(lia) Hp eq_refl eq_refl) as Lb1.
    pose proof (row_ld _ _ _ (S i) b 2 (ptr + 24 * Z.of_nat (S i)) 16 HR Eb ltac:(lia) Hp eq_refl eq_refl) as Lb2.
    pose proof (row_ld _ _ _ (S i) b kc (ptr + 24 * Z.of_nat (S i)) _ HR Eb Hkc Hp eq_refl eq_refl) as Lbk.
    pose proof (row_ld _ _ _ i a 1 (ptr + 24 * Z.of_nat (S i) - 24) 8 HR Ea ltac:(lia) Hp ltac:(lia) eq_refl) as La1.
    pose proof (row_ld _ _ _ i a 2 (ptr + 24 * Z.of_nat (S i) - 24) 16 HR Ea ltac:(lia) Hp ltac:(lia) eq_refl) as La2.
    cbn [fld] in Lb0, Lb1, Lb2, La1, La2.
    pose proof (in_range_b _ Ra0). pose proof (in_range_b _ Rb0). pose proof (in_range_b _ Ra1).
    pose proof (in_range_b _ Rb1). pose proof (in_range_b _ Ra2). pose proof (in_range_b _ Rb2).
    assert (Rk : in_range (key kc b) = true) by (unfold key; destruct kc as [|[|[|]]]; cbn [fld]; assumption || lia).
    pose proof (in_range_b _ Rk). pose proof (in_range_b _ Hmn). pose proof (in_range_b _ Hmx).
    unfold o, chk_body. tf_red.
    unfold key in *.
    destruct (Z.ltb_spec (f0 a) (f0 b)) as [C0|C0]; tf_red.
    - chk_tail b kc mn mx.
    - destruct (Z.eqb_spec (f0 a) (f0 b)) as [E0|E0]; tf_red; [| left; reflexivity].
      destruct (Z.ltb_spec (f1 a) (f1 b)) as [C1|C1]; tf_red.
      + chk_tail b kc mn mx.
      + destruct (Z.eqb_spec (f1 a) (f1 b)) as [E1|E1]; tf_red; [| left; reflexivity].
        destruct (Z.ltb_spec (f2 a) (f2 b)) as [C2|C2]; tf_red; [| left; reflexivity].
        chk_tail b kc mn mx.
  Qed.

  Lemma nth_lt : forall {A} (l : list A) j x, nth_error l j = Some x -> (j < length l)%nat.
  Proof. intros A l j x E. apply nth_error_Some. rewrite E. discriminate. Qed.

  Lemma chk_loop : forall k i a vi vcap vT vm vk vh vs vx vout vmem vj mn mx F L,
    (S i + k = length R)%nat -> nth_error R i = Some a ->
    in_range mn = true -> in_range mx = true ->
    (forall j r, nth_error R j = Some r -> (j <= i)%nat -> mn <= key kc r <= mx) ->
    (k < F)%nat ->
    L = TL ptr (Z.of_nat (length R)) vi vcap vT vm (ptr + 24 * Z.of_nat (S i)) vk vh vs vx vout vmem vj
          (wrap I64 mn) (wrap I64 mx) (ptr + 24 * Z.of_nat (length R)) (wrap I64 (f0 a)) ->
    let o := step M (exec F M) (ILoop None (chk_body kc)) (mk_state L g m) [] in
    o = OTrap \/
    ((forall j c d, nth_error R j = Some c -> nth_error R (S j) = Some d -> (i <= j)%nat -> rlt c d) /\
     exists vk' vx' vj' vp' mn' mx', in_range mn' = true /\ in_range mx' = true /\
       (forall j r, nth_error R j = Some r -> mn' <= key kc r <= mx') /\
       o = OBranch 0 (mk_state (TL ptr (Z.of_nat (length R)) vi vcap vT vm (ptr + 24 * Z.of_nat (length R)) vk' vh vs vx'
             vout vmem vj' (wrap I64 mn') (wrap I64 mx') (ptr + 24 * Z.of_nat (length R)) vp') g m) []).
  Proof.
    induction k as [|k IH]; intros i a vi vcap vT vm vk vh vs vx vout vmem vj mn mx F L Hk Ea Hmn Hmx Hr HF -> o.
    - right. split.
      + intros j c d Ec Ed Hj. exfalso. pose proof (nth_lt R (S j) d Ed). lia.
      + exists vk, vx, vj, (wrap I64 (f0 a)), mn, mx. split; [exact Hmn |]. split; [exact Hmx |]. split.
        * intros j r Er. apply (Hr j r Er). pose proof (nth_lt R j r Er). lia.
        * unfold o. cbn [step]. unfold chk_body at 1. tf_red. tf_fin.
    - destruct (nth_error R (S i)) as [b|] eqn:Eb; [| exfalso; apply nth_error_None in Eb; lia].
      pose proof (chk_iter (exec F M) i a b vi vcap vT vm vk vh vs vx vout vmem vj mn mx Ea Eb Hmn Hmx) as C.
      cbv zeta in C. unfold o. cbn [step]. destruct C as [Et | [Lab [j' Eo]]].
      + rewrite Et. left. reflexivity.
      + rewrite Eo. destruct F as [|F]; [lia |]. rewrite exec_S. cbn [seq].
        assert (Rb : in_range (key kc b) = true).
        { destruct (rok_nth (S i) b Eb) as [R0 [R1 R2]]. unfold key. destruct kc as [|[|[|]]]; cbn [fld]; assumption || lia. }
        assert (Rmin : in_range (Z.min (key kc b) mn) = true) by (destruct (Z.min_spec (key kc b) mn) as [[_ ->]|[_ ->]]; assumption).
        assert (Rmax : in_range (Z.max (key kc b) mx) = true) by (destruct (Z.max_spec (key kc b) mx) as [[_ ->]|[_ ->]]; assumption).
        destruct (IH (S i) b vi vcap vT vm (wrap I64 (key kc b)) vh vs (wrap I64 (f0 b)) vout vmem j'
                    (Z.min (key kc b) mn) (Z.max (key kc b) mx) F
                    (TL ptr (Z.of_nat (length R)) vi vcap vT vm (ptr + 24 * Z.of_nat (S (S i))) (wrap I64 (key kc b)) vh vs
                        (wrap I64 (f0 b)) vout vmem j' (wrap I64 (Z.min (key kc b) mn)) (wrap I64 (Z.max (key kc b) mx))
                        (ptr + 24 * Z.of_nat (length R)) (wrap I64 (f0 b)))
                    ltac:(lia) Eb Rmin Rmax) as [Et2 | [Hs [vk' [vx' [vj' [vp' [mn' [mx' [R1 [R2 [R3 Eo2]]]]]]]]]]].
        * intros j r Er Hj. destruct (Nat.eq_dec j (S i)) as [->|Ne].
          -- rewrite Eb in Er. injection Er as <-. lia.
          -- specialize (Hr j r Er ltac:(lia)). lia.
        * lia.
        * reflexivity.
        * cbv zeta in Et2. rewrite Et2. left. reflexivity.
        * cbv zeta in Eo2. rewrite Eo2. right. split.
          -- intros j c d Ec Ed Hj. destruct (Nat.eq_dec j i) as [->|Ne].
             ++ rewrite Ea in Ec. rewrite Eb in Ed. injection Ec as <-. injection Ed as <-. exact Lab.
             ++ apply (Hs j c d Ec Ed). lia.
          -- exists vk', vx', vj', vp', mn', mx'. split; [exact R1 |]. split; [exact R2 |]. split; [exact R3 | reflexivity].
  Qed.
  Lemma chk_run : forall F vi vcap vT vm vr vk vh vs vx vout vmem vj v20 v21 v22 v23, R <> [] -> (length R <= F)%nat ->
    let o := seq (step M (exec F M)) (tfd_check kc)
      (mk_state (TL ptr (Z.of_nat (length R)) vi vcap vT vm vr vk vh vs vx vout vmem vj v20 v21 v22 v23) g m) [] in
    o = OTrap \/
    (Sorted rlt R /\
     exists vk' vx' vj' vp' mn mx, in_range mn = true /\ in_range mx = true /\
       (forall r, In r R -> mn <= key kc r <= mx) /\
       o = ONormal (mk_state (TL ptr (Z.of_nat (length R)) vi vcap vT vm (ptr + 24 * Z.of_nat (length R)) vk' vh vs vx'
             vout vmem vj' (wrap I64 mn) (wrap I64 mx) (ptr + 24 * Z.of_nat (length R)) vp') g m) []).
  Proof.
    intros F vi vcap vT vm vr vk vh vs vx vout vmem vj v20 v21 v22 v23 Hne HF o.
    destruct (nth_error R 0) as [r0|] eqn:E0.
    2: { apply nth_error_None in E0. destruct R; [contradiction | cbn in E0; lia]. }
    pose proof (nth_lt R 0 r0 E0) as Hn.
    destruct (rok_nth 0 r0 E0) as [R0 [R1 R2]].
    assert (Rk : in_range (key kc r0) = true) by (unfold key; destruct kc as [|[|[|]]]; cbn [fld]; assumption || lia).
    pose proof (row_ld _ _ _ 0 r0 0 ptr 0 HR E0 ltac:(lia) Hp ltac:(lia) eq_refl) as L0.
    pose proof (row_ld _ _ _ 0 r0 kc ptr _ HR E0 Hkc Hp ltac:(lia) eq_refl) as Lk.
    cbn [fld] in L0. unfold key in Rk.
    unfold o. rewrite tfd_check_eq. unfold chk_init.
    remember (ILoop None (chk_body kc)) as LOOP eqn:HLOOP.
    tf_red.
    match goal with |- context [step M (exec F M) LOOP (mk_state ?L g m) []] =>
      pose proof (chk_loop (length R - 1) 0 r0 vi vcap vT vm vk vh vs vx vout vmem vj (key kc r0) (key kc r0) F L
                    ltac:(lia) E0 Rk Rk) as C end.
    rewrite <- HLOOP in C. cbv zeta in C.
    destruct C as [Et | [Hs [vk' [vx' [vj' [vp' [mn' [mx' [Q1 [Q2 [Q3 Eo]]]]]]]]]]].
    - intros j r Er Hj. assert (j = 0%nat) by lia. subst j. rewrite E0 in Er. injection Er as <-. lia.
    - lia.
    - unfold key. tf_fin.
    - rewrite Et. left. reflexivity.
    - rewrite Eo. tf_red. right. split.
      + apply incr_sorted. intros j c d Ec Ed. exact (Hs j c d Ec Ed ltac:(lia)).
      + exists vk', vx', vj', vp', mn', mx'. split; [exact Q1 |]. split; [exact Q2 |]. split; [| reflexivity].
        intros r Hr. apply In_nth_error in Hr as [j Ej]. exact (Q3 j r Ej).
  Qed.
End Check.

(** The density test: some row, fewer than 2^24, a span of keys below [4 n + 16]. *)
Lemma cond_run : forall M run ptr n vi vcap vT vm vr vk vh vs vx vout vmem vj mn mx v22 v23 g m st,
  1 <= n < 2 ^ 32 -> in_range mn = true -> in_range mx = true -> mn <= mx ->
  seq (step M run) tfd_cond
    (mk_state (TL ptr n vi vcap vT vm vr vk vh vs vx vout vmem vj (wrap I64 mn) (wrap I64 mx) v22 v23) g m) st =
  ONormal (mk_state (TL ptr n vi vcap vT vm vr vk vh vs vx vout vmem vj (wrap I64 mn) (wrap I64 mx) v22 v23) g m)
    (V32 (if (n <? 16777216) && (mx - mn <? n * 4 + 16) then 1 else 0) :: st).
Proof.
  intros M run ptr n vi vcap vT vm vr vk vh vs vx vout vmem vj mn mx v22 v23 g m st Hn Hmn Hmx Hle.
  apply in_range_b in Hmn, Hmx.
  unfold tfd_cond. tf_red.
  destruct (Z.ltb_spec n 16777216); destruct (Z.ltb_spec (mx - mn) (n * 4 + 16)); tf_red; tf_fin.
Qed.
