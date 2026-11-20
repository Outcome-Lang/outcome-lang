(** * WasmClosureScan: [clq_scan], the pass over [tab] or [del]

    The rows at the parameters [p] (pointer) and [n] (count) strictly
    increase ([Sorted plt]), or the code traps; [lo] and [hi] (locals)
    take in the least and greatest second column ([mins], [maxs]). The
    pass changes only its scratch locals. *)

From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Sorted.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Gir WasmSub GirWasm WasmClosure2 GirWasmLoop WasmClosureBase WasmClosureRows.
From OC Require WasmMerge WasmBridge.
Import ListNotations.

Local Open Scope Z_scope.

Lemma last_firstn : forall (l : list (Z * Z)) j d, (S j <= length l)%nat -> last (firstn (S j) l) d = nth j l d.
Proof.
  induction l as [|x l IH]; intros j d H; cbn [length] in H; [lia |].
  destruct j as [|j]; [reflexivity |].
  cbn [firstn nth]. rewrite <- (IH j d) by lia. cbn [firstn].
  destruct l as [|y l]; [cbn in H; lia |]. reflexivity.
Qed.

Lemma rinr_b : forall rows i, Forall rinr rows -> (i < length rows)%nat ->
  - 2 ^ 62 <= fst (rnth rows i) < 2 ^ 62 /\ - 2 ^ 62 <= snd (rnth rows i) < 2 ^ 62.
Proof.
  intros rows i F H. rewrite Forall_forall in F. destruct (F (rnth rows i)) as [A B].
  - apply nth_In. exact H.
  - split; apply WasmBridge.in_range_62; assumption.
Qed.

Definition scan_ks : list nat := [kLo; kHi; kX; kY; kA; kB; kP; kI].

(** The loop's body, as in [clq_scan]. *)
Definition scan_body (b n : nat) : list instr :=
  [ILocalGet (b + 2); ILocalGet n; IRel I32 RGeU; IBrIf 1;
   ILocalGet (b + 25); IConst I32 16; IBin I32 BAdd; ILocalTee (b + 25); ILoad I64 None 0; ILocalSet (b + 26);
   ILocalGet (b + 25); ILoad I64 None 8; ILocalSet (b + 27);
   ILocalGet (b + 5); ILocalGet (b + 26); IRel I64 RLtS;
   IIf None []
     [ILocalGet (b + 5); ILocalGet (b + 26); IRel I64 RNe; ILocalGet (b + 6); ILocalGet (b + 27); IRel I64 RGeS;
      IBin I32 BOr; IIf None [IUnreachable] []];
   ILocalGet (b + 26); ILocalSet (b + 5); ILocalGet (b + 27); ILocalSet (b + 6)] ++ clq_mm b ++ clq_incr (b + 2) ++ [IBr 0].

Lemma scan_split : forall b p n, clq_scan b p n =
  [ILocalGet n; IEqz I32;
   IIf None []
     ([ILocalGet p; ILocalTee (b + 25); ILoad I64 None 0; ILocalSet (b + 5);
       ILocalGet (b + 25); ILoad I64 None 8; ILocalSet (b + 6)] ++ clq_mm b ++
      [IConst I32 1; ILocalSet (b + 2); IBlock None [ILoop None (scan_body b n)]])].
Proof. reflexivity. Qed.

Lemma rmin : forall rows lo j, Forall rinr rows -> r64 lo -> (j <= length rows)%nat -> r64 (mins lo (firstn j rows)).
Proof.
  intros rows lo j RI Rlo Hj. unfold r64 in *. pose proof (mins_le (firstn j rows) lo).
  destruct (mins_cases (firstn j rows) lo) as [E | [r [Hr E]]]; rewrite E; [lia |].
  apply In_nth with (d := (0, 0)) in Hr as [k [Hk Ek]]. rewrite length_firstn in Hk.
  rewrite nth_firstn in Ek. destruct (Nat.ltb_spec k j); [| lia].
  pose proof (rinr_b rows k RI ltac:(lia)) as [_ B]. unfold rnth in B. rewrite Ek in B. lia.
Qed.

Lemma rmax : forall rows hi j, Forall rinr rows -> r64 hi -> (j <= length rows)%nat -> r64 (maxs hi (firstn j rows)).
Proof.
  intros rows hi j RI Rhi Hj. unfold r64 in *. pose proof (maxs_ge (firstn j rows) hi).
  destruct (maxs_cases (firstn j rows) hi) as [E | [r [Hr E]]]; rewrite E; [lia |].
  apply In_nth with (d := (0, 0)) in Hr as [k [Hk Ek]]. rewrite length_firstn in Hk.
  rewrite nth_firstn in Ek. destruct (Nat.ltb_spec k j); [| lia].
  pose proof (rinr_b rows k RI ltac:(lia)) as [_ B]. unfold rnth in B. rewrite Ek in B. lia.
Qed.

Section Scan.
  Variables (M : wmodule) (P : list val) (g : list val) (m : mem).
  Variables (p n : nat) (pv : Z) (rows : list (Z * Z)).
  Hypothesis Hp : nth_error P p = Some (V32 pv).
  Hypothesis Hn : nth_error P n = Some (V32 (Z.of_nat (length rows))).
  Hypothesis Hpv : 0 <= pv.
  Hypothesis Hend : (Z.to_N pv + 16 * N.of_nat (length rows) <= mem_size m)%N.
  Hypothesis H32 : pv + 16 * Z.of_nat (length rows) < 2 ^ 32.
  Hypothesis RA : rows_at (mem_bytes m) pv rows.
  Hypothesis RI : Forall rinr rows.

  Lemma ra0 : forall i a, (i < length rows)%nat -> a = pv + Z.of_nat i * 16 ->
    ld (mem_bytes m) (Z.to_N a + 0) 8 = wrap I64 (fst (rnth rows i)).
  Proof. intros i a Hi ->. exact (proj1 (RA i Hi)). Qed.

  Lemma ra8 : forall i a, (i < length rows)%nat -> a = pv + Z.of_nat i * 16 ->
    ld (mem_bytes m) (Z.to_N a + 8) 8 = wrap I64 (snd (rnth rows i)).
  Proof. intros i a Hi ->. exact (proj2 (RA i Hi)). Qed.

  (** After [j + 1] rows. *)
  Definition SI (f0 : nat -> Z) (lo hi : Z) (j : nat) (s : state) : Prop :=
    exists f, s = mk_state (P ++ enc f) g m /\ agree f0 f scan_ks /\
      (S j <= length rows)%nat /\ f kI = Z.of_nat (S j) /\ f kP = pv + Z.of_nat j * 16 /\
      f kX = wrap I64 (fst (rnth rows j)) /\ f kY = wrap I64 (snd (rnth rows j)) /\
      f kLo = wrap I64 (mins lo (firstn (S j) rows)) /\ f kHi = wrap I64 (maxs hi (firstn (S j) rows)) /\
      Sorted plt (firstn (S j) rows).

  Definition SQ (f0 : nat -> Z) (lo hi : Z) (s : state) : Prop :=
    exists f, s = mk_state (P ++ enc f) g m /\ agree f0 f scan_ks /\
      f kLo = wrap I64 (mins lo rows) /\ f kHi = wrap I64 (maxs hi rows) /\ Sorted plt rows.

  Lemma scan_body_ok : forall F f0 lo hi j s, r64 lo -> r64 hi -> SI f0 lo hi j s ->
    wpx False M (exec F M) (scan_body (length P) n) s [] (lnormal (SQ f0 lo hi)) (lbc (SI f0 lo hi) (SQ f0 lo hi) (length rows) j).
  Proof.
    intros F f0 lo hi j s Rlo Rhi [f [-> [Ag [Hj [Fi [Fp [Fx [Fy [Flo [Fhi So]]]]]]]]]].
    pose proof (rinr_b rows j RI ltac:(lia)) as [Bx By].
    pose proof (rmin rows lo (S j) RI Rlo Hj) as Rmin. pose proof (rmax rows hi (S j) RI Rhi Hj) as Rmax.
    unfold r64 in *.
    unfold scan_body. cbn [app].
    do 4 stp.
    - (* more rows *)
      bools.
      pose proof (rinr_b rows (S j) RI ltac:(lia)) as [Ba Bb].
      assert (A0 : ld (mem_bytes m) (Z.to_N (pv + Z.of_nat j * 16 + 16) + 0) 8 = wrap I64 (fst (rnth rows (S j))))
        by (apply ra0; lia).
      assert (A8 : ld (mem_bytes m) (Z.to_N (pv + Z.of_nat j * 16 + 16) + 8) 8 = wrap I64 (snd (rnth rows (S j))))
        by (apply ra8; lia).
      do 12 stp.
      match goal with |- wpx ?o ?MM ?run (IIf None _ _ :: ?rest) ?s (_ :: ?st) ?PP ?BB =>
        assert (Post : plt (rnth rows j) (rnth rows (S j)) -> wpx o MM run rest s st PP BB) end.
      { intros Hlt. do 4 stp.
        apply (mm_ok _ _ _ _ _ _ (snd (rnth rows (S j))) (mins lo (firstn (S j) rows)) (maxs hi (firstn (S j) rows)));
          [cbn [fupd Nat.eqb]; reflexivity | cbn [fupd Nat.eqb]; exact Flo | cbn [fupd Nat.eqb]; exact Fhi
          | unfold r64; lia | unfold r64; lia | unfold r64; lia |].
        unfold clq_incr. cbn [app]. do 5 stp. cbn [lbc]. split; [lia |].
        eexists. split; [reflexivity |].
        rewrite (WasmMerge.firstn_S_nth rows (S j) (0, 0)) by lia. fold (rnth rows (S j)).
        split; [unfold scan_ks; agr |].
        split; [lia |]. split; [cbn [fupd Nat.eqb]; lia |]. split; [cbn [fupd Nat.eqb]; lia |].
        split; [cbn [fupd Nat.eqb]; reflexivity |]. split; [cbn [fupd Nat.eqb]; reflexivity |].
        split; [cbn [fupd Nat.eqb]; rewrite mins_snoc; reflexivity |].
        split; [cbn [fupd Nat.eqb]; rewrite maxs_snoc; reflexivity |].
        apply (sorted_snoc _ _ _ (0, 0) So). intros _. rewrite last_firstn by lia. exact Hlt. }
      stp.
      + stp. bools. apply Post. unfold plt. lia.
      + do 7 stp. stp; [stp |]. do 2 stp. bools. apply Post. unfold plt. lia.
    - (* the last row *)
      bools. cbn [lbc]. exists f. split; [reflexivity |]. split; [exact Ag |].
      assert (E : S j = length rows) by lia. rewrite E, firstn_all in Flo, Fhi, So.
      split; [exact Flo |]. split; [exact Fhi | exact So].
  Qed.

  Lemma scan_ok : forall F f lo hi rest st Q B, f kLo = wrap I64 lo -> f kHi = wrap I64 hi -> r64 lo -> r64 hi ->
    (length rows <= F)%nat ->
    (forall f', agree f f' scan_ks -> f' kLo = wrap I64 (mins lo rows) -> f' kHi = wrap I64 (maxs hi rows) ->
       Sorted plt rows -> wpx False M (exec F M) rest (mk_state (P ++ enc f') g m) st Q B) ->
    wpx False M (exec F M) (clq_scan (length P) p n ++ rest) (mk_state (P ++ enc f) g m) st Q B.
  Proof.
    intros F f lo hi rest st Q B Flo Fhi Rlo Rhi HF K.
    rewrite scan_split. cbn [app]. pose proof Rlo as Rlo'. pose proof Rhi as Rhi'. unfold r64 in Rlo', Rhi'.
    do 3 stp.
    - (* no rows *)
      bools. destruct rows as [|r0 rs] eqn:Er; [| cbn [length] in *; lia].
      stps. apply K; [apply agree_refl | exact Flo | exact Fhi | constructor].
    - bools.
      assert (Hl : (0 < length rows)%nat) by (destruct rows; cbn [length] in *; lia).
      pose proof (rinr_b rows 0 RI Hl) as [B0 B1].
      assert (A0 : ld (mem_bytes m) (Z.to_N pv + 0) 8 = wrap I64 (fst (rnth rows 0))) by (apply (ra0 0); lia).
      assert (A8 : ld (mem_bytes m) (Z.to_N pv + 8) 8 = wrap I64 (snd (rnth rows 0))) by (apply (ra8 0); lia).
      do 7 stp.
      apply (mm_ok _ _ _ _ _ _ (snd (rnth rows 0)) lo hi);
        [cbn [fupd Nat.eqb]; reflexivity | cbn [fupd Nat.eqb]; exact Flo | cbn [fupd Nat.eqb]; exact Fhi
        | unfold r64; lia | exact Rlo | exact Rhi |].
      do 2 stp.
      eapply (wpx_loop_total_count M _ (SI f lo hi) (SQ f lo hi) 0 (length rows) F 0).
      + intros F' j' s' _ HR. apply scan_body_ok; assumption.
      + exists (fupd (fupd (fupd (fupd (fupd (fupd f kP pv) kX (wrap I64 (fst (rnth rows 0)))) kY
                  (wrap I64 (snd (rnth rows 0)))) kLo (wrap I64 (Z.min lo (snd (rnth rows 0))))) kHi
                  (wrap I64 (Z.max hi (snd (rnth rows 0))))) kI 1).
        split; [reflexivity |]. split; [unfold scan_ks; agr |].
        destruct rows as [|r0 rs]; [cbn in Hl; lia |].
        cbn [firstn mins maxs fold_left]. unfold rnth in *. cbn [nth] in *.
        split; [cbn [length]; lia |]. split; [reflexivity |]. split; [cbn [fupd Nat.eqb]; lia |].
        split; [reflexivity |]. split; [reflexivity |]. split; [reflexivity |]. split; [reflexivity |].
        constructor; constructor.
      + lia.
      + intros s' [f' [-> [Ag' [Flo' [Fhi' So']]]]]. stps. apply K; assumption.
  Qed.
End Scan.

Print Assumptions scan_ok.
