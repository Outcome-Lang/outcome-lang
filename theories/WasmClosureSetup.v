(** * WasmClosureSetup: the end of [clq_setup]

    After the scans: [lo] and [hi] take in the edges' first-column range;
    the node range [R] ([hi - lo + 1], or 0 with [lo] reset to 0 when
    there is no row at all; [2^24] or more, or [8 (|tab| + |del| + |E|) +
    1024] or more, traps); [Loff = lo1 - lo]; the seen bytes ([R] rounded
    up to 8, the first [R] zeroed) and the queue ([4 (R + |del|)] bytes)
    are allocated at the arena top ([tail_ok]). *)

From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Sorted.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Gir WasmSub GirWasm WasmClosure2 GirWasmLoop WasmClosureBase WasmClosureRows.
From OC Require WasmMerge WasmBridge GirWasmProof WasmClosureRuns.
Import ListNotations.

Local Open Scope Z_scope.

Lemma land_m8 : forall x, 0 <= x < 2 ^ 32 -> Z.land x 4294967288 = x / 8 * 8.
Proof.
  intros x H.
  replace 4294967288 with (Z.ldiff (Z.ones 32) (Z.ones 3)) by reflexivity.
  assert (E : Z.land x (Z.ldiff (Z.ones 32) (Z.ones 3)) = Z.ldiff (Z.land x (Z.ones 32)) (Z.ones 3)).
  { apply Z.bits_inj'. intros i Hi. rewrite Z.land_spec, !Z.ldiff_spec, Z.land_spec.
    destruct (Z.testbit x i), (Z.testbit (Z.ones 32) i), (Z.testbit (Z.ones 3) i); reflexivity. }
  rewrite E, Z.land_ones by lia. rewrite Z.mod_small by lia.
  rewrite Z.ldiff_ones_r by lia. rewrite Z.shiftl_mul_pow2, Z.shiftr_div_pow2 by lia. reflexivity.
Qed.

Definition tail_code (b : nat) : list instr :=
  [ILocalGet (b + 1);
   IIf None
     [ILocalGet (b + 32); ILocalGet (b + 4); IRel I64 RGtS; IIf None [ILocalGet (b + 32); ILocalSet (b + 4)] [];
      ILocalGet (b + 29); ILocalGet (b + 3); IRel I64 RLtS; IIf None [ILocalGet (b + 29); ILocalSet (b + 3)] []]
     [];
   ILocalGet (b + 3); ILocalGet (b + 4); IRel I64 RGtS;
   IIf None [IConst I32 0; ILocalSet (b + 7); IConst I64 0; ILocalSet (b + 3)]
     [ILocalGet (b + 4); ILocalGet (b + 3); IBin I64 BSub; ILocalTee (b + 5);
      IConst I64 (2 ^ 24); IRel I64 RGeU; IIf None [IUnreachable] [];
      ILocalGet (b + 5); ILocalGet 1; ILocalGet 3; IBin I32 BAdd; ILocalGet (b + 1); IBin I32 BAdd; IExtendU;
      IConst I64 3; IBin I64 BShl; IConst I64 1024; IBin I64 BAdd; IRel I64 RGeU; IIf None [IUnreachable] [];
      ILocalGet (b + 5); IWrap; IConst I32 1; IBin I32 BAdd; ILocalSet (b + 7)];
   ILocalGet (b + 29); ILocalGet (b + 3); IBin I64 BSub; IWrap; ILocalSet (b + 31);
   ILocalGet (b + 7); IConst I32 7; IBin I32 BAdd; IConst I32 (-8); IBin I32 BAnd; ICall 0; ILocalSet (b + 9);
   ILocalGet (b + 9); IConst I32 0; ILocalGet (b + 7); IMemFill;
   ILocalGet (b + 7); ILocalGet 3; IBin I32 BAdd; IConst I32 2; IBin I32 BShl; ICall 0; ILocalSet (b + 10)].

Lemma setup_split : forall b, clq_setup b =
  [IConst I64 clq_max64; ILocalSet (b + 3); IConst I64 clq_min64; ILocalSet (b + 4)] ++
  clq_scan b 0 1 ++ clq_scan b 2 3 ++ clq_epre b ++ clq_epass b ++ tail_code b.
Proof. reflexivity. Qed.

Definition tail_ks : list nat := [kLo; kHi; kX; kR; kOff; kSeen; kQ].

(** The merged range and the node count. *)
Definition lo2 (ec : nat) (lo lo1 : Z) : Z := if Nat.eqb ec 0 then lo else Z.min lo lo1.
Definition hi2 (ec : nat) (hi hi1 : Z) : Z := if Nat.eqb ec 0 then hi else Z.max hi hi1.
Definition nR (l h : Z) : Z := if h <? l then 0 else h - l + 1.
Definition nlo (l h : Z) : Z := if h <? l then 0 else l.
Definition up8 (r : Z) : Z := (r + 7) / 8 * 8.

Section Tail.
  Variables (M : wmodule) (P : list val) (g' : list val).
  Hypothesis H0 : nth_error (wm_funcs M) 0 = Some GirWasm.alloc.
  Variables (tc dc : nat).
  Hypothesis Hp1 : nth_error P 1 = Some (V32 (Z.of_nat tc)).
  Hypothesis Hp3 : nth_error P 3 = Some (V32 (Z.of_nat dc)).
  Hypothesis Htc : Z.of_nat tc < 2 ^ 28.
  Hypothesis Hdc : Z.of_nat dc < 2 ^ 28.

  Lemma tail_ok : forall F m t f ec lo hi lo1 hi1 rest st Q B, F <> O ->
    arena (V32 (Z.of_N t) :: g') m t -> Z.of_nat ec < 2 ^ 28 ->
    f kEn = Z.of_nat ec -> f kLo = wrap I64 lo -> f kHi = wrap I64 hi ->
    f kLo1 = wrap I64 lo1 -> f kHi1 = wrap I64 hi1 ->
    (lo = clq_max64 \/ in_range lo = true) -> (hi = clq_min64 \/ in_range hi = true) ->
    (ec <> 0%nat -> in_range lo1 = true /\ in_range hi1 = true) ->
    (forall f' m', agree f f' tail_ks ->
       let l := lo2 ec lo lo1 in let h := hi2 ec hi hi1 in
       f' kLo = wrap I64 (nlo l h) -> f' kR = nR l h -> f' kOff = wrap I32 (lo1 - nlo l h) ->
       f' kSeen = Z.of_N t -> f' kQ = Z.of_N t + up8 (nR l h) ->
       (l <= h -> in_range l = true /\ in_range h = true /\ h - l < 2 ^ 24) ->
       arena (V32 (Z.of_N t + up8 (nR l h) + (nR l h + Z.of_nat dc) * 4) :: g') m'
         (Z.to_N (Z.of_N t + up8 (nR l h) + (nR l h + Z.of_nat dc) * 4)) ->
       same_below t (mem_bytes m) (mem_bytes m') ->
       (forall x, (t <= x < t + Z.to_N (nR l h))%N -> mem_bytes m' x = x00) ->
       wpx False M (exec F M) rest
         (mk_state (P ++ enc f') (V32 (Z.of_N t + up8 (nR l h) + (nR l h + Z.of_nat dc) * 4) :: g') m') st Q B) ->
    wpx False M (exec F M) (tail_code (length P) ++ rest) (mk_state (P ++ enc f) (V32 (Z.of_N t) :: g') m) st Q B.
  Proof.
    intros F m t f ec lo hi lo1 hi1 rest st Q B HF Har Hec Fen Flo Fhi Fl1 Fh1 Clo Chi C1 K.
    pose proof (WasmMerge.arena_facts _ _ _ Har) as [Hsz [H8 H32]].
    assert (Rlo : r64 lo) by (destruct Clo as [-> | R]; [unfold r64, clq_max64; lia | apply WasmBridge.in_range_62 in R; unfold r64; lia]).
    assert (Rhi : r64 hi) by (destruct Chi as [-> | R]; [unfold r64, clq_min64; lia | apply WasmBridge.in_range_62 in R; unfold r64; lia]).
    assert (R1 : ec <> 0%nat -> r64 lo1 /\ r64 hi1).
    { intros N. destruct (C1 N) as [A B']. apply WasmBridge.in_range_62 in A, B'. unfold r64. lia. }
    unfold tail_code. cbn [app].
    stp.
    match goal with |- wpx ?o ?MM ?run (IIf None _ _ :: ?REST) (mk_state (P ++ enc _) ?gg ?mm) (_ :: ?st0) ?QQ ?BB =>
      assert (Post : forall f1, agree f f1 [kLo; kHi] -> f1 kLo = wrap I64 (lo2 ec lo lo1) -> f1 kHi = wrap I64 (hi2 ec hi hi1) ->
        wpx o MM run REST (mk_state (P ++ enc f1) gg mm) st0 QQ BB) end.
    { intros f1 Ag1 Fl Fh.
      set (l := lo2 ec lo lo1) in *. set (h := hi2 ec hi hi1) in *.
      assert (Rl : r64 l) by (unfold l, lo2; destruct (Nat.eqb_spec ec 0); [exact Rlo | destruct (R1 n); unfold r64 in *; lia]).
      assert (Rh : r64 h) by (unfold h, hi2; destruct (Nat.eqb_spec ec 0); [exact Rhi | destruct (R1 n); unfold r64 in *; lia]).
      assert (Cl : l <= h -> in_range l = true /\ in_range h = true).
      { intros Hlh. unfold l, h, lo2, hi2 in *. destruct (Nat.eqb_spec ec 0).
        - destruct Clo as [-> | A]; destruct Chi as [-> | B']; unfold clq_max64, clq_min64 in *; try lia.
          + apply WasmBridge.in_range_62 in B'. lia.
          + apply WasmBridge.in_range_62 in A. lia.
          + auto.
        - destruct (C1 n) as [A1 B1].
          pose proof (WasmBridge.in_range_62 _ A1). pose proof (WasmBridge.in_range_62 _ B1).
          destruct Clo as [-> | A]; destruct Chi as [-> | B']; unfold clq_max64, clq_min64 in *.
          + rewrite Z.min_r, Z.max_r by lia. auto.
          + rewrite Z.min_r by lia. split; [exact A1 |]. destruct (Z.max_spec hi hi1) as [[_ ->] | [_ ->]]; assumption.
          + rewrite Z.max_r by lia. split; [| exact B1]. destruct (Z.min_spec lo lo1) as [[_ ->] | [_ ->]]; assumption.
          + split; [destruct (Z.min_spec lo lo1) as [[_ ->] | [_ ->]] | destruct (Z.max_spec hi hi1) as [[_ ->] | [_ ->]]];
              assumption. }
      unfold r64 in Rl, Rh.
      do 3 stp.
      match goal with |- wpx ?o ?MM ?run (IIf None _ _ :: ?REST) (mk_state (P ++ enc _) ?gg ?mm) (_ :: ?st0) ?QQ ?BB =>
        assert (Post2 : forall f2, agree f1 f2 [kLo; kR; kX] -> f2 kLo = wrap I64 (nlo l h) -> f2 kR = nR l h ->
          (l <= h -> h - l < 2 ^ 24) ->
          wpx o MM run REST (mk_state (P ++ enc f2) gg mm) st0 QQ BB) end.
      { intros f2 Ag2 F2l F2r Hw.
        assert (BR : 0 <= nR l h <= 2 ^ 24) by (unfold nR; destruct (Z.ltb_spec h l); lia).
        do 10 stp.
        rewrite land_m8 by lia. change ((nR l h + 7) / 8 * 8) with (up8 (nR l h)).
        assert (U8 : nR l h <= up8 (nR l h) <= nR l h + 7).
        { unfold up8. pose proof (Z.div_mod (nR l h + 7) 8 ltac:(lia)). pose proof (Z.mod_pos_bound (nR l h + 7) 8 ltac:(lia)). lia. }
        rewrite (w32 (up8 (nR l h))) by lia.
        apply wpx_alloc; [exact H0 | exact HF | exact Har | lia |].
        intros m1 Har1 Sb1. pose proof (WasmMerge.arena_facts _ _ _ Har1) as [Hsz1 [_ H321]].
        do 10 stp.
        apply wpx_alloc; [exact H0 | exact HF | apply (WasmMerge.arena_pages _ m1); [exact Har1 | reflexivity] | lia |].
        intros m2 Har2 Sb2. pose proof (WasmMerge.arena_facts _ _ _ Har2) as [Hsz2 [_ H322]].
        do 1 stp.
        replace (Z.of_N (t + Z.to_N (up8 (nR l h)) + Z.to_N ((nR l h + Z.of_nat dc) * 4)))
          with (Z.of_N t + up8 (nR l h) + (nR l h + Z.of_nat dc) * 4) by lia.
        replace (t + Z.to_N (up8 (nR l h)) + Z.to_N ((nR l h + Z.of_nat dc) * 4))%N
          with (Z.to_N (Z.of_N t + up8 (nR l h) + (nR l h + Z.of_nat dc) * 4)) in Har2 by lia.
        apply K.
        - unfold tail_ks. agr.
        - cbn [fupd Nat.eqb]. exact F2l.
        - cbn [fupd Nat.eqb]. exact F2r.
        - cbn [fupd Nat.eqb]. try rewrite N2Z.id. reflexivity.
        - cbn [fupd Nat.eqb]. reflexivity.
        - cbn [fupd Nat.eqb]. lia.
        - intros Hlh. destruct (Cl Hlh). auto.
        - rewrite Z2N.id in Har2 by lia. exact Har2.
        - intros x Hx. rewrite Sb2 by lia. cbn [mem_bytes]. unfold fill_bytes.
          replace ((Z.to_N (Z.of_N t) <=? x)%N && (x <? Z.to_N (Z.of_N t) + Z.to_N (nR l h))%N) with false.
          + apply Sb1. exact Hx.
          + symmetry. apply andb_false_iff. left. apply N.leb_gt. lia.
        - intros x Hx. rewrite Sb2 by lia. cbn [mem_bytes]. unfold fill_bytes.
          replace ((Z.to_N (Z.of_N t) <=? x)%N && (x <? Z.to_N (Z.of_N t) + Z.to_N (nR l h))%N) with true;
            [reflexivity |].
          symmetry. apply andb_true_iff. split; [apply N.leb_le | apply N.ltb_lt]; lia. }
      stp.
      - (* no rows *)
        bools. do 5 stp. apply Post2; [unfold tail_ks; agr | | | lia].
        + cbn [fupd Nat.eqb]. unfold nlo. rewrite (proj2 (Z.ltb_lt h l)) by lia. reflexivity.
        + cbn [fupd Nat.eqb]. unfold nR. rewrite (proj2 (Z.ltb_lt h l)) by lia. reflexivity.
      - bools. destruct (Cl ltac:(lia)) as [Il Ih].
        pose proof (WasmBridge.in_range_62 _ Il). pose proof (WasmBridge.in_range_62 _ Ih).
        do 6 stp. stp; [stp |]. bools.
        do 13 stp. stp; [stp |]. bools.
        do 7 stp. apply Post2; [unfold tail_ks; agr | | | lia].
        + cbn [fupd Nat.eqb]. unfold nlo. rewrite (proj2 (Z.ltb_ge h l)) by lia. rewrite Fl. reflexivity.
        + cbn [fupd Nat.eqb]. unfold nR. rewrite (proj2 (Z.ltb_ge h l)) by lia. lia. }
    stp.
    - (* edges *)
      match goal with H : wrap I32 _ <> 0 |- _ => rewrite w32 in H by lia end.
      assert (Nec : ec <> 0%nat) by (intros E; subst ec; cbn in *; lia).
      assert (E2 : Nat.eqb ec 0 = false) by (apply Nat.eqb_neq; exact Nec).
      destruct (R1 Nec) as [Rl1 Rh1]. unfold r64 in Rl1, Rh1, Rlo, Rhi.
      do 3 stp.
      match goal with |- wpx ?o ?MM ?run (IIf None _ _ :: ?REST) (mk_state (P ++ enc ?fa) ?gg ?mm) (_ :: ?st0) ?QQ ?BB =>
        assert (Mid : forall f3, agree fa f3 [kHi] -> f3 kHi = wrap I64 (Z.max hi hi1) ->
          wpx o MM run REST (mk_state (P ++ enc f3) gg mm) st0 QQ BB) end.
      { intros f3 Ag3 F3. do 3 stp. stp.
        - bools. do 4 stp. apply Post; [unfold tail_ks; agr | |].
          + cbn [fupd Nat.eqb]. unfold lo2. rewrite E2. f_equal. lia.
          + cbn [fupd Nat.eqb]. unfold hi2. rewrite E2. exact F3.
        - bools. do 2 stp. apply Post; [unfold tail_ks; agr | |].
          + rewrite Ag3 by (cbn; lia). rewrite Flo. unfold lo2. rewrite E2. f_equal. lia.
          + unfold hi2. rewrite E2. exact F3. }
      stp.
      + bools. do 3 stp. apply Mid; [agr | cbn [fupd Nat.eqb]; f_equal; lia].
      + bools. stp. apply Mid; [agr | rewrite Fhi; f_equal; lia].
    - (* no edges *)
      match goal with H : wrap I32 _ = 0 |- _ => rewrite w32 in H by lia end.
      assert (Eec : ec = 0%nat) by lia. stp. apply Post; [agr | |].
      + rewrite Flo. unfold lo2. rewrite Eec. reflexivity.
      + rewrite Fhi. unfold hi2. rewrite Eec. reflexivity.
  Qed.
End Tail.

Print Assumptions tail_ok.
