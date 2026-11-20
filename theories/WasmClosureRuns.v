(** * WasmClosureRuns: the edges' run index ([clq_epre], [clq_epass])

    [clq_epre]: the edges' first column ranges from their first row's
    ([lo1]) to their last row's ([hi1]); a range of [2^24] or more, or of
    [8 |E| + 1024] or more, traps; the run entries ([R1 = hi1 - lo1 + 1]
    of them, 8 bytes each) are allocated at the arena top and zeroed.

    [clq_epass]: one pass over the edges, as [clq_scan] (strictly
    increasing, or a trap; [lo], [hi] take in the second column), that
    writes each first column's run: the entry of [c] (at
    [runs + (c - lo1) * 8]) holds the index of [c]'s first row and the
    index past its last ([runs_fin]). *)

From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Sorted.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Gir WasmSub GirWasm WasmClosure2 GirWasmLoop WasmClosureBase WasmClosureRows WasmClosureScan.
From OC Require WasmMerge WasmBridge GirWasmProof.
Import ListNotations.

Local Open Scope Z_scope.

Lemma fill0 : forall m a n x, (a <= x < a + n)%N -> fill_bytes m a n x00 x = x00.
Proof.
  intros m a n x H. unfold fill_bytes.
  replace ((a <=? x)%N && (x <? a + n)%N) with true; [reflexivity |].
  symmetry. apply andb_true_iff. split; [apply N.leb_le | apply N.ltb_lt]; lia.
Qed.

Lemma fill_out : forall m a n v x, (x < a)%N -> fill_bytes m a n v x = m x.
Proof.
  intros m a n v x H. unfold fill_bytes.
  replace ((a <=? x)%N && (x <? a + n)%N) with false; [reflexivity |].
  symmetry. apply andb_false_iff. left. apply N.leb_gt. lia.
Qed.

(** ** [clq_epre] *)

Section Epre.
  Variables (M : wmodule) (P : list val) (g' : list val).
  Hypothesis H0 : nth_error (wm_funcs M) 0 = Some GirWasm.alloc.

  Definition epre_ks : list nat := [kLo1; kHi1; kR1; kRuns; kX].

  (** What [clq_epre] leaves, for edges [es]. *)
  Definition epre_post (es : list (Z * Z)) (lo1 hi1 R1 : Z) : Prop :=
    (es = [] -> lo1 = 0 /\ hi1 = 0 /\ R1 = 0) /\
    (es <> [] -> lo1 = fst (rnth es 0) /\ hi1 = fst (rnth es (length es - 1)) /\ R1 = hi1 - lo1 + 1 /\
                 0 <= hi1 - lo1 < 2 ^ 24 /\ hi1 - lo1 < 8 * Z.of_nat (length es) + 1024).

  Lemma epre_post_R1 : forall es lo1 hi1 R1, epre_post es lo1 hi1 R1 -> 0 <= R1 <= 2 ^ 24.
  Proof. intros es lo1 hi1 R1 [A B]. destruct es; [destruct (A eq_refl) as [_ [_ ->]]; lia |]. destruct (B ltac:(discriminate)); lia. Qed.

  Lemma epre_ok : forall F m t f ep es rest st Q B, F <> O ->
    arena (V32 (Z.of_N t) :: g') m t ->
    f kEp = ep -> f kEn = Z.of_nat (length es) -> 0 <= ep -> rows_at (mem_bytes m) ep es -> Forall rinr es ->
    (Z.to_N ep + 16 * N.of_nat (length es) <= t)%N ->
    (forall f' m' lo1 hi1 R1, agree f f' epre_ks ->
       f' kLo1 = wrap I64 lo1 -> f' kHi1 = wrap I64 hi1 -> f' kR1 = R1 -> f' kRuns = Z.of_N t ->
       epre_post es lo1 hi1 R1 ->
       arena (V32 (Z.of_N (t + Z.to_N (R1 * 8))) :: g') m' (t + Z.to_N (R1 * 8)) ->
       same_below t (mem_bytes m) (mem_bytes m') ->
       (forall x, (t <= x < t + Z.to_N (R1 * 8))%N -> mem_bytes m' x = x00) ->
       wpx False M (exec F M) rest (mk_state (P ++ enc f') (V32 (Z.of_N (t + Z.to_N (R1 * 8))) :: g') m') st Q B) ->
    wpx False M (exec F M) (clq_epre (length P) ++ rest) (mk_state (P ++ enc f) (V32 (Z.of_N t) :: g') m) st Q B.
  Proof.
    intros F m t f ep es rest st Q B HF Har Fep Fen Hep RA RI Hend K.
    pose proof (WasmMerge.arena_facts _ _ _ Har) as [Hsz [H8 H32]].
    unfold clq_epre. cbn [app].
    do 2 stp.
    match goal with |- wpx ?o ?MM ?run (IIf None _ _ :: ?REST) (mk_state (P ++ enc _) ?gg ?mm) (_ :: ?st0) ?QQ ?BB =>
      assert (Post : forall f1 lo1 hi1 R1, agree f f1 [kLo1; kHi1; kR1; kX] ->
        f1 kLo1 = wrap I64 lo1 -> f1 kHi1 = wrap I64 hi1 -> f1 kR1 = R1 -> epre_post es lo1 hi1 R1 ->
        wpx o MM run REST (mk_state (P ++ enc f1) gg mm) st0 QQ BB) end.
    { intros f1 lo1 hi1 R1 Ag F1 F2 F3 EP. pose proof (epre_post_R1 _ _ _ _ EP) as BR.
      do 3 stp.
      apply wpx_alloc; [exact H0 | exact HF | exact Har | lia |].
      intros m1 Har1 Sb1. pose proof (WasmMerge.arena_facts _ _ _ Har1) as [Hsz1 [_ H321]].
      do 7 stp.
      apply (K _ _ lo1 hi1 R1).
      - unfold epre_ks. agr.
      - cbn [fupd Nat.eqb]. exact F1.
      - cbn [fupd Nat.eqb]. exact F2.
      - cbn [fupd Nat.eqb]. exact F3.
      - cbn [fupd Nat.eqb]. reflexivity.
      - exact EP.
      - apply (WasmMerge.arena_pages _ m1); [exact Har1 | reflexivity].
      - intros x Hx. cbn [mem_bytes]. rewrite fill_out by lia. apply Sb1, Hx.
      - intros x Hx. cbn [mem_bytes]. apply fill0. lia. }
    stp.
    - (* no edges *)
      bools. destruct es as [|e0 es']; [| cbn [length] in *; lia].
      do 7 stp. apply (Post _ 0 0 0); [unfold epre_ks; agr | reflexivity | reflexivity | reflexivity |].
      split; [intros _; lia | intros N; contradiction].
    - bools. assert (Hl : (0 < length es)%nat) by lia.
      pose proof (rinr_b es 0 RI Hl) as [B0 _]. pose proof (rinr_b es (length es - 1) RI ltac:(lia)) as [B1 _].
      assert (A0 : ld (mem_bytes m) (Z.to_N ep + 0) 8 = wrap I64 (fst (rnth es 0))).
      { destruct (RA 0%nat Hl) as [A _]. rewrite <- A. f_equal. f_equal. f_equal. lia. }
      assert (A1 : ld (mem_bytes m) (Z.to_N (ep + Z.of_nat (length es) * 16 - 16) + 0) 8 =
                   wrap I64 (fst (rnth es (length es - 1)))).
      { destruct (RA (length es - 1)%nat ltac:(lia)) as [A _]. rewrite <- A. f_equal. f_equal. f_equal. lia. }
      do 18 stp. stp.
      + (* too wide *) stp.
      + bools. assert (D0 : 0 <= fst (rnth es (length es - 1)) - fst (rnth es 0)).
        { apply w64_nonneg; [lia |]. lia. }
        rewrite (w64 (fst (rnth es (length es - 1)) - fst (rnth es 0))) in * by lia.
        do 9 stp. stp.
        * stp.
        * bools. do 7 stp.
          apply (Post _ (fst (rnth es 0)) (fst (rnth es (length es - 1))) (fst (rnth es (length es - 1)) - fst (rnth es 0) + 1)).
          -- unfold epre_ks. agr.
          -- reflexivity.
          -- reflexivity.
          -- cbn [fupd Nat.eqb]. lia.
          -- split; [intros E; subst es; cbn in Hl; lia |]. intros _. lia.
  Qed.
End Epre.


(** ** [clq_epass] *)

Lemma ld_zero : forall m a k, (forall i, (i < k)%nat -> m (a + N.of_nat i)%N = x00) -> ld m a k = 0.
Proof.
  intros m a k. unfold ld. revert a. induction k as [|k IH]; intros a H; [reflexivity |].
  cbn [read_bytes le_Z].
  assert (E0 : m a = x00) by (rewrite <- (H 0%nat) by lia; f_equal; lia).
  rewrite E0, IH; [reflexivity |]. intros i Hi. rewrite <- (H (S i)) by lia. f_equal. lia.
Qed.

Definition epass_body (b : nat) : list instr :=
  [ILocalGet (b + 2); ILocalGet (b + 1); IRel I32 RGeU; IBrIf 1;
   ILocalGet (b + 25); IConst I32 16; IBin I32 BAdd; ILocalTee (b + 25); ILoad I64 None 0; ILocalSet (b + 26);
   ILocalGet (b + 25); ILoad I64 None 8; ILocalSet (b + 27);
   ILocalGet (b + 5); ILocalGet (b + 26); IRel I64 RLtS;
   IIf None
     [ILocalGet (b + 26); ILocalGet (b + 32); IRel I64 RGtS; IIf None [IUnreachable] [];
      ILocalGet (b + 28); ILocalGet (b + 2); IStore I32 None 4;
      ILocalGet (b + 8); ILocalGet (b + 26); ILocalGet (b + 29); IBin I64 BSub; IWrap; IConst I32 3; IBin I32 BShl;
      IBin I32 BAdd;
      ILocalTee (b + 28); ILocalGet (b + 2); IStore I32 None 0]
     [ILocalGet (b + 5); ILocalGet (b + 26); IRel I64 RNe; ILocalGet (b + 6); ILocalGet (b + 27); IRel I64 RGeS;
      IBin I32 BOr; IIf None [IUnreachable] []];
   ILocalGet (b + 26); ILocalSet (b + 5); ILocalGet (b + 27); ILocalSet (b + 6)] ++ clq_mm b ++ clq_incr (b + 2) ++ [IBr 0].

Lemma epass_split : forall b, clq_epass b =
  [ILocalGet (b + 1); IEqz I32;
   IIf None []
     ([ILocalGet b; ILocalTee (b + 25); ILoad I64 None 0; ILocalSet (b + 5);
       ILocalGet (b + 25); ILoad I64 None 8; ILocalSet (b + 6)] ++ clq_mm b ++
      [ILocalGet (b + 8); ILocalGet (b + 5); ILocalGet (b + 29); IBin I64 BSub; IWrap; IConst I32 3; IBin I32 BShl;
       IBin I32 BAdd;
       ILocalTee (b + 28); IConst I32 0; IStore I32 None 0;
       IConst I32 1; ILocalSet (b + 2);
       IBlock None [ILoop None (epass_body b)];
       ILocalGet (b + 28); ILocalGet (b + 1); IStore I32 None 4])].
Proof. reflexivity. Qed.

Definition epass_ks : list nat := [kLo; kHi; kX; kY; kA; kB; kP; kI; kPp].

Section Epass.
  Variables (M : wmodule) (P : list val) (g : list val) (m0 : mem).
  Variables (es : list (Z * Z)) (ep lo1 hi1 ra : Z).
  Hypothesis Hep : 0 <= ep.
  Hypothesis Hrows : ep + 16 * Z.of_nat (length es) <= ra.
  Hypothesis Hra : 0 <= ra.
  Hypothesis Hend : (Z.to_N ra + Z.to_N ((hi1 - lo1 + 1) * 8) <= mem_size m0)%N.
  Hypothesis H32 : ra + (hi1 - lo1 + 1) * 8 < 2 ^ 32.
  Hypothesis RA : rows_at (mem_bytes m0) ep es.
  Hypothesis RI : Forall rinr es.
  Hypothesis Hne : es <> [].
  Hypothesis Hlo1 : lo1 = fst (rnth es 0).
  Hypothesis Hhi1 : hi1 = fst (rnth es (length es - 1)).
  Hypothesis Hrange : 0 <= hi1 - lo1 < 2 ^ 24.
  Hypothesis Zero : forall x, (Z.to_N ra <= x < Z.to_N ra + Z.to_N ((hi1 - lo1 + 1) * 8))%N -> mem_bytes m0 x = x00.

  (** The run entry of first column [c], at [off]. *)
  Definition rent (m : N -> byte) (c : Z) (off : N) : Z := ld m (Z.to_N (ra + (c - lo1) * 8) + off) 4.

  Definition RUNS (m : N -> byte) (j : nat) : Prop :=
    forall c, lo1 <= c <= hi1 ->
      (c <> fst (rnth es j) -> rent m c 0 <= rent m c 4 <= Z.of_nat (S j) /\
         forall i, (i <= j)%nat -> (fst (rnth es i) = c <-> rent m c 0 <= Z.of_nat i < rent m c 4)) /\
      (c = fst (rnth es j) -> rent m c 0 <= Z.of_nat j /\
         forall i, (i <= j)%nat -> (fst (rnth es i) = c <-> rent m c 0 <= Z.of_nat i)).

  Definition RUNSF (m : N -> byte) : Prop :=
    forall c, lo1 <= c <= hi1 -> 0 <= rent m c 0 <= rent m c 4 /\ rent m c 4 <= Z.of_nat (length es) /\
      forall i, (i < length es)%nat -> (fst (rnth es i) = c <-> rent m c 0 <= Z.of_nat i < rent m c 4).

  Lemma rent_range : forall m c off, 0 <= rent m c off < 2 ^ 32.
  Proof. intros. unfold rent. apply (ld_range' m _ 4). Qed.

  Lemma rent_wr_same : forall m c off z,
    rent (mem_bytes (wr m (Z.to_N (ra + (c - lo1) * 8) + off) (le_bytes 4 z))) c off = z mod 2 ^ 32.
  Proof. intros m c off z. unfold rent. rewrite ld_wr_same. reflexivity. Qed.

  Lemma rent_wr_other : forall m c c0 off off0 bs, length bs = 4%nat -> lo1 <= c -> lo1 <= c0 ->
    (off = 0 \/ off = 4)%N -> (off0 = 0 \/ off0 = 4)%N -> (c <> c0 \/ off <> off0) ->
    rent (mem_bytes (wr m (Z.to_N (ra + (c0 - lo1) * 8) + off0) bs)) c off = rent (mem_bytes m) c off.
  Proof.
    intros m c c0 off off0 bs Hb Hc Hc0 Ho Ho0 D. unfold rent. apply ld_wr_out. rewrite Hb.
    destruct (Z.eq_dec c c0) as [->|Nc].
    - destruct D as [D|D]; [contradiction |]. destruct Ho as [-> | ->]; destruct Ho0 as [-> | ->]; try contradiction; cbn; lia.
    - destruct (Z_lt_le_dec c c0); [left | right]; destruct Ho as [-> | ->]; destruct Ho0 as [-> | ->]; cbn; lia.
  Qed.

  Lemma rent_zero : forall c off, lo1 <= c <= hi1 -> (off = 0 \/ off = 4)%N -> rent (mem_bytes m0) c off = 0.
  Proof.
    intros c off Hc Ho. unfold rent. apply ld_zero. intros i Hi. apply Zero.
    destruct Ho as [-> | ->]; cbn in Hi |- *; lia.
  Qed.

  Lemma es_b : forall i, (i < length es)%nat -> - 2 ^ 62 <= fst (rnth es i) < 2 ^ 62 /\ - 2 ^ 62 <= snd (rnth es i) < 2 ^ 62.
  Proof. intros i Hi. apply rinr_b; assumption. Qed.

  Lemma n_pos : (0 < length es)%nat.
  Proof. destruct es; [contradiction | cbn; lia]. Qed.

  Lemma sorted_nth : forall l, StronglySorted plt l -> forall a b, (a < b < length l)%nat ->
    plt (nth a l (0, 0)) (nth b l (0, 0)).
  Proof.
    intros l Ss. induction Ss as [|x l Ss IH F]; intros a b H; cbn [length] in H; [lia |].
    destruct a as [|a]; destruct b as [|b]; cbn [nth]; try lia.
    - rewrite Forall_forall in F. apply F, nth_In. lia.
    - apply IH. lia.
  Qed.

  (** First columns do not decrease. *)
  Lemma fst_mono : forall j i, Sorted plt (firstn (S j) es) -> (i <= j)%nat -> (j < length es)%nat ->
    fst (rnth es i) <= fst (rnth es j).
  Proof.
    intros j i Ss Hij Hj. apply Sorted_StronglySorted in Ss; [| exact plt_trans].
    destruct (Nat.eq_dec i j) as [->|Ne]; [lia |].
    assert (A : forall k, (k <= j)%nat -> nth k (firstn (S j) es) (0, 0) = rnth es k).
    { intros k Hk. rewrite nth_firstn. destruct (Nat.ltb_spec k (S j)); [reflexivity | lia]. }
    pose proof (sorted_nth _ Ss i j) as G. rewrite length_firstn in G.
    rewrite (A i), (A j) in G by lia. specialize (G ltac:(lia)). unfold plt in G. lia.
  Qed.

  (** After [j + 1] rows. *)
  Definition EI (f0 : nat -> Z) (lo hi : Z) (j : nat) (s : state) : Prop :=
    exists f m, s = mk_state (P ++ enc f) g m /\ agree f0 f epass_ks /\
      (S j <= length es)%nat /\ f kI = Z.of_nat (S j) /\ f kP = ep + Z.of_nat j * 16 /\
      f kX = wrap I64 (fst (rnth es j)) /\ f kY = wrap I64 (snd (rnth es j)) /\
      f kLo = wrap I64 (mins lo (firstn (S j) es)) /\ f kHi = wrap I64 (maxs hi (firstn (S j) es)) /\
      Sorted plt (firstn (S j) es) /\ f kPp = ra + (fst (rnth es j) - lo1) * 8 /\ fst (rnth es j) <= hi1 /\
      mem_pages m = mem_pages m0 /\ same_below (Z.to_N ra) (mem_bytes m0) (mem_bytes m) /\ RUNS (mem_bytes m) j.

  Definition EQ (f0 : nat -> Z) (lo hi : Z) (s : state) : Prop :=
    exists f m, s = mk_state (P ++ enc f) g m /\ agree f0 f epass_ks /\
      f kLo = wrap I64 (mins lo es) /\ f kHi = wrap I64 (maxs hi es) /\ Sorted plt es /\
      f kPp = ra + (fst (rnth es (length es - 1)) - lo1) * 8 /\
      mem_pages m = mem_pages m0 /\ same_below (Z.to_N ra) (mem_bytes m0) (mem_bytes m) /\
      RUNS (mem_bytes m) (length es - 1).

  Lemma ra_cur : forall m i a, same_below (Z.to_N ra) (mem_bytes m0) m -> (i < length es)%nat -> a = ep + Z.of_nat i * 16 ->
    ld m (Z.to_N a + 0) 8 = wrap I64 (fst (rnth es i)) /\ ld m (Z.to_N a + 8) 8 = wrap I64 (snd (rnth es i)).
  Proof.
    intros m i a Sb Hi ->. destruct (RA i Hi) as [A B]. split.
    - rewrite <- A. apply GirWasmProof.ld_ext. intros x Hx. apply Sb. lia.
    - rewrite <- B. apply GirWasmProof.ld_ext. intros x Hx. apply Sb. lia.
  Qed.

  Lemma len_es32 : Z.of_nat (length es) < 2 ^ 32.
  Proof. lia. Qed.

  Lemma runs_new : forall m j, RUNS (mem_bytes m) j -> (S j < length es)%nat -> Sorted plt (firstn (S j) es) ->
    fst (rnth es j) < fst (rnth es (S j)) -> fst (rnth es (S j)) <= hi1 -> lo1 <= fst (rnth es j) ->
    RUNS (mem_bytes (wr (wr m (Z.to_N (ra + (fst (rnth es j) - lo1) * 8) + 4) (le_bytes 4 (Z.of_nat (S j))))
                        (Z.to_N (ra + (fst (rnth es (S j)) - lo1) * 8) + 0) (le_bytes 4 (Z.of_nat (S j))))) (S j).
  Proof.
    intros m j Ru Hj So Hlt Hle Hlo c Hc. pose proof len_es32 as L32.
    set (cj := fst (rnth es j)) in *. set (ca := fst (rnth es (S j))) in *.
    assert (Mono : forall i, (i <= j)%nat -> fst (rnth es i) <= cj) by (intros i Hi; apply fst_mono; [exact So | lia | lia]).
    assert (W1 : forall c' off, lo1 <= c' -> (off = 0 \/ off = 4)%N -> (c' <> ca \/ off <> 0%N) ->
      rent (mem_bytes (wr (wr m (Z.to_N (ra + (cj - lo1) * 8) + 4) (le_bytes 4 (Z.of_nat (S j))))
                          (Z.to_N (ra + (ca - lo1) * 8) + 0) (le_bytes 4 (Z.of_nat (S j))))) c' off =
      rent (mem_bytes (wr m (Z.to_N (ra + (cj - lo1) * 8) + 4) (le_bytes 4 (Z.of_nat (S j))))) c' off).
    { intros c' off H1 H2 H3. apply rent_wr_other; [reflexivity | lia | lia | exact H2 | left; reflexivity | exact H3]. }
    assert (W2 : forall c' off, lo1 <= c' -> (off = 0 \/ off = 4)%N -> (c' <> cj \/ off <> 4%N) ->
      rent (mem_bytes (wr m (Z.to_N (ra + (cj - lo1) * 8) + 4) (le_bytes 4 (Z.of_nat (S j))))) c' off =
      rent (mem_bytes m) c' off).
    { intros c' off H1 H2 H3. apply rent_wr_other; [reflexivity | lia | lia | exact H2 | right; reflexivity | exact H3]. }
    split.
    - intros Nca. destruct (Z.eq_dec c cj) as [Ec|Nc].
      + subst c. rewrite !W1 by (first [lia | left; lia | right; lia]).
        rewrite (W2 cj 0%N) by (first [lia | right; lia]). rewrite rent_wr_same.
        destruct (Ru cj Hc) as [_ [Bg Iff]]; [reflexivity |].
        rewrite Z.mod_small by lia. split; [lia |].
        intros i Hi. destruct (Nat.eq_dec i (S j)) as [->|Ni].
        * split; [intros E; exfalso; unfold ca in Nca; lia | lia].
        * rewrite (Iff i ltac:(lia)). lia.
      + rewrite !W1 by (first [lia | left; lia | right; lia]). rewrite !W2 by (first [lia | left; lia | right; lia]).
        destruct (Ru c Hc) as [[Be Iff] _]; [exact Nc |].
        split; [lia |]. intros i Hi. destruct (Nat.eq_dec i (S j)) as [->|Ni].
        * split; [intros E; exfalso; unfold ca in Nca; lia | lia].
        * apply Iff. lia.
    - intros Eca. subst c. rewrite rent_wr_same. rewrite Z.mod_small by lia. split; [lia |].
      intros i Hi. destruct (Nat.eq_dec i (S j)) as [->|Ni]; [split; [lia | reflexivity] |].
      pose proof (Mono i ltac:(lia)). split; [intros E; lia | lia].
  Qed.

  Lemma runs_same : forall m j, RUNS m j -> (S j < length es)%nat -> fst (rnth es (S j)) = fst (rnth es j) ->
    RUNS m (S j).
  Proof.
    intros m j Ru Hj E c Hc. split.
    - intros Nc. rewrite E in Nc. destruct (Ru c Hc) as [[Be Iff] _]; [exact Nc |].
      split; [lia |]. intros i Hi. destruct (Nat.eq_dec i (S j)) as [->|Ni]; [rewrite E; split; [intros; lia | lia] |].
      apply Iff. lia.
    - intros Ec. rewrite E in Ec. destruct (Ru c Hc) as [_ [Bg Iff]]; [exact Ec |].
      split; [lia |]. intros i Hi. destruct (Nat.eq_dec i (S j)) as [->|Ni]; [rewrite E; split; [lia | auto] |].
      apply Iff. lia.
  Qed.

  Lemma runs_fin : forall m, RUNS (mem_bytes m) (length es - 1) -> lo1 <= fst (rnth es (length es - 1)) ->
    RUNSF (mem_bytes (wr m (Z.to_N (ra + (fst (rnth es (length es - 1)) - lo1) * 8) + 4)
                         (le_bytes 4 (Z.of_nat (length es))))).
  Proof.
    intros m Ru Hlo c Hc. pose proof len_es32 as L32. pose proof n_pos as Hn.
    pose proof (rent_range (mem_bytes (wr m (Z.to_N (ra + (fst (rnth es (length es - 1)) - lo1) * 8) + 4)
                         (le_bytes 4 (Z.of_nat (length es))))) c 0) as R0.
    destruct (Z.eq_dec c (fst (rnth es (length es - 1)))) as [->|Nc].
    - rewrite rent_wr_same, Z.mod_small by lia.
      rewrite (rent_wr_other m _ _ 0%N 4%N) in * by (first [reflexivity | lia | right; lia]).
      destruct (Ru _ Hc) as [_ [Bg Iff]]; [reflexivity |].
      split; [lia |]. split; [lia |]. intros i Hi. rewrite (Iff i ltac:(lia)). lia.
    - rewrite !(rent_wr_other m _ _ _ 4%N) in * by (first [reflexivity | lia | left; lia]).
      destruct (Ru _ Hc) as [[Be Iff] _]; [exact Nc |].
      replace (Z.of_nat (S (length es - 1))) with (Z.of_nat (length es)) in Be by lia.
      split; [lia |]. split; [lia |]. intros i Hi. apply Iff. lia.
  Qed.

  Lemma epass_body_ok : forall F f0 lo hi j s, r64 lo -> r64 hi ->
    f0 kEn = Z.of_nat (length es) -> f0 kRuns = ra -> f0 kLo1 = wrap I64 lo1 -> f0 kHi1 = wrap I64 hi1 -> EI f0 lo hi j s ->
    wpx False M (exec F M) (epass_body (length P)) s [] (lnormal (EQ f0 lo hi))
      (lbc (EI f0 lo hi) (EQ f0 lo hi) (length es) j).
  Proof.
    intros F f0 lo hi j s Rlo Rhi F0n F0r F0l F0h
      [f [m [-> [Ag [Hj [Fi [Fp [Fx [Fy [Flo [Fhi [So [Fpp [Hx [Pg [Sb Ru]]]]]]]]]]]]]]]].
    pose proof n_pos as Hn0. pose proof (es_b 0 Hn0) as [B0 _]. pose proof (es_b (length es - 1) ltac:(lia)) as [B1 _].
    rewrite <- Hlo1 in B0. rewrite <- Hhi1 in B1.
    pose proof (es_b j ltac:(lia)) as [Bx By].
    pose proof (rmin es lo (S j) RI Rlo Hj) as Rmin. pose proof (rmax es hi (S j) RI Rhi Hj) as Rmax.
    pose proof (fst_mono j 0 So ltac:(lia) ltac:(lia)) as Lx. rewrite <- Hlo1 in Lx.
    unfold r64 in *.
    assert (Hsz : (Z.to_N ra + Z.to_N ((hi1 - lo1 + 1) * 8) <= mem_size m)%N) by (unfold mem_size; rewrite Pg; exact Hend).
    unfold epass_body. cbn [app].
    do 4 stp.
    - (* more rows *)
      bools.
      pose proof (es_b (S j) ltac:(lia)) as [Ba Bb].
      destruct (ra_cur (mem_bytes m) (S j) (ep + Z.of_nat j * 16 + 16) Sb ltac:(lia) ltac:(lia)) as [A0 A8].
      do 12 stp.
      match goal with |- wpx ?o ?MM ?run (IIf None _ _ :: ?rest) (mk_state (P ++ enc ?f1) ?gg ?mm) (_ :: ?st) ?PP ?BB =>
        assert (Post : forall f' m', agree f1 f' [kPp] -> plt (rnth es j) (rnth es (S j)) ->
          f' kPp = ra + (fst (rnth es (S j)) - lo1) * 8 -> fst (rnth es (S j)) <= hi1 ->
          mem_pages m' = mem_pages m0 -> same_below (Z.to_N ra) (mem_bytes m0) (mem_bytes m') ->
          RUNS (mem_bytes m') (S j) ->
          wpx o MM run rest (mk_state (P ++ enc f') gg m') st PP BB) end.
      { intros f' m' Ag' Hlt Fpp' Hx' Pg' Sb' Ru'. do 4 stp.
        apply (mm_ok _ _ _ _ _ _ (snd (rnth es (S j))) (mins lo (firstn (S j) es)) (maxs hi (firstn (S j) es)));
          [cbn [fupd Nat.eqb]; reflexivity | | | unfold r64; lia | unfold r64; lia | unfold r64; lia |].
        { cbn [fupd Nat.eqb]. rewrite Ag' by (cbn; lia). cbn [fupd Nat.eqb]. exact Flo. }
        { cbn [fupd Nat.eqb]. rewrite Ag' by (cbn; lia). cbn [fupd Nat.eqb]. exact Fhi. }
        unfold clq_incr. cbn [app]. do 5 stp. cbn [lbc]. split; [lia |].
        eexists _, m'. split; [reflexivity |].
        rewrite (WasmMerge.firstn_S_nth es (S j) (0, 0)) by lia. fold (rnth es (S j)).
        split; [unfold epass_ks; agr |].
        split; [lia |]. split; [cbn [fupd Nat.eqb]; try (rewrite Ag' by (cbn; lia); cbn [fupd Nat.eqb]); lia |].
        split; [cbn [fupd Nat.eqb]; try (rewrite Ag' by (cbn; lia); cbn [fupd Nat.eqb]); lia |].
        split; [cbn [fupd Nat.eqb]; reflexivity |]. split; [cbn [fupd Nat.eqb]; reflexivity |].
        split; [cbn [fupd Nat.eqb]; rewrite mins_snoc; reflexivity |].
        split; [cbn [fupd Nat.eqb]; rewrite maxs_snoc; reflexivity |].
        split; [apply (sorted_snoc _ _ _ (0, 0) So); intros _; rewrite last_firstn by lia; exact Hlt |].
        split; [cbn [fupd Nat.eqb]; exact Fpp' |].
        split; [exact Hx' |]. split; [exact Pg' |]. split; [exact Sb' | exact Ru']. }
      stp.
      + (* a new first column *)
        bools. do 3 stp. stp; [stp | bools].
        do 16 stp.
        apply Post.
        * unfold epass_ks. agr.
        * unfold plt. lia.
        * cbn [fupd Nat.eqb]. reflexivity.
        * lia.
        * exact Pg.
        * apply same_below_wr; [apply same_below_wr; [exact Sb | lia] | lia].
        * apply runs_new; try assumption; lia.
      + (* the same first column *)
        bools. do 7 stp. stp; [stp |]. do 2 stp. bools.
        assert (Ef : fst (rnth es (S j)) = fst (rnth es j)) by lia.
        apply Post.
        * intros k _. reflexivity.
        * unfold plt. lia.
        * cbn [fupd Nat.eqb]. rewrite Fpp, Ef. reflexivity.
        * lia.
        * exact Pg.
        * exact Sb.
        * apply runs_same; [exact Ru | lia | exact Ef].
    - (* the last row *)
      bools. cbn [lbc]. exists f, m. split; [reflexivity |]. split; [exact Ag |].
      assert (E : S j = length es) by lia. rewrite E, firstn_all in Flo, Fhi, So.
      replace j with (length es - 1)%nat in Fpp, Ru by lia.
      split; [exact Flo |]. split; [exact Fhi |]. split; [exact So |]. split; [exact Fpp |].
      split; [exact Pg |]. split; [exact Sb | exact Ru].
  Qed.

  Lemma firstn1 : firstn 1 es = [rnth es 0].
  Proof. destruct es as [|x l]; [contradiction | reflexivity]. Qed.

  Lemma runs_init : RUNS (mem_bytes (wr m0 (Z.to_N (ra + (fst (rnth es 0) - lo1) * 8) + 0) (le_bytes 4 0))) 0.
  Proof.
    intros c Hc. split.
    - intros Nc. rewrite !(rent_wr_other m0 c _ _ 0%N) by (first [reflexivity | lia | left; lia]).
      rewrite !rent_zero by (first [lia | left; reflexivity | right; reflexivity]).
      split; [lia |]. intros i Hi. replace i with 0%nat by lia. split; [intros E; exfalso; lia | lia].
    - intros Ec. subst c. rewrite rent_wr_same. split; [cbn; lia |].
      intros i Hi. replace i with 0%nat by lia. split; [intros _; cbn; lia | reflexivity].
  Qed.

  Lemma epass_ok : forall F f lo hi rest st Q B, r64 lo -> r64 hi ->
    f kEp = ep -> f kEn = Z.of_nat (length es) -> f kRuns = ra -> f kLo1 = wrap I64 lo1 -> f kHi1 = wrap I64 hi1 ->
    f kLo = wrap I64 lo -> f kHi = wrap I64 hi -> (length es <= F)%nat ->
    (forall f' m', agree f f' epass_ks -> f' kLo = wrap I64 (mins lo es) -> f' kHi = wrap I64 (maxs hi es) ->
       Sorted plt es -> mem_pages m' = mem_pages m0 -> same_below (Z.to_N ra) (mem_bytes m0) (mem_bytes m') ->
       RUNSF (mem_bytes m') ->
       wpx False M (exec F M) rest (mk_state (P ++ enc f') g m') st Q B) ->
    wpx False M (exec F M) (clq_epass (length P) ++ rest) (mk_state (P ++ enc f) g m0) st Q B.
  Proof.
    intros F f lo hi rest st Q B Rlo Rhi Fep Fen Fr Fl1 Fh1 Flo Fhi HF K.
    pose proof n_pos as Hn0. pose proof (es_b 0 Hn0) as [B0 B0']. pose proof (es_b (length es - 1) ltac:(lia)) as [B1 _].
    rewrite <- Hlo1 in B0. rewrite <- Hhi1 in B1. pose proof Rlo as Rlo'. pose proof Rhi as Rhi'.
    unfold r64 in Rlo', Rhi'.
    assert (Sb0 : same_below (Z.to_N ra) (mem_bytes m0) (mem_bytes m0)) by (intros x _; reflexivity).
    destruct (ra_cur (mem_bytes m0) 0 ep Sb0 Hn0 ltac:(lia)) as [A0 A8].
    replace (Z.to_N ep + 0)%N with (Z.to_N ep + 0)%N in A0 by reflexivity.
    rewrite epass_split. cbn [app].
    do 3 stp.
    - bools. lia.
    - bools. do 7 stp.
      apply (mm_ok _ _ _ _ _ _ (snd (rnth es 0)) lo hi);
        [cbn [fupd Nat.eqb]; reflexivity | cbn [fupd Nat.eqb]; exact Flo | cbn [fupd Nat.eqb]; exact Fhi
        | unfold r64; lia | exact Rlo | exact Rhi |].
      do 13 stp.
      eapply (wpx_loop_total_count M _ (EI f lo hi) (EQ f lo hi) 0 (length es) F 0).
      + intros F' j' s' _ HR. apply epass_body_ok; assumption.
      + eexists _, _. split; [reflexivity |]. split; [unfold epass_ks; agr |].
        rewrite firstn1. unfold mins, maxs. cbn [fold_left].
        split; [lia |]. split; [cbn [fupd Nat.eqb]; reflexivity |]. split; [cbn [fupd Nat.eqb]; lia |].
        split; [reflexivity |]. split; [reflexivity |]. split; [reflexivity |]. split; [reflexivity |].
        split; [constructor; constructor |]. split; [reflexivity |]. split; [lia |].
        split; [reflexivity |]. split; [apply same_below_wr; [exact Sb0 | lia] |].
        apply runs_init.
      + lia.
      + intros s' [f' [m' [-> [Ag' [Flo' [Fhi' [So' [Fpp' [Pg' [Sb' Ru']]]]]]]]]].
        assert (Hsz : (Z.to_N ra + Z.to_N ((hi1 - lo1 + 1) * 8) <= mem_size m')%N)
          by (unfold mem_size; rewrite Pg'; exact Hend).
        do 4 stp. apply K; try assumption.
        * apply same_below_wr; [exact Sb' | lia].
        * apply runs_fin; [exact Ru' | lia].
  Qed.
End Epass.

(** No edges: nothing. *)
Lemma epass_nil : forall M F P g m f rest st Q B, f kEn = 0 ->
  wpx False M (exec F M) rest (mk_state (P ++ enc f) g m) st Q B ->
  wpx False M (exec F M) (clq_epass (length P) ++ rest) (mk_state (P ++ enc f) g m) st Q B.
Proof.
  intros M F P g m f rest st Q B Fen K. rewrite epass_split. cbn [app]. do 3 stp; [stp; exact K |]. bools. lia.
Qed.


Print Assumptions epre_ok.
Print Assumptions epass_ok.
