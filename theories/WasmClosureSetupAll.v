(** * WasmClosureSetupAll: [clq_setup] as a whole

    The setup of [WasmClosure2.clq_body]: [lo] and [hi] start at the
    extremes, the scans of [tab] and [del] ([WasmClosureScan.scan_ok]),
    the edges' first-column range and run entries ([WasmClosureRuns]:
    [epre_ok], then [epass_ok], or [epass_nil] without edges), and the tail
    ([WasmClosureSetup.tail_ok]). [setup_ok] gives what the key loop's proof
    ([WasmClosureMain]'s section) assumes: the node range [lo], [R] holding
    every second column and the edges' first-column range, the seen bytes
    (zero) and the queue above the run entries, all above the arena top at
    the call, and the three arrays strictly sorted. *)

From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Sorted.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Gir WasmSub GirWasm WasmClosure2 GirWasmLoop WasmClosureBase WasmClosureRows.
From OC Require Import WasmClosureBfs.
From OC Require WasmMerge WasmBridge GirWasmProof WasmClosureRuns WasmClosureScan WasmClosureSetup WasmClosureKeys.
Import ListNotations.

Local Open Scope Z_scope.

Lemma mins_or : forall l lo, Forall rinr l -> (lo = clq_max64 \/ in_range lo = true) ->
  mins lo l = clq_max64 \/ in_range (mins lo l) = true.
Proof.
  intros l lo F H. destruct (mins_cases l lo) as [E | [r [Hr E]]]; rewrite E; [exact H |].
  right. rewrite Forall_forall in F. exact (proj2 (F r Hr)).
Qed.

Lemma maxs_or : forall l hi, Forall rinr l -> (hi = clq_min64 \/ in_range hi = true) ->
  maxs hi l = clq_min64 \/ in_range (maxs hi l) = true.
Proof.
  intros l hi F H. destruct (maxs_cases l hi) as [E | [r [Hr E]]]; rewrite E; [exact H |].
  right. rewrite Forall_forall in F. exact (proj2 (F r Hr)).
Qed.

Lemma r64_mins : forall l lo, Forall rinr l -> r64 lo -> r64 (mins lo l).
Proof.
  intros l lo F H. pose proof (WasmClosureScan.rmin l lo (length l) F H (le_n _)) as R. rewrite firstn_all in R. exact R.
Qed.

Lemma r64_maxs : forall l hi, Forall rinr l -> r64 hi -> r64 (maxs hi l).
Proof.
  intros l hi F H. pose proof (WasmClosureScan.rmax l hi (length l) F H (le_n _)) as R. rewrite firstn_all in R. exact R.
Qed.

Lemma mins_le_in : forall l lo i, (i < length l)%nat -> mins lo l <= snd (rnth l i).
Proof. intros l lo i Hi. apply mins_in. apply nth_In. exact Hi. Qed.

Lemma maxs_ge_in : forall l hi i, (i < length l)%nat -> snd (rnth l i) <= maxs hi l.
Proof. intros l hi i Hi. apply maxs_in. apply nth_In. exact Hi. Qed.

(** Membership in lists of local numbers, by computation (no [tauto] in a
    large context). *)
Lemma in_b : forall (x : nat) l, existsb (Nat.eqb x) l = true -> In x l.
Proof.
  intros x l H. apply existsb_exists in H as [y [Hy E]]. apply Nat.eqb_eq in E. subst. exact Hy.
Qed.

Lemma incl_b : forall l1 l2 : list nat, forallb (fun x => existsb (Nat.eqb x) l2) l1 = true -> incl l1 l2.
Proof. intros l1 l2 H x Hx. rewrite forallb_forall in H. apply in_b, H, Hx. Qed.

(** The run entries read the same in a memory equal on them. *)
Lemma runsf_frame : forall es lo1 hi1 ra m m', WasmClosureRuns.RUNSF es lo1 hi1 ra m -> 0 <= ra ->
  (forall x, (Z.to_N ra <= x < Z.to_N (ra + (hi1 - lo1 + 1) * 8))%N -> m' x = m x) ->
  WasmClosureRuns.RUNSF es lo1 hi1 ra m'.
Proof.
  intros es lo1 hi1 ra m m' H Hra E c Hc.
  assert (R0 : forall off, (off = 0 \/ off = 4)%N ->
            WasmClosureRuns.rent lo1 ra m' c off = WasmClosureRuns.rent lo1 ra m c off).
  { intros off Ho. unfold WasmClosureRuns.rent. apply GirWasmProof.ld_ext. intros x Hx. apply E.
    destruct Ho as [-> | ->]; lia. }
  rewrite !R0 by auto. apply H, Hc.
Qed.

Section Setup.
  Variables (M : wmodule) (P : list val) (g' : list val).
  Hypothesis H0 : nth_error (wm_funcs M) 0 = Some GirWasm.alloc.
  Variables (tz dz ez : list (Z * Z)) (tp dp ep : Z) (m : mem) (hp : N).
  Hypothesis Hp0 : nth_error P 0 = Some (V32 tp).
  Hypothesis Hp1 : nth_error P 1 = Some (V32 (Z.of_nat (length tz))).
  Hypothesis Hp2 : nth_error P 2 = Some (V32 dp).
  Hypothesis Hp3 : nth_error P 3 = Some (V32 (Z.of_nat (length dz))).
  Hypothesis Htp : 0 <= tp. Hypothesis Hdp : 0 <= dp. Hypothesis Hep : 0 <= ep.
  Hypothesis Htz : (Z.to_N tp + 16 * N.of_nat (length tz) <= hp)%N.
  Hypothesis Hdz : (Z.to_N dp + 16 * N.of_nat (length dz) <= hp)%N.
  Hypothesis Hez : (Z.to_N ep + 16 * N.of_nat (length ez) <= hp)%N.
  Hypothesis RT : rows_at (mem_bytes m) tp tz.
  Hypothesis RD : rows_at (mem_bytes m) dp dz.
  Hypothesis RE : rows_at (mem_bytes m) ep ez.
  Hypothesis IT : Forall rinr tz. Hypothesis ID : Forall rinr dz. Hypothesis IE : Forall rinr ez.
  Hypothesis Har : arena (V32 (Z.of_N hp) :: g') m hp.

  (** What the key loop's proof assumes, at the state after the setup. *)
  Definition after (f0 : nat -> Z) (m1 : mem) (lo R sa qa ra lo1 hi1 R1 : Z) : Prop :=
    tp + 16 * Z.of_nat (length tz) <= sa /\ dp + 16 * Z.of_nat (length dz) <= sa /\
    ep + 16 * Z.of_nat (length ez) <= sa /\
    rows_at (mem_bytes m1) tp tz /\ rows_at (mem_bytes m1) dp dz /\ rows_at (mem_bytes m1) ep ez /\
    Sorted plt tz /\ Sorted plt dz /\ Sorted plt ez /\
    0 <= sa /\ sa + R <= qa /\ 0 <= R <= 2 ^ 24 /\ qa + 4 * (R + Z.of_nat (length dz)) < 2 ^ 32 /\
    (forall i, (i < length tz)%nat -> lo <= snd (rnth tz i) < lo + R) /\
    (forall i, (i < length dz)%nat -> lo <= snd (rnth dz i) < lo + R) /\
    (forall i, (i < length ez)%nat -> lo <= snd (rnth ez i) < lo + R) /\
    - 2 ^ 63 <= lo < 2 ^ 63 /\ (0 <= ra /\ ra + 8 * R1 <= sa) /\
    ((ez = [] /\ R1 = 0) \/
     (ez <> [] /\ R1 = hi1 - lo1 + 1 /\ WasmClosureRuns.RUNSF ez lo1 hi1 ra (mem_bytes m1) /\
      lo <= lo1 <= hi1 /\ hi1 < lo + R /\ (forall i, (i < length ez)%nat -> lo1 <= fst (rnth ez i) <= hi1))) /\
    (f0 kLo = wrap I64 lo /\ f0 kR = R /\ f0 kSeen = sa /\ f0 kQ = qa /\ f0 kRuns = ra /\
     f0 kR1 = R1 /\ f0 kOff = wrap I32 (lo1 - lo) /\ f0 kEp = ep) /\
    arena (V32 (qa + 4 * (R + Z.of_nat (length dz))) :: g') m1 (Z.to_N (qa + 4 * (R + Z.of_nat (length dz)))) /\
    seen_at lo R sa (mem_bytes m1) [] /\ same_below hp (mem_bytes m) (mem_bytes m1) /\ (hp <= Z.to_N sa)%N.

  Definition setup_ks : list nat := [kLo; kHi; kX; kY; kA; kB; kP; kI; kPp; kLo1; kHi1; kR1; kRuns; kR; kOff; kSeen; kQ].

  Lemma setup_ok : forall F f rest st Q B, (length tz + length dz + length ez + 1 <= F)%nat ->
    f kEp = ep -> f kEn = Z.of_nat (length ez) ->
    (forall f0 m1 lo R sa qa ra lo1 hi1 R1, agree f f0 setup_ks ->
       after f0 m1 lo R sa qa ra lo1 hi1 R1 ->
       wpx False M (exec F M) rest
         (mk_state (P ++ enc f0) (V32 (qa + 4 * (R + Z.of_nat (length dz))) :: g') m1) st Q B) ->
    wpx False M (exec F M) (clq_setup (length P) ++ rest) (mk_state (P ++ enc f) (V32 (Z.of_N hp) :: g') m) st Q B.
  Proof.
    intros F f rest st Q B HF Fep Fen K.
    pose proof (WasmMerge.arena_facts _ _ _ Har) as [Hsz [H8 H32]].
    assert (Rmx : r64 clq_max64) by (unfold r64, clq_max64; lia).
    assert (Rmn : r64 clq_min64) by (unfold r64, clq_min64; lia).
    rewrite WasmClosureSetup.setup_split, <- !app_assoc. cbn [app].
    do 4 stp.
    (* the table *)
    match goal with |- wpx _ _ _ _ (mk_state (P ++ enc ?fx) _ _) _ _ _ =>
      refine (WasmClosureScan.scan_ok M P _ m 0 1 tp tz Hp0 Hp1 Htp ltac:(lia) ltac:(lia) RT IT F fx clq_max64 clq_min64
                _ _ _ _ ltac:(fget) ltac:(fget) Rmx Rmn ltac:(lia) _) end.
    intros f1 Ag1 Flo1 Fhi1 St.
    pose proof (r64_mins tz clq_max64 IT Rmx) as R1l. pose proof (r64_maxs tz clq_min64 IT Rmn) as R1h.
    (* the delta *)
    refine (WasmClosureScan.scan_ok M P _ m 2 3 dp dz Hp2 Hp3 Hdp ltac:(lia) ltac:(lia) RD ID F f1
              (mins clq_max64 tz) (maxs clq_min64 tz) _ _ _ _ Flo1 Fhi1 R1l R1h ltac:(lia) _).
    intros f2 Ag2 Flo2 Fhi2 Sd.
    set (lo_s := mins (mins clq_max64 tz) dz) in *. set (hi_s := maxs (maxs clq_min64 tz) dz) in *.
    assert (R2l : r64 lo_s) by (apply r64_mins; assumption).
    assert (R2h : r64 hi_s) by (apply r64_maxs; assumption).
    assert (Fep2 : f2 kEp = ep) by fget.
    assert (Fen2 : f2 kEn = Z.of_nat (length ez)) by fget.
    (* the edges' range and run entries *)
    refine (WasmClosureRuns.epre_ok M P g' H0 F m hp f2 ep ez _ _ _ _ ltac:(lia) Har Fep2 Fen2 Hep RE IE Hez _).
    intros f3 m3 lo1 hi1 R1 Ag3 Fl13 Fh13 FR13 Fru3 EP Har3 Sb3 Z3.
    pose proof (WasmClosureRuns.epre_post_R1 _ _ _ _ EP) as BR1.
    pose proof (WasmMerge.arena_facts _ _ _ Har3) as [Hsz3 [_ H323]].
    (* after the edges' pass: the tail, for both cases *)
    assert (Tail : forall f4 m4 lo hi, agree f3 f4 WasmClosureRuns.epass_ks ->
              f4 kLo = wrap I64 lo -> f4 kHi = wrap I64 hi -> Sorted plt ez ->
              mem_pages m4 = mem_pages m3 -> same_below hp (mem_bytes m3) (mem_bytes m4) ->
              (ez <> [] -> WasmClosureRuns.RUNSF ez lo1 hi1 (Z.of_N hp) (mem_bytes m4)) ->
              lo = mins lo_s ez -> hi = maxs hi_s ez ->
              wpx False M (exec F M) (WasmClosureSetup.tail_code (length P) ++ rest)
                (mk_state (P ++ enc f4) (V32 (Z.of_N (hp + Z.to_N (R1 * 8))) :: g') m4) st Q B).
    { intros f4 m4 lo hi Ag4 Flo4 Fhi4 Se Pg4 Sb4 RF4 Elo Ehi.
      assert (Har4 : arena (V32 (Z.of_N (hp + Z.to_N (R1 * 8))) :: g') m4 (hp + Z.to_N (R1 * 8)))
        by (apply (WasmMerge.arena_pages _ m3); [exact Har3 | exact Pg4]).
      destruct EP as [EP0 EP1].
      assert (Fen4 : f4 kEn = Z.of_nat (length ez)) by fget.
      assert (Fl14 : f4 kLo1 = wrap I64 lo1) by fget.
      assert (Fh14 : f4 kHi1 = wrap I64 hi1) by fget.
      assert (Clo : lo = clq_max64 \/ in_range lo = true).
      { rewrite Elo. unfold lo_s. apply mins_or; [exact IE |]. apply mins_or; [exact ID |].
        apply mins_or; [exact IT | left; reflexivity]. }
      assert (Chi : hi = clq_min64 \/ in_range hi = true).
      { rewrite Ehi. unfold hi_s. apply maxs_or; [exact IE |]. apply maxs_or; [exact ID |].
        apply maxs_or; [exact IT | left; reflexivity]. }
      assert (C1 : length ez <> 0%nat -> in_range lo1 = true /\ in_range hi1 = true).
      { intros Ne. assert (Nez : ez <> []) by (intros E; rewrite E in Ne; contradiction).
        destruct (EP1 Nez) as [-> [-> _]].
        rewrite Forall_forall in IE. split.
        - apply (proj1 (IE (rnth ez 0) (@nth_In _ 0 ez (0, 0) ltac:(lia)))).
        - apply (proj1 (IE (rnth ez (length ez - 1)) (@nth_In _ (length ez - 1) ez (0, 0) ltac:(lia)))). }
      refine (WasmClosureSetup.tail_ok M P g' H0 (length tz) (length dz) Hp1 Hp3 ltac:(lia) ltac:(lia) F m4
                (hp + Z.to_N (R1 * 8)) f4 (length ez) lo hi lo1 hi1 rest st Q B ltac:(lia) Har4 ltac:(lia)
                Fen4 Flo4 Fhi4 Fl14 Fh14 Clo Chi C1 _).
      intros f5 m5 Ag5 l h Flo5 FR5 Foff5 Fsa5 Fq5 Cl Har5 Sb5 Z5.
      pose proof (WasmMerge.arena_facts _ _ _ Har5) as [Hsz5 [_ H325]].
      assert (BR : 0 <= WasmClosureSetup.nR l h <= 2 ^ 24).
      { unfold WasmClosureSetup.nR. destruct (Z.ltb_spec h l); [lia |]. destruct (Cl ltac:(lia)) as [_ [_ W]]. lia. }
      assert (U8 : WasmClosureSetup.nR l h <= WasmClosureSetup.up8 (WasmClosureSetup.nR l h) <= WasmClosureSetup.nR l h + 7).
      { unfold WasmClosureSetup.up8. pose proof (Z.div_mod (WasmClosureSetup.nR l h + 7) 8 ltac:(lia)).
        pose proof (Z.mod_pos_bound (WasmClosureSetup.nR l h + 7) 8 ltac:(lia)). lia. }
      (* every second column, and the edges' first-column range, inside [l, h] *)
      assert (Hl_lo : l <= lo_s).
      { unfold l, WasmClosureSetup.lo2. destruct (Nat.eqb_spec (length ez) 0) as [E0 | N0].
        - rewrite Elo, (proj1 (length_zero_iff_nil ez) E0). cbn. lia.
        - rewrite Elo. pose proof (mins_le ez lo_s). lia. }
      assert (Hl_ez : forall i, (i < length ez)%nat -> l <= snd (rnth ez i)).
      { intros i Hi. unfold l, WasmClosureSetup.lo2. destruct (Nat.eqb_spec (length ez) 0); [lia |].
        rewrite Elo. pose proof (mins_le_in ez lo_s i Hi). lia. }
      assert (Hh_hi : hi_s <= h).
      { unfold h, WasmClosureSetup.hi2. destruct (Nat.eqb_spec (length ez) 0) as [E0 | N0].
        - rewrite Ehi, (proj1 (length_zero_iff_nil ez) E0). cbn. lia.
        - rewrite Ehi. pose proof (maxs_ge ez hi_s). lia. }
      assert (Hh_ez : forall i, (i < length ez)%nat -> snd (rnth ez i) <= h).
      { intros i Hi. unfold h, WasmClosureSetup.hi2. destruct (Nat.eqb_spec (length ez) 0); [lia |].
        rewrite Ehi. pose proof (maxs_ge_in ez hi_s i Hi). lia. }
      assert (Ht_in : forall i, (i < length tz)%nat -> lo_s <= snd (rnth tz i) /\ snd (rnth tz i) <= hi_s).
      { intros i Hi. unfold lo_s, hi_s. pose proof (mins_le dz (mins clq_max64 tz)). pose proof (maxs_ge dz (maxs clq_min64 tz)).
        pose proof (mins_le_in tz clq_max64 i Hi). pose proof (maxs_ge_in tz clq_min64 i Hi). lia. }
      assert (Hd_in : forall i, (i < length dz)%nat -> lo_s <= snd (rnth dz i) /\ snd (rnth dz i) <= hi_s).
      { intros i Hi. unfold lo_s, hi_s. pose proof (mins_le_in dz (mins clq_max64 tz) i Hi).
        pose proof (maxs_ge_in dz (maxs clq_min64 tz) i Hi). lia. }
      assert (Inr : forall z, l <= z <= h -> WasmClosureSetup.nlo l h <= z < WasmClosureSetup.nlo l h + WasmClosureSetup.nR l h).
      { intros z Hz. unfold WasmClosureSetup.nlo, WasmClosureSetup.nR. destruct (Z.ltb_spec h l); lia. }
      assert (Elo' : l <= h -> WasmClosureSetup.nlo l h = l)
        by (intros Lh; unfold WasmClosureSetup.nlo; destruct (Z.ltb_spec h l); lia).
      assert (ER : l <= h -> WasmClosureSetup.nR l h = h - l + 1)
        by (intros Lh; unfold WasmClosureSetup.nR; destruct (Z.ltb_spec h l); lia).
      replace (Z.of_N (hp + Z.to_N (R1 * 8)) + WasmClosureSetup.up8 (WasmClosureSetup.nR l h) +
               (WasmClosureSetup.nR l h + Z.of_nat (length dz)) * 4)
        with (Z.of_N (hp + Z.to_N (R1 * 8)) + WasmClosureSetup.up8 (WasmClosureSetup.nR l h) +
              4 * (WasmClosureSetup.nR l h + Z.of_nat (length dz))) in Har5, H325 |- * by ring.
      apply (K f5 m5 (WasmClosureSetup.nlo l h) (WasmClosureSetup.nR l h) (Z.of_N (hp + Z.to_N (R1 * 8)))
               (Z.of_N (hp + Z.to_N (R1 * 8)) + WasmClosureSetup.up8 (WasmClosureSetup.nR l h)) (Z.of_N hp) lo1 hi1 R1).
      { intros j Hj.
        assert (NI : forall ks, incl ks setup_ks -> ~ In j ks) by (intros ks I Hk; apply Hj, I, Hk).
        rewrite Ag5 by (apply NI, incl_b; reflexivity). rewrite Ag4 by (apply NI, incl_b; reflexivity).
        rewrite Ag3 by (apply NI, incl_b; reflexivity). rewrite Ag2 by (apply NI, incl_b; reflexivity).
        rewrite Ag1 by (apply NI, incl_b; reflexivity).
        cbn [fupd]. destruct (Nat.eqb_spec j kHi) as [->|_]; [exfalso; apply Hj, in_b; reflexivity |].
        destruct (Nat.eqb_spec j kLo) as [->|_]; [exfalso; apply Hj, in_b; reflexivity | reflexivity]. }
      assert (Smem : same_below hp (mem_bytes m) (mem_bytes m5)).
      { intros x Hx. rewrite Sb5 by lia. rewrite Sb4 by lia. apply Sb3, Hx. }
      assert (Rows : forall p rows, rows_at (mem_bytes m) p rows -> 0 <= p -> (Z.to_N p + 16 * N.of_nat (length rows) <= hp)%N ->
                rows_at (mem_bytes m5) p rows).
      { intros p rows Ra Hp Hb. apply (rows_at_frame _ _ _ _ Ra Hp). intros x Hx. apply Smem. lia. }
      unfold after.
      split; [lia |]. split; [lia |]. split; [lia |].
      split; [apply Rows; assumption |]. split; [apply Rows; assumption |]. split; [apply Rows; assumption |].
      split; [exact St |]. split; [exact Sd |]. split; [exact Se |].
      split; [lia |]. split; [lia |]. split; [exact BR |].
      split; [lia |].
      split; [intros i Hi; apply Inr; destruct (Ht_in i Hi); lia |].
      split; [intros i Hi; apply Inr; destruct (Hd_in i Hi); lia |].
      split; [intros i Hi; apply Inr; split; [apply Hl_ez, Hi | apply Hh_ez, Hi] |].
      split.
      { unfold WasmClosureSetup.nlo. destruct (Z.ltb_spec h l); [lia |].
        destruct (Cl ltac:(lia)) as [Il _]. apply WasmBridge.in_range_62 in Il. lia. }
      split; [lia |].
      split.
      { destruct (Nat.eq_dec (length ez) 0) as [E0 | N0].
        - left. pose proof (proj1 (length_zero_iff_nil ez) E0) as Eez. split; [exact Eez |].
          destruct (EP0 Eez) as [_ [_ ->]]. reflexivity.
        - right. assert (Nez : ez <> []) by (intros E; rewrite E in N0; contradiction).
          destruct (EP1 Nez) as [El1 [Eh1 [ER1 [Rg Rw]]]].
          assert (Ene : Nat.eqb (length ez) 0 = false) by (apply Nat.eqb_neq; exact N0).
          assert (Ll1 : l <= lo1) by (unfold l, WasmClosureSetup.lo2; rewrite Ene; lia).
          assert (Hh1 : hi1 <= h) by (unfold h, WasmClosureSetup.hi2; rewrite Ene; lia).
          assert (Lh : l <= h) by lia.
          split; [exact Nez |]. split; [exact ER1 |].
          split.
          { apply (runsf_frame ez lo1 hi1 (Z.of_N hp) (mem_bytes m4)); [apply RF4, Nez | lia |].
            intros x Hx. apply Sb5. lia. }
          rewrite (Elo' Lh), (ER Lh). split; [lia |]. split; [lia |].
          intros i Hi. rewrite El1, Eh1. split.
          + apply (WasmClosureKeys.sorted_fst ez Se 0 i). lia.
          + apply (WasmClosureKeys.sorted_fst ez Se i (length ez - 1)). lia. }
      split.
      { split; [exact Flo5 |]. split; [exact FR5 |]. split; [exact Fsa5 |]. split; [exact Fq5 |].
        split; [fget |]. split; [fget |]. split; [exact Foff5 |]. fget. }
      split; [exact Har5 |].
      split.
      { intros i Hi. rewrite (Z5 (Z.to_N (Z.of_N (hp + Z.to_N (R1 * 8)) + i))) by lia. cbn [existsb]. reflexivity. }
      split; [exact Smem | lia]. }
    destruct (Nat.eq_dec (length ez) 0) as [E0 | N0].
    - (* no edges *)
      pose proof (proj1 (length_zero_iff_nil ez) E0) as Eez.
      apply WasmClosureRuns.epass_nil; [fget; rewrite E0; reflexivity |].
      apply (Tail f3 m3 lo_s hi_s); [apply agree_refl | fget | fget | rewrite Eez; constructor | reflexivity
        | intros x _; reflexivity | intros N; contradiction | rewrite Eez; reflexivity | rewrite Eez; reflexivity].
    - (* the edges' pass *)
      assert (Nez : ez <> []) by (intros E; rewrite E in N0; contradiction).
      destruct EP as [_ EP1]. destruct (EP1 Nez) as [El1 [Eh1 [ER1 [Rg Rw]]]].
      assert (RE3 : rows_at (mem_bytes m3) ep ez).
      { apply (rows_at_frame _ _ _ _ RE Hep). intros x Hx. apply Sb3. lia. }
      assert (Z3' : forall x, (Z.to_N (Z.of_N hp) <= x < Z.to_N (Z.of_N hp) + Z.to_N ((hi1 - lo1 + 1) * 8))%N ->
                mem_bytes m3 x = x00) by (intros x Hx; apply Z3; rewrite ER1; lia).
      assert (HE3 : (Z.to_N (Z.of_N hp) + Z.to_N ((hi1 - lo1 + 1) * 8) <= mem_size m3)%N) by (rewrite <- ER1; lia).
      assert (HE32 : Z.of_N hp + (hi1 - lo1 + 1) * 8 < 2 ^ 32) by (rewrite <- ER1; lia).
      refine (WasmClosureRuns.epass_ok M P _ m3 ez ep lo1 hi1 (Z.of_N hp) Hep ltac:(lia) ltac:(lia) HE3 HE32
                RE3 IE Nez El1 Eh1 Rg Z3' F f3 lo_s hi_s _ _ _ _ R2l R2h
                ltac:(fget) ltac:(fget) ltac:(fget) Fl13 Fh13 ltac:(fget) ltac:(fget) ltac:(lia) _).
      intros f4 m4 Ag4 Flo4 Fhi4 Se Pg4 Sb4 RF4.
      apply (Tail f4 m4 (mins lo_s ez) (maxs hi_s ez)); try assumption; try reflexivity.
      + intros x Hx. apply Sb4. lia.
      + intros _. exact RF4.
  Qed.
End Setup.

Print Assumptions setup_ok.
