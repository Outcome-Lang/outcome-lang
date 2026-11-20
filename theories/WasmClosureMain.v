(** * WasmClosureMain: the key loop of [clq_body]

    After the setup, the keys one at a time ([clq_group]), keeping
    [WasmClosureKeys.KINV] and the emitted rows contiguous at the arena
    top ([key_body_ok], [keys_ok]). *)

From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Sorted Permutation.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Gir WasmSub GirWasm WasmClosure2 GirWasmLoop WasmClosureBase WasmClosureRows.
From OC Require Import WasmClosureBfs WasmClosureSearch WasmClosureGroup WasmClosureKeys ClosureSet.
From OC Require WasmMerge WasmBridge GirWasmProof WasmClosureRuns WasmClosureScan.
Import ListNotations.

Local Open Scope Z_scope.

Lemma same_below_trans : forall t m1 m2 m3, same_below t m1 m2 -> same_below t m2 m3 -> same_below t m1 m3.
Proof. intros t m1 m2 m3 A B x Hx. rewrite B, A by exact Hx. reflexivity. Qed.

Lemma same_below_le : forall t t' m1 m2, (t <= t')%N -> same_below t' m1 m2 -> same_below t m1 m2.
Proof. intros t t' m1 m2 L A x Hx. apply A. lia. Qed.

Lemma plt_nth : forall l, Sorted plt l -> forall a b, (a < b < length l)%nat -> plt (rnth l a) (rnth l b).
Proof.
  intros l S. apply Sorted_StronglySorted in S; [| exact plt_trans].
  induction S as [|x l S IH F]; intros a b H; cbn [length] in H; [lia |].
  unfold rnth in *. destruct a as [|a]; destruct b as [|b]; cbn [nth]; try lia.
  - rewrite Forall_forall in F. apply F. apply nth_In. lia.
  - apply IH. lia.
Qed.

Lemma nodes_nth : forall rows ti c p, (p < c)%nat -> (ti + c <= length rows)%nat ->
  nth p (nodes rows ti c) 0 = snd (rnth rows (ti + p)).
Proof.
  intros rows ti c p Hp Hc. unfold nodes. rewrite (nth_indep _ 0 (snd (0, 0))) by (rewrite length_map, length_firstn, length_skipn; lia).
  rewrite map_nth, nth_firstn. destruct (Nat.ltb_spec p c); [| lia]. rewrite nth_skipn. reflexivity.
Qed.

Lemma nodes_nodup : forall rows ti c k, Sorted plt rows -> (ti + c <= length rows)%nat ->
  (forall i, (ti <= i < ti + c)%nat -> fst (rnth rows i) = k) -> NoDup (nodes rows ti c).
Proof.
  intros rows ti c k S Hc Hk. apply (NoDup_nth (nodes rows ti c) 0). rewrite nodes_len by exact Hc.
  intros i j Hi Hj E. rewrite !nodes_nth in E by lia.
  destruct (Nat.lt_trichotomy i j) as [L | [-> | L]]; [| reflexivity |].
  - pose proof (plt_nth rows S (ti + i) (ti + j) ltac:(lia)) as Pl. unfold plt in Pl.
    rewrite (Hk (ti + i)%nat), (Hk (ti + j)%nat) in Pl by lia. lia.
  - pose proof (plt_nth rows S (ti + j) (ti + i) ltac:(lia)) as Pl. unfold plt in Pl.
    rewrite (Hk (ti + i)%nat), (Hk (ti + j)%nat) in Pl by lia. lia.
Qed.

Print Assumptions nodes_nodup.

(** The arena top after a block of [c] rows ([N] arithmetic kept out of
    the large contexts below, where [lia] on it ran out of memory). *)
Lemma top_add : forall A n c, 0 <= A ->
  (Z.to_N (A + 16 * Z.of_nat n) + Z.to_N (Z.of_nat c * 16))%N = Z.to_N (A + 16 * Z.of_nat (n + c)).
Proof. intros A n c H. lia. Qed.

Lemma rows_sb : forall m1 m p rows T, rows_at (mem_bytes m1) p rows -> same_below T (mem_bytes m1) (mem_bytes m) -> 0 <= p ->
  (Z.to_N p + 16 * N.of_nat (length rows) <= T)%N -> rows_at (mem_bytes m) p rows.
Proof. intros m1 m p rows T R S Hp H. apply (rows_at_frame _ _ _ _ R Hp). intros x Hx. apply S. lia. Qed.

Lemma key_facts : forall tz dz ez ti di out mlv ct cdl, Sorted plt tz -> Sorted plt dz -> KINV tz dz ez ti di out mlv ->
  (ti < length tz \/ di < length dz)%nat -> (forall i, (i < length dz)%nat -> fst (rnth dz i) < clq_max64) ->
  (ti + ct <= length tz)%nat /\ (forall i, (ti <= i < ti + ct)%nat -> fst (rnth tz i) = kmin tz dz ti di) /\
    ((ti + ct)%nat = length tz \/ fst (rnth tz (ti + ct)) <> kmin tz dz ti di) ->
  (di + cdl <= length dz)%nat /\ (forall i, (di <= i < di + cdl)%nat -> fst (rnth dz i) = kmin tz dz ti di) /\
    ((di + cdl)%nat = length dz \/ fst (rnth dz (di + cdl)) <> kmin tz dz ti di) ->
  (forall z, In (prow (kmin tz dz ti di) z) (map pz tz) <-> In z (nodes tz ti ct)) /\
  (forall y, In (prow (kmin tz dz ti di) y) (map pz dz) <-> In y (nodes dz di cdl)) /\ (0 < ct + cdl)%nat.
Proof.
  intros tz dz ez ti di out mlv ct cdl St Sd KI More Bd Ht Hd.
  split; [intros z; eapply key_T; eassumption |]. split; [intros y; eapply key_D; eassumption |].
  eapply progress; eassumption.
Qed.

Lemma kmin_range : forall tz dz ti di, (ti < length tz \/ di < length dz)%nat -> Forall rinr tz -> Forall rinr dz ->
  - 2 ^ 62 <= kmin tz dz ti di < 2 ^ 62.
Proof.
  intros tz dz ti di More IT ID. unfold kmin. cbn zeta.
  destruct (Nat.ltb_spec ti (length tz)) as [Ht0|Ht0]; destruct (Nat.ltb_spec di (length dz)) as [Hd0|Hd0]; cbn [andb].
  - pose proof (WasmClosureScan.rinr_b tz ti IT Ht0) as [A _]. pose proof (WasmClosureScan.rinr_b dz di ID Hd0) as [B _].
    destruct (_ <? _); lia.
  - pose proof (WasmClosureScan.rinr_b tz ti IT Ht0) as [A _]. lia.
  - pose proof (WasmClosureScan.rinr_b dz di ID Hd0) as [B _]. unfold clq_max64.
    destruct (Z.ltb_spec (fst (rnth dz di)) (2 ^ 63 - 1)); lia.
  - lia.
Qed.

Definition key_body (b : nat) : list instr :=
  [ILocalGet (b + 11); ILocalGet 1; IRel I32 RGeU; ILocalGet (b + 12); ILocalGet 3; IRel I32 RGeU; IBin I32 BAnd; IBrIf 1] ++
  clq_group b ++ [IBr 0].

(** After the setup: the result's start, the key loop, the fuel check, the result's two words. *)
Definition main_code (b fl : nat) : list instr :=
  [IGlobalGet 0; ILocalSet (b + 20); IConst I32 0; ILocalSet (b + 21); IConst I32 0; ILocalSet (b + 18);
   IConst I32 0; ILocalSet (b + 11); IConst I32 0; ILocalSet (b + 12);
   IBlock None [ILoop None (key_body b)];
   ILocalGet fl; ILocalGet (b + 18); IExtendU; IConst I64 2; IBin I64 BAdd; IRel I64 RLtS; IIf None [IUnreachable] [];
   ILocalGet (b + 20); ILocalGet (b + 21)].

Lemma body_split : forall b fl, clq_body b fl = clq_setup b ++ main_code b fl.
Proof. reflexivity. Qed.

Definition main_ks : list nat := [kTi; kDi; kOut; kOutn; kMaxlv; kKey; kX; kCnt; kLv; kQh; kQt; kLend; kZ; kP; kJ; kJend; kI].

Section Main.
  Variables (M : wmodule) (P : list val) (g' : list val) (m1 : mem).
  Hypothesis H0 : nth_error (wm_funcs M) 0 = Some GirWasm.alloc.
  Variables (tz dz ez : list (Z * Z)) (tp dp ep lo R sa qa ra lo1 hi1 R1 : Z).
  Hypothesis Hp0 : nth_error P 0 = Some (V32 tp).
  Hypothesis Hp1 : nth_error P 1 = Some (V32 (Z.of_nat (length tz))).
  Hypothesis Hp2 : nth_error P 2 = Some (V32 dp).
  Hypothesis Hp3 : nth_error P 3 = Some (V32 (Z.of_nat (length dz))).
  Hypothesis Htp : 0 <= tp. Hypothesis Hdp : 0 <= dp. Hypothesis Hep : 0 <= ep.
  Hypothesis Htz : tp + 16 * Z.of_nat (length tz) <= sa.
  Hypothesis Hdz : dp + 16 * Z.of_nat (length dz) <= sa.
  Hypothesis Hez : ep + 16 * Z.of_nat (length ez) <= sa.
  Hypothesis RT : rows_at (mem_bytes m1) tp tz.
  Hypothesis RD : rows_at (mem_bytes m1) dp dz.
  Hypothesis RE : rows_at (mem_bytes m1) ep ez.
  Hypothesis IT : Forall rinr tz. Hypothesis ID : Forall rinr dz. Hypothesis IE : Forall rinr ez.
  Hypothesis St : Sorted plt tz. Hypothesis Sd : Sorted plt dz.
  Hypothesis Hsa : 0 <= sa. Hypothesis Hqa : sa + R <= qa. Hypothesis HR : 0 <= R <= 2 ^ 24.
  Hypothesis Hoa : qa + 4 * (R + Z.of_nat (length dz)) < 2 ^ 32.
  Hypothesis Rt : forall i, (i < length tz)%nat -> lo <= snd (rnth tz i) < lo + R.
  Hypothesis Rd : forall i, (i < length dz)%nat -> lo <= snd (rnth dz i) < lo + R.
  Hypothesis Re : forall i, (i < length ez)%nat -> lo <= snd (rnth ez i) < lo + R.
  Hypothesis Hlo : - 2 ^ 63 <= lo < 2 ^ 63.
  Hypothesis Hra : 0 <= ra /\ ra + 8 * R1 <= sa.
  Hypothesis HRuns : (ez = [] /\ R1 = 0) \/
    (ez <> [] /\ R1 = hi1 - lo1 + 1 /\ WasmClosureRuns.RUNSF ez lo1 hi1 ra (mem_bytes m1) /\
     lo <= lo1 <= hi1 /\ hi1 < lo + R /\ (forall i, (i < length ez)%nat -> lo1 <= fst (rnth ez i) <= hi1)).
  Variable (f0 : nat -> Z).
  Hypothesis F0 : f0 kLo = wrap I64 lo /\ f0 kR = R /\ f0 kSeen = sa /\ f0 kQ = qa /\ f0 kRuns = ra /\
    f0 kR1 = R1 /\ f0 kOff = wrap I32 (lo1 - lo) /\ f0 kEp = ep.

  Let oa := qa + 4 * (R + Z.of_nat (length dz)).
  Definition top (out : list (Z * Z)) : N := Z.to_N (qa + 4 * (R + Z.of_nat (length dz)) + 16 * Z.of_nat (length out)).

  Definition KL (mu : nat) (s : state) : Prop :=
    exists f m out mlv ti di, s = mk_state (P ++ enc f) (V32 (Z.of_N (top out)) :: g') m /\ agree f0 f main_ks /\
      mu = (length tz - ti + (length dz - di))%nat /\
      f kTi = Z.of_nat ti /\ f kDi = Z.of_nat di /\ f kOut = oa /\ f kOutn = Z.of_nat (length out) /\
      f kMaxlv = Z.of_nat mlv /\ arena (V32 (Z.of_N (top out)) :: g') m (top out) /\
      same_below (Z.to_N sa) (mem_bytes m1) (mem_bytes m) /\ seen_at lo R sa (mem_bytes m) [] /\
      rows_at (mem_bytes m) oa out /\ KINV tz dz ez ti di out mlv /\ (mlv <= length dz + Z.to_nat R)%nat.

  Definition KQ (s : state) : Prop :=
    exists f m out mlv, s = mk_state (P ++ enc f) (V32 (Z.of_N (top out)) :: g') m /\ agree f0 f main_ks /\
      f kOut = oa /\ f kOutn = Z.of_nat (length out) /\ f kMaxlv = Z.of_nat mlv /\
      arena (V32 (Z.of_N (top out)) :: g') m (top out) /\
      same_below (Z.to_N sa) (mem_bytes m1) (mem_bytes m) /\ rows_at (mem_bytes m) oa out /\
      KINV tz dz ez (length tz) (length dz) out mlv /\ (mlv <= length dz + Z.to_nat R)%nat.

  Let KB : nat := (length tz + length dz + 2 * (length dz + Z.to_nat R + 1) + length ez + Z.to_nat R + 4)%nat.

  Lemma key_body_ok : forall F mu s, (KB <= F)%nat -> KL mu s ->
    wpx False M (exec F M) (key_body (length P)) s [] (lnormal KQ) (lbi KL KQ mu).
  Proof.
    intros F mu s HF [f [m [out [mlv [ti [di [-> [Ag [Emu [Fti [Fdi [Fo [Fon [Fml [Har [Sb [Se [Ro [KI Hml]]]]]]]]]]]]]]]]]]].
    pose proof F0 as [Flo [FR [Fsa [Fqa [Fra [Fr1 [Foff Fep]]]]]]].
    pose proof (WasmMerge.arena_facts _ _ _ Har) as [Hsz [H8 H32]]. unfold top in Hsz, H32.
    pose proof KI as [Hti [Hdi _]].
    unfold key_body. rewrite group_split. cbn [app].
    do 8 stp.
    - bools. assert (More : (ti < length tz \/ di < length dz)%nat) by lia.
      rewrite <- !app_assoc. cbn [app].
      assert (Ms : (mem_size m = mem_pages m * page_size)%N) by reflexivity.
      eapply (key_ok M P _ m tz dz tp dp); try eassumption; try lia.
      all: try (apply (rows_sb m1 m _ _ (Z.to_N sa)); [eassumption | exact Sb | lia | lia]).
      intros f1 Ag1 Fk1 Fc1 Flv1 Fqh1 Fqt1.
      pose proof (kmin_range tz dz ti di More IT ID) as Rk.
      set (k := kmin tz dz ti di) in *.
      assert (Kp0 : keep m1 m (mem_pages m) R sa qa (length dz) m) by (split; [exact Sb | split; [intros; reflexivity | reflexivity]]).
      eapply (tab_ok M P _ m1 m (mem_pages m) lo R sa qa (length dz) tz tp) with (k := k) (ti := ti);
        try eassumption; try lia; [repeat split; fget |].
      intros s2 [f2 [m2 [ct [-> [Ag2 [Hct [Fti2 [Fc2 [Hk2 [Hex2 [Se2 Kp2]]]]]]]]]]].
      eapply (del_ok M P _ m1 m (mem_pages m) lo R sa qa (length dz) dz dp) with (k := k) (di := di) (m00 := m2);
        try eassumption; try lia; try reflexivity; [repeat split; fget |].
      intros s3 [f3 [m3 [cdl [-> [Ag3 [Hcd [Fdi3 [Fq3 [Hk3 [Hex3 [Qa3 [Kp3 S3]]]]]]]]]]]].
      destruct (key_facts tz dz ez ti di out mlv ct cdl St Sd KI More) as [HTk [HDk Prog]];
        [intros i Hi; pose proof (WasmClosureScan.rinr_b dz i ID Hi) as [B _]; unfold clq_max64; lia
        | split; [lia | split; [exact Hk2 | exact Hex2]] | split; [lia | split; [exact Hk3 | exact Hex3]] |].
      fold k in HTk, HDk.
      assert (Se3 : seen_at lo R sa (mem_bytes m3) (nodes tz ti ct)).
      { apply (seen_frame lo R sa) with (m := mem_bytes m2); [lia | lia | exact Se2 |].
        intros x Hx. apply S3. lia. }
      assert (LT : length (nodes tz ti ct) = ct) by (apply nodes_len; lia).
      assert (LD : length (nodes dz di cdl) = cdl) by (apply nodes_len; lia).
      rewrite <- !app_assoc. cbn [app].
      eapply (search_ok M P _ m1 m (mem_pages m) ez ep lo R sa qa (length dz) (nodes tz ti ct) (nodes dz di cdl)) with
        (tz := tz) (dz := dz) (k := k) (lo1 := lo1) (hi1 := hi1) (ra := ra) (R1 := R1);
        try eassumption; try lia; try (repeat split; fget; fail).
      all: try (intros z Hz; apply nodes_in in Hz as [j [Hj [Hl <-]]]; first [apply Rt | apply Rd]; exact Hl).
      all: try (apply (nodes_nodup tz ti ct k St); [lia | exact Hk2]).
      all: try (fget; rewrite ?LT, ?LD; lia).
      intros f4 m4 W lv Ag4 Fc4 Flv4 Hlv Se4 Kp4 Wf4 HW DW.
      assert (LW : (length (nodes tz ti ct) + length W <= Z.to_nat R)%nat).
      { destruct Wf4 as [N4 R4]. assert (L : Z.of_nat (length (nodes tz ti ct ++ W)) <= R).
        { apply (nodup_range_len lo); [lia | exact N4 |]. intros x Hx. apply in_app_or in Hx as [Hx|Hx].
          - apply nodes_in in Hx as [j [Hj [Hl <-]]]. apply Rt, Hl.
          - apply R4, Hx. }
        rewrite length_app in L. lia. }
      rewrite LT in LW, Fc4.
      do 3 stp.
      match goal with |- wpx ?o ?MM ?run (IIf None _ _ :: ?REST) (mk_state (P ++ enc ?fa) ?gg ?mm) (_ :: ?st0) ?QQ ?BB =>
        assert (Post : forall f5, agree fa f5 [kMaxlv] -> f5 kMaxlv = Z.of_nat (Nat.max mlv lv) ->
          wpx o MM run REST (mk_state (P ++ enc f5) gg mm) st0 QQ BB) end.
      { intros f5 Ag5 Fml5.
        set (L := nodes tz ti ct ++ W).
        assert (RL : forall z, In z L -> lo <= z < lo + R).
        { intros z Hz. apply in_app_or in Hz as [Hz|Hz]; [apply nodes_in in Hz as [j [Hj [Hl <-]]]; apply Rt, Hl | apply (proj2 Wf4), Hz]. }
        assert (NL : NoDup L) by exact (proj1 Wf4).
        assert (LL : length L = (ct + length W)%nat) by (unfold L; rewrite length_app, LT; reflexivity).
        pose proof Kp4 as [Sb4 [K4 Pg4]].
        assert (Har4 : arena (V32 (Z.of_N (top out)) :: g') m4 (top out)) by (apply (WasmMerge.arena_pages _ m); [exact Har | exact Pg4]).
        unfold emit_pre. cbn [app]. do 3 stp.
        apply wpx_alloc; [exact H0 | lia | exact Har4 | lia |].
        intros m5 Har5 Sb5. pose proof (WasmMerge.arena_facts _ _ _ Har5) as [Hsz5 [_ H325]]. unfold top in Hsz5, H325.
        do 7 stp.
        assert (Ro5 : rows_at (mem_bytes m5) oa out).
        { apply (rows_at_frame (mem_bytes m)); [exact Ro | lia |]. intros x Hx. rewrite Sb5 by (unfold top; lia).
          apply K4. lia. }
        assert (Se5 : seen_at lo R sa (mem_bytes m5) L).
        { apply (seen_frame lo R sa) with (m := mem_bytes m4); [lia | lia | exact Se4 |]. intros x Hx. apply Sb5. unfold top; lia. }
        (* the emit loop: the key's rows after [out], at the top *)
        assert (Eoa : oa = qa + 4 * (R + Z.of_nat (length dz))) by reflexivity.
        assert (HtL : oa + 16 * Z.of_nat (length out + length L) < 2 ^ 32) by (rewrite Eoa, LL; lia).
        assert (HmL : (Z.to_N (oa + 16 * Z.of_nat (length out + length L)) <= mem_size m5)%N) by (rewrite Eoa, LL; lia).
        pose proof (blk_all lo R oa k L (length out) RL NL HtL) as BA.
        set (bl := blk lo k L (Z.to_nat R)) in *.
        assert (Lo' : length (out ++ bl) = (length out + length L)%nat) by (rewrite length_app, BA; reflexivity).
        assert (Et5 : (top out + Z.to_N (Z.of_nat (ct + length W) * 16))%N = top (out ++ bl))
          by (unfold top; rewrite Lo', LL; apply top_add; lia).
        rewrite Et5 in Har5 |- *.
        match goal with |- wpx _ _ _ _ (mk_state (P ++ enc ?fe) ?gg _) _ _ _ =>
          assert (Fb : fe kSeen = sa /\ fe kLo = wrap I64 lo /\ fe kKey = wrap I64 k /\ fe kR = R /\
                       fe kP = oa + 16 * Z.of_nat (length out))
            by (repeat split; fget; rewrite Eoa; unfold top; lia);
          assert (Fi : fe kI = 0) by fget;
          refine (emit_loop_ok M P gg lo R sa oa k L (length out) fe ltac:(lia) ltac:(lia) ltac:(lia) RL ltac:(lia) HtL Fb
                    m5 F m5 out _ [] _ _ ltac:(lia) Fi Ro5 eq_refl Se5 (fun x _ => eq_refl) HmL eq_refl _)
        end.
        intros s6 [f6 [m6 [-> [Ag6 [Ro6 [Se6 [Sb6 Pg6]]]]]]].
        assert (Bd : forall i, (i < length dz)%nat -> fst (rnth dz i) < clq_max64)
          by (intros i Hi; pose proof (WasmClosureScan.rinr_b dz i ID Hi) as [B _]; unfold clq_max64; lia).
        assert (Ib : forall a b, In (a, b) bl <-> a = k /\ In b (nodes tz ti ct ++ W)).
        { intros a b. unfold bl. rewrite (blk_in lo oa k L (length out) HtL). fold L. split.
          - intros [-> [_ Hb]]. split; [reflexivity | exact Hb].
          - intros [-> Hb]. split; [reflexivity |]. split; [pose proof (RL b Hb); lia | exact Hb]. }
        assert (Sbl : StronglySorted plt bl)
          by (apply Sorted_StronglySorted; [exact plt_trans | apply (blk_sorted lo oa k L (length out) HtL)]).
        pose proof (key_step tz dz ez St Sd ti di out mlv KI More Bd ct cdl (conj Hct (conj Hk2 Hex2))
                      (conj Hcd (conj Hk3 Hex3)) W lv bl HW DW Sbl Ib) as KI'.
        stp. cbn [lbi].
        exists (length tz - (ti + ct) + (length dz - (di + cdl)))%nat. split; [lia |].
        exists f6, m6, (out ++ bl), (Nat.max mlv lv), (ti + ct)%nat, (di + cdl)%nat.
        split; [reflexivity |].
        split; [unfold main_ks, emit_ks, outer_ks, del_ks, tab_ks, key_ks in *; agr |].
        unfold main_ks, emit_ks, outer_ks, del_ks, tab_ks, key_ks in *.
        split; [reflexivity |].
        split; [fget |]. split; [fget |]. split; [fget |].
        split; [fget; rewrite Lo', LL; lia |]. split; [fget |].
        split; [apply (WasmMerge.arena_pages _ m5); [exact Har5 | exact Pg6] |].
        split.
        { apply (same_below_trans _ _ (mem_bytes m5)); [| exact Sb6].
          apply (same_below_trans _ _ (mem_bytes m4)); [exact Sb4 |].
          apply (same_below_le _ (top out)); [unfold top; lia | exact Sb5]. }
        split; [exact Se6 |]. split; [exact Ro6 |]. split; [exact KI' |]. lia. }
      stp.
      + bools. do 3 stp. apply Post; [agr | fget].
      + bools. stp. apply Post; [agr | fget].
    - (* no key left: the loop ends *)
      bools. cbn [lbi].
      assert (Et : ti = length tz) by lia. assert (Ed : di = length dz) by lia. subst ti di.
      exists f, m, out, mlv. split; [reflexivity |]. split; [exact Ag |]. split; [exact Fo |]. split; [exact Fon |].
      split; [exact Fml |]. split; [exact Har |]. split; [exact Sb |]. split; [exact Ro |]. split; [exact KI | exact Hml].
  Qed.

  Lemma keys_ok : forall F mu s rest st Q B, (KB + mu <= F)%nat -> KL mu s ->
    (forall s', KQ s' -> wpx False M (exec F M) rest s' st Q B) ->
    wpx False M (exec F M) (IBlock None [ILoop None (key_body (length P))] :: rest) s st Q B.
  Proof.
    intros F mu s rest st Q B HF HL K.
    apply (wpx_loop_total_idx M (key_body (length P)) KL KQ KB F mu s st rest Q B); [| exact HL | exact HF | exact K].
    intros F' m' s' HK HI. apply key_body_ok; assumption.
  Qed.

  (** After the setup: the key loop, the fuel check, the result's two words. *)
  Definition MQ (fn : Z) (s : state) (st : list val) : Prop :=
    exists out mlv, st = [V32 (Z.of_nat (length out)); V32 oa] /\ s_globals s = V32 (Z.of_N (top out)) :: g' /\
      arena (s_globals s) (s_mem s) (top out) /\ same_below (Z.to_N sa) (mem_bytes m1) (mem_bytes (s_mem s)) /\
      rows_at (mem_bytes (s_mem s)) oa out /\ KINV tz dz ez (length tz) (length dz) out mlv /\ Z.of_nat mlv + 2 <= fn.

  Lemma main_ok : forall F fl fn, (KB + (length tz + length dz) <= F)%nat ->
    nth_error P fl = Some (V64 (wrap I64 fn)) -> - 2 ^ 63 <= fn < 2 ^ 63 ->
    arena (V32 (Z.of_N (top [])) :: g') m1 (top []) -> seen_at lo R sa (mem_bytes m1) [] ->
    wpx False M (exec F M) (main_code (length P) fl) (mk_state (P ++ enc f0) (V32 (Z.of_N (top [])) :: g') m1) []
      (MQ fn) (fun _ _ _ => False).
  Proof.
    intros F fl fn HF Hfl Hfn Har Se0.
    pose proof F0 as [Flo [FR [Fsa [Fqa [Fra [Fr1 [Foff Fep]]]]]]].
    assert (Eoa : oa = qa + 4 * (R + Z.of_nat (length dz))) by reflexivity.
    pose proof (WasmMerge.arena_facts _ _ _ Har) as [Hsz [H8 H32]].
    unfold main_code. do 10 stp.
    apply (keys_ok F (length tz - 0 + (length dz - 0))); [lia | |].
    - eexists _, m1, [], 0%nat, 0%nat, 0%nat. split; [reflexivity |].
      split; [unfold main_ks; agr |]. split; [reflexivity |].
      split; [fget |]. split; [fget |]. split; [fget; rewrite Eoa; unfold top; cbn [length Z.of_nat]; lia |].
      split; [fget |]. split; [fget |].
      split; [exact Har |]. split; [intros x _; reflexivity |]. split; [exact Se0 |].
      split; [intros i Hi; cbn in Hi; lia |]. split; [apply kinv_init | lia].
    - intros s' [f [m [out [mlv [-> [Ag [Fo [Fon [Fml [Har' [Sb [Ro [KI Hml]]]]]]]]]]]]].
      pose proof (WasmMerge.arena_facts _ _ _ Har') as [_ [_ H32']]. unfold top in H32'.
      do 6 stp. stp.
      + stp.
      + bools. stp. do 2 stp. apply wpx_nil.
        exists out, mlv. split; [reflexivity |]. split; [reflexivity |]. split; [exact Har' |].
        split; [exact Sb |]. split; [exact Ro |]. split; [exact KI | lia].
  Qed.
End Main.

Print Assumptions key_body_ok.
Print Assumptions main_ok.

