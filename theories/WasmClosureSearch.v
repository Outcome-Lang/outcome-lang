(** * WasmClosureSearch: the queue loop and the level loop of [clq_bfs]

    A level processes the queue positions from [qh] to [lend] (the queue
    length when the level started): each node's run of edges, by
    [WasmClosureBfs.edge_ok]. The marked nodes [W] are reached
    ([ClosureSet.creach]) by at most [lv + 1] edges when marked in level
    [lv]; when the queue is exhausted every queued node's successors are
    seen, so every reached node is marked ([search_ok]). *)

From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Sorted Permutation.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Gir WasmSub GirWasm WasmClosure2 GirWasmLoop WasmClosureBase WasmClosureRows WasmClosureBfs ClosureSet.
From OC Require WasmMerge WasmBridge GirWasmProof WasmClosureRuns.
Import ListNotations.

Local Open Scope Z_scope.

Lemma in_pz : forall rows y z, In (prow y z) (map pz rows) <-> In (y, z) rows.
Proof.
  intros rows y z. rewrite in_map_iff. split.
  - intros [[a b] [E H]]. unfold pz, prow in E. cbn in E. injection E as -> ->. exact H.
  - intros H. exists (y, z). split; [reflexivity | exact H].
Qed.

Lemma in_rnth : forall (l : list (Z * Z)) r, In r l -> exists i, (i < length l)%nat /\ rnth l i = r.
Proof. intros l r H. apply In_nth with (d := (0, 0)) in H as [i [Hi E]]. exists i. auto. Qed.

Lemma run_test : forall y lo lo1 R1, - 2 ^ 24 < y - lo1 < 2 ^ 24 -> 0 <= R1 <= 2 ^ 24 ->
  (wrap I32 (y - lo - (lo1 - lo)) <? R1) = (lo1 <=? y) && (y - lo1 <? R1).
Proof.
  intros y lo lo1 R1 H HR. replace (y - lo - (lo1 - lo)) with (y - lo1) by ring.
  destruct (Z_lt_le_dec (y - lo1) 0).
  - unfold wrap, modulus, width. rewrite <- (Z_mod_plus_full (y - lo1) 1). rewrite Z.mod_small by lia.
    destruct (Z.leb_spec lo1 y); [lia |]. cbn [andb]. apply Z.ltb_ge. lia.
  - rewrite w32 by lia. destruct (Z.leb_spec lo1 y); [reflexivity | lia].
Qed.

Lemma nth_app_l : forall (l l' : list Z) p, (p < length l)%nat -> nth p (l ++ l') 0 = nth p l 0.
Proof. intros. apply app_nth1. exact H. Qed.

(** [edge_body] when there is no run: the loop leaves at once. *)
Lemma edge_skip : forall M F P g f m rest st Q B, f kJ = f kJend -> 0 <= f kJ < 2 ^ 32 ->
  wpx False M (exec F M) rest (mk_state (P ++ enc f) g m) st Q B ->
  wpx False M (exec F M) (IBlock None [ILoop None (edge_body (length P))] :: rest) (mk_state (P ++ enc f) g m) st Q B.
Proof.
  intros M F P g f m rest st Q B E Hj K.
  eapply (wpx_loop_total_count M _ (fun _ s => s = mk_state (P ++ enc f) g m) (fun s => s = mk_state (P ++ enc f) g m)
            0 0 F 0); [| reflexivity | lia | intros s' ->; exact K].
  intros F' j' s' _ ->. unfold edge_body. cbn [app]. do 4 stp; bools; [lia |]. cbn [lbc]. reflexivity.
Qed.

Section Search.
  Variables (M : wmodule) (P : list val) (g : list val) (m1 mb : mem) (pg : N).
  Variables (ez : list (Z * Z)) (ep lo R sa qa : Z) (dc : nat) (T D : list Z).
  Hypothesis Hep : 0 <= ep.
  Hypothesis Hez : ep + 16 * Z.of_nat (length ez) <= sa.
  Hypothesis RA : rows_at (mem_bytes m1) ep ez.
  Hypothesis Hsa : 0 <= sa.
  Hypothesis Hqa : sa + R <= qa.
  Hypothesis HR : 0 <= R <= 2 ^ 24.
  Hypothesis Hqe : qa + 4 * (R + Z.of_nat dc) < 2 ^ 32.
  Hypothesis Hsz : (Z.to_N (qa + 4 * (R + Z.of_nat dc)) <= pg * page_size)%N.
  Hypothesis Rez : forall i, (i < length ez)%nat -> lo <= snd (rnth ez i) < lo + R.
  Hypothesis RT : forall z, In z T -> lo <= z < lo + R.
  Hypothesis HD : (length D <= dc)%nat.
  Hypothesis Hlo : - 2 ^ 63 <= lo < 2 ^ 63.
  Variables (tz dz : list (Z * Z)) (k lo1 hi1 ra R1 : Z).
  Hypothesis RD : forall z, In z D -> lo <= z < lo + R.
  Hypothesis HTk : forall z, In (prow k z) (map pz tz) <-> In z T.
  Hypothesis HDk : forall y, In (prow k y) (map pz dz) <-> In y D.
  Hypothesis Hra : 0 <= ra /\ ra + 8 * R1 <= sa.
  Hypothesis HRuns : (ez = [] /\ R1 = 0) \/
    (ez <> [] /\ R1 = hi1 - lo1 + 1 /\ WasmClosureRuns.RUNSF ez lo1 hi1 ra (mem_bytes m1) /\
     lo <= lo1 <= hi1 /\ hi1 < lo + R /\ (forall i, (i < length ez)%nat -> lo1 <= fst (rnth ez i) <= hi1)).

  Let cr (z : Z) : Prop := creach (map pz ez) (map pz tz) (map pz dz) k z.
  Let cd (d : nat) (z : Z) : Prop := cdepth (map pz ez) (map pz tz) (map pz dz) k d z.

  (** Every queue position below [q] has its successors seen. *)
  Definition expd (W : list Z) (q : nat) : Prop :=
    forall p, (p < q)%nat -> forall z, In (nth p (D ++ W) 0, z) ez -> In z (T ++ W).

  Definition inner_ks : list nat := [kQh; kZ; kP; kJ; kJend; kCnt; kQt].

  Lemma expd_mono : forall W W' q, expd W q -> (q <= length (D ++ W))%nat -> expd (W ++ W') q.
  Proof.
    intros W W' q E Hq p Hp z Hz. rewrite app_assoc in Hz. rewrite nth_app_l in Hz by lia.
    rewrite app_assoc. apply in_or_app. left. apply (E p Hp z Hz).
  Qed.

  Lemma expd_step : forall W W' q, expd W q -> (q < length (D ++ W))%nat ->
    (forall z, In (nth q (D ++ W) 0, z) ez -> In z (T ++ W ++ W')) -> expd (W ++ W') (S q).
  Proof.
    intros W W' q E Hq H p Hp z Hz. destruct (Nat.eq_dec p q) as [->|Np].
    - rewrite app_assoc, nth_app_l in Hz by lia. apply H, Hz.
    - apply (expd_mono W W' q E ltac:(lia) p ltac:(lia) z Hz).
  Qed.

  Lemma nodup_app_disj : forall (l1 l2 : list Z) x, NoDup (l1 ++ l2) -> In x l1 -> In x l2 -> False.
  Proof.
    induction l1 as [|a l1 IH]; intros l2 x N H1 H2; [destruct H1 |]. inversion N as [|? ? Na N']; subst.
    destruct H1 as [-> | H1]; [apply Na, in_or_app; right; exact H2 | exact (IH l2 x N' H1 H2)].
  Qed.

  Section Level.
  Variables (fb : nat -> Z) (qh0 lend : nat) (W0 : list Z) (lv : nat).
  Hypothesis Fb : fb kLo = wrap I64 lo /\ fb kSeen = sa /\ fb kQ = qa /\ fb kRuns = ra /\ fb kR1 = R1 /\
    fb kOff = wrap I32 (lo1 - lo) /\ fb kEp = ep /\ fb kLend = Z.of_nat lend.
  Hypothesis Hlend : lend = (length D + length W0)%nat.
  Hypothesis Hqh0 : (qh0 <= lend)%nat.
  Hypothesis DW0 : forall z, In z W0 -> cr z /\ exists d, (d <= lv)%nat /\ cd d z.

  Definition INI (c : nat) (s : state) : Prop :=
    exists f m Wn, s = mk_state (P ++ enc f) g m /\ agree fb f inner_ks /\
      (qh0 + c <= lend)%nat /\ f kQh = Z.of_nat (qh0 + c) /\
      f kCnt = Z.of_nat (length T + length (W0 ++ Wn)) /\ f kQt = Z.of_nat (length D + length (W0 ++ Wn)) /\
      seen_at lo R sa (mem_bytes m) (T ++ W0 ++ Wn) /\ q_at qa (mem_bytes m) (map (fun z => z - lo) (D ++ W0 ++ Wn)) /\
      keep m1 mb pg R sa qa dc m /\ wfs lo R T (W0 ++ Wn) /\ expd (W0 ++ Wn) (qh0 + c) /\
      (forall z, In z Wn -> cr z /\ exists d, (d <= S lv)%nat /\ cd d z).

  Definition INQ (s : state) : Prop :=
    exists f m Wn, s = mk_state (P ++ enc f) g m /\ agree fb f inner_ks /\ f kQh = Z.of_nat lend /\
      f kCnt = Z.of_nat (length T + length (W0 ++ Wn)) /\ f kQt = Z.of_nat (length D + length (W0 ++ Wn)) /\
      seen_at lo R sa (mem_bytes m) (T ++ W0 ++ Wn) /\ q_at qa (mem_bytes m) (map (fun z => z - lo) (D ++ W0 ++ Wn)) /\
      keep m1 mb pg R sa qa dc m /\ wfs lo R T (W0 ++ Wn) /\ expd (W0 ++ Wn) lend /\
      (forall z, In z Wn -> cr z /\ exists d, (d <= S lv)%nat /\ cd d z).

  Lemma pos_in : forall Wn p, (p < length D + length W0)%nat ->
    In (nth p (D ++ W0 ++ Wn) 0) D \/ In (nth p (D ++ W0 ++ Wn) 0) W0.
  Proof.
    intros Wn p Hp. destruct (Nat.lt_ge_cases p (length D)) as [L|L].
    - left. rewrite nth_app_l by exact L. apply nth_In, L.
    - right. rewrite app_nth2 by exact L. rewrite nth_app_l by lia. apply nth_In. lia.
  Qed.

  Lemma new_depth : forall y z, (In y D \/ In y W0) -> In (y, z) ez -> ~ In z T ->
    cr z /\ exists d, (d <= S lv)%nat /\ cd d z.
  Proof.
    intros y z Hy He Nt. assert (Nt' : ~ In (prow k z) (map pz tz)) by (rewrite HTk; exact Nt).
    apply in_pz in He. unfold cr, cd. destruct Hy as [Hy | Hy].
    - apply HDk in Hy. split; [exact (cr_del _ _ _ _ y z Hy He Nt') |].
      exists 1%nat. split; [lia | exact (cd_del _ _ _ _ y z Hy He Nt')].
    - destruct (DW0 y Hy) as [Cy [d [Hd Dy]]]. split; [exact (cr_next _ _ _ _ y z Cy He Nt') |].
      exists (S d). split; [lia | exact (cd_next _ _ _ _ d y z Dy He Nt')].
  Qed.


  Lemma inner_body_ok : forall F c s, (Z.to_nat (Z.of_nat (length ez)) <= F)%nat -> INI c s ->
    wpx False M (exec F M) (inner_body (length P)) s [] (lnormal INQ) (lbc INI INQ (lend - qh0) c).
  Proof.
    intros F c s HF [f [m [Wn [-> [Ag [Hc [Fqh [Fc [Fq [Se [Qa [Kp [Wf [Ex Dn]]]]]]]]]]]]]].
    destruct Fb as [Flo [Fsa [Fqa [Fra [Fr1 [Foff [Fep Fle]]]]]]].
    pose proof (keep_size m1 mb pg R sa qa dc Hsz m Kp) as Hm.
    assert (LW : Z.of_nat (length (T ++ W0 ++ Wn)) <= R).
    { apply (nodup_range_len lo); [lia | exact (proj1 Wf) |]. intros x Hx.
      apply in_app_or in Hx as [Hx|Hx]; [apply RT, Hx | apply (proj2 Wf), Hx]. }
    rewrite !length_app in LW.
    unfold inner_body. cbn [app].
    do 4 stp.
    - bools. set (p := (qh0 + c)%nat) in *. assert (Ep : p = (qh0 + c)%nat) by reflexivity. clearbody p.
      assert (Hp : (p < length (D ++ W0 ++ Wn))%nat) by (rewrite !length_app; lia).
      set (y := nth p (D ++ W0 ++ Wn) 0).
      assert (Hy : lo <= y < lo + R).
      { assert (I : In y (D ++ W0 ++ Wn)) by (apply nth_In; exact Hp).
        apply in_app_or in I as [I | I]; [apply RD, I | apply (proj2 Wf), I]. }
      assert (A0 : ld (mem_bytes m) (Z.to_N (qa + Z.of_nat p * 4) + 0) 4 = y - lo).
      { rewrite (Qa p) by (rewrite length_map; exact Hp). unfold y.
        rewrite <- (map_nth (fun z => z - lo) (D ++ W0 ++ Wn) 0 p). apply nth_indep. rewrite length_map. exact Hp. }
      do 11 stp.
      match goal with |- wpx ?o ?MM ?run (IIf None _ _ :: ?rest) (mk_state (P ++ enc ?f1) ?gg ?mm) (_ :: ?st) ?PP ?BB =>
        assert (Post : forall f', agree f1 f' [kP; kJ; kJend] ->
          ((exists bg en, f' kJ = bg * 16 + ep /\ f' kJend = en * 16 + ep /\ 0 <= bg <= en /\ en <= Z.of_nat (length ez) /\
             forall i, (i < length ez)%nat -> (fst (rnth ez i) = y <-> bg <= Z.of_nat i < en)) \/
           (f' kJ = 0 /\ f' kJend = 0 /\ forall i, (i < length ez)%nat -> fst (rnth ez i) <> y)) ->
          wpx o MM run rest (mk_state (P ++ enc f') gg mm) st PP BB) end.
      { intros f' Ag' Run. do 4 stp.
        assert (Next : forall f2 m2 W', agree (fupd f' kQh (Z.of_nat p + 1)) f2 edge_ks ->
          f2 kCnt = Z.of_nat (length T + length ((W0 ++ Wn) ++ W')) ->
          f2 kQt = Z.of_nat (length D + length ((W0 ++ Wn) ++ W')) ->
          seen_at lo R sa (mem_bytes m2) (T ++ (W0 ++ Wn) ++ W') ->
          q_at qa (mem_bytes m2) (map (fun z => z - lo) (D ++ (W0 ++ Wn) ++ W')) ->
          keep m1 mb pg R sa qa dc m2 -> wfs lo R T ((W0 ++ Wn) ++ W') ->
          (forall z, In z W' -> In (y, z) ez) ->
          (forall z, In (y, z) ez -> In z (T ++ (W0 ++ Wn) ++ W')) ->
          wpx False M (exec F M) [IBr 0] (mk_state (P ++ enc f2) g m2) [] (lnormal INQ) (lbc INI INQ (lend - qh0) c)).
        { intros f2 m2 W' Ag2 Fc2 Fq2 Se2 Qa2 Kp2 Wf2 Hn2 Hd2. rewrite <- !app_assoc in Fc2, Fq2, Se2, Qa2, Wf2, Hd2.
          stp. cbn [lbc]. split; [lia |].
          exists f2, m2, (Wn ++ W'). split; [reflexivity |].
          split; [unfold inner_ks; agr |]. split; [lia |]. split; [fget |].
          split; [exact Fc2 |]. split; [exact Fq2 |]. split; [exact Se2 |]. split; [exact Qa2 |].
          split; [exact Kp2 |]. split; [exact Wf2 |]. split.
          - replace (W0 ++ Wn ++ W') with ((W0 ++ Wn) ++ W') by (rewrite app_assoc; reflexivity).
            replace (qh0 + S c)%nat with (S p) by lia.
            apply expd_step; [exact Ex | rewrite !length_app; lia |]. rewrite <- app_assoc. exact Hd2.
          - intros z Hz. apply in_app_or in Hz as [Hz | Hz]; [apply Dn, Hz |].
            apply (new_depth y); [apply pos_in; lia | apply Hn2, Hz |].
            intros Hin. destruct Wf2 as [N2 _]. apply (nodup_app_disj T _ z N2 Hin).
            apply in_or_app. right. apply in_or_app. right. exact Hz. }
        destruct Run as [[bg [en [Fj [Fje [Hbg [Hen Iff]]]]]] | [Fj [Fje Nn]]].
        - eapply (edge_ok M P g m1 mb pg ez ep lo R sa qa dc T D Hep Hez RA Hsa Hqa HR Hqe Hsz Rez RT HD Hlo bg en (W0 ++ Wn));
            [exact Hbg | exact Hen | fget | fget | fget | fget | fget | fget | fget | exact Se | exact Qa | exact Kp | exact Wf
            | lia |].
          intros s' [f2 [m2 [W' [-> [Ag2 [Fc2 [Fq2 [Se2 [Qa2 [Kp2 [Wf2 [Hn2 Hd2]]]]]]]]]]]].
          apply (Next f2 m2 W'); try assumption.
          + intros z Hz. destruct (Hn2 z Hz) as [i [Hi ->]].
            assert (Hi' : (Z.to_nat i < length ez)%nat) by lia.
            pose proof (proj2 (Iff (Z.to_nat i) Hi') ltac:(lia)) as Ey.
            pose proof (nth_In ez (0, 0) Hi') as Hin. fold (rnth ez (Z.to_nat i)) in Hin.
            destruct (rnth ez (Z.to_nat i)) as [a b] eqn:Er. cbn [fst snd] in *. subst a. exact Hin.
          + intros z Hz. apply in_rnth in Hz as [i [Hi E]].
            assert (Fi : fst (rnth ez i) = y) by (rewrite E; reflexivity).
            pose proof (proj1 (Iff i Hi) Fi) as Bi.
            replace z with (snd (rnth ez (Z.to_nat (Z.of_nat i)))) by (rewrite Nat2Z.id, E; reflexivity).
            apply Hd2. lia.
        - apply edge_skip; [fget | fget |].
          apply (Next _ m []); rewrite ?app_nil_r; try assumption; try (apply agree_refl); try (fget; fail).
          + intros z [].
          + intros z Hz. exfalso. apply in_rnth in Hz as [i [Hi E]]. apply (Nn i Hi). rewrite E. reflexivity. }
      destruct HRuns as [[Ee ER1] | [Ne [ER1 [RF [Hl1 [Hh1 Hfst]]]]]].
      + (* no edges at all *)
        replace (wrap I32 (y - lo - (lo1 - lo)) <? R1) with false
          by (symmetry; apply Z.ltb_ge; pose proof (w32_range (y - lo - (lo1 - lo))); lia).
        stp; [exfalso; match goal with H : wrap I32 0 <> 0 |- _ => apply H; reflexivity end |]. do 5 stp. apply Post; [agr |]. right. split; [fget |]. split; [fget |].
        intros i Hi. rewrite Ee in Hi. cbn in Hi. lia.
      + rewrite run_test by lia. stp.
        * (* inside the edges' range *)
          bools.
          assert (Wz : wrap I32 (y - lo - (lo1 - lo)) = y - lo1) by (rewrite w32; [ring | lia]).
          destruct (RF y ltac:(lia)) as [[Bg0 Bge] [Ben Iff]].
          set (bg := WasmClosureRuns.rent lo1 ra (mem_bytes m1) y 0) in *.
          set (en := WasmClosureRuns.rent lo1 ra (mem_bytes m1) y 4) in *.
          assert (L0 : ld (mem_bytes m) (Z.to_N (ra + (y - lo1) * 8) + 0) 4 = bg).
          { unfold bg, WasmClosureRuns.rent. apply GirWasmProof.ld_ext. intros x Hx. apply (proj1 Kp). lia. }
          assert (L4 : ld (mem_bytes m) (Z.to_N (ra + (y - lo1) * 8) + 4) 4 = en).
          { unfold en, WasmClosureRuns.rent. apply GirWasmProof.ld_ext. intros x Hx. apply (proj1 Kp). lia. }
          clearbody bg en.
          do 21 stp. apply Post; [agr |]. left. exists bg, en.
          split; [fget |]. split; [fget |]. split; [lia |]. split; [lia |]. exact Iff.
        * bools. do 5 stp. apply Post; [agr |]. right. split; [fget |]. split; [fget |].
          intros i Hi Ei. pose proof (Hfst i Hi). destruct H0 as [H0 | H0]; bools; lia.
    - bools. cbn [lbc]. exists f, m, Wn. split; [reflexivity |]. split; [exact Ag |].
      assert (E : (qh0 + c)%nat = lend) by lia. rewrite E in Fqh, Ex. auto 10.
  Qed.

  Lemma inner_ok : forall F m rest st Q B, (lend - qh0 + Z.to_nat (Z.of_nat (length ez)) <= F)%nat ->
    fb kQh = Z.of_nat qh0 -> fb kCnt = Z.of_nat (length T + length W0) -> fb kQt = Z.of_nat (length D + length W0) ->
    seen_at lo R sa (mem_bytes m) (T ++ W0) -> q_at qa (mem_bytes m) (map (fun z => z - lo) (D ++ W0)) ->
    keep m1 mb pg R sa qa dc m -> wfs lo R T W0 -> expd W0 qh0 ->
    (forall s', INQ s' -> wpx False M (exec F M) rest s' st Q B) ->
    wpx False M (exec F M) (IBlock None [ILoop None (inner_body (length P))] :: rest) (mk_state (P ++ enc fb) g m) st Q B.
  Proof.
    intros F m rest st Q B HF Fqh Fc Fq Se Qa Kp Wf Ex K.
    eapply (wpx_loop_total_count M _ INI INQ (Z.to_nat (Z.of_nat (length ez))) (lend - qh0) F 0); [| | lia | exact K].
    - intros F' j' s' HK HI. apply inner_body_ok; assumption.
    - exists fb, m, []. rewrite !app_nil_r. split; [reflexivity |]. split; [intros ? ?; reflexivity |].
      split; [lia |]. split; [rewrite Nat.add_0_r; exact Fqh |]. split; [exact Fc |]. split; [exact Fq |].
      split; [exact Se |]. split; [exact Qa |]. split; [exact Kp |]. split; [exact Wf |].
      split; [rewrite Nat.add_0_r; exact Ex |]. intros z [].
  Qed.
  End Level.

  Definition outer_ks : list nat := [kQh; kLend; kLv; kZ; kP; kJ; kJend; kCnt; kQt].

  Variables (fo : nat -> Z).
  Hypothesis Fo : fo kLo = wrap I64 lo /\ fo kSeen = sa /\ fo kQ = qa /\ fo kRuns = ra /\ fo kR1 = R1 /\
    fo kOff = wrap I32 (lo1 - lo) /\ fo kEp = ep.

  Let QB : nat := (dc + Z.to_nat R + 1)%nat.

  Definition OI (mu : nat) (s : state) : Prop :=
    exists f m W lv qh, s = mk_state (P ++ enc f) g m /\ agree fo f outer_ks /\ mu = (QB - qh)%nat /\
      (qh <= length D + length W)%nat /\ f kQh = Z.of_nat qh /\ f kQt = Z.of_nat (length D + length W) /\
      f kCnt = Z.of_nat (length T + length W) /\ f kLv = Z.of_nat lv /\ (lv <= qh)%nat /\
      seen_at lo R sa (mem_bytes m) (T ++ W) /\ q_at qa (mem_bytes m) (map (fun z => z - lo) (D ++ W)) /\
      keep m1 mb pg R sa qa dc m /\ wfs lo R T W /\ expd W qh /\
      (forall z, In z W -> cr z /\ exists d, (d <= lv)%nat /\ cd d z).

  Definition OQ (s : state) : Prop :=
    exists f m W lv, s = mk_state (P ++ enc f) g m /\ agree fo f outer_ks /\
      f kCnt = Z.of_nat (length T + length W) /\ f kLv = Z.of_nat lv /\ (lv <= length D + length W)%nat /\
      seen_at lo R sa (mem_bytes m) (T ++ W) /\ keep m1 mb pg R sa qa dc m /\ wfs lo R T W /\
      expd W (length D + length W) /\ (forall z, In z W -> cr z /\ exists d, (d <= lv)%nat /\ cd d z).

  Lemma lenW : forall W, wfs lo R T W -> (length T + length W <= Z.to_nat R)%nat.
  Proof.
    intros W [N Rw]. assert (L : Z.of_nat (length (T ++ W)) <= R).
    { apply (nodup_range_len lo); [lia | exact N |]. intros x Hx. apply in_app_or in Hx as [Hx|Hx]; [apply RT, Hx | apply Rw, Hx]. }
    rewrite length_app in L. lia.
  Qed.

  Lemma outer_body_ok : forall F mu s, (QB + Z.to_nat (Z.of_nat (length ez)) <= F)%nat -> OI mu s ->
    wpx False M (exec F M) (outer_body (length P)) s [] (lnormal OQ) (lbi OI OQ mu).
  Proof.
    intros F mu s HF [f [m [W [lv [qh [-> [Ag [Emu [Hq [Fqh [Fq [Fc [Flv [Hlv [Se [Qa [Kp [Wf [Ex Dw]]]]]]]]]]]]]]]]]]].
    destruct Fo as [Flo [Fsa [Fqa [Fra [Fr1 [Foff Fep]]]]]].
    pose proof (lenW W Wf) as LW.
    unfold outer_body. cbn [app].
    do 4 stp.
    - bools. do 2 stp.
      eapply (inner_ok _ qh (length D + length W) W lv); try reflexivity; try (fget; fail); try assumption.
      intros s' [f2 [m2 [Wn [-> [Ag2 [Fqh2 [Fc2 [Fq2 [Se2 [Qa2 [Kp2 [Wf2 [Ex2 Dn2]]]]]]]]]]]]].
      pose proof (lenW _ Wf2) as LW2. rewrite length_app in LW2. rewrite length_app in Fc2, Fq2.
      do 3 stp.
        match goal with |- wpx ?o ?MM ?run (IIf None _ _ :: ?rest) (mk_state (P ++ enc ?f1) ?gg ?mm) (_ :: ?st) ?PP ?BB =>
          assert (Post : forall f' lv', agree f1 f' [kLv] -> f' kLv = Z.of_nat lv' -> (lv <= lv')%nat ->
            (Wn <> [] -> lv' = S lv) -> (lv' <= S lv)%nat ->
            wpx o MM run rest (mk_state (P ++ enc f') gg mm) st PP BB) end.
        { intros f' lv' Ag' Flv' Hl1 Hl2 Hl3. stp. cbn [lbi]. exists (QB - (length D + length W))%nat. split; [lia |].
          exists f', m2, (W ++ Wn), lv', (length D + length W)%nat. split; [reflexivity |].
          split; [unfold outer_ks; agr |]. split; [reflexivity |]. split; [rewrite length_app; lia |].
          rewrite !app_assoc in *. split; [fget |]. split; [fget; rewrite length_app; lia |].
          split; [fget; rewrite length_app; lia |]. split; [exact Flv' |].
          split; [destruct Wn as [|w Wn']; [lia | specialize (Hl2 ltac:(discriminate)); lia] |].
          split; [exact Se2 |]. split; [exact Qa2 |]. split; [exact Kp2 |]. split; [exact Wf2 |].
          split; [exact Ex2 |].
          intros z Hz. apply in_app_or in Hz as [Hz | Hz].
          - destruct (Dw z Hz) as [C [d [Hd Cd]]]. split; [exact C | exists d; split; [lia | exact Cd]].
          - destruct (Dn2 z Hz) as [C [d [Hd Cd]]]. split; [exact C |]. exists d. split; [| exact Cd].
            destruct Wn as [|w Wn']; [destruct Hz | specialize (Hl2 ltac:(discriminate)); lia]. }
        stp.
        * bools. do 5 stp. apply (Post _ (S lv)); [agr | fget | lia | intros _; reflexivity | lia].
        * bools. stp. apply (Post _ lv); [intros ? ?; reflexivity | fget | lia | | lia].
          intros Ne. exfalso. destruct Wn; [apply Ne; reflexivity | cbn [length] in *; lia].
    - bools. cbn [lbi]. exists f, m, W, lv. split; [reflexivity |]. split; [exact Ag |].
      assert (E : qh = (length D + length W)%nat) by lia. subst qh. auto 10.
  Qed.

  (** Every reached node is marked, once every queued node is expanded. *)
  Lemma complete : forall W, expd W (length D + length W) -> wfs lo R T W -> forall z, cr z -> In z W.
  Proof.
    intros W Ex [Nd _] z C. unfold cr in C. induction C as [y z Hd He Nt | y z Hy IH He Nt].
    - apply HDk in Hd. apply In_nth with (d := 0) in Hd as [p [Hp Ey]].
      apply in_pz in He.
      assert (I : In z (T ++ W)) by (apply (Ex p ltac:(lia)); rewrite nth_app_l by exact Hp; rewrite Ey; exact He).
      apply in_app_or in I as [I | I]; [exfalso; apply Nt, HTk, I | exact I].
    - apply In_nth with (d := 0) in IH as [p [Hp Ey]].
      apply in_pz in He.
      assert (I : In z (T ++ W)).
      { apply (Ex (length D + p)%nat ltac:(lia)). rewrite app_nth2 by lia.
        replace (length D + p - length D)%nat with p by lia. rewrite Ey. exact He. }
      apply in_app_or in I as [I | I]; [exfalso; apply Nt, HTk, I | exact I].
  Qed.

  Lemma search_ok : forall F m rest st Q B, (QB + QB + Z.to_nat (Z.of_nat (length ez)) <= F)%nat ->
    fo kQh = 0 -> fo kQt = Z.of_nat (length D) -> fo kCnt = Z.of_nat (length T) -> fo kLv = 0 ->
    seen_at lo R sa (mem_bytes m) T -> q_at qa (mem_bytes m) (map (fun z => z - lo) D) ->
    keep m1 mb pg R sa qa dc m -> NoDup T ->
    (forall f' m' W lv, agree fo f' outer_ks -> f' kCnt = Z.of_nat (length T + length W) -> f' kLv = Z.of_nat lv ->
       (lv <= dc + Z.to_nat R)%nat -> seen_at lo R sa (mem_bytes m') (T ++ W) -> keep m1 mb pg R sa qa dc m' ->
       wfs lo R T W -> (forall z, In z W <-> cr z) -> (forall z, In z W -> exists d, (d <= lv)%nat /\ cd d z) ->
       wpx False M (exec F M) rest (mk_state (P ++ enc f') g m') st Q B) ->
    wpx False M (exec F M) (clq_bfs (length P) ++ rest) (mk_state (P ++ enc fo) g m) st Q B.
  Proof.
    intros F m rest st Q B HF Fqh Fq Fc Flv Se Qa Kp Nt K.
    rewrite bfs_split. cbn [app].
    eapply (wpx_loop_total_idx M _ OI OQ (QB + Z.to_nat (Z.of_nat (length ez))) F QB); [| | lia |].
    - intros F' mu s' HK HI. apply outer_body_ok; assumption.
    - exists fo, m, [], 0%nat, 0%nat. rewrite !app_nil_r. split; [reflexivity |]. split; [intros ? ?; reflexivity |].
      split; [lia |]. split; [lia |]. split; [exact Fqh |]. split; [rewrite Nat.add_0_r; exact Fq |].
      split; [rewrite Nat.add_0_r; exact Fc |]. split; [exact Flv |]. split; [lia |].
      split; [exact Se |]. split; [exact Qa |]. split; [exact Kp |].
      split; [split; [rewrite app_nil_r; exact Nt | intros z []] |]. split; [intros p Hp; lia |]. intros z [].
    - intros s' [f' [m' [W [lv [-> [Ag' [Fc' [Flv' [Hlv [Se' [Kp' [Wf' [Ex' Dw']]]]]]]]]]]]].
      pose proof (lenW W Wf') as LW.
      apply (K f' m' W lv); try assumption.
      + lia.
      + intros z. split; [intros Hz; apply (Dw' z Hz) | apply complete; assumption].
      + intros z Hz. apply (Dw' z Hz).
  Qed.
End Search.
