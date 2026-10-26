(** * CostIncr: what an incremental tick costs, around its strata and next step

    [IvmTick.citick_ivm] and [IncrState.ist_tick] around the strata
    ([CostStrata]) and the next step ([CostNext]): checking the inputs,
    adding them to the carried map, the set of relations that may have
    changed, the outputs, and the state's delta. Costed here for the path a
    sandboxed server takes: well-typed inputs of input relations, and a
    sorted, well-typed state ([fast_path]). *)

From Stdlib Require Import String List Arith Lia Bool Sorting.Sorted SetoidList.
From OC Require Import Types Order Expr Rules Safety Cost Bound Props Incr IncrProof Plan IvmTick IncrState
  CostBase CostMap CostRmap CostExpr CostPlan CostAgg CostRule CostStratum CostStrata CostIx CostNext.
Import ListNotations.
Set Default Timeout 120.

(** ** Small pieces *)

Fixpoint uniq_c (l : list rel) : nat :=
  match l with [] => 1 | x :: l' => 1 + mem_c x l' + uniq_c l' end.

Lemma uniq_c_le : forall L (l : list rel), (forall x, In x l -> String.length x <= L) -> uniq_c l <= (length l + 1) * (2 + length l * (2 + L)).
Proof.
  intros L. induction l as [|x l IH]; intros H; cbn [uniq_c length]; [lia |].
  pose proof (mem_c_le x l). pose proof (H x (or_introl eq_refl)).
  pose proof (IH (fun y Hy => H y (or_intror Hy))).
  assert (length l * (2 + String.length x) <= length l * (2 + L)) by (apply Nat.mul_le_mono_l; lia).
  assert ((length l + 1) * (2 + length l * (2 + L)) <= (length l + 1) * (2 + S (length l) * (2 + L)))
    by (apply Nat.mul_le_mono_l; nia).
  assert (length l * (2 + L) <= S (length l) * (2 + L)) by nia.
  replace ((S (length l) + 1) * (2 + S (length l) * (2 + L))) with
    ((length l + 1) * (2 + S (length l) * (2 + L)) + (2 + S (length l) * (2 + L))) by ring.
  lia.
Qed.

Lemma uniq_length : forall l, length (uniq l) <= length l.
Proof. induction l as [|x l IH]; cbn [uniq length]; [lia |]. destruct (mem x l); cbn [length]; lia. Qed.

Lemma uniq_in : forall l x, In x (uniq l) -> In x l.
Proof.
  induction l as [|y l IH]; intros x H; cbn [uniq] in H; [contradiction |].
  destruct (mem y l); [right; apply IH, H |]. destruct H as [<- | H]; [left; reflexivity | right; apply IH, H].
Qed.

Definition fact_rels_c (fs : db) : nat := length fs + uniq_c (map fst fs).

(** [db_okb]: each fact's declaration, then its values against their types. *)
Definition db_okb_c (D : list reldecl) (d : db) : nat :=
  1 + list_sum (map (fun f => 2 + length D * (2 + String.length (fst f)) + vlsize (snd f)) d).

Definition junk_c (pl : iplan) (ps : pstate) : nat :=
  match ps_dirty ps with
  | None =>
      all_c (ps_map ps) +
      list_sum (map (fun r => 2 + mem_c r (ip_nh pl) + rfacts_c (ps_map ps) r)
                    (VMap.fold (fun k _ acc => match k with VStr r => r :: acc | _ => acc end) (ps_map ps) []))
  | Some _ => 1
  end.

Definition itick_ok_c (pl : iplan) (ps : pstate) (inputs : db) : nat :=
  2 + fact_rels_c inputs + list_sum (map (fun r => 2 + mem_c r (ip_hs pl) + mem_c r (ip_nh pl)) (fact_rels inputs)) +
  match ps_dirty ps with
  | None => 1 + list_sum (map (fun r => 2 + rfacts_c (ps_map ps) r) (ip_hs pl))
  | Some _ => 1
  end.

Definition rs_of_c (l : list rel) : nat := rs_add_all_c l ValueSet.empty.

(** After the strata: the next step and the new carried map, the state's
    delta and the outputs. *)
Definition after_c (cp : cplan) (Po : option rmap) (ps : pstate) (inputs : db) (mf : rmap) : nat :=
  let pl := cp_ip cp in
  let irs := fact_rels inputs in
  let junk := junk_of pl ps in
  let m1 := rm_index (ip_nix pl) mf in
  rm_index_c (ip_nix pl) mf +
  next_step_q_c (nskip_c Po ps mf) (nskip Po ps mf) m1 (ip_next pl) m1 +
  let '(m2, ad, rm, ch) := next_step_q (nskip Po ps mf) m1 (ip_next pl) m1 in
  length junk + rm_clear_c (junk ++ irs) m2 + length junk + length ch + 2 +
  norm_c ad +
  (1 + list_sum (map (fun r => rfacts_c (ps_map ps) r + length (rfacts (ps_map ps) r)) junk)) + length (flat_map (rfacts (ps_map ps)) junk) +
  norm_c (flat_map (rfacts (ps_map ps)) junk ++ rm) +
  (1 + list_sum (map (fun r => rfacts_c mf r + length (rfacts mf r)) (ip_outs pl))) +
  norm_c (flat_map (rfacts mf) (ip_outs pl)).

Definition citick_go_ivm_c (cp : cplan) (Po : option rmap) (fuel : nat) (ps : pstate) (inputs : db) : nat :=
  let pl := cp_ip cp in
  let irs := fact_rels inputs in
  let m := rm_add inputs (ps_map ps) in
  fact_rels_c inputs + junk_c pl ps + rm_add_c inputs (ps_map ps) +
  match ps_dirty ps with Some ch => length irs + rs_of_c (irs ++ ch) | None => 1 end +
  match Po, option_map (fun ch => rs_of (irs ++ ch)) (ps_dirty ps) with
  | Some P, Some D => run_strata_ivm_c fuel (cp_strata cp) D P m
  | _, _ => run_strata_cp_c fuel (cp_strata cp) (option_map (fun ch => rs_of (irs ++ ch)) (ps_dirty ps)) m
  end +
  match (match Po, option_map (fun ch => rs_of (irs ++ ch)) (ps_dirty ps) with
         | Some P, Some D => run_strata_ivm fuel (cp_strata cp) D P m
         | _, _ => run_strata_cp fuel (cp_strata cp) (option_map (fun ch => rs_of (irs ++ ch)) (ps_dirty ps)) m
         end) with
  | Some mf => after_c cp Po ps inputs mf
  | None => 0
  end.

(** The full tick is not costed: a sandbox only takes the incremental path. *)
Definition citick_ivm_c (cp : cplan) (Po : option rmap) (fuel : nat) (ps : pstate) (inputs : db) : nat :=
  itick_ok_c (cp_ip cp) ps inputs + if itick_ok (cp_ip cp) ps inputs then citick_go_ivm_c cp Po fuel ps inputs + 2 else 0.

Definition ist_start_c (i : ist) : nat :=
  match ist_ps i with
  | Some _ => 1
  | None => 3 + sorted_c (ist_db i) + db_okb_c (decls (ist_prog i)) (ist_db i) + build_rmap_c (ist_db i)
  end.

Definition apply_delta_c (s adds dels : db) : nat := fresh_c s dels + merge_c adds (fresh s dels).

Definition ist_tick_c (i : ist) (inputs : db) : nat :=
  db_okb_c (decls (ist_prog i)) inputs + 1 +
  match ist_start i with
  | Some ps =>
      ist_start_c i + citick_ivm_c (ist_cplan i) (ist_po i) (ist_fuel i) ps inputs +
      match citick_ivm (ist_cplan i) (ist_po i) (ist_fuel i) ps inputs with
      | Some (_, adds, dels, _, _) => apply_delta_c (ist_db i) adds dels + 1
      | None => 0
      end
  | None => 0
  end.

(** The path a sandboxed server takes. *)
Definition fast_path (i : ist) (inputs : db) : bool :=
  db_okb (decls (ist_prog i)) inputs &&
  match ist_start i with Some ps => itick_ok (cp_ip (ist_cplan i)) ps inputs | None => false end.

(** ** Bounds of the small pieces *)

Section Pieces.
  Variable KS : list value.
  Variable L : nat.
  Hypothesis HKL : forall k, In k KS -> vsize k <= L.

  Lemma name_le : forall r, In (VStr r) KS -> String.length r <= L.
  Proof. intros r H. pose proof (HKL _ H). cbn [vsize] in *. lia. Qed.

  Lemma fact_rels_c_le : forall (fs : db), (forall f, In f fs -> In (VStr (fst f)) KS) ->
    fact_rels_c fs <= (length fs + 1) * (3 + length fs * (2 + L)).
  Proof.
    intros fs H. unfold fact_rels_c.
    pose proof (uniq_c_le L (map fst fs) ltac:(intros x Hx; apply in_map_iff in Hx as [f [<- Hf]]; apply name_le, H, Hf)).
    rewrite length_map in H0.
    assert (E : (length fs + 1) * (3 + length fs * (2 + L)) = (length fs + 1) * (2 + length fs * (2 + L)) + (length fs + 1)) by ring.
    unfold db, fact in *. lia.
  Qed.

  Lemma fact_rels_in : forall (fs : db) r, In r (fact_rels fs) -> exists f, In f fs /\ fst f = r.
  Proof.
    intros fs r H. unfold fact_rels in H. apply uniq_in in H. apply in_map_iff in H as [f [<- Hf]]. exists f. auto.
  Qed.

  Lemma fact_rels_length : forall (fs : db), length (fact_rels fs) <= length fs.
  Proof. intros fs. unfold fact_rels. pose proof (uniq_length (map fst fs)). rewrite length_map in H. exact H. Qed.

  Lemma db_okb_c_le : forall D d F, fbd F d -> db_okb_c D d <= 1 + length d * (2 + length D * (2 + F) + F).
  Proof.
    intros D d F H. unfold db_okb_c. apply Nat.add_le_mono_l. apply list_sum_mul_le. intros [fr fvs] Hf.
    pose proof (H _ Hf) as Hs. unfold fsize in Hs. cbn [fst snd] in *.
    assert (length D * (2 + String.length fr) <= length D * (2 + F)) by (apply Nat.mul_le_mono_l; lia). lia.
  Qed.

  Lemma rs_of_c_le : forall (l : list rel), (forall x, In x l -> In (VStr x) KS) -> rs_of_c l <= 1 + length l * (1 + SM L KS).
  Proof.
    intros l H. unfold rs_of_c. apply (rs_add_all_c_le L (MC KS L) KS HKL (le_n _) l ValueSet.empty (skeys_in_empty KS) H).
  Qed.

  Lemma rs_of_keys : forall (l : list rel), (forall x, In x l -> In (VStr x) KS) -> skeys_in KS (rs_of l).
  Proof. intros l H. apply (rs_add_all_c_le L (MC KS L) KS HKL (le_n _) l ValueSet.empty (skeys_in_empty KS) H). Qed.

  Lemma vmap_fold_rels : forall (m : rmap) r,
    In r (VMap.fold (fun k _ acc => match k with VStr r => r :: acc | _ => acc end) m []) -> VMap.In (VStr r) m.
  Proof.
    intros m r. rewrite VMap.fold_1.
    assert (G : forall l acc, In r (fold_left (fun (a : list rel) (p : value * rentry) => match fst p with VStr r0 => r0 :: a | _ => a end) l acc) ->
                In r acc \/ exists e, In (VStr r, e) l).
    { induction l as [|[k e] l IH]; intros acc Hin; cbn [fold_left] in Hin; [left; exact Hin |].
      destruct (IH _ Hin) as [H | [e' H]]; [| right; exists e'; right; exact H].
      cbn [fst] in H. destruct k; try (left; exact H).
      destruct H as [<- | H]; [right; exists e; left; reflexivity | left; exact H]. }
    intros Hin. destruct (G _ [] Hin) as [[] | [e He]].
    apply VMapF.elements_in_iff. exists e. apply InA_alt. exists (VStr r, e). split; [reflexivity | exact He].
  Qed.

  Lemma vmap_fold_length : forall (m : rmap),
    length (VMap.fold (fun k _ acc => match k with VStr r => r :: acc | _ => acc end) m []) <= VMap.cardinal m.
  Proof.
    intros m. rewrite VMap.fold_1, VMap.cardinal_1.
    assert (G : forall l acc, length (fold_left (fun (a : list rel) (p : value * rentry) => match fst p with VStr r0 => r0 :: a | _ => a end) l acc) <=
                length acc + length l).
    { induction l as [|[k e] l IH]; intros acc; cbn [fold_left length]; [lia |].
      specialize (IH (match fst (k, e) with VStr r0 => r0 :: acc | _ => acc end)). cbn [fst] in IH |- *.
      destruct k; cbn [length] in *; lia. }
    specialize (G (VMap.elements m) []). cbn in G. exact G.
  Qed.
End Pieces.

(** ** Adding facts to a map within its bounds *)

Section MapAdd2.
  Variable ct sz : rel -> bexp.
  Variables A L MCc : nat.
  Variable sg : nat -> nat.
  Variable KS : list value.
  Hypothesis HKL : forall k, In k KS -> vsize k <= L.

  (** Adding [nd]: a relation then has its old facts and [nd]'s, within its
      bounds when they are. *)
  Lemma mbd_add : forall (nd : db) m, mbd ct sz A L MCc sg KS m -> msorted m ->
    (forall f, In f nd -> In (VStr (fst f)) KS /\ length (snd f) <= A /\ forall v, In v (snd f) -> vsize v <= beval sg (sz (fst f))) ->
    (forall r, length (rm_get m (VStr r)) + length (filter (fun f => String.eqb (fst f) r) nd) <= beval sg (ct r)) ->
    mbd ct sz A L MCc sg KS (rm_add nd m) /\ msorted (rm_add nd m).
  Proof.
    intros nd m Hm Hs Hnd Hc. pose proof Hm as [Hk [W [HMC Hrel]]].
    split; [| apply msorted_add, Hs].
    split; [apply keys_in_add_facts; [exact Hk | intros f Hf; apply Hnd, Hf] |].
    split; [apply rm_wf_add, W |]. split; [exact HMC |].
    intros r. destruct (rm_add_count nd m r (Hs r)) as [_ Lc]. split; [specialize (Hc r); lia |].
    intros [fr fvs] Hf. apply in_rm_add in Hf; [| exact W]. destruct Hf as [Hf | [Hf Ef]].
    - destruct (Hrel r) as [_ Hr]. apply Hr, Hf.
    - cbn [fst] in Ef. subst fr. destruct (Hnd _ Hf) as [K [HA HZ]]. cbn [fst snd] in *.
      split; [reflexivity |]. split; [exact HA |]. split; [apply (name_le KS L HKL), K | exact HZ].
  Qed.
End MapAdd2.

Lemma ssorted_filter : forall (p : fact -> bool) l, StronglySorted flt l -> StronglySorted flt (filter p l).
Proof.
  intros p. induction l as [|x l IH]; intros S; [constructor |].
  inversion S as [|x' l' S' F]; subst. rewrite Forall_forall in F. cbn [filter].
  destruct (p x); [constructor; [apply IH, S' | apply Forall_forall; intros y Hy; apply filter_In in Hy as [Hy _]; apply F, Hy] |].
  apply IH, S'.
Qed.

Lemma msorted_set : forall m r fs, msorted m -> StronglySorted flt fs -> msorted (rm_set m r fs).
Proof. intros m r fs H S r'. rewrite rm_get_set. destruct (String.eqb r r'); [exact S | apply H]. Qed.

Lemma next_one_sorted : forall (m : rmap) (st : rmap * db * db * list rel) (np : nplan), msorted m -> msorted (fst (fst (fst st))) ->
  msorted (fst (fst (fst (next_one m st np)))).
Proof.
  intros m [[[acc ad] rm] ch] np Hm Ha. unfold next_one. cbn [fst] in Ha.
  rewrite rel_delta_eq. cbn [fst snd].
  destruct (nonempty _ || nonempty _); cbn [fst]; [| exact Ha].
  apply msorted_set; [exact Ha |]. apply merge_sorted.
  - apply ssorted_filter, norm_spec.
  - apply fresh_sorted, norm_spec.
Qed.

Lemma next_steps_sorted : forall (q : nplan -> bool) (m : rmap) (nps : list nplan) (st : rmap * db * db * list rel), msorted m -> msorted (fst (fst (fst st))) ->
  msorted (fst (fst (fst (fold_left (fun st np => if q np then st else next_one m st np) nps st)))).
Proof.
  intros q m. induction nps as [|np nps IH]; intros st Hm Hs; [exact Hs |]. cbn [fold_left].
  apply IH; [exact Hm |]. destruct (q np); [exact Hs | apply next_one_sorted; assumption].
Qed.

(** A relation the next step does not set keeps its facts. *)
Lemma next_steps_other : forall (q : nplan -> bool) (m : rmap) (nps : list nplan) (st : rmap * db * db * list rel) (r : rel), ~ In r (map np_rel nps) ->
  rm_get (fst (fst (fst (fold_left (fun st np => if q np then st else next_one m st np) nps st)))) (VStr r) =
  rm_get (fst (fst (fst st))) (VStr r).
Proof.
  intros q m. induction nps as [|np nps IH]; intros st r Hr; [reflexivity |]. cbn [fold_left map] in *.
  rewrite IH by (intros H; apply Hr; right; exact H).
  destruct (q np); [reflexivity |]. destruct st as [[[acc ad] rm] ch]. unfold next_one. rewrite rel_delta_eq. cbn [fst snd].
  destruct (nonempty _ || nonempty _); cbn [fst]; [| reflexivity].
  rewrite rm_get_set. destruct (String.eqb (np_rel np) r) eqn:E; [| reflexivity].
  apply String.eqb_eq in E. exfalso. apply Hr. left. exact E.
Qed.

Section After.
  Variable ct sz : rel -> bexp.
  Variables A L MCc n : nat.
  Variable lg : bexp.
  Variable sg : nat -> nat.
  Variable KS : list value.
  Hypothesis HKL : forall k, In k KS -> vsize k <= L.
  Hypothesis Hz : forall x, bfresh n (sz x) = true.
  Hypothesis HMC : MC KS L <= MCc.

  Lemma skip_c_le : forall P chp mf np DL, mbd ct sz A L MCc sg KS mf -> mbd ct sz A L MCc sg KS P ->
    length chp <= DL -> In (VStr (np_rel np)) KS -> (forall y, In y (np_reads np) -> In (VStr y) KS) ->
    skip_c P chp mf np <= 3 + DL * (2 + L) +
      list_sum (map (fun y => 4 + 2 * MCc + (beval sg (ct y) + 1) * (FR sz A L sg y + 1)) (np_reads np)).
  Proof.
    intros P chp mf np DL Hm HP Hd Kx Hr. unfold skip_c.
    destruct (np_mode np); [lia | lia |].
    pose proof (mem_c_le (np_rel np) chp). pose proof (name_le KS L HKL _ Kx).
    assert (length chp * (2 + String.length (np_rel np)) <= DL * (2 + L)) by (apply Nat.mul_le_mono; lia).
    assert (list_sum (map (fun y => 2 + rm_get_c mf (VStr y) + rm_get_c P (VStr y) + facts_eqb_c (rm_get mf (VStr y)) (rm_get P (VStr y))) (np_reads np))
            <= list_sum (map (fun y => 4 + 2 * MCc + (beval sg (ct y) + 1) * (FR sz A L sg y + 1)) (np_reads np))).
    { apply list_sum_le. intros y Hy. pose proof Hm as [Hk _]. pose proof HP as [HkP _].
      pose proof (rm_get_c_le KS L mf (VStr y) Hk (HKL _ (Hr y Hy))). pose proof (rm_get_c_le KS L P (VStr y) HkP (HKL _ (Hr y Hy))).
      pose proof (facts_eqb_c_le _ _ (rm_get P (VStr y)) (mbd_fbd ct sz A L MCc sg KS mf y Hm)) as He.
      pose proof Hm as [_ [_ [_ Hrel]]]. destruct (Hrel y) as [Hn _].
      assert ((length (rm_get mf (VStr y)) + 1) * (FR sz A L sg y + 1) <= (beval sg (ct y) + 1) * (FR sz A L sg y + 1))
        by (apply Nat.mul_le_mono_r; lia).
      unfold MC in *. lia. }
    lia.
  Qed.
End After.

Section AfterThm.
  Variable ct sz : rel -> bexp.
  Variables A L MCc n : nat.
  Variable lg : bexp.
  Variable sg : nat -> nat.
  Variable KS : list value.
  Hypothesis HKL : forall k, In k KS -> vsize k <= L.
  Hypothesis Hz : forall x, bfresh n (sz x) = true.
  Hypothesis HMC : MC KS L <= MCc.
  Variable nb : nplan -> bexp * bexp * bexp * bexp.
  Variables FM CTM LG TB DL NI : nat.
  Hypothesis HFM : forall r, FR sz A L sg r <= FM.
  Hypothesis HCTM : forall r, beval sg (ct r) <= CTM.
  Hypothesis Hlg : forall k, k <= TB -> logk k <= LG.

  Definition SKB (np : nplan) : nat :=
    3 + DL * (2 + L) + list_sum (map (fun y => 4 + 2 * MCc + (beval sg (ct y) + 1) * (FR sz A L sg y + 1)) (np_reads np)).

  Definition after_b (pl : iplan) : nat :=
    let nps := ip_next pl in
    let NA := list_sum (map (nb_a sg nb) nps) in
    let NR := list_sum (map (nb_r sg nb) nps) in
    (1 + list_sum (map (fun r => 2 * MCc + 3 * (beval sg (ct r) + 1) * (FR sz A L sg r + 6)) (ip_nix pl))) +
    (1 + list_sum (map (fun np => SKB np + nb_c ct MCc sg nb np) nps)) +
    length KS + (1 + (length KS + NI) * (MCc + 1)) + length KS + length nps + 2 +
    6 * (FM + 1) * LG * (NA + 1) +
    (1 + length KS * (MCc + 1 + CTM)) + length KS * CTM +
    6 * (FM + 1) * LG * (length KS * CTM + NR + 1) +
    (1 + length (ip_outs pl) * (MCc + 1 + CTM)) +
    6 * (FM + 1) * LG * (length (ip_outs pl) * CTM + 1).

  Lemma junk_props : forall pl ps, keys_in KS (ps_map ps) ->
    (forall r, In r (junk_of pl ps) -> In (VStr r) KS) /\ length (junk_of pl ps) <= length KS.
  Proof.
    intros pl ps Hk. unfold junk_of. destruct (ps_dirty ps); [cbn; split; [tauto | lia] |].
    split.
    - intros r Hr. apply filter_In in Hr as [Hr _]. apply Hk. apply (vmap_fold_rels _ r Hr).
    - eapply Nat.le_trans; [apply filter_length_le |]. eapply Nat.le_trans; [apply vmap_fold_length |]. apply card_keys, Hk.
  Qed.

  Lemma junk_c_le : forall pl ps, mbd ct sz A L MCc sg KS (ps_map ps) ->
    junk_c pl ps <= 1 + (2 * length KS + 1) + length KS * (4 + length (ip_nh pl) * (2 + L) + MCc).
  Proof.
    intros pl ps Hm. pose proof Hm as [Hk _]. unfold junk_c. destruct (ps_dirty ps) as [chp|]; [lia |].
    pose proof (all_c_le _ KS (ps_map ps) Hk).
    assert (Hl : length (VMap.fold (fun k _ acc => match k with VStr r => r :: acc | _ => acc end) (ps_map ps) []) <= length KS)
      by (eapply Nat.le_trans; [apply vmap_fold_length | apply card_keys, Hk]).
    assert (list_sum (map (fun r => 2 + mem_c r (ip_nh pl) + rfacts_c (ps_map ps) r)
              (VMap.fold (fun k _ acc => match k with VStr r => r :: acc | _ => acc end) (ps_map ps) [])) <=
            length (VMap.fold (fun k _ acc => match k with VStr r => r :: acc | _ => acc end) (ps_map ps) []) *
              (4 + length (ip_nh pl) * (2 + L) + MCc)).
    { apply list_sum_mul_le. intros r Hr. pose proof (vmap_fold_rels _ r Hr) as Hin. apply Hk in Hin.
      pose proof (mem_c_le r (ip_nh pl)). pose proof (name_le KS L HKL r Hin).
      pose proof (rm_get_c_le KS L (ps_map ps) (VStr r) Hk (HKL _ Hin)). unfold rfacts_c.
      assert (length (ip_nh pl) * (2 + String.length r) <= length (ip_nh pl) * (2 + L)) by (apply Nat.mul_le_mono_l; lia).
      lia. }
    assert (length (VMap.fold (fun k _ acc => match k with VStr r => r :: acc | _ => acc end) (ps_map ps) []) *
              (4 + length (ip_nh pl) * (2 + L) + MCc) <= length KS * (4 + length (ip_nh pl) * (2 + L) + MCc))
      by (apply Nat.mul_le_mono_r; exact Hl).
    lia.
  Qed.
  Theorem after_c_le : forall cp Po ps (inputs : db) mf,
    mbd ct sz A L MCc sg KS mf -> msorted mf -> mbd ct sz A L MCc sg KS (ps_map ps) ->
    (forall P, Po = Some P -> mbd ct sz A L MCc sg KS P /\ msorted P) ->
    (forall chp, ps_dirty ps = Some chp -> length chp <= DL) ->
    (forall x, In x (ip_nix (cp_ip cp)) -> In (VStr x) KS) -> (forall x, In x (ip_outs (cp_ip cp)) -> In (VStr x) KS) ->
    (forall f, In f inputs -> In (VStr (fst f)) KS) -> length inputs <= NI ->
    (forall np, In np (ip_next (cp_ip cp)) -> dbound ct sz A L MCc n lg np = Some (nb np) /\ np_ok ct sz A L MCc n lg sg KS np /\
       nb_f sg nb np <= FM /\ (forall y, In y (np_reads np) -> In (VStr y) KS)) ->
    list_sum (map (nb_a sg nb) (ip_next (cp_ip cp))) <= TB ->
    length KS * CTM + list_sum (map (nb_r sg nb) (ip_next (cp_ip cp))) <= TB -> length (ip_outs (cp_ip cp)) * CTM <= TB ->
    after_c cp Po ps inputs mf <= after_b (cp_ip cp) /\
    let pl := cp_ip cp in
    let '(m2, ad, rm, ch) := next_step_q (nskip Po ps mf) (rm_index (ip_nix pl) mf) (ip_next pl) (rm_index (ip_nix pl) mf) in
    keys_in KS (rm_clear (junk_of pl ps ++ fact_rels inputs) m2) /\ msorted (rm_clear (junk_of pl ps ++ fact_rels inputs) m2) /\
    (forall r, ~ In r (map np_rel (ip_next pl)) ->
       rm_get (rm_clear (junk_of pl ps ++ fact_rels inputs) m2) (VStr r) = [] \/
       rm_get (rm_clear (junk_of pl ps ++ fact_rels inputs) m2) (VStr r) = rm_get mf (VStr r)) /\
    length (junk_of pl ps ++ ch ++ fact_rels inputs) <= length KS + length (ip_next pl) + NI /\
    length (norm ad) <= list_sum (map (nb_a sg nb) (ip_next pl)) /\ fbd FM (norm ad) /\
    length (norm (flat_map (rfacts (ps_map ps)) (junk_of pl ps) ++ rm)) <= length KS * CTM + list_sum (map (nb_r sg nb) (ip_next pl)) /\
    fbd FM (norm (flat_map (rfacts (ps_map ps)) (junk_of pl ps) ++ rm)).
  Proof.
    intros cp Po ps inputs mf Hmf Hsf Hps HP Hdl Hnix Houts Hin HNI Hnp HTA HTR HTO.
    set (pl := cp_ip cp) in *.
    set (m1 := rm_index (ip_nix pl) mf).
    assert (Hm1 : mbd ct sz A L MCc sg KS m1) by (apply mbd_index, Hmf).
    assert (Hs1 : msorted m1) by (apply msorted_index, Hsf).
    pose proof Hm1 as [Hk1 _]. pose proof Hps as [Hkp _]. pose proof Hmf as [Hkf _].
    destruct (next_steps_le ct sz A L MCc n lg sg KS HKL Hz nb (nskip Po ps mf) (nskip_c Po ps mf) m1 (ip_next pl) m1 [] [] [] FM
                (fun np H0 => let '(conj a (conj b (conj c _))) := Hnp np H0 in conj a (conj b c)) Hm1 Hs1 Hk1) as [Cn Rn].
    assert (Sk : forall np, In np (ip_next pl) -> nskip_c Po ps mf np <= SKB np).
    { intros np Hnin. destruct (Hnp np Hnin) as [_ [[Kx _] [_ Hrd]]]. unfold nskip_c, SKB.
      destruct Po as [P|]; [| lia]. destruct (ps_dirty ps) as [chp|] eqn:Ed; [| lia].
      destruct (HP P eq_refl) as [HPm _].
      apply (skip_c_le ct sz A L MCc sg KS HKL HMC P chp mf np DL Hmf HPm (Hdl chp eq_refl) Kx Hrd). }
    assert (Cn' : next_step_q_c (nskip_c Po ps mf) (nskip Po ps mf) m1 (ip_next pl) m1 <=
                  1 + list_sum (map (fun np => SKB np + nb_c ct MCc sg nb np) (ip_next pl))).
    { unfold next_step_q_c. eapply Nat.le_trans; [exact Cn |]. apply Nat.add_le_mono_l. apply list_sum_le.
      intros np Hnin. pose proof (Sk np Hnin). lia. }
    unfold next_step_q. fold m1.
    set (res := fold_left (fun st np => if nskip Po ps mf np then st else next_one m1 st np) (ip_next pl)
                          (m1, @nil fact, @nil fact, @nil rel)) in *.
    destruct res as [[[m2 ad] rm] ch] eqn:Ens.
    destruct (Rn m2 ad rm ch Ens) as [K2 [La [Lr [Fa [Fr Lch]]]]]. cbn [length] in La, Lr, Lch.
    assert (Hm2s : msorted m2).
    { pose proof (next_steps_sorted (nskip Po ps mf) m1 (ip_next pl) (m1, @nil fact, @nil fact, @nil rel) Hs1 Hs1) as H.
      fold res in H. rewrite Ens in H. exact H. }
    destruct (junk_props pl ps Hkp) as [Jk Jl].
    assert (Irs : forall r, In r (fact_rels inputs) -> In (VStr r) KS).
    { intros r Hr. destruct (fact_rels_in inputs r Hr) as [f [Hf Ef]]. rewrite <- Ef. apply Hin, Hf. }
    assert (Lirs : length (fact_rels inputs) <= NI) by (eapply Nat.le_trans; [apply fact_rels_length | exact HNI]).
    assert (Hjr : forall r, In r (junk_of pl ps ++ fact_rels inputs) -> In (VStr r) KS)
      by (intros r Hr; apply in_app_or in Hr as [Hr | Hr]; [apply Jk, Hr | apply Irs, Hr]).
    (* the facts the junk relations lose *)
    assert (Jf : forall r, In r (junk_of pl ps) -> length (rfacts (ps_map ps) r) <= CTM /\ fbd FM (rfacts (ps_map ps) r)).
    { intros r Hr. pose proof Hps as [_ [_ [_ Hrel]]]. destruct (Hrel r) as [Hn _]. unfold rfacts.
      split; [pose proof (HCTM r); lia |]. intros f Hf. pose proof (mbd_fbd ct sz A L MCc sg KS (ps_map ps) r Hps f Hf). pose proof (HFM r). lia. }
    assert (Ljf : length (flat_map (rfacts (ps_map ps)) (junk_of pl ps)) <= length KS * CTM).
    { rewrite length_flat_map. eapply Nat.le_trans; [apply list_sum_mul_le with (k := CTM); intros r Hr; apply Jf, Hr |].
      apply Nat.mul_le_mono_r, Jl. }
    assert (Fjf : fbd FM (flat_map (rfacts (ps_map ps)) (junk_of pl ps))).
    { intros f Hf. apply in_flat_map in Hf as [r [Hr Hf]]. apply (Jf r Hr), Hf. }
    assert (Fad : fbd FM ad) by (intros f Hf; destruct (Fa f Hf) as [[] | H]; exact H).
    assert (Frm : fbd FM rm) by (intros f Hf; destruct (Fr f Hf) as [[] | H]; exact H).
    assert (Fdl : fbd FM (flat_map (rfacts (ps_map ps)) (junk_of pl ps) ++ rm)) by (apply fbd_app; assumption).
    (* outputs *)
    assert (Lo : length (flat_map (rfacts mf) (ip_outs pl)) <= length (ip_outs pl) * CTM).
    { rewrite length_flat_map. apply list_sum_mul_le. intros r Hr. pose proof Hmf as [_ [_ [_ Hrel]]].
      destruct (Hrel r) as [Hn _]. unfold rfacts. pose proof (HCTM r). lia. }
    assert (Fo : fbd FM (flat_map (rfacts mf) (ip_outs pl))).
    { intros f Hf. apply in_flat_map in Hf as [r [_ Hf]]. pose proof (mbd_fbd ct sz A L MCc sg KS mf r Hmf f Hf). pose proof (HFM r). lia. }
    split.
    - (* the cost *)
      unfold after_c, after_b. fold pl. fold m1. unfold next_step_q. fold res. rewrite Ens. cbv beta iota.
      pose proof (rm_index_c_le' ct sz A L MCc sg KS HKL (ip_nix pl) mf Hmf Hnix) as Ci.
      pose proof (rm_clear_c_le' L MCc KS HKL HMC (junk_of pl ps ++ fact_rels inputs) m2 K2 Hjr) as Cc.
      rewrite length_app in Cc.
      assert (length (junk_of pl ps) + length (fact_rels inputs) <= length KS + NI) by lia.
      assert ((length (junk_of pl ps) + length (fact_rels inputs)) * (MCc + 1) <= (length KS + NI) * (MCc + 1)) by (apply Nat.mul_le_mono_r; lia).
      pose proof (norm_c_le FM ad Fad) as Na.
      assert (6 * (FM + 1) * logk (length ad) * (length ad + 1) <= 6 * (FM + 1) * LG * (list_sum (map (nb_a sg nb) (ip_next pl)) + 1))
        by (apply Nat.mul_le_mono; [apply Nat.mul_le_mono_l; apply Hlg; lia | lia]).
      assert (Cj : 1 + list_sum (map (fun r => rfacts_c (ps_map ps) r + length (rfacts (ps_map ps) r)) (junk_of pl ps)) <=
                   1 + length KS * (MCc + 1 + CTM)).
      { apply Nat.add_le_mono_l. eapply Nat.le_trans; [apply list_sum_mul_le with (k := MCc + 1 + CTM) |].
        - intros r Hr. pose proof (rm_get_c_le KS L (ps_map ps) (VStr r) Hkp (HKL _ (Jk r Hr))). unfold rfacts_c.
          pose proof (proj1 (Jf r Hr)). lia.
        - apply Nat.mul_le_mono_r, Jl. }
      pose proof (norm_c_le FM _ Fdl) as Nd. rewrite length_app in Nd.
      assert (6 * (FM + 1) * logk (length (flat_map (rfacts (ps_map ps)) (junk_of pl ps)) + length rm) *
                (length (flat_map (rfacts (ps_map ps)) (junk_of pl ps)) + length rm + 1) <=
              6 * (FM + 1) * LG * (length KS * CTM + list_sum (map (nb_r sg nb) (ip_next pl)) + 1))
        by (apply Nat.mul_le_mono; [apply Nat.mul_le_mono_l; apply Hlg; lia | lia]).
      assert (Co : 1 + list_sum (map (fun r => rfacts_c mf r + length (rfacts mf r)) (ip_outs pl)) <=
                   1 + length (ip_outs pl) * (MCc + 1 + CTM)).
      { apply Nat.add_le_mono_l. apply list_sum_mul_le. intros r Hr.
        pose proof (rm_get_c_le KS L mf (VStr r) Hkf (HKL _ (Houts r Hr))). unfold rfacts_c, rfacts.
        pose proof Hmf as [_ [_ [_ Hrel]]]. destruct (Hrel r) as [Hn _]. pose proof (HCTM r). lia. }
      pose proof (norm_c_le FM _ Fo) as No.
      assert (6 * (FM + 1) * logk (length (flat_map (rfacts mf) (ip_outs pl))) * (length (flat_map (rfacts mf) (ip_outs pl)) + 1) <=
              6 * (FM + 1) * LG * (length (ip_outs pl) * CTM + 1))
        by (apply Nat.mul_le_mono; [apply Nat.mul_le_mono_l; apply Hlg; lia | lia]).
      unfold FR in *. lia.
    - cbv zeta. fold pl. fold m1.
      split; [apply keys_in_clear; assumption |]. split; [apply msorted_clear, Hm2s |].
      split.
      + intros r Hr. rewrite rm_get_clear. destruct (mem r (junk_of pl ps ++ fact_rels inputs)); [left; reflexivity | right].
        pose proof (next_steps_other (nskip Po ps mf) m1 (ip_next pl) (m1, @nil fact, @nil fact, @nil rel) r Hr) as H.
        fold res in H. rewrite Ens in H. cbn [fst] in H. rewrite H. unfold m1. apply rm_get_index.
      + rewrite !length_app. split; [lia |]. split; [eapply Nat.le_trans; [apply norm_length | lia] |].
        split; [apply norm_fbd, Fad |]. split; [eapply Nat.le_trans; [apply norm_length | rewrite length_app; lia] |].
        apply norm_fbd, Fdl.
  Qed.
End AfterThm.

Section GoThm.
  Variable ct sz : rel -> bexp.
  Variables A L MCc n : nat.
  Variable lg : bexp.
  Variable sg : nat -> nat.
  Variable KS : list value.
  Hypothesis HKL : forall k, In k KS -> vsize k <= L.
  Hypothesis Hz : forall x, bfresh n (sz x) = true.
  Hypothesis HMC : MC KS L <= MCc.
  Variable nb : nplan -> bexp * bexp * bexp * bexp.
  Variables FM CTM LG TB DL NI : nat.
  Hypothesis HFM : forall r, FR sz A L sg r <= FM.
  Hypothesis HCTM : forall r, beval sg (ct r) <= CTM.
  Hypothesis Hlg : forall k, k <= TB -> logk k <= LG.

  Definition go_b (pl : iplan) (sps : list (splan * list prule)) (scs : list nat) : nat :=
    (NI + 1) * (3 + NI * (2 + L)) +
    (1 + (2 * length KS + 1) + length KS * (4 + length (ip_nh pl) * (2 + L) + MCc)) +
    (6 * (FM + 1) * LG * (NI + 1) + (NI + 1) * (L + 3) + 1 + NI * (2 * MCc + 1 + (CTM + 2) * (FM + 1))) +
    (NI + 1 + (NI + DL) * (1 + SM L KS)) +
    (1 + list_sum (map (fun p => step_c ct sz A L MCc sg KS (fst (fst p)) (snd p)) (combine sps scs))) +
    after_b ct sz A L MCc sg KS nb FM CTM LG DL NI pl.

  Theorem citick_go_ivm_le : forall cp Po fuel ps (inputs : db) scs,
    let pl := cp_ip cp in
    mbd ct sz A L MCc sg KS (ps_map ps) -> msorted (ps_map ps) ->
    (forall P, Po = Some P -> mbd ct sz A L MCc sg KS P /\ msorted P) ->
    (forall chp, ps_dirty ps = Some chp -> length chp <= DL /\ forall x, In x chp -> In (VStr x) KS) ->
    (forall f, In f inputs -> In (VStr (fst f)) KS /\ length (snd f) <= A /\ forall v, In v (snd f) -> vsize v <= beval sg (sz (fst f))) ->
    (forall r, length (rm_get (ps_map ps) (VStr r)) + length (filter (fun f => String.eqb (fst f) r) inputs) <= beval sg (ct r)) ->
    length inputs <= NI -> NI <= TB ->
    length scs = length (cp_strata cp) ->
    (forall i sp prs sc, nth_error (cp_strata cp) i = Some (sp, prs) -> nth_error scs i = Some sc ->
       stratum_ok ct sz A L MCc sg KS fuel sp prs sc /\ (forall x, In x (sp_reads sp) -> In (VStr x) KS) /\
       (forall x, In x (sp_heads sp) -> In (VStr x) KS)) ->
    (forall x, In x (ip_nix pl) -> In (VStr x) KS) -> (forall x, In x (ip_outs pl) -> In (VStr x) KS) ->
    (forall np, In np (ip_next pl) -> dbound ct sz A L MCc n lg np = Some (nb np) /\ np_ok ct sz A L MCc n lg sg KS np /\
       nb_f sg nb np <= FM /\ (forall y, In y (np_reads np) -> In (VStr y) KS)) ->
    list_sum (map (nb_a sg nb) (ip_next pl)) <= TB ->
    length KS * CTM + list_sum (map (nb_r sg nb) (ip_next pl)) <= TB -> length (ip_outs pl) * CTM <= TB ->
    citick_go_ivm_c cp Po fuel ps inputs <= go_b pl (cp_strata cp) scs /\
    exists mf, mbd ct sz A L MCc sg KS mf /\ msorted mf /\
      (match Po, option_map (fun ch => rs_of (fact_rels inputs ++ ch)) (ps_dirty ps) with
       | Some P, Some D => run_strata_ivm fuel (cp_strata cp) D P (rm_add inputs (ps_map ps))
       | _, _ => run_strata_cp fuel (cp_strata cp) (option_map (fun ch => rs_of (fact_rels inputs ++ ch)) (ps_dirty ps)) (rm_add inputs (ps_map ps))
       end) = Some mf.
  Proof.
    intros cp Po fuel ps inputs scs pl Hps Hss HP Hdl Hin Hic HNI HNT Hl Hst Hnix Houts Hnp HTA HTR HTO.
    pose proof Hps as [Hkp _].
    assert (Hm : mbd ct sz A L MCc sg KS (rm_add inputs (ps_map ps)) /\ msorted (rm_add inputs (ps_map ps)))
      by (apply mbd_add; assumption).
    destruct Hm as [Hm Hms].
    assert (Fin : fbd FM inputs).
    { intros [fr fvs] Hf. destruct (Hin _ Hf) as [K [HA HZ]]. cbn [fst snd] in *. eapply Nat.le_trans; [| apply (HFM fr)].
      apply fsize_le; cbn [fst snd]; [exact HA | apply (name_le KS L HKL), K | exact HZ]. }
    assert (Irs : forall r, In r (fact_rels inputs) -> In (VStr r) KS).
    { intros r Hr. destruct (fact_rels_in inputs r Hr) as [f [Hf Ef]]. rewrite <- Ef. apply Hin, Hf. }
    assert (Lirs : length (fact_rels inputs) <= NI) by (eapply Nat.le_trans; [apply fact_rels_length | exact HNI]).
    (* the strata *)
    assert (Hstr : run_strata_cp_c fuel (cp_strata cp) (option_map (fun ch => rs_of (fact_rels inputs ++ ch)) (ps_dirty ps)) (rm_add inputs (ps_map ps))
                   <= 1 + list_sum (map (fun p => step_c ct sz A L MCc sg KS (fst (fst p)) (snd p)) (combine (cp_strata cp) scs)) /\
                   exists mf, run_strata_cp fuel (cp_strata cp) (option_map (fun ch => rs_of (fact_rels inputs ++ ch)) (ps_dirty ps)) (rm_add inputs (ps_map ps)) = Some mf /\
                     mbd ct sz A L MCc sg KS mf /\ msorted mf).
    { apply run_strata_cp_le; auto.
      destruct (ps_dirty ps) as [chp|] eqn:Ed; cbn [option_map]; [| exact I].
      apply rs_of_keys with (L := L); [exact HKL |]. intros x Hx. apply in_app_or in Hx as [Hx | Hx]; [apply Irs, Hx | apply (Hdl chp eq_refl), Hx]. }
    assert (Hstri : forall P D, Po = Some P -> option_map (fun ch => rs_of (fact_rels inputs ++ ch)) (ps_dirty ps) = Some D ->
                   run_strata_ivm_c fuel (cp_strata cp) D P (rm_add inputs (ps_map ps))
                   <= 1 + list_sum (map (fun p => step_c ct sz A L MCc sg KS (fst (fst p)) (snd p)) (combine (cp_strata cp) scs)) /\
                   exists mf, run_strata_ivm fuel (cp_strata cp) D P (rm_add inputs (ps_map ps)) = Some mf /\
                     mbd ct sz A L MCc sg KS mf /\ msorted mf).
    { intros P D HPo HD. apply run_strata_ivm_le; auto.
      destruct (ps_dirty ps) as [chp|] eqn:Ed; cbn [option_map] in HD; [| discriminate]. injection HD as <-.
      apply rs_of_keys with (L := L); [exact HKL |]. intros x Hx. apply in_app_or in Hx as [Hx | Hx]; [apply Irs, Hx | apply (Hdl chp eq_refl), Hx]. }
    (* the pieces before *)
    pose proof (fact_rels_c_le KS L HKL inputs (fun f Hf => proj1 (Hin f Hf))) as Cf.
    assert (Cf' : fact_rels_c inputs <= (NI + 1) * (3 + NI * (2 + L))) by (eapply Nat.le_trans; [exact Cf | apply Nat.mul_le_mono; nia]).
    pose proof (junk_c_le ct sz A L MCc sg KS HKL HMC pl ps Hps) as Cj.
    assert (Ho : forall f, In f inputs -> length (rm_get (ps_map ps) (VStr (fst f))) <= CTM /\ fbd FM (rm_get (ps_map ps) (VStr (fst f)))).
    { intros f Hf. pose proof Hps as [_ [_ [_ Hrel]]]. destruct (Hrel (fst f)) as [Hn _]. split; [pose proof (HCTM (fst f)); lia |].
      intros g Hg. pose proof (mbd_fbd ct sz A L MCc sg KS (ps_map ps) (fst f) Hps g Hg). pose proof (HFM (fst f)). lia. }
    pose proof (rm_add_c_le KS L HKL FM CTM inputs (ps_map ps) Hkp (fun f Hf => proj1 (Hin f Hf)) Fin Ho) as Ca.
    assert (Ca' : rm_add_c inputs (ps_map ps) <= 6 * (FM + 1) * LG * (NI + 1) + (NI + 1) * (L + 3) + 1 + NI * (2 * MCc + 1 + (CTM + 2) * (FM + 1))).
    { eapply Nat.le_trans; [exact Ca |].
      assert (6 * (FM + 1) * logk (length inputs) * (length inputs + 1) <= 6 * (FM + 1) * LG * (NI + 1))
        by (apply Nat.mul_le_mono; [apply Nat.mul_le_mono_l; apply Hlg; lia | lia]).
      assert ((length inputs + 1) * (L + 3) <= (NI + 1) * (L + 3)) by (apply Nat.mul_le_mono_r; lia).
      assert (length inputs * (2 * MC KS L + 1 + (CTM + 2) * (FM + 1)) <= NI * (2 * MCc + 1 + (CTM + 2) * (FM + 1)))
        by (apply Nat.mul_le_mono; lia).
      lia. }
    assert (Cd : match ps_dirty ps with Some ch => length (fact_rels inputs) + rs_of_c (fact_rels inputs ++ ch) | None => 1 end <=
                 NI + 1 + (NI + DL) * (1 + SM L KS)).
    { destruct (ps_dirty ps) as [chp|] eqn:Ed; [| lia]. destruct (Hdl chp eq_refl) as [Lc Kc].
      pose proof (rs_of_c_le KS L HKL (fact_rels inputs ++ chp)
                    ltac:(intros x Hx; apply in_app_or in Hx as [Hx | Hx]; [apply Irs, Hx | apply Kc, Hx])) as Cr.
      rewrite length_app in Cr.
      assert ((length (fact_rels inputs) + length chp) * (1 + SM L KS) <= (NI + DL) * (1 + SM L KS)) by (apply Nat.mul_le_mono_r; lia).
      lia. }
    (* the strata, either way, then what follows *)
    assert (Hfin : forall mf, mbd ct sz A L MCc sg KS mf -> msorted mf ->
              after_c cp Po ps inputs mf <= after_b ct sz A L MCc sg KS nb FM CTM LG DL NI pl).
    { intros mf Hmf Hsf.
      apply (after_c_le ct sz A L MCc n lg sg KS HKL Hz HMC nb FM CTM LG TB DL NI HFM HCTM Hlg cp Po ps inputs mf Hmf Hsf Hps HP
               (fun chp H => proj1 (Hdl chp H)) Hnix Houts (fun f Hf => proj1 (Hin f Hf)) HNI Hnp HTA HTR HTO). }
    unfold citick_go_ivm_c, go_b. fold pl.
    destruct Po as [P|]; destruct (option_map (fun ch => rs_of (fact_rels inputs ++ ch)) (ps_dirty ps)) as [D|] eqn:Eo.
    - destruct (Hstri P D eq_refl eq_refl) as [Cs [mf [Er [Hmf Hsf]]]]. rewrite Er.
      pose proof (Hfin mf Hmf Hsf). split; [lia |]. exists mf. split; [exact Hmf |]. split; [exact Hsf | reflexivity].
    - destruct Hstr as [Cs [mf [Er [Hmf Hsf]]]]. rewrite Er.
      pose proof (Hfin mf Hmf Hsf). split; [lia |]. exists mf. split; [exact Hmf |]. split; [exact Hsf | first [reflexivity | exact Er]].
    - destruct Hstr as [Cs [mf [Er [Hmf Hsf]]]]. rewrite Er.
      pose proof (Hfin mf Hmf Hsf). split; [lia |]. exists mf. split; [exact Hmf |]. split; [exact Hsf | first [reflexivity | exact Er]].
    - destruct Hstr as [Cs [mf [Er [Hmf Hsf]]]]. rewrite Er.
      pose proof (Hfin mf Hmf Hsf). split; [lia |]. exists mf. split; [exact Hmf |]. split; [exact Hsf | first [reflexivity | exact Er]].
  Qed.
End GoThm.
