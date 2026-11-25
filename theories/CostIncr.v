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

(** [Plan.itick_ok_c], the check an incremental tick makes: the input
    relations against the set of relations rules define ([cp_hset]). *)
Definition itick_cc (cp : cplan) (ps : pstate) (inputs : db) : nat :=
  2 + fact_rels_c inputs + list_sum (map (fun r => 2 + smem_c (VStr r) (cp_hset cp)) (fact_rels inputs)) +
  match ps_dirty ps with
  | None => 1 + list_sum (map (fun r => 2 + rfacts_c (ps_map ps) r) (ip_hs (cp_ip cp)))
  | Some _ => 1
  end.

Lemma rs_add_all_in : forall l s v, RSet.In v (rs_add_all l s) -> RSet.In v s \/ exists x, v = VStr x /\ In x l.
Proof.
  unfold rs_add_all. induction l as [|x l IH]; intros s v H; cbn [fold_left] in H; [left; exact H |].
  apply IH in H as [H | [y [-> Hy]]].
  - apply RSet.add_spec in H as [E | H]; [right; exists x; split; [exact E | left; reflexivity] | left; exact H].
  - right. exists y. split; [reflexivity | right; exact Hy].
Qed.

Lemma rs_of_card : forall l, RSet.cardinal (rs_of l) <= length l.
Proof.
  intros l. replace (length l) with (length (map VStr l)) by apply length_map. apply scard_keys. intros k Hk.
  unfold rs_of in Hk. apply rs_add_all_in in Hk as [Hk | [x [-> Hx]]]; [apply RSet.empty_spec in Hk; contradiction |].
  apply in_map, Hx.
Qed.

Definition junk_c (pl : iplan) (ps : pstate) : nat :=
  match ps_dirty ps with
  | None =>
      all_c (ps_map ps) +
      list_sum (map (fun r => 2 + mem_c r (ip_nh pl) + rfacts_c (ps_map ps) r)
                    (RMap.fold (fun k _ acc => match k with VStr r => r :: acc | _ => acc end) (ps_map ps) []))
  | Some _ => 1
  end.

Definition itick_ok_c (pl : iplan) (ps : pstate) (inputs : db) : nat :=
  2 + fact_rels_c inputs + list_sum (map (fun r => 2 + mem_c r (ip_hs pl) + mem_c r (ip_nh pl)) (fact_rels inputs)) +
  match ps_dirty ps with
  | None => 1 + list_sum (map (fun r => 2 + rfacts_c (ps_map ps) r) (ip_hs pl))
  | Some _ => 1
  end.

Definition rs_of_c (l : list rel) : nat := rs_add_all_c l RSet.empty.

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
  | Some P, Some D => ds_of_c (cp_rd cp) D + run_strata_ivm_r_c fuel (cp_rd cp) 0 (cp_strata cp) (ds_of (cp_rd cp) D) D P m
  | _, _ => run_strata_cp_c fuel (cp_strata cp) (option_map (fun ch => rs_of (irs ++ ch)) (ps_dirty ps)) m
  end +
  (* the final map: the strata's, as [run_strata_ivm] computes it
     ([run_strata_ivm_r_top]: the same map with the readers table) *)
  match (match Po, option_map (fun ch => rs_of (irs ++ ch)) (ps_dirty ps) with
         | Some P, Some D => run_strata_ivm fuel (cp_strata cp) D P m []
         | _, _ => run_strata_cp fuel (cp_strata cp) (option_map (fun ch => rs_of (irs ++ ch)) (ps_dirty ps)) m
         end) with
  | Some mf => after_c cp Po ps inputs mf
  | None => 0
  end.

(** The full tick is not costed: a sandbox only takes the incremental path. *)
Definition citick_ivm_c (cp : cplan) (Po : option rmap) (fuel : nat) (ps : pstate) (inputs : db) : nat :=
  itick_cc cp ps inputs + if Plan.itick_ok_c cp ps inputs then citick_go_ivm_c cp Po fuel ps inputs + 2 else 0.

(** With the plan's readers table and compiled next step what [cplan_of]
    makes them, the incremental tick computes what it did by relation
    names and with the next step interpreted ([run_strata_ivm_r_top],
    [next_step_qc_eq]); the costs above are the compiled ones
    ([CostNext.outs_c]). *)
Lemma citick_go_ivm_o : forall cp Po fuel ps inputs,
  cp_rd cp = readers_of (cp_strata cp) -> cp_next cp = map cnplan_of (ip_next (cp_ip cp)) ->
  citick_go_ivm cp Po fuel ps inputs =
  let pl := cp_ip cp in
  let irs := fact_rels inputs in
  let junk := junk_of pl ps in
  let m := rm_add inputs (ps_map ps) in
  let dirty := option_map (fun ch => rs_of (irs ++ ch)) (ps_dirty ps) in
  match (match Po, dirty with
         | Some P, Some D => run_strata_ivm fuel (cp_strata cp) D P m []
         | _, _ => run_strata_cp fuel (cp_strata cp) dirty m
         end) with
  | Some mf =>
      let m1 := rm_index (ip_nix pl) mf in
      let '(m2, ad, rm, ch) := next_step_q (nskip Po ps mf) m1 (ip_next pl) m1 in
      Some (mk_pst (rm_clear (junk ++ irs) m2) (Some (junk ++ ch ++ irs)), norm ad,
            norm (flat_map (rfacts (ps_map ps)) junk ++ rm), norm (flat_map (rfacts mf) (ip_outs pl)), mf)
  | None => None
  end.
Proof.
  intros cp Po fuel ps inputs Hrd Hnx. unfold citick_go_ivm. cbv zeta. rewrite Hrd, Hnx.
  destruct Po as [P|]; destruct (option_map (fun ch => rs_of (fact_rels inputs ++ ch)) (ps_dirty ps)) as [D|];
    try rewrite run_strata_ivm_r_top;
    (match goal with |- match ?e with Some _ => _ | None => _ end = _ => destruct e as [mf|] end);
    try reflexivity; rewrite next_step_qc_eq; reflexivity.
Qed.

Definition ist_start_c (i : ist) : nat :=
  match ist_c i with
  | CNone | CIx _ _ => 3 + sorted_c (ist_db i) + db_okb_c (decls (ist_prog i)) (ist_db i) + build_rmap_c (ist_db i)
  | _ => 1
  end.

Definition apply_delta_c (s adds dels : db) : nat := fresh_c s dels + merge_c adds (fresh s dels).

(** A tick on names (a sandbox's ticks: [ist_ids] off, so nothing is
    carried on ids). *)
Definition ist_tick_c (i : ist) (inputs : db) : nat :=
  db_okb_c (decls (ist_prog i)) inputs + 1 +
  match ist_c i with
  | CId _ _ _ _ _ => 0
  | _ =>
      match ist_start i with
      | Some (ps, Po) =>
          ist_start_c i + citick_ivm_c (ist_cplan i) Po (ist_fuel i) ps inputs +
          match citick_ivm (ist_cplan i) Po (ist_fuel i) ps inputs with
          | Some (_, adds, dels, _, _) => apply_delta_c (ist_db i) adds dels + 1
          | None => 0
          end
      | None => 0
      end
  end.

(** The path a sandboxed server takes. *)
Definition fast_path (i : ist) (inputs : db) : bool :=
  db_okb (decls (ist_prog i)) inputs &&
  match ist_c i with
  | CId _ _ _ _ _ => false
  | _ => match ist_start i with Some (ps, _) => itick_ok (cp_ip (ist_cplan i)) ps inputs | None => false end
  end.

Definition fast_path_c (i : ist) (inputs : db) : nat :=
  db_okb_c (decls (ist_prog i)) inputs + 1 +
  if db_okb (decls (ist_prog i)) inputs then
    ist_start_c i + match ist_start i with Some (ps, _) => itick_ok_c (cp_ip (ist_cplan i)) ps inputs | None => 0 end + 1
  else 0.

(** With [ids] off, a tick on names carries its [pstate]. *)
Lemma ist_carry_off : forall ic ps P, ist_carry false ic ps P = COld ps P.
Proof.
  intros ic ps P. unfold ist_carry. destruct (ps_dirty ps); [| reflexivity].
  rewrite andb_false_r. reflexivity.
Qed.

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
    intros l H. unfold rs_of_c. apply (rs_add_all_c_le L (MC KS L) KS HKL (le_n _) l RSet.empty (skeys_in_empty KS) H).
  Qed.

  Lemma rs_of_keys : forall (l : list rel), (forall x, In x l -> In (VStr x) KS) -> skeys_in KS (rs_of l).
  Proof. intros l H. apply (rs_add_all_c_le L (MC KS L) KS HKL (le_n _) l RSet.empty (skeys_in_empty KS) H). Qed.

  Lemma vmap_fold_rels : forall (m : rmap) r,
    In r (RMap.fold (fun k _ acc => match k with VStr r => r :: acc | _ => acc end) m []) -> RMap.In (VStr r) m.
  Proof.
    intros m r. rewrite RMap.fold_1.
    assert (G : forall l acc, In r (fold_left (fun (a : list rel) (p : value * rentry) => match fst p with VStr r0 => r0 :: a | _ => a end) l acc) ->
                In r acc \/ exists e, In (VStr r, e) l).
    { induction l as [|[k e] l IH]; intros acc Hin; cbn [fold_left] in Hin; [left; exact Hin |].
      destruct (IH _ Hin) as [H | [e' H]]; [| right; exists e'; right; exact H].
      cbn [fst] in H. destruct k; try (left; exact H).
      destruct H as [<- | H]; [right; exists e; left; reflexivity | left; exact H]. }
    intros Hin. destruct (G _ [] Hin) as [[] | [e He]].
    apply RMapF.elements_in_iff. exists e. apply InA_alt. exists (VStr r, e). split; [reflexivity | exact He].
  Qed.

  Lemma vmap_fold_length : forall (m : rmap),
    length (RMap.fold (fun k _ acc => match k with VStr r => r :: acc | _ => acc end) m []) <= RMap.cardinal m.
  Proof.
    intros m. rewrite RMap.fold_1, RMap.cardinal_1.
    assert (G : forall l acc, length (fold_left (fun (a : list rel) (p : value * rentry) => match fst p with VStr r0 => r0 :: a | _ => a end) l acc) <=
                length acc + length l).
    { induction l as [|[k e] l IH]; intros acc; cbn [fold_left length]; [lia |].
      specialize (IH (match fst (k, e) with VStr r0 => r0 :: acc | _ => acc end)). cbn [fst] in IH |- *.
      destruct k; cbn [length] in *; lia. }
    specialize (G (RMap.elements m) []). cbn in G. exact G.
  Qed.
End Pieces.

(** ** Adding facts to a map within its bounds *)

Section MapAdd2.
  Variable ct sz : rel -> bexp.
  Variable kz : rel -> list (list nat).
  Variable cols : rel -> nat -> shape.
  Variables A L MCc : nat.
  Variable sg : nat -> nat.
  Variable KS : list value.
  Hypothesis HKL : forall k, In k KS -> vsize k <= L.

  (** Adding [nd]: a relation then has its old facts and [nd]'s, within its
      bounds when they are. *)
  Lemma mbd_add : forall (nd : db) m, mbd ct sz A L MCc sg KS m -> msorted m ->
    (forall f, In f nd -> In (VStr (fst f)) KS /\ length (snd f) <= A /\ vlsize (snd f) <= beval sg (sz (fst f))) ->
    (forall r, length (rm_get m (VStr r)) + length (filter (fun f => String.eqb (fst f) r) nd) <= beval sg (ct r)) ->
    mbd ct sz A L MCc sg KS (rm_add nd m) /\ msorted (rm_add nd m).
  Proof.
    intros nd m Hm Hs Hnd Hc. pose proof Hm as [Hk [W [HMC Hrel]]].
    split; [| apply msorted_add, Hs].
    split; [apply keys_in_add_facts; [exact Hk | intros f Hf; apply Hnd, Hf] |].
    split; [apply rm_wfs_add, W |]. split; [exact HMC |].
    intros r. destruct (rm_add_count nd m r (Hs r)) as [_ Lc]. split; [specialize (Hc r); lia |].
    intros [fr fvs] Hf. apply in_rm_add in Hf; [| exact (rm_wfs_wf _ W)]. destruct Hf as [Hf | [Hf Ef]].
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
  Variable kz : rel -> list (list nat).
  Variable cols : rel -> nat -> shape.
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
      list_sum (map (fun y => 4 + 2 * MCc + (beval sg (ct y) + 1) * (FR sz L sg y + 1)) (np_reads np)).
  Proof.
    intros P chp mf np DL Hm HP Hd Kx Hr. unfold skip_c.
    destruct (np_mode np); [lia | lia |].
    pose proof (mem_c_le (np_rel np) chp). pose proof (name_le KS L HKL _ Kx).
    assert (length chp * (2 + String.length (np_rel np)) <= DL * (2 + L)) by (apply Nat.mul_le_mono; lia).
    assert (list_sum (map (fun y => 2 + rm_get_c mf (VStr y) + rm_get_c P (VStr y) + facts_eqb_c (rm_get mf (VStr y)) (rm_get P (VStr y))) (np_reads np))
            <= list_sum (map (fun y => 4 + 2 * MCc + (beval sg (ct y) + 1) * (FR sz L sg y + 1)) (np_reads np))).
    { apply list_sum_le. intros y Hy. pose proof Hm as [Hk _]. pose proof HP as [HkP _].
      pose proof (rm_get_c_le KS L mf (VStr y) Hk (HKL _ (Hr y Hy))). pose proof (rm_get_c_le KS L P (VStr y) HkP (HKL _ (Hr y Hy))).
      pose proof (facts_eqb_c_le _ _ (rm_get P (VStr y)) (mbd_fbd ct sz A L MCc sg KS mf y Hm)) as He.
      pose proof Hm as [_ [_ [_ Hrel]]]. destruct (Hrel y) as [Hn _].
      assert ((length (rm_get mf (VStr y)) + 1) * (FR sz L sg y + 1) <= (beval sg (ct y) + 1) * (FR sz L sg y + 1))
        by (apply Nat.mul_le_mono_r; lia).
      unfold MC in *. lia. }
    lia.
  Qed.
End After.

Section AfterThm.
  Variable ct sz : rel -> bexp.
  Variable kz : rel -> list (list nat).
  Variable cols : rel -> nat -> shape.
  Variable dm : rel -> nat -> bexp.
  Variables A L MCc n : nat.
  Variable lg : bexp.
  Variable sg : nat -> nat.
  Variable KS : list value.
  Hypothesis HKL : forall k, In k KS -> vsize k <= L.
  Hypothesis Hz : forall x, bfresh n (sz x) = true.
  Hypothesis Hcsf : forall x k, sfresh n (cols x k) = true.
  Hypothesis HMC : MC KS L <= MCc.
  Variable nb : nplan -> bexp * bexp * bexp * bexp.
  Variables FM CTM LG TB DL NI : nat.
  (** The next step's facts, and the outputs' facts, within [FD] and [FO]. *)
  Variables FD FO : nat.
  Hypothesis HFM : forall r, FR sz L sg r <= FM.
  Hypothesis HCTM : forall r, beval sg (ct r) <= CTM.
  Hypothesis Hlg : forall k, k <= TB -> logk k <= LG.

  Definition SKB (np : nplan) : nat :=
    3 + DL * (2 + L) + list_sum (map (fun y => 4 + 2 * MCc + (beval sg (ct y) + 1) * (FR sz L sg y + 1)) (np_reads np)).

  Definition after_b (pl : iplan) : nat :=
    let nps := ip_next pl in
    let NA := list_sum (map (nb_a sg nb) nps) in
    let NR := list_sum (map (nb_r sg nb) nps) in
    (1 + list_sum (map (fun r => 2 * MCc + 3 * (beval sg (ct r) + 1) * (FR sz L sg r + 6)) (ip_nix pl))) +
    (1 + list_sum (map (fun np => SKB np + nb_c ct MCc sg nb np) nps)) +
    length KS + (1 + (length KS + NI) * (MCc + 1)) + length KS + length nps + 2 +
    6 * (FD + 1) * LG * (NA + 1) +
    1 + 6 * (FD + 1) * LG * (NR + 1) +
    (1 + list_sum (map (fun r => MCc + 1 + beval sg (ct r)) (ip_outs pl))) +
    6 * (FO + 1) * LG * (list_sum (map (fun r => beval sg (ct r)) (ip_outs pl)) + 1).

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
    assert (Hl : length (RMap.fold (fun k _ acc => match k with VStr r => r :: acc | _ => acc end) (ps_map ps) []) <= length KS)
      by (eapply Nat.le_trans; [apply vmap_fold_length | apply card_keys, Hk]).
    assert (list_sum (map (fun r => 2 + mem_c r (ip_nh pl) + rfacts_c (ps_map ps) r)
              (RMap.fold (fun k _ acc => match k with VStr r => r :: acc | _ => acc end) (ps_map ps) [])) <=
            length (RMap.fold (fun k _ acc => match k with VStr r => r :: acc | _ => acc end) (ps_map ps) []) *
              (4 + length (ip_nh pl) * (2 + L) + MCc)).
    { apply list_sum_mul_le. intros r Hr. pose proof (vmap_fold_rels _ r Hr) as Hin. apply Hk in Hin.
      pose proof (mem_c_le r (ip_nh pl)). pose proof (name_le KS L HKL r Hin).
      pose proof (rm_get_c_le KS L (ps_map ps) (VStr r) Hk (HKL _ Hin)). unfold rfacts_c.
      assert (length (ip_nh pl) * (2 + String.length r) <= length (ip_nh pl) * (2 + L)) by (apply Nat.mul_le_mono_l; lia).
      lia. }
    assert (length (RMap.fold (fun k _ acc => match k with VStr r => r :: acc | _ => acc end) (ps_map ps) []) *
              (4 + length (ip_nh pl) * (2 + L) + MCc) <= length KS * (4 + length (ip_nh pl) * (2 + L) + MCc))
      by (apply Nat.mul_le_mono_r; exact Hl).
    lia.
  Qed.
  Lemma next_steps_wfs : forall (q : nplan -> bool) (m : rmap) (nps : list nplan) (st : rmap * db * db * list rel), rm_wfs (fst (fst (fst st))) ->
    rm_wfs (fst (fst (fst (fold_left (fun st np => if q np then st else next_one m st np) nps st)))).
  Proof.
    intros q m. induction nps as [|np nps IH]; intros st H; cbn [fold_left]; [exact H |]. apply IH.
    destruct (q np); [exact H |]. destruct st as [[[acc ad] rm] ch]. unfold next_one.
    destruct (rel_delta m np) as [x y]. destruct (nonempty x || nonempty y); cbn [fst] in *; [apply rm_wfs_set, H | exact H].
  Qed.

  Theorem after_c_le : forall cp Po ps (inputs : db) mf,
    mbd ct sz A L MCc sg KS mf -> msorted mf -> kfun kz mf -> cfits cols sg mf -> dfits dm sg mf -> mbd ct sz A L MCc sg KS (ps_map ps) ->
    (forall P, Po = Some P -> mbd ct sz A L MCc sg KS P /\ msorted P) ->
    (forall chp, ps_dirty ps = Some chp -> length chp <= DL) -> junk_of (cp_ip cp) ps = [] ->
    (forall x, In x (ip_nix (cp_ip cp)) -> In (VStr x) KS) -> (forall x, In x (ip_outs (cp_ip cp)) -> In (VStr x) KS) ->
    (forall r, In r (ip_outs (cp_ip cp)) -> FR sz L sg r <= FO) ->
    (forall f, In f inputs -> In (VStr (fst f)) KS) -> length inputs <= NI ->
    (forall np, In np (ip_next (cp_ip cp)) -> dbound ct sz kz cols dm A L MCc n lg np = Some (nb np) /\ np_ok ct sz kz cols dm A L MCc n lg sg KS np /\
       nb_f sg nb np <= FD /\ (forall y, In y (np_reads np) -> In (VStr y) KS)) ->
    list_sum (map (nb_a sg nb) (ip_next (cp_ip cp))) <= TB ->
    list_sum (map (nb_r sg nb) (ip_next (cp_ip cp))) <= TB -> list_sum (map (fun r => beval sg (ct r)) (ip_outs (cp_ip cp))) <= TB ->
    after_c cp Po ps inputs mf <= after_b (cp_ip cp) /\
    let pl := cp_ip cp in
    let '(m2, ad, rm, ch) := next_step_q (nskip Po ps mf) (rm_index (ip_nix pl) mf) (ip_next pl) (rm_index (ip_nix pl) mf) in
    keys_in KS (rm_clear (junk_of pl ps ++ fact_rels inputs) m2) /\ rm_wfs (rm_clear (junk_of pl ps ++ fact_rels inputs) m2) /\
    msorted (rm_clear (junk_of pl ps ++ fact_rels inputs) m2) /\
    (forall r, ~ In r (map np_rel (ip_next pl)) ->
       rm_get (rm_clear (junk_of pl ps ++ fact_rels inputs) m2) (VStr r) = [] \/
       rm_get (rm_clear (junk_of pl ps ++ fact_rels inputs) m2) (VStr r) = rm_get mf (VStr r)) /\
    length (junk_of pl ps ++ ch ++ fact_rels inputs) <= length KS + length (ip_next pl) + NI /\
    length (norm ad) <= list_sum (map (nb_a sg nb) (ip_next pl)) /\ fbd FD (norm ad) /\
    length (norm (flat_map (rfacts (ps_map ps)) (junk_of pl ps) ++ rm)) <= list_sum (map (nb_r sg nb) (ip_next pl)) /\
    fbd FD (norm (flat_map (rfacts (ps_map ps)) (junk_of pl ps) ++ rm)).
  Proof.
    intros cp Po ps inputs mf Hmf Hsf Hkfm Hcfm Hdfm Hps HP Hdl Hjk Hnix Houts HFO Hin HNI Hnp HTA HTR HTO.
    set (pl := cp_ip cp) in *.
    set (m1 := rm_index (ip_nix pl) mf).
    assert (Hm1 : mbd ct sz A L MCc sg KS m1) by (apply mbd_index, Hmf).
    assert (Hs1 : msorted m1) by (apply msorted_index, Hsf).
    pose proof Hm1 as [Hk1 _]. pose proof Hps as [Hkp _]. pose proof Hmf as [Hkf _].
    destruct (next_steps_le ct sz kz cols dm A L MCc n lg sg KS HKL Hz Hcsf nb (nskip Po ps mf) (nskip_c Po ps mf) m1 (ip_next pl) m1 [] [] [] FD
                (fun np H0 => let '(conj a (conj b (conj c _))) := Hnp np H0 in conj a (conj b c)) Hm1 Hs1 (kfun_index kz (ip_nix pl) mf Hkfm) (cfits_index cols sg (ip_nix pl) mf Hcfm) (dfits_index dm sg (ip_nix pl) mf Hdfm) Hk1) as [Cn Rn].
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
    assert (W2 : rm_wfs m2).
    { pose proof (next_steps_wfs (nskip Po ps mf) m1 (ip_next pl) (m1, @nil fact, @nil fact, @nil rel) (proj1 (proj2 Hm1))) as H.
      fold res in H. rewrite Ens in H. exact H. }
    assert (Hm2s : msorted m2).
    { pose proof (next_steps_sorted (nskip Po ps mf) m1 (ip_next pl) (m1, @nil fact, @nil fact, @nil rel) Hs1 Hs1) as H.
      fold res in H. rewrite Ens in H. exact H. }
    destruct (junk_props pl ps Hkp) as [Jk Jl].
    assert (Irs : forall r, In r (fact_rels inputs) -> In (VStr r) KS).
    { intros r Hr. destruct (fact_rels_in inputs r Hr) as [f [Hf Ef]]. rewrite <- Ef. apply Hin, Hf. }
    assert (Lirs : length (fact_rels inputs) <= NI) by (eapply Nat.le_trans; [apply fact_rels_length | exact HNI]).
    assert (Hjr : forall r, In r (junk_of pl ps ++ fact_rels inputs) -> In (VStr r) KS)
      by (intros r Hr; apply in_app_or in Hr as [Hr | Hr]; [apply Jk, Hr | apply Irs, Hr]).
    (* no relation is junk *)
    assert (Ljf : length (flat_map (rfacts (ps_map ps)) (junk_of pl ps)) = 0) by (rewrite Hjk; reflexivity).
    assert (Fjf : fbd FD (flat_map (rfacts (ps_map ps)) (junk_of pl ps))) by (rewrite Hjk; intros f []).
    assert (Fad : fbd FD ad) by (intros f Hf; destruct (Fa f Hf) as [[] | H]; exact H).
    assert (Frm : fbd FD rm) by (intros f Hf; destruct (Fr f Hf) as [[] | H]; exact H).
    assert (Fdl : fbd FD (flat_map (rfacts (ps_map ps)) (junk_of pl ps) ++ rm)) by (apply fbd_app; assumption).
    (* outputs *)
    assert (Lo : length (flat_map (rfacts mf) (ip_outs pl)) <= list_sum (map (fun r => beval sg (ct r)) (ip_outs pl))).
    { rewrite length_flat_map. apply list_sum_le. intros r Hr. pose proof Hmf as [_ [_ [_ Hrel]]].
      destruct (Hrel r) as [Hn _]. unfold rfacts. exact Hn. }
    assert (Fo : fbd FO (flat_map (rfacts mf) (ip_outs pl))).
    { intros f Hf. apply in_flat_map in Hf as [r [Hr Hf]]. pose proof (mbd_fbd ct sz A L MCc sg KS mf r Hmf f Hf).
      pose proof (HFO r Hr). lia. }
    split.
    - (* the cost *)
      unfold after_c, after_b. fold pl. fold m1. unfold next_step_q. fold res. rewrite Ens. cbv beta iota.
      pose proof (rm_index_c_le' ct sz A L MCc sg KS HKL (ip_nix pl) mf Hmf Hnix) as Ci.
      pose proof (rm_clear_c_le' L MCc KS HKL HMC (junk_of pl ps ++ fact_rels inputs) m2 K2 Hjr) as Cc.
      rewrite length_app in Cc.
      assert (length (junk_of pl ps) + length (fact_rels inputs) <= length KS + NI) by lia.
      assert ((length (junk_of pl ps) + length (fact_rels inputs)) * (MCc + 1) <= (length KS + NI) * (MCc + 1)) by (apply Nat.mul_le_mono_r; lia).
      pose proof (norm_c_le FD ad Fad) as Na.
      assert (6 * (FD + 1) * logk (length ad) * (length ad + 1) <= 6 * (FD + 1) * LG * (list_sum (map (nb_a sg nb) (ip_next pl)) + 1))
        by (apply Nat.mul_le_mono; [apply Nat.mul_le_mono_l; apply Hlg; lia | lia]).
      assert (Cj : 1 + list_sum (map (fun r => rfacts_c (ps_map ps) r + length (rfacts (ps_map ps) r)) (junk_of pl ps)) = 1)
        by (rewrite Hjk; reflexivity).
      pose proof (norm_c_le FD _ Fdl) as Nd. rewrite length_app, Ljf in Nd. cbn [Nat.add] in Nd.
      assert (6 * (FD + 1) * logk (length rm) * (length rm + 1) <=
              6 * (FD + 1) * LG * (list_sum (map (nb_r sg nb) (ip_next pl)) + 1))
        by (apply Nat.mul_le_mono; [apply Nat.mul_le_mono_l; apply Hlg; lia | lia]).
      assert (Co : 1 + list_sum (map (fun r => rfacts_c mf r + length (rfacts mf r)) (ip_outs pl)) <=
                   1 + list_sum (map (fun r => MCc + 1 + beval sg (ct r)) (ip_outs pl))).
      { apply Nat.add_le_mono_l. apply list_sum_le. intros r Hr.
        pose proof (rm_get_c_le KS L mf (VStr r) Hkf (HKL _ (Houts r Hr))). unfold rfacts_c, rfacts.
        pose proof Hmf as [_ [_ [_ Hrel]]]. destruct (Hrel r) as [Hn _]. lia. }
      pose proof (norm_c_le FO _ Fo) as No.
      assert (6 * (FO + 1) * logk (length (flat_map (rfacts mf) (ip_outs pl))) * (length (flat_map (rfacts mf) (ip_outs pl)) + 1) <=
              6 * (FO + 1) * LG * (list_sum (map (fun r => beval sg (ct r)) (ip_outs pl)) + 1))
        by (apply Nat.mul_le_mono; [apply Nat.mul_le_mono_l; apply Hlg; lia | lia]).
      assert (Ljl : length (junk_of pl ps) = 0) by (rewrite Hjk; reflexivity).
      rewrite Ljl in *.
      unfold FR in *. lia.
    - cbv zeta. fold pl. fold m1.
      split; [apply keys_in_clear; assumption |]. split; [apply rm_wfs_clear, W2 |]. split; [apply msorted_clear, Hm2s |].
      split.
      + intros r Hr. rewrite rm_get_clear. destruct (mem r (junk_of pl ps ++ fact_rels inputs)); [left; reflexivity | right].
        pose proof (next_steps_other (nskip Po ps mf) m1 (ip_next pl) (m1, @nil fact, @nil fact, @nil rel) r Hr) as H.
        fold res in H. rewrite Ens in H. cbn [fst] in H. rewrite H. unfold m1. apply rm_get_index.
      + rewrite !length_app. split; [lia |]. split; [eapply Nat.le_trans; [apply norm_length | lia] |].
        split; [apply norm_fbd, Fad |]. split; [eapply Nat.le_trans; [apply norm_length | rewrite length_app, Ljf; lia] |].
        apply norm_fbd, Fdl.
  Qed.
End AfterThm.

(** Keys hold on a map with facts added when they hold on what it ends up with. *)
Lemma kfun_add_in : forall kz nd m, rm_wfs m ->
  (forall r K f g, In K (kz r) -> (In f (rm_get m (VStr r)) \/ (In f nd /\ fst f = r)) ->
     (In g (rm_get m (VStr r)) \/ (In g nd /\ fst g = r)) -> kproj K (snd f) = kproj K (snd g) -> f = g) ->
  kfun kz (rm_add nd m).
Proof.
  intros kz nd m W H r K f g HK Hf Hg. apply in_rm_add in Hf; [| exact (rm_wfs_wf _ W)]. apply in_rm_add in Hg; [| exact (rm_wfs_wf _ W)].
  apply (H r K f g HK Hf Hg).
Qed.

Section GoThm.
  Variable ct sz : rel -> bexp.
  Variable kz : rel -> list (list nat).
  Variable cols : rel -> nat -> shape.
  Variable dm : rel -> nat -> bexp.
  Variables A L MCc n : nat.
  Variable lg : bexp.
  Variable sg : nat -> nat.
  Variable KS : list value.
  Hypothesis HKL : forall k, In k KS -> vsize k <= L.
  Hypothesis Hz : forall x, bfresh n (sz x) = true.
  Hypothesis Hcsf : forall x k, sfresh n (cols x k) = true.
  Hypothesis HMC : MC KS L <= MCc.
  Variable nb : nplan -> bexp * bexp * bexp * bexp.
  Variables FM CTM LG TB DL NI : nat.
  (** The inputs' facts, the next step's and the outputs', within [FI], [FD], [FO]. *)
  Variables FI FD FO : nat.
  Hypothesis HFM : forall r, FR sz L sg r <= FM.
  Hypothesis HCTM : forall r, beval sg (ct r) <= CTM.
  Hypothesis Hlg : forall k, k <= TB -> logk k <= LG.

  Definition go_b (pl : iplan) (sps : list (splan * list prule)) (scs : list nat) : nat :=
    (NI + 1) * (3 + NI * (2 + L)) +
    (1 + (2 * length KS + 1) + length KS * (4 + length (ip_nh pl) * (2 + L) + MCc)) +
    (6 * (FI + 1) * LG * (NI + 1) + (NI + 1) * (L + 3) + 1 + NI * (2 * MCc + 1 + 2 * (FI + 1))) +
    (NI + 1 + (NI + DL) * (1 + SM L KS)) +
    (dsof_b L KS (length sps) (rdn sps) +
     (1 + list_sum (map (fun p => step_rc ct sz L MCc sg KS (length sps) (rdn sps) (fst (fst p)) (snd p)) (combine sps scs)))) +
    after_b ct sz L MCc sg KS nb LG DL NI FD FO pl.

  Theorem citick_go_ivm_le : forall cp Po fuel ps (inputs : db) scs,
    let pl := cp_ip cp in
    mbd ct sz A L MCc sg KS (ps_map ps) -> msorted (ps_map ps) ->
    (forall r K f g, In K (kz r) -> (In f (rm_get (ps_map ps) (VStr r)) \/ (In f inputs /\ fst f = r)) ->
       (In g (rm_get (ps_map ps) (VStr r)) \/ (In g inputs /\ fst g = r)) -> kproj K (snd f) = kproj K (snd g) -> f = g) ->
    cfits cols sg (ps_map ps) -> (forall f, In f inputs -> forall k v, nth_error (snd f) k = Some v -> fits sg v (cols (fst f) k)) ->
    dfits dm sg (rm_add inputs (ps_map ps)) ->
    (forall P, Po = Some P -> mbd ct sz A L MCc sg KS P /\ msorted P) ->
    (forall chp, ps_dirty ps = Some chp -> length chp <= DL /\ forall x, In x chp -> In (VStr x) KS) -> junk_of pl ps = [] ->
    (forall f, In f inputs -> In (VStr (fst f)) KS /\ length (snd f) <= A /\ vlsize (snd f) <= beval sg (sz (fst f))) ->
    fbd FI inputs -> (forall f, In f inputs -> rm_get (ps_map ps) (VStr (fst f)) = []) ->
    (forall r, length (rm_get (ps_map ps) (VStr r)) + length (filter (fun f => String.eqb (fst f) r) inputs) <= beval sg (ct r)) ->
    length inputs <= NI -> NI <= TB ->
    length scs = length (cp_strata cp) -> cp_rd cp = readers_of (cp_strata cp) ->
    (forall i sp prs sc, nth_error (cp_strata cp) i = Some (sp, prs) -> nth_error scs i = Some sc ->
       stratum_ok ct sz kz cols dm A L MCc sg KS fuel sp prs sc /\ (forall x, In x (sp_reads sp) -> In (VStr x) KS) /\
       (forall x, In x (sp_heads sp) -> In (VStr x) KS)) ->
    (forall x, In x (ip_nix pl) -> In (VStr x) KS) -> (forall x, In x (ip_outs pl) -> In (VStr x) KS) ->
    (forall r, In r (ip_outs pl) -> FR sz L sg r <= FO) ->
    (forall np, In np (ip_next pl) -> dbound ct sz kz cols dm A L MCc n lg np = Some (nb np) /\ np_ok ct sz kz cols dm A L MCc n lg sg KS np /\
       nb_f sg nb np <= FD /\ (forall y, In y (np_reads np) -> In (VStr y) KS)) ->
    list_sum (map (nb_a sg nb) (ip_next pl)) <= TB ->
    list_sum (map (nb_r sg nb) (ip_next pl)) <= TB -> list_sum (map (fun r => beval sg (ct r)) (ip_outs pl)) <= TB ->
    citick_go_ivm_c cp Po fuel ps inputs <= go_b pl (cp_strata cp) scs /\
    exists mf, mbd ct sz A L MCc sg KS mf /\ msorted mf /\ kfun kz mf /\ cfits cols sg mf /\ dfits dm sg mf /\
      (match Po, option_map (fun ch => rs_of (fact_rels inputs ++ ch)) (ps_dirty ps) with
       | Some P, Some D => run_strata_ivm fuel (cp_strata cp) D P (rm_add inputs (ps_map ps)) []
       | _, _ => run_strata_cp fuel (cp_strata cp) (option_map (fun ch => rs_of (fact_rels inputs ++ ch)) (ps_dirty ps)) (rm_add inputs (ps_map ps))
       end) = Some mf.
  Proof.
    intros cp Po fuel ps inputs scs pl Hps Hss Hkin Hcfp Hcin Hdm HP Hdl Hjk Hin Fin HFE Hic HNI HNT Hl Hrdm Hst Hnix Houts HFO Hnp HTA HTR HTO.
    pose proof Hps as [Hkp _].
    assert (Hm : mbd ct sz A L MCc sg KS (rm_add inputs (ps_map ps)) /\ msorted (rm_add inputs (ps_map ps)))
      by (apply mbd_add; assumption).
    destruct Hm as [Hm Hms].
    assert (Hkm : kfun kz (rm_add inputs (ps_map ps))) by (apply kfun_add_in; [exact (proj1 (proj2 Hps)) | exact Hkin]).
    assert (Hcm : cfits cols sg (rm_add inputs (ps_map ps))) by (apply cfits_add; [exact (proj1 (proj2 Hps)) | exact Hcfp | exact Hcin]).
    assert (Irs : forall r, In r (fact_rels inputs) -> In (VStr r) KS).
    { intros r Hr. destruct (fact_rels_in inputs r Hr) as [f [Hf Ef]]. rewrite <- Ef. apply Hin, Hf. }
    assert (Lirs : length (fact_rels inputs) <= NI) by (eapply Nat.le_trans; [apply fact_rels_length | exact HNI]).
    (* the strata *)
    assert (Hstr : run_strata_cp_c fuel (cp_strata cp) (option_map (fun ch => rs_of (fact_rels inputs ++ ch)) (ps_dirty ps)) (rm_add inputs (ps_map ps))
                   <= 1 + list_sum (map (fun p => step_c ct sz L MCc sg KS (fst (fst p)) (snd p)) (combine (cp_strata cp) scs)) /\
                   exists mf, run_strata_cp fuel (cp_strata cp) (option_map (fun ch => rs_of (fact_rels inputs ++ ch)) (ps_dirty ps)) (rm_add inputs (ps_map ps)) = Some mf /\
                     mbd ct sz A L MCc sg KS mf /\ msorted mf /\ kfun kz mf /\ cfits cols sg mf /\ dfits dm sg mf).
    { apply run_strata_cp_le; auto.
      destruct (ps_dirty ps) as [chp|] eqn:Ed; cbn [option_map]; [| exact I].
      apply rs_of_keys with (L := L); [exact HKL |]. intros x Hx. apply in_app_or in Hx as [Hx | Hx]; [apply Irs, Hx | apply (Hdl chp eq_refl), Hx]. }
    assert (Hstri : forall P D, Po = Some P -> option_map (fun ch => rs_of (fact_rels inputs ++ ch)) (ps_dirty ps) = Some D ->
                   run_strata_ivm_c fuel (cp_strata cp) D P (rm_add inputs (ps_map ps))
                   <= 1 + list_sum (map (fun p => step_c ct sz L MCc sg KS (fst (fst p)) (snd p)) (combine (cp_strata cp) scs)) /\
                   exists mf, run_strata_ivm fuel (cp_strata cp) D P (rm_add inputs (ps_map ps)) [] = Some mf /\
                     mbd ct sz A L MCc sg KS mf /\ msorted mf /\ kfun kz mf /\ cfits cols sg mf /\ dfits dm sg mf).
    { intros P D HPo HD. apply run_strata_ivm_le; auto.
      destruct (ps_dirty ps) as [chp|] eqn:Ed; cbn [option_map] in HD; [| discriminate]. injection HD as <-.
      apply rs_of_keys with (L := L); [exact HKL |]. intros x Hx. apply in_app_or in Hx as [Hx | Hx]; [apply Irs, Hx | apply (Hdl chp eq_refl), Hx]. }
    (* with the readers table *)
    assert (Hsps : forall sp prs, In (sp, prs) (cp_strata cp) -> forall x, In x (sp_reads sp) -> In (VStr x) KS).
    { intros sp prs Hin0 x Hx. apply In_nth_error in Hin0 as [j Hj].
      destruct (nth_error scs j) as [sc|] eqn:Hsc; [exact (proj1 (proj2 (Hst j sp prs sc Hj Hsc)) x Hx) |].
      exfalso. apply nth_error_None in Hsc. assert (j < length (cp_strata cp)) by (apply nth_error_Some; rewrite Hj; discriminate). lia. }
    pose proof (readers_ok L MCc KS HMC (cp_strata cp) Hsps) as Hrdok.
    assert (Hstrr : forall P D, option_map (fun ch => rs_of (fact_rels inputs ++ ch)) (ps_dirty ps) = Some D ->
                   ds_of_c (cp_rd cp) D + run_strata_ivm_r_c fuel (cp_rd cp) 0 (cp_strata cp) (ds_of (cp_rd cp) D) D P (rm_add inputs (ps_map ps))
                   <= dsof_b L KS (length (cp_strata cp)) (rdn (cp_strata cp)) +
                      (1 + list_sum (map (fun p => step_rc ct sz L MCc sg KS (length (cp_strata cp)) (rdn (cp_strata cp)) (fst (fst p)) (snd p))
                                         (combine (cp_strata cp) scs)))).
    { intros P D HD. rewrite Hrdm.
      assert (HDk : skeys_in KS D).
      { destruct (ps_dirty ps) as [chp|] eqn:Ed; cbn [option_map] in HD; [| discriminate]. injection HD as <-.
        apply rs_of_keys with (L := L); [exact HKL |]. intros x Hx. apply in_app_or in Hx as [Hx | Hx]; [apply Irs, Hx | apply (Hdl chp eq_refl), Hx]. }
      destruct (ds_of_c_le L MCc KS HKL HMC _ _ _ D Hrdok HDk) as [C1 I1].
      pose proof (run_strata_ivm_r_le ct sz kz cols dm A L MCc sg KS HKL HMC _ _ _ fuel (cp_strata cp) scs 0 _ D P _ Hrdok I1 Hl Hst Hm Hms Hkm Hcm Hdm HDk) as C2.
      lia. }
    pose proof (steps_c_rc ct sz L MCc sg KS HMC (length (cp_strata cp)) (rdn (cp_strata cp)) (cp_strata cp) scs) as Hcr.
    (* the pieces before *)
    pose proof (fact_rels_c_le KS L HKL inputs (fun f Hf => proj1 (Hin f Hf))) as Cf.
    assert (Cf' : fact_rels_c inputs <= (NI + 1) * (3 + NI * (2 + L))) by (eapply Nat.le_trans; [exact Cf | apply Nat.mul_le_mono; nia]).
    pose proof (junk_c_le ct sz A L MCc sg KS HKL HMC pl ps Hps) as Cj.
    (* an input's relation has no carried facts *)
    assert (Ho : forall f, In f inputs -> length (rm_get (ps_map ps) (VStr (fst f))) <= 0 /\ fbd FI (rm_get (ps_map ps) (VStr (fst f)))).
    { intros f Hf. rewrite (HFE f Hf). split; [cbn; lia | intros g []]. }
    pose proof (rm_add_c_le KS L HKL FI 0 inputs (ps_map ps) Hkp (fun f Hf => proj1 (Hin f Hf)) Fin Ho) as Ca.
    assert (Ca' : rm_add_c inputs (ps_map ps) <= 6 * (FI + 1) * LG * (NI + 1) + (NI + 1) * (L + 3) + 1 + NI * (2 * MCc + 1 + 2 * (FI + 1))).
    { eapply Nat.le_trans; [exact Ca |].
      assert (6 * (FI + 1) * logk (length inputs) * (length inputs + 1) <= 6 * (FI + 1) * LG * (NI + 1))
        by (apply Nat.mul_le_mono; [apply Nat.mul_le_mono_l; apply Hlg; lia | lia]).
      assert ((length inputs + 1) * (L + 3) <= (NI + 1) * (L + 3)) by (apply Nat.mul_le_mono_r; lia).
      assert (length inputs * (2 * MC KS L + 1 + (0 + 2) * (FI + 1)) <= NI * (2 * MCc + 1 + 2 * (FI + 1)))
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
    assert (Hfin : forall mf, mbd ct sz A L MCc sg KS mf -> msorted mf -> kfun kz mf -> cfits cols sg mf -> dfits dm sg mf ->
              after_c cp Po ps inputs mf <= after_b ct sz L MCc sg KS nb LG DL NI FD FO pl).
    { intros mf Hmf Hsf Hkf Hcf Hdf.
      apply (after_c_le ct sz kz cols dm A L MCc n lg sg KS HKL Hz Hcsf HMC nb LG TB DL NI FD FO Hlg cp Po ps inputs mf Hmf Hsf Hkf Hcf Hdf Hps HP
               (fun chp H => proj1 (Hdl chp H)) Hjk Hnix Houts HFO (fun f Hf => proj1 (Hin f Hf)) HNI Hnp HTA HTR HTO). }
    unfold citick_go_ivm_c, go_b. fold pl.
    destruct Po as [P|]; destruct (option_map (fun ch => rs_of (fact_rels inputs ++ ch)) (ps_dirty ps)) as [D|] eqn:Eo.
    - destruct (Hstri P D eq_refl eq_refl) as [_ [mf [Er [Hmf [Hsf [Hkf [Hcf Hdf]]]]]]]. rewrite Er.
      pose proof (Hstrr P D eq_refl) as Cs.
      pose proof (Hfin mf Hmf Hsf Hkf Hcf Hdf). split; [lia |]. exists mf. split; [exact Hmf |]. split; [exact Hsf |]. split; [exact Hkf |]. split; [exact Hcf |]. split; [exact Hdf | reflexivity].
    - destruct Hstr as [Cs [mf [Er [Hmf [Hsf [Hkf [Hcf Hdf]]]]]]]. rewrite Er.
      pose proof (Hfin mf Hmf Hsf Hkf Hcf Hdf). split; [lia |]. exists mf. split; [exact Hmf |]. split; [exact Hsf |]. split; [exact Hkf |]. split; [exact Hcf |]. split; [exact Hdf | first [reflexivity | exact Er]].
    - destruct Hstr as [Cs [mf [Er [Hmf [Hsf [Hkf [Hcf Hdf]]]]]]]. rewrite Er.
      pose proof (Hfin mf Hmf Hsf Hkf Hcf Hdf). split; [lia |]. exists mf. split; [exact Hmf |]. split; [exact Hsf |]. split; [exact Hkf |]. split; [exact Hcf |]. split; [exact Hdf | first [reflexivity | exact Er]].
    - destruct Hstr as [Cs [mf [Er [Hmf [Hsf [Hkf [Hcf Hdf]]]]]]]. rewrite Er.
      pose proof (Hfin mf Hmf Hsf Hkf Hcf Hdf). split; [lia |]. exists mf. split; [exact Hmf |]. split; [exact Hsf |]. split; [exact Hkf |]. split; [exact Hcf |]. split; [exact Hdf | first [reflexivity | exact Er]].
  Qed.
End GoThm.

(** ** A carried map built from a state *)

Lemma rm_get_put_neq : forall m k fs k', k <> k' -> rm_get (rm_put m (k, fs)) k' = rm_get m k'.
Proof.
  intros m k fs k' Hne. unfold rm_put, rm_get at 1. cbn [fst snd]. rewrite RMapF.add_neq_o; [reflexivity |].
  intros E. apply Hne. exact E.
Qed.

Lemma rm_get_put_eq : forall m k fs, rm_get m k = [] -> rm_get (rm_put m (k, fs)) k = fs.
Proof. intros m k fs H. unfold rm_put, rm_get at 1. cbn [fst snd]. rewrite RMapF.add_eq_o by reflexivity. rewrite H. reflexivity. Qed.

Lemma rm_get_fold_put : forall L m k, NoDup (map fst L) -> rm_get m k = [] ->
  rm_get (fold_left rm_put L m) k =
  match find (fun kr => if value_eq_dec (fst kr) k then true else false) L with Some (_, fs) => fs | None => [] end.
Proof.
  induction L as [|[k0 fs0] L IH]; intros m k Nd He; [cbn; exact He |].
  inversion Nd as [|x l Hx Nd']; subst. cbn [fold_left find fst].
  destruct (value_eq_dec k0 k) as [<- | Hne].
  - assert (Hn : find (fun kr => if value_eq_dec (fst kr) k0 then true else false) L = None).
    { apply find_none_intro. intros [k1 fs1] Hin. cbn [fst]. destruct (value_eq_dec k1 k0) as [-> |]; [| reflexivity].
      exfalso. apply Hx. apply in_map_iff. exists (k0, fs1). auto. }
    assert (G : forall L' m', ~ In k0 (map fst L') -> rm_get (fold_left rm_put L' m') k0 = rm_get m' k0).
    { induction L' as [|[k2 fs2] L' IHL]; intros m' Hn'; [reflexivity |]. cbn [fold_left].
      rewrite IHL by (intros H; apply Hn'; right; exact H). apply rm_get_put_neq. intros E. apply Hn'. left. exact E. }
    rewrite G by exact Hx. apply rm_get_put_eq, He.
  - rewrite IH by (try exact Nd'; rewrite rm_get_put_neq by exact Hne; exact He). reflexivity.
Qed.

Lemma build_rmap_entry : forall s r, StronglySorted flt s ->
  StronglySorted flt (rm_get (build_rmap s) (VStr r)) /\
  forall f, In f (rm_get (build_rmap s) (VStr r)) <-> In f s /\ fst f = r.
Proof.
  intros s r Ss. split; [| intros f; apply (proj2 (build_rmap_ok s))].
  unfold build_rmap. rewrite rm_get_fold_put.
  - destruct (find _ (key_runs rel_key s)) as [[k fs]|] eqn:Ef; [| constructor].
    apply find_some in Ef as [Hin _]. eapply key_runs_sorted; eauto.
  - apply klt_nodup, key_runs_rel_sorted, Ss.
  - unfold rm_get. rewrite RMapF.empty_o. reflexivity.
Qed.

Lemma count_nodup : forall (l : db) d r, NoDup l -> (forall f, In f l <-> In f d /\ fst f = r) ->
  length l <= length (filter (fun f => String.eqb (fst f) r) d).
Proof.
  intros l d r Nd H. apply NoDup_incl_length; [exact Nd |]. intros f Hf. apply H in Hf as [Hf Ef].
  apply filter_In. split; [exact Hf | apply String.eqb_eq, Ef].
Qed.

Section Start.
  Variable ct sz : rel -> bexp.
  Variable kz : rel -> list (list nat).
  Variable cols : rel -> nat -> shape.
  Variables A L MCc : nat.
  Variable sg : nat -> nat.
  Variable KS : list value.
  Hypothesis HKL : forall k, In k KS -> vsize k <= L.
  Hypothesis HMC : MC KS L <= MCc.

  (** The map of a state within the bounds. *)
  Lemma mbd_build : forall (s : db), StronglySorted flt s ->
    (forall f, In f s -> In (VStr (fst f)) KS /\ length (snd f) <= A /\ vlsize (snd f) <= beval sg (sz (fst f))) ->
    (forall r, length (filter (fun f => String.eqb (fst f) r) s) <= beval sg (ct r)) ->
    mbd ct sz A L MCc sg KS (build_rmap s) /\ msorted (build_rmap s).
  Proof.
    intros s Ss Hs Hc.
    assert (Hb : forall r, StronglySorted flt (rm_get (build_rmap s) (VStr r)) /\
               forall f, In f (rm_get (build_rmap s) (VStr r)) <-> In f s /\ fst f = r) by (intros r; apply build_rmap_entry, Ss).
    split; [| intros r; apply Hb].
    split.
    - intros k Hk. unfold build_rmap in Hk. apply RMapF.in_find_iff in Hk.
      destruct (RMap.find k (fold_left rm_put (key_runs rel_key s) (RMap.empty rentry))) as [[fs ki]|] eqn:E; [| contradiction].
      assert (G : forall L0 m, (forall k, RMap.In k m -> In k KS) -> (forall kr, In kr L0 -> In (fst kr) KS) ->
                 forall k, RMap.In k (fold_left rm_put L0 m) -> In k KS).
      { induction L0 as [|kr L0 IH]; intros m Hm HL k0 Hk0; [apply Hm, Hk0 |]. cbn [fold_left] in Hk0.
        apply IH in Hk0; [exact Hk0 | | intros kr' H; apply HL; right; exact H].
        intros k1 Hk1. unfold rm_put in Hk1. apply RMapF.add_in_iff in Hk1 as [Hk1 | Hk1]; [rewrite <- Hk1; apply HL; left; reflexivity | apply Hm, Hk1]. }
      apply (G (key_runs rel_key s) (RMap.empty rentry)); [intros k0 Hk0; apply RMapF.empty_in_iff in Hk0; contradiction | |].
      + intros [k0 fs0] Hin. destruct (key_runs_keys rel_key s k0 fs0 Hin) as [g [_ [Hg Eg]]]. cbn [fst]. rewrite <- Eg. apply Hs, Hg.
      + apply RMapF.in_find_iff. rewrite E. discriminate.
    - split; [apply rm_wfs_build |]. split; [exact HMC |].
      intros r. destruct (Hb r) as [Sr Ir]. split.
      + eapply Nat.le_trans; [apply (count_nodup _ s r (sorted_nodup _ Sr) Ir) | apply Hc].
      + intros [fr fvs] Hf. apply Ir in Hf as [Hf Ef]. cbn [fst] in Ef. subst fr. destruct (Hs _ Hf) as [K [HA HZ]].
        cbn [fst snd] in *. split; [reflexivity |]. split; [exact HA |]. split; [apply (name_le KS L HKL), K | exact HZ].
  Qed.
End Start.

Lemma next_steps_ch : forall (q : nplan -> bool) (m : rmap) (nps : list nplan) (st : rmap * db * db * list rel) x,
  In x (snd (fold_left (fun st np => if q np then st else next_one m st np) nps st)) ->
  In x (snd st) \/ In x (map np_rel nps).
Proof.
  intros q m. induction nps as [|np nps IH]; intros st x H; [left; exact H |]. cbn [fold_left map] in *.
  destruct (IH _ x H) as [H1 | H1]; [| right; right; exact H1].
  destruct (q np); [left; exact H1 |]. destruct st as [[[acc ad] rm] ch]. unfold next_one in H1. rewrite rel_delta_eq in H1.
  cbn [fst snd] in H1. destruct (nonempty _ || nonempty _); cbn [snd] in H1; [| left; exact H1].
  destruct H1 as [<- | H1]; [right; left; reflexivity | left; exact H1].
Qed.

Lemma apply_delta_c_le : forall F s adds dels, fbd F s -> fbd F adds -> fbd F dels ->
  apply_delta_c s adds dels <= (length s + length dels + 1) * (F + 1) + (length adds + length s + 1) * (F + 1).
Proof.
  intros F s adds dels Hs Ha Hd. unfold apply_delta_c.
  pose proof (fresh_c_le F s dels Hs Hd). pose proof (merge_c_le F adds (fresh s dels) Ha (fresh_fbd F s dels Hs)).
  pose proof (fresh_length_le s dels).
  assert ((length adds + length (fresh s dels) + 1) * (F + 1) <= (length adds + length s + 1) * (F + 1)) by (apply Nat.mul_le_mono_r; lia).
  lia.
Qed.

Section IstThm.
  Variable ct sz : rel -> bexp.
  Variable kz : rel -> list (list nat).
  Variable cols : rel -> nat -> shape.
  Variables A L MCc n : nat.
  Variable lg : bexp.
  Variable sg : nat -> nat.
  Variable KS : list value.
  Hypothesis HKL : forall k, In k KS -> vsize k <= L.
  Hypothesis Hz : forall x, bfresh n (sz x) = true.
  Hypothesis HMC : MC KS L <= MCc.
  Variable nb : nplan -> bexp * bexp * bexp * bexp.
  Variables FM CTM LG TB DL NI NS : nat.
  Variables FI FD FO : nat.
  Hypothesis HFM : forall r, FR sz L sg r <= FM.
  Hypothesis HCTM : forall r, beval sg (ct r) <= CTM.
  Hypothesis Hlg : forall k, k <= TB -> logk k <= LG.

  Lemma itick_ok_c_le : forall pl ps (inputs : db), mbd ct sz A L MCc sg KS (ps_map ps) ->
    (forall f, In f inputs -> In (VStr (fst f)) KS) -> length inputs <= NI ->
    (forall x, In x (ip_hs pl) -> In (VStr x) KS) ->
    itick_ok_c pl ps inputs <= 2 + (NI + 1) * (3 + NI * (2 + L)) + NI * (4 + length (ip_hs pl) * (2 + L) + length (ip_nh pl) * (2 + L)) +
                               (1 + length (ip_hs pl) * (3 + MCc)).
  Proof.
    intros pl ps inputs Hm Hin HNI Hhs. pose proof Hm as [Hk _]. unfold itick_ok_c.
    pose proof (fact_rels_c_le KS L HKL inputs Hin) as Cf.
    assert (Cf' : fact_rels_c inputs <= (NI + 1) * (3 + NI * (2 + L))) by (eapply Nat.le_trans; [exact Cf | apply Nat.mul_le_mono; nia]).
    assert (Irs : forall r, In r (fact_rels inputs) -> In (VStr r) KS).
    { intros r Hr. destruct (fact_rels_in inputs r Hr) as [f [Hf Ef]]. rewrite <- Ef. apply Hin, Hf. }
    assert (S1 : list_sum (map (fun r => 2 + mem_c r (ip_hs pl) + mem_c r (ip_nh pl)) (fact_rels inputs)) <=
                 NI * (4 + length (ip_hs pl) * (2 + L) + length (ip_nh pl) * (2 + L))).
    { eapply Nat.le_trans; [apply list_sum_mul_le with (k := 4 + length (ip_hs pl) * (2 + L) + length (ip_nh pl) * (2 + L)) |].
      - intros r Hr. pose proof (mem_c_le r (ip_hs pl)). pose proof (mem_c_le r (ip_nh pl)).
        pose proof (name_le KS L HKL r (Irs r Hr)).
        assert (length (ip_hs pl) * (2 + String.length r) <= length (ip_hs pl) * (2 + L)) by (apply Nat.mul_le_mono_l; lia).
        assert (length (ip_nh pl) * (2 + String.length r) <= length (ip_nh pl) * (2 + L)) by (apply Nat.mul_le_mono_l; lia).
        lia.
      - apply Nat.mul_le_mono_r. eapply Nat.le_trans; [apply fact_rels_length | exact HNI]. }
    assert (S2 : match ps_dirty ps with None => 1 + list_sum (map (fun r => 2 + rfacts_c (ps_map ps) r) (ip_hs pl)) | Some _ => 1 end
                 <= 1 + length (ip_hs pl) * (3 + MCc)).
    { destruct (ps_dirty ps); [lia |]. apply Nat.add_le_mono_l. apply list_sum_mul_le. intros r Hr.
      pose proof (rm_get_c_le KS L (ps_map ps) (VStr r) Hk (HKL _ (Hhs r Hr))). unfold rfacts_c. lia. }
    lia.
  Qed.

  Lemma itick_cc_le : forall cp ps (inputs : db), mbd ct sz A L MCc sg KS (ps_map ps) ->
    cp_hset cp = rs_of (ip_hs (cp_ip cp) ++ ip_nh (cp_ip cp)) ->
    (forall f, In f inputs -> In (VStr (fst f)) KS) -> length inputs <= NI ->
    (forall x, In x (ip_hs (cp_ip cp)) -> In (VStr x) KS) ->
    itick_cc cp ps inputs <= 2 + (NI + 1) * (3 + NI * (2 + L)) +
                             NI * (2 + (length (ip_hs (cp_ip cp)) + length (ip_nh (cp_ip cp)) + 1) * (L + 1)) +
                             (1 + length (ip_hs (cp_ip cp)) * (3 + MCc)).
  Proof.
    intros cp ps inputs Hm Hhset Hin HNI Hhs. pose proof Hm as [Hk _]. unfold itick_cc.
    pose proof (fact_rels_c_le KS L HKL inputs Hin) as Cf.
    assert (Cf' : fact_rels_c inputs <= (NI + 1) * (3 + NI * (2 + L))) by (eapply Nat.le_trans; [exact Cf | apply Nat.mul_le_mono; nia]).
    assert (Irs : forall r, In r (fact_rels inputs) -> In (VStr r) KS).
    { intros r Hr. destruct (fact_rels_in inputs r Hr) as [f [Hf Ef]]. rewrite <- Ef. apply Hin, Hf. }
    set (H1 := length (ip_hs (cp_ip cp)) + length (ip_nh (cp_ip cp))).
    assert (Hc : RSet.cardinal (cp_hset cp) <= H1) by (rewrite Hhset; unfold H1; rewrite <- length_app; apply rs_of_card).
    assert (S1 : list_sum (map (fun r => 2 + smem_c (VStr r) (cp_hset cp)) (fact_rels inputs)) <= NI * (2 + (H1 + 1) * (L + 1))).
    { eapply Nat.le_trans; [apply list_sum_mul_le with (k := 2 + (H1 + 1) * (L + 1)) |].
      - intros r Hr. unfold smem_c. pose proof (sfind_c_le (VStr r) (RSet.this (cp_hset cp))) as F.
        pose proof (HKL _ (Irs r Hr)) as V. unfold RSet.cardinal in Hc.
        assert ((RSet.Raw.cardinal (RSet.this (cp_hset cp)) + 1) * (vsize (VStr r) + 1) <= (H1 + 1) * (L + 1))
          by (apply Nat.mul_le_mono; lia).
        lia.
      - apply Nat.mul_le_mono_r. eapply Nat.le_trans; [apply fact_rels_length | exact HNI]. }
    assert (S2 : match ps_dirty ps with None => 1 + list_sum (map (fun r => 2 + rfacts_c (ps_map ps) r) (ip_hs (cp_ip cp))) | Some _ => 1 end
                 <= 1 + length (ip_hs (cp_ip cp)) * (3 + MCc)).
    { destruct (ps_dirty ps); [lia |]. apply Nat.add_le_mono_l. apply list_sum_mul_le. intros r Hr.
      pose proof (rm_get_c_le KS L (ps_map ps) (VStr r) Hk (HKL _ (Hhs r Hr))). unfold rfacts_c. lia. }
    unfold H1 in S1. lia.
  Qed.

  Definition ist_b (D : list reldecl) (pl : iplan) (sps : list (splan * list prule)) (scs : list nat) : nat :=
    let NA := list_sum (map (nb_a sg nb) (ip_next pl)) in
    let NR := list_sum (map (nb_r sg nb) (ip_next pl)) in
    (1 + NI * (2 + length D * (2 + FI) + FI)) + 1 +
    (3 + (NS + 1) * (FD + 1) + (1 + NS * (2 + length D * (2 + FD) + FD)) + ((NS + 1) * (L + 3) + 1 + NS * (2 * MC KS L + 3))) +
    (2 + (NI + 1) * (3 + NI * (2 + L)) + NI * (4 + length (ip_hs pl) * (2 + L) + length (ip_nh pl) * (2 + L)) +
       (1 + length (ip_hs pl) * (3 + MCc))) +
    (2 + (NI + 1) * (3 + NI * (2 + L)) + NI * (2 + (length (ip_hs pl) + length (ip_nh pl) + 1) * (L + 1)) +
       (1 + length (ip_hs pl) * (3 + MCc))) +
    go_b ct sz L MCc sg KS nb LG DL NI FI FD FO pl sps scs + 2 +
    ((NS + NR + 1) * (FD + 1) + (NA + NS + 1) * (FD + 1)) + 1.
End IstThm.

Section IstThm2.
  Variable ct sz : rel -> bexp.
  Variable kz : rel -> list (list nat).
  Variable cols : rel -> nat -> shape.
  Variable dm : rel -> nat -> bexp.
  Variables A L MCc n : nat.
  Variable lg : bexp.
  Variable sg : nat -> nat.
  Variable KS : list value.
  Hypothesis HKL : forall k, In k KS -> vsize k <= L.
  Hypothesis Hz : forall x, bfresh n (sz x) = true.
  Hypothesis Hcsf : forall x k, sfresh n (cols x k) = true.
  Hypothesis HMC : MC KS L <= MCc.
  Variable nb : nplan -> bexp * bexp * bexp * bexp.
  Variables FM CTM LG TB DL NI NS : nat.
  (** The inputs' facts, the state's and the next step's, the outputs'. *)
  Variables FI FD FO : nat.
  Hypothesis HFM : forall r, FR sz L sg r <= FM.
  Hypothesis HCTM : forall r, beval sg (ct r) <= CTM.
  Hypothesis Hlg : forall k, k <= TB -> logk k <= LG.

  Theorem ist_tick_le : forall i (inputs : db) scs,
    let pl := cp_ip (ist_cplan i) in
    ist_ids i = false -> fast_path i inputs = true -> ist_cplan i = cplan_of (ist_prog i) ->
    (forall ps Po, ist_start i = Some (ps, Po) ->
       mbd ct sz A L MCc sg KS (ps_map ps) /\ msorted (ps_map ps) /\
       (forall chp, ps_dirty ps = Some chp -> length chp <= DL /\ forall x, In x chp -> In (VStr x) KS) /\
       (forall r, length (rm_get (ps_map ps) (VStr r)) + length (filter (fun f => String.eqb (fst f) r) inputs) <= beval sg (ct r))) ->
    (forall ps Po, ist_start i = Some (ps, Po) -> junk_of pl ps = [] /\ (forall f, In f inputs -> rm_get (ps_map ps) (VStr (fst f)) = []) /\
       (forall r K f g, In K (kz r) -> (In f (rm_get (ps_map ps) (VStr r)) \/ (In f inputs /\ fst f = r)) ->
       (In g (rm_get (ps_map ps) (VStr r)) \/ (In g inputs /\ fst g = r)) -> kproj K (snd f) = kproj K (snd g) -> f = g) /\
       cfits cols sg (ps_map ps) /\ (forall f, In f inputs -> forall k v, nth_error (snd f) k = Some v -> fits sg v (cols (fst f) k)) /\
       dfits dm sg (rm_add inputs (ps_map ps))) ->
    (forall ps P, ist_start i = Some (ps, Some P) -> mbd ct sz A L MCc sg KS P /\ msorted P) ->
    length (ist_db i) <= NS -> fbd FD (ist_db i) -> (forall f, In f (ist_db i) -> In (VStr (fst f)) KS) ->
    (forall f, In f inputs -> In (VStr (fst f)) KS /\ length (snd f) <= A /\ vlsize (snd f) <= beval sg (sz (fst f))) ->
    fbd FI inputs -> length inputs <= NI -> NI <= TB ->
    length scs = length (cp_strata (ist_cplan i)) ->
    (forall j sp prs sc, nth_error (cp_strata (ist_cplan i)) j = Some (sp, prs) -> nth_error scs j = Some sc ->
       stratum_ok ct sz kz cols dm A L MCc sg KS (ist_fuel i) sp prs sc /\ (forall x, In x (sp_reads sp) -> In (VStr x) KS) /\
       (forall x, In x (sp_heads sp) -> In (VStr x) KS)) ->
    (forall x, In x (ip_nix pl) -> In (VStr x) KS) -> (forall x, In x (ip_outs pl) -> In (VStr x) KS) ->
    (forall r, In r (ip_outs pl) -> FR sz L sg r <= FO) ->
    (forall x, In x (ip_hs pl) -> In (VStr x) KS) ->
    (forall np, In np (ip_next pl) -> dbound ct sz kz cols dm A L MCc n lg np = Some (nb np) /\ np_ok ct sz kz cols dm A L MCc n lg sg KS np /\
       nb_f sg nb np <= FD /\ (forall y, In y (np_reads np) -> In (VStr y) KS)) ->
    list_sum (map (nb_a sg nb) (ip_next pl)) <= TB ->
    list_sum (map (nb_r sg nb) (ip_next pl)) <= TB -> list_sum (map (fun r => beval sg (ct r)) (ip_outs pl)) <= TB ->
    ist_tick_c i inputs <= ist_b ct sz L MCc sg KS nb LG DL NI NS FI FD FO (decls (ist_prog i)) pl (cp_strata (ist_cplan i)) scs /\
    exists i' adds dels outs, ist_tick i inputs = Some (i', adds, dels, outs) /\
      exists mf, mbd ct sz A L MCc sg KS mf /\ msorted mf /\ kfun kz mf /\ cfits cols sg mf /\ dfits dm sg mf /\
      exists ps' P', ist_c i' = COld ps' P' /\ (P' = None \/ P' = Some mf) /\ keys_in KS (ps_map ps') /\ rm_wfs (ps_map ps') /\ msorted (ps_map ps') /\
        (forall r, ~ In r (map np_rel (ip_next pl)) -> rm_get (ps_map ps') (VStr r) = [] \/ rm_get (ps_map ps') (VStr r) = rm_get mf (VStr r)) /\
        (exists chp, ps_dirty ps' = Some chp /\ length chp <= length KS + length (ip_next pl) + NI /\ forall x, In x chp -> In (VStr x) KS).
  Proof.
    intros i inputs scs pl Hids Hfp Hcpo Hps Hjk HPo HNS HFs HKs Hin Fin HNI HNT Hl Hst Hnix Houts HFO Hhs Hnp HTA HTR HTO.
    assert (Hrdm : cp_rd (ist_cplan i) = readers_of (cp_strata (ist_cplan i))) by (rewrite Hcpo; reflexivity).
    assert (Hnxm : cp_next (ist_cplan i) = map cnplan_of (ip_next (cp_ip (ist_cplan i)))) by (rewrite Hcpo; reflexivity).
    assert (Hhset : cp_hset (ist_cplan i) = rs_of (ip_hs (cp_ip (ist_cplan i)) ++ ip_nh (cp_ip (ist_cplan i)))) by (rewrite Hcpo; reflexivity).
    unfold fast_path in Hfp. apply andb_true_iff in Hfp as [Hdb Hfp].
    assert (Hnid : match ist_c i with CId _ _ _ _ _ => False | _ => True end) by (destruct (ist_c i); [exact I | exact I | discriminate | exact I]).
    assert (Hfp' : match ist_start i with Some (ps, _) => itick_ok (cp_ip (ist_cplan i)) ps inputs | None => false end = true)
      by (destruct (ist_c i); [exact Hfp | exact Hfp | discriminate | exact Hfp]).
    clear Hfp. rename Hfp' into Hfp.
    destruct (ist_start i) as [[ps Po]|] eqn:Hs; [| discriminate].
    destruct (Hps ps Po eq_refl) as [Hpm [Hpso [Hdl Hic]]].
    destruct (Hjk ps Po eq_refl) as [Hjunk [HFE [Hkin [Hcfp [Hcin Hdm]]]]].
    assert (Hfpc : Plan.itick_ok_c (ist_cplan i) ps inputs = true).
    { rewrite Hcpo, itick_ok_c_eq. rewrite Hcpo in Hfp. exact Hfp. }
    assert (HPo' : forall P, Po = Some P -> mbd ct sz A L MCc sg KS P /\ msorted P) by (intros P ->; exact (HPo ps P eq_refl)).
    destruct (citick_go_ivm_le ct sz kz cols dm A L MCc n lg sg KS HKL Hz Hcsf HMC nb LG TB DL NI FI FD FO Hlg
                (ist_cplan i) Po (ist_fuel i) ps inputs scs Hpm Hpso Hkin Hcfp Hcin Hdm HPo' Hdl Hjunk Hin Fin HFE Hic HNI HNT Hl Hrdm Hst Hnix Houts HFO Hnp HTA HTR HTO)
      as [Cg [mf [Hmf [Hsf [Hkfm [Hcfm [Hdfm Hr]]]]]]].
    pose proof (after_c_le ct sz kz cols dm A L MCc n lg sg KS HKL Hz Hcsf HMC nb LG TB DL NI FD FO Hlg (ist_cplan i) Po ps inputs mf
                  Hmf Hsf Hkfm Hcfm Hdfm Hpm HPo' (fun chp H => proj1 (Hdl chp H)) Hjunk Hnix Houts HFO (fun f Hf => proj1 (Hin f Hf)) HNI Hnp HTA HTR HTO) as [_ Ha].
    fold pl in Ha. cbv zeta in Ha.
    destruct (next_step_q (nskip Po ps mf) (rm_index (ip_nix pl) mf) (ip_next pl) (rm_index (ip_nix pl) mf))
      as [[[m2 ad] rm] ch] eqn:Ens.
    destruct Ha as [K2 [W2 [S2 [E2 [Ld [Lad [Fad [Ldl Fdl]]]]]]]].
    assert (Hgo : citick_go_ivm (ist_cplan i) Po (ist_fuel i) ps inputs =
                  Some (mk_pst (rm_clear (junk_of pl ps ++ fact_rels inputs) m2) (Some (junk_of pl ps ++ ch ++ fact_rels inputs)),
                        norm ad, norm (flat_map (rfacts (ps_map ps)) (junk_of pl ps) ++ rm),
                        norm (flat_map (rfacts mf) (ip_outs pl)), mf)).
    { rewrite (citick_go_ivm_o _ _ _ _ _ Hrdm Hnxm). cbv zeta. rewrite Hr. fold pl. rewrite Ens. reflexivity. }
    split.
    - (* the cost *)
      unfold ist_tick_c. destruct (ist_c i) eqn:Ec; [| | contradiction |]; rewrite Hs; unfold citick_ivm_c; rewrite Hfpc.
      all: (unfold citick_ivm; rewrite Hfpc, Hgo; pose proof (db_okb_c_le (decls (ist_prog i)) inputs FI Fin) as Cd; assert (length inputs * (2 + length (decls (ist_prog i)) * (2 + FI) + FI) <= NI * (2 + length (decls (ist_prog i)) * (2 + FI) + FI)) by (apply Nat.mul_le_mono_r; exact HNI); assert (Cs : ist_start_c i <= 3 + (NS + 1) * (FD + 1) + (1 + NS * (2 + length (decls (ist_prog i)) * (2 + FD) + FD)) + ((NS + 1) * (L + 3) + 1 + NS * (2 * MC KS L + 3))) by (unfold ist_start_c; destruct (ist_c i); [| lia | lia |]; pose proof (sorted_c_le FD (ist_db i) HFs); pose proof (db_okb_c_le (decls (ist_prog i)) (ist_db i) FD HFs); pose proof (build_rmap_c_le KS L HKL FD (ist_db i) HKs HFs); assert ((length (ist_db i) + 1) * (FD + 1) <= (NS + 1) * (FD + 1)) by (apply Nat.mul_le_mono_r; lia); assert (length (ist_db i) * (2 + length (decls (ist_prog i)) * (2 + FD) + FD) <= NS * (2 + length (decls (ist_prog i)) * (2 + FD) + FD)) by (apply Nat.mul_le_mono_r; lia); assert ((length (ist_db i) + 1) * (L + 3) <= (NS + 1) * (L + 3)) by (apply Nat.mul_le_mono_r; lia); assert (length (ist_db i) * (2 * MC KS L + 3) <= NS * (2 * MC KS L + 3)) by (apply Nat.mul_le_mono_r; lia); lia); pose proof (itick_cc_le ct sz A L MCc sg KS HKL HMC NI (ist_cplan i) ps inputs Hpm Hhset (fun f Hf => proj1 (Hin f Hf)) HNI Hhs) as Ci; pose proof (apply_delta_c_le FD (ist_db i) (norm ad) (norm (flat_map (rfacts (ps_map ps)) (junk_of pl ps) ++ rm)) HFs Fad Fdl) as Cad; assert ((length (ist_db i) + length (norm (flat_map (rfacts (ps_map ps)) (junk_of pl ps) ++ rm)) + 1) * (FD + 1) <= (NS + list_sum (map (nb_r sg nb) (ip_next pl)) + 1) * (FD + 1)) by (apply Nat.mul_le_mono_r; lia); assert ((length (norm ad) + length (ist_db i) + 1) * (FD + 1) <= (list_sum (map (nb_a sg nb) (ip_next pl)) + NS + 1) * (FD + 1)) by (apply Nat.mul_le_mono_r; lia); unfold ist_b; unfold pl in *; lia).
    - unfold ist_tick. rewrite Hdb. destruct (ist_c i) eqn:Ec; try contradiction; rewrite Hs; unfold citick_ivm; rewrite Hfpc, Hgo.
      all: (eexists; do 3 eexists; split; [reflexivity |]);
        exists mf; split; [exact Hmf |]; split; [exact Hsf |]; split; [exact Hkfm |]; split; [exact Hcfm |]; split; [exact Hdfm |];
        cbn [ist_c ist_ids]; rewrite Hids, ist_carry_off; do 2 eexists; split; [reflexivity |];
        split; [destruct Po, (ps_dirty ps); auto |];
        cbn [ps_map ps_dirty]; split; [exact K2 |]; split; [exact W2 |]; split; [exact S2 |].
      all: split; [exact E2 |].
      all: eexists; split; [reflexivity |]; split; [exact Ld |].
      all: intros x Hx; apply in_app_or in Hx as [Hx | Hx];
        [ eapply (fun J => proj1 J x Hx); eapply junk_props; first [exact (proj1 Hpm) | exact HMC | exact kz | exact dm | exact cols | eassumption]
        | apply in_app_or in Hx as [Hx | Hx];
          [ pose proof (next_steps_ch (nskip Po ps mf) (rm_index (ip_nix pl) mf) (ip_next pl)
                          (rm_index (ip_nix pl) mf, @nil fact, @nil fact, @nil rel) x) as Hc;
            unfold next_step_q in Ens; rewrite Ens in Hc; cbn [snd] in Hc; destruct (Hc Hx) as [[] | Hm];
            apply in_map_iff in Hm as [np [<- Hnp']]; exact (proj1 (proj1 (proj2 (Hnp np Hnp'))))
          | destruct (fact_rels_in inputs x Hx) as [f [Hf Ef]]; rewrite <- Ef; apply Hin, Hf ] ].
  Qed.
  (** Checking that a tick takes the fast path costs no more than the tick
      would ([&&] stops at the first false). *)
  Theorem fast_path_c_le : forall i (inputs : db) scs,
    let pl := cp_ip (ist_cplan i) in
    (forall ps Po, ist_start i = Some (ps, Po) -> mbd ct sz A L MCc sg KS (ps_map ps)) ->
    length (ist_db i) <= NS -> fbd FD (ist_db i) -> (forall f, In f (ist_db i) -> In (VStr (fst f)) KS) ->
    fbd FI inputs -> (db_okb (decls (ist_prog i)) inputs = true -> forall f, In f inputs -> In (VStr (fst f)) KS) ->
    length inputs <= NI ->
    (forall x, In x (ip_hs pl) -> In (VStr x) KS) ->
    fast_path_c i inputs <= ist_b ct sz L MCc sg KS nb LG DL NI NS FI FD FO (decls (ist_prog i)) pl (cp_strata (ist_cplan i)) scs.
  Proof.
    intros i inputs scs pl Hps HNS HFs HKs Fin Hin HNI Hhs.
    pose proof (db_okb_c_le (decls (ist_prog i)) inputs FI Fin) as Cd.
    assert (length inputs * (2 + length (decls (ist_prog i)) * (2 + FI) + FI) <= NI * (2 + length (decls (ist_prog i)) * (2 + FI) + FI))
      by (apply Nat.mul_le_mono_r; exact HNI).
    assert (Cs : ist_start_c i <= 3 + (NS + 1) * (FD + 1) + (1 + NS * (2 + length (decls (ist_prog i)) * (2 + FD) + FD)) +
                                  ((NS + 1) * (L + 3) + 1 + NS * (2 * MC KS L + 3))).
    { unfold ist_start_c. destruct (ist_c i); [| lia | lia |].
      -
      pose proof (sorted_c_le FD (ist_db i) HFs). pose proof (db_okb_c_le (decls (ist_prog i)) (ist_db i) FD HFs).
      pose proof (build_rmap_c_le KS L HKL FD (ist_db i) HKs HFs).
      assert ((length (ist_db i) + 1) * (FD + 1) <= (NS + 1) * (FD + 1)) by (apply Nat.mul_le_mono_r; lia).
      assert (length (ist_db i) * (2 + length (decls (ist_prog i)) * (2 + FD) + FD) <= NS * (2 + length (decls (ist_prog i)) * (2 + FD) + FD))
        by (apply Nat.mul_le_mono_r; lia).
      assert ((length (ist_db i) + 1) * (L + 3) <= (NS + 1) * (L + 3)) by (apply Nat.mul_le_mono_r; lia).
      assert (length (ist_db i) * (2 * MC KS L + 3) <= NS * (2 * MC KS L + 3)) by (apply Nat.mul_le_mono_r; lia).
      lia.
      -
      pose proof (sorted_c_le FD (ist_db i) HFs). pose proof (db_okb_c_le (decls (ist_prog i)) (ist_db i) FD HFs).
      pose proof (build_rmap_c_le KS L HKL FD (ist_db i) HKs HFs).
      assert ((length (ist_db i) + 1) * (FD + 1) <= (NS + 1) * (FD + 1)) by (apply Nat.mul_le_mono_r; lia).
      assert (length (ist_db i) * (2 + length (decls (ist_prog i)) * (2 + FD) + FD) <= NS * (2 + length (decls (ist_prog i)) * (2 + FD) + FD))
        by (apply Nat.mul_le_mono_r; lia).
      assert ((length (ist_db i) + 1) * (L + 3) <= (NS + 1) * (L + 3)) by (apply Nat.mul_le_mono_r; lia).
      assert (length (ist_db i) * (2 * MC KS L + 3) <= NS * (2 * MC KS L + 3)) by (apply Nat.mul_le_mono_r; lia).
      lia. }
    unfold fast_path_c, ist_b. fold pl.
    destruct (db_okb (decls (ist_prog i)) inputs) eqn:Edb; [| lia].
    destruct (ist_start i) as [[ps Po]|] eqn:Es; [| lia].
    pose proof (itick_ok_c_le ct sz A L MCc sg KS HKL HMC NI pl ps inputs (Hps ps Po eq_refl) (fun f Hf => Hin eq_refl f Hf) HNI Hhs) as Ci.
    lia.
  Qed.
End IstThm2.
