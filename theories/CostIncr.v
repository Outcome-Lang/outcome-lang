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
