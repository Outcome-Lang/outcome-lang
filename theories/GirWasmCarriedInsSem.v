(** * The semantic half of an in-place insertion's precondition, per plan

    For a step [proved_lib_ins] compiles, once the step's definitions have
    evaluated ([prefix_ready]'s [run_defs]), at each next table that is an
    in-place insertion ([GirWasmCarriedInsShape.ins_table]'s expression
    [PInsRows ts [XGlob (nr + j); XGlob gI]]): the carried global holds the
    table's old rows, strictly sorted; the inserted list [gI] holds rows
    strictly sorted; and the insertion evaluates to the merge
    ([GirInPlaceIns.genh_ins_eval_tagged] through the plan's main tuple).
    These are [pins_pre]'s [StronglySorted] and [prim_sem] conjuncts and the
    insertion tables' part of [ir_step]'s success. *)
From Stdlib Require Import List Bool Lia NArith ZArith Sorting.Sorted.
From OC Require Import Types Order Expr Rules Gir GirGen GirProof GirCarried GirFrame GirInPlace GirInPlaceIns
  WasmSub WasmCodec GirWasm GirWasmProof GirWasmSim GirWasmCarried
  GirWasmCarriedStep GirWasmCarriedStepObl GirWasmCarriedProvedStep GirWasmCarriedStateShape.
Import ListNotations.
Set Default Timeout 60.

Theorem ins_tables_eval : forall L q p G,
  step_pre L q -> plan_static L q p ->
  run_defs (map raw_rows (si_facts q) ++ tagged (si_rows q)) (gp_defs (gk_step (si_gc q))) = Some G ->
  forall j tys ts gI, nth_error (si_sts q) j = Some tys ->
    nth_error (cp_tables p) j = Some (XPrim (PInsRows ts) [XGlob (List.length (si_ins q) + j); XGlob gI]) ->
    exists old ins, nth_error (si_rows q) j = Some old /\
      nth_error G (List.length (si_ins q) + j) = Some (GRef j old) /\
      nth_error G gI = Some (GL ins) /\
      StronglySorted (fun a b => row_cmp a b = Lt) old /\
      StronglySorted (fun a b => row_cmp a b = Lt) ins /\
      prim_sem (PInsRows ts) [GRef j old; GL ins] = Some (GRef j (gmerge row_cmp old ins)).
Proof.
  intros L q p G Pre Static HG j tys ts gI Ej Et.
  pose proof Pre as (Gen & _ & _ & [[Cinv _] _] & _ & Enc & _ & _ & _ & state & inputs & Rep & Facts).
  destruct Cinv as (hp0 & g10 & tail & _ & _ & _ & _ & LenRows & _).
  pose proof Static as (_ & _ & _ & _ & Main & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Code & _).
  destruct Code as (_ & _ & tc & cc & cx & mk & cr & kr & c3 & c4 & epi & c5 & te & c6 & c7 & c8 & c9 & c10 &
    Ec & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ltc & _).
  assert (LtT : List.length (cp_tables p) = List.length (si_sts q))
    by (rewrite <- Ltc; symmetry; exact (cexps_length _ _ _ _ _ _ _ _ _ Ec)).
  pose proof HG as HG0. rewrite Facts in HG0.
  destruct (genh_ins_eval_tagged _ _ _ _ _ _ _ Gen Rep HG0) as (es & tl & Main' & Ltl & Hins).
  assert (States : List.length (gk_states (si_gc q)) = List.length (si_sts q)).
  { assert (E : gk_states (si_gc q) = states_of (si_prog q)).
    { unfold genh_checked_b in Gen.
      destruct (genh_b true (si_fuel q) (si_prog q)) as [g|] eqn:Eg; [| discriminate].
      destruct (_ && _); [| discriminate]. injection Gen as <-.
      exact (proj2 (proj2 (genh_rels _ _ _ Eg))). }
    rewrite E. pose proof (proj1 Rep) as R. rewrite length_map in R. lia. }
  assert (Tables : cp_tables p = map fst tl).
  { rewrite Main in Main'. injection Main' as M. eapply equal_app_suffix; [exact M |].
    rewrite length_map, Ltl, States. exact LtT. }
  rewrite Tables, nth_error_map in Et.
  destruct (nth_error tl j) as [e|] eqn:Ee; [| discriminate]. cbn [option_map] in Et. injection Et as Fe.
  destruct (Hins j e ts _ gI Ee Fe) as (ins & Hgi & Sins & Prim).
  assert (Jn : (j < List.length (si_rows q))%nat) by (rewrite LenRows; apply nth_error_Some; congruence).
  destruct (nth_error (si_rows q) j) as [old|] eqn:Eold; [| apply nth_error_None in Eold; lia].
  assert (Inputs : List.length (si_ins q) = List.length (si_facts q)) by exact (encode_rels_length _ _ _ _ Enc).
  assert (Hc : nth_error G (List.length (si_ins q) + j) = Some (GRef j old)).
  { destruct (run_defs_prefix _ _ _ HG) as [G1 ->].
    rewrite <- app_assoc, nth_error_app2 by (rewrite Inputs, length_map; lia).
    rewrite Inputs, length_map, Nat.add_comm, Nat.add_sub.
    rewrite nth_error_app1 by (rewrite length_tagged; exact Jn). exact (nth_tagged _ _ _ Eold). }
  exists old, ins. split; [reflexivity |]. split; [exact Hc |]. split; [exact Hgi |].
  split.
  - destruct Rep as [Lc [Ss [_ Hst]]].
    assert (Js : (j < List.length (states_of (si_prog q)))%nat) by (rewrite <- Lc, length_map; exact Jn).
    destruct (nth_error (states_of (si_prog q)) j) as [r|] eqn:Er; [| apply nth_error_None in Er; lia].
    destruct (Hst j r Er) as [gs [ts0 [Hgs [_ [Hrows _]]]]].
    rewrite nth_error_map, Eold in Hgs. injection Hgs as <-.
    exact (rows_native_sorted old _ Hrows (rel_args_sorted r state Ss)).
  - split; [exact Sins | exact (Prim j old Hc)].
Qed.

Timeout 300 Print Assumptions ins_tables_eval.
