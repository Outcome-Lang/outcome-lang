(** * Encoded host inputs establish the generated input environment *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From OC Require Import Types Gir GirGen WasmSub WasmCodec GirWasm GirWasmProof
  GirWasmFrag GirWasmSim GirWasmLoop GirWasmTick GirWasmTickOut GirWasmFoot
  GirWasmCarriedImg.
Import ListNotations.
Local Open Scope N_scope.
Set Default Timeout 20.

(** [encoded_input_wp] from any locals of the function's types whose
    local 0 is the inputs' base (a step that first saves locals of its
    own, [GirWasmKeepView.cstep_v], runs the input code from those);
    the locals outside the input slots are kept. *)
Theorem encoded_input_wp_at : forall M F schemas facts b img hp m g Gi ip c0 cE ls a bb,
  in_globals 0 schemas (mk_cst [I32] [] []) = (Gi, ip, c0) ->
  ext c0 cE -> map typeof ls = c_locals cE -> nth_error ls 0 = Some (V32 (Z.of_nat b)) ->
  arena g m hp -> encode_rels schemas facts b = Some img ->
  wc_agrees (getm m) b img -> N.of_nat (b + List.length img) <= hp -> bb <= N.of_nat b ->
  wp M (exec F M) ip (mk_state ls g m) []
    (fun s st => st = [] /\ map typeof (s_locals s) = c_locals cE /\
      s_globals s = g /\ s_mem s = m /\
      fenv a bb (mem_bytes m) hp (s_locals s) Gi (map raw_rows facts) /\
      (forall x, (x < 1 \/ List.length (c_locals c0) <= x)%nat -> nth_error (s_locals s) x = nth_error ls x)).
Proof.
  intros M F schemas facts b img hp m g Gi ip c0 cE ls a bb InG X T0 L0 A Enc Agree Bound Base.
  destruct (in_globals_static _ _ _ _ _ _ InG) as [Ec0 [LG NG]].
  destruct X as [[sfx Esfx] Xrest]. rewrite Ec0 in Esfx. cbn [c_locals] in Esfx.
  set (s0 := mk_state ls g m).
  assert (Ty0 : map typeof (s_locals s0) = c_locals (mk_cst [I32] [] []) ++
    repeat I32 (2 * List.length schemas) ++ sfx) by (cbn [s0 s_locals]; rewrite T0, Esfx; reflexivity).
  destruct (fresh_types (s_locals s0) (mk_cst [I32] [] []) (repeat I32 (2 * List.length schemas)) sfx Ty0)
    as [LocBound SliceTy]. rewrite repeat_length in LocBound, SliceTy.
  assert (Hbl : (b + List.length img <= N.to_nat hp)%nat) by lia.
  destruct (enc_rels_fsY m (N.to_nat hp) a bb schemas facts b img Enc Agree Hbl Base)
    as (hsc & Lh & Lf & Headers & Reps). rewrite N2Nat.id in Reps.
  pose proof A as (gt & Eg & Size & H8 & H32 & Pg).
  set (hs := map (fun pc => (Z.of_nat (fst pc), Z.of_nat (snd pc))) hsc).
  apply (in_globals_wp M (exec F M) schemas 0 (mk_cst [I32] [] []) Gi ip c0 s0 [] _ (Z.of_nat b) hs InG).
  - exact L0.
  - lia.
  - cbn. lia.
  - exact LocBound.
  - exact SliceTy.
  - unfold hs. rewrite length_map. exact Lh.
  - intros j pc Ej. unfold hs in Ej. rewrite nth_error_map in Ej.
    destruct (nth_error hsc j) as [pcn|] eqn:Ejn; [| discriminate]. injection Ej as <-.
    destruct (Headers j pcn Ejn) as [E0 [E4 Rest]]. cbn [s0 s_mem fst snd].
    replace (Z.to_N (Z.of_nat b) + N.of_nat (8 * (0 + j))) with (N.of_nat (b + 8 * j)) by lia.
    replace (Z.to_N (Z.of_nat b) + N.of_nat (8 * (0 + j) + 4)) with (N.of_nat (b + 8 * j + 4)) by lia.
    assert (J : (j < List.length schemas)%nat) by (rewrite <- Lh; apply nth_error_Some; congruence).
    assert (Img : (8 * List.length schemas <= List.length img)%nat)
      by (destruct (encode_rels_bounds _ _ _ _ Enc); lia).
    split; [unfold mem_size in *; lia | auto].
  - intros ls1 Types Outside Slice.
    split; [reflexivity |]. split; [cbn [with_locals s_locals]; rewrite Types; exact T0 |].
    split; [reflexivity |]. split; [reflexivity |].
    split.
    + apply Forall2_nth_intro; [rewrite length_map; lia |].
      intros j e v Ee Ev.
      assert (J : (j < List.length schemas)%nat) by (rewrite <- LG; apply nth_error_Some; congruence).
      destruct (nth_error schemas j) as [tys|] eqn:Et; [| apply nth_error_None in Et; lia].
      destruct (nth_error facts j) as [rs|] eqn:Er; [| apply nth_error_None in Er; lia].
      destruct (nth_error hsc j) as [pcn|] eqn:Ep; [| apply nth_error_None in Ep; lia].
      rewrite (NG j tys Et) in Ee. injection Ee as <-.
      rewrite nth_error_map, Er in Ev. injection Ev as <-.
      assert (Eh : nth_error hs j = Some (Z.of_nat (fst pcn), Z.of_nat (snd pcn)))
        by (unfold hs; rewrite nth_error_map, Ep; reflexivity).
      pose proof (Slice j _ Eh) as Es. cbn [c_locals List.length] in Es.
      change (fsY a bb (mem_bytes m) hp (YV (YRaw tys))
        (lslice ls1 (1 + 2 * j) 2) (raw_rows rs)).
      rewrite Es. exact (proj2 (Reps j tys rs pcn Et Er Ep)).
    + intros x Hx. cbn [with_locals s_locals]. apply Outside. cbn [c_locals List.length].
      rewrite Ec0 in Hx. cbn [c_locals] in Hx. rewrite length_app, repeat_length in Hx. cbn [List.length] in Hx. lia.
Qed.

Theorem encoded_input_wp : forall M F schemas facts b img hp m g Gi ip c0 cE fn a bb,
  in_globals 0 schemas (mk_cst [I32] [] []) = (Gi, ip, c0) ->
  ext c0 cE -> fn_locals fn = skipn 1 (c_locals cE) ->
  arena g m hp -> encode_rels schemas facts b = Some img ->
  wc_agrees (getm m) b img -> N.of_nat (b + List.length img) <= hp -> bb <= N.of_nat b ->
  wp M (exec F M) ip (mk_state (call_locals fn [V32 (Z.of_nat b)]) g m) []
    (fun s st => st = [] /\ map typeof (s_locals s) = c_locals cE /\
      s_globals s = g /\ s_mem s = m /\
      fenv a bb (mem_bytes m) hp (s_locals s) Gi (map raw_rows facts)).
Proof.
  intros M F schemas facts b img hp m g Gi ip c0 cE fn a bb InG X Locals A Enc Agree Bound Base.
  assert (T0 : map typeof (call_locals fn [V32 (Z.of_nat b)]) = c_locals cE).
  { destruct (in_globals_static _ _ _ _ _ _ InG) as [Ec0 _].
    pose proof X as [[sfx Esfx] _]. rewrite Ec0 in Esfx. cbn [c_locals] in Esfx.
    unfold call_locals. rewrite map_app, typeof_defaults, Locals, Esfx. reflexivity. }
  eapply wp_mono; [| exact (encoded_input_wp_at M F schemas facts b img hp m g Gi ip c0 cE
    (call_locals fn [V32 (Z.of_nat b)]) a bb InG X T0 eq_refl A Enc Agree Bound Base)].
  intros s st (E1 & E2 & E3 & E4 & E5 & _). auto.
Qed.

Timeout 300 Print Assumptions encoded_input_wp_at.
Timeout 300 Print Assumptions encoded_input_wp.
