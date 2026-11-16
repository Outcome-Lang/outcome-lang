(** * Retained bounds for an executable scanned string

    This discharges the single-field shrinking sub-fact of
    step_retained_bound. The field is already in the retained row buffer;
    a skipped old payload needs its WHOLE extent below the old top. *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From OC Require Import Types Gir WasmSub GirWasm GirWasmProof GirWasmFrag
  GirWasmMem GirWasmSim GirWasmLoop GirWasmArith GirWasmTick GirWasmTickOut
  GirWasmCarriedKeep GirWasmCarriedScan GirWasmCarriedScanValue GirWasmCarriedStep.
Import ListNotations.
Local Open Scope N_scope.
Set Default Timeout 20.

Lemma string_bound_shrink : forall m hp top field txt,
  rmem m hp YS field (GS txt) -> field + 8 <= top ->
  ldN m field + N.of_nat (String.length txt) <= top ->
  rmem m top YS field (GS txt).
Proof.
  intros m hp top field txt [Field [[Payload Bytes] Len]] F P.
  split; [unfold inb; exact F |]. split; [split; [unfold inb; exact P | exact Bytes] | exact Len].
Qed.

Theorem keep_str_retained_value : forall kp ks kl kd kf o p d input g1 s hp txt zs zl zf,
  NoDup [0%nat; kp; ks; kl; kd; kf] ->
  lv s ks (V32 zs) -> lv s kl (V32 zl) -> lv s kd (V32 d) -> lv s kf (V32 zf) ->
  (0 <= g1 /\ g1 <= d /\ d <= input)%Z -> Z.to_N input <= hp -> hp < 2 ^ 32 ->
  rmem (mem_bytes (s_mem s)) hp YS (Z.to_N p + o) (GS txt) ->
  Z.to_N p + o + 8 <= Z.to_N d ->
  ((ld (mem_bytes (s_mem s)) (Z.to_N p + o) 4 < g1)%Z ->
    ldN (mem_bytes (s_mem s)) (Z.to_N p + o) + N.of_nat (String.length txt) <= Z.to_N g1) ->
  let s' := keep_str_state ks kl kd kf o p d input g1 s in
  rmem (mem_bytes (s_mem s'))
    (kept_top (local32 s' kf) (Z.to_N (local32 s' kd)) hp) YS (Z.to_N p + o) (GS txt).
Proof.
  intros kp ks kl kd kf o p d input g1 s hp txt zs zl zf Nd Ks Kl Kd Kf Low Bound U32 R Field Old.
  cbv zeta.
  set (q := ld (mem_bytes (s_mem s)) (Z.to_N p + o) 4).
  set (n := ld (mem_bytes (s_mem s)) (Z.to_N p + o + 4) 4).
  set (s' := keep_str_state ks kl kd kf o p d input g1 s).
  assert (Value : rmem (mem_bytes (s_mem s')) hp YS (Z.to_N p + o) (GS txt)).
  { apply keep_str_value; [lia | exact Bound | exact U32 | exact R | auto]. }
  assert (Len : n = Z.of_nat (String.length txt)) by exact (proj2 (proj2 R)).
  assert (Cursor : local32 s' kd = if (Z.leb g1 q && Z.leb n (input - d))%bool then (d + n)%Z else d).
  { apply local32_lv. exact (keep_str_cursor kp ks kl kd kf o p d input g1 s zs zl zf Nd Ks Kl Kd Kf). }
  assert (Flag : local32 s' kf = if (Z.leb g1 q && negb (Z.leb n (input - d)))%bool then 1%Z else zf).
  { apply local32_lv. unfold s', keep_str_state. fold q n.
    repeat destruct (Z.leb _ _); cbn [andb negb]; klvs. }
  assert (Pointer : ldN (mem_bytes (s_mem s')) (Z.to_N p + o) =
    if (Z.leb g1 q && Z.leb n (input - d))%bool then Z.to_N d else Z.to_N q).
  { unfold s', keep_str_state. fold q n.
    destruct (Z.leb g1 q); [destruct (Z.leb n (input - d)) |];
      cbn [andb setl with_locals with_mem s_mem mem_bytes]; try reflexivity.
    apply str_patch_pointer. lia. }
  fold s'. rewrite Cursor, Flag. unfold kept_top.
  destruct (Z.leb g1 q) eqn:New.
  - destruct (Z.leb n (input - d)) eqn:Fit; cbn [andb negb] in *.
    + destruct (Z.eqb (wrap I32 zf) 0) eqn:Fallback; [| exact Value].
      apply Z.leb_le in Fit. apply (string_bound_shrink _ hp); [exact Value | lia |].
      rewrite Pointer, Len. rewrite Z2N.inj_add by lia. rewrite ZN_nat. lia.
    + change (Z.eqb (wrap I32 1) 0) with false. exact Value.
  - cbn [andb negb] in *. destruct (Z.eqb (wrap I32 zf) 0); [| exact Value].
    apply (string_bound_shrink _ hp); [exact Value | exact Field |].
    rewrite Pointer. apply Z.leb_gt in New. specialize (Old New). unfold ldN in Old. fold q in Old. lia.
Qed.

(** Execute keep_str, not merely the pure transformer. The retained top
    is read from its actual post-call cursor and fallback flag. *)
Theorem keep_str_retained_wp : forall M run kp ks kl kd kf o p d input g1 s st hp txt zs zl zf,
  NoDup [0%nat; kp; ks; kl; kd; kf] ->
  lv s 0 (V32 input) -> lv s kp (V32 p) -> lv s ks (V32 zs) ->
  lv s kl (V32 zl) -> lv s kd (V32 d) -> lv s kf (V32 zf) ->
  nth_error (s_globals s) 1 = Some (V32 g1) ->
  (0 <= p < 2 ^ 32)%Z -> (0 <= g1 /\ g1 <= d /\ d <= input)%Z -> (input < 2 ^ 32)%Z ->
  Z.to_N input <= hp -> hp < 2 ^ 32 -> hp <= mem_size (s_mem s) ->
  rmem (mem_bytes (s_mem s)) hp YS (Z.to_N p + o) (GS txt) ->
  Z.to_N p + o + 8 <= Z.to_N d ->
  ((ld (mem_bytes (s_mem s)) (Z.to_N p + o) 4 < g1)%Z ->
    ldN (mem_bytes (s_mem s)) (Z.to_N p + o) + N.of_nat (String.length txt) <= Z.to_N g1) ->
  wp M run (keep_str kp ks kl kd kf o) s st (fun s' st' => st' = st /\
    rmem (mem_bytes (s_mem s'))
      (kept_top (local32 s' kf) (Z.to_N (local32 s' kd)) hp) YS (Z.to_N p + o) (GS txt)).
Proof.
  intros M run kp ks kl kd kf o p d input g1 s st hp txt zs zl zf Nd K0 Kp Ks Kl Kd Kf G1 Rp Low Rin Bound U32 Size R Field Old.
  rewrite <- (app_nil_r (keep_str kp ks kl kd kf o)).
  apply (keep_str_wp M run kp ks kl kd kf o p d input g1 s st [] _ zs zl zf
    Nd K0 Kp Ks Kl Kd Kf G1 Rp); [lia | lia | exact Rin | |].
  - lia.
  - apply wp_nil. split; [reflexivity |].
    exact (keep_str_retained_value kp ks kl kd kf o p d input g1 s hp txt zs zl zf
      Nd Ks Kl Kd Kf Low Bound U32 R Field Old).
Qed.

Timeout 300 Print Assumptions string_bound_shrink.
Timeout 300 Print Assumptions keep_str_retained_value.
Timeout 300 Print Assumptions keep_str_retained_wp.
