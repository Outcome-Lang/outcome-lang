(** * Semantic output preservation through an active carried string scan

    Unlike oinvF, saved_outputs does not assert equality of all old bytes:
    keep_str really changes pointer fields below the old arena top. Its
    two footprints protect outputs from the scanned row buffer and gap. *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From OC Require Import Types Gir WasmSub WasmCodec GirWasm GirWasmProof
  GirWasmFrag GirWasmMem GirWasmSim GirWasmLoop GirWasmLoopSim GirWasmArith
  GirWasmTick GirWasmTickOut GirWasmFoot GirWasmFootUnion GirWasmFootOut
  GirWasmCarried GirWasmCarriedKeep GirWasmCarriedScan GirWasmCarriedTab
  GirWasmCarriedEpilogue.
Import ListNotations.
Local Open Scope N_scope.
Set Default Timeout 20.

Definition saved_outputs (a b c d hp h : N) (tys : list (list ty))
    (rows : list (list (list value))) (s : state) : Prop :=
  hp <= mem_size (s_mem s) /\ List.length rows = List.length tys /\
  forall i ts rs, nth_error tys i = Some ts -> nth_error rows i = Some rs ->
    out_atF a b c d (mem_bytes (s_mem s)) hp (h + 8 * N.of_nat i) ts rs.

Lemma oinvF_saved_outputs : forall a b c d m0 hp0 h n tys rows s hp,
  oinvF a b c d m0 hp0 h n tys rows s hp -> saved_outputs a b c d hp h tys rows s.
Proof.
  intros a b c d m0 hp0 h n tys rows s hp O.
  pose proof O as [A [_ [_ [_ [Len _]]]]].
  destruct A as (tail & E & Size & Rest).
  split; [exact Size |]. split; [exact Len |]. intros.
  eapply oinvF_output; eauto.
Qed.

Lemma saved_outputs_decode : forall a b c d hp h tys rows s,
  saved_outputs a b c d hp h tys rows s -> forallb (forallb wc_flat) tys = true ->
  decode_rels (getm (s_mem s)) tys (N.to_nat h) = if wc_oks tys rows then Some rows else None.
Proof.
  intros a b c d hp h tys rows s [Size [Len Out]] Flat.
  apply (decode_outs (s_mem s) hp tys rows h Flat Len Size).
  intros i ts rs Et Er. eapply out_atF_out_at. exact (Out i ts rs Et Er).
Qed.

Lemma saved_outputs_frame : forall a b c d hp h tys rows s s',
  saved_outputs a b c d hp h tys rows s ->
  mem_pages (s_mem s') = mem_pages (s_mem s) ->
  agree_union a b c d hp (mem_bytes (s_mem s)) (mem_bytes (s_mem s')) ->
  outs a b h (8 * N.of_nat (List.length tys)) ->
  outs c d h (8 * N.of_nat (List.length tys)) ->
  saved_outputs a b c d hp h tys rows s'.
Proof.
  intros a b c d hp h tys rows s s' [Size [Len Out]] Pages Ag Hh Hg.
  split; [unfold mem_size in *; rewrite Pages; exact Size |]. split; [exact Len |].
  intros i ts rs Et Er. eapply out_atF_union_write; [exact Ag | | exact (Out i ts rs Et Er)].
  intros x Hx. apply Ag.
  - pose proof (out_atF_out_at _ _ _ _ _ _ _ _ _ (Out i ts rs Et Er)) as At.
    destruct At as [Ib Rest]. unfold inb in Ib. lia.
  - assert (Hi : (i < List.length tys)%nat) by (apply nth_error_Some; congruence). apply (Hh x); lia.
  - assert (Hi : (i < List.length tys)%nat) by (apply nth_error_Some; congruence). apply (Hg x); lia.
Qed.

(** Every branch is framed. The successful branch writes the pointer
    field inside [a,b) and a payload wholly inside the host's unused gap. *)
Lemma keep_str_union_frame : forall ks kl kd kf o p d input g1 s a b hp,
  (0 <= g1 /\ g1 <= d <= input)%Z ->
  a <= Z.to_N p + o -> Z.to_N p + o + 4 <= b ->
  agree_union a b (Z.to_N g1) (Z.to_N input) hp (mem_bytes (s_mem s))
    (mem_bytes (s_mem (keep_str_state ks kl kd kf o p d input g1 s))).
Proof.
  intros ks kl kd kf o p d input g1 s a b hp Range FieldLo FieldHi.
  unfold keep_str_state.
  set (q := ld (mem_bytes (s_mem s)) (Z.to_N p + o) 4).
  set (len := ld (mem_bytes (s_mem s)) (Z.to_N p + o + 4) 4).
  destruct (g1 <=? q)%Z; [destruct (len <=? input - d)%Z eqn:Fit |];
    cbn [setl with_locals with_mem s_mem mem_bytes]; try (intros; reflexivity).
  apply Z.leb_le in Fit.
  assert (Nonneg : (0 <= len)%Z) by (unfold len; pose proof (ld4_range (mem_bytes (s_mem s)) (Z.to_N p + o + 4)); lia).
  intros x Hx Hfield Hgap. apply str_patch_out; lia.
  all: intros x Hx Ha Hg; reflexivity.
Qed.

Lemma keep_fields_union_frame : forall os kp ke ks kl kd kf p e input g1 s a b hp,
  NoDup [0%nat; kp; ke; ks; kl; kd; kf] ->
  keep_ctrl kp ke ks kl kd kf p e input g1 s ->
  (0 <= g1 <= local32 s kd)%Z ->
  (forall o, In o os -> a <= Z.to_N p + o /\ Z.to_N p + o + 4 <= b) ->
  (g1 <= local32 (keep_fields_state ks kl kd kf os p input g1 s) kd)%Z /\
  agree_union a b (Z.to_N g1) (Z.to_N input) hp (mem_bytes (s_mem s))
    (mem_bytes (s_mem (keep_fields_state ks kl kd kf os p input g1 s))).
Proof.
  induction os as [|o os IH]; intros kp ke ks kl kd kf p e input g1 s a b hp Nd Ctrl Low Fields.
  - cbn [keep_fields_state]. split; [lia | intros x Hx Ha Hg; reflexivity].
  - pose proof Ctrl as [K0 [Kp [Ke [G [d [zs [zl [zf [Db [Kd [Ks [Kl Kf]]]]]]]]]]]].
    assert (D : local32 s kd = d) by (apply local32_lv; exact Kd).
    assert (Nd' : NoDup [0%nat; kp; ks; kl; kd; kf])
      by exact (NoDup_remove_1 [0%nat; kp] [ks; kl; kd; kf] ke Nd).
    destruct (keep_str_cursor_bound kp ks kl kd kf o p d input g1 s zs zl zf
      Nd' Ks Kl Kd Kf (proj2 Db)) as [d' [Dd' Kd']].
    set (s1 := keep_str_state ks kl kd kf o p (local32 s kd) input g1 s).
    assert (C1 : keep_ctrl kp ke ks kl kd kf p e input g1 s1) by (apply keep_str_ctrl; assumption).
    assert (Low1 : (0 <= g1 <= local32 s1 kd)%Z).
    { unfold s1. rewrite D, (local32_lv _ _ _ Kd'). rewrite D in Low. lia. }
    destruct (Fields o (or_introl eq_refl)) as [FLo FHi].
    pose proof (keep_str_union_frame ks kl kd kf o p d input g1 s a b hp
      ltac:(rewrite D in Low; lia) FLo FHi) as Ag1.
    destruct (IH kp ke ks kl kd kf p e input g1 s1 a b hp Nd C1 Low1
      ltac:(intros x Hx; apply Fields; right; exact Hx)) as [Lo2 Ag2].
    cbn [keep_fields_state]. fold s1. split; [exact Lo2 |].
    intros x Hx Ha Hg. rewrite (Ag2 x Hx Ha Hg). unfold s1. rewrite D.
    exact (Ag1 x Hx Ha Hg).
Qed.

(** The string whose field changes retains its value in every branch.
    For a successful copy its new payload is bounded by the new cursor. *)
Theorem keep_str_value : forall ks kl kd kf o p d input g1 s hp txt,
  (0 <= d <= input)%Z -> Z.to_N input <= hp -> hp < 2 ^ 32 ->
  rmem (mem_bytes (s_mem s)) hp YS (Z.to_N p + o) (GS txt) ->
  (Z.to_N p + o + 8 <= Z.to_N d \/ Z.to_N input <= Z.to_N p + o) ->
  rmem (mem_bytes (s_mem (keep_str_state ks kl kd kf o p d input g1 s)))
    hp YS (Z.to_N p + o) (GS txt).
Proof.
  intros ks kl kd kf o p d input g1 s hp txt Db Bound U32 R Dis.
  pose proof R as [Field [[Payload Bytes] Len]].
  unfold keep_str_state. rewrite Len.
  destruct (g1 <=? ld (mem_bytes (s_mem s)) (Z.to_N p + o) 4)%Z;
    [destruct (Z.of_nat (String.length txt) <=? input - d)%Z eqn:Fit |];
    cbn [setl with_locals with_mem s_mem mem_bytes]; try exact R.
  apply Z.leb_le in Fit. rewrite ZN_nat.
  apply (str_patch_string _ hp); try exact R; unfold inb in *; try lia.
Qed.

Timeout 300 Print Assumptions oinvF_saved_outputs.
Timeout 300 Print Assumptions saved_outputs_decode.
Timeout 300 Print Assumptions saved_outputs_frame.
Timeout 300 Print Assumptions keep_str_union_frame.
Timeout 300 Print Assumptions keep_fields_union_frame.
Timeout 300 Print Assumptions keep_str_value.

Lemma local32_setl_other : forall s k i v w,
  lv s k w -> i <> k -> local32 (setl s k v) i = local32 s i.
Proof.
  intros s k i v w K Ne. unfold local32. rewrite (setl_ne s k v i w K Ne). reflexivity.
Qed.

(** This covers the ACTIVE scan, including every row from low-water to
    count, arbitrary string columns, successful copies and fallback.
    The output footprint excludes the scanned buffer, not just headers.
    Table ownership/value restoration is a separate obligation. *)
Theorem keep_tab_outputs_sound : forall M kp ke ks kl kd kf j tys p lo count zp ze input g1
    F s st hp h outtys rows a b,
  let rs := Z.of_N (msize (tab_ty tys)) in
  NoDup [0%nat; kp; ke; ks; kl; kd; kf] ->
  str_offs tys <> [] -> (lo < count)%nat ->
  keep_ctrl kp ke ks kl kd kf zp ze input g1 s ->
  (g1 <= local32 s kd)%Z ->
  tab_hdr j < 2 ^ 32 -> tab_hdr j + 16 <= mem_size (s_mem s) ->
  ld (mem_bytes (s_mem s)) (tab_hdr j) 4 = p ->
  ld (mem_bytes (s_mem s)) (tab_hdr j + 4) 4 = Z.of_nat count ->
  ld (mem_bytes (s_mem s)) (tab_hdr j + 12) 4 = Z.of_nat lo ->
  (0 < rs < 2 ^ 32)%Z -> (p + Z.of_nat count * rs < 2 ^ 32)%Z ->
  (0 <= g1 < 2 ^ 32)%Z -> (input < 2 ^ 32)%Z ->
  a <= Z.to_N p -> Z.to_N (p + Z.of_nat count * rs) <= b ->
  Z.to_N (p + Z.of_nat count * rs) <= hp ->
  saved_outputs a b (Z.to_N g1) (Z.to_N input) hp h outtys rows s ->
  outs a b h (8 * N.of_nat (List.length outtys)) ->
  outs (Z.to_N g1) (Z.to_N input) h (8 * N.of_nat (List.length outtys)) ->
  forallb (forallb wc_flat) outtys = true ->
  wp M (exec F M) (keep_tab kp ke ks kl kd kf j tys) s st (fun s' st' =>
    st' = st /\ saved_outputs a b (Z.to_N g1) (Z.to_N input) hp h outtys rows s' /\
    decode_rels (getm (s_mem s')) outtys (N.to_nat h) =
      if wc_oks outtys rows then Some rows else None).
Proof.
  intros M kp ke ks kl kd kf j tys p lo count zp ze input g1 F s st hp h outtys rows a b rs
    Nd Os Active Ctrl Low Header HeaderMem Ptr Count Lowwater Rrs Rend Rg Rin
    BufferLo BufferHi BufferMem Outputs DescBuf DescGap Flat.
  assert (Rp : (0 <= p)%Z) by (rewrite <- Ptr; pose proof (ld4_range (mem_bytes (s_mem s)) (tab_hdr j)); lia).
  set (K := fun (_ : nat) (s' : state) =>
    saved_outputs a b (Z.to_N g1) (Z.to_N input) hp h outtys rows s' /\
    (g1 <= local32 s' kd)%Z).
  replace (keep_tab kp ke ks kl kd kf j tys) with
    (keep_tab kp ke ks kl kd kf j tys ++ []) by apply app_nil_r.
  eapply keep_tab_wp with (K := K) (p := p) (lo := lo) (count := count) (zp := zp) (ze := ze)
    (b := input) (g1 := g1); try exact Nd; try exact Os; try exact Active; try exact Ctrl;
    try exact Header; try exact HeaderMem; try exact Ptr; try exact Count; try exact Lowwater;
    try exact (proj2 Rrs); try exact Rend; try exact Rg; try exact Rin.
  - intros i sx [Outx Lox]. destruct Outx as [Memx Rest].
    change (Z.to_N (p + Z.of_nat count * rs) <= mem_size (s_mem sx)). lia.
  - intros i sx Ii [Outx Lox] Cx.
    assert (Offsets : forall o, In o (str_offs tys) ->
      a <= Z.to_N (p + Z.of_nat i * rs) + o /\ Z.to_N (p + Z.of_nat i * rs) + o + 4 <= b).
    { intros o Ho. pose proof (str_offs_bound tys o Ho) as Off. fold (tab_ty tys) in Off.
      assert (Nonneg : (0 <= Z.of_nat i * rs)%Z) by (apply Z.mul_nonneg_nonneg; lia).
      assert (End : (Z.of_nat i * rs + rs <= Z.of_nat count * rs)%Z).
      { rewrite <- Z.mul_succ_l. apply Z.mul_le_mono_nonneg_r; lia. }
      unfold rs in *. lia. }
    destruct (keep_fields_union_frame (str_offs tys) kp ke ks kl kd kf
      (p + Z.of_nat i * rs) (p + Z.of_nat count * rs) input g1 sx a b hp
      Nd Cx ltac:(lia) Offsets) as [LoFields Ag].
    pose proof (keep_fields_ctrl (str_offs tys) kp ke ks kl kd kf
      (p + Z.of_nat i * rs) (p + Z.of_nat count * rs) input g1 sx Nd Cx) as CF.
    pose proof (proj1 (proj2 CF)) as KP.
    split.
    + eapply saved_outputs_frame; [exact Outx | | | exact DescBuf | exact DescGap].
      * unfold keep_row_state. rewrite setl_mem. apply keep_fields_pages.
      * unfold keep_row_state. rewrite setl_mem. exact Ag.
    + unfold keep_row_state. rewrite local32_setl_other with (w := V32 (p + Z.of_nat i * rs));
        [exact LoFields | exact KP | dk].
  - split; [exact Outputs |]. unfold keep_tab_init.
    (* The scratch writes leave kd alone; use their actual old values. *)
    pose proof Ctrl as [K0 [Kp [Ke Rest]]].
    rewrite (local32_setl_other _ kp kd _ (V32 p)) by (first [klvs | dk]).
    rewrite (local32_setl_other _ ke kd _ (V32 ze)) by (first [klvs | dk]).
    rewrite (local32_setl_other _ kp kd _ (V32 zp)) by (first [klvs | dk]). exact Low.
  - intros sx [Outx Lox] Cx. apply wp_nil. split; [reflexivity |]. split; [exact Outx |].
    eapply saved_outputs_decode; [exact Outx | exact Flat].
Qed.

Timeout 300 Print Assumptions local32_setl_other.
Timeout 300 Print Assumptions keep_tab_outputs_sound.

(** Operational value theorem for the patched string, using the actual
    keep_str instruction sequence rather than an assumed transition. *)
Theorem keep_str_value_wp : forall M run kp ks kl kd kf o p d input g1 s st hp txt zs zl zf,
  NoDup [0%nat; kp; ks; kl; kd; kf] ->
  lv s 0 (V32 input) -> lv s kp (V32 p) -> lv s ks (V32 zs) ->
  lv s kl (V32 zl) -> lv s kd (V32 d) -> lv s kf (V32 zf) ->
  nth_error (s_globals s) 1 = Some (V32 g1) ->
  (0 <= p < 2 ^ 32)%Z -> (0 <= g1 < 2 ^ 32)%Z ->
  (0 <= d <= input)%Z -> (input < 2 ^ 32)%Z ->
  Z.to_N input <= hp -> hp < 2 ^ 32 -> hp <= mem_size (s_mem s) ->
  rmem (mem_bytes (s_mem s)) hp YS (Z.to_N p + o) (GS txt) ->
  (Z.to_N p + o + 8 <= Z.to_N d \/ Z.to_N input <= Z.to_N p + o) ->
  wp M run (keep_str kp ks kl kd kf o) s st (fun s' st' =>
    st' = st /\ rmem (mem_bytes (s_mem s')) hp YS (Z.to_N p + o) (GS txt)).
Proof.
  intros M run kp ks kl kd kf o p d input g1 s st hp txt zs zl zf
    Nd K0 Kp Ks Kl Kd Kf Global Rp Rg Db Rin Bound U32 Size R Dis.
  replace (keep_str kp ks kl kd kf o) with (keep_str kp ks kl kd kf o ++ []) by apply app_nil_r.
  apply (keep_str_wp M run kp ks kl kd kf o p d input g1 s st [] _ zs zl zf
    Nd K0 Kp Ks Kl Kd Kf Global Rp Rg Db Rin).
  - destruct R as [Ib Rest]. unfold inb in Ib. lia.
  - apply wp_nil. split; [reflexivity |].
    exact (keep_str_value ks kl kd kf o p d input g1 s hp txt Db Bound U32 R Dis).
Qed.

Timeout 300 Print Assumptions keep_str_value_wp.
