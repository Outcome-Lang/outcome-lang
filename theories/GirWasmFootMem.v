(** * The footprint companion: memory lemmas (item 8a, F1)

    [rY] (the positional footprint of [GirWasmFoot]) through the memory
    lemmas of [GirWasmMem]: a value copied to a place outside [[a, b)]
    ([rY_reloc]), the bytes a store writes ([rY_bytes]), a value stored at
    or above the bound ([rY_anywhere]), and the loads of [load_at]
    ([load_at_wpF]). *)

From Stdlib Require Import ZArith NArith List Bool Lia.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Order Expr Plan Gir WasmSub GirWasm GirWasmAlloc GirWasmProof GirWasmFrag GirWasmMem
  GirWasmSim GirWasmFoot.
Import ListNotations.

Local Open Scope N_scope.

(** ** Lists of ol values under growth *)

Lemma cellsO_rty_mono : forall te a b m m' lim lim' l q, mono m m' lim lim' ->
  cells (rmem_ty m lim te) m lim q l -> cellsO (rtyO a b m te) a b m q l -> cellsO (rtyO a b m' te) a b m' q l.
Proof.
  intros te a b m m' lim lim' l. induction l as [|x r IHl]; intros q Hm Hc H; [exact I |].
  destruct Hc as [_ [Hb' [Hx Hc]]]. destruct H as [O1 [O2 O3]]. split; [exact O1 |].
  split; [eapply rtyO_mono; eauto |]. rewrite (mono_ldN m m' lim lim' q Hm) by (unfold inb, payload in *; lia).
  apply IHl; assumption.
Qed.

(** ** Copies *)

Lemma rtyO_reloc : forall t a b m m' lim lim' q d v, rmem_ty m lim t q v -> rtyO a b m t q v -> mono m m' lim lim' ->
  Sh m m' q d (msize_ty t) -> outs a b d (msize_ty t) -> rtyO a b m' t d v.
Proof.
  induction t as [| | | | ta IHa tb IHb | ta IHa tb IHb | te IHe]; intros a b m m' lim lim' q d v Hr H Hm S O;
    destruct v; cbn [rtyO rmem_ty msize_ty] in *; try contradiction; try exact I; try exact O.
  - destruct H as [_ H2]. split; [exact O |]. reloc_ld S. exact H2.
  - destruct l as [|x [|y [|z l]]]; try contradiction; try exact I. destruct Hr as [Hx Hy]. destruct H as [H1 H2].
    pose proof (up_ge (talign tb) (msize_ty ta) (talign_pos tb)) as U1.
    pose proof (up_ge 8 (up (talign tb) (msize_ty ta) + msize_ty tb) ltac:(lia)) as U2.
    split.
    + eapply IHa; [exact Hx | exact H1 | exact Hm | | eapply outs_sub; [| | exact O]; lia].
      rewrite <- (N.add_0_r q), <- (N.add_0_r d). eapply Sh_sub; [exact S | lia].
    + eapply IHb; [exact Hy | exact H2 | exact Hm | eapply Sh_sub; [exact S | lia] | eapply outs_sub; [| | exact O]; lia].
  - destruct Hr as [Hb [Hi [_ Hx]]]. destruct H as [_ [H2 H3]]. split; [exact O |]. reloc_ld S.
    split; [exact H2 |]. eapply rtyO_mono; eauto.
  - destruct Hr as [Hb [Hi [_ Hx]]]. destruct H as [_ [H2 H3]]. split; [exact O |]. reloc_ld S.
    split; [exact H2 |]. eapply rtyO_mono; eauto.
  - destruct Hr as [Hb Hc]. destruct H as [_ H2]. split; [exact O |]. reloc_ld S.
    eapply cellsO_rty_mono; eauto.
Qed.

Lemma fldstyO_reloc : forall tys a b m m' lim lim' q d off l, flds_ty m lim tys q off l -> fldstyO a b m tys q off l ->
  mono m m' lim lim' -> Sh m m' q d (ty_end tys off) -> outs a b d (ty_end tys off) -> fldstyO a b m' tys d off l.
Proof.
  induction tys as [|t tys IH]; intros a b m m' lim lim' q d off l Hf H Hm S O; destruct l as [|x l];
    cbn [fldstyO flds_ty] in *; auto.
  destruct Hf as [Hx Hl]. destruct H as [H1 H2].
  unfold ty_end in S, O. cbn [fold_left] in S, O. fold (ty_end tys (up (talign t) off + msize_ty t)) in S, O.
  pose proof (ty_end_ge tys (up (talign t) off + msize_ty t)).
  split; [| eapply IH; eauto].
  eapply rtyO_reloc; [exact Hx | exact H1 | exact Hm | eapply Sh_sub; [exact S | lia] | eapply outs_sub; [| | exact O]; lia].
Qed.

Lemma rY_reloc : forall t a b m m' lim lim' q d v, rY a b m lim t q v -> mono m m' lim lim' ->
  Sh m m' q d (msize t) -> d + msize t <= lim' -> outs a b d (msize t) -> rY a b m' lim' t d v.
Proof.
  intros t. induction t as [| | | | | ts IHts | ta tb IHa IHb | te IHe | te IHe | te IHe | te IHe | tys] using gty_ind';
    intros a b m m' lim lim' q d v H Hm S L O; destruct v; cbn [rY msize] in *; try contradiction; try exact I.
  - destruct H as [[Hb E] _]. split; [| exact O]. split; [unfold inb; lia |]. reloc_ld S. exact E.
  - destruct H as [[Hr [Hb E]] _]. split; [| exact O]. split; [exact Hr |]. split; [unfold inb; lia |]. reloc_ld S. exact E.
  - destruct H as [[Hb [Hs E]] [_ O2]]. split; [split; [unfold inb; lia |] | split; [exact O |]];
      reloc_ld S; [split; [eapply str_at_mono; eauto | exact E] | exact O2].
  - fold (fend ts 0) in S, L, O. pose proof (up_ge 8 (fend ts 0) ltac:(lia)) as U.
    assert (G : forall off l, flds (rY a b m lim) ts q off l -> Sh m m' q d (fend ts off) -> d + fend ts off <= lim' ->
                  outs a b d (fend ts off) -> flds (rY a b m' lim') ts d off l).
    { clear H S L U O l. induction IHts as [|t ts Ht Hts IH]; intros off l1 H1 S1 L1 O1; destruct l1 as [|x l1]; cbn [flds] in *; auto.
      destruct H1 as [Hx Hl]. unfold fend in S1, L1, O1. cbn [fold_left] in S1, L1, O1.
      fold (fend ts (up (galign t) off + msize t)) in S1, L1, O1.
      pose proof (fend_ge ts (up (galign t) off + msize t)).
      split; [| eapply IH; eauto].
      eapply Ht; [exact Hx | exact Hm | eapply Sh_sub; [exact S1 | lia] | lia | eapply outs_sub; [| | exact O1]; lia]. }
    apply G; [exact H | intros i Hi; apply S; lia | lia | eapply outs_sub; [| | exact O]; lia].
  - destruct H as [[Hb Hs] [_ O2]]. reloc_ld S. split; [split; [unfold inb; lia |] | split; [exact O | exact O2]].
    eapply sumb_mono; [exact Hm | intros; eapply rY_mono; eauto | intros; eapply rY_mono; eauto | exact Hs].
  - destruct H as [[Hb Hs] [_ O2]]. reloc_ld S. split; [split; [unfold inb; lia |] | split; [exact O | exact O2]].
    eapply sumb_mono; [exact Hm | intros; eapply rY_mono; eauto | intros; eapply rY_mono; eauto | exact Hs].
  - destruct H as [[Hb Hc] [_ O2]]. reloc_ld S. split; [split; [unfold inb; lia |] | split; [exact O |]].
    + eapply cells_mono; [exact Hm | intros; eapply rY_mono; eauto | exact Hc].
    + eapply cellsO_mono; [exact Hm | | exact Hc | exact O2]. intros; exact I.
  - destruct H as [[Hb Hc] _]. reloc_ld S. split; [split; [unfold inb; lia |] | exact O].
    eapply arr_mono; [exact Hm | intros; eapply rY_mono; eauto | exact Hc].
  - destruct H as [[Hb Hc] _]. reloc_ld S. split; [split; [unfold inb; lia |] | exact O].
    eapply arr_mono; [exact Hm | intros; eapply rY_mono; eauto | exact Hc].
  - destruct H as [[Hb Hc] _]. reloc_ld S. split; [split; [unfold inb; lia |] | exact O].
    eapply arr_mono; [exact Hm | intros; eapply rY_mono; eauto | exact Hc].
  - destruct H as [[Hb Hc] _]. reloc_ld S. split; [split; [unfold inb; lia |] | exact O].
    eapply hdr_mono; [exact Hm | intros; eapply rY_mono; eauto | exact Hc].
  - destruct H as [gs [Hr [Hf Ho]]]. exists gs. split; [exact Hr |].
    pose proof (up_ge 8 (ty_end tys 0) ltac:(lia)) as U.
    split; [eapply flds_ty_reloc; [exact Hf | exact Hm | intros i Hi; apply S; lia | lia] |].
    eapply fldstyO_reloc; [exact Hf | exact Ho | exact Hm | intros i Hi; apply S; lia | eapply outs_sub; [| | exact O]; lia].
Qed.

(** ** Stores *)

Lemma rY_bytes : forall t a b mc mf hp lim p ws v, fsY a b mc hp t ws v ->
  (forall x, x < hp -> mf x = mc x) -> hp <= lim -> lim < 2 ^ 32 -> p + msize t <= lim ->
  read_bytes mf p (N.to_nat (msize t)) = fbytes mc t ws -> outs a b p (msize t) -> rY a b mf lim t p v.
Proof.
  intros t a b mc mf hp lim p ws v Hf Hs Hl H32 Hp E O.
  pose proof (fsY_rflat _ _ _ _ _ _ _ Hf) as Hr.
  pose proof (rmem_bytes t mc mf hp lim p ws v Hr Hs Hl H32 Hp E) as Hm0.
  assert (Hm : mono mc mf hp lim) by (split; [intros x Hx; apply Hs, Hx | exact Hl]).
  destruct t; cbn [fsY] in Hf;
    repeat match goal with H : match ?x with _ => _ end |- _ => destruct x; try contradiction end;
    try contradiction; cbn [rmem rY msize fbytes] in *.
  - exact I.
  - split; [exact Hm0 | exact O].
  - split; [exact Hm0 | exact O].
  - (* string *)
    split; [exact Hm0 | split; [exact O |]].
    destruct Hf as [[Hq [En Hst]] Os].
    change (N.to_nat 8) with (4 + 4)%nat in E. rewrite read_bytes_split in E.
    apply app_len_inj in E as [E3 _]; [| rewrite read_bytes_length, le_bytes_length; reflexivity].
    unfold ldN. rewrite (ld_bytes _ _ _ _ E3), le4 by exact Hq. exact Os.
  - (* record *)
    destruct Hf as [Hq Hrec]. rewrite (wrap_small I32) in E by (rewrite modulus32; lia).
    change (rY a b mf lim (YT ts) p (GT l)). eapply rY_reloc; [| exact Hm | apply read_sh; exact E | exact Hp | exact O].
    cbn [rY]. exact Hrec.
  - destruct Hf as [[Hq Hsb] Ot]. change (N.to_nat 4) with 4%nat in E. unfold ldN in *.
    rewrite (ld_bytes _ _ _ _ E), le4 in * by exact Hq.
    split; [split; [exact (proj1 Hm0) |] | split; [exact O | exact Ot]].
    eapply sumb_mono; [exact Hm | intros; eapply rY_mono; eauto | intros; eapply rY_mono; eauto | exact Hsb].
  - destruct Hf as [[Hq Hsb] Ot]. change (N.to_nat 4) with 4%nat in E. unfold ldN in *.
    rewrite (ld_bytes _ _ _ _ E), le4 in * by exact Hq.
    split; [split; [exact (proj1 Hm0) |] | split; [exact O | exact Ot]].
    eapply sumb_mono; [exact Hm | intros; eapply rY_mono; eauto | intros; eapply rY_mono; eauto | exact Hsb].
  - destruct Hf as [[Hq Hc] Oc]. change (N.to_nat 4) with 4%nat in E. unfold ldN in *.
    rewrite (ld_bytes _ _ _ _ E), le4 in * by exact Hq.
    split; [split; [exact (proj1 Hm0) |] | split; [exact O |]].
    + eapply cells_mono; [exact Hm | intros; eapply rY_mono; eauto | exact Hc].
    + eapply cellsO_mono; [exact Hm | | exact Hc | exact Oc]. intros; exact I.
  - destruct Hf as [Hq [Hc Ha]]. split; [| exact O]. split; [exact (proj1 Hm0) |].
    destruct Hm0 as [_ [_ [_ Hm0]]].
    change (N.to_nat 8) with (4 + 4)%nat in E. rewrite read_bytes_split in E.
    apply app_len_inj in E as [E3 E4]; [| rewrite read_bytes_length, le_bytes_length; reflexivity].
    replace (p + N.of_nat 4) with (p + 4) in E4 by lia.
    unfold ldN. rewrite (ld_bytes _ _ _ _ E3), (ld_bytes _ _ _ _ E4), !le4 by assumption.
    eapply arr_mono; [exact Hm | intros; eapply rY_mono; eauto | exact Ha].
  - destruct Hf as [Hq [Hc Ha]]. split; [| exact O]. split; [exact (proj1 Hm0) |].
    change (N.to_nat 8) with (4 + 4)%nat in E. rewrite read_bytes_split in E.
    apply app_len_inj in E as [E3 E4]; [| rewrite read_bytes_length, le_bytes_length; reflexivity].
    replace (p + N.of_nat 4) with (p + 4) in E4 by lia.
    unfold ldN. rewrite (ld_bytes _ _ _ _ E3), (ld_bytes _ _ _ _ E4), !le4 by assumption.
    eapply arr_mono; [exact Hm | intros; eapply rY_mono; eauto | exact Ha].
  - destruct Hf as [Hq [Hc Ha]]. split; [| exact O]. split; [exact (proj1 Hm0) |].
    change (N.to_nat 8) with (4 + 4)%nat in E. rewrite read_bytes_split in E.
    apply app_len_inj in E as [E3 E4]; [| rewrite read_bytes_length, le_bytes_length; reflexivity].
    replace (p + N.of_nat 4) with (p + 4) in E4 by lia.
    unfold ldN. rewrite (ld_bytes _ _ _ _ E3), (ld_bytes _ _ _ _ E4), !le4 by assumption.
    eapply arr_mono; [exact Hm | intros; eapply rY_mono; eauto | exact Ha].
  - destruct Hf as [Hq Hh]. change (N.to_nat 4) with 4%nat in E. unfold ldN in *.
    rewrite (ld_bytes _ _ _ _ E), le4 in * by exact Hq.
    split; [split; [exact (proj1 Hm0) |] | exact O].
    eapply hdr_mono; [exact Hm | intros; eapply rY_mono; eauto | exact Hh].
  - destruct Hf as [Hq [gs [Hrr [Hfl Ho]]]]. rewrite (wrap_small I32) in E by (rewrite modulus32; lia).
    change (rY a b mf lim (YRaw tys) p (GL l)). eapply rY_reloc; [| exact Hm | apply read_sh; exact E | exact Hp | exact O].
    cbn [rY]. exists gs. auto.
Qed.

(** ** A value at or above the bound reads nothing *)

Lemma rtyO_anywhere : forall t a b m lim q v, rmem_ty m lim t q v -> lim <= q -> forall q', rtyO a b m t q' v.
Proof.
  induction t as [| | | | ta IHa tb IHb | ta IHa tb IHb | te IHe]; intros a b m lim q v H L q';
    destruct v; cbn [rmem_ty rtyO] in *; try contradiction; try exact I; unfold inb in *.
  - destruct H as [Hb _]. lia.
  - destruct H as [_ [Hb _]]. lia.
  - destruct H as [Hb _]. lia.
  - destruct l as [|x [|y [|z l]]]; try contradiction; try exact I. destruct H as [Hx Hy].
    split; [eapply IHa; [exact Hx | lia] | eapply IHb; [exact Hy | lia]].
  - destruct H as [Hb _]. lia.
  - destruct H as [Hb _]. lia.
  - destruct H as [Hb _]. lia.
Qed.

Lemma fldstyO_anywhere : forall tys a b m lim q off l, flds_ty m lim tys q off l -> lim <= q ->
  forall q', fldstyO a b m tys q' off l.
Proof.
  induction tys as [|t tys IH]; intros a b m lim q off l H L q'; destruct l as [|x l]; cbn [flds_ty fldstyO] in *; auto.
  destruct H as [Hx Hl]. split; [eapply rtyO_anywhere; [exact Hx | lia] | eapply IH; eauto].
Qed.

Lemma rY_anywhere : forall t a b m lim p v, rY a b m lim t p v -> lim <= p -> forall p', rY a b m lim t p' v.
Proof.
  intros t. induction t as [| | | | | ts IHts | ta tb IHa IHb | te IHe | te IHe | te IHe | te IHe | tys] using gty_ind';
    intros a b m lim p v H L p'; destruct v; cbn [rY] in *; try contradiction; try exact I; unfold inb in *;
    try (destruct H as [[Hb _] _]; lia); try (destruct H as [[_ [Hb _]] _]; lia).
  - assert (G : forall off l, flds (rY a b m lim) ts p off l -> flds (rY a b m lim) ts p' off l).
    { clear H. induction IHts as [|t ts Ht Hts IH]; intros off l1 H1; destruct l1 as [|x l1]; cbn [flds] in *; auto.
      destruct H1 as [Hx Hl]. split; [eapply Ht; [exact Hx | lia] | apply IH, Hl]. }
    apply G, H.
  - destruct H as [gs [Hr [Hf _]]]. exists gs. split; [exact Hr |].
    split; [eapply flds_ty_anywhere; [exact Hf | lia] | eapply fldstyO_anywhere; [exact Hf | lia]].
Qed.

(** ** Loads *)

Lemma rec_addrY : forall a b m lim t v p off z, p < 2 ^ 32 -> lim < 2 ^ 32 -> rY a b m lim t (p + off) v ->
  z = wrap I32 (Z.of_N p + Z.of_N off) -> (0 <= z < 2 ^ 32)%Z /\ rY a b m lim t (Z.to_N z) v.
Proof.
  intros a b m lim t v p off z Hp H32 H ->. split; [unfold wrap, modulus; cbn [width]; apply Z.mod_pos_bound; lia |].
  destruct (N.lt_ge_cases (p + off) (2 ^ 32)) as [L | L].
  - rewrite (wrap_small I32) by (rewrite modulus32; lia). rewrite <- N2Z.inj_add, N2Z.id. exact H.
  - eapply rY_anywhere; [exact H | lia].
Qed.

Lemma load_at_wpF : forall M run kp off t s st p v lim a b (Q : state -> list val -> Prop),
  nth_error (s_locals s) kp = Some (V32 (Z.of_N p)) -> p < 2 ^ 32 -> rY a b (mem_bytes (s_mem s)) lim t (p + off) v ->
  lim <= mem_size (s_mem s) -> lim < 2 ^ 32 ->
  (forall ws, fsY a b (mem_bytes (s_mem s)) lim t ws v -> Q s (rev ws ++ st)) ->
  wp M run (load_at kp off t) s st Q.
Proof.
  intros M run kp off t s st p v lim a b Q Hkp Hp H Hm H32 HQ.
  assert (Ep : (0 <= Z.of_N p < 2 ^ 32)%Z) by lia.
  pose proof (rY_rmem _ _ _ _ _ _ _ H) as Hr.
  destruct t; destruct v; cbn [rY] in H; cbn [rmem] in Hr; try contradiction; unfold load_at; unfold inb, ldN in H, Hr.
  { apply wp_nil. apply (HQ []). exact I. }
  { apply wp_lget with (w := V32 (Z.of_N p)); [exact Hkp |].
    apply wp_load32; [exact Ep | rewrite N2Z.id; lia |]. apply wp_nil. rewrite N2Z.id.
    apply (HQ [_]). exact (proj2 (proj1 H)). }
  { apply wp_lget with (w := V32 (Z.of_N p)); [exact Hkp |].
    apply wp_load64; [exact Ep | rewrite N2Z.id; lia |]. apply wp_nil. rewrite N2Z.id.
    apply (HQ [_]). destruct H as [[Hr' [_ E]] _]. split; [exact Hr' | first [exact E | symmetry; exact E]]. }
  { apply wp_lget with (w := V32 (Z.of_N p)); [exact Hkp |].
    apply wp_load32; [exact Ep | rewrite N2Z.id; lia |].
    apply wp_lget with (w := V32 (Z.of_N p)); [exact Hkp |].
    apply wp_load32; [exact Ep | rewrite N2Z.id; lia |]. apply wp_nil. rewrite N2Z.id, N.add_assoc.
    apply (HQ [_; _]). destruct H as [[_ [Hs E]] [_ O2]].
    split; [split; [apply ld4_range |]; split; [first [exact E | symmetry; exact E] | exact Hs] |].
    exact O2. }
  all: try (apply wp_lget with (w := V32 (Z.of_N p)); [exact Hkp |];
            apply wp_load32; [exact Ep | rewrite N2Z.id; lia |];
            apply wp_lget with (w := V32 (Z.of_N p)); [exact Hkp |];
            apply wp_load32; [exact Ep | rewrite N2Z.id; lia |]; apply wp_nil; rewrite N2Z.id, N.add_assoc;
            apply (HQ [_; _]); destruct H as [[_ A] _]; split; [apply ld4_range |]; split; [apply ld4_range | exact A]; fail).
  all: try (apply wp_lget with (w := V32 (Z.of_N p)); [exact Hkp |];
            apply wp_load32; [exact Ep | rewrite N2Z.id; lia |]; apply wp_nil; rewrite N2Z.id;
            apply (HQ [_]);
            first [ destruct H as [[_ Hs] [_ O2]]; split; [split; [apply ld4_range | exact Hs] | exact O2]
                  | destruct H as [[_ Hh] _]; split; [apply ld4_range | exact Hh] ]; fail).
  all: apply wp_lget with (w := V32 (Z.of_N p)); [exact Hkp |];
       apply wp_cons; cbn [step exec_basic mkval]; apply wp_cons; cbn [step exec_basic as_t eval_bin mkval];
       apply wp_nil; rewrite ?wrap32_wrap, ?wrap_add32, ?wrap32_wrap.
  all: first [ destruct (rec_addrY _ _ _ _ (YT _) (GT _) _ _ _ Hp H32 H eq_refl) as [Ha Hr2]
              | destruct (rec_addrY _ _ _ _ (YRaw _) (GL _) _ _ _ Hp H32 H eq_refl) as [Ha Hr2] ];
       apply (HQ [_]); cbn [fsY]; split; [exact Ha | exact Hr2].
Qed.

Print Assumptions rY_bytes.
Print Assumptions load_at_wpF.
