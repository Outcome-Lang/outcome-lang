(** * Semantic epilogue frames and the unchanged-table execution case *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From OC Require Import Types Gir WasmSub WasmCodec GirWasm GirWasmProof
  GirWasmFrag GirWasmMem GirWasmSim GirWasmLoop GirWasmLoopSim GirWasmArith GirWasmTick
  GirWasmTickOut GirWasmFoot GirWasmFootUnion GirWasmFootOut
  GirWasmCarried GirWasmCarriedHdr GirWasmCarriedCounts GirWasmCarriedLayout
  GirWasmCarriedKeep GirWasmCarriedMove GirWasmCarriedScan GirWasmCarriedTab
  GirWasmCarriedFinish GirWasmCarriedOwn.
Import ListNotations.
Local Open Scope N_scope.
Set Default Timeout 20.

(** This proves equality of the decoded relations, not merely bytes.
    The descriptor stores remain separate because out_atF exempts them. *)
Theorem oinvF_decode_union : forall a b c d m0 hp0 h n outs rd s hp m',
  oinvF a b c d m0 hp0 h n outs rd s hp ->
  forallb (forallb wc_flat) outs = true -> hp <= mem_size m' ->
  agree_union a b c d hp (mem_bytes (s_mem s)) (mem_bytes m') ->
  (forall i x, (i < List.length outs)%nat ->
    h + 8 * N.of_nat i <= x < h + 8 * N.of_nat i + 8 ->
    mem_bytes m' x = mem_bytes (s_mem s) x) ->
  decode_rels (getm m') outs (N.to_nat h) =
    if wc_oks outs rd then Some rd else None.
Proof.
  intros a b c d m0 hp0 h n outs rd s hp m' O Flat Bound Ag Desc.
  pose proof O as [_ [_ [_ [_ [Len _]]]]].
  apply (decode_outs m' hp outs rd h Flat Len Bound).
  intros i tys rows Ei Er. eapply out_atF_out_at.
  eapply out_atF_union_write; [exact Ag | | exact (oinvF_output _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ O Ei Er)].
  intros x Hx. apply (Desc i x); [apply nth_error_Some; congruence | exact Hx].
Qed.

Lemma moved_bytes_union : forall nt j m dst src len hp,
  (j < nt)%nat ->
  agree_union tab_base (heap_base nt) dst (dst + len) hp m (moved_bytes m j dst src len).
Proof.
  intros nt j m dst src len hp J x Hx Hh Hg. apply moved_bytes_out; [| exact Hg].
  unfold heap_base, tab_hdr, tab_base in *. lia.
Qed.

Corollary oinvF_move_decode : forall nt j m0 hp0 h n outtys rd s hp dst src len,
  (j < nt)%nat ->
  oinvF tab_base (heap_base nt) dst (dst + len) m0 hp0 h n outtys rd s hp ->
  forallb (forallb wc_flat) outtys = true ->
  outs tab_base (heap_base nt) h (8 * N.of_nat (List.length outtys)) ->
  outs dst (dst + len) h (8 * N.of_nat (List.length outtys)) ->
  decode_rels (getm (mk_mem (moved_bytes (mem_bytes (s_mem s)) j dst src len)
    (mem_pages (s_mem s)))) outtys (N.to_nat h) =
    if wc_oks outtys rd then Some rd else None.
Proof.
  intros nt j m0 hp0 h n outtys rd s hp dst src len J O Flat Hh Hg.
  eapply oinvF_decode_union; [exact O | exact Flat | | apply moved_bytes_union; exact J |].
  - destruct (proj1 O) as (tail & E & B & Rest). exact B.
  - intros i x Hi Hx. apply moved_bytes_out.
    + specialize (Hh x ltac:(lia)). unfold heap_base, tab_hdr, tab_base in *. lia.
    + apply Hg; lia.
Qed.

(** For keep_str, the first footprint must exclude the patched POINTER
    FIELD. Header/gap footprints alone are not sufficient for this rule. *)
Corollary oinvF_patch_decode : forall m0 hp0 h n outtys rd s hp field dst src len,
  oinvF field (field + 4) dst (dst + len) m0 hp0 h n outtys rd s hp ->
  forallb (forallb wc_flat) outtys = true ->
  outs field (field + 4) h (8 * N.of_nat (List.length outtys)) ->
  outs dst (dst + len) h (8 * N.of_nat (List.length outtys)) ->
  decode_rels (getm (mk_mem (str_patch (mem_bytes (s_mem s)) field dst src len)
    (mem_pages (s_mem s)))) outtys (N.to_nat h) =
    if wc_oks outtys rd then Some rd else None.
Proof.
  intros m0 hp0 h n outtys rd s hp field dst src len O Flat Hf Hg.
  eapply oinvF_decode_union; [exact O | exact Flat | | apply str_patch_union |].
  - destruct (proj1 O) as (tail & E & B & Rest). exact B.
  - intros i x Hi Hx. apply str_patch_out; [apply Hf | apply Hg]; lia.
Qed.

Corollary oinvF_counts_decode : forall nt ks m0 hp0 h n outtys rd s hp g1 gap,
  List.length ks = nt ->
  oinvF tab_base (heap_base nt) g1 gap m0 hp0 h n outtys rd s hp ->
  forallb (forallb wc_flat) outtys = true ->
  outs tab_base (heap_base nt) h (8 * N.of_nat (List.length outtys)) ->
  decode_rels (getm (s_mem (counts_state 0 ks s))) outtys (N.to_nat h) =
    if wc_oks outtys rd then Some rd else None.
Proof.
  intros nt ks m0 hp0 h n outtys rd s hp g1 gap Len O Flat Hh.
  eapply oinvF_decode_union; [exact O | exact Flat | | |].
  - unfold mem_size. rewrite counts_state_pages.
    destruct (proj1 O) as (tail & E & B & Rest). exact B.
  - intros x Hx Hhdr Hgap. rewrite counts_state_mem. apply mark_counts_out.
    rewrite Len. cbn [Nat.add]. unfold heap_base, tab_hdr, tab_base in *. lia.
  - intros i x Hi Hx. rewrite counts_state_mem. apply mark_counts_out.
    specialize (Hh x ltac:(lia)). rewrite Len. cbn [Nat.add]. unfold heap_base, tab_hdr, tab_base in *. lia.
Qed.

(** The existing buffer below global 1 is not copied. Only kp changes. *)
Lemma move_tab_below_wp : forall M run kp kq kd kf j tys g1 s st rest P zp,
  lv s kp (V32 zp) -> nth_error (s_globals s) 1 = Some (V32 g1) ->
  (0 <= g1 < 2 ^ 32)%Z -> tab_hdr j + 4 <= mem_size (s_mem s) ->
  tab_hdr j < 2 ^ 32 ->
  (ld (mem_bytes (s_mem s)) (tab_hdr j) 4 < g1)%Z ->
  wp M run rest (setl s kp (V32 (ld (mem_bytes (s_mem s)) (tab_hdr j) 4))) st P ->
  wp M run (move_tab kp kq kd kf j tys ++ rest) s st P.
Proof.
  intros M run kp kq kd kf j tys g1 s st rest P zp Kp G1 Rg Hb Rh Low W.
  set (p := ld (mem_bytes (s_mem s)) (tab_hdr j) 4) in *.
  pose proof (ld4_range (mem_bytes (s_mem s)) (tab_hdr j)) as Rp. fold p in Rp.
  unfold move_tab. cbn [app]. apply wp_cons. cbn [step exec_basic mkval].
  rewrite wrap32_small by lia. apply wp_load32; [lia | rewrite N2Z.id, N.add_0_r; exact Hb |].
  rewrite N2Z.id, N.add_0_r. fold p.
  apply (wp_lset' M run kp _ s st P (V32 p) (V32 zp) Kp eq_refl).
  apply wp_lget' with (w := V32 p); [eapply lv_setl_same; exact Kp |].
  apply wp_cons. cbn [step exec_basic]. rewrite setl_globals, G1.
  apply wp_cons. cbn [step exec_basic as_t eval_rel]. rewrite !wrap32_small by lia.
  replace (g1 <=? p)%Z with false by (symmetry; apply Z.leb_gt; exact Low).
  apply wp_if_false. apply wp_nil. split; [reflexivity | exact W].
Qed.

(** Nonempty state lists and strings are permitted. The count prologue
    makes the low-water test true when the state tables are unchanged.
    Strict pointer < global 1 is explicit, including for empty buffers. *)
Theorem keep_tabs_unchanged_wp : forall M run kp ke ks kl kd kf kq sts j g1 s st rest P zp,
  lv s kp (V32 zp) -> nth_error (s_globals s) 1 = Some (V32 g1) ->
  (0 <= g1 < 2 ^ 32)%Z ->
  (forall i tys, nth_error sts i = Some tys ->
    tab_hdr (j + i) + 16 <= mem_size (s_mem s) /\ tab_hdr (j + i) < 2 ^ 32 /\
    (ld (mem_bytes (s_mem s)) (tab_hdr (j + i)) 4 < g1)%Z /\
    (ld (mem_bytes (s_mem s)) (tab_hdr (j + i) + 4) 4 <=
      ld (mem_bytes (s_mem s)) (tab_hdr (j + i) + 12) 4)%Z) ->
  (forall s', s_globals s' = s_globals s -> s_mem s' = s_mem s ->
    (forall k, k <> kp -> nth_error (s_locals s') k = nth_error (s_locals s) k) ->
    wp M run rest s' st P) ->
  wp M run (keep_tabs kp ke ks kl kd kf kq j
    (map (fun tys => YRef (tab_ty tys)) sts) sts ++ rest) s st P.
Proof.
  intros M run kp ke ks kl kd kf kq sts. induction sts as [|tys sts IH];
    intros j g1 s st rest P zp Kp G1 Rg Tabs Done.
  - cbn [map keep_tabs app]. apply Done; reflexivity.
  - destruct (Tabs 0%nat tys eq_refl) as [Hb [Rh [Low Count]]]. rewrite Nat.add_0_r in *.
    cbn [map keep_tabs]. rewrite <- !app_assoc.
    apply (move_tab_below_wp M run kp kq kd kf j tys g1 s st _ P zp Kp G1 Rg ltac:(lia) Rh Low).
    set (s1 := setl s kp (V32 (ld (mem_bytes (s_mem s)) (tab_hdr j) 4))).
    apply (keep_tab_skip_wp M run kp ke ks kl kd kf j tys s1 st _ P Rh).
    + unfold s1. rewrite setl_mem. exact Hb.
    + unfold s1. rewrite setl_mem. exact Count.
    + apply (IH (S j) g1 s1 st rest P (ld (mem_bytes (s_mem s)) (tab_hdr j) 4)).
      * eapply lv_setl_same. exact Kp.
      * unfold s1. rewrite setl_globals. exact G1.
      * exact Rg.
      * intros i ts Ei. unfold s1. rewrite setl_mem.
        replace (S j + i)%nat with (j + S i)%nat by lia. exact (Tabs (S i) ts Ei).
      * intros s' Eg Em El. apply Done.
        -- rewrite Eg. unfold s1. apply setl_globals.
        -- rewrite Em. unfold s1. apply setl_mem.
        -- intros k Ne. rewrite El by exact Ne. unfold s1, setl. cbn [s_locals].
           apply nth_error_lset1_other; [eapply lv_length; exact Kp | exact Ne].
Qed.

(** An executable epilogue subcase: retained table values and output
    values survive keep_tabs and the final global-1 store. This is not a
    theorem about the full cstep entry or an inserting state suffix. *)
Theorem carried_keep_unchanged_sound : forall M F kp ke ks kl kd kf kq kh
    sts rows outtys rd m0 hp0 h n hp g1 tail s st zp,
  cinv_owned M sts rows (s_globals s) (s_mem s) ->
  s_globals s = V32 (Z.of_N hp) :: V32 (Z.of_N g1) :: tail ->
  lv s kp (V32 zp) -> lv s kd (V32 (Z.of_N g1)) -> lv s kf (V32 0) -> lv s kh (V32 (Z.of_N h)) ->
  kd <> kp -> kf <> kp -> kh <> kp ->
  (forall i tys, nth_error sts i = Some tys ->
    (ld (mem_bytes (s_mem s)) (tab_hdr i) 4 < Z.of_N g1)%Z /\
    (ld (mem_bytes (s_mem s)) (tab_hdr i + 4) 4 <=
      ld (mem_bytes (s_mem s)) (tab_hdr i + 12) 4)%Z) ->
  oinvF tab_base (heap_base (List.length sts)) g1 h m0 hp0 h n outtys rd s hp ->
  forallb (forallb wc_flat) outtys = true ->
  wp M (exec F M)
    (keep_tabs kp ke ks kl kd kf kq 0 (map (fun tys => YRef (tab_ty tys)) sts) sts ++
      [ILocalGet kf; IIf None [IGlobalGet 0; IGlobalSet 1] [ILocalGet kd; IGlobalSet 1]; ILocalGet kh])
    s st (fun s' st' => st' = V32 (Z.of_N h) :: st /\
      cinv_owned M sts rows (s_globals s') (s_mem s') /\
      decode_rels (getm (s_mem s')) outtys (N.to_nat h) =
        if wc_oks outtys rd then Some rd else None).
Proof.
  intros M F kp ke ks kl kd kf kq kh sts rows outtys rd m0 hp0 h n hp g1 tail s st zp
    C Eg Kp Kd Kf Kh Nd Nf Nh Tabs Out Flat.
  pose proof (proj1 C) as (hp' & g1' & tail' & Eg' & A & B & D & Len & Tab).
  rewrite Eg in Eg'. injection Eg' as Eh Et El. apply N2Z.inj in Eh, Et. subst hp' g1' tail'.
  pose proof A as (gt & Egt & Ms & H8 & U32 & Pg).
  apply (keep_tabs_unchanged_wp M (exec F M) kp ke ks kl kd kf kq sts 0 (Z.of_N g1) s st _ _ zp Kp).
  - rewrite Eg. reflexivity.
  - lia.
  - intros i tys Ei. cbn [Nat.add].
    assert (Hi : (i < List.length sts)%nat) by (apply nth_error_Some; congruence).
    split; [unfold heap_base, tab_hdr, tab_base in *; lia |].
    split; [unfold heap_base, tab_hdr, tab_base in *; lia | exact (Tabs i tys Ei)].
  - intros s1 Egs Ems Els.
    apply (keep_finish_wp M (exec F M) kf kd 0 (Z.of_N g1) (Z.of_N hp) (Z.of_N g1) tail s1 st [ILocalGet kh]).
    + unfold lv. rewrite Els by exact Nf. exact Kf.
    + unfold lv. rewrite Els by exact Nd. exact Kd.
    + rewrite Egs. exact Eg.
    + change (wrap I32 0) with 0%Z. cbn [Z.eqb].
      apply wp_lget with (w := V32 (Z.of_N h)).
      * unfold lv, with_globals. cbn [s_locals]. rewrite Els by exact Nh. exact Kh.
      * apply wp_nil. split; [reflexivity |]. unfold with_globals. cbn [s_globals s_mem].
        rewrite Ems. split; [rewrite <- Eg; exact C |].
        eapply oinvF_decode_union; [exact Out | exact Flat | exact Ms | |].
        -- intros x Hx Ha Hb. reflexivity.
        -- intros i x Hi Hx. reflexivity.
Qed.

Timeout 300 Print Assumptions oinvF_decode_union.
Timeout 300 Print Assumptions moved_bytes_union.
Timeout 300 Print Assumptions oinvF_move_decode.
Timeout 300 Print Assumptions oinvF_patch_decode.
Timeout 300 Print Assumptions oinvF_counts_decode.
Timeout 300 Print Assumptions move_tab_below_wp.
Timeout 300 Print Assumptions keep_tabs_unchanged_wp.
Timeout 300 Print Assumptions carried_keep_unchanged_sound.
