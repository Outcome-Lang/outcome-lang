(** * The carried tables at the definitions' start, against a carried table's rows (#257, H2)

    A carried table's rows are a region the step may keep as a next
    table's array (its view, unchanged). At the definitions' start every
    input, every carried table and the static data avoid that region
    (strings' payloads included): [carried_start_fpreR]. *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Order Expr Plan Gir GirProof GirGen GirFrame
  WasmSub GirWasm GirWasmProof GirWasmFrag GirWasmMem GirWasmSim GirWasmSimAll GirWasmCons GirWasmFoot
  WasmLib WasmLibStFoot GirWasmFootSim GirWasmRFoot GirWasmRFootSim GirWasmRLibFoot
  GirWasmCarried GirWasmCarriedOwn GirWasmCarriedLayout GirWasmCarriedIns GirWasmCarriedCounts
  GirWasmCarriedStep GirWasmCarriedSuffixTab GirWasmSkipWProv GirWasmCarriedFoot GirWasmCarriedPrefix GirWasmFootSim GirWasmCarriedEntry.
From OC Require Import GirWasmLoop GirWasmLoopSim GirWasmTickOut GirWasmFootCons GirWasmFootAll GirWasmFootUnion GirWasmLibFoot.
From OC Require WasmMergeV Static GirWasmCarriedScan.
From OC Require Import GirWasmCarriedLoadClose GirWasmCarriedInput.
Import GirWasm GirWasmProof.
Import ListNotations.
Local Open Scope N_scope.
Set Default Timeout 60.

(** ** A flat row whose strings' payloads avoid [[a, b)] *)

Lemma flds_sfld_of : forall a b m lim tys q off l,
  forallb flat_col tys = true ->
  flds (rmem m lim) (map ty_gty tys) q off l ->
  (forall i o, nth_error tys i = Some TStr -> nth_error (offsets off (map ty_gty tys)) i = Some o ->
     forall x, ldN m (q + o) <= x < ldN m (q + o) + Z.to_N (ld m (q + o + 4) 4) -> x < a \/ b <= x) ->
  flds (fun t q' v => rmem m lim t q' v /\ sfld a b m t q' v) (map ty_gty tys) q off l.
Proof.
  intros a b m lim tys. induction tys as [|t tys IH]; intros q off l Fl R P;
    destruct l as [|x l]; cbn [map flds] in *; try contradiction; try exact I.
  cbn [forallb] in Fl. apply andb_true_iff in Fl as [Ft Fl].
  destruct R as [Rx Rl]. split.
  - split; [exact Rx |].
    destruct t; try discriminate; destruct x; cbn [ty_gty sfld rmem] in *; try exact I; try contradiction.
    destruct Rx as (Ib & Str & Len).
    intros y H1 H2. apply (P 0%nat (up (galign YS) off) eq_refl eq_refl y). split; [exact H1 |].
    rewrite Len, GirWasmTick.ZN_nat. exact H2.
  - apply (IH q _ l Fl Rl). intros i o Ei Eo. exact (P (S i) o Ei Eo).
Qed.

Lemma str_offs_in : forall tys i o, nth_error tys i = Some TStr ->
  nth_error (offsets 0 (map ty_gty tys)) i = Some o -> In o (str_offs tys).
Proof.
  intros tys i o Ei Eo. unfold str_offs. apply in_map_iff. exists (TStr, o). split; [reflexivity |].
  apply filter_In. split; [| reflexivity].
  assert (Ec : nth_error (combine tys (offsets 0 (map ty_gty tys))) i = Some (TStr, o)).
  { exact (nth_error_combine' _ _ _ _ _ Ei Eo). }
  exact (nth_error_In _ _ Ec).
Qed.

(** A carried table, flat, whose rows' strings avoid [[a, b)]: [fsR] against it. *)
Theorem carried_fsR : forall a b m lim j tys l,
  forallb flat_col tys = true -> ctab m lim j tys l ->
  (forall i o x, (i < List.length l)%nat -> In o (str_offs tys) ->
     let q := cbuf m j + msize (tab_ty tys) * N.of_nat i + o in
     ldN m q <= x < ldN m q + Z.to_N (ld m (q + 4) 4) -> x < a \/ b <= x) ->
  fsR a b m lim (YRef (tab_ty tys)) [V32 (Z.of_N (tab_hdr j))] (GRef j l).
Proof.
  intros a b m lim j tys l Fl C P. unfold ctab in C. cbn [rflat] in C |- *.
  destruct C as [Pp H]. split; [exact Pp |].
  rewrite N2Z.id in H |- *. unfold hdr in H |- *.
  destruct H as (Eh & Ib & Cap & Ibuf & [Hc [Ibl E]]).
  split; [exact Eh |]. split; [exact Ib |]. split; [exact Cap |]. split; [exact Ibuf |].
  split; [exact Hc |]. split; [exact Ibl |].
  apply WasmMergeV.elems_intro. intros i x Ei.
  pose proof (GirWasmLoopSim.elems_nth _ _ _ _ _ _ E Ei) as Rx.
  unfold relt. rewrite (tab_ty_flat_row _ Fl).
  unfold tab_ty in Rx |- *. destruct x; cbn [rmem rrow] in Rx |- *; try contradiction.
  apply (flds_sfld_of a b m lim tys _ 0 l0 Fl Rx).
  intros i0 o Ei0 Eo y Hy.
  assert (Hi : (i < List.length l)%nat) by (apply nth_error_Some; congruence).
  apply (P i o y Hi (str_offs_in _ _ _ Ei0 Eo)). cbv zeta.
  replace (cbuf m j + msize (tab_ty tys) * N.of_nat i + o)
    with (ldN m (tab_hdr j) + N.of_nat i * msize (YT (map ty_gty tys)) + o) by (unfold cbuf, tab_ty; lia).
  exact Hy.
Qed.

Timeout 300 Print Assumptions carried_fsR.

Lemma rY_flds_payloads : forall a b m lim tys q off l,
  flds (rY a b m lim) (map ty_gty tys) q off l ->
  forall i o, nth_error tys i = Some TStr -> nth_error (offsets off (map ty_gty tys)) i = Some o ->
  forall x, ldN m (q + o) <= x < ldN m (q + o) + Z.to_N (ld m (q + o + 4) 4) -> x < a \/ b <= x.
Proof.
  intros a b m lim tys. induction tys as [|t tys IH]; intros q off l R i o Ei Eo x Hx;
    [destruct i; discriminate |].
  destruct l as [|v l]; cbn [map flds] in R; [contradiction |]. destruct R as [Rv Rl].
  destruct i as [|i]; cbn [nth_error offsets map] in Ei, Eo.
  - injection Ei as ->. injection Eo as <-. cbn [ty_gty] in *.
    destruct v; cbn [rY] in Rv; try contradiction.
    destruct Rv as ((Ib & Str & Len) & _ & O). change (galign YS) with 4 in Len, O. rewrite Len, GirWasmTick.ZN_nat in Hx.
    apply O; lia.
  - exact (IH q _ l Rl i o Ei Eo x Hx).
Qed.

(** Another carried table's footprint against table [k]'s buffer: its strings' payloads. *)
Lemma ctabF_payloads : forall a b m lim j tys l, ctabF a b m lim j tys l ->
  forall i o x, (i < List.length l)%nat -> In o (str_offs tys) ->
    let q := cbuf m j + msize (tab_ty tys) * N.of_nat i + o in
    ldN m q <= x < ldN m q + Z.to_N (ld m (q + 4) 4) -> x < a \/ b <= x.
Proof.
  intros a b m lim j tys l C i o x Hi Ho. cbv zeta. intros Hx.
  unfold ctabF in C. cbn [fsY] in C. destruct C as [_ H]. rewrite N2Z.id in H.
  unfold hdr in H. destruct H as (_ & _ & _ & _ & [_ [_ E]]).
  destruct (nth_error l i) as [r|] eqn:Er; [| apply nth_error_None in Er; lia].
  pose proof (GirWasmLoopSim.elems_nth _ _ _ _ _ _ E Er) as Rr.
  unfold str_offs in Ho. apply in_map_iff in Ho as [[t q] [Eq Hq]]. cbn in Eq. subst q.
  apply filter_In in Hq as [Hq T]. destruct t; try discriminate.
  apply In_nth_error in Hq as [i0 Hi0]. apply Static.nth_error_combine2 in Hi0 as [Et Eo].
  unfold tab_ty in Rr. destruct r; cbn [rY] in Rr; try contradiction.
  apply (rY_flds_payloads a b m lim tys _ 0 l0 Rr i0 o Et Eo x).
  replace (ldN m (tab_hdr j) + N.of_nat i * msize (YT (map ty_gty tys)) + o)
    with (cbuf m j + msize (tab_ty tys) * N.of_nat i + o) by (unfold cbuf, tab_ty; lia).
  exact Hx.
Qed.

(** Table [k] against its own rows: its strings' payloads are not where an
    insertion writes ([ins_payloads_out]). *)
Lemma own_payloads : forall m j tys n, ins_payloads_out m j tys n ->
  forall b, b <= cend m j tys ->
  forall i o x, (i < n)%nat -> In o (str_offs tys) ->
    let q := cbuf m j + msize (tab_ty tys) * N.of_nat i + o in
    ldN m q <= x < ldN m q + Z.to_N (ld m (q + 4) 4) -> x < cbuf m j \/ b <= x.
Proof.
  intros m j tys n P b Hb i o x Hi Ho. cbv zeta. intros Hx.
  pose proof (P i o x Hi Ho) as Q. cbv zeta in Q.
  unfold cbuf in Hx. specialize (Q Hx). unfold ins_write in Q.
  unfold cend, cbuf in Hb.
  destruct (N.lt_ge_cases x (ldN m (tab_hdr j))) as [L | L]; [left; unfold cbuf; exact L |].
  destruct (N.lt_ge_cases x b) as [L2 | L2]; [| right; exact L2].
  exfalso. apply Q. right. lia.
Qed.

Timeout 300 Print Assumptions ctabF_payloads.
Timeout 300 Print Assumptions own_payloads.

(** ** The carried prologue, against one more region, with its memory

    [GirWasmCarriedEntry.carried_prologue_wp] with the inputs' footprint
    against a region [[a, b)] carried through, and what the prologue does
    to the memory (the low-water counts) and the locals. *)
Theorem carried_prologue_wp_x : forall L M F sts rows Gi G c0 Gt pro ct ks c cE
    hp g1 tail s st a b,
  tab_globals 0 sts c0 = (Gt, pro, ct) ->
  fresh_i32s (List.length sts) ct = (ks, c) -> ext c cE ->
  mod_ok L M cE -> map typeof (s_locals s) = c_locals cE ->
  s_globals s = V32 (Z.of_N hp) :: V32 (Z.of_N g1) :: tail ->
  cinv_owned M sts rows (s_globals s) (s_mem s) ->
  forallb (forallb flat_col) sts = true ->
  Forall (fun d => heap_base (List.length sts) <= d_offset d) (wm_data M) ->
  data_ok (heap_base (List.length sts)) (c_data cE) (mem_bytes (s_mem s)) g1 ->
  g1 <= hp ->
  mbound (List.length (c_locals c0)) Gi -> Forall (fun e => yfree (fst e) = true) Gi ->
  fenv tab_base (heap_base (List.length sts)) (mem_bytes (s_mem s)) hp (s_locals s) Gi G ->
  fenv a b (mem_bytes (s_mem s)) hp (s_locals s) Gi G ->
  wp M (exec F M) (pro ++ counts_pro 0 ks) s st (fun s' st' =>
    st' = st /\ s_globals s' = s_globals s /\
    cinv_owned M sts rows (s_globals s') (s_mem s') /\
    minv L (heap_base (List.length sts)) M cE (Gi ++ Gt) [] (G ++ tagged rows) [] (List.length (c_locals c)) hp s' /\
    fenv a b (mem_bytes (s_mem s')) hp (s_locals s') Gi G /\
    mem_bytes (s_mem s') = mark_counts 0 (List.length sts) (mem_bytes (s_mem s)) /\
    frame (List.length (c_locals c0)) (s_locals s) (s_locals s') /\
    (forall j, (j < List.length sts)%nat ->
       nth_error (s_locals s') (List.length (c_locals c0) + j) = Some (V32 (Z.of_N (tab_hdr j))))).
Proof.
  intros L M F sts rows Gi G c0 Gt pro ct ks c cE hp g1 tail s st a b
    Tabs Fresh X Mod Ty Globals C Flat DataStart Data Gap BGi YGi FiHi FiAB.
  destruct (tab_globals_static _ _ _ _ _ _ Tabs) as [Ect [Lt Et]].
  destruct (fresh_i32s_static _ _ _ _ Fresh) as [Eks Ec].
  assert (Lks : List.length ks = List.length sts) by (rewrite Eks, length_seq; reflexivity).
  assert (Lct : List.length (c_locals ct) = (List.length (c_locals c0) + List.length sts)%nat)
    by (rewrite Ect; cbn; rewrite length_app, repeat_length; reflexivity).
  assert (Lc : List.length (c_locals c) = (List.length (c_locals ct) + List.length sts)%nat)
    by (rewrite Ec; cbn; rewrite length_app, repeat_length; reflexivity).
  assert (Krange : forall k, In k ks ->
    (List.length (c_locals ct) <= k < List.length (c_locals c))%nat).
  { intros k Hk. rewrite Eks in Hk. apply in_seq in Hk. rewrite Lc. exact Hk. }
  destruct X as [[extra EX] RestX].
  assert (Ktype : forall k, In k ks -> nth_error (c_locals cE) k = Some I32).
  { intros k Hk. pose proof (Krange k Hk) as Kr. rewrite EX.
    rewrite nth_error_app1 by lia. rewrite Ec. cbn [c_locals].
    rewrite nth_error_app2 by lia. apply nth_error_repeat. rewrite Lc in Kr. lia. }
  pose proof (proj1 C) as (h & g & tl & Eg & A & Bounds & D & Lr & Tables).
  rewrite Globals in Eg. injection Eg as Eh Eg Etl. apply N2Z.inj in Eh, Eg. subst h g tl.
  pose proof A as (gt & Ea & Hsize & H8 & H32 & Hpg).
  assert (FreshTy : map typeof (s_locals s) = c_locals c0 ++ repeat I32 (List.length sts) ++
    (repeat I32 (List.length sts) ++ extra)).
  { rewrite Ty, EX, Ec, Ect. cbn [c_locals]. now rewrite <- !app_assoc. }
  destruct (fresh_types _ c0 _ _ FreshTy) as [Room SlotTy]. rewrite repeat_length in Room, SlotTy.
  apply wp_app. apply (tab_globals_wp M (exec F M) sts 0 c0 Gt pro ct s st _ Tabs Room SlotTy).
  - intros i Hi. unfold heap_base, tab_hdr, tab_base in *. lia.
  - intros ls1 T1 Other Local.
    set (s1 := with_locals s ls1).
    assert (Typed : forall k, In k ks -> exists z, lv s1 k (V32 z)).
    { intros k Hk. destruct (ltyp s1 (c_locals cE) k I32 ltac:(cbn [s1 with_locals s_locals]; congruence)
        (Ktype k Hk)) as [v [V Tv]]. destruct v; [eauto | discriminate]. }
    assert (Fr1 : frame (List.length (c_locals c0)) (s_locals s) ls1)
      by (intros x Hx; apply Other; left; exact Hx).
    assert (InputH : fenv tab_base (heap_base (List.length sts)) (mem_bytes (s_mem s1)) hp ls1 Gi G).
    { eapply GirWasmCarriedFoot.fenv_after; [exact FiHi | exact BGi | exact Fr1 | apply mono_refl]. }
    assert (InputAB : fenv a b (mem_bytes (s_mem s1)) hp ls1 Gi G).
    { eapply GirWasmCarriedFoot.fenv_after; [exact FiAB | exact BGi | exact Fr1 | apply mono_refl]. }
    assert (After : forall k, In k ks -> (List.length (c_locals c0) <= k)%nat)
      by (intros k Hk; pose proof (Krange k Hk); lia).
    destruct (GirWasmCarriedEntry.counts_input_fenv (List.length sts) ks s1 hp (List.length (c_locals c0)) Gi G a b
      Lks BGi YGi Typed After InputH InputAB) as [FH FAB].
    set (s2 := counts_state 0 ks s1).
    assert (C2 : cinv_owned M sts rows (s_globals s2) (s_mem s2)).
    { exact (cinv_owned_counts M sts rows hp g1 tail s1 ks Globals C Flat Lks DataStart). }
    assert (G2 : s_globals s2 = s_globals s) by (unfold s2; rewrite counts_state_globals; reflexivity).
    assert (T2 : map typeof (s_locals s2) = c_locals cE).
    { unfold s2. rewrite GirWasmCarriedEntry.counts_state_types by exact Typed. cbn [s1 with_locals s_locals]. congruence. }
    assert (Loc2 : forall j, (j < List.length sts)%nat ->
      nth_error (s_locals s2) (List.length (c_locals c0) + j) = Some (V32 (Z.of_N (tab_hdr j)))).
    { intros j Hj. unfold s2. rewrite counts_state_local_other by
        (first [exact Typed | intro Hk; pose proof (Krange _ Hk); lia]).
      exact (Local j Hj). }
    destruct (carried_live_fenv M sts rows hp g1 tail (s_mem s2) Gt (s_locals s2)
      (List.length (c_locals c0)) g1 ltac:(rewrite <- Globals, <- G2; exact C2) Lt Et Loc2) as [TH _].
    assert (BothH : fenv tab_base (heap_base (List.length sts)) (mem_bytes (s_mem s2)) hp
      (s_locals s2) (Gi ++ Gt) (G ++ tagged rows)) by (apply Forall2_app; assumption).
    assert (BG : mbound (List.length (c_locals c)) (Gi ++ Gt)).
    { apply mbound_app; [eapply mbound_mono; [| exact BGi]; lia |].
      apply Forall_forall. intros e Hin. apply In_nth_error in Hin as [j Ej].
      assert (J : (j < List.length sts)%nat) by (rewrite <- Lt; apply nth_error_Some; congruence).
      destruct (nth_error sts j) as [tys|] eqn:Est; [| apply nth_error_None in Est; lia].
      rewrite (Et j tys Est) in Ej. injection Ej as <-. cbn [fst snd nflat flat length]. lia. }
    assert (A2 : arena (s_globals s2) (s_mem s2) hp).
    { exists gt. rewrite G2. split; [exact Ea |]. unfold mem_size.
      unfold s2. rewrite counts_state_pages. exact (conj Hsize (conj H8 (conj H32 Hpg))). }
    assert (D2 : data_ok (heap_base (List.length sts)) (c_data cE) (mem_bytes (s_mem s2)) hp).
    { destruct Data as [Db Dr]. split; [lia |]. rewrite <- Dr at 2. apply read_bytes_ext.
      intros x Hx. unfold s2. rewrite counts_state_mem. apply mark_counts_out. right.
      rewrite Lks. unfold heap_base in Hx. cbn [Nat.add]. lia. }
    assert (Inv : minv L (heap_base (List.length sts)) M cE (Gi ++ Gt) []
      (G ++ tagged rows) [] (List.length (c_locals c)) hp s2).
    { split; [exact Mod |]. split; [exact T2 |]. split; [exact A2 |]. split; [exact D2 |].
      split; [eapply fenv_menv; exact BothH |]. split; [constructor |]. split; [exact BG | constructor]. }
    assert (Fr2 : frame (List.length (c_locals c0)) (s_locals s) (s_locals s2)).
    { intros x Hx. unfold s2. rewrite counts_state_local_other
        by (first [exact Typed | intro Hk; pose proof (Krange _ Hk); lia]).
      cbn [s1 with_locals s_locals]. exact (Fr1 x Hx). }
    match goal with |- wp _ _ _ _ _ ?Q =>
      replace (counts_pro 0 ks) with (counts_pro 0 ks ++ []) by apply app_nil_r
    end.
    apply counts_pro_wp.
    { change (tab_hdr (0 + List.length ks) <= mem_size (s_mem s)).
      rewrite Lks. cbn [Nat.add]. unfold heap_base in Bounds. lia. }
    { rewrite Lks. cbn [Nat.add]. unfold heap_base in Bounds. lia. }
    { exact Typed. }
    apply wp_nil. split; [reflexivity |]. split; [exact G2 |]. split; [exact C2 |].
    split; [exact Inv |]. split; [exact FAB |].
    split; [unfold s2; rewrite counts_state_mem, Lks; reflexivity |].
    split; [exact Fr2 | exact Loc2].
Qed.

Timeout 300 Print Assumptions carried_prologue_wp_x.

(** ** Through the low-water counts *)

Lemma ins_payloads_out_counts : forall m lim n k tys l sts,
  (k < n)%nat -> List.length sts = n -> nth_error sts k = Some tys ->
  ctab m lim k tys l ->
  outs tab_base (heap_base n) (cbuf m k) (cend m k tys - cbuf m k) ->
  ins_payloads_out m k tys (List.length l) -> ins_payloads_out (mark_counts 0 n m) k tys (List.length l).
Proof.
  intros m lim n k tys l sts Hk Ln Ek T Out P i o x Hi Ho.
  set (m' := mark_counts 0 n m).
  assert (Hdr : forall y, tab_hdr k <= y < tab_hdr k + 12 -> m' y = m y)
    by (intros y Hy; apply (mark_counts_header n 0 k); exact Hy).
  assert (E0 : ldN m' (tab_hdr k) = ldN m (tab_hdr k)).
  { unfold ldN. f_equal. apply ld_ext. intros y Hy. apply Hdr. lia. }
  assert (E8 : ld m' (tab_hdr k + 8) 4 = ld m (tab_hdr k + 8) 4).
  { apply ld_ext. intros y Hy. apply Hdr. lia. }
  rewrite E0. cbv zeta.
  pose proof (GirWasmCarriedScan.str_offs_bound tys o Ho) as Ob.
  change (YT (map ty_gty tys)) with (tab_ty tys) in Ob.
  (* the row's string field lies in the buffer, outside every header *)
  unfold ctab in T. cbn [rflat] in T. destruct T as [_ H]. rewrite N2Z.id in H. unfold hdr in H.
  destruct H as (_ & _ & Cap & _ & [[Hc _] _]).
  set (a := ldN m (tab_hdr k) + msize (tab_ty tys) * N.of_nat i + o).
  assert (Inbuf : forall y, a <= y < a + 8 -> cbuf m k <= y < cend m k tys).
  { intros y Hy. unfold cend, cbuf. unfold a in Hy.
    assert (I1 : N.of_nat i + 1 <= N.of_nat (List.length l)) by lia.
    assert (Cl : N.of_nat (List.length l) <= Z.to_N (ld m (tab_hdr k + 8) 4)) by lia.
    pose proof (N.mul_le_mono_l _ _ (msize (tab_ty tys)) I1).
    pose proof (N.mul_le_mono_l _ _ (msize (tab_ty tys)) Cl). lia. }
  assert (Same : forall y, a <= y < a + 8 -> m' y = m y).
  { intros y Hy. apply mark_counts_out. destruct (Inbuf y Hy) as [L1 L2].
    destruct (Out y ltac:(lia) ltac:(lia)) as [Lt | Ge]; [left; unfold tab_hdr; lia | right; cbn [Nat.add]; unfold heap_base, tab_hdr in *; lia]. }
  assert (Ea : ldN m' a = ldN m a).
  { unfold ldN. f_equal. apply ld_ext. intros y Hy. apply Same. lia. }
  assert (Eb : ld m' (a + 4) 4 = ld m (a + 4) 4).
  { apply ld_ext. intros y Hy. apply Same. lia. }
  rewrite Ea, Eb. intros Hx W.
  apply (P i o x Hi Ho Hx). unfold ins_write in W |- *. rewrite E0, E8 in W. exact W.
Qed.

Timeout 300 Print Assumptions ins_payloads_out_counts.

(** ** At the definitions' start *)

Lemma outs_shrink : forall a b a' b' p k, a' <= a -> b <= b' -> outs a' b' p k -> outs a b p k.
Proof. intros a b a' b' p k L1 L2 H x H1 H2. destruct (H x H1 H2); lia. Qed.

Theorem carried_start {gen rep} : forall q p F s_in st_in s1 st1,
  step_pre_by gen rep proved_lib_st q -> plan_static proved_lib_st q p ->
  seq (step (si_module q) (exec F (si_module q))) (cp_ip p) (entry_state q p) [] = ONormal s_in st_in ->
  seq (step (si_module q) (exec F (si_module q))) (cp_tp p ++ counts_pro 0 (cp_ks p)) s_in st_in = ONormal s1 st1 ->
  st1 = [] /\
  minv proved_lib_st (heap_base (List.length (si_sts q))) (si_module q) (cp_cE p) (cp_Gi p ++ cp_Gt p) []
    (map raw_rows (si_facts q) ++ tagged (si_rows q)) [] (List.length (c_locals (cp_c p))) (si_hp q) s1 /\
  (forall j, (j < List.length (si_sts q))%nat ->
     nth_error (s_locals s1) (List.length (c_locals (cp_c0 p)) + j) = Some (V32 (Z.of_N (tab_hdr j)))) /\
  mem_bytes (s_mem s1) = mark_counts 0 (List.length (si_sts q)) (mem_bytes (s_mem (entry_state q p))) /\
  forall k tk, nth_error (si_sts q) k = Some tk ->
    fpreR (cbuf (mem_bytes (si_mem q)) k)
      (cap_hi tk (Z.of_N (cbuf (mem_bytes (si_mem q)) k)) (ld (mem_bytes (si_mem q)) (tab_hdr k + 4) 4))
      proved_lib_st (heap_base (List.length (si_sts q))) (si_module q) (cp_cE p) (cp_Gi p ++ cp_Gt p) []
      (map raw_rows (si_facts q) ++ tagged (si_rows q)) [] (List.length (c_locals (cp_c p))) (si_hp q) s1.
Proof.
  intros q p F s_in st_in s1 st1 Pre Static Ri Rp.
  pose proof Static as (_ & _ & _ & _ & _ & _ & Tabs & Fresh & X & _ & _ & _ & _ & _ & Mod & Start & B & Y & _ & Code & data_tail & DataIn).
  destruct Code as [Step [Input Rest]].
  pose proof Pre as (_ & _ & _ & [Owned [Self Caps]] & FlatS & Enc & Agree & Bound & Gap & _).
  destruct (cl_wp_run _ _ _ _ _ _ _ _ (step_input_wp proved_lib_st q p F Pre Static) Ri)
    as (-> & Ty & Globals & Own & Data & FH & FG).
  destruct (entry_state_parts q p) as [EG EM].
  pose proof (proj1 Own) as (hp0 & g10 & tl0 & Eg0 & A0 & Bnd0 & _).
  rewrite Globals in Eg0. unfold si_globals in Eg0. injection Eg0 as Eh0 Eg10 Etl0.
  apply N2Z.inj in Eh0, Eg10. subst hp0 g10 tl0.
  assert (Gap' : si_top q <= si_hp q).
  { rewrite Nat2N.inj_add in Bound. lia. }
  (* the entry's carried tables *)
  pose proof (proj1 Owned) as (hpe & g1e & tle & Ege & Ae & Bndse & De & Lre & Tablese).
  unfold si_globals in Ege. injection Ege as Ehe Eg1e Etle. apply N2Z.inj in Ehe, Eg1e. subst hpe g1e tle.
  destruct (proj2 Owned) as (lime & Elime & Owne). cbn in Elime. injection Elime as Elime. apply N2Z.inj in Elime. subst lime.
  (* the entry's inputs *)
  pose proof (proj1 (tab_globals_static _ _ _ _ _ _ Tabs)) as Ct0.
  pose proof (proj2 (fresh_i32s_static _ _ _ _ Fresh)) as Cc.
  assert (X0 : ext (cp_c0 p) (cp_cE p)).
  { eapply ext_trans; [| exact X]. apply (ext_trans (cp_c0 p) (cp_ct p) (cp_c p)).
    - rewrite Ct0. apply ext_fresh.
    - rewrite Cc. apply ext_fresh. }
  pose proof (entry_state_types proved_lib_st q p Static) as T0.
  assert (L0 : nth_error (s_locals (entry_state q p)) 0 = Some (V32 (Z.of_nat (si_base q)))).
  { rewrite (entry_state_local proved_lib_st q p 0 Static); [reflexivity |].
    intros I. pose proof (proj2 (cp_kps_typed proved_lib_st q p Static 0 I)). lia. }
  assert (Ri' : seq (step (si_module q) (exec F (si_module q))) (cp_ip p)
     (mk_state (s_locals (entry_state q p)) (si_globals q) (si_mem q)) [] = ONormal s_in []).
  { rewrite <- EG, <- EM. rewrite <- (state_eta (entry_state q p)). exact Ri. }
  assert (Base : heap_base (List.length (si_sts q)) <= N.of_nat (si_base q)) by lia.
  pose proof (encoded_input_wp_at (si_module q) F (si_ins q) (si_facts q) (si_base q) (si_image q)
      (si_hp q) (si_mem q) (si_globals q) (cp_Gi p) (cp_ip p) (cp_c0 p) (cp_cE p) (s_locals (entry_state q p))
      tab_base (heap_base (List.length (si_sts q))) Input X0 T0 L0 Ae Enc Agree Bound Base) as WI0.
  destruct (cl_wp_run _ _ _ _ _ _ _ _ WI0 Ri') as (_ & _ & _ & EMi & _ & _).
  (* the prologue, once for the invariants *)
  pose proof (carried_prologue_wp_x proved_lib_st (si_module q) F (si_sts q) (si_rows q) (cp_Gi p)
    (map raw_rows (si_facts q)) (cp_c0 p) (cp_Gt p) (cp_tp p) (cp_ct p) (cp_ks p)
    (cp_c p) (cp_cE p) (si_hp q) (si_top q) (si_tail q) s_in [] tab_base (heap_base (List.length (si_sts q)))
    Tabs Fresh X Mod Ty Globals Own FlatS Start Data Gap' B Y FH FH) as P0.
  destruct (cl_wp_run _ _ _ _ _ _ _ _ P0 Rp) as (-> & G1 & C1 & Inv1 & _ & Mem1 & Fr1 & Slots1).
  split; [reflexivity |]. split; [exact Inv1 |]. split; [exact Slots1 |].
  split; [rewrite Mem1, EMi, EM; reflexivity |].
  intros k tk Ek.
  assert (Lr : List.length (si_rows q) = List.length (si_sts q)) by exact Lre.
  destruct (nth_error (si_rows q) k) as [lk|] eqn:Elk;
    [| apply nth_error_None in Elk; apply nth_error_Some_length' in Ek; lia].
  pose proof (Tablese k tk lk Ek Elk) as Tk.
  set (a := cbuf (mem_bytes (si_mem q)) k).
  set (ct := ld (mem_bytes (si_mem q)) (tab_hdr k + 4) 4).
  assert (Ct : ct = Z.of_nat (List.length lk) /\ (Z.of_nat (List.length lk) <= ld (mem_bytes (si_mem q)) (tab_hdr k + 8) 4)%Z).
  { unfold ctab in Tk. cbn [rflat] in Tk. destruct Tk as [_ H]. rewrite N2Z.id in H. unfold hdr in H.
    destruct H as (_ & _ & Cap & _ & [[Hc _] _]). unfold ct. split; [exact Hc | exact Cap]. }
  destruct Ct as [Ect Capk].
  assert (Hb : cap_hi tk (Z.of_N a) ct <= cend (mem_bytes (si_mem q)) k tk).
  { unfold cap_hi, cend. rewrite N2Z.id. fold a. rewrite Ect, GirWasmTick.ZN_nat.
    apply N.add_le_mono_l. apply N.mul_le_mono_l. lia. }
  pose proof (ctab_buffer_bound _ _ _ _ _ Tk) as Ce.
  set (b := cap_hi tk (Z.of_N a) ct) in *.
  assert (Bb : b <= N.of_nat (si_base q)) by lia.
  pose proof (encoded_input_wp_at (si_module q) F (si_ins q) (si_facts q) (si_base q) (si_image q)
      (si_hp q) (si_mem q) (si_globals q) (cp_Gi p) (cp_ip p) (cp_c0 p) (cp_cE p) (s_locals (entry_state q p))
      a b Input X0 T0 L0 Ae Enc Agree Bound Bb) as WI.
  destruct (cl_wp_run _ _ _ _ _ _ _ _ WI Ri') as (_ & _ & _ & _ & FAB & _).
  rewrite <- EMi in FAB.
  (* the prologue, against [[a, b)] *)
  pose proof (carried_prologue_wp_x proved_lib_st (si_module q) F (si_sts q) (si_rows q) (cp_Gi p)
    (map raw_rows (si_facts q)) (cp_c0 p) (cp_Gt p) (cp_tp p) (cp_ct p) (cp_ks p)
    (cp_c p) (cp_cE p) (si_hp q) (si_top q) (si_tail q) s_in [] a b
    Tabs Fresh X Mod Ty Globals Own FlatS Start Data Gap' B Y FH FAB) as Pab.
  destruct (cl_wp_run _ _ _ _ _ _ _ _ Pab Rp) as (_ & _ & C1' & _ & FAB1 & _ & _ & _).
  pose proof Inv1 as InvA.
  (* the header fields survive the counts *)
  assert (Hm : forall j y, tab_hdr j <= y < tab_hdr j + 12 -> mem_bytes (s_mem s1) y = mem_bytes (si_mem q) y).
  { intros j y Hy. rewrite Mem1, EMi. apply (mark_counts_header _ 0 j). exact Hy. }
  assert (Ecb : cbuf (mem_bytes (s_mem s1)) k = a).
  { unfold a, cbuf, ldN. f_equal. apply ld_ext. intros y Hy. apply (Hm k). lia. }
  assert (Ece : cend (mem_bytes (s_mem s1)) k tk = cend (mem_bytes (si_mem q)) k tk).
  { unfold cend. rewrite Ecb. fold a. unfold cbuf. fold a. f_equal. f_equal. f_equal.
    apply ld_ext. intros y Hy. apply (Hm k). lia. }
  (* the carried tables at the prologue's end *)
  pose proof (proj1 C1) as (hp1 & g11 & tl1 & Eg1 & A1 & Bnd1 & D1 & Lr1 & Tables1).
  rewrite G1, Globals in Eg1. injection Eg1 as Eh1 Eg11 Etl1. apply N2Z.inj in Eh1, Eg11. subst hp1 g11 tl1.
  destruct (proj2 C1) as (lim1 & Elim1 & Own1). rewrite G1, Globals in Elim1. cbn in Elim1.
  injection Elim1 as Elim1. apply N2Z.inj in Elim1. subst lim1.
  destruct Own1 as (Foot1 & Hdrs1 & Apart1 & Others1).
  split; [exact InvA |]. split; [unfold b; lia |].
  split.
  { pose proof (Caps k tk _ Ek DataIn) as Cd. cbn [d_offset d_bytes] in Cd.
    eapply outs_shrink; [apply N.le_refl | exact Hb |].
    eapply outs_sub; [| | exact Cd]; [lia | rewrite length_app, Nat2N.inj_add; lia]. }
  split; [| constructor].
  apply Forall2_app; [exact (fenv_fenvR _ _ _ _ _ _ _ FAB1) |].
  destruct (tab_globals_static _ _ _ _ _ _ Tabs) as [_ [Lt Et]].
  apply Forall2_nth_iff; [rewrite length_tagged, Lr; exact Lt |].
  intros j [tj kj] vj Ej Evj.
  assert (J : (j < List.length (si_sts q))%nat) by (rewrite <- Lt; apply nth_error_Some; congruence).
  destruct (nth_error (si_sts q) j) as [tysj|] eqn:Esj; [| apply nth_error_None in Esj; lia].
  rewrite (Et j tysj Esj) in Ej. injection Ej as <- <-.
  destruct (nth_error (si_rows q) j) as [lj|] eqn:Elj; [| apply nth_error_None in Elj; lia].
  rewrite (nth_tagged _ _ _ Elj) in Evj. injection Evj as <-.
  cbn [fst snd]. change (nflat (YRef (tab_ty tysj))) with 1%nat.
  rewrite (lslice_one _ _ _ (Slots1 j J)).
  assert (Fj : forallb flat_col tysj = true).
  { rewrite forallb_forall in FlatS. exact (FlatS _ (nth_error_In _ _ Esj)). }
  assert (Tj : ctab (mem_bytes (s_mem s1)) (si_hp q) j tysj lj).
  { eapply ctab_mono; [| exact (Tables1 j tysj lj Esj Elj)]. split; [intros y Hy; reflexivity | exact Gap']. }
  apply (carried_fsR a b _ _ j tysj lj Fj Tj).
  destruct (Nat.eq_dec j k) as [-> | Ne].
  - rewrite Esj in Ek. injection Ek as <-. rewrite Elj in Elk. injection Elk as <-.
    assert (Po : ins_payloads_out (mem_bytes (s_mem s1)) k tysj (List.length lj)).
    { rewrite Mem1, EMi.
      apply (ins_payloads_out_counts _ (si_top q) _ k tysj lj (si_sts q) J eq_refl Esj Tk).
      - exact (proj1 (proj2 Owne) k tysj Esj).
      - exact (Self k tysj lj Esj Elj). }
    intros i o x Hi Ho. cbv zeta. intros Hx.
    destruct (own_payloads _ _ _ _ Po b ltac:(rewrite Ece; exact Hb) i o x Hi Ho Hx) as [L | L];
      [left; rewrite <- Ecb; exact L | right; exact L].
  - intros i o x Hi Ho. cbv zeta. intros Hx.
    destruct (ctabF_payloads _ _ _ _ _ _ _ (Others1 k j tk tysj lj Ek Esj Elj (not_eq_sym Ne)) i o x Hi Ho Hx) as [L | L].
    + left. rewrite <- Ecb. exact L.
    + right. rewrite Ece in L. lia.
Qed.

Timeout 300 Print Assumptions carried_start.
