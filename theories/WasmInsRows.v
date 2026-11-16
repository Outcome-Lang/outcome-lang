(** * Insertion: the bench implementation's frame proof

    The empty-input path returns before any allocation or write. The
    nonempty in-place and growing paths remain separate obligations. *)
From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Sorted.
From OC Require Import Types Gir WasmSub GirWasm GirWasmProof GirWasmBench
  GirWasmCarried GirWasmCarriedIns GirWasmCarriedFoot GirFacts GirProof
  GirWasmFoot GirWasmFootUnion GirWasmLibFoot GirWasmCarriedInsFoot WasmLib WasmSortCall.
Import ListNotations.
Local Open Scope N_scope.
Set Default Timeout 20.

Lemma ins_frame_union : forall hp j tys m m',
  same_below_except hp (ins_write m j tys) m m' <->
  agree_union (tab_hdr j) (tab_hdr j + 16)
    (ldN m (tab_hdr j))
    (ldN m (tab_hdr j) + msize (tab_ty tys) * Z.to_N (ld m (tab_hdr j + 8) 4))
    hp m m'.
Proof.
  intros hp j tys m m'. unfold same_below_except, ins_write, agree_union.
  split; intros H x Hx; intros; apply H; try assumption; lia.
Qed.

Lemma ty_gty_yfree : forall t, yfree (ty_gty t) = true.
Proof.
  induction t; cbn [ty_gty yfree forallb];
    rewrite ?IHt1, ?IHt2, ?IHt; reflexivity.
Qed.

Lemma tab_ty_yfree : forall tys, yfree (tab_ty tys) = true.
Proof.
  induction tys as [|t tys IH]; [reflexivity |].
  change (yfree (ty_gty t) && yfree (tab_ty tys) = true).
  rewrite ty_gty_yfree, IH. reflexivity.
Qed.

(** The inserted rows and all their payload reads survive every write
    allowed by the insertion contract, even when the two writable ranges
    leave a gap containing other live data. *)
Lemma pins_inputs_frame : forall m m' hp j tys tl ws old ins,
  pins_pre m hp j tys tl ws old ins ->
  same_below_except hp (ins_write m j tys) m m' ->
  fsY2 (tab_hdr j) (tab_hdr j + 16) (ldN m (tab_hdr j))
    (ldN m (tab_hdr j) + msize (tab_ty tys) * Z.to_N (ld m (tab_hdr j + 8) 4))
    m' hp tl ws (GL ins).
Proof.
  intros m m' hp j tys tl ws old ins Hpre Frame.
  destruct Hpre as (Ft & Sz & Tl & Tab & Hb & Disj & Hfs & Rest).
  eapply fsY_union; [| apply ins_frame_union; exact Frame | exact Hfs].
  destruct Tl as [-> | ->]; cbn [yfree]; apply tab_ty_yfree.
Qed.

Lemma pins_post_nil : forall s hp j tys old,
  arena (s_globals s) (s_mem s) hp ->
  ctab (mem_bytes (s_mem s)) hp j tys old ->
  StronglySorted (fun a b => row_cmp a b = Lt) old ->
  pins_post s hp j tys old [] s.
Proof.
  intros s hp j tys old Har Htab Hsort.
  unfold pins_post. rewrite gmerge_nil_r, Nat.add_0_r.
  assert (Hcap : N.of_nat (List.length old) <=
    Z.to_N (ld (mem_bytes (s_mem s)) (tab_hdr j + 8) 4)).
  { unfold ctab in Htab. cbn [rflat] in Htab. rewrite N2Z.id in Htab.
    destruct Htab as [_ [_ [_ [Hcap _]]]]. lia. }
  rewrite (proj2 (N.leb_le _ _) Hcap).
  exists hp. split; [exact Har |]. split; [lia |].
  split; [reflexivity |]. split; [reflexivity |].
  split; [intros x Hx Hw; reflexivity |].
  split; [exact Htab |]. split; [exact Hsort |].
  repeat split; try reflexivity; try lia.
Qed.

Timeout 300 Print Assumptions pins_post_nil.
Timeout 300 Print Assumptions ins_frame_union.
Timeout 300 Print Assumptions ty_gty_yfree.
Timeout 300 Print Assumptions tab_ty_yfree.
Timeout 300 Print Assumptions pins_inputs_frame.

(** This is the code installed by [bench_inst], with arbitrary row type
    and comparator-generated scratch locals. No library hypothesis is
    needed because this branch makes no call. *)
Lemma ins_fn_empty_v_normal : forall te M k F s st h p s' st',
  nth_error (wm_funcs M) k = Some (ins_fn (YV te) te) ->
  step M (exec F M) (ICall k) s (V32 0 :: V32 p :: V32 h :: st) = ONormal s' st' ->
  s' = s /\ st' = V32 h :: st.
Proof.
  intros te M k F [locs gs m] st h p s' st' Hk H.
  unfold ins_fn, mkfn in Hk.
  cbn [flat fresh_vt c_locals c_data c_insts Datatypes.length List.app] in Hk.
  match type of Hk with context [cmp_code ?t ?x ?y ?c] =>
    destruct (cmp_code t x y c) as [cmp ctx] eqn:C
  end.
  cbn zeta in Hk.
  destruct F as [|F]; cbn [step] in H; rewrite Hk in H;
    cbn [fn_params fn_results fn_body fn_locals Datatypes.length Nat.leb firstn rev
      List.app args_ok vt_eqb typeof andb skipn call_locals map default_val mkval s_globals s_mem] in H;
    try discriminate.
  clear Hk C.
  remember (map default_val (skipn 3 (c_locals ctx))) as L.
  cbn [skipn] in HeqL. rewrite <- HeqL in H.
  cbn [cur_len get set List.app] in H.
  rewrite exec_S in H.
  destruct L as [|v0 [|v1 L]];
    cbn [get set seq step exec_basic nth_error s_locals set_val with_locals call_out
      s_globals s_mem as_t mkval typeof vt_eqb bool_val] in H;
    try discriminate.
  destruct v1; cbn [get set seq step exec_basic nth_error s_locals set_val with_locals call_out
      s_globals s_mem as_t mkval typeof vt_eqb bool_val] in H; try discriminate.
  change (wrap I32 0) with 0%Z in H.
  cbn [Z.eqb] in H.
  change (wrap I32 1) with 1%Z in H.
  cbn [Z.eqb block_out call_out firstn List.app Nat.leb Datatypes.length
    with_locals s_locals s_globals s_mem] in H.
  injection H as <- <-. split; reflexivity.
Qed.

Theorem pinsrows_empty_v : forall tys M k F s st hp j ws old s' st',
  nth_error (wm_funcs M) k = Some (ins_fn (YV (tab_ty tys)) (tab_ty tys)) ->
  arena (s_globals s) (s_mem s) hp ->
  pins_pre (mem_bytes (s_mem s)) hp j tys (YV (tab_ty tys)) ws old [] ->
  step M (exec F M) (ICall k) s (rev (V32 (Z.of_N (tab_hdr j)) :: ws) ++ st) = ONormal s' st' ->
  st' = V32 (Z.of_N (tab_hdr j)) :: st /\ pins_post s hp j tys old [] s'.
Proof.
  intros tys M k F s st hp j ws old s' st' Hk Har Hpre Hrun.
  destruct Hpre as (Ft & Sz & Tl & Tab & Hb & Disj & Hfs & Payloads & Sorted & Rest).
  pose proof (fsY_rflat _ _ _ _ _ _ _ (proj1 Hfs)) as Hr.
  destruct (rflat_YV _ _ _ _ _ Hr) as (p & c & l & Ew & Ev & Rp & Arr).
  injection Ev as <-. destruct Arr as [[Ec _] _]. cbn in Ec. subst c ws.
  cbn [rev List.app] in Hrun.
  destruct (ins_fn_empty_v_normal _ _ _ _ _ _ _ _ _ _ Hk Hrun) as [-> Est].
  split; [exact Est |]. apply pins_post_nil; assumption.
Qed.

Timeout 300 Print Assumptions ins_fn_empty_v_normal.
Timeout 300 Print Assumptions pinsrows_empty_v.

Lemma ins_fn_empty_l_normal : forall te M k F s st h s' st',
  nth_error (wm_funcs M) k = Some (ins_fn (YL te) te) ->
  step M (exec F M) (ICall k) s (V32 0 :: V32 h :: st) = ONormal s' st' ->
  s' = s /\ st' = V32 h :: st.
Proof.
  intros te M k F [locs gs m] st h s' st' Hk H.
  unfold ins_fn, mkfn in Hk.
  cbn [flat fresh_vt c_locals c_data c_insts Datatypes.length List.app] in Hk.
  match type of Hk with context [cmp_code ?t ?x ?y ?c] =>
    destruct (cmp_code t x y c) as [cmp ctx] eqn:C
  end.
  cbn zeta in Hk.
  destruct F as [|F]; cbn [step] in H; rewrite Hk in H;
    cbn [fn_params fn_results fn_body fn_locals Datatypes.length Nat.leb firstn rev
      List.app args_ok vt_eqb typeof andb skipn call_locals map default_val mkval s_globals s_mem] in H;
    try discriminate.
  clear Hk C.
  remember (map default_val (skipn 2 (c_locals ctx))) as L.
  cbn [skipn] in HeqL. rewrite <- HeqL in H.
  cbn [cur_len count_cells get set List.app] in H.
  rewrite exec_S in H.
  destruct L as [|v0 [|v1 [|v2 [|v3 L]]]];
    cbn [get set i32 seq step exec_basic nth_error s_locals set_val with_locals call_out
      s_globals s_mem as_t mkval typeof vt_eqb bool_val] in H;
    try discriminate.
  all: repeat match goal with v : val |- _ => destruct v end;
    cbn [get set i32 seq step exec_basic nth_error s_locals set_val with_locals call_out
      s_globals s_mem as_t mkval typeof vt_eqb bool_val] in H; try discriminate.
  all: change (wrap I32 0) with 0%Z in H; change (wrap I32 1) with 1%Z in H;
    cbn [Z.eqb block_out bt_arity call_out firstn List.app Nat.leb Datatypes.length
      with_locals s_locals s_globals s_mem] in H.
  all: injection H as <- <-; split; reflexivity.
Qed.

Theorem pinsrows_empty_l : forall tys M k F s st hp j ws old s' st',
  nth_error (wm_funcs M) k = Some (ins_fn (YL (tab_ty tys)) (tab_ty tys)) ->
  arena (s_globals s) (s_mem s) hp ->
  pins_pre (mem_bytes (s_mem s)) hp j tys (YL (tab_ty tys)) ws old [] ->
  step M (exec F M) (ICall k) s (rev (V32 (Z.of_N (tab_hdr j)) :: ws) ++ st) = ONormal s' st' ->
  st' = V32 (Z.of_N (tab_hdr j)) :: st /\ pins_post s hp j tys old [] s'.
Proof.
  intros tys M k F s st hp j ws old s' st' Hk Har Hpre Hrun.
  destruct Hpre as (Ft & Sz & Tl & Tab & Hb & Disj & Hfs & Payloads & Sorted & Rest).
  pose proof (fsY_rflat _ _ _ _ _ _ _ (proj1 Hfs)) as Hr.
  destruct ws as [|[p|p] [|w ws]]; cbn [rflat cells] in Hr; try contradiction.
  destruct Hr as [Rp Hp]. assert (E : p = 0%Z) by lia. subst p.
  cbn [rev List.app] in Hrun.
  destruct (ins_fn_empty_l_normal _ _ _ _ _ _ _ _ _ Hk Hrun) as [-> Est].
  split; [exact Est |]. apply pins_post_nil; assumption.
Qed.

Theorem pinsrows_empty : forall tys tl M k F s st hp j ws old s' st',
  nth_error (wm_funcs M) k = Some (ins_fn tl (tab_ty tys)) ->
  arena (s_globals s) (s_mem s) hp ->
  pins_pre (mem_bytes (s_mem s)) hp j tys tl ws old [] ->
  step M (exec F M) (ICall k) s (rev (V32 (Z.of_N (tab_hdr j)) :: ws) ++ st) = ONormal s' st' ->
  st' = V32 (Z.of_N (tab_hdr j)) :: st /\ pins_post s hp j tys old [] s'.
Proof.
  intros tys tl M k F s st hp j ws old s' st' Hk Har Hpre Hrun.
  destruct (proj1 (proj2 (proj2 Hpre))) as [-> | ->].
  - eapply pinsrows_empty_l; eassumption.
  - eapply pinsrows_empty_v; eassumption.
Qed.

Timeout 300 Print Assumptions ins_fn_empty_l_normal.
Timeout 300 Print Assumptions pinsrows_empty_l.
Timeout 300 Print Assumptions pinsrows_empty.

Lemma elems_rows_good : forall ts m hp p l,
  forallb WasmRows.flat_col ts = true ->
  elems (rmem m hp (YT ts)) (msize (YT ts)) p l -> Forall good_row l.
Proof.
  intros ts m hp p l Ft. revert p. induction l as [|v l IH]; intros p H;
    [constructor |]. destruct H as [Hv Hl]. constructor.
  - exact (rows_good ts Ft m hp p v Hv).
  - exact (IH _ Hl).
Qed.

Lemma pins_pre_good_rows : forall m hp j tys tl ws old ins,
  pins_pre m hp j tys tl ws old ins -> Forall good_row old /\ Forall good_row ins.
Proof.
  intros m hp j tys tl ws old ins H.
  destruct H as (Ft & Sz & Tl & Tab & Hb & Disj & Hfs & Rest).
  assert (Ft' : forallb WasmRows.flat_col (map ty_gty tys) = true).
  { clear - Ft. induction tys as [|t tys IH]; [reflexivity |].
    cbn [forallb] in Ft. apply andb_true_iff in Ft as [F1 F2].
    cbn [map forallb]. rewrite IH by exact F2. destruct t; try discriminate; reflexivity. }
  pose proof (fsY_rflat _ _ _ _ _ _ _ (proj1 Hfs)) as Hr.
  split.
  - unfold ctab in Tab. cbn [rflat] in Tab.
    destruct Tab as [_ [_ [_ [_ [_ [_ [_ El]]]]]]].
    eapply elems_rows_good; [exact Ft' | exact El].
  - destruct Tl as [-> | ->].
    + destruct ws as [|[p|p] [|w ws]]; cbn [rflat] in Hr; try contradiction.
      destruct Hr as [_ Hcells].
      exact (cells_P (tab_ty tys) good_row (rows_good _ Ft') m hp (Z.to_N p) ins Hcells).
    + destruct (rflat_YV _ _ _ _ _ Hr) as (p & c & l & Ew & Ev & Rp & Arr).
      injection Ev as <-. destruct Arr as [_ [_ El]].
      eapply elems_rows_good; [exact Ft' | exact El].
Qed.

Lemma pins_result_sorted : forall m hp j tys tl ws old ins,
  pins_pre m hp j tys tl ws old ins ->
  StronglySorted (fun a b => row_cmp a b = Lt) (gmerge row_cmp old ins).
Proof.
  intros m hp j tys tl ws old ins H.
  destruct (pins_pre_good_rows _ _ _ _ _ _ _ _ H) as [Go Gi].
  destruct H as (Ft & Sz & Tl & Tab & Hb & Disj & Hfs & Payloads & So & Si & Rest).
  exact (gmerge_sorted row_cmp good_row row_cmp_heq row_cmp_hanti row_cmp_htrans old ins Go Gi So Si).
Qed.

Lemma pins_pre_apart : forall m hp j tys tl ws old ins,
  pins_pre m hp j tys tl ws old ins ->
  forall x y, In x old -> In y ins -> row_cmp x y <> Eq.
Proof.
  intros m hp j tys tl ws old ins H x y Hx Hy E.
  destruct (pins_pre_good_rows _ _ _ _ _ _ _ _ H) as [Go Gi].
  destruct H as (Ft & Sz & Tl & Tab & Hb & Disj & Hfs & Payloads & So & Si & Sem & Rest).
  cbn [prim_sem] in Sem.
  destruct (gsorted row_cmp ins && forallb (fun x => negb (gmem row_cmp x old)) ins) eqn:C;
    [| discriminate].
  apply andb_true_iff in C as [_ C].
  pose proof (proj1 (forallb_forall _ _) C y Hy) as Ny.
  assert (Ey : row_cmp y x = Eq).
  { rewrite (row_cmp_hanti x y (proj1 (Forall_forall _ _) Go x Hx)
      (proj1 (Forall_forall _ _) Gi y Hy)), E. reflexivity. }
  assert (Mem : gmem row_cmp y old = true).
  { unfold gmem. apply existsb_exists. exists x. split; [exact Hx |]. rewrite Ey. reflexivity. }
  change (negb (gmem row_cmp y old) = true) in Ny.
  rewrite Mem in Ny. discriminate.
Qed.

Lemma gmerge_length_apart : forall cmp a b,
  (forall x y, In x a -> In y b -> cmp x y <> Eq) ->
  List.length (gmerge cmp a b) = (List.length a + List.length b)%nat.
Proof.
  intros cmp a. induction a as [|x a IHa]; intros b Apart; [reflexivity |].
  induction b as [|y b IHb]; [rewrite gmerge_nil_r; cbn; lia |].
  rewrite gmerge_cons_cons. destruct (cmp x y) eqn:E.
  - exfalso. exact (Apart x y (or_introl eq_refl) (or_introl eq_refl) E).
  - cbn [List.length]. rewrite IHa; [cbn; lia |].
    intros u v Hu Hv. exact (Apart u v (or_intror Hu) Hv).
  - cbn [List.length]. rewrite IHb; [cbn; lia |].
    intros u v Hu Hv. exact (Apart u v Hu (or_intror Hv)).
Qed.

Lemma pins_result_length : forall m hp j tys tl ws old ins,
  pins_pre m hp j tys tl ws old ins ->
  List.length (gmerge row_cmp old ins) = (List.length old + List.length ins)%nat.
Proof.
  intros m hp j tys tl ws old ins H. apply gmerge_length_apart.
  exact (pins_pre_apart _ _ _ _ _ _ _ _ H).
Qed.

Timeout 300 Print Assumptions elems_rows_good.
Timeout 300 Print Assumptions pins_pre_good_rows.
Timeout 300 Print Assumptions pins_result_sorted.
Timeout 300 Print Assumptions pins_pre_apart.
Timeout 300 Print Assumptions gmerge_length_apart.
Timeout 300 Print Assumptions pins_result_length.

Lemma bench_ins_fn_selected : forall tys tl f,
  (tl = YL (tab_ty tys) \/ tl = YV (tab_ty tys)) ->
  bench_inst (PInsRows tys) [YRef (tab_ty tys); tl] = Some (YRef (tab_ty tys), f) ->
  f = ins_fn tl (tab_ty tys).
Proof.
  intros tys tl f Tl H. destruct Tl as [-> | ->]; unfold bench_inst in H;
    cbn beta zeta iota in H;
    match type of H with context [prim_rt ?p ?ats] => destruct (prim_rt p ats) end;
    cbn beta iota in H; try discriminate; congruence.
Qed.

Lemma bench_lib_ins_fn_selected : forall tys tl f,
  (tl = YL (tab_ty tys) \/ tl = YV (tab_ty tys)) ->
  pl_inst bench_lib (PInsRows tys) [YRef (tab_ty tys); tl] = Some (YRef (tab_ty tys), f) ->
  f = ins_fn tl (tab_ty tys).
Proof.
  intros tys tl f Tl H. cbn [bench_lib pl_inst] in H.
  exact (bench_ins_fn_selected tys tl f Tl H).
Qed.

(** Historical bench-library empty-input specialization. The runtime's
    mixed library now uses the full contract in [WasmInsRowsRun]. *)
Theorem bench_pinsrows_empty : forall tys tl f M k F s st hp j ws old s' st',
  pl_inst bench_lib (PInsRows tys) [YRef (tab_ty tys); tl] = Some (YRef (tab_ty tys), f) ->
  lib_prefix alloc bench_lib M -> nth_error (wm_funcs M) k = Some f ->
  arena (s_globals s) (s_mem s) hp ->
  pins_pre (mem_bytes (s_mem s)) hp j tys tl ws old [] ->
  step M (exec F M) (ICall k) s (rev (V32 (Z.of_N (tab_hdr j)) :: ws) ++ st) = ONormal s' st' ->
  st' = V32 (Z.of_N (tab_hdr j)) :: st /\ pins_post s hp j tys old [] s'.
Proof.
  intros tys tl f M k F s st hp j ws old s' st' Inst Prefix Hk Har Hpre Hrun.
  pose proof (bench_lib_ins_fn_selected tys tl f (proj1 (proj2 (proj2 Hpre))) Inst) as Ef.
  subst f. eapply pinsrows_empty; eassumption.
Qed.

Timeout 300 Print Assumptions bench_ins_fn_selected.
Timeout 300 Print Assumptions bench_lib_ins_fn_selected.
Timeout 300 Print Assumptions bench_pinsrows_empty.

Lemma pinsrows_empty_state : forall tys tl M k F s st hp j ws old s' st',
  nth_error (wm_funcs M) k = Some (ins_fn tl (tab_ty tys)) ->
  pins_pre (mem_bytes (s_mem s)) hp j tys tl ws old [] ->
  step M (exec F M) (ICall k) s (rev (V32 (Z.of_N (tab_hdr j)) :: ws) ++ st) = ONormal s' st' ->
  s' = s.
Proof.
  intros tys tl M k F s st hp j ws old s' st' Hk Hpre Hrun.
  destruct Hpre as (Ft & Sz & Tl & Tab & Hb & Disj & Hfs & Rest).
  pose proof (fsY_rflat _ _ _ _ _ _ _ (proj1 Hfs)) as Hr.
  destruct Tl as [-> | ->].
  - destruct ws as [|[p|p] [|w ws]]; cbn [rflat cells] in Hr; try contradiction.
    destruct Hr as [Rp Hp]. assert (E : p = 0%Z) by lia. subst p.
    cbn [rev List.app] in Hrun.
    exact (proj1 (ins_fn_empty_l_normal _ _ _ _ _ _ _ _ _ Hk Hrun)).
  - destruct (rflat_YV _ _ _ _ _ Hr) as (p & c & l & Ew & Ev & Rp & Arr).
    injection Ev as <-. destruct Arr as [[Ec _] _]. cbn in Ec. subst c ws.
    cbn [rev List.app] in Hrun.
    exact (proj1 (ins_fn_empty_v_normal _ _ _ _ _ _ _ _ _ _ Hk Hrun)).
Qed.

(** The new carried footprint companion also follows from actual
    execution on empty input, rather than from [pins_post] alone. *)
Theorem bench_pinsrows_emptyF : forall tys tl f M k F s st hp j ws old s' st',
  pl_inst bench_lib (PInsRows tys) [YRef (tab_ty tys); tl] = Some (YRef (tab_ty tys), f) ->
  lib_prefix alloc bench_lib M -> nth_error (wm_funcs M) k = Some f ->
  arena (s_globals s) (s_mem s) hp ->
  pins_pre (mem_bytes (s_mem s)) hp j tys tl ws old [] ->
  step M (exec F M) (ICall k) s (rev (V32 (Z.of_N (tab_hdr j)) :: ws) ++ st) = ONormal s' st' ->
  forall hp', arena (s_globals s') (s_mem s') hp' ->
    pins_foot_post (mem_bytes (s_mem s)) hp j tys tl ws old [] (mem_bytes (s_mem s')) hp' /\
    ins_payloads_out (mem_bytes (s_mem s')) j tys (List.length (gmerge row_cmp old [])).
Proof.
  intros tys tl f M k F s st hp j ws old s' st' Inst Prefix Hk Har Hpre Hrun hp' Har'.
  pose proof (bench_lib_ins_fn_selected tys tl f (proj1 (proj2 (proj2 Hpre))) Inst) as Ef.
  subst f.
  pose proof (pinsrows_empty_state _ _ _ _ _ _ _ _ _ _ _ _ _ Hk Hpre Hrun) as Es.
  subst s'. pose proof (arena_hp_uniq _ _ _ _ Har' Har) as Eh. subst hp'.
  split.
  - unfold pins_foot_post. rewrite gmerge_nil_r. intros a b Hb Ho Htab Hfs. exact Htab.
  - rewrite gmerge_nil_r.
    destruct Hpre as (Ft & Sz & Tl & Tab & Hb & Disj & Hfs & Payloads & Rest).
    exact Payloads.
Qed.

Timeout 300 Print Assumptions pinsrows_empty_state.
Timeout 300 Print Assumptions bench_pinsrows_emptyF.
