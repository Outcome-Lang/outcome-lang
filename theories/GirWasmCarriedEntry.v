(** * The carried prologue establishes the ordinary prefix's invariants *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From OC Require Import Types Gir GirFrame WasmSub GirWasm GirWasmProof
  GirWasmFrag GirWasmMem GirWasmSim GirWasmSimAll GirWasmLoop GirWasmLoopSim GirWasmTickOut
  GirWasmFoot GirWasmFootSim GirWasmFootCons GirWasmFootAll GirWasmFootUnion GirWasmLibFoot
  GirWasmCarried GirWasmCarriedFoot GirWasmCarriedCounts GirWasmCarriedLayout
  GirWasmCarriedOwn GirWasmCarriedPrefix.
Import ListNotations.
Local Open Scope N_scope.
Set Default Timeout 20.

Lemma fresh_i32s_static : forall n c ks c', fresh_i32s n c = (ks, c') ->
  ks = List.seq (List.length (c_locals c)) n /\
  c' = mk_cst (c_locals c ++ repeat I32 n) (c_data c) (c_insts c).
Proof.
  induction n as [|n IH]; intros c ks c' E; cbn [fresh_i32s] in E.
  - injection E as <- <-. destruct c; cbn. rewrite app_nil_r. auto.
  - unfold fresh_vt in E. cbn [fst snd] in E.
    destruct (fresh_i32s n (mk_cst (c_locals c ++ [I32]) (c_data c) (c_insts c)))
      as [ks1 c1] eqn:E1. injection E as <- <-.
    destruct (IH _ _ _ E1) as [-> ->]. cbn [c_locals c_data c_insts List.seq].
    rewrite length_app. cbn [length]. rewrite <- app_assoc.
    replace (List.length (c_locals c) + 1)%nat with (S (List.length (c_locals c))) by lia. auto.
Qed.

Lemma counts_state_types : forall ks j s,
  (forall k, In k ks -> exists z, lv s k (V32 z)) ->
  map typeof (s_locals (counts_state j ks s)) = map typeof (s_locals s).
Proof.
  induction ks as [|k ks IH]; intros j s Typed; [reflexivity |].
  destruct (Typed k (or_introl eq_refl)) as [z K]. cbn [counts_state].
  rewrite IH.
  - unfold count_state, with_mem. cbn [s_locals]. apply typeof_setl with (w := V32 z); auto.
  - apply count_state_typed; [exists z; exact K |]. intros i Hi. apply Typed. right; exact Hi.
Qed.

Lemma counts_state_frame : forall ks j s n,
  (forall k, In k ks -> exists z, lv s k (V32 z)) ->
  (forall k, In k ks -> (n <= k)%nat) ->
  frame n (s_locals s) (s_locals (counts_state j ks s)).
Proof.
  intros ks j s n Typed After x Hx. apply counts_state_local_other; [exact Typed |].
  intro Inx. specialize (After x Inx). lia.
Qed.

Lemma fenv_menv : forall a b m hp ls Es vs,
  fenv a b m hp ls Es vs -> menv m hp ls Es vs.
Proof.
  intros a b m hp ls Es vs H. induction H; constructor; auto.
  apply fsY_rflat in H. exact H.
Qed.

(** The two input footprints survive the fourth-word writes. Live table
    handles are reconstructed separately from cinv_owned_counts: they are
    deliberately not passed through the YRef-free union rule. *)
Lemma counts_input_fenv : forall nt ks s hp n Es vs a b,
  List.length ks = nt -> mbound n Es ->
  Forall (fun e => yfree (fst e) = true) Es ->
  (forall k, In k ks -> exists z, lv s k (V32 z)) ->
  (forall k, In k ks -> (n <= k)%nat) ->
  fenv tab_base (heap_base nt) (mem_bytes (s_mem s)) hp (s_locals s) Es vs ->
  fenv a b (mem_bytes (s_mem s)) hp (s_locals s) Es vs ->
  fenv tab_base (heap_base nt) (mem_bytes (s_mem (counts_state 0 ks s))) hp
    (s_locals (counts_state 0 ks s)) Es vs /\
  fenv a b (mem_bytes (s_mem (counts_state 0 ks s))) hp
    (s_locals (counts_state 0 ks s)) Es vs.
Proof.
  intros nt ks s hp n Es vs a b Len B Yf Typed After Fa Fb.
  pose proof (counts_state_frame ks 0 s n Typed After) as Fr.
  assert (Ag : agree_union tab_base (heap_base nt) a b hp
    (mem_bytes (s_mem s)) (mem_bytes (s_mem (counts_state 0 ks s)))).
  { intros x Hx Hh Hg. rewrite counts_state_mem, Len.
    exact (mark_counts_agree nt 0 hp (mem_bytes (s_mem s)) x Hx Hh). }
  assert (Both : Forall2 (fun e v =>
    fsY2 tab_base (heap_base nt) a b (mem_bytes (s_mem (counts_state 0 ks s))) hp
      (fst e) (lslice (s_locals (counts_state 0 ks s)) (snd e) (nflat (fst e))) v) Es vs).
  { apply Forall2_nth_intro; [exact (Forall2_length Fa) |].
    intros i e v Ee Ev.
    pose proof (proj1 (Forall_forall _ _) B e (nth_error_In _ _ Ee)) as Be.
    pose proof (proj1 (Forall_forall _ _) Yf e (nth_error_In _ _ Ee)) as Ye.
    rewrite (lslice_frame n _ _ _ _ Fr Be).
    destruct (GirWasmFootSim.fenv_nth _ _ _ _ _ _ _ i e Fa Ee) as [va [Ea Ha]].
    destruct (GirWasmFootSim.fenv_nth _ _ _ _ _ _ _ i e Fb Ee) as [vb [Eb Hb]].
    rewrite Ev in Ea, Eb. injection Ea as <-. injection Eb as <-.
    exact (fsY_union _ _ _ _ _ _ _ _ _ _ Ye Ag (conj Ha Hb)). }
  clear B Yf Fa Fb. split.
  - induction Both; constructor; [exact (proj1 H) | exact IHBoth].
  - induction Both; constructor; [exact (proj2 H) | exact IHBoth].
Qed.

Timeout 300 Print Assumptions fresh_i32s_static.
Timeout 300 Print Assumptions counts_state_types.
Timeout 300 Print Assumptions counts_state_frame.
Timeout 300 Print Assumptions fenv_menv.
Timeout 300 Print Assumptions counts_input_fenv.

Theorem carried_prologue_wp : forall L M F sts rows Gi G c0 Gt pro ct ks c cE
    hp g1 gap tail s st,
  tab_globals 0 sts c0 = (Gt, pro, ct) ->
  fresh_i32s (List.length sts) ct = (ks, c) -> ext c cE ->
  mod_ok L M cE -> map typeof (s_locals s) = c_locals cE ->
  s_globals s = V32 (Z.of_N hp) :: V32 (Z.of_N g1) :: tail ->
  cinv_owned M sts rows (s_globals s) (s_mem s) ->
  forallb (forallb flat_col) sts = true ->
  Forall (fun d => heap_base (List.length sts) <= d_offset d) (wm_data M) ->
  data_ok (heap_base (List.length sts)) (c_data cE) (mem_bytes (s_mem s)) g1 ->
  g1 <= gap <= hp ->
  mbound (List.length (c_locals c0)) Gi -> Forall (fun e => yfree (fst e) = true) Gi ->
  fenv tab_base (heap_base (List.length sts)) (mem_bytes (s_mem s)) hp (s_locals s) Gi G ->
  fenv g1 gap (mem_bytes (s_mem s)) hp (s_locals s) Gi G ->
  wp M (exec F M) (pro ++ counts_pro 0 ks) s st (fun s' st' =>
    st' = st /\ s_globals s' = s_globals s /\
    cinv_owned M sts rows (s_globals s') (s_mem s') /\
    fpre tab_base (heap_base (List.length sts)) L (heap_base (List.length sts))
      M cE (Gi ++ Gt) [] (G ++ tagged rows) [] (List.length (c_locals c)) hp s' /\
    fpre g1 gap L (heap_base (List.length sts))
      M cE (Gi ++ Gt) [] (G ++ tagged rows) [] (List.length (c_locals c)) hp s' /\
    forall j, (j < List.length sts)%nat ->
      ld (mem_bytes (s_mem s')) (tab_hdr j + 12) 4 =
      ld (mem_bytes (s_mem s)) (tab_hdr j + 4) 4).
Proof.
  intros L M F sts rows Gi G c0 Gt pro ct ks c cE hp g1 gap tail s st
    Tabs Fresh X Mod Ty Globals C Flat DataStart Data Gap BGi YGi FiHi FiGap.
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
    assert (InputG : fenv g1 gap (mem_bytes (s_mem s1)) hp ls1 Gi G).
    { eapply GirWasmCarriedFoot.fenv_after; [exact FiGap | exact BGi | exact Fr1 | apply mono_refl]. }
    assert (After : forall k, In k ks -> (List.length (c_locals c0) <= k)%nat)
      by (intros k Hk; pose proof (Krange k Hk); lia).
    destruct (counts_input_fenv (List.length sts) ks s1 hp (List.length (c_locals c0)) Gi G g1 gap
      Lks BGi YGi Typed After InputH InputG) as [FH FG].
    set (s2 := counts_state 0 ks s1).
    assert (C2 : cinv_owned M sts rows (s_globals s2) (s_mem s2)).
    { exact (cinv_owned_counts M sts rows hp g1 tail s1 ks Globals C Flat Lks DataStart). }
    assert (G2 : s_globals s2 = s_globals s) by (unfold s2; rewrite counts_state_globals; reflexivity).
    assert (T2 : map typeof (s_locals s2) = c_locals cE).
    { unfold s2. rewrite counts_state_types by exact Typed. cbn [s1 with_locals s_locals]. congruence. }
    assert (Loc2 : forall j, (j < List.length sts)%nat ->
      nth_error (s_locals s2) (List.length (c_locals c0) + j) = Some (V32 (Z.of_N (tab_hdr j)))).
    { intros j Hj. unfold s2. rewrite counts_state_local_other by
        (first [exact Typed | intro Hk; pose proof (Krange _ Hk); lia]).
      exact (Local j Hj). }
    destruct (carried_live_fenv M sts rows hp g1 tail (s_mem s2) Gt (s_locals s2)
      (List.length (c_locals c0)) gap ltac:(rewrite <- Globals, <- G2; exact C2) Lt Et Loc2) as [TH TG].
    assert (BothH : fenv tab_base (heap_base (List.length sts)) (mem_bytes (s_mem s2)) hp
      (s_locals s2) (Gi ++ Gt) (G ++ tagged rows)) by (apply Forall2_app; assumption).
    assert (BothG : fenv g1 gap (mem_bytes (s_mem s2)) hp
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
    match goal with |- wp _ _ _ _ _ ?Q =>
      replace (counts_pro 0 ks) with (counts_pro 0 ks ++ []) by apply app_nil_r
    end.
    apply counts_pro_wp.
    { change (tab_hdr (0 + List.length ks) <= mem_size (s_mem s)).
      rewrite Lks. cbn [Nat.add]. unfold heap_base in Bounds. lia. }
    { rewrite Lks. cbn [Nat.add]. unfold heap_base in Bounds. lia. }
    { exact Typed. }
    apply wp_nil. split; [reflexivity |]. split; [exact G2 |]. split; [exact C2 |].
    split.
    { split; [exact Inv |]. split; [lia |]. split; [apply outs_above; lia |].
      split; [exact BothH | constructor]. }
    split.
    { split; [exact Inv |]. split; [lia |]. split.
      - apply outs_below with (lim := g1); [exact (proj1 Data) | lia].
      - split; [exact BothG | constructor]. }
    intros j Hj. unfold s2. rewrite counts_state_mem, Lks.
    change (ld (mark_counts 0 (List.length sts) (mem_bytes (s_mem s))) (tab_hdr (0 + j) + 12) 4 =
      ld (mem_bytes (s_mem s)) (tab_hdr (0 + j) + 4) 4).
    apply mark_counts_lowwater. exact Hj.
Qed.

Timeout 300 Print Assumptions carried_prologue_wp.

(** Execute the generated table/count prologue and immediately feed its
    postcondition to carried_prefix_sim. No fpre or minv is assumed at the
    boundary after the prologue. *)
Theorem carried_prologue_prefix_wp : forall L M F sts rows Gi G c0 Gt pro ct ks c cE
    ds es Gs cd c1 ts ce c2 hp g1 gap tail s st,
  tab_globals 0 sts c0 = (Gt, pro, ct) ->
  fresh_i32s (List.length sts) ct = (ks, c) -> ext c cE -> ext c2 cE ->
  lib_ok alloc L -> lib_okF alloc L ->
  forallb okA ds = true -> forallb okA es = true ->
  cdefs L (heap_base (List.length sts)) (Gi ++ Gt) ds c = Some (Gs, cd, c1) ->
  cexps L (heap_base (List.length sts)) Gs [] es c1 = Some (ts, ce, c2) ->
  mod_ok L M cE -> map typeof (s_locals s) = c_locals cE ->
  s_globals s = V32 (Z.of_N hp) :: V32 (Z.of_N g1) :: tail ->
  cinv_owned M sts rows (s_globals s) (s_mem s) ->
  forallb (forallb flat_col) sts = true ->
  Forall (fun d => heap_base (List.length sts) <= d_offset d) (wm_data M) ->
  data_ok (heap_base (List.length sts)) (c_data cE) (mem_bytes (s_mem s)) g1 ->
  g1 <= gap <= hp ->
  mbound (List.length (c_locals c0)) Gi -> Forall (fun e => yfree (fst e) = true) Gi ->
  fenv tab_base (heap_base (List.length sts)) (mem_bytes (s_mem s)) hp (s_locals s) Gi G ->
  fenv g1 gap (mem_bytes (s_mem s)) hp (s_locals s) Gi G ->
  wp M (exec F M) ((pro ++ counts_pro 0 ks) ++ (cd ++ ce)) s st (fun s' st' =>
    exists hp' G' vs ws,
      run_defs (G ++ tagged rows) ds = Some G' /\ gevals G' [] es = Some vs /\
      st' = rev ws ++ st /\
      minv L (heap_base (List.length sts)) M cE Gs [] G' [] (List.length (c_locals c1)) hp' s' /\
      fenv tab_base (heap_base (List.length sts)) (mem_bytes (s_mem s')) hp' (s_locals s') Gs G' /\
      fenv g1 gap (mem_bytes (s_mem s')) hp' (s_locals s') Gs G' /\
      fsYs tab_base (heap_base (List.length sts)) (mem_bytes (s_mem s')) hp' ts ws vs /\
      fsYs g1 gap (mem_bytes (s_mem s')) hp' ts ws vs /\
      cinv_owned M sts rows (s_globals s') (s_mem s')).
Proof.
  intros L M F sts rows Gi G c0 Gt pro ct ks c cE ds es Gs cd c1 ts ce c2 hp g1 gap tail s st
    Tabs Fresh X X2 Lib LibF Hd He Defs Exps Mod Ty Globals C Flat DataStart Data Gap BGi YGi FiHi FiGap.
  apply wp_app. eapply wp_mono; [| exact (carried_prologue_wp L M F sts rows Gi G c0 Gt pro ct ks c cE
    hp g1 gap tail s st Tabs Fresh X Mod Ty Globals C Flat DataStart Data Gap BGi YGi FiHi FiGap)].
  intros s0 st0 [-> [G0 [C0 [Pa [Pb Counts]]]]].
  assert (BG : mbound (List.length (c_locals c)) (Gi ++ Gt))
    by exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj1 Pa)))))))).
  eapply wp_mono; [| exact (carried_prefix_sim L (heap_base (List.length sts)) ds es (Gi ++ Gt)
    c Gs cd c1 ts ce c2 Lib LibF Hd He BG Defs Exps M F (G ++ tagged rows) s0 st hp cE
    sts rows g1 gap X2 C0 Pa Pb)].
  intros s' st' (hp' & G' & vs & ws & Rd & Re & Stack & Gr & Inv & FH & FG & RH & RG & Own).
  exists hp', G', vs, ws. auto 10.
Qed.

Timeout 300 Print Assumptions carried_prologue_prefix_wp.

(** Recover an actual prefix boundary from a normal exported invocation.
    The suffix may return or branch out of the function; the prefix may
    not escape, exactly as required by wp. *)
Lemma invoke_prefix_normal : forall M k fn pre rest arg g m F s st Q,
  nth_error (wm_funcs M) k = Some fn -> fn_params fn = [I32] ->
  fn_body fn = pre ++ rest ->
  (forall f, F = S f -> wp M (exec f M) pre
    (mk_state (call_locals fn [V32 arg]) g m) [] Q) ->
  invoke F M k [V32 arg] g m = ONormal s st ->
  exists f s1 st1, F = S f /\
    seq (step M (exec f M)) pre (mk_state (call_locals fn [V32 arg]) g m) [] = ONormal s1 st1 /\
    Q s1 st1 /\
    call_out (mk_state [] g m) (List.length (fn_results fn)) []
      (seq (step M (exec f M)) rest s1 st1) = ONormal s st.
Proof.
  intros M k fn pre rest arg g m F s st Q Fn Params Body Prefix Run.
  unfold invoke in Run. cbn [step rev] in Run. rewrite Fn, Params in Run.
  cbn [length Nat.leb firstn rev app args_ok typeof vt_eqb andb skipn s_globals s_mem] in Run.
  destruct F as [|f]; [cbn [exec call_out] in Run; discriminate |].
  rewrite exec_S, Body, seq_app in Run.
  pose proof (Prefix f eq_refl) as W. unfold wp in W.
  destruct (seq (step M (exec f M)) pre (mk_state (call_locals fn [V32 arg]) g m) [])
    as [s1 st1|j s1 st1|s1 st1| |] eqn:E;
    try contradiction; cbn [call_out] in Run; try discriminate.
  exists f, s1, st1. split; [reflexivity |]. split; [exact E |]. auto.
Qed.

Timeout 300 Print Assumptions invoke_prefix_normal.

Lemma cstep_body_prefix : forall L db p ins sts outs c00 fn cE,
  cstep L db p ins sts outs c00 = Some (fn, cE) ->
  exists Gi ip c0 Gt tp ct ks c Gs cd c1 ts cm c2 rest,
    in_globals 0 ins (mk_cst [I32] (c_data c00) (c_insts c00)) = (Gi, ip, c0) /\
    tab_globals 0 sts c0 = (Gt, tp, ct) /\ fresh_i32s (List.length sts) ct = (ks, c) /\
    cdefs L db (Gi ++ Gt) (gp_defs p) c = Some (Gs, cd, c1) /\
    cexp L db Gs [] (gp_main p) c1 = Some (YT ts, cm, c2) /\
    fn_params fn = [I32] /\ fn_results fn = [I32] /\
    fn_locals fn = skipn 1 (c_locals cE) /\
    fn_body fn = ip ++ tp ++ counts_pro 0 ks ++ cd ++ cm ++ rest.
Proof.
  intros L db p ins sts outs c00 fn cE H. unfold cstep in H.
  destruct (forallb (forallb flat_col) outs); [| discriminate].
  destruct (in_globals 0 ins (mk_cst [I32] (c_data c00) (c_insts c00))) as [[Gi ip] c0] eqn:Ei.
  destruct (tab_globals 0 sts c0) as [[Gt tp] ct] eqn:Et.
  destruct (fresh_i32s (List.length sts) ct) as [ks c] eqn:Ek.
  destruct (cdefs L db (Gi ++ Gt) (gp_defs p) c) as [[[Gs cd] c1]|] eqn:Ed; [| discriminate].
  destruct (cexp L db Gs [] (gp_main p) c1) as [[[rt cm] c2]|] eqn:Em; [| discriminate].
  destruct rt as [| | | | | ts | | | | | |]; try discriminate.
  destruct (Nat.eqb (List.length ts) (List.length outs + List.length sts) && _ && _); [| discriminate].
  cbv beta iota zeta delta [fresh_vt] in H. cbn [c_locals c_data c_insts] in H.
  repeat match type of H with
  | context [rows_epi ?kr ?ts ?os ?cx] => destruct (rows_epi kr ts os cx) as [[[epi kh] ce]|] eqn:Eepi
  | context [tabs_out ?kr ?kf ?j ?ts ?os] => destruct (tabs_out kr kf j ts os) as [te|] eqn:Ete
  end; try discriminate.
  cbv beta iota zeta delta [fresh_vt] in H. cbn [c_locals c_data c_insts] in H.
  injection H as <- <-.
  exists Gi, ip, c0, Gt, tp, ct, ks, c, Gs, cd, c1, ts, cm, c2.
  eexists. repeat split; try eassumption; reflexivity.
Qed.

Timeout 300 Print Assumptions cstep_body_prefix.
