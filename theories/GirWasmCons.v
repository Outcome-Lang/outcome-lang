(** * The simulation for constructors and destructors

    Cases of the simulation (in the shape of [GirWasmSim.sim_ok]'s, with
    the induction hypotheses stated as [sime]: [sim] of any compilation
    of the sub-expression) for the constructs that build or read blocks:

    - lists of cells: [XNil], [XCons] ([mk_cell_ok]);
    - sums: [XCase];
    - list matches: [XMatchL] on cells ([YL]) and on arrays ([YV]);
    - records: [mk_record_ok], [XTup], [XProj];
    - constants: [cconst]. *)

From Stdlib Require Import ZArith NArith List Bool Lia.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Order Expr Plan Gir GirFacts WasmSub GirWasm GirWasmAlloc GirWasmProof GirWasmFrag GirWasmMem
  GirWasmSim.
Import ListNotations.

Local Open Scope Z_scope.

Local Notation "'do' ' p <- a ; b" := (match a with Some p => b | None => None end)
  (at level 200, p pattern, a at level 100, b at level 200).

Ltac lia' := unfold nflat in *; rewrite ?length_app in *; cbn [length c_locals] in *; lia.

(** [sim] of every compilation of [e] (the induction hypothesis). *)
Definition sime (L : prim_lib) (db : N) (e : ge) : Prop :=
  forall Gs Rs c t code c', cexp L db Gs Rs e c = Some (t, code, c') -> sim L db Gs Rs e c t code c'.

(** ** List cells *)

Lemma step_lget : forall M run k s st w, nth_error (s_locals s) k = Some w -> step M run (ILocalGet k) s st = ONormal s (w :: st).
Proof. intros M run k s st w H. cbn [step exec_basic]. rewrite H. reflexivity. Qed.

(** [mk_cell te]: the element (type [te]) and the tail pointer [q] on the
    stack, boxed in a new cell {next, element} at the arena's old top. *)
Lemma mk_cell_ok : forall t c mk c', mk_cell t c = (mk, c') ->
  ext c c' /\
  forall M F s st hp cE ws v q, ext c' cE -> nth_error (wm_funcs M) 0 = Some alloc ->
    map typeof (s_locals s) = c_locals cE -> arena (s_globals s) (s_mem s) hp ->
    rflat (mem_bytes (s_mem s)) hp t ws v -> 0 <= q < 2 ^ 32 ->
    wp M (exec F M) mk s (V32 q :: rev ws ++ st) (fun s' st' => map typeof (s_locals s') = c_locals cE /\
      exists hp', grown (length (c_locals c)) hp s hp' s' /\ exists p, st' = V32 (Z.of_N p) :: st /\ (p < 2 ^ 32)%N /\
        (8 <= p)%N /\ (p + payload + msize t <= hp')%N /\ ld (mem_bytes (s_mem s')) p 4 = q /\
        rmem (mem_bytes (s_mem s')) hp' t (p + payload) v).
Proof.
  intros t c mk c' H. unfold mk_cell, fresh, fresh_vt in H. cbn [fst snd c_locals c_data c_insts] in H.
  injection H as <- <-.
  set (c0 := mk_cst (c_locals c ++ [I32]) (c_data c) (c_insts c)).
  set (c1 := mk_cst (c_locals c0 ++ flat t) (c_data c0) (c_insts c0)).
  assert (X0 : ext c c0) by apply ext_fresh.
  assert (X1 : ext c0 c1) by apply ext_fresh.
  assert (X2 : ext c1 (mk_cst (c_locals c1 ++ [I32]) (c_data c1) (c_insts c1))) by apply ext_fresh.
  split; [exact (ext_trans _ _ _ X0 (ext_trans _ _ _ X1 X2)) |].
  intros M F s st hp cE ws v q He Hf Ht0 A Hr Hq.
  assert (He1 : ext c1 cE) by exact (ext_trans _ _ _ X2 He).
  assert (He0 : ext c0 cE) by exact (ext_trans _ _ _ X1 He1).
  destruct (fresh_vt_at (s_locals s) c I32 cE Ht0 He0) as [w0 [Ew0 Tw0]].
  assert (Hk0 : (length (c_locals c) < length (s_locals s))%nat) by (apply nth_error_Some; congruence).
  assert (Lc0 : length (c_locals c0) = S (length (c_locals c))) by (unfold c0; cbn [c_locals]; rewrite length_app; cbn; lia).
  assert (Lc1 : length (c_locals c1) = (length (c_locals c0) + nflat t)%nat)
    by (unfold c1, nflat; cbn [c_locals]; rewrite length_app; reflexivity).
  apply wp_lset with (w := w0); [exact Ew0 | exact Tw0 |].
  set (s0 := with_locals s (lset (s_locals s) (length (c_locals c)) [V32 q])).
  assert (T0 : map typeof (s_locals s0) = c_locals cE)
    by (unfold s0; cbn [s_locals with_locals]; rewrite (typeof_lset _ _ _ w0 Ew0) by (rewrite Tw0; reflexivity); exact Ht0).
  destruct (fresh_at (s_locals s0) c0 (flat t) cE T0 He1) as [Lk Tk].
  apply wp_app.
  apply (wp_bind M (exec F M) (nflat t) (length (c_locals c0)) ws s0 st);
    [exact (rflat_length _ _ _ _ _ Hr) | exact Lk | unfold nflat; rewrite Tk; symmetry; exact (rflat_shape _ _ _ _ _ Hr) |].
  intros ls1 T1 O1 S1.
  destruct (fresh_vt_at ls1 c1 I32 cE ltac:(rewrite T1; exact T0) He) as [w [Ew Tw]].
  assert (Hk1 : (length (c_locals c1) < length ls1)%nat) by (apply nth_error_Some; congruence).
  assert (Eq1 : nth_error ls1 (length (c_locals c)) = Some (V32 q)).
  { rewrite O1 by lia'. unfold s0. cbn [s_locals with_locals]. apply nth_error_lset1_same, Hk0. }
  apply wp_app. eapply alloc_into_wp; [exact Hf | exact A | exact Ew | exact Tw |].
  intros s2 Hl2 A2 T2 Sb2.
  eapply blk_ok with (z := q) (ws := ws) (v := v) (hp := hp).
  - rewrite Hl2. apply nth_error_lset1_same. exact Hk1.
  - apply step_lget. rewrite Hl2, nth_error_lset1_other by (exact Hk1 || lia'). exact Eq1.
  - exact Hq.
  - rewrite Hl2. rewrite (lslice_frame (length (c_locals c1)) ls1); [exact S1 | apply frame_lset; [lia' | exact Hk1] | lia'].
  - eapply rflat_mono; [split; [exact Sb2 | lia] | exact Hr].
  - exact A2.
  - intros m' Hp' Hs' Hld Hrm. cbn [s_locals s_globals s_mem with_locals with_mem] in *.
    pose proof A as [g0 [Eg [Hle [H8 [H32 Hpg]]]]].
    split.
    + rewrite Hl2, (typeof_lset ls1 _ _ w Ew) by (rewrite Tw; reflexivity). rewrite T1. exact T0.
    + exists (hp + (payload + msize t))%N. split.
      * split; [| split; [| split]].
        -- intros i Hi. cbn [s_locals with_mem]. rewrite Hl2, nth_error_lset1_other by (exact Hk1 || lia').
           rewrite O1 by lia'. unfold s0. cbn [s_locals with_locals]. apply nth_error_lset1_other; [exact Hk0 | lia'].
        -- cbn [s_globals with_mem with_locals]. rewrite T2. reflexivity.
        -- eapply arena_pages; [exact A2 | exact Hp'].
        -- split; [intros x Hx; rewrite Hs' by exact Hx; apply Sb2, Hx | lia].
      * exists hp. split; [reflexivity |]. split; [lia |]. split; [lia |]. split; [lia |]. split; [exact Hld | exact Hrm].
Qed.

Lemma nil_sim : forall L db, sime L db XNil.
Proof.
  intros L db Gs Rs c t code c' Hc. cbn [cexp] in Hc. injection Hc as <- <- <-.
  split; [apply ext_refl |]. intros M F G rho s st hp cE He Hi.
  apply wp_cons. cbn [step exec_basic mkval]. apply wp_nil.
  split; [exact (minv_types _ _ _ _ _ _ _ _ _ _ _ Hi) |].
  exists hp. split; [apply grown_refl, (minv_arena _ _ _ _ _ _ _ _ _ _ _ Hi) |].
  exists (GL []), [V32 0]. split; [reflexivity |]. split; [reflexivity |].
  cbn [rflat cells]. split; [lia | reflexivity].
Qed.

Lemma cons_gen : forall L db Gs Rs eh et e c th ch c1 ttl ct c2 te te' mk c3,
  sim L db Gs Rs eh c th ch c1 -> sim L db Gs Rs et c1 ttl ct c2 -> elem ttl = Some te -> join th te = Some te' ->
  mk_cell te' c2 = (mk, c3) ->
  (forall G rho x l, geval G rho eh = Some x -> geval G rho et = Some (GL l) -> geval G rho e = Some (GL (x :: l))) ->
  sim L db Gs Rs e c (YL te') (ch ++ ct ++ mk) c3.
Proof.
  intros L db Gs Rs eh et e c th ch c1 ttl ct c2 te te' mk c3 [X1 W1] [X2 W2] Ee J Em Hg.
  destruct (mk_cell_ok te' c2 mk c3 Em) as [X3 W3].
  split; [eapply ext_trans; [exact X1 | eapply ext_trans; [exact X2 | exact X3]] |].
  intros M F G rho s st hp cE He Hi.
  assert (He2 : ext c2 cE) by (eapply ext_trans; [exact X3 | exact He]).
  assert (He1 : ext c1 cE) by (eapply ext_trans; [exact X2 | exact He2]).
  assert (L01 : (length (c_locals c) <= length (c_locals c1))%nat) by (apply ext_length, X1).
  assert (L12 : (length (c_locals c1) <= length (c_locals c2))%nat) by (apply ext_length, X2).
  apply wp_app. eapply wp_mono; [| apply (W1 M F G rho s st hp cE He1 Hi)].
  intros s1 st1 [Ht1 [hp1 [Gr1 [vh [wsh [Evh [-> Rh]]]]]]].
  apply wp_app. eapply wp_mono; [| apply (W2 M F G rho s1 (rev wsh ++ st) hp1 cE He2
                                            (minv_after _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hi L01 Ht1 Gr1))].
  intros s2 st2 [Ht2 [hp2 [Gr2 [vt [wst [Evt [-> Rt]]]]]]].
  destruct ttl; cbn [elem] in Ee; try discriminate; [exfalso; exact (rflat_bot _ _ _ _ Rt) |].
  injection Ee as ->.
  destruct wst as [|[q|q] [|]]; destruct vt; cbn [rflat] in Rt; try contradiction.
  destruct Rt as [Hq Hcl]. cbn [rev app].
  pose proof Gr2 as [_ [_ [A2 Mo2]]].
  assert (Rh2 : rflat (mem_bytes (s_mem s2)) hp2 te' wsh vh)
    by (eapply rflat_join; [exact J | eapply rflat_mono; [exact Mo2 | exact Rh]]).
  eapply wp_mono; [| apply (W3 M F s2 st hp2 cE wsh vh q He (mod_ok_alloc _ _ _ (minv_mod _ _ _ _ _ _ _ _ _ _ _ Hi))
                               Ht2 A2 Rh2 Hq)].
  intros s3 st3 [Ht3 [hp3 [Gr3 [p [-> [Hp [H8 [Hb [Hld Hrm]]]]]]]]].
  split; [exact Ht3 |]. exists hp3.
  split; [eapply grown_trans; [exact L01 | exact Gr1 | eapply grown_trans; [exact L12 | exact Gr2 | exact Gr3]] |].
  exists (GL (vh :: l)), [V32 (Z.of_N p)]. split; [exact (Hg G rho vh l Evh Evt) |].
  split; [reflexivity |].
  pose proof Gr3 as [_ [_ [_ Mo3]]].
  cbn [rflat cells]. rewrite N2Z.id. split; [lia |]. split; [lia |]. split; [unfold inb, payload in *; lia |].
  split; [exact Hrm |]. unfold ldN. rewrite Hld.
  eapply cells_mono; [exact Mo3 | | exact Hcl].
  intros a x Hx. eapply join_rmem; [rewrite join_comm; exact J |]. eapply rmem_mono; [exact Mo3 | exact Hx].
Qed.

Lemma cons_sim : forall L db h tl, sime L db h -> sime L db tl -> sime L db (XCons h tl).
Proof.
  intros L db h tl IHh IHt Gs Rs c t code c' Hc. cbn [cexp] in Hc.
  destruct (cexp L db Gs Rs h c) as [[[th ch] c1]|] eqn:E1; [| discriminate].
  destruct (cexp L db Gs Rs tl c1) as [[[ttl ct] c2]|] eqn:E2; [| discriminate].
  destruct (elem ttl) as [te|] eqn:Ee; [| discriminate].
  destruct (join th te) as [te'|] eqn:J; [| discriminate].
  destruct (mk_cell te' c2) as [mk c3] eqn:Em. injection Hc as <- <- <-.
  eapply cons_gen; [exact (IHh _ _ _ _ _ _ E1) | exact (IHt _ _ _ _ _ _ E2) | exact Ee | exact J | exact Em |].
  intros G rho x l Ex El. cbn [geval]. rewrite Ex, El. reflexivity.
Qed.

(** ** Branches *)

(** A branch's value (type [tx], joined to [t0]) into the result's fresh
    locals [k = length (c_locals c6)], then pushed: [e]'s [mpost]. *)
Lemma branch_post : forall M F cE G rho e t0 tx tz c6 n hp s st s2 hp2 vx ws,
  jc tx tz = Some t0 -> ext (mk_cst (c_locals c6 ++ flat t0) (c_data c6) (c_insts c6)) cE ->
  (n <= length (c_locals c6))%nat ->
  map typeof (s_locals s2) = c_locals cE -> grown n hp s hp2 s2 ->
  geval G rho e = Some vx -> rflat (mem_bytes (s_mem s2)) hp2 tx ws vx ->
  wp M (exec F M) (coerce tx t0 (length (c_locals c6)) ++ set_vars (length (c_locals c6)) (nflat t0)) s2 (rev ws ++ [])
    (fun s3 st3 => st3 = [] /\ wp M (exec F M) (get_vars (length (c_locals c6)) (nflat t0)) s3 st
       (mpost G rho e t0 (c_locals cE) n hp s st)).
Proof.
  intros M F cE G rho e t0 tx tz c6 n hp s st s2 hp2 vx ws J He Ln Ht2 Gr2 Ev Rx.
  destruct (fresh_at (s_locals s2) c6 (flat t0) cE Ht2 He) as [Lk Tk].
  pose proof Gr2 as [_ [_ [A2 _]]].
  eapply branch_ok; [exact J | exact Rx | exact A2 | exact Lk | exact Tk |].
  intros ls3 ws3 T3 F3 R3.
  split; [cbn [s_locals with_locals]; rewrite T3; exact Ht2 |]. exists hp2. split.
  - eapply grown_trans; [| exact Gr2 | apply grown_locals; [exact A2 | exact F3]]. exact Ln.
  - exists vx, ws3. auto.
Qed.

(** Locals set after an operand: the invariant is kept at the operand's
    counter. *)
Lemma minv_setl : forall L db M cE Gs Rs G rho n hp s k v w,
  minv L db M cE Gs Rs G rho n hp s -> (n <= k)%nat -> nth_error (s_locals s) k = Some w -> typeof w = typeof v ->
  minv L db M cE Gs Rs G rho n hp (with_locals s (lset (s_locals s) k [v])).
Proof.
  intros L db M cE Gs Rs G rho n hp s k v w Hi Lk Ew Tw.
  assert (Hk : (k < length (s_locals s))%nat) by (apply nth_error_Some; congruence).
  eapply minv_after; [exact Hi | apply le_n | | apply grown_locals; [exact (minv_arena _ _ _ _ _ _ _ _ _ _ _ Hi) | apply frame_lset; [exact Lk | exact Hk]]].
  cbn [s_locals with_locals]. rewrite (typeof_lset _ _ _ w Ew Tw). exact (minv_types _ _ _ _ _ _ _ _ _ _ _ Hi).
Qed.

Lemma minv_raise : forall L db M cE Gs Rs G rho n n' hp s,
  minv L db M cE Gs Rs G rho n hp s -> (n <= n')%nat -> minv L db M cE Gs Rs G rho n' hp s.
Proof.
  intros. eapply minv_after; [exact H | exact H0 | exact (minv_types _ _ _ _ _ _ _ _ _ _ _ H) |].
  apply grown_refl, (minv_arena _ _ _ _ _ _ _ _ _ _ _ H).
Qed.

(** Binding a value just popped into fresh locals [k ..]: the invariant
    for the body, at counter [n'] (at least [k + nflat t]). *)
Lemma minv_bind_at : forall L db M cE Gs Rs G rho n n' hp s t k v ls',
  minv L db M cE Gs Rs G rho n hp s -> (n <= k)%nat -> (k + nflat t <= n')%nat ->
  map typeof ls' = map typeof (s_locals s) -> frame k (s_locals s) ls' ->
  gloc (mem_bytes (s_mem s)) hp ls' t k v ->
  minv L db M cE Gs ((t, k) :: Rs) G (v :: rho) n' hp (with_locals s ls').
Proof.
  intros. eapply minv_raise; [eapply minv_bind; eauto | exact H1].
Qed.

(** ** Sums *)

Lemma rflat_sum : forall m lim ta tb ws v, rflat m lim (YSum ta tb) ws v ->
  exists p, ws = [V32 p] /\ 0 <= p < 2 ^ 32 /\ sumb (rmem m lim ta) (rmem m lim tb) m lim (Z.to_N p) v.
Proof.
  intros m lim ta tb ws v H. destruct ws as [|[p|p] [|]]; destruct v; cbn [rflat] in H; try contradiction;
    destruct H as [Hp Hs]; exists p; auto.
Qed.

Lemma case_sim : forall L db a l r, sime L db a -> sime L db l -> sime L db r -> sime L db (XCase a l r).
Proof.
  intros L db a l r IHa IHl IHr Gs Rs c t code c' Hc. cbn [cexp] in Hc.
  destruct (cexp L db Gs Rs a c) as [[[ta ca] c1]|] eqn:E1; [| discriminate].
  destruct (IHa _ _ _ _ _ _ E1) as [X1 W1].
  destruct ta as [| | | | |xs|tl0 tr0|x|x|x|x|xs]; try discriminate.
  { (* a scrutinee of type [YBot] never has a value *)
    injection Hc as <- <- <-. split; [exact X1 |]. intros M F G rho s st hp cE He Hi.
    apply wp_app. eapply wp_mono; [| apply (W1 M F G rho s st hp cE He Hi)].
    intros s1 st1 [_ [hp1 [_ [v [ws [_ [-> Rv]]]]]]]. exfalso. exact (rflat_bot _ _ _ _ Rv). }
  destruct (fresh_vt I32 c1) as [kp c2] eqn:F2.
  destruct (fresh tl0 c2) as [kl c3] eqn:F3.
  destruct (fresh tr0 c3) as [kr c4] eqn:F4.
  destruct (cexp L db Gs ((tl0, kl) :: Rs) l c4) as [[[t1 cl] c5]|] eqn:El; [| discriminate].
  destruct (cexp L db Gs ((tr0, kr) :: Rs) r c5) as [[[t2 cr] c6]|] eqn:Er; [| discriminate].
  destruct (jc t1 t2) as [t0|] eqn:J; [| discriminate].
  destruct (fresh t0 c6) as [k c7] eqn:F7.
  injection Hc as <- <- <-.
  unfold fresh_vt in F2. injection F2 as <- E2.
  unfold fresh in F3. injection F3 as <- E3.
  unfold fresh in F4. injection F4 as <- E4.
  unfold fresh in F7. injection F7 as <- E7.
  assert (X2 : ext c1 c2) by (rewrite <- E2; apply ext_fresh).
  assert (X3 : ext c2 c3) by (rewrite <- E3; apply ext_fresh).
  assert (X4 : ext c3 c4) by (rewrite <- E4; apply ext_fresh).
  assert (X7 : ext c6 c7) by (rewrite <- E7; apply ext_fresh).
  destruct (IHl _ _ _ _ _ _ El) as [Xl Wl]. destruct (IHr _ _ _ _ _ _ Er) as [Xr Wr].
  assert (L2 : length (c_locals c2) = S (length (c_locals c1))) by (rewrite <- E2; cbn; rewrite length_app; cbn; lia).
  assert (L3 : length (c_locals c3) = (length (c_locals c2) + nflat tl0)%nat) by (rewrite <- E3; cbn; rewrite length_app; reflexivity).
  assert (L4 : length (c_locals c4) = (length (c_locals c3) + nflat tr0)%nat) by (rewrite <- E4; cbn; rewrite length_app; reflexivity).
  pose proof (ext_length _ _ X1) as L01. pose proof (ext_length _ _ Xl) as L45. pose proof (ext_length _ _ Xr) as L56.
  split; [eapply ext_trans; [exact X1 | eapply ext_trans; [exact X2 | eapply ext_trans; [exact X3 | eapply ext_trans; [exact X4 | eapply ext_trans; [exact Xl | eapply ext_trans; [exact Xr | exact X7]]]]]] |].
  intros M F G rho s st hp cE He Hi.
  assert (He6 : ext c6 cE) by (eapply ext_trans; eauto).
  assert (He5 : ext c5 cE) by (eapply ext_trans; eauto).
  assert (He4 : ext c4 cE) by (eapply ext_trans; eauto).
  assert (He3 : ext c3 cE) by (eapply ext_trans; eauto).
  assert (He2 : ext c2 cE) by (eapply ext_trans; eauto).
  assert (He1 : ext c1 cE) by (eapply ext_trans; eauto).
  apply wp_app. eapply wp_mono; [| apply (W1 M F G rho s st hp cE He1 Hi)].
  intros s1 st1 [Ht1 [hp1 [Gr1 [va [wsa [Eva [-> Ra]]]]]]].
  pose proof (minv_after _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hi L01 Ht1 Gr1) as Hi1.
  pose proof Gr1 as [_ [_ [A1 _]]]. pose proof A1 as [g1 [_ [Hm1 [H81 [H321 _]]]]].
  destruct (rflat_sum _ _ _ _ _ _ Ra) as [p [-> [Hp Hsb]]].
  destruct (fresh_vt_at (s_locals s1) c1 I32 cE Ht1 ltac:(rewrite E2; exact He2)) as [w0 [Ew0 Tw0]].
  assert (Hk0 : (length (c_locals c1) < length (s_locals s1))%nat) by (apply nth_error_Some; congruence).
  cbn [rev app]. apply wp_lset with (w := w0); [exact Ew0 | exact Tw0 |].
  set (s1' := with_locals s1 (lset (s_locals s1) (length (c_locals c1)) [V32 p])).
  assert (Hi1' : minv L db M cE Gs Rs G rho (length (c_locals c1)) hp1 s1')
    by (eapply minv_setl; [exact Hi1 | lia | exact Ew0 | exact Tw0]).
  assert (Ekp : nth_error (s_locals s1') (length (c_locals c1)) = Some (V32 (Z.of_N (Z.to_N p))))
    by (rewrite Z2N.id by lia; apply nth_error_lset1_same, Hk0).
  assert (Gl1 : grown (length (c_locals c1)) hp1 s1 hp1 s1')
    by (apply grown_locals; [exact A1 | apply frame_lset; [lia | exact Hk0]]).
  pose proof (minv_types _ _ _ _ _ _ _ _ _ _ _ Hi1') as Ht1'.
  destruct Hsb as [Hin Hv]. unfold inb, payload in Hin.
  apply wp_lget with (w := V32 (Z.of_N (Z.to_N p))); [exact Ekp |]. rewrite Z2N.id by lia.
  apply wp_load32; [exact Hp | change (s_mem s1') with (s_mem s1); lia |]. rewrite N.add_0_r.
  apply wp_if.
  change (s_mem s1') with (s_mem s1).
  destruct va as [|b0|n0|s0|l0|x|x|l0|l0|wv|n0 l0]; try contradiction; destruct Hv as [Htag Hx]; rewrite Htag.
  - (* GInl: the else branch, [l] *)
    change (wrap I32 0 =? 0) with true. cbv iota.
    apply wp_app. eapply load_at_wp; [exact Ekp | lia | exact Hx | exact Hm1 | exact H321 |].
    intros wsx Rx.
    destruct (fresh_at (s_locals s1') c2 (flat tl0) cE Ht1' ltac:(rewrite E3; exact He3)) as [Lk Tk].
    apply wp_app.
    apply (wp_bind M (exec F M) (nflat tl0) (length (c_locals c2)) wsx s1' []);
      [exact (rflat_length _ _ _ _ _ Rx) | exact Lk | unfold nflat; rewrite Tk; symmetry; exact (rflat_shape _ _ _ _ _ Rx) |].
    intros ls2 T2 O2 S2.
    assert (F2' : frame (length (c_locals c2)) (s_locals s1') ls2) by (intros i Hi'; apply O2; lia).
    assert (Hil : minv L db M cE Gs ((tl0, length (c_locals c2)) :: Rs) G (x :: rho) (length (c_locals c4)) hp1 (with_locals s1' ls2)).
    { eapply minv_bind_at; [exact Hi1' | lia | lia | exact T2 | exact F2' |]. unfold gloc. rewrite S2. exact Rx. }
    apply wp_app. eapply wp_mono; [| apply (Wl M F G (x :: rho) (with_locals s1' ls2) [] hp1 cE He5 Hil)].
    intros s3 st3 [Ht3 [hp3 [Gr3 [v3 [ws3 [Ev3 [-> R3]]]]]]].
    eapply branch_post; [exact J | rewrite E7; exact He | lia | exact Ht3 | | cbn [geval]; rewrite Eva; exact Ev3 | exact R3].
    eapply grown_trans; [exact L01 | exact Gr1 |].
    eapply grown_trans; [apply le_n | exact Gl1 |].
    eapply grown_trans; [| apply grown_locals; [exact A1 | eapply frame_mono; [| exact F2']; lia] | exact Gr3]. lia.
  - (* GInr: the then branch, [r] *)
    change (wrap I32 1 =? 0) with false. cbv iota.
    apply wp_app. eapply load_at_wp; [exact Ekp | lia | exact Hx | exact Hm1 | exact H321 |].
    intros wsx Rx.
    destruct (fresh_at (s_locals s1') c3 (flat tr0) cE Ht1' ltac:(rewrite E4; exact He4)) as [Lk Tk].
    apply wp_app.
    apply (wp_bind M (exec F M) (nflat tr0) (length (c_locals c3)) wsx s1' []);
      [exact (rflat_length _ _ _ _ _ Rx) | exact Lk | unfold nflat; rewrite Tk; symmetry; exact (rflat_shape _ _ _ _ _ Rx) |].
    intros ls2 T2 O2 S2.
    assert (F2' : frame (length (c_locals c3)) (s_locals s1') ls2) by (intros i Hi'; apply O2; lia).
    assert (Hir : minv L db M cE Gs ((tr0, length (c_locals c3)) :: Rs) G (x :: rho) (length (c_locals c5)) hp1 (with_locals s1' ls2)).
    { eapply minv_bind_at; [exact Hi1' | lia | lia | exact T2 | exact F2' |]. unfold gloc. rewrite S2. exact Rx. }
    apply wp_app. eapply wp_mono; [| apply (Wr M F G (x :: rho) (with_locals s1' ls2) [] hp1 cE He6 Hir)].
    intros s3 st3 [Ht3 [hp3 [Gr3 [v3 [ws3 [Ev3 [-> R3]]]]]]].
    eapply branch_post; [rewrite jc_comm; exact J | rewrite E7; exact He | lia | exact Ht3 | | cbn [geval]; rewrite Eva; exact Ev3 | exact R3].
    eapply grown_trans; [exact L01 | exact Gr1 |].
    eapply grown_trans; [apply le_n | exact Gl1 |].
    eapply grown_trans; [| apply grown_locals; [exact A1 | eapply frame_mono; [| exact F2']; lia] | exact Gr3]. lia.
Qed.

(** ** List matches *)

(** Binding two values (a head at [k1], a tail at [k2] just above it) for
    a body at counter [n']. *)
Lemma minv_bind2 : forall L db M cE Gs Rs G rho n n' hp s t1 k1 v1 t2 k2 v2 ls',
  minv L db M cE Gs Rs G rho n hp s -> (n <= k1)%nat -> (k1 + nflat t1 <= k2)%nat -> (k2 + nflat t2 <= n')%nat ->
  map typeof ls' = map typeof (s_locals s) -> frame k1 (s_locals s) ls' ->
  gloc (mem_bytes (s_mem s)) hp ls' t1 k1 v1 -> gloc (mem_bytes (s_mem s)) hp ls' t2 k2 v2 ->
  minv L db M cE Gs ((t1, k1) :: (t2, k2) :: Rs) G (v1 :: v2 :: rho) n' hp (with_locals s ls').
Proof.
  intros L db M cE Gs Rs G rho n n' hp s t1 k1 v1 t2 k2 v2 ls' [Hmo [Ht [A [Hd [HG [HR [BG BR]]]]]]] L1 L2 L3 T F G1 G2.
  split; [exact Hmo |]. split; [cbn; rewrite T; exact Ht |]. split; [exact A |]. split; [exact Hd |].
  cbn [s_mem s_locals s_globals with_locals].
  split; [eapply (menv_after _ _ _ _ _ _ k1); [exact HG | eapply mbound_mono; [| exact BG]; lia | exact F | apply mono_refl] |].
  split; [constructor; [exact G1 | constructor; [exact G2 | eapply (menv_after _ _ _ _ _ _ k1);
          [exact HR | eapply mbound_mono; [| exact BR]; lia | exact F | apply mono_refl]]] |].
  split; [eapply mbound_mono; [| exact BG]; lia |].
  constructor; [cbn; lia | constructor; [cbn; lia | eapply mbound_mono; [| exact BR]; lia]].
Qed.

Lemma rflat_list : forall m lim te ws v, rflat m lim (YL te) ws v ->
  exists p l, ws = [V32 p] /\ v = GL l /\ 0 <= p < 2 ^ 32 /\ cells (rmem m lim te) m lim (Z.to_N p) l.
Proof.
  intros m lim te ws v H. destruct ws as [|[p|p] [|]]; destruct v; cbn [rflat] in H; try contradiction.
  destruct H as [Hp Hc]. exists p, l. auto.
Qed.

Lemma rflat_vec : forall m lim te ws v, rflat m lim (YV te) ws v ->
  exists p n l, ws = [V32 p; V32 n] /\ v = GL l /\ 0 <= p < 2 ^ 32 /\ 0 <= n < 2 ^ 32 /\
    arr (rmem m lim te) (msize te) lim (Z.to_N p) n l.
Proof.
  intros m lim te ws v H. destruct ws as [|[p|p] [|[n|n] [|]]]; destruct v; cbn [rflat] in H; try contradiction.
  destruct H as [Hp [Hn Ha]]. exists p, n, l. auto.
Qed.

Lemma wp_add32 : forall M run k a b rest s st P, nth_error (s_locals s) k = Some (V32 a) ->
  0 <= a < 2 ^ 32 -> 0 <= b < 2 ^ 32 ->
  wp M run rest s (V32 (wrap I32 (a + b)) :: st) P ->
  wp M run (ILocalGet k :: IConst I32 b :: IBin I32 BAdd :: rest) s st P.
Proof.
  intros M run k a b rest s st P Ek Ha Hb H. apply wp_lget with (w := V32 a); [exact Ek |].
  apply wp_cons. cbn [step exec_basic mkval]. apply wp_cons. cbn [step exec_basic as_t eval_bin mkval].
  rewrite !(wrap_small I32 b) by (rewrite modulus32; lia). rewrite !(wrap_small I32 a) by (rewrite modulus32; lia). rewrite wrap32_wrap. exact H.
Qed.

Lemma wp_sub32 : forall M run k a b rest s st P, nth_error (s_locals s) k = Some (V32 a) ->
  0 <= a < 2 ^ 32 -> 0 <= b < 2 ^ 32 ->
  wp M run rest s (V32 (wrap I32 (a - b)) :: st) P ->
  wp M run (ILocalGet k :: IConst I32 b :: IBin I32 BSub :: rest) s st P.
Proof.
  intros M run k a b rest s st P Ek Ha Hb H. apply wp_lget with (w := V32 a); [exact Ek |].
  apply wp_cons. cbn [step exec_basic mkval]. apply wp_cons. cbn [step exec_basic as_t eval_bin mkval].
  rewrite !(wrap_small I32 b) by (rewrite modulus32; lia). rewrite !(wrap_small I32 a) by (rewrite modulus32; lia). rewrite wrap32_wrap. exact H.
Qed.

Lemma wp_eqz_local : forall M run k a rest s st P, nth_error (s_locals s) k = Some (V32 a) -> 0 <= a < 2 ^ 32 ->
  wp M run rest s (V32 (if a =? 0 then 1 else 0) :: st) P ->
  wp M run (ILocalGet k :: IEqz I32 :: rest) s st P.
Proof.
  intros M run k a rest s st P Ek Ha H. apply wp_lget with (w := V32 a); [exact Ek |].
  apply wp_cons. cbn [step exec_basic as_t bool_val]. rewrite (wrap_small I32 a) by (rewrite modulus32; lia). exact H.
Qed.

Lemma lslice_one : forall ls k w, nth_error ls k = Some w -> lslice ls k 1 = [w].
Proof. intros ls k w E. rewrite (lslice_S _ _ _ w E). reflexivity. Qed.

Lemma lslice_two : forall ls k w1 w2, nth_error ls k = Some w1 -> nth_error ls (S k) = Some w2 -> lslice ls k 2 = [w1; w2].
Proof. intros ls k w1 w2 E1 E2. rewrite (lslice_S _ _ _ w1 E1), (lslice_S _ _ _ w2 E2). reflexivity. Qed.

Lemma matchl_sim : forall L db el en ec, sime L db el -> sime L db en -> sime L db ec -> sime L db (XMatchL el en ec).
Proof.
  intros L db el en ec IHl IHn IHc Gs Rs c t code c' Hc. cbn [cexp] in Hc.
  destruct (cexp L db Gs Rs el c) as [[[tl cl] c1]|] eqn:E1; [| discriminate].
  destruct (IHl _ _ _ _ _ _ E1) as [X1 W1].
  destruct tl as [| | | | |xs|a1 a2|te|x|te|x|xs]; try discriminate.
  { (* a scrutinee of type [YBot] never has a value *)
    injection Hc as <- <- <-. split; [exact X1 |]. intros M F G rho s st hp cE He Hi.
    apply wp_app. eapply wp_mono; [| apply (W1 M F G rho s st hp cE He Hi)].
    intros s1 st1 [_ [hp1 [_ [v [ws [_ [-> Rv]]]]]]]. exfalso. exact (rflat_bot _ _ _ _ Rv). }
  - (* cells *)
    destruct (fresh_vt I32 c1) as [kp c2] eqn:F2.
    destruct (fresh te c2) as [kh c3] eqn:F3.
    destruct (fresh_vt I32 c3) as [kt c4] eqn:F4.
    destruct (cexp L db Gs Rs en c4) as [[[t1 cn] c5]|] eqn:En; [| discriminate].
    destruct (cexp L db Gs ((te, kh) :: (YL te, kt) :: Rs) ec c5) as [[[t2 ccd] c6]|] eqn:Ec; [| discriminate].
    destruct (jc t1 t2) as [t0|] eqn:J; [| discriminate].
    destruct (fresh t0 c6) as [k c7] eqn:F7.
    injection Hc as <- <- <-.
    unfold fresh_vt in F2, F4. unfold fresh in F3, F7.
    injection F2 as <- E2. injection F3 as <- E3. injection F4 as <- E4. injection F7 as <- E7.
    assert (X2 : ext c1 c2) by (rewrite <- E2; apply ext_fresh).
    assert (X3 : ext c2 c3) by (rewrite <- E3; apply ext_fresh).
    assert (X4 : ext c3 c4) by (rewrite <- E4; apply ext_fresh).
    assert (X7 : ext c6 c7) by (rewrite <- E7; apply ext_fresh).
    destruct (IHn _ _ _ _ _ _ En) as [Xn Wn]. destruct (IHc _ _ _ _ _ _ Ec) as [Xc Wc].
    assert (L2 : length (c_locals c2) = S (length (c_locals c1))) by (rewrite <- E2; cbn; rewrite length_app; cbn; lia).
    assert (L3 : length (c_locals c3) = (length (c_locals c2) + nflat te)%nat) by (rewrite <- E3; cbn; rewrite length_app; reflexivity).
    assert (L4 : length (c_locals c4) = S (length (c_locals c3))) by (rewrite <- E4; cbn; rewrite length_app; cbn; lia).
    pose proof (ext_length _ _ X1) as L01. pose proof (ext_length _ _ Xn) as L45. pose proof (ext_length _ _ Xc) as L56.
    split; [eapply ext_trans; [exact X1 | eapply ext_trans; [exact X2 | eapply ext_trans; [exact X3 | eapply ext_trans; [exact X4 | eapply ext_trans; [exact Xn | eapply ext_trans; [exact Xc | exact X7]]]]]] |].
    intros M F G rho s st hp cE He Hi.
    assert (He6 : ext c6 cE) by (eapply ext_trans; eauto).
    assert (He5 : ext c5 cE) by (eapply ext_trans; eauto).
    assert (He4 : ext c4 cE) by (eapply ext_trans; eauto).
    assert (He3 : ext c3 cE) by (eapply ext_trans; eauto).
    assert (He2 : ext c2 cE) by (eapply ext_trans; eauto).
    assert (He1 : ext c1 cE) by (eapply ext_trans; eauto).
    apply wp_app. eapply wp_mono; [| apply (W1 M F G rho s st hp cE He1 Hi)].
    intros s1 st1 [Ht1 [hp1 [Gr1 [va [wsa [Eva [-> Ra]]]]]]].
    pose proof (minv_after _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hi L01 Ht1 Gr1) as Hi1.
    pose proof Gr1 as [_ [_ [A1 _]]]. pose proof A1 as [g1 [_ [Hm1 [H81 [H321 _]]]]].
    destruct (rflat_list _ _ _ _ _ Ra) as [p [l0 [-> [-> [Hp Hcl]]]]].
    destruct (fresh_vt_at (s_locals s1) c1 I32 cE Ht1 ltac:(rewrite E2; exact He2)) as [w0 [Ew0 Tw0]].
    assert (Hk0 : (length (c_locals c1) < length (s_locals s1))%nat) by (apply nth_error_Some; congruence).
    cbn [rev app]. apply wp_lset with (w := w0); [exact Ew0 | exact Tw0 |].
    set (s1' := with_locals s1 (lset (s_locals s1) (length (c_locals c1)) [V32 p])).
    assert (Hi1' : minv L db M cE Gs Rs G rho (length (c_locals c1)) hp1 s1')
      by (eapply minv_setl; [exact Hi1 | lia | exact Ew0 | exact Tw0]).
    assert (Ekp : nth_error (s_locals s1') (length (c_locals c1)) = Some (V32 p)) by apply nth_error_lset1_same, Hk0.
    assert (Ekp' : nth_error (s_locals s1') (length (c_locals c1)) = Some (V32 (Z.of_N (Z.to_N p))))
      by (rewrite Z2N.id by lia; exact Ekp).
    assert (Gl1 : grown (length (c_locals c1)) hp1 s1 hp1 s1')
      by (apply grown_locals; [exact A1 | apply frame_lset; [lia | exact Hk0]]).
    pose proof (minv_types _ _ _ _ _ _ _ _ _ _ _ Hi1') as Ht1'.
    apply wp_eqz_local with (a := p); [exact Ekp | exact Hp |].
    apply wp_if. rewrite wrap32_b01.
    destruct (Z.eqb_spec p 0) as [Hp0 | Hp0]; destruct l0 as [|x r]; cbn [cells] in Hcl;
      [| destruct Hcl as [Hne _]; subst p; exfalso; apply Hne; reflexivity
       | exfalso; apply Hp0; apply (f_equal Z.of_N) in Hcl; rewrite Z2N.id in Hcl by lia; exact Hcl |];
      cbn [Z.eqb Pos.eqb].
    + (* [] *)
      apply wp_app. eapply wp_mono; [| apply (Wn M F G rho s1' [] hp1 cE He5 (minv_raise _ _ _ _ _ _ _ _ _ (length (c_locals c4)) _ _ Hi1' ltac:(lia)))].
      intros s3 st3 [Ht3 [hp3 [Gr3 [v3 [ws3 [Ev3 [-> R3]]]]]]].
      eapply branch_post; [exact J | rewrite E7; exact He | lia | exact Ht3 | | cbn [geval]; rewrite Eva; exact Ev3 | exact R3].
      eapply grown_trans; [exact L01 | exact Gr1 |]. eapply grown_trans; [| exact Gl1 | exact Gr3]. lia.
    + (* x :: r *)
      destruct Hcl as [_ [Hin [Hx Hr]]]. unfold inb, payload in Hin.
      apply wp_app. eapply load_at_wp; [exact Ekp' | lia | exact Hx | exact Hm1 | exact H321 |].
      intros wsx Rx.
      destruct (fresh_at (s_locals s1') c2 (flat te) cE Ht1' ltac:(rewrite E3; exact He3)) as [Lk Tk].
      apply wp_app.
      apply (wp_bind M (exec F M) (nflat te) (length (c_locals c2)) wsx s1' []);
        [exact (rflat_length _ _ _ _ _ Rx) | exact Lk | unfold nflat; rewrite Tk; symmetry; exact (rflat_shape _ _ _ _ _ Rx) |].
      intros ls2 T2 O2 S2. cbn [app].
      assert (Ekp2 : nth_error ls2 (length (c_locals c1)) = Some (V32 p)) by (rewrite O2 by lia; exact Ekp).
      apply wp_lget with (w := V32 p); [exact Ekp2 |].
      apply wp_load32; [exact Hp | change (s_mem (with_locals s1' ls2)) with (s_mem s1); lia |].
      rewrite N.add_0_r. change (s_mem (with_locals s1' ls2)) with (s_mem s1).
      set (q := ld (mem_bytes (s_mem s1)) (Z.to_N p) 4).
      destruct (fresh_vt_at ls2 c3 I32 cE ltac:(rewrite T2; exact Ht1') ltac:(rewrite E4; exact He4)) as [w1 [Ew1 Tw1]].
      assert (Hk3 : (length (c_locals c3) < length ls2)%nat) by (apply nth_error_Some; congruence).
      apply wp_lset with (w := w1); [exact Ew1 | exact Tw1 |].
      set (ls3 := lset ls2 (length (c_locals c3)) [V32 q]).
      assert (Hic : minv L db M cE Gs ((te, length (c_locals c2)) :: (YL te, length (c_locals c3)) :: Rs) G
                      (x :: GL r :: rho) (length (c_locals c5)) hp1 (with_locals s1' ls3)).
      { eapply minv_bind2 with (n := length (c_locals c1)); [exact Hi1' | lia | lia | cbn [nflat flat length]; lia | | | |].
        - unfold ls3. rewrite (typeof_lset _ _ _ w1 Ew1) by (rewrite Tw1; reflexivity). exact T2.
        - intros i Hi'. unfold ls3. rewrite nth_error_lset1_other by (exact Hk3 || lia). apply O2. lia.
        - unfold gloc. rewrite (lslice_frame (length (c_locals c3)) ls2 ls3); [rewrite S2; exact Rx | apply frame_lset; [lia | exact Hk3] | lia].
        - unfold gloc. cbn [nflat flat length]. rewrite (lslice_one _ _ (V32 q)) by (apply nth_error_lset1_same, Hk3).
          cbn [rflat]. split; [apply ld4_range | exact Hr]. }
      apply wp_app. eapply wp_mono; [| apply (Wc M F G (x :: GL r :: rho) (with_locals s1' ls3) [] hp1 cE He6 Hic)].
      intros s3 st3 [Ht3 [hp3 [Gr3 [v3 [ws3 [Ev3 [-> R3]]]]]]].
      eapply branch_post; [rewrite jc_comm; exact J | rewrite E7; exact He | lia | exact Ht3 | | cbn [geval]; rewrite Eva; exact Ev3 | exact R3].
      eapply grown_trans; [exact L01 | exact Gr1 |]. eapply grown_trans; [apply le_n | exact Gl1 |].
      eapply grown_trans; [| apply grown_locals; [exact A1 |] | exact Gr3]; [lia |].
      intros i Hi'. unfold ls3. rewrite nth_error_lset1_other by (exact Hk3 || lia). apply O2. lia.
  - (* an array *)
    destruct (fresh_vt I32 c1) as [kp c2] eqn:F2.
    destruct (fresh_vt I32 c2) as [kn c3] eqn:F3.
    destruct (fresh te c3) as [kh c4] eqn:F4.
    destruct (fresh (YV te) c4) as [kt c5] eqn:F5.
    destruct (cexp L db Gs Rs en c5) as [[[t1 cn] c6]|] eqn:En; [| discriminate].
    destruct (cexp L db Gs ((te, kh) :: (YV te, kt) :: Rs) ec c6) as [[[t2 ccd] c7]|] eqn:Ec; [| discriminate].
    destruct (jc t1 t2) as [t0|] eqn:J; [| discriminate].
    destruct (fresh t0 c7) as [k c8] eqn:F8.
    injection Hc as <- <- <-.
    unfold fresh_vt in F2, F3. unfold fresh in F4, F5, F8.
    injection F2 as <- E2. injection F3 as <- E3. injection F4 as <- E4. injection F5 as <- E5. injection F8 as <- E8.
    assert (X2 : ext c1 c2) by (rewrite <- E2; apply ext_fresh).
    assert (X3 : ext c2 c3) by (rewrite <- E3; apply ext_fresh).
    assert (X4 : ext c3 c4) by (rewrite <- E4; apply ext_fresh).
    assert (X5 : ext c4 c5) by (rewrite <- E5; apply ext_fresh).
    assert (X8 : ext c7 c8) by (rewrite <- E8; apply ext_fresh).
    destruct (IHn _ _ _ _ _ _ En) as [Xn Wn]. destruct (IHc _ _ _ _ _ _ Ec) as [Xc Wc].
    assert (L2 : length (c_locals c2) = S (length (c_locals c1))) by (rewrite <- E2; cbn; rewrite length_app; cbn; lia).
    assert (L3 : length (c_locals c3) = S (length (c_locals c2))) by (rewrite <- E3; cbn; rewrite length_app; cbn; lia).
    assert (L4 : length (c_locals c4) = (length (c_locals c3) + nflat te)%nat) by (rewrite <- E4; cbn; rewrite length_app; reflexivity).
    assert (L5 : length (c_locals c5) = (length (c_locals c4) + 2)%nat) by (rewrite <- E5; cbn; rewrite length_app; reflexivity).
    pose proof (ext_length _ _ X1) as L01. pose proof (ext_length _ _ Xn) as L56. pose proof (ext_length _ _ Xc) as L67.
    split; [eapply ext_trans; [exact X1 | eapply ext_trans; [exact X2 | eapply ext_trans; [exact X3 | eapply ext_trans; [exact X4 | eapply ext_trans; [exact X5 | eapply ext_trans; [exact Xn | eapply ext_trans; [exact Xc | exact X8]]]]]]] |].
    intros M F G rho s st hp cE He Hi.
    assert (He7 : ext c7 cE) by (eapply ext_trans; eauto).
    assert (He6 : ext c6 cE) by (eapply ext_trans; eauto).
    assert (He5 : ext c5 cE) by (eapply ext_trans; eauto).
    assert (He4 : ext c4 cE) by (eapply ext_trans; eauto).
    assert (He3 : ext c3 cE) by (eapply ext_trans; eauto).
    assert (He2 : ext c2 cE) by (eapply ext_trans; eauto).
    assert (He1 : ext c1 cE) by (eapply ext_trans; eauto).
    apply wp_app. eapply wp_mono; [| apply (W1 M F G rho s st hp cE He1 Hi)].
    intros s1 st1 [Ht1 [hp1 [Gr1 [va [wsa [Eva [-> Ra]]]]]]].
    pose proof (minv_after _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hi L01 Ht1 Gr1) as Hi1.
    pose proof Gr1 as [_ [_ [A1 _]]]. pose proof A1 as [g1 [_ [Hm1 [H81 [H321 _]]]]].
    destruct (rflat_vec _ _ _ _ _ Ra) as [p [cnt [l0 [-> [-> [Hp [Hcnt Har]]]]]]].
    destruct Har as [[Ecnt _] [Hin Hel]]. unfold inb in Hin.
    (* pop the count into [kn], then the pointer into [kp] *)
    destruct (fresh_vt_at (s_locals s1) c2 I32 cE Ht1 ltac:(rewrite E3; exact He3)) as [w0 [Ew0 Tw0]].
    assert (Hk0 : (length (c_locals c2) < length (s_locals s1))%nat) by (apply nth_error_Some; congruence).
    cbn [rev app]. apply wp_lset with (w := w0); [exact Ew0 | exact Tw0 |].
    set (sa := with_locals s1 (lset (s_locals s1) (length (c_locals c2)) [V32 cnt])).
    assert (Hia : minv L db M cE Gs Rs G rho (length (c_locals c1)) hp1 sa)
      by (eapply minv_setl; [exact Hi1 | lia | exact Ew0 | exact Tw0]).
    destruct (fresh_vt_at (s_locals sa) c1 I32 cE (minv_types _ _ _ _ _ _ _ _ _ _ _ Hia) ltac:(rewrite E2; exact He2)) as [w1 [Ew1 Tw1]].
    assert (Hk1 : (length (c_locals c1) < length (s_locals sa))%nat) by (apply nth_error_Some; congruence).
    apply wp_lset with (w := w1); [exact Ew1 | exact Tw1 |].
    set (s1' := with_locals sa (lset (s_locals sa) (length (c_locals c1)) [V32 p])).
    assert (Hi1' : minv L db M cE Gs Rs G rho (length (c_locals c1)) hp1 s1')
      by (eapply minv_setl; [exact Hia | lia | exact Ew1 | exact Tw1]).
    assert (Ekp : nth_error (s_locals s1') (length (c_locals c1)) = Some (V32 p)) by apply nth_error_lset1_same, Hk1.
    assert (Ekp' : nth_error (s_locals s1') (length (c_locals c1)) = Some (V32 (Z.of_N (Z.to_N p))))
      by (rewrite Z2N.id by lia; exact Ekp).
    assert (Ekn : nth_error (s_locals s1') (length (c_locals c2)) = Some (V32 cnt)).
    { unfold s1'. cbn [s_locals with_locals]. rewrite nth_error_lset1_other by (exact Hk1 || lia).
      unfold sa. cbn [s_locals with_locals]. apply nth_error_lset1_same, Hk0. }
    assert (Gl1 : grown (length (c_locals c1)) hp1 s1 hp1 s1').
    { change s1' with (with_locals s1 (s_locals s1')). apply grown_locals; [exact A1 |]. intros i Hi'. unfold s1', sa. cbn [s_locals with_locals].
      rewrite nth_error_lset1_other by (exact Hk1 || lia). apply nth_error_lset1_other; [exact Hk0 | lia]. }
    pose proof (minv_types _ _ _ _ _ _ _ _ _ _ _ Hi1') as Ht1'.
    apply wp_eqz_local with (a := cnt); [exact Ekn | exact Hcnt |].
    apply wp_if. rewrite wrap32_b01.
    destruct l0 as [|x r]; cbn [length] in Ecnt; subst cnt; cbn [elems] in Hel.
    + (* [] *)
      cbn [Z.eqb Pos.eqb Z.of_nat].
      apply wp_app. eapply wp_mono; [| apply (Wn M F G rho s1' [] hp1 cE He6 (minv_raise _ _ _ _ _ _ _ _ _ (length (c_locals c5)) _ _ Hi1' ltac:(lia)))].
      intros s3 st3 [Ht3 [hp3 [Gr3 [v3 [ws3 [Ev3 [-> R3]]]]]]].
      eapply branch_post; [exact J | rewrite E8; exact He | lia | exact Ht3 | | cbn [geval]; rewrite Eva; exact Ev3 | exact R3].
      eapply grown_trans; [exact L01 | exact Gr1 |]. eapply grown_trans; [| exact Gl1 | exact Gr3]. lia.
    + (* x :: r *)
      replace (Z.of_nat (S (length r)) =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
      cbn [Z.eqb Pos.eqb].
      destruct Hel as [Hx Hr].
      set (sz := msize te) in *.
      assert (Hsz : (sz <= sz * N.of_nat (length (x :: r)))%N) by (cbn [length]; nia).
      apply wp_app. eapply load_at_wp with (off := 0%N); [exact Ekp' | lia | rewrite N.add_0_r; exact Hx | exact Hm1 | exact H321 |].
      intros wsx Rx.
      destruct (fresh_at (s_locals s1') c3 (flat te) cE Ht1' ltac:(rewrite E4; exact He4)) as [Lk Tk].
      apply wp_app.
      apply (wp_bind M (exec F M) (nflat te) (length (c_locals c3)) wsx s1' []);
        [exact (rflat_length _ _ _ _ _ Rx) | exact Lk | unfold nflat; rewrite Tk; symmetry; exact (rflat_shape _ _ _ _ _ Rx) |].
      intros ls2 T2 O2 S2. cbn [app].
      assert (Ekp2 : nth_error ls2 (length (c_locals c1)) = Some (V32 p)) by (rewrite O2 by lia; exact Ekp).
      assert (Ekn2 : nth_error ls2 (length (c_locals c2)) = Some (V32 (Z.of_nat (S (length r))))) by (rewrite O2 by lia; exact Ekn).
      destruct (fresh_at ls2 c4 (flat (YV te)) cE ltac:(rewrite T2; exact Ht1') ltac:(rewrite <- E5 in He5; exact He5)) as [Lk5 Tk5].
      cbn [flat length] in Lk5, Tk5.
      destruct (nth_error ls2 (length (c_locals c4))) as [wa|] eqn:Ewa; [| apply nth_error_None in Ewa; lia].
      destruct (nth_error ls2 (S (length (c_locals c4)))) as [wb|] eqn:Ewb; [| apply nth_error_None in Ewb; lia].
      rewrite (lslice_two _ _ wa wb Ewa Ewb) in Tk5. cbn [map] in Tk5. injection Tk5 as Twa Twb.
      assert (Hl4 : (S (length (c_locals c4)) < length ls2)%nat) by (apply nth_error_Some; congruence).
      apply wp_add32 with (a := p); [exact Ekp2 | exact Hp | lia |].
      apply wp_lset with (w := wa); [exact Ewa | exact Twa |].
      set (q := wrap I32 (p + Z.of_N sz)).
      assert (Eq : q = p + Z.of_N sz) by (apply wrap_small; rewrite modulus32; cbn [length] in Hin; lia).
      apply wp_sub32 with (a := Z.of_nat (S (length r)));
        [cbn [s_locals with_locals]; rewrite nth_error_lset1_other by lia; exact Ekn2 | lia | lia |].
      apply wp_lset with (w := wb); [cbn [s_locals with_locals]; rewrite nth_error_lset1_other by lia; exact Ewb | exact Twb |].
      set (n1 := wrap I32 (Z.of_nat (S (length r)) - 1)).
      assert (En1 : n1 = Z.of_nat (length r)) by (unfold n1; rewrite wrap_small by (rewrite modulus32; lia); lia).
      set (ls3 := lset (lset ls2 (length (c_locals c4)) [V32 q]) (S (length (c_locals c4))) [V32 n1]).
      assert (O3 : forall i, (i < length (c_locals c4))%nat -> nth_error ls3 i = nth_error ls2 i).
      { intros i Hi'. unfold ls3. rewrite nth_error_lset1_other by (rewrite ?lset1_length; lia).
        apply nth_error_lset1_other; lia. }
      assert (Hic : minv L db M cE Gs ((te, length (c_locals c3)) :: (YV te, length (c_locals c4)) :: Rs) G
                      (x :: GL r :: rho) (length (c_locals c6)) hp1 (with_locals s1' ls3)).
      { eapply minv_bind2 with (n := length (c_locals c1)); [exact Hi1' | lia | lia | cbn [nflat flat length]; lia | | | |].
        - unfold ls3. rewrite (typeof_lset _ _ _ wb) by (rewrite ?nth_error_lset1_other by lia; first [exact Ewb | exact Twb]).
          rewrite (typeof_lset _ _ _ wa Ewa) by exact Twa. exact T2.
        - intros i Hi'. rewrite O3 by lia. apply O2. lia.
        - unfold gloc. rewrite (lslice_ext ls3 ls2); [rewrite S2; exact Rx |]. intros i Hi'. apply O3. lia.
        - unfold gloc. cbn [nflat flat length].
          rewrite (lslice_two _ _ (V32 q) (V32 n1)).
          + cbn [rflat]. rewrite Eq, En1. split; [lia |]. split; [lia |].
            replace (Z.to_N (p + Z.of_N sz)) with (Z.to_N p + sz)%N by lia.
            split; [split; [reflexivity | lia] |]. split; [unfold inb; cbn [length] in Hin; lia | exact Hr].
          + unfold ls3. rewrite nth_error_lset1_other by (rewrite ?lset1_length; lia). apply nth_error_lset1_same. lia.
          + unfold ls3. apply nth_error_lset1_same. rewrite lset1_length; lia. }
      apply wp_app. eapply wp_mono; [| apply (Wc M F G (x :: GL r :: rho) (with_locals s1' ls3) [] hp1 cE He7 Hic)].
      intros s3 st3 [Ht3 [hp3 [Gr3 [v3 [ws3 [Ev3 [-> R3]]]]]]].
      eapply branch_post; [rewrite jc_comm; exact J | rewrite E8; exact He | lia | exact Ht3 | | cbn [geval]; rewrite Eva; exact Ev3 | exact R3].
      eapply grown_trans; [exact L01 | exact Gr1 |]. eapply grown_trans; [apply le_n | exact Gl1 |].
      eapply grown_trans; [| apply grown_locals; [exact A1 |] | exact Gr3]; [lia |].
      intros i Hi'. rewrite O3 by lia. apply O2. lia.
Qed.

(** ** Records *)

Lemma fresh_many_ext : forall ts c ks c1, fresh_many ts c = (ks, c1) ->
  ext c c1 /\ length ks = length ts /\
  Forall (fun e => (length (c_locals c) <= snd e /\ snd e + nflat (fst e) <= length (c_locals c1))%nat) (combine ts ks).
Proof.
  induction ts as [|t ts IH]; intros c ks c1 H; cbn in H.
  - injection H as <- <-. split; [apply ext_refl |]. split; [reflexivity | constructor].
  - destruct (fresh_many ts (mk_cst (c_locals c ++ flat t) (c_data c) (c_insts c))) as [ks' c2] eqn:E.
    injection H as <- <-.
    destruct (IH _ _ _ E) as [X [Lk Fa]].
    pose proof (ext_length _ _ X) as Lx. cbn [c_locals] in Lx. rewrite length_app in Lx.
    split; [eapply ext_trans; [apply ext_fresh | exact X] |]. split; [cbn; f_equal; exact Lk |].
    cbn [combine]. constructor.
    + cbn [fst snd]. unfold nflat. lia.
    + eapply Forall_impl; [| exact Fa]. intros [t' k'] [H1 H2]. cbn [c_locals fst snd] in *. rewrite length_app in H1. lia.
Qed.

(** An environment whose locals are all from [n] on survives changes below
    [n]. *)
Lemma menv_above : forall m lim ls ls' Es vs n, menv m lim ls Es vs -> Forall (fun e => (n <= snd e)%nat) Es ->
  (forall i, (n <= i)%nat -> nth_error ls' i = nth_error ls i) -> menv m lim ls' Es vs.
Proof.
  intros m lim ls ls' Es vs n H. induction H as [|e v Es vs He Hr IH]; intros B F; constructor.
  - inversion B; subst. unfold gloc in *. rewrite (lslice_ext ls' ls); [exact He |]. intros i _. apply F. lia.
  - apply IH; [inversion B; auto | exact F].
Qed.

(** [set_all ts ks]: the values on the stack into the fresh locals [ks]. *)
Lemma set_all_ok : forall M run ts c ks c1 cE s wss vs st m hp (P : state -> list val -> Prop),
  fresh_many ts c = (ks, c1) -> ext c1 cE -> map typeof (s_locals s) = c_locals cE ->
  rflats m hp ts wss vs ->
  (forall ls', map typeof ls' = map typeof (s_locals s) ->
     (forall i, (i < length (c_locals c) \/ length (c_locals c1) <= i)%nat -> nth_error ls' i = nth_error (s_locals s) i) ->
     menv m hp ls' (combine ts ks) vs -> P (with_locals s ls') st) ->
  wp M run (set_all ts ks) s (rev wss ++ st) P.
Proof.
  intros M run ts. induction ts as [|t ts IH]; intros c ks c1 cE s wss vs st m hp P Hf He Ht Hr HP.
  - cbn in Hf. injection Hf as <- <-. destruct vs; cbn [rflats] in Hr; [| contradiction]. subst wss.
    destruct s as [ls g mm]. apply wp_nil. exact (HP ls eq_refl (fun _ _ => eq_refl) (Forall2_nil _)).
  - cbn in Hf. destruct (fresh_many ts (mk_cst (c_locals c ++ flat t) (c_data c) (c_insts c))) as [ks' c2] eqn:E.
    injection Hf as <- <-.
    destruct vs as [|v vs]; cbn [rflats] in Hr; [contradiction |]. destruct Hr as [Rv Rvs].
    destruct (fresh_many_ext _ _ _ _ E) as [X2 [_ Fb]].
    pose proof (ext_length _ _ X2) as Lx. cbn [c_locals] in Lx. rewrite length_app in Lx.
    rewrite <- (firstn_skipn (length (flat t)) wss), rev_app_distr, <- app_assoc.
    cbn [set_all]. apply wp_app.
    eapply (IH _ _ _ cE s _ vs _ m hp); [exact E | exact He | exact Ht | exact Rvs |].
    intros ls' T' O' Me'.
    destruct (fresh_at ls' c (flat t) cE ltac:(rewrite T'; exact Ht) (ext_trans _ _ _ X2 He)) as [Lk Tk].
    apply (wp_bind M run (nflat t) (length (c_locals c)) _ (with_locals s ls') st);
      [exact (rflat_length _ _ _ _ _ Rv) | exact Lk | cbn [s_locals with_locals]; unfold nflat; rewrite Tk; symmetry; exact (rflat_shape _ _ _ _ _ Rv) |].
    intros ls'' T'' O'' S''. cbn [s_locals with_locals] in T'', O''.
    change (with_locals (with_locals s ls') ls'') with (with_locals s ls'').
    apply HP.
    + rewrite T''. exact T'.
    + intros i Hi. rewrite O'' by (unfold nflat; lia). apply O'. cbn [c_locals]. rewrite length_app. lia.
    + constructor.
      * unfold gloc. cbn [fst snd]. rewrite S''. exact Rv.
      * eapply menv_above; [exact Me' | | intros i Hi; apply O''; right; exact Hi].
        eapply Forall_impl; [| exact Fb]. intros e [H1 _]. cbn [c_locals] in H1. rewrite length_app in H1. unfold nflat. lia.
Qed.

Lemma Forall2_cons_inv : forall {A B} (R : A -> B -> Prop) a b l l', Forall2 R (a :: l) (b :: l') -> R a b /\ Forall2 R l l'.
Proof. intros. inversion H; auto. Qed.

Lemma menv_mem : forall m m' lim ls Es vs, menv m lim ls Es vs -> mono m m' lim lim -> menv m' lim ls Es vs.
Proof. intros m m' lim ls Es vs H Hm. eapply Forall2_impl; [| exact H]. intros e v He. eapply rflat_mono; eauto. Qed.

(** [store_fields]: each field from its locals into its place in the
    block at [p] (above the old top [hp]); the fields then hold the
    values. *)
Lemma store_fields_ok : forall M run kp ts ks vs off s st p hp lim (Q : state -> list val -> Prop),
  nth_error (s_locals s) kp = Some (V32 (Z.of_N p)) -> length ks = length ts ->
  menv (mem_bytes (s_mem s)) hp (s_locals s) (combine ts ks) vs ->
  (hp <= p + off)%N -> (p + fend ts off <= lim)%N -> (lim <= mem_size (s_mem s))%N -> (lim < 2 ^ 32)%N ->
  (forall m', mem_pages m' = mem_pages (s_mem s) ->
     (forall x, (x < p + off)%N -> mem_bytes m' x = mem_bytes (s_mem s) x) ->
     flds (rmem (mem_bytes m') lim) ts p off vs -> Q (with_mem s m') st) ->
  wp M run (store_fields kp off ts ks) s st Q.
Proof.
  intros M run kp ts. induction ts as [|t ts IH]; intros ks vs off s st p hp lim Q Hkp Lks Hm Hh Hl Hms H32 HQ.
  - destruct vs; [| inversion Hm]. cbn [store_fields]. destruct s as [ls g m]. apply wp_nil.
    exact (HQ m eq_refl (fun _ _ => eq_refl) I).
  - destruct ks as [|k ks]; [discriminate |]. injection Lks as Lks.
    destruct vs as [|v vs]; [inversion Hm |]. cbn [combine] in Hm. apply Forall2_cons_inv in Hm as [He Hr].
    unfold gloc in He. cbn [fst snd] in He.
    cbn [store_fields]. apply wp_app.
    set (off' := up (galign t) off).
    pose proof (up_ge (galign t) off (galign_pos t)) as Hup.
    change (fend (t :: ts) off) with (fend ts (off' + msize t)) in Hl.
    pose proof (fend_ge ts (off' + msize t)) as Hfe.
    eapply store_at_cont with (p := p) (lim := lim) (hp := hp) (v := v); [exact Hkp | reflexivity | exact He | lia | exact Hms | exact H32 |].
    intros m1 Hp1 Ho1 Hrd1.
    apply (IH ks vs (off' + msize t)%N (with_mem s m1) st p hp lim).
    + exact Hkp.
    + exact Lks.
    + eapply menv_mem; [exact Hr |]. split; [| lia]. intros x Hx. apply Ho1. lia.
    + lia.
    + exact Hl.
    + unfold mem_size in *. cbn [s_mem with_mem]. rewrite Hp1. exact Hms.
    + exact H32.
    + intros m' Hp' Ho' Hf'. cbn [s_mem with_mem] in Hp', Ho'.
      change (with_mem (with_mem s m1) m') with (with_mem s m').
      apply HQ.
      * rewrite Hp', Hp1. reflexivity.
      * intros x Hx. rewrite Ho' by lia. apply Ho1. lia.
      * cbn [flds]. split; [| exact Hf'].
        eapply rmem_bytes with (hp := hp); [exact He | | | exact H32 | |].
        -- intros x Hx. rewrite Ho' by lia. apply Ho1. lia.
        -- lia.
        -- lia.
        -- rewrite (read_bytes_ext _ (mem_bytes m1)); [exact Hrd1 |]. intros i Hi. apply Ho'. lia.
Qed.

(** [mk_record ts]: the fields on the stack, boxed in a new record at the
    arena's old top. *)
Lemma mk_record_ok : forall ts c mk c', mk_record ts c = (mk, c') ->
  ext c c' /\
  forall M F s st hp cE wss vs, ext c' cE -> nth_error (wm_funcs M) 0 = Some alloc ->
    map typeof (s_locals s) = c_locals cE -> arena (s_globals s) (s_mem s) hp ->
    rflats (mem_bytes (s_mem s)) hp ts wss vs ->
    wp M (exec F M) mk s (rev wss ++ st) (fun s' st' => map typeof (s_locals s') = c_locals cE /\
      exists hp', grown (length (c_locals c)) hp s hp' s' /\
      exists ws, st' = rev ws ++ st /\ rflat (mem_bytes (s_mem s')) hp' (YT ts) ws (GT vs)).
Proof.
  intros ts c mk c' H. unfold mk_record in H. destruct (fresh_many ts c) as [ks c1] eqn:Ef.
  unfold fresh_vt in H. injection H as <- <-.
  destruct (fresh_many_ext _ _ _ _ Ef) as [X1 [Lks Fb]].
  assert (X2 : ext c1 (mk_cst (c_locals c1 ++ [I32]) (c_data c1) (c_insts c1))) by apply ext_fresh.
  split; [exact (ext_trans _ _ _ X1 X2) |].
  intros M F s st hp cE wss vs He Hf Ht A Hr.
  pose proof (ext_length _ _ X1) as L01.
  apply wp_app. apply (set_all_ok M (exec F M) ts c ks c1 cE s wss vs st (mem_bytes (s_mem s)) hp);
    [exact Ef | exact (ext_trans _ _ _ X2 He) | exact Ht | exact Hr |].
  intros ls1 T1 O1 Me1.
  destruct (fresh_vt_at ls1 c1 I32 cE ltac:(rewrite T1; exact Ht) He) as [w [Ew Tw]].
  assert (Hk1 : (length (c_locals c1) < length ls1)%nat) by (apply nth_error_Some; congruence).
  apply wp_app. eapply alloc_into_wp; [exact Hf | exact A | exact Ew | exact Tw |].
  intros s2 Hl2 A2 T2 Sb2.
  pose proof A as [g0 [_ [_ [H8 [H32 _]]]]]. pose proof A2 as [g2 [_ [Hm2 [_ [H322 _]]]]].
  assert (Hfe : (fend ts 0 <= msize (YT ts))%N) by (change (msize (YT ts)) with (up 8 (fend ts 0)); apply up_ge; lia).
  apply wp_app. eapply store_fields_ok with (p := hp) (hp := hp) (lim := (hp + msize (YT ts))%N).
  - rewrite Hl2. apply nth_error_lset1_same; exact Hk1.
  - exact Lks.
  - rewrite Hl2. eapply menv_after with (n := length (c_locals c1)); [exact Me1 | | apply frame_lset; [lia | exact Hk1] | split; [exact Sb2 | lia]].
    eapply Forall_impl; [| exact Fb]. intros e [_ H2]. exact H2.
  - lia.
  - lia.
  - exact Hm2.
  - exact H322.
  - intros m' Hp' Ho' Hfl.
    apply wp_lget with (w := V32 (Z.of_N hp)); [cbn [s_locals with_mem]; rewrite Hl2; apply nth_error_lset1_same; exact Hk1 |].
    apply wp_nil. cbn [s_locals s_globals s_mem with_mem].
    split; [rewrite Hl2, (typeof_lset ls1 _ _ w Ew) by (rewrite Tw; reflexivity); rewrite T1; exact Ht |].
    exists (hp + msize (YT ts))%N. split.
    + split; [| split; [| split]].
      * intros i Hi. cbn [s_locals with_mem]. rewrite Hl2, nth_error_lset1_other by (exact Hk1 || lia). apply O1. lia.
      * cbn [s_globals with_mem]. rewrite T2. reflexivity.
      * eapply arena_pages; [exact A2 | exact Hp'].
      * split; [intros x Hx; cbn [s_mem with_mem]; rewrite Ho' by lia; apply Sb2, Hx | lia].
    + exists [V32 (Z.of_N hp)]. split; [reflexivity |]. cbn [rflat]. rewrite N2Z.id. split; [lia | exact Hfl].
Qed.

Lemma rec_gen : forall L db Gs Rs es e c ts codes c1 mk c2,
  Forall (fun e => forall c t code c', cexp L db Gs Rs e c = Some (t, code, c') -> sim L db Gs Rs e c t code c') es ->
  cexps L db Gs Rs es c = Some (ts, codes, c1) -> mk_record ts c1 = (mk, c2) ->
  (forall G rho vs, gevals G rho es = Some vs -> geval G rho e = Some (GT vs)) ->
  sim L db Gs Rs e c (YT ts) (codes ++ mk) c2.
Proof.
  intros L db Gs Rs es e c ts codes c1 mk c2 Hall E1 Em Hg.
  destruct (cexps_sim _ _ _ _ _ _ _ _ _ Hall E1) as [X1 W1].
  destruct (mk_record_ok ts c1 mk c2 Em) as [X2 W2].
  split; [eapply ext_trans; eauto |]. intros M F G rho s st hp cE He Hi.
  apply wp_app. eapply wp_mono; [| apply (W1 M F G rho s st hp cE (ext_trans _ _ _ X2 He) Hi)].
  intros s1 st1 [Ht1 [hp1 [Gr1 [vs [wss [Evs [-> Rs1]]]]]]].
  eapply wp_mono; [| apply (W2 M F s1 st hp1 cE wss vs He (mod_ok_alloc _ _ _ (minv_mod _ _ _ _ _ _ _ _ _ _ _ Hi)) Ht1
                               (proj1 (proj2 (proj2 Gr1))) Rs1)].
  intros s2 st2 [Ht2 [hp2 [Gr2 [ws [-> Rw]]]]].
  split; [exact Ht2 |]. exists hp2. split; [eapply grown_trans; [apply ext_length, X1 | exact Gr1 | exact Gr2] |].
  exists (GT vs), ws. split; [exact (Hg G rho vs Evs) | auto].
Qed.

Lemma tup_sim : forall L db es, Forall (sime L db) es -> sime L db (XTup es).
Proof.
  intros L db es IH Gs Rs c t code c' Hc.
  assert (Ec : cexp L db Gs Rs (XTup es) c =
                 (do '(ts, codes, c1) <- cexps L db Gs Rs es c;
                  let (mk, c2) := mk_record ts c1 in Some (YT ts, codes ++ mk, c2)))
    by (cbn [cexp]; fold_cexps L db Gs Rs; reflexivity).
  rewrite Ec in Hc. clear Ec.
  destruct (cexps L db Gs Rs es c) as [[[ts codes] c1]|] eqn:E1; [| discriminate].
  destruct (mk_record ts c1) as [mk c2] eqn:Em. injection Hc as <- <- <-.
  eapply rec_gen; [| exact E1 | exact Em |].
  - eapply Forall_impl; [| exact IH]; intros e He; apply He.
  - intros G rho vs Evs. rewrite geval_tup, Evs. reflexivity.
Qed.

Lemma flds_length : forall R ts b off l, flds R ts b off l -> length l = length ts.
Proof.
  intros R ts. induction ts as [|t ts IH]; intros b off l H; destruct l as [|x l]; cbn [flds] in H; try contradiction; [reflexivity |].
  cbn. f_equal. eapply IH, (proj2 H).
Qed.

Lemma flds_nth : forall R ts b off l i t o, flds R ts b off l -> nth_error ts i = Some t ->
  nth_error (offsets off ts) i = Some o -> exists v, nth_error l i = Some v /\ R t (b + o)%N v.
Proof.
  intros R ts. induction ts as [|t0 ts IH]; intros b off l i t o H Ei Eo; [destruct i; discriminate |].
  destruct l as [|x l]; cbn [flds] in H; [contradiction |]. destruct H as [Hx Hl].
  destruct i as [|i]; cbn in Ei, Eo.
  - injection Ei as <-. injection Eo as <-. exists x. auto.
  - exact (IH _ _ _ _ _ _ Hl Ei Eo).
Qed.

Lemma rflat_rec : forall m lim ts ws v, rflat m lim (YT ts) ws v ->
  exists p l, ws = [V32 p] /\ v = GT l /\ 0 <= p < 2 ^ 32 /\ flds (rmem m lim) ts (Z.to_N p) 0 l.
Proof.
  intros m lim ts ws v H. destruct ws as [|[p|p] [|]]; destruct v; cbn [rflat] in H; try contradiction.
  destruct H as [Hp Hf]. exists p, l. auto.
Qed.

Lemma proj_sim : forall L db n i a, sime L db a -> sime L db (XProj n i a).
Proof.
  intros L db n i a IHa Gs Rs c t code c' Hc. cbn [cexp] in Hc.
  destruct (cexp L db Gs Rs a c) as [[[ta ca] c1]|] eqn:E1; [| discriminate].
  destruct (IHa _ _ _ _ _ _ E1) as [X1 W1].
  destruct ta as [| | | | |ts|a1 a2|x|x|x|x|xs]; try discriminate.
  { injection Hc as <- <- <-. split; [exact X1 |]. intros M F G rho s st hp cE He Hi.
    apply wp_app. eapply wp_mono; [| apply (W1 M F G rho s st hp cE He Hi)].
    intros s1 st1 [_ [hp1 [_ [v [ws [_ [-> Rv]]]]]]]. exfalso. exact (rflat_bot _ _ _ _ Rv). }
  destruct (Nat.eqb_spec (length ts) n) as [<- |]; [| discriminate].
  destruct (nth_error ts i) as [ti|] eqn:Eti; [| discriminate].
  destruct (nth_error (offsets 0 ts) i) as [off|] eqn:Eoff; [| discriminate].
  unfold fresh_vt in Hc. injection Hc as <- <- <-.
  assert (X2 : ext c1 (mk_cst (c_locals c1 ++ [I32]) (c_data c1) (c_insts c1))) by apply ext_fresh.
  split; [eapply ext_trans; eauto |]. intros M F G rho s st hp cE He Hi.
  assert (He1 : ext c1 cE) by (eapply ext_trans; eauto).
  pose proof (ext_length _ _ X1) as L01.
  apply wp_app. eapply wp_mono; [| apply (W1 M F G rho s st hp cE He1 Hi)].
  intros s1 st1 [Ht1 [hp1 [Gr1 [va [wsa [Eva [-> Ra]]]]]]].
  pose proof Gr1 as [_ [_ [A1 _]]]. pose proof A1 as [g1 [_ [Hm1 [H81 [H321 _]]]]].
  destruct (rflat_rec _ _ _ _ _ Ra) as [p [l [-> [-> [Hp Hf]]]]].
  destruct (flds_nth _ _ _ _ _ _ _ _ Hf Eti Eoff) as [vi [Evi Hvi]].
  pose proof (flds_length _ _ _ _ _ Hf) as Ll.
  destruct (fresh_vt_at (s_locals s1) c1 I32 cE Ht1 He) as [w0 [Ew0 Tw0]].
  assert (Hk0 : (length (c_locals c1) < length (s_locals s1))%nat) by (apply nth_error_Some; congruence).
  cbn [rev app]. apply wp_lset with (w := w0); [exact Ew0 | exact Tw0 |].
  eapply load_at_wp with (p := Z.to_N p) (lim := hp1); [| lia | exact Hvi | exact Hm1 | exact H321 |].
  { cbn [s_locals with_locals]. rewrite Z2N.id by lia. apply nth_error_lset1_same, Hk0. }
  intros ws Rw. split; [cbn [s_locals with_locals]; rewrite (typeof_lset _ _ _ w0 Ew0) by (rewrite Tw0; reflexivity); exact Ht1 |].
  exists hp1. split.
  - eapply grown_trans; [exact L01 | exact Gr1 |]. apply grown_locals; [exact A1 | apply frame_lset; [lia | exact Hk0]].
  - exists vi, ws. split; [cbn [geval]; rewrite Eva, Ll, Nat.eqb_refl; exact Evi |]. split; [reflexivity | exact Rw].
Qed.

(** ** Sum blocks, for any expression *)

Lemma inl_gen : forall L db Gs Rs ea e c ta ca c1 mk c2,
  sim L db Gs Rs ea c ta ca c1 -> mk_sum 0 ta c1 = (mk, c2) ->
  (forall G rho x, geval G rho ea = Some x -> geval G rho e = Some (GInl x)) ->
  sim L db Gs Rs e c (YSum ta YBot) (ca ++ mk) c2.
Proof.
  intros L db Gs Rs ea e c ta ca c1 mk c2 [X1 W1] Em Hg.
  destruct (mk_sum_ok 0 ta c1 mk c2 Em ltac:(lia)) as [X2 W2].
  split; [eapply ext_trans; eauto |]. intros M F G rho s st hp cE He Hi.
  apply wp_app. eapply wp_mono; [| apply (W1 M F G rho s st hp cE (ext_trans _ _ _ X2 He) Hi)].
  intros s1 st1 [Ht1 [hp1 [Gr1 [va [wsa [Eva [-> Ra]]]]]]].
  eapply wp_mono; [| apply (W2 M F s1 st hp1 cE wsa va He (mod_ok_alloc _ _ _ (minv_mod _ _ _ _ _ _ _ _ _ _ _ Hi)) Ht1
                               (proj1 (proj2 (proj2 Gr1))) Ra)].
  intros s2 st2 [Ht2 [hp2 [Gr2 [p [-> [Hp [Hb [Htg Hrm]]]]]]]].
  split; [exact Ht2 |]. exists hp2. split; [eapply grown_trans; [apply ext_length, X1 | exact Gr1 | exact Gr2] |].
  exists (GInl va), [V32 (Z.of_N p)]. split; [exact (Hg G rho va Eva) |]. split; [reflexivity |].
  cbn [rflat]. rewrite N2Z.id. split; [lia |]. split; [unfold inb, payload in *; lia |]. split; [exact Htg | exact Hrm].
Qed.

Lemma inr_gen : forall L db Gs Rs ea e c ta ca c1 mk c2,
  sim L db Gs Rs ea c ta ca c1 -> mk_sum 1 ta c1 = (mk, c2) ->
  (forall G rho x, geval G rho ea = Some x -> geval G rho e = Some (GInr x)) ->
  sim L db Gs Rs e c (YSum YBot ta) (ca ++ mk) c2.
Proof.
  intros L db Gs Rs ea e c ta ca c1 mk c2 [X1 W1] Em Hg.
  destruct (mk_sum_ok 1 ta c1 mk c2 Em ltac:(lia)) as [X2 W2].
  split; [eapply ext_trans; eauto |]. intros M F G rho s st hp cE He Hi.
  apply wp_app. eapply wp_mono; [| apply (W1 M F G rho s st hp cE (ext_trans _ _ _ X2 He) Hi)].
  intros s1 st1 [Ht1 [hp1 [Gr1 [va [wsa [Eva [-> Ra]]]]]]].
  eapply wp_mono; [| apply (W2 M F s1 st hp1 cE wsa va He (mod_ok_alloc _ _ _ (minv_mod _ _ _ _ _ _ _ _ _ _ _ Hi)) Ht1
                               (proj1 (proj2 (proj2 Gr1))) Ra)].
  intros s2 st2 [Ht2 [hp2 [Gr2 [p [-> [Hp [Hb [Htg Hrm]]]]]]]].
  split; [exact Ht2 |]. exists hp2. split; [eapply grown_trans; [apply ext_length, X1 | exact Gr1 | exact Gr2] |].
  exists (GInr va), [V32 (Z.of_N p)]. split; [exact (Hg G rho va Eva) |]. split; [reflexivity |].
  cbn [rflat]. rewrite N2Z.id. split; [lia |]. split; [unfold inb, payload in *; lia |]. split; [exact Htg | exact Hrm].
Qed.

(** ** Constants *)

Lemma str_bytes_length : forall s, length (str_bytes s) = String.length s.
Proof. induction s as [|a s IH]; cbn; [reflexivity | f_equal; exact IH]. Qed.

Lemma read_mid : forall m a x y z, read_bytes m a (length (x ++ y ++ z)) = x ++ y ++ z ->
  read_bytes m (a + N.of_nat (length x)) (length y) = y.
Proof.
  intros m a x y z H. rewrite !length_app, read_bytes_split in H.
  apply app_len_inj in H as [_ H]; [| rewrite read_bytes_length; reflexivity].
  rewrite read_bytes_split in H. apply app_len_inj in H as [H _]; [exact H | rewrite read_bytes_length; reflexivity].
Qed.

Lemma gevals_const : forall G rho l, gevals G rho (map XConst l) = Some l.
Proof. intros G rho l. induction l as [|x l IH]; cbn; [reflexivity | rewrite IH; reflexivity]. Qed.

Lemma const_sim0 : forall L db Gs Rs g c t code c', code = [] -> t = YU -> c' = c -> g = GU ->
  sim L db Gs Rs (XConst g) c t code c'.
Proof.
  intros L db Gs Rs g c t code c' -> -> -> ->. split; [apply ext_refl |]. intros M F G rho s st hp cE He Hi.
  apply wp_nil. split; [exact (minv_types _ _ _ _ _ _ _ _ _ _ _ Hi) |].
  exists hp. split; [apply grown_refl, (minv_arena _ _ _ _ _ _ _ _ _ _ _ Hi) |].
  exists GU, []. split; [reflexivity |]. split; [reflexivity | exact I].
Qed.

Theorem cconst_sim : forall L db Gs Rs g c t code c',
  cexp L db Gs Rs (XConst g) c = Some (t, code, c') -> sim L db Gs Rs (XConst g) c t code c'.
Proof.
  intros L db Gs Rs g.
  induction g as [| b | n | s0 | l IH | a IH | a IH | l IH | l IH | w | rn rl IHr] using gv_ind'; intros c t code c' Hc.
  - (* unit *)
    cbn [cexp cconst] in Hc. injection Hc as <- <- <-. apply const_sim0; reflexivity.
  - (* bool *)
    cbn [cexp cconst] in Hc. injection Hc as <- <- <-. split; [apply ext_refl |]. intros M F G rho s st hp cE He Hi.
    apply wp_cons. cbn [step exec_basic mkval]. apply wp_nil.
    split; [exact (minv_types _ _ _ _ _ _ _ _ _ _ _ Hi) |].
    exists hp. split; [apply grown_refl, (minv_arena _ _ _ _ _ _ _ _ _ _ _ Hi) |].
    exists (GB b), [V32 (wrap I32 (if b then 1 else 0))]. split; [reflexivity |]. split; [reflexivity |].
    destruct b; reflexivity.
  - (* int *)
    cbn [cexp cconst] in Hc. destruct (in_range n) eqn:R; [| discriminate]. injection Hc as <- <- <-.
    split; [apply ext_refl |]. intros M F G rho s st hp cE He Hi.
    apply wp_cons. cbn [step exec_basic mkval]. apply wp_nil.
    split; [exact (minv_types _ _ _ _ _ _ _ _ _ _ _ Hi) |].
    exists hp. split; [apply grown_refl, (minv_arena _ _ _ _ _ _ _ _ _ _ _ Hi) |].
    exists (GI n), [V64 (wrap I64 n)]. split; [reflexivity |]. split; [reflexivity |]. split; [exact R | reflexivity].
  - (* string: its bytes are in the static data *)
    cbn [cexp cconst] in Hc. destruct (N.of_nat (String.length s0) <? 2 ^ 31)%N eqn:Hlen; [| discriminate].
    apply N.ltb_lt in Hlen. injection Hc as <- <- <-.
    split; [split; [exists []; cbn; rewrite app_nil_r; reflexivity | split; [exists (str_bytes s0); reflexivity | exists []; cbn; rewrite app_nil_r; reflexivity]] |].
    intros M F G rho s st hp cE He Hi.
    destruct Hi as [_ [Ht [A [[Hdb Hdr] _]]]]. pose proof A as [g0 [_ [_ [_ [H32 _]]]]].
    destruct He as [_ [[d Ed] _]]. cbn [c_data add_data] in Ed. rewrite <- app_assoc in Ed.
    rewrite Ed in Hdb, Hdr. rewrite !length_app, str_bytes_length in Hdb.
    pose proof (read_mid _ _ _ _ _ Hdr) as Hs. rewrite str_bytes_length in Hs.
    unfold data_at.
    apply wp_cons. cbn [step exec_basic mkval]. apply wp_cons. cbn [step exec_basic mkval]. apply wp_nil.
    split; [exact Ht |]. exists hp. split; [apply grown_refl, A |].
    exists (GS s0), [V32 (wrap I32 (Z.of_N (db + N.of_nat (length (c_data c)))));
                     V32 (wrap I32 (Z.of_nat (String.length s0)))].
    split; [reflexivity |]. split; [reflexivity |].
    rewrite !(wrap_small I32) by (rewrite modulus32; lia).
    cbn [rflat]. split; [lia |]. split; [reflexivity |]. rewrite N2Z.id.
    split; [unfold inb; lia | exact Hs].
  - (* a record of constants *)
    cbn [cexp cconst] in Hc.
    match type of Hc with context [?F l c] =>
      match type of F with list gv -> cst -> _ =>
        assert (E : forall l0 c0, F l0 c0 = cexps L db Gs Rs (map XConst l0) c0);
        [ let l1 := fresh "l1" in let IHl := fresh "IHl" in let x := fresh "x" in
          intros l1; induction l1 as [|x l1 IHl]; intros c0; [reflexivity |];
          cbn [cexps map cexp]; destruct (cconst db x c0) as [[[? ?] ?]|]; [rewrite IHl; reflexivity | reflexivity]
        | rewrite E in Hc; clear E ]
      end
    end.
    destruct (cexps L db Gs Rs (map XConst l) c) as [[[ts codes] c1]|] eqn:E1; [| discriminate].
    destruct (mk_record ts c1) as [mk c2] eqn:Em. injection Hc as <- <- <-.
    eapply rec_gen; [| exact E1 | exact Em |].
    + apply Forall_map. exact IH.
    + intros G rho vs Evs. rewrite gevals_const in Evs. injection Evs as <-. reflexivity.
  - (* inl *)
    cbn [cexp cconst] in Hc. destruct (cconst db a c) as [[[ta ca] c1]|] eqn:E1; [| discriminate].
    destruct (mk_sum 0 ta c1) as [mk c2] eqn:Em. injection Hc as <- <- <-.
    eapply inl_gen; [exact (IH _ _ _ _ E1) | exact Em |]. intros G rho x Ex. cbn [geval] in Ex |- *. injection Ex as <-. reflexivity.
  - (* inr *)
    cbn [cexp cconst] in Hc. destruct (cconst db a c) as [[[ta ca] c1]|] eqn:E1; [| discriminate].
    destruct (mk_sum 1 ta c1) as [mk c2] eqn:Em. injection Hc as <- <- <-.
    eapply inr_gen; [exact (IH _ _ _ _ E1) | exact Em |]. intros G rho x Ex. cbn [geval] in Ex |- *. injection Ex as <-. reflexivity.
  - (* a list of constants: cells *)
    revert c t code c' Hc. induction IH as [|x l Hx Hl IHl]; intros c t code c' Hc.
    + cbn [cexp cconst] in Hc. injection Hc as <- <- <-.
      split; [apply ext_refl |]. intros M F G rho s st hp cE He Hi.
      apply wp_cons. cbn [step exec_basic mkval]. apply wp_nil.
      split; [exact (minv_types _ _ _ _ _ _ _ _ _ _ _ Hi) |].
      exists hp. split; [apply grown_refl, (minv_arena _ _ _ _ _ _ _ _ _ _ _ Hi) |].
      exists (GL []), [V32 0]. split; [reflexivity |]. split; [reflexivity |].
      cbn [rflat cells]. split; [lia | reflexivity].
    + assert (Eq : cexp L db Gs Rs (XConst (GL (x :: l))) c =
                     (do '(tx, cx, c1) <- cexp L db Gs Rs (XConst x) c;
                      do '(tr, cr, c2) <- cexp L db Gs Rs (XConst (GL l)) c1;
                      do 'te <- elem tr;
                      do 'te' <- join tx te;
                      let (mk, c3) := mk_cell te' c2 in Some (YL te', cx ++ cr ++ mk, c3))) by reflexivity.
      rewrite Eq in Hc. clear Eq.
      destruct (cexp L db Gs Rs (XConst x) c) as [[[tx cx] c1]|] eqn:E1; [| discriminate].
      destruct (cexp L db Gs Rs (XConst (GL l)) c1) as [[[tr cr] c2]|] eqn:E2; [| discriminate].
      destruct (elem tr) as [te|] eqn:Ee; [| discriminate].
      destruct (join tx te) as [te'|] eqn:J; [| discriminate].
      destruct (mk_cell te' c2) as [mk c3] eqn:Em. injection Hc as <- <- <-.
      eapply cons_gen; [exact (Hx _ _ _ _ E1) | exact (IHl _ _ _ _ E2) | exact Ee | exact J | exact Em |].
      intros G rho x0 l0 E3 E4. cbn [geval] in E3, E4 |- *. injection E3 as <-. injection E4 as <-. reflexivity.
  - (* arrays have no constants *)
    cbn [cexp cconst] in Hc. discriminate.
  - cbn [cexp cconst] in Hc. discriminate.
  - cbn [cexp cconst] in Hc. discriminate.
Qed.

(** ** Binding forms: [XWith], [XGLet] *)

Lemma minv_set : forall L db M cE Gs Rs G rho n hp s Es vs ls' n',
  minv L db M cE Gs Rs G rho n hp s -> map typeof ls' = map typeof (s_locals s) -> frame n (s_locals s) ls' ->
  menv (mem_bytes (s_mem s)) hp ls' Es vs -> mbound n' Es -> (n <= n')%nat ->
  minv L db M cE Gs Es G vs n' hp (with_locals s ls').
Proof.
  intros L db M cE Gs Rs G rho n hp s Es vs ls' n' [Hmo [Ht [A [Hd [HG [HR [BG BR]]]]]]] T F Me B Ln.
  split; [exact Hmo |]. split; [cbn; rewrite T; exact Ht |]. split; [exact A |]. split; [exact Hd |].
  cbn [s_mem s_locals s_globals with_locals].
  split; [eapply menv_after; [exact HG | exact BG | exact F | apply mono_refl] |].
  split; [exact Me |]. split; [eapply mbound_mono; [exact Ln | exact BG] | exact B].
Qed.

Lemma with_sim : forall L db es b, Forall (sime L db) es -> sime L db b -> sime L db (XWith es b).
Proof.
  intros L db es b IH IHb Gs Rs c t code c' Hc.
  assert (Ec : cexp L db Gs Rs (XWith es b) c =
                 (do '(ts, codes, c1) <- cexps L db Gs Rs es c;
                  let (ks, c2) := fresh_many ts c1 in
                  do '(tb, cb, c3) <- cexp L db Gs (combine ts ks) b c2;
                  Some (tb, codes ++ set_all ts ks ++ cb, c3)))
    by (cbn [cexp]; fold_cexps L db Gs Rs; reflexivity).
  rewrite Ec in Hc. clear Ec.
  destruct (cexps L db Gs Rs es c) as [[[ts codes] c1]|] eqn:E1; [| discriminate].
  destruct (fresh_many ts c1) as [ks c2] eqn:Ef.
  destruct (cexp L db Gs (combine ts ks) b c2) as [[[tb cb] c3]|] eqn:E2; [| discriminate].
  injection Hc as <- <- <-.
  assert (Hall : Forall (fun e => forall c t code c', cexp L db Gs Rs e c = Some (t, code, c') -> sim L db Gs Rs e c t code c') es)
    by (eapply Forall_impl; [| exact IH]; intros e He; apply He).
  destruct (cexps_sim _ _ _ _ _ _ _ _ _ Hall E1) as [X1 W1].
  destruct (fresh_many_ext _ _ _ _ Ef) as [X2 [Lks Fb]].
  destruct (IHb _ _ _ _ _ _ E2) as [X3 W3].
  split; [eapply ext_trans; [exact X1 | eapply ext_trans; [exact X2 | exact X3]] |].
  intros M F G rho s st hp cE He Hi.
  assert (He2 : ext c2 cE) by (eapply ext_trans; [exact X3 | exact He]).
  assert (He1 : ext c1 cE) by (eapply ext_trans; [exact X2 | exact He2]).
  pose proof (ext_length _ _ X1) as L01. pose proof (ext_length _ _ X2) as L12.
  apply wp_app. eapply wp_mono; [| apply (W1 M F G rho s st hp cE He1 Hi)].
  intros s1 st1 [Ht1 [hp1 [Gr1 [vs [wss [Evs [-> Rs1]]]]]]].
  pose proof (minv_after _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hi L01 Ht1 Gr1) as Hi1.
  pose proof Gr1 as [_ [_ [A1 _]]].
  apply wp_app. apply (set_all_ok M (exec F M) ts c1 ks c2 cE s1 wss vs st (mem_bytes (s_mem s1)) hp1);
    [exact Ef | exact He2 | exact Ht1 | exact Rs1 |].
  intros ls' T' O' Me'.
  assert (F' : frame (length (c_locals c1)) (s_locals s1) ls') by (intros i Hi'; apply O'; left; exact Hi').
  assert (Hib : minv L db M cE Gs (combine ts ks) G vs (length (c_locals c2)) hp1 (with_locals s1 ls')).
  { eapply minv_set; [exact Hi1 | exact T' | exact F' | exact Me' | | exact L12].
    eapply Forall_impl; [| exact Fb]. intros e [_ H2]. exact H2. }
  eapply wp_mono; [| apply (W3 M F G vs (with_locals s1 ls') st hp1 cE He Hib)].
  intros s3 st3 [Ht3 [hp3 [Gr3 [v [ws [Ev [-> Rv]]]]]]].
  split; [exact Ht3 |]. exists hp3. split.
  - eapply grown_trans; [exact L01 | exact Gr1 |].
    eapply grown_trans; [exact L12 | apply grown_locals; [exact A1 | exact F'] | exact Gr3].
  - exists v, ws. split; [rewrite geval_with, Evs; exact Ev | auto].
Qed.

Lemma minv_bindg' : forall L db M cE Gs Rs G rho n hp s t k v ls',
  minv L db M cE Gs Rs G rho n hp s -> (n <= k)%nat ->
  map typeof ls' = map typeof (s_locals s) -> frame k (s_locals s) ls' ->
  gloc (mem_bytes (s_mem s)) hp ls' t k v ->
  minv L db M cE (Gs ++ [(t, k)]) Rs (G ++ [v]) rho (k + nflat t) hp (with_locals s ls').
Proof.
  intros L db M cE Gs Rs G rho n hp s t k v ls' [Hmo [Ht [A [Hd [HG [HR [BG BR]]]]]]] Lk T F Hl.
  split; [exact Hmo |]. split; [cbn; rewrite T; exact Ht |]. split; [exact A |]. split; [exact Hd |].
  cbn [s_mem s_locals s_globals with_locals].
  split; [apply Forall2_app; [eapply (menv_after _ _ _ _ _ _ k); [exact HG | eapply mbound_mono; [| exact BG]; lia | exact F | apply mono_refl] | constructor; [exact Hl | constructor]] |].
  split; [eapply (menv_after _ _ _ _ _ _ k); [exact HR | eapply mbound_mono; [| exact BR]; lia | exact F | apply mono_refl] |].
  split; [apply mbound_app; [eapply mbound_mono; [| exact BG]; lia | constructor; [cbn; lia | constructor]] |].
  eapply mbound_mono; [| exact BR]; lia.
Qed.

Lemma glet_sim : forall L db a b, sime L db a -> sime L db b -> sime L db (XGLet a b).
Proof.
  intros L db a b IHa IHb Gs Rs cc t code c' Hc. cbn [cexp] in Hc.
  destruct (cexp L db Gs Rs a cc) as [[[ta ca] c1]|] eqn:E1; [| discriminate].
  unfold fresh in Hc. cbn [fst snd] in Hc.
  destruct (cexp L db (Gs ++ [(ta, length (c_locals c1))]) Rs b
             (mk_cst (c_locals c1 ++ flat ta) (c_data c1) (c_insts c1))) as [[[tb cb] c3]|] eqn:E2;
    [| discriminate].
  injection Hc as <- <- <-.
  destruct (IHa _ _ _ _ _ _ E1) as [X1 W1].
  destruct (IHb _ _ _ _ _ _ E2) as [X2 W2].
  assert (X12 : ext c1 (mk_cst (c_locals c1 ++ flat ta) (c_data c1) (c_insts c1))) by apply ext_fresh.
  split; [eapply ext_trans; [exact X1 | eapply ext_trans; [exact X12 | exact X2]] |].
  intros M F G rho s st hp cE He Hi.
  assert (He2 : ext (mk_cst (c_locals c1 ++ flat ta) (c_data c1) (c_insts c1)) cE)
    by (eapply ext_trans; [exact X2 | exact He]).
  assert (He1 : ext c1 cE) by (eapply ext_trans; [exact X12 | exact He2]).
  assert (L01 : (length (c_locals cc) <= length (c_locals c1))%nat) by (apply ext_length, X1).
  apply wp_app. eapply wp_mono; [| apply (W1 M F G rho s st hp cE He1 Hi)].
  intros s1 st1 [Ht1 [hp1 [Gr1 [va [wsa [Eva [-> Ra]]]]]]].
  pose proof (minv_after _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hi L01 Ht1 Gr1) as Hi1.
  destruct (fresh_at (s_locals s1) c1 (flat ta) cE Ht1 He2) as [Lk Tk].
  apply wp_app.
  apply (wp_bind M (exec F M) (nflat ta) (length (c_locals c1)) wsa s1 st);
    [exact (rflat_length _ _ _ _ _ Ra) | exact Lk | unfold nflat; rewrite Tk; symmetry; exact (rflat_shape _ _ _ _ _ Ra) |].
  intros ls2 T2 O2 S2.
  assert (F2 : frame (length (c_locals c1)) (s_locals s1) ls2) by (intros i Hi'; apply O2; lia).
  assert (Hi2 : minv L db M cE (Gs ++ [(ta, length (c_locals c1))]) Rs (G ++ [va]) rho
                  (length (c_locals (mk_cst (c_locals c1 ++ flat ta) (c_data c1) (c_insts c1)))) hp1 (with_locals s1 ls2)).
  { replace (length (c_locals (mk_cst (c_locals c1 ++ flat ta) (c_data c1) (c_insts c1))))
      with (length (c_locals c1) + nflat ta)%nat by (cbn; rewrite length_app; reflexivity).
    eapply (minv_bindg' _ _ _ _ _ _ _ _ _ _ _ _ (length (c_locals c1))); [exact Hi1 | lia | exact T2 | exact F2 |].
    unfold gloc. rewrite S2. exact Ra. }
  eapply wp_mono; [| apply (W2 M F (G ++ [va]) rho (with_locals s1 ls2) st hp1 cE He Hi2)].
  intros s3 st3 [Ht3 [hp3 [Gr3 [vb [wsb [Evb [-> Rb]]]]]]].
  split; [exact Ht3 |]. exists hp3.
  split.
  { eapply grown_trans; [exact L01 | exact Gr1 |].
    eapply grown_trans; [| apply grown_locals; [exact (minv_arena _ _ _ _ _ _ _ _ _ _ _ Hi1) | exact F2] | exact Gr3].
    cbn. rewrite length_app. lia. }
  exists vb, wsb. split; [cbn [geval]; rewrite Eva; exact Evb | auto].
Qed.

Print Assumptions mk_cell_ok.
Print Assumptions case_sim.
Print Assumptions matchl_sim.
Print Assumptions mk_record_ok.
Print Assumptions proj_sim.
Print Assumptions cconst_sim.
Print Assumptions cons_sim.
Print Assumptions with_sim.
Print Assumptions glet_sim.
