(** * The footprint companion of the table reads and of [cprim] (item 8a, F2)

    - [set_all_okF], [view_pushF], [coerce_refF], [view_psimF]: a carried
      table's array view ([view_args]) is [fsY]: the header is exempt, the
      rows it points to are [rY] ([fsY] at [YRef]);
    - [get_psimF]: [PGet]'s element is loaded from an [rY] element of an
      [fsY] array ([GirWasmFootMem.load_at_wpF]);
    - [cprim0_reads_psimF], [cprim_psimF]: every primitive of [prim_okA]
      (a scalar result from [psim], else a trap, the row conversions,
      [PGet], or a library call). *)

From Stdlib Require Import ZArith NArith List Bool Lia.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Order Expr Plan Gir WasmSub GirWasm GirWasmAlloc GirWasmProof GirWasmFrag GirWasmMem
  GirWasmSim GirWasmCons GirWasmLoop GirWasmLoopSim GirWasmPrim GirWasmTab GirWasmIntOp GirWasmRow GirWasmPrimAll
  GirWasmFoot GirWasmFootMem GirWasmLibFoot GirWasmPrimFoot.
Import ListNotations.

Local Open Scope Z_scope.

(** ** Arguments into fresh locals, by [fsY] *)

Lemma fenv_above : forall a b m lim ls ls' Es vs n, fenv a b m lim ls Es vs -> Forall (fun e => (n <= snd e)%nat) Es ->
  (forall i, (n <= i)%nat -> nth_error ls' i = nth_error ls i) -> fenv a b m lim ls' Es vs.
Proof.
  intros a b m lim ls ls' Es vs n H. unfold fenv in *. induction H as [|e v Es vs He Hr IH]; intros B F; constructor.
  - inversion B; subst. rewrite (lslice_ext ls' ls); [exact He |]. intros i _. apply F. lia.
  - apply IH; [inversion B; auto | exact F].
Qed.

Lemma fenv_frame : forall a b m lim ls ls' n Es vs, fenv a b m lim ls Es vs -> mbound n Es -> frame n ls ls' ->
  fenv a b m lim ls' Es vs.
Proof.
  intros a b m lim ls ls' n Es vs H B F. unfold fenv in *. induction H as [|e v Es vs He Hr IH]; constructor.
  - inversion B as [| ? ? Be _]; subst. rewrite (lslice_frame n ls ls') by assumption. exact He.
  - apply IH. inversion B; auto.
Qed.

Lemma set_all_okF : forall M run ts c ks c1 cE s wss vs st a b m hp (P : state -> list val -> Prop),
  fresh_many ts c = (ks, c1) -> ext c1 cE -> map typeof (s_locals s) = c_locals cE ->
  fsYs a b m hp ts wss vs ->
  (forall ls', map typeof ls' = map typeof (s_locals s) ->
     (forall i, (i < length (c_locals c) \/ length (c_locals c1) <= i)%nat -> nth_error ls' i = nth_error (s_locals s) i) ->
     fenv a b m hp ls' (combine ts ks) vs -> P (with_locals s ls') st) ->
  wp M run (set_all ts ks) s (rev wss ++ st) P.
Proof.
  intros M run ts. induction ts as [|t ts IH]; intros c ks c1 cE s wss vs st a b m hp P Hf He Ht Hr HP.
  - cbn in Hf. injection Hf as <- <-. destruct vs; cbn [fsYs] in Hr; [| contradiction]. subst wss.
    destruct s as [ls g mm]. apply wp_nil. exact (HP ls eq_refl (fun _ _ => eq_refl) (Forall2_nil _)).
  - cbn in Hf. destruct (fresh_many ts (mk_cst (c_locals c ++ flat t) (c_data c) (c_insts c))) as [ks' c2] eqn:E.
    injection Hf as <- <-.
    destruct vs as [|v vs]; cbn [fsYs] in Hr; [contradiction |]. destruct Hr as [Rv Rvs].
    pose proof (fsY_rflat _ _ _ _ _ _ _ Rv) as Rv'.
    destruct (fresh_many_ext _ _ _ _ E) as [X2 [_ Fb]].
    pose proof (ext_length _ _ X2) as Lx. cbn [c_locals] in Lx. rewrite length_app in Lx.
    rewrite <- (firstn_skipn (length (flat t)) wss), rev_app_distr, <- app_assoc.
    cbn [set_all]. apply wp_app.
    eapply (IH _ _ _ cE s _ vs _ a b m hp); [exact E | exact He | exact Ht | exact Rvs |].
    intros ls' T' O' Me'.
    destruct (fresh_at ls' c (flat t) cE ltac:(rewrite T'; exact Ht) (ext_trans _ _ _ X2 He)) as [Lk Tk].
    apply (wp_bind M run (nflat t) (length (c_locals c)) _ (with_locals s ls') st);
      [exact (rflat_length _ _ _ _ _ Rv') | exact Lk
      | cbn [s_locals with_locals]; unfold nflat; rewrite Tk; symmetry; exact (rflat_shape _ _ _ _ _ Rv') |].
    intros ls'' T'' O'' S''. cbn [s_locals with_locals] in T'', O''.
    change (with_locals (with_locals s ls') ls'') with (with_locals s ls'').
    apply HP.
    + rewrite T''. exact T'.
    + intros i Hi. rewrite O'' by (unfold nflat; lia). apply O'. cbn [c_locals]. rewrite length_app. lia.
    + constructor.
      * cbn [fst snd]. rewrite S''. exact Rv.
      * eapply fenv_above; [exact Me' | | intros i Hi; apply O''; right; exact Hi].
        eapply Forall_impl; [| exact Fb]. intros e [H1 _]. cbn [c_locals] in H1. rewrite length_app in H1. unfold nflat. lia.
Qed.

(** ** A carried table as its array view *)

Lemma coerce_refF : forall M run x k s st ws v hp a b (Q : state -> list val -> Prop),
  fsY a b (mem_bytes (s_mem s)) hp (YRef x) ws v -> arena (s_globals s) (s_mem s) hp ->
  nth_error (map typeof (s_locals s)) k = Some I32 ->
  (forall ls' ws', map typeof ls' = map typeof (s_locals s) -> (forall i, i <> k -> nth_error ls' i = nth_error (s_locals s) i) ->
     fsY a b (mem_bytes (s_mem s)) hp (YA x) ws' v -> Q (with_locals s ls') (rev ws' ++ st)) ->
  wp M run (coerce (YRef x) (YA x) k) s (rev ws ++ st) Q.
Proof.
  intros M run x k s st ws v hp a b Q H A Ek HQ.
  rewrite nth_error_map in Ek. destruct (nth_error (s_locals s) k) as [w0|] eqn:E0; [| discriminate].
  injection Ek as T0.
  destruct ws as [|[p|p] [|]]; destruct v; cbn [fsY] in H; try contradiction.
  destruct H as [Hp [Eh [Hb [_ [_ Ha]]]]].
  destruct A as [g' [Eg [Hle [H8 [H32 Hpg]]]]]. unfold inb in Hb.
  assert (Hk' : (k < length (s_locals s))%nat) by (apply nth_error_Some; congruence).
  cbn [rev app coerce].
  apply wp_lset with (w := w0); [exact E0 | exact T0 |].
  apply wp_lget with (w := V32 p); [cbn; apply nth_error_lset1_same, Hk' |].
  apply wp_load32; [exact Hp | cbn; lia |].
  apply wp_lget with (w := V32 p); [cbn; apply nth_error_lset1_same, Hk' |].
  apply wp_load32; [exact Hp | cbn; lia |].
  unfold wp. cbn [seq].
  apply (HQ _ [V32 (ld (mem_bytes (s_mem s)) (Z.to_N p + 0) 4); V32 (ld (mem_bytes (s_mem s)) (Z.to_N p + 4) 4)]).
  - apply (typeof_lset _ _ _ w0 E0). rewrite T0. reflexivity.
  - intros i Hi. apply nth_error_lset1_other; [exact Hk' | exact Hi].
  - cbn [fsY]. split; [apply ld4_range |]. split; [apply ld4_range |]. rewrite N.add_0_r. unfold ldN in Ha. exact Ha.
Qed.

Lemma coerce_viewF : forall M run t k s st ws v hp a b (Q : state -> list val -> Prop),
  fsY a b (mem_bytes (s_mem s)) hp t ws v -> arena (s_globals s) (s_mem s) hp ->
  map typeof (lslice (s_locals s) k (nflat (as_arr t))) = flat (as_arr t) ->
  (forall ls' ws', map typeof ls' = map typeof (s_locals s) -> (forall i, i <> k -> nth_error ls' i = nth_error (s_locals s) i) ->
     fsY a b (mem_bytes (s_mem s)) hp (as_arr t) ws' v -> Q (with_locals s ls') (rev ws' ++ st)) ->
  wp M run (coerce t (as_arr t) k) s (rev ws ++ st) Q.
Proof.
  intros M run t k s st ws v hp a b Q H A Ht HQ.
  destruct t; try (cbn [as_arr coerce]; destruct s as [ls g m]; apply wp_nil; apply (HQ ls ws); auto; fail).
  eapply coerce_refF; [exact H | exact A | | exact HQ].
  cbn [as_arr nflat flat length] in Ht. exact (lslice_hd_type _ _ _ _ _ Ht).
Qed.

Lemma view_pushF : forall M run hp a b n ats ks ks' s st vs (P : state -> list val -> Prop),
  arena (s_globals s) (s_mem s) hp -> length ks = length ats -> length ks' = length ats ->
  fenv a b (mem_bytes (s_mem s)) hp (s_locals s) (combine ats ks) vs -> mbound n (combine ats ks) ->
  Forall (fun e => (n <= snd e)%nat /\ map typeof (lslice (s_locals s) (snd e) (nflat (fst e))) = flat (fst e))
    (combine (map as_arr ats) ks') ->
  (forall ls' ws, map typeof ls' = map typeof (s_locals s) -> frame n (s_locals s) ls' ->
     fsYs a b (mem_bytes (s_mem s)) hp (map as_arr ats) ws vs -> P (with_locals s ls') (rev ws ++ st)) ->
  wp M run (flat_map view_one (combine ats (combine ks ks'))) s st P.
Proof.
  intros M run hp a b n ats. induction ats as [|t ats IH]; intros ks ks' s st vs P A Lk Lk' Me B Fk HP.
  - unfold fenv in Me. cbn in Me. inversion Me; subst. cbn [combine flat_map]. destruct s as [ls g m]. apply wp_nil.
    exact (HP ls [] eq_refl (fun _ _ => eq_refl) eq_refl).
  - destruct ks as [|k ks]; [discriminate |]. destruct ks' as [|k' ks']; [discriminate |].
    injection Lk as Lk. injection Lk' as Lk'.
    unfold fenv in Me. cbn [combine map flat_map] in *. destruct vs as [|v vs]; [inversion Me |].
    apply Forall2_cons_inv in Me as [He Me]. cbn [fst snd] in He.
    inversion B as [|? ? Bt B']; subst. cbn [fst snd] in Bt.
    inversion Fk as [|? ? [Hn Tk] Fk']; subst. cbn [fst snd] in Hn, Tk.
    cbn [view_one]. rewrite <- !app_assoc.
    apply wp_get_slice; [rewrite (rflat_length _ _ _ _ _ (fsY_rflat _ _ _ _ _ _ _ He)); reflexivity |].
    apply wp_app. eapply coerce_viewF; [exact He | exact A | exact Tk |].
    intros ls1 ws1 T1 O1 R1.
    assert (F1 : frame n (s_locals s) ls1) by (intros i Hi; apply O1; lia).
    apply (IH ks ks' (with_locals s ls1) (rev ws1 ++ st) vs); cbn [s_locals s_mem s_globals with_locals].
    + exact A.
    + exact Lk.
    + exact Lk'.
    + eapply fenv_frame; [exact Me | exact B' | exact F1].
    + exact B'.
    + eapply Forall_impl; [| exact Fk']. intros e [H1 H2]. split; [exact H1 |].
      rewrite (typeof_lslice _ (s_locals s) _ _ T1). exact H2.
    + intros ls2 ws2 T2 F2 R2.
      change (with_locals (with_locals s ls1) ls2) with (with_locals s ls2).
      rewrite app_assoc, <- rev_app_distr.
      apply HP.
      * rewrite T2. exact T1.
      * eapply frame_trans; [exact F1 | exact F2].
      * cbn [fsYs map]. pose proof (rflat_length _ _ _ _ _ (fsY_rflat _ _ _ _ _ _ _ R1)) as L1. unfold nflat in L1.
        rewrite <- L1. rewrite firstn_app_exact, skipn_app_exact. split; [exact R1 | exact R2].
Qed.

(** [view_args] then the code of the primitive on the views. *)
Lemma view_psimF : forall L p ats c vc c1 rt cp c2, view_args ats c = (vc, c1) -> ext c1 c2 ->
  psimF L p (map as_arr ats) c1 rt cp c2 -> psimF L p ats c rt (vc ++ cp) c2.
Proof.
  intros L p ats c vc c1 rt cp c2 Hv X2 W2.
  unfold view_args in Hv.
  destruct (fresh_many ats c) as [ks ca] eqn:Ef1.
  destruct (fresh_many (map as_arr ats) ca) as [ks' cb] eqn:Ef2.
  injection Hv as <- <-.
  destruct (fresh_many_ext _ _ _ _ Ef1) as [Xa [Lks Fa]].
  destruct (fresh_many_ext _ _ _ _ Ef2) as [Xb [Lks' Fb]]. rewrite length_map in Lks'.
  intros M F s st hp cE ws vs a b Hlib HlibF He Hmo Ht A Hb Hf.
  assert (HeB : ext cb cE) by (eapply ext_trans; [exact X2 | exact He]).
  rewrite <- app_assoc. apply wp_app.
  eapply (set_all_okF M (exec F M) ats c ks ca cE s ws vs st a b (mem_bytes (s_mem s)) hp);
    [exact Ef1 | eapply ext_trans; [exact Xb | exact HeB] | exact Ht | exact Hf |].
  intros ls1 T1 O1 Me1.
  apply wp_app.
  apply (view_pushF M (exec F M) hp a b (length (c_locals ca)) ats ks ks' (with_locals s ls1) st vs);
    cbn [s_locals s_mem s_globals with_locals].
  - exact A.
  - exact Lks.
  - exact Lks'.
  - exact Me1.
  - eapply Forall_impl; [| exact Fa]. intros e [_ H2]. exact H2.
  - pose proof (fresh_many_types _ _ _ _ cE ls1 Ef2 HeB ltac:(rewrite T1; exact Ht)) as Ty.
    rewrite Forall_forall in Fb, Ty |- *. intros e Hin. split; [| exact (Ty e Hin)].
    destruct (Fb e Hin) as [H1 _]. exact H1.
  - intros ls2 ws2 T2 F2 R2.
    change (with_locals (with_locals s ls1) ls2) with (with_locals s ls2).
    apply (W2 M F (with_locals s ls2) st hp cE ws2 vs a b Hlib HlibF He Hmo); cbn [s_locals s_mem s_globals with_locals].
    + rewrite T2, T1. exact Ht.
    + exact A.
    + exact Hb.
    + exact R2.
Qed.

(** ** [PGet] *)

Lemma get_psimF : forall L te c rt cp c', cprim0 L PGet [YA te; YI] c = Some (rt, cp, c') ->
  psimF L PGet [YA te; YI] c rt cp c'.
Proof.
  intros L te c rt cp c' Hc. cbn in Hc. injection Hc as <- <- <-.
  intros M F s st hp cE ws vs a b _ _ He Hmo Ht A Hb Hf.
  destruct (fsYs2 _ _ _ _ _ _ _ _ Hf) as [wa [wb [va [vb [-> [-> [FA FB]]]]]]].
  pose proof (fsY_rflat _ _ _ _ _ _ _ FA) as Ra. pose proof (fsY_rflat _ _ _ _ _ _ _ FB) as Rb.
  destruct (rflat_arr _ _ _ _ _ Ra) as [p [n [l [-> [Hv [Hp [Hn Har]]]]]]].
  assert (ArY : arr (rY a b (mem_bytes (s_mem s)) hp te) (msize te) hp (Z.to_N p) n l)
    by (destruct Hv as [-> | [loc ->]]; cbn [fsY] in FA; exact (proj2 (proj2 FA))).
  pose proof ArY as [_ [_ HelY]].
  pose proof Har as [[En _] [Hin Hel]]. subst n. unfold inb in Hin.
  apply rflat_YI in Rb as [i [-> [-> Hi]]].
  pose proof (in_range_bounds i Hi) as Bi.
  pose proof A as [g' [_ [Hms [_ [H32 _]]]]].
  destruct He as [[a0 Ea] _]. cbn [c_locals] in Ea. rewrite <- !app_assoc in Ea. cbn [app] in Ea.
  set (k := length (c_locals c)) in *.
  destruct (locals_at _ c [I64; I32; I32] a0 cE Ht Ea 0 I64 eq_refl) as [w0 [E0 T0]].
  destruct (locals_at _ c [I64; I32; I32] a0 cE Ht Ea 1 I32 eq_refl) as [w1 [E1 T1]].
  destruct (locals_at _ c [I64; I32; I32] a0 cE Ht Ea 2 I32 eq_refl) as [w2 [E2 T2]].
  fold k in E0, E1, E2. rewrite Nat.add_0_r in E0.
  replace (length (c_locals c ++ [I64])) with (k + 1)%nat by (rewrite length_app; reflexivity).
  replace (length ((c_locals c ++ [I64]) ++ [I32])) with (k + 2)%nat by (rewrite !length_app; cbn; lia).
  fold k.
  assert (Hk : (k + 2 < length (s_locals s))%nat) by (apply nth_error_Some; congruence).
  rewrite rev_app_distr. cbn [rev app].
  set (s0 := s) in *.
  (* the three pops *)
  apply (wp_lset' M _ k _ s0 _ _ (V64 (wrap I64 i)) w0 E0 ltac:(rewrite T0; reflexivity)).
  set (s1 := setl s0 k (V64 (wrap I64 i))).
  assert (E1' : lv s1 (k + 1) w1) by (apply lv_setl_ne; [exact E1 | lia | lia]).
  apply (wp_lset' M _ (k + 1) _ s1 _ _ (V32 (Z.of_nat (length l))) w1 E1' ltac:(rewrite T1; reflexivity)).
  set (s2 := setl s1 (k + 1) (V32 (Z.of_nat (length l)))).
  assert (E2' : lv s2 (k + 2) w2) by (apply lv_setl_ne; [apply lv_setl_ne; [exact E2 | lia | lia] | lia | eapply lv_length; exact E1']).
  apply (wp_lset' M _ (k + 2) _ s2 _ _ (V32 p) w2 E2' ltac:(rewrite T2; reflexivity)).
  set (s3 := setl s2 (k + 2) (V32 p)).
  assert (Ki : lv s3 k (V64 (wrap I64 i))).
  { apply lv_setl_ne; [apply lv_setl_ne; [exact (lv_setl_same _ _ _ _ E0) | lia | eapply lv_length; exact E1'] | lia | eapply lv_length; exact E2']. }
  assert (Kn : lv s3 (k + 1) (V32 (Z.of_nat (length l)))).
  { apply lv_setl_ne; [exact (lv_setl_same _ _ _ _ E1') | lia | eapply lv_length; exact E2']. }
  assert (Kp : lv s3 (k + 2) (V32 p)) by exact (lv_setl_same _ _ _ _ E2').
  (* the bounds check *)
  apply wp_lget with (w := V64 (wrap I64 i)); [exact Ki |].
  apply wp_cons. cbn [step exec_basic mkval].
  apply wp_cons. cbn [step exec_basic as_t eval_rel bool_val].
  apply wp_lget with (w := V64 (wrap I64 i)); [exact Ki |].
  apply wp_lget with (w := V32 (Z.of_nat (length l))); [exact Kn |].
  apply wp_cons. cbn [step exec_basic].
  apply wp_cons. cbn [step exec_basic as_t eval_rel bool_val].
  apply wp_cons. cbn [step exec_basic as_t eval_bin mkval].
  assert (Rn : in_range (Z.of_nat (length l)) = true) by (apply in_range_iff; lia).
  rewrite (wrap_small I32 (Z.of_nat (length l))) by (rewrite modulus32; lia).
  rewrite ?wrap64_wrap, ?wrap32_b01, !wrap_signed64 by (assumption || reflexivity). rewrite ?lor_b01.
  apply wp_if. rewrite wrap32_b01.
  destruct (Z.ltb_spec i 0) as [L1 | L1]; destruct (Z.leb_spec (Z.of_nat (length l)) i) as [L2 | L2]; cbn [orb Z.eqb Pos.eqb].
  1-3: apply wp_trap.
  apply wp_nil. split; [reflexivity |].
  (* the element's address *)
  destruct (nth_error l (Z.to_nat i)) as [x|] eqn:Hx; [| apply nth_error_None in Hx; lia].
  assert (Hkx : (N.of_nat (Z.to_nat i) * msize te + msize te <= msize te * N.of_nat (length l))%N) by nia.
  apply wp_lget with (w := V32 p); [exact Kp |].
  apply wp_lget with (w := V64 (wrap I64 i)); [exact Ki |].
  apply wp_cons. cbn [step exec_basic as_t].
  rewrite (wrap_small I64 i) by (rewrite modulus64; lia). rewrite (wrap_small I32 i) by (rewrite modulus32; lia).
  apply wp_cons. cbn [step exec_basic mkval].
  apply wp_cons. cbn [step exec_basic as_t eval_bin mkval].
  apply wp_cons. cbn [step exec_basic as_t eval_bin mkval].
  repeat (rewrite ?wrap_wrap, ?wrap_mul_l, ?wrap_mul_r, ?wrap_add_l, ?wrap_add_r).
  set (q := p + i * Z.of_N (msize te)).
  rewrite (wrap_small I32 q) by (rewrite modulus32; unfold q; nia).
  apply (wp_lset' M _ (k + 2) _ s3 _ _ (V32 q) (V32 p) Kp eq_refl).
  set (s4 := setl s3 (k + 2) (V32 q)).
  assert (Kq : nth_error (s_locals s4) (k + 2) = Some (V32 (Z.of_N (Z.to_N q)))).
  { rewrite Z2N.id by (unfold q; nia). exact (lv_setl_same _ _ _ _ Kp). }
  assert (HrxY : rY a b (mem_bytes (s_mem s4)) hp te (Z.to_N q + 0) x).
  { replace (Z.to_N q + 0)%N with (Z.to_N p + N.of_nat (Z.to_nat i) * msize te)%N by (unfold q; lia).
    exact (elems_nth _ _ _ _ _ _ HelY Hx). }
  apply (load_at_wpF M _ (k + 2) 0 te s4 st (Z.to_N q) x hp a b _ Kq ltac:(unfold q; nia) HrxY Hms H32).
  intros wsx Rx hp' v res Gr Est Ev _.
  assert (Eh : hp' = hp).
  { apply (arena_hp_uniq _ _ _ _ Gr). exact A. }
  subst hp'. apply res_inj in Est. subst res.
  assert (Ex : prim_sem PGet [va; GI i] = Some x).
  { destruct Hv as [-> | [loc ->]]; cbn [prim_sem]; replace (0 <=? i) with true by (symmetry; apply Z.leb_le; lia); exact Hx. }
  rewrite Ex in Ev. injection Ev as <-. exact Rx.
Qed.

(** ** [cprim] *)

Lemma cprim0_reads_psimF : forall L p ats c rt cp c', reads_tables p = true ->
  cprim0 L p ats c = Some (rt, cp, c') -> psimF L p ats c rt cp c'.
Proof.
  intros L p ats c rt cp c' Hr Hc. pose proof Hc as Hc0.
  unfold cprim0 in Hc. destruct (existsb (gty_eqb YBot) ats) eqn:EB.
  { injection Hc as <- <- <-. apply psimF_trap. }
  destruct p; cbn in Hr; try discriminate.
  all: destruct ats as [|ta [|tb [|x r]]]; try (apply lib_call_psimF; exact Hc).
  all: destruct ta; try (apply lib_call_psimF; exact Hc).
  all: try (apply psimF_scalar; [apply len_psim; exact Hc0 | cbn in Hc; injection Hc as <- _ _; reflexivity]).
  all: try (destruct tb; try (apply lib_call_psimF; exact Hc)).
  all: apply get_psimF; exact Hc0.
Qed.

Lemma cprim_psimF : forall L p ats c rt cp c', prim_okA p = true ->
  cprim L p ats c = Some (rt, cp, c') -> psimF L p ats c rt cp c'.
Proof.
  intros L p ats c rt cp c' Hp Hc. pose proof (cprim_psimA L p ats c rt cp c' Hp Hc) as Hps.
  destruct (is_scalar rt) eqn:Es; [exact (psimF_scalar _ _ _ _ _ _ _ Hps Es) |].
  destruct (reads_tables p) eqn:Er.
  - unfold cprim in Hc. rewrite Er in Hc. cbn [andb] in Hc. destruct (existsb is_ref ats).
    + destruct (view_args ats c) as [vc c1] eqn:Ev.
      destruct (cprim0 L p (map as_arr ats) c1) as [[[rt0 cp0] c2]|] eqn:E0; [| discriminate].
      injection Hc as <- <- <-.
      eapply view_psimF; [exact Ev | exact (proj1 (cprim0_reads_psim L p _ c1 rt0 cp0 c2 Er E0)) |].
      apply cprim0_reads_psimF; assumption.
    + apply cprim0_reads_psimF; assumption.
  - (* a non-scalar result off the table reads: a trap, a row conversion or a library call *)
    unfold cprim in Hc. rewrite Er in Hc. cbn [andb] in Hc.
    destruct p; try destruct o; cbn in Er; try discriminate Er.
    all: try (apply row_enc_psimF; exact Hc).
    all: try (apply row_dec_psimF; exact Hc).
    all: unfold cprim0 in Hc; destruct (existsb (gty_eqb YBot) ats) eqn:EB;
         [injection Hc as <- <- <-; apply psimF_trap |].
    all: try (apply lib_call_psimF; exact Hc).
    all: destruct ats as [|ta [|tb [|x r]]]; try (apply lib_call_psimF; exact Hc).
    all: try (destruct ta; try (apply lib_call_psimF; exact Hc)).
    all: try (destruct tb; try (apply lib_call_psimF; exact Hc)).
    all: cbn -[lib_call] in Hc.
    all: repeat match type of Hc with
         | match ?x with _ => _ end = Some _ => let E := fresh "E" in destruct x eqn:E
         end.
    all: first [ discriminate Hc | injection Hc as <- _ _; discriminate Es | apply lib_call_psimF; exact Hc ].
Qed.

Print Assumptions view_psimF.
Print Assumptions get_psimF.
Print Assumptions cprim_psimF.
