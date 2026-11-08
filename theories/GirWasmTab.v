(** * Table reads inline: [PLen] and [PGet] on an array

    [cprim0] compiles [PLen] on [YA te] (the count, extended) and [PGet] on
    [YA te; YI] (a bounds check, then the element loaded from its place)
    inline. A carried table ([YRef]) reaches them as an array view through
    [view_args] (not here yet). *)

From Stdlib Require Import ZArith NArith List Bool Lia.
From OC Require Import Types Order Expr Plan Gir WasmSub GirWasm GirWasmAlloc GirWasmProof GirWasmFrag GirWasmMem
  GirWasmSim GirWasmCons GirWasmPrim GirWasmLoop GirWasmLoopSim.
Import ListNotations.

Local Open Scope Z_scope.

Lemma rflat_arr : forall m lim te ws v, rflat m lim (YA te) ws v ->
  exists p n l, ws = [V32 p; V32 n] /\ (v = GA l \/ exists loc, v = GRef loc l) /\ 0 <= p < 2 ^ 32 /\ 0 <= n < 2 ^ 32 /\
    arr (rmem m lim te) (msize te) lim (Z.to_N p) n l.
Proof.
  intros m lim te ws v H. destruct ws as [|[p|p] [|[n|n] [|]]]; destruct v; cbn [rflat] in H; try contradiction.
  - destruct H as [Hp [Hn Ha]]. exists p, n, l. split; [reflexivity |]. split; [left; reflexivity |]. auto.
  - destruct H as [Hp [Hn Ha]]. exists p, n, l. split; [reflexivity |]. split; [right; exists loc; reflexivity |]. auto.
Qed.

(** [PLen] on an array: its count. *)
Lemma len_psim : forall L te c rt cp c', cprim0 L PLen [YA te] c = Some (rt, cp, c') -> psim L PLen [YA te] c rt cp c'.
Proof.
  intros L te c rt cp c' Hc. cbn in Hc. injection Hc as <- <- <-.
  split; [split; [exists [I32]; reflexivity | split; exists []; cbn; rewrite app_nil_r; reflexivity] |].
  intros M F s st hp cE ws vs _ He Hmo Ht A Ha.
  destruct (rflats_one _ _ _ _ _ Ha) as [va [-> Ra]].
  destruct (rflat_arr _ _ _ _ _ Ra) as [p [n [l [-> [Hv [Hp [Hn [[En _] _]]]]]]]]. subst n.
  destruct He as [[a Ea] _]. cbn [c_locals] in Ea. rewrite <- app_assoc in Ea.
  destruct (locals_at _ c [I32] a cE Ht Ea 0 I32 eq_refl) as [w0 [E0 T0]]. rewrite Nat.add_0_r in E0.
  assert (Hk : (length (c_locals c) < length (s_locals s))%nat) by (apply nth_error_Some; congruence).
  cbn [rev app]. apply wp_lset with (w := w0); [exact E0 | exact T0 |].
  apply wp_cons. cbn [step exec_basic].
  apply wp_lget with (w := V32 (Z.of_nat (length l))); [cbn [s_locals with_locals]; apply nth_error_lset1_same, Hk |].
  apply wp_cons. cbn [step exec_basic]. rewrite (wrap_small I32) by (rewrite modulus32; lia).
  apply wp_nil. split.
  - cbn [s_locals with_locals]. rewrite (typeof_lset _ _ (V32 (Z.of_nat (length l))) w0 E0 ltac:(rewrite T0; reflexivity)). exact Ht.
  - exists hp. split.
    + apply grown_steps; [exact A | reflexivity | reflexivity |]. intros i Hi. cbn [s_locals with_locals].
      apply nth_error_lset1_other; [exact Hk | lia].
    + exists (GI (Z.of_nat (length l))), [V64 (Z.of_nat (length l))].
      assert (Hr : in_range (Z.of_nat (length l)) = true) by (apply in_range_iff; lia).
      split; [destruct Hv as [-> | [loc ->]]; cbn [prim_sem]; rewrite Hr; reflexivity |].
      split; [reflexivity |]. cbn [rflat]. split; [exact Hr |]. symmetry. apply wrap_small. rewrite modulus64. lia.
Qed.

(** [PGet] on an array and an index: a trap outside [0, count), else the
    element. *)
Lemma get_psim : forall L te c rt cp c', cprim0 L PGet [YA te; YI] c = Some (rt, cp, c') ->
  psim L PGet [YA te; YI] c rt cp c'.
Proof.
  intros L te c rt cp c' Hc. cbn in Hc. injection Hc as <- <- <-.
  split; [split; [exists [I64; I32; I32]; cbn; rewrite <- !app_assoc; reflexivity | split; exists []; cbn; rewrite app_nil_r; reflexivity] |].
  intros M F s st hp cE ws vs _ He Hmo Ht A Ha.
  destruct (rflats_two _ _ _ _ _ _ Ha) as [wa [wb [va [vb [-> [-> [Ra Rb]]]]]]].
  destruct (rflat_arr _ _ _ _ _ Ra) as [p [n [l [-> [Hv [Hp [Hn Har]]]]]]].
  pose proof Har as [[En _] [Hin Hel]]. subst n. unfold inb in Hin.
  apply rflat_YI in Rb as [i [-> [-> Hi]]].
  pose proof (in_range_bounds i Hi) as Bi.
  pose proof A as [g' [_ [Hms [_ [H32 _]]]]].
  destruct He as [[a Ea] _]. cbn [c_locals] in Ea. rewrite <- !app_assoc in Ea. cbn [app] in Ea.
  set (k := length (c_locals c)) in *.
  destruct (locals_at _ c [I64; I32; I32] a cE Ht Ea 0 I64 eq_refl) as [w0 [E0 T0]].
  destruct (locals_at _ c [I64; I32; I32] a cE Ht Ea 1 I32 eq_refl) as [w1 [E1 T1]].
  destruct (locals_at _ c [I64; I32; I32] a cE Ht Ea 2 I32 eq_refl) as [w2 [E2 T2]].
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
  assert (Kq : lv s4 (k + 2) (V32 q)) by exact (lv_setl_same _ _ _ _ Kp).
  assert (Hrx : rmem (mem_bytes (s_mem s4)) hp te (Z.to_N q + 0) x).
  { replace (Z.to_N q + 0)%N with (Z.to_N p + N.of_nat (Z.to_nat i) * msize te)%N by (unfold q; lia).
    exact (elems_nth _ _ _ _ _ _ Hel Hx). }
  rewrite <- (app_nil_r (load_at (k + 2) 0 te)).
  apply (wp_load_at M _ (k + 2) q 0 te x s4 st _ _ hp Kq ltac:(unfold q; nia) ltac:(unfold q; nia) Hms Hrx).
  intros wsx Rx. apply wp_nil. split.
  - unfold s4, s3, s2, s1, setl. cbn [s_locals with_locals].
    rewrite (typeof_lset _ _ _ (V32 p)), (typeof_lset _ _ _ w2), (typeof_lset _ _ _ w1), (typeof_lset _ _ _ w0); try reflexivity.
    + exact Ht.
    + exact E0.
    + rewrite T0; reflexivity.
    + exact E1'.
    + rewrite T1; reflexivity.
    + exact E2'.
    + rewrite T2; reflexivity.
    + exact Kp.
  - exists hp. split.
    + apply grown_steps; [exact A | reflexivity | reflexivity |]. intros j Hj.
      unfold s4, s3, s2, s1, setl. cbn [s_locals with_locals].
      rewrite !nth_error_lset1_other by nlen. reflexivity.
    + exists x, wsx. split; [| split; [reflexivity | exact Rx]].
      destruct Hv as [-> | [loc ->]]; cbn [prim_sem]; replace (0 <=? i) with true by (symmetry; apply Z.leb_le; lia); exact Hx.
Qed.

(** ** [view_args]: carried tables read as array views *)

Lemma coerce_ref_ok : forall M run x k s st ws v hp (Q : state -> list val -> Prop),
  rflat (mem_bytes (s_mem s)) hp (YRef x) ws v -> arena (s_globals s) (s_mem s) hp ->
  nth_error (map typeof (s_locals s)) k = Some I32 ->
  (forall ls' ws', map typeof ls' = map typeof (s_locals s) -> (forall i, i <> k -> nth_error ls' i = nth_error (s_locals s) i) ->
     rflat (mem_bytes (s_mem s)) hp (YA x) ws' v -> Q (with_locals s ls') (rev ws' ++ st)) ->
  wp M run (coerce (YRef x) (YA x) k) s (rev ws ++ st) Q.
Proof.
  intros M run x k s st ws v hp Q H A Ek HQ.
  rewrite nth_error_map in Ek. destruct (nth_error (s_locals s) k) as [w0|] eqn:E0; [| discriminate].
  injection Ek as T0.
  destruct ws as [|[p|p] [|]]; destruct v; cbn [rflat] in H; try contradiction.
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
  - cbn [rflat]. split; [apply ld4_range |]. split; [apply ld4_range |]. rewrite N.add_0_r. unfold ldN in Ha. exact Ha.
Qed.

Lemma lslice_hd_type : forall ls k n a r, map typeof (lslice ls k (S n)) = a :: r -> nth_error (map typeof ls) k = Some a.
Proof.
  intros ls k n a r E. assert (E0 := f_equal (fun l => nth_error l 0) E). cbn beta in E0.
  rewrite nth_error_map, lslice_nth in E0. cbn in E0. rewrite Nat.add_0_r in E0. rewrite nth_error_map. exact E0.
Qed.

(** One argument: a table becomes its array view, any other value stays. *)
Lemma coerce_view : forall M run t k s st ws v hp (Q : state -> list val -> Prop),
  rflat (mem_bytes (s_mem s)) hp t ws v -> arena (s_globals s) (s_mem s) hp ->
  map typeof (lslice (s_locals s) k (nflat (as_arr t))) = flat (as_arr t) ->
  (forall ls' ws', map typeof ls' = map typeof (s_locals s) -> (forall i, i <> k -> nth_error ls' i = nth_error (s_locals s) i) ->
     rflat (mem_bytes (s_mem s)) hp (as_arr t) ws' v -> Q (with_locals s ls') (rev ws' ++ st)) ->
  wp M run (coerce t (as_arr t) k) s (rev ws ++ st) Q.
Proof.
  intros M run t k s st ws v hp Q H A Ht HQ.
  destruct t; try (cbn [as_arr coerce]; destruct s as [ls g m]; apply wp_nil; apply (HQ ls ws); auto; fail).
  eapply coerce_ref_ok; [exact H | exact A | | exact HQ].
  cbn [as_arr nflat flat length] in Ht. exact (lslice_hd_type _ _ _ _ _ Ht).
Qed.

Definition view_one (x : gty * (nat * nat)) : list instr :=
  let '(t, (k, k')) := x in get_vars k (nflat t) ++ coerce t (as_arr t) k'.

(** Each argument from its locals, as its view: the views' flat values on
    the stack; only locals from [n] change. *)
Lemma view_push : forall M run hp n ats ks ks' s st vs (P : state -> list val -> Prop),
  arena (s_globals s) (s_mem s) hp -> length ks = length ats -> length ks' = length ats ->
  menv (mem_bytes (s_mem s)) hp (s_locals s) (combine ats ks) vs -> mbound n (combine ats ks) ->
  Forall (fun e => (n <= snd e)%nat /\ map typeof (lslice (s_locals s) (snd e) (nflat (fst e))) = flat (fst e))
    (combine (map as_arr ats) ks') ->
  (forall ls' ws, map typeof ls' = map typeof (s_locals s) -> frame n (s_locals s) ls' ->
     rflats (mem_bytes (s_mem s)) hp (map as_arr ats) ws vs -> P (with_locals s ls') (rev ws ++ st)) ->
  wp M run (flat_map view_one (combine ats (combine ks ks'))) s st P.
Proof.
  intros M run hp n ats. induction ats as [|t ats IH]; intros ks ks' s st vs P A Lk Lk' Me B Fk HP.
  - cbn in Me. inversion Me; subst. cbn [combine flat_map]. destruct s as [ls g m]. apply wp_nil.
    exact (HP ls [] eq_refl (fun _ _ => eq_refl) eq_refl).
  - destruct ks as [|k ks]; [discriminate |]. destruct ks' as [|k' ks']; [discriminate |].
    injection Lk as Lk. injection Lk' as Lk'.
    cbn [combine map flat_map] in *. destruct vs as [|v vs]; [inversion Me |].
    apply Forall2_cons_inv in Me as [He Me]. unfold gloc in He. cbn [fst snd] in He.
    inversion B as [|? ? Bt B']; subst. cbn [fst snd] in Bt.
    inversion Fk as [|? ? [Hn Tk] Fk']; subst. cbn [fst snd] in Hn, Tk.
    cbn [view_one]. rewrite <- !app_assoc.
    apply wp_get_slice; [rewrite (rflat_length _ _ _ _ _ He); reflexivity |].
    apply wp_app. eapply coerce_view; [exact He | exact A | exact Tk |].
    intros ls1 ws1 T1 O1 R1.
    assert (F1 : frame n (s_locals s) ls1) by (intros i Hi; apply O1; lia).
    apply (IH ks ks' (with_locals s ls1) (rev ws1 ++ st) vs); cbn [s_locals s_mem s_globals with_locals].
    + exact A.
    + exact Lk.
    + exact Lk'.
    + eapply menv_after; [exact Me | exact B' | exact F1 | apply mono_refl].
    + exact B'.
    + eapply Forall_impl; [| exact Fk']. intros e [H1 H2]. split; [exact H1 |].
      rewrite (typeof_lslice _ (s_locals s) _ _ T1). exact H2.
    + intros ls2 ws2 T2 F2 R2.
      change (with_locals (with_locals s ls1) ls2) with (with_locals s ls2).
      rewrite app_assoc, <- rev_app_distr.
      apply HP.
      * rewrite T2. exact T1.
      * eapply frame_trans; [exact F1 | exact F2].
      * cbn [rflats map]. pose proof (rflat_length _ _ _ _ _ R1) as L1. unfold nflat in L1. rewrite <- L1.
        rewrite firstn_app_exact, skipn_app_exact. split; [exact R1 | exact R2].
Qed.

Lemma fresh_many_types : forall ts c ks c1 cE ls, fresh_many ts c = (ks, c1) -> ext c1 cE -> map typeof ls = c_locals cE ->
  Forall (fun e => map typeof (lslice ls (snd e) (nflat (fst e))) = flat (fst e)) (combine ts ks).
Proof.
  induction ts as [|t ts IH]; intros c ks c1 cE ls H He Hm; cbn in H.
  - injection H as <- <-. constructor.
  - destruct (fresh_many ts (mk_cst (c_locals c ++ flat t) (c_data c) (c_insts c))) as [ks' c2] eqn:E.
    injection H as <- <-. cbn [combine]. constructor.
    + cbn [fst snd]. destruct (fresh_many_ext _ _ _ _ E) as [X _].
      exact (proj2 (fresh_at ls c (flat t) cE Hm (ext_trans _ _ _ X He))).
    + exact (IH _ _ _ _ _ E He Hm).
Qed.

(** [view_args] then the code of the primitive on the views. *)
Lemma view_psim : forall L p ats c vc c1 rt cp c2, view_args ats c = (vc, c1) ->
  psim L p (map as_arr ats) c1 rt cp c2 -> psim L p ats c rt (vc ++ cp) c2.
Proof.
  intros L p ats c vc c1 rt cp c2 Hv [X2 W2].
  unfold view_args in Hv.
  destruct (fresh_many ats c) as [ks ca] eqn:Ef1.
  destruct (fresh_many (map as_arr ats) ca) as [ks' cb] eqn:Ef2.
  injection Hv as <- <-.
  destruct (fresh_many_ext _ _ _ _ Ef1) as [Xa [Lks Fa]].
  destruct (fresh_many_ext _ _ _ _ Ef2) as [Xb [Lks' Fb]]. rewrite length_map in Lks'.
  pose proof (ext_length _ _ Xa) as La. pose proof (ext_length _ _ Xb) as Lb.
  split; [eapply ext_trans; [exact Xa | eapply ext_trans; [exact Xb | exact X2]] |].
  intros M F s st hp cE ws vs Hlib He Hmo Ht A Ha.
  assert (HeB : ext cb cE) by (eapply ext_trans; [exact X2 | exact He]).
  rewrite <- app_assoc. apply wp_app.
  eapply (set_all_ok M (exec F M) ats c ks ca cE s ws vs st (mem_bytes (s_mem s)) hp);
    [exact Ef1 | eapply ext_trans; [exact Xb | exact HeB] | exact Ht | exact Ha |].
  intros ls1 T1 O1 Me1.
  apply wp_app.
  apply (view_push M (exec F M) hp (length (c_locals ca)) ats ks ks' (with_locals s ls1) st vs);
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
    assert (Fr : frame (length (c_locals c)) (s_locals s) ls2).
    { intros i Hi. rewrite F2 by lia. apply O1. lia. }
    eapply wp_mono; [| apply (W2 M F (with_locals s ls2) st hp cE ws2 vs Hlib He Hmo); cbn [s_locals s_mem s_globals with_locals]].
    + intros s' st' [Ht' [hp' [Gr' Rest]]]. split; [exact Ht' |]. exists hp'. split; [| exact Rest].
      eapply grown_trans; [| apply grown_locals; [exact A | exact Fr] | exact Gr']. lia.
    + rewrite T2, T1. exact Ht.
    + exact A.
    + exact R2.
Qed.

(** [cprim0] of a table read: inline [PLen]/[PGet] on arrays, else the
    library. *)
Lemma cprim0_reads_psim : forall L p ats c rt cp c', reads_tables p = true ->
  cprim0 L p ats c = Some (rt, cp, c') -> psim L p ats c rt cp c'.
Proof.
  intros L p ats c rt cp c' Hr Hc. pose proof Hc as Hc0.
  unfold cprim0 in Hc. destruct (existsb (gty_eqb YBot) ats) eqn:EB.
  { injection Hc as <- <- <-. split; [apply ext_refl |]. intros. apply wp_trap. }
  destruct p; cbn in Hr; try discriminate.
  all: destruct ats as [|ta [|tb [|x r]]]; try (apply lib_call_psim; exact Hc).
  all: destruct ta; try (apply lib_call_psim; exact Hc).
  all: try (apply len_psim; exact Hc0).
  all: try (destruct tb; try (apply lib_call_psim; exact Hc)).
  all: apply get_psim; exact Hc0.
Qed.

Print Assumptions view_psim.
Print Assumptions cprim0_reads_psim.

Print Assumptions len_psim.
Print Assumptions get_psim.
