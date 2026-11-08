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
  assert (L3 : forall j, (j < 3)%nat -> (k + j < length (s_locals s3))%nat).
  { intros j Hj. unfold s3, s2, s1, setl. cbn [s_locals with_locals]. rewrite !lset1_length. lia. }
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
  apply (wp_load_at M _ (k + 2) q 0 te x s4 [] _ _ hp Kq ltac:(unfold q; nia) ltac:(unfold q; nia) Hms Hrx).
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
      rewrite !nth_error_lset1_other by (rewrite ?lset1_length; lia). reflexivity.
    + exists x, wsx. split; [| split; [reflexivity | exact Rx]].
      destruct Hv as [-> | [loc ->]]; cbn [prim_sem]; replace (0 <=? i) with true by (symmetry; apply Z.leb_le; lia); exact Hx.
Qed.

Print Assumptions len_psim.
Print Assumptions get_psim.
