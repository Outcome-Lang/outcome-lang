(** * Primitives: inline integer operators, library calls

    - [range_check_wp]: [range_check kr] on an i64 [wrap z] with [z] a
      signed 64-bit number: traps unless [in_range z], and otherwise
      leaves the value. The in-range path is all a caller needs: a
      template whose operands are bounded by [in_range] facts and small
      constants so that its result is statically in range can drop the
      check, with this lemma's continuation as the obligation.
    - [cprim0_int]: the inline [ONeg], [OAdd], [OSub], [OMul] on GIR
      integers (the product checked by dividing back).
    - [cprim_psim]: [cprim] for every primitive of [prim_ok] (no table
      reads, no concatenation, no [ODiv]/[OMod]/[PArith], no row
      conversions): inline or a library call ([lib_call_psim]).
    - [prim_sim]: the construct [XPrim] for those primitives. *)

From Stdlib Require Import ZArith NArith List Bool Lia.
From OC Require Import Types Order Expr Plan Gir WasmSub GirWasm GirWasmAlloc GirWasmProof GirWasmFrag GirWasmMem
  GirWasmSim.
Import ListNotations.

Local Open Scope Z_scope.

(** ** Arithmetic on representatives *)

Lemma signed64_small : forall z, - 2 ^ 63 <= z < 2 ^ 63 -> signed I64 (wrap I64 z) = z.
Proof.
  intros n [H1 H2].
  unfold signed, wrap, modulus, width. rewrite Z.mod_mod by lia.
  replace (64 - 1) with 63 by lia.
  destruct (Z.leb_spec 0 n) as [P | P].
  - rewrite Z.mod_small by lia. destruct (Z.ltb_spec n (2 ^ 63)); lia.
  - assert (E : n mod 2 ^ 64 = n + 2 ^ 64).
    { rewrite Z.mod_eq by lia. assert (n / 2 ^ 64 = -1) by (symmetry; apply Z.div_unique with (r := n + 2 ^ 64); lia). lia. }
    rewrite E. destruct (Z.ltb_spec (n + 2 ^ 64) (2 ^ 63)); lia.
Qed.

Lemma wrap64_add : forall x y, wrap I64 (wrap I64 x + wrap I64 y) = wrap I64 (x + y).
Proof. intros. unfold wrap. rewrite <- Z.add_mod by (unfold modulus; cbn; lia). reflexivity. Qed.

Lemma wrap64_sub : forall x y, wrap I64 (wrap I64 x - wrap I64 y) = wrap I64 (x - y).
Proof. intros. unfold wrap. rewrite <- Zminus_mod. reflexivity. Qed.

Lemma wrap64_mul : forall x y, wrap I64 (wrap I64 x * wrap I64 y) = wrap I64 (x * y).
Proof. intros. unfold wrap. rewrite <- Z.mul_mod by (unfold modulus; cbn; lia). reflexivity. Qed.

Lemma in_range_bounds : forall x, in_range x = true -> - 2 ^ 62 <= x <= 2 ^ 62 - 1.
Proof. intros x H. unfold in_range, int_min, int_max in H. apply andb_true_iff in H as [H1 H2]. lia. Qed.

Lemma in_range_iff : forall x, - 2 ^ 62 <= x <= 2 ^ 62 - 1 -> in_range x = true.
Proof. intros x H. unfold in_range, int_min, int_max. apply andb_true_iff. split; apply Z.leb_le; lia. Qed.

Lemma lor_b01 : forall b1 b2 : bool, wrap I32 (Z.lor (if b1 then 1 else 0) (if b2 then 1 else 0)) = if b1 || b2 then 1 else 0.
Proof. intros [|] [|]; reflexivity. Qed.

(** ** The range check *)

Lemma range_check_wp : forall M run kr s st z w (P : state -> list val -> Prop),
  nth_error (s_locals s) kr = Some w -> typeof w = I64 -> - 2 ^ 63 <= z < 2 ^ 63 ->
  (in_range z = true -> P (with_locals s (lset (s_locals s) kr [V64 (wrap I64 z)])) (V64 (wrap I64 z) :: st)) ->
  wp M run (range_check kr) s (V64 (wrap I64 z) :: st) P.
Proof.
  intros M run kr s st z w P Ew Tw Hz HP.
  assert (Hk : (kr < length (s_locals s))%nat) by (apply nth_error_Some; congruence).
  unfold range_check. apply wp_cons. cbn [step exec_basic].
  rewrite (set_val_lset _ _ (V64 (wrap I64 z)) w Ew Tw).
  set (s1 := with_locals s (lset (s_locals s) kr [V64 (wrap I64 z)])).
  assert (E1 : nth_error (s_locals s1) kr = Some (V64 (wrap I64 z))) by apply nth_error_lset1_same, Hk.
  apply wp_cons. cbn [step exec_basic mkval].
  apply wp_cons. cbn [step exec_basic as_t eval_rel bool_val].
  apply wp_lget with (w := V64 (wrap I64 z)); [exact E1 |].
  apply wp_cons. cbn [step exec_basic mkval].
  apply wp_cons. cbn [step exec_basic as_t eval_rel bool_val].
  apply wp_cons. cbn [step exec_basic as_t eval_bin mkval].
  rewrite ?wrap64_wrap, ?wrap32_b01. rewrite (signed64_small z Hz). rewrite ?lor_b01.
  rewrite !wrap_signed64 by reflexivity.
  apply wp_if. rewrite wrap32_b01.
  destruct (Z.ltb_spec z int_min) as [L1 | L1]; destruct (Z.ltb_spec int_max z) as [L2 | L2]; cbn [orb Z.eqb Pos.eqb].
  1-3: apply wp_trap.
  apply wp_nil. split; [reflexivity |].
  apply wp_lget with (w := V64 (wrap I64 z)); [exact E1 |]. apply wp_nil.
  apply HP. unfold in_range. apply andb_true_iff. split; apply Z.leb_le; lia.
Qed.

(** ** Locals set by inline code *)

Lemma frame_setl : forall n s k v, (n <= k)%nat -> (k < length (s_locals s))%nat ->
  frame n (s_locals s) (s_locals (with_locals s (lset (s_locals s) k [v]))).
Proof. intros n s k v L Hk i Hi. cbn [s_locals with_locals]. apply nth_error_lset1_other; [exact Hk | lia]. Qed.

(** Fresh locals [length (c_locals c) + i] of the types [x], from the
    final types. *)
Lemma locals_at : forall ls c x a cE, map typeof ls = c_locals cE -> c_locals cE = c_locals c ++ x ++ a ->
  forall i v, nth_error x i = Some v -> exists w, nth_error ls (length (c_locals c) + i) = Some w /\ typeof w = v.
Proof.
  intros ls c x a cE Hm E i v Hv.
  assert (Hn : nth_error (map typeof ls) (length (c_locals c) + i) = Some v).
  { rewrite Hm, E, nth_error_app2 by lia. replace (length (c_locals c) + i - length (c_locals c))%nat with i by lia.
    rewrite nth_error_app1; [exact Hv | apply nth_error_Some; congruence]. }
  rewrite nth_error_map in Hn. destruct (nth_error ls (length (c_locals c) + i)) as [w|]; [| discriminate].
  injection Hn as Hn. exists w. auto.
Qed.

Lemma grown_steps : forall n hp s s', arena (s_globals s) (s_mem s) hp -> s_globals s' = s_globals s -> s_mem s' = s_mem s ->
  frame n (s_locals s) (s_locals s') -> grown n hp s hp s'.
Proof.
  intros n hp s s' A Eg Em F. split; [exact F |]. split; [rewrite Eg; reflexivity |].
  split; [rewrite Eg, Em; exact A |]. rewrite Em. apply mono_refl.
Qed.

(** ** Inline integer operators *)

Ltac swrap := repeat (first [rewrite wrap64_wrap | rewrite wrap64_add | rewrite wrap64_sub | rewrite wrap64_mul]).

Ltac nlen := repeat (rewrite lset1_length; [| try nlen]); lia.

(** [ONeg]: [0 - x], range-checked. *)
Lemma neg_psim : forall L c rt cp c', cprim0 L (PUn ONeg) [YI] c = Some (rt, cp, c') -> psim L (PUn ONeg) [YI] c rt cp c'.
Proof.
  intros L c rt cp c' Hc. cbn in Hc. injection Hc as <- <- <-.
  split; [split; [exists [I64; I64]; cbn; rewrite <- app_assoc; reflexivity | split; exists []; cbn; rewrite app_nil_r; reflexivity] |].
  intros M F s st hp cE ws vs _ He Hmo Ht A Ha.
  destruct (rflats_one _ _ _ _ _ Ha) as [va [-> Ra]]. apply rflat_YI in Ra as [x [-> [-> Hx]]].
  destruct He as [[a Ea] _]. cbn [c_locals] in Ea. rewrite <- !app_assoc in Ea. cbn [app] in Ea.
  destruct (locals_at _ c [I64; I64] a cE Ht Ea 0 I64 eq_refl) as [w0 [E0 T0]].
  destruct (locals_at _ c [I64; I64] a cE Ht Ea 1 I64 eq_refl) as [w1 [E1 T1]].
  rewrite Nat.add_0_r in E0. rewrite length_app. cbn [length]. rewrite Nat.add_1_r.
  rewrite Nat.add_1_r in E1.
  assert (Hk1 : (S (length (c_locals c)) < length (s_locals s))%nat) by (apply nth_error_Some; congruence).
  assert (Hk0 : (length (c_locals c) < length (s_locals s))%nat) by lia.
  cbn [rev app]. apply wp_lset with (w := w0); [exact E0 | exact T0 |].
  apply wp_cons. cbn [step exec_basic mkval].
  apply wp_lget with (w := V64 (wrap I64 x)); [cbn [s_locals with_locals]; apply nth_error_lset1_same, Hk0 |].
  apply wp_cons. cbn [step exec_basic as_t eval_bin mkval]. swrap.
  pose proof (in_range_bounds x Hx) as Bx.
  eapply range_check_wp with (z := 0 - x).
  { cbn [s_locals with_locals]. rewrite nth_error_lset1_other by (exact Hk0 || lia). exact E1. }
  { exact T1. }
  { lia. }
  intros Hr. split.
  - cbn [s_locals with_locals]. rewrite (typeof_lset _ _ _ w1), (typeof_lset _ _ _ w0 E0); [exact Ht | rewrite T0; reflexivity | |].
    + rewrite nth_error_lset1_other by (exact Hk0 || lia). exact E1.
    + rewrite T1. reflexivity.
  - exists hp. split.
    + apply grown_steps; [exact A | reflexivity | reflexivity |]. intros i Hi. cbn [s_locals with_locals].
      rewrite nth_error_lset1_other by (try nlen). apply nth_error_lset1_other; [exact Hk0 | lia].
    + exists (GI (0 - x)), [V64 (wrap I64 (0 - x))]. split; [cbn; replace (- x) with (0 - x) by lia; rewrite Hr; reflexivity |].
      split; [reflexivity |]. cbn [rflat]. auto.
Qed.

(** The two operands into [ky], [kx], pushed back: the state after. *)
Lemma int_pre : forall M run kx ky rest s st x y wx wy P,
  nth_error (s_locals s) kx = Some wx -> typeof wx = I64 -> nth_error (s_locals s) ky = Some wy -> typeof wy = I64 ->
  kx <> ky ->
  wp M run rest (with_locals s (lset (lset (s_locals s) ky [V64 y]) kx [V64 x])) (V64 y :: V64 x :: st) P ->
  wp M run (ILocalSet ky :: ILocalSet kx :: ILocalGet kx :: ILocalGet ky :: rest) s (V64 y :: V64 x :: st) P.
Proof.
  intros M run kx ky rest s st x y wx wy P Ex Tx Ey Ty D H.
  assert (Hx : (kx < length (s_locals s))%nat) by (apply nth_error_Some; congruence).
  assert (Hy : (ky < length (s_locals s))%nat) by (apply nth_error_Some; congruence).
  apply wp_lset with (w := wy); [exact Ey | exact Ty |].
  apply wp_lset with (w := wx); [cbn [s_locals with_locals]; rewrite nth_error_lset1_other by (exact Hy || lia); exact Ex | exact Tx |].
  cbn [s_locals with_locals].
  apply wp_lget with (w := V64 x); [cbn [s_locals with_locals]; apply nth_error_lset1_same; rewrite lset1_length by exact Hy; exact Hx |].
  apply wp_lget with (w := V64 y); [cbn [s_locals with_locals]; rewrite nth_error_lset1_other by (rewrite ?lset1_length; lia); apply nth_error_lset1_same, Hy |].
  exact H.
Qed.

Lemma quot_back : forall x y m, y <> 0 -> - 2 ^ 63 <= m < 2 ^ 63 -> wrap I64 m = wrap I64 (x * y) ->
  Z.quot m y = x -> - 2 ^ 62 <= y <= 2 ^ 62 -> m = x * y.
Proof.
  intros x y m Hy Hm Ew Hq Hb.
  pose proof (Z.quot_rem' m y) as Ed. rewrite Hq in Ed.
  pose proof (Z.rem_bound_abs m y Hy) as Hr.
  assert (Hmod : (m - x * y) mod 2 ^ 64 = 0).
  { unfold wrap, modulus in Ew. cbn [width] in Ew. rewrite Zminus_mod, Ew, Z.sub_diag. reflexivity. }
  rewrite Ed in Hmod. replace (y * x + Z.rem m y - x * y) with (Z.rem m y) in Hmod by ring.
  apply Z.mod_divide in Hmod; [| lia]. destruct Hmod as [k Hk].
  assert (Hr0 : Z.rem m y = 0).
  { destruct (Z.eq_dec k 0) as [-> | Dk]; [lia |]. exfalso. assert (Z.abs (Z.rem m y) >= 2 ^ 64) by (rewrite Hk, Z.abs_mul; nia). lia. }
  lia.
Qed.

Lemma quot_small : forall m y, y <> 0 -> Z.abs (Z.quot m y) <= Z.abs m.
Proof.
  intros m y Hy. rewrite <- Z.quot_abs by exact Hy. rewrite Z.quot_div_nonneg by lia.
  apply Z.div_le_upper_bound; [lia |]. nia.
Qed.

Lemma wrap64_inj_small : forall a b, - 2 ^ 63 <= a < 2 ^ 63 -> - 2 ^ 63 <= b < 2 ^ 63 -> wrap I64 a = wrap I64 b -> a = b.
Proof. intros a b Ha Hb E. rewrite <- (signed64_small a Ha), <- (signed64_small b Hb), E. reflexivity. Qed.

(** [OAdd], [OSub], [OMul] on GIR integers. *)
Lemma int_psim : forall L o c rt cp c', (o = OAdd \/ o = OSub \/ o = OMul) ->
  cprim0 L (PBin o) [YI; YI] c = Some (rt, cp, c') -> psim L (PBin o) [YI; YI] c rt cp c'.
Proof.
  intros L o c rt cp c' Ho Hc.
  assert (Hc' : exists code, int_op o c = Some (code, c') /\ rt = YI /\ cp = code).
  { destruct Ho as [-> | [-> | ->]]; unfold cprim0 in Hc; cbn [existsb gty_eqb orb] in Hc;
      destruct (int_op _ c) as [[code c1]|] eqn:Ei; try discriminate; injection Hc as <- <- <-; exists code; auto. }
  clear Hc. destruct Hc' as [code [Hi [-> ->]]].
  unfold int_op, fresh_vt in Hi. cbn [fst snd c_locals c_data c_insts] in Hi.
  set (k := length (c_locals c)) in *.
  assert (X : ext c c') by (destruct Ho as [-> | [-> | ->]]; injection Hi as _ <-;
    (split; [exists [I64; I64; I64; I64]; cbn; rewrite <- !app_assoc; reflexivity | split; exists []; cbn; rewrite app_nil_r; reflexivity])).
  split; [exact X |].
  intros M F s st hp cE ws vs _ He Hmo Ht A Ha.
  assert (Ea : exists a, c_locals cE = c_locals c ++ [I64; I64; I64; I64] ++ a).
  { pose proof He as [[a Ea] _]. destruct Ho as [-> | [-> | ->]]; injection Hi as _ <-;
    cbn [c_locals] in *; exists a; rewrite Ea; rewrite <- !app_assoc; reflexivity. }
  destruct Ea as [a Ea].
  destruct (locals_at _ c _ a cE Ht Ea 0 I64 eq_refl) as [w0 [E0 T0]].
  destruct (locals_at _ c _ a cE Ht Ea 1 I64 eq_refl) as [w1 [E1 T1]].
  destruct (locals_at _ c _ a cE Ht Ea 2 I64 eq_refl) as [w2 [E2 T2]].
  destruct (locals_at _ c _ a cE Ht Ea 3 I64 eq_refl) as [w3 [E3 T3]].
  fold k in E0, E1, E2, E3. rewrite Nat.add_0_r in E0.
  assert (Hk3 : (k + 3 < length (s_locals s))%nat) by (apply nth_error_Some; congruence).
  replace (length (c_locals c ++ [I64])) with (k + 1)%nat in Hi by (rewrite length_app; reflexivity).
  replace (length ((c_locals c ++ [I64]) ++ [I64])) with (k + 2)%nat in Hi by (rewrite !length_app; cbn; lia).
  replace (length (((c_locals c ++ [I64]) ++ [I64]) ++ [I64])) with (k + 3)%nat in Hi by (rewrite !length_app; cbn; lia).
  destruct (rflats_two _ _ _ _ _ _ Ha) as [wa [wb [va [vb [-> [-> [Ra Rb]]]]]]].
  apply rflat_YI in Ra as [x [-> [-> Hx]]]. apply rflat_YI in Rb as [y [-> [-> Hy]]].
  pose proof (in_range_bounds x Hx) as Bx. pose proof (in_range_bounds y Hy) as By.
  rewrite rev_app_distr. cbn [rev app].
  (* the state after the two pops *)
  set (ls2 := lset (lset (s_locals s) (k + 1) [V64 (wrap I64 y)]) k [V64 (wrap I64 x)]).
  assert (L2 : length ls2 = length (s_locals s)) by (unfold ls2; nlen).
  assert (T2' : map typeof ls2 = map typeof (s_locals s)).
  { unfold ls2. rewrite (typeof_lset _ _ _ w0); [rewrite (typeof_lset _ _ _ w1 E1); [reflexivity | rewrite T1; reflexivity] | | rewrite T0; reflexivity].
    rewrite nth_error_lset1_other by lia. exact E0. }
  assert (O2 : forall i, (i < k \/ k + 1 < i)%nat -> nth_error ls2 i = nth_error (s_locals s) i).
  { intros i Hi'. unfold ls2. rewrite nth_error_lset1_other by nlen. apply nth_error_lset1_other; lia. }
  (* the end: [kr] set by the check; the post *)
  assert (Fin : forall z, z = x + y \/ z = x - y \/ z = x * y -> - 2 ^ 63 <= z < 2 ^ 63 ->
            prim_sem (PBin o) [GI x; GI y] = (if in_range z then Some (GI z) else None) ->
            wp M (exec F M) (range_check (k + 2)) (with_locals s ls2) (V64 (wrap I64 z) :: st)
              (fun s' st' => map typeof (s_locals s') = c_locals cE /\ exists hp', grown k hp s hp' s' /\
                 exists v res, prim_sem (PBin o) [GI x; GI y] = Some v /\ st' = rev res ++ st /\
                 rflat (mem_bytes (s_mem s')) hp' YI res v)).
  { intros z _ Hz Hs. eapply range_check_wp; [cbn [s_locals with_locals]; rewrite O2 by lia; exact E2 | exact T2 | exact Hz |].
    intros Hr. split.
    - cbn [s_locals with_locals]. rewrite (typeof_lset _ _ _ w2); [rewrite T2'; exact Ht | rewrite O2 by lia; exact E2 | rewrite T2; reflexivity].
    - exists hp. split.
      + apply grown_steps; [exact A | reflexivity | reflexivity |]. intros i Hi'. cbn [s_locals with_locals].
        rewrite nth_error_lset1_other by (rewrite ?L2; lia). apply O2. lia.
      + exists (GI z), [V64 (wrap I64 z)]. rewrite Hs, Hr. split; [reflexivity |]. split; [reflexivity |].
        cbn [rflat]. auto. }
  destruct Ho as [-> | [-> | ->]]; injection Hi as <- _; cbn [app].
  - apply (int_pre M (exec F M) k (k + 1)) with (wx := w0) (wy := w1); [exact E0 | exact T0 | exact E1 | exact T1 | lia |].
    apply wp_cons. cbn [step exec_basic as_t eval_bin mkval]. swrap.
    apply Fin; [left; reflexivity | lia | reflexivity].
  - apply (int_pre M (exec F M) k (k + 1)) with (wx := w0) (wy := w1); [exact E0 | exact T0 | exact E1 | exact T1 | lia |].
    apply wp_cons. cbn [step exec_basic as_t eval_bin mkval]. swrap.
    apply Fin; [right; left; reflexivity | lia | reflexivity].
  - apply (int_pre M (exec F M) k (k + 1)) with (wx := w0) (wy := w1); [exact E0 | exact T0 | exact E1 | exact T1 | lia |].
    apply wp_cons. cbn [step exec_basic as_t eval_bin mkval]. swrap.
    (* km := the wrapped product *)
    apply wp_lset with (w := w3); [cbn [s_locals with_locals]; rewrite O2 by lia; exact E3 | rewrite T3; reflexivity |].
    set (s3 := with_locals (with_locals s ls2) (lset ls2 (k + 3) [V64 (wrap I64 (x * y))])).
    assert (E3' : nth_error (s_locals s3) (k + 3) = Some (V64 (wrap I64 (x * y)))) by (apply nth_error_lset1_same; lia).
    assert (Ey3 : nth_error (s_locals s3) (k + 1) = Some (V64 (wrap I64 y))).
    { unfold s3. cbn [s_locals with_locals]. rewrite nth_error_lset1_other by lia. unfold ls2.
      rewrite nth_error_lset1_other by nlen. apply nth_error_lset1_same. lia. }
    assert (Ex3 : nth_error (s_locals s3) k = Some (V64 (wrap I64 x))).
    { unfold s3. cbn [s_locals with_locals]. rewrite nth_error_lset1_other by lia. unfold ls2. apply nth_error_lset1_same. nlen. }
    apply wp_lget with (w := V64 (wrap I64 y)); [exact Ey3 |].
    apply wp_cons. cbn [step exec_basic as_t bool_val]. rewrite wrap64_wrap.
    (* after the check, from [s3]: the product is [km] *)
    assert (Rest : - 2 ^ 63 <= x * y < 2 ^ 63 ->
              wp M (exec F M) ([ILocalGet (k + 3)] ++ range_check (k + 2)) s3 st
                (fun s' st' => map typeof (s_locals s') = c_locals cE /\ exists hp', grown k hp s hp' s' /\
                   exists v res, prim_sem (PBin OMul) [GI x; GI y] = Some v /\ st' = rev res ++ st /\
                   rflat (mem_bytes (s_mem s')) hp' YI res v)).
    { intros Hb. apply wp_lget with (w := V64 (wrap I64 (x * y))); [exact E3' |].
      eapply range_check_wp; [unfold s3; cbn [s_locals with_locals]; rewrite nth_error_lset1_other by lia; rewrite O2 by lia; exact E2 | exact T2 | exact Hb |].
      intros Hr. split.
      - unfold s3. cbn [s_locals with_locals].
        rewrite (typeof_lset _ _ _ w2), (typeof_lset _ _ _ w3); [rewrite T2'; exact Ht | rewrite O2 by lia; exact E3 | rewrite T3; reflexivity
          | rewrite nth_error_lset1_other by lia; rewrite O2 by lia; exact E2 | rewrite T2; reflexivity].
      - exists hp. split.
        + apply grown_steps; [exact A | reflexivity | reflexivity |]. intros i Hi'. unfold s3. cbn [s_locals with_locals].
          rewrite nth_error_lset1_other by nlen. rewrite nth_error_lset1_other by nlen. apply O2. lia.
        + exists (GI (x * y)), [V64 (wrap I64 (x * y))]. cbn [prim_sem dec eval_binop enc]. rewrite Hr.
          split; [reflexivity |]. split; [reflexivity |]. cbn [rflat]. auto. }
    apply wp_if. rewrite wrap32_b01. destruct (Z.eqb_spec (wrap I64 y) 0) as [Y0 | Y0]; cbn [Z.eqb Pos.eqb].
    + (* y = 0 *)
      assert (y = 0) by (apply wrap64_inj_small; [lia | lia | rewrite Y0; reflexivity]). subst y.
      apply wp_nil. split; [reflexivity |]. apply Rest. lia.
    + (* divide back *)
      apply wp_lget with (w := V64 (wrap I64 (x * y))); [exact E3' |].
      apply wp_lget with (w := V64 (wrap I64 y)); [exact Ey3 |].
      apply wp_cons. cbn [step exec_basic as_t eval_bin]. rewrite !wrap64_wrap.
      destruct (wrap I64 y =? 0) eqn:Ey0; [apply Z.eqb_eq in Ey0; contradiction |].
      set (m := signed I64 (wrap I64 (x * y))).
      assert (Hm : - 2 ^ 63 <= m < 2 ^ 63).
      { unfold m, signed. rewrite wrap64_wrap. pose proof (Z.mod_pos_bound (x * y) (2 ^ 64) ltac:(lia)).
        unfold wrap, modulus in *; cbn [width] in *. destruct (Z.ltb_spec ((x * y) mod 2 ^ 64) (2 ^ (64 - 1))); lia. }
      assert (Ewm : wrap I64 m = wrap I64 (x * y)).
      { unfold m. rewrite <- (wrap64_wrap (x * y)) at 2. unfold signed. rewrite wrap64_wrap.
        destruct (wrap I64 (x * y) <? 2 ^ (width I64 - 1)); [rewrite wrap64_wrap; reflexivity |].
        unfold wrap, modulus. rewrite Zminus_mod, Z.mod_same by (cbn; lia). rewrite Z.sub_0_r, !Z.mod_mod by (cbn; lia). reflexivity. }
      rewrite (signed64_small y) by lia.
      destruct (Z.quot m y =? 2 ^ (width I64 - 1)) eqn:Eq2; [exact I |].
      cbn [mkval].
      apply wp_lget with (w := V64 (wrap I64 x)); [exact Ex3 |].
      apply wp_cons. cbn [step exec_basic as_t eval_rel bool_val]. rewrite !wrap64_wrap.
      apply wp_if. rewrite wrap32_b01.
      destruct (Z.eqb_spec (wrap I64 (Z.quot m y)) (wrap I64 x)) as [Eqx | Neq]; cbn [negb Z.eqb Pos.eqb].
      * apply wp_nil. split; [reflexivity |]. apply wp_nil. split; [reflexivity |]. apply Rest.
        assert (Hy0 : y <> 0) by (intros ->; apply Y0; reflexivity).
        pose proof (quot_small m y Hy0) as Hqb.
        assert (Hq : Z.quot m y = x).
        { apply wrap64_inj_small; [| lia | exact Eqx]. split; [lia |]. apply Z.eqb_neq in Eq2. cbn [width] in Eq2. lia. }
        rewrite <- (quot_back x y m Hy0 Hm Ewm Hq ltac:(lia)). exact Hm.
      * apply wp_trap.
Qed.

(** ** [cprim] *)

(** The primitives proved here: no table reads (no [view_args]), not the
    chained concatenation, not [ODiv]/[OMod] (their inline code), not
    [PArith] (its template) and not the row conversions (their no-op
    code). *)
Definition prim_ok (p : prim) : bool :=
  match p with
  | PBin (OConcat | ODiv | OMod) => false
  | PArith _ | PRowEnc _ | PRowDec _ => false
  | _ => negb (reads_tables p)
  end.

Lemma cprim_psim : forall L p ats c rt cp c', prim_ok p = true ->
  cprim L p ats c = Some (rt, cp, c') -> psim L p ats c rt cp c'.
Proof.
  intros L p ats c rt cp c' Hp Hc.
  assert (Hr : reads_tables p = false)
    by (destruct p; try destruct o; cbn in Hp |- *; first [reflexivity | discriminate | apply negb_true_iff; exact Hp]).
  unfold cprim in Hc. rewrite Hr in Hc. cbn [andb] in Hc.
  pose proof Hc as Hc0.
  unfold cprim0 in Hc. destruct (existsb (gty_eqb YBot) ats) eqn:EB.
  { injection Hc as <- <- <-. split; [apply ext_refl |]. intros. apply wp_trap. }
  destruct p; try destruct o; cbn in Hp; try discriminate.
  (* [not] and the fragment's operators *)
  all: try (apply not_psim; exact Hc0).
  all: try (apply fop_psim; [reflexivity | exact Hc0]).
  (* integers inline, else the library *)
  all: try (apply lib_call_psim; exact Hc).
  all: destruct ats as [|ta [|tb [|x r]]]; try (apply lib_call_psim; exact Hc).
  all: destruct ta; try (apply lib_call_psim; exact Hc).
  all: try (apply neg_psim; exact Hc0).
  all: destruct tb; try (apply lib_call_psim; exact Hc).
  all: apply int_psim; [auto | exact Hc0].
Qed.

(** [XPrim] for any primitive whose code [cprim] simulates. *)
Lemma prim_gen : forall L, lib_ok alloc L -> forall db p es, p <> PBin OConcat ->
  (forall ats c rt cp c', cprim L p ats c = Some (rt, cp, c') -> psim L p ats c rt cp c') ->
  Forall (sime L db) es -> sime L db (XPrim p es).
Proof.
  intros L Hlib db p es Hp Hps IHes Gs Rs cc t code c' Hc.
  rewrite cexp_prim in Hc by exact Hp.
  destruct (cexps L db Gs Rs es cc) as [[[ats codes] c1]|] eqn:E1; [| discriminate].
  destruct (cprim L p ats c1) as [[[rt cp] c2]|] eqn:E2; [| discriminate].
  injection Hc as <- <- <-.
  assert (Hall : Forall (fun e => forall c t code c', cexp L db Gs Rs e c = Some (t, code, c') -> sim L db Gs Rs e c t code c') es)
    by (eapply Forall_impl; [| exact IHes]; intros e He; apply He).
  destruct (cexps_sim _ _ _ _ _ _ _ _ _ Hall E1) as [X1 W1].
  destruct (Hps _ _ _ _ _ E2) as [X2 W2].
  split; [eapply ext_trans; eauto |].
  intros M F G rho s st hp cE He Hi.
  apply wp_app. eapply wp_mono; [| apply (W1 M F G rho s st hp cE (ext_trans _ _ _ X2 He) Hi)].
  intros s1 st1 [Ht1 [hp1 [Gr1 [vs [wss [Evs [-> Rs1]]]]]]].
  eapply wp_mono; [| apply (W2 M F s1 st hp1 cE wss vs Hlib He (minv_mod _ _ _ _ _ _ _ _ _ _ _ Hi) Ht1
                               (proj1 (proj2 (proj2 Gr1))) Rs1)].
  intros s2 st2 [Ht2 [hp2 [Gr2 [v [res [Ev [-> Rr]]]]]]].
  split; [exact Ht2 |]. exists hp2. split; [eapply grown_trans; [apply ext_length, X1 | exact Gr1 | exact Gr2] |].
  exists v, res. split; [rewrite geval_prim, Evs; exact Ev | auto].
Qed.

Theorem prim_sim : forall L, lib_ok alloc L -> forall db p es, prim_ok p = true ->
  Forall (sime L db) es -> sime L db (XPrim p es).
Proof.
  intros L Hlib db p es Hp IHes. apply prim_gen; [exact Hlib | | | exact IHes].
  - intros ->. discriminate Hp.
  - intros ats c rt cp c'. apply cprim_psim, Hp.
Qed.

Print Assumptions range_check_wp.
Print Assumptions int_psim.
Print Assumptions prim_sim.
