(** * [PArith] modulo a positive divisor: the code is the template's value

    [GirWasm.mod_tmpl] compiles [CBin OMod e (CVar j)], [e] made of [+],
    [-], [*] over arguments, modulo the divisor [m] (argument [j]): every
    leaf reduced by [rem] and a sign fix, every [+]/[-] followed by one
    conditional correction, every [*] formed bit by bit (or directly when
    both operands are below [2^31]). This file proves that the code pushes
    exactly [teval]'s value of the template, a GIR integer, or traps
    (when [m <= 0]):

    - the morphism: [Z.modulo] by [m > 0] commutes with [+], [-], [*]
      ([Z.add_mod], [Zminus_mod], [Z.mul_mod]), and [rem] then the sign fix
      is [Z.modulo] ([rem_mod]);
    - the i64 steps: [add_fix_ok] (sum below [2m]), [neg_fix_ok] (a value
      in [(-m, m)]), [leaf_ok], [round_ok] (one bit of the product),
      [rounds_ok] (bits [n-1] .. [0]: [(x * y) mod m]), [mul_mod_ok];
    - [mod_code_ok] over the subtree, and [mod_tmpl_ok], [tmpl_code]'s
      [mod_form] case in [tsim] shape: [tsim] is the specification a proof
      of [tmpl_code] (by induction on the template) states for each
      subtree, and [mod_tmpl_tsim] is its [mod_form] case.

    Everything here runs on any [run] (the code has no call and no loop). *)

From Stdlib Require Import ZArith NArith List Bool Lia.
From OC Require Import Types Order Expr Plan Gir WasmSub GirWasm GirWasmProof GirWasmFrag GirWasmLoop GirWasmSim.
Import ListNotations.

Local Open Scope Z_scope.

(** ** Arithmetic *)

Lemma wrap64_small : forall z, 0 <= z < 2 ^ 64 -> wrap I64 z = z.
Proof. intros z H. unfold wrap, modulus, width. apply Z.mod_small. exact H. Qed.

Lemma signed64_wrap : forall z, - 2 ^ 63 <= z < 2 ^ 63 -> signed I64 (wrap I64 z) = z.
Proof.
  intros z H. unfold signed, wrap, modulus, width. rewrite Z.mod_mod by lia.
  replace (64 - 1) with 63 by lia.
  destruct (Z.leb_spec 0 z) as [P | P].
  - rewrite Z.mod_small by lia. destruct (Z.ltb_spec z (2 ^ 63)); lia.
  - assert (E : z mod 2 ^ 64 = z + 2 ^ 64).
    { rewrite <- (Z.mod_add z 1 (2 ^ 64)) by lia. apply Z.mod_small. lia. }
    rewrite E. destruct (Z.ltb_spec (z + 2 ^ 64) (2 ^ 63)); lia.
Qed.

Lemma mod_q : forall a m q r, 0 <= r < m -> a = m * q + r -> a mod m = r.
Proof.
  intros a m q r H E. subst a. rewrite Z.add_comm, (Z.mul_comm m q), Z.mod_add by lia. apply Z.mod_small. exact H.
Qed.

Lemma mod_range : forall a m, 0 < m -> 0 <= a mod m < m.
Proof. intros. apply Z.mod_pos_bound. exact H. Qed.

Lemma rem_bound : forall x m, 0 < m -> - m < Z.rem x m < m.
Proof.
  intros x m Hm. destruct (Z.leb_spec 0 x) as [P | P].
  - pose proof (Z.rem_bound_pos x m P Hm). lia.
  - replace x with (- (- x)) by lia. rewrite Z.rem_opp_l by lia.
    pose proof (Z.rem_bound_pos (- x) m ltac:(lia) Hm). lia.
Qed.

Lemma rem_mod : forall x m, 0 < m -> Z.rem x m mod m = x mod m.
Proof.
  intros x m Hm. rewrite (Z.quot_rem' x m) at 2.
  rewrite Z.add_comm, (Z.mul_comm m), Z.mod_add by lia. reflexivity.
Qed.

(** One bit of the multiplier: [y >> j] is twice [y >> (j + 1)] plus its
    lowest bit. *)
Lemma shiftr_split : forall y j, 0 <= j -> Z.shiftr y j = 2 * Z.shiftr y (j + 1) + Z.shiftr y j mod 2.
Proof.
  intros y j Hj. rewrite <- (Z.shiftr_shiftr y j 1) by lia. rewrite (Z.shiftr_div_pow2 (Z.shiftr y j) 1) by lia.
  change (2 ^ 1) with 2. apply Z.div_mod. lia.
Qed.

Lemma round_math : forall x y m j, 0 < m -> 0 <= j ->
  (((x * Z.shiftr y (j + 1)) mod m + (x * Z.shiftr y (j + 1)) mod m) mod m + x * (Z.shiftr y j mod 2)) mod m
  = (x * Z.shiftr y j) mod m.
Proof.
  intros x y m j Hm Hj. rewrite Zplus_mod_idemp_l.
  replace ((x * Z.shiftr y (j + 1)) mod m + (x * Z.shiftr y (j + 1)) mod m)
    with (2 * ((x * Z.shiftr y (j + 1)) mod m)) by lia.
  rewrite <- Zplus_mod_idemp_l, Z.mul_mod_idemp_r, Zplus_mod_idemp_l by lia.
  f_equal. rewrite (shiftr_split y j Hj) at 2. ring.
Qed.

Lemma shiftr_range : forall y j, 0 <= y -> 0 <= j -> 0 <= Z.shiftr y j <= y.
Proof.
  intros y j Hy Hj. rewrite Z.shiftr_div_pow2 by lia. split.
  - apply Z.div_pos; [lia | apply Z.pow_pos_nonneg; lia].
  - apply Z.div_le_upper_bound; [apply Z.pow_pos_nonneg; lia |].
    pose proof (Z.pow_pos_nonneg 2 j ltac:(lia) Hj). nia.
Qed.

Lemma shiftr_big : forall y n, 0 <= y < 2 ^ n -> 0 <= n -> Z.shiftr y n = 0.
Proof.
  intros y n Hy Hn. rewrite Z.shiftr_div_pow2 by lia. apply Z.div_small. exact Hy.
Qed.

(** ** Locals that may change *)

(** Only the locals [K] may change; their types, the other locals, the
    globals and the memory are kept. *)
Definition chg (K : list nat) (s s' : state) : Prop :=
  map typeof (s_locals s') = map typeof (s_locals s) /\ s_globals s' = s_globals s /\ s_mem s' = s_mem s /\
  forall i, ~ In i K -> nth_error (s_locals s') i = nth_error (s_locals s) i.

Lemma chg_refl : forall K s, chg K s s.
Proof. intros. repeat split; reflexivity. Qed.

Lemma chg_trans : forall K s1 s2 s3, chg K s1 s2 -> chg K s2 s3 -> chg K s1 s3.
Proof.
  intros K s1 s2 s3 [T1 [G1 [M1 L1]]] [T2 [G2 [M2 L2]]].
  split; [congruence | split; [congruence | split; [congruence |]]].
  intros i Hi. rewrite L2, L1 by exact Hi. reflexivity.
Qed.

Lemma chg_mono : forall K K' s s', incl K K' -> chg K s s' -> chg K' s s'.
Proof.
  intros K K' s s' Hi [T [G [M L]]]. split; [exact T | split; [exact G | split; [exact M |]]].
  intros i Ni. apply L. intros I. apply Ni, Hi, I.
Qed.

Lemma chg_setl : forall K s k v w, In k K -> lv s k w -> typeof w = typeof v -> chg K s (setl s k v).
Proof.
  intros K s k v w Hk Hw Ht. unfold setl, lv in *. cbn [s_locals s_globals s_mem with_locals].
  assert (Hl : (k < length (s_locals s))%nat) by (apply nth_error_Some; congruence).
  split; [exact (typeof_lset _ _ _ _ Hw Ht) | split; [reflexivity | split; [reflexivity |]]].
  intros i Hi. apply nth_error_lset1_other; [exact Hl |]. intros ->. apply Hi, Hk.
Qed.

Lemma chg_lv : forall K s s' i u, chg K s s' -> ~ In i K -> lv s i u -> lv s' i u.
Proof. intros K s s' i u [_ [_ [_ L]]] Ni H. unfold lv in *. rewrite L by exact Ni. exact H. Qed.

Definition is64 (s : state) (k : nat) : Prop := exists z, lv s k (V64 z).

Lemma chg_is64 : forall K s s' k, chg K s s' -> is64 s k -> is64 s' k.
Proof.
  intros K s s' k [T _] [z H]. unfold lv in *.
  assert (E := f_equal (fun l => nth_error l k) T). cbn beta in E. rewrite !nth_error_map, H in E.
  destruct (nth_error (s_locals s') k) as [[a|a]|] eqn:E2; cbn in E; try discriminate. exists a. exact E2.
Qed.

Lemma chg_frame : forall K n s s', chg K s s' -> (forall k, In k K -> (n <= k)%nat) -> frame n (s_locals s) (s_locals s').
Proof.
  intros K n s s' [_ [_ [_ L]]] HK i Hi. apply L. intros I. specialize (HK i I). lia.
Qed.

(** ** Instructions on i64 values *)

Lemma wp_ltee : forall M run k rest s st P v w, lv s k w -> typeof w = typeof v ->
  wp M run rest (setl s k v) (v :: st) P -> wp M run (ILocalTee k :: rest) s (v :: st) P.
Proof. intros. apply wp_cons. cbn [step exec_basic]. unfold lv in H. rewrite (set_val_lset _ _ _ _ H H0). exact H1. Qed.

Lemma wp_bin64 : forall M run o a b r rest s st P, eval_bin I64 o (wrap I64 a) (wrap I64 b) = Some r ->
  wp M run rest s (V64 (wrap I64 r) :: st) P -> wp M run (IBin I64 o :: rest) s (V64 b :: V64 a :: st) P.
Proof. intros. apply wp_cons. cbn [step exec_basic as_t]. rewrite H. exact H0. Qed.

Lemma wp_rel64 : forall M run o a b rest s st P,
  wp M run rest s (bool_val (eval_rel I64 o (wrap I64 a) (wrap I64 b)) :: st) P ->
  wp M run (IRel I64 o :: rest) s (V64 b :: V64 a :: st) P.
Proof. intros. apply wp_cons. exact H. Qed.

Lemma wp_const64 : forall M run z rest s st P,
  wp M run rest s (V64 (wrap I64 z) :: st) P -> wp M run (IConst I64 z :: rest) s st P.
Proof. intros. apply wp_cons. exact H. Qed.

Lemma wp_select : forall M run (b : bool) a1 a2 rest s st P,
  wp M run rest s (V64 (if b then a1 else a2) :: st) P ->
  wp M run (ISelect :: rest) s (bool_val b :: V64 a2 :: V64 a1 :: st) P.
Proof. intros. apply wp_cons. cbn [step exec_basic bool_val typeof vt_eqb]. destruct b; exact H. Qed.

Lemma wp_lget' : forall M run k rest s st P w, lv s k w -> wp M run rest s (w :: st) P -> wp M run (ILocalGet k :: rest) s st P.
Proof. intros. eapply wp_lget; eassumption. Qed.

(** Proves [lv (setl .. (setl s k1 v1) ..) i u] from [lv s i u] and the
    indices' distinctness. *)
Ltac lvs :=
  match goal with
  | |- lv (setl ?s ?k ?v) ?k _ => eapply lv_setl_same; lvs
  | |- lv (setl ?s ?k ?v) ?i _ => eapply lv_setl_other; [lvs | lia | lvs]
  | |- lv _ _ _ => eassumption
  end.

Ltac lget v := apply wp_lget' with (w := v); [lvs |].

(** ** The fixes after [+], [-], [rem] *)

Lemma add_fix_ok : forall M run kt km s st x y m zt rest P,
  kt <> km -> lv s kt (V64 zt) -> lv s km (V64 m) -> 0 < m < 2 ^ 62 -> 0 <= x < m -> 0 <= y < m ->
  wp M run rest (setl s kt (V64 (x + y))) (V64 ((x + y) mod m) :: st) P ->
  wp M run (IBin I64 BAdd :: add_fix kt km ++ rest) s (V64 y :: V64 x :: st) P.
Proof.
  intros M run kt km s st x y m zt rest P D Ht Hm Rm Rx Ry HP.
  assert (Ex : wrap I64 x = x) by (apply wrap64_small; lia).
  assert (Ey : wrap I64 y = y) by (apply wrap64_small; lia).
  assert (Em : wrap I64 m = m) by (apply wrap64_small; lia).
  assert (Exy : wrap I64 (x + y) = x + y) by (apply wrap64_small; lia).
  eapply wp_bin64; [cbn [eval_bin]; reflexivity |]. rewrite Ex, Ey, wrap_wrap, Exy.
  unfold add_fix. cbn [app].
  eapply wp_ltee; [exact Ht | reflexivity |].
  lget (V64 m).
  eapply wp_bin64; [cbn [eval_bin]; reflexivity |]. rewrite Exy, Em, wrap_wrap.
  lget (V64 (x + y)). lget (V64 (x + y)). lget (V64 m).
  apply wp_rel64. cbn [eval_rel]. rewrite Exy, Em.
  apply wp_select.
  replace (if m <=? x + y then wrap I64 (x + y - m) else x + y) with ((x + y) mod m); [exact HP |].
  destruct (Z.leb_spec m (x + y)).
  - rewrite wrap64_small by lia. apply mod_q with (q := 1); lia.
  - apply mod_q with (q := 0); lia.
Qed.

Lemma neg_fix_ok : forall M run kt km s st d m zt rest P,
  kt <> km -> lv s kt (V64 zt) -> lv s km (V64 m) -> 0 < m < 2 ^ 62 -> - m < d < m ->
  wp M run rest (setl s kt (V64 (wrap I64 d))) (V64 (d mod m) :: st) P ->
  wp M run (neg_fix kt km ++ rest) s (V64 (wrap I64 d) :: st) P.
Proof.
  intros M run kt km s st d m zt rest P D Ht Hm Rm Rd HP.
  assert (Em : wrap I64 m = m) by (apply wrap64_small; lia).
  unfold neg_fix. cbn [app].
  eapply wp_ltee; [exact Ht | reflexivity |].
  lget (V64 m).
  eapply wp_bin64; [cbn [eval_bin]; reflexivity |]. rewrite Em, !wrap_wrap, wrap_add_l.
  lget (V64 (wrap I64 d)). lget (V64 (wrap I64 d)).
  apply wp_const64. apply wp_rel64. cbn [eval_rel].
  rewrite !wrap_wrap, (signed64_wrap d) by lia. rewrite (signed64_wrap 0) by lia.
  apply wp_select.
  replace (if d <? 0 then wrap I64 (d + m) else wrap I64 d) with (d mod m); [exact HP |].
  destruct (Z.ltb_spec d 0).
  - rewrite wrap64_small by lia. apply mod_q with (q := -1); lia.
  - rewrite wrap64_small by lia. apply mod_q with (q := 0); lia.
Qed.

(** A leaf: argument [x] (a GIR integer) in local [k]. *)
Lemma leaf_ok : forall M run k kt km s st x m zt rest P,
  kt <> km -> lv s kt (V64 zt) -> lv s km (V64 m) -> 0 < m < 2 ^ 62 ->
  lv s k (V64 (wrap I64 x)) -> in_range x = true ->
  wp M run rest (setl s kt (V64 (wrap I64 (Z.rem x m)))) (V64 (x mod m) :: st) P ->
  wp M run (ILocalGet k :: ILocalGet km :: IBin I64 BRemS :: neg_fix kt km ++ rest) s st P.
Proof.
  intros M run k kt km s st x m zt rest P D Ht Hm Rm Hk Hx HP.
  assert (Em : wrap I64 m = m) by (apply wrap64_small; lia).
  cbn [app]. lget (V64 (wrap I64 x)). lget (V64 m).
  eapply wp_bin64.
  { cbn [eval_bin]. rewrite Em. destruct (Z.eqb_spec m 0); [lia |]. reflexivity. }
  pose proof (signed64_wrap m ltac:(lia)) as Sm. rewrite Em in Sm.
  rewrite !wrap_wrap, (wrap_signed64 x Hx), Sm.
  apply neg_fix_ok with (zt := zt) (m := m); try assumption. { apply rem_bound. lia. }
  rewrite rem_mod by lia. exact HP.
Qed.

(** ** Products *)

Lemma round_ok : forall M run kx ky kr kt km s st x y m r j rest P,
  kt <> km -> kx <> kt -> ky <> kt -> kr <> kt -> kr <> km -> kx <> kr -> ky <> kr ->
  is64 s kt -> lv s kx (V64 x) -> lv s ky (V64 y) -> lv s kr (V64 r) -> lv s km (V64 m) ->
  0 < m < 2 ^ 62 -> 0 <= x < m -> 0 <= y < m -> 0 <= r < m -> 0 <= j < 62 ->
  (forall s', chg [kt; kr] s s' -> lv s' kr (V64 (((r + r) mod m + x * (Z.shiftr y j mod 2)) mod m)) ->
     wp M run rest s' st P) ->
  wp M run (mul_round kx ky kr kt km j ++ rest) s st P.
Proof.
  intros M run kx ky kr kt km s st x y m r j rest P D1 D2 D3 D4 D5 D6 D7 [zt Ht] Hx Hy Hr Hm Rm Rx Ry Rr Rj HP.
  unfold mul_round. rewrite <- !app_assoc. cbn [app].
  lget (V64 r). lget (V64 r).
  apply add_fix_ok with (zt := zt) (m := m); try assumption.
  cbn [app].
  lget (V64 x). lget (V64 y).
  apply wp_const64.
  assert (Ey : wrap I64 y = y) by (apply wrap64_small; lia).
  assert (Ej : wrap I64 (wrap I64 j) = j) by (rewrite wrap_wrap; apply wrap64_small; lia).
  pose proof (shiftr_range y j ltac:(lia) ltac:(lia)) as Rs.
  eapply wp_bin64; [cbn [eval_bin]; reflexivity |]. rewrite Ey, Ej.
  replace (j mod width I64) with j by (cbn [width]; rewrite Z.mod_small; lia).
  rewrite (wrap64_small (Z.shiftr y j)) by lia.
  apply wp_const64.
  eapply wp_bin64; [cbn [eval_bin]; reflexivity |].
  rewrite (wrap64_small (Z.shiftr y j)) by lia. change (wrap I64 (wrap I64 1)) with 1.
  replace (Z.land (Z.shiftr y j) 1) with (Z.shiftr y j mod 2)
    by (change 2 with (2 ^ 1); rewrite <- Z.land_ones by lia; reflexivity).
  pose proof (Z.mod_pos_bound (Z.shiftr y j) 2 ltac:(lia)) as Rb.
  rewrite (wrap64_small (Z.shiftr y j mod 2)) by lia.
  eapply wp_bin64; [cbn [eval_bin]; reflexivity |].
  rewrite (wrap64_small x), (wrap64_small (Z.shiftr y j mod 2)) by lia.
  assert (Rxb : 0 <= x * (Z.shiftr y j mod 2) < m) by nia.
  rewrite ?wrap_wrap, (wrap64_small (x * _)) by lia.
  pose proof (mod_range (r + r) m ltac:(lia)) as R2.
  apply add_fix_ok with (zt := r + r) (m := m); try assumption; try lvs; try lia.
  cbn [app]. eapply wp_lset'; [lvs | reflexivity |].
  apply HP.
  - apply chg_trans with (s2 := setl (setl s kt (V64 (r + r))) kt (V64 ((r + r) mod m + x * (Z.shiftr y j mod 2)))).
    + apply chg_trans with (s2 := setl s kt (V64 (r + r))).
      * eapply chg_setl; [left; reflexivity | exact Ht | reflexivity].
      * eapply chg_setl; [left; reflexivity | lvs | reflexivity].
    + eapply chg_setl; [right; left; reflexivity | lvs | reflexivity].
  - apply lv_setl_same with (w := V64 r). lvs.
Qed.

Lemma rounds_ok : forall n M run kx ky kr kt km s st x y m rest P,
  kt <> km -> kx <> kt -> ky <> kt -> kr <> kt -> kr <> km -> kx <> kr -> ky <> kr -> kx <> km -> ky <> km ->
  is64 s kt -> lv s kx (V64 x) -> lv s ky (V64 y) -> lv s km (V64 m) ->
  0 < m < 2 ^ 62 -> 0 <= x < m -> 0 <= y < m -> (n <= 62)%nat ->
  lv s kr (V64 ((x * Z.shiftr y (Z.of_nat n)) mod m)) ->
  (forall s', chg [kt; kr] s s' -> lv s' kr (V64 ((x * y) mod m)) -> wp M run rest s' st P) ->
  wp M run (mul_rounds kx ky kr kt km n ++ rest) s st P.
Proof.
  induction n as [|n IH]; intros M run kx ky kr kt km s st x y m rest P D1 D2 D3 D4 D5 D6 D7 D8 D9 Ht Hx Hy Hm Rm Rx Ry Hn Hr HP.
  - cbn [mul_rounds app]. apply HP; [apply chg_refl |]. rewrite Z.shiftr_0_r in Hr. exact Hr.
  - cbn [mul_rounds]. rewrite <- app_assoc.
    pose proof (mod_range (x * Z.shiftr y (Z.of_nat (S n))) m ltac:(lia)) as Rr.
    apply round_ok with (x := x) (y := y) (m := m) (r := (x * Z.shiftr y (Z.of_nat (S n))) mod m); try assumption; [lia |].
    intros s1 C1 H1.
    apply IH with (x := x) (y := y) (m := m); try assumption; try lia.
    + exact (chg_is64 _ _ _ _ C1 Ht).
    + apply (chg_lv _ _ _ _ _ C1); [cbn; intuition lia | exact Hx].
    + apply (chg_lv _ _ _ _ _ C1); [cbn; intuition lia | exact Hy].
    + apply (chg_lv _ _ _ _ _ C1); [cbn; intuition lia | exact Hm].
    + rewrite Nat2Z.inj_succ, <- Z.add_1_r, round_math in H1 by lia. exact H1.
    + intros s2 C2 H2. apply HP; [exact (chg_trans _ _ _ _ C1 C2) | exact H2].
Qed.


Lemma wp_and32 : forall M run (b1 b2 : bool) rest s st P,
  wp M run rest s (bool_val (b1 && b2) :: st) P ->
  wp M run (IBin I32 BAnd :: rest) s (bool_val b2 :: bool_val b1 :: st) P.
Proof. intros. apply wp_cons. destruct b1, b2; exact H. Qed.

Lemma wp_if_true : forall M run a b rest s st P,
  wp M run a s [] (fun s1 st1 => st1 = [] /\ wp M run rest s1 st P) ->
  wp M run (IIf None a b :: rest) s (bool_val true :: st) P.
Proof. intros. apply wp_if. exact H. Qed.

Lemma wp_if_false : forall M run a b rest s st P,
  wp M run b s [] (fun s1 st1 => st1 = [] /\ wp M run rest s1 st P) ->
  wp M run (IIf None a b :: rest) s (bool_val false :: st) P.
Proof. intros. apply wp_if. exact H. Qed.

Lemma mul_mod_ok : forall M run kx ky kr kt km s st x y m rest P,
  kt <> km -> kx <> kt -> ky <> kt -> kr <> kt -> kr <> km -> kx <> kr -> ky <> kr -> kx <> km -> ky <> km -> kx <> ky ->
  is64 s kt -> is64 s kx -> is64 s ky -> is64 s kr -> lv s km (V64 m) ->
  0 < m < 2 ^ 62 -> 0 <= x < m -> 0 <= y < m ->
  (forall s', chg [kt; kx; ky; kr] s s' -> wp M run rest s' (V64 ((x * y) mod m) :: st) P) ->
  wp M run (mul_mod kx ky kr kt km ++ rest) s (V64 y :: V64 x :: st) P.
Proof.
  intros M run kx ky kr kt km s st x y m rest P D1 D2 D3 D4 D5 D6 D7 D8 D9 D10 Ht [zx Hx] [zy Hy] [zr Hr] Hm Rm Rx Ry HP.
  assert (Ex : wrap I64 x = x) by (apply wrap64_small; lia).
  assert (Ey : wrap I64 y = y) by (apply wrap64_small; lia).
  assert (Em : wrap I64 m = m) by (apply wrap64_small; lia).
  unfold mul_mod. cbn [app].
  eapply wp_lset'; [exact Hy | reflexivity |].
  eapply wp_lset'; [lvs | reflexivity |].
  set (s1 := setl (setl s ky (V64 y)) kx (V64 x)).
  assert (C1 : chg [kt; kx; ky; kr] s s1).
  { apply chg_trans with (s2 := setl s ky (V64 y)).
    - apply chg_setl with (w := V64 zy); [cbn; tauto | exact Hy | reflexivity].
    - apply chg_setl with (w := V64 zx); [cbn; tauto | lvs | reflexivity]. }
  assert (Hx1 : lv s1 kx (V64 x)) by (unfold s1; lvs).
  assert (Hy1 : lv s1 ky (V64 y)) by (unfold s1; lvs).
  assert (Hm1 : lv s1 km (V64 m)) by (unfold s1; lvs).
  assert (Hr1 : lv s1 kr (V64 zr)) by (unfold s1; lvs).
  assert (Ht1 : is64 s1 kt) by exact (chg_is64 _ _ _ _ C1 Ht).
  clearbody s1. clear Hx Hy Hr.
  lget (V64 x). apply wp_const64. apply wp_rel64. cbn [eval_rel]. rewrite Ex.
  lget (V64 y). apply wp_const64. apply wp_rel64. cbn [eval_rel]. rewrite Ey.
  change (wrap I64 (wrap I64 (2 ^ 31))) with (2 ^ 31).
  apply wp_and32.
  (* after the [if]: [kr] holds the product *)
  assert (After : forall s2, chg [kt; kx; ky; kr] s1 s2 -> lv s2 kr (V64 ((x * y) mod m)) ->
            wp M run (ILocalGet kr :: rest) s2 st P).
  { intros s2 C2 H2. lget (V64 ((x * y) mod m)). apply HP. exact (chg_trans _ _ _ _ C1 C2). }
  pose proof (mod_range (x * y) m ltac:(lia)) as Rxy.
  destruct ((x <? 2 ^ 31) && (y <? 2 ^ 31)) eqn:B.
  - (* both below 2^31: the product fits *)
    apply andb_true_iff in B as [Bx By]. apply Z.ltb_lt in Bx. apply Z.ltb_lt in By.
    apply wp_if_true.
    lget (V64 x). lget (V64 y).
    eapply wp_bin64; [cbn [eval_bin]; reflexivity |]. rewrite Ex, Ey, wrap_wrap.
    rewrite (wrap64_small (x * y)) by nia.
    lget (V64 m).
    eapply wp_bin64.
    { cbn [eval_bin]. rewrite Em, (wrap64_small (x * y)) by nia. destruct (Z.eqb_spec m 0); [lia |]. reflexivity. }
    rewrite (wrap64_small ((x * y) mod m)) by lia.
    eapply wp_lset'; [exact Hr1 | reflexivity |].
    apply wp_nil. split; [reflexivity |].
    apply After; [eapply chg_setl; [cbn; tauto | exact Hr1 | reflexivity] |].
    apply lv_setl_same with (w := V64 zr). exact Hr1.
  - (* bit by bit *)
    apply wp_if_false. cbn [app].
    rewrite <- (app_nil_r (mul_rounds kx ky kr kt km 62)).
    apply wp_const64. eapply wp_lset'; [exact Hr1 | reflexivity |].
    apply rounds_ok with (x := x) (y := y) (m := m); try assumption; try lia.
    + exact (chg_is64 _ _ _ _ (chg_setl [kt; kr] s1 kr (V64 (wrap I64 0)) (V64 zr) ltac:(cbn; tauto) Hr1 eq_refl) Ht1).
    + lvs.
    + lvs.
    + lvs.
    + rewrite (shiftr_big y (Z.of_nat 62)) by lia. rewrite Z.mul_0_r, Z.mod_0_l by lia.
      apply lv_setl_same with (w := V64 zr). exact Hr1.
    + intros s2 C2 H2. apply wp_nil. split; [reflexivity |].
      apply After; [| exact H2].
      apply chg_trans with (s2 := setl s1 kr (V64 (wrap I64 0))).
      * eapply chg_setl; [cbn; tauto | exact Hr1 | reflexivity].
      * eapply chg_mono; [| exact C2]. intros i Hi. cbn in *. tauto.
Qed.

(** ** The modular subtree *)

(** The arguments: local [k = ks[i]] holds argument [i], a GIR integer. *)
Definition args (s : state) (ks : list nat) (vs : list value) : Prop :=
  forall i k, nth_error ks i = Some k ->
    exists x, nth_error vs i = Some (VInt x) /\ in_range x = true /\ lv s k (V64 (wrap I64 x)).

Lemma args_chg : forall K s s' ks vs, chg K s s' -> (forall k, In k ks -> ~ In k K) -> args s ks vs -> args s' ks vs.
Proof.
  intros K s s' ks vs C N A i k E. destruct (A i k E) as [x [Ev [Rx Hk]]]. exists x.
  split; [exact Ev | split; [exact Rx |]]. eapply chg_lv; [exact C | apply N; eapply nth_error_In; exact E | exact Hk].
Qed.

Lemma mod_code_ok : forall ks km kt kx ky kr t code, mod_code ks km kt kx ky kr t = Some code ->
  forall M run s st vs m rest P,
  kt <> km -> kx <> kt -> ky <> kt -> kr <> kt -> kr <> km -> kx <> kr -> ky <> kr -> kx <> km -> ky <> km -> kx <> ky ->
  (forall k, In k ks -> ~ In k [kt; kx; ky; kr]) ->
  is64 s kt -> is64 s kx -> is64 s ky -> is64 s kr -> lv s km (V64 m) -> 0 < m < 2 ^ 62 -> args s ks vs ->
  (forall s' r, chg [kt; kx; ky; kr] s s' -> teval vs t = Some (VInt r) -> wp M run rest s' (V64 (r mod m) :: st) P) ->
  wp M run (code ++ rest) s st P.
Proof.
  intros ks km kt kx ky kr t. induction t; intros code Hc M run s st vs m rest P
    D1 D2 D3 D4 D5 D6 D7 D8 D9 D10 Hks Ht Hx Hy Hr Hm Rm Ha HP; cbn [mod_code] in Hc; try discriminate.
  - destruct (nth_error ks i) as [k|] eqn:Ek; [| discriminate]. injection Hc as <-.
    destruct (Ha i k Ek) as [x [Ev [Rx Hk]]]. destruct Ht as [zt Ht0].
    cbn [app]. apply leaf_ok with (zt := zt) (x := x) (m := m); try assumption.
    apply HP; [| cbn [teval]; exact Ev].
    eapply chg_setl; [left; reflexivity | exact Ht0 | reflexivity].
  - destruct (mod_code ks km kt kx ky kr t1) as [ca|] eqn:E1; [| discriminate].
    destruct (mod_code ks km kt kx ky kr t2) as [cb|] eqn:E2; [| discriminate].
    assert (Step : forall co, (forall s2 ra rb, chg [kt; kx; ky; kr] s s2 -> teval vs t1 = Some (VInt ra) ->
                     teval vs t2 = Some (VInt rb) ->
                     wp M run (co ++ rest) s2 (V64 (rb mod m) :: V64 (ra mod m) :: st) P) ->
                   wp M run ((ca ++ cb ++ co) ++ rest) s st P).
    { intros co H. rewrite <- !app_assoc.
      apply (IHt1 ca eq_refl M run s st vs m (cb ++ co ++ rest) P); try assumption.
      intros s1 ra C1 Ea.
      apply (IHt2 cb eq_refl M run s1 (V64 (ra mod m) :: st) vs m (co ++ rest) P); try assumption.
      - exact (chg_is64 _ _ _ _ C1 Ht).
      - exact (chg_is64 _ _ _ _ C1 Hx).
      - exact (chg_is64 _ _ _ _ C1 Hy).
      - exact (chg_is64 _ _ _ _ C1 Hr).
      - eapply chg_lv; [exact C1 | cbn; intuition | exact Hm].
      - exact (args_chg _ _ _ _ _ C1 Hks Ha).
      - intros s2 rb C2 Eb. apply H; [exact (chg_trans _ _ _ _ C1 C2) | exact Ea | exact Eb]. }
    destruct o; try discriminate; injection Hc as <-; apply Step; intros s2 ra rb C2 Ea Eb.
    all: assert (Hm2 : lv s2 km (V64 m)) by (eapply chg_lv; [exact C2 | cbn; intuition | exact Hm]).
    all: destruct (chg_is64 _ _ _ _ C2 Ht) as [zt Ht2].
    all: pose proof (mod_range ra m ltac:(lia)) as Ra; pose proof (mod_range rb m ltac:(lia)) as Rb.
    + (* + *)
      cbn [app]. apply add_fix_ok with (zt := zt) (m := m); try assumption.
      rewrite <- Z.add_mod by lia. apply HP.
      * apply chg_trans with (s2 := s2); [exact C2 |]. eapply chg_setl; [left; reflexivity | exact Ht2 | reflexivity].
      * cbn [teval]. rewrite Ea, Eb. reflexivity.
    + (* - *)
      cbn [app]. eapply wp_bin64; [cbn [eval_bin]; reflexivity |].
      rewrite (wrap64_small (ra mod m)), (wrap64_small (rb mod m)), wrap_wrap by lia.
      apply neg_fix_ok with (zt := zt) (m := m); try assumption; [lia |].
      rewrite <- Zminus_mod. apply HP.
      * apply chg_trans with (s2 := s2); [exact C2 |]. eapply chg_setl; [left; reflexivity | exact Ht2 | reflexivity].
      * cbn [teval]. rewrite Ea, Eb. reflexivity.
    + (* * *)
      apply mul_mod_ok with (m := m); try assumption.
      * exists zt. exact Ht2.
      * exact (chg_is64 _ _ _ _ C2 Hx).
      * exact (chg_is64 _ _ _ _ C2 Hy).
      * exact (chg_is64 _ _ _ _ C2 Hr).
      * intros s3 C3. rewrite <- Z.mul_mod by lia. apply HP; [exact (chg_trans _ _ _ _ C2 C3) |].
        cbn [teval]. rewrite Ea, Eb. reflexivity.
Qed.

(** ** [tmpl_code]'s specification, and its [mod_form] case *)

(** The code of template [t] over the arguments in locals [ks] (all below
    the compiler's counter at the start): from a state whose locals have
    the final types and hold the arguments, it traps or pushes [teval]'s
    value, a GIR integer, changing only locals from the counter on. *)
Definition tsim (ks : list nat) (t : ctree) (c : cst) (code : list instr) (c' : cst) : Prop :=
  ext c c' /\
  forall M run s st vs cE, ext c' cE -> map typeof (s_locals s) = c_locals cE ->
    Forall (fun k => (k < length (c_locals c))%nat) ks -> args s ks vs ->
    wp M run code s st (fun s' st' =>
      map typeof (s_locals s') = map typeof (s_locals s) /\ s_globals s' = s_globals s /\ s_mem s' = s_mem s /\
      frame (length (c_locals c)) (s_locals s) (s_locals s') /\
      exists r, teval vs t = Some (VInt r) /\ in_range r = true /\ st' = V64 (wrap I64 r) :: st).

Lemma is64_of : forall s k, nth_error (map typeof (s_locals s)) k = Some I64 -> is64 s k.
Proof.
  intros s k H. rewrite nth_error_map in H. unfold is64, lv.
  destruct (nth_error (s_locals s) k) as [[a|a]|]; cbn in H; try discriminate. exists a. reflexivity.
Qed.

Lemma nth_fresh4 : forall (L x : list vt) i, (i < 4)%nat ->
  nth_error (((((L ++ [I64]) ++ [I64]) ++ [I64]) ++ [I64]) ++ x) (length L + i) = Some I64.
Proof.
  intros L x i H. rewrite <- !app_assoc. rewrite nth_error_app2 by lia.
  replace (length L + i - length L)%nat with i by lia. destruct i as [|[|[|[|i]]]]; try reflexivity; lia.
Qed.

Lemma mod_tmpl_tsim : forall ks a j c code c', mod_tmpl ks a j c = Some (code, c') -> tsim ks (CBin OMod a (CVar j)) c code c'.
Proof.
  intros ks a j c code c' H. unfold mod_tmpl, fresh_vt in H.
  destruct (nth_error ks j) as [km|] eqn:Ej; [| discriminate]. cbn beta iota zeta in H. cbn [c_locals c_data c_insts] in H.
  destruct (mod_code _ _ _ _ _ _ _) as [code0|] eqn:E; [| discriminate]. injection H as <- <-.
  set (n := length (c_locals c)) in *.
  rewrite !length_app in E. cbn [length] in E. fold n in E.
  split.
  { split; [exists [I64; I64; I64; I64]; cbn [c_locals]; rewrite <- !app_assoc; reflexivity |].
    split; exists []; cbn; rewrite app_nil_r; reflexivity. }
  intros M run s st vs cE [[x Ex] _] Ht Hks Ha. cbn [c_locals] in Ex.
  assert (H64 : forall k, (n <= k < n + 4)%nat -> is64 s k).
  { intros k Hk. replace k with (n + (k - n))%nat by lia.
    apply is64_of. rewrite Ht, Ex. apply nth_fresh4. lia. }
  rewrite Forall_forall in Hks.
  assert (Hkm : (km < n)%nat) by (apply Hks; eapply nth_error_In; exact Ej).
  destruct (Ha j km Ej) as [m [Ev [Rm Hm]]].
  pose proof Rm as Rm'. unfold in_range, int_min, int_max in Rm'. apply andb_true_iff in Rm' as [Rm1 Rm2].
  apply Z.leb_le in Rm1. apply Z.leb_le in Rm2.
  cbn [app]. lget (V64 (wrap I64 m)). apply wp_const64. apply wp_rel64. cbn [eval_rel].
  rewrite !wrap_wrap, (wrap_signed64 m Rm). change (signed I64 (wrap I64 0)) with 0.
  destruct (Z.leb_spec m 0) as [Np | Pp].
  { apply wp_if_true. apply wp_trap. }
  apply wp_if_false. apply wp_nil. split; [reflexivity |].
  rewrite (wrap64_small m) in Hm by lia.
  rewrite <- (app_nil_r code0).
  apply (mod_code_ok _ _ _ _ _ _ _ _ E M run s st vs m); try lia; try assumption.
  all: try (match goal with H : forall k, _ -> is64 _ k |- is64 _ _ => apply H; lia end).
  - intros k Hk. specialize (Hks k Hk). cbn. lia.
  - intros s' r C Er. apply wp_nil.
    destruct C as [T [G [Mm L]]].
    split; [exact T | split; [exact G | split; [exact Mm |]]].
    split.
    + intros i Hi. apply L. cbn. lia.
    + exists (r mod m). pose proof (mod_range r m ltac:(lia)) as Rr.
      split; [cbn [teval]; rewrite Er, Ev; reflexivity |].
      split; [unfold in_range, int_min, int_max; apply andb_true_iff; split; apply Z.leb_le; lia |].
      rewrite (wrap64_small (r mod m)) by lia. reflexivity.
Qed.

(** [tmpl_code]'s [mod_form] case, for the induction over the template. *)
Lemma tmpl_code_mod : forall ks o a b j c code c', mod_form o a b = Some j ->
  tmpl_code ks (CBin o a b) c = Some (code, c') -> tsim ks (CBin o a b) c code c'.
Proof.
  intros ks o a b j c code c' Hf H. cbn [tmpl_code] in H. rewrite Hf in H.
  unfold mod_form in Hf. destruct o; try discriminate. destruct b; try discriminate.
  destruct (ring_tmpl a && has_mul a); [injection Hf as <- | discriminate].
  exact (mod_tmpl_tsim _ _ _ _ _ _ H).
Qed.

Print Assumptions mod_code_ok.
Print Assumptions mod_tmpl_tsim.
Print Assumptions tmpl_code_mod.
