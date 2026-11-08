(** * Integer operators inline: [int_op], [PArith]'s checked template

    [int_op] compiles GIR's [+], [-], [*] (the product checked by dividing
    back), [Z.div] and [Z.modulo] (rounding toward minus infinity; [x / 0 =
    0], [x mod 0 = x]) on two i64 on the stack, each result range-checked.
    [div_s]/[rem_s] round toward zero: when the remainder [r] is not zero
    and its sign differs from the divisor's (the sign bit of [r xor y]),
    the quotient is one less and the modulus is [r + y].

    - [div_fix], [mod_fix]: the arithmetic; [xor_sign]: the sign of [wrap r
      xor wrap y] is the exclusive or of the signs;
    - [int_op_ok]: the code of every operator, changing only its four
      scratch locals ([chg]); [int_op_psim]: as a primitive ([ODiv]/[OMod]
      are new here; [OAdd]/[OSub]/[OMul] were [GirWasmPrim.int_psim]);
    - [tmpl_code_tsim]: [PArith]'s template in [GirWasmArith]'s [tsim]
      shape: the [CVar] leaf, the checked [int_op] node, and the
      [mod_form] node ([tmpl_code_mod]);
    - [parith_psim]: [PArith] on integer arguments (bound to locals by
      [set_all], then the template). *)

From Stdlib Require Import ZArith NArith List Bool Lia.
From OC Require Import Types Order Expr Plan Gir WasmSub GirWasm GirWasmAlloc GirWasmProof GirWasmFrag GirWasmMem
  GirWasmSim GirWasmCons GirWasmPrim GirWasmLoop GirWasmArith.
Import ListNotations.

Local Open Scope Z_scope.

(** ** Arithmetic *)

Lemma div_fix : forall x y, y <> 0 ->
  x / y = Z.quot x y - (if negb (Z.rem x y =? 0) && xorb (Z.rem x y <? 0) (y <? 0) then 1 else 0).
Proof.
  intros x y Hy. pose proof (Z.quot_rem' x y) as E. pose proof (Z.rem_bound_abs x y Hy) as B.
  set (q := Z.quot x y) in *. set (r := Z.rem x y) in *.
  symmetry.
  destruct (Z.eqb_spec r 0); destruct (Z.ltb_spec r 0); destruct (Z.ltb_spec y 0); cbn [negb andb xorb];
    first [apply Z.div_unique with (r := r); nia | apply Z.div_unique with (r := r + y); nia].
Qed.

Lemma mod_fix : forall x y, y <> 0 ->
  x mod y = Z.rem x y + (if negb (Z.rem x y =? 0) && xorb (Z.rem x y <? 0) (y <? 0) then y else 0).
Proof.
  intros x y Hy. pose proof (Z.quot_rem' x y) as E. pose proof (Z.rem_bound_abs x y Hy) as B.
  set (q := Z.quot x y) in *. set (r := Z.rem x y) in *.
  symmetry.
  destruct (Z.eqb_spec r 0); destruct (Z.ltb_spec r 0); destruct (Z.ltb_spec y 0); cbn [negb andb xorb];
    first [apply Z.mod_unique with (q := q); nia | apply Z.mod_unique with (q := q - 1); nia].
Qed.

Lemma bit63 : forall v, 0 <= v < 2 ^ 64 -> Z.testbit v 63 = (2 ^ 63 <=? v).
Proof.
  intros v Hv. rewrite Z.testbit_eqb by lia.
  destruct (Z.leb_spec (2 ^ 63) v).
  - replace (v / 2 ^ 63) with 1 by (apply Z.div_unique with (r := v - 2 ^ 63); lia). reflexivity.
  - rewrite Z.div_small by lia. reflexivity.
Qed.

Lemma wrap64_range : forall z, 0 <= wrap I64 z < 2 ^ 64.
Proof. intros z. unfold wrap, modulus, width. apply Z.mod_pos_bound. lia. Qed.

Lemma signed64_eq : forall w, 0 <= w < 2 ^ 64 -> signed I64 w = if w <? 2 ^ 63 then w else w - 2 ^ 64.
Proof. intros w H. unfold signed. rewrite wrap64_small by exact H. reflexivity. Qed.

Lemma signed_neg_bit : forall w, 0 <= w < 2 ^ 64 -> (signed I64 w <? 0) = Z.testbit w 63.
Proof.
  intros w H. rewrite signed64_eq, bit63 by exact H.
  destruct (Z.ltb_spec w (2 ^ 63)); destruct (Z.leb_spec (2 ^ 63) w);
    first [lia | apply Z.ltb_ge; lia | apply Z.ltb_lt; lia].
Qed.

Lemma wrap_bit63 : forall z, Z.testbit (wrap I64 z) 63 = Z.testbit z 63.
Proof. intros z. unfold wrap, modulus, width. apply Z.mod_pow2_bits_low. lia. Qed.

Lemma testbit63_wrap : forall z, - 2 ^ 63 <= z < 2 ^ 63 -> Z.testbit (wrap I64 z) 63 = (z <? 0).
Proof.
  intros z Hz. destruct (Z.ltb_spec z 0) as [N | N].
  - assert (E : wrap I64 z = z + 2 ^ 64).
    { unfold wrap, modulus, width. rewrite <- (Z.mod_add z 1 (2 ^ 64)) by lia. apply Z.mod_small. lia. }
    rewrite E, bit63 by lia. apply Z.leb_le. lia.
  - rewrite wrap64_small, bit63 by lia. apply Z.leb_gt. lia.
Qed.

(** The sign of [r xor y]: whether the signs of [r] and [y] differ. *)
Lemma xor_sign : forall a b, - 2 ^ 63 <= a < 2 ^ 63 -> - 2 ^ 63 <= b < 2 ^ 63 ->
  (signed I64 (wrap I64 (Z.lxor (wrap I64 a) (wrap I64 b))) <? 0) = xorb (a <? 0) (b <? 0).
Proof.
  intros a b Ha Hb. rewrite signed_neg_bit by apply wrap64_range.
  rewrite wrap_bit63, Z.lxor_spec, !testbit63_wrap by assumption. reflexivity.
Qed.

Lemma wrap64_eq0 : forall z, - 2 ^ 63 <= z < 2 ^ 63 -> (wrap I64 z =? 0) = (z =? 0).
Proof.
  intros z Hz. destruct (Z.eqb_spec z 0) as [-> | N]; [reflexivity |].
  apply Z.eqb_neq. intros E. apply N. rewrite <- (signed64_wrap z Hz), E. reflexivity.
Qed.

Lemma divs_ok : forall x y, in_range x = true -> in_range y = true -> y <> 0 ->
  eval_bin I64 BDivS (wrap I64 (wrap I64 x)) (wrap I64 (wrap I64 y)) = Some (wrap I64 (Z.quot x y)).
Proof.
  intros x y Hx Hy Y. pose proof (in_range_bounds x Hx). pose proof (in_range_bounds y Hy).
  cbn [eval_bin]. rewrite !wrap_wrap, wrap64_eq0 by lia.
  replace (y =? 0) with false by (symmetry; apply Z.eqb_neq; exact Y).
  rewrite !signed64_wrap by lia.
  pose proof (quot_small x y Y).
  replace (Z.quot x y =? 2 ^ (width I64 - 1)) with false by (symmetry; apply Z.eqb_neq; cbn [width]; lia).
  reflexivity.
Qed.

Lemma rems_ok : forall x y, in_range x = true -> in_range y = true -> y <> 0 ->
  eval_bin I64 BRemS (wrap I64 (wrap I64 x)) (wrap I64 (wrap I64 y)) = Some (wrap I64 (Z.rem x y)).
Proof.
  intros x y Hx Hy Y. pose proof (in_range_bounds x Hx). pose proof (in_range_bounds y Hy).
  cbn [eval_bin]. rewrite !wrap_wrap, wrap64_eq0 by lia.
  replace (y =? 0) with false by (symmetry; apply Z.eqb_neq; exact Y).
  rewrite !signed64_wrap by lia. reflexivity.
Qed.


(** ** Locals *)

Lemma chg_setl64 : forall K s s1 k z, chg K s s1 -> In k K -> is64 s k -> chg K s (setl s1 k (V64 z)).
Proof.
  intros K s s1 k z C Hk I. destruct (chg_is64 _ _ _ _ C I) as [z1 H1].
  eapply chg_trans; [exact C | eapply chg_setl; [exact Hk | exact H1 | reflexivity]].
Qed.

Ltac chgs := repeat (apply chg_setl64; [| cbn; lia | assumption]); apply chg_refl.

Lemma wp_eqz64 : forall M run a rest s st P,
  wp M run rest s (bool_val (wrap I64 a =? 0) :: st) P -> wp M run (IEqz I64 :: rest) s (V64 a :: st) P.
Proof. intros. apply wp_cons. exact H. Qed.

Definition K4 (k : nat) : list nat := [k; (k + 1)%nat; (k + 2)%nat; (k + 3)%nat].

(** ** The operators *)

(** The end of every operator: the range check of the result. *)
Lemma rc_end : forall M run o x y k s s1 st z, is64 s (k + 2) -> chg (K4 k) s s1 -> - 2 ^ 63 <= z < 2 ^ 63 ->
  eval_binop o (VInt x) (VInt y) = Some (VInt z) ->
  wp M run (range_check (k + 2)) s1 (V64 (wrap I64 z) :: st)
    (fun s' st' => chg (K4 k) s s' /\
       exists r, eval_binop o (VInt x) (VInt y) = Some (VInt r) /\ in_range r = true /\ st' = V64 (wrap I64 r) :: st).
Proof.
  intros M run o x y k s s1 st z I2 C Bz Eo. destruct (chg_is64 _ _ _ _ C I2) as [zr Lr].
  eapply range_check_wp; [exact Lr | reflexivity | exact Bz |].
  intros Hr. change (with_locals s1 (lset (s_locals s1) (k + 2) [V64 (wrap I64 z)])) with (setl s1 (k + 2) (V64 (wrap I64 z))).
  split; [apply chg_setl64; [exact C | cbn; lia | exact I2] |]. exists z. auto.
Qed.


Lemma int_op_ok : forall o c co c', int_op o c = Some (co, c') ->
  c' = mk_cst (c_locals c ++ [I64; I64; I64; I64]) (c_data c) (c_insts c) /\
  forall M run s st x y cE, ext c' cE -> map typeof (s_locals s) = c_locals cE -> in_range x = true -> in_range y = true ->
  wp M run co s (V64 (wrap I64 y) :: V64 (wrap I64 x) :: st)
    (fun s' st' => chg (K4 (length (c_locals c))) s s' /\
       exists r, eval_binop o (VInt x) (VInt y) = Some (VInt r) /\ in_range r = true /\ st' = V64 (wrap I64 r) :: st).
Proof.
  intros o c co c' H. unfold int_op, fresh_vt in H. cbn [fst snd c_locals c_data c_insts] in H.
  set (k := length (c_locals c)) in *.
  replace (length (c_locals c ++ [I64])) with (k + 1)%nat in H by (rewrite length_app; reflexivity).
  replace (length ((c_locals c ++ [I64]) ++ [I64])) with (k + 2)%nat in H by (rewrite !length_app; cbn; lia).
  replace (length (((c_locals c ++ [I64]) ++ [I64]) ++ [I64])) with (k + 3)%nat in H by (rewrite !length_app; cbn; lia).
  assert (E4 : (((c_locals c ++ [I64]) ++ [I64]) ++ [I64]) ++ [I64] = c_locals c ++ [I64; I64; I64; I64])
    by (rewrite <- !app_assoc; reflexivity).
  destruct o; try discriminate; injection H as <- <-; rewrite E4;
    (split; [reflexivity |]); intros M run s st x y cE He Ht Hx Hy.
  all: pose proof He as [[a Ea] _]; cbn [c_locals] in Ea.
  all: assert (Hn : forall i, (i < 4)%nat -> is64 s (k + i))
         by (intros i Hi; apply is64_of; rewrite Ht, Ea, <- E4; apply nth_fresh4; exact Hi).
  all: pose proof (Hn 0%nat ltac:(lia)) as I0; rewrite Nat.add_0_r in I0;
       pose proof (Hn 1%nat ltac:(lia)) as I1; pose proof (Hn 2%nat ltac:(lia)) as I2;
       pose proof (Hn 3%nat ltac:(lia)) as I3; clear Hn.
  all: destruct I0 as [z0 L0]; destruct I1 as [z1 L1]; destruct I2 as [z2 L2]; destruct I3 as [z3 L3].
  all: assert (I0 : is64 s k) by (exists z0; exact L0); assert (I1 : is64 s (k + 1)) by (exists z1; exact L1);
       assert (I2 : is64 s (k + 2)) by (exists z2; exact L2); assert (I3 : is64 s (k + 3)) by (exists z3; exact L3).
  all: pose proof (in_range_bounds x Hx) as Bx; pose proof (in_range_bounds y Hy) as By.
  all: cbn [app].
  all: apply wp_lset' with (w := V64 z1); [exact L1 | reflexivity |].
  all: apply wp_lset' with (w := V64 z0); [lvs | reflexivity |].
  - (* + *)
    lget (V64 (wrap I64 x)). lget (V64 (wrap I64 y)).
    eapply wp_bin64; [cbn [eval_bin]; reflexivity |]. rewrite !wrap_wrap, wrap64_add.
    eapply rc_end; [exact I2 | chgs | lia | reflexivity].
  - (* - *)
    lget (V64 (wrap I64 x)). lget (V64 (wrap I64 y)).
    eapply wp_bin64; [cbn [eval_bin]; reflexivity |]. rewrite !wrap_wrap, wrap64_sub.
    eapply rc_end; [exact I2 | chgs | lia | reflexivity].
  - (* *: the wrapped product, checked by dividing back *)
    lget (V64 (wrap I64 x)). lget (V64 (wrap I64 y)).
    eapply wp_bin64; [cbn [eval_bin]; reflexivity |]. rewrite !wrap_wrap, wrap64_mul.
    apply wp_lset' with (w := V64 z3); [lvs | reflexivity |].
    lget (V64 (wrap I64 y)). apply wp_eqz64. rewrite wrap_wrap.
    destruct (Z.eqb_spec (wrap I64 y) 0) as [Y0 | Y0].
    + assert (y = 0) by (rewrite <- (signed64_wrap y) by lia; rewrite Y0; reflexivity). subst y.
      apply wp_if_true. apply wp_nil. split; [reflexivity |].
      lget (V64 (wrap I64 (x * 0))). eapply rc_end; [exact I2 | chgs | lia | reflexivity].
    + assert (Yn : y <> 0) by (intros ->; apply Y0; reflexivity).
      apply wp_if_false.
      lget (V64 (wrap I64 (x * y))). lget (V64 (wrap I64 y)).
      apply wp_cons. cbn [step exec_basic as_t eval_bin]. rewrite !wrap_wrap.
      replace (wrap I64 y =? 0) with false by (symmetry; apply Z.eqb_neq; exact Y0).
      set (m := signed I64 (wrap I64 (x * y))).
      assert (Hm : - 2 ^ 63 <= m < 2 ^ 63).
      { unfold m. rewrite signed64_eq by apply wrap64_range. pose proof (wrap64_range (x * y)).
        destruct (Z.ltb_spec (wrap I64 (x * y)) (2 ^ 63)); lia. }
      assert (Ewm : wrap I64 m = wrap I64 (x * y)).
      { unfold m. rewrite signed64_eq by apply wrap64_range. pose proof (wrap64_range (x * y)).
        destruct (Z.ltb_spec (wrap I64 (x * y)) (2 ^ 63)); [apply wrap_wrap |].
        unfold wrap, modulus, width. rewrite Zminus_mod, Z.mod_same, Z.sub_0_r, !Z.mod_mod by lia. reflexivity. }
      rewrite (signed64_wrap y) by lia.
      destruct (Z.quot m y =? 2 ^ (width I64 - 1)) eqn:Eq2; [exact I |].
      cbn [mkval].
      lget (V64 (wrap I64 x)). apply wp_rel64. cbn [eval_rel]. rewrite !wrap_wrap.
      pose proof (quot_small m y Yn) as Hqb.
      destruct (Z.eqb_spec (wrap I64 (Z.quot m y)) (wrap I64 x)) as [Eqx | Neq]; cbn [negb].
      * apply wp_if_false. apply wp_nil. split; [reflexivity |]. apply wp_nil. split; [reflexivity |].
        assert (Hq : Z.quot m y = x).
        { apply wrap64_inj_small; [| lia | exact Eqx]. split; [lia |]. apply Z.eqb_neq in Eq2. cbn [width] in Eq2. lia. }
        pose proof (quot_back x y m Yn Hm Ewm Hq ltac:(lia)) as Exy.
        lget (V64 (wrap I64 (x * y))). eapply rc_end; [exact I2 | chgs | lia | reflexivity].
      * apply wp_if_true. apply wp_trap.
  - (* / *)
    lget (V64 (wrap I64 y)). apply wp_eqz64. rewrite wrap_wrap.
    destruct (Z.eqb_spec (wrap I64 y) 0) as [Y0 | Y0].
    + (* y = 0: the quotient is 0 *)
      assert (y = 0) by (rewrite <- (signed64_wrap y) by lia; rewrite Y0; reflexivity). subst y.
      apply wp_if_true.
      apply wp_const64. apply wp_lset' with (w := V64 z3); [lvs | reflexivity |].
      apply wp_nil. split; [reflexivity |].
      lget (V64 (wrap I64 0)). eapply rc_end; [exact I2 | chgs | lia | cbn [eval_binop]; rewrite Zdiv_0_r; reflexivity].
    + assert (Yn : y <> 0) by (intros ->; apply Y0; reflexivity).
      pose proof (Z.rem_bound_abs x y Yn) as Br. pose proof (quot_small x y Yn) as Bq.
      apply wp_if_false.
      lget (V64 (wrap I64 x)). lget (V64 (wrap I64 y)).
      eapply wp_bin64; [apply divs_ok; assumption |]. rewrite wrap_wrap.
      apply wp_lset' with (w := V64 z3); [lvs | reflexivity |].
      lget (V64 (wrap I64 x)). lget (V64 (wrap I64 y)).
      eapply wp_bin64; [apply rems_ok; assumption |]. rewrite wrap_wrap.
      apply wp_lset' with (w := V64 z2); [lvs | reflexivity |].
      lget (V64 (wrap I64 (Z.rem x y))). apply wp_const64. apply wp_rel64. cbn [eval_rel]. rewrite !wrap_wrap.
      change (wrap I64 0) with 0. rewrite wrap64_eq0 by lia.
      lget (V64 (wrap I64 (Z.rem x y))). lget (V64 (wrap I64 y)).
      eapply wp_bin64; [cbn [eval_bin]; reflexivity |]. rewrite !wrap_wrap.
      apply wp_const64. apply wp_rel64. cbn [eval_rel]. rewrite !wrap_wrap.
      change (signed I64 (wrap I64 0)) with 0. rewrite xor_sign by lia.
      apply wp_and32.
      pose proof (div_fix x y Yn) as Dq.
      destruct (negb (Z.rem x y =? 0) && xorb (Z.rem x y <? 0) (y <? 0)) eqn:Eb.
      * apply wp_if_true.
        lget (V64 (wrap I64 (Z.quot x y))). apply wp_const64.
        eapply wp_bin64; [cbn [eval_bin]; reflexivity |]. rewrite !wrap_wrap, wrap64_sub.
        apply wp_lset' with (w := V64 (wrap I64 (Z.quot x y))); [lvs | reflexivity |].
        apply wp_nil. split; [reflexivity |]. apply wp_nil. split; [reflexivity |].
        lget (V64 (wrap I64 (Z.quot x y - 1))).
        eapply rc_end; [exact I2 | chgs | lia | cbn [eval_binop]; rewrite Dq; reflexivity].
      * apply wp_if_false. apply wp_nil. split; [reflexivity |]. apply wp_nil. split; [reflexivity |].
        lget (V64 (wrap I64 (Z.quot x y))).
        eapply rc_end; [exact I2 | chgs | lia | cbn [eval_binop]; rewrite Dq; change (if false then 1 else 0) with 0; rewrite Z.sub_0_r; reflexivity].
  - (* mod *)
    lget (V64 (wrap I64 y)). apply wp_eqz64. rewrite wrap_wrap.
    destruct (Z.eqb_spec (wrap I64 y) 0) as [Y0 | Y0].
    + (* y = 0: the modulus is x *)
      assert (y = 0) by (rewrite <- (signed64_wrap y) by lia; rewrite Y0; reflexivity). subst y.
      apply wp_if_true.
      lget (V64 (wrap I64 x)). apply wp_lset' with (w := V64 z3); [lvs | reflexivity |].
      apply wp_nil. split; [reflexivity |].
      lget (V64 (wrap I64 x)). eapply rc_end; [exact I2 | chgs | lia | cbn [eval_binop]; rewrite Zmod_0_r; reflexivity].
    + assert (Yn : y <> 0) by (intros ->; apply Y0; reflexivity).
      pose proof (Z.rem_bound_abs x y Yn) as Br.
      apply wp_if_false.
      lget (V64 (wrap I64 x)). lget (V64 (wrap I64 y)).
      eapply wp_bin64; [apply rems_ok; assumption |]. rewrite wrap_wrap.
      apply wp_lset' with (w := V64 z3); [lvs | reflexivity |].
      lget (V64 (wrap I64 (Z.rem x y))). apply wp_const64. apply wp_rel64. cbn [eval_rel]. rewrite !wrap_wrap.
      change (wrap I64 0) with 0. rewrite wrap64_eq0 by lia.
      lget (V64 (wrap I64 (Z.rem x y))). lget (V64 (wrap I64 y)).
      eapply wp_bin64; [cbn [eval_bin]; reflexivity |]. rewrite !wrap_wrap.
      apply wp_const64. apply wp_rel64. cbn [eval_rel]. rewrite !wrap_wrap.
      change (signed I64 (wrap I64 0)) with 0. rewrite xor_sign by lia.
      apply wp_and32.
      pose proof (mod_fix x y Yn) as Dm.
      destruct (negb (Z.rem x y =? 0) && xorb (Z.rem x y <? 0) (y <? 0)) eqn:Eb.
      * apply wp_if_true.
        lget (V64 (wrap I64 (Z.rem x y))). lget (V64 (wrap I64 y)).
        eapply wp_bin64; [cbn [eval_bin]; reflexivity |]. rewrite !wrap_wrap, wrap64_add.
        apply wp_lset' with (w := V64 (wrap I64 (Z.rem x y))); [lvs | reflexivity |].
        apply wp_nil. split; [reflexivity |]. apply wp_nil. split; [reflexivity |].
        lget (V64 (wrap I64 (Z.rem x y + y))).
        eapply rc_end; [exact I2 | chgs | lia | cbn [eval_binop]; rewrite Dm; reflexivity].
      * apply wp_if_false. apply wp_nil. split; [reflexivity |]. apply wp_nil. split; [reflexivity |].
        lget (V64 (wrap I64 (Z.rem x y))).
        eapply rc_end; [exact I2 | chgs | lia | cbn [eval_binop]; rewrite Dm; change (if false then y else 0) with 0; rewrite Z.add_0_r; reflexivity].
Qed.

(** [int_op] as a primitive on two integers. *)
Lemma int_op_psim : forall L o c rt cp c', (o = OAdd \/ o = OSub \/ o = OMul \/ o = ODiv \/ o = OMod) ->
  cprim0 L (PBin o) [YI; YI] c = Some (rt, cp, c') -> psim L (PBin o) [YI; YI] c rt cp c'.
Proof.
  intros L o c rt cp c' Ho Hc.
  assert (Hc' : int_op o c = Some (cp, c') /\ rt = YI).
  { destruct Ho as [-> | [-> | [-> | [-> | ->]]]]; unfold cprim0 in Hc; cbn [existsb gty_eqb orb] in Hc;
      destruct (int_op _ c) as [[code c1]|] eqn:Ei; try discriminate; injection Hc as <- <- <-; auto. }
  clear Hc. destruct Hc' as [Hi ->].
  destruct (int_op_ok _ _ _ _ Hi) as [-> W].
  split; [apply ext_fresh |].
  intros M F s st hp cE ws vs _ He Hmo Ht A Ha.
  destruct (rflats_two _ _ _ _ _ _ Ha) as [wa [wb [va [vb [-> [-> [Ra Rb]]]]]]].
  apply rflat_YI in Ra as [x [-> [-> Hx]]]. apply rflat_YI in Rb as [y [-> [-> Hy]]].
  rewrite rev_app_distr. cbn [rev app].
  eapply wp_mono; [| exact (W M (exec F M) s st x y cE He Ht Hx Hy)].
  intros s' st' [[T' [G' [M' O']]] [r [Eo [Hr ->]]]].
  split; [rewrite T'; exact Ht |]. exists hp. split.
  - apply grown_steps; [exact A | exact G' | exact M' |]. intros i Hi'. apply O'.
    cbn. intros [?|[?|[?|[?|[]]]]]; lia.
  - exists (GI r), [V64 (wrap I64 r)]. split; [cbn [prim_sem dec]; rewrite Eo; cbn [enc]; rewrite Hr; reflexivity |].
    split; [reflexivity |]. cbn [rflat]. auto.
Qed.

(** ** [PArith]'s template *)

Lemma tmpl_code_tsim : forall ks t c code c', tmpl_code ks t c = Some (code, c') -> tsim ks t c code c'.
Proof.
  intros ks t. induction t; intros c code c' H; cbn [tmpl_code] in H; try discriminate.
  - (* a leaf: the argument's local *)
    destruct (nth_error ks i) as [k|] eqn:Ek; [| discriminate]. injection H as <- <-.
    split; [apply ext_refl |]. intros M run s st vs cE _ Ht Hks Ha.
    destruct (Ha i k Ek) as [x [Ev [Rx Hk]]].
    lget (V64 (wrap I64 x)). apply wp_nil.
    split; [reflexivity | split; [reflexivity | split; [reflexivity | split; [intros j _; reflexivity |]]]].
    exists x. cbn [teval]. auto.
  - destruct (mod_form o t1 t2) as [j|] eqn:Ef.
    { apply (tmpl_code_mod ks o t1 t2 j c code c' Ef). cbn [tmpl_code]. rewrite Ef. exact H. }
    destruct (tmpl_code ks t1 c) as [[ca c1]|] eqn:E1; [| discriminate].
    destruct (tmpl_code ks t2 c1) as [[cb c2]|] eqn:E2; [| discriminate].
    destruct (int_op o c2) as [[co c3]|] eqn:E3; [| discriminate].
    injection H as <- <-.
    destruct (IHt1 _ _ _ E1) as [X1 W1]. destruct (IHt2 _ _ _ E2) as [X2 W2].
    destruct (int_op_ok _ _ _ _ E3) as [Ec3 W3].
    assert (X3 : ext c2 c3) by (rewrite Ec3; apply ext_fresh).
    pose proof (ext_length _ _ X1) as L1. pose proof (ext_length _ _ X2) as L2.
    split; [eapply ext_trans; [exact X1 | eapply ext_trans; [exact X2 | exact X3]] |].
    intros M run s st vs cE He Ht Hks Ha.
    assert (He2 : ext c2 cE) by (eapply ext_trans; [exact X3 | exact He]).
    assert (He1 : ext c1 cE) by (eapply ext_trans; [exact X2 | exact He2]).
    apply wp_app. eapply wp_mono; [| exact (W1 M run s st vs cE He1 Ht Hks Ha)].
    intros s1 st1 [T1 [G1 [M1 [F1 [ra [Ea [Ra ->]]]]]]].
    apply wp_app.
    assert (Hks1 : Forall (fun k => (k < length (c_locals c1))%nat) ks) by (eapply Forall_impl; [| exact Hks]; intros k Hk; cbn beta in Hk |- *; lia).
    assert (Ha1 : args s1 ks vs).
    { intros i k Ek. destruct (Ha i k Ek) as [x [Ev [Rx Hk]]]. exists x. split; [exact Ev | split; [exact Rx |]].
      rewrite Forall_forall in Hks. unfold lv in *. rewrite F1; [exact Hk | apply Hks; eapply nth_error_In; exact Ek]. }
    eapply wp_mono; [| exact (W2 M run s1 (V64 (wrap I64 ra) :: st) vs cE He2 ltac:(rewrite T1; exact Ht) Hks1 Ha1)].
    intros s2 st2 [T2 [G2 [M2 [F2 [rb [Eb [Rb ->]]]]]]].
    eapply wp_mono; [| exact (W3 M run s2 st ra rb cE He ltac:(rewrite T2, T1; exact Ht) Ra Rb)].
    intros s3 st3 [[T3 [G3 [M3 O3]]] [r [Eo [Rr ->]]]].
    split; [rewrite T3, T2, T1; reflexivity |].
    split; [rewrite G3, G2, G1; reflexivity |].
    split; [rewrite M3, M2, M1; reflexivity |].
    split.
    + intros i Hi. rewrite O3 by (cbn; intros [?|[?|[?|[?|[]]]]]; lia). rewrite F2 by lia. apply F1. exact Hi.
    + exists r. split; [cbn [teval]; rewrite Ea, Eb; exact Eo | auto].
Qed.

(** The arguments bound to locals by [set_all]: integers, as [args]. *)
Lemma args_of_menv : forall m lim s ats ks vs, all_int ats = true -> length ks = length ats ->
  menv m lim (s_locals s) (combine ats ks) vs -> exists vs', decs vs = Some vs' /\ args s ks vs'.
Proof.
  intros m lim s ats. induction ats as [|t ats IH]; intros ks vs Hi Lk Me.
  - destruct ks; [| discriminate]. cbn in Me. inversion Me; subst. exists []. split; [reflexivity |].
    intros i k Ek. destruct i; discriminate.
  - destruct ks as [|k ks]; [discriminate |]. injection Lk as Lk. cbn [all_int forallb] in Hi.
    apply andb_true_iff in Hi as [Ht Hi]. apply gty_eqb_eq in Ht. subst t.
    cbn [combine] in Me. destruct vs as [|v vs]; [inversion Me |]. apply Forall2_cons_inv in Me as [Hv Me].
    unfold gloc in Hv. cbn [fst snd nflat flat length] in Hv.
    destruct (IH ks vs Hi Lk Me) as [vs' [Dv Av]].
    apply rflat_YI in Hv as [x [Ex [-> Rx]]].
    exists (VInt x :: vs'). split; [unfold decs in *; cbn [map all_some dec]; rewrite Dv; reflexivity |].
    intros [|i] k' Ek; cbn [nth_error] in Ek.
    + injection Ek as <-. exists x. split; [reflexivity | split; [exact Rx |]].
      assert (E0 := f_equal (fun l => nth_error l 0) Ex). cbn beta in E0.
      rewrite lslice_nth in E0. cbn in E0. rewrite Nat.add_0_r in E0. exact E0.
    + exact (Av i k' Ek).
Qed.

Lemma ks_below : forall ats ks n, all_int ats = true -> length ks = length ats ->
  Forall (fun e => (snd e + nflat (fst e) <= n)%nat) (combine ats ks) -> Forall (fun k => (k < n)%nat) ks.
Proof.
  induction ats as [|t ats IH]; intros ks n Hi Lk F.
  - destruct ks; [constructor | discriminate].
  - destruct ks as [|k ks]; [discriminate |]. injection Lk as Lk. cbn [all_int forallb] in Hi.
    apply andb_true_iff in Hi as [Ht Hi]. apply gty_eqb_eq in Ht. subst t.
    cbn [combine] in F. inversion F as [|? ? Fk F']; subst. cbn [fst snd nflat flat length] in Fk.
    constructor; [lia | exact (IH ks n Hi Lk F')].
Qed.

(** [PArith] on integer arguments: each into its local, then the template. *)
Lemma parith_psim : forall L t ats c rt cp c', cprim0 L (PArith t) ats c = Some (rt, cp, c') ->
  psim L (PArith t) ats c rt cp c'.
Proof.
  intros L t ats c rt cp c' Hc. unfold cprim0 in Hc. destruct (existsb (gty_eqb YBot) ats) eqn:EB.
  { injection Hc as <- <- <-. split; [apply ext_refl |]. intros. apply wp_trap. }
  destruct (all_int ats) eqn:Hint; [| apply lib_call_psim; exact Hc].
  destruct (fresh_many ats c) as [ks c1] eqn:Ef. cbn beta iota zeta in Hc.
  destruct (tmpl_code ks t c1) as [[code c2]|] eqn:Et; [| discriminate]. injection Hc as <- <- <-.
  destruct (fresh_many_ext _ _ _ _ Ef) as [X1 [Lks Fb]].
  destruct (tmpl_code_tsim _ _ _ _ _ Et) as [X2 W2].
  pose proof (ext_length _ _ X1) as L1.
  split; [eapply ext_trans; [exact X1 | exact X2] |].
  intros M F s st hp cE ws vs _ He Hmo Ht A Ha.
  assert (He1 : ext c1 cE) by (eapply ext_trans; [exact X2 | exact He]).
  apply wp_app.
  eapply (set_all_ok M (exec F M) ats c ks c1 cE s ws vs st (mem_bytes (s_mem s)) hp); [exact Ef | exact He1 | exact Ht | exact Ha |].
  intros ls1 T1 O1 Me1.
  destruct (args_of_menv _ _ (with_locals s ls1) _ _ _ Hint Lks Me1) as [vs' [Dv Av]].
  assert (Hb : Forall (fun k => (k < length (c_locals c1))%nat) ks)
    by (apply (ks_below ats); [exact Hint | exact Lks | eapply Forall_impl; [| exact Fb]; intros e [_ H2]; exact H2]).
  eapply wp_mono; [| exact (W2 M (exec F M) (with_locals s ls1) st vs' cE He ltac:(cbn [s_locals with_locals]; rewrite T1; exact Ht)
                             Hb Av)].
  intros s2 st2 [T2 [G2 [M2 [F2 [r [Er [Rr ->]]]]]]]. cbn [s_locals s_globals s_mem with_locals] in T2, G2, M2, F2.
  split; [rewrite T2, T1; exact Ht |]. exists hp. split.
  - apply grown_steps; [exact A | exact G2 | exact M2 |]. intros i Hi. rewrite F2 by lia. apply O1. lia.
  - exists (GI r), [V64 (wrap I64 r)]. split; [cbn [prim_sem]; rewrite Dv, Er; cbn [enc]; rewrite Rr; reflexivity |].
    split; [reflexivity |]. cbn [rflat]. auto.
Qed.

Print Assumptions int_op_psim.
Print Assumptions tmpl_code_tsim.
Print Assumptions parith_psim.
