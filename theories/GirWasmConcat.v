(** * String concatenation: a chain of [++], one allocation

    [cexp] compiles [XPrim (PBin OConcat) [a; b]] by flattening the chain
    of concatenations below it ([cchain]): each operand that is not itself
    a concatenation is compiled and its (ptr, len) bound to two fresh
    locals; then [concat_code] sums the lengths in an i64 (a trap from
    2^31 on), allocates once ([alloc_dyn]) and copies each operand in turn.

    - [cchain], [cexp_concat]: the chain as a function of its own;
    - [chain_sim]/[chain_ok]: the induction predicate over the chain (the
      operands' strings are in their locals, below the new top, and the
      chain's value is their concatenation); [chain_leaf], [chain_node];
    - [sum_ok], [copy_ok], [concat_code_ok]: the code after the chain;
    - [concat_sim]: the construct. *)

From Stdlib Require Import ZArith NArith List Bool Lia.
From OC Require Import Types Order Expr Plan Gir WasmSub GirWasm GirWasmAlloc GirWasmProof GirWasmFrag GirWasmMem
  GirWasmSim GirWasmCons GirWasmPrim GirWasmLoop GirWasmLoopSim GirWasmArith GirWasmMap GirWasmIntOp.
Import ListNotations.

Local Open Scope Z_scope.

Local Notation "'do' ' p <- a ; b" := (match a with Some p => b | None => None end)
  (at level 200, p pattern, a at level 100, b at level 200).

(** ** The chain *)

Section Chain.
Variables (L : prim_lib) (db : N) (Gs Rs : list (gty * nat)).

Fixpoint cchain (e : ge) (c : cst) {struct e} : option (list nat * list instr * cst) :=
  match e with
  | XPrim (PBin OConcat) [x; y] =>
      do '(kx, cx, c1) <- cchain x c;
      do '(ky, cy, c2) <- cchain y c1;
      Some (kx ++ ky, cx ++ cy, c2)
  | _ =>
      do '(t, code, c1) <- cexp L db Gs Rs e c;
      if gty_eqb t YS then
        let (k, c2) := fresh YS c1 in Some ([k], code ++ set_vars k 2, c2)
      else if gty_eqb t YBot then
        let (k, c2) := fresh YS c1 in Some ([k], code ++ [IUnreachable], c2)
      else None
  end.

End Chain.

Lemma cexp_concat : forall L db Gs Rs a b c,
  cexp L db Gs Rs (XPrim (PBin OConcat) [a; b]) c =
  (do '(ks, codes, c1) <- cchain L db Gs Rs a c;
   do '(ks', codes', c2) <- cchain L db Gs Rs b c1;
   if (N.of_nat (length (ks ++ ks')) <? 2 ^ 32)%N then
     let (kt, c3) := fresh_vt I64 c2 in
     let (kn, c4) := fresh_vt I32 c3 in
     let (kp, c5) := fresh_vt I32 c4 in
     let (kd, c6) := fresh_vt I32 c5 in
     Some (YS, codes ++ codes' ++ concat_code (ks ++ ks') kt kn kp kd, c6)
   else None).
Proof. reflexivity. Qed.

Definition is_cat (e : ge) : bool := match e with XPrim (PBin OConcat) [_; _] => true | _ => false end.

Lemma cchain_leaf : forall L db Gs Rs e c, is_cat e = false ->
  cchain L db Gs Rs e c =
  (do '(t, code, c1) <- cexp L db Gs Rs e c;
   if gty_eqb t YS then let (k, c2) := fresh YS c1 in Some ([k], code ++ set_vars k 2, c2)
   else if gty_eqb t YBot then let (k, c2) := fresh YS c1 in Some ([k], code ++ [IUnreachable], c2) else None).
Proof.
  intros L db Gs Rs e c H. destruct e; try reflexivity. destruct p; try reflexivity. destruct o; try reflexivity.
  destruct es as [|x [|y [|z r]]]; try reflexivity. discriminate H.
Qed.

(** ** Strings *)

Definition sconcat (l : list String.string) : String.string := fold_right String.append String.EmptyString l.

Lemma append_nil_r' : forall s, String.append s String.EmptyString = s.
Proof. induction s as [|a s IH]; [reflexivity | cbn; rewrite IH; reflexivity]. Qed.

Lemma append_assoc' : forall a b c, String.append (String.append a b) c = String.append a (String.append b c).
Proof. induction a as [|x a IH]; intros b c; [reflexivity | cbn; rewrite IH; reflexivity]. Qed.

Lemma sconcat_app : forall a b, sconcat (a ++ b) = String.append (sconcat a) (sconcat b).
Proof. induction a as [|x a IH]; intros b; [reflexivity | cbn; rewrite IH, append_assoc'; reflexivity]. Qed.

Lemma sconcat1 : forall x, sconcat [x] = x.
Proof. intros x. apply append_nil_r'. Qed.

Lemma length_append' : forall a b, String.length (String.append a b) = (String.length a + String.length b)%nat.
Proof. induction a as [|x a IH]; intros b; [reflexivity | cbn; rewrite IH; reflexivity]. Qed.

Lemma str_bytes_app : forall a b, str_bytes (String.append a b) = str_bytes a ++ str_bytes b.
Proof. induction a as [|x a IH]; intros b; [reflexivity | unfold str_bytes in *; cbn; rewrite IH; reflexivity]. Qed.

Lemma rflat_YS : forall m lim ws v, rflat m lim YS ws v -> exists x, v = GS x.
Proof.
  intros m lim ws v H. destruct ws as [|[p|p] [|[n|n] [|]]]; destruct v; cbn [rflat] in H; try contradiction. eauto.
Qed.

(** The operands' strings, each in its two locals. *)
Definition strs_in (m : N -> Byte.byte) (lim : N) (ls : list val) (ks : list nat) (strs : list String.string) : Prop :=
  Forall2 (fun k x => rflat m lim YS (lslice ls k 2) (GS x)) ks strs.

Lemma strs_lift : forall m m' lim lim' ls ls' n ks strs, mono m m' lim lim' -> frame n ls ls' ->
  Forall (fun k => (k + 2 <= n)%nat) ks -> strs_in m lim ls ks strs -> strs_in m' lim' ls' ks strs.
Proof.
  intros m m' lim lim' ls ls' n ks strs Hm F B H. induction H as [|k x ks strs Hk Hr IH]; constructor.
  - inversion B; subst. rewrite (lslice_frame n ls ls') by assumption. eapply rflat_mono; eauto.
  - apply IH. inversion B; auto.
Qed.

(** ** The induction predicate over the chain *)

Definition chain_sim (L : prim_lib) (db : N) (Gs Rs : list (gty * nat)) (e : ge) (c : cst) (ks : list nat)
    (code : list instr) (c' : cst) : Prop :=
  ext c c' /\ Forall (fun k => (length (c_locals c) <= k /\ k + 2 <= length (c_locals c'))%nat) ks /\
  forall M F G rho s st hp cE, ext c' cE -> minv L db M cE Gs Rs G rho (length (c_locals c)) hp s ->
    wp M (exec F M) code s st (fun s' st' => st' = st /\ map typeof (s_locals s') = c_locals cE /\
      exists hp', grown (length (c_locals c)) hp s hp' s' /\
      exists strs, geval G rho e = Some (GS (sconcat strs)) /\ strs_in (mem_bytes (s_mem s')) hp' (s_locals s') ks strs).

Definition chain_ok (L : prim_lib) (db : N) (e : ge) : Prop :=
  forall Gs Rs c ks code c', cchain L db Gs Rs e c = Some (ks, code, c') -> chain_sim L db Gs Rs e c ks code c'.

(** An operand that is not a concatenation: its code, then its (ptr, len)
    into two fresh locals. *)
Lemma chain_leaf : forall L db e, is_cat e = false -> sime L db e -> chain_ok L db e.
Proof.
  intros L db e Hc He Gs Rs c ks code c' H. rewrite cchain_leaf in H by exact Hc.
  destruct (cexp L db Gs Rs e c) as [[[t ce] c1]|] eqn:E; [| discriminate].
  destruct (gty_eqb t YS) eqn:Et.
  2:{ (* an operand of type [YBot]: its code never ends normally *)
    destruct (gty_eqb t YBot) eqn:Eb; [| discriminate]. apply gty_eqb_eq in Eb. subst t.
    unfold fresh in H. cbn [fst snd flat] in H. injection H as <- <- <-.
    destruct (He _ _ _ _ _ _ E) as [X1 W1].
    assert (X12 : ext c1 (mk_cst (c_locals c1 ++ [I32; I32]) (c_data c1) (c_insts c1))) by apply ext_fresh.
    pose proof (ext_length _ _ X1) as L1.
    split; [eapply ext_trans; [exact X1 | exact X12] |].
    split; [constructor; [cbn [c_locals]; rewrite length_app; cbn [length]; lia | constructor] |].
    intros M F G rho s st hp cE He2 Hi.
    assert (He1 : ext c1 cE) by (eapply ext_trans; [exact X12 | exact He2]).
    apply wp_app. eapply wp_mono; [| apply (W1 M F G rho s st hp cE He1 Hi)].
    intros s1 st1 [_ [hp1 [_ [v [ws [_ [_ R]]]]]]]. exfalso. exact (rflat_bot _ _ _ _ R). }
  apply gty_eqb_eq in Et. subst t.
  unfold fresh in H. cbn [fst snd flat] in H. injection H as <- <- <-.
  destruct (He _ _ _ _ _ _ E) as [X1 W1].
  assert (X12 : ext c1 (mk_cst (c_locals c1 ++ [I32; I32]) (c_data c1) (c_insts c1))) by apply ext_fresh.
  pose proof (ext_length _ _ X1) as L1.
  split; [eapply ext_trans; [exact X1 | exact X12] |].
  split; [constructor; [cbn [c_locals]; rewrite length_app; cbn [length]; lia | constructor] |].
  intros M F G rho s st hp cE He2 Hi.
  assert (He1 : ext c1 cE) by (eapply ext_trans; [exact X12 | exact He2]).
  apply wp_app. eapply wp_mono; [| apply (W1 M F G rho s st hp cE He1 Hi)].
  intros s1 st1 [Ht1 [hp1 [Gr1 [v [ws [Ev [-> R]]]]]]].
  destruct (fresh_at (s_locals s1) c1 [I32; I32] cE Ht1 He2) as [Lk Tk]. cbn [length] in Lk, Tk.
  apply (wp_bind M (exec F M) 2 (length (c_locals c1)) ws s1 st);
    [exact (rflat_length _ _ _ _ _ R) | exact Lk | rewrite Tk; symmetry; exact (rflat_shape _ _ _ _ _ R) |].
  intros ls2 T2 O2 S2.
  split; [reflexivity |]. split; [cbn [s_locals with_locals]; rewrite T2; exact Ht1 |].
  exists hp1. split.
  - eapply grown_trans; [apply le_n | exact Gr1 |].
    apply grown_locals; [exact (proj1 (proj2 (proj2 Gr1))) | intros i Hi'; apply O2; lia].
  - destruct (rflat_YS _ _ _ _ R) as [x ->]. exists [x]. rewrite sconcat1. split; [exact Ev |].
    constructor; [| constructor]. cbn [s_mem s_locals with_locals]. rewrite S2. exact R.
Qed.

Lemma chain_node : forall L db x y, chain_ok L db x -> chain_ok L db y -> chain_ok L db (XPrim (PBin OConcat) [x; y]).
Proof.
  intros L db x y Hx Hy Gs Rs c ks code c' H. cbn [cchain] in H.
  destruct (cchain L db Gs Rs x c) as [[[kx cx] c1]|] eqn:E1; [| discriminate].
  destruct (cchain L db Gs Rs y c1) as [[[ky cy] c2]|] eqn:E2; [| discriminate].
  injection H as <- <- <-.
  destruct (Hx _ _ _ _ _ _ E1) as [X1 [K1 W1]]. destruct (Hy _ _ _ _ _ _ E2) as [X2 [K2 W2]].
  pose proof (ext_length _ _ X1) as L1. pose proof (ext_length _ _ X2) as L2.
  split; [eapply ext_trans; [exact X1 | exact X2] |].
  split.
  { apply Forall_app. split.
    - eapply Forall_impl; [| exact K1]. intros k Hk. cbn beta in Hk |- *. lia.
    - eapply Forall_impl; [| exact K2]. intros k Hk. cbn beta in Hk |- *. lia. }
  intros M F G rho s st hp cE He Hi.
  assert (He1 : ext c1 cE) by (eapply ext_trans; [exact X2 | exact He]).
  apply wp_app. eapply wp_mono; [| apply (W1 M F G rho s st hp cE He1 Hi)].
  intros s1 st1 [-> [Ht1 [hp1 [Gr1 [sx [Ex Sx]]]]]].
  pose proof (minv_after _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hi L1 Ht1 Gr1) as Hi1.
  eapply wp_mono; [| apply (W2 M F G rho s1 st hp1 cE He Hi1)].
  intros s2 st2 [-> [Ht2 [hp2 [Gr2 [sy [Ey Sy]]]]]].
  split; [reflexivity |]. split; [exact Ht2 |]. exists hp2.
  split; [eapply grown_trans; [exact L1 | exact Gr1 | exact Gr2] |].
  exists (sx ++ sy). split.
  - rewrite geval_prim. cbn [gevals]. rewrite Ex, Ey, sconcat_app. reflexivity.
  - apply Forall2_app; [| exact Sy].
    destruct Gr2 as [F2 [_ [_ M2]]].
    eapply strs_lift; [exact M2 | exact F2 | | exact Sx].
    eapply Forall_impl; [| exact K1]. intros k Hk. cbn beta in Hk |- *. lia.
Qed.

(** ** The code after the chain *)

Lemma wrap32_small : forall z, 0 <= z < 2 ^ 32 -> wrap I32 z = z.
Proof. intros z H. apply wrap_small. rewrite modulus32. exact H. Qed.


Definition is32 (s : state) (k : nat) : Prop := exists z, lv s k (V32 z).

Lemma is32_of : forall s k, nth_error (map typeof (s_locals s)) k = Some I32 -> is32 s k.
Proof.
  intros s k H. rewrite nth_error_map in H. unfold is32, lv.
  destruct (nth_error (s_locals s) k) as [[a|a]|]; cbn in H; try discriminate. exists a. reflexivity.
Qed.

Lemma arena_pages : forall g m m' h, arena g m h -> mem_pages m' = mem_pages m -> arena g m' h.
Proof. intros g m m' h [g' [E [H1 [H2 [H3 H4]]]]] P. exists g'. unfold mem_size in *. rewrite P. auto. Qed.

(** The sum of the lengths into [kt]. *)
Lemma sum_ok : forall M run kt ks strs s st acc (P : state -> list val -> Prop),
  Forall2 (fun k x => lv s (S k) (V32 (Z.of_nat (String.length x))) /\ Z.of_nat (String.length x) < 2 ^ 32 /\ S k <> kt) ks strs ->
  lv s kt (V64 (wrap I64 acc)) ->
  (forall s', chg [kt] s s' -> lv s' kt (V64 (wrap I64 (acc + Z.of_nat (String.length (sconcat strs))))) -> P s' st) ->
  wp M run (flat_map (fun k => [ILocalGet kt; ILocalGet (S k); IExtendU; IBin I64 BAdd; ILocalSet kt]) ks) s st P.
Proof.
  intros M run kt ks. induction ks as [|k ks IH]; intros strs s st acc P H Hkt HP.
  - inversion H; subst. apply wp_nil. apply HP; [apply chg_refl | cbn; rewrite Z.add_0_r; exact Hkt].
  - inversion H as [|? x ? strs' [Hk [Hn Hd]] Hr]; subst. cbn [flat_map app].
    lget (V64 (wrap I64 acc)). lget (V32 (Z.of_nat (String.length x))).
    apply wp_cons. cbn [step exec_basic]. rewrite wrap32_small by lia.
    eapply wp_bin64; [cbn [eval_bin]; reflexivity |]. rewrite !wrap_wrap, wrap64_add.
    apply wp_lset' with (w := V64 (wrap I64 acc)); [exact Hkt | reflexivity |].
    apply (IH strs' (setl s kt (V64 (wrap I64 (acc + Z.of_nat (String.length x))))) st (acc + Z.of_nat (String.length x))).
    + eapply Forall2_impl; [| exact Hr]. intros k' x' [H1 [H2 H3]]. split; [| split; [exact H2 | exact H3]].
      apply lv_setl_other with (w := V64 (wrap I64 acc)); [exact Hkt | exact H3 | exact H1].
    + eapply lv_setl_same. exact Hkt.
    + intros s' C Hs'. apply HP.
      * apply chg_trans with (s2 := setl s kt (V64 (wrap I64 (acc + Z.of_nat (String.length x))))); [| exact C].
        eapply chg_setl; [left; reflexivity | exact Hkt | reflexivity].
      * cbn [sconcat fold_right]. rewrite length_append', Nat2Z.inj_add, Z.add_assoc. exact Hs'.
Qed.

(** The operands copied one after another from [d0]. *)
Lemma copy_ok : forall M run kd ks strs s st d0 base (P : state -> list val -> Prop),
  Forall2 (fun k x => exists p, lv s k (V32 p) /\ lv s (S k) (V32 (Z.of_nat (String.length x))) /\ 0 <= p < 2 ^ 32 /\
     (Z.to_N p + N.of_nat (String.length x) <= base)%N /\
     read_bytes (mem_bytes (s_mem s)) (Z.to_N p) (String.length x) = str_bytes x /\ k <> kd /\ S k <> kd) ks strs ->
  lv s kd (V32 (Z.of_N d0)) -> (base <= d0)%N ->
  (d0 + N.of_nat (String.length (sconcat strs)) <= mem_size (s_mem s))%N ->
  (d0 + N.of_nat (String.length (sconcat strs)) < 2 ^ 32)%N ->
  (forall s', map typeof (s_locals s') = map typeof (s_locals s) ->
     (forall i, i <> kd -> nth_error (s_locals s') i = nth_error (s_locals s) i) ->
     s_globals s' = s_globals s -> mem_pages (s_mem s') = mem_pages (s_mem s) ->
     (forall x, (x < d0 \/ d0 + N.of_nat (String.length (sconcat strs)) <= x)%N -> mem_bytes (s_mem s') x = mem_bytes (s_mem s) x) ->
     read_bytes (mem_bytes (s_mem s')) d0 (String.length (sconcat strs)) = str_bytes (sconcat strs) ->
     P s' st) ->
  wp M run (flat_map (fun k => [ILocalGet kd; ILocalGet k; ILocalGet (S k); IMemCopy;
                                ILocalGet kd; ILocalGet (S k); IBin I32 BAdd; ILocalSet kd]) ks) s st P.
Proof.
  intros M run kd ks. induction ks as [|k ks IH]; intros strs s st d0 base P H Hd Hb Hs H32 HP.
  - inversion H; subst. apply wp_nil.
    apply HP; [reflexivity | intros; reflexivity | reflexivity | reflexivity | intros; reflexivity | reflexivity].
  - inversion H as [|? x ? strs' [p [Hk [Hn [Hp [Hpb [Hr [D1 D2]]]]]]] Hrest]; subst.
    change (sconcat (x :: strs')) with (String.append x (sconcat strs')) in Hs, H32, HP. rewrite length_append' in Hs, H32, HP.
    set (n := String.length x) in *.
    cbn [flat_map app].
    apply wp_lget' with (w := V32 (Z.of_N d0)); [exact Hd |].
    apply wp_lget' with (w := V32 p); [exact Hk |].
    apply wp_lget' with (w := V32 (Z.of_nat n)); [exact Hn |].
    apply wp_cons. cbn [step exec_basic].
    rewrite (wrap32_small (Z.of_N d0)), (wrap32_small p), (wrap32_small (Z.of_nat n)) by lia.
    replace (Z.to_N (Z.of_N d0)) with d0 by lia. replace (Z.to_N (Z.of_nat n)) with (N.of_nat n) by lia.
    unfold in_bounds.
    replace ((d0 + N.of_nat n <=? mem_size (s_mem s))%N) with true by (symmetry; apply N.leb_le; lia).
    replace ((Z.to_N p + N.of_nat n <=? mem_size (s_mem s))%N) with true by (symmetry; apply N.leb_le; lia).
    cbn [andb].
    set (s1 := with_mem s (mk_mem (copy_bytes (mem_bytes (s_mem s)) d0 (Z.to_N p) (N.of_nat n)) (mem_pages (s_mem s)))).
    assert (Ls1 : forall i v, lv s i v -> lv s1 i v) by (intros i v Hv; exact Hv).
    apply wp_lget' with (w := V32 (Z.of_N d0)); [exact (Ls1 _ _ Hd) |].
    apply wp_lget' with (w := V32 (Z.of_nat n)); [exact (Ls1 _ _ Hn) |].
    apply wp_cons. cbn [step exec_basic as_t eval_bin mkval].
    rewrite (wrap32_small (Z.of_N d0)), (wrap32_small (Z.of_nat n)), (wrap32_small (Z.of_N d0 + Z.of_nat n)),
      (wrap32_small (Z.of_N d0 + Z.of_nat n)) by lia.
    apply wp_lset' with (w := V32 (Z.of_N d0)); [exact (Ls1 _ _ Hd) | reflexivity |].
    set (s2 := setl s1 kd (V32 (Z.of_N d0 + Z.of_nat n))).
    assert (Hcp : forall y, (y < d0)%N -> mem_bytes (s_mem s2) y = mem_bytes (s_mem s) y)
      by (intros y Hy; apply copy_out; lia).
    apply (IH strs' s2 st (d0 + N.of_nat n)%N base).
    + eapply Forall2_impl; [| exact Hrest]. intros k' x' [p' [H1 [H2 [H3 [H4 [H5 [H6 H7]]]]]]].
      exists p'. split; [apply lv_setl_other with (w := V32 (Z.of_N d0)); [exact (Ls1 _ _ Hd) | exact H6 | exact (Ls1 _ _ H1)] |].
      split; [apply lv_setl_other with (w := V32 (Z.of_N d0)); [exact (Ls1 _ _ Hd) | exact H7 | exact (Ls1 _ _ H2)] |].
      split; [exact H3 |]. split; [exact H4 |]. split; [| auto].
      rewrite <- H5. apply read_bytes_ext. intros i Hi. apply Hcp. lia.
    + replace (Z.of_N (d0 + N.of_nat n)) with (Z.of_N d0 + Z.of_nat n) by lia.
      eapply lv_setl_same. exact (Ls1 _ _ Hd).
    + lia.
    + assert (Es : mem_size (s_mem s2) = mem_size (s_mem s)) by reflexivity. rewrite Es.
      rewrite Nat2N.inj_add in Hs. lia.
    + lia.
    + intros s' T' O' G' P' M' R'. apply HP.
      * rewrite T'. unfold s2. apply (typeof_setl s1 kd _ (V32 (Z.of_N d0))); [exact (Ls1 _ _ Hd) | reflexivity].
      * intros i Hi. rewrite O' by exact Hi. unfold s2, setl. cbn [s_locals with_locals].
        apply nth_error_lset1_other; [exact (lv_length _ _ _ (Ls1 _ _ Hd)) | exact Hi].
      * rewrite G'. reflexivity.
      * rewrite P'. reflexivity.
      * intros y Hy. rewrite M' by lia. unfold s2, s1, setl. cbn [s_mem with_locals with_mem mem_bytes]. apply copy_out. lia.
      * rewrite read_bytes_split, str_bytes_app. f_equal.
        -- rewrite <- (read_bytes_ext (mem_bytes (s_mem s2))) by (intros i Hi; symmetry; apply M'; lia).
           unfold s2, s1, setl. cbn [s_mem with_locals with_mem mem_bytes].
           pose proof (read_bytes_copy (mem_bytes (s_mem s)) d0 (Z.to_N p) (N.of_nat n)) as Ec.
           rewrite Nat2N.id in Ec. rewrite Ec. exact Hr.
        -- exact R'.
Qed.

Lemma strs_info : forall m lim ls ks strs, strs_in m lim ls ks strs ->
  Forall2 (fun k x => exists p, nth_error ls k = Some (V32 p) /\ nth_error ls (S k) = Some (V32 (Z.of_nat (String.length x))) /\
    0 <= p < 2 ^ 32 /\ str_at m lim (Z.to_N p) x) ks strs.
Proof.
  intros m lim ls ks strs H. eapply Forall2_impl; [| exact H]. intros k x R. cbn beta in R |- *.
  revert R. destruct (lslice ls k 2) as [|[p|p] [|[n|n] [|]]] eqn:E; intros R; cbn [rflat] in R; try contradiction.
  destruct R as [Hp [-> Hs]]. exists p.
  assert (E0 := f_equal (fun l => nth_error l 0) E). assert (E1 := f_equal (fun l => nth_error l 1) E).
  cbn beta in E0, E1. rewrite lslice_nth in E0, E1. cbn in E0, E1. rewrite Nat.add_0_r in E0. rewrite Nat.add_1_r in E1.
  auto.
Qed.

Lemma total_bound : forall (ks : list nat) strs, Forall2 (fun _ x => Z.of_nat (String.length x) < 2 ^ 32) ks strs ->
  Z.of_nat (String.length (sconcat strs)) <= Z.of_nat (length ks) * (2 ^ 32 - 1).
Proof.
  intros ks strs H. induction H as [|k x ks strs Hx Hr IH]; [cbn; lia |].
  change (sconcat (x :: strs)) with (String.append x (sconcat strs)).
  rewrite length_append', Nat2Z.inj_add. cbn [length]. rewrite Nat2Z.inj_succ. cbn beta in Hx. lia.
Qed.


Lemma Forall2_and_l : forall {A B} (P : A -> Prop) (Q : A -> B -> Prop) l l', Forall P l -> Forall2 Q l l' ->
  Forall2 (fun a b => P a /\ Q a b) l l'.
Proof. intros A B P Q l l' H1 H2. induction H2 as [|a b l l' Hq Hr IH]; constructor; inversion H1; subst; auto. Qed.

(** [concat_code]: the operands' strings in their locals (all below [kt]),
    four fresh locals [kt .. kt + 3]: their concatenation, in one new block. *)
Lemma concat_code_ok : forall M F ks strs kt s st hp,
  nth_error (wm_funcs M) 0 = Some alloc -> arena (s_globals s) (s_mem s) hp ->
  strs_in (mem_bytes (s_mem s)) hp (s_locals s) ks strs -> (N.of_nat (length ks) < 2 ^ 32)%N ->
  Forall (fun k => (k + 2 <= kt)%nat) ks ->
  is64 s kt -> is32 s (kt + 1) -> is32 s (kt + 2) -> is32 s (kt + 3) ->
  wp M (exec F M) (concat_code ks kt (kt + 1) (kt + 2) (kt + 3)) s st (fun s' st' =>
    map typeof (s_locals s') = map typeof (s_locals s) /\ frame kt (s_locals s) (s_locals s') /\
    exists hp', tl (s_globals s') = tl (s_globals s) /\ arena (s_globals s') (s_mem s') hp' /\
      mono (mem_bytes (s_mem s)) (mem_bytes (s_mem s')) hp hp' /\
      exists ws, st' = rev ws ++ st /\ rflat (mem_bytes (s_mem s')) hp' YS ws (GS (sconcat strs)) /\
        exists n, ws = [V32 (Z.of_N hp); V32 n]).
Proof.
  intros M F ks strs kt s st hp Hal A Hs Hlen B [z0 L0] [z1 L1] [z2 L2] [z3 L3].
  pose proof (Forall2_and_l _ _ _ _ B (strs_info _ _ _ _ _ Hs)) as Hi.
  pose proof A as [g' [Eg [Hle [H8 [H32 Hpg]]]]].
  assert (Hlen' : Forall2 (fun _ x => Z.of_nat (String.length x) < 2 ^ 32) ks strs).
  { eapply Forall2_impl; [| exact Hi]. intros k x [_ [p [_ [_ [Hp [Hb _]]]]]]. unfold inb in Hb. lia. }
  pose proof (total_bound _ _ Hlen') as Tb.
  set (T := Z.of_nat (String.length (sconcat strs))) in *.
  assert (T0 : 0 <= T) by (unfold T; lia).
  assert (T64 : T < 2 ^ 64) by lia.
  unfold concat_code. cbn [app].
  (* kt := 0 *)
  apply wp_const64. apply wp_lset' with (w := V64 z0); [exact L0 | reflexivity |].
  set (s1 := setl s kt (V64 (wrap I64 0))).
  assert (F1 : frame kt (s_locals s) (s_locals s1)).
  { intros i Hi'. unfold s1, setl. cbn [s_locals with_locals]. apply nth_error_lset1_other; [exact (lv_length _ _ _ L0) | lia]. }
  (* the sum *)
  apply wp_app. apply (sum_ok M (exec F M) kt ks strs s1 st 0).
  { eapply Forall2_impl; [| exact Hi]. intros k x [Bk [p [_ [H2 [_ [Hb _]]]]]].
    unfold inb in Hb. split; [| split; [lia | lia]]. unfold lv. rewrite F1 by lia. exact H2. }
  { eapply lv_setl_same. exact L0. }
  intros s2 C2 Hkt2. rewrite Z.add_0_l in Hkt2. fold T in Hkt2. rewrite (wrap64_small T) in Hkt2 by lia.
  destruct C2 as [Ty2' [G2 [M2 O2]]].
  assert (F2 : frame kt (s_locals s) (s_locals s2)).
  { intros i Hi'. rewrite O2 by (cbn; intros [?|[]]; lia). apply F1, Hi'. }
  assert (Ty2 : map typeof (s_locals s2) = map typeof (s_locals s)).
  { rewrite Ty2'. unfold s1. apply (typeof_setl s kt _ (V64 z0)); [exact L0 | reflexivity]. }
  assert (Up : forall i v, (kt < i)%nat -> lv s i v -> lv s2 i v).
  { intros i v Hi' Hv. unfold lv. rewrite O2 by (cbn; intros [?|[]]; lia).
    unfold s1, setl. cbn [s_locals with_locals]. rewrite nth_error_lset1_other by (exact (lv_length _ _ _ L0) || lia). exact Hv. }
  pose proof (Up (kt + 1)%nat _ ltac:(lia) L1) as L1'. pose proof (Up (kt + 2)%nat _ ltac:(lia) L2) as L2'. pose proof (Up (kt + 3)%nat _ ltac:(lia) L3) as L3'.
  (* the check *)
  cbn [app].
  apply wp_lget' with (w := V64 T); [exact Hkt2 |]. apply wp_const64. apply wp_rel64. cbn [eval_rel].
  rewrite (wrap64_small T) by lia. change (wrap I64 (wrap I64 (2 ^ 31))) with (2 ^ 31).
  destruct (Z.leb_spec (2 ^ 31) T) as [Big | Small].
  { apply wp_if_true. apply wp_trap. }
  apply wp_if_false. apply wp_nil. split; [reflexivity |].
  apply wp_lget' with (w := V64 T); [exact Hkt2 |].
  apply wp_cons. cbn [step exec_basic]. rewrite (wrap32_small T) by lia.
  apply wp_lset' with (w := V32 z1); [exact L1' | reflexivity |].
  set (s3 := setl s2 (kt + 1) (V32 T)).
  assert (L2s3 : lv s3 (kt + 2) (V32 z2)) by exact (lv_setl_other s2 (kt + 1) (V32 T) (V32 z1) (kt + 2) (V32 z2) L1' ltac:(lia) L2').
  assert (L3s3 : lv s3 (kt + 3) (V32 z3)) by exact (lv_setl_other s2 (kt + 1) (V32 T) (V32 z1) (kt + 3) (V32 z3) L1' ltac:(lia) L3').
  (* the allocation *)
  apply wp_app.
  apply (alloc_dyn_wp M F s3 _ (kt + 1) (kt + 2) (Z.to_N T) hp (V32 z2)).
  { exact Hal. }
  { unfold s3, setl. cbn [s_globals s_mem with_locals]. rewrite G2, M2. exact A. }
  { lia. }
  { unfold s3, setl. cbn [s_locals with_locals]. rewrite Z2N.id by lia. apply nth_error_lset1_same. exact (lv_length _ _ _ L1'). }
  { lia. }
  { exact L2s3. }
  { reflexivity. }
  intros s4 E4 A4 T4 SB4.
  assert (Ekp4 : lv s4 (kt + 2) (V32 (Z.of_N hp))).
  { unfold lv. rewrite E4. apply nth_error_lset1_same. exact (lv_length _ _ _ L2s3). }
  assert (O4 : forall i, i <> (kt + 2)%nat -> nth_error (s_locals s4) i = nth_error (s_locals s3) i).
  { intros i Hi'. rewrite E4. apply nth_error_lset1_other; [exact (lv_length _ _ _ L2s3) | exact Hi']. }
  cbn [app].
  apply wp_lget' with (w := V32 (Z.of_N hp)); [exact Ekp4 |].
  assert (L3s4 : lv s4 (kt + 3) (V32 z3)) by (unfold lv; rewrite O4 by lia; exact L3s3).
  apply wp_lset' with (w := V32 z3); [exact L3s4 | reflexivity |].
  set (s5 := setl s4 (kt + 3) (V32 (Z.of_N hp))).
  assert (O5 : forall i, i <> (kt + 3)%nat -> nth_error (s_locals s5) i = nth_error (s_locals s4) i).
  { intros i Hi'. unfold s5, setl. cbn [s_locals with_locals]. apply nth_error_lset1_other; [exact (lv_length _ _ _ L3s4) | exact Hi']. }
  assert (F5 : frame kt (s_locals s) (s_locals s5)).
  { intros i Hi'. rewrite O5, O4 by lia. unfold s3, setl. cbn [s_locals with_locals].
    rewrite nth_error_lset1_other by (exact (lv_length _ _ _ L1') || lia). apply F2, Hi'. }
  assert (Mem5 : forall y, (y < hp)%N -> mem_bytes (s_mem s5) y = mem_bytes (s_mem s) y).
  { intros y Hy. unfold s5, setl. cbn [s_mem with_locals]. rewrite SB4 by exact Hy. unfold s3, setl. cbn [s_mem with_locals].
    rewrite M2. reflexivity. }
  pose proof A4 as [g4 [Eg4 [Hle4 [H84 [H324 Hpg4]]]]].
  (* the copies *)
  apply wp_app.
  apply (copy_ok M (exec F M) (kt + 3) ks strs s5 st hp hp).
  { eapply Forall2_impl; [| exact Hi]. intros k x [Bk [p [H1 [H2 [Hp [Hb Hr]]]]]]. unfold inb in Hb.
    exists p. split; [unfold lv; rewrite F5 by lia; exact H1 |]. split; [unfold lv; rewrite F5 by lia; exact H2 |].
    split; [exact Hp |]. split; [exact Hb |]. split; [| split; lia].
    rewrite <- Hr. apply read_bytes_ext. intros i Hi'. apply Mem5. lia. }
  { eapply lv_setl_same. exact L3s4. }
  { lia. }
  { unfold s5, setl. cbn [s_mem with_locals]. unfold T in Hle4. lia. }
  { unfold T in H324. lia. }
  intros s6 T6 O6 G6 P6 M6 R6.
  apply wp_lget' with (w := V32 (Z.of_N hp)).
  { unfold lv. rewrite O6, O5 by lia. exact Ekp4. }
  apply wp_lget' with (w := V32 T).
  { unfold lv. rewrite O6, O5, O4 by lia. unfold s3, setl. cbn [s_locals with_locals]. apply nth_error_lset1_same. exact (lv_length _ _ _ L1'). }
  apply wp_nil.
  split.
  { rewrite T6. unfold s5. rewrite (typeof_setl s4 (kt + 3) _ (V32 z3)) by (exact L3s4 || reflexivity).
    rewrite E4, (typeof_lset _ (kt + 2) _ (V32 z2)) by (exact L2s3 || reflexivity).
    unfold s3. rewrite (typeof_setl s2 (kt + 1) _ (V32 z1)) by (exact L1' || reflexivity). exact Ty2. }
  split.
  { intros i Hi'. rewrite O6 by lia. apply F5, Hi'. }
  exists (hp + Z.to_N T)%N. split.
  { rewrite G6. unfold s5, setl. cbn [s_globals with_locals]. rewrite T4. unfold s3, setl. cbn [s_globals with_locals]. rewrite G2. reflexivity. }
  split.
  { rewrite G6. apply (arena_pages _ (s_mem s5)); [exact A4 | exact P6]. }
  split.
  { split; [| lia]. intros y Hy. rewrite M6 by lia. apply Mem5, Hy. }
  exists [V32 (Z.of_N hp); V32 T]. split; [reflexivity |]. split; [| exists T; reflexivity].
  cbn [rflat]. split; [lia |]. split; [reflexivity |]. split.
  - unfold inb. unfold T. lia.
  - rewrite N2Z.id. exact R6.
Qed.

Lemma nth_fresh4' : forall (L x : list vt) i, (i < 4)%nat ->
  nth_error (((((L ++ [I64]) ++ [I32]) ++ [I32]) ++ [I32]) ++ x) (length L + i) = nth_error [I64; I32; I32; I32] i.
Proof.
  intros L x i H. rewrite <- !app_assoc. rewrite nth_error_app2 by lia.
  replace (length L + i - length L)%nat with i by lia. destruct i as [|[|[|[|i]]]]; try reflexivity; lia.
Qed.

(** ** The construct *)

Lemma concat_sim : forall L db a b, chain_ok L db a -> chain_ok L db b -> sime L db (XPrim (PBin OConcat) [a; b]).
Proof.
  intros L db a b Ha Hb Gs Rs c t code c' Hc. rewrite cexp_concat in Hc.
  destruct (cchain L db Gs Rs a c) as [[[ks codes] c1]|] eqn:E1; [| discriminate].
  destruct (cchain L db Gs Rs b c1) as [[[ks' codes'] c2]|] eqn:E2; [| discriminate].
  destruct (N.of_nat (length (ks ++ ks')) <? 2 ^ 32)%N eqn:Hn; [| discriminate]. apply N.ltb_lt in Hn.
  unfold fresh_vt in Hc. cbn [fst snd c_locals c_data c_insts] in Hc.
  set (k := length (c_locals c2)) in *.
  replace (length (c_locals c2 ++ [I64])) with (k + 1)%nat in Hc by (rewrite length_app; reflexivity).
  replace (length ((c_locals c2 ++ [I64]) ++ [I32])) with (k + 2)%nat in Hc by (rewrite !length_app; cbn; lia).
  replace (length (((c_locals c2 ++ [I64]) ++ [I32]) ++ [I32])) with (k + 3)%nat in Hc by (rewrite !length_app; cbn; lia).
  injection Hc as <- <- <-.
  destruct (Ha _ _ _ _ _ _ E1) as [X1 [K1 W1]]. destruct (Hb _ _ _ _ _ _ E2) as [X2 [K2 W2]].
  pose proof (ext_length _ _ X1) as L1. pose proof (ext_length _ _ X2) as L2.
  assert (X3 : ext c2 (mk_cst ((((c_locals c2 ++ [I64]) ++ [I32]) ++ [I32]) ++ [I32]) (c_data c2) (c_insts c2))).
  { split; [exists [I64; I32; I32; I32]; cbn [c_locals]; rewrite <- !app_assoc; reflexivity |].
    split; exists []; cbn; rewrite app_nil_r; reflexivity. }
  split; [eapply ext_trans; [exact X1 | eapply ext_trans; [exact X2 | exact X3]] |].
  intros M F G rho s st hp cE He Hi.
  assert (He2 : ext c2 cE) by (eapply ext_trans; [exact X3 | exact He]).
  assert (He1 : ext c1 cE) by (eapply ext_trans; [exact X2 | exact He2]).
  apply wp_app. eapply wp_mono; [| apply (W1 M F G rho s st hp cE He1 Hi)].
  intros s1 st1 [-> [Ht1 [hp1 [Gr1 [sa [Ea Sa]]]]]].
  pose proof (minv_after _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hi L1 Ht1 Gr1) as Hi1.
  apply wp_app. eapply wp_mono; [| apply (W2 M F G rho s1 st hp1 cE He2 Hi1)].
  intros s2 st2 [-> [Ht2 [hp2 [Gr2 [sb [Eb Sb]]]]]].
  pose proof He as [[x Ex] _]. cbn [c_locals] in Ex.
  assert (Ty : forall i, (i < 4)%nat -> nth_error (map typeof (s_locals s2)) (k + i) = nth_error [I64; I32; I32; I32] i)
    by (intros i Hi'; rewrite Ht2, Ex; apply nth_fresh4'; exact Hi').
  eapply wp_mono; [| apply (concat_code_ok M F (ks ++ ks') (sa ++ sb) k s2 st hp2)].
  - intros s3 st3 [T3 [F3 [hp3 [G3 [A3 [M3 [ws [-> [R3 _]]]]]]]]].
    split; [rewrite T3; exact Ht2 |]. exists hp3. split.
    + eapply grown_trans; [exact L1 | exact Gr1 |]. eapply grown_trans; [exact L2 | exact Gr2 |].
      split; [exact F3 | split; [exact G3 | split; [exact A3 | exact M3]]].
    + exists (GS (sconcat (sa ++ sb))), ws. split; [| auto].
      rewrite geval_prim. cbn [gevals]. rewrite Ea, Eb, sconcat_app. reflexivity.
  - exact (mod_ok_alloc _ _ _ (minv_mod _ _ _ _ _ _ _ _ _ _ _ Hi)).
  - exact (proj1 (proj2 (proj2 Gr2))).
  - apply Forall2_app; [| exact Sb].
    destruct Gr2 as [F2 [_ [_ M2]]].
    eapply strs_lift; [exact M2 | exact F2 | | exact Sa].
    eapply Forall_impl; [| exact K1]. intros k' Hk. cbn beta in Hk |- *. lia.
  - exact Hn.
  - apply Forall_app. split.
    + eapply Forall_impl; [| exact K1]. intros k' Hk. cbn beta in Hk |- *. lia.
    + eapply Forall_impl; [| exact K2]. intros k' Hk. cbn beta in Hk |- *. lia.
  - apply is64_of. rewrite <- (Nat.add_0_r k), Ty by lia. reflexivity.
  - apply is32_of. rewrite Ty by lia. reflexivity.
  - apply is32_of. rewrite Ty by lia. reflexivity.
  - apply is32_of. rewrite Ty by lia. reflexivity.
Qed.

Print Assumptions chain_leaf.
Print Assumptions chain_node.
Print Assumptions concat_sim.
