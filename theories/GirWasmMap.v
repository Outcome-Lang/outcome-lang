(** * Maps into a fresh array, for scalar elements

    - [alloc_dyn_wp]: [alloc_dyn kn kp] (a size held in a local) is
      [alloc_into_wp]'s twin: a trap, or the old top in [kp], the top at
      [hp + n], the other globals and the bytes below [hp] kept.
    - [map_gen_sim]: [map_code] for an element type that reads no memory
      ([is_scalar]: [YU], [YB], [YI]). The array is allocated before the
      loop; every round runs the body at the current top (above the array),
      then stores the element into its slot (below that top). Since a
      scalar value is all in its flat words, the store disturbs no value
      the loop still needs: the environment lies below the array, the slots
      already written lie below the round's slot.
    - [range_map_sim], [foldv_map_sim]: the map shapes of [XRange] and of
      [XFoldR] over an array, from [cexp]'s result. *)

From Stdlib Require Import ZArith NArith List Bool Lia.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Order Expr Plan Gir WasmSub GirWasm GirWasmAlloc GirWasmProof GirWasmFrag GirWasmMem
  GirWasmSim GirWasmCons GirWasmPrim GirWasmLoop GirWasmLoopSim GirWasmWrites GirWasmLoopCases.
Import ListNotations.

Local Open Scope Z_scope.

(** ** A dynamic allocation *)

Lemma alloc_dyn_wp : forall M F s st kn kp n hp w (P : state -> list val -> Prop),
  nth_error (wm_funcs M) 0 = Some alloc -> arena (s_globals s) (s_mem s) hp ->
  kn <> kp -> nth_error (s_locals s) kn = Some (V32 (Z.of_N n)) -> (n < 2 ^ 32)%N ->
  nth_error (s_locals s) kp = Some w -> typeof w = I32 ->
  (forall s', s_locals s' = lset (s_locals s) kp [V32 (Z.of_N hp)] ->
     arena (s_globals s') (s_mem s') (hp + n) -> tl (s_globals s') = tl (s_globals s) ->
     same_below hp (mem_bytes (s_mem s)) (mem_bytes (s_mem s')) -> P s' st) ->
  wp M (exec F M) (alloc_dyn kn kp) s st P.
Proof.
  intros M F [ls g m] st kn kp n hp w P Hf A Dk En Hn Ew Tw HP. unfold alloc_dyn.
  pose proof A as [g' [Eg [Hle [H8 [H32 Hpg]]]]]. cbn [s_globals s_mem s_locals] in *. subst g.
  assert (Hk : (kp < length ls)%nat) by (apply nth_error_Some; congruence).
  unfold mem_size, page_size, max_pages in *.
  assert (Ehp32 : wrap I32 (Z.of_N hp) = Z.of_N hp) by (apply wrap_small; rewrite modulus32; lia).
  assert (Ehp64 : wrap I64 (Z.of_N hp) = Z.of_N hp) by (apply wrap_small; rewrite modulus64; lia).
  assert (En32 : wrap I32 (Z.of_N n) = Z.of_N n) by (apply wrap_small; rewrite modulus32; lia).
  assert (En64 : wrap I64 (Z.of_N n) = Z.of_N n) by (apply wrap_small; rewrite modulus64; lia).
  assert (Es64 : wrap I64 (Z.of_N hp + Z.of_N n) = Z.of_N hp + Z.of_N n) by (apply wrap_small; rewrite modulus64; lia).
  assert (Ep32 : wrap I32 (Z.of_N (mem_pages m)) = Z.of_N (mem_pages m)) by (apply wrap_small; rewrite modulus32; lia).
  assert (Ep64 : wrap I64 (Z.of_N (mem_pages m)) = Z.of_N (mem_pages m)) by (apply wrap_small; rewrite modulus64; lia).
  assert (E16 : wrap I64 16 = 16) by reflexivity.
  assert (Esh : wrap I64 (Z.shiftl (Z.of_N (mem_pages m)) (16 mod width I64)) = Z.of_N (mem_pages m) * 65536) by (apply shl16; lia).
  assert (Esh2 : wrap I64 (Z.of_N (mem_pages m) * 65536) = Z.of_N (mem_pages m) * 65536)
    by (apply wrap_small; rewrite modulus64; lia).
  assert (En' : nth_error (lset ls kp [V32 (Z.of_N hp)]) kn = Some (V32 (Z.of_N n)))
    by (rewrite nth_error_lset1_other by (exact Hk || congruence); exact En).
  apply wp_cons. cbn [step exec_basic nth_error].
  apply wp_lset with (w := w); [exact Ew | exact Tw |]. cbn [with_locals s_locals s_globals s_mem].
  apply wp_lget with (w := V32 (Z.of_N hp)); [cbn [s_locals]; apply nth_error_lset1_same, Hk |].
  apply wp_cons; cbn [step exec_basic as_t mkval]; rewrite ?Ehp32, ?Ehp64.
  apply wp_lget with (w := V32 (Z.of_N n)); [cbn [s_locals]; exact En' |].
  do 7 (apply wp_cons; cbn [step exec_basic as_t eval_bin eval_rel mkval bool_val s_mem s_locals s_globals with_locals];
        repeat (first [rewrite Ehp32 | rewrite Ehp64 | rewrite En32 | rewrite En64 | rewrite Es64 | rewrite Ep32 | rewrite Ep64
                      | rewrite E16 | rewrite Esh | rewrite Esh2 | rewrite wrap64_wrap])).
  apply wp_if. rewrite ?wrap32_b01.
  destruct (Z.leb_spec (Z.of_N (mem_pages m) * 65536) (Z.of_N hp + Z.of_N n)) as [Hg | Hg]; cbn [Z.eqb Pos.eqb].
  - (* through [alloc] *)
    apply wp_lget with (w := V32 (Z.of_N n)); [cbn [s_locals]; exact En' |].
    apply wp_cons.
    set (s1 := with_locals (mk_state ls (V32 (Z.of_N hp) :: g') m) (lset ls kp [V32 (Z.of_N hp)])).
    assert (A1 : arena (s_globals s1) (s_mem s1) hp) by exact A.
    pose proof (alloc_spec M F s1 (Z.of_N n) [] hp Hf A1 ltac:(lia)) as Ha.
    destruct (step M (exec F M) (ICall 0) s1 [V32 (Z.of_N n)]) as [s2 st2 | | | |]; try exact I; try contradiction.
    destruct Ha as [-> [Hl2 [A2 [T2 [Sb2 Ms2]]]]].
    apply wp_lset with (w := V32 (Z.of_N hp)).
    { rewrite Hl2. cbn [s1 s_locals with_locals]. apply nth_error_lset1_same, Hk. }
    { reflexivity. }
    apply wp_nil. split; [reflexivity |]. apply wp_nil. apply HP.
    + cbn [with_locals s_locals]. rewrite Hl2. cbn [s1 s_locals with_locals]. apply lset1_twice, Hk.
    + cbn [with_locals s_globals s_mem]. rewrite N2Z.id in A2. exact A2.
    + cbn [with_locals s_globals]. rewrite T2. reflexivity.
    + cbn [with_locals s_mem]. intros x Hx. apply Sb2. cbn [s1 s_mem with_locals]. unfold mem_size, page_size. lia.
  - (* the inline bump *)
    assert (Es32 : wrap I32 (Z.of_N hp + Z.of_N n) = Z.of_N hp + Z.of_N n) by (apply wrap_small; rewrite modulus32; lia).
    apply wp_lget with (w := V32 (Z.of_N hp)); [cbn [s_locals]; apply nth_error_lset1_same, Hk |].
    apply wp_lget with (w := V32 (Z.of_N n)); [cbn [s_locals]; exact En' |].
    do 2 (apply wp_cons; cbn [step exec_basic as_t eval_bin mkval set_val vt_eqb typeof s_globals with_globals with_locals];
          repeat (first [rewrite Ehp32 | rewrite En32 | rewrite Es32 | rewrite wrap32_wrap])).
    apply wp_nil. split; [reflexivity |]. apply wp_nil. apply HP.
    + reflexivity.
    + exists g'. cbn [s_globals s_mem with_globals with_locals]. split; [rewrite N2Z.inj_add; reflexivity |]. unfold mem_size, page_size, max_pages. change (2 ^ 32)%N with 4294967296%N in *. repeat split; lia.
    + reflexivity.
    + intros x _. reflexivity.
Qed.

Print Assumptions alloc_dyn_wp.

(** ** An unused variable

    The map shapes compile their body [h] with the accumulator (local
    variable 1, which [h] does not read: [uses 1 h = false]) typed [YU];
    GIR evaluates [h] with the accumulator's actual value. An expression's
    value depends only on the variables it reads. *)

Definition agree (e : ge) (rho rho' : list gv) : Prop :=
  forall i, uses i e = true -> nth_error rho i = nth_error rho' i.

Lemma uses_list : forall k es b,
  uses k (XWith es b) = existsb (uses k) es /\ uses k (XTup es) = existsb (uses k) es /\
  forall p, uses k (XPrim p es) = existsb (uses k) es.
Proof.
  intros k es b. induction es as [|a es [IH1 [IH2 IH3]]]; [repeat split; reflexivity |].
  cbn [existsb]. rewrite <- IH1. split; [reflexivity |]. split; [rewrite IH1, <- IH2; reflexivity |].
  intros p. rewrite IH1, <- (IH3 p). reflexivity.
Qed.

Lemma gevals_agree : forall es G rho rho',
  Forall (fun e => forall G rho rho', agree e rho rho' -> geval G rho e = geval G rho' e) es ->
  (forall i, existsb (uses i) es = true -> nth_error rho i = nth_error rho' i) ->
  gevals G rho es = gevals G rho' es.
Proof.
  intros es G rho rho' H. induction H as [|x l Hx Hl IH]; intros A; [reflexivity |].
  cbn [gevals]. rewrite (Hx G rho rho') by (intros i Hi; apply A; cbn [existsb]; rewrite Hi; reflexivity).
  rewrite IH by (intros i Hi; apply A; cbn [existsb]; rewrite Hi, orb_true_r; reflexivity). reflexivity.
Qed.

Ltac agr H Hi := apply H; cbn [uses]; rewrite Hi; rewrite ?orb_true_r, ?orb_true_l; reflexivity.

Theorem geval_agree : forall e G rho rho', agree e rho rho' -> geval G rho e = geval G rho' e.
Proof.
  apply (ge_ind' (fun e => forall G rho rho', agree e rho rho' -> geval G rho e = geval G rho' e)); unfold agree.
  - intros i G rho rho' H. cbn [geval]. apply H. cbn [uses]. apply Nat.eqb_refl.
  - reflexivity.
  - reflexivity.
  - intros a b IHa IHb G rho rho' H. cbn [geval].
    rewrite (IHa G rho rho') by (intros i Hi; agr H Hi).
    destruct (geval G rho' a); [| reflexivity]. apply IHb. intros [|i] Hi; [reflexivity |]. cbn. agr H Hi.
  - intros es b IHes IHb G rho rho' H. rewrite !geval_with.
    rewrite (gevals_agree es G rho rho' IHes); [reflexivity |].
    intros i Hi. apply H. rewrite (proj1 (uses_list i es b)). exact Hi.
  - intros c a b IHc IHa IHb G rho rho' H. cbn [geval].
    rewrite (IHc G rho rho') by (intros i Hi; agr H Hi).
    rewrite (IHa G rho rho') by (intros i Hi; agr H Hi).
    rewrite (IHb G rho rho') by (intros i Hi; agr H Hi). reflexivity.
  - intros es IHes G rho rho' H. rewrite !geval_tup.
    rewrite (gevals_agree es G rho rho' IHes); [reflexivity |].
    intros i Hi. apply H. rewrite (proj1 (proj2 (uses_list i es XBail))). exact Hi.
  - intros n i a IHa G rho rho' H. cbn [geval]. rewrite (IHa G rho rho') by (intros j Hj; agr H Hj). reflexivity.
  - intros a IHa G rho rho' H. cbn [geval]. rewrite (IHa G rho rho') by (intros j Hj; agr H Hj). reflexivity.
  - intros a IHa G rho rho' H. cbn [geval]. rewrite (IHa G rho rho') by (intros j Hj; agr H Hj). reflexivity.
  - intros a l r IHa IHl IHr G rho rho' H. cbn [geval].
    rewrite (IHa G rho rho') by (intros i Hi; agr H Hi).
    destruct (geval G rho' a) as [[]|]; try reflexivity.
    + apply IHl. intros [|i] Hi; [reflexivity |]. cbn. agr H Hi.
    + apply IHr. intros [|i] Hi; [reflexivity |]. cbn. agr H Hi.
  - reflexivity.
  - intros h t IHh IHt G rho rho' H. cbn [geval].
    rewrite (IHh G rho rho') by (intros i Hi; agr H Hi).
    rewrite (IHt G rho rho') by (intros i Hi; agr H Hi). reflexivity.
  - intros l i b IHl IHi IHb G rho rho' H. rewrite !geval_foldr.
    rewrite (IHl G rho rho') by (intros j Hj; agr H Hj).
    rewrite (IHi G rho rho') by (intros j Hj; agr H Hj).
    destruct (geval G rho' l) as [[| | | | | | | xs0 | | |]|]; try reflexivity. destruct (geval G rho' i) as [vi|]; [| reflexivity].
    induction xs0 as [|x xs IH]; [reflexivity |]. cbn [foldr_go]. rewrite IH.
    destruct (foldr_go G rho' b vi xs) as [acc|]; [| reflexivity].
    apply IHb. intros [|[|j]] Hj; [reflexivity | reflexivity |]. cbn. agr H Hj.
  - intros lo hi i b IHlo IHhi IHi IHb G rho rho' H. rewrite !geval_range.
    rewrite (IHlo G rho rho') by (intros j Hj; agr H Hj).
    rewrite (IHhi G rho rho') by (intros j Hj; agr H Hj).
    rewrite (IHi G rho rho') by (intros j Hj; agr H Hj).
    destruct (geval G rho' lo) as [[| | l0 | | | | | | | |]|]; try reflexivity.
    destruct (geval G rho' hi) as [[| | h0 | | | | | | | |]|]; try reflexivity. destruct (geval G rho' i) as [vi|]; [| reflexivity].
    induction (Z.to_nat _) as [|k IH]; [reflexivity |]. cbn [range_go]. rewrite IH.
    destruct (range_go G rho' b h0 vi k) as [acc|]; [| reflexivity].
    apply IHb. intros [|[|j]] Hj; [reflexivity | reflexivity |]. cbn. agr H Hj.
  - intros n s c b IHn IHs IHc IHb G rho rho' H. rewrite !geval_while.
    rewrite (IHn G rho rho') by (intros j Hj; agr H Hj).
    rewrite (IHs G rho rho') by (intros j Hj; agr H Hj).
    destruct (geval G rho' n) as [[| | k0 | | | | | | | |]|]; try reflexivity. destruct (geval G rho' s) as [s0|]; [| reflexivity].
    generalize s0. induction (Z.to_nat k0) as [|k IH]; intros st; [reflexivity |]. cbn [while_go].
    rewrite (IHc G (st :: rho) (st :: rho')) by (intros [|j] Hj; [reflexivity |]; cbn; agr H Hj).
    destruct (geval G (st :: rho') c) as [[|[]| | | | | | | | |]|]; try reflexivity.
    rewrite (IHb G (st :: rho) (st :: rho')) by (intros [|j] Hj; [reflexivity |]; cbn; agr H Hj).
    destruct (geval G (st :: rho') b); [apply IH | reflexivity].
  - intros a b IHa IHb G rho rho' H. cbn [geval].
    rewrite (IHa G rho rho') by (intros i Hi; agr H Hi).
    destruct (geval G rho' a); [| reflexivity]. apply IHb. intros i Hi. agr H Hi.
  - intros l n c IHl IHn IHc G rho rho' H. cbn [geval].
    rewrite (IHl G rho rho') by (intros i Hi; agr H Hi).
    destruct (geval G rho' l) as [[| | | | | | | xs0 | | |]|]; try reflexivity. destruct xs0 as [|x xs].
    + apply IHn. intros i Hi. agr H Hi.
    + apply IHc. intros [|[|j]] Hj; [reflexivity | reflexivity |]. cbn. agr H Hj.
  - intros p es IHes G rho rho' H. rewrite !geval_prim.
    rewrite (gevals_agree es G rho rho' IHes); [reflexivity |].
    intros i Hi. apply H. rewrite (proj2 (proj2 (uses_list i es XBail))). exact Hi.
  - reflexivity.
Qed.

Print Assumptions geval_agree.

(** The body of a map, with the accumulator replaced. *)
Corollary geval_unused1 : forall G x a a' rho h, uses 1 h = false ->
  geval G (x :: a :: rho) h = geval G (x :: a' :: rho) h.
Proof.
  intros G x a a' rho h U. apply geval_agree. intros [|[|i]] Hi; [reflexivity | congruence | reflexivity].
Qed.

(** ** Scalars *)

Lemma loc_typ : forall ls cE k t, map typeof ls = c_locals cE -> nth_error (c_locals cE) k = Some t ->
  exists w, nth_error ls k = Some w /\ typeof w = t.
Proof.
  intros ls cE k t H E. rewrite <- H, nth_error_map in E.
  destruct (nth_error ls k) as [w|]; cbn in E; [injection E as <-; eauto | discriminate].
Qed.

Lemma rflat_scalar : forall t m m' lim lim' ws v, is_scalar t = true -> rflat m lim t ws v -> rflat m' lim' t ws v.
Proof. intros t m m' lim lim' ws v S H. destruct t; try discriminate; exact H. Qed.

Lemma rmem_scalar_ext : forall t m m' lim a v, is_scalar t = true -> rmem m lim t a v ->
  (forall x, (a <= x < a + msize t)%N -> m' x = m x) -> rmem m' lim t a v.
Proof.
  intros t m m' lim a v S H B. destruct t; try discriminate; destruct v; cbn [rmem msize] in *; try tauto.
  - destruct H as [Hi E]. split; [exact Hi |]. rewrite <- E. apply ld_ext. intros i Hi'. apply B. cbn in Hi'. lia.
  - destruct H as [R [Hi E]]. split; [exact R |]. split; [exact Hi |]. rewrite <- E. apply ld_ext. intros i Hi'. apply B. cbn in Hi'. lia.
Qed.

Lemma elems_scalar_ext : forall t m m' lim l p, is_scalar t = true -> elems (rmem m lim t) (msize t) p l ->
  (forall x, (p <= x < p + msize t * N.of_nat (length l))%N -> m' x = m x) -> elems (rmem m' lim t) (msize t) p l.
Proof.
  intros t m m' lim l. induction l as [|x l IH]; intros p S H B; [exact I |].
  destruct H as [Hx Hl]. split.
  - apply (rmem_scalar_ext _ m); [exact S | exact Hx |]. intros y Hy. apply B. cbn [length]. lia.
  - apply IH; [exact S | exact Hl |]. intros y Hy. apply B. cbn [length]. lia.
Qed.

Lemma elems_app1 : forall R sz l p x, elems R sz p l -> R (p + N.of_nat (length l) * sz)%N x -> elems R sz p (l ++ [x]).
Proof.
  intros R sz l. induction l as [|y l IH]; intros p x H Hx.
  - cbn. split; [| exact I]. replace p with (p + N.of_nat 0 * sz)%N at 1 by lia. exact Hx.
  - destruct H as [Hy Hl]. split; [exact Hy |]. apply IH; [exact Hl |].
    replace (p + sz + N.of_nat (length l) * sz)%N with (p + N.of_nat (length (y :: l)) * sz)%N by (cbn [length]; lia).
    exact Hx.
Qed.

Lemma elems_mono_s : forall t m m' lim lim' sz p l, mono m m' lim lim' -> elems (rmem m lim t) sz p l -> elems (rmem m' lim' t) sz p l.
Proof. intros t m m' lim lim' sz p l Hm H. eapply elems_mono; [| exact H]. intros a x. apply rmem_mono. exact Hm. Qed.

Lemma grown_mem : forall n hp s hp1 s1 m', grown n hp s hp1 s1 -> mem_pages m' = mem_pages (s_mem s1) ->
  (forall x, (x < hp)%N -> mem_bytes m' x = mem_bytes (s_mem s1) x) -> grown n hp s hp1 (with_mem s1 m').
Proof.
  intros n hp s hp1 s1 m' [F [T [A [Sb Le]]]] P B. split; [exact F |]. split; [exact T |].
  split; [eapply arena_pages; [exact A | exact P] |]. split; [| exact Le].
  intros x Hx. cbn [s_mem with_mem]. rewrite B by exact Hx. apply Sb, Hx.
Qed.

Lemma scalar_msize : forall t, is_scalar t = true -> (msize t <= 8)%N.
Proof. intros t S. destruct t; try discriminate; cbn; lia. Qed.

(** The size check before the allocation: [kb] (i64) and [kq] (i32) get
    [n * sz], a trap from [2^31] on. *)
Lemma wp_map_size : forall M run kn kb kq n sz s st rest P wb wq,
  lv s kn (V32 (Z.of_nat n)) -> Z.of_nat n < 2 ^ 32 -> 0 <= sz <= 8 ->
  lv s kb wb -> typeof wb = I64 -> lv s kq wq -> typeof wq = I32 -> kb <> kq ->
  (Z.of_nat n * sz < 2 ^ 31 -> wp M run rest (setl (setl s kb (V64 (Z.of_nat n * sz))) kq (V32 (Z.of_nat n * sz))) st P) ->
  wp M run ([ILocalGet kn; IExtendU; IConst I64 sz; IBin I64 BMul; ILocalTee kb;
             IConst I64 (2 ^ 31); IRel I64 RGeU; IIf None [IUnreachable] [];
             ILocalGet kb; IWrap; ILocalSet kq] ++ rest) s st P.
Proof.
  intros M run kn kb kq n sz s st rest P wb wq Hn Hn32 Hsz Hb Tb Hq Tq D H. cbn [app].
  assert (E1 : wrap I32 (Z.of_nat n) = Z.of_nat n) by (apply wrap_small; rewrite modulus32; lia).
  assert (E2 : wrap I64 (Z.of_nat n) = Z.of_nat n) by (apply wrap_small; rewrite modulus64; lia).
  assert (E3 : wrap I64 sz = sz) by (apply wrap_small; rewrite modulus64; lia).
  assert (E4 : wrap I64 (Z.of_nat n * sz) = Z.of_nat n * sz) by (apply wrap_small; rewrite modulus64; nia).
  assert (E5 : wrap I64 (2 ^ 31) = 2 ^ 31) by reflexivity.
  apply wp_lget with (w := V32 (Z.of_nat n)); [exact Hn |].
  apply wp_cons. cbn [step exec_basic]. rewrite ?E1.
  apply wp_cons. cbn [step exec_basic mkval]. rewrite ?E3.
  apply wp_cons. cbn [step exec_basic as_t eval_bin mkval]. rewrite ?E2, ?E3, ?E4, ?E4.
  apply wp_cons. cbn [step exec_basic]. rewrite (set_val_lset _ _ (V64 (Z.of_nat n * sz)) wb Hb ltac:(rewrite Tb; reflexivity)).
  fold (setl s kb (V64 (Z.of_nat n * sz))).
  apply wp_cons. cbn [step exec_basic mkval]. rewrite ?E5.
  apply wp_cons. cbn [step exec_basic as_t eval_rel bool_val]. rewrite ?E4, ?E5.
  apply wp_if. destruct (Z.leb_spec (2 ^ 31) (Z.of_nat n * sz)) as [Hg | Hg].
  - rewrite if_wrap1. apply wp_trap.
  - rewrite if_wrap0. apply wp_nil. split; [reflexivity |].
    apply wp_lget with (w := V64 (Z.of_nat n * sz)); [eapply lv_setl_same; exact Hb |].
    apply wp_cons. cbn [step exec_basic].
    rewrite (wrap_small I32) by (rewrite modulus32; lia).
    apply (wp_lset' M run kq rest _ st P (V32 (Z.of_nat n * sz)) wq);
      [apply lv_setl_ne; [exact Hq | exact (not_eq_sym D) | eapply lv_length; exact Hb] | rewrite Tq; reflexivity |].
    apply H. exact Hg.
Qed.

(** ** The loop of [map_code], for a scalar element type

    From [s0] (the count [n] in [kn], the arena's top [d]) the array of
    [n] slots is allocated at [d]; round [j] runs [pre] (which sets the
    body's environment: element [j] as variable 0, the unused accumulator
    as [GU] at type [YU]), the body, and stores the image into slot [j].
    [kf] bounds the locals [pre] reads (they are kept from [s0]). *)

Lemma map_loop : forall L db M cE Gs Rs G rho n0 kf F s0 st d n th kn ki kd kq kv kb ka tx kx pre ch c9 c10 c11
    (arg : nat -> gv) h,
  is_scalar th = true ->
  sim L db Gs ((tx, kx) :: (YU, ka) :: Rs) h c9 th ch c10 ->
  ext c10 cE -> ext c11 cE -> c_locals c11 = c_locals c10 ++ flat th ++ [] -> kv = length (c_locals c10) ->
  ki = S kn -> kd = S ki -> kq = S kd -> kb = S kq -> (n0 <= kf)%nat -> (kf <= kn)%nat -> (kb < length (c_locals c9))%nat ->
  nth_error (c_locals cE) ki = Some I32 -> nth_error (c_locals cE) kd = Some I32 -> nth_error (c_locals cE) kq = Some I32 ->
  nth_error (c_locals cE) kb = Some I64 ->
  minv L db M cE Gs Rs G rho n0 d s0 -> lv s0 kn (V32 (Z.of_nat n)) -> Z.of_nat n < 2 ^ 32 ->
  (forall F' j s' hp', (j < n)%nat -> map typeof (s_locals s') = c_locals cE -> grown kf d s0 hp' s' ->
     minv L db M cE Gs Rs G rho n0 hp' s' ->
     lv s' ki (V32 (Z.of_nat j)) -> lv s' kn (V32 (Z.of_nat n)) -> lv s' kd (V32 (Z.of_N d)) ->
     wp M (exec F' M) pre s' []
       (fun s'' st'' => st'' = [] /\ s_mem s'' = s_mem s' /\ s_globals s'' = s_globals s' /\
          map typeof (s_locals s'') = c_locals cE /\ frame kf (s_locals s') (s_locals s'') /\
          lv s'' ki (V32 (Z.of_nat j)) /\ lv s'' kn (V32 (Z.of_nat n)) /\ lv s'' kd (V32 (Z.of_N d)) /\
          minv L db M cE Gs ((tx, kx) :: (YU, ka) :: Rs) G (arg j :: GU :: rho) (length (c_locals c9)) hp' s'')) ->
  wp M (exec F M) (map_code th kn ki kd kq kv kb pre ch) s0 st
    (fun s' st' => map typeof (s_locals s') = c_locals cE /\ exists hp' vs, grown kf d s0 hp' s' /\
       st' = [V32 (Z.of_nat n); V32 (Z.of_N d)] ++ st /\ length vs = n /\
       (forall i v, nth_error vs i = Some v -> geval G (arg i :: GU :: rho) h = Some v) /\
       rflat (mem_bytes (s_mem s')) hp' (YV th) [V32 (Z.of_N d); V32 (Z.of_nat n)] (GL vs)).
Proof.
  intros L db M cE Gs Rs G rho n0 kf F s0 st d n th kn ki kd kq kv kb ka tx kx pre ch c9 c10 c11 arg h
    Sc Sh He10 He11 L11 Ekv Eki Ekd Ekq Ekb Ln0 Lkf Lkb Ti Td Tq Tb Hi0 Kn0 Hn32 HPre.
  pose proof (ext_length _ _ (proj1 Sh)) as L9.
  pose proof (minv_types _ _ _ _ _ _ _ _ _ _ _ Hi0) as T0.
  pose proof (minv_arena _ _ _ _ _ _ _ _ _ _ _ Hi0) as A0.
  pose proof (mod_ok_alloc _ _ _ (minv_mod _ _ _ _ _ _ _ _ _ _ _ Hi0)) as Hal.
  pose proof (scalar_msize th Sc) as Hsz.
  pose proof A0 as [g0 [_ [_ [_ [Hd32 _]]]]].
  unfold map_code.
  (* the size *)
  destruct (loc_typ _ _ kb I64 T0 Tb) as [wb [Eb Tb']]. destruct (loc_typ _ _ kq I32 T0 Tq) as [wq [Eq Tq']].
  apply (wp_map_size M _ kn kb kq n (Z.of_N (msize th)) s0 st _ _ wb wq Kn0 Hn32 ltac:(lia) Eb Tb' Eq Tq' ltac:(lia)).
  intros Hsm.
  set (s1 := setl (setl s0 kb (V64 (Z.of_nat n * Z.of_N (msize th)))) kq (V32 (Z.of_nat n * Z.of_N (msize th)))).
  assert (T1 : map typeof (s_locals s1) = c_locals cE).
  { apply (typeof_setl' _ _ _ wq); [apply lv_setl_ne; [exact Eq | lia | eapply lv_length; exact Eb] | rewrite Tq'; reflexivity |].
    apply (typeof_setl' _ _ _ wb); [exact Eb | rewrite Tb'; reflexivity | exact T0]. }
  assert (Kq1 : nth_error (s_locals s1) kq = Some (V32 (Z.of_N (N.of_nat n * msize th)))).
  { replace (Z.of_N (N.of_nat n * msize th)) with (Z.of_nat n * Z.of_N (msize th)) by lia.
    apply (lv_setl_same _ _ _ wq). apply lv_setl_ne; [exact Eq | lia | eapply lv_length; exact Eb]. }
  (* the allocation *)
  apply wp_app.
  destruct (loc_typ _ _ kd I32 T1 Td) as [wd [Ed Td']].
  apply (alloc_dyn_wp M F s1 _ kq kd (N.of_nat n * msize th) d wd _ Hal A0 ltac:(lia) Kq1 ltac:(lia) Ed Td').
  intros s2 L2 A2 Tg2 Sb2.
  assert (T2 : map typeof (s_locals s2) = c_locals cE).
  { rewrite L2. rewrite (typeof_lset _ _ (V32 (Z.of_N d)) wd Ed ltac:(rewrite Td'; reflexivity)). exact T1. }
  assert (Kd2 : lv s2 kd (V32 (Z.of_N d))) by (unfold lv; rewrite L2; apply nth_error_lset1_same; eapply lv_length; exact Ed).
  assert (Kn2 : lv s2 kn (V32 (Z.of_nat n))).
  { unfold lv. rewrite L2. rewrite nth_error_lset1_other; [| eapply lv_length; exact Ed | lia].
    apply lv_setl_ne; [apply lv_setl_ne; [exact Kn0 | lia | eapply lv_length; exact Eb] | lia |].
    eapply lv_length; apply lv_setl_ne; [exact Eq | lia | eapply lv_length; exact Eb]. }
  assert (Gr2 : grown kf d s0 (d + N.of_nat n * msize th) s2).
  { split; [| split; [exact Tg2 | split; [exact A2 | split; [| lia]]]].
    - intros i Hi. rewrite L2. rewrite nth_error_lset1_other; [| eapply lv_length; exact Ed | lia].
      unfold s1, setl. cbn [s_locals with_locals].
      rewrite !nth_error_lset1_other by (rewrite ?lset1_length; first [lia | eapply lv_length; first [exact Eq | exact Eb]]).
      reflexivity.
    - intros x Hx. rewrite Sb2 by exact Hx. reflexivity. }
  (* the counter *)
  cbn [app]. apply wp_cons. cbn [step exec_basic mkval]. change (wrap I32 0) with 0.
  destruct (loc_typ _ _ ki I32 T2 Ti) as [wi [Ei Ti']].
  apply (wp_lset' M _ ki _ s2 _ _ (V32 0) wi Ei ltac:(rewrite Ti'; reflexivity)).
  set (s3 := setl s2 ki (V32 0)).
  set (body_rest := pre ++ ch ++ set_vars kv (nflat th) ++
                    [ILocalGet kd; ILocalGet ki; IConst I32 (Z.of_N (msize th)); IBin I32 BMul; IBin I32 BAdd; ILocalSet kq] ++
                    store_at kq 0 th kv).
  match goal with |- context [ILoop None ?b0] =>
    replace b0 with ([ILocalGet ki; ILocalGet kn; IRel I32 REq; IBrIf 1] ++ body_rest ++
                     [ILocalGet ki; IConst I32 1; IBin I32 BAdd; ILocalSet ki; IBr 0])
      by (unfold body_rest; cbn; rewrite <- !app_assoc; reflexivity) end.
  change (IBlock None [ILoop None ?b0]) with (loop b0).
  apply (wp_up_loop M ki kn n body_rest
           (fun j s => exists hp' vs, length vs = j /\
              (forall i v, nth_error vs i = Some v -> geval G (arg i :: GU :: rho) h = Some v) /\
              map typeof (s_locals s) = c_locals cE /\ grown kf d s0 hp' s /\ (d + N.of_nat n * msize th <= hp')%N /\
              elems (rmem (mem_bytes (s_mem s)) hp' th) (msize th) d vs /\
              lv s kd (V32 (Z.of_N d)) /\ lv s kn (V32 (Z.of_nat n)))
           F s3 st [ILocalGet kd; ILocalGet kn] _ Hn32 ltac:(lia)).
  - (* round [j] *)
    intros F' j s' Hj [hp' [vs [Lvs [Gvs [Ts [Grs [Hle [Els [Kd' _]]]]]]]]] Ki' Kn'.
    pose proof (grown_arena _ _ _ _ _ Grs) as As.
    pose proof As as [g' [_ [Hms [_ [H32 _]]]]].
    assert (Hi' : minv L db M cE Gs Rs G rho n0 hp' s')
      by (eapply minv_after; [exact Hi0 | lia | exact Ts | eapply grown_mono; [exact Ln0 | exact Grs]]).
    unfold body_rest. apply wp_app. eapply wp_mono; [| apply (HPre F' j s' hp' Hj Ts Grs Hi' Ki' Kn' Kd')].
    intros s'' st'' [-> [Me [Ge [T'' [Fr'' [Ki'' [Kn'' [Kd'' Hib]]]]]]]].
    apply wp_app. eapply wp_mono; [| apply (proj2 Sh M F' G (arg j :: GU :: rho) s'' [] hp' cE He10 Hib)].
    intros s5 st5 [T5 [hp5 [Gr5 [v [wsb [Ev [-> Rb]]]]]]].
    pose proof (grown_arena _ _ _ _ _ Gr5) as A5.
    pose proof A5 as [g5 [_ [Hms5 [_ [H325 _]]]]].
    assert (F5 : frame (length (c_locals c9)) (s_locals s'') (s_locals s5)) by exact (proj1 Gr5).
    assert (Mo5 : mono (mem_bytes (s_mem s'')) (mem_bytes (s_mem s5)) hp' hp5) by exact (proj2 (proj2 (proj2 Gr5))).
    assert (L910 : (length (c_locals c9) <= kv)%nat) by lia.
    apply wp_app. rewrite Ekv.
    apply (wp_store_acc M _ c11 cE (c_locals c10) th [] wsb v s5 [] hp5 _ T5 He11 L11 Rb).
    rewrite <- Ekv. intros ls6 T6 O6 G6. cbv beta.
    set (s6 := with_locals s5 ls6).
    assert (T6' : map typeof (s_locals s6) = c_locals cE) by (unfold s6; cbn [s_locals with_locals]; rewrite T6; exact T5).
    assert (Lv6 : forall k w, (k < length (c_locals c9))%nat -> lv s'' k w -> lv s6 k w).
    { intros k w Hk Hw. unfold lv, s6. cbn [s_locals with_locals]. rewrite O6 by lia. eapply lv_frame; [exact F5 | exact Hk | exact Hw]. }
    pose proof (Lv6 kd _ ltac:(lia) Kd'') as Kd6. pose proof (Lv6 ki _ ltac:(lia) Ki'') as Ki6. pose proof (Lv6 kn _ ltac:(lia) Kn'') as Kn6.
    destruct (loc_typ _ _ kq I32 T6' Tq) as [wq6 [Eq6 Tq6]].
    assert (Hjn : (N.of_nat j * msize th + msize th <= N.of_nat n * msize th)%N) by nia.
    apply (wp_elem_addr M _ kd ki kq (Z.of_N d) (Z.of_nat j) (Z.of_N (msize th)) wq6 _ s6 [] _ Kd6 Ki6 Eq6 Tq6 ltac:(nia)).
    set (q := Z.of_N d + Z.of_nat j * Z.of_N (msize th)).
    set (s7 := setl s6 kq (V32 q)).
    assert (Eq7 : nth_error (s_locals s7) kq = Some (V32 (Z.of_N (Z.to_N q)))).
    { rewrite Z2N.id by (unfold q; lia). exact (lv_setl_same _ _ _ _ Eq6). }
    assert (Ws7 : lslice (s_locals s7) kv (nflat th) = lslice ls6 kv (nflat th)).
    { apply lslice_ext. intros i Hi. unfold s7, s6, setl. cbn [s_locals with_locals].
      rewrite nth_error_lset1_other; [reflexivity | exact (lv_length _ _ _ Eq6) | lia]. }
    apply (store_at_cont M _ kq 0 th kv s7 [] _ v hp5 (Z.to_N q) hp5 _ Eq7 eq_refl).
    { rewrite Ws7. exact G6. }
    { destruct Mo5 as [_ Hm5]. unfold q. nia. }
    { exact Hms5. }
    { exact H325. }
    intros m' Pg Out Rd. cbv beta.
    assert (Ki7 : lv (with_mem s7 m') ki (V32 (Z.of_nat j))).
    { unfold lv. cbn [s_locals with_mem]. apply lv_setl_ne; [exact Ki6 | lia | eapply lv_length; exact Eq6]. }
    assert (Kn7 : lv (with_mem s7 m') kn (V32 (Z.of_nat n))).
    { unfold lv. cbn [s_locals with_mem]. apply lv_setl_ne; [exact Kn6 | lia | eapply lv_length; exact Eq6]. }
    assert (Kd7 : lv (with_mem s7 m') kd (V32 (Z.of_N d))).
    { unfold lv. cbn [s_locals with_mem]. apply lv_setl_ne; [exact Kd6 | lia | eapply lv_length; exact Eq6]. }
    split; [exact Ki7 |]. split; [exact Kn7 |].
    exists hp5, (vs ++ [v]).
    split; [rewrite length_app; cbn; lia |].
    split.
    { intros i x Hx. destruct (Nat.lt_ge_cases i (length vs)) as [Li | Li].
      - rewrite nth_error_app1 in Hx by exact Li. exact (Gvs i x Hx).
      - rewrite nth_error_app2 in Hx by exact Li. destruct (i - length vs)%nat as [|k] eqn:Ek; cbn in Hx; [| destruct k; discriminate].
        injection Hx as <-. replace i with j by lia. exact Ev. }
    split.
    { apply (typeof_setl' _ ki (V32 (Z.of_nat (S j))) (V32 (Z.of_nat j)) _ Ki7 eq_refl).
      exact (typeof_setl' s6 kq (V32 q) wq6 _ Eq6 ltac:(rewrite Tq6; reflexivity) T6'). }
    split.
    { assert (gr1 : grown kf d s0 hp' s'').
      { eapply (grown_trans kf kf); [lia | exact Grs |].
        split; [exact Fr'' |]. split; [rewrite Ge; reflexivity |].
        split; [rewrite Ge, Me; exact As | rewrite Me; apply mono_refl]. }
      assert (gr2 : grown kf d s0 hp5 s5) by (eapply (grown_trans kf (length (c_locals c9))); [lia | exact gr1 | exact Gr5]).
      assert (gr3 : grown kf d s0 hp5 s6) by (apply grown_then_locals; [exact gr2 | intros i0 Hi00; apply O6; lia]).
      assert (gr4 : grown kf d s0 hp5 s7) by (eapply grown_then_setl; [exact gr3 | lia | exact Eq6]).
      assert (gr5 : grown kf d s0 hp5 (with_mem s7 m')).
      { apply grown_mem; [exact gr4 | exact Pg |]. intros x Hx. apply Out. left. unfold q. lia. }
      eapply grown_then_setl; [exact gr5 | lia | exact Ki7]. }
    split; [eapply N.le_trans; [exact Hle | destruct Mo5; lia] |].
    split.
    { cbn [s_mem with_locals with_mem setl]. apply elems_app1.
      - apply (elems_scalar_ext th (mem_bytes (s_mem s5))); [exact Sc | |].
        + eapply elems_mono_s; [| exact Els]. rewrite <- Me. exact Mo5.
        + intros x Hx. apply Out. left. rewrite Lvs in Hx. unfold q. lia.
      - rewrite Lvs. apply (rmem_bytes th (mem_bytes (s_mem s7)) (mem_bytes m') 0 hp5 _ (lslice (s_locals s7) kv (nflat th)) v).
        + rewrite Ws7. exact (rflat_scalar _ _ _ _ _ _ _ Sc G6).
        + intros x Hx. lia.
        + lia.
        + exact H325.
        + destruct Mo5 as [_ Hm5]. unfold q in *. nia.
        + replace (d + N.of_nat j * msize th)%N with (Z.to_N q + 0)%N by (unfold q; lia). exact Rd. }
    split; apply lv_setl_ne; first [exact Kd7 | exact Kn7 | lia | eapply lv_length; exact Ki7].
  - (* before the first round *)
    exists (d + N.of_nat n * msize th)%N, []. split; [reflexivity |]. split; [intros i v Hv; destruct i; discriminate |].
    split; [apply (typeof_setl' _ _ _ wi); [exact Ei | rewrite Ti'; reflexivity | exact T2] |].
    split; [eapply grown_then_setl; [exact Gr2 | lia | exact Ei] |].
    split; [lia |]. split; [exact I |].
    split; [apply lv_setl_ne; [exact Kd2 | lia | eapply lv_length; exact Ei] |].
    apply lv_setl_ne; [exact Kn2 | lia | eapply lv_length; exact Ei].
  - exact (lv_setl_same _ _ _ _ Ei).
  - apply lv_setl_ne; [exact Kn2 | lia | eapply lv_length; exact Ei].
  - (* after the last round *)
    intros sf [hpf [vs [Lvs [Gvs [Tf [Grf [Hlef [Elsf [Kdf Knf]]]]]]]]].
    pose proof (grown_arena _ _ _ _ _ Grf) as [gf [_ [_ [_ [H32f _]]]]].
    apply wp_lget with (w := V32 (Z.of_N d)); [exact Kdf |].
    apply wp_lget with (w := V32 (Z.of_nat n)); [exact Knf |].
    apply wp_nil. split; [exact Tf |]. exists hpf, vs. split; [exact Grf |]. split; [reflexivity |].
    split; [exact Lvs |]. split; [exact Gvs |].
    cbn [rflat]. rewrite N2Z.id. split; [lia |]. split; [lia |].
    split; [split; [rewrite Lvs; reflexivity | lia] |]. split; [unfold inb; rewrite Lvs; lia | exact Elsf].
Qed.

Print Assumptions map_loop.

(** ** GIR's map shapes, element by element *)

Lemma foldr_go_map : forall G rho h xs vs, uses 1 h = false -> length vs = length xs ->
  (forall i v, nth_error vs i = Some v -> geval G (nth i xs GU :: GU :: rho) h = Some v) ->
  foldr_go G rho (XCons h (XVar 1)) (GL []) xs = Some (GL vs).
Proof.
  intros G rho h xs. induction xs as [|x xs IH]; intros vs U Lv Hv.
  - destruct vs; [reflexivity | discriminate].
  - destruct vs as [|v vs]; [discriminate |]. cbn [foldr_go].
    rewrite (IH vs U ltac:(cbn in Lv; lia) (fun i w Hw => Hv (S i) w Hw)).
    cbn [geval nth_error]. rewrite (geval_unused1 G x (GL vs) GU rho h U). pose proof (Hv 0%nat v eq_refl) as H0. cbn [nth] in H0. rewrite H0. reflexivity.
Qed.

Lemma range_go_map : forall G rho h lo hi vs, uses 1 h = false -> length vs = Z.to_nat (hi - lo) ->
  (forall i v, nth_error vs i = Some v -> geval G (GI (lo + Z.of_nat i) :: GU :: rho) h = Some v) ->
  forall k, (k <= Z.to_nat (hi - lo))%nat ->
  range_go G rho (XCons h (XVar 1)) hi (GL []) k = Some (GL (skipn (Z.to_nat (hi - lo) - k) vs)).
Proof.
  intros G rho h lo hi vs U Lv Hv k. induction k as [|k IH]; intros Hk.
  - rewrite Nat.sub_0_r, <- Lv, skipn_all. reflexivity.
  - cbn [range_go]. rewrite IH by lia.
    set (i := (Z.to_nat (hi - lo) - S k)%nat).
    destruct (nth_error vs i) as [x|] eqn:Ex; [| apply nth_error_None in Ex; unfold i in Ex; lia].
    cbn [geval nth_error]. rewrite (geval_unused1 G _ _ GU rho h U).
    replace (hi - Z.of_nat (S k)) with (lo + Z.of_nat i) by (unfold i; lia).
    rewrite (Hv i x Ex). rewrite (skipn_nth_error vs i x Ex).
    replace (S i) with (Z.to_nat (hi - lo) - k)%nat by (unfold i; lia). reflexivity.
Qed.

(** ** [XRange]'s map: the count *)

(** [hi] (on the stack) into [kk]; [kb] (i64) and [kn] (i32) get the
    number of indices [max 0 (hi - lo)]; a trap from [2^31] on. *)
Lemma wp_range_count : forall M run klo kk kb kn lo hi s st rest P wk wb wn,
  in_range lo = true -> in_range hi = true -> lv s klo (V64 (wrap I64 lo)) ->
  lv s kk wk -> typeof wk = I64 -> lv s kb wb -> typeof wb = I64 -> lv s kn wn -> typeof wn = I32 ->
  klo <> kk -> klo <> kb -> kk <> kb -> kk <> kn -> kb <> kn ->
  (Z.of_nat (Z.to_nat (hi - lo)) < 2 ^ 31 ->
   wp M run rest (setl (setl (setl s kk (V64 (wrap I64 hi))) kb (V64 (Z.of_nat (Z.to_nat (hi - lo)))))
                       kn (V32 (Z.of_nat (Z.to_nat (hi - lo))))) st P) ->
  wp M run ([ILocalSet kk; ILocalGet kk; ILocalGet klo; IBin I64 BSub; IConst I64 0;
             ILocalGet kk; ILocalGet klo; IRel I64 RGtS; ISelect; ILocalTee kb;
             IConst I64 (2 ^ 31); IRel I64 RGeU; IIf None [IUnreachable] [];
             ILocalGet kb; IWrap; ILocalSet kn] ++ rest) s (V64 (wrap I64 hi) :: st) P.
Proof.
  intros M run klo kk kb kn lo hi s st rest P wk wb wn Hlo Hhi Klo Hk Tk Hb Tb Hn Tn D1 D2 D3 D4 D5 H.
  pose proof (in_range_bounds lo Hlo) as Blo. pose proof (in_range_bounds hi Hhi) as Bhi.
  set (X := Z.of_nat (Z.to_nat (hi - lo))).
  assert (BX : 0 <= X < 2 ^ 63) by (unfold X; lia).
  cbn [app].
  apply (wp_lset' M run kk _ s st P (V64 (wrap I64 hi)) wk Hk ltac:(rewrite Tk; reflexivity)).
  set (s1 := setl s kk (V64 (wrap I64 hi))).
  assert (Kk1 : lv s1 kk (V64 (wrap I64 hi))) by exact (lv_setl_same _ _ _ _ Hk).
  assert (Klo1 : lv s1 klo (V64 (wrap I64 lo))) by (apply lv_setl_ne; [exact Klo | exact D1 | eapply lv_length; exact Hk]).
  apply wp_lget with (w := V64 (wrap I64 hi)); [exact Kk1 |].
  apply wp_lget with (w := V64 (wrap I64 lo)); [exact Klo1 |].
  apply wp_cons. cbn [step exec_basic as_t eval_bin mkval]. rewrite !wrap_wrap, wrap_sub_l, wrap_sub_r.
  apply wp_cons. cbn [step exec_basic mkval].
  apply wp_lget with (w := V64 (wrap I64 hi)); [exact Kk1 |].
  apply wp_lget with (w := V64 (wrap I64 lo)); [exact Klo1 |].
  apply wp_cons. cbn [step exec_basic as_t eval_rel bool_val]. rewrite !wrap_wrap, !wrap_signed64 by assumption.
  apply wp_cons. cbn [step exec_basic typeof vt_eqb bool_val].
  match goal with |- context [if ?c then V64 ?a else V64 ?b] =>
    replace (if c then V64 a else V64 b) with (V64 X) end.
  2: { unfold X. destruct (Z.ltb_spec lo hi).
       - change (wrap I32 1 =? 0) with false. cbv beta iota. f_equal. rewrite wrap_small by (rewrite modulus64; lia). lia.
       - change (wrap I32 0 =? 0) with true. cbv beta iota. f_equal. replace (Z.to_nat (hi - lo)) with 0%nat by lia. reflexivity. }
  apply wp_cons. cbn [step exec_basic]. assert (Hb1 : lv s1 kb wb) by exact (lv_setl_ne s kk (V64 (wrap I64 hi)) kb wb Hb (not_eq_sym D3) (lv_length _ _ _ Hk)).
  rewrite (set_val_lset (s_locals s1) kb (V64 X) wb Hb1 ltac:(rewrite Tb; reflexivity)).
  fold (setl s1 kb (V64 X)).
  apply wp_cons. cbn [step exec_basic mkval].
  apply wp_cons. cbn [step exec_basic as_t eval_rel bool_val].
  rewrite (wrap_small I64 X) by (rewrite modulus64; lia).
  change (wrap I64 (wrap I64 (2 ^ 31))) with (2 ^ 31).
  apply wp_if. destruct (Z.leb_spec (2 ^ 31) X) as [Hg | Hg].
  - rewrite if_wrap1. apply wp_trap.
  - rewrite if_wrap0. apply wp_nil. split; [reflexivity |].
    apply wp_lget with (w := V64 X); [eapply lv_setl_same; apply lv_setl_ne; [exact Hb | exact (not_eq_sym D3) | eapply lv_length; exact Hk] |].
    apply wp_cons. cbn [step exec_basic].
    rewrite (wrap_small I32 X) by (rewrite modulus32; lia).
    apply (wp_lset' M run kn rest _ st P (V32 X) wn); [| rewrite Tn; reflexivity |].
    + apply lv_setl_ne; [apply lv_setl_ne; [exact Hn | exact (not_eq_sym D4) | eapply lv_length; exact Hk] | exact (not_eq_sym D5) |].
      eapply lv_length. apply lv_setl_ne; [exact Hb | exact (not_eq_sym D3) | eapply lv_length; exact Hk].
    + apply H. exact Hg.
Qed.

(** ** [XRange]'s map, from its pieces *)

Lemma ext_nth : forall c cE k t, ext c cE -> nth_error (c_locals c) k = Some t -> nth_error (c_locals cE) k = Some t.
Proof.
  intros c cE k t [[a Ea] _] H. rewrite Ea, nth_error_app1; [exact H | apply nth_error_Some; congruence].
Qed.

Lemma gloc_YU : forall m lim ls k, gloc m lim ls YU k GU.
Proof. intros. unfold gloc, nflat, lslice. cbn. exact I. Qed.

Lemma range_map_gen : forall L db Gs Rs lo hi h c c1 c2 c10 c11 c12 tlo thi th clo chi ch klo kk kn ki kd kq kb ka kv,
  klo = length (c_locals c2) -> kk = S klo -> kn = S kk -> ki = S kn -> kd = S ki -> kq = S kd -> kb = S kq ->
  ka = S kb -> kv = length (c_locals c11) ->
  sim L db Gs Rs lo c tlo clo c1 -> sim L db Gs Rs hi c1 thi chi c2 ->
  forallb (wbelow (length (c_locals c2))) chi = true ->
  ext c2 c10 -> c_locals c10 = c_locals c2 ++ [I64; I64; I32; I32; I32; I32; I64] ->
  sim L db Gs ((YI, kk) :: (YU, ka) :: Rs) h c10 th ch c11 ->
  ext c11 c12 -> c_locals c12 = c_locals c11 ++ flat th ++ [] ->
  sub tlo YI = true -> sub thi YI = true -> uses 1 h = false -> is_scalar th = true ->
  sim L db Gs Rs (XRange lo hi XNil (XCons h (XVar 1))) c (YV th)
    (clo ++ [ILocalSet klo] ++ chi ++ [ILocalSet kk;
       ILocalGet kk; ILocalGet klo; IBin I64 BSub; IConst I64 0;
       ILocalGet kk; ILocalGet klo; IRel I64 RGtS; ISelect; ILocalTee kb;
       IConst I64 (2 ^ 31); IRel I64 RGeU; IIf None [IUnreachable] [];
       ILocalGet kb; IWrap; ILocalSet kn] ++
     map_code th kn ki kd kq kv kb [ILocalGet klo; ILocalGet ki; IExtendU; IBin I64 BAdd; ILocalSet kk] ch) c12.
Proof.
  intros L db Gs Rs lo hi h c c1 c2 c10 c11 c12 tlo thi th clo chi ch klo kk kn ki kd kq kb ka kv
    Eklo Ekk Ekn Eki Ekd Ekq Ekb Eka Ekv Slo Shi Wchi X10 L10 Sh X12 L12 Su1 Su2 U Sc.
  pose proof (proj1 Slo) as X1. pose proof (proj1 Shi) as X2. pose proof (proj1 Sh) as X11.
  split; [eapply ext_trans; [exact X1 | eapply ext_trans; [exact X2 | eapply ext_trans; [exact X10 | eapply ext_trans; [exact X11 | exact X12]]]] |].
  intros M F G rho s st hp cE He Hi.
  assert (He11 : ext c11 cE) by (eapply ext_trans; [exact X12 | exact He]).
  assert (He10 : ext c10 cE) by (eapply ext_trans; [exact X11 | exact He11]).
  assert (He2 : ext c2 cE) by (eapply ext_trans; [exact X10 | exact He10]).
  assert (He1 : ext c1 cE) by (eapply ext_trans; [exact X2 | exact He2]).
  assert (L01 : (length (c_locals c) <= length (c_locals c1))%nat) by (apply ext_length, X1).
  assert (L12' : (length (c_locals c1) <= length (c_locals c2))%nat) by (apply ext_length, X2).
  assert (L10' : length (c_locals c10) = (ka + 0)%nat) by (rewrite L10, length_app; cbn; lia).
  set (n0 := length (c_locals c)) in *.
  assert (TyE : forall k ty, (klo <= k)%nat -> nth_error [I64; I64; I32; I32; I32; I32; I64] (k - klo) = Some ty ->
                  nth_error (c_locals cE) k = Some ty).
  { intros k ty Hk E. apply (ext_nth c10 cE k ty He10). rewrite L10, nth_error_app2 by lia. rewrite <- Eklo. exact E. }
  assert (Ty : forall k ty, (klo <= k)%nat -> nth_error [I64; I64; I32; I32; I32; I32; I64] (k - klo) = Some ty ->
                 forall ls, map typeof ls = c_locals cE -> exists w, nth_error ls k = Some w /\ typeof w = ty).
  { intros k ty Hk E ls T. apply (loc_typ ls cE k ty T). apply TyE; assumption. }
  (* lo *)
  apply wp_app. apply (sim_run0 _ _ _ _ _ _ _ _ _ M F G rho s st hp cE _ Slo He1 Hi).
  intros s1 hp1 vlo wslo T1 Gr1 Elo R1.
  apply (rflat_sub _ _ _ _ _ _ Su1) in R1. destruct (rflat_YI _ _ _ _ R1) as [lo' [-> [-> Rlo]]]. cbn [rev app].
  destruct (Ty klo I64 ltac:(lia) ltac:(rewrite Nat.sub_diag; reflexivity) _ T1) as [w1 [Ew1 Tw1]].
  apply (wp_lset' M _ klo _ s1 _ _ (V64 (wrap I64 lo')) w1 Ew1 ltac:(rewrite Tw1; reflexivity)).
  set (s1a := setl s1 klo (V64 (wrap I64 lo'))).
  assert (T1a : map typeof (s_locals s1a) = c_locals cE)
    by (apply (typeof_setl' _ _ _ w1); [exact Ew1 | rewrite Tw1; reflexivity | exact T1]).
  assert (Gr1a : grown n0 hp s hp1 s1a) by (eapply grown_then_setl; [exact Gr1 | lia | exact Ew1]).
  assert (Klo1 : lv s1a klo (V64 (wrap I64 lo'))) by exact (lv_setl_same _ _ _ _ Ew1).
  pose proof (minv_after _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hi L01 T1a Gr1a) as Hi1.
  (* hi *)
  apply wp_app. apply (sim_run _ _ _ _ _ _ _ _ _ M F G rho _ st hp1 cE _ Shi He2 Hi1 Wchi).
  intros s2 hp2 vhi wshi T2 Gr2 Ab2 Ehi R2.
  apply (rflat_sub _ _ _ _ _ _ Su2) in R2. destruct (rflat_YI _ _ _ _ R2) as [hi' [-> [-> Rhi]]]. cbn [rev app].
  assert (Klo2 : lv s2 klo (V64 (wrap I64 lo'))) by (eapply above_lv; [exact Ab2 | lia | exact Klo1]).
  assert (Gr2' : grown n0 hp s hp2 s2) by (apply (grown_trans n0 (length (c_locals c1)) _ _ _ _ _ _ ltac:(lia) Gr1a Gr2)).
  (* the count *)
  destruct (Ty kk I64 ltac:(lia) ltac:(replace (kk - klo)%nat with 1%nat by lia; reflexivity) _ T2) as [wk [Ek Tk]].
  destruct (Ty kb I64 ltac:(lia) ltac:(replace (kb - klo)%nat with 6%nat by lia; reflexivity) _ T2) as [wb [Eb Tb]].
  destruct (Ty kn I32 ltac:(lia) ltac:(replace (kn - klo)%nat with 2%nat by lia; reflexivity) _ T2) as [wn [En Tn]].
  apply (wp_range_count M _ klo kk kb kn lo' hi' s2 st _ _ wk wb wn Rlo Rhi Klo2 Ek Tk Eb Tb En Tn
           ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
  intros Hc31. set (N := Z.to_nat (hi' - lo')) in *.
  set (s3 := setl (setl (setl s2 kk (V64 (wrap I64 hi'))) kb (V64 (Z.of_nat N))) kn (V32 (Z.of_nat N))).
  assert (Ek' : lv (setl s2 kk (V64 (wrap I64 hi'))) kb wb) by (apply lv_setl_ne; [exact Eb | lia | eapply lv_length; exact Ek]).
  assert (En' : lv (setl (setl s2 kk (V64 (wrap I64 hi'))) kb (V64 (Z.of_nat N))) kn wn).
  { apply lv_setl_ne; [apply lv_setl_ne; [exact En | lia | eapply lv_length; exact Ek] | lia | eapply lv_length; exact Ek']. }
  assert (T3 : map typeof (s_locals s3) = c_locals cE).
  { apply (typeof_setl' _ _ _ wn); [exact En' | rewrite Tn; reflexivity |].
    apply (typeof_setl' _ _ _ wb); [exact Ek' | rewrite Tb; reflexivity |].
    apply (typeof_setl' _ _ _ wk); [exact Ek | rewrite Tk; reflexivity | exact T2]. }
  assert (Gr3 : grown n0 hp s hp2 s3).
  { eapply grown_then_setl; [eapply grown_then_setl; [eapply grown_then_setl; [exact Gr2' | lia | exact Ek] | lia | exact Ek'] | lia | exact En']. }
  assert (Kn3 : lv s3 kn (V32 (Z.of_nat N))) by exact (lv_setl_same _ _ _ _ En').
  assert (Klo3 : lv s3 klo (V64 (wrap I64 lo'))).
  { apply lv_setl_ne; [| lia | eapply lv_length; exact En'].
    apply lv_setl_ne; [| lia | eapply lv_length; exact Ek'].
    apply lv_setl_ne; [exact Klo2 | lia | eapply lv_length; exact Ek]. }
  pose proof (minv_after _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hi (le_n n0) T3 Gr3) as Hi3.
  pose proof (in_range_bounds lo' Rlo) as Blo. pose proof (in_range_bounds hi' Rhi) as Bhi.
  (* the map *)
  eapply wp_mono; [| apply (map_loop L db M cE Gs Rs G rho n0 kk F s3 st hp2 N th kn ki kd kq kv kb ka YI kk _ ch c10 c11 c12
                             (fun i => GI (lo' + Z.of_nat i)) h Sc Sh He11 He
                             L12 Ekv Eki Ekd Ekq Ekb ltac:(lia) ltac:(lia) ltac:(lia)
                             ltac:(apply TyE; [lia | replace (ki - klo)%nat with 3%nat by lia; reflexivity])
                             ltac:(apply TyE; [lia | replace (kd - klo)%nat with 4%nat by lia; reflexivity])
                             ltac:(apply TyE; [lia | replace (kq - klo)%nat with 5%nat by lia; reflexivity])
                             ltac:(apply TyE; [lia | replace (kb - klo)%nat with 6%nat by lia; reflexivity])
                             Hi3 Kn3 ltac:(lia))].
  2: { (* the element's index into [kk] *)
    intros F' j s' hp' Hj T' Gr' Hi' Ki' Kn' Kd'.
    assert (Klo' : lv s' klo (V64 (wrap I64 lo'))) by (eapply lv_frame; [exact (proj1 Gr') | lia | exact Klo3]).
    apply wp_lget with (w := V64 (wrap I64 lo')); [exact Klo' |].
    apply wp_lget with (w := V32 (Z.of_nat j)); [exact Ki' |].
    apply wp_cons. cbn [step exec_basic]. rewrite (wrap_small I32 (Z.of_nat j)) by (rewrite modulus32; lia).
    apply wp_cons. cbn [step exec_basic as_t eval_bin mkval]. rewrite !wrap_wrap, wrap_add_l, wrap_add_r.
    destruct (Ty kk I64 ltac:(lia) ltac:(replace (kk - klo)%nat with 1%nat by lia; reflexivity) _ T') as [wk' [Ek'' Tk']].
    apply (wp_lset' M _ kk [] s' [] _ (V64 (wrap I64 (lo' + Z.of_nat j))) wk' Ek'' ltac:(rewrite Tk'; reflexivity)).
    apply wp_nil.
    split; [reflexivity |]. split; [reflexivity |]. split; [reflexivity |].
    split; [apply (typeof_setl' _ _ _ wk'); [exact Ek'' | rewrite Tk'; reflexivity | exact T'] |].
    split; [eapply frame_setl; [apply le_n | exact Ek''] |].
    split; [apply lv_setl_ne; [exact Ki' | lia | eapply lv_length; exact Ek''] |].
    split; [apply lv_setl_ne; [exact Kn' | lia | eapply lv_length; exact Ek''] |].
    split; [apply lv_setl_ne; [exact Kd' | lia | eapply lv_length; exact Ek''] |].
    assert (Hr : in_range (lo' + Z.of_nat j) = true) by (apply in_range_iff; lia).
    pose proof (minv_setl _ _ _ _ _ _ _ _ n0 hp' s' kk (V64 (wrap I64 (lo' + Z.of_nat j))) wk' Hi' ltac:(lia) Ek''
                  ltac:(rewrite Tk'; reflexivity)) as Hs.
    apply (minv_cons _ _ _ _ _ _ _ _ (length (c_locals c10)) (length (c_locals c10))); [| apply gloc_YI; [exact Hr | exact (lv_setl_same _ _ _ _ Ek'')] | first [lia | unfold nflat; cbn [flat length]; lia] | lia].
    apply (minv_cons _ _ _ _ _ _ _ _ n0 (length (c_locals c10))); [exact Hs | apply gloc_YU | first [lia | unfold nflat; cbn [flat length]; lia] | lia]. }
  intros sf stf [Tf [hpf [vs [Grf [-> [Lvs [Gvs Rf]]]]]]].
  split; [exact Tf |]. exists hpf.
  split; [eapply (grown_trans n0 kk); [lia | exact Gr3 | exact Grf] |].
  exists (GL vs), [V32 (Z.of_N hp2); V32 (Z.of_nat N)]. split; [| split; [reflexivity | exact Rf]].
  rewrite geval_range, Elo, Ehi. cbn [geval].
  unfold N in *. rewrite (range_go_map G rho h lo' hi' vs U Lvs Gvs _ (le_n _)), Nat.sub_diag. reflexivity.
Qed.

Print Assumptions range_map_gen.

(** ** [XFoldR]'s map over an input array, from its pieces *)

Lemma foldv_map_gen : forall L db Gs Rs el h c c1 c9 c10 c11 te th cl ch kp kn ki kd kq kb ke ka kv,
  kp = length (c_locals c1) -> kn = S kp -> ki = S kn -> kd = S ki -> kq = S kd -> kb = S kq -> ke = S kb ->
  ka = (ke + nflat te)%nat -> kv = length (c_locals c10) ->
  sim L db Gs Rs el c (YV te) cl c1 ->
  ext c1 c9 -> c_locals c9 = (c_locals c1 ++ [I32; I32; I32; I32; I32; I64]) ++ flat te ++ [] ->
  sim L db Gs ((te, ke) :: (YU, ka) :: Rs) h c9 th ch c10 ->
  ext c10 c11 -> c_locals c11 = c_locals c10 ++ flat th ++ [] ->
  uses 1 h = false -> is_scalar th = true ->
  sim L db Gs Rs (XFoldR el XNil (XCons h (XVar 1))) c (YV th)
    (cl ++ [ILocalSet kn; ILocalSet kp] ++
     map_code th kn ki kd kq kv kb
       ([ILocalGet kp; ILocalGet ki; IConst I32 (Z.of_N (msize te)); IBin I32 BMul; IBin I32 BAdd;
         ILocalSet kq] ++ load_at kq 0 te ++ set_vars ke (nflat te)) ch) c11.
Proof.
  intros L db Gs Rs el h c c1 c9 c10 c11 te th cl ch kp kn ki kd kq kb ke ka kv
    Ekp Ekn Eki Ekd Ekq Ekb Eke Eka Ekv Sl X9 L9 Sh X11 L11 U Sc.
  pose proof (proj1 Sl) as X1. pose proof (proj1 Sh) as X10.
  split; [eapply ext_trans; [exact X1 | eapply ext_trans; [exact X9 | eapply ext_trans; [exact X10 | exact X11]]] |].
  intros M F G rho s st hp cE He Hi.
  assert (He10 : ext c10 cE) by (eapply ext_trans; [exact X11 | exact He]).
  assert (He9 : ext c9 cE) by (eapply ext_trans; [exact X10 | exact He10]).
  assert (He1 : ext c1 cE) by (eapply ext_trans; [exact X9 | exact He9]).
  assert (L01 : (length (c_locals c) <= length (c_locals c1))%nat) by (apply ext_length, X1).
  assert (L9' : length (c_locals c9) = ka) by (rewrite L9, !length_app, Eka; unfold nflat; cbn; lia).
  set (n0 := length (c_locals c)) in *.
  assert (TyE : forall k ty, (kp <= k)%nat -> nth_error [I32; I32; I32; I32; I32; I64] (k - kp) = Some ty ->
                  nth_error (c_locals cE) k = Some ty).
  { intros k ty Hk E. apply (ext_nth c9 cE k ty He9). rewrite L9, <- app_assoc, nth_error_app2 by lia. rewrite <- Ekp.
    rewrite nth_error_app1; [exact E |]. apply nth_error_Some. congruence. }
  (* the array *)
  apply wp_app. apply (sim_run0 _ _ _ _ _ _ _ _ _ M F G rho s st hp cE _ Sl He1 Hi).
  intros s1 hp1 vl wsl T1 Gr1 El R1.
  destruct (rflat_vec _ _ _ _ _ R1) as [p [cnt [xs [-> [-> [Hp [Hc32 Har]]]]]]].
  pose proof Har as [[Ecnt _] _]. subst cnt. cbn [rev app].
  destruct (loc_typ _ _ kn I32 T1 (TyE kn I32 ltac:(lia) ltac:(replace (kn - kp)%nat with 1%nat by lia; reflexivity))) as [w1 [Ew1 Tw1]].
  apply (wp_lset' M _ kn _ s1 _ _ (V32 (Z.of_nat (length xs))) w1 Ew1 ltac:(rewrite Tw1; reflexivity)).
  set (s1a := setl s1 kn (V32 (Z.of_nat (length xs)))).
  assert (T1a : map typeof (s_locals s1a) = c_locals cE)
    by (apply (typeof_setl' _ _ _ w1); [exact Ew1 | rewrite Tw1; reflexivity | exact T1]).
  destruct (loc_typ _ _ kp I32 T1a (TyE kp I32 ltac:(lia) ltac:(rewrite Nat.sub_diag; reflexivity))) as [w1' [Ew1' Tw1']].
  apply (wp_lset' M _ kp _ s1a _ _ (V32 p) w1' Ew1' ltac:(rewrite Tw1'; reflexivity)).
  set (s1b := setl s1a kp (V32 p)).
  assert (T1b : map typeof (s_locals s1b) = c_locals cE)
    by (apply (typeof_setl' _ _ _ w1'); [exact Ew1' | rewrite Tw1'; reflexivity | exact T1a]).
  assert (Gr1b : grown n0 hp s hp1 s1b).
  { eapply grown_then_setl; [eapply grown_then_setl; [exact Gr1 | lia | exact Ew1] | lia | exact Ew1']. }
  assert (Kn1 : lv s1b kn (V32 (Z.of_nat (length xs)))).
  { apply lv_setl_ne; [eapply lv_setl_same; exact Ew1 | lia | eapply lv_length; exact Ew1']. }
  assert (Kp1 : lv s1b kp (V32 p)) by (eapply lv_setl_same; exact Ew1').
  pose proof (minv_after _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hi (le_n n0) T1b Gr1b) as Hi1.
  assert (Rxs1 : rflat (mem_bytes (s_mem s1b)) hp1 (YV te) [V32 p; V32 (Z.of_nat (length xs))] (GL xs))
    by (cbn [rflat]; auto).
  (* the map *)
  eapply wp_mono; [| apply (map_loop L db M cE Gs Rs G rho n0 kn F s1b st hp1 (length xs) th kn ki kd kq kv kb ka te ke _ ch c9 c10 c11
                             (fun i => nth i xs GU) h Sc Sh He10 He L11 Ekv Eki Ekd Ekq Ekb ltac:(lia) ltac:(lia) ltac:(lia)
                             (TyE ki I32 ltac:(lia) ltac:(replace (ki - kp)%nat with 2%nat by lia; reflexivity))
                             (TyE kd I32 ltac:(lia) ltac:(replace (kd - kp)%nat with 3%nat by lia; reflexivity))
                             (TyE kq I32 ltac:(lia) ltac:(replace (kq - kp)%nat with 4%nat by lia; reflexivity))
                             (TyE kb I64 ltac:(lia) ltac:(replace (kb - kp)%nat with 5%nat by lia; reflexivity))
                             Hi1 Kn1 ltac:(lia))].
  2: { (* element [j] into [ke] *)
    intros F' j s' hp' Hj T' Gr' Hi' Ki' Kn' Kd'.
    assert (Kp' : lv s' kp (V32 p)) by (eapply lv_frame; [exact (proj1 Gr') | lia | exact Kp1]).
    destruct (grown_arena _ _ _ _ _ Gr') as [g' [_ [Hle [_ [H32 _]]]]].
    assert (Rxs' : rflat (mem_bytes (s_mem s')) hp' (YV te) [V32 p; V32 (Z.of_nat (length xs))] (GL xs))
      by (eapply rflat_mono; [exact (proj2 (proj2 (proj2 Gr'))) | exact Rxs1]).
    destruct Rxs' as [_ [_ [_ [Hin' Hel']]]]. unfold inb in Hin'.
    destruct (nth_error xs j) as [x|] eqn:Hx; [| apply nth_error_None in Hx; lia].
    assert (Hkx : (N.of_nat j * msize te + msize te <= msize te * N.of_nat (length xs))%N) by nia.
    destruct (loc_typ _ _ kq I32 T' (TyE kq I32 ltac:(lia) ltac:(replace (kq - kp)%nat with 4%nat by lia; reflexivity))) as [wq [Eq Tq]].
    apply (wp_elem_addr M _ kp ki kq p (Z.of_nat j) (Z.of_N (msize te)) wq _ s' [] _ Kp' Ki' Eq Tq ltac:(lia)).
    set (q := p + Z.of_nat j * Z.of_N (msize te)).
    set (s4 := setl s' kq (V32 q)).
    assert (Kq4 : lv s4 kq (V32 q)) by (eapply lv_setl_same; exact Eq).
    assert (Hrx : rmem (mem_bytes (s_mem s4)) hp' te (Z.to_N q + 0) x).
    { replace (Z.to_N q + 0)%N with (Z.to_N p + N.of_nat j * msize te)%N by (unfold q; lia).
      exact (elems_nth _ _ _ _ _ _ Hel' Hx). }
    apply (wp_load_at M _ kq q 0 te x s4 [] _ _ hp' Kq4 ltac:(unfold q; lia) ltac:(unfold q; lia) Hle Hrx).
    intros wsx Rx.
    assert (T4 : map typeof (s_locals s4) = c_locals cE) by (apply (typeof_setl' _ _ _ wq); [exact Eq | rewrite Tq; reflexivity | exact T']).
    assert (Eke' : ke = length (c_locals c1 ++ [I32; I32; I32; I32; I32; I64])) by (rewrite length_app; cbn; lia).
    rewrite Eke'.
    apply (wp_store_acc M _ c9 cE _ te [] wsx x s4 [] hp' _ T4 He9 L9 Rx).
    rewrite <- Eke'. intros ls5 T5 O5 G5.
    set (s5 := with_locals s4 ls5).
    assert (Fr5 : frame kn (s_locals s') (s_locals s5)).
    { intros i Hi0. unfold s5. cbn [s_locals with_locals]. rewrite O5 by lia. unfold s4, setl. cbn [s_locals with_locals].
      apply nth_error_lset1_other; [eapply lv_length; exact Eq | lia]. }
    assert (Lv5 : forall k w, k <> kq -> (k < ke)%nat -> lv s' k w -> lv s5 k w).
    { intros k w D Hk H. unfold lv, s5. cbn [s_locals with_locals]. rewrite O5 by lia.
      apply lv_setl_ne; [exact H | exact D | eapply lv_length; exact Eq]. }
    cbv beta.
    split; [reflexivity |]. split; [reflexivity |]. split; [reflexivity |].
    split; [unfold s5; cbn [s_locals with_locals]; rewrite T5; exact T4 |].
    split; [exact Fr5 |].
    split; [apply Lv5; [lia | lia | exact Ki'] |]. split; [apply Lv5; [lia | lia | exact Kn'] |].
    split; [apply Lv5; [lia | lia | exact Kd'] |].
    assert (Hs : minv L db M cE Gs Rs G rho n0 hp' s5).
    { eapply minv_after; [exact Hi' | apply le_n | unfold s5; cbn [s_locals with_locals]; rewrite T5; exact T4 |].
      apply grown_steps; [exact (minv_arena _ _ _ _ _ _ _ _ _ _ _ Hi') | reflexivity | reflexivity |].
      eapply frame_mono; [| exact Fr5]. lia. }
    replace (nth j xs GU) with x by (symmetry; apply nth_error_nth; exact Hx).
    apply (minv_cons _ _ _ _ _ _ _ _ (length (c_locals c9)) (length (c_locals c9))); [| exact G5 | first [lia | unfold nflat; cbn [flat length]; lia] | lia].
    apply (minv_cons _ _ _ _ _ _ _ _ n0 (length (c_locals c9))); [exact Hs | apply gloc_YU | first [lia | unfold nflat; cbn [flat length]; lia] | lia]. }
  intros sf stf [Tf [hpf [vs [Grf [-> [Lvs [Gvs Rf]]]]]]].
  split; [exact Tf |]. exists hpf.
  split; [eapply (grown_trans n0 kn); [lia | exact Gr1b | exact Grf] |].
  exists (GL vs), [V32 (Z.of_N hp1); V32 (Z.of_nat (length xs))]. split; [| split; [reflexivity | exact Rf]].
  rewrite geval_foldr, El. cbn [geval].
  apply (foldr_go_map G rho h xs vs U Lvs Gvs).
Qed.

Print Assumptions foldv_map_gen.

(** ** [XRange] and [XFoldR] over an array, every shape, from [cexp]'s result

    The map shape needs the body's head [h] (variable 0 the element) to
    be simulated: [hd] says so for [XCons h _]. *)

Definition hd_sim (L : prim_lib) (db : N) (b : ge) : Prop :=
  forall h tl, b = XCons h tl -> sim_all L db h.

Theorem range_sim : forall L db lo hi i b,
  sim_all L db lo -> sim_all L db hi -> sim_all L db i -> sim_all L db b -> hd_sim L db b ->
  sim_all L db (XRange lo hi i b).
Proof.
  intros L db lo hi i b IHlo IHhi IHi IHb Hd Gs Rs c t code c' Hc.
  cbn [cexp] in Hc.
  destruct (cexp L db Gs Rs lo c) as [[[tlo clo] c1]|] eqn:E1; [| discriminate].
  destruct (cexp L db Gs Rs hi c1) as [[[thi chi] c2]|] eqn:E2; [| discriminate].
  pose proof (IHlo _ _ _ _ _ _ E1) as Slo. pose proof (IHhi _ _ _ _ _ _ E2) as Shi.
  destruct i; try (range_general L db Gs Rs c2 IHi IHb Slo Shi E2 Hc; fail).
  destruct b; try (range_general L db Gs Rs c2 IHi IHb Slo Shi E2 Hc; fail).
  match type of Hc with context [XCons _ ?tl] => destruct tl; try (range_general L db Gs Rs c2 IHi IHb Slo Shi E2 Hc; fail) end.
  match type of Hc with context [XVar ?n] => destruct n as [|[|n]]; try (range_general L db Gs Rs c2 IHi IHb Slo Shi E2 Hc; fail) end.
  match type of Hc with context [uses 1 ?hh] => rename hh into h end.
  pose proof (Hd h (XVar 1) eq_refl) as IHh.
  destruct (uses 1 h || negb (sub tlo YI && sub thi YI)) eqn:Uc;
    [range_general L db Gs Rs c2 IHi IHb Slo Shi E2 Hc |].
  apply orb_false_iff in Uc as [U Sb]. apply negb_false_iff in Sb. apply andb_true_iff in Sb as [Su1 Su2].
  unfold fresh, fresh_vt in Hc. cbn [fst snd c_locals c_data c_insts] in Hc.
  match type of Hc with context [cexp L db Gs ?R h ?cc] =>
    destruct (cexp L db Gs R h cc) as [[[th ch] c11]|] eqn:Eh; [| discriminate] end.
  cbv beta iota zeta in Hc.
  destruct (is_scalar th) eqn:Sc; cbn [negb] in Hc; [| range_general L db Gs Rs c2 IHi IHb Slo Shi E2 Hc].
  injection Hc as <- <- <-.
  pose proof (IHh _ _ _ _ _ _ Eh) as Sh.
  refine (range_map_gen L db Gs Rs lo hi h c c1 c2 _ c11 _ tlo thi th clo chi ch _ _ _ _ _ _ _ _ _
            _ _ _ _ _ _ _ _ _ Slo Shi (proj2 (cexp_wbelow _ _ _ _ _ _ _ _ _ E2)) _ _ Sh _ _ Su1 Su2 U Sc).
  all: try first [ reflexivity | (rewrite ?length_app; cbn; lia) | (rewrite ?length_app; unfold nflat; cbn; lia)
             | apply ext_fresh
             | (rewrite <- !app_assoc; apply ext_fresh)
             | (split; [eexists; cbn; rewrite <- !app_assoc, ?app_nil_r; reflexivity |
                        split; exists []; cbn; rewrite app_nil_r; reflexivity])
             | (cbn; rewrite <- !app_assoc, ?app_nil_r; reflexivity)
             | (cbn; rewrite ?app_nil_r; reflexivity) ].
Qed.

Print Assumptions range_sim.

(** [XFoldR] over an input array, every shape. *)
Theorem foldv_sim : forall L db el ei eb,
  sim_all L db el -> sim_all L db ei -> sim_all L db eb -> hd_sim L db eb ->
  forall Gs Rs c t code c' te cl c1, cexp L db Gs Rs el c = Some (YV te, cl, c1) ->
  cexp L db Gs Rs (XFoldR el ei eb) c = Some (t, code, c') -> sim L db Gs Rs (XFoldR el ei eb) c t code c'.
Proof.
  intros L db el ei eb IHl IHi IHb Hd Gs Rs c t code c' te cl c1 El Hc.
  cbn [cexp] in Hc. rewrite El in Hc. cbv beta iota zeta in Hc.
  pose proof (IHl _ _ _ _ _ _ El) as Sl.
  destruct ei; try (foldv_general L db Gs Rs te c1 IHi IHb Sl Hc; fail).
  destruct eb; try (foldv_general L db Gs Rs te c1 IHi IHb Sl Hc; fail).
  match type of Hc with context [XCons _ ?tl] => destruct tl; try (foldv_general L db Gs Rs te c1 IHi IHb Sl Hc; fail) end.
  match type of Hc with context [XVar ?n] => destruct n as [|[|n]]; try (foldv_general L db Gs Rs te c1 IHi IHb Sl Hc; fail) end.
  match type of Hc with context [uses 1 ?hh] => rename hh into h end.
  pose proof (Hd h (XVar 1) eq_refl) as IHh.
  destruct (uses 1 h) eqn:U; [foldv_general L db Gs Rs te c1 IHi IHb Sl Hc |].
  unfold fresh, fresh_vt in Hc. cbn [fst snd c_locals c_data c_insts] in Hc.
  match type of Hc with context [cexp L db Gs ?R h ?cc] =>
    destruct (cexp L db Gs R h cc) as [[[th ch] c10]|] eqn:Eh; [| discriminate] end.
  cbv beta iota zeta in Hc.
  destruct (is_scalar th) eqn:Sc; cbn [negb] in Hc; [| foldv_general L db Gs Rs te c1 IHi IHb Sl Hc].
  injection Hc as <- <- <-.
  pose proof (IHh _ _ _ _ _ _ Eh) as Sh.
  refine (foldv_map_gen L db Gs Rs el h c c1 _ c10 _ te th cl ch _ _ _ _ _ _ _ _ _
            _ _ _ _ _ _ _ _ _ Sl _ _ Sh _ _ U Sc).
  all: try first [ reflexivity | (rewrite ?length_app; cbn; lia) | (rewrite ?length_app; unfold nflat; cbn; lia)
             | apply ext_fresh
             | (rewrite <- !app_assoc; apply ext_fresh)
             | (split; [eexists; cbn; rewrite <- !app_assoc, ?app_nil_r; reflexivity |
                        split; exists []; cbn; rewrite app_nil_r; reflexivity])
             | (cbn; rewrite <- !app_assoc, ?app_nil_r; reflexivity)
             | (cbn; rewrite ?app_nil_r; reflexivity) ].
Qed.

Print Assumptions foldv_sim.
