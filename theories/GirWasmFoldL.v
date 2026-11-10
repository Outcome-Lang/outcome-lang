(** * [XFoldR] over a list of cells ([YL])

    [cexp] folds a list from its last cell: a first loop walks the cells
    and pushes each cell's address on a stack of 4-byte slots allocated
    one after another from the arena's top ([alloc_into 4]); a second loop
    pops them from the last and runs the body on each element. *)

From Stdlib Require Import ZArith NArith List Bool Lia.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Order Expr Plan Gir WasmSub GirWasm GirWasmAlloc GirWasmProof GirWasmFrag GirWasmSim
  GirWasmLoop GirWasmMem GirWasmLoopSim GirWasmWrites GirWasmLoopCases.
Import ListNotations.

Local Open Scope Z_scope.

(** ** Cell addresses *)

(** The address of cell [i] of the list at [p]. *)
Fixpoint cptr (m : N -> byte) (p : N) (i : nat) : N :=
  match i with O => p | S i' => cptr m (ldN m p) i' end.

Lemma cells_skip : forall R m lim l p i, cells R m lim p l -> (i <= length l)%nat ->
  cells R m lim (cptr m p i) (skipn i l).
Proof.
  intros R m lim l. induction l as [|x l IH]; intros p [|i] H Hi; cbn in *; try lia; auto.
  apply IH; [apply H | lia].
Qed.

Lemma cells_at : forall R m lim l p i x, cells R m lim p l -> nth_error l i = Some x ->
  cptr m p i <> 0%N /\ inb lim (cptr m p i) payload /\ R (cptr m p i + payload)%N x.
Proof.
  intros R m lim l. induction l as [|y l IH]; intros p [|i] x H E; cbn in *; try discriminate.
  - injection E as <-. destruct H as [H0 [Hb [Hx _]]]. auto.
  - apply (IH _ i x); [apply H | exact E].
Qed.

Lemma cells_end : forall R m lim l p, cells R m lim p l -> (p = 0%N <-> l = []).
Proof. intros R m lim [|x l] p H; cbn in H; [tauto |]. destruct H as [H0 _]. split; intros E; [contradiction | discriminate]. Qed.

(** The addresses only read the cells' bytes. *)
Lemma cptr_same : forall R m m' lim l p i, cells R m lim p l -> same_below lim m m' -> (i <= length l)%nat ->
  cptr m' p i = cptr m p i.
Proof.
  intros R m m' lim l. induction l as [|x l IH]; intros p [|i] H Sb Hi; cbn in *; try lia; auto.
  destruct H as [H0 [Hb [_ Hr]]]. unfold ldN. rewrite (mono_ld m m' lim lim) by (split; [exact Sb | lia] || (unfold inb, payload in Hb; lia)).
  apply (IH _ i Hr Sb). lia.
Qed.

Lemma cptr_range : forall R m lim l p i, cells R m lim p l -> (i <= length l)%nat -> (lim < 2 ^ 32)%N ->
  (cptr m p i < 2 ^ 32)%N.
Proof.
  intros R m lim l. induction l as [|x l IH]; intros p [|i] H Hi Hl; cbn in *; try lia.
  - destruct H as [_ [Hb _]]. unfold inb, payload in Hb. lia.
  - destruct H as [_ [_ [_ Hr]]]. apply (IH _ i Hr); [lia | exact Hl].
Qed.

Lemma cptr_S : forall m p i, cptr m p (S i) = ldN m (cptr m p i).
Proof. intros m p i. revert p. induction i as [|i IH]; intros p; [reflexivity |]. cbn [cptr] in *. apply IH. Qed.

(** ** The pointer stack

    After [j] rounds: [kn] holds [j], [kq] cell [j]'s address, the arena's
    top is [hp0 + 4 j], and slot [i < j] at [hp0 + 4 i] holds cell [i]'s
    address; only [kq], [kn], [kc], global 0 and the memory from [hp0] on
    changed. *)
Definition push_inv (kq kn kc : nat) (n : nat) (m0 : N -> byte) (p hp0 : N) (s0 : state) (j : nat) (s : state) : Prop :=
  (j <= n)%nat /\ map typeof (s_locals s) = map typeof (s_locals s0) /\
  (forall i, i <> kq -> i <> kn -> i <> kc -> nth_error (s_locals s) i = nth_error (s_locals s0) i) /\
  tl (s_globals s) = tl (s_globals s0) /\ arena (s_globals s) (s_mem s) (hp0 + 4 * N.of_nat j) /\
  same_below hp0 m0 (mem_bytes (s_mem s)) /\
  lv s kn (V32 (Z.of_nat j)) /\ lv s kq (V32 (Z.of_N (cptr m0 p j))) /\
  (forall i, (i < j)%nat -> ld (mem_bytes (s_mem s)) (hp0 + 4 * N.of_nat i) 4 = Z.of_N (cptr m0 p i)).

Lemma typeof_at : forall ls ls0 k w, map typeof ls = map typeof ls0 -> nth_error ls0 k = Some w ->
  exists w', nth_error ls k = Some w' /\ typeof w' = typeof w.
Proof.
  intros ls ls0 k w E H. assert (E' := f_equal (fun l => nth_error l k) E). cbn beta in E'.
  rewrite !nth_error_map, H in E'. destruct (nth_error ls k) as [w'|]; [| discriminate].
  injection E' as E'. eauto.
Qed.

Lemma wp_push_loop : forall M F kq kn kc (R : N -> gv -> Prop) xs p hp0 s0 st rest P,
  nth_error (wm_funcs M) 0 = Some alloc -> kq <> kn -> kq <> kc -> kn <> kc ->
  arena (s_globals s0) (s_mem s0) hp0 -> cells R (mem_bytes (s_mem s0)) hp0 p xs ->
  lv s0 kq (V32 (Z.of_N p)) -> lv s0 kn (V32 0) -> (exists w, lv s0 kc w /\ typeof w = I32) ->
  (forall s', push_inv kq kn kc (length xs) (mem_bytes (s_mem s0)) p hp0 s0 (length xs) s' ->
     wp M (exec F M) rest s' st P) ->
  wp M (exec F M) (loop ([ILocalGet kq; IEqz I32; IBrIf 1] ++ alloc_into 4 kc ++
       [ILocalGet kc; ILocalGet kq; IStore I32 None 0;
        ILocalGet kn; IConst I32 1; IBin I32 BAdd; ILocalSet kn;
        ILocalGet kq; ILoad I32 None 0; ILocalSet kq; IBr 0]) :: rest) s0 st P.
Proof.
  intros M F kq kn kc R xs p hp0 s0 st rest P Hf D1 D2 D3 A0 Hc Kq0 Kn0 [wc0 [Ec0 Tc0]] HQ.
  set (m0 := mem_bytes (s_mem s0)) in *. set (n := length xs) in *.
  assert (H32 : (hp0 < 2 ^ 32)%N) by (destruct A0 as [g' [_ [_ [_ [H _]]]]]; exact H).
  replace ([ILocalGet kq; IEqz I32; IBrIf 1] ++ alloc_into 4 kc ++
       [ILocalGet kc; ILocalGet kq; IStore I32 None 0;
        ILocalGet kn; IConst I32 1; IBin I32 BAdd; ILocalSet kn;
        ILocalGet kq; ILoad I32 None 0; ILocalSet kq; IBr 0])
    with ([ILocalGet kq; IEqz I32] ++ IBrIf 1 :: (alloc_into 4 kc ++
       [ILocalGet kc; ILocalGet kq; IStore I32 None 0;
        ILocalGet kn; IConst I32 1; IBin I32 BAdd; ILocalSet kn;
        ILocalGet kq; ILoad I32 None 0; ILocalSet kq]) ++ [IBr 0])
    by reflexivity.
  apply (wp_guarded_loop M _ _ (push_inv kq kn kc n m0 p hp0 s0) (push_inv kq kn kc n m0 p hp0 s0 n) n F 0%nat s0 st rest P);
    [| | exact HQ].
  - intros F' j s [Hj [T [O [Tl [A [Sb [Kn [Kq Sl]]]]]]]].
    set (c := cptr m0 p j) in *.
    assert (Hcr : (c < 2 ^ 32)%N) by (apply (cptr_range R m0 hp0 xs); [exact Hc | exact Hj | exact H32]).
    assert (Hcs : cells R m0 hp0 c (skipn j xs)) by (apply cells_skip; [exact Hc | exact Hj]).
    apply wp_lget with (w := V32 (Z.of_N c)); [exact Kq |].
    apply wp_cons. cbn [step exec_basic as_t bool_val]. rewrite wrap32_small by lia. apply wp_nil.
    eexists. split; [reflexivity |].
    destruct (Z.eqb_spec (Z.of_N c) 0) as [Ez | Ez].
    + rewrite if_wrap1. assert (Ec : c = 0%N) by lia.
      apply (cells_end _ _ _ _ _ Hcs) in Ec. assert (j = n) by (apply (f_equal (@length gv)) in Ec; rewrite length_skipn in Ec; cbn in Ec; unfold n in *; lia).
      subst j. repeat split; assumption.
    + rewrite if_wrap0.
      assert (Hjn : (j < n)%nat).
      { destruct (Nat.lt_ge_cases j n) as [L | L]; [exact L |]. exfalso. apply Ez.
        assert (E : skipn j xs = []) by (apply skipn_all2; unfold n in L; lia).
        rewrite E in Hcs. cbn in Hcs. rewrite Hcs. reflexivity. }
      split; [exact Hjn |].
      destruct (nth_error xs j) as [x|] eqn:Ex; [| apply nth_error_None in Ex; unfold n in Hjn; lia].
      destruct (cells_at R m0 hp0 xs p j x Hc Ex) as [Hc0 [Hcb _]]. fold c in Hc0, Hcb. unfold inb, payload in Hcb.
      destruct (typeof_at _ _ kc wc0 T Ec0) as [wc [Ewc Twc]].
      apply wp_app. apply (alloc_into_wp M F' s [] kc 4 (hp0 + 4 * N.of_nat j) wc _ Hf A Ewc ltac:(rewrite Twc; exact Tc0)).
      intros s1 L1 A1 Tl1 Sb1.
      assert (Hk1 : (kc < length (s_locals s))%nat) by (apply nth_error_Some; congruence).
      assert (Kc1 : nth_error (s_locals s1) kc = Some (V32 (Z.of_N (hp0 + 4 * N.of_nat j))))
        by (rewrite L1; apply nth_error_lset1_same; exact Hk1).
      assert (O1 : forall i, i <> kc -> nth_error (s_locals s1) i = nth_error (s_locals s) i)
        by (intros i Hi; rewrite L1; apply nth_error_lset1_other; [exact Hk1 | exact Hi]).
      pose proof A1 as [g1 [Eg1 [Hle1 [_ [H321 Hpg1]]]]].
      apply wp_lget with (w := V32 (Z.of_N (hp0 + 4 * N.of_nat j))); [exact Kc1 |].
      apply wp_lget with (w := V32 (Z.of_N c)); [rewrite O1 by congruence; exact Kq |].
      apply wp_store32; [lia | rewrite N2Z.id; lia |].
      rewrite N2Z.id, N.add_0_r, (wrap32_small (Z.of_N c)) by lia.
      set (m2 := write_bytes (mem_bytes (s_mem s1)) (hp0 + 4 * N.of_nat j) (le_bytes 4 (Z.of_N c))).
      set (s2 := with_mem s1 (mk_mem m2 (mem_pages (s_mem s1)))).
      assert (Kn2 : lv s2 kn (V32 (Z.of_nat j))) by (unfold lv, s2; cbn [s_locals with_mem]; rewrite O1 by congruence; exact Kn).
      apply (wp_inc32 M _ kn j s2 [] _ _ Kn2 ltac:(lia)).
      set (s3 := setl s2 kn (V32 (Z.of_nat (S j)))).
      assert (Kq3 : lv s3 kq (V32 (Z.of_N c))).
      { apply lv_setl_ne; [| exact D1 | eapply lv_length; exact Kn2].
        unfold lv, s2; cbn [s_locals with_mem]; rewrite O1 by congruence; exact Kq. }
      apply wp_lget with (w := V32 (Z.of_N c)); [exact Kq3 |].
      apply wp_load32; [lia | change (mem_size (s_mem s3)) with (mem_size (s_mem s1)); rewrite N2Z.id; lia |].
      assert (Eld : ld (mem_bytes (s_mem s3)) (Z.to_N (Z.of_N c) + 0) 4 = Z.of_N (cptr m0 p (S j))).
      { rewrite N2Z.id, N.add_0_r. cbn [s3 setl with_locals s_mem s2 with_mem mem_bytes]. unfold m2.
        rewrite ld_write_out by (rewrite le_bytes_length; cbn; lia).
        rewrite (mono_ld (mem_bytes (s_mem s)) (mem_bytes (s_mem s1)) (hp0 + 4 * N.of_nat j) (hp0 + 4 * N.of_nat j))
          by (split; [exact Sb1 | lia] || lia).
        rewrite (mono_ld m0 (mem_bytes (s_mem s)) hp0 hp0) by (split; [exact Sb | lia] || lia).
        rewrite cptr_S. fold c. unfold ldN. rewrite Z2N.id by (apply ld4_range). reflexivity. }
      rewrite Eld.
      apply (wp_lset' M _ kq [] s3 [] _ (V32 (Z.of_N (cptr m0 p (S j)))) (V32 (Z.of_N c)) Kq3 eq_refl).
      apply wp_nil.
      set (s4 := setl s3 kq (V32 (Z.of_N (cptr m0 p (S j))))).
      assert (Ls4 : forall i, i <> kq -> i <> kn -> i <> kc -> nth_error (s_locals s4) i = nth_error (s_locals s) i).
      { intros i Hq Hn Hc'. unfold s4, s3, setl. cbn [s_locals with_locals].
        rewrite nth_error_lset1_other by (try exact Hq; eapply (lv_length s3); exact Kq3).
        rewrite nth_error_lset1_other by (try exact Hn; eapply (lv_length s2); exact Kn2).
        unfold s2. cbn [s_locals with_mem]. apply O1. exact Hc'. }
      split; [lia |].
      split.
      { unfold s4. rewrite (typeof_setl s3 kq (V32 (Z.of_N (cptr m0 p (S j)))) (V32 (Z.of_N c)) Kq3 eq_refl).
        unfold s3. rewrite (typeof_setl s2 kn (V32 (Z.of_nat (S j))) (V32 (Z.of_nat j)) Kn2 eq_refl).
        unfold s2. cbn [s_locals with_mem]. rewrite L1. rewrite (typeof_lset _ _ _ wc Ewc) by (rewrite Twc; exact Tc0). exact T. }
      split; [intros i Hq Hn Hc'; rewrite Ls4 by assumption; apply O; assumption |].
      split; [cbn [s4 s3 setl with_locals s_globals s2 with_mem]; rewrite Tl1; exact Tl |].
      split.
      { cbn [s4 s3 setl with_locals s_globals s_mem s2 with_mem].
        apply (arena_pages _ (s_mem s1)); [| reflexivity].
        replace (hp0 + 4 * N.of_nat (S j))%N with (hp0 + 4 * N.of_nat j + 4)%N by lia. exact A1. }
      split.
      { intros y Hy. cbn [s4 s3 setl with_locals s_mem s2 with_mem mem_bytes]. unfold m2.
        rewrite write_bytes_out by (left; lia). rewrite Sb1 by lia. apply Sb. exact Hy. }
      split; [eapply lv_setl_ne; [eapply lv_setl_same; exact Kn2 | congruence | eapply lv_length; exact Kq3] |].
      split; [eapply lv_setl_same; exact Kq3 |].
      intros i Hi. cbn [s4 s3 setl with_locals s_mem s2 with_mem mem_bytes]. unfold m2.
      destruct (Nat.eq_dec i j) as [-> | Dij].
      * rewrite ld_write. rewrite Z.mod_small by (cbn; lia). fold c. reflexivity.
      * rewrite ld_write_out by (rewrite le_bytes_length; left; change (N.of_nat 4) with 4%N; lia).
        rewrite (mono_ld (mem_bytes (s_mem s)) (mem_bytes (s_mem s1)) (hp0 + 4 * N.of_nat j) (hp0 + 4 * N.of_nat j))
          by (split; [exact Sb1 | lia] || lia).
        apply Sl. lia.
  - unfold push_inv. split; [lia |]. split; [reflexivity |]. split; [intros; reflexivity |].
    split; [reflexivity |]. split; [replace (hp0 + 4 * N.of_nat 0)%N with hp0 by lia; exact A0 |].
    split; [intros y _; reflexivity |]. split; [exact Kn0 |]. split; [exact Kq0 |]. intros i Hi. lia.
Qed.

Print Assumptions wp_push_loop.

(** [kc := load (kb + kn * 4)] on i32 locals: a slot of the stack. *)
Lemma wp_slot_load : forall M run kb kn kc b k w rest s st P,
  lv s kb (V32 b) -> lv s kn (V32 k) -> lv s kc w -> typeof w = I32 -> 0 <= b + k * 4 < 2 ^ 32 ->
  (Z.to_N (b + k * 4) + 0 + 4 <= mem_size (s_mem s))%N ->
  wp M run rest (setl s kc (V32 (ld (mem_bytes (s_mem s)) (Z.to_N (b + k * 4) + 0) 4))) st P ->
  wp M run ([ILocalGet kb; ILocalGet kn; IConst I32 4; IBin I32 BMul; IBin I32 BAdd; ILoad I32 None 0; ILocalSet kc] ++ rest) s st P.
Proof.
  intros M run kb kn kc b k w rest s st P Hb Hk Hc Tc Hr Hm H. cbn [app].
  apply wp_lget with (w := V32 b); [exact Hb |].
  apply wp_lget with (w := V32 k); [exact Hk |].
  apply wp_cons. cbn [step exec_basic mkval].
  apply wp_cons. cbn [step exec_basic as_t eval_bin mkval].
  apply wp_cons. cbn [step exec_basic as_t eval_bin mkval].
  repeat (rewrite ?wrap_wrap, ?wrap_mul_l, ?wrap_mul_r, ?wrap_add_l, ?wrap_add_r).
  rewrite wrap32_small by lia.
  apply wp_load32; [lia | exact Hm |].
  apply (wp_lset' M run kc rest s st P (V32 (ld (mem_bytes (s_mem s)) (Z.to_N (b + k * 4) + 0) 4)) w Hc ltac:(rewrite Tc; reflexivity)). exact H.
Qed.

(** ** [XFoldR] over a list of cells *)

Lemma foldl_gen_sim : forall L db Gs Rs el ei eb c c1 c2 c7 c8 te ti ta tb cl ci cb kq kb kn kc ke ka,
  kq = length (c_locals c2) -> kb = S kq -> kn = S kb -> kc = S kn -> ke = S kc -> ka = (ke + nflat te)%nat ->
  sim L db Gs Rs el c (YL te) cl c1 -> sim L db Gs Rs ei c1 ti ci c2 ->
  forallb (wbelow (length (c_locals c2))) ci = true ->
  ext c2 c7 -> c_locals c7 = c_locals c2 ++ [I32; I32; I32; I32] ++ flat te ++ flat ta ->
  sim L db Gs ((te, ke) :: (ta, ka) :: Rs) eb c7 tb cb c8 ->
  sub ti ta = true -> sub tb ta = true ->
  sim L db Gs Rs (XFoldR el ei eb) c ta
    (cl ++ [ILocalSet kq] ++ ci ++ set_vars ka (nflat ta) ++
     [IGlobalGet 0; ILocalSet kb; IConst I32 0; ILocalSet kn;
      IBlock None [ILoop None (
        [ILocalGet kq; IEqz I32; IBrIf 1] ++
        alloc_into 4 kc ++ [ILocalGet kc; ILocalGet kq; IStore I32 None 0;
        ILocalGet kn; IConst I32 1; IBin I32 BAdd; ILocalSet kn;
        ILocalGet kq; ILoad I32 None 0; ILocalSet kq;
        IBr 0])];
      IBlock None [ILoop None (
        [ILocalGet kn; IEqz I32; IBrIf 1;
         ILocalGet kn; IConst I32 1; IBin I32 BSub; ILocalSet kn;
         ILocalGet kb; ILocalGet kn; IConst I32 4; IBin I32 BMul; IBin I32 BAdd;
         ILoad I32 None 0; ILocalSet kc] ++
        load_at kc payload te ++ set_vars ke (nflat te) ++ cb ++ set_vars ka (nflat ta) ++ [IBr 0])]] ++
     get_vars ka (nflat ta)) c8.
Proof.
  intros L db Gs Rs el ei eb c c1 c2 c7 c8 te ti ta tb cl ci cb kq kb kn kc ke ka Ekq Ekb Ekn Ekc Eke Eka
    Sl Si Wci X27 L7 Sb Su1 Su2.
  pose proof (proj1 Sl) as X1. pose proof (proj1 Si) as X2. pose proof (proj1 Sb) as X8.
  split; [eapply ext_trans; [exact X1 | eapply ext_trans; [exact X2 | eapply ext_trans; [exact X27 | exact X8]]] |].
  intros M F G rho s st hp cE He Hi.
  assert (Hf : nth_error (wm_funcs M) 0 = Some alloc) by exact (mod_ok_alloc _ _ _ (minv_mod _ _ _ _ _ _ _ _ _ _ _ Hi)).
  assert (He7 : ext c7 cE) by (eapply ext_trans; [exact X8 | exact He]).
  assert (He2 : ext c2 cE) by (eapply ext_trans; [exact X27 | exact He7]).
  assert (He1 : ext c1 cE) by (eapply ext_trans; [exact X2 | exact He2]).
  assert (L01 : (length (c_locals c) <= length (c_locals c1))%nat) by (apply ext_length, X1).
  assert (L12 : (length (c_locals c1) <= length (c_locals c2))%nat) by (apply ext_length, X2).
  assert (L7' : length (c_locals c7) = (ka + nflat ta)%nat) by (rewrite L7, !length_app, Eka; unfold nflat; cbn; lia).
  set (n0 := length (c_locals c)) in *.
  assert (Ty : forall k, (kq <= k < ke)%nat -> forall ls, map typeof ls = c_locals cE ->
                 exists w, nth_error ls k = Some w /\ typeof w = I32).
  { intros k Hk ls T. apply (loc_at ls c7 cE k I32 T He7). rewrite L7, nth_error_app2 by lia.
    rewrite <- Ekq. destruct (k - kq)%nat as [|[|[|[|j]]]] eqn:Ej; [reflexivity | reflexivity | reflexivity | reflexivity | lia]. }
  assert (Lke : c_locals c7 = (c_locals c2 ++ [I32; I32; I32; I32]) ++ flat te ++ flat ta) by (rewrite L7, <- app_assoc; reflexivity).
  assert (Eke' : ke = length (c_locals c2 ++ [I32; I32; I32; I32])) by (rewrite length_app; cbn; lia).
  assert (Lka : c_locals c7 = (c_locals c2 ++ [I32; I32; I32; I32] ++ flat te) ++ flat ta ++ [])
    by (rewrite L7, app_nil_r, <- !app_assoc; reflexivity).
  assert (Eka' : ka = length (c_locals c2 ++ [I32; I32; I32; I32] ++ flat te))
    by (rewrite !length_app, Eka; unfold nflat; cbn; lia).
  (* the list *)
  apply wp_app. apply (sim_run0 _ _ _ _ _ _ _ _ _ M F G rho s st hp cE _ Sl He1 Hi).
  intros s1 hp1 vl wsl T1 Gr1 El R1.
  destruct wsl as [|[p|?] [|]]; destruct vl; cbn [rflat] in R1; try contradiction.
  rename l into xs. destruct R1 as [Hp Hcl]. cbn [rev app].
  destruct (Ty kq ltac:(lia) _ T1) as [w1 [Ew1 Tw1]].
  apply (wp_lset' M _ kq _ s1 _ _ (V32 p) w1 Ew1 ltac:(rewrite Tw1; reflexivity)).
  set (s1a := setl s1 kq (V32 p)).
  assert (T1a : map typeof (s_locals s1a) = c_locals cE)
    by (apply (typeof_setl' _ _ _ w1); [exact Ew1 | rewrite Tw1; reflexivity | exact T1]).
  assert (Gr1a : grown n0 hp s hp1 s1a) by (eapply grown_then_setl; [exact Gr1 | lia | exact Ew1]).
  assert (Kq1 : lv s1a kq (V32 p)) by (eapply lv_setl_same; exact Ew1).
  pose proof (minv_after _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hi L01 T1a Gr1a) as Hi1.
  (* the initial value *)
  apply wp_app. apply (sim_run _ _ _ _ _ _ _ _ _ M F G rho _ st hp1 cE _ Si He2 Hi1 Wci).
  intros s2 hp2 vi wsi T2 Gr2 Ab2 Ei R2.
  apply (rflat_sub _ _ _ _ _ _ Su1) in R2.
  assert (Kq2 : lv s2 kq (V32 p)) by (eapply above_lv; [exact Ab2 | lia | exact Kq1]).
  assert (Gr2' : grown n0 hp s hp2 s2) by (apply (grown_trans n0 (length (c_locals c1)) _ _ _ _ _ _ ltac:(lia) Gr1a Gr2)).
  set (mc := mem_bytes (s_mem s2)).
  assert (Hc2 : cells (rmem mc hp2 te) mc hp2 (Z.to_N p) xs).
  { eapply cells_mono; [exact (proj2 (proj2 (proj2 Gr2))) | intros a x Ha; eapply rmem_mono; [exact (proj2 (proj2 (proj2 Gr2))) | exact Ha] | exact Hcl]. }
  pose proof (grown_arena _ _ _ _ _ Gr2) as A2.
  pose proof A2 as [g2 [Eg2 [Hle2 [_ [H322 _]]]]].
  apply wp_app. rewrite Eka'.
  apply (wp_store_acc M _ c7 cE _ ta [] wsi vi s2 st hp2 _ T2 He7 Lka R2).
  rewrite <- Eka'. intros ls3 T3 O3 G3. cbv beta.
  set (s3 := with_locals s2 ls3).
  assert (T3' : map typeof (s_locals s3) = c_locals cE) by (unfold s3; cbn [s_locals with_locals]; rewrite T3; exact T2).
  (* kb := hp; kn := 0 *)
  apply wp_cons. cbn [step exec_basic]. replace (nth_error (s_globals s3) 0) with (Some (V32 (Z.of_N hp2))) by (cbn; rewrite Eg2; reflexivity).
  destruct (Ty kb ltac:(lia) _ T3') as [w3 [Ew3 Tw3]].
  apply (wp_lset' M _ kb _ s3 _ _ (V32 (Z.of_N hp2)) w3 Ew3 ltac:(rewrite Tw3; reflexivity)).
  set (s3a := setl s3 kb (V32 (Z.of_N hp2))).
  assert (T3a : map typeof (s_locals s3a) = c_locals cE)
    by (apply (typeof_setl' _ _ _ w3); [exact Ew3 | rewrite Tw3; reflexivity | exact T3']).
  apply wp_cons. cbn [step exec_basic mkval]. change (wrap I32 0) with 0.
  destruct (Ty kn ltac:(lia) _ T3a) as [w4 [Ew4 Tw4]].
  apply (wp_lset' M _ kn _ s3a _ _ (V32 0) w4 Ew4 ltac:(rewrite Tw4; reflexivity)).
  set (s4 := setl s3a kn (V32 0)).
  assert (T4 : map typeof (s_locals s4) = c_locals cE)
    by (apply (typeof_setl' _ _ _ w4); [exact Ew4 | rewrite Tw4; reflexivity | exact T3a]).
  assert (L4 : forall i, i <> kb -> i <> kn -> nth_error (s_locals s4) i = nth_error (s_locals s3) i).
  { intros i D1 D2. unfold s4, s3a, setl. cbn [s_locals with_locals].
    rewrite nth_error_lset1_other by (try exact D2; eapply (lv_length s3a); exact Ew4).
    apply nth_error_lset1_other; [eapply lv_length; exact Ew3 | exact D1]. }
  assert (Kb4 : lv s4 kb (V32 (Z.of_N hp2))).
  { apply lv_setl_ne; [eapply lv_setl_same; exact Ew3 | lia | eapply lv_length; exact Ew4]. }
  assert (Kn4 : lv s4 kn (V32 0)) by (eapply lv_setl_same; exact Ew4).
  assert (Kq4 : lv s4 kq (V32 (Z.of_N (Z.to_N p)))).
  { rewrite Z2N.id by lia. unfold lv. rewrite L4 by lia. unfold s3. cbn [s_locals with_locals]. rewrite O3 by lia. exact Kq2. }
  assert (Kc4 : exists w, lv s4 kc w /\ typeof w = I32) by (apply (Ty kc ltac:(lia) _ T4)).
  assert (Gr4 : grown n0 hp s hp2 s4).
  { unfold s4. eapply grown_then_setl; [| lia | exact Ew4]. unfold s3a. eapply grown_then_setl; [| lia | exact Ew3].
    unfold s3. apply grown_then_locals; [exact Gr2' | intros i0 Hi0; apply O3; lia]. }
  (* the pointer stack *)
  apply (wp_push_loop M F kq kn kc (rmem mc hp2 te) xs (Z.to_N p) hp2 s4 st _ _ Hf ltac:(lia) ltac:(lia) ltac:(lia)
           A2 Hc2 Kq4 Kn4 Kc4).
  intros s5 [Hn5 [T5 [O5 [Tl5 [A5 [Sb5 [Kn5 [Kq5 Sl5]]]]]]]].
  set (n := length xs) in *.
  set (m5 := mem_bytes (s_mem s5)).
  pose proof A5 as [g5 [_ [Hle5 [_ [H325 _]]]]].
  assert (Hn : Z.of_nat n < 2 ^ 32) by lia.
  assert (Gr5 : grown n0 hp s (hp2 + 4 * N.of_nat n) s5).
  { apply (grown_trans n0 n0 _ _ _ _ _ _ ltac:(lia) Gr4).
    split; [intros i0 Hi0; apply O5; lia |]. split; [exact Tl5 |]. split; [exact A5 |].
    split; [exact Sb5 | lia]. }
  assert (O45 : forall i, (ke <= i)%nat -> nth_error (s_locals s5) i = nth_error (s_locals s3) i).
  { intros i Hi0. rewrite O5 by lia. apply L4; lia. }
  set (body2 := [ILocalGet kb; ILocalGet kn; IConst I32 4; IBin I32 BMul; IBin I32 BAdd; ILoad I32 None 0; ILocalSet kc] ++
                 load_at kc payload te ++ set_vars ke (nflat te) ++ cb ++ set_vars ka (nflat ta)).
  match goal with |- wp _ _ (IBlock None [ILoop None ?b0] :: _) _ _ _ =>
    replace b0 with ([ILocalGet kn; IEqz I32; IBrIf 1;
                      ILocalGet kn; IConst I32 1; IBin I32 BSub; ILocalSet kn] ++ body2 ++ [IBr 0])
      by (unfold body2; cbn; rewrite <- !app_assoc; reflexivity) end.
  change (IBlock None [ILoop None ?b0]) with (loop b0).
  apply (wp_down_loop M kn n body2
           (fun j s' => exists acc hp', foldr_go G rho eb vi (skipn (n - j) xs) = Some acc /\
              map typeof (s_locals s') = c_locals cE /\ grown n0 hp s hp' s' /\
              gloc (mem_bytes (s_mem s')) hp' (s_locals s') ta ka acc /\
              mono m5 (mem_bytes (s_mem s')) (hp2 + 4 * N.of_nat n) hp' /\
              lv s' kb (V32 (Z.of_N hp2)))
           F s5 st (get_vars ka (nflat ta)) _ Hn).
  - (* one round: element [k] *)
    intros F' j s' Hj [acc [hp' [Ef [Ts [Grs [Gls [Ms Kb']]]]]]] Kn'.
    set (k := (n - S j)%nat).
    destruct (nth_error xs k) as [x|] eqn:Hx; [| apply nth_error_None in Hx; unfold k, n in Hx; lia].
    destruct (grown_arena _ _ _ _ _ Grs) as [g' [_ [Hle [_ [H32 _]]]]].
    set (m' := mem_bytes (s_mem s')) in *.
    assert (Mc : mono mc m' hp2 hp').
    { destruct Ms as [Ms1 Ms2]. split; [intros y Hy; rewrite Ms1 by lia; apply Sb5; exact Hy | lia]. }
    assert (Hhp : (hp2 + 4 * N.of_nat n <= hp')%N) by (destruct Ms; lia).
    assert (Hc' : cells (rmem m' hp' te) m' hp' (Z.to_N p) xs)
      by (eapply cells_mono; [exact Mc | intros a y Ha; eapply rmem_mono; [exact Mc | exact Ha] | exact Hc2]).
    assert (Ecp : cptr m' (Z.to_N p) k = cptr mc (Z.to_N p) k)
      by (apply (cptr_same _ _ _ _ _ _ _ Hc2 (proj1 Mc)); unfold k, n; lia).
    destruct (cells_at _ _ _ _ _ _ _ Hc' Hx) as [Hc0 [Hcb Hrx]]. rewrite Ecp in Hc0, Hcb, Hrx.
    set (cp := cptr mc (Z.to_N p) k) in *. unfold inb, payload in Hcb.
    set (s'' := setl s' kn (V32 (Z.of_nat k))).
    assert (Ts'' : map typeof (s_locals s'') = c_locals cE) by (apply (typeof_setl' _ _ _ _ _ Kn'); [reflexivity | exact Ts]).
    assert (Kn'' : lv s'' kn (V32 (Z.of_nat k))) by (eapply lv_setl_same; exact Kn').
    assert (Kb'' : lv s'' kb (V32 (Z.of_N hp2))) by (apply lv_setl_ne; [exact Kb' | lia | eapply lv_length; exact Kn']).
    destruct (Ty kc ltac:(lia) _ Ts'') as [wc [Ewc Twc]].
    assert (Eslot : ld (mem_bytes (s_mem s'')) (Z.to_N (Z.of_N hp2 + Z.of_nat k * 4) + 0) 4 = Z.of_N cp).
    { replace (Z.to_N (Z.of_N hp2 + Z.of_nat k * 4) + 0)%N with (hp2 + 4 * N.of_nat k)%N by lia.
      change (mem_bytes (s_mem s'')) with m'.
      rewrite (mono_ld m5 m' (hp2 + 4 * N.of_nat n) hp') by (exact Ms || lia).
      apply Sl5. unfold k, n. lia. }
    apply (wp_slot_load M _ kb kn kc (Z.of_N hp2) (Z.of_nat k) wc _ s'' [] _ Kb'' Kn'' Ewc Twc ltac:(lia)
             ltac:(change (mem_size (s_mem s'')) with (mem_size (s_mem s')); lia)).
    rewrite Eslot.
    set (s3r := setl s'' kc (V32 (Z.of_N cp))).
    assert (Kc3 : lv s3r kc (V32 (Z.of_N cp))) by (eapply lv_setl_same; exact Ewc).
    assert (Hrx' : rmem (mem_bytes (s_mem s3r)) hp' te (Z.to_N (Z.of_N cp) + payload) x) by (rewrite N2Z.id; exact Hrx).
    apply (wp_load_at M _ kc (Z.of_N cp) payload te x s3r [] _ _ hp' Kc3 ltac:(lia) ltac:(rewrite N2Z.id; unfold payload; lia) Hle Hrx').
    intros wsx Rx.
    assert (T3r : map typeof (s_locals s3r) = c_locals cE) by (apply (typeof_setl' _ _ _ _ _ Ewc); [rewrite Twc; reflexivity | exact Ts'']).
    apply wp_app. rewrite Eke'.
    apply (wp_store_acc M _ c7 cE _ te (flat ta) wsx x s3r [] hp' _ T3r He7 Lke Rx).
    rewrite <- Eke'. intros ls4 T4' O4 G4. cbv beta.
    set (s6 := with_locals s3r ls4).
    assert (T6 : map typeof (s_locals s6) = c_locals cE) by (unfold s6; cbn [s_locals with_locals]; rewrite T4'; exact T3r).
    assert (Gr6 : grown n0 hp s hp' s6).
    { apply grown_then_locals; [| intros i0 Hi0; apply O4; lia].
      eapply grown_then_setl; [eapply grown_then_setl; [exact Grs | lia | exact Kn'] | lia | exact Ewc]. }
    assert (Gacc : gloc (mem_bytes (s_mem s6)) hp' (s_locals s6) ta ka acc).
    { apply (gloc_frame _ _ (s_locals s')); [exact Gls |]. intros i0 Hi0. unfold s6. cbn [s_locals with_locals].
      rewrite O4 by lia. unfold s3r, s'', setl. cbn [s_locals with_locals].
      rewrite nth_error_lset1_other; [| eapply (lv_length s''); exact Ewc | lia].
      apply nth_error_lset1_other; [eapply lv_length; exact Kn' | lia]. }
    assert (Kb6 : lv s6 kb (V32 (Z.of_N hp2))).
    { unfold lv, s6. cbn [s_locals with_locals]. rewrite O4 by lia. apply lv_setl_ne; [exact Kb'' | lia | eapply lv_length; exact Ewc]. }
    assert (Kn6 : lv s6 kn (V32 (Z.of_nat k))).
    { unfold lv, s6. cbn [s_locals with_locals]. rewrite O4 by lia. apply lv_setl_ne; [exact Kn'' | lia | eapply lv_length; exact Ewc]. }
    assert (Hb0 : minv L db M cE Gs Rs G rho n0 hp' s6) by (eapply minv_after; [exact Hi | lia | exact T6 | exact Gr6]).
    assert (Hib : minv L db M cE Gs ((te, ke) :: (ta, ka) :: Rs) G (x :: acc :: rho) (length (c_locals c7)) hp' s6).
    { apply (minv_cons _ _ _ _ _ _ _ _ (length (c_locals c7))); [| exact G4 | lia | lia].
      apply (minv_cons _ _ _ _ _ _ _ _ n0); [exact Hb0 | exact Gacc | lia | lia]. }
    apply wp_app. eapply wp_mono; [| apply (proj2 Sb M F' G (x :: acc :: rho) s6 [] hp' cE He Hib)].
    intros s7 st7 [T7 [hp7 [Gr7 [vb [wsb [Evb [-> Rb]]]]]]].
    apply (rflat_sub _ _ _ _ _ _ Su2) in Rb.
    rewrite Eka'. apply (wp_store_acc M _ c7 cE _ ta [] wsb vb s7 [] hp7 _ T7 He7 Lka Rb).
    rewrite <- Eka'. intros ls8 T8 O8 G8. cbv beta.
    assert (F7 : frame (length (c_locals c7)) (s_locals s6) (s_locals s7)) by exact (proj1 Gr7).
    split.
    + exists vb, hp7. split.
      { rewrite (foldr_go_skipn G rho eb vi xs k x Hx). replace (S k) with (n - j)%nat by (unfold k; lia).
        rewrite Ef. exact Evb. }
      split; [cbn [s_locals with_locals]; rewrite T8; exact T7 |].
      split; [apply grown_then_locals; [exact (grown_trans n0 (length (c_locals c7)) _ _ _ _ _ _ ltac:(lia) Gr6 Gr7) | intros i0 Hi0; apply O8; lia] |].
      split; [exact G8 |].
      split; [eapply mono_trans; [exact Ms | exact (proj2 (proj2 (proj2 Gr7)))] |].
      unfold lv. cbn [s_locals with_locals]. rewrite O8 by lia. eapply lv_frame; [exact F7 | lia | exact Kb6].
    + unfold lv. cbn [s_locals with_locals]. rewrite O8 by lia. eapply lv_frame; [exact F7 | lia | exact Kn6].
  - (* before the first round *)
    exists vi, (hp2 + 4 * N.of_nat n)%N. split; [rewrite Nat.sub_0_r; apply foldr_go_all |].
    split; [rewrite T5; exact T4 |].
    split; [exact Gr5 |].
    split.
    { unfold gloc. rewrite (lslice_ext (s_locals s5) ls3); [| intros i0 Hi0; rewrite O45 by lia; reflexivity].
      eapply rflat_mono; [| exact G3]. split; [exact Sb5 | lia]. }
    split; [apply mono_refl |].
    unfold lv. rewrite O5 by lia. exact Kb4.
  - exact Kn5.
  - (* after the last round *)
    intros sf [acc [hpf [Ef [Tf [Grf [Gf _]]]]]].
    apply (wp_get_end M _ G rho _ ta _ n0 hp s st ka hpf sf acc Tf Grf Gf).
    rewrite geval_foldr, El, Ei. rewrite Nat.sub_diag in Ef. exact Ef.
Qed.

Print Assumptions foldl_gen_sim.

(** From [cexp]'s result, in the shape of [sim_ok]'s cases. *)
Theorem foldl_sim : forall L db el ei eb,
  sim_all L db el -> sim_all L db ei -> sim_all L db eb ->
  forall Gs Rs c t code c' te cl c1, cexp L db Gs Rs el c = Some (YL te, cl, c1) ->
  cexp L db Gs Rs (XFoldR el ei eb) c = Some (t, code, c') -> sim L db Gs Rs (XFoldR el ei eb) c t code c'.
Proof.
  intros L db el ei eb IHl IHi IHb Gs Rs c t code c' te cl c1 El Hc.
  cbn [cexp] in Hc. rewrite El in Hc. cbv beta iota zeta in Hc.
  destruct (cexp L db Gs Rs ei c1) as [[[ti ci] c2]|] eqn:E2; [| discriminate].
  unfold fresh, fresh_vt, memo_body in Hc. cbn [fst snd] in Hc.
  match type of Hc with context [acc_fix ?n ?f ?x] => destruct (acc_fix n f x) as [ta|] eqn:Ea; [| discriminate] end.
  cbv beta iota zeta in Hc.
  match type of Hc with context [cexp L db Gs ?R eb ?cc] =>
    destruct (cexp L db Gs R eb cc) as [[[tb cb] c8]|] eqn:Eb; [| discriminate] end.
  cbv beta iota zeta in Hc.
  destruct (sub ti ta && sub tb ta) eqn:Hs; [| discriminate]. apply andb_true_iff in Hs as [S1 S2].
  injection Hc as <- <- <-.
  eapply (foldl_gen_sim L db Gs Rs el ei eb c c1 c2
            (mk_cst ((((((c_locals c2 ++ [I32]) ++ [I32]) ++ [I32]) ++ [I32]) ++ flat te) ++ flat ta) (c_data c2) (c_insts c2))
            c8 te ti ta tb cl ci cb (length (c_locals c2)));
  [ reflexivity | cbn; rewrite ?length_app; cbn; lia | cbn; rewrite ?length_app; cbn; lia
  | cbn; rewrite ?length_app; cbn; lia | cbn; rewrite ?length_app; cbn; lia
  | cbn; rewrite ?length_app; unfold nflat; cbn; lia
  | exact (IHl _ _ _ _ _ _ El) | exact (IHi _ _ _ _ _ _ E2)
  | exact (proj2 (cexp_wbelow _ _ _ _ _ _ _ _ _ E2))
  | split; [exists ([I32; I32; I32; I32] ++ flat te ++ flat ta); cbn; rewrite <- !app_assoc; reflexivity |];
    split; exists []; cbn; rewrite app_nil_r; reflexivity
  | cbn; rewrite <- !app_assoc; reflexivity
  | exact (IHb _ _ _ _ _ _ Eb)
  | exact S1 | exact S2 ].
Qed.

Print Assumptions foldl_sim.
Print Assumptions cells_skip.
Print Assumptions cells_at.
Print Assumptions cptr_same.
Print Assumptions cptr_range.
