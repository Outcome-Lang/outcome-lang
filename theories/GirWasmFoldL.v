(** * [XFoldR] over a list of cells ([YL])

    [cexp] folds a list from its last cell: a first loop walks the cells
    and pushes each cell's address on a stack of 4-byte slots allocated
    one after another from the arena's top ([alloc_into 4]); a second loop
    pops them from the last and runs the body on each element. *)

From Stdlib Require Import ZArith NArith List Bool Lia.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Order Expr Plan Gir WasmSub GirWasm GirWasmAlloc GirWasmProof GirWasmFrag GirWasmSim
  GirWasmLoop GirWasmMem GirWasmLoopSim.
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
Print Assumptions cells_skip.
Print Assumptions cells_at.
Print Assumptions cptr_same.
Print Assumptions cptr_range.
