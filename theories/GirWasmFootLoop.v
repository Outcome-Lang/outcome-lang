(** * The footprint companion: the general loops (item 8a, F1)

    [range_gen_sim], [while_gen_sim], [foldv_gen_sim] restated with
    [fpre]/[mpostF]: the operands and the body are [simFull], the loop
    invariant carries the accumulator as [fsY] ([gfl]), and the
    environment's [fenv] follows from [fpre_after] at each round. The
    conclusions are [simFull]; the [sim] halves are the originals. *)

From Stdlib Require Import ZArith NArith List Bool Lia.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Order Expr Plan Gir WasmSub GirWasm GirWasmAlloc GirWasmProof GirWasmFrag GirWasmMem
  GirWasmSim GirWasmLoop GirWasmLoopSim GirWasmFoot GirWasmFootSim.
Import ListNotations.

Local Open Scope Z_scope.

(** ** Helpers *)

(** A local slice holding an [fsY] value ([gloc] with [fsY]). *)
Definition gfl (a b : N) (m : N -> byte) (lim : N) (ls : list val) (t : gty) (k : nat) (v : gv) : Prop :=
  fsY a b m lim t (lslice ls k (nflat t)) v.

Lemma gfl_gloc : forall a b m lim ls t k v, gfl a b m lim ls t k v -> gloc m lim ls t k v.
Proof. intros. unfold gfl, gloc in *. eapply fsY_rflat; eauto. Qed.

Lemma fsY_sub : forall a b m lim x y ws v, sub x y = true -> fsY a b m lim x ws v -> fsY a b m lim y ws v.
Proof. intros a b m lim x y ws v S H. eapply fsY_join; [apply sub_join; exact S | exact H]. Qed.

Lemma rflat_fsY_YI : forall a b m lim ws v, rflat m lim YI ws v -> fsY a b m lim YI ws v.
Proof. intros a b m lim ws v H. apply rflat_YI in H as [n [-> [-> R]]]. cbn. auto. Qed.

Lemma rflat_fsY_YB : forall a b m lim ws v, rflat m lim YB ws v -> fsY a b m lim YB ws v.
Proof. intros a b m lim ws v H. apply rflat_YB in H as [bb [-> ->]]. cbn. reflexivity. Qed.

Lemma gfl_YI : forall a b m lim ls k n, in_range n = true -> nth_error ls k = Some (V64 (wrap I64 n)) ->
  gfl a b m lim ls YI k (GI n).
Proof. intros. unfold gfl. apply rflat_fsY_YI. apply gloc_YI; assumption. Qed.

Lemma gfl_frame : forall a b m lim ls ls' t k v, gfl a b m lim ls t k v ->
  (forall i, (k <= i < k + nflat t)%nat -> nth_error ls' i = nth_error ls i) -> gfl a b m lim ls' t k v.
Proof.
  intros a b m lim ls ls' t k v H F. unfold gfl in *. rewrite (lslice_ext ls' ls); [exact H |].
  intros i Hi. apply F. lia.
Qed.

Lemma gfl_after : forall a b m m' lim lim' ls ls' n t k v, gfl a b m lim ls t k v -> frame n ls ls' ->
  (k + nflat t <= n)%nat -> mono m m' lim lim' -> gfl a b m' lim' ls' t k v.
Proof.
  intros a b m m' lim lim' ls ls' n t k v H F L Hm. unfold gfl in *.
  rewrite (lslice_frame n ls ls') by assumption. eapply fsY_mono; eauto.
Qed.

Lemma fpre_cons : forall a b L db M cE Gs Rs G rho n n' hp s t k v,
  fpre a b L db M cE Gs Rs G rho n hp s -> gfl a b (mem_bytes (s_mem s)) hp (s_locals s) t k v ->
  (k + nflat t <= n')%nat -> (n <= n')%nat -> fpre a b L db M cE Gs ((t, k) :: Rs) G (v :: rho) n' hp s.
Proof.
  intros a b L db M cE Gs Rs G rho n n' hp s t k v [Hi [Hb [Hd [HG HR]]]] Hl Lk Ln.
  split; [apply (minv_cons _ _ _ _ _ _ _ _ n); [exact Hi | apply (gfl_gloc a b); exact Hl | exact Lk | exact Ln] |].
  split; [exact Hb |]. split; [exact Hd |]. split; [exact HG |]. constructor; [exact Hl | exact HR].
Qed.

Lemma full_run0 : forall L db Gs Rs e c t code c' M F G rho s st hp cE a b (Q : state -> list val -> Prop),
  simFull L db Gs Rs e c t code c' -> ext c' cE -> fpre a b L db M cE Gs Rs G rho (length (c_locals c)) hp s ->
  (forall s1 hp1 v ws, map typeof (s_locals s1) = c_locals cE -> grown (length (c_locals c)) hp s hp1 s1 ->
     geval G rho e = Some v -> fsY a b (mem_bytes (s_mem s1)) hp1 t ws v -> Q s1 (rev ws ++ st)) ->
  wp M (exec F M) code s st Q.
Proof.
  intros L db Gs Rs e c t code c' M F G rho s st hp cE a b Q W He Hi HQ.
  eapply wp_mono; [| apply (W M F G rho s st hp cE a b He Hi)].
  intros s1 st1 [Ht [hp1 [Gr [v [ws [Ev [-> Rv]]]]]]]. eapply HQ; eauto.
Qed.

Lemma full_run : forall L db Gs Rs e c t code c' M F G rho s st hp cE a b (Q : state -> list val -> Prop),
  simFull L db Gs Rs e c t code c' -> ext c' cE -> fpre a b L db M cE Gs Rs G rho (length (c_locals c)) hp s ->
  forallb (wbelow (length (c_locals c'))) code = true ->
  (forall s1 hp1 v ws, map typeof (s_locals s1) = c_locals cE -> grown (length (c_locals c)) hp s hp1 s1 ->
     above (length (c_locals c')) s s1 ->
     geval G rho e = Some v -> fsY a b (mem_bytes (s_mem s1)) hp1 t ws v -> Q s1 (rev ws ++ st)) ->
  wp M (exec F M) code s st Q.
Proof.
  intros L db Gs Rs e c t code c' M F G rho s st hp cE a b Q W He Hi Hw HQ.
  eapply wp_mono; [| apply (wp_above M F _ code s st _ Hw (W M F G rho s st hp cE a b He Hi))].
  intros s1 st1 [[Ht [hp1 [Gr [v [ws [Ev [-> Rv]]]]]]] Ab]. eapply HQ; eauto.
Qed.

Lemma wp_get_endF : forall M run a b G rho e t cF n hp s st k hp' s' v,
  map typeof (s_locals s') = cF -> grown n hp s hp' s' -> gfl a b (mem_bytes (s_mem s')) hp' (s_locals s') t k v ->
  geval G rho e = Some v -> wp M run (get_vars k (nflat t)) s' st (mpostF a b G rho e t cF n hp s st).
Proof.
  intros M run a b G rho e t cF n hp s st k hp' s' v Ht Gr Hl Ev. unfold gfl in Hl.
  rewrite <- (app_nil_r (get_vars k (nflat t))).
  apply wp_get_slice; [exact (rflat_length _ _ _ _ _ (fsY_rflat _ _ _ _ _ _ _ Hl)) |].
  apply wp_nil. split; [exact Ht |]. exists hp'. split; [exact Gr |].
  exists v, (lslice (s_locals s') k (nflat t)). auto.
Qed.

Lemma wp_store_accF : forall M run a b c cE pre t post ws v s st hp (P : state -> list val -> Prop),
  map typeof (s_locals s) = c_locals cE -> ext c cE -> c_locals c = pre ++ flat t ++ post ->
  fsY a b (mem_bytes (s_mem s)) hp t ws v ->
  (forall ls', map typeof ls' = map typeof (s_locals s) ->
     (forall i, (i < length pre \/ length pre + nflat t <= i)%nat -> nth_error ls' i = nth_error (s_locals s) i) ->
     gfl a b (mem_bytes (s_mem s)) hp ls' t (length pre) v -> P (with_locals s ls') st) ->
  wp M run (set_vars (length pre) (nflat t)) s (rev ws ++ st) P.
Proof.
  intros M run a b c cE pre t post ws v s st hp P Ht He Hc R HP.
  pose proof (fsY_rflat _ _ _ _ _ _ _ R) as R'.
  destruct (slice_at (s_locals s) c cE pre (flat t) post Ht He Hc) as [Lk Tk].
  apply (wp_bind M run (nflat t) (length pre) ws s st);
    [exact (rflat_length _ _ _ _ _ R') | exact Lk | unfold nflat; rewrite Tk; symmetry; exact (rflat_shape _ _ _ _ _ R') |].
  intros ls' T O S. apply HP; [exact T | exact O |]. unfold gfl. rewrite S. exact R.
Qed.

(** ** [XRange]'s general loop *)

Lemma range_gen_simF : forall L db Gs Rs lo hi i b c c1 c2 c3 c6 c7 tlo thi ti ta tb clo chi ci cb klo kk ka,
  klo = length (c_locals c3) -> kk = S klo -> ka = S kk ->
  sim L db Gs Rs lo c tlo clo c1 -> sim L db Gs Rs hi c1 thi chi c2 -> sim L db Gs Rs i c2 ti ci c3 ->
  simFull L db Gs Rs lo c tlo clo c1 -> simFull L db Gs Rs hi c1 thi chi c2 -> simFull L db Gs Rs i c2 ti ci c3 ->
  forallb (wbelow (length (c_locals c2))) chi = true -> forallb (wbelow (length (c_locals c3))) ci = true ->
  ext c3 c6 -> c_locals c6 = c_locals c3 ++ [I64; I64] ++ flat ta ->
  sim L db Gs ((YI, kk) :: (ta, ka) :: Rs) b c6 tb cb c7 -> simFull L db Gs ((YI, kk) :: (ta, ka) :: Rs) b c6 tb cb c7 ->
  sub tlo YI = true -> sub thi YI = true -> sub ti ta = true -> sub tb ta = true ->
  simFull L db Gs Rs (XRange lo hi i b) c ta
    (clo ++ [ILocalSet klo] ++ chi ++ [ILocalSet kk] ++ ci ++ set_vars ka (nflat ta) ++
     [IBlock None [ILoop None (
        [ILocalGet kk; ILocalGet klo; IRel I64 RLeS; IBrIf 1;
         ILocalGet kk; IConst I64 1; IBin I64 BSub; ILocalSet kk] ++
        cb ++ set_vars ka (nflat ta) ++ [IBr 0])]] ++
     get_vars ka (nflat ta)) c7.
Proof.
  intros L db Gs Rs lo hi i b c c1 c2 c3 c6 c7 tlo thi ti ta tb clo chi ci cb klo kk ka Eklo Ekk Eka
    Slo Shi Si Flo Fhi Fi Wchi Wci X36 L6 Sb Fb Su1 Su2 Su3 Su4.
  pose proof (proj1 Slo) as X1. pose proof (proj1 Shi) as X2. pose proof (proj1 Si) as X3. pose proof (proj1 Sb) as X7.
  intros M F G rho s st hp cE a0 b0 He Hi.
  assert (He6 : ext c6 cE) by (eapply ext_trans; [exact X7 | exact He]).
  assert (He3 : ext c3 cE) by (eapply ext_trans; [exact X36 | exact He6]).
  assert (He2 : ext c2 cE) by (eapply ext_trans; [exact X3 | exact He3]).
  assert (He1 : ext c1 cE) by (eapply ext_trans; [exact X2 | exact He2]).
  assert (L01 : (length (c_locals c) <= length (c_locals c1))%nat) by (apply ext_length, X1).
  assert (L12 : (length (c_locals c1) <= length (c_locals c2))%nat) by (apply ext_length, X2).
  assert (L23 : (length (c_locals c2) <= length (c_locals c3))%nat) by (apply ext_length, X3).
  assert (L6' : length (c_locals c6) = (ka + nflat ta)%nat) by (rewrite L6, !length_app; unfold nflat; cbn; lia).
  set (n0 := length (c_locals c)) in *.
  assert (Tlo : forall ls, map typeof ls = c_locals cE -> exists w, nth_error ls klo = Some w /\ typeof w = I64).
  { intros ls T. apply (loc_at ls c6 cE klo I64 T He6). rewrite L6, Eklo, nth_error_app2, Nat.sub_diag by lia. reflexivity. }
  assert (Tkk : forall ls, map typeof ls = c_locals cE -> exists w, nth_error ls kk = Some w /\ typeof w = I64).
  { intros ls T. apply (loc_at ls c6 cE kk I64 T He6). rewrite L6, Ekk, Eklo, nth_error_app2 by lia.
    replace (S (length (c_locals c3)) - length (c_locals c3))%nat with 1%nat by lia. reflexivity. }
  assert (Lka : c_locals c6 = (c_locals c3 ++ [I64; I64]) ++ flat ta ++ []) by (rewrite L6, app_nil_r, <- app_assoc; reflexivity).
  assert (Eka' : ka = length (c_locals c3 ++ [I64; I64])) by (rewrite length_app; cbn; lia).
  (* lo *)
  apply wp_app. apply (full_run0 _ _ _ _ _ _ _ _ _ M F G rho s st hp cE a0 b0 _ Flo He1 Hi).
  intros s1 hp1 vlo wslo T1 Gr1 Elo R1. apply fsY_rflat in R1.
  apply (rflat_sub _ _ _ _ _ _ Su1) in R1. apply rflat_YI in R1 as [l [-> [-> Hl]]]. cbn [rev app].
  destruct (Tlo _ T1) as [w1 [Ew1 Tw1]].
  apply (wp_lset' M _ klo _ s1 st _ (V64 (wrap I64 l)) w1 Ew1 ltac:(rewrite Tw1; reflexivity)).
  assert (T1' : map typeof (s_locals (setl s1 klo (V64 (wrap I64 l)))) = c_locals cE)
    by (apply (typeof_setl' _ _ _ w1); [exact Ew1 | rewrite Tw1; reflexivity | exact T1]).
  assert (Gr1' : grown n0 hp s hp1 (setl s1 klo (V64 (wrap I64 l)))) by (apply (grown_then_setl _ _ _ _ _ _ _ w1 Gr1); [lia | exact Ew1]).
  assert (K1 : lv (setl s1 klo (V64 (wrap I64 l))) klo (V64 (wrap I64 l))) by (eapply lv_setl_same; exact Ew1).
  pose proof (fpre_after _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hi L01 T1' Gr1') as Hi1.
  (* hi *)
  apply wp_app. apply (full_run _ _ _ _ _ _ _ _ _ M F G rho _ st hp1 cE a0 b0 _ Fhi He2 Hi1 Wchi).
  intros s2 hp2 vhi wshi T2 Gr2 Ab2 Ehi R2. apply fsY_rflat in R2.
  apply (rflat_sub _ _ _ _ _ _ Su2) in R2. apply rflat_YI in R2 as [h [-> [-> Hh]]]. cbn [rev app].
  assert (K2 : lv s2 klo (V64 (wrap I64 l))) by (eapply above_lv; [exact Ab2 | lia | exact K1]).
  destruct (Tkk _ T2) as [w2 [Ew2 Tw2]].
  apply (wp_lset' M _ kk _ s2 st _ (V64 (wrap I64 h)) w2 Ew2 ltac:(rewrite Tw2; reflexivity)).
  assert (T2' : map typeof (s_locals (setl s2 kk (V64 (wrap I64 h)))) = c_locals cE)
    by (apply (typeof_setl' _ _ _ w2); [exact Ew2 | rewrite Tw2; reflexivity | exact T2]).
  assert (Gr2' : grown n0 hp s hp2 (setl s2 kk (V64 (wrap I64 h)))).
  { apply (grown_trans n0 (length (c_locals c1)) _ _ _ _ _ _ ltac:(lia) Gr1').
    apply (grown_then_setl _ _ _ _ _ _ _ w2 Gr2); [lia | exact Ew2]. }
  assert (K2' : lv (setl s2 kk (V64 (wrap I64 h))) klo (V64 (wrap I64 l)))
    by (apply lv_setl_ne; [exact K2 | lia | eapply lv_length; exact Ew2]).
  assert (H2' : lv (setl s2 kk (V64 (wrap I64 h))) kk (V64 (wrap I64 h))) by (eapply lv_setl_same; exact Ew2).
  pose proof (fpre_after _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hi (Nat.le_trans _ _ _ L01 L12) T2' Gr2') as Hi2.
  (* i *)
  apply wp_app. apply (full_run _ _ _ _ _ _ _ _ _ M F G rho _ st hp2 cE a0 b0 _ Fi He3 Hi2 Wci).
  intros s3 hp3 vi wsi T3 Gr3 Ab3 Ei R3.
  apply (fsY_sub _ _ _ _ _ _ _ _ Su3) in R3.
  assert (K3 : lv s3 klo (V64 (wrap I64 l))) by (eapply above_lv; [exact Ab3 | lia | exact K2']).
  assert (H3 : lv s3 kk (V64 (wrap I64 h))) by (eapply above_lv; [exact Ab3 | lia | exact H2']).
  assert (Gr3' : grown n0 hp s hp3 s3) by (apply (grown_trans n0 (length (c_locals c2)) _ _ _ _ _ _ ltac:(lia) Gr2' Gr3)).
  apply wp_app. rewrite Eka'.
  apply (wp_store_accF M _ a0 b0 c6 cE _ ta [] wsi vi s3 st hp3 _ T3 He6 Lka R3).
  rewrite <- Eka'. intros ls4 T4 O4 G4. cbv beta.
  rewrite (app_assoc cb).
  change (IBlock None [ILoop None ?b1]) with (loop b1).
  apply (wp_range_loop M kk klo l h (cb ++ set_vars ka (nflat ta))
           (fun j s' => exists acc hp', range_go G rho b h vi j = Some acc /\
              map typeof (s_locals s') = c_locals cE /\ grown n0 hp s hp' s' /\
              gfl a0 b0 (mem_bytes (s_mem s')) hp' (s_locals s') ta ka acc)
           F (with_locals s3 ls4) st (get_vars ka (nflat ta)) _ Hl Hh ltac:(lia)).
  - (* one round *)
    intros F' j s' Hj [acc [hp' [Er [Ts [Grs Gls]]]]] Hk' Hlo'.
    set (idx := h - Z.of_nat (S j)).
    assert (Ri : in_range idx = true) by (apply (in_range_between l h); [exact Hl | exact Hh | unfold idx; lia]).
    set (s'' := setl s' kk (V64 (wrap I64 idx))).
    assert (Ts'' : map typeof (s_locals s'') = c_locals cE) by (apply (typeof_setl' _ _ _ _ _ Hk'); [reflexivity | exact Ts]).
    assert (Gr'' : grown n0 hp s hp' s'') by (eapply grown_then_setl; [exact Grs | lia | exact Hk']).
    assert (Hb0 : fpre a0 b0 L db M cE Gs Rs G rho n0 hp' s'')
      by (eapply (fpre_after _ _ _ _ _ _ _ _ _ _ n0); [exact Hi | lia | exact Ts'' | exact Gr'']).
    assert (Gacc : gfl a0 b0 (mem_bytes (s_mem s'')) hp' (s_locals s'') ta ka acc).
    { apply (gfl_frame _ _ _ _ (s_locals s')); [exact Gls |]. intros i0 Hi0. unfold s'', setl. cbn [s_locals with_locals].
      apply nth_error_lset1_other; [eapply lv_length; exact Hk' | lia]. }
    assert (Gidx : gfl a0 b0 (mem_bytes (s_mem s'')) hp' (s_locals s'') YI kk (GI idx))
      by (apply gfl_YI; [exact Ri | exact (lv_setl_same s' kk (V64 (wrap I64 idx)) _ Hk')]).
    assert (Hib : fpre a0 b0 L db M cE Gs ((YI, kk) :: (ta, ka) :: Rs) G (GI idx :: acc :: rho) (length (c_locals c6)) hp' s'').
    { apply (fpre_cons _ _ _ _ _ _ _ _ _ _ (length (c_locals c6))); [| exact Gidx | unfold nflat; cbn; lia | lia].
      apply (fpre_cons _ _ _ _ _ _ _ _ _ _ n0); [exact Hb0 | exact Gacc | lia | lia]. }
    apply wp_app. eapply wp_mono; [| apply (Fb M F' G (GI idx :: acc :: rho) s'' [] hp' cE a0 b0 He Hib)].
    intros s5 st5 [T5 [hp5 [Gr5 [vb [wsb [Evb [-> Rb]]]]]]].
    apply (fsY_sub _ _ _ _ _ _ _ _ Su4) in Rb.
    rewrite Eka'. apply (wp_store_accF M _ a0 b0 c6 cE _ ta [] wsb vb s5 [] hp5 _ T5 He6 Lka Rb).
    rewrite <- Eka'. intros ls6 T6 O6 G6. cbv beta.
    assert (F5 : frame (length (c_locals c6)) (s_locals s'') (s_locals s5)) by exact (proj1 Gr5).
    split; [| split].
    + exists vb, hp5. split; [cbn [range_go]; rewrite Er; exact Evb |].
      split; [cbn [s_locals with_locals]; rewrite T6; exact T5 |].
      split; [| exact G6].
      apply grown_then_locals; [| intros i0 Hi0; apply O6; lia].
      exact (grown_trans n0 (length (c_locals c6)) _ _ _ _ _ _ ltac:(lia) Gr'' Gr5).
    + unfold lv. cbn [s_locals with_locals]. rewrite O6 by lia. rewrite F5 by lia.
      exact (lv_setl_same s' kk (V64 (wrap I64 idx)) _ Hk').
    + unfold lv. cbn [s_locals with_locals]. rewrite O6 by lia. rewrite F5 by lia.
      apply lv_setl_ne; [exact Hlo' | lia | eapply lv_length; exact Hk'].
  - (* before the first round *)
    exists vi, hp3. split; [reflexivity |]. split; [cbn [s_locals with_locals]; rewrite T4; exact T3 |].
    split; [| exact G4]. apply grown_then_locals; [exact Gr3' | intros i0 Hi0; apply O4; lia].
  - unfold lv. cbn [s_locals with_locals]. rewrite O4 by lia. exact H3.
  - unfold lv. cbn [s_locals with_locals]. rewrite O4 by lia. exact K3.
  - (* after the last round *)
    intros sf [acc [hpf [Er [Tf [Grf Gf]]]]].
    apply (wp_get_endF M _ a0 b0 G rho _ ta _ n0 hp s st ka hpf sf acc Tf Grf Gf).
    rewrite geval_range, Elo, Ehi, Ei. exact Er.
Qed.

Print Assumptions range_gen_simF.
