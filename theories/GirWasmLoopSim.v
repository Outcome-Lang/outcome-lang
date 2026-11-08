(** * The loops of [cexp] as [sim] cases

    Each lemma here has the shape of a case of [GirWasmSim.sim_ok]: from
    [sim] of the sub-expressions (the induction hypotheses) and the
    compiler's result for the construct, [sim] of the construct. The loops
    themselves are read by [GirWasmLoop]'s counter loops ([wp_range_loop],
    [wp_down_loop], [wp_up_loop], [wp_while_loop]) with an invariant that
    says the accumulator's locals hold GIR's loop value after [j] rounds.

    [cexp] sets a loop's own locals between operands (e.g. [clo ++
    [ILocalSet klo] ++ chi]); [sim] only keeps the locals below the
    counter at the start, so the later operand's code is also asked to
    write only below its final counter ([wbelow], [wp_above]): every local
    it writes is one of its own fresh locals, which lie below the loop's. *)

From Stdlib Require Import ZArith NArith List Bool Lia.
From OC Require Import Types Order Expr Plan Gir WasmSub GirWasm GirWasmAlloc GirWasmProof GirWasmFrag GirWasmSim GirWasmLoop.
Import ListNotations.

Local Open Scope Z_scope.

(** ** Locals *)

Lemma frame_setl : forall n s k v w, (n <= k)%nat -> lv s k w -> frame n (s_locals s) (s_locals (setl s k v)).
Proof.
  intros n s k v w L H. unfold setl. cbn [s_locals with_locals].
  apply frame_lset; [exact L | apply nth_error_Some; unfold lv in H; congruence].
Qed.

Lemma typeof_setl : forall s k v w, lv s k w -> typeof w = typeof v ->
  map typeof (s_locals (setl s k v)) = map typeof (s_locals s).
Proof. intros s k v w H T. unfold setl. cbn [s_locals with_locals]. eapply typeof_lset; eauto. Qed.

Lemma grown_setl : forall n hp s k v w, arena (s_globals s) (s_mem s) hp -> (n <= k)%nat -> lv s k w ->
  grown n hp s hp (setl s k v).
Proof. intros. unfold setl. apply grown_locals; [assumption |]. eapply (frame_setl n s k v w); eauto. Qed.

Lemma typeof_setl' : forall s k v w cF, lv s k w -> typeof w = typeof v -> map typeof (s_locals s) = cF ->
  map typeof (s_locals (setl s k v)) = cF.
Proof. intros. erewrite typeof_setl; eauto. Qed.

Lemma grown_arena : forall n hp s hp1 s1, grown n hp s hp1 s1 -> arena (s_globals s1) (s_mem s1) hp1.
Proof. intros n hp s hp1 s1 G. apply G. Qed.

Lemma grown_then_setl : forall n hp s hp1 s1 k v w, grown n hp s hp1 s1 -> (n <= k)%nat -> lv s1 k w ->
  grown n hp s hp1 (setl s1 k v).
Proof.
  intros n hp s hp1 s1 k v w G L H. eapply (grown_trans n n); [lia | exact G |].
  apply (grown_setl n hp1 s1 k v w); [exact (grown_arena _ _ _ _ _ G) | exact L | exact H].
Qed.

Lemma grown_then_locals : forall n hp s hp1 s1 ls', grown n hp s hp1 s1 -> frame n (s_locals s1) ls' ->
  grown n hp s hp1 (with_locals s1 ls').
Proof.
  intros n hp s hp1 s1 ls' G F. eapply (grown_trans n n); [lia | exact G |].
  apply grown_locals; [exact (grown_arena _ _ _ _ _ G) | exact F].
Qed.

Lemma above_lv : forall n s s' k v, above n s s' -> (n <= k)%nat -> lv s k v -> lv s' k v.
Proof. intros n s s' k v A L H. unfold lv in *. rewrite A by exact L. exact H. Qed.

Lemma lv_frame : forall n s s' k v, frame n (s_locals s) (s_locals s') -> (k < n)%nat -> lv s k v -> lv s' k v.
Proof. intros n s s' k v F L H. unfold lv in *. rewrite F by exact L. exact H. Qed.

Lemma lv_setl_ne : forall s k v i u, lv s i u -> i <> k -> (k < length (s_locals s))%nat -> lv (setl s k v) i u.
Proof.
  intros s k v i u H D Hk. unfold lv, setl in *. cbn [s_locals with_locals].
  rewrite nth_error_lset1_other; [exact H | exact Hk | exact D].
Qed.

Lemma lv_length : forall s k v, lv s k v -> (k < length (s_locals s))%nat.
Proof. intros s k v H. apply nth_error_Some. unfold lv in H. congruence. Qed.

(** A local of the final function, by the compiler's state that made it. *)
Lemma loc_at : forall ls c cE k ty, map typeof ls = c_locals cE -> ext c cE -> nth_error (c_locals c) k = Some ty ->
  exists w, nth_error ls k = Some w /\ typeof w = ty.
Proof.
  intros ls c cE k ty Hm [[a Ea] _] Hk.
  assert (E : nth_error (map typeof ls) k = Some ty)
    by (rewrite Hm, Ea, nth_error_app1; [exact Hk | apply nth_error_Some; congruence]).
  rewrite nth_error_map in E. destruct (nth_error ls k) as [w|]; [| discriminate]. injection E as <-. eauto.
Qed.

Lemma slice_at : forall ls c cE pre x post, map typeof ls = c_locals cE -> ext c cE -> c_locals c = pre ++ x ++ post ->
  (length pre + length x <= length ls)%nat /\ map typeof (lslice ls (length pre) (length x)) = x.
Proof.
  intros ls c cE pre x post Hm [[a Ea] _] Hc.
  pose proof (fresh_types ls (mk_cst pre [] []) x (post ++ a)) as H. cbn [c_locals] in H. apply H.
  rewrite Hm, Ea, Hc, <- !app_assoc. reflexivity.
Qed.

Lemma gloc_frame : forall m lim ls ls' t k v, gloc m lim ls t k v ->
  (forall i, (k <= i < k + nflat t)%nat -> nth_error ls' i = nth_error ls i) -> gloc m lim ls' t k v.
Proof.
  intros m lim ls ls' t k v H F. unfold gloc in *. rewrite (lslice_ext ls' ls); [exact H |].
  intros i Hi. apply F. lia.
Qed.

Lemma gloc_YI : forall m lim ls k n, in_range n = true -> nth_error ls k = Some (V64 (wrap I64 n)) ->
  gloc m lim ls YI k (GI n).
Proof.
  intros m lim ls k n R E. unfold gloc, nflat, lslice. cbn [flat length].
  rewrite (skipn_nth_error _ _ _ E). cbn. auto.
Qed.

Lemma rflat_sub : forall a b m lim ws v, sub a b = true -> rflat m lim a ws v -> rflat m lim b ws v.
Proof. intros a b m lim ws v S H. eapply rflat_join; [apply sub_join; exact S | exact H]. Qed.

(** ** The invariant, one more local *)

Lemma minv_cons : forall L db M cE Gs Rs G rho n n' hp s t k v,
  minv L db M cE Gs Rs G rho n hp s -> gloc (mem_bytes (s_mem s)) hp (s_locals s) t k v ->
  (k + nflat t <= n')%nat -> (n <= n')%nat -> minv L db M cE Gs ((t, k) :: Rs) G (v :: rho) n' hp s.
Proof.
  intros L db M cE Gs Rs G rho n n' hp s t k v [Hmo [Ht [A [Hd [HG [HR [BG BR]]]]]]] Hl Lk Ln.
  split; [exact Hmo |]. split; [exact Ht |]. split; [exact A |]. split; [exact Hd |]. split; [exact HG |].
  split; [constructor; [exact Hl | exact HR] |]. split; [eapply mbound_mono; eauto |].
  constructor; [cbn; exact Lk | eapply mbound_mono; eauto].
Qed.

(** ** Running a sub-expression *)

Lemma sim_run0 : forall L db Gs Rs e c t code c' M F G rho s st hp cE (Q : state -> list val -> Prop),
  sim L db Gs Rs e c t code c' -> ext c' cE -> minv L db M cE Gs Rs G rho (length (c_locals c)) hp s ->
  (forall s1 hp1 v ws, map typeof (s_locals s1) = c_locals cE -> grown (length (c_locals c)) hp s hp1 s1 ->
     geval G rho e = Some v -> rflat (mem_bytes (s_mem s1)) hp1 t ws v -> Q s1 (rev ws ++ st)) ->
  wp M (exec F M) code s st Q.
Proof.
  intros L db Gs Rs e c t code c' M F G rho s st hp cE Q [_ W] He Hi HQ.
  eapply wp_mono; [| apply (W M F G rho s st hp cE He Hi)].
  intros s1 st1 [Ht [hp1 [Gr [v [ws [Ev [-> Rv]]]]]]]. eapply HQ; eauto.
Qed.

(** The same, with the locals from the operand's final counter on kept. *)
Lemma sim_run : forall L db Gs Rs e c t code c' M F G rho s st hp cE (Q : state -> list val -> Prop),
  sim L db Gs Rs e c t code c' -> ext c' cE -> minv L db M cE Gs Rs G rho (length (c_locals c)) hp s ->
  forallb (wbelow (length (c_locals c'))) code = true ->
  (forall s1 hp1 v ws, map typeof (s_locals s1) = c_locals cE -> grown (length (c_locals c)) hp s hp1 s1 ->
     above (length (c_locals c')) s s1 ->
     geval G rho e = Some v -> rflat (mem_bytes (s_mem s1)) hp1 t ws v -> Q s1 (rev ws ++ st)) ->
  wp M (exec F M) code s st Q.
Proof.
  intros L db Gs Rs e c t code c' M F G rho s st hp cE Q [_ W] He Hi Hw HQ.
  eapply wp_mono; [| apply (wp_above M F _ code s st _ Hw (W M F G rho s st hp cE He Hi))].
  intros s1 st1 [[Ht [hp1 [Gr [v [ws [Ev [-> Rv]]]]]]] Ab]. eapply HQ; eauto.
Qed.

(** The loop's value, from the accumulator's locals. *)
Lemma wp_get_end : forall M run G rho e t cF n hp s st k hp' s' v,
  map typeof (s_locals s') = cF -> grown n hp s hp' s' -> gloc (mem_bytes (s_mem s')) hp' (s_locals s') t k v ->
  geval G rho e = Some v -> wp M run (get_vars k (nflat t)) s' st (mpost G rho e t cF n hp s st).
Proof.
  intros M run G rho e t cF n hp s st k hp' s' v Ht Gr Hl Ev. unfold gloc in Hl.
  rewrite <- (app_nil_r (get_vars k (nflat t))). apply wp_get_slice; [exact (rflat_length _ _ _ _ _ Hl) |].
  apply wp_nil. split; [exact Ht |]. exists hp'. split; [exact Gr |].
  exists v, (lslice (s_locals s') k (nflat t)). auto.
Qed.

(** A value of type [t] popped into the accumulator's locals [ka ..]. *)
Lemma wp_store_acc : forall M run c cE pre t post ws v s st hp (P : state -> list val -> Prop),
  map typeof (s_locals s) = c_locals cE -> ext c cE -> c_locals c = pre ++ flat t ++ post ->
  rflat (mem_bytes (s_mem s)) hp t ws v ->
  (forall ls', map typeof ls' = map typeof (s_locals s) ->
     (forall i, (i < length pre \/ length pre + nflat t <= i)%nat -> nth_error ls' i = nth_error (s_locals s) i) ->
     gloc (mem_bytes (s_mem s)) hp ls' t (length pre) v -> P (with_locals s ls') st) ->
  wp M run (set_vars (length pre) (nflat t)) s (rev ws ++ st) P.
Proof.
  intros M run c cE pre t post ws v s st hp P Ht He Hc R HP.
  destruct (slice_at (s_locals s) c cE pre (flat t) post Ht He Hc) as [Lk Tk].
  apply (wp_bind M run (nflat t) (length pre) ws s st);
    [exact (rflat_length _ _ _ _ _ R) | exact Lk | unfold nflat; rewrite Tk; symmetry; exact (rflat_shape _ _ _ _ _ R) |].
  intros ls' T O S. apply HP; [exact T | exact O |]. unfold gloc. rewrite S. exact R.
Qed.

(** ** [XRange]'s general loop *)

Lemma range_gen_sim : forall L db Gs Rs lo hi i b c c1 c2 c3 c6 c7 tlo thi ti ta tb clo chi ci cb klo kk ka,
  klo = length (c_locals c3) -> kk = S klo -> ka = S kk ->
  sim L db Gs Rs lo c tlo clo c1 -> sim L db Gs Rs hi c1 thi chi c2 -> sim L db Gs Rs i c2 ti ci c3 ->
  forallb (wbelow (length (c_locals c2))) chi = true -> forallb (wbelow (length (c_locals c3))) ci = true ->
  ext c3 c6 -> c_locals c6 = c_locals c3 ++ [I64; I64] ++ flat ta ->
  sim L db Gs ((YI, kk) :: (ta, ka) :: Rs) b c6 tb cb c7 ->
  sub tlo YI = true -> sub thi YI = true -> sub ti ta = true -> sub tb ta = true ->
  sim L db Gs Rs (XRange lo hi i b) c ta
    (clo ++ [ILocalSet klo] ++ chi ++ [ILocalSet kk] ++ ci ++ set_vars ka (nflat ta) ++
     [IBlock None [ILoop None (
        [ILocalGet kk; ILocalGet klo; IRel I64 RLeS; IBrIf 1;
         ILocalGet kk; IConst I64 1; IBin I64 BSub; ILocalSet kk] ++
        cb ++ set_vars ka (nflat ta) ++ [IBr 0])]] ++
     get_vars ka (nflat ta)) c7.
Proof.
  intros L db Gs Rs lo hi i b c c1 c2 c3 c6 c7 tlo thi ti ta tb clo chi ci cb klo kk ka Eklo Ekk Eka
    Slo Shi Si Wchi Wci X36 L6 Sb Su1 Su2 Su3 Su4.
  pose proof (proj1 Slo) as X1. pose proof (proj1 Shi) as X2. pose proof (proj1 Si) as X3. pose proof (proj1 Sb) as X7.
  split; [eapply ext_trans; [exact X1 | eapply ext_trans; [exact X2 | eapply ext_trans; [exact X3 | eapply ext_trans; [exact X36 | exact X7]]]] |].
  intros M F G rho s st hp cE He Hi.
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
  apply wp_app. apply (sim_run0 _ _ _ _ _ _ _ _ _ M F G rho s st hp cE _ Slo He1 Hi).
  intros s1 hp1 vlo wslo T1 Gr1 Elo R1.
  apply (rflat_sub _ _ _ _ _ _ Su1) in R1. apply rflat_YI in R1 as [l [-> [-> Hl]]]. cbn [rev app].
  destruct (Tlo _ T1) as [w1 [Ew1 Tw1]].
  apply (wp_lset' M _ klo _ s1 st _ (V64 (wrap I64 l)) w1 Ew1 ltac:(rewrite Tw1; reflexivity)).
  assert (T1' : map typeof (s_locals (setl s1 klo (V64 (wrap I64 l)))) = c_locals cE)
    by (apply (typeof_setl' _ _ _ w1); [exact Ew1 | rewrite Tw1; reflexivity | exact T1]).
  assert (Gr1' : grown n0 hp s hp1 (setl s1 klo (V64 (wrap I64 l)))) by (apply (grown_then_setl _ _ _ _ _ _ _ w1 Gr1); [lia | exact Ew1]).
  assert (K1 : lv (setl s1 klo (V64 (wrap I64 l))) klo (V64 (wrap I64 l))) by (eapply lv_setl_same; exact Ew1).
  pose proof (minv_after _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hi L01 T1' Gr1') as Hi1.
  (* hi *)
  apply wp_app. apply (sim_run _ _ _ _ _ _ _ _ _ M F G rho _ st hp1 cE _ Shi He2 Hi1 Wchi).
  intros s2 hp2 vhi wshi T2 Gr2 Ab2 Ehi R2.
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
  pose proof (minv_after _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hi (Nat.le_trans _ _ _ L01 L12) T2' Gr2') as Hi2.
  (* i *)
  apply wp_app. apply (sim_run _ _ _ _ _ _ _ _ _ M F G rho _ st hp2 cE _ Si He3 Hi2 Wci).
  intros s3 hp3 vi wsi T3 Gr3 Ab3 Ei R3.
  apply (rflat_sub _ _ _ _ _ _ Su3) in R3.
  assert (K3 : lv s3 klo (V64 (wrap I64 l))) by (eapply above_lv; [exact Ab3 | lia | exact K2']).
  assert (H3 : lv s3 kk (V64 (wrap I64 h))) by (eapply above_lv; [exact Ab3 | lia | exact H2']).
  assert (Gr3' : grown n0 hp s hp3 s3) by (apply (grown_trans n0 (length (c_locals c2)) _ _ _ _ _ _ ltac:(lia) Gr2' Gr3)).
  apply wp_app. rewrite Eka'.
  apply (wp_store_acc M _ c6 cE _ ta [] wsi vi s3 st hp3 _ T3 He6 Lka R3).
  rewrite <- Eka'. intros ls4 T4 O4 G4. cbv beta.
  rewrite (app_assoc cb).
  change (IBlock None [ILoop None ?b0]) with (loop b0).
  apply (wp_range_loop M kk klo l h (cb ++ set_vars ka (nflat ta))
           (fun j s' => exists acc hp', range_go G rho b h vi j = Some acc /\
              map typeof (s_locals s') = c_locals cE /\ grown n0 hp s hp' s' /\
              gloc (mem_bytes (s_mem s')) hp' (s_locals s') ta ka acc)
           F (with_locals s3 ls4) st (get_vars ka (nflat ta)) _ Hl Hh ltac:(lia)).
  - (* one round *)
    intros F' j s' Hj [acc [hp' [Er [Ts [Grs Gls]]]]] Hk' Hlo'.
    set (idx := h - Z.of_nat (S j)).
    assert (Ri : in_range idx = true) by (apply (in_range_between l h); [exact Hl | exact Hh | unfold idx; lia]).
    set (s'' := setl s' kk (V64 (wrap I64 idx))).
    assert (Ts'' : map typeof (s_locals s'') = c_locals cE) by (apply (typeof_setl' _ _ _ _ _ Hk'); [reflexivity | exact Ts]).
    assert (Gr'' : grown n0 hp s hp' s'') by (eapply grown_then_setl; [exact Grs | lia | exact Hk']).
    assert (Hb0 : minv L db M cE Gs Rs G rho n0 hp' s'') by (eapply minv_after; [exact Hi | lia | exact Ts'' | exact Gr'']).
    assert (Gacc : gloc (mem_bytes (s_mem s'')) hp' (s_locals s'') ta ka acc).
    { apply (gloc_frame _ _ (s_locals s')); [exact Gls |]. intros i0 Hi0. unfold s'', setl. cbn [s_locals with_locals].
      apply nth_error_lset1_other; [eapply lv_length; exact Hk' | lia]. }
    assert (Gidx : gloc (mem_bytes (s_mem s'')) hp' (s_locals s'') YI kk (GI idx))
      by (apply gloc_YI; [exact Ri | exact (lv_setl_same s' kk (V64 (wrap I64 idx)) _ Hk')]).
    assert (Hib : minv L db M cE Gs ((YI, kk) :: (ta, ka) :: Rs) G (GI idx :: acc :: rho) (length (c_locals c6)) hp' s'').
    { apply (minv_cons _ _ _ _ _ _ _ _ (length (c_locals c6))); [| exact Gidx | unfold nflat; cbn; lia | lia].
      apply (minv_cons _ _ _ _ _ _ _ _ n0); [exact Hb0 | exact Gacc | lia | lia]. }
    apply wp_app. eapply wp_mono; [| apply (proj2 Sb M F' G (GI idx :: acc :: rho) s'' [] hp' cE He Hib)].
    intros s5 st5 [T5 [hp5 [Gr5 [vb [wsb [Evb [-> Rb]]]]]]].
    apply (rflat_sub _ _ _ _ _ _ Su4) in Rb.
    rewrite Eka'. apply (wp_store_acc M _ c6 cE _ ta [] wsb vb s5 [] hp5 _ T5 He6 Lka Rb).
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
    apply (wp_get_end M _ G rho _ ta _ n0 hp s st ka hpf sf acc Tf Grf Gf).
    rewrite geval_range, Elo, Ehi, Ei. exact Er.
Qed.

Print Assumptions range_gen_sim.

Lemma gloc_after : forall m m' lim lim' ls ls' n t k v, gloc m lim ls t k v -> frame n ls ls' ->
  (k + nflat t <= n)%nat -> mono m m' lim lim' -> gloc m' lim' ls' t k v.
Proof.
  intros m m' lim lim' ls ls' n t k v H F L Hm. unfold gloc in *.
  rewrite (lslice_frame n ls ls') by assumption. eapply rflat_mono; eauto.
Qed.

(** ** [XWhile]

    The literal bound [n] (local [kn], i64) counts the rounds left; the
    loop traps when it runs out (GIR's bail). The accumulator's locals
    [ks ..] hold the state; after [j] rounds, GIR's remaining loop from it
    has the whole loop's value. *)

Lemma while_gen_sim : forall L db Gs Rs en e0 ec eb c c1 c2 c4 c5 c6 tn ts ta tc tb cn cs cc cb kn ks,
  kn = length (c_locals c2) -> ks = S kn ->
  sim L db Gs Rs en c tn cn c1 -> sim L db Gs Rs e0 c1 ts cs c2 ->
  forallb (wbelow (length (c_locals c2))) cs = true ->
  ext c2 c4 -> c_locals c4 = c_locals c2 ++ [I64] ++ flat ta ->
  sim L db Gs ((ta, ks) :: Rs) ec c4 tc cc c5 -> sim L db Gs ((ta, ks) :: Rs) eb c5 tb cb c6 ->
  sub tn YI = true -> sub ts ta = true -> sub tb ta = true -> sub tc YB = true ->
  sim L db Gs Rs (XWhile en e0 ec eb) c ta
    (cn ++ [ILocalSet kn] ++ cs ++ set_vars ks (nflat ta) ++
     [IBlock None [ILoop None (
        [ILocalGet kn; IConst I64 0; IRel I64 RLeS; IIf None [IUnreachable] []] ++
        cc ++ [IEqz I32; IBrIf 1] ++
        cb ++ set_vars ks (nflat ta) ++
        [ILocalGet kn; IConst I64 1; IBin I64 BSub; ILocalSet kn; IBr 0])]] ++
     get_vars ks (nflat ta)) c6.
Proof.
  intros L db Gs Rs en e0 ec eb c c1 c2 c4 c5 c6 tn ts ta tc tb cn cs cc cb kn ks Ekn Eks
    Sn S0 Ws X24 L4 Sc Sb Su1 Su2 Su3 Su4.
  pose proof (proj1 Sn) as X1. pose proof (proj1 S0) as X2. pose proof (proj1 Sc) as X5. pose proof (proj1 Sb) as X6.
  split; [eapply ext_trans; [exact X1 | eapply ext_trans; [exact X2 | eapply ext_trans; [exact X24 | eapply ext_trans; [exact X5 | exact X6]]]] |].
  intros M F G rho s st hp cE He Hi.
  assert (He5 : ext c5 cE) by (eapply ext_trans; [exact X6 | exact He]).
  assert (He4 : ext c4 cE) by (eapply ext_trans; [exact X5 | exact He5]).
  assert (He2 : ext c2 cE) by (eapply ext_trans; [exact X24 | exact He4]).
  assert (He1 : ext c1 cE) by (eapply ext_trans; [exact X2 | exact He2]).
  assert (L01 : (length (c_locals c) <= length (c_locals c1))%nat) by (apply ext_length, X1).
  assert (L12 : (length (c_locals c1) <= length (c_locals c2))%nat) by (apply ext_length, X2).
  assert (L45 : (length (c_locals c4) <= length (c_locals c5))%nat) by (apply ext_length, X5).
  assert (L4' : length (c_locals c4) = (ks + nflat ta)%nat) by (rewrite L4, !length_app; unfold nflat; cbn; lia).
  set (n0 := length (c_locals c)) in *.
  assert (Tkn : forall ls, map typeof ls = c_locals cE -> exists w, nth_error ls kn = Some w /\ typeof w = I64).
  { intros ls T. apply (loc_at ls c4 cE kn I64 T He4). rewrite L4, Ekn, nth_error_app2, Nat.sub_diag by lia. reflexivity. }
  assert (Lks : c_locals c4 = (c_locals c2 ++ [I64]) ++ flat ta ++ []) by (rewrite L4, app_nil_r, <- app_assoc; reflexivity).
  assert (Eks' : ks = length (c_locals c2 ++ [I64])) by (rewrite length_app; cbn; lia).
  (* the bound *)
  apply wp_app. apply (sim_run0 _ _ _ _ _ _ _ _ _ M F G rho s st hp cE _ Sn He1 Hi).
  intros s1 hp1 vn wsn T1 Gr1 En R1.
  apply (rflat_sub _ _ _ _ _ _ Su1) in R1. apply rflat_YI in R1 as [Kb [-> [-> HK]]]. cbn [rev app].
  destruct (Tkn _ T1) as [w1 [Ew1 Tw1]].
  apply (wp_lset' M _ kn _ s1 st _ (V64 (wrap I64 Kb)) w1 Ew1 ltac:(rewrite Tw1; reflexivity)).
  assert (T1' : map typeof (s_locals (setl s1 kn (V64 (wrap I64 Kb)))) = c_locals cE)
    by (apply (typeof_setl' _ _ _ w1); [exact Ew1 | rewrite Tw1; reflexivity | exact T1]).
  assert (Gr1' : grown n0 hp s hp1 (setl s1 kn (V64 (wrap I64 Kb)))) by (eapply grown_then_setl; [exact Gr1 | lia | exact Ew1]).
  assert (K1 : lv (setl s1 kn (V64 (wrap I64 Kb))) kn (V64 (wrap I64 Kb))) by (eapply lv_setl_same; exact Ew1).
  pose proof (minv_after _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hi L01 T1' Gr1') as Hi1.
  (* the initial state *)
  apply wp_app. apply (sim_run _ _ _ _ _ _ _ _ _ M F G rho _ st hp1 cE _ S0 He2 Hi1 Ws).
  intros s2 hp2 v0 ws0 T2 Gr2 Ab2 E0 R2.
  apply (rflat_sub _ _ _ _ _ _ Su2) in R2.
  assert (K2 : lv s2 kn (V64 (wrap I64 Kb))) by (eapply above_lv; [exact Ab2 | lia | exact K1]).
  assert (Gr2' : grown n0 hp s hp2 s2) by (apply (grown_trans n0 (length (c_locals c1)) _ _ _ _ _ _ ltac:(lia) Gr1' Gr2)).
  apply wp_app. rewrite Eks'.
  apply (wp_store_acc M _ c4 cE _ ta [] ws0 v0 s2 st hp2 _ T2 He4 Lks R2).
  rewrite <- Eks'. intros ls3 T3 O3 G3. cbv beta.
  rewrite (app_assoc cb).
  change (IBlock None [ILoop None ?b0]) with (loop b0).
  set (N := Z.to_nat Kb).
  apply (wp_while_loop M kn Kb cc (cb ++ set_vars ks (nflat ta))
           (fun j s' => exists acc hp', while_go G rho ec eb (N - j) acc = while_go G rho ec eb N v0 /\
              map typeof (s_locals s') = c_locals cE /\ grown n0 hp s hp' s' /\
              gloc (mem_bytes (s_mem s')) hp' (s_locals s') ta ks acc)
           (fun j s' => exists acc hp', while_go G rho ec eb (N - j) acc = while_go G rho ec eb N v0 /\
              geval G (acc :: rho) ec = Some (GB false) /\
              map typeof (s_locals s') = c_locals cE /\ grown n0 hp s hp' s' /\
              gloc (mem_bytes (s_mem s')) hp' (s_locals s') ta ks acc)
           F (with_locals s2 ls3) st (get_vars ks (nflat ta)) _ HK).
  - (* one round *)
    intros F' j s' Hj [acc [hp' [Ew [Ts [Grs Gls]]]]] Hk'.
    assert (Hb0 : minv L db M cE Gs Rs G rho n0 hp' s') by (eapply minv_after; [exact Hi | lia | exact Ts | exact Grs]).
    assert (Hic : minv L db M cE Gs ((ta, ks) :: Rs) G (acc :: rho) (length (c_locals c4)) hp' s')
      by (apply (minv_cons _ _ _ _ _ _ _ _ n0); [exact Hb0 | exact Gls | lia | lia]).
    eapply wp_mono; [| apply (proj2 Sc M F' G (acc :: rho) s' [] hp' cE He5 Hic)].
    intros s1c st1 [T1c [hp1c [Gr1c [vc [wsc [Evc [-> Rc]]]]]]].
    apply (rflat_sub _ _ _ _ _ _ Su4) in Rc. apply rflat_YB in Rc as [bc [-> ->]].
    assert (Kc : lv s1c kn (V64 (wrap I64 (Kb - Z.of_nat j)))) by (eapply lv_frame; [exact (proj1 Gr1c) | lia | exact Hk']).
    exists bc. split; [reflexivity |]. split; [exact Kc |].
    destruct bc.
    + assert (Hib : minv L db M cE Gs ((ta, ks) :: Rs) G (acc :: rho) (length (c_locals c5)) hp1c s1c)
        by (eapply minv_after; [exact Hic | exact L45 | exact T1c | exact Gr1c]).
      apply wp_app. eapply wp_mono; [| apply (proj2 Sb M F' G (acc :: rho) s1c [] hp1c cE He Hib)].
      intros s2b st2 [T2b [hp2b [Gr2b [vb [wsb [Evb [-> Rb]]]]]]].
      apply (rflat_sub _ _ _ _ _ _ Su3) in Rb.
      rewrite Eks'. apply (wp_store_acc M _ c4 cE _ ta [] wsb vb s2b [] hp2b _ T2b He4 Lks Rb).
      rewrite <- Eks'. intros ls4 T4 O4 G4. cbv beta.
      assert (K4 : lv (with_locals s2b ls4) kn (V64 (wrap I64 (Kb - Z.of_nat j)))).
      { unfold lv. cbn [s_locals with_locals]. rewrite O4 by lia. eapply lv_frame; [exact (proj1 Gr2b) | lia | exact Kc]. }
      split; [exact K4 |].
      exists vb, hp2b. split.
      { rewrite <- Ew. replace (N - j)%nat with (S (N - S j)) by lia. cbn [while_go]. rewrite Evc, Evb. reflexivity. }
      split; [apply (typeof_setl' _ _ _ _ _ K4); [reflexivity | cbn [s_locals with_locals]; rewrite T4; exact T2b] |].
      split.
      * eapply grown_then_setl; [| lia | exact K4].
        apply grown_then_locals; [| intros i0 Hi0; apply O4; lia].
        apply (grown_trans n0 (length (c_locals c5)) _ _ _ _ _ _ ltac:(lia)
                 (grown_trans n0 (length (c_locals c4)) _ _ _ _ _ _ ltac:(lia) Grs Gr1c) Gr2b).
      * apply (gloc_frame _ _ ls4); [exact G4 |]. intros i0 Hi0. unfold setl. cbn [s_locals with_locals].
        apply nth_error_lset1_other; [eapply (lv_length (with_locals s2b ls4)); exact K4 | lia].
    + exists acc, hp1c. split; [exact Ew |]. split; [exact Evc |]. split; [exact T1c |].
      split; [exact (grown_trans n0 (length (c_locals c4)) _ _ _ _ _ _ ltac:(lia) Grs Gr1c) |].
      eapply gloc_after; [exact Gls | exact (proj1 Gr1c) | lia | exact (proj2 (proj2 (proj2 Gr1c)))].
  - (* before the first round *)
    exists v0, hp2. split; [rewrite Nat.sub_0_r; reflexivity |].
    split; [cbn [s_locals with_locals]; rewrite T3; exact T2 |].
    split; [| exact G3]. apply grown_then_locals; [exact Gr2' | intros i0 Hi0; apply O3; lia].
  - unfold lv. cbn [s_locals with_locals]. rewrite O3 by lia. exact K2.
  - (* the condition false at round [j] *)
    intros j sf Hj [acc [hpf [Ew [Ec [Tf [Grf Gf]]]]]].
    apply (wp_get_end M _ G rho _ ta _ n0 hp s st ks hpf sf acc Tf Grf Gf).
    rewrite geval_while, En, E0. fold N. rewrite <- Ew. replace (N - j)%nat with (S (N - S j)) by lia.
    cbn [while_go]. rewrite Ec. reflexivity.
Qed.

Print Assumptions while_gen_sim.
