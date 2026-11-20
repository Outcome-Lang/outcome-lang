(** * The footprint companion: variables, [let], [if], bail (item 8a, F1)

    [simFullR]: [sim] and [simR] in one, the form the construct proofs
    carry: from [fpreR] (the [minv], the region below the top, the data
    outside it, the environment [fenvR]) the run ends in [mpostR] ([mpost]
    with an [fsR] result). [sim_full] builds it from [sim] and [simR]
    ([wp_and]: one run); [full_simR] gives back [simR] ([grown] fixes the
    top, the stack the words). *)

From Stdlib Require Import ZArith NArith List Bool Lia.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Order Expr Plan Gir WasmSub GirWasm GirWasmAlloc GirWasmProof GirWasmFrag GirWasmMem
  GirWasmSim GirWasmFoot GirWasmRFoot.
Import ListNotations.

Local Open Scope N_scope.

Local Notation "'do' ' p <- a ; b" := (match a with Some p => b | None => None end)
  (at level 200, p pattern, a at level 100, b at level 200).

(** ** The combined form *)

Lemma arena_top : forall g m h1 h2, arena g m h1 -> arena g m h2 -> h1 = h2.
Proof. intros g m h1 h2 [g1 [E1 _]] [g2 [E2 _]]. rewrite E1 in E2. injection E2 as E _. lia. Qed.

Lemma fenvR_after : forall a b m m' lim lim' ls ls' n Es vs,
  fenvR a b m lim ls Es vs -> mbound n Es -> frame n ls ls' -> mono m m' lim lim' -> fenvR a b m' lim' ls' Es vs.
Proof.
  intros a b m m' lim lim' ls ls' n Es vs H B F Hm. induction H as [|e v Es vs He Hr IH]; constructor.
  - inversion B as [| ? ? Be _]; subst.
    rewrite (lslice_frame n ls ls') by assumption. eapply fsR_mono; eauto.
  - apply IH. inversion B; auto.
Qed.

Lemma fenvR_nth : forall a b m lim ls Es vs i e, fenvR a b m lim ls Es vs -> nth_error Es i = Some e ->
  exists v, nth_error vs i = Some v /\ fsR a b m lim (fst e) (lslice ls (snd e) (nflat (fst e))) v.
Proof.
  intros a b m lim ls Es vs i e H. revert i. induction H as [|e0 v Es vs He Hr IH]; intros [|i] E; cbn in E; try discriminate.
  - injection E as <-. exists v. auto.
  - apply IH. exact E.
Qed.

Definition fpreR (a b : N) (L : prim_lib) (db : N) (M : wmodule) (cE : cst) (Gs Rs : list (gty * nat)) (G rho : list gv)
    (n : nat) (hp : N) (s : state) : Prop :=
  minv L db M cE Gs Rs G rho n hp s /\ b <= hp /\ outs a b db (N.of_nat (length (c_data cE))) /\
  fenvR a b (mem_bytes (s_mem s)) hp (s_locals s) Gs G /\ fenvR a b (mem_bytes (s_mem s)) hp (s_locals s) Rs rho.

Definition mpostR (a b : N) (G rho : list gv) (e : ge) (t : gty) (cR : list vt) (n : nat) (hp : N) (s : state)
    (st : list val) (s' : state) (st' : list val) : Prop :=
  map typeof (s_locals s') = cR /\
  exists hp', grown n hp s hp' s' /\
  exists v ws, geval G rho e = Some v /\ st' = rev ws ++ st /\ fsR a b (mem_bytes (s_mem s')) hp' t ws v.

Definition simFullR (L : prim_lib) (db : N) (Gs Rs : list (gty * nat)) (e : ge) (c : cst) (t : gty) (code : list instr)
    (c' : cst) : Prop :=
  forall M F G rho s st hp cE a b, ext c' cE -> fpreR a b L db M cE Gs Rs G rho (length (c_locals c)) hp s ->
    wp M (exec F M) code s st (mpostR a b G rho e t (c_locals cE) (length (c_locals c)) hp s st).

Lemma mpostF_mpost : forall a b G rho e t cR n hp s st s' st',
  mpostR a b G rho e t cR n hp s st s' st' -> mpost G rho e t cR n hp s st s' st'.
Proof.
  intros a b G rho e t cR n hp s st s' st' [Ht [hp' [Gr [v [ws [Ev [Es H]]]]]]].
  split; [exact Ht |]. exists hp'. split; [exact Gr |]. exists v, ws. split; [exact Ev |]. split; [exact Es |].
  eapply fsR_rflat; eauto.
Qed.

Lemma sim_full : forall L db Gs Rs e c t code c', sim L db Gs Rs e c t code c' -> simR L db Gs Rs e c t code c' ->
  simFullR L db Gs Rs e c t code c'.
Proof.
  intros L db Gs Rs e c t code c' [_ W] WF M F G rho s st hp cE a b He [Hi [Hb [Hd [HG HR]]]].
  eapply wp_mono; [| apply wp_and; [apply (W M F G rho s st hp cE He Hi) | apply (WF M F G rho s st hp cE a b He Hi Hb Hd HG HR)]].
  intros s' st' [[Ht [hp' [Gr [v [ws [Ev [Est R]]]]]]] HF].
  split; [exact Ht |]. exists hp'. split; [exact Gr |]. exists v, ws. split; [exact Ev |]. split; [exact Est |].
  apply HF; assumption.
Qed.

Lemma rev_app_inj : forall (ws ws' st : list val), rev ws ++ st = rev ws' ++ st -> ws = ws'.
Proof.
  intros ws ws' st E. apply app_inv_tail in E.
  rewrite <- (rev_involutive ws), E, rev_involutive. reflexivity.
Qed.

Lemma full_simR : forall L db Gs Rs e c t code c', simFullR L db Gs Rs e c t code c' -> simR L db Gs Rs e c t code c'.
Proof.
  intros L db Gs Rs e c t code c' W M F G rho s st hp cE a b He Hi Hb Hd HG HR.
  eapply wp_mono; [| apply (W M F G rho s st hp cE a b He (conj Hi (conj Hb (conj Hd (conj HG HR)))))].
  intros s' st' [_ [hp1 [Gr1 [v1 [ws1 [Ev1 [Est1 HF1]]]]]]] hp' v ws Gr Est Ev _.
  assert (E1 : hp' = hp1) by exact (arena_top _ _ _ _ (proj1 (proj2 (proj2 Gr))) (proj1 (proj2 (proj2 Gr1)))).
  assert (E2 : ws = ws1) by (apply (rev_app_inj _ _ st); congruence).
  assert (E3 : v = v1) by congruence.
  subst. exact HF1.
Qed.

Lemma sime_f_full : forall L db e Gs Rs c t code c', sime_r L db e -> cexp L db Gs Rs e c = Some (t, code, c') ->
  simFullR L db Gs Rs e c t code c'.
Proof.
  intros L db e Gs Rs c t code c' [S SF] E. apply sim_full; [apply S, E | apply SF, E].
Qed.

Lemma fpreR_after : forall a b L db M cE Gs Rs G rho n n' hp s hp1 s1,
  fpreR a b L db M cE Gs Rs G rho n hp s -> (n <= n')%nat ->
  map typeof (s_locals s1) = c_locals cE -> grown n hp s hp1 s1 ->
  fpreR a b L db M cE Gs Rs G rho n' hp1 s1.
Proof.
  intros a b L db M cE Gs Rs G rho n n' hp s hp1 s1 [Hi [Hb [Hd [HG HR]]]] L1 Ht Gr.
  pose proof Hi as [_ [_ [_ [_ [_ [_ [BG BR]]]]]]].
  split; [eapply minv_after; eauto |].
  destruct Gr as [F [T [A Mo]]]. split; [destruct Mo; lia |]. split; [exact Hd |].
  split; eapply fenvR_after; eauto.
Qed.

Lemma fpreR_minv : forall a b L db M cE Gs Rs G rho n hp s, fpreR a b L db M cE Gs Rs G rho n hp s ->
  minv L db M cE Gs Rs G rho n hp s.
Proof. intros. apply H. Qed.

(** Binding a new local entry of the environment, as [minv_bind]. *)
Lemma fpreR_bind : forall a b L db M cE Gs Rs G rho n hp s t k v ls',
  fpreR a b L db M cE Gs Rs G rho n hp s -> (n <= k)%nat ->
  map typeof ls' = map typeof (s_locals s) -> frame k (s_locals s) ls' ->
  fsR a b (mem_bytes (s_mem s)) hp t (lslice ls' k (nflat t)) v ->
  fpreR a b L db M cE Gs ((t, k) :: Rs) G (v :: rho) (k + nflat t) hp (with_locals s ls').
Proof.
  intros a b L db M cE Gs Rs G rho n hp s t k v ls' [Hi [Hb [Hd [HG HR]]]] Lk T F Hl.
  pose proof Hi as [_ [_ [_ [_ [_ [_ [BG BR]]]]]]].
  split; [apply (minv_bind _ _ _ _ _ _ _ _ n); [exact Hi | exact Lk | exact T | exact F | unfold gloc; eapply fsR_rflat; eauto] |].
  split; [exact Hb |]. split; [exact Hd |]. cbn [s_mem s_locals with_locals].
  split; [eapply (fenvR_after _ _ _ _ _ _ _ _ k); [exact HG | eapply mbound_mono; [| exact BG]; lia | exact F | apply mono_refl] |].
  constructor; [exact Hl |].
  eapply (fenvR_after _ _ _ _ _ _ _ _ k); [exact HR | eapply mbound_mono; [| exact BR]; lia | exact F | apply mono_refl].
Qed.

(** ** Joins *)

Lemma join_list_flds_gen : forall (R : gty -> N -> gv -> Prop) xs ys zs b off l,
  Forall (fun x => forall y z a v, join x y = Some z -> R x a v ->
                   R z a v /\ msize z = msize x /\ galign z = galign x) xs ->
  join_list join xs ys = Some zs -> flds R xs b off l ->
  flds R zs b off l /\ fend zs off = fend xs off.
Proof.
  intros R xs. induction xs as [|x xs IH]; intros ys zs b off l Hf Hj Hl.
  - destruct ys; cbn in Hj; [| discriminate]. injection Hj as <-. destruct l; [| contradiction]. auto.
  - inversion Hf as [| ? ? Hx Hxs]; subst. destruct ys as [|y ys]; cbn in Hj; [discriminate |].
    destruct (join x y) as [z|] eqn:Ez; [| discriminate].
    destruct (join_list join xs ys) as [zs'|] eqn:Ezs; [| discriminate]. injection Hj as <-.
    destruct l as [|v l]; [contradiction |]. destruct Hl as [Hv Hl].
    destruct (Hx y z _ v Ez Hv) as [Hz [Sz Az]]. rewrite <- Sz, <- Az in Hl.
    destruct (IH ys zs' b _ l Hxs Ezs Hl) as [Hl' S']. cbn [flds]. split; [split; [rewrite Az; exact Hz | exact Hl'] |].
    unfold fend in *. cbn [fold_left]. rewrite S', Az, Sz. reflexivity.
Qed.

Lemma arr_join_gen : forall (Rx Rz : N -> gv -> Prop) sx sz lim p c l,
  (forall a v, Rx a v -> Rz a v /\ sz = sx) -> arr Rx sx lim p c l -> arr Rz sz lim p c l.
Proof.
  intros Rx Rz sx sz lim p c l HR [Hc [Hi He]].
  assert (Hsz : l = [] \/ sz = sx).
  { destruct l as [|v0 l]; [left; reflexivity | right]. destruct He as [H0 _]. apply (proj2 (HR _ _ H0)). }
  destruct Hsz as [-> | Hsz].
  - split; [exact Hc |]. cbn. split; [unfold inb in *; cbn in *; lia | exact I].
  - rewrite Hsz. split; [exact Hc |]. split; [exact Hi |]. eapply elems_mono; [| exact He].
    intros a' v' H'. apply (HR _ _ H').
Qed.

(** Joining a flat row changes nothing; a value of a non-flat type does
    not join into a flat row. *)
Lemma flat_fld_join : forall x y z, flat_fld x = true -> join x y = Some z -> z = x.
Proof.
  intros x y z Fx Hj. destruct x; cbn in Fx; try discriminate; destruct y; cbn in Hj; try discriminate;
    injection Hj as <-; reflexivity.
Qed.

Lemma flat_join : forall x y z, flat_row x = true -> join x y = Some z -> z = x.
Proof.
  intros x y z Fx Hj. destruct x; cbn [flat_row] in Fx; try discriminate.
  - destruct y; cbn [join] in Hj; try discriminate; [injection Hj as <-; reflexivity |].
    destruct (join_list join ts ts0) as [zs|] eqn:E; cbn in Hj; [| discriminate]. injection Hj as <-. f_equal.
    revert ts0 zs Fx E. induction ts as [|t ts IH]; intros [|y ys] zs Fx E; cbn in E; try discriminate.
    + injection E as <-. reflexivity.
    + cbn [forallb] in Fx. apply andb_true_iff in Fx as [Ft Fx].
      destruct (join t y) as [z|] eqn:Ez; [| discriminate]. destruct (join_list join ts ys) as [zs'|] eqn:Ezs; [| discriminate].
      injection E as <-. rewrite (flat_fld_join _ _ _ Ft Ez), (IH _ _ Fx Ezs). reflexivity.
  - destruct y; cbn [join] in Hj; try discriminate; [injection Hj as <-; reflexivity |].
    destruct (tys_eqb tys tys0); [injection Hj as <-; reflexivity | discriminate].
Qed.

Lemma join_into_flat : forall x y z, join x y = Some z -> flat_fld z = true -> flat_fld x = true \/ x = YBot.
Proof.
  intros x y z Hj Fz. destruct x; cbn [flat_fld]; auto;
  destruct y; cbn [join] in Hj; try discriminate;
  repeat match type of Hj with
  | option_map _ ?o = _ => destruct o; cbn in Hj; try discriminate
  | (match ?o with _ => _ end) = _ => destruct o; try discriminate
  end;
  injection Hj as <-; cbn in Fz; discriminate.
Qed.

Lemma flds_rR_flat_back : forall a b m lim xs ys zs q off l, flds (rR a b m lim) xs q off l ->
  join_list join xs ys = Some zs -> forallb flat_fld zs = true -> forallb flat_fld xs = true.
Proof.
  intros a b m lim xs. induction xs as [|x xs IH]; intros [|y ys] zs q off l Hf E Fz; cbn in E; try discriminate; [reflexivity |].
  destruct (join x y) as [z|] eqn:Ez; [| discriminate]. destruct (join_list join xs ys) as [zs'|] eqn:Ezs; [| discriminate].
  injection E as <-. cbn [forallb] in Fz |- *. apply andb_true_iff in Fz as [Fz1 Fz2].
  destruct l as [|v l]; cbn [flds] in Hf; [contradiction |]. destruct Hf as [Hv Hl].
  rewrite (IH _ _ _ _ _ Hl Ezs Fz2), andb_true_r.
  destruct (join_into_flat _ _ _ Ez Fz1) as [F | ->]; [exact F | destruct v; cbn [rR] in Hv; contradiction].
Qed.

Ltac jcase := match goal with Hj : _ = Some _ |- _ =>
  repeat match type of Hj with
  | option_map _ ?o = _ => destruct o; cbn in Hj; try discriminate
  | (match ?o with _ => _ end) = _ => destruct o; try discriminate
  end; injection Hj as <-; first [assumption | discriminate] end.

Lemma flat_join_back : forall a b m lim x y z q v, rR a b m lim x q v -> join x y = Some z -> flat_row z = true ->
  flat_row x = true.
Proof.
  intros a b m lim x y z q v Hv Hj Fz. destruct x.
  - destruct v; cbn [rR] in Hv; contradiction.
  - destruct y; cbn [join] in Hj; try discriminate; injection Hj as <-; exact Fz.
  - destruct y; cbn [join] in Hj; try discriminate; injection Hj as <-; exact Fz.
  - destruct y; cbn [join] in Hj; try discriminate; injection Hj as <-; exact Fz.
  - destruct y; cbn [join] in Hj; try discriminate; injection Hj as <-; exact Fz.
  - destruct y; cbn [join] in Hj; try discriminate; [injection Hj as <-; exact Fz |].
    destruct (join_list join ts ts0) as [zs|] eqn:E; cbn in Hj; [| discriminate]. injection Hj as <-.
    cbn [flat_row] in Fz |- *. destruct v; cbn [rR] in Hv; try contradiction.
    exact (flds_rR_flat_back _ _ _ _ _ _ _ _ _ _ Hv E Fz).
  - destruct y; cbn [join] in Hj; try discriminate; [injection Hj as <-; exact Fz |].
    jcase.
  - destruct y; cbn [join] in Hj; try discriminate; [injection Hj as <-; exact Fz |].
    jcase.
  - destruct y; cbn [join] in Hj; try discriminate; [injection Hj as <-; exact Fz |].
    jcase.
  - destruct y; cbn [join] in Hj; try discriminate; [injection Hj as <-; exact Fz |].
    jcase.
  - destruct y; cbn [join] in Hj; try discriminate; [injection Hj as <-; exact Fz |].
    jcase.
  - destruct y; cbn [join] in Hj; try discriminate; [injection Hj as <-; exact Fz |].
    jcase.
Qed.

Lemma relt_join : forall a b m lim x y z, join x y = Some z ->
  (forall q v, rR a b m lim x q v -> rR a b m lim z q v /\ msize z = msize x) ->
  forall q v, relt a b m lim x (rR a b m lim x) q v -> relt a b m lim z (rR a b m lim z) q v /\ msize z = msize x.
Proof.
  intros a b m lim x y z Hj IH q v H. unfold relt in *. destruct (flat_row x) eqn:Fx.
  - pose proof (flat_join _ _ _ Fx Hj) as ->. rewrite Fx. auto.
  - destruct (flat_row z) eqn:Fz.
    + exfalso. rewrite (flat_join_back _ _ _ _ _ _ _ _ _ H Hj Fz) in Fx. discriminate.
    + exact (IH _ _ H).
Qed.

Lemma rR_join : forall x y z a b m lim p v, join x y = Some z -> rR a b m lim x p v ->
  rR a b m lim z p v /\ msize z = msize x /\ galign z = galign x.
Proof.
  intros x. induction x as [| | | | | xs IH | a1 a2 IH1 IH2 | x IH | x IH | x IH | x IH | x] using gty_ind';
    intros y z a b m lim p v Hj Hv; [cbn in Hv; destruct v; contradiction | | | | | | | | | | |];
    destruct y; cbn [join] in Hj; try discriminate;
    try (injection Hj as <-; split; [exact Hv | split; reflexivity]).
  - destruct (join_list join xs ts) as [zs|] eqn:E; cbn in Hj; [| discriminate]. injection Hj as <-.
    destruct v; try contradiction. cbn [rR msize galign] in *.
    destruct (join_list_flds_gen (rR a b m lim) xs ts zs p 0 l) as [H1 H2]; auto.
    + eapply Forall_impl; [| exact IH]. intros t Ht y z a' v' Hj' Hv'. eapply Ht; eauto.
    + split; [exact H1 |]. split; [| reflexivity]. unfold fend in H2. rewrite H2. reflexivity.
  - destruct (join a1 y1) as [z1|] eqn:E1; [| discriminate]. destruct (join a2 y2) as [z2|] eqn:E2; [| discriminate].
    injection Hj as <-. split; [| split; reflexivity]. destruct v; try contradiction; cbn [rR] in *;
    destruct Hv as [[Hb [Hi Hs]] O]; (split; [| exact O]); split; auto; split; auto; destruct Hs as [Et Hp]; split; auto.
    + eapply IH1; eauto.
    + eapply IH2; eauto.
  - destruct (join x y) as [z'|] eqn:E; cbn in Hj; [| discriminate]. injection Hj as <-. split; [| split; reflexivity].
    destruct v; try contradiction. cbn [rR] in *. destruct Hv as [[Hb Hc] O]. split; [split; [exact Hb |] | exact O].
    eapply cells_mono; [split; [intros ? ?; reflexivity | apply N.le_refl] | | exact Hc].
    intros a' v' H'. eapply IH; eauto.
  - destruct (join x y) as [z'|] eqn:E; cbn in Hj; [| discriminate]. injection Hj as <-.
    split; [| split; reflexivity].
    destruct v; try contradiction; cbn [rR msize] in *; destruct Hv as [[Hb Hc] O]; (split; [split; [exact Hb |] | exact O]);
      (eapply arr_join_gen; [| exact Hc]); intros a' v' H'; exact (relt_join _ _ _ _ _ _ _ E (fun q0 v0 Hq => let r := IH _ _ _ _ _ _ _ _ E Hq in conj (proj1 r) (proj1 (proj2 r))) _ _ H').
  - destruct (join x y) as [z'|] eqn:E; cbn in Hj; [| discriminate]. injection Hj as <-.
    split; [| split; reflexivity].
    destruct v; try contradiction; cbn [rR msize] in *; destruct Hv as [[Hb Hc] O]; (split; [split; [exact Hb |] | exact O]);
      (eapply arr_join_gen; [| exact Hc]); intros a' v' H'; exact (relt_join _ _ _ _ _ _ _ E (fun q0 v0 Hq => let r := IH _ _ _ _ _ _ _ _ E Hq in conj (proj1 r) (proj1 (proj2 r))) _ _ H').
  - destruct (gty_eqb x y); [injection Hj as <-; split; [exact Hv | split; reflexivity] | discriminate].
  - destruct (tys_eqb x tys); [injection Hj as <-; split; [exact Hv | split; reflexivity] | discriminate].
Qed.

Lemma fsR_bot : forall a b m lim ws v, fsR a b m lim YBot ws v -> False.
Proof. intros a b m lim ws v H. destruct ws; destruct v; exact H. Qed.

Lemma fsR_join : forall x y z a b m lim ws v, join x y = Some z -> fsR a b m lim x ws v -> fsR a b m lim z ws v.
Proof.
  intros x y z a b m lim ws v Hj H.
  assert (Rj : forall x y z p0 v0, join x y = Some z -> rR a b m lim x p0 v0 -> rR a b m lim z p0 v0)
    by (intros; eapply rR_join; eauto).
  destruct x as [| | | | |xs|a1 a2|x|x|x|x|xs]; [exact (False_ind _ (fsR_bot _ _ _ _ _ _ H)) | ..];
    destruct y as [| | | | |ys|b1 b2|y|y|y|y|ys]; cbn [join] in Hj; try discriminate;
    try (injection Hj as <-; exact H).
  - destruct (join_list join xs ys) as [zs|] eqn:E; cbn in Hj; [| discriminate]. injection Hj as <-.
    cbn [fsR] in *.
    repeat match goal with H : match ?x with _ => _ end |- _ => destruct x; try contradiction end.
    destruct H as [Hp Hf]. split; [exact Hp |].
    unfold relt in Hf |- *. destruct (flat_row (YT xs)) eqn:Fx.
    { assert (Ez : YT zs = YT xs) by (apply (flat_join (YT xs) (YT ys)); [exact Fx | cbn [join]; rewrite E; reflexivity]).
      injection Ez as ->. rewrite Fx. exact Hf. }
    cbv beta iota in Hf. destruct (flat_row (YT zs)) eqn:Fz.
    { exfalso. cbn [flat_row] in Fx, Fz. rewrite (flds_rR_flat_back _ _ _ _ _ _ _ _ _ _ Hf E Fz) in Fx. discriminate. }
    cbv beta iota.
    eapply join_list_flds_gen; [| exact E | exact Hf].
    apply Forall_forall. intros x0 _ y0 z0 a0 v0 Hj' Hv'. eapply rR_join; eauto.
  - destruct (join a1 b1) as [z1|] eqn:E1; [| discriminate]. destruct (join a2 b2) as [z2|] eqn:E2; [| discriminate].
    injection Hj as <-. cbn [fsR] in *.
    repeat match goal with H : match ?x with _ => _ end |- _ => destruct x; try contradiction end;
    destruct H as [[Hp Hs] O]; (split; [split; [exact Hp |] | exact O]);
    (eapply sumb_mono; [apply mono_refl | intros; eapply Rj; eauto | intros; eapply Rj; eauto | exact Hs]).
  - destruct (join x y) as [zz|] eqn:E; cbn in Hj; [| discriminate]. injection Hj as <-. cbn [fsR] in *.
    repeat match goal with H : match ?x with _ => _ end |- _ => destruct x; try contradiction end.
    destruct H as [[Hp Hs] O]. split; [split; [exact Hp |] | exact O].
    eapply cells_mono; [apply mono_refl | intros; eapply Rj; eauto | exact Hs].
  - destruct (join x y) as [zz|] eqn:E; cbn in Hj; [| discriminate]. injection Hj as <-. cbn [fsR] in *.
    repeat match goal with H : match ?x with _ => _ end |- _ => destruct x; try contradiction end;
    destruct H as [Hp [Hc Hs]]; (split; [exact Hp | split; [exact Hc |]]);
    (eapply arr_join_gen; [| exact Hs]); intros a' v' H'; exact (relt_join _ _ _ _ _ _ _ E (fun q0 v0 Hq => let r := rR_join _ _ _ _ _ _ _ _ _ E Hq in conj (proj1 r) (proj1 (proj2 r))) _ _ H').
  - destruct (join x y) as [zz|] eqn:E; cbn in Hj; [| discriminate]. injection Hj as <-. cbn [fsR] in *.
    repeat match goal with H : match ?x with _ => _ end |- _ => destruct x; try contradiction end;
    destruct H as [Hp [Hc Hs]]; (split; [exact Hp | split; [exact Hc |]]);
    (eapply arr_join_gen; [| exact Hs]); intros a' v' H'; exact (relt_join _ _ _ _ _ _ _ E (fun q0 v0 Hq => let r := rR_join _ _ _ _ _ _ _ _ _ E Hq in conj (proj1 r) (proj1 (proj2 r))) _ _ H').
  - destruct (gty_eqb x y); [injection Hj as <-; exact H | discriminate].
  - destruct (tys_eqb xs ys); [injection Hj as <-; exact H | discriminate].
Qed.

(** ** A branch's value as the join ([coerce_ok], [branch_ok] with [fsR]) *)

Lemma coerce_okR : forall M run ta tb t k s st ws v hp a b (Q : state -> list val -> Prop),
  jc ta tb = Some t -> fsR a b (mem_bytes (s_mem s)) hp ta ws v -> arena (s_globals s) (s_mem s) hp ->
  map typeof (lslice (s_locals s) k (nflat t)) = flat t ->
  (forall ls' ws', map typeof ls' = map typeof (s_locals s) -> (forall i, i <> k -> nth_error ls' i = nth_error (s_locals s) i) ->
     fsR a b (mem_bytes (s_mem s)) hp t ws' v -> Q (with_locals s ls') (rev ws' ++ st)) ->
  wp M run (coerce ta t k) s (rev ws ++ st) Q.
Proof.
  intros M run ta tb t k s st ws v hp a b Q Hj H A Hk HQ.
  assert (Hid : forall ws', fsR a b (mem_bytes (s_mem s)) hp t ws' v -> wp M run [] s (rev ws' ++ st) Q).
  { intros ws' Hw. destruct s as [ls g m]. apply (HQ ls ws'); auto. }
  destruct ta as [| | | | |xs|a1 a2|x|x|x|x|xs]; [exact (False_ind _ (fsR_bot _ _ _ _ _ _ H)) | ..];
    try (apply Hid; destruct tb as [| | | | |ys|b1 b2|y|y|y|y|ys];
         try (eapply fsR_join; [exact Hj | exact H]); fail).
  - destruct tb as [| | | | |ys|b1 b2|y|y|y|y|ys];
      try (apply Hid; eapply fsR_join; [exact Hj | exact H]).
    apply Hid. cbn in Hj. destruct (join y x) as [z|] eqn:E; cbn in Hj; [| discriminate]. injection Hj as <-.
    eapply (fsR_join _ (YA y)); [| exact H]. cbn. rewrite join_comm, E. reflexivity.
  - destruct tb as [| | | | |ys|b1 b2|y|y|y|y|ys]; unfold jc in Hj; cbn [join] in Hj; try discriminate.
    + injection Hj as <-. apply Hid. exact H.
    + destruct (join x y) as [z|] eqn:E; cbn in Hj; [| discriminate]. injection Hj as <-.
      destruct ws as [|[p|p] [|]]; destruct v; cbn [fsR] in H; try contradiction.
      destruct H as [Hp [Eh [Hb [_ [_ Ha]]]]].
      destruct A as [g' [Eg [Hle [H8 [H32 Hpg]]]]]. unfold inb in Hb.
      assert (Ek : exists w0, nth_error (s_locals s) k = Some w0 /\ typeof w0 = I32).
      { assert (E0 := f_equal (fun l => nth_error l 0) Hk). cbn beta in E0.
        rewrite nth_error_map, lslice_nth in E0. cbn in E0. rewrite Nat.add_0_r in E0.
        destruct (nth_error (s_locals s) k) as [w0|]; cbn in E0; [injection E0 as E0; eauto | discriminate]. }
      destruct Ek as [w0 [E0 T0]].
      assert (Hk' : (k < length (s_locals s))%nat) by (apply nth_error_Some; congruence).
      cbn [rev app coerce].
      apply wp_lset with (w := w0); [exact E0 | exact T0 |].
      apply wp_lget with (w := V32 p); [cbn; apply nth_error_lset1_same, Hk' |].
      apply wp_load32; [exact Hp | cbn; lia |].
      apply wp_lget with (w := V32 p); [cbn; apply nth_error_lset1_same, Hk' |].
      apply wp_load32; [exact Hp | cbn; lia |].
      unfold wp. cbn [seq].
      apply (HQ _ [V32 (ld (mem_bytes (s_mem s)) (Z.to_N p + 0) 4); V32 (ld (mem_bytes (s_mem s)) (Z.to_N p + 4) 4)]).
      * apply (typeof_lset _ _ _ w0 E0). rewrite T0. reflexivity.
      * intros i Hi. apply nth_error_lset1_other; [exact Hk' | exact Hi].
      * cbn [fsR]. split; [apply ld4_range |]. split; [apply ld4_range |]. rewrite N.add_0_r.
        unfold ldN in Ha. eapply arr_join_gen; [| exact Ha].
        intros a' v' H'. exact (relt_join _ _ _ _ _ _ _ E (fun q0 v0 Hq => let r := rR_join _ _ _ _ _ _ _ _ _ E Hq in conj (proj1 r) (proj1 (proj2 r))) _ _ H').
    + cbn in Hj. destruct (gty_eqb x y); [injection Hj as <-; apply Hid; exact H | discriminate].
Qed.

Lemma branch_okR : forall M run ta tb t k s ws v hp a b st (Q : state -> list val -> Prop),
  jc ta tb = Some t -> fsR a b (mem_bytes (s_mem s)) hp ta ws v -> arena (s_globals s) (s_mem s) hp ->
  (k + nflat t <= length (s_locals s))%nat -> map typeof (lslice (s_locals s) k (nflat t)) = flat t ->
  (forall ls' ws', map typeof ls' = map typeof (s_locals s) -> frame k (s_locals s) ls' ->
     fsR a b (mem_bytes (s_mem s)) hp t ws' v -> Q (with_locals s ls') (rev ws' ++ st)) ->
  wp M run (coerce ta t k ++ set_vars k (nflat t)) s (rev ws ++ [])
    (fun s1 st1 => st1 = [] /\ wp M run (get_vars k (nflat t)) s1 st Q).
Proof.
  intros M run ta tb t k s ws v hp a b st Q Hj H A Hk Ht HQ.
  apply wp_app. eapply coerce_okR; [exact Hj | exact H | exact A | exact Ht |].
  intros ls1 ws1 T1 O1 R1.
  pose proof (rflat_length _ _ _ _ _ (fsR_rflat _ _ _ _ _ _ _ R1)) as L1.
  rewrite <- L1. apply wp_set_vars.
  - cbn. rewrite <- (length_map typeof ls1), T1, length_map. lia.
  - cbn. rewrite (typeof_lslice _ (s_locals s) _ _ T1), L1, Ht. symmetry.
    apply (rflat_shape _ _ _ _ _ (fsR_rflat _ _ _ _ _ _ _ R1)).
  - intros ls2 T2 O2 S2. cbn [s_locals with_locals] in *. split; [reflexivity |].
    change (with_locals (with_locals s ls1) ls2) with (with_locals s ls2).
    rewrite <- (app_nil_r (get_vars _ _)). apply wp_get_slice; [cbn; rewrite S2; reflexivity |]. cbn [s_locals with_locals]. rewrite S2.
    apply wp_nil. apply HQ.
    + rewrite T2. exact T1.
    + intros i Hi. rewrite O2 by lia. apply O1. lia.
    + exact R1.
Qed.

(** ** Variables, [let], [if], bail *)

Lemma var_simR : forall L db i, sime_r L db (XVar i).
Proof.
  intros L db i. split; [apply var_simx |]. intros Gs Rs cc t code c' Hc. apply full_simR.
  cbn [cexp] in Hc. destruct (nth_error Rs i) as [[t0 k]|] eqn:E; [| discriminate]. injection Hc as <- <- <-.
  intros M F G rho s st hp cE a b He [Hi [_ [_ [_ HR]]]]. destruct Hi as [_ [Ht [A _]]].
  destruct (fenvR_nth _ _ _ _ _ _ _ _ _ HR E) as [v [Ev Hl]]. cbn [fst snd] in Hl.
  rewrite <- (app_nil_r (get_vars k (nflat t0))).
  apply wp_get_slice; [exact (rflat_length _ _ _ _ _ (fsR_rflat _ _ _ _ _ _ _ Hl)) |].
  apply wp_nil. split; [exact Ht |]. exists hp. split; [apply grown_refl, A |].
  exists v, (lslice (s_locals s) k (nflat t0)). split; [exact Ev |]. split; [reflexivity | exact Hl].
Qed.

Lemma glob_simR : forall L db i, sime_r L db (XGlob i).
Proof.
  intros L db i. split; [apply glob_simx |]. intros Gs Rs cc t code c' Hc. apply full_simR.
  cbn [cexp] in Hc. destruct (nth_error Gs i) as [[t0 k]|] eqn:E; [| discriminate]. injection Hc as <- <- <-.
  intros M F G rho s st hp cE a b He [Hi [_ [_ [HG _]]]]. destruct Hi as [_ [Ht [A _]]].
  destruct (fenvR_nth _ _ _ _ _ _ _ _ _ HG E) as [v [Ev Hl]]. cbn [fst snd] in Hl.
  rewrite <- (app_nil_r (get_vars k (nflat t0))).
  apply wp_get_slice; [exact (rflat_length _ _ _ _ _ (fsR_rflat _ _ _ _ _ _ _ Hl)) |].
  apply wp_nil. split; [exact Ht |]. exists hp. split; [apply grown_refl, A |].
  exists v, (lslice (s_locals s) k (nflat t0)). split; [exact Ev |]. split; [reflexivity | exact Hl].
Qed.

Lemma bail_simR : forall L db, sime_r L db XBail.
Proof.
  intros L db. split; [apply bail_simx |]. intros Gs Rs c t code c' Hc. cbn [cexp] in Hc. injection Hc as <- <- <-.
  unfold simR. intros. apply wp_trap.
Qed.

Lemma let_simR : forall L db e1 e2, sime_r L db e1 -> sime_r L db e2 -> sime_r L db (XLet e1 e2).
Proof.
  intros L db e1 e2 IH1 IH2. split; [apply let_sim; [apply IH1 | apply IH2] |].
  intros Gs Rs cc t code c' Hc. apply full_simR.
  cbn [cexp] in Hc.
  destruct (cexp L db Gs Rs e1 cc) as [[[ta ca] c1]|] eqn:E1; [| discriminate].
  unfold fresh in Hc. cbn [fst snd] in Hc.
  destruct (cexp L db Gs ((ta, length (c_locals c1)) :: Rs) e2
             (mk_cst (c_locals c1 ++ flat ta) (c_data c1) (c_insts c1))) as [[[tb cb] c3]|] eqn:E2;
    [| discriminate].
  injection Hc as <- <- <-.
  pose proof (sime_f_full _ _ _ _ _ _ _ _ _ IH1 E1) as W1.
  pose proof (sime_f_full _ _ _ _ _ _ _ _ _ IH2 E2) as W2.
  destruct (proj1 IH1 _ _ _ _ _ _ E1) as [X1 _].
  destruct (proj1 IH2 _ _ _ _ _ _ E2) as [X2 _].
  assert (X12 : ext c1 (mk_cst (c_locals c1 ++ flat ta) (c_data c1) (c_insts c1))) by apply ext_fresh.
  intros M F G rho s st hp cE a b He Hi.
  assert (He2 : ext (mk_cst (c_locals c1 ++ flat ta) (c_data c1) (c_insts c1)) cE)
    by (eapply ext_trans; [exact X2 | exact He]).
  assert (He1 : ext c1 cE) by (eapply ext_trans; [exact X12 | exact He2]).
  assert (L01 : (length (c_locals cc) <= length (c_locals c1))%nat) by (apply ext_length, X1).
  apply wp_app. eapply wp_mono; [| apply (W1 M F G rho s st hp cE a b He1 Hi)].
  intros s1 st1 [Ht1 [hp1 [Gr1 [va [wsa [Eva [-> Ra]]]]]]].
  pose proof (fpreR_after _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hi L01 Ht1 Gr1) as Hi1.
  pose proof (fsR_rflat _ _ _ _ _ _ _ Ra) as Ra'.
  destruct (fresh_at (s_locals s1) c1 (flat ta) cE Ht1 He2) as [Lk Tk].
  apply wp_app.
  apply (wp_bind M (exec F M) (nflat ta) (length (c_locals c1)) wsa s1 st);
    [exact (rflat_length _ _ _ _ _ Ra') | exact Lk | unfold nflat; rewrite Tk; symmetry; exact (rflat_shape _ _ _ _ _ Ra') |].
  intros ls2 T2 O2 S2.
  assert (F2 : frame (length (c_locals c1)) (s_locals s1) ls2) by (intros i Hi'; apply O2; lia).
  assert (Hi2 : fpreR a b L db M cE Gs ((ta, length (c_locals c1)) :: Rs) G (va :: rho)
                  (length (c_locals (mk_cst (c_locals c1 ++ flat ta) (c_data c1) (c_insts c1)))) hp1 (with_locals s1 ls2)).
  { replace (length (c_locals (mk_cst (c_locals c1 ++ flat ta) (c_data c1) (c_insts c1))))
      with (length (c_locals c1) + nflat ta)%nat by (cbn; rewrite length_app; reflexivity).
    apply fpreR_bind with (n := length (c_locals c1)); [exact Hi1 | lia | exact T2 | exact F2 |].
    rewrite S2. exact Ra. }
  eapply wp_mono; [| apply (W2 M F G (va :: rho) (with_locals s1 ls2) st hp1 cE a b He Hi2)].
  intros s3 st3 [Ht3 [hp3 [Gr3 [vb [wsb [Evb [-> Rb]]]]]]].
  split; [exact Ht3 |]. exists hp3.
  split.
  { eapply grown_trans; [exact L01 | exact Gr1 |].
    eapply grown_trans; [| apply grown_locals; [exact (minv_arena _ _ _ _ _ _ _ _ _ _ _ (fpreR_minv _ _ _ _ _ _ _ _ _ _ _ _ _ Hi1)) | exact F2] | exact Gr3].
    cbn. rewrite length_app. lia. }
  exists vb, wsb. split; [cbn [geval]; rewrite Eva; exact Evb | auto].
Qed.

Lemma if_simR : forall L db e1 e2 e3, sime_r L db e1 -> sime_r L db e2 -> sime_r L db e3 -> sime_r L db (XIf e1 e2 e3).
Proof.
  intros L db e1 e2 e3 IH1 IH2 IH3. split; [apply if_sim; [apply IH1 | apply IH2 | apply IH3] |].
  intros Gs Rs cc t code c' Hc. apply full_simR.
  cbn [cexp] in Hc.
  destruct (cexp L db Gs Rs e1 cc) as [[[tc cc0] c1]|] eqn:E1; [| discriminate].
  destruct (gty_eqb tc YBot) eqn:Bot.
  { apply gty_eqb_eq in Bot. subst tc. injection Hc as <- <- <-.
    pose proof (sime_f_full _ _ _ _ _ _ _ _ _ IH1 E1) as W1.
    intros M F G rho s st hp cE a b He Hi.
    apply wp_app. eapply wp_mono; [| exact (W1 M F G rho s st hp cE a b He Hi)].
    intros s1 st1 [Ht1 [hp1 [Gr1 [vc [wsc [Evc [Est Rc]]]]]]].
    exfalso. exact (fsR_bot _ _ _ _ _ _ Rc). }
  destruct (cexp L db Gs Rs e2 c1) as [[[ta ca] c2]|] eqn:E2; [| discriminate].
  destruct (cexp L db Gs Rs e3 c2) as [[[tb cb] c3]|] eqn:E3; [| discriminate].
  destruct (jc ta tb) as [t0|] eqn:J; [| discriminate].
  unfold fresh in Hc. cbn [fst snd] in Hc.
  destruct (sub tc YB) eqn:Sc; [| discriminate]. injection Hc as <- <- <-.
  pose proof (sime_f_full _ _ _ _ _ _ _ _ _ IH1 E1) as W1.
  pose proof (sime_f_full _ _ _ _ _ _ _ _ _ IH2 E2) as W2.
  pose proof (sime_f_full _ _ _ _ _ _ _ _ _ IH3 E3) as W3.
  destruct (proj1 IH1 _ _ _ _ _ _ E1) as [X1 _].
  destruct (proj1 IH2 _ _ _ _ _ _ E2) as [X2 _].
  destruct (proj1 IH3 _ _ _ _ _ _ E3) as [X3 _].
  assert (X34 : ext c3 (mk_cst (c_locals c3 ++ flat t0) (c_data c3) (c_insts c3))) by apply ext_fresh.
  intros M F G rho s st hp cE a b He Hi.
  assert (He3 : ext c3 cE) by (eapply ext_trans; [exact X34 | exact He]).
  assert (He2 : ext c2 cE) by (eapply ext_trans; [exact X3 | exact He3]).
  assert (He1 : ext c1 cE) by (eapply ext_trans; [exact X2 | exact He2]).
  assert (L01 : (length (c_locals cc) <= length (c_locals c1))%nat) by (apply ext_length, X1).
  assert (L12 : (length (c_locals c1) <= length (c_locals c2))%nat) by (apply ext_length, X2).
  assert (L23 : (length (c_locals c2) <= length (c_locals c3))%nat) by (apply ext_length, X3).
  apply wp_app. eapply wp_mono; [| apply (W1 M F G rho s st hp cE a b He1 Hi)].
  intros s1 st1 [Ht1 [hp1 [Gr1 [vc [wsc [Evc [-> Rc]]]]]]].
  apply fsR_rflat in Rc.
  assert (Htc : tc = YB) by (destruct tc; cbn in Sc, Bot; congruence). subst tc.
  apply rflat_YB in Rc as [bc [-> ->]]. cbn [rev app].
  assert (Hk : forall tx tz s2 st2 vx,
             jc tx tz = Some t0 -> geval G rho (XIf e1 e2 e3) = Some vx ->
             (map typeof (s_locals s2) = c_locals cE /\
              exists hp', grown (length (c_locals c1)) hp1 s1 hp' s2 /\
              exists v ws, Some vx = Some v /\ st2 = rev ws ++ [] /\ fsR a b (mem_bytes (s_mem s2)) hp' tx ws v) ->
             wp M (exec F M) (coerce tx t0 (length (c_locals c3)) ++ set_vars (length (c_locals c3)) (nflat t0)) s2 st2
               (fun s3 st3 => st3 = [] /\ wp M (exec F M) (get_vars (length (c_locals c3)) (nflat t0)) s3 st
                  (mpostR a b G rho (XIf e1 e2 e3) t0 (c_locals cE) (length (c_locals cc)) hp s st))).
  { intros tx tz s2 st2 vx Jx Ev [Ht2 [hp2' [Gr2 [v [ws [Evx [-> Rx]]]]]]].
    injection Evx as <-.
    destruct (fresh_at (s_locals s2) c3 (flat t0) cE Ht2 He) as [Lk Tk].
    eapply branch_okR; [exact Jx | exact Rx | exact (proj1 (proj2 (proj2 Gr2))) | exact Lk | exact Tk |].
    intros ls3 ws3 T3 F3 R3.
    split; [cbn [s_locals with_locals]; rewrite T3; exact Ht2 |]. exists hp2'. split.
    - eapply grown_trans; [exact L01 | exact Gr1 |].
      eapply grown_trans; [| exact Gr2 | apply grown_locals; [exact (proj1 (proj2 (proj2 Gr2))) | exact F3]]. lia.
    - exists vx, ws3. auto. }
  apply wp_if. rewrite wrap32_b01. destruct bc; cbn [Z.eqb Pos.eqb].
  + apply wp_app. eapply wp_mono; [| apply (W2 M F G rho s1 [] hp1 cE a b He2
                                             (fpreR_after _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hi L01 Ht1 Gr1))].
    intros s2 st2 Hp2. destruct Hp2 as [Ht2 [hp2 [Gr2 [va [wsa [Eva [-> Ra]]]]]]].
    apply (Hk ta tb s2 _ va J); [cbn [geval]; rewrite Evc; exact Eva |].
    split; [exact Ht2 |]. exists hp2. split; [exact Gr2 |]. exists va, wsa. auto.
  + apply wp_app. eapply wp_mono; [| apply (W3 M F G rho s1 [] hp1 cE a b He3
                                             (fpreR_after _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hi (Nat.le_trans _ _ _ L01 L12) Ht1 Gr1))].
    intros s2 st2 Hp2. destruct Hp2 as [Ht2 [hp2 [Gr2 [vb [wsb [Evb [-> Rb]]]]]]].
    apply (Hk tb ta s2 _ vb); [rewrite jc_comm; exact J | cbn [geval]; rewrite Evc; exact Evb |].
    split; [exact Ht2 |]. exists hp2. split; [exact (grown_mono _ _ _ _ _ _ L12 Gr2) |].
    exists vb, wsb. auto.
Qed.

Print Assumptions fsR_join.
Print Assumptions if_simR.
