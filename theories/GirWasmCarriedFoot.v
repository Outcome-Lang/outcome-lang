(** * Carried state: the footprint companion where the carried proofs use it

    The carried entries write below the arena's top: [load] and [step]
    write the tables' headers (region [[tab_base, heap_base nt)]), [step]
    also the gap between global 1 and its inputs. That the values the
    program computed keep their representation across those writes is the
    footprint companion of [GirWasmFoot] ([fsY], [fenv], [simF],
    [sime_f]). Here:
    - [cdefs_fc]: the definitions' values are [fsY] (from [sime_f] of each
      definition), as [GirWasmSim.cdefs_sim] is for [sim];
    - [rY_agree_row], [arr_rY_agree]: rows of flat columns read by [rY]
      survive any write inside the region (or at or above the bound): the
      table writes' frame. *)

From Stdlib Require Import ZArith NArith List Bool Lia.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Order Expr Plan Gir WasmSub GirWasm GirWasmProof GirWasmFrag GirWasmSim GirWasmFoot.
Import ListNotations.

Local Open Scope N_scope.

(** [grown] fixes the arena's top: it is global 0. *)
Lemma arena_top : forall g m hp hp', arena g m hp -> arena g m hp' -> hp = hp'.
Proof.
  intros g m hp hp' [g1 [E1 _]] [g2 [E2 _]]. rewrite E1 in E2. injection E2 as E _. apply N2Z.inj. exact E.
Qed.

Lemma grown_top : forall n hp s hp' s' hp'', grown n hp s hp' s' -> arena (s_globals s') (s_mem s') hp'' -> hp'' = hp'.
Proof. intros n hp s hp' s' hp'' [_ [_ [A _]]] A'. exact (arena_top _ _ _ _ A' A). Qed.

Lemma fenv_after : forall a b m m' lim lim' ls ls' n Es vs,
  fenv a b m lim ls Es vs -> mbound n Es -> frame n ls ls' -> mono m m' lim lim' -> fenv a b m' lim' ls' Es vs.
Proof.
  intros a b m m' lim lim' ls ls' n Es vs H B F Hm. induction H as [|e v Es vs He Hr IH]; constructor.
  - inversion B as [| ? ? Be _]; subst.
    rewrite (lslice_frame n ls ls') by assumption. exact (fsY_mono _ _ _ _ _ _ _ _ _ Hm He).
  - apply IH. inversion B; auto.
Qed.

(** The definitions' values: [fsY], from an environment that is. *)
Lemma cdefs_fc : forall L (P : ge -> bool), (forall e db, P e = true -> sime_f L db e) ->
  forall ds db Gs c Gs' code c', forallb P ds = true -> mbound (length (c_locals c)) Gs ->
  cdefs L db Gs ds c = Some (Gs', code, c') ->
  forall M F G s st hp cE a b, ext c' cE -> minv L db M cE Gs [] G [] (length (c_locals c)) hp s -> b <= hp ->
    outs a b db (N.of_nat (length (c_data cE))) ->
    fenv a b (mem_bytes (s_mem s)) hp (s_locals s) Gs G ->
    wp M (exec F M) code s st (fun s' st' => forall hp' G', grown (length (c_locals c)) hp s hp' s' ->
      run_defs G ds = Some G' -> fenv a b (mem_bytes (s_mem s')) hp' (s_locals s') Gs' G').
Proof.
  intros L P HPF ds.
  assert (HP : forall e db, P e = true -> sime L db e) by (intros e db H; exact (proj1 (HPF e db H))).
  induction ds as [|d ds IH]; intros db Gs c Gs' code c' Hok BG Hc M F G s st hp cE a b He Hi Hb Hd HG.
  - cbn in Hc. injection Hc as <- <- <-. apply wp_nil. intros hp' G' Gr E. cbn in E. injection E as <-.
    rewrite <- (grown_top _ _ _ _ _ _ Gr (minv_arena _ _ _ _ _ _ _ _ _ _ _ Hi)). exact HG.
  - cbn [forallb] in Hok. apply andb_true_iff in Hok as [Hd0 Hds].
    cbn [cdefs] in Hc.
    destruct (cexp L db Gs [] d c) as [[[t cd] c1]|] eqn:E1; [| discriminate].
    unfold fresh in Hc. cbn [fst snd] in Hc.
    destruct (cdefs L db (Gs ++ [(t, length (c_locals c1))]) ds
                (mk_cst (c_locals c1 ++ flat t) (c_data c1) (c_insts c1))) as [[[Gs2 codes] c3]|] eqn:E2;
      [| discriminate].
    injection Hc as <- <- <-.
    destruct (HP d db Hd0 Gs [] c t cd c1 E1) as [X1 W1].
    pose proof (proj2 (HPF d db Hd0) Gs [] c t cd c1 E1) as W1F.
    assert (L01 : (length (c_locals c) <= length (c_locals c1))%nat) by (apply ext_length, X1).
    set (c2 := mk_cst (c_locals c1 ++ flat t) (c_data c1) (c_insts c1)) in *.
    assert (BG' : mbound (length (c_locals c2)) (Gs ++ [(t, length (c_locals c1))])).
    { cbn. rewrite length_app. apply mbound_app; [eapply mbound_mono; [| exact BG]; lia | constructor; [cbn; unfold nflat; lia | constructor]]. }
    destruct (cdefs_sim L P HP ds db _ c2 Gs2 codes c3 Hds BG' E2) as [B2 [X2 W2]].
    assert (X12 : ext c1 c2) by apply ext_fresh.
    assert (He2 : ext c2 cE) by (eapply ext_trans; [exact X2 | exact He]).
    assert (He1 : ext c1 cE) by (eapply ext_trans; [exact X12 | exact He2]).
    apply wp_app. eapply wp_mono; [| apply (wp_and _ _ _ _ _ _ _ (W1 M F G [] s st hp cE He1 Hi)
                                              (W1F M F G [] s st hp cE a b He1 Hi Hb Hd HG (Forall2_nil _)))].
    intros s1 st1 [[Ht1 [hp1 [Gr1 [v [ws [Ev [-> Rv]]]]]]] HF1].
    pose proof (HF1 hp1 v ws Gr1 eq_refl Ev Rv) as Fv. clear HF1.
    pose proof (minv_after _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hi L01 Ht1 Gr1) as Hi1.
    destruct (fresh_at (s_locals s1) c1 (flat t) cE Ht1 He2) as [Lk Tk].
    apply wp_app.
    apply (wp_bind M (exec F M) (nflat t) (length (c_locals c1)) ws s1 st);
      [exact (rflat_length _ _ _ _ _ Rv) | exact Lk | unfold nflat; rewrite Tk; symmetry; exact (rflat_shape _ _ _ _ _ Rv) |].
    intros ls2 T2 O2 S2.
    assert (F2 : frame (length (c_locals c1)) (s_locals s1) ls2) by (intros i Hi'; apply O2; lia).
    assert (Hi2 : minv L db M cE (Gs ++ [(t, length (c_locals c1))]) [] (G ++ [v]) []
                    (length (c_locals c2)) hp1 (with_locals s1 ls2)).
    { replace (length (c_locals c2)) with (length (c_locals c1) + nflat t)%nat by (cbn; rewrite length_app; reflexivity).
      apply (minv_bindg _ _ _ _ _ _ (length (c_locals c1))); [exact Hi1 | lia | exact T2 | exact F2 |].
      unfold gloc. rewrite S2. exact Rv. }
    pose proof Gr1 as [Fr1 [Tg1 [A1 Mo1]]].
    assert (Hb1 : b <= hp1) by (destruct Mo1; lia).
    assert (HG2 : fenv a b (mem_bytes (s_mem (with_locals s1 ls2))) hp1 (s_locals (with_locals s1 ls2))
                    (Gs ++ [(t, length (c_locals c1))]) (G ++ [v])).
    { apply Forall2_app.
      - apply (fenv_after a b _ _ hp hp1 (s_locals s) ls2 (length (c_locals c)) Gs G HG BG); [| exact Mo1].
        intros i Hi'. cbn [s_locals with_locals]. rewrite F2 by lia. apply Fr1. exact Hi'.
      - constructor; [| constructor]. cbn [fst snd s_locals s_mem with_locals]. rewrite S2. exact Fv. }
    eapply wp_mono; [| apply (wp_and _ _ _ _ _ _ _ (W2 M F (G ++ [v]) (with_locals s1 ls2) st hp1 cE He Hi2)
                                     (IH db _ c2 Gs2 codes c3 Hds BG' E2 M F (G ++ [v]) (with_locals s1 ls2) st hp1 cE a b He Hi2 Hb1 Hd HG2))].
    intros s3 st3 [[-> [hp3 [Gr3 [G3 [Ed3 Hi3]]]]] HF3].
    intros hp' G' Gr E. cbn [run_defs] in E. rewrite Ev in E.
    rewrite <- (grown_top _ _ _ _ _ _ Gr (proj1 (proj2 (proj2 Gr3)))).
    exact (HF3 hp3 G' Gr3 E).
Qed.

(** ** Rows of flat columns survive writes inside the region *)

Lemma ld_agree : forall a b lim m m' p k, agree_out a b lim m m' -> (p + N.of_nat k <= lim) -> outs a b p (N.of_nat k) ->
  ld m' p k = ld m p k.
Proof. intros a b lim m m' p k Ag L O. apply ld_ext. intros y Hy. apply Ag; [lia | apply O; lia]. Qed.

Lemma read_agree : forall a b lim m m' p k, agree_out a b lim m m' -> (p + N.of_nat k <= lim) -> outs a b p (N.of_nat k) ->
  read_bytes m' p k = read_bytes m p k.
Proof. intros a b lim m m' p k Ag L O. apply read_bytes_ext. intros y Hy. apply Ag; [lia | apply O; lia]. Qed.

Ltac agt := first [assumption | (simpl N.of_nat in *; lia) |
  (let x := fresh in let H1 := fresh in let H2 := fresh in intros x H1 H2; simpl N.of_nat in *;
   match goal with O : outs _ _ _ _ |- _ => apply O; lia end)].

Definition flat_gty (t : gty) : bool := match t with YU | YB | YI | YS => true | _ => false end.

Lemma rY_agree_flat : forall a b lim m m' t p v, flat_gty t = true -> agree_out a b lim m m' ->
  rY a b m lim t p v -> rY a b m' lim t p v.
Proof.
  intros a b lim m m' t p v Ft Ag H. destruct t; try discriminate; destruct v; cbn [rY] in H |- *; try contradiction; auto.
  - destruct H as [[Hi E] O]. unfold inb in Hi. rewrite (ld_agree a b lim m m' p 4) by agt. auto.
  - destruct H as [[Hr [Hi E]] O]. unfold inb in Hi. rewrite (ld_agree a b lim m m' p 8) by agt. auto.
  - destruct H as [[Hi [[Hs Rs] E]] [O1 O2]]. unfold inb in Hi.
    assert (Ep : ldN m' p = ldN m p) by (unfold ldN; rewrite (ld_agree a b lim m m' p 4) by agt; reflexivity).
    assert (E4 : ld m' (p + 4) 4 = ld m (p + 4) 4).
    { apply (ld_agree a b lim m m'); agt. }
    rewrite Ep, E4. unfold str_at in *. unfold inb in Hs.
    rewrite (read_agree a b lim m m' (ldN m p) (String.length s)) by agt. auto.
Qed.

Lemma flds_rY_agree : forall a b lim m m' ts p off l, forallb flat_gty ts = true -> agree_out a b lim m m' ->
  flds (rY a b m lim) ts p off l -> flds (rY a b m' lim) ts p off l.
Proof.
  intros a b lim m m'. induction ts as [|t ts IH]; intros p off l Ft Ag H; destruct l; cbn in H |- *; try contradiction; auto.
  cbn in Ft. apply andb_true_iff in Ft as [F1 F2]. destruct H as [H1 H2].
  split; [exact (rY_agree_flat a b lim m m' t _ _ F1 Ag H1) | exact (IH _ _ _ F2 Ag H2)].
Qed.

Definition row_ty_ok (te : gty) : Prop := exists ts, te = YT ts /\ forallb flat_gty ts = true.

Lemma rY_agree_row : forall a b lim m m' te p v, row_ty_ok te -> agree_out a b lim m m' ->
  rY a b m lim te p v -> rY a b m' lim te p v.
Proof.
  intros a b lim m m' te p v [ts [-> Ft]] Ag H. destruct v; cbn [rY] in H |- *; try contradiction.
  exact (flds_rY_agree a b lim m m' ts p 0 l Ft Ag H).
Qed.

Lemma elems_impl : forall (R R' : N -> gv -> Prop) sz p l, (forall q x, R q x -> R' q x) -> elems R sz p l -> elems R' sz p l.
Proof.
  intros R R' sz p l H. revert p. induction l as [|x l IH]; intros p E; [exact I |].
  destruct E as [E1 E2]. split; [exact (H _ _ E1) | exact (IH _ E2)].
Qed.

Lemma arr_impl : forall (R R' : N -> gv -> Prop) sz lim p c l, (forall q x, R q x -> R' q x) -> arr R sz lim p c l -> arr R' sz lim p c l.
Proof. intros R R' sz lim p c l H [A [B C]]. split; [exact A |]. split; [exact B | exact (elems_impl R R' sz p l H C)]. Qed.

Lemma tab_ty_row : forall tys, forallb flat_col tys = true -> row_ty_ok (YT (map ty_gty tys)).
Proof.
  intros tys F. exists (map ty_gty tys). split; [reflexivity |].
  induction tys as [|t tys IH]; [reflexivity |]. cbn in F |- *. apply andb_true_iff in F as [F1 F2].
  rewrite IH by exact F2. destruct t; try discriminate; reflexivity.
Qed.
