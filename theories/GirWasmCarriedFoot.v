(** * Carried state: the footprint companion, as the carried proofs use it

    The carried entries write below the arena's top: [load] and [step]
    write the tables' headers (region [[tab_base, heap_base nt)]), [step]
    also the gap between global 1 and its inputs. That a value the program
    computed keeps its representation across those writes is the
    footprint companion (research_notes/wasm_backend.md, "Footprint, item
    (8a)"), which is being proved concurrently: a typed footprint [fsY],
    environments [fenv] of it, and [simF], the simulation's companion.

    Until it lands, this file states it as the design note does, over an
    abstract [fsY] with the properties the carried proofs use
    ([fsy_props]): [fsY] at a type with no carried table and no tuple
    inline is [fsafe]; at a tuple, each field's bytes lie outside the
    region and its flat values (loaded from the record) are [fsY];
    at a table ([YRef]), the header is the table's and its rows' view is
    [fsafe]; and [fsY] survives [mono] growth. From [simeF] on every
    expression of a fragment (the companion's per-construct theorem), the
    definitions' and the main's results are [fsY] ([cdefs_simF]). *)

From Stdlib Require Import ZArith NArith List Bool Lia.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Order Expr Plan Gir WasmSub GirWasm GirWasmProof GirWasmFrag GirWasmSim GirWasmFoot.
Import ListNotations.

Local Open Scope N_scope.

(** No carried table and no tuple inline: [fsY] is [fsafe] there. *)
Fixpoint noref_in (t : gty) : bool :=
  match t with
  | YRef _ => false
  | YT ts => forallb noref_in ts
  | YSum a b => noref_in a && noref_in b
  | YL x | YA x | YV x => noref_in x
  | _ => true
  end.

Definition noref (t : gty) : bool :=
  match t with
  | YRef _ | YT _ => false
  | _ => noref_in t
  end.

(** The flat values of a field of type [t] stored inline at [a]. *)
Definition fld_vals (m : N -> byte) (t : gty) (a : N) : list val :=
  match t with
  | YU | YBot => []
  | YI => [V64 (ld m a 8)]
  | YS | YA _ | YV _ => [V32 (ld m a 4); V32 (ld m (a + 4) 4)]
  | _ => [V32 (ld m a 4)]
  end.

Section Foot.

Variable fsY : N -> N -> (N -> byte) -> N -> gty -> list val -> gv -> Prop.

Definition fsy_props : Prop :=
  (forall a b m lim t ws v, noref t = true -> (fsY a b m lim t ws v <-> fsafe a b m lim t ws v)) /\
  (forall a b m lim ts p l, fsY a b m lim (YT ts) [V32 p] (GT l) ->
     forall i t off v, nth_error ts i = Some t -> nth_error (offsets 0 ts) i = Some off -> nth_error l i = Some v ->
       (Z.to_N p + off + msize t <= a \/ b <= Z.to_N p + off) /\ fsY a b m lim t (fld_vals m t (Z.to_N p + off)) v) /\
  (forall a b m lim te h loc l, fsY a b m lim (YRef te) [V32 h] (GRef loc l) ->
     Z.to_N h = tab_hdr loc /\ fsafe a b m lim (YA te) (fld_vals m (YA te) (tab_hdr loc)) (GRef loc l)) /\
  (forall a b m m2 lim lim2 t ws v, mono m m2 lim lim2 -> fsY a b m lim t ws v -> fsY a b m2 lim2 t ws v).

(** Each environment entry [fsY]. *)
Definition fenv (a b : N) (m : N -> byte) (lim : N) (ls : list val) (Es : list (gty * nat)) (vs : list gv) : Prop :=
  Forall2 (fun e v => fsY a b m lim (fst e) (lslice ls (snd e) (nflat (fst e))) v) Es vs.

(** The companion of [sim] (the design note's statement): from an
    environment whose entries are [fsY a b] for a region below the top,
    the result is [fsY a b]. *)
Definition simF (L : prim_lib) (db : N) (Gs Rs : list (gty * nat)) (e : ge) (c : cst) (t : gty) (code : list instr)
    (c' : cst) : Prop :=
  forall M F G rho s st hp cE a b, ext c' cE -> minv L db M cE Gs Rs G rho (length (c_locals c)) hp s -> b <= hp ->
    fenv a b (mem_bytes (s_mem s)) hp (s_locals s) Gs G -> fenv a b (mem_bytes (s_mem s)) hp (s_locals s) Rs rho ->
    wp M (exec F M) code s st (fun s' st' => forall hp' v ws, grown (length (c_locals c)) hp s hp' s' ->
      st' = rev ws ++ st -> geval G rho e = Some v -> rflat (mem_bytes (s_mem s')) hp' t ws v ->
      fsY a b (mem_bytes (s_mem s')) hp' t ws v).

Definition simeF (L : prim_lib) (db : N) (e : ge) : Prop :=
  forall Gs Rs c t code c', cexp L db Gs Rs e c = Some (t, code, c') -> simF L db Gs Rs e c t code c'.

Hypothesis Hfs : fsy_props.

Lemma fenv_after : forall a b m m' lim lim' ls ls' n Es vs,
  fenv a b m lim ls Es vs -> mbound n Es -> frame n ls ls' -> mono m m' lim lim' -> fenv a b m' lim' ls' Es vs.
Proof.
  intros a b m m' lim lim' ls ls' n Es vs H B F Hm. induction H as [|e v Es vs He Hr IH]; constructor.
  - inversion B as [| ? ? Be _]; subst.
    rewrite (lslice_frame n ls ls') by assumption. destruct Hfs as (_ & _ & _ & Mo). exact (Mo _ _ _ _ _ _ _ _ _ Hm He).
  - apply IH. inversion B; auto.
Qed.

End Foot.

(** ** Two specifications of one run *)

Lemma wp_conj : forall M run code s st (P Q : state -> list val -> Prop),
  wp M run code s st P -> wp M run code s st Q -> wp M run code s st (fun s' st' => P s' st' /\ Q s' st').
Proof. intros M run code s st P Q HP HQ. unfold wp in *. destruct (seq (step M run) code s st); auto. Qed.

(** [grown] fixes the arena's top: it is global 0. *)
Lemma arena_top : forall g m hp hp', arena g m hp -> arena g m hp' -> hp = hp'.
Proof.
  intros g m hp hp' [g1 [E1 _]] [g2 [E2 _]]. rewrite E1 in E2. injection E2 as E _. apply N2Z.inj. exact E.
Qed.

Lemma grown_top : forall n hp s hp' s' hp'', grown n hp s hp' s' -> arena (s_globals s') (s_mem s') hp'' -> hp'' = hp'.
Proof. intros n hp s hp' s' hp'' [_ [_ [A _]]] A'. exact (arena_top _ _ _ _ A' A). Qed.

Section Defs.

Variable fsY : N -> N -> (N -> byte) -> N -> gty -> list val -> gv -> Prop.
Hypothesis Hfs : fsy_props fsY.

(** The definitions' values: [fsY], from an environment that is. *)
Lemma cdefs_simF : forall L (P : ge -> bool), (forall e db, P e = true -> sime L db e) ->
  (forall e db, P e = true -> simeF fsY L db e) ->
  forall ds db Gs c Gs' code c', forallb P ds = true -> mbound (length (c_locals c)) Gs ->
  cdefs L db Gs ds c = Some (Gs', code, c') ->
  forall M F G s st hp cE a b, ext c' cE -> minv L db M cE Gs [] G [] (length (c_locals c)) hp s -> b <= hp ->
    fenv fsY a b (mem_bytes (s_mem s)) hp (s_locals s) Gs G ->
    wp M (exec F M) code s st (fun s' st' => forall hp' G', grown (length (c_locals c)) hp s hp' s' ->
      run_defs G ds = Some G' -> fenv fsY a b (mem_bytes (s_mem s')) hp' (s_locals s') Gs' G').
Proof.
  intros L P HP HF ds. induction ds as [|d ds IH]; intros db Gs c Gs' code c' Hok BG Hc M F G s st hp cE a b He Hi Hb HG.
  - cbn in Hc. injection Hc as <- <- <-. apply wp_nil. intros hp' G' Gr E. cbn in E. injection E as <-.
    rewrite <- (grown_top _ _ _ _ _ _ Gr (minv_arena _ _ _ _ _ _ _ _ _ _ _ Hi)). exact HG.
  - cbn [forallb] in Hok. apply andb_true_iff in Hok as [Hd Hds].
    pose proof Hc as Hc0.
    cbn [cdefs] in Hc.
    destruct (cexp L db Gs [] d c) as [[[t cd] c1]|] eqn:E1; [| discriminate].
    unfold fresh in Hc. cbn [fst snd] in Hc.
    destruct (cdefs L db (Gs ++ [(t, length (c_locals c1))]) ds
                (mk_cst (c_locals c1 ++ flat t) (c_data c1) (c_insts c1))) as [[[Gs2 codes] c3]|] eqn:E2;
      [| discriminate].
    injection Hc as <- <- <-.
    destruct (HP d db Hd Gs [] c t cd c1 E1) as [X1 W1].
    pose proof (HF d db Hd Gs [] c t cd c1 E1) as W1F.
    assert (L01 : (length (c_locals c) <= length (c_locals c1))%nat) by (apply ext_length, X1).
    set (c2 := mk_cst (c_locals c1 ++ flat t) (c_data c1) (c_insts c1)) in *.
    assert (BG' : mbound (length (c_locals c2)) (Gs ++ [(t, length (c_locals c1))])).
    { cbn. rewrite length_app. apply mbound_app; [eapply mbound_mono; [| exact BG]; lia | constructor; [cbn; unfold nflat; lia | constructor]]. }
    destruct (cdefs_sim L P HP ds db _ c2 Gs2 codes c3 Hds BG' E2) as [B2 [X2 W2]].
    assert (X12 : ext c1 c2) by apply ext_fresh.
    assert (He2 : ext c2 cE) by (eapply ext_trans; [exact X2 | exact He]).
    assert (He1 : ext c1 cE) by (eapply ext_trans; [exact X12 | exact He2]).
    apply wp_app. eapply wp_mono; [| apply (wp_conj _ _ _ _ _ _ _ (W1 M F G [] s st hp cE He1 Hi)
                                              (W1F M F G [] s st hp cE a b He1 Hi Hb HG (Forall2_nil _)))].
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
    destruct Gr1 as [Fr1 [Tg1 [A1 Mo1]]].
    assert (Hb1 : b <= hp1) by (destruct Mo1; lia).
    assert (HG2 : fenv fsY a b (mem_bytes (s_mem (with_locals s1 ls2))) hp1 (s_locals (with_locals s1 ls2))
                    (Gs ++ [(t, length (c_locals c1))]) (G ++ [v])).
    { apply Forall2_app.
      - apply (fenv_after fsY Hfs a b _ _ hp hp1 (s_locals s) ls2 (length (c_locals c)) Gs G HG BG); [| exact Mo1].
        intros i Hi'. cbn [s_locals with_locals]. rewrite F2 by lia. apply Fr1. exact Hi'.
      - constructor; [| constructor]. cbn [fst snd s_locals s_mem with_locals]. rewrite S2. exact Fv. }
    eapply wp_mono; [| apply (wp_conj _ _ _ _ _ _ _ (W2 M F (G ++ [v]) (with_locals s1 ls2) st hp1 cE He Hi2)
                                     (IH db _ c2 Gs2 codes c3 Hds BG' E2 M F (G ++ [v]) (with_locals s1 ls2) st hp1 cE a b He Hi2 Hb1 HG2))].
    intros s3 st3 [[-> [hp3 [Gr3 [G3 [Ed3 Hi3]]]]] HF3].
    intros hp' G' Gr E. cbn [run_defs] in E. rewrite Ev in E.
    rewrite <- (grown_top _ _ _ _ _ _ Gr (proj1 (proj2 (proj2 Gr3)))).
    exact (HF3 hp3 G' Gr3 E).
Qed.

End Defs.
