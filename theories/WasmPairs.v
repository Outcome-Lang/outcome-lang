(** * WasmPairs: [PSortPairs] by the natural merge sort of [WasmSortV]

    The pairs [GT [GT k; v]] of a key row [k] (flat columns [kts]) and a
    value [v] (type [vt]: a flat column or a right-nested tuple of them,
    [flat_val]) lie inline as [YT [YT kts; vt]]: the key record at offset
    0, the value after it. [pcmpb] compares two pairs as [Gir.pair_cmp]
    does: the key columns ([WasmRows.ccols] from offset 0), then the
    value ([vcode]); the first column that differs leaves the block. The
    sort is [WasmSortV.f_sortv] on that comparison block ([sortpairs_inst]).

    Not yet the hash grouping the coordinator asked for (hash of the key
    row, per-key value lists, sorting the distinct keys and each key's
    values): this instance is the plain sort, proved; the grouping core is
    to come in [WasmGroup]. *)

From Stdlib Require Import ZArith NArith List Bool String Lia Sorting.Sorted.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Order Rules Expr Gir GirFacts WasmSub WasmPrims GirWasm WasmBridge WasmRows WasmMerge WasmMergeV WasmSortV WasmSortCall.
From OC Require GirWasmProof GirProof.
Import ListNotations.

Local Open Scope Z_scope.

(** The value: a flat column, or an ol pair [YT [a; b]] of a flat column
    [a] and such a value [b] (a tuple of more columns nests to the right,
    [(a, (b, (c, d)))]). The pair [GT [x1; x2]] lies inline: [x1] at the
    value's address, [x2] at [up (galign b) (msize a)] after it. *)
Fixpoint flat_val (vt : gty) : bool :=
  match vt with
  | YT [a; b] => flat_col a && flat_val b
  | _ => flat_col vt
  end.

(** Compares two values at offset [o] from the addresses in [ka] and
    [kb] as [value_cmp] does: the first column, then the rest (a
    [VPair]'s order); the first column that differs leaves the block. *)
Fixpoint vcode (kstr ka kb kt : nat) (vt : gty) (o : N) : list instr :=
  match vt with
  | YT [a; b] => ccol kstr ka kb kt a o ++ vcode kstr ka kb kt b (o + up (galign b) (msize a))
  | _ => ccol kstr ka kb kt vt o
  end.

(** The key columns from offset 0, then the value at its field offset. *)
Definition pcmpb (kstr ka kb kt : nat) (kts : list gty) (vt : gty) : instr :=
  IBlock (Some I64) (ccols kstr ka kb kt kts 0 ++ vcode kstr ka kb kt vt (up (galign vt) (up 8 0 + msize (YT kts))) ++ [IConst I64 0]).

(** ** The pair order *)

Definition good_pair (g : gv) : Prop :=
  exists k v u w, g = GT [GT k; v] /\ decs k = Some u /\ dec v = Some w.

Lemma dec_inj : forall a b w, dec a = Some w -> dec b = Some w -> a = b.
Proof.
  intros a b w Ha Hb. assert (E : [a] = [b]); [| injection E; auto].
  apply (decs_inj _ _ [w]); unfold decs; cbn [map all_some]; [rewrite Ha | rewrite Hb]; reflexivity.
Qed.

Lemma pair_cmp_vals : forall k1 v1 u1 w1 k2 v2 u2 w2, decs k1 = Some u1 -> dec v1 = Some w1 ->
  decs k2 = Some u2 -> dec v2 = Some w2 ->
  pair_cmp (GT [GT k1; v1]) (GT [GT k2; v2]) = match vals_cmp u1 u2 with Eq => value_cmp w1 w2 | c => c end.
Proof.
  intros k1 v1 u1 w1 k2 v2 u2 w2 D1 E1 D2 E2. unfold pair_cmp, row_cmp, gcmp. rewrite D1, D2, E1, E2. reflexivity.
Qed.

Lemma vals_cmp_refl' : forall u, vals_cmp u u = Eq.
Proof. intros u. rewrite vals_cmp_enc. apply value_cmp_refl. Qed.

Lemma vals_cmp_anti' : forall u w, vals_cmp w u = CompOpp (vals_cmp u w).
Proof. intros u w. rewrite !vals_cmp_enc. apply value_cmp_antisym. Qed.

Lemma vals_cmp_trans' : forall a b c, vals_cmp a b = Lt -> vals_cmp b c = Lt -> vals_cmp a c = Lt.
Proof. intros a b c. rewrite !vals_cmp_enc. apply value_cmp_trans. Qed.

Lemma pair_heq : forall a b, good_pair a -> good_pair b -> pair_cmp a b = Eq -> a = b.
Proof.
  intros a b [k1 [v1 [u1 [w1 [-> [D1 E1]]]]]] [k2 [v2 [u2 [w2 [-> [D2 E2]]]]]] H.
  rewrite (pair_cmp_vals _ _ _ _ _ _ _ _ D1 E1 D2 E2) in H.
  destruct (vals_cmp u1 u2) eqn:C; try discriminate.
  apply vals_cmp_eq in C. subst u2. apply value_cmp_eq in H. subst w2.
  rewrite (decs_inj _ _ _ D1 D2), (dec_inj _ _ _ E1 E2). reflexivity.
Qed.

Lemma pair_hrefl : forall a, good_pair a -> pair_cmp a a = Eq.
Proof.
  intros a [k1 [v1 [u1 [w1 [-> [D1 E1]]]]]].
  rewrite (pair_cmp_vals _ _ _ _ _ _ _ _ D1 E1 D1 E1), vals_cmp_refl'. apply value_cmp_refl.
Qed.

Lemma pair_hanti : forall a b, good_pair a -> good_pair b -> pair_cmp b a = CompOpp (pair_cmp a b).
Proof.
  intros a b [k1 [v1 [u1 [w1 [-> [D1 E1]]]]]] [k2 [v2 [u2 [w2 [-> [D2 E2]]]]]].
  rewrite (pair_cmp_vals _ _ _ _ _ _ _ _ D1 E1 D2 E2), (pair_cmp_vals _ _ _ _ _ _ _ _ D2 E2 D1 E1).
  rewrite (vals_cmp_anti' u1 u2). destruct (vals_cmp u1 u2); cbn [CompOpp]; try reflexivity. apply value_cmp_antisym.
Qed.

Lemma pair_htrans : forall a b c, good_pair a -> good_pair b -> good_pair c ->
  pair_cmp a b = Lt -> pair_cmp b c = Lt -> pair_cmp a c = Lt.
Proof.
  intros a b c [k1 [v1 [u1 [w1 [-> [D1 E1]]]]]] [k2 [v2 [u2 [w2 [-> [D2 E2]]]]]] [k3 [v3 [u3 [w3 [-> [D3 E3]]]]]] H12 H23.
  rewrite (pair_cmp_vals _ _ _ _ _ _ _ _ D1 E1 D2 E2) in H12.
  rewrite (pair_cmp_vals _ _ _ _ _ _ _ _ D2 E2 D3 E3) in H23.
  rewrite (pair_cmp_vals _ _ _ _ _ _ _ _ D1 E1 D3 E3).
  destruct (vals_cmp u1 u2) eqn:C12; try discriminate; destruct (vals_cmp u2 u3) eqn:C23; try discriminate.
  - apply vals_cmp_eq in C12, C23. subst. rewrite vals_cmp_refl'. exact (value_cmp_trans _ _ _ H12 H23).
  - apply vals_cmp_eq in C12. subst. rewrite C23. reflexivity.
  - apply vals_cmp_eq in C23. subst. rewrite C12. reflexivity.
  - rewrite (vals_cmp_trans' _ _ _ C12 C23). reflexivity.
Qed.

(** ** Values *)

Lemma flat_val_ind (P : gty -> Prop) :
  (forall t, flat_col t = true -> P t) ->
  (forall a b, flat_col a = true -> flat_val b = true -> P b -> P (YT [a; b])) ->
  forall vt, flat_val vt = true -> P vt.
Proof.
  intros Hf Hp. fix IH 1. intros vt Hv.
  destruct vt as [| | | | | ts | | | | | |]; try (apply Hf; exact Hv).
  destruct ts as [|a [|b [|c ts]]]; try (apply Hf; exact Hv).
  cbn [flat_val] in Hv. apply andb_true_iff in Hv as [Ha Hb]. exact (Hp a b Ha Hb (IH b Hb)).
Qed.

Lemma up_zero : forall k, (1 <= k)%N -> up k 0 = 0%N.
Proof. intros k Hk. unfold up. rewrite N.add_0_l, N.div_small by lia. reflexivity. Qed.

Lemma rmem_pair : forall m lim a b p x, rmem m lim (YT [a; b]) p x ->
  exists x1 x2, x = GT [x1; x2] /\ rmem m lim a p x1 /\ rmem m lim b (p + up (galign b) (msize a)) x2.
Proof.
  intros m lim a b p x H. destruct x as [| | | | l | | | | | |]; cbn [rmem] in H; try contradiction.
  destruct l as [|x1 [|x2 [|]]]; cbn [flds] in H; try (exfalso; tauto).
  destruct H as [H1 [H2 _]]. rewrite (up_zero _ (galign_pos a)), N.add_0_r in H1.
  rewrite (up_zero _ (galign_pos a)), N.add_0_l in H2. exists x1, x2. auto.
Qed.

Lemma rmem_pair_intro : forall m lim a b p x1 x2,
  rmem m lim a p x1 -> rmem m lim b (p + up (galign b) (msize a)) x2 -> rmem m lim (YT [a; b]) p (GT [x1; x2]).
Proof.
  intros m lim a b p x1 x2 H1 H2. cbn [rmem flds].
  rewrite (up_zero _ (galign_pos a)), N.add_0_r, N.add_0_l. exact (conj H1 (conj H2 I)).
Qed.

Lemma val_dec : forall m lim vt a x, flat_val vt = true -> rmem m lim vt a x -> exists w, dec x = Some w.
Proof.
  intros m lim vt a x Hv. revert a x.
  refine (flat_val_ind (fun vt => forall a x, rmem m lim vt a x -> exists w, dec x = Some w) _ _ vt Hv).
  - intros t Ht a x H. exact (rmem_dec _ _ _ _ _ Ht H).
  - intros t1 t2 H1 _ IH a x H. destruct (rmem_pair _ _ _ _ _ _ H) as [x1 [x2 [-> [Hx1 Hx2]]]].
    destruct (rmem_dec _ _ _ _ _ H1 Hx1) as [d1 E1]. destruct (IH _ _ Hx2) as [d2 E2].
    exists (VPair d1 d2). cbn [dec]. rewrite E1, E2. reflexivity.
Qed.

Lemma val_reloc : forall m0 m1 hp lim1, same_below hp m0 m1 -> (hp <= lim1)%N -> forall t src dst x, flat_val t = true ->
  rmem m0 hp t src x -> (forall j, (j < msize t)%N -> (src + j < hp)%N -> m1 (dst + j)%N = m0 (src + j)%N) ->
  (dst + msize t <= lim1)%N -> rmem m1 lim1 t dst x.
Proof.
  intros m0 m1 hp lim1 Hs Hl t src dst x Hv. revert src dst x.
  refine (flat_val_ind (fun t => forall src dst x, rmem m0 hp t src x ->
    (forall j, (j < msize t)%N -> (src + j < hp)%N -> m1 (dst + j)%N = m0 (src + j)%N) ->
    (dst + msize t <= lim1)%N -> rmem m1 lim1 t dst x) _ _ t Hv).
  - intros t' Ht src dst x. exact (field_reloc m0 m1 hp lim1 Hs Hl t' src dst x Ht).
  - intros a b Ha _ IH src dst x H Hb Hd.
    destruct (rmem_pair _ _ _ _ _ _ H) as [x1 [x2 [-> [H1 H2]]]].
    pose proof (msize_YT_fend [a; b]) as Fe. cbn [fend fold_left] in Fe.
    pose proof (up_ge (galign b) (up (galign a) 0 + msize a) (galign_pos b)) as U.
    rewrite (up_zero _ (galign_pos a)), N.add_0_l in Fe, U.
    apply rmem_pair_intro.
    + apply (field_reloc m0 m1 hp lim1 Hs Hl a src dst x1 Ha H1); [| lia].
      intros j Hj Hh. apply Hb; [lia | exact Hh].
    + apply (IH _ _ x2 H2); [| lia].
      intros j Hj Hh. rewrite <- !N.add_assoc. apply Hb; [lia | rewrite N.add_assoc; exact Hh].
Qed.

(** ** The comparison block *)

Section PCmp.
  Variables (M : wmodule) (kstr ka kb kt : nat) (F : nat).
  Hypothesis Hstr : nth_error (wm_funcs M) kstr = Some f_strcmp.
  Hypothesis Hat : ka <> kt.
  Hypothesis Hbt : kb <> kt.
  Variables (pa pb : Z) (m : mem) (gs : list val) (lim : N).
  Hypothesis Hpa : 0 <= pa < 2 ^ 32.
  Hypothesis Hpb : 0 <= pb < 2 ^ 32.
  Hypothesis Hlim : (lim <= mem_size m)%N.
  Hypothesis H32 : (lim < 2 ^ 32)%N.
  Hypothesis HF : (N.to_nat lim < F)%nat.

  Lemma lok_upd' : forall L z, lok ka kb kt pa pb L -> lok ka kb kt pa pb (upd L kt (V32 z)).
  Proof.
    intros L z [A [B [x0 C]]]. split; [| split].
    - rewrite nth_upd_ne by exact Hat. exact A.
    - rewrite nth_upd_ne by exact Hbt. exact B.
    - exists z. eapply nth_upd_eq. exact C.
  Qed.

  Lemma vcode_spec : forall vt, flat_val vt = true -> forall o L x y, lok ka kb kt pa pb L ->
    rmem (mem_bytes m) lim vt (Z.to_N pa + o) x -> rmem (mem_bytes m) lim vt (Z.to_N pb + o) y ->
    exists u w, dec x = Some u /\ dec y = Some w /\
      cout kt m gs L (value_cmp u w) (seq (step M (exec (S F) M)) (vcode kstr ka kb kt vt o) (mk_state L gs m) []).
  Proof.
    refine (flat_val_ind _ _ _).
    - intros t Ht o L x y HL Hx Hy.
      destruct (ccol_spec M kstr ka kb kt F Hstr Hat Hbt pa pb m gs lim Hpa Hpb Hlim H32 HF t o L x y HL Ht Hx Hy)
        as [u [w [Du [Dw C]]]].
      exists u, w. split; [exact Du | split; [exact Dw |]].
      destruct t; try discriminate Ht; exact C.
    - intros a b Ha Hb IH o L x y HL Hx Hy.
      destruct (rmem_pair _ _ _ _ _ _ Hx) as [x1 [x2 [-> [Hx1 Hx2]]]].
      destruct (rmem_pair _ _ _ _ _ _ Hy) as [y1 [y2 [-> [Hy1 Hy2]]]].
      rewrite <- N.add_assoc in Hx2, Hy2.
      destruct (ccol_spec M kstr ka kb kt F Hstr Hat Hbt pa pb m gs lim Hpa Hpb Hlim H32 HF a o L x1 y1 HL Ha Hx1 Hy1)
        as [u1 [w1 [Du1 [Dw1 C1]]]].
      cbn [vcode]. rewrite seq_app.
      destruct (value_cmp u1 w1) eqn:E1; cbn [cout] in C1; destruct C1 as [z E]; rewrite E.
      + destruct (IH _ (upd L kt (V32 z)) x2 y2 (lok_upd' L z HL) Hx2 Hy2) as [u2 [w2 [Du2 [Dw2 C2]]]].
        exists (VPair u1 u2), (VPair w1 w2). cbn [dec]. rewrite Du1, Du2, Dw1, Dw2.
        split; [reflexivity | split; [reflexivity |]].
        cbn [value_cmp]. rewrite E1.
        destruct (value_cmp u2 w2); cbn [cout] in C2 |- *; destruct C2 as [z' E']; rewrite E', upd_upd;
          eexists; reflexivity.
      + destruct (val_dec _ _ _ _ _ Hb Hx2) as [u2 Du2]. destruct (val_dec _ _ _ _ _ Hb Hy2) as [w2 Dw2].
        exists (VPair u1 u2), (VPair w1 w2). cbn [dec]. rewrite Du1, Du2, Dw1, Dw2.
        split; [reflexivity | split; [reflexivity |]].
        cbn [value_cmp]. rewrite E1. cbn [cout seq]. eexists. reflexivity.
      + destruct (val_dec _ _ _ _ _ Hb Hx2) as [u2 Du2]. destruct (val_dec _ _ _ _ _ Hb Hy2) as [w2 Dw2].
        exists (VPair u1 u2), (VPair w1 w2). cbn [dec]. rewrite Du1, Du2, Dw1, Dw2.
        split; [reflexivity | split; [reflexivity |]].
        cbn [value_cmp]. rewrite E1. cbn [cout seq]. eexists. reflexivity.
  Qed.

  Lemma pcmpb_spec : forall kts vt L x y st, lok ka kb kt pa pb L -> forallb flat_col kts = true -> flat_val vt = true ->
    rmem (mem_bytes m) lim (YT [YT kts; vt]) (Z.to_N pa) x -> rmem (mem_bytes m) lim (YT [YT kts; vt]) (Z.to_N pb) y ->
    good_pair x /\ good_pair y /\
    exists z, step M (exec (S F) M) (pcmpb kstr ka kb kt kts vt) (mk_state L gs m) st =
      ONormal (mk_state (upd L kt (V32 z)) gs m) (V64 (wrap I64 (cmp_int (pair_cmp x y))) :: st).
  Proof.
    intros kts vt L x y st HL Hk Hv Hx Hy.
    destruct x as [| | | | lx | | | | | |]; cbn [rmem] in Hx; try contradiction.
    destruct y as [| | | | ly | | | | | |]; cbn [rmem] in Hy; try contradiction.
    destruct lx as [|x1 [|x2 [|]]]; cbn [flds] in Hx; try (exfalso; tauto).
    destruct ly as [|y1 [|y2 [|]]]; cbn [flds] in Hy; try (exfalso; tauto).
    destruct Hx as [Hx1 [Hx2 _]]. destruct Hy as [Hy1 [Hy2 _]].
    destruct x1 as [| | | | k1 | | | | | |]; cbn [rmem] in Hx1; try contradiction.
    destruct y1 as [| | | | k2 | | | | | |]; cbn [rmem] in Hy1; try contradiction.
    change (up (galign (YT kts)) 0) with 0%N in Hx1, Hy1. rewrite N.add_0_r in Hx1, Hy1.
    change (up (galign (YT kts)) 0) with (up 8 0) in Hx2, Hy2.
    destruct (val_dec _ _ vt _ x2 Hv Hx2) as [a2 Ea2].
    destruct (val_dec _ _ vt _ y2 Hv Hy2) as [b2 Eb2].
    destruct (ccols_spec M kstr ka kb kt F Hstr Hat Hbt pa pb m gs lim Hpa Hpb Hlim H32 HF kts 0 L k1 k2 HL Hk Hx1 Hy1)
      as [u [w [Du [Dw C1]]]].
    split; [exists k1, x2, u, a2; auto |]. split; [exists k2, y2, w, b2; auto |].
    rewrite (pair_cmp_vals _ _ _ _ _ _ _ _ Du Ea2 Dw Eb2).
    unfold pcmpb. rewrite step_block0, seq_app.
    destruct (vals_cmp u w) eqn:E1; cbn [cout] in C1; destruct C1 as [z E]; rewrite E.
    - rewrite seq_app.
      destruct (vcode_spec vt Hv _ (upd L kt (V32 z)) x2 y2 (lok_upd' L z HL) Hx2 Hy2) as [u3 [w3 [Du3 [Dw3 C2]]]].
      rewrite Ea2 in Du3. rewrite Eb2 in Dw3. injection Du3 as <-. injection Dw3 as <-.
      destruct (value_cmp a2 b2); cbn [cout] in C2; destruct C2 as [z' E']; rewrite E', upd_upd;
        cbn [seq step exec_basic mkval block_out bt_arity Datatypes.length Nat.eqb Nat.leb firstn List.app];
        exists z'; reflexivity.
    - cbn [block_out bt_arity Datatypes.length Nat.leb firstn List.app]. exists z. reflexivity.
    - cbn [block_out bt_arity Datatypes.length Nat.leb firstn List.app]. exists z. reflexivity.
  Qed.
End PCmp.

(** ** The instance *)

Definition f_sortpairs (kts : list gty) (vt : gty) : func := f_sortv (YT [YT kts; vt]) (pcmpb 1 0 2 8 kts vt).

Section Pairs.
  Variables (kts : list gty) (vt : gty).
  Hypothesis Hk : forallb flat_col kts = true.
  Hypothesis Hv : flat_val vt = true.

  Lemma pairs_cmp : forall M, nth_error (wm_funcs M) 1 = Some f_strcmp ->
    forall F m lim L gs st pa pb x y, (N.to_nat lim + 1 < F)%nat -> (lim <= mem_size m)%N -> (lim < 2 ^ 32)%N ->
    0 <= pa < 2 ^ 32 -> 0 <= pb < 2 ^ 32 ->
    nth_error L 0 = Some (V32 pa) -> nth_error L 2 = Some (V32 pb) -> (exists x0, nth_error L 8 = Some (V32 x0)) ->
    rmem (mem_bytes m) lim (YT [YT kts; vt]) (Z.to_N pa) x -> rmem (mem_bytes m) lim (YT [YT kts; vt]) (Z.to_N pb) y ->
    exists z, step M (exec F M) (pcmpb 1 0 2 8 kts vt) (mk_state L gs m) st =
      ONormal (mk_state (upd L 8 (V32 z)) gs m) (V64 (wrap I64 (cmp_int (pair_cmp x y))) :: st).
  Proof.
    intros M Hstr F m lim L gs st pa pb x y HF Hl H32 Hpa Hpb L0 L2 L8 Hx Hy.
    destruct F as [|F]; [lia |].
    destruct (pcmpb_spec M 1 0 2 8 F Hstr ltac:(discriminate) ltac:(discriminate) pa pb m gs lim Hpa Hpb Hl H32
                ltac:(lia) kts vt L x y st (conj L0 (conj L2 L8)) Hk Hv Hx Hy) as [_ [_ E]].
    exact E.
  Qed.

  Lemma pairs_reloc : forall m0 m1 hp lim1 src dst v, same_below hp m0 m1 -> (hp <= lim1)%N ->
    rmem m0 hp (YT [YT kts; vt]) src v ->
    (forall j, (j < msize (YT [YT kts; vt]))%N -> (src + j < hp)%N -> m1 (dst + j)%N = m0 (src + j)%N) ->
    (dst + msize (YT [YT kts; vt]) <= lim1)%N -> rmem m1 lim1 (YT [YT kts; vt]) dst v.
  Proof.
    intros m0 m1 hp lim1 src dst v Hs Hl Hr Hb Hd.
    pose proof (msize_YT_fend [YT kts; vt]) as Fe. cbn [fend fold_left] in Fe.
    pose proof (up_ge (galign vt) (up (galign (YT kts)) 0 + msize (YT kts)) (galign_pos vt)) as U.
    destruct v as [| | | | l | | | | | |]; cbn [rmem] in Hr |- *; try contradiction.
    destruct l as [|x1 [|x2 [|]]]; cbn [flds] in Hr |- *; try (exfalso; tauto).
    destruct Hr as [H1 [H2 _]]. split; [| split; [| exact I]].
    - change (up (galign (YT kts)) 0) with 0%N in H1 |- *. rewrite N.add_0_r in H1 |- *.
      change (up (galign (YT kts)) 0) with 0%N in Fe, U.
      apply (row_reloc m0 m1 hp lim1 Hs Hl kts src dst x1 Hk H1); [| lia].
      intros j Hj Hh. apply Hb; [lia | exact Hh].
    - apply (val_reloc m0 m1 hp lim1 Hs Hl vt _ _ x2 Hv H2); [| lia].
      intros j Hj Hh. rewrite <- !N.add_assoc. apply Hb; [lia | rewrite N.add_assoc; exact Hh].
  Qed.

  Lemma pairs_good : forall m lim a v, rmem m lim (YT [YT kts; vt]) a v -> good_pair v.
  Proof.
    intros m lim a v H. destruct v as [| | | | l | | | | | |]; cbn [rmem] in H; try contradiction.
    destruct l as [|x1 [|x2 [|]]]; cbn [flds] in H; try (exfalso; tauto). destruct H as [H1 [H2 _]].
    destruct x1 as [| | | | k | | | | | |]; cbn [rmem] in H1; try contradiction.
    destruct (flds_decs _ _ _ _ _ _ Hk H1) as [u Du]. destruct (val_dec _ _ _ _ _ Hv H2) as [w Dw].
    exists k, x2, u, w. auto.
  Qed.
End Pairs.

Theorem sortpairs_inst : forall L kts vt n t, nth_error (pl_funcs L) 0 = Some f_strcmp ->
  forallb flat_col kts = true -> flat_val vt = true ->
  (0 < msize (YT [YT kts; vt]))%N -> (msize (YT [YT kts; vt]) < 2 ^ 31)%N ->
  inst_ok GirWasm.alloc L (PSortPairs n t) [YL (YT [YT kts; vt])] (YV (YT [YT kts; vt])) (f_sortpairs kts vt).
Proof.
  intros L kts vt n t Hl Hk Hv Hsz Hszb. split; [reflexivity | split; [reflexivity |]].
  intros M k s st hp ws vs Hpre Hkk Har Hargs.
  pose proof (lib_prefix_funcs L M 0 f_strcmp Hpre Hl) as Hstr.
  pose proof (lib_prefix_alloc L M Hpre) as H0.
  destruct (rflats1 _ _ _ _ _ Hargs) as [v [-> A]].
  destruct (rflat_YL _ _ _ _ _ A) as [pl [l [-> [-> [Hpl Hc]]]]].
  assert (Hps : prim_sem (PSortPairs n t) [GL l] = Some (GL (sort_dedup pair_cmp l))) by reflexivity.
  rewrite Hps.
  destruct s as [locs g m].
  pose proof Har as Har0. destruct Har0 as [g' [Eg _]]. cbn [s_globals s_mem s_locals] in *. subst g.
  assert (E : forall F, (2 * List.length l + big + 40 <= F)%nat ->
    step M (exec F M) (ICall k) (mk_state locs (V32 (Z.of_N hp) :: g') m) (V32 pl :: st) = OTrap \/
    exists m' hp' p cnt,
      step M (exec F M) (ICall k) (mk_state locs (V32 (Z.of_N hp) :: g') m) (V32 pl :: st) =
      ONormal (mk_state locs (V32 (Z.of_N hp') :: g') m') (V32 cnt :: V32 p :: st) /\
      arena (V32 (Z.of_N hp') :: g') m' hp' /\ (hp <= hp')%N /\ same_below hp (mem_bytes m) (mem_bytes m') /\
      rflat (mem_bytes m') hp' (YV (YT [YT kts; vt])) [V32 p; V32 cnt] (GL (sort_dedup pair_cmp l))).
  { intros F HF.
    exact (sortv_run M (YT [YT kts; vt]) (pcmpb 1 0 2 8 kts vt) pair_cmp Hsz Hszb (WasmCopy.msize_YT_mod8 _) (pairs_cmp kts vt Hk Hv M Hstr)
             (pairs_reloc kts vt Hk Hv) good_pair pair_heq pair_hrefl pair_hanti pair_htrans
             (pairs_good kts vt Hk Hv) k locs g' m hp pl l st F H0 Hkk Har Hpl Hc HF). }
  cbn [rev List.app].
  split.
  - apply call_spec_fuel with (N := (2 * List.length l + big + 40)%nat). intros F HF.
    destruct (E F HF) as [Et | [m' [hp' [p [cnt [Eo [Ar [Hh [Sb R]]]]]]]]]; [rewrite Et; exact I |].
    rewrite Eo. cbn [call_spec]. exists (GL (sort_dedup pair_cmp l)), hp', [V32 p; V32 cnt].
    cbn [s_locals s_globals s_mem tl rev List.app]. auto 10.
  - intros v _. exists (2 * List.length l + big + 40)%nat.
    destruct (E _ (le_n _)) as [Et | [m' [hp' [p [cnt [Eo _]]]]]]; [rewrite Et | rewrite Eo]; discriminate.
Qed.

Print Assumptions sortpairs_inst.
