(** * Kept ordered lists for pages: the tick theorem of [gendk]

    [crepdk]: gend's carried tables stand for the state as [crepd] says,
    and each page's kept base and overlays, after them, stand for its
    source's rows in the state ([krep]). [gendk_load_spec] and
    [gendk_tick_spec] are [GirDelta.gend_load_spec] and [gend_tick_spec]
    for [gendk]: their proofs, with the strata of [kstrata]
    ([GirDeltaPageStrata.kstrata_ok]) and the kept lists' next tables
    ([GirDeltaPageNext.knext_ok]). *)

From Stdlib Require Import ZArith String List Bool Lia Sorting.Sorted.
From OC Require Import Types Order Expr Rules Safety Semantics Plan Incr IncrProof Gir GirFacts GirGen GirProof GirCarried GirInPlace GirSkip GirSkipW GirIndex GirDeltaSub GirDelta GirDeltaOrder GirDeltaPage GirDeltaPageSem GirDeltaPageCode GirDeltaPageWin GirDeltaPageStrata GirDeltaPageNext.
From OC Require TopK.
Import ListNotations.

(** ** What the carried tables stand for *)

Definition crepdk (fuel : nat) (p : prog) (t : ctabs) (s : db) : Prop :=
  let nc0 := length (states_of p) + length (wheads p) + 1 + 2 * length (delta_states p) in
  length t = nc0 + 3 * length (pspecs p) /\ crepd fuel p (firstn nc0 t) s /\
  forall j ps, nth_error (pspecs p) j = Some ps -> exists KB KP KM,
    nth_error t (nc0 + 3 * j) = Some (GA KB) /\ nth_error t (nc0 + 3 * j + 1) = Some (GA KP) /\
    nth_error t (nc0 + 3 * j + 2) = Some (GA KM) /\ oinv KB KP KM /\
    krep (ps_lv ps) (rel_args (ps_src ps) s) (oview KB KP KM).

Lemma crepdk_sorted : forall fuel p t s, crepdk fuel p t s -> StronglySorted flt s.
Proof. intros fuel p t s [_ [H _]]. exact (crepd_sorted _ _ _ _ H). Qed.

(** ** The checks of [pk_okb] *)

Lemma leaves_eqb_eq : forall a b, leaves_eqb a b = true -> a = b.
Proof.
  induction a as [|x a IH]; intros [|y b] H; cbn in H; try discriminate; [reflexivity |].
  apply andb_true_iff in H as [Hx H]. f_equal; [| exact (IH b H)].
  destruct x as [i|c i]; destruct y as [j|d j]; cbn in Hx; try discriminate.
  - apply PeanoNat.Nat.eqb_eq in Hx. subst. reflexivity.
  - apply andb_true_iff in Hx as [E1 E2]. apply Z.eqb_eq in E1. apply PeanoNat.Nat.eqb_eq in E2. subst. reflexivity.
Qed.

Lemma hsrcs_eqb_eq : forall a b, hsrcs_eqb a b = true -> a = b.
Proof.
  induction a as [|x a IH]; intros [|y b] H; cbn in H; try discriminate; [reflexivity |].
  apply andb_true_iff in H as [Hx H]. f_equal; [| exact (IH b H)].
  destruct x as [i| |i]; destruct y as [j| |j]; cbn in Hx; try discriminate; try reflexivity;
    apply PeanoNat.Nat.eqb_eq in Hx; subst; reflexivity.
Qed.

Lemma coll_is_ok : forall ps r, coll_is ps r = true ->
  coll_parts r = Some (ps_hc ps, ps_in ps, ps_ka ps, ps_np ps, ps_src ps, ps_ns ps, ps_lv ps).
Proof.
  intros ps r H. unfold coll_is in H. destruct (coll_parts r) as [[[[[[[hc Ir] ka] np] Sr] ns] ls]|]; [| discriminate].
  repeat match type of H with (_ && _) = true => apply andb_true_iff in H as [H ?] end.
  repeat match goal with Hx : String.eqb _ _ = true |- _ => apply String.eqb_eq in Hx; subst
                       | Hx : Nat.eqb _ _ = true |- _ => apply PeanoNat.Nat.eqb_eq in Hx; subst
                       | Hx : leaves_eqb _ _ = true |- _ => apply leaves_eqb_eq in Hx; subst end.
  reflexivity.
Qed.

Lemma win_is_ok : forall ps r, win_is ps r = true ->
  win_parts (ps_hc ps) (ps_in ps) (ps_ka ps) (length (ps_lv ps)) r = Some (ps_hw ps, ps_np ps, ps_lo ps, ps_hi ps, ps_hs ps).
Proof.
  intros ps r H. unfold win_is in H. destruct (win_parts _ _ _ _ r) as [[[[[hw np] lo] hi] hs]|]; [| discriminate].
  repeat match type of H with (_ && _) = true => apply andb_true_iff in H as [H ?] end.
  repeat match goal with Hx : String.eqb _ _ = true |- _ => apply String.eqb_eq in Hx; subst
                       | Hx : Nat.eqb _ _ = true |- _ => apply PeanoNat.Nat.eqb_eq in Hx; subst
                       | Hx : TopK.ctree_eqb _ _ = true |- _ => apply TopK.ctree_eqb_eq in Hx; subst
                       | Hx : hsrcs_eqb _ _ = true |- _ => apply hsrcs_eqb_eq in Hx; subst end.
  reflexivity.
Qed.

Lemma list_eq_dec_b_eq : forall a b, list_eq_dec_b a b = true -> a = b.
Proof. intros a b H. unfold list_eq_dec_b in H. destruct (list_eq_dec ty_eq_dec a b); [exact e | discriminate]. Qed.

Lemma hs_okb_ok : forall np nl hs, hs_okb np nl hs = true -> hs_ok np nl hs.
Proof.
  intros np nl hs H. unfold hs_okb in H. apply Forall_forall. intros h Hh. rewrite forallb_forall in H. specialize (H h Hh).
  destruct h; [apply PeanoNat.Nat.ltb_lt; exact H | exact I | apply PeanoNat.Nat.ltb_lt; exact H].
Qed.

(** One page's facts, from the check. *)
Lemma pk_okb_page : forall D PS ss ps, pk_okb D PS ss = true -> In ps PS ->
  (forall rs r, In rs ss -> In r rs -> head r <> ps_src ps /\ head r <> ps_in ps) /\
  (forall rs r, In rs ss -> In r rs -> head r = ps_hc ps ->
     rs = [r] /\ check_rule D r = true /\
     coll_parts r = Some (ps_hc ps, ps_in ps, ps_ka ps, ps_np ps, ps_src ps, ps_ns ps, ps_lv ps)) /\
  (forall rs r, In rs ss -> In r rs -> head r = ps_hw ps ->
     rs = [r] /\ check_rule D r = true /\
     win_parts (ps_hc ps) (ps_in ps) (ps_ka ps) (length (ps_lv ps)) r = Some (ps_hw ps, ps_np ps, ps_lo ps, ps_hi ps, ps_hs ps)) /\
  (exists th, cols D (ps_hc ps) = Some th /\ length th = 2) /\ cols D (ps_hw ps) = Some (ps_hts ps) /\
  cols D (ps_src ps) = Some (ps_ts ps) /\ (exists tsI, cols D (ps_in ps) = Some tsI /\ length tsI = ps_np ps) /\
  hs_ok (ps_np ps) (length (ps_lv ps)) (ps_hs ps) /\ length (ps_hs ps) = length (ps_hts ps) /\
  ps_ns ps = length (ps_ts ps) /\ covers (ps_ns ps) (ps_lv ps) = true /\ ps_lv ps <> [] /\ In (ps_hc ps) (heads (concat ss)).
Proof.
  intros D PS ss ps H Hin. unfold pk_okb in H. rewrite forallb_forall in H. specialize (H ps Hin).
  apply andb_true_iff in H as [H Hex]. apply andb_true_iff in H as [H Hne]. apply andb_true_iff in H as [H Hcv]. apply andb_true_iff in H as [H Hns].
  apply andb_true_iff in H as [H Lhs]. apply andb_true_iff in H as [H Hhs]. apply andb_true_iff in H as [H HI].
  apply andb_true_iff in H as [H HS]. apply andb_true_iff in H as [H Hw]. apply andb_true_iff in H as [Hrs Hc].
  rewrite forallb_forall in Hrs.
  assert (Hr : forall rs r, In rs ss -> In r rs -> _) by (intros rs r Hrs0 Hr0; pose proof (Hrs rs Hrs0) as X; rewrite forallb_forall in X; exact (X r Hr0)).
  split.
  { intros rs r Hrs0 Hr0. pose proof (Hr rs r Hrs0 Hr0) as X. cbv beta in X.
    apply andb_true_iff in X as [X _]. apply andb_true_iff in X as [X _]. apply andb_true_iff in X as [X1 X2].
    apply negb_true_iff, String.eqb_neq in X1, X2. auto. }
  assert (Sg : forall rs r, In r rs -> single rs = true -> rs = [r]).
  { intros rs r Hr0 Hs. destruct rs as [|r0 [|]]; try discriminate. destruct Hr0 as [<- | []]. reflexivity. }
  split.
  { intros rs r Hrs0 Hr0 Eh. pose proof (Hr rs r Hrs0 Hr0) as X. cbv beta in X.
    apply andb_true_iff in X as [X _]. apply andb_true_iff in X as [_ X]. rewrite Eh, String.eqb_refl in X. cbn in X.
    apply andb_true_iff in X as [X Hcl]. apply andb_true_iff in X as [Hs Hck].
    split; [exact (Sg rs r Hr0 Hs) |]. split; [exact Hck | exact (coll_is_ok ps r Hcl)]. }
  split.
  { intros rs r Hrs0 Hr0 Eh. pose proof (Hr rs r Hrs0 Hr0) as X. cbv beta in X.
    apply andb_true_iff in X as [_ X]. rewrite Eh, String.eqb_refl in X. cbn in X.
    apply andb_true_iff in X as [X Hwi]. apply andb_true_iff in X as [Hs Hck].
    split; [exact (Sg rs r Hr0 Hs) |]. split; [exact Hck | exact (win_is_ok ps r Hwi)]. }
  split; [destruct (cols D (ps_hc ps)) as [th|]; [apply PeanoNat.Nat.eqb_eq in Hc; eauto | discriminate] |].
  split; [destruct (cols D (ps_hw ps)) as [hts|]; [apply list_eq_dec_b_eq in Hw; subst; reflexivity | discriminate] |].
  split; [destruct (cols D (ps_src ps)) as [ts|]; [apply list_eq_dec_b_eq in HS; subst; reflexivity | discriminate] |].
  split; [destruct (cols D (ps_in ps)) as [tsI|]; [apply PeanoNat.Nat.eqb_eq in HI; eauto | discriminate] |].
  split; [exact (hs_okb_ok _ _ _ Hhs) |]. split; [apply PeanoNat.Nat.eqb_eq; exact Lhs |].
  split; [apply PeanoNat.Nat.eqb_eq; exact Hns |]. split; [exact Hcv |].
  split; [destruct (ps_lv ps); [discriminate | discriminate] |].
  apply existsb_exists in Hex as [rs [Hrs0 Hex]]. apply existsb_exists in Hex as [r [Hr0 Eh]]. apply String.eqb_eq in Eh.
  unfold heads. rewrite <- Eh. apply in_map, in_concat. exists rs. auto.
Qed.

(** ** gend's tables are the first ones *)

Lemma mview_firstn : forall p t,
  mview p (firstn (length (states_of p) + length (wheads p) + 1 + 2 * length (delta_states p)) t) = mview p t.
Proof.
  intros p t. unfold mview. apply map_ext_in. intros j Hj. apply in_seq in Hj.
  set (nc0 := length (states_of p) + length (wheads p) + 1 + 2 * length (delta_states p)).
  assert (F : forall x, x < nc0 -> nth_error (firstn nc0 t) x = nth_error t x).
  { intros x Hx. rewrite nth_error_firstn. destruct (Nat.ltb_spec x nc0); [reflexivity | lia]. }
  rewrite F by (unfold nc0; lia). destruct (nth_error t j) as [x|]; [| reflexivity].
  destruct (nth_error (states_of p) j) as [r|]; [| reflexivity]. destruct (mem r (delta_states p)) eqn:Em; [| reflexivity].
  apply mem_in in Em. pose proof (dindex_lt _ r Em) as Ld.
  rewrite !F by (unfold nc0; lia). reflexivity.
Qed.

(** ** Every page's kept list after a tick *)

Lemma knexts_ok : forall s s' PD G kv0 G',
  (forall j ps ga gl, nth_error PD j = Some (ps, (ga, gl)) ->
     exists KB KP KM va vd, nth_error G (kv0 + 3 * j) = Some (GA KB) /\ nth_error G (kv0 + 3 * j + 1) = Some (GA KP) /\
       nth_error G (kv0 + 3 * j + 2) = Some (GA KM) /\ oinv KB KP KM /\
       krep (ps_lv ps) (rel_args (ps_src ps) s) (oview KB KP KM) /\
       nth_error G ga = Some (raw_rows va) /\ nth_error G gl = Some (raw_rows vd) /\
       (forall vs, In vs va <-> In vs (rel_args (ps_src ps) s') /\ ~ In vs (rel_args (ps_src ps) s)) /\
       (forall vs, In vs vd <-> In vs (rel_args (ps_src ps) s) /\ ~ In vs (rel_args (ps_src ps) s')) /\
       covers (ps_ns ps) (ps_lv ps) = true /\
       Forall (fun vs => length vs = ps_ns ps) (rel_args (ps_src ps) s) /\
       Forall (fun vs => length vs = ps_ns ps) (rel_args (ps_src ps) s')) ->
  run_defs G (knexts PD kv0 (length G)) = Some G' ->
  forall j ps ga gl, nth_error PD j = Some (ps, (ga, gl)) -> exists KB' KP' KM',
    nth_error G' (length G + 11 * j + 7) = Some (GA KB') /\ nth_error G' (length G + 11 * j + 8) = Some (GA KP') /\
    nth_error G' (length G + 11 * j + 9) = Some (GA KM') /\ oinv KB' KP' KM' /\
    krep (ps_lv ps) (rel_args (ps_src ps) s') (oview KB' KP' KM').
Proof.
  intros s s' PD. induction PD as [|[ps0 [ga0 gl0]] PD IH]; intros G kv0 G' Hpre Hrun j ps ga gl Hj; [destruct j; discriminate |].
  cbn [knexts] in Hrun. rewrite run_defs_app in Hrun.
  destruct (run_defs G (knext ps0 kv0 (S kv0) (S (S kv0)) ga0 gl0 (length G))) as [G1|] eqn:H1; [| discriminate].
  assert (L1 : length G1 = length G + 11) by (rewrite (run_defs_length _ _ _ H1); reflexivity).
  destruct (run_defs_prefix _ _ _ Hrun) as [G2 E2].
  assert (P1 : forall x v, nth_error G1 x = Some v -> nth_error G' x = Some v) by (intros x v Hx; rewrite E2; apply nth_error_app_l, Hx).
  destruct (run_defs_prefix _ _ _ H1) as [G0 E1].
  assert (P0 : forall x v, nth_error G x = Some v -> nth_error G1 x = Some v) by (intros x v Hx; rewrite E1; apply nth_error_app_l, Hx).
  destruct j as [|j].
  - cbn in Hj. injection Hj as <- <- <-.
    destruct (Hpre 0 ps0 ga0 gl0 eq_refl) as [KB [KP [KM [va [vd [HB [HP [HM [Hinv [Hk [Ha [Hd [Ia [Id [Hc [Lv Lv']]]]]]]]]]]]]]]].
    rewrite PeanoNat.Nat.add_0_r in HB. replace (kv0 + 3 * 0 + 1) with (S kv0) in HP by lia. replace (kv0 + 3 * 0 + 2) with (S (S kv0)) in HM by lia.
    destruct (knext_ok G ps0 kv0 (S kv0) (S (S kv0)) ga0 gl0 KB KP KM _ _ va vd G1 HB HP HM Hinv Hk Ha Hd Ia Id Hc Lv Lv' H1)
      as [KB' [KP' [KM' [N7 [N8 [N9 [Hinv' Hk']]]]]]].
    exists KB', KP', KM'. rewrite PeanoNat.Nat.mul_0_r, PeanoNat.Nat.add_0_r.
    split; [exact (P1 _ _ N7) |]. split; [exact (P1 _ _ N8) |]. split; [exact (P1 _ _ N9) |]. auto.
  - cbn in Hj. replace (length G + 11) with (length G1) in Hrun by lia.
    destruct (IH G1 (kv0 + 3) G' ltac:(intros j' ps' ga' gl' Hj';
                destruct (Hpre (S j') ps' ga' gl' Hj') as [KB [KP [KM [va [vd [HB [HP [HM [Hinv [Hk [Ha [Hd R]]]]]]]]]]]];
                exists KB, KP, KM, va, vd;
                replace (kv0 + 3 + 3 * j') with (kv0 + 3 * S j') by lia; replace (kv0 + 3 + 3 * j' + 1) with (kv0 + 3 * S j' + 1) by lia;
                replace (kv0 + 3 + 3 * j' + 2) with (kv0 + 3 * S j' + 2) by lia;
                split; [exact (P0 _ _ HB) |]; split; [exact (P0 _ _ HP) |]; split; [exact (P0 _ _ HM) |];
                split; [exact Hinv |]; split; [exact Hk |]; split; [exact (P0 _ _ Ha) |]; split; [exact (P0 _ _ Hd) | exact R])
                Hrun j ps ga gl Hj) as [KB' [KP' [KM' [N7 [N8 [N9 R]]]]]].
    exists KB', KP', KM'. rewrite L1 in N7, N8, N9.
    replace (length G + 11 + 11 * j + 7) with (length G + 11 * S j + 7) in N7 by lia.
    replace (length G + 11 + 11 * j + 8) with (length G + 11 * S j + 8) in N8 by lia.
    replace (length G + 11 + 11 * j + 9) with (length G + 11 * S j + 9) in N9 by lia. auto.
Qed.

(** ** The load *)

Lemma nth_flat_map3 : forall {A B} (f : A -> list B) (l : list A) j x,
  (forall a, length (f a) = 3) -> nth_error l j = Some x ->
  nth_error (flat_map f l) (3 * j) = nth_error (f x) 0 /\ nth_error (flat_map f l) (3 * j + 1) = nth_error (f x) 1 /\
  nth_error (flat_map f l) (3 * j + 2) = nth_error (f x) 2.
Proof.
  intros A B f l. induction l as [|a l IH]; intros j x L3 Hj; [destruct j; discriminate |].
  cbn [flat_map]. destruct j as [|j]; cbn in Hj.
  - injection Hj as ->. destruct (f x) as [|b0 [|b1 [|b2 [|b3 r]]]] eqn:E; pose proof (L3 x) as Lx; rewrite E in Lx; cbn in Lx; try lia.
    cbn. auto.
  - destruct (IH j x L3 Hj) as [E1 [E2 E3]]. pose proof (L3 a) as La.
    rewrite !nth_error_app2 by lia. rewrite La.
    replace (3 * S j - 3) with (3 * j) by lia. replace (3 * S j + 1 - 3) with (3 * j + 1) by lia.
    replace (3 * S j + 2 - 3) with (3 * j + 2) by lia. auto.
Qed.

Lemma length_flat_map3 : forall {A B} (f : A -> list B) (l : list A), (forall a, length (f a) = 3) -> length (flat_map f l) = 3 * length l.
Proof. intros A B f l L3. induction l as [|a l IH]; [reflexivity |]. cbn [flat_map]. rewrite length_app, IH, L3. cbn. lia. Qed.

Lemma gendk_shape : forall fuel p g, gendk fuel p = Some g ->
  exists tys stys htys,
    all_some (map (fun r => option_map (fun ts => (r, ts)) (cols (decls p) r)) (rsort (map rname (decls p)))) = Some tys /\
    all_some (map (lookup tys) (states_of p)) = Some stys /\
    all_some (map (lookup tys) (wheads p)) = Some htys /\
    pk_okb (decls p) (pspecs p) (strata p) = true /\ (forall ps, In ps (pspecs p) -> In (ps_src ps) (states_of p)) /\
    gk_states g = states_of p ++ wnames (S (length (wheads p)) + 2 * length (delta_states p) + 3 * length (pspecs p)) /\
    rstrict (states_of p ++ wnames (S (length (wheads p)) + 2 * length (delta_states p) + 3 * length (pspecs p))) = true /\
    rstrict (rsort (map rname (decls p))) = true /\
    let k := length (states_of p) in let m := length (wheads p) in let kd := length (delta_states p) in
    let kk := length (pspecs p) in let nc := k + m + 1 + 2 * kd + 3 * kk in
    let j_of := lk0 (combine (states_of p) (seq 0 k)) in
    gk_load g = mk_gprog (map (fun jt => XPrim PArr [enc_rows (fst jt) (snd jt)]) (combine (seq 0 k) stys)
                          ++ map (fun ts => XPrim PArr [XPrim (PSortRows ts) [XNil]]) htys
                          ++ [one_row (map (fun _ => gtrue) (rsort (map rname (decls p))) ++ [gfalse])]
                          ++ flat_map (fun r => [empty_tab (tsof tys r); empty_tab (tsof tys r)]) (delta_states p)
                          ++ flat_map (fun ps => [XPrim PArr [smap (ps_ns ps) (ps_lv ps) (ps_kts ps) (enc_rows (j_of (ps_src ps)) (ps_ts ps))];
                                                  empty_tab (ps_kts ps); empty_tab (ps_kts ps)]) (pspecs p)
                          ++ map (fun r => XPrim PLen [XGlob (nc + j_of r)]) (delta_states p)
                          ++ map (fun j => XPrim PLen [XGlob (nc + (k + m + 1 + 2 * kd + 3 * j))]) (seq 0 kk))
                         (XTup (map XGlob (seq nc nc))).
Proof.
  intros fuel p g Hg. unfold gendk, gendk_with in Hg.
  destruct (wf_prog p && rstrict (rsort (map rname (decls p))) && Nat.ltb 0 fuel && strata_sep (strata p) []) eqn:Hok;
    [| discriminate].
  cbn [negb] in Hg. apply andb_true_iff in Hok as [Hok _]. apply andb_true_iff in Hok as [Hok _].
  apply andb_true_iff in Hok as [_ Hrs].
  destruct (all_some (map (fun r => option_map (fun ts => (r, ts)) (cols (decls p) r)) (rsort (map rname (decls p)))))
    as [tys|] eqn:Htys; [| discriminate]. cbn [obind] in Hg.
  destruct (pspecs_ok (pspecs p) && pk_okb (decls p) (pspecs p) (strata p) && forallb (fun ps => mem (ps_src ps) (states_of p)) (pspecs p))
    eqn:Hpk; [| discriminate].
  apply andb_true_iff in Hpk as [Hpk Hsrc]. apply andb_true_iff in Hpk as [_ Hpk]. cbn [negb] in Hg.
  match type of Hg with context [rstrict ?K] =>
    match K with _ ++ _ => destruct (rstrict K) eqn:HK; [| discriminate] end end.
  cbn [negb] in Hg.
  match type of Hg with context [all_some (map (lookup tys) ?st)] =>
    destruct (all_some (map (lookup tys) st)) as [stys|] eqn:Hstys; [| discriminate] end. cbn [obind] in Hg.
  match type of Hg with context [all_some (map (lookup tys) ?st)] =>
    destruct (all_some (map (lookup tys) st)) as [htys|] eqn:Hhtys; [| discriminate] end. cbn [obind] in Hg.
  match type of Hg with context [all_some ?l] =>
    match l with map (lookup _) _ => destruct (all_some l) as [sins|]; [| discriminate] end end.
  cbn [obind] in Hg.
  match type of Hg with context [kstrata ?f ?D ?PK ?s0 ?ss] => destruct (kstrata f D PK s0 ss) as [ms1|]; [| discriminate] end.
  cbn [obind] in Hg.
  match type of Hg with context [dnext ?C ?gv ?F ?rs ?D ?hs ?od ?s ?a] =>
    destruct (dnext C gv F rs D hs od s a) as [[s2 nexts]|]; [| discriminate] end.
  cbn [obind] in Hg.
  match type of Hg with context [all_some ?l] => destruct (all_some l) as [outt|]; [| discriminate] end.
  cbn [obind] in Hg.
  match type of Hg with context [all_some ?l] => destruct (all_some l) as [hT|]; [| discriminate] end.
  cbn [obind] in Hg.
  match type of Hg with context [all_some ?l] => destruct (all_some l) as [PD|]; [| discriminate] end.
  cbn [obind] in Hg. injection Hg as <-.
  exists tys, stys, htys. do 4 (split; [first [reflexivity | assumption] |]).
  split; [intros ps Hps; rewrite forallb_forall in Hsrc; apply (proj1 (GirDelta.mem_in _ _)), (Hsrc ps Hps) |].
  repeat split; auto.
Qed.

Lemma smap_arg : forall G rho n ls kts e w, geval G rho (smap n ls kts e) = Some w -> exists v, geval G rho e = Some v.
Proof.
  intros G rho n ls kts e w H. unfold smap in H. rewrite geval_prim, gevals1, geval_foldr in H.
  destruct (geval G rho e) as [v|]; [eauto | cbn in H; discriminate].
Qed.

Theorem gendk_load_spec : forall fuel p g s t,
  gendk fuel p = Some g -> StronglySorted flt s -> (forall f, In f s -> In (fst f) (states_of p)) ->
  genc_load g s = Some t -> crepdk fuel p t s.
Proof.
  intros fuel p g s t Hg Ss Hsr Hl.
  destruct (gendk_shape fuel p g Hg) as [tys [stys [htys [Htys [Hstys [Hhtys [Hpk [Hsrc [Hst [HK [Hrs Hload]]]]]]]]]]].
  cbv zeta in Hload.
  set (states := states_of p) in *. set (k := length states) in *.
  set (R := rsort (map rname (decls p))) in *. set (H := wheads p) in *. set (m := length H) in *.
  set (DS := delta_states p) in *. set (kd := length DS) in *.
  set (PS := pspecs p) in *. set (kk := length PS) in *.
  set (nc0 := k + m + 1 + 2 * kd) in *.
  set (nc := nc0 + 3 * kk) in *.
  set (j_of := lk0 (combine states (seq 0 k))) in *.
  set (K := states ++ wnames (S m + 2 * kd + 3 * kk)) in *.
  destruct (delta_nodup p Hrs) as [NdD NdS].
  assert (SK : StronglySorted slt K) by exact (rstrict_sorted _ HK).
  assert (LK : length K = nc) by (unfold K, nc; rewrite length_app, wnames_length; lia).
  assert (Lst : length stys = k) by exact (all_some_length' _ _ _ Hstys).
  assert (Lht : length htys = m) by exact (all_some_length' _ _ _ Hhtys).
  unfold genc_load in Hl. rewrite Hst, (split_rels_spec K s Ss SK), Hload in Hl.
  unfold ir_load, ir_load_ref, run_prog in Hl. cbn [gp_defs gp_main] in Hl.
  set (Gin := map raw_rows (map (fun r => rel_args r s) K)) in *.
  assert (LGin : length Gin = nc) by (unfold Gin; rewrite !length_map; exact LK).
  destruct (run_defs Gin _) as [G'|] eqn:HG'; [| discriminate].
  destruct (run_defs_nth _ Gin G' HG') as [vs [-> [Lvs Hvs]]].
  set (A := map (fun jt => XPrim PArr [enc_rows (fst jt) (snd jt)]) (combine (seq 0 k) stys)) in *.
  set (Hd := map (fun ts => XPrim PArr [XPrim (PSortRows ts) [XNil]]) htys) in *.
  set (fl := one_row (map (fun _ => gtrue) R ++ [gfalse])) in *.
  set (Em := flat_map (fun r => [empty_tab (tsof tys r); empty_tab (tsof tys r)]) DS) in *.
  set (KL := flat_map (fun ps => [XPrim PArr [smap (ps_ns ps) (ps_lv ps) (ps_kts ps) (enc_rows (j_of (ps_src ps)) (ps_ts ps))];
                                  empty_tab (ps_kts ps); empty_tab (ps_kts ps)]) PS) in *.
  set (Ck := map (fun r => XPrim PLen [XGlob (nc + j_of r)]) DS) in *.
  set (Ckk := map (fun j => XPrim PLen [XGlob (nc + (k + m + 1 + 2 * kd + 3 * j))]) (seq 0 kk)) in *.
  assert (LA : length A = k) by (unfold A; rewrite length_map, length_combine, length_seq, Lst; lia).
  assert (LHd : length Hd = m) by (unfold Hd; rewrite length_map; exact Lht).
  assert (LEm : length Em = 2 * kd) by (unfold Em; apply length_flat_map2; reflexivity).
  assert (LKL : length KL = 3 * kk) by (unfold KL; apply length_flat_map3; reflexivity).
  assert (LCk : length Ck = kd) by (unfold Ck; rewrite length_map; reflexivity).
  assert (Def : forall x e, nth_error (A ++ Hd ++ [fl] ++ Em ++ KL ++ Ck ++ Ckk) x = Some e ->
             exists v, nth_error vs x = Some v /\ geval (Gin ++ firstn x vs) [] e = Some v) by exact Hvs.
  assert (Pos : forall x, nth_error (A ++ Hd ++ [fl] ++ Em ++ KL ++ Ck ++ Ckk) (k + m + 1 + x) = nth_error (Em ++ KL ++ Ck ++ Ckk) x).
  { intros x. rewrite (app_assoc A Hd), (app_assoc (A ++ Hd) [fl]).
    rewrite nth_error_app2 by (rewrite !length_app, LA, LHd; cbn [length]; lia).
    rewrite !length_app, LA, LHd. cbn [length]. f_equal. lia. }
  rewrite geval_tup in Hl.
  set (L := map XGlob (seq nc nc)) in Hl.
  destruct (gevals (Gin ++ vs) [] L) as [tv|] eqn:Hev; [| discriminate].
  injection Hl as <-.
  assert (Ltv : length tv = nc) by (rewrite (gevals_length _ _ _ _ Hev); unfold L; rewrite length_map, length_seq; reflexivity).
  assert (Htv : forall x v, x < nc -> nth_error vs x = Some v -> nth_error tv x = Some v).
  { intros x v Hx Hv. destruct (gevals_nth _ [] L tv x (XGlob (nc + x)) Hev) as [w [Hw Gw]].
    { unfold L. rewrite nth_error_map, nth_error_seq' by lia. reflexivity. }
    cbn [geval] in Gw. rewrite nth_error_app2 in Gw by lia. replace (nc + x - length Gin) with x in Gw by lia.
    rewrite Hv in Gw. injection Gw as <-. exact Hw. }
  assert (Hvsl : forall x, x < nc -> exists v, nth_error vs x = Some v) by
    (intros x Hx; destruct (nth_error vs x) as [v|] eqn:E; [eauto | apply nth_error_None in E; rewrite Lvs in E;
     rewrite !length_app, LA, LHd, LEm, LKL, LCk in E; cbn [length] in E; rewrite length_map, length_seq in E; unfold nc, nc0 in Hx; lia]).
  (* each state relation's table *)
  assert (Hstate : forall j h, nth_error states j = Some h -> exists gs ts, nth_error tv j = Some (GA gs) /\
             lookup tys h = Some ts /\ all_some (map row_args gs) = Some (rel_args h s) /\
             Forall (fun vs => length vs = length ts) (rel_args h s)).
  { intros j h Hj. assert (Hjk : j < k) by (apply nth_error_Some_length' in Hj; exact Hj).
    destruct (all_some_nth (lookup tys) states stys j h Hstys Hj) as [ts [Hts Hsj]].
    destruct (Def j (XPrim PArr [enc_rows j ts])) as [v [Hv Gv]].
    { rewrite nth_error_app1 by lia. unfold A. rewrite nth_error_map.
      rewrite (nth_error_combine' (seq 0 k) stys j j ts); [reflexivity | | exact Hsj]. rewrite nth_error_seq' by lia. reflexivity. }
    assert (HKj : nth_error K j = Some h) by (unfold K; rewrite nth_error_app1 by lia; exact Hj).
    assert (HGi : nth_error (Gin ++ firstn j vs) j = Some (raw_rows (rel_args h s))).
    { rewrite nth_error_app1 by lia. unfold Gin. rewrite !nth_error_map, HKj. reflexivity. }
    destruct (enc_def_ok _ j ts (rel_args h s) v HGi Gv) as [gs [-> [Hgs Hl']]].
    exists gs, ts. split; [exact (Htv j _ ltac:(unfold nc, nc0; lia) Hv) |]. auto. }
  (* the overlays are empty *)
  assert (Hovl : forall r, In r DS -> nth_error tv (k + m + 1 + 2 * dindex DS r) = Some (GA []) /\
             nth_error tv (S (k + m + 1 + 2 * dindex DS r)) = Some (GA [])).
  { intros r Hr. pose proof (dindex_nth DS r Hr) as Hdi. pose proof (dindex_lt DS r Hr) as Ld. fold kd in Ld.
    destruct (nth_flat_map2 (fun r => [empty_tab (tsof tys r); empty_tab (tsof tys r)]) DS _ r (fun _ => eq_refl) Hdi) as [E1 E2].
    destruct (Def (k + m + 1 + 2 * dindex DS r) (empty_tab (tsof tys r))) as [v1 [Hv1 Gv1]].
    { rewrite Pos. rewrite nth_error_app1 by lia. exact E1. }
    destruct (Def (S (k + m + 1 + 2 * dindex DS r)) (empty_tab (tsof tys r))) as [v2 [Hv2 Gv2]].
    { replace (S (k + m + 1 + 2 * dindex DS r)) with (k + m + 1 + S (2 * dindex DS r)) by lia. rewrite Pos.
      rewrite nth_error_app1 by lia. exact E2. }
    rewrite empty_tab_ok in Gv1, Gv2. injection Gv1 as <-. injection Gv2 as <-.
    split; [exact (Htv (k + m + 1 + 2 * dindex DS r) _ ltac:(unfold nc, nc0; lia) Hv1) | exact (Htv (S (k + m + 1 + 2 * dindex DS r)) _ ltac:(unfold nc, nc0; lia) Hv2)]. }
  (* each base's length is a native integer *)
  assert (Hlen : forall r, In r DS -> forall j gs, nth_error states j = Some r -> nth_error tv j = Some (GA gs) ->
             in_range (Z.of_nat (length gs)) = true).
  { intros r Hr j gs Hj Htj. pose proof (dindex_nth DS r Hr) as Hdi. pose proof (dindex_lt DS r Hr) as Ld. fold kd in Ld.
    destruct (Def (nc + dindex DS r) (XPrim PLen [XGlob (nc + j_of r)])) as [v [Hv Gv]].
    { replace (nc + dindex DS r) with (k + m + 1 + (2 * kd + 3 * kk + dindex DS r)) by (unfold nc, nc0; lia). rewrite Pos.
      rewrite nth_error_app2 by lia. rewrite LEm. replace (2 * kd + 3 * kk + dindex DS r - 2 * kd) with (3 * kk + dindex DS r) by lia.
      rewrite nth_error_app2 by lia. rewrite LKL. replace (3 * kk + dindex DS r - 3 * kk) with (dindex DS r) by lia.
      rewrite nth_error_app1 by lia. unfold Ck. rewrite nth_error_map, Hdi. reflexivity. }
    unfold j_of in Gv. change (lk0 (combine states (seq 0 k)) r) with (lk0 (combine states (seq 0 (length states))) r) in Gv.
    rewrite (lk0_seq states 0 j r NdS Hj) in Gv. cbn [Nat.add] in Gv.
    rewrite geval_prim in Gv. cbn [gevals geval] in Gv. rewrite nth_error_app2 in Gv by lia.
    replace (nc + j - length Gin) with j in Gv by lia. rewrite nth_error_firstn in Gv.
    assert (Hjk : j < k) by (apply nth_error_Some_length' in Hj; exact Hj).
    rewrite (proj2 (PeanoNat.Nat.ltb_lt j (nc + dindex DS r)) ltac:(unfold nc, nc0; lia)) in Gv.
    destruct (Hvsl j ltac:(unfold nc, nc0; lia)) as [w Hw]. rewrite (Htv j w ltac:(unfold nc, nc0; lia) Hw) in Htj. injection Htj as ->.
    rewrite Hw in Gv. cbn [prim_sem] in Gv. destruct (in_range (Z.of_nat (length gs))); [reflexivity | discriminate]. }
  (* gend's tables *)
  set (tg := firstn nc0 tv).
  assert (Ltg : length tg = nc0) by (unfold tg; rewrite length_firstn; unfold nc, nc0 in *; lia).
  assert (Htg : forall x, x < nc0 -> nth_error tg x = nth_error tv x).
  { intros x Hx. unfold tg. rewrite nth_error_firstn. destruct (Nat.ltb_spec x nc0); [reflexivity | lia]. }
  assert (Emv : mview p tv = firstn (k + m + 1) tv).
  { unfold mview. fold states k H m DS.
    apply nth_error_ext. intros j. rewrite nth_error_map, nth_error_firstn.
    destruct (Compare_dec.lt_dec j (k + m + 1)) as [Lj | Lj].
    - rewrite nth_error_seq' by exact Lj. rewrite (proj2 (PeanoNat.Nat.ltb_lt _ _) Lj). cbn [option_map Nat.add].
      destruct (nth_error tv j) as [x|] eqn:Ex; [| apply nth_error_None in Ex; unfold nc, nc0 in Ltv; lia].
      destruct (nth_error states j) as [r|] eqn:Er; [| reflexivity].
      destruct (mem r DS) eqn:Em'; [| reflexivity].
      apply mem_in in Em'. destruct (Hovl r Em') as [E1 E2].
      destruct (Hstate j r Er) as [gs [ts [Hgs _]]]. rewrite Ex in Hgs. injection Hgs as ->.
      rewrite E1, E2, oview_nil. reflexivity.
    - rewrite (proj2 (nth_error_None (seq 0 (k + m + 1)) j)) by (rewrite length_seq; lia).
      destruct (Nat.ltb_spec j (k + m + 1)); [lia | reflexivity]. }
  split; [unfold nc, nc0 in Ltv; exact Ltv |]. split.
  { unfold crepd; cbv zeta; fold states H DS; fold k m kd. split; [exact Ltg |]. split.
    - intros r Hr. assert (Hrst : In r states) by exact (delta_in_states p r Hr).
      destruct (In_nth_error _ _ Hrst) as [j Hj]. destruct (Hstate j r Hj) as [gs [ts [Hgs [Hts [Hrows _]]]]].
      destruct (Hovl r Hr) as [E1 E2]. assert (Ld : dindex DS r < kd) by exact (dindex_lt DS r Hr).
      assert (Lj : j < k) by (apply nth_error_Some_length' in Hj; exact Hj).
      exists j, gs, [], []. split; [exact Hj |]. split; [rewrite Htg by (unfold nc0; lia); exact Hgs |].
      split; [rewrite Htg by (unfold nc0; lia); exact E1 |]. split; [rewrite Htg by (unfold nc0; lia); exact E2 |].
      split; [exact (good_rows gs _ Hrows) |]. split; [constructor |]. split; [constructor |].
      split; [exact (rows_native_sorted gs _ Hrows (rel_args_sorted r s Ss)) |]. split; [constructor |]. split; [constructor |].
      split; [intros x [] |]. split; [intros x [] |]. rewrite PeanoNat.Nat.add_0_r. exact (Hlen r Hr j gs Hj Hgs).
    - unfold tg. rewrite mview_firstn. fold states k H m DS kd. rewrite Emv. set (tw := firstn (k + m + 1) tv).
      assert (Ltw : length tw = k + m + 1) by (unfold tw; rewrite length_firstn; unfold nc, nc0 in Ltv; lia).
      assert (Htw : forall x v, x < k + m + 1 -> nth_error tv x = Some v -> nth_error tw x = Some v).
      { intros x v Hx Hv. unfold tw. rewrite nth_error_firstn, (proj2 (PeanoNat.Nat.ltb_lt _ _) Hx). exact Hv. }
      split; [exact Ltw |]. split.
      + split; [rewrite length_firstn, Ltw; unfold k, states; lia |]. split; [exact Ss |]. split; [exact Hsr |].
        intros j h Hj. fold states in Hj. assert (Hjk : j < k) by (apply nth_error_Some_length' in Hj; exact Hj).
        destruct (Hstate j h Hj) as [gs [ts [Hgs [Hts [Hrows Hl']]]]].
        exists gs, ts. split.
        * rewrite nth_error_firstn, (proj2 (PeanoNat.Nat.ltb_lt j (length (states_of p))) ltac:(unfold k, states in Hjk; lia)).
          exact (Htw j _ ltac:(lia) Hgs).
        * split; [| auto]. rewrite <- (lookup_tys (decls p) _ tys Htys h); [exact Hts |].
          apply nth_error_In in Hj. unfold states, states_of in Hj. apply filter_In in Hj as [Hj _]. exact Hj.
      + exists (map (fun _ => true) R), false. split; [| split; [rewrite length_map; reflexivity | discriminate]].
        destruct (Def (k + m) fl) as [v [Hv Gv]].
        { rewrite nth_error_app2 by lia. rewrite LA. replace (k + m - k) with m by lia.
          rewrite nth_error_app2 by lia. rewrite LHd, PeanoNat.Nat.sub_diag. reflexivity. }
        unfold fl in Gv. rewrite (one_row_ok _ _ (map GB (map (fun _ => true) R) ++ [GB false])) in Gv
          by (rewrite GirProof.gevals_app, gevals_trues; reflexivity).
        injection Gv as <-. exact (Htw (k + m) _ ltac:(lia) (Htv (k + m) _ ltac:(unfold nc, nc0; lia) Hv)). }
  (* the kept lists *)
  fold states H DS PS; fold k m kd kk; fold nc0.
  intros j ps Hj. assert (Ljk : j < kk) by (apply nth_error_Some_length' in Hj; exact Hj).
  destruct (nth_flat_map3 (fun ps => [XPrim PArr [smap (ps_ns ps) (ps_lv ps) (ps_kts ps) (enc_rows (j_of (ps_src ps)) (ps_ts ps))];
                                       empty_tab (ps_kts ps); empty_tab (ps_kts ps)]) PS j ps (fun _ => eq_refl) Hj) as [E0 [E1 E2]].
  cbn [nth_error] in E0, E1, E2.
  assert (PosK : forall i, i < 3 -> nth_error (A ++ Hd ++ [fl] ++ Em ++ KL ++ Ck ++ Ckk) (nc0 + 3 * j + i) = nth_error KL (3 * j + i)).
  { intros i Hi. replace (nc0 + 3 * j + i) with (k + m + 1 + (2 * kd + (3 * j + i))) by (unfold nc0; lia). rewrite Pos.
    rewrite nth_error_app2 by lia. rewrite LEm. replace (2 * kd + (3 * j + i) - 2 * kd) with (3 * j + i) by lia.
    rewrite nth_error_app1 by lia. reflexivity. }
  destruct (Def (nc0 + 3 * j + 0) _ ltac:(rewrite PosK by lia; rewrite PeanoNat.Nat.add_0_r; exact E0)) as [v0 [Hv0 Gv0]].
  destruct (Def (nc0 + 3 * j + 1) _ ltac:(rewrite PosK by lia; exact E1)) as [v1 [Hv1 Gv1]].
  destruct (Def (nc0 + 3 * j + 2) _ ltac:(rewrite PosK by lia; exact E2)) as [v2 [Hv2 Gv2]].
  rewrite empty_tab_ok in Gv1, Gv2. injection Gv1 as <-. injection Gv2 as <-.
  (* the base: the source's rows' kept rows *)
  assert (HSi : In (ps_src ps) states) by exact (Hsrc ps (nth_error_In _ _ Hj)).
  destruct (In_nth_error _ _ HSi) as [js Hjs].
  assert (Ljs : js < k) by (apply nth_error_Some_length' in Hjs; exact Hjs).
  assert (Ejs : j_of (ps_src ps) = js) by (unfold j_of, k; exact (lk0_seq states 0 js _ NdS Hjs)).
  rewrite Ejs in Gv0. rewrite geval_prim, gevals1 in Gv0.
  destruct (geval _ [] (smap _ _ _ _)) as [w|] eqn:Hw; [| discriminate].
  destruct (smap_arg _ _ _ _ _ _ _ Hw) as [ve Hve].
  assert (HGs : nth_error (Gin ++ firstn (nc0 + 3 * j + 0) vs) js = Some (raw_rows (rel_args (ps_src ps) s))).
  { rewrite nth_error_app1 by (rewrite LGin; unfold nc, nc0; lia). unfold Gin. rewrite !nth_error_map.
    unfold K. rewrite nth_error_app1 by (unfold k in *; lia). rewrite Hjs. reflexivity. }
  destruct (enc_rows_ok _ [] _ _ _ ve HGs Hve) as [gs [-> [Hgs _]]].
  destruct (smap_ok _ [] _ _ _ _ _ _ _ Hve Hgs Hw) as [KB [-> Hks]].
  cbn [prim_sem] in Gv0. injection Gv0 as <-. rewrite PeanoNat.Nat.add_0_r in Hv0.
  exists KB, [], [].
  split; [exact (Htv (nc0 + 3 * j) _ ltac:(unfold nc; lia) Hv0) |].
  split; [exact (Htv (nc0 + 3 * j + 1) _ ltac:(unfold nc; lia) Hv1) |].
  split; [exact (Htv (nc0 + 3 * j + 2) _ ltac:(unfold nc; lia) Hv2) |].
  split; [| rewrite oview_nil; exact (kset_krep _ _ _ Hks)].
  destruct Hks as [wss [_ [_ [Gd [Sd _]]]]].
  split; [exact Gd |]. split; [constructor |]. split; [constructor |]. split; [exact Sd |]. split; [constructor |].
  split; [constructor |]. split; [intros x [] |]. split; [intros x [] |].
  (* the base's length is a native integer *)
  destruct (Def (nc + kd + j) (XPrim PLen [XGlob (nc + (nc0 + 3 * j))])) as [vl [Hvl Gvl]].
  { replace (nc + kd + j) with (k + m + 1 + (2 * kd + 3 * kk + kd + j)) by (unfold nc, nc0; lia). rewrite Pos.
    rewrite nth_error_app2 by lia. rewrite LEm. replace (2 * kd + 3 * kk + kd + j - 2 * kd) with (3 * kk + kd + j) by lia.
    rewrite nth_error_app2 by lia. rewrite LKL. replace (3 * kk + kd + j - 3 * kk) with (kd + j) by lia.
    rewrite nth_error_app2 by lia. rewrite LCk. replace (kd + j - kd) with j by lia.
    unfold Ckk. rewrite nth_error_map, nth_error_seq' by lia. reflexivity. }
  rewrite geval_prim in Gvl. cbn [gevals geval] in Gvl. rewrite nth_error_app2 in Gvl by lia.
  replace (nc + (nc0 + 3 * j) - length Gin) with (nc0 + 3 * j) in Gvl by lia.
  rewrite nth_error_firstn in Gvl.
  rewrite (proj2 (PeanoNat.Nat.ltb_lt (nc0 + 3 * j) (nc + kd + j)) ltac:(unfold nc; lia)) in Gvl.
  rewrite Hv0 in Gvl. cbn [prim_sem] in Gvl. cbn [length]. rewrite PeanoNat.Nat.add_0_r.
  destruct (in_range (Z.of_nat (length KB))); [reflexivity | discriminate].
Qed.

(** ** Pieces of the tick theorem *)

Lemma crepdk_parts : forall fuel p t s, crepdk fuel p t s ->
  length t = length (states_of p) + length (wheads p) + 1 + 2 * length (delta_states p) + 3 * length (pspecs p) /\
  (forall r, In r (delta_states p) -> exists j B P M, nth_error (states_of p) j = Some r /\ nth_error t j = Some (GA B) /\
     nth_error t (length (states_of p) + length (wheads p) + 1 + 2 * dindex (delta_states p) r) = Some (GA P) /\
     nth_error t (S (length (states_of p) + length (wheads p) + 1 + 2 * dindex (delta_states p) r)) = Some (GA M) /\
     oinv B P M) /\
  crepw fuel p (mview p t) s /\
  (forall j ps, nth_error (pspecs p) j = Some ps -> exists KB KP KM,
     nth_error t (length (states_of p) + length (wheads p) + 1 + 2 * length (delta_states p) + 3 * j) = Some (GA KB) /\
     nth_error t (length (states_of p) + length (wheads p) + 1 + 2 * length (delta_states p) + 3 * j + 1) = Some (GA KP) /\
     nth_error t (length (states_of p) + length (wheads p) + 1 + 2 * length (delta_states p) + 3 * j + 2) = Some (GA KM) /\
     oinv KB KP KM /\ krep (ps_lv ps) (rel_args (ps_src ps) s) (oview KB KP KM)).
Proof.
  intros fuel p t s [Lt [[_ [Hdt Hcm]] Hk]].
  set (nc0 := length (states_of p) + length (wheads p) + 1 + 2 * length (delta_states p)) in *.
  assert (F : forall x, x < nc0 -> nth_error (firstn nc0 t) x = nth_error t x).
  { intros x Hx. rewrite nth_error_firstn. destruct (Nat.ltb_spec x nc0); [reflexivity | lia]. }
  split; [exact Lt |]. split; [| split; [unfold nc0 in Hcm; rewrite mview_firstn in Hcm; exact Hcm | exact Hk]].
  intros r Hr. destruct (Hdt r Hr) as [j [B [P [M [Hj [HB [HP [HM Hinv]]]]]]]].
  pose proof (dindex_lt _ r Hr) as L1. pose proof (nth_error_Some_length' _ _ _ Hj) as L2.
  exists j, B, P, M. rewrite <- !F by (unfold nc0; lia). auto.
Qed.

Lemma crepd_firstn : forall fuel p t s,
  length (states_of p) + length (wheads p) + 1 + 2 * length (delta_states p) <= length t ->
  (forall r, In r (delta_states p) -> exists j B P M, nth_error (states_of p) j = Some r /\ nth_error t j = Some (GA B) /\
     nth_error t (length (states_of p) + length (wheads p) + 1 + 2 * dindex (delta_states p) r) = Some (GA P) /\
     nth_error t (S (length (states_of p) + length (wheads p) + 1 + 2 * dindex (delta_states p) r)) = Some (GA M) /\
     oinv B P M) ->
  crepw fuel p (mview p t) s ->
  crepd fuel p (firstn (length (states_of p) + length (wheads p) + 1 + 2 * length (delta_states p)) t) s.
Proof.
  intros fuel p t s Lt Hdt Hcm.
  set (nc0 := length (states_of p) + length (wheads p) + 1 + 2 * length (delta_states p)) in *.
  assert (F : forall x, x < nc0 -> nth_error (firstn nc0 t) x = nth_error t x).
  { intros x Hx. rewrite nth_error_firstn. destruct (Nat.ltb_spec x nc0); [reflexivity | lia]. }
  split; [rewrite length_firstn; unfold nc0 in *; lia |]. split.
  - intros r Hr. destruct (Hdt r Hr) as [j [B [P [M [Hj [HB [HP [HM Hinv]]]]]]]].
    pose proof (dindex_lt _ r Hr) as L1. pose proof (nth_error_Some_length' _ _ _ Hj) as L2.
    exists j, B, P, M. rewrite !F by (unfold nc0; lia). auto.
  - unfold nc0. rewrite mview_firstn. exact Hcm.
Qed.

Lemma dentry_mono : forall rs d G G' h ts cvs e, (forall x v, nth_error G x = Some v -> nth_error G' x = Some v) ->
  dentry rs d G h ts cvs e -> dentry rs d G' h ts cvs e.
Proof.
  intros rs d G G' h ts cvs [[[gN ga] gl] op] HG He. unfold dentry in *.
  destruct He as [ovs [So [Lo [Io [[va [Hva Rva]] [[vd [Hvd Rvd]] Hop]]]]]].
  exists ovs. split; [exact So |]. split; [exact Lo |]. split; [exact Io |].
  split; [exists va; split; [exact (HG _ _ Hva) | exact Rva] |].
  split; [exists vd; split; [exact (HG _ _ Hvd) | exact Rvd] |].
  destruct op as [[gp gm]|].
  - destruct Hop as [B [P [M [HB [HP [HM R]]]]]]. exists B, P, M.
    split; [exact (HG _ _ HB) |]. split; [exact (HG _ _ HP) |]. split; [exact (HG _ _ HM) | exact R].
  - destruct Hop as [ol [Hol R]]. exists ol. split; [exact (HG _ _ Hol) | exact R].
Qed.

Lemma knexts_length : forall PD kv0 g, length (knexts PD kv0 g) = 11 * length PD.
Proof.
  induction PD as [|[ps [ga gl]] PD IH]; intros kv0 g; [reflexivity |]. cbn [knexts]. rewrite length_app, IH.
  change (length (knext ps kv0 (S kv0) (S (S kv0)) ga gl g)) with 11. cbn [length]. lia.
Qed.

Lemma all_some_nth_inv : forall {A B} (f : A -> option B) l ys i y, all_some (map f l) = Some ys -> nth_error ys i = Some y ->
  exists x, nth_error l i = Some x /\ f x = Some y.
Proof.
  intros A B f l ys i y H Hy. assert (Li : i < length l).
  { rewrite <- (all_some_length' _ _ _ H). apply nth_error_Some_length' in Hy. exact Hy. }
  destruct (nth_error l i) as [x|] eqn:Hx; [| apply nth_error_None in Hx; lia].
  destruct (all_some_nth f l ys i x H Hx) as [y' [Hf Hy']]. rewrite Hy in Hy'. injection Hy' as <-. eauto.
Qed.

(** ** The tick *)

Theorem gendk_tick_spec : forall fuel p g t s inputs t' adds dels outs,
  gendk fuel p = Some g -> crepdk fuel p t s ->
  genc_tick g t inputs = Some (t', adds, dels, outs) ->
  exists s', tick fuel p s inputs = Some (s', outs) /\ crepdk fuel p t' s' /\ adds = fresh s' s /\ dels = fresh s s'.
Proof.
  intros fuel p g t s inputs t' adds dels outs Hg Hcdk Hstep.
  destruct (crepdk_parts fuel p t s Hcdk) as [Lt [Hdt [Hcm Hkt]]].
  pose proof Hcm as [Ltw [Hcr [bs [vb [Hfl [Lbs Hval]]]]]].
  pose proof Hcr as [Ltk [Ss [Hsr Hst]]].
  unfold gendk, gendk_with in Hg.
  destruct (wf_prog p && rstrict (rsort (map rname (decls p))) && Nat.ltb 0 fuel && strata_sep (strata p) []) eqn:Hok;
    [| discriminate].
  cbn [negb] in Hg.
  apply andb_true_iff in Hok as [Hok Hsep]. apply andb_true_iff in Hok as [Hok Hfuel].
  apply andb_true_iff in Hok as [Hwf Hrs]. apply PeanoNat.Nat.ltb_lt in Hfuel.
  set (D := decls p) in *. set (R := rsort (map rname D)) in *.
  pose proof (rstrict_sorted R Hrs) as SR. pose proof (slt_nodup R SR) as NdR.
  destruct (all_some (map (fun r => option_map (fun ts => (r, ts)) (cols D r)) R)) as [tys|] eqn:Htys; [| discriminate].
  cbn [obind] in Hg.
  set (n := length R) in *.
  set (outs0 := filter (fun r => match grole_of D r with Some Output => true | _ => false end) R) in *.
  set (states := filter (fun r => match grole_of D r with Some State => true | _ => false end) R) in *.
  assert (Est : states = states_of p) by reflexivity.
  assert (SS : StronglySorted slt states) by apply (filter_sorted_sub _ R SR).
  assert (NdS : NoDup states) by apply (slt_nodup _ SS).
  set (k := length states) in *.
  set (H := wheads p) in *. set (m := length H) in *.
  set (DS := filter (is_delta p) states) in *.
  change (delta_states p) with DS in Lt, Hdt, Hcm, Ltw, Hcr, Hfl, Hval, Hkt.
  change (length (states_of p)) with k in Lt, Hdt, Hcm, Ltw, Hcr, Hfl, Hval, Ltk, Hkt.
  set (kd := length DS) in *.
  assert (NdH : NoDup H) by exact (wheads_nodup p Hsep).
  destruct (pspecs_ok (pspecs p) && pk_okb D (pspecs p) (strata p) && forallb (fun ps => mem (ps_src ps) (states_of p)) (pspecs p))
    eqn:Hpkc; [| discriminate].
  cbn [negb] in Hg. apply andb_true_iff in Hpkc as [Hpkc Hsrcb]. apply andb_true_iff in Hpkc as [_ Hpk].
  set (PS := pspecs p) in *. set (kk := length PS) in *.
  destruct (rstrict (states ++ wnames (S m + 2 * kd + 3 * kk))) eqn:HK; [| discriminate]. cbn [negb] in Hg.
  set (K := states ++ wnames (S m + 2 * kd + 3 * kk)) in *.
  assert (SK : StronglySorted slt K) by exact (rstrict_sorted _ HK).
  assert (NdK : NoDup K) by exact (slt_nodup _ SK).
  set (nc := k + m + 1 + 2 * kd + 3 * kk) in *.
  assert (LK : length K = nc) by (unfold K, nc; rewrite length_app, wnames_length; lia).
  destruct (all_some (map (lookup tys) states)) as [stys|] eqn:Hstys; [| discriminate]. cbn [obind] in Hg.
  destruct (all_some (map (lookup tys) H)) as [htys|] eqn:Hhtys; [| discriminate]. cbn [obind] in Hg.
  set (cidx := combine states (seq n k)) in *. set (ridx := combine R (seq 0 n)) in *.
  destruct (all_some (map (lookup ridx) states)) as [sins|] eqn:Hsins; [| discriminate]. cbn [obind] in Hg.
  set (i_of := lk0 ridx) in *.
  set (j_of := lk0 (combine states (seq 0 k))) in *.
  set (ts_of := tsof tys) in *.
  set (jd_of := dindex DS) in *.
  set (cp0 := n + (k + m + 1)) in *.
  set (ck0 := cp0 + 2 * kd) in *.
  set (gv0 := n + nc + n) in *.
  set (gvp0 := gv0 + (k + m)) in *.
  set (gvk0 := gvp0 + 2 * kd) in *.
  set (grow := gvk0 + 3 * kk) in *.
  set (gvalid := S grow) in *.
  set (gf0 := S gvalid) in *.
  set (go0 := gf0 + n) in *.
  set (encs := map (fun ir : rel * nat => if mem (fst ir) DS then
                 XMatchL (XGlob (snd ir)) (XGlob (n + j_of (fst ir)))
                   (XPrim PArr [XPrim (PMergeRows (ts_of (fst ir)))
                      [flist (mk_ovl (n + j_of (fst ir)) (cp0 + 2 * jd_of (fst ir)) (S (cp0 + 2 * jd_of (fst ir))) (ts_of (fst ir)));
                       enc_rows (snd ir) (ts_of (fst ir))]])
               else enc_c tys cidx ir) ridx) in *.
  set (views := map (fun j => view (n + j)) (seq 0 (k + m)) ++ map (fun j => view (cp0 + j)) (seq 0 (2 * kd))
                ++ map (fun j => view (ck0 + j)) (seq 0 (3 * kk))) in *.
  set (aux := [XPrim PGet [XGlob (n + (k + m)); XConst (GI 0)]; XProj (S n) n (XGlob grow)]) in *.
  set (bflags := map (fun q => XIf (XGlob gvalid) (gor (XProj (S n) q (XGlob grow)) (nonempty_in q)) gtrue) (seq 0 n)) in *.
  set (ovls := flat_map (fun r => [XMatchL (XGlob (i_of r)) (XGlob (cp0 + 2 * jd_of r))
                                     (XLet (XPrim PLen [XGlob (n + nc + i_of r)]) (empty_tab (ts_of r)));
                                   XMatchL (XGlob (i_of r)) (XGlob (S (cp0 + 2 * jd_of r))) (empty_tab (ts_of r))]) DS) in *.
  set (Dov := flat_map (fun r => [mk_ovl (n + nc + i_of r) (go0 + 2 * jd_of r) (S (go0 + 2 * jd_of r)) (ts_of r);
                                  mk_ovl (gv0 + j_of r) (gvp0 + 2 * jd_of r) (S (gvp0 + 2 * jd_of r)) (ts_of r)]) DS) in *.
  set (od := map (fun r => (r, (mk_ovl (n + nc + i_of r) (go0 + 2 * jd_of r) (S (go0 + 2 * jd_of r)) (ts_of r),
                               (gvp0 + 2 * jd_of r, S (gvp0 + 2 * jd_of r))))) DS) in *.
  set (pre := encs ++ views ++ aux ++ bflags ++ ovls) in *.
  set (PK := map (fun jp => (snd jp, mk_kglob (gvk0 + 3 * fst jp) (S (gvk0 + 3 * fst jp)) (S (S (gvk0 + 3 * fst jp)))
                                             (i_of (ps_src (snd jp)))))
                 (combine (seq 0 kk) PS)) in *.
  set (C0 := mk_cctx (combine R (seq (n + nc) n)) tys) in *.
  set (F0 := combine R (seq gf0 n)) in *.
  set (Cc := combine H (seq (gv0 + k) m)) in *.
  set (s0 := mk_gstate pre (go0 + 2 * kd) C0) in *.
  set (ms0 := mk_mstate s0 F0 Cc gvalid) in *.
  destruct (kstrata fuel D PK ms0 (strata p)) as [ms1|] eqn:Hs1; [| discriminate]. cbn [obind] in Hg.
  set (hs := combine states (combine (seq gv0 k) sins)) in *.
  set (s1' := mk_gstate (pre ++ map (dsub Dov) (skipn (length pre) (gs_defs (ms_g ms1)))) (gs_ng (ms_g ms1)) (gs_ctx (ms_g ms1))) in *.
  destruct (dnext (gs_ctx (ms_g ms1)) gvalid (ms_flags ms1) (next_rules p) Dov hs od s1' []) as [[s2 nexts]|] eqn:Hs2;
    [| discriminate].
  cbn [obind] in Hg.
  destruct (all_some (map (fun r => match tabof (gs_ctx s2) r, lookup tys r with
                                    | Some T, Some ts => Some (T, ts) | _, _ => None end) outs0)) as [outt|] eqn:Hout;
    [| discriminate].
  cbn [obind] in Hg.
  destruct (all_some (map (tabof (gs_ctx s2)) H)) as [hT|] eqn:HhT; [| discriminate].
  cbn [obind] in Hg.
  match type of Hg with context [all_some ?l] => destruct (all_some l) as [PD|] eqn:HPD; [| discriminate] end.
  cbn [obind] in Hg. injection Hg as <-.
  unfold genc_tick in Hstep. cbn [gk_step gk_rels gk_outs gk_states gp_defs gp_main] in Hstep.
  rewrite LK in Hstep.
  assert (Sin : StronglySorted flt (norm inputs)) by exact (proj2 (norm_spec inputs)).
  rewrite (split_rels_spec R (norm inputs) Sin SR) in Hstep.
  unfold ir_step, ir_step_ref, run_prog in Hstep. cbn [gp_defs gp_main] in Hstep.
  set (Gr0 := map raw_rows (map (fun r => rel_args r (norm inputs)) R)) in *.
  set (Gin := Gr0 ++ t) in *.
  assert (LGr0 : length Gr0 = n) by (unfold Gr0; rewrite !length_map; reflexivity).
  assert (LGin : length Gin = n + nc) by (unfold Gin; rewrite length_app, LGr0, Lt; reflexivity).
  (* ---- the pages ---- *)
  assert (HtysD : forall r ts, lookup tys r = Some ts -> cols D r = Some ts).
  { intros r ts Hts. pose proof (lookup_some_in tys r ts Hts) as Hr0. rewrite (tys_keys D R tys Htys) in Hr0.
    rewrite <- (lookup_tys D R tys Htys r Hr0). exact Hts. }
  assert (HDtys : forall r ts, cols D r = Some ts -> lookup tys r = Some ts).
  { intros r ts Hts. unfold cols in Hts. destruct (find_decl D r) as [dcl|] eqn:Hf; [| discriminate].
    rewrite (lookup_tys D R tys Htys r); [unfold cols; rewrite Hf; exact Hts |].
    unfold R. apply rsort_in. exact (find_decl_name D r dcl Hf). }
  assert (HPK : forall ps kg, In (ps, kg) PK -> exists j, nth_error PS j = Some ps /\ j < kk /\
             kg = mk_kglob (gvk0 + 3 * j) (S (gvk0 + 3 * j)) (S (S (gvk0 + 3 * j))) (i_of (ps_src ps))).
  { intros ps kg Hin. unfold PK in Hin. apply in_map_iff in Hin as [[j ps'] [E Hin]]. cbn [fst snd] in E. injection E as <- <-.
    destruct (In_nth_error _ _ Hin) as [x Hx]. apply nth_error_combine_inv in Hx as [Hx1 Hx2].
    assert (Lx : x < kk) by (apply nth_error_Some_length' in Hx2; exact Hx2).
    rewrite nth_error_seq' in Hx1 by exact Lx. injection Hx1 as Ex. cbn in Ex. subst j. exists x. auto. }
  assert (Hpk_ok : pk_ok D PK (strata p)).
  { intros ps kg Hin. destruct (HPK ps kg Hin) as [j [Hj _]].
    destruct (pk_okb_page _ _ _ ps Hpk (nth_error_In _ _ Hj))
      as [Q1 [Q2 [Q3 [Q4 [Q5 [Q6 [Q7 [Q8 [Q9 [Q10 [Q11 [Q12 _]]]]]]]]]]]].
    split; [exact Q1 |].
    split; [intros rs r Hrs0 Hr Eh; destruct (Q2 rs r Hrs0 Hr Eh) as [A1 [A2 A3]];
            split; [exact A1 |]; split; [exact A2 |]; split; [exact A3 | exact Q4] |].
    split; [intros rs r Hrs0 Hr Eh; destruct (Q3 rs r Hrs0 Hr Eh) as [A1 [A2 A3]];
            split; [exact A1 |]; split; [exact A2 |]; split; [exact A3 |]; split; [exact Q8 |]; split; [exact Q5 | exact Q9] |].
    split; [exact Q6 |]. split; [exact Q10 | exact Q12]. }
  assert (Hkty : kty PK (gs_ctx (ms_g ms0))).
  { intros ps kg Hin. destruct (HPK ps kg Hin) as [j [Hj _]].
    destruct (pk_okb_page _ _ _ ps Hpk (nth_error_In _ _ Hj)) as [_ [_ [_ [[th [Q4 L4]] [Q5 [Q6 [[tsI [Q7 L7]] _]]]]]]].
    unfold ms0, s0. cbn [ms_g gs_ctx]. unfold tyof, C0. cbn [cc_ty].
    split; [exact (HDtys _ _ Q6) |]. split; [exists th; split; [exact (HDtys _ _ Q4) | exact L4] |].
    split; [exact (HDtys _ _ Q5) | exists tsI; split; [exact (HDtys _ _ Q7) | exact L7]]. }
  destruct (kstrata_ok fuel D PK (strata p) ms0 ms1 Hfuel Hs1 Hpk_ok Hsep Hkty) as [ds1 [Hds1 [Hng1 [Hty1 [Hca1 [Hva1 Hsem1]]]]]].
  assert (Eds1 : skipn (length pre) (gs_defs (ms_g ms1)) = ds1) by (rewrite Hds1; apply skipn_defs).
  destruct (dnext_ok (gs_ctx (ms_g ms1)) gvalid (ms_flags ms1) (next_rules p) Dov hs od s1' [] s2 nexts Hs2)
    as [ds2 [tl [Hds2 [Hng2 [Hctx2 [Hn [Ltl Hsem2]]]]]]].
  cbn [app] in Hn. subst nexts.
  destruct (dnext_ops _ _ _ _ _ _ _ _ _ _ _ Hs2) as [tl' [Htl' [_ Hops]]]. cbn [app] in Htl'. subst tl'.
  rewrite Hds2 in Hstep. unfold s1' in Hstep. cbn [gs_defs] in Hstep. rewrite Eds1 in Hstep.
  rewrite !run_defs_app in Hstep.
  destruct (run_defs Gin pre) as [Gd0|] eqn:HGd0; [| discriminate].
  destruct (run_defs Gd0 (map (dsub Dov) ds1)) as [G2|] eqn:HG2; [| discriminate].
  destruct (run_defs G2 ds2) as [Gf0|] eqn:HGf0; [| discriminate].
  cbn [run_defs] in Hstep. rewrite run_defs_app in Hstep.
  destruct (run_defs Gf0 (knexts PD gvk0 (gs_ng s2))) as [Gf|] eqn:HGf; [| discriminate].
  cbn [run_defs] in Hstep.
  match type of Hstep with context [geval Gf [] ?d] => destruct (geval Gf [] d) as [vf|] eqn:Hvf; [| discriminate] end.
  unfold pre in HGd0. rewrite !app_assoc in HGd0. rewrite !run_defs_app in HGd0.
  destruct (run_defs Gin encs) as [G1|] eqn:HG1; [| discriminate].
  destruct (run_defs G1 views) as [G1v|] eqn:HG1v; [| discriminate].
  destruct (run_defs G1v aux) as [G1a|] eqn:HG1a; [| discriminate].
  destruct (run_defs G1a bflags) as [G1b|] eqn:HG1b; [| discriminate].
  rename HGd0 into HG1o.
  (* ---- facts about the carried tables and the relations' indexes ---- *)
  assert (Ht_in : forall x v, nth_error t x = Some v -> nth_error Gin (n + x) = Some v).
  { intros x v Hx. unfold Gin. rewrite nth_error_app2, LGr0 by lia. replace (n + x - n) with x by lia. exact Hx. }
  assert (Hrow : forall r i, nth_error R i = Some r -> nth_error Gin i = Some (raw_rows (rel_args r (norm inputs)))).
  { intros r i Hi. unfold Gin. rewrite nth_error_app1 by (rewrite LGr0; apply nth_error_Some_length' in Hi; exact Hi).
    unfold Gr0. rewrite !nth_error_map, Hi. reflexivity. }
  assert (Hiof : forall q r, nth_error R q = Some r -> i_of r = q) by (intros q r Hq; exact (lk0_seq R 0 q r NdR Hq)).
  assert (Hjof : forall j r, nth_error states j = Some r -> j_of r = j) by (intros j r Hj; exact (lk0_seq states 0 j r NdS Hj)).
  assert (HDS : forall r, In r DS -> In r states) by (intros r Hr; unfold DS in Hr; apply filter_In in Hr as [Hr _]; exact Hr).
  assert (HstR : forall r, In r states -> In r R) by (intros r Hr; unfold states in Hr; apply filter_In in Hr as [Hr _]; exact Hr).
  assert (Hiof_lt : forall r, In r R -> nth_error R (i_of r) = Some r /\ i_of r < n).
  { intros r Hr. destruct (In_nth_error R r Hr) as [q Hq]. rewrite (Hiof q r Hq).
    split; [exact Hq | apply nth_error_Some_length' in Hq; exact Hq]. }
  assert (Hjof_lt : forall r, In r states -> nth_error states (j_of r) = Some r /\ j_of r < k).
  { intros r Hr. destruct (In_nth_error states r Hr) as [j Hj]. rewrite (Hjof j r Hj).
    split; [exact Hj | apply nth_error_Some_length' in Hj; exact Hj]. }
  pose proof (proj1 (delta_nodup p Hrs)) as NdD. change (delta_states p) with DS in NdD.
  assert (Hjd : forall r, In r DS -> nth_error DS (jd_of r) = Some r /\ jd_of r < kd)
    by (intros r Hr; split; [exact (dindex_nth DS r Hr) | exact (dindex_lt DS r Hr)]).
  assert (Hcar : forall j h, nth_error states j = Some h -> exists gs ts, nth_error (mview p t) j = Some (GA gs) /\
             lookup tys h = Some ts /\ all_some (map row_args gs) = Some (rel_args h s) /\
             Forall (fun vs => length vs = length ts) (rel_args h s)).
  { intros j h Hj. destruct (Hst j h ltac:(rewrite <- Est; exact Hj)) as [gs [ts [Htj [Hts [Hgs Hl]]]]].
    exists gs, ts. split.
    - rewrite nth_error_firstn in Htj. destruct (Nat.ltb j _); [exact Htj | discriminate].
    - split; [| auto]. rewrite (lookup_tys D R tys Htys h); [exact Hts |]. apply HstR. eapply nth_error_In; exact Hj. }
  assert (Hplain : forall j h, nth_error states j = Some h -> ~ In h DS -> nth_error t j = nth_error (mview p t) j).
  { intros j h Hj Hn. assert (Hjk : j < k) by (apply nth_error_Some_length' in Hj; exact Hj).
    destruct (nth_error t j) as [x|] eqn:Ex; [| apply nth_error_None in Ex; unfold nc in Lt; lia].
    symmetry. apply (mview_plain p t j x ltac:(change (length (states_of p)) with k; change (length (wheads p)) with m; lia) Ex).
    intros r Hr. rewrite <- Est in Hr. rewrite Hj in Hr. injection Hr as <-. exact Hn. }
  assert (Hrest : forall j, k <= j < k + m + 1 -> nth_error t j = nth_error (mview p t) j).
  { intros j Hjk. destruct (nth_error t j) as [x|] eqn:Ex; [| apply nth_error_None in Ex; unfold nc in Lt; lia].
    symmetry. apply (mview_plain p t j x ltac:(change (length (states_of p)) with k; change (length (wheads p)) with m; lia) Ex).
    intros r Hr. exfalso. apply nth_error_Some_length' in Hr. change (length (states_of p)) with k in Hr. lia. }
  assert (Hdel : forall r, In r DS -> exists B P M, nth_error t (j_of r) = Some (GA B) /\
             nth_error t (k + m + 1 + 2 * jd_of r) = Some (GA P) /\ nth_error t (S (k + m + 1 + 2 * jd_of r)) = Some (GA M) /\
             oinv B P M /\ nth_error (mview p t) (j_of r) = Some (GA (oview B P M)) /\
             all_some (map row_args (oview B P M)) = Some (rel_args r s) /\
             Forall (fun vs => length vs = length (ts_of r)) (rel_args r s)).
  { intros r Hr. destruct (Hdt r Hr) as [j [B [P [M [Hj [HB [HP [HM Hinv]]]]]]]].
    rewrite <- Est in Hj. rewrite (Hjof j r Hj). exists B, P, M.
    assert (Hmv : nth_error (mview p t) j = Some (GA (oview B P M)))
      by (apply (mview_delta p t j r B P M); [rewrite <- Est; exact Hj | exact Hr | exact HB | exact HP | exact HM]).
    destruct (Hcar j r Hj) as [gs [ts [Hm [Hts [Hgs Hl]]]]]. rewrite Hmv in Hm. injection Hm as <-.
    assert (Ets : ts_of r = ts) by (unfold ts_of, tsof; rewrite Hts; reflexivity). rewrite Ets.
    exact (conj HB (conj HP (conj HM (conj Hinv (conj Hmv (conj Hgs Hl)))))). }
  set (d0 := add_facts inputs s) in *.
  assert (Sd0 : StronglySorted flt d0) by (apply add_facts_sorted, Ss).
  assert (Hfa : forall r (P : list value -> Prop), Forall P (rel_args r s) -> Forall P (rel_args r (norm inputs)) -> Forall P (rel_args r d0)).
  { intros r P0 A B. apply Forall_forall. intros vs Hvs. unfold d0 in Hvs. apply rel_args_add in Hvs as [Hv | Hv];
      [exact (proj1 (Forall_forall _ _) B vs Hv) | exact (proj1 (Forall_forall _ _) A vs Hv)]. }
  assert (Hnoin : forall r, rel_args r (norm inputs) = [] -> rel_args r d0 = rel_args r s).
  { intros r E. apply rlt_unique; [apply rel_args_sorted, Sd0 | apply rel_args_sorted, Ss |].
    intros vs. unfold d0. rewrite rel_args_add, E. cbn. tauto. }
  (* ---- the encoded tables ---- *)
  destruct (run_defs_nth encs Gin G1 HG1) as [tbls [-> [Ltb Htb]]].
  assert (Ltb' : length tbls = n) by (rewrite Ltb; unfold encs, ridx; rewrite length_map, length_combine, length_seq; lia).
  assert (Hencq : forall q r, nth_error R q = Some r -> exists g, nth_error tbls q = Some g /\
             geval (Gin ++ firstn q tbls) [] (if mem r DS then
                 XMatchL (XGlob q) (XGlob (n + j_of r))
                   (XPrim PArr [XPrim (PMergeRows (ts_of r))
                      [flist (mk_ovl (n + j_of r) (cp0 + 2 * jd_of r) (S (cp0 + 2 * jd_of r)) (ts_of r)); enc_rows q (ts_of r)]])
               else enc_c tys cidx (r, q)) = Some g).
  { intros q r Hq.
    assert (Eq : nth_error encs q = Some (if mem r DS then
                 XMatchL (XGlob q) (XGlob (n + j_of r))
                   (XPrim PArr [XPrim (PMergeRows (ts_of r))
                      [flist (mk_ovl (n + j_of r) (cp0 + 2 * jd_of r) (S (cp0 + 2 * jd_of r)) (ts_of r)); enc_rows q (ts_of r)]])
               else enc_c tys cidx (r, q))).
    { unfold encs, ridx, n. rewrite nth_error_map, (nth_combine_seq R 0 q r Hq). reflexivity. }
    destruct (Htb q _ Eq) as [g [Hg Gg]]. exists g. split; [exact Hg | exact Gg]. }
  assert (Htp : forall q r, nth_error R q = Some r -> ~ In r DS -> exists gs ts, nth_error tbls q = Some (GA gs) /\
             lookup tys r = Some ts /\ all_some (map row_args gs) = Some (rel_args r d0) /\
             Forall (fun vs => length vs = length ts) (rel_args r d0)).
  { intros q r Hq Hn. destruct (Hencq q r Hq) as [g [Hg Gg]]. rewrite (mem_false r DS Hn) in Gg.
    assert (H1 : nth_error (Gin ++ firstn q tbls) q = Some (raw_rows (rel_args r (norm inputs))))
      by (apply nth_error_app_l, Hrow, Hq).
    assert (H2 : forall c, lookup cidx r = Some c -> exists gs ts, nth_error (Gin ++ firstn q tbls) c = Some (GA gs) /\
                   lookup tys r = Some ts /\ all_some (map row_args gs) = Some (rel_args r s) /\
                   Forall (fun vs => length vs = length ts) (rel_args r s)).
    { intros c Ec. unfold cidx in Ec. apply (lookup_combine_seq states n r NdS c) in Ec as [j [Hj ->]].
      destruct (Hcar j r Hj) as [gs [ts [Hm [Hts [Hgs Hl]]]]]. exists gs, ts. split; [| auto].
      apply nth_error_app_l, Ht_in. rewrite (Hplain j r Hj Hn). exact Hm. }
    assert (H3 : lookup cidx r = None -> rel_args r s = []).
    { intros Ec. apply rel_args_nil. intros f Hf Efr.
      assert (Hin : In (fst f) states) by (rewrite Est; exact (Hsr f Hf)).
      rewrite Efr in Hin. destruct (In_nth_error states r Hin) as [j Hj].
      assert (E : lookup cidx r = Some (n + j))
        by exact (proj2 (lookup_combine_seq states n r NdS (n + j)) (ex_intro _ j (conj Hj eq_refl))).
      congruence. }
    destruct (enc_c_ok _ tys cidx r q inputs s g Ss H1 H2 H3 Gg) as [gs [ts [-> Hrest0]]].
    exists gs, ts. split; [exact Hg | exact Hrest0]. }
  assert (Htd : forall r, In r DS -> exists B P M g, nth_error t (j_of r) = Some (GA B) /\
             nth_error t (k + m + 1 + 2 * jd_of r) = Some (GA P) /\ nth_error t (S (k + m + 1 + 2 * jd_of r)) = Some (GA M) /\
             oinv B P M /\ nth_error (mview p t) (j_of r) = Some (GA (oview B P M)) /\
             all_some (map row_args (oview B P M)) = Some (rel_args r s) /\
             Forall (fun vs => length vs = length (ts_of r)) (rel_args r s) /\
             nth_error tbls (i_of r) = Some g /\
             (rel_args r (norm inputs) = [] -> g = GA B) /\
             (rel_args r (norm inputs) <> [] -> exists gs, g = GA gs /\ all_some (map row_args gs) = Some (rel_args r d0) /\
                Forall good_row gs /\ StronglySorted nlt gs /\
                Forall (fun vs => length vs = length (ts_of r)) (rel_args r (norm inputs)))).
  { intros r Hr. destruct (Hdel r Hr) as [B [P [M [HB [HP [HM [Hinv [Hmv [Hrw Hl]]]]]]]]].
    destruct (Hiof_lt r (HstR r (HDS r Hr))) as [Hq Lq].
    destruct (Hencq (i_of r) r Hq) as [g [Hg Gg]]. rewrite (proj2 (mem_in r DS) Hr) in Gg.
    assert (Lj : j_of r < k) by exact (proj2 (Hjof_lt r (HDS r Hr))).
    assert (Ljd : jd_of r < kd) by exact (proj2 (Hjd r Hr)).
    assert (HB' : nth_error (Gin ++ firstn (i_of r) tbls) (n + j_of r) = Some (GA B)) by (apply nth_error_app_l, Ht_in, HB).
    assert (HP' : nth_error (Gin ++ firstn (i_of r) tbls) (cp0 + 2 * jd_of r) = Some (GA P)).
    { apply nth_error_app_l. replace (cp0 + 2 * jd_of r) with (n + (k + m + 1 + 2 * jd_of r)) by (unfold cp0; lia). apply Ht_in, HP. }
    assert (HM' : nth_error (Gin ++ firstn (i_of r) tbls) (S (cp0 + 2 * jd_of r)) = Some (GA M)).
    { apply nth_error_app_l. replace (S (cp0 + 2 * jd_of r)) with (n + S (k + m + 1 + 2 * jd_of r)) by (unfold cp0; lia). apply Ht_in, HM. }
    assert (Hi' : nth_error (Gin ++ firstn (i_of r) tbls) (i_of r) = Some (raw_rows (rel_args r (norm inputs))))
      by (apply nth_error_app_l, Hrow, Hq).
    destruct (enc_d_ok _ r (i_of r) (n + j_of r) (cp0 + 2 * jd_of r) (S (cp0 + 2 * jd_of r)) (ts_of r) inputs s B P M g
                Ss Hi' HB' HP' HM' Hinv Hrw Gg) as [E1 E2].
    destruct (enc_d_ok2 _ r (i_of r) (n + j_of r) (cp0 + 2 * jd_of r) (S (cp0 + 2 * jd_of r)) (ts_of r) inputs s B P M g
                Ss Hi' HB' HP' HM' Hinv Hrw Gg) as [_ E3].
    exists B, P, M, g. refine (conj HB (conj HP (conj HM (conj Hinv (conj Hmv (conj Hrw (conj Hl (conj Hg (conj E1 _))))))))).
    intros Ne. destruct (E2 Ne) as [gs [-> [A1 [A2 A3]]]]. exists gs. exact (conj eq_refl (conj A1 (conj A2 (conj A3 (E3 Ne))))). }
  (* ---- the views of the carried tables ---- *)
  assert (LG1 : length (Gin ++ tbls) = gv0) by (unfold gv0; rewrite length_app, LGin, Ltb'; lia).
  set (Vt := map (fun j => nth j t GU) (seq 0 (k + m)) ++ map (fun j => nth (k + m + 1 + j) t GU) (seq 0 (2 * kd))
             ++ map (fun j => nth (k + m + 1 + 2 * kd + j) t GU) (seq 0 (3 * kk))) in *.
  assert (Hview : run_defs (Gin ++ tbls) views = Some ((Gin ++ tbls) ++ Vt)).
  { unfold views, Vt. rewrite run_defs_app.
    rewrite (run_defs_map (fun j => view (n + j)) (fun j => nth j t GU) (seq 0 (k + m)) (Gin ++ tbls)).
    - cbv iota beta. rewrite run_defs_app.
      rewrite (run_defs_map (fun j => view (cp0 + j)) (fun j => nth (k + m + 1 + j) t GU) (seq 0 (2 * kd))).
      + cbv iota beta. rewrite !app_assoc. apply run_defs_map. intros j G'' Hj. apply in_seq in Hj as [_ Hj]. cbn [plus] in Hj.
        unfold view. rewrite geval_if. cbn [geval gtrue].
        rewrite <- !app_assoc. apply nth_error_app_l.
        replace (ck0 + j) with (n + (k + m + 1 + 2 * kd + j)) by (unfold ck0, cp0; lia).
        apply Ht_in. apply nth_error_nth'. unfold nc in Lt. lia.
      + intros j G'' Hj. apply in_seq in Hj as [_ Hj]. cbn [plus] in Hj.
        unfold view. rewrite geval_if. cbn [geval gtrue].
        rewrite <- !app_assoc. apply nth_error_app_l.
        replace (cp0 + j) with (n + (k + m + 1 + j)) by (unfold cp0; lia).
        apply Ht_in. apply nth_error_nth'. unfold nc in Lt. lia.
    - intros j G'' Hj. apply in_seq in Hj as [_ Hj]. cbn [plus] in Hj.
      unfold view. rewrite geval_if. cbn [geval gtrue].
      rewrite <- !app_assoc. apply nth_error_app_l. apply Ht_in. apply nth_error_nth'. unfold nc in Lt. lia. }
  rewrite Hview in HG1v. injection HG1v as <-.
  set (G1v := (Gin ++ tbls) ++ Vt) in *.
  assert (LVt : length Vt = k + m + 2 * kd + 3 * kk) by (unfold Vt; rewrite !length_app, !length_map, !length_seq; lia).
  assert (LG1v : length G1v = grow) by (unfold G1v, grow, gvk0, gvp0; rewrite length_app, LG1, LVt; lia).
  (* ---- the flags row and the valid bit ---- *)
  set (row := map GB bs ++ [GB vb]) in *.
  assert (Lrow : length row = S n) by (unfold row; rewrite length_app, length_map, Lbs; cbn; lia).
  assert (Hfl' : nth_error t (k + m) = Some (GA [GT row])) by (rewrite (Hrest (k + m) ltac:(lia)); exact Hfl).
  assert (Hflt : nth_error G1v (n + (k + m)) = Some (GA [GT row])).
  { unfold G1v. apply nth_error_app_l, nth_error_app_l. apply Ht_in. exact Hfl'. }
  assert (E1 : geval G1v [] (XPrim PGet [XGlob (n + (k + m)); XConst (GI 0)]) = Some (GT row)).
  { rewrite geval_prim. cbn [gevals geval]. rewrite Hflt. cbn [gevals geval]. apply pget0. }
  assert (E2 : geval (G1v ++ [GT row]) [] (XProj (S n) n (XGlob grow)) = Some (GB vb)).
  { rewrite geval_proj. cbn [geval]. rewrite nth_error_app2, LG1v, PeanoNat.Nat.sub_diag by lia. cbn [nth_error].
    rewrite Lrow, PeanoNat.Nat.eqb_refl. unfold row. rewrite nth_error_app2 by (rewrite length_map; lia).
    rewrite length_map, Lbs, PeanoNat.Nat.sub_diag. reflexivity. }
  assert (Haux : run_defs G1v aux = Some (G1v ++ [GT row; GB vb])).
  { unfold aux. rewrite run_defs_cons, E1. cbv iota beta. rewrite run_defs_cons, E2. cbv iota beta. cbn [run_defs].
    rewrite <- app_assoc. reflexivity. }
  rewrite Haux in HG1a. injection HG1a as <-.
  set (G1a := G1v ++ [GT row; GB vb]) in *.
  assert (LG1a : length G1a = gf0) by (unfold G1a, gf0, gvalid; rewrite length_app, LG1v; cbn; lia).
  assert (Hgrow : nth_error G1a grow = Some (GT row))
    by (unfold G1a; rewrite nth_error_app2, LG1v, PeanoNat.Nat.sub_diag by lia; reflexivity).
  assert (Hgv : nth_error G1a gvalid = Some (GB vb)).
  { unfold G1a, gvalid. rewrite nth_error_app2, LG1v by lia. replace (S grow - grow) with 1 by lia. reflexivity. }
  (* ---- the flags at the start ---- *)
  set (ne := fun q => match nth_error R q with Some r => match rel_args r (norm inputs) with [] => false | _ => true end | None => false end).
  set (bv := fun q => GB (if vb then nth q bs false || ne q else true)).
  assert (Hbf : run_defs G1a bflags = Some (G1a ++ map bv (seq 0 n))).
  { apply run_defs_map. intros q G'' Hq. apply in_seq in Hq as [_ Hq]. cbn [plus] in Hq.
    rewrite geval_if. cbn [geval]. rewrite (nth_error_app_l _ _ _ _ Hgv).
    unfold bv. destruct vb; [| reflexivity].
    cbv iota. rewrite geval_gor, geval_proj. cbn [geval]. rewrite (nth_error_app_l _ _ _ _ Hgrow), Lrow, PeanoNat.Nat.eqb_refl.
    assert (Hq' : nth_error row q = Some (GB (nth q bs false))).
    { unfold row. rewrite nth_error_app1 by (rewrite length_map; lia). rewrite nth_error_map.
      rewrite (nth_error_nth' bs false) by lia. reflexivity. }
    cbv iota. rewrite Hq'. destruct (nth q bs false); [reflexivity |].
    destruct (nth_error R q) as [r|] eqn:Hrq; [| apply nth_error_None in Hrq; unfold n in Hq; lia].
    unfold G1a, G1v. rewrite <- !app_assoc.
    rewrite (nonempty_in_ok Gin _ [] q (rel_args r (norm inputs)) (Hrow r q Hrq)).
    unfold ne. rewrite Hrq. reflexivity. }
  rewrite Hbf in HG1b. injection HG1b as <-.
  set (G1b := G1a ++ map bv (seq 0 n)) in *.
  assert (LG1b : length G1b = go0) by (unfold G1b, go0; rewrite length_app, LG1a, length_map, length_seq; lia).
  (* ---- the tick's overlays ---- *)
  destruct (run_defs_nth ovls G1b Gd0 HG1o) as [ovv [-> [Lov Hov]]].
  assert (Lovv : length ovv = 2 * kd) by (rewrite Lov; unfold ovls; apply length_flat_map2; reflexivity).
  set (Gd0 := G1b ++ ovv) in *.
  assert (LGd0 : length Gd0 = go0 + 2 * kd) by (unfold Gd0; rewrite length_app, LG1b, Lovv; lia).
  (* positions in the globals after the prefix *)
  assert (P1 : forall x v, nth_error Gin x = Some v -> nth_error Gd0 x = Some v).
  { intros x v Hx. unfold Gd0, G1b, G1a, G1v. rewrite <- !app_assoc. apply nth_error_app_l, Hx. }
  assert (P2 : forall q v, nth_error tbls q = Some v -> nth_error Gd0 (n + nc + q) = Some v).
  { intros q v Hq. unfold Gd0, G1b, G1a, G1v. rewrite <- !app_assoc.
    rewrite nth_error_app2 by lia. rewrite LGin. replace (n + nc + q - (n + nc)) with q by lia. apply nth_error_app_l, Hq. }
  assert (PV : forall y v, nth_error Vt y = Some v -> nth_error Gd0 (gv0 + y) = Some v).
  { intros y v Hy. unfold Gd0, G1b, G1a. rewrite <- !app_assoc. unfold G1v. rewrite <- !app_assoc.
    rewrite (app_assoc Gin tbls). rewrite nth_error_app2 by lia. rewrite LG1. replace (gv0 + y - gv0) with y by lia.
    apply nth_error_app_l, Hy. }
  assert (P3 : forall j, j < k + m -> nth_error Gd0 (gv0 + j) = nth_error t j).
  { intros j Hj. rewrite (nth_error_nth' t GU) by (unfold nc in Lt; lia). apply PV.
    unfold Vt. rewrite nth_error_app1 by (rewrite length_map, length_seq; lia).
    rewrite nth_error_map, nth_error_seq' by exact Hj. reflexivity. }
  assert (P4 : forall y, y < 2 * kd -> nth_error Gd0 (gvp0 + y) = nth_error t (k + m + 1 + y)).
  { intros y Hy. rewrite (nth_error_nth' t GU) by (unfold nc in Lt; lia).
    replace (gvp0 + y) with (gv0 + (k + m + y)) by (unfold gvp0; lia). apply PV.
    unfold Vt. rewrite nth_error_app2 by (rewrite length_map, length_seq; lia). rewrite length_map, length_seq.
    replace (k + m + y - (k + m)) with y by lia.
    rewrite nth_error_app1 by (rewrite length_map, length_seq; lia).
    rewrite nth_error_map, nth_error_seq' by exact Hy. reflexivity. }
  assert (P8 : forall y, y < 3 * kk -> nth_error Gd0 (gvk0 + y) = nth_error t (k + m + 1 + 2 * kd + y)).
  { intros y Hy. rewrite (nth_error_nth' t GU) by (unfold nc in Lt; lia).
    replace (gvk0 + y) with (gv0 + (k + m + 2 * kd + y)) by (unfold gvk0, gvp0; lia). apply PV.
    unfold Vt. rewrite nth_error_app2 by (rewrite length_map, length_seq; lia). rewrite length_map, length_seq.
    replace (k + m + 2 * kd + y - (k + m)) with (2 * kd + y) by lia.
    rewrite nth_error_app2 by (rewrite length_map, length_seq; lia). rewrite length_map, length_seq.
    replace (2 * kd + y - 2 * kd) with y by lia.
    rewrite nth_error_map, nth_error_seq' by exact Hy. reflexivity. }
  assert (P5 : nth_error Gd0 grow = Some (GT row) /\ nth_error Gd0 gvalid = Some (GB vb)).
  { split; unfold Gd0, G1b; apply nth_error_app_l, nth_error_app_l; assumption. }
  assert (P6 : forall q, q < n -> nth_error Gd0 (gf0 + q) = Some (bv q)).
  { intros q Hq. unfold Gd0. apply nth_error_app_l. unfold G1b. rewrite nth_error_app2, LG1a by lia.
    replace (gf0 + q - gf0) with q by lia. rewrite nth_error_map, nth_error_seq' by exact Hq. reflexivity. }
  assert (P7 : forall y, nth_error Gd0 (go0 + y) = nth_error ovv y).
  { intros y. unfold Gd0. rewrite nth_error_app2, LG1b by lia. f_equal. lia. }
  (* each delta state's overlays at the tick *)
  assert (Hovr : forall r, In r DS -> exists vP vM, nth_error ovv (2 * jd_of r) = Some vP /\ nth_error ovv (S (2 * jd_of r)) = Some vM /\
             geval (G1b ++ firstn (2 * jd_of r) ovv) [] (XMatchL (XGlob (i_of r)) (XGlob (cp0 + 2 * jd_of r))
                                     (XLet (XPrim PLen [XGlob (n + nc + i_of r)]) (empty_tab (ts_of r)))) = Some vP /\
             geval (G1b ++ firstn (S (2 * jd_of r)) ovv) [] (XMatchL (XGlob (i_of r)) (XGlob (S (cp0 + 2 * jd_of r))) (empty_tab (ts_of r))) = Some vM).
  { intros r Hr. destruct (Hjd r Hr) as [Hn Hl].
    destruct (nth_flat_map2 (fun r => [XMatchL (XGlob (i_of r)) (XGlob (cp0 + 2 * jd_of r))
                                     (XLet (XPrim PLen [XGlob (n + nc + i_of r)]) (empty_tab (ts_of r)));
                                   XMatchL (XGlob (i_of r)) (XGlob (S (cp0 + 2 * jd_of r))) (empty_tab (ts_of r))]) DS
                (jd_of r) r (fun _ => eq_refl) Hn) as [F1 F2].
    cbn [nth_error] in F1, F2.
    destruct (Hov (2 * jd_of r) _ F1) as [vP [HvP GvP]]. destruct (Hov (S (2 * jd_of r)) _ F2) as [vM [HvM GvM]].
    exists vP, vM. auto. }
  assert (HGb : forall x v l, nth_error Gin x = Some v -> nth_error (G1b ++ l) x = Some v).
  { intros x v l Hx. unfold G1b, G1a, G1v. rewrite <- !app_assoc. apply nth_error_app_l, Hx. }
  assert (HGbt : forall q v l, nth_error tbls q = Some v -> nth_error (G1b ++ l) (n + nc + q) = Some v).
  { intros q v l Hq. unfold G1b, G1a, G1v. rewrite <- !app_assoc.
    rewrite nth_error_app2 by lia. rewrite LGin. replace (n + nc + q - (n + nc)) with q by lia. apply nth_error_app_l, Hq. }
  (* each delta state's table and overlays at the tick, and its carried ones *)
  assert (Htk : forall r, In r DS -> exists Bt Pt Mt, nth_error Gd0 (n + nc + i_of r) = Some (GA Bt) /\
             nth_error Gd0 (go0 + 2 * jd_of r) = Some (GA Pt) /\ nth_error Gd0 (S (go0 + 2 * jd_of r)) = Some (GA Mt) /\
             oinv Bt Pt Mt /\ all_some (map row_args (oview Bt Pt Mt)) = Some (rel_args r d0) /\
             Forall (fun vs => length vs = length (ts_of r)) (rel_args r d0) /\
             (rel_args r (norm inputs) <> [] -> Pt = [] /\ Mt = [])).
  { intros r Hr. destruct (Htd r Hr) as [B [P [M [g [HB [HP [HM [Hinv [Hmv [Hrw [Hl [Hg [Eno Ein]]]]]]]]]]]]].
    destruct (Hovr r Hr) as [vP [vM [HvP [HvM [GvP GvM]]]]].
    destruct (Hiof_lt r (HstR r (HDS r Hr))) as [Hq Lq].
    assert (HGi : forall l, nth_error (G1b ++ l) (i_of r) = Some (raw_rows (rel_args r (norm inputs)))) by (intros l; apply HGb, Hrow, Hq).
    assert (EP : forall l, nth_error (G1b ++ l) (cp0 + 2 * jd_of r) = Some (GA P)).
    { intros l. apply HGb. replace (cp0 + 2 * jd_of r) with (n + (k + m + 1 + 2 * jd_of r)) by (unfold cp0; lia). apply Ht_in, HP. }
    assert (EM : forall l, nth_error (G1b ++ l) (S (cp0 + 2 * jd_of r)) = Some (GA M)).
    { intros l. apply HGb. replace (S (cp0 + 2 * jd_of r)) with (n + S (k + m + 1 + 2 * jd_of r)) by (unfold cp0; lia). apply Ht_in, HM. }
    assert (Hjdl : 2 * jd_of r < 2 * kd) by (destruct (Hjd r Hr); lia).
    rewrite geval_matchl, (xglob_ok _ _ _ _ (HGi _)) in GvP. rewrite geval_matchl, (xglob_ok _ _ _ _ (HGi _)) in GvM.
    unfold raw_rows in GvP, GvM.
    destruct (list_eq_dec (fun a b => list_eq_dec value_eq_dec a b) (rel_args r (norm inputs)) []) as [Ei | Ni].
    - rewrite Ei in GvP, GvM. cbn [map] in GvP, GvM. cbv beta iota in GvP, GvM.
      rewrite (xglob_ok _ _ _ _ (EP _)) in GvP. rewrite (xglob_ok _ _ _ _ (EM _)) in GvM.
      injection GvP as <-. injection GvM as <-.
      rewrite (Eno Ei) in Hg.
      exists B, P, M. split; [exact (P2 _ _ Hg) |]. split; [rewrite P7; exact HvP |].
      split; [replace (S (go0 + 2 * jd_of r)) with (go0 + S (2 * jd_of r)) by lia; rewrite P7; exact HvM |].
      split; [exact Hinv |]. rewrite (Hnoin r Ei). split; [exact Hrw |]. split; [exact Hl |]. intros N; contradiction.
    - destruct (Ein Ni) as [gs [-> [Hgs [Ggs [Sgs Lin]]]]].
      destruct (rel_args r (norm inputs)) as [|vs0 rest] eqn:Er; [contradiction |].
      cbn [map] in GvP, GvM. cbv beta iota in GvP, GvM.
      rewrite geval_let, geval_prim in GvP. cbn [gevals geval] in GvP. rewrite (HGbt _ _ _ Hg) in GvP. cbn [prim_sem] in GvP.
      destruct (in_range (Z.of_nat (length gs))) eqn:Rg; [| discriminate]. cbn in GvP.
      try rewrite empty_tab_ok in GvP. rewrite empty_tab_ok in GvM. injection GvP as <-. injection GvM as <-.
      exists gs, [], []. split; [exact (P2 _ _ Hg) |]. split; [rewrite P7; exact HvP |].
      split; [replace (S (go0 + 2 * jd_of r)) with (go0 + S (2 * jd_of r)) by lia; rewrite P7; exact HvM |].
      split.
      + split; [exact Ggs |]. split; [constructor |]. split; [constructor |]. split; [exact Sgs |].
        split; [constructor |]. split; [constructor |]. split; [intros x [] |]. split; [intros x [] |].
        rewrite PeanoNat.Nat.add_0_r. exact Rg.
      + rewrite oview_nil. split; [exact Hgs |]. split; [| intros _; split; reflexivity].
        apply Hfa; [exact Hl | rewrite Er; exact Lin]. }
  assert (Hcv : forall r, In r DS -> exists B P M, nth_error Gd0 (gv0 + j_of r) = Some (GA B) /\
             nth_error Gd0 (gvp0 + 2 * jd_of r) = Some (GA P) /\ nth_error Gd0 (S (gvp0 + 2 * jd_of r)) = Some (GA M) /\
             oinv B P M /\ nth_error (mview p t) (j_of r) = Some (GA (oview B P M))).
  { intros r Hr. destruct (Hdel r Hr) as [B [P [M [HB [HP [HM [Hinv [Hmv _]]]]]]]].
    assert (Lj : j_of r < k) by exact (proj2 (Hjof_lt r (HDS r Hr))).
    assert (Ljd : jd_of r < kd) by exact (proj2 (Hjd r Hr)).
    exists B, P, M. split; [rewrite P3 by lia; exact HB |].
    split; [rewrite P4 by lia; exact HP |].
    split; [replace (S (gvp0 + 2 * jd_of r)) with (gvp0 + S (2 * jd_of r)) by lia; rewrite P4 by lia;
            replace (k + m + 1 + S (2 * jd_of r)) with (S (k + m + 1 + 2 * jd_of r)) by lia; exact HM |].
    split; [exact Hinv | exact Hmv]. }
  (* ---- the overlay entries ---- *)
  assert (HD0 : forall x o, ovl_of Dov x = Some o -> exists r, In r DS /\
             ((x = n + nc + i_of r /\ o = mk_ovl (n + nc + i_of r) (go0 + 2 * jd_of r) (S (go0 + 2 * jd_of r)) (ts_of r)) \/
              (x = gv0 + j_of r /\ o = mk_ovl (gv0 + j_of r) (gvp0 + 2 * jd_of r) (S (gvp0 + 2 * jd_of r)) (ts_of r)))).
  { intros x o Ho. destruct (ovl_of_in Dov x o Ho) as [Hin Eb]. unfold Dov in Hin. apply in_flat_map in Hin as [r [Hr Hin]].
    exists r. split; [exact Hr |]. destruct Hin as [<- | [<- | []]]; cbn [ov_b] in Eb; [left | right]; split; auto. }
  assert (HD1 : forall r, In r DS -> ovl_of Dov (n + nc + i_of r) = Some (mk_ovl (n + nc + i_of r) (go0 + 2 * jd_of r) (S (go0 + 2 * jd_of r)) (ts_of r))).
  { intros r Hr. apply find_unique; [unfold Dov; apply in_flat_map; exists r; split; [exact Hr | left; reflexivity] | reflexivity |].
    intros o' Ho' Eb. unfold Dov in Ho'. apply in_flat_map in Ho' as [r' [Hr' Ho']].
    destruct (Hiof_lt r (HstR r (HDS r Hr))) as [Hq Lq]. destruct (Hiof_lt r' (HstR r' (HDS r' Hr'))) as [Hq' Lq'].
    destruct Ho' as [<- | [<- | []]]; cbn [ov_b] in Eb.
    - assert (E : i_of r' = i_of r) by lia. rewrite E in Hq'. rewrite Hq in Hq'. injection Hq' as ->. reflexivity.
    - exfalso. unfold gv0 in Eb. lia. }
  assert (HD2 : forall r, In r DS -> ovl_of Dov (gv0 + j_of r) = Some (mk_ovl (gv0 + j_of r) (gvp0 + 2 * jd_of r) (S (gvp0 + 2 * jd_of r)) (ts_of r))).
  { intros r Hr. apply find_unique; [unfold Dov; apply in_flat_map; exists r; split; [exact Hr | right; left; reflexivity] | reflexivity |].
    intros o' Ho' Eb. unfold Dov in Ho'. apply in_flat_map in Ho' as [r' [Hr' Ho']].
    destruct (Hjof_lt r (HDS r Hr)) as [Hq Lq]. destruct (Hjof_lt r' (HDS r' Hr')) as [Hq' Lq'].
    destruct (Hiof_lt r' (HstR r' (HDS r' Hr'))) as [_ Li'].
    destruct Ho' as [<- | [<- | []]]; cbn [ov_b] in Eb.
    - exfalso. unfold gv0 in Eb. lia.
    - assert (E : j_of r' = j_of r) by lia. rewrite E in Hq'. rewrite Hq in Hq'. injection Hq' as ->. reflexivity. }
  assert (HDlt : forall x o, ovl_of Dov x = Some o -> n + nc <= x < gv0 + k).
  { intros x o Ho. destruct (HD0 x o Ho) as [r [Hr [[-> _] | [-> _]]]].
    - destruct (Hiof_lt r (HstR r (HDS r Hr))) as [_ L]. unfold gv0. lia.
    - destruct (Hjof_lt r (HDS r Hr)) as [_ L]. unfold gv0. lia. }
  assert (Hlow : forall x, x < n + nc -> ovl_of Dov x = None).
  { intros x Hx. destruct (ovl_of Dov x) as [o|] eqn:Eo; [| reflexivity]. destruct (HDlt x o Eo). lia. }
  assert (Hhigh : forall x, gv0 + k <= x -> ovl_of Dov x = None).
  { intros x Hx. destruct (ovl_of Dov x) as [o|] eqn:Eo; [| reflexivity]. destruct (HDlt x o Eo). lia. }
  assert (Hntab : forall q r, nth_error R q = Some r -> ~ In r DS -> ovl_of Dov (n + nc + q) = None).
  { intros q r Hq Hn. destruct (ovl_of Dov (n + nc + q)) as [o|] eqn:Eo; [| reflexivity]. exfalso.
    destruct (HD0 _ o Eo) as [r' [Hr' [[E _] | [E _]]]].
    - assert (E' : i_of r' = q) by lia. destruct (Hiof_lt r' (HstR r' (HDS r' Hr'))) as [Hq' _]. rewrite E', Hq in Hq'.
      injection Hq' as ->. exact (Hn Hr').
    - destruct (Hjof_lt r' (HDS r' Hr')) as [_ L]. assert (Lq : q < n) by (apply nth_error_Some_length' in Hq; exact Hq).
      unfold gv0 in E. lia. }
  assert (Hnview : forall j h, nth_error states j = Some h -> ~ In h DS -> ovl_of Dov (gv0 + j) = None).
  { intros j h Hj Hn. destruct (ovl_of Dov (gv0 + j)) as [o|] eqn:Eo; [| reflexivity]. exfalso.
    destruct (HD0 _ o Eo) as [r' [Hr' [[E _] | [E _]]]].
    - destruct (Hiof_lt r' (HstR r' (HDS r' Hr'))) as [_ L]. unfold gv0 in E. lia.
    - assert (E' : j_of r' = j) by lia. destruct (Hjof_lt r' (HDS r' Hr')) as [Hq' _]. rewrite E', Hj in Hq'.
      injection Hq' as ->. exact (Hn Hr'). }
  (* ---- the ghost: the globals with each overlaid table replaced by the table it stands for ---- *)
  set (Gm0 := gupd Dov Gd0).
  assert (Horel0 : orel Dov Gd0 Gm0).
  { apply gupd_orel. intros x o Ho. destruct (HD0 x o Ho) as [r [Hr [[-> ->] | [-> ->]]]]; cbn [ov_p ov_m].
    - destruct (Htk r Hr) as [Bt [Pt [Mt [HB [HP [HM [Hinv _]]]]]]]. exists Bt, Pt, Mt. auto.
    - destruct (Hcv r Hr) as [B [P [M [HB [HP [HM [Hinv _]]]]]]]. exists B, P, M. auto. }
  assert (LGm0 : length Gm0 = go0 + 2 * kd) by (unfold Gm0; rewrite gupd_len; exact LGd0).
  assert (Gm0_none : forall x, ovl_of Dov x = None -> nth_error Gm0 x = nth_error Gd0 x) by (intros x Hx; exact (gupd_none Dov Gd0 x Hx)).
  (* each relation's table at the tick, in the ghost *)
  assert (Htab : forall q r, nth_error R q = Some r -> exists gs ts, nth_error Gm0 (n + nc + q) = Some (GA gs) /\
             lookup tys r = Some ts /\ all_some (map row_args gs) = Some (rel_args r d0) /\
             Forall (fun vs => length vs = length ts) (rel_args r d0)).
  { intros q r Hq. destruct (in_dec string_dec r DS) as [Hr | Hn].
    - destruct (Htk r Hr) as [Bt [Pt [Mt [HB [HP [HM [Hinv [Hrw [Hl _]]]]]]]]].
      rewrite (Hiof q r Hq) in HB.
      assert (Hts : lookup tys r = Some (ts_of r)).
      { destruct (Hjof_lt r (HDS r Hr)) as [Hj _]. destruct (Hcar _ r Hj) as [gs [ts [_ [Hts _]]]].
        unfold ts_of, tsof. rewrite Hts. reflexivity. }
      exists (oview Bt Pt Mt), (ts_of r). split; [| auto].
      pose proof (HD1 r Hr) as Ho. rewrite (Hiof q r Hq) in Ho.
      exact (gupd_some Dov Gd0 _ _ Bt Pt Mt Ho HB HP HM).
    - destruct (Htp q r Hq Hn) as [gs [ts [Hg Hrest0]]]. exists gs, ts. split; [| exact Hrest0].
      rewrite (Gm0_none _ (Hntab q r Hq Hn)). exact (P2 _ _ Hg). }
  assert (Hghv : forall j, j < k -> nth_error Gm0 (gv0 + j) = nth_error (mview p t) j).
  { intros j Hj. destruct (nth_error states j) as [h|] eqn:Ehj; [| apply nth_error_None in Ehj; unfold k in Hj; lia].
    destruct (in_dec string_dec h DS) as [Hr | Hn].
    - rewrite <- (Hjof j h Ehj). destruct (Hcv h Hr) as [B [P [M [HB [HP [HM [Hinv Hmv]]]]]]].
      rewrite Hmv. exact (gupd_some Dov Gd0 _ _ B P M (HD2 h Hr) HB HP HM).
    - rewrite (Gm0_none _ (Hnview j h Ehj Hn)), P3 by lia. exact (Hplain j h Ehj Hn). }
  assert (Hghr : forall j, k <= j < k + m -> nth_error Gm0 (gv0 + j) = nth_error (mview p t) j).
  { intros j Hj. rewrite (Gm0_none _ (Hhigh (gv0 + j) ltac:(lia))), P3 by lia. apply Hrest. lia. }
  (* ---- the strata, on the ghost ---- *)
  assert (HT0 : tabs_ok Gm0 C0 d0).
  { intros r T ET. unfold tabof, C0 in ET. cbn [cc_tab] in ET.
    apply (lookup_combine_seq R (n + nc) r NdR T) in ET as [i [Hi ->]].
    destruct (Htab i r Hi) as [gs [ts [Hgs [_ [Hrows _]]]]].
    exists (GA gs). split; [exact Hgs |]. exists gs. split; [reflexivity | exact Hrows]. }
  assert (HA0 : arity_ok C0 d0).
  { intros r ts f Hts Hf. unfold tyof, C0 in Hts. cbn [cc_ty] in Hts.
    pose proof (lookup_some_in tys r ts Hts) as Hr0. rewrite (tys_keys D R tys Htys) in Hr0.
    destruct (In_nth_error R r Hr0) as [i Hi].
    destruct (Htab i r Hi) as [gs [ts' [_ [Hts' [_ Hl]]]]].
    rewrite Hts in Hts'. injection Hts' as <-. apply (proj1 (Forall_forall _ _) Hl).
    rewrite rel_args_slice. apply in_map, Hf. }
  assert (HF0 : forall x f, lookup F0 x = Some f -> exists q, nth_error R q = Some x /\ f = gf0 + q /\ q < n).
  { intros x f Hf. apply (lookup_combine_seq R _ x NdR f) in Hf as [q [Hq ->]]. exists q. split; [exact Hq |].
    split; [reflexivity |]. apply nth_error_Some_length' in Hq. exact Hq. }
  assert (HbvG : forall q, q < n -> nth_error Gm0 (gf0 + q) = Some (bv q)).
  { intros q Hq. rewrite (Gm0_none _ (Hhigh (gf0 + q) ltac:(unfold gf0, gvalid, grow, gvk0, gvp0; lia))). exact (P6 q Hq). }
  assert (Hvb0 : nth_error Gm0 gvalid = Some (GB vb)).
  { rewrite (Gm0_none _ (Hhigh gvalid ltac:(unfold gvalid, grow, gvk0, gvp0; lia))). exact (proj2 P5). }
  assert (Hfl0 : flags_ok Gm0 F0).
  { intros x f Hf. destruct (HF0 x f Hf) as [q [_ [-> Hq]]]. rewrite (HbvG q Hq). unfold bv. eauto. }
  assert (Hin0 : forall q x, nth_error R q = Some x -> ne q = false -> forall vs, ~ In (x, vs) (norm inputs)).
  { intros q x Hq Hne vs Hin. unfold ne in Hne. rewrite Hq in Hne.
    assert (Hv : In vs (rel_args x (norm inputs))) by (apply in_rel_args, Hin).
    destruct (rel_args x (norm inputs)); [destruct Hv | discriminate]. }
  assert (Hd0 : forall x vs, In (x, vs) d0 <-> In (x, vs) s \/ In (x, vs) (norm inputs)).
  { intros x vs. rewrite <- !in_rel_args. unfold d0. rewrite rel_args_add. tauto. }
  assert (HcaG : forall dfp, (forall i h, nth_error H i = Some h -> exists g, nth_error (mview p t) (k + i) = Some g /\ trep dfp h g) ->
            cached Gm0 Cc dfp).
  { intros dfp Hcap h c Hc. apply (lookup_combine_seq H (gv0 + k) h NdH c) in Hc as [i [Hi ->]].
    destruct (Hcap i h Hi) as [g [Hg Hrep]]. exists g. split; [| exact Hrep].
    assert (Him : i < m) by (apply nth_error_Some_length' in Hi; exact Hi).
    replace (gv0 + k + i) with (gv0 + (k + i)) by lia. rewrite (Hghr (k + i)) by lia. exact Hg. }
  assert (HarG : forall dfp, (forall r ts f, cols D r = Some ts -> In f (slice dfp r) -> length (snd f) = length ts) ->
            arity_ok C0 dfp).
  { intros dfp Hadp r ts f Hts Hf. exact (Hadp r ts f (HtysD r ts Hts) Hf). }
  assert (HsyG : forall d0p, vb = true ->
            (forall q x, nth_error R q = Some x -> nth_error bs q = Some false -> same_on (fun y => y = x) d0p s) ->
            synced Gm0 F0 d0 d0p).
  { intros d0p Evb Hsyp x f Hf Hff. destruct (HF0 x f Hf) as [q [Hq [-> Hqn]]]. rewrite (HbvG q Hqn) in Hff. injection Hff as Hff.
    rewrite Evb in Hff. apply orb_false_iff in Hff as [Hc Hne].
    assert (Hcq : nth_error bs q = Some false) by (rewrite <- Hc; apply nth_error_nth'; lia).
    intros y vs ->. rewrite Hd0. rewrite <- (Hsyp q x Hq Hcq x vs eq_refl).
    pose proof (Hin0 q x Hq Hne vs). tauto. }
  assert (Hpre1 : vb = true -> exists dfp dp, cached Gm0 Cc dfp /\ arity_ok C0 dfp /\ StronglySorted flt dp /\
            run_strata fuel (strata p) dp = Some dfp /\ synced Gm0 F0 d0 dp /\ strata_sep (strata p) [] = true).
  { intros Evb. destruct (Hval Evb) as [d0p [dfp [Sdp [Hrp [Hadp [Hcap [Hsyp Hnxp]]]]]]].
    exists dfp, d0p. split; [exact (HcaG dfp Hcap) |]. split; [exact (HarG dfp Hadp) |].
    split; [exact Sdp |]. split; [exact Hrp |]. split; [exact (HsyG d0p Evb Hsyp) | exact Hsep]. }
  (* each page's kept list, in the ghost *)
  assert (Hhi : forall x, gvk0 <= x -> nth_error Gm0 x = nth_error Gd0 x)
    by (intros x Hx; apply Gm0_none, Hhigh; unfold gvk0, gvp0 in Hx; lia).
  assert (HKQ : KQ PK (strata p) Gm0 d0).
  { split.
    - intros ps kg Hin. destruct (HPK ps kg Hin) as [j [Hj [Ljk ->]]]. cbn [kg_b kg_p kg_m kg_in].
      destruct (Hkt j ps Hj) as [KB [KP [KM [HB [HP [HM [Hinv Hk]]]]]]].
      assert (Hs : In (ps_src ps) states).
      { rewrite Est. apply (proj1 (GirDelta.mem_in _ _)). rewrite forallb_forall in Hsrcb. exact (Hsrcb ps (nth_error_In _ _ Hj)). }
      destruct (Hiof_lt _ (HstR _ Hs)) as [Hq Lq].
      exists KB, KP, KM, (rel_args (ps_src ps) (norm inputs)).
      split; [rewrite Hhi by lia; rewrite P8 by lia; exact HB |].
      split; [rewrite Hhi by lia; replace (S (gvk0 + 3 * j)) with (gvk0 + (3 * j + 1)) by lia; rewrite P8 by lia;
              rewrite <- HP; f_equal; lia |].
      split; [rewrite Hhi by lia; replace (S (S (gvk0 + 3 * j))) with (gvk0 + (3 * j + 2)) by lia; rewrite P8 by lia;
              rewrite <- HM; f_equal; lia |].
      split; [exact Hinv |]. split.
      + rewrite (Gm0_none (i_of (ps_src ps)) (Hlow (i_of (ps_src ps)) ltac:(lia))). apply P1, Hrow, Hq.
      + intros Ei. rewrite (Hnoin _ Ei). exact Hk.
    - intros ps kg Hin Hnh. exfalso. destruct (HPK ps kg Hin) as [j [Hj _]].
      destruct (pk_okb_page _ _ _ ps Hpk (nth_error_In _ _ Hj)) as [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ Hh]]]]]]]]]]]].
      exact (Hnh Hh). }
  destruct (dsub_defs Dov ds1 Gd0 Gm0 G2 Horel0 HG2) as [Gm2 [HGm2 [Hr2 [vs2 [EG2 EGm2]]]]].
  destruct (Hsem1 Gm0 d0 vb ltac:(cbn [ms_g ms0 s0 gs_ng]; exact LGm0)
              HT0 HA0 Sd0 Hfl0 Hvb0 HKQ Hpre1 Gm2 HGm2) as [df [Hrun [Sdf [LGm2 [Htf [Haf [Hfl1 Hsy1]]]]]]].
  cbn [ms_g ms0 ms_cache ms_valid ms_flags s0 gs_ctx] in *.
  (* ---- the next tables ---- *)
  assert (LG2 : length G2 = gs_ng (ms_g ms1)) by (rewrite (run_defs_length _ _ _ HG2), length_map, LGd0, Hng1; reflexivity).
  assert (Hfl2 : flags_ok G2 (ms_flags ms1)) by exact (orel_flags Dov G2 Gm2 _ Hr2 Hfl1).
  assert (HG2pre : forall x v, nth_error Gd0 x = Some v -> nth_error G2 x = Some v) by (intros x v Hx; rewrite EG2; apply nth_error_app_l, Hx).
  assert (HGm2pre : forall x v, nth_error Gm0 x = Some v -> nth_error Gm2 x = Some v) by (intros x v Hx; rewrite EGm2; apply nth_error_app_l, Hx).
  assert (Hvb2 : nth_error G2 gvalid = Some (GB vb)) by exact (HG2pre _ _ (proj2 P5)).
  assert (Lsins : length sins = k) by exact (all_some_length' _ _ _ Hsins).
  assert (Lhs : length hs = k) by (unfold hs; rewrite !length_combine, length_seq, Lsins; lia).
  (* tick's next state *)
  set (s' := fst (apply_all df (next_rules p) [])).
  destruct (apply_all_spec df (next_rules p) []) as [Hall [_ [Hsrt _]]].
  assert (Ss' : StronglySorted flt s') by (apply Hsrt; constructor).
  assert (Hs'st : forall f, In f s' -> In (fst f) states).
  { intros f Hf. unfold s' in Hf. apply Hall in Hf as [[] | Hf]. apply in_flat_map in Hf as [r [Hr0 Hf]].
    rewrite (apply_rule_head _ _ _ Hf). rewrite Est. apply states_in. exact (next_head_state p r Hwf Hr0). }
  assert (Hnext_iff : forall dd h vs, In (h, vs) (fst (apply_all dd (next_rules p) [])) <->
            exists r, In r (rules_of (next_rules p) h) /\ In (h, vs) (rule_out dd r)).
  { intros dd h vs. destruct (apply_all_spec dd (next_rules p) []) as [Hall' _]. rewrite Hall'. split.
    - intros [[] | Hf]. apply in_flat_map in Hf as [r [Hr0 Hf]]. exists r.
      pose proof (apply_rule_head _ _ _ Hf) as Hhd. cbn in Hhd.
      split; [unfold rules_of; apply filter_In; split; [exact Hr0 | rewrite Hhd; apply String.eqb_refl] |].
      apply rule_out_iff. exact Hf.
    - intros [r [Hr0 Hf]]. right. apply in_flat_map. exists r.
      unfold rules_of in Hr0. apply filter_In in Hr0 as [Hr0 _]. split; [exact Hr0 |]. apply rule_out_iff. exact Hf. }
  assert (Hs'iff : forall h vs, In (h, vs) s' <-> exists r, In r (rules_of (next_rules p) h) /\ In (h, vs) (rule_out df r))
    by (intros; apply Hnext_iff).
  assert (Hlod : forall h, lookup od h = if mem h DS then Some (mk_ovl (n + nc + i_of h) (go0 + 2 * jd_of h) (S (go0 + 2 * jd_of h)) (ts_of h),
                                                             (gvp0 + 2 * jd_of h, S (gvp0 + 2 * jd_of h))) else None).
  { intros h. exact (lookup_map_mem (fun r => (mk_ovl (n + nc + i_of r) (go0 + 2 * jd_of r) (S (go0 + 2 * jd_of r)) (ts_of r),
                                               (gvp0 + 2 * jd_of r, S (gvp0 + 2 * jd_of r)))) DS h). }
  assert (Hnext : forall j h, nth_error states j = Some h -> exists e ts, nth_error tl j = Some e /\
            lookup tys h = Some ts /\ dentry (next_rules p) df Gf0 h ts (rel_args h s) e /\
            (In h DS <-> exists gp gm, snd e = Some (gp, gm))).
  { intros j h Hj. assert (Hjk : j < k) by (apply nth_error_Some_length' in Hj; exact Hj).
    destruct (all_some_nth (lookup ridx) states sins j h Hsins Hj) as [i [Hri Hsi]].
    apply (lookup_combine_seq R 0 h NdR i) in Hri as [i' [Hi' Ei]]. cbn in Ei. subst i'.
    assert (Hhs : nth_error hs j = Some (h, (gv0 + j, i))).
    { unfold hs. apply nth_error_combine'; [exact Hj |]. apply nth_error_combine'; [apply nth_error_seq'; exact Hjk | exact Hsi]. }
    destruct (Hcar j h Hj) as [cs [ts [Htc [Hts [Hcs Lcs]]]]].
    assert (HGc : nth_error Gm2 (gv0 + j) = Some (GA cs)) by (apply HGm2pre; rewrite (Hghv j Hjk); exact Htc).
    assert (Hts1 : tyof (gs_ctx (ms_g ms1)) h = Some ts) by (unfold tyof; rewrite Hty1; exact Hts).
    assert (Hst_h : grole_of D h = Some State).
    { apply nth_error_In in Hj. rewrite Est in Hj. apply states_in in Hj as [_ Hj]. exact Hj. }
    assert (Hdh : forall vs, In (h, vs) df <-> In vs (rel_args h s) \/ In vs (rel_args h (norm inputs))).
    { intros vs. rewrite (strata_keep_states fuel p d0 df h vs Hwf Hrun Hst_h).
      rewrite <- in_rel_args. unfold d0. rewrite rel_args_add. tauto. }
    assert (HGi : nth_error G2 i = Some (raw_rows (rel_args h (norm inputs)))) by (apply HG2pre, P1, Hrow, Hi').
    assert (Hoi : ovl_of Dov i = None) by (apply Hlow; apply nth_error_Some_length' in Hi'; unfold n; lia).
    assert (Hpre2 : vb = true -> exists dfp, synced G2 (ms_flags ms1) df dfp /\
               forall vs, In vs (rel_args h s) <-> exists r, In r (rules_of (next_rules p) h) /\ In (h, vs) (rule_out dfp r)).
    { intros Evb. destruct (Hval Evb) as [d0p [dfp [Sdp [Hrp [Hadp [Hcap [Hsyp Hnxp]]]]]]].
      exists dfp. split.
      - exact (orel_synced Dov G2 Gm2 _ _ _ Hr2 (Hsy1 Evb dfp d0p (HcaG dfp Hcap) (HarG dfp Hadp) Sdp Hrp (HsyG d0p Evb Hsyp) Hsep)).
      - intros vs. rewrite in_rel_args, Hnxp. apply Hnext_iff. }
    assert (Hodf : forall o cp cm, lookup od h = Some (o, (cp, cm)) ->
               ovl_of Dov (ov_b o) = Some o /\ (exists oc, ovl_of Dov (gv0 + j) = Some oc /\ ov_p oc = cp /\ ov_m oc = cm) /\
               (rel_args h (norm inputs) <> [] -> nth_error G2 (ov_p o) = Some (GA []) /\ nth_error G2 (ov_m o) = Some (GA []))).
    { intros o cp cm Ho. rewrite Hlod in Ho. destruct (mem h DS) eqn:Em; [| discriminate]. apply mem_in in Em.
      injection Ho as <- <- <-. cbn [ov_b ov_p ov_m].
      split; [exact (HD1 h Em) |]. split.
      - rewrite <- (Hjof j h Hj). eexists. split; [exact (HD2 h Em) |]. cbn [ov_p ov_m]. split; reflexivity.
      - intros Ne. destruct (Htk h Em) as [Bt [Pt [Mt [_ [HP [HM [_ [_ [_ Hem]]]]]]]]]. destruct (Hem Ne) as [-> ->].
        split; apply HG2pre; assumption. }
    assert (Hodn : lookup od h = None -> ovl_of Dov (gv0 + j) = None).
    { intros Ho. rewrite Hlod in Ho. destruct (mem h DS) eqn:Em; [discriminate |].
      apply (Hnview j h Hj). intros Hin. apply mem_in in Hin. congruence. }
    destruct (Hsem2 G2 Gm2 df vb Hr2 LG2 Htf Haf Sdf Hfl2 Hvb2 Gf0 HGf0 j h (gv0 + j) i ts cs (rel_args h s) (rel_args h (norm inputs))
                Hhs Hts1 HGc Hcs (rel_args_sorted h s Ss) Lcs HGi Hoi Hdh Hpre2 Hodf Hodn) as [e [He Hent]].
    exists e, ts. split; [exact He |]. split; [exact Hts |]. split; [exact Hent |].
    rewrite <- (mem_in h DS). rewrite <- (Hops j h (gv0 + j) i e Hhs He). rewrite Hlod.
    destruct (mem h DS); split; intros X; first [reflexivity | discriminate | exfalso; apply X; reflexivity]. }
  (* ---- tables of relations that are not delta states are read the same in both ---- *)
  assert (Hfr : tfresh (go0 + 2 * kd) C0 (gs_ctx (ms_g ms1)))
    by exact (kstrata_fresh fuel D PK (strata p) _ ms1 (go0 + 2 * kd) C0 Hs1 (le_n _) (tfresh_refl _ C0)).
  assert (Hnov_tab : forall x T, tabof (gs_ctx (ms_g ms1)) x = Some T -> ~ In x DS -> ovl_of Dov T = None).
  { intros x T Hx Hn. destruct (Hfr x T Hx) as [H0 | H0].
    - unfold tabof, C0 in H0. cbn [cc_tab] in H0. apply (lookup_combine_seq R (n + nc) x NdR T) in H0 as [q [Hq ->]].
      exact (Hntab q x Hq Hn).
    - apply Hhigh. unfold go0, gf0, gvalid, grow, gvk0, gvp0 in H0. lia. }
  assert (Hout_nd : forall r, In r outs0 -> ~ In r DS).
  { intros r Ho Hd. apply HDS in Hd. unfold outs0 in Ho. unfold states in Hd. apply filter_In in Ho as [_ Ho].
    apply filter_In in Hd as [_ Hd]. destruct (grole_of D r) as [[]|]; discriminate. }
  assert (Hhead_nd : forall h, In h H -> ~ In h DS).
  { intros h Hh Hd. destruct (wheads_in p h Hh) as [rs0 [Hrs0 [_ Hhr]]]. unfold heads in Hhr. apply in_map_iff in Hhr as [r [<- Hr]].
    apply (strata_head_not_state p r Hwf); [apply in_concat; exists rs0; auto |].
    apply HDS in Hd. rewrite Est in Hd. apply states_in in Hd as [_ Hd]. exact Hd. }
  destruct (run_defs_prefix ds2 G2 Gf0 HGf0) as [G3 HG3]. destruct (run_defs_prefix _ Gf0 Gf HGf) as [G4 HG4].
  assert (HGf0f : forall x v, nth_error Gf0 x = Some v -> nth_error Gf x = Some v) by (intros x v Hx; rewrite HG4; apply nth_error_app_l, Hx).
  assert (HG2f : forall x v, nth_error G2 x = Some v -> nth_error Gf x = Some v) by (intros x v Hx; apply HGf0f; rewrite HG3; apply nth_error_app_l, Hx).
  assert (HGinf : forall x v, nth_error Gin x = Some v -> nth_error Gf x = Some v) by (intros x v Hx; apply HG2f, HG2pre, P1, Hx).
  assert (LGf0 : length Gf0 = gs_ng s2) by (rewrite (run_defs_length _ _ _ HGf0), LG2, Hng2; reflexivity).
  assert (HGf' : run_defs Gf0 (knexts PD gvk0 (length Gf0)) = Some Gf) by (rewrite LGf0; exact HGf).
  assert (LPD : length PD = kk) by exact (all_some_length' _ _ _ HPD).
  assert (LGf : length Gf = gs_ng s2 + 11 * kk) by (rewrite (run_defs_length _ _ _ HGf), knexts_length, LPD, LGf0; reflexivity).
  assert (Gg : forall G0 rho x, geval G0 rho (XGlob x) = nth_error G0 x) by reflexivity.
  (* each page's kept list, and its source's rows gained and lost, before the kept lists' next tables *)
  assert (Hkpre : forall j ps ga gl, nth_error PD j = Some (ps, (ga, gl)) ->
     exists KB KP KM va vd, nth_error Gf0 (gvk0 + 3 * j) = Some (GA KB) /\ nth_error Gf0 (gvk0 + 3 * j + 1) = Some (GA KP) /\
       nth_error Gf0 (gvk0 + 3 * j + 2) = Some (GA KM) /\ oinv KB KP KM /\
       krep (ps_lv ps) (rel_args (ps_src ps) s) (oview KB KP KM) /\
       nth_error Gf0 ga = Some (raw_rows va) /\ nth_error Gf0 gl = Some (raw_rows vd) /\
       (forall vs, In vs va <-> In vs (rel_args (ps_src ps) s') /\ ~ In vs (rel_args (ps_src ps) s)) /\
       (forall vs, In vs vd <-> In vs (rel_args (ps_src ps) s) /\ ~ In vs (rel_args (ps_src ps) s')) /\
       covers (ps_ns ps) (ps_lv ps) = true /\
       Forall (fun vs => length vs = ps_ns ps) (rel_args (ps_src ps) s) /\
       Forall (fun vs => length vs = ps_ns ps) (rel_args (ps_src ps) s')).
  { intros j ps ga gl Hj.
    destruct (all_some_nth_inv _ PS PD j _ HPD Hj) as [ps0 [Hps0 Ef]].
    assert (Hs : In (ps_src ps0) states).
    { rewrite Est. apply (proj1 (GirDelta.mem_in _ _)). rewrite forallb_forall in Hsrcb. exact (Hsrcb ps0 (nth_error_In _ _ Hps0)). }
    destruct (In_nth_error _ _ Hs) as [jj Hjj].
    destruct (Hnext jj _ Hjj) as [[[[gN ga0] gl0] op] [ts [He [Hts [Hent _]]]]].
    rewrite (lookup_combine_nth states tl jj _ _ NdS Hjj He) in Ef. injection Ef as <- <- <-.
    destruct (Hkt j ps0 Hps0) as [KB [KP [KM [HB [HP [HM [Hinv Hk]]]]]]].
    destruct Hent as [ovs [So [Lo [Io [[va [Hva [_ Iva]]] [[vd [Hvd [_ Ivd]]] _]]]]]].
    destruct (pk_okb_page _ _ _ ps0 Hpk (nth_error_In _ _ Hps0)) as [_ [_ [_ [_ [_ [Q6 [_ [_ [_ [Q10 [Q11 _]]]]]]]]]]].
    rewrite (HDtys _ _ Q6) in Hts. injection Hts as Ets. subst ts.
    assert (Ljk : j < kk) by (apply nth_error_Some_length' in Hps0; exact Hps0).
    assert (G0 : forall x v, nth_error Gd0 x = Some v -> nth_error Gf0 x = Some v)
      by (intros x v Hx; rewrite HG3; apply nth_error_app_l, HG2pre, Hx).
    exists KB, KP, KM, va, vd.
    split; [apply G0; rewrite P8 by lia; exact HB |].
    split; [apply G0; rewrite <- PeanoNat.Nat.add_assoc, P8 by lia; rewrite <- HP; f_equal; lia |].
    split; [apply G0; rewrite <- PeanoNat.Nat.add_assoc, P8 by lia; rewrite <- HM; f_equal; lia |].
    split; [exact Hinv |]. split; [exact Hk |]. split; [exact Hva |]. split; [exact Hvd |].
    split; [intros vs; rewrite Iva, Io, <- Hs'iff, !in_rel_args; reflexivity |].
    split; [intros vs; rewrite Ivd, Io, <- Hs'iff, !in_rel_args; reflexivity |].
    split; [exact Q11 |]. rewrite Q10. split.
    - destruct (Hcar jj _ Hjj) as [cs [ts' [_ [Hts' [_ Lcs]]]]]. rewrite (HDtys _ _ Q6) in Hts'. injection Hts' as <-. exact Lcs.
    - apply Forall_forall. intros vs Hvs. apply (proj1 (Forall_forall _ _) Lo). apply Io. apply Hs'iff. apply in_rel_args. exact Hvs. }
  (* ---- the step's results ---- *)
  rewrite geval_tup in Hstep.
  set (sidx := combine states tl) in *.
  set (L6 := map (fun ir => match lookup sidx (fst ir) with
                            | Some (_, ga, gl, _) => gor (nonempty_in (snd ir))
                                                    (gor (XMatchL (XGlob ga) gfalse gtrue) (XMatchL (XGlob gl) gfalse gtrue))
                            | None => nonempty_in (snd ir)
                            end) ridx) in Hvf.
  change (flat_map (fun x : nat * nat * nat * option (nat * nat) => match snd x with Some (gp, gm) => [XGlob gp; XGlob gm] | None => [] end) tl)
    with (novs_of tl) in Hstep.
  match type of Hstep with context [gevals (Gf ++ [vf]) [] (?a ++ ?b ++ ?c ++ ?d)] =>
    set (L1 := a) in Hstep; set (L2 := b) in Hstep; set (L3 := c) in Hstep; set (L4 := d) in Hstep end.
  assert (EL4f : L4 = map (fun '(gN, _, _, _) => XGlob gN) tl ++ map XGlob hT ++ XGlob (gs_ng s2 + 11 * kk) :: novs_of tl ++
                      flat_map (fun j => [XGlob (gs_ng s2 + 11 * j + 7); XGlob (gs_ng s2 + 11 * j + 8);
                                          XGlob (gs_ng s2 + 11 * j + 9)]) (seq 0 kk)) by reflexivity.
  assert (EL1f : L1 = map (fun tt => dec_table (fst tt) (snd tt)) outt) by reflexivity.
  assert (EL2f : L2 = map (fun '(_, ga, _, _) => XGlob ga) tl ++ nils (S m + 2 * kd + 3 * kk)) by reflexivity.
  assert (EL3f : L3 = map (fun '(_, _, gl, _) => XGlob gl) tl ++ nils (S m + 2 * kd + 3 * kk)) by reflexivity.
  destruct (gevals (Gf ++ [vf]) [] (L1 ++ L2 ++ L3 ++ L4)) as [res|] eqn:Hev; [| discriminate].
  cbv beta iota zeta in Hstep.
  destruct (all_some (map unrows (firstn (length res - length t) res))) as [rows|] eqn:Hrows; [| discriminate].
  cbv beta iota zeta in Hstep. injection Hstep as Htabs' Ha Hdl Houts.
  set (no := length outs0) in *.
  assert (Lout : length outt = no) by exact (all_some_length' _ _ _ Hout).
  assert (Ltl' : length tl = k) by (rewrite Ltl; exact Lhs).
  assert (LhT : length hT = m) by exact (all_some_length' _ _ _ HhT).
  assert (Lnils : forall q, length (nils q) = q) by (intros q; unfold nils; rewrite length_map, length_seq; reflexivity).
  assert (Hnv3 : forall j h e, nth_error states j = Some h -> nth_error tl j = Some e ->
            (is_delta p h = true <-> exists gp gm, snd e = Some (gp, gm))).
  { intros j h e Hj He. destruct (Hnext j h Hj) as [e' [ts [He' [_ [_ Hiff]]]]]. rewrite He in He'. injection He' as <-.
    rewrite <- Hiff. unfold DS. rewrite filter_In. split; [intros X; split; [eapply nth_error_In; exact Hj | exact X] | intros [_ X]; exact X]. }
  destruct (novs_nth states (is_delta p) tl ltac:(rewrite Ltl'; reflexivity) NdS Hnv3) as [Lnov Hnov].
  change (filter (is_delta p) states) with DS in Lnov, Hnov.
  assert (EL1 : length L1 = no) by (rewrite EL1f; rewrite length_map; exact Lout).
  assert (EL2 : length L2 = nc) by (rewrite EL2f; unfold nc; rewrite length_app, length_map, Lnils, Ltl'; lia).
  assert (EL3 : length L3 = nc) by (rewrite EL3f; unfold nc; rewrite length_app, length_map, Lnils, Ltl'; lia).
  assert (EL4 : length L4 = nc).
  { rewrite EL4f. rewrite !length_app, !length_map. cbn [length]. rewrite !length_app, Lnov, length_flat_map3, length_seq, Ltl', LhT by (intros; reflexivity).
    unfold nc. fold kd. lia. }
  assert (Lres : length res = no + nc + nc + nc).
  { rewrite (gevals_length _ _ _ _ Hev). rewrite !length_app, EL1, EL2, EL3, EL4. lia. }
  assert (Lnr : length res - length t = no + nc + nc) by (rewrite Lres, Lt; lia).
  rewrite Lnr in Hrows, Htabs'.
  assert (Hcomp : forall x e, nth_error (L1 ++ L2 ++ L3 ++ L4) x = Some e ->
            exists v, nth_error res x = Some v /\ geval (Gf ++ [vf]) [] e = Some v).
  { intros x e Hx. destruct (gevals_nth (Gf ++ [vf]) [] _ res x e Hev Hx) as [v [Hv Gv]]. eauto. }
  assert (Hrowx : forall x v vr, x < no + nc + nc -> nth_error res x = Some v -> v = raw_rows vr -> nth_error rows x = Some vr).
  { intros x v vr Hx Hv ->. assert (Hf : nth_error (firstn (no + nc + nc) res) x = Some (raw_rows vr)).
    { rewrite nth_error_firstn. rewrite (proj2 (PeanoNat.Nat.ltb_lt x (no + nc + nc)) Hx). exact Hv. }
    destruct (all_some_nth unrows _ rows x _ Hrows Hf) as [y [Hy Ny]]. rewrite unrows_raw in Hy. injection Hy as <-. exact Ny. }
  assert (Htab' : forall x v, nth_error res (no + nc + nc + x) = Some v -> nth_error t' x = Some v).
  { intros x v Hx. rewrite <- Htabs', nth_error_skipn. exact Hx. }
  assert (Hat : forall z e, nth_error L4 z = Some e -> exists v, nth_error t' z = Some v /\ geval (Gf ++ [vf]) [] e = Some v).
  { intros z e Hz. destruct (Hcomp (no + nc + nc + z) e) as [v [Hv Gv]].
    { rewrite nth_error_app2 by lia. replace (no + nc + nc + z - length L1) with (nc + nc + z) by lia.
      rewrite nth_error_app2 by lia. replace (nc + nc + z - length L2) with (nc + z) by lia.
      rewrite nth_error_app2 by lia. replace (nc + z - length L3) with z by lia. exact Hz. }
    exists v. split; [exact (Htab' z v Hv) | exact Gv]. }
  (* the outputs *)
  assert (Fo : Forall2 (fun r vss => StronglySorted rlt vss /\ forall vs, In vs vss <-> In (r, vs) df)
                 outs0 (firstn no rows)).
  { apply Forall2_nth_iff; [rewrite length_firstn, (all_some_length' _ _ _ Hrows), length_firstn; lia |].
    intros i r vss Hri Hv. rewrite nth_error_firstn in Hv.
    destruct (Nat.ltb i no) eqn:Li; [| discriminate]. apply PeanoNat.Nat.ltb_lt in Li.
    destruct (all_some_nth _ outs0 outt i r Hout Hri) as [[T ts] [ETt Nt]].
    destruct (tabof (gs_ctx s2) r) as [T'|] eqn:ET; [| discriminate].
    destruct (lookup tys r) as [ts'|]; [| discriminate]. injection ETt as -> ->.
    rewrite Hctx2 in ET. destruct (Htf r T ET) as [gT [HgT [gs [-> Hgs]]]].
    assert (Hno : ovl_of Dov T = None) by exact (Hnov_tab r T ET (Hout_nd r (nth_error_In _ _ Hri))).
    rewrite <- (orel_same Dov G2 Gm2 T Hr2 Hno) in HgT.
    assert (HgTf : nth_error (Gf ++ [vf]) T = Some (GA gs)) by (apply nth_error_app_l, HG2f, HgT).
    destruct (Hcomp i (dec_table T ts)) as [v [Hv' Gv]].
    { rewrite nth_error_app1 by lia. rewrite EL1f. rewrite nth_error_map, Nt. reflexivity. }
    destruct (dec_table_ok (Gf ++ [vf]) T ts gs v HgTf Gv) as [vss' [-> Hvss]].
    rewrite (Hrowx i _ vss' ltac:(lia) Hv' eq_refl) in Hv. injection Hv as <-. rewrite Hgs in Hvss. injection Hvss as <-.
    split; [apply slice_sorted, Sdf |]. intros vs. apply in_slice. }
  (* the deltas, and the next tables *)
  assert (Hdelta : forall j h, nth_error states j = Some h -> exists gN ga gl op ts ovs, nth_error tl j = Some (gN, ga, gl, op) /\
            cols D h = Some ts /\ ovs = rel_args h s' /\ Forall (fun vs => length vs = length ts) ovs /\
            (exists va, nth_error Gf ga = Some (raw_rows va) /\ nth_error rows (no + j) = Some va /\ StronglySorted rlt va /\
               forall vs, In vs va <-> In (h, vs) s' /\ ~ In (h, vs) s) /\
            (exists vd, nth_error Gf gl = Some (raw_rows vd) /\ nth_error rows (no + nc + j) = Some vd /\ StronglySorted rlt vd /\
               forall vs, In vs vd <-> In (h, vs) s /\ ~ In (h, vs) s') /\
            (In h DS <-> exists gp gm, op = Some (gp, gm)) /\
            match op with
            | None => exists ol, nth_error Gf gN = Some (GA ol) /\ all_some (map row_args ol) = Some ovs
            | Some (gp, gm) => exists B P M, nth_error Gf gN = Some (GA B) /\ nth_error Gf gp = Some (GA P) /\
                nth_error Gf gm = Some (GA M) /\ oinv B P M /\ all_some (map row_args (oview B P M)) = Some ovs
            end).
  { intros j h Hj. assert (Hjk : j < k) by (apply nth_error_Some_length' in Hj; exact Hj).
    destruct (Hnext j h Hj) as [[[[gN ga] gl] op] [ts [He [Hts [Hent Hiff]]]]].
    apply (dentry_mono _ _ _ _ _ _ _ _ HGf0f) in Hent. destruct Hent as [ovs [So [Lo [Io [[va [Hva [Sva Iva]]] [[vd [Hvd [Svd Ivd]]] Hop]]]]]].
    assert (Iovs : forall vs, In vs ovs <-> In (h, vs) s') by (intros vs; rewrite Io, Hs'iff; reflexivity).
    exists gN, ga, gl, op, ts, ovs. split; [exact He |]. split; [exact (HtysD h ts Hts) |].
    split; [apply rlt_unique; [exact So | apply rel_args_sorted, Ss' |]; intros vs; rewrite in_rel_args; apply Iovs |].
    split; [exact Lo |]. split.
    - exists va. split; [exact Hva |].
      destruct (Hcomp (no + j) (XGlob ga)) as [v [Hv Gv]].
      { rewrite nth_error_app2 by lia. replace (no + j - length L1) with j by lia.
        rewrite nth_error_app1 by lia. rewrite EL2f. rewrite nth_error_app1 by (rewrite length_map; lia).
        rewrite nth_error_map, He. reflexivity. }
      cbn [geval] in Gv. rewrite (nth_error_app_l _ _ _ _ Hva) in Gv. injection Gv as <-.
      split; [exact (Hrowx (no + j) _ va ltac:(lia) Hv eq_refl) |]. split; [exact Sva |].
      intros vs. rewrite Iva, Iovs, in_rel_args. reflexivity.
    - split.
      + exists vd. split; [exact Hvd |].
        destruct (Hcomp (no + nc + j) (XGlob gl)) as [v [Hv Gv]].
        { rewrite nth_error_app2 by lia. replace (no + nc + j - length L1) with (nc + j) by lia.
          rewrite nth_error_app2 by lia. replace (nc + j - length L2) with j by lia.
          rewrite nth_error_app1 by lia. rewrite EL3f. rewrite nth_error_app1 by (rewrite length_map; lia).
          rewrite nth_error_map, He. reflexivity. }
        cbn [geval] in Gv. rewrite (nth_error_app_l _ _ _ _ Hvd) in Gv. injection Gv as <-.
        split; [exact (Hrowx (no + nc + j) _ vd ltac:(lia) Hv eq_refl) |]. split; [exact Svd |].
        intros vs. rewrite Ivd, Iovs, in_rel_args. reflexivity.
      + split; [exact Hiff | exact Hop]. }
  (* the cache tables, the flags row and the overlays add and remove nothing *)
  assert (Hpseudo : forall j, k <= j -> j < nc -> nth_error rows (no + j) = Some [] /\ nth_error rows (no + nc + j) = Some []).
  { intros j Hkj Hjn. split.
    - destruct (Hcomp (no + j) XNil) as [v [Hv Gv]].
      { rewrite nth_error_app2 by lia. replace (no + j - length L1) with j by lia.
        rewrite nth_error_app1 by lia. rewrite EL2f. rewrite nth_error_app2 by (rewrite length_map; lia).
        rewrite length_map, Ltl'. unfold nils. rewrite nth_error_map, nth_error_seq' by (unfold nc in Hjn; lia). reflexivity. }
      cbn [geval] in Gv. injection Gv as <-. exact (Hrowx (no + j) _ [] ltac:(lia) Hv eq_refl).
    - destruct (Hcomp (no + nc + j) XNil) as [v [Hv Gv]].
      { rewrite nth_error_app2 by lia. replace (no + nc + j - length L1) with (nc + j) by lia.
        rewrite nth_error_app2 by lia. replace (nc + j - length L2) with j by lia.
        rewrite nth_error_app1 by lia. rewrite EL3f. rewrite nth_error_app2 by (rewrite length_map; lia).
        rewrite length_map, Ltl'. unfold nils. rewrite nth_error_map, nth_error_seq' by (unfold nc in Hjn; lia). reflexivity. }
      cbn [geval] in Gv. injection Gv as <-. exact (Hrowx (no + nc + j) _ [] ltac:(lia) Hv eq_refl). }
  (* the facts *)
  assert (Lrows : length rows = no + nc + nc) by (rewrite (all_some_length' _ _ _ Hrows), length_firstn; lia).
  assert (HKs : forall j x, nth_error K j = Some x -> j < k -> nth_error states j = Some x).
  { intros j x Hj Hjk. unfold K in Hj. rewrite nth_error_app1 in Hj by lia. exact Hj. }
  assert (HKw : forall j x, nth_error K j = Some x -> k <= j -> ~ In x states).
  { intros j x Hj Hkj Hx. destruct (In_nth_error states x Hx) as [j' Hj'].
    assert (Hj'k : j' < k) by (apply nth_error_Some_length' in Hj'; exact Hj').
    assert (HKj' : nth_error K j' = Some x) by (unfold K; rewrite nth_error_app1 by lia; exact Hj').
    assert (Ejj : j = j').
    { apply (proj1 (NoDup_nth_error K) NdK j j'); [apply nth_error_Some_length' in Hj; exact Hj | congruence]. }
    lia. }
  assert (Fa : Forall2 (fun h vss => StronglySorted rlt vss /\ forall vs, In vs vss <-> In (h, vs) s' /\ ~ In (h, vs) s)
                 K (firstn nc (skipn no rows))).
  { apply Forall2_nth_iff; [rewrite length_firstn, length_skipn, Lrows, LK; lia |].
    intros j h vss Hj Hv. rewrite nth_error_firstn in Hv. destruct (Nat.ltb j nc) eqn:Lj; [| discriminate].
    apply PeanoNat.Nat.ltb_lt in Lj. rewrite nth_error_skipn in Hv.
    destruct (PeanoNat.Nat.lt_ge_cases j k) as [Hjk | Hkj].
    - destruct (Hdelta j h (HKs j h Hj Hjk)) as [gN [ga [gl [op [ts [ovs [_ [_ [_ [_ [[va [_ [Hva [Sva Iva]]]] _]]]]]]]]]]].
      rewrite Hva in Hv. injection Hv as <-. auto.
    - rewrite (proj1 (Hpseudo j Hkj Lj)) in Hv. injection Hv as <-. split; [constructor |].
      intros vs. split; [intros [] |]. intros [Hs' _]. exfalso. exact (HKw j h Hj Hkj (Hs'st _ Hs')). }
  assert (Fd : Forall2 (fun h vss => StronglySorted rlt vss /\ forall vs, In vs vss <-> In (h, vs) s /\ ~ In (h, vs) s')
                 K (skipn (no + nc) rows)).
  { apply Forall2_nth_iff; [rewrite length_skipn, Lrows, LK; lia |].
    intros j h vss Hj Hv. rewrite nth_error_skipn in Hv.
    assert (Lj : j < nc) by (rewrite <- LK; apply nth_error_Some_length' in Hj; exact Hj).
    destruct (PeanoNat.Nat.lt_ge_cases j k) as [Hjk | Hkj].
    - destruct (Hdelta j h (HKs j h Hj Hjk)) as [gN [ga [gl [op [ts [ovs [_ [_ [_ [_ [_ [[vd [_ [Hvd [Svd Ivd]]]] _]]]]]]]]]]]].
      rewrite Hvd in Hv. injection Hv as <-. auto.
    - rewrite (proj2 (Hpseudo j Hkj Lj)) in Hv. injection Hv as <-. split; [constructor |].
      intros vs. split; [intros [] |]. intros [Hs _]. exfalso. apply (HKw j h Hj Hkj). rewrite Est. exact (Hsr _ Hs). }
  destruct (facts_of_spec _ outs0 _ (filter_sorted_sub _ R SR) Fo) as [So' Io'].
  destruct (facts_of_spec _ K _ SK Fa) as [Sa' Ia'].
  destruct (facts_of_spec _ K _ SK Fd) as [Sd' Id'].
  assert (Hsr' : forall f, In f s -> In (fst f) states) by (intros f Hf; rewrite Est; exact (Hsr f Hf)).
  assert (HKst : forall x, In x states -> In x K) by (intros x Hx; unfold K; apply in_or_app; left; exact Hx).
  exists s'. split; [| split; [| split]].
  - assert (Eo : outputs D df = outs).
    { rewrite <- Houts, outputs_eq. apply fsorted_unique; [apply sorted_filter, Sdf | exact So' |].
      intros [x vs]. rewrite filter_In, Io'. cbn [fst snd]. unfold outs0. rewrite filter_In.
      rewrite has_role_out. unfold R. rewrite rsort_in. fold D.
      destruct (grole_of D x) as [[]|]; split; intros H0; intuition congruence. }
    rewrite tick_eq. fold d0. fold D. rewrite Hrun. cbv zeta. rewrite Eo. reflexivity.
  - (* what the next carried values stand for *)
    assert (Lt' : length t' = nc) by (rewrite <- Htabs', length_skipn, Lres; lia).
    assert (Ht'N : forall j h, nth_error states j = Some h -> forall gN ga gl op, nth_error tl j = Some (gN, ga, gl, op) ->
              forall v, nth_error Gf gN = Some v -> nth_error t' j = Some v).
    { intros j h Hj gN ga gl op He v Hv. assert (Hjk : j < k) by (apply nth_error_Some_length' in Hj; exact Hj).
      destruct (Hat j (XGlob gN)) as [v' [Hv' Gv']].
      { rewrite EL4f. rewrite nth_error_app1 by (rewrite length_map; lia). rewrite nth_error_map, He. reflexivity. }
      cbn [geval] in Gv'. rewrite (nth_error_app_l _ _ _ _ Hv) in Gv'. injection Gv' as <-. exact Hv'. }
    assert (Ht'O : forall y gp, nth_error (novs_of tl) y = Some (XGlob gp) -> forall v, nth_error Gf gp = Some v ->
              nth_error t' (k + m + 1 + y) = Some v).
    { intros y gp Hy v Hv. destruct (Hat (k + m + 1 + y) (XGlob gp)) as [v' [Hv' Gv']].
      { rewrite EL4f. rewrite nth_error_app2 by (rewrite length_map; lia). rewrite length_map, Ltl'.
        rewrite nth_error_app2 by (rewrite length_map; lia). rewrite length_map, LhT.
        replace (k + m + 1 + y - k - m) with (S y) by lia. cbn [nth_error].
        rewrite nth_error_app1 by (apply nth_error_Some_length' in Hy; exact Hy). exact Hy. }
      cbn [geval] in Gv'. rewrite (nth_error_app_l _ _ _ _ Hv) in Gv'. injection Gv' as <-. exact Hv'. }
    assert (Hdt' : forall r, In r DS -> exists j B P M, nth_error (states_of p) j = Some r /\ nth_error t' j = Some (GA B) /\
              nth_error t' (k + m + 1 + 2 * jd_of r) = Some (GA P) /\ nth_error t' (S (k + m + 1 + 2 * jd_of r)) = Some (GA M) /\
              oinv B P M /\ all_some (map row_args (oview B P M)) = Some (rel_args r s')).
    { intros r Hr. destruct (Hjof_lt r (HDS r Hr)) as [Hj _].
      destruct (Hdelta _ r Hj) as [gN [ga [gl [op [ts [ovs [He [_ [Eovs [_ [_ [_ [Hiff Hop]]]]]]]]]]]]].
      destruct (proj1 Hiff Hr) as [gp [gm ->]].
      destruct Hop as [B [P [M [HB [HP [HM [Hinv Hrw]]]]]]].
      destruct (Hnov (j_of r) r _ gp gm Hj He eq_refl) as [N1 N2].
      exists (j_of r), B, P, M. split; [rewrite <- Est; exact Hj |].
      split; [exact (Ht'N _ r Hj _ _ _ _ He _ HB) |].
      split; [exact (Ht'O _ gp N1 _ HP) |].
      split; [rewrite <- (PeanoNat.Nat.add_succ_r (k + m + 1)); exact (Ht'O _ gm N2 _ HM) |].
      split; [exact Hinv | rewrite <- Eovs; exact Hrw]. }
    assert (Hmv' : forall j h, nth_error states j = Some h -> exists gs ts, nth_error (mview p t') j = Some (GA gs) /\
              cols D h = Some ts /\ all_some (map row_args gs) = Some (rel_args h s') /\ Forall (fun vs => length vs = length ts) (rel_args h s')).
    { intros j h Hj. assert (Hjk : j < k) by (apply nth_error_Some_length' in Hj; exact Hj).
      destruct (Hdelta j h Hj) as [gN [ga [gl [op [ts [ovs [He [Hts [Eovs [Lo [_ [_ [Hiff Hop]]]]]]]]]]]]].
      destruct op as [[gp gm]|].
      - assert (Hh : In h DS) by (apply Hiff; eauto).
        destruct (Hdt' h Hh) as [j' [B' [P' [M' [Hj' [HB' [HP' [HM' [Hinv' Hrw']]]]]]]]].
        assert (Ejj : j' = j) by (rewrite <- Est in Hj'; rewrite <- (Hjof j' h Hj'); exact (Hjof j h Hj)).
        subst j'.
        exists (oview B' P' M'), ts. split.
        + apply (mview_delta p t' j h B' P' M'); [rewrite <- Est; exact Hj | exact Hh | exact HB' | exact HP' | exact HM'].
        + split; [exact Hts |]. split; [exact Hrw' |]. rewrite <- Eovs. exact Lo.
      - destruct Hop as [ol [Hol Hrw]].
        assert (Hh : ~ In h DS) by (intros X; apply Hiff in X as [gp [gm X]]; discriminate).
        exists ol, ts. split.
        + apply (mview_plain p t' j (GA ol) ltac:(change (length (states_of p)) with k; change (length (wheads p)) with m; lia)
                   (Ht'N j h Hj _ _ _ _ He _ Hol)).
          intros r Hr. rewrite <- Est in Hr. rewrite Hj in Hr. injection Hr as <-. exact Hh.
        + split; [exact Hts |]. rewrite <- Eovs. split; [exact Hrw | exact Lo]. }
    assert (Hmvr : forall j, k <= j < k + m + 1 -> nth_error (mview p t') j = nth_error t' j).
    { intros j Hj. destruct (nth_error t' j) as [x|] eqn:Ex; [| apply nth_error_None in Ex; unfold nc in Lt'; lia].
      apply (mview_plain p t' j x ltac:(change (length (states_of p)) with k; change (length (wheads p)) with m; lia) Ex).
      intros r Hr. exfalso. apply nth_error_Some_length' in Hr. change (length (states_of p)) with k in Hr. lia. }
    assert (Hcw' : crepw fuel p (mview p t') s').
    { split; [rewrite mview_len; reflexivity |]. split.
    { split; [rewrite length_firstn, mview_len; change (length (states_of p)) with k; lia |].
      split; [exact Ss' |]. split; [intros f Hf; rewrite <- Est; exact (Hs'st f Hf) |].
      intros j h Hj. rewrite <- Est in Hj. destruct (Hmv' j h Hj) as [gs [ts [Hm [Hts [Hrw Hl]]]]].
      exists gs, ts. split; [| auto].
      rewrite nth_error_firstn. assert (Hjk : j < k) by (apply nth_error_Some_length' in Hj; exact Hj).
      change (length (states_of p)) with k. rewrite (proj2 (PeanoNat.Nat.ltb_lt j k) Hjk). exact Hm. }
    (* the flags it leaves *)
    assert (Hne_ev : forall q x, nth_error R q = Some x -> geval Gf [] (nonempty_in q) = Some (GB (ne q))).
    { intros q x Hq. unfold nonempty_in. rewrite geval_matchl. cbn [geval]. rewrite (HGinf q _ (Hrow x q Hq)).
      unfold ne. rewrite Hq. destruct (rel_args x (norm inputs)); reflexivity. }
    assert (Hmt : forall g rs0, nth_error Gf g = Some (raw_rows rs0) ->
              geval Gf [] (XMatchL (XGlob g) gfalse gtrue) = Some (GB (match rs0 with [] => false | _ => true end))).
    { intros g0 rs0 Hg0. rewrite geval_matchl. cbn [geval]. rewrite Hg0. destruct rs0; reflexivity. }
    assert (Hoflag : forall q x, nth_error R q = Some x -> exists b,
              geval Gf [] (match lookup sidx x with
                           | Some (_, ga, gl, _) => gor (nonempty_in q)
                                                   (gor (XMatchL (XGlob ga) gfalse gtrue) (XMatchL (XGlob gl) gfalse gtrue))
                           | None => nonempty_in q
                           end) = Some (GB b) /\ (b = false -> same_on (fun y => y = x) d0 s')).
    { intros q x Hq.
      destruct (in_dec string_dec x states) as [Hxs | Hxs].
      - destruct (In_nth_error states x Hxs) as [j Hj].
        destruct (Hdelta j x Hj) as [gN [ga [gl [op [ts [ovs [He [_ [_ [_ [[va [Hva [_ [_ Iva]]]] [[vd [Hvd [_ [_ Ivd]]]] _]]]]]]]]]]]].
        assert (Hlk : lookup sidx x = Some (gN, ga, gl, op)) by exact (lookup_combine_nth states tl j x _ NdS Hj He).
        rewrite Hlk, !geval_gor, (Hne_ev q x Hq), (Hmt ga va Hva), (Hmt gl vd Hvd).
        destruct (ne q) eqn:Ene; [exists true; split; [reflexivity | discriminate] |].
        destruct va as [|va0 va']; [| exists true; split; [reflexivity | discriminate]].
        destruct vd as [|vd0 vd']; [| exists true; split; [reflexivity | discriminate]].
        exists false. split; [reflexivity |]. intros _ y vs ->. rewrite Hd0.
        pose proof (Hin0 q x Hq Ene vs) as Hni.
        destruct (in_dec fact_eq_dec (x, vs) s) as [Hs | Hs]; destruct (in_dec fact_eq_dec (x, vs) s') as [Hs' | Hs'].
        + tauto.
        + exfalso. apply (proj2 (Ivd vs)). auto.
        + exfalso. apply (proj2 (Iva vs)). auto.
        + tauto.
      - assert (Hlk : lookup sidx x = None) by exact (lookup_combine_none states tl x Hxs).
        rewrite Hlk, (Hne_ev q x Hq). exists (ne q). split; [reflexivity |].
        intros Ene y vs ->. rewrite Hd0. pose proof (Hin0 q x Hq Ene vs) as Hni. split.
        + intros [Hs | Hs]; [exfalso; apply Hxs, (Hsr' _ Hs) | contradiction].
        + intros Hs'. exfalso. apply Hxs, (Hs'st _ Hs'). }
    destruct (gevals_bools Gf [] L6 (fun q b => forall x, nth_error R q = Some x -> b = false -> same_on (fun y => y = x) d0 s'))
      as [obs [Eobs [Lobs Pobs]]].
    { intros q e Hqe. unfold L6 in Hqe. rewrite nth_error_map in Hqe.
      destruct (@nth_error (string * nat) ridx q) as [[x q']|] eqn:Hrq; cbn [option_map] in Hqe; [| discriminate Hqe].
      injection Hqe as <-.
      unfold ridx in Hrq. apply nth_error_combine_inv in Hrq as [Hxq Hq'].
      assert (Hqn : q < n) by (apply nth_error_Some_length' in Hxq; exact Hxq).
      rewrite nth_error_seq' in Hq' by exact Hqn.
      assert (Eq' : q' = q) by (injection Hq' as Hq'; lia). subst q'. cbn [fst snd].
      destruct (Hoflag q x Hxq) as [b [Eb Pb]]. exists b. split; [exact Eb |].
      intros x' Hx'. pose proof (eq_trans (eq_sym Hx') Hxq) as Ex. injection Ex as ->. exact Pb. }
    destruct (Hat (k + m) (XGlob (gs_ng s2 + 11 * kk))) as [v [Hv Gv]].
    { rewrite EL4f. rewrite nth_error_app2 by (rewrite length_map; lia). rewrite length_map, Ltl'.
      rewrite nth_error_app2 by (rewrite length_map; lia). rewrite length_map, LhT.
      replace (k + m - k - m) with 0 by lia. reflexivity. }
    rewrite (one_row_ok Gf (L6 ++ [gtrue]) (map GB obs ++ [GB true])) in Hvf
      by (rewrite GirProof.gevals_app, Eobs; reflexivity).
    injection Hvf as <-.
    cbn [geval] in Gv. rewrite <- LGf, nth_error_app2, PeanoNat.Nat.sub_diag in Gv by lia. cbn in Gv.
    injection Gv as <-.
    exists obs, true. split; [rewrite <- (Hmvr (k + m) ltac:(lia)) in Hv; exact Hv |].
    split; [rewrite Lobs; unfold L6, ridx; rewrite length_map, length_combine, length_seq; apply PeanoNat.Nat.min_id |].
    intros _. exists d0, df. split; [exact Sd0 |]. split; [exact Hrun |].
    split.
    { intros r ts f Hts Hf. apply (Haf r ts f); [unfold tyof; rewrite Hty1; cbn [cc_ty C0]; exact (HDtys r ts Hts) | exact Hf]. }
    split.
    { intros i h Hi. destruct (all_some_nth _ H hT i h HhT Hi) as [T [ET NT]].
      rewrite Hctx2 in ET. destruct (Htf h T ET) as [g [Hg Hrep]].
      assert (Hno : ovl_of Dov T = None) by exact (Hnov_tab h T ET (Hhead_nd h (nth_error_In _ _ Hi))).
      rewrite <- (orel_same Dov G2 Gm2 T Hr2 Hno) in Hg.
      assert (Hi' : i < m) by (apply nth_error_Some_length' in Hi; exact Hi).
      destruct (Hat (k + i) (XGlob T)) as [v' [Hv' Gv']].
      { rewrite EL4f. rewrite nth_error_app2 by (rewrite length_map; lia). rewrite length_map, Ltl'.
        replace (k + i - k) with i by lia. rewrite nth_error_app1 by (rewrite length_map; lia).
        rewrite nth_error_map, NT. reflexivity. }
      cbn [geval] in Gv'. rewrite (nth_error_app_l _ _ _ _ (HG2f _ _ Hg)) in Gv'. injection Gv' as <-.
      exists g. split; [rewrite <- (Hmvr (k + i) ltac:(lia)) in Hv'; exact Hv' | exact Hrep]. }
    split.
    { intros q x Hq Hff. exact (Pobs q false Hff x Hq eq_refl). }
    intros f. reflexivity. }
    split; [exact Lt' |]. split.
    { apply crepd_firstn;
        [change (length (states_of p)) with k; change (length (wheads p)) with m; change (delta_states p) with DS; fold kd; lia | | exact Hcw'].
      intros r Hr. destruct (Hdt' r Hr) as [j [B [P [M [Hj [HB [HP [HM [Hinv _]]]]]]]]].
      exists j, B, P, M. exact (conj Hj (conj HB (conj HP (conj HM Hinv)))). }
    (* the kept lists *)
    assert (Ht'K : forall y gx, nth_error (flat_map (fun j0 => [XGlob (gs_ng s2 + 11 * j0 + 7); XGlob (gs_ng s2 + 11 * j0 + 8);
                                                              XGlob (gs_ng s2 + 11 * j0 + 9)]) (seq 0 kk)) y = Some (XGlob gx) ->
              forall v, nth_error Gf gx = Some v -> nth_error t' (k + m + 1 + 2 * kd + y) = Some v).
    { intros y gx Hy v Hv. destruct (Hat (k + m + 1 + 2 * kd + y) (XGlob gx)) as [v' [Hv' Gv']].
      { rewrite EL4f. rewrite nth_error_app2 by (rewrite length_map; lia). rewrite length_map, Ltl'.
        rewrite nth_error_app2 by (rewrite length_map; lia). rewrite length_map, LhT.
        replace (k + m + 1 + 2 * kd + y - k - m) with (S (2 * kd + y)) by lia. cbn [nth_error].
        rewrite nth_error_app2 by (rewrite Lnov; fold kd; lia). rewrite Lnov. fold kd.
        replace (2 * kd + y - 2 * kd) with y by lia. exact Hy. }
      cbn [geval] in Gv'. rewrite (nth_error_app_l _ _ _ _ Hv) in Gv'. injection Gv' as <-. exact Hv'. }
    change (length (states_of p)) with k. change (length (wheads p)) with m. change (delta_states p) with DS. fold kd.
    intros j ps Hj.
    assert (Ljk : j < kk) by (apply nth_error_Some_length' in Hj; exact Hj).
    destruct (all_some_nth _ PS PD j ps HPD Hj) as [y [Ef Hy]].
    destruct (lookup sidx (ps_src ps)) as [[[[gN0 ga] gl] op0]|]; [| discriminate]. injection Ef as <-.
    destruct (knexts_ok s s' PD Gf0 gvk0 Gf Hkpre HGf' j ps ga gl Hy) as [KB' [KP' [KM' [N7 [N8 [N9 [Hinv' Hk']]]]]]].
    rewrite LGf0 in N7, N8, N9.
    destruct (nth_flat_map3 (fun j0 => [XGlob (gs_ng s2 + 11 * j0 + 7); XGlob (gs_ng s2 + 11 * j0 + 8);
                                        XGlob (gs_ng s2 + 11 * j0 + 9)])
                (seq 0 kk) j j (fun _ => eq_refl) (nth_error_seq' 0 kk j Ljk)) as [F0' [F1' F2']].
    cbn [nth_error] in F0', F1', F2'.
    exists KB', KP', KM'.
    split; [exact (Ht'K _ _ F0' _ N7) |].
    split; [replace (k + m + 1 + 2 * kd + 3 * j + 1) with (k + m + 1 + 2 * kd + (3 * j + 1)) by lia; exact (Ht'K _ _ F1' _ N8) |].
    split; [replace (k + m + 1 + 2 * kd + 3 * j + 2) with (k + m + 1 + 2 * kd + (3 * j + 2)) by lia; exact (Ht'K _ _ F2' _ N9) |].
    exact (conj Hinv' Hk').
  - rewrite <- Ha. apply fsorted_unique; [exact Sa' | apply fresh_sorted, Ss' |].
    intros f. rewrite (fresh_iff s' s f Ss' Ss). etransitivity; [exact (Ia' f) |]. destruct f as [x vs]. cbn [fst snd]. split.
    + intros [_ H0]. exact H0.
    + intros [H1 H2]. split; [exact (HKst _ (Hs'st _ H1)) | auto].
  - rewrite <- Hdl. apply fsorted_unique; [exact Sd' | apply fresh_sorted, Ss |].
    intros f. rewrite (fresh_iff s s' f Ss Ss'). etransitivity; [exact (Id' f) |]. destruct f as [x vs]. cbn [fst snd]. split.
    + intros [_ H0]. exact H0.
    + intros [H1 H2]. split; [exact (HKst _ (Hsr' _ H1)) | auto].
Qed.

(** ** On the program with equality indexes, and on the reordered program
    ([gendkx], [gendko], as [GirDelta.gendx] and [GirDeltaOrder.gendo]) *)

Lemma gendk_fuel_pos : forall fuel p g, gendk fuel p = Some g -> 0 < fuel.
Proof.
  intros fuel p g H. unfold gendk, gendk_with in H.
  destruct (wf_prog p && rstrict (rsort (map rname (decls p))) && Nat.ltb 0 fuel && strata_sep (strata p) []) eqn:E;
    [| discriminate].
  apply andb_true_iff in E as [E _]. apply andb_true_iff in E as [_ E]. apply PeanoNat.Nat.ltb_lt. exact E.
Qed.

Theorem gendkx_load_spec : forall fuel p g s t,
  gendkx fuel p = Some g -> StronglySorted flt s -> (forall f, In f s -> In (fst f) (states_of p)) ->
  genc_load g s = Some t -> crepdk fuel (ix_prog p) t s.
Proof.
  intros fuel p g s t Hg Ss Hsr Hl. unfold gendkx in Hg. destruct (ix_hyg p) eqn:Hh; [| discriminate].
  apply (gendk_load_spec fuel (ix_prog p) g s t Hg Ss); [| exact Hl].
  intros f Hf. apply (proj2 (states_ix false p (fst f) Hh)). exact (Hsr f Hf).
Qed.

(** A tick of [gendkx]'s code on the inputs without index facts: the
    program's tick on the inputs. *)
Theorem gendkx_tick_spec : forall fuel p g t s inputs t' adds dels outs,
  gendkx fuel p = Some g -> crepdk fuel (ix_prog p) t s ->
  genc_tick g t (ix_strip inputs) = Some (t', adds, dels, outs) ->
  exists s', tick fuel p s inputs = Some (s', outs) /\ crepdk fuel (ix_prog p) t' s' /\ adds = fresh s' s /\ dels = fresh s s'.
Proof.
  intros fuel p g t s inputs t' adds dels outs Hg Hc Hr. unfold gendkx in Hg. destruct (ix_hyg p) eqn:Hh; [| discriminate].
  destruct (gendk_tick_spec fuel (ix_prog p) g t s (ix_strip inputs) t' adds dels outs Hg Hc Hr) as [s' [Ht Rest]].
  exists s'. split; [| exact Rest].
  rewrite <- (tick_ix_prog fuel p s inputs (gendk_fuel_pos _ _ _ Hg) Hh (crepdk_sorted _ _ _ _ Hc)); [exact Ht |].
  intros f Hf. destruct Hc as [_ [[_ [_ [_ [[_ [_ [Hsr _]]] _]]]] _]]. exact (states_ix_name false p (fst f) Hh (Hsr f Hf)).
Qed.

(** What [gendko]'s carried tables stand for: [crepdk] on [gendo]'s program. *)
Theorem gendko_load_spec : forall fuel p g s t,
  gendko fuel p = Some g -> StronglySorted flt s -> (forall f, In f s -> In (fst f) (states_of p)) ->
  genc_load g s = Some t -> crepdk fuel (gendo_prog p) t s.
Proof. intros fuel p g s t Hg Ss Hsr Hl. exact (gendkx_load_spec fuel (iord_prog p) g s t Hg Ss Hsr Hl). Qed.

Theorem gendko_tick_spec : forall fuel p g t s inputs t' adds dels outs,
  gendko fuel p = Some g -> crepdk fuel (gendo_prog p) t s ->
  genc_tick g t (ix_strip inputs) = Some (t', adds, dels, outs) ->
  exists s', tick fuel p s inputs = Some (s', outs) /\ crepdk fuel (gendo_prog p) t' s' /\ adds = fresh s' s /\ dels = fresh s s'.
Proof.
  intros fuel p g t s inputs t' adds dels outs Hg Hc Hr.
  destruct (gendkx_tick_spec fuel (iord_prog p) g t s inputs t' adds dels outs Hg Hc Hr) as [s' [Ht Rest]].
  exists s'. split; [| exact Rest]. rewrite <- (tick_iord_prog fuel p s inputs (crepdk_sorted _ _ _ _ Hc)). exact Ht.
Qed.

Print Assumptions gendk_load_spec.
Print Assumptions gendk_tick_spec.
Print Assumptions gendko_load_spec.
Print Assumptions gendko_tick_spec.
