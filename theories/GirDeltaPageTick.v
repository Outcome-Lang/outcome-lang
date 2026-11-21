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
  intros fuel p g Hg. unfold gendk in Hg.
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
