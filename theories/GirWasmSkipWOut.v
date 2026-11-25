(** * genw's outputs have list types (#257 item c, H1)

    [GirWasmSkipWProv.defs_prov_w] asks that the step's outputs have types
    where [fsR] is [fsY] ([WasmLibRFoot.transparent]). [rows_epi]'s
    [out_ok] lets an output be below [YL (YRaw tys)] (transparent:
    [out_ok_listy]) or exactly [YV (YRaw tys)] (not transparent when the
    columns are flat), so genw's outputs are shown to be lists by their
    code: an output is [dec_table] (an [XRange] collecting a list:
    [range_cons_type]), [XNil], or the global of a projection of a
    state's stratum tuple whose else branch has [XNil] there
    ([nil_slot]: joining with [YL YBot] gives a list, [nil_slot_type]).
    Headline: [step_out_transparent_w]. *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From OC Require Import Types Order Expr Rules Plan Incr Gir GirGen GirProof GirCarried GirSkip GirSkipW GirIndex
  WasmSub WasmCodec GirWasm GirWasmProof GirWasmSim GirWasmSimAll GirWasmWrites GirWasmTick GirWasmCarried
  GirWasmCarriedTail GirWasmCarriedStep GirWasmCarriedSuffixTab GirWasmCarriedKeepRun
  GirWasmCarriedStepObl GirWasmCarriedStateShape GirWasmCarriedProvedStep GirWasmSkipWShape GirWasmSkipWStep
  GirWasmCarriedLoadPath GirWasmSkipWTables GirWasmRFoot WasmLibRFoot.
Import ListNotations.
Set Default Timeout 60.

(** ** List types *)

Definition listy (t : gty) : Prop := t = YBot \/ exists u, t = YL u.

Lemma out_ok_listy : forall t tys, listy t -> out_ok (t, tys) = true -> transparent t = true.
Proof.
  intros t tys [-> | [u ->]] H; [reflexivity |].
  unfold out_ok in H. cbn [fst snd] in H.
  assert (S : sub (YL u) (YL (YRaw tys)) = true).
  { destruct (sub (YL u) (YL (YRaw tys))); [reflexivity |]. cbn [orb gty_eqb] in H. discriminate. }
  unfold sub in S. cbn [join] in S.
  destruct u; cbn [join] in S; try discriminate; reflexivity.
Qed.

Lemma scalar_transparent : forall t, is_scalar t = true -> transparent (YV t) = true.
Proof. intros t H. destruct t; try discriminate; reflexivity. Qed.

Lemma join_ylbot_r : forall a t, join a (YL YBot) = Some t -> listy t.
Proof.
  intros a t H. destruct a; cbn [join] in H; try discriminate.
  - injection H as <-. right. eauto.
  - destruct (join a YBot); cbn [option_map] in H; [injection H as <-; right; eauto | discriminate].
Qed.

Lemma join_list_nth_nil : forall xs ys zs i, join_list join xs ys = Some zs -> nth_error ys i = Some (YL YBot) ->
  exists z, nth_error zs i = Some z /\ listy z.
Proof.
  induction xs as [|x xs IH]; intros [|y0 ys] zs i H Ei; cbn [join_list] in H; try discriminate.
  - destruct i; discriminate.
  - destruct (join x y0) as [z0|] eqn:Ej; [| discriminate].
    destruct (join_list join xs ys) as [zs'|] eqn:Ejs; [| discriminate].
    injection H as <-. destruct i as [|i]; cbn [nth_error] in Ei |- *.
    + injection Ei as ->. exists z0. split; [reflexivity | exact (join_ylbot_r _ _ Ej)].
    + exact (IH _ _ _ Ejs Ei).
Qed.

(** The type of [XIf] over a tuple whose component [i] is [XNil]: a tuple
    with a list there, or bottom. *)
Lemma jc_tup_nth_nil : forall a tbs t i, jc a (YT tbs) = Some t -> nth_error tbs i = Some (YL YBot) ->
  exists ts z, t = YT ts /\ nth_error ts i = Some z /\ listy z.
Proof.
  intros a tbs t i H Ei.
  destruct a as [| | | | | xs | a1 b1 | a1 | a1 | a1 | a1 | r1]; cbn [jc join] in H; try discriminate.
  - injection H as <-. exists tbs, (YL YBot). split; [reflexivity | split; [exact Ei | right; eauto]].
  - destruct (join_list join xs tbs) as [zs|] eqn:E; cbn [option_map] in H; [| discriminate].
    injection H as <-. destruct (join_list_nth_nil _ _ _ _ E Ei) as [z [Ez Lz]]. exists zs, z. auto.
Qed.

(** ** Slots: a projection of an [XIf] whose else tuple has [XNil] there *)

Definition nil_slot (B : nat) (ds : list ge) (g : nat) : Prop :=
  exists j n i jb e0 a es, g = (B + j)%nat /\ nth_error ds j = Some (XProj n i (XGlob (B + jb))) /\
    nth_error ds jb = Some (XIf e0 a (XTup es)) /\ nth_error es i = Some XNil.

Lemma nil_slot_app : forall B ds more g, nil_slot B ds g -> nil_slot B (ds ++ more) g.
Proof.
  intros B ds more g (j & n & i & jb & e0 & a & es & Eg & Ej & Eb & Ei).
  exists j, n, i, jb, e0, a, es. split; [exact Eg |].
  split; [rewrite nth_error_app1; [exact Ej | apply nth_error_Some; congruence] |].
  split; [rewrite nth_error_app1; [exact Eb | apply nth_error_Some; congruence] | exact Ei].
Qed.

Section Types.
Variable L : prim_lib.

Lemma cexps_nth_nil : forall db Gs Rs es c ts codes c' i, cexps L db Gs Rs es c = Some (ts, codes, c') ->
  nth_error es i = Some XNil -> nth_error ts i = Some (YL YBot).
Proof.
  intros db Gs Rs es. induction es as [|e es IH]; intros c ts codes c' i H Ei; [destruct i; discriminate |].
  rewrite cexps_cons in H.
  destruct (cexp L db Gs Rs e c) as [[[t code] c1]|] eqn:Ee; [| discriminate].
  destruct (cexps L db Gs Rs es c1) as [[[ts' codes'] c2]|] eqn:Es; [| discriminate].
  injection H as <- _ _. destruct i as [|i]; cbn [nth_error] in Ei |- *.
  - injection Ei as ->. cbn [cexp] in Ee. injection Ee as <- _ _. reflexivity.
  - exact (IH _ _ _ _ _ Es Ei).
Qed.

Lemma nil_slot_type : forall db ds Gs c Gs' code c' g t k,
  cdefs L db Gs ds c = Some (Gs', code, c') -> nil_slot (List.length Gs) ds g ->
  nth_error Gs' g = Some (t, k) -> listy t.
Proof.
  intros db ds Gs c Gs' code c' g t k Defs (j & n & i & jb & e0 & a & es & -> & Ej & Eb & Ei) Eg.
  destruct (cdefs_env _ _ _ _ _ _ _ _ _ _ Defs Ej) as (ci & ty & ce & c1 & kk & Ec & Et).
  rewrite Eg in Et. injection Et as <- <-.
  cbn [cexp] in Ec.
  destruct (nth_error (firstn (List.length Gs + j) Gs') (List.length Gs + jb)) as [[tb kb]|] eqn:Egb;
    [| discriminate]. cbn beta iota in Ec.
  apply nth_firstn_some in Egb.
  destruct (cdefs_env _ _ _ _ _ _ _ _ _ _ Defs Eb) as (ci' & ty' & ce' & c1' & kk' & Ecb & Etb).
  rewrite Egb in Etb. injection Etb as <- <-.
  destruct (cexp_if_inv L _ _ _ _ _ _ _ _ _ _ Ecb)
    as (tc & cc & cx & E0 & [[_ ->] | [_ (ta & ca & c2 & tt & cb & c3 & Ea & Et & Ej')]]).
  - cbn beta iota in Ec. injection Ec as <- _ _. left; reflexivity.
  - destruct (cexp_tup_types L _ _ _ _ _ _ _ _ Et) as (tes & codes & c4 & Es & ->).
    pose proof (cexps_nth_nil _ _ _ _ _ _ _ _ _ Es Ei) as Etn.
    destruct (jc_tup_nth_nil _ _ _ _ Ej' Etn) as (ts & z & -> & Ez & Lz).
    cbn beta iota in Ec.
    destruct (Nat.eqb (List.length ts) n); [| discriminate].
    rewrite Ez in Ec. cbn beta iota in Ec.
    destruct (nth_error (offsets 0 ts) i); [| discriminate].
    unfold fresh_vt in Ec. cbn beta iota in Ec. injection Ec as <- _ _. exact Lz.
Qed.

Ltac dstep H :=
  match type of H with
  | context [match ?q with _ => _ end] =>
      lazymatch q with
      | context [match _ with _ => _ end] => fail
      | _ => destruct q eqn:?Eq; try discriminate H
      end
  end.

(** The general [XRange] code: its type is the accumulator's, found by
    [acc_fix] from the list [XNil], so a list. *)
Ltac range_general Hg :=
  repeat progress cbn [obind fst snd fresh_vt fresh] in Hg;
  lazymatch type of Hg with context [acc_fix ?n ?body (YL YBot)] =>
    let EA := fresh "EA" in let ta := fresh "ta" in
    destruct (acc_fix n body (YL YBot)) as [ta|] eqn:EA; cbn [obind] in Hg; [| discriminate Hg];
    let T := fresh "T" in
    assert (T : exists u, ta = YL u)
      by (eapply acc_fix_list; [| exact EA]; let u := fresh "u" in let v := fresh "v" in let Ev := fresh "Ev" in
          intros u v Ev;
          repeat first [ progress cbn [obind fst snd option_map fst4 elem nth_error fresh fresh_vt cexp] in Ev
                       | dstep Ev ];
          injection Ev as <-; eauto);
    let u := fresh "u" in destruct T as [u ->]
  end;
  repeat first [ progress cbn [obind fst snd option_map fst4] in Hg | dstep Hg ];
  injection Hg as <- _ _; left; right; eauto.

(** An [XRange] collecting a list: a list, or a fresh vector of scalars. *)
Lemma range_cons_type : forall db Gs Rs lo hi h c t code c',
  cexp L db Gs Rs (XRange lo hi XNil (XCons h (XVar 1))) c = Some (t, code, c') ->
  listy t \/ transparent t = true.
Proof.
  intros db Gs Rs lo hi h c t code c' H.
  cbn [cexp] in H.
  destruct (cexp L db Gs Rs lo c) as [[[tlo clo] c1]|]; [| discriminate]. cbn [obind] in H.
  destruct (cexp L db Gs Rs hi c1) as [[[thi chi] c2]|]; [| discriminate]. cbn [obind] in H.
  unfold memo_body in H.
  destruct (uses 1 h || negb (sub tlo YI && sub thi YI)); [range_general H |].
  repeat progress cbn [obind fst snd fresh_vt fresh] in H.
  lazymatch type of H with context [cexp L db Gs ((YI, ?k1) :: (YU, ?k2) :: Rs) h ?cc] =>
    destruct (cexp L db Gs ((YI, k1) :: (YU, k2) :: Rs) h cc) as [[[th ch] c11]|] eqn:Eh;
    cbn [obind] in H; [| discriminate]
  end.
  destruct (is_scalar th) eqn:Sc; cbn [negb] in H; [| range_general H].
  injection H as <- _ _. right. exact (scalar_transparent _ Sc).
Qed.

End Types.

(** ** genw's outputs *)

(** Each state's added and removed rows are globals that project its
    stratum tuple, whose else branch has [XNil] there. *)
Lemma skip_next_nil_slots : forall C gvalid F rs hs s acc s' nexts B,
  skip_next C gvalid F rs hs s acc = Some (s', nexts) ->
  gs_ng s = (B + List.length (gs_defs s))%nat ->
  Forall (fun x => nil_slot B (gs_defs s) (snd (fst x)) /\ nil_slot B (gs_defs s) (snd x)) acc ->
  Forall (fun x => nil_slot B (gs_defs s') (snd (fst x)) /\ nil_slot B (gs_defs s') (snd x)) nexts.
Proof.
  intros C gvalid F rs hs. induction hs as [|[h [c i]] hs IH]; intros s acc s' nexts B H Ng Acc;
    cbn [skip_next] in H.
  - injection H as <- <-. exact Acc.
  - match type of H with context [cgk_one ?C ?rs ?h ?c ?i ?s1] =>
      destruct (cgk_one C rs h c i s1) as [[s2 [|[gN [ad dl]] [|]]]|] eqn:Hs2; cbn [obind] in H; try discriminate end.
    set (dn := XIf (XGlob gvalid) (any_flag F (next_reads rs h)) gtrue) in *.
    set (L0 := List.length (gs_defs s)).
    set (blk := XIf (XGlob (gs_ng s)) (glets (skipn (List.length (gs_defs (add_def s dn))) (gs_defs s2))
      (XTup [XGlob gN; ad; dl])) (XTup [XGlob c; XNil; XNil])) in H.
    assert (Dfs : gs_defs (add_def (add_def s dn) blk) = gs_defs s ++ [dn; blk]).
    { cbn [add_def gs_defs]. rewrite <- app_assoc. reflexivity. }
    assert (Pj : forall q, (q < 3)%nat ->
      nth_error (gs_defs (add_def (add_def s dn) blk) ++ proj_defs 3 (gs_ng (add_def s dn))) (L0 + 2 + q) =
        Some (XProj 3 q (XGlob (B + (L0 + 1))))).
    { intros q Hq. rewrite Dfs, <- app_assoc.
      replace (L0 + 2 + q)%nat with (List.length (gs_defs s) + S (S q))%nat by (unfold L0; lia).
      rewrite nth_app_len. cbn [app nth_error]. unfold proj_defs.
      rewrite nth_error_map, nth_error_seq' by lia. cbn [option_map].
      cbn [add_def gs_ng]. rewrite Ng. unfold L0. do 3 f_equal. lia. }
    assert (Bk : nth_error (gs_defs (add_def (add_def s dn) blk) ++ proj_defs 3 (gs_ng (add_def s dn))) (L0 + 1) =
      Some blk).
    { rewrite Dfs, <- app_assoc. replace (L0 + 1)%nat with (List.length (gs_defs s) + 1)%nat by reflexivity.
      rewrite nth_app_len. reflexivity. }
    eapply IH; [exact H | | ].
    + cbn [add_def gs_defs gs_ng]. rewrite !length_app. cbn [List.length]. rewrite Ng.
      unfold proj_defs. rewrite length_map, length_seq. lia.
    + cbn [gs_defs]. apply Forall_app. split.
      * eapply Forall_impl; [| exact Acc]. intros x [Hx1 Hx2].
        rewrite Dfs, <- app_assoc. split; apply nil_slot_app; assumption.
      * constructor; [| constructor]. cbn [fst snd]. split.
        -- exists (L0 + 3)%nat, 3%nat, 1%nat, (L0 + 1)%nat, (XGlob (gs_ng s)),
             (glets (skipn (List.length (gs_defs (add_def s dn))) (gs_defs s2)) (XTup [XGlob gN; ad; dl])),
             [XGlob c; XNil; XNil].
           split; [cbn [add_def gs_ng]; rewrite Ng; unfold L0; lia |].
           split; [replace (L0 + 3)%nat with (L0 + 2 + 1)%nat by lia; exact (Pj 1%nat ltac:(lia)) |].
           split; [exact Bk | reflexivity].
        -- exists (L0 + 4)%nat, 3%nat, 2%nat, (L0 + 1)%nat, (XGlob (gs_ng s)),
             (glets (skipn (List.length (gs_defs (add_def s dn))) (gs_defs s2)) (XTup [XGlob gN; ad; dl])),
             [XGlob c; XNil; XNil].
           split; [cbn [add_def gs_ng]; rewrite Ng; unfold L0; lia |].
           split; [replace (L0 + 4)%nat with (L0 + 2 + 2)%nat by lia; exact (Pj 2%nat ltac:(lia)) |].
           split; [exact Bk | reflexivity].
Qed.

Timeout 300 Print Assumptions nil_slot_type.
Timeout 300 Print Assumptions range_cons_type.
Timeout 300 Print Assumptions skip_next_nil_slots.

(** An output expression of genw's step. *)
Definition out_expr (B : nat) (ds : list ge) (e : ge) : Prop :=
  (exists T ts, e = dec_table T ts) \/ e = XNil \/ (exists g, e = XGlob g /\ nil_slot B ds g).

Lemma out_expr_app : forall B ds more e, out_expr B ds e -> out_expr B (ds ++ more) e.
Proof.
  intros B ds more e [D | [N | (g & -> & S)]]; [left; exact D | right; left; exact N |].
  right; right. exists g. split; [reflexivity | exact (nil_slot_app _ _ _ _ S)].
Qed.

Theorem genw_outs_shape : forall fuel p g, genw fuel p = Some g ->
  exists es gl, gp_main (gk_step g) = XTup (es ++ map XGlob gl) /\
    List.length gl = List.length (gk_states g) /\
    Forall (out_expr (List.length (gk_rels g) + List.length (gk_states g)) (gp_defs (gk_step g))) es.
Proof.
  intros fuel p g Hg.
  pose proof (genw_fuel_pos _ _ _ Hg) as Hf.
  unfold genw in Hg.
  destruct (wf_prog p && rstrict (rsort (map rname (decls p))) && Nat.ltb 0 fuel && strata_sep (strata p) []) eqn:Hok;
    [| discriminate]. cbn [negb] in Hg.
  apply andb_true_iff in Hok as [_ Hsep].
  destruct (all_some _) as [tys|] eqn:Htys; [| discriminate]. cbn [obind] in Hg.
  match type of Hg with context [rstrict ?K] =>
    match K with _ ++ _ => destruct (rstrict K); [| discriminate] end end.
  cbn [negb] in Hg.
  match type of Hg with context [all_some (map (lookup tys) ?st)] =>
    destruct (all_some (map (lookup tys) st)) as [stys|]; [| discriminate] end. cbn [obind] in Hg.
  match type of Hg with context [all_some (map (lookup tys) ?st)] =>
    destruct (all_some (map (lookup tys) st)) as [htys|] eqn:Eh; [| discriminate] end. cbn [obind] in Hg.
  match type of Hg with context [all_some ?l] =>
    match l with map (lookup _) _ => destruct (all_some l) as [sins|] eqn:Es; [| discriminate] end end.
  cbn [obind] in Hg.
  match type of Hg with context [wstrata ?f ?D ?m0 ?ss] =>
    destruct (wstrata f D m0 ss) as [ms1|] eqn:E1; [| discriminate]; set (ms0 := m0) in E1 end.
  cbn [obind] in Hg.
  match type of Hg with context [skip_next ?C ?gv ?F ?rs ?hs ?s ?a] =>
    destruct (skip_next C gv F rs hs s a) as [[s2 nexts]|] eqn:E2; [| discriminate] end.
  cbn [obind] in Hg.
  match type of Hg with obind (all_some ?l) _ = _ => destruct (all_some l) as [outt|]; [| discriminate] end.
  cbn [obind] in Hg.
  match type of Hg with obind (all_some ?l) _ = _ => destruct (all_some l) as [hT|] eqn:EhT; [| discriminate] end.
  cbn [obind] in Hg.
  injection Hg as <-. cbn [gk_step gk_states gk_rels gp_main gp_defs] in *.
  set (R := rsort (map rname (decls p))) in *.
  set (n := List.length R) in *.
  set (states := filter (fun r => match grole_of (decls p) r with Some State => true | _ => false end) R) in *.
  set (k := List.length states) in *. set (m := List.length (wheads p)) in *.
  set (B := (n + List.length (states ++ wnames (S m)))%nat).
  assert (EB : B = (n + (k + m + 1))%nat) by (unfold B; rewrite length_app, wnames_length; lia).
  assert (Lenc : List.length (map (enc_c tys (combine states (List.seq n k))) (combine R (List.seq 0 n))) = n)
    by (rewrite length_map, length_combine, length_seq, Nat.min_id; reflexivity).
  assert (W0 : wsi B ms0).
  { split.
    - unfold ms0. cbn [ms_g gs_ng gs_defs]. rewrite !length_app, !length_map, !length_seq, length_combine,
        length_seq. cbn [List.length]. rewrite Nat.min_id. rewrite EB. lia.
    - intros h c Hc. unfold ms0 in Hc. cbn [ms_cache] in Hc.
      apply in_combine_r in Hc. destruct (in_seq_add _ _ _ Hc) as [i [-> Hi]].
      exists (n + (k + i))%nat, (n + (k + i))%nat. split; [rewrite EB; lia |].
      unfold ms0. cbn [ms_g gs_defs].
      rewrite (nth_app_len' _ _ _ _ Lenc). rewrite nth_error_app1 by (rewrite length_map, length_seq; lia).
      rewrite nth_error_map, nth_error_seq' by lia. reflexivity. }
  destruct (wstrata_slots _ _ _ _ _ B [] Hf E1 W0 Hsep) as ([Ng1 _] & _).
  destruct (skip_next_ok _ _ _ _ _ _ _ _ _ E2) as [ds2 [tl [Ed2 [En2 [Ectx2 [Hn [Ltl _]]]]]]].
  cbn [app] in Hn. subst nexts.
  pose proof (skip_next_nil_slots _ _ _ _ _ _ _ _ _ B E2 Ng1 (Forall_nil _)) as Sl.
  exists (map (fun tt => dec_table (fst tt) (snd tt)) outt
            ++ (map (fun x => XGlob (snd (fst x))) tl ++ nils (S m))
            ++ (map (fun x => XGlob (snd x)) tl ++ nils (S m))).
  exists (map (fun x => fst (fst x)) tl ++ hT ++ [gs_ng s2]). split; [| split].
  - rewrite !map_app, map_map, <- !app_assoc. reflexivity.
  - rewrite !length_app, length_map, Ltl, !length_combine, length_seq.
    rewrite (all_some_length' _ _ _ Es), (all_some_length' _ _ _ EhT), wnames_length. cbn. repeat rewrite PeanoNat.Nat.min_id.
    unfold rel in *. lia.
  - fold B.
    apply Forall_app. split; [| apply Forall_app; split; apply Forall_app; split].
    + apply Forall_forall. intros e He. apply in_map_iff in He as [x [<- _]]. left. eauto.
    + rewrite Forall_map. eapply Forall_impl; [| exact Sl]. intros x [Hx _]. right; right.
      eexists. split; [reflexivity | exact (nil_slot_app _ _ _ _ Hx)].
    + unfold nils. apply Forall_forall. intros e He. apply in_map_iff in He as [x [<- _]]. right; left; reflexivity.
    + rewrite Forall_map. eapply Forall_impl; [| exact Sl]. intros x [_ Hx]. right; right.
      eexists. split; [reflexivity | exact (nil_slot_app _ _ _ _ Hx)].
    + unfold nils. apply Forall_forall. intros e He. apply in_map_iff in He as [x [<- _]]. right; left; reflexivity.
Qed.

(** ** The plan's outputs *)

Theorem step_out_transparent_w : forall L q p, step_pre_w L q -> plan_static L q p ->
  forallb transparent (cp_ts p) = true.
Proof.
  intros L q p Pre Static.
  pose proof Pre as (Gen & _ & _ & [[Cinv _] _] & _ & Enc & _ & _ & _ & state & inputs & Rep & Facts).
  apply genwx_genw in Gen.
  pose proof (pre_w_states_length L q Pre) as States.
  assert (Inputs : List.length (si_ins q) = List.length (gk_rels (si_gc q))).
  { rewrite (encode_rels_length _ _ _ _ Enc), Facts, length_split_rels. reflexivity. }
  destruct (genw_outs_shape _ _ _ Gen) as (es & gl & MainG & Lgl & Outs).
  pose proof Static as (_ & _ & _ & _ & Main & Tail & Tabs & _ & _ & _ & _ & _ & Defs & Exps & _ & _ & _ & _ & _ & Code & _).
  pose proof Code as (_ & Input & tc & cc & cx & mk & cr & kr & c3 & c4 & epi & c5 & te & c6 & c7 & c8 & c9 & c10 &
    Ec & _ & _ & _ & Epi & _ & _ & _ & _ & _ & _ & _ & Tg & Lts & Ltc & _).
  assert (Tables : cp_tables p = map XGlob gl).
  { rewrite MainG in Main. injection Main as Main.
    symmetry. eapply equal_app_suffix; [exact Main |].
    rewrite length_map, Lgl, States, <- Ltc.
    exact (cexps_length _ _ _ _ _ _ _ _ _ Ec). }
  assert (Es : cp_es p = es).
  { rewrite MainG in Main. injection Main as Main. rewrite Tables in Main. exact (eq_sym (app_inv_tail _ _ _ Main)). }
  assert (LG : List.length (cp_Gi p ++ cp_Gt p) =
    (List.length (gk_rels (si_gc q)) + List.length (gk_states (si_gc q)))%nat).
  { destruct (in_globals_static _ _ _ _ _ _ Input) as [_ [Li _]].
    destruct (tab_globals_static _ _ _ _ _ _ Tabs) as [_ [Lt _]].
    rewrite length_app, Li, Lt, Inputs, States. reflexivity. }
  rewrite <- LG in Outs. rewrite <- Es in Outs.
  unfold rows_epi in Epi.
  destruct (Nat.leb (List.length (si_outs q)) (List.length (cp_ts p ++ tc)) && forallb out_ok (combine (cp_ts p ++ tc) (si_outs q)))
    eqn:Ok; [| discriminate].
  apply andb_true_iff in Ok as [_ Ok].
  apply forallb_forall. intros t Ht. apply In_nth_error in Ht as [i Ei].
  assert (Hi : (i < List.length (si_outs q))%nat) by (rewrite <- Lts; apply nth_error_Some; congruence).
  destruct (nth_error (si_outs q) i) as [tys|] eqn:Eo; [| apply nth_error_None in Eo; lia].
  assert (Pair : out_ok (t, tys) = true).
  { apply (proj1 (forallb_forall _ _) Ok). apply (nth_error_In _ i).
    apply nth_error_combine'; [rewrite nth_error_app1 by (apply nth_error_Some; congruence); exact Ei | exact Eo]. }
  destruct (cexps_nth_type _ _ _ _ _ _ _ _ _ _ _ Exps Ei) as (e & ci & code & c1 & Ee & Ce).
  pose proof (proj1 (Forall_forall _ _) Outs e (nth_error_In _ _ Ee)) as [(T & ts & ->) | [-> | (g & -> & S)]].
  - destruct (range_cons_type L _ _ _ _ _ _ _ _ _ _ Ce) as [Lt | Tr]; [exact (out_ok_listy _ _ Lt Pair) | exact Tr].
  - cbn [cexp] in Ce. injection Ce as <- _ _. reflexivity.
  - cbn [cexp] in Ce. destruct (nth_error (cp_Gs p) g) as [[tg kg]|] eqn:Eg; [| discriminate].
    injection Ce as <- _ _.
    exact (out_ok_listy _ _ (nil_slot_type L _ _ _ _ _ _ _ _ _ _ Defs S Eg) Pair).
Qed.

Timeout 300 Print Assumptions genw_outs_shape.
Timeout 300 Print Assumptions step_out_transparent_w.
