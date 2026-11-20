(** * genw's next tables compile to arrays (#257)

    The carried step's suffix ([GirWasmCarriedSuffixView]) takes every next
    table to compile to an array ([YA]), never to a carried table
    ([YRef]): [step_tables_arrays_w] for [GirIndex.genwx]'s step at any
    library whose [PArr] instances give arrays and that has no insertion
    instance (the proved library).

    The compiler's table check ([tab_type_ok]) leaves [YA] or [YRef] of the
    schema's row type, so it is enough that no next table compiles to a
    [YRef]. genw's next tables are globals ([genw_tables_globs]) defined
    as:
    - the flags row: a [PArr] ([array_slot]);
    - a state relation's next table: [XProj 3 0] of
      [XIf gd (glets ds (XTup [gN; ad; dl])) (XTup [XGlob c; XNil; XNil])],
      [c] the view of the relation's carried table ([skip_next]);
    - a cached head's table: [XProj nh j] of
      [XIf gd (glets ds run) (XTup (map XGlob Cs))], [Cs] the views of
      the cached tables ([skip_stratum]);
    and a view is [XIf true (XGlob c) (PArr [XNil])] ([GirSkipW.view]),
    which compiles to an array ([jc] of anything and an array). The
    else branch of the [XIf] is a tuple whose component is a view, so the
    [XIf]'s tuple ([jc], then [join] componentwise) has an array there
    ([proj_slot_type]). A cached head's table is the one its stratum set:
    a later stratum sets only its own heads' tables ([cg_stratum_tab_frame])
    and no later stratum has the head ([strata_sep]). *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From OC Require Import Types Order Expr Rules Plan Incr Gir GirGen GirProof GirCarried GirSkip GirSkipW GirIndex
  WasmSub WasmCodec GirWasm GirWasmProof GirWasmSim GirWasmSimAll GirWasmWrites GirWasmTick GirWasmCarried
  GirWasmCarriedTail GirWasmCarriedStep GirWasmCarriedSuffixTab GirWasmCarriedKeepRun
  GirWasmCarriedStepObl GirWasmCarriedStateShape GirWasmCarriedProvedStep GirWasmSkipWShape GirWasmSkipWStep.
Import ListNotations.
Set Default Timeout 60.

(** ** Types of joins with an array *)

Lemma join_ya_r : forall a y t, join a (YA y) = Some t -> exists z, t = YA z.
Proof.
  intros a y t H. destruct a; cbn [join] in H; try discriminate.
  - injection H as <-. eauto.
  - destruct (join a y); cbn [option_map] in H; [injection H as <-; eauto | discriminate].
Qed.

Lemma jc_ya_r : forall a y t, jc a (YA y) = Some t -> exists z, t = YA z.
Proof.
  intros a y t H. destruct a; cbn [jc] in H; try exact (join_ya_r _ _ _ H).
  destruct (join a y); cbn [option_map] in H; [injection H as <-; eauto | discriminate].
Qed.

Lemma join_list_nth_ya : forall xs ys zs i y, join_list join xs ys = Some zs -> nth_error ys i = Some (YA y) ->
  exists z, nth_error zs i = Some (YA z).
Proof.
  induction xs as [|x xs IH]; intros [|y0 ys] zs i y H Ei; cbn [join_list] in H; try discriminate.
  - destruct i; discriminate.
  - destruct (join x y0) as [z0|] eqn:Ej; [| discriminate].
    destruct (join_list join xs ys) as [zs'|] eqn:Ejs; [| discriminate].
    injection H as <-. destruct i as [|i]; cbn [nth_error] in Ei |- *.
    + injection Ei as ->. destruct (join_ya_r _ _ _ Ej) as [z ->]. exists z. reflexivity.
    + exact (IH _ _ _ _ Ejs Ei).
Qed.

(** The type of [XIf] over a tuple whose component [i] is an array: a
    tuple with an array there, or bottom. *)
Lemma jc_tup_nth_ya : forall a tbs t i y, jc a (YT tbs) = Some t -> nth_error tbs i = Some (YA y) ->
  exists ts z, t = YT ts /\ nth_error ts i = Some (YA z).
Proof.
  intros a tbs t i y H Ei.
  destruct a as [| | | | | xs | a1 b1 | a1 | a1 | a1 | a1 | r1]; cbn [jc join] in H; try discriminate.
  - injection H as <-. exists tbs, y. auto.
  - destruct (join_list join xs tbs) as [zs|] eqn:E; cbn [option_map] in H; [| discriminate].
    injection H as <-. destruct (join_list_nth_ya _ _ _ _ _ E Ei) as [z Ez]. exists zs, z. auto.
Qed.

(** ** The environment each definition is compiled in *)

Lemma cdefs_env : forall L db ds Gs c Gs' code c' j d,
  cdefs L db Gs ds c = Some (Gs', code, c') -> nth_error ds j = Some d ->
  exists ci t ce c1 k, cexp L db (firstn (List.length Gs + j) Gs') [] d ci = Some (t, ce, c1) /\
    nth_error Gs' (List.length Gs + j) = Some (t, k).
Proof.
  intros L db ds. induction ds as [|d0 ds IH]; intros Gs c Gs' code c' j d H Ej; [destruct j; discriminate |].
  cbn [cdefs] in H.
  destruct (cexp L db Gs [] d0 c) as [[[t cd] c1]|] eqn:E0; [| discriminate].
  destruct (fresh t c1) as [k c2].
  destruct (cdefs L db (Gs ++ [(t, k)]) ds c2) as [[[G2 codes] c3]|] eqn:E2; [| discriminate].
  injection H as <- <- <-.
  destruct (cdefs_prefix _ _ _ _ _ _ _ _ E2) as [more Emore].
  destruct j as [|j]; cbn [nth_error] in Ej.
  - injection Ej as <-. exists c, t, cd, c1, k. rewrite Nat.add_0_r, Emore, <- app_assoc.
    rewrite firstn_app, firstn_all, Nat.sub_diag, firstn_O, app_nil_r.
    split; [exact E0 |]. rewrite nth_error_app2 by lia. rewrite Nat.sub_diag. reflexivity.
  - destruct (IH _ _ _ _ _ _ _ E2 Ej) as (ci & rt & ce & cx & kk & Ec & Et).
    rewrite length_app in Ec, Et. cbn [List.length] in Ec, Et.
    replace (List.length Gs + S j)%nat with (List.length Gs + 1 + j)%nat by lia.
    exists ci, rt, ce, cx, kk. auto.
Qed.

Lemma nth_firstn_some : forall {A} (l : list A) n i x, nth_error (firstn n l) i = Some x -> nth_error l i = Some x.
Proof.
  intros A l n i x H. assert (Hi : (i < n)%nat).
  { apply nth_error_Some_length' in H. rewrite length_firstn in H. lia. }
  rewrite nth_error_firstn in H. destruct (Nat.ltb i n); [exact H | discriminate].
Qed.

(** ** Slots *)

(** Definition [j] of [ds] (global [B + j]) is a view. *)
Definition view_slot (B : nat) (ds : list ge) (c : nat) : Prop :=
  exists j i, c = (B + j)%nat /\ nth_error ds j = Some (view i).

(** Global [g] is [XProj n i] of an [XIf] whose else branch is a tuple
    whose component [i] is a view. *)
Definition proj_slot (B : nat) (ds : list ge) (g : nat) : Prop :=
  exists j n i jb e0 a es c, g = (B + j)%nat /\ nth_error ds j = Some (XProj n i (XGlob (B + jb))) /\
    nth_error ds jb = Some (XIf e0 a (XTup es)) /\ nth_error es i = Some (XGlob c) /\ view_slot B ds c.

Definition tab_slot (B : nat) (ds : list ge) (g : nat) : Prop := array_slot B ds g \/ proj_slot B ds g.

Lemma view_slot_app : forall B ds more c, view_slot B ds c -> view_slot B (ds ++ more) c.
Proof.
  intros B ds more c (j & i & Ec & Ej). exists j, i. split; [exact Ec |].
  rewrite nth_error_app1; [exact Ej | apply nth_error_Some; congruence].
Qed.

Lemma proj_slot_app : forall B ds more g, proj_slot B ds g -> proj_slot B (ds ++ more) g.
Proof.
  intros B ds more g (j & n & i & jb & e0 & a & es & c & Eg & Ej & Eb & Ei & V).
  exists j, n, i, jb, e0, a, es, c. split; [exact Eg |].
  split; [rewrite nth_error_app1; [exact Ej | apply nth_error_Some; congruence] |].
  split; [rewrite nth_error_app1; [exact Eb | apply nth_error_Some; congruence] |].
  split; [exact Ei | exact (view_slot_app _ _ _ _ V)].
Qed.

Lemma tab_slot_app : forall B ds more g, tab_slot B ds g -> tab_slot B (ds ++ more) g.
Proof.
  intros B ds more g [A | P]; [left; exact (array_slot_app _ _ _ _ A) | right; exact (proj_slot_app _ _ _ _ P)].
Qed.

Section Types.
Variable L : prim_lib.
Hypothesis arr_type : forall ats rt f, pl_inst L PArr ats = Some (rt, f) -> exists te, rt = YA te.

Lemma cexp_if_inv : forall db Gs Rs e0 a b c t code c',
  cexp L db Gs Rs (XIf e0 a b) c = Some (t, code, c') ->
  exists tc cc c1, cexp L db Gs Rs e0 c = Some (tc, cc, c1) /\
    ((gty_eqb tc YBot = true /\ t = YBot) \/
     (gty_eqb tc YBot = false /\ exists ta ca c2 tb cb c3, cexp L db Gs Rs a c1 = Some (ta, ca, c2) /\
        cexp L db Gs Rs b c2 = Some (tb, cb, c3) /\ jc ta tb = Some t)).
Proof.
  intros db Gs Rs e0 a b c t code c' H. cbn [cexp] in H.
  destruct (cexp L db Gs Rs e0 c) as [[[tc cc] c1]|]; [| discriminate].
  exists tc, cc, c1. split; [reflexivity |].
  destruct (gty_eqb tc YBot) eqn:Eb0; [injection H as <- _ _; left; split; reflexivity |].
  destruct (cexp L db Gs Rs a c1) as [[[ta ca] c2]|] eqn:Ea; [| discriminate].
  destruct (cexp L db Gs Rs b c2) as [[[tb cb] c3]|] eqn:Eb; [| discriminate].
  destruct (jc ta tb) as [t'|] eqn:Ej; [| discriminate].
  destruct (fresh t' c3) as [k c4]. destruct (sub tc YB); [| discriminate].
  injection H as <- _ _. right. split; [reflexivity |]. exists ta, ca, c2, tb, cb, c3. auto.
Qed.

Lemma cexp_parr_nil : forall db Gs Rs c t code c',
  cexp L db Gs Rs (XPrim PArr [XNil]) c = Some (t, code, c') -> exists y, t = YA y.
Proof.
  intros db Gs Rs c t code c' H.
  rewrite cexp_prim_gen in H by (intros a0 b0 [E0 _]; discriminate E0).
  rewrite cexps_cons in H. cbn [cexp] in H. rewrite cexps_nil in H. cbn beta iota in H.
  destruct (cprim L PArr [YL YBot] c) as [[[rt cp] c2]|] eqn:Ec; [| discriminate].
  injection H as <- _ _.
  unfold cprim in Ec. cbn [reads_tables andb] in Ec. unfold cprim0 in Ec. cbn [existsb gty_eqb orb] in Ec.
  unfold lib_call in Ec. destruct (pl_inst L PArr [YL YBot]) as [[t f]|] eqn:Ef; [| discriminate].
  injection Ec as <- _ _. exact (arr_type _ _ _ Ef).
Qed.

(** A view compiles to an array. *)
Lemma view_type : forall db Gs Rs i c t code c', cexp L db Gs Rs (view i) c = Some (t, code, c') ->
  exists y, t = YA y.
Proof.
  intros db Gs Rs i c t code c' H. unfold view, gtrue in H.
  destruct (cexp_if_inv _ _ _ _ _ _ _ _ _ _ H)
    as (tc & cc & c1 & E0 & [[Bt _] | [_ (ta & ca & c2 & tb & cb & c3 & Ea & Eb & Ej)]]).
  - cbn [cexp cconst] in E0. injection E0 as <- _ _. discriminate Bt.
  - destruct (cexp_parr_nil _ _ _ _ _ _ _ Eb) as [y ->]. exact (jc_ya_r _ _ _ Ej).
Qed.

Lemma view_slot_type : forall db ds Gs c Gs' code c' g t k,
  cdefs L db Gs ds c = Some (Gs', code, c') -> view_slot (List.length Gs) ds g ->
  nth_error Gs' g = Some (t, k) -> exists y, t = YA y.
Proof.
  intros db ds Gs c Gs' code c' g t k Defs (j & i & -> & Ej) Eg.
  destruct (cdefs_env _ _ _ _ _ _ _ _ _ _ Defs Ej) as (ci & ty & ce & c1 & kk & Ec & Et).
  rewrite Eg in Et. injection Et as <- <-. exact (view_type _ _ _ _ _ _ _ _ Ec).
Qed.

Lemma cexp_tup_types : forall db Gs Rs es c t code c', cexp L db Gs Rs (XTup es) c = Some (t, code, c') ->
  exists ts codes c1, cexps L db Gs Rs es c = Some (ts, codes, c1) /\ t = YT ts.
Proof.
  intros db Gs Rs es c t code c' H. rewrite cexp_tup in H.
  destruct (cexps L db Gs Rs es c) as [[[ts codes] c1]|]; [| discriminate].
  destruct (mk_record ts c1) as [mk c2]. injection H as <- _ _. eauto.
Qed.

Lemma cexps_nth_glob : forall db Gs Rs es c ts codes c' i g, cexps L db Gs Rs es c = Some (ts, codes, c') ->
  nth_error es i = Some (XGlob g) -> exists t k, nth_error Gs g = Some (t, k) /\ nth_error ts i = Some t.
Proof.
  intros db Gs Rs es. induction es as [|e es IH]; intros c ts codes c' i g H Ei; [destruct i; discriminate |].
  rewrite cexps_cons in H.
  destruct (cexp L db Gs Rs e c) as [[[t code] c1]|] eqn:Ee; [| discriminate].
  destruct (cexps L db Gs Rs es c1) as [[[ts' codes'] c2]|] eqn:Es; [| discriminate].
  injection H as <- _ _. destruct i as [|i]; cbn [nth_error] in Ei |- *.
  - injection Ei as ->. cbn [cexp] in Ee. destruct (nth_error Gs g) as [[t0 k0]|]; [| discriminate].
    injection Ee as <- _ _. eauto.
  - exact (IH _ _ _ _ _ _ Es Ei).
Qed.

(** An [XProj] of such an [XIf]: an array, or bottom. *)
Lemma proj_slot_type : forall db ds Gs c Gs' code c' g t k,
  cdefs L db Gs ds c = Some (Gs', code, c') -> proj_slot (List.length Gs) ds g ->
  nth_error Gs' g = Some (t, k) -> array_or_bot t.
Proof.
  intros db ds Gs c Gs' code c' g t k Defs (j & n & i & jb & e0 & a & es & cv & -> & Ej & Eb & Ei & V) Eg.
  destruct (cdefs_env _ _ _ _ _ _ _ _ _ _ Defs Ej) as (ci & ty & ce & c1 & kk & Ec & Et).
  rewrite Eg in Et. injection Et as <- <-.
  cbn [cexp] in Ec.
  destruct (nth_error (firstn (List.length Gs + j) Gs') (List.length Gs + jb)) as [[tb kb]|] eqn:Egb;
    [| discriminate]. cbn beta iota in Ec.
  apply nth_firstn_some in Egb.
  destruct (cdefs_env _ _ _ _ _ _ _ _ _ _ Defs Eb) as (ci' & ty' & ce' & c1' & kk' & Ecb & Etb).
  rewrite Egb in Etb. injection Etb as <- <-.
  destruct (cexp_if_inv _ _ _ _ _ _ _ _ _ _ Ecb)
    as (tc & cc & cx & E0 & [[_ ->] | [_ (ta & ca & c2 & tt & cb & c3 & Ea & Et & Ej')]]).
  - cbn beta iota in Ec. injection Ec as <- _ _. left; reflexivity.
  - destruct (cexp_tup_types _ _ _ _ _ _ _ _ Et) as (tes & codes & c4 & Es & ->).
    destruct (cexps_nth_glob _ _ _ _ _ _ _ _ _ _ Es Ei) as (tv & kv & Ev & Etv).
    apply nth_firstn_some in Ev.
    destruct (view_slot_type _ _ _ _ _ _ _ _ _ _ Defs V Ev) as [y ->].
    destruct (jc_tup_nth_ya _ _ _ _ _ Ej' Etv) as (ts & z & -> & Ez).
    cbn beta iota in Ec.
    destruct (Nat.eqb (List.length ts) n); [| discriminate].
    rewrite Ez in Ec. cbn beta iota in Ec.
    destruct (nth_error (offsets 0 ts) i); [| discriminate].
    unfold fresh_vt in Ec. cbn beta iota in Ec. injection Ec as <- _ _. right; eauto.
Qed.

Lemma tab_slot_type : forall db ds Gs c Gs' code c' g t k,
  cdefs L db Gs ds c = Some (Gs', code, c') -> tab_slot (List.length Gs) ds g ->
  nth_error Gs' g = Some (t, k) -> array_or_bot t.
Proof.
  intros db ds Gs c Gs' code c' g t k Defs [A | P] Eg.
  - exact (compiled_array_slot L arr_type _ _ _ _ _ _ _ _ _ _ Defs A Eg).
  - exact (proj_slot_type _ _ _ _ _ _ _ _ _ _ Defs P Eg).
Qed.

End Types.

Timeout 300 Print Assumptions tab_slot_type.

(** ** Which tables a stratum sets *)

Lemma lookup_In : forall {A} (l : list (String.string * A)) x a, lookup l x = Some a -> In (x, a) l.
Proof.
  intros A l x a. induction l as [|[y b] l IH]; cbn [lookup]; [discriminate |].
  destruct (String.eqb x y) eqn:E.
  - intros H. injection H as <-. apply String.eqb_eq in E. subst. left; reflexivity.
  - intros H. right. exact (IH H).
Qed.

Lemma mem_false_not_in : forall x l, Rules.mem x l = false -> ~ In x l.
Proof.
  intros x l H Hx. unfold Rules.mem in H. assert (E : existsb (String.eqb x) l = true).
  { apply existsb_exists. exists x. split; [exact Hx | apply String.eqb_refl]. }
  congruence.
Qed.

Lemma fold_set_tab_out : forall (l : list (rel * nat)) C x, ~ In x (map fst l) ->
  tabof (fold_left (fun C hj => set_tab C (fst hj) (snd hj)) l C) x = tabof C x.
Proof.
  induction l as [|[h j] l IH]; intros C x Hx; cbn [fold_left fst snd]; [reflexivity |].
  cbn [map fst In] in Hx. rewrite IH by tauto. rewrite tabof_set_tab.
  destruct (String.eqb x h) eqn:E; [apply String.eqb_eq in E; subst; exfalso; tauto | reflexivity].
Qed.

Lemma fold_set_tab_in : forall (l : list (rel * nat)) C x, In x (map fst l) ->
  exists i, In (x, i) l /\ tabof (fold_left (fun C hj => set_tab C (fst hj) (snd hj)) l C) x = Some i.
Proof.
  induction l as [|[h j] l IH]; intros C x Hx; cbn [map fst In] in Hx; [contradiction |].
  cbn [fold_left fst snd].
  destruct (in_dec String.string_dec x (map fst l)) as [Hl | Hl].
  - destruct (IH (set_tab C h j) x Hl) as [i [Hi E]]. exists i. split; [right; exact Hi | exact E].
  - destruct Hx as [-> | Hx]; [| contradiction].
    exists j. split; [left; reflexivity |].
    rewrite (fold_set_tab_out l (set_tab C x j) x Hl), tabof_set_tab, String.eqb_refl. reflexivity.
Qed.

Lemma in_combine_seq : forall (hs : list rel) a n h i, In (h, i) (combine hs (List.seq a n)) ->
  exists j, nth_error hs j = Some h /\ i = (a + j)%nat.
Proof.
  induction hs as [|x hs IH]; intros a n h i H; [destruct H |].
  destruct n as [|n]; [destruct H |]. cbn [List.seq combine In] in H.
  destruct H as [E | H].
  - injection E as <- <-. exists 0%nat. split; [reflexivity | lia].
  - destruct (IH (S a) n h i H) as [j [Ej ->]]. exists (S j). split; [exact Ej | lia].
Qed.

Lemma map_fst_combine_seq : forall (hs : list rel) a, map fst (combine hs (List.seq a (List.length hs))) = hs.
Proof.
  induction hs as [|x hs IH]; intros a; [reflexivity |]. cbn [List.length List.seq combine map fst]. rewrite IH. reflexivity.
Qed.

Lemma cg_heads_tab_frame : forall C0 rs hs s s', cg_heads C0 rs hs s = Some s' ->
  forall x, ~ In x hs -> tabof (gs_ctx s') x = tabof (gs_ctx s) x.
Proof.
  intros C0 rs hs. induction hs as [|h hs IH]; intros s s' H x Hx; cbn [cg_heads] in H.
  - injection H as <-. reflexivity.
  - destruct (tabof C0 h); [| discriminate]. cbn [obind] in H.
    destruct (cg_head C0 rs h _) as [d|]; [| discriminate]. cbn [obind] in H.
    rewrite (IH _ _ H x ltac:(intros I; apply Hx; right; exact I)).
    cbn [gs_ctx]. rewrite tabof_set_tab.
    destruct (String.eqb x h) eqn:E; [apply String.eqb_eq in E; subst; exfalso; apply Hx; left; reflexivity | reflexivity].
Qed.

Lemma cg_rec_tab_frame : forall fuel rs hs s s', cg_rec fuel rs hs s = Some s' ->
  forall x, ~ In x hs -> tabof (gs_ctx s') x = tabof (gs_ctx s) x.
Proof.
  intros fuel rs hs s s' H x Hx. unfold cg_rec in H.
  repeat (cbn [obind] in H; match type of H with
  | context [all_some ?xs] => destruct (all_some xs); [| discriminate]
  | context [sn_news ?a ?b ?c ?d ?e ?f] => destruct (sn_news a b c d e f); [| discriminate]
  end).
  injection H as <-.
  match goal with |- tabof (gs_ctx (fold_left _ ?xs ?st)) x = _ =>
    assert (F : forall hi, In hi xs -> fst hi <> x)
      by (intros [h i] Hi; cbn [fst]; intros ->; apply Hx; exact (in_combine_l _ _ _ _ Hi));
    transitivity (tabof (gs_ctx st) x); [| reflexivity]; generalize F; clear F; generalize st; generalize xs
  end.
  intros xs. induction xs as [|hi xs IH]; intros st F; cbn [fold_left]; [reflexivity |].
  rewrite IH by (intros y Hy; apply F; right; exact Hy). cbn [gs_ctx]. rewrite tabof_set_tab.
  destruct (String.eqb x (fst hi)) eqn:E; [| reflexivity].
  apply String.eqb_eq in E. exfalso. exact (F hi (or_introl eq_refl) (eq_sym E)).
Qed.

(** A stratum's code sets only its heads' tables. *)
Lemma cg_stratum_tab_frame : forall fuel s rs s', cg_stratum fuel s rs = Some s' ->
  forall x, ~ In x (heads rs) -> tabof (gs_ctx s') x = tabof (gs_ctx s) x.
Proof.
  intros fuel s rs s' H x Hx. unfold cg_stratum in H.
  assert (Hd : ~ In x (dedup_rels (map head rs))) by (rewrite dedup_rels_in; exact Hx).
  destruct (reads_own rs); [exact (cg_rec_tab_frame _ _ _ _ _ H x Hd) | exact (cg_heads_tab_frame _ _ _ _ _ H x Hd)].
Qed.

(** ** genw's strata *)

(** The generator's state: globals numbered from [B], and each cached
    head's table a view. *)
Definition wsi (B : nat) (ms : mstate) : Prop :=
  gs_ng (ms_g ms) = (B + List.length (gs_defs (ms_g ms)))%nat /\
  forall h c, In (h, c) (ms_cache ms) -> view_slot B (gs_defs (ms_g ms)) c.

Lemma nth_app_len : forall {A} (l1 l2 : list A) j, nth_error (l1 ++ l2) (List.length l1 + j) = nth_error l2 j.
Proof. intros A l1 l2 j. rewrite nth_error_app2 by lia. f_equal. lia. Qed.

Lemma nth_app_len' : forall {A} (l1 l2 : list A) n j, List.length l1 = n -> nth_error (l1 ++ l2) (n + j) = nth_error l2 j.
Proof. intros A l1 l2 n j <-. apply nth_app_len. Qed.

Lemma wstratum_slots : forall fuel D ms rs ms' B, 0 < fuel -> wstratum fuel D ms rs = Some ms' -> wsi B ms ->
  wsi B ms' /\ (exists more, gs_defs (ms_g ms') = gs_defs (ms_g ms) ++ more) /\ ms_cache ms' = ms_cache ms /\
  (forall x, ~ In x (heads rs) -> tabof (gs_ctx (ms_g ms')) x = tabof (gs_ctx (ms_g ms)) x) /\
  (cacheable D rs = true -> forall h, In h (heads rs) ->
     exists g, tabof (gs_ctx (ms_g ms')) h = Some g /\ proj_slot B (gs_defs (ms_g ms')) g).
Proof.
  intros fuel D ms rs ms' B Hf H [Ng Vc].
  assert (Spec : wspec fuel ms rs ms').
  { unfold wstratum in H. destruct (cacheable D rs);
      [exact (skip_stratum_wspec _ _ _ _ Hf H) | exact (plain_stratum_ok _ _ _ _ Hf H)]. }
  destruct Spec as (ds & Ed & En & _ & _ & Ec & _).
  assert (Wsi : wsi B ms').
  { split; [rewrite En, Ed, Ng, length_app; lia |].
    intros h c Hc. rewrite Ec in Hc. rewrite Ed. exact (view_slot_app _ _ _ _ (Vc h c Hc)). }
  split; [exact Wsi |]. split; [exists ds; exact Ed |]. split; [exact Ec |].
  unfold wstratum in H. destruct (cacheable D rs) eqn:Eca.
  - destruct ms as [s F Cc gv]. unfold skip_stratum in H. cbn [ms_g ms_flags ms_cache ms_valid] in *.
    match type of H with context [cg_stratum ?f ?s1 ?r] =>
      destruct (cg_stratum f s1 r) as [s2|] eqn:E2; [| discriminate] end. cbn [obind] in H.
    match type of H with context [head_tup ?C ?hs] =>
      destruct (head_tup C hs) as [run|] eqn:Er; [| discriminate] end. cbn [obind] in H.
    match type of H with context [all_some (map (lookup Cc) ?hs)] =>
      destruct (all_some (map (lookup Cc) hs)) as [Cs|] eqn:ECs; [| discriminate] end. cbn [obind] in H.
    match type of H with context [all_some (map (tyof ?C) ?hs)] =>
      destruct (all_some (map (tyof C) hs)) as [tss|] eqn:Etss; [| discriminate] end. cbn [obind] in H.
    injection H as <-. cbn [ms_g gs_ctx gs_defs gs_ng add_def].
    set (hs := dedup_rels (map head rs)) in *.
    split.
    + intros x Hx. apply fold_set_tab_out. rewrite map_fst_combine_seq. unfold hs. rewrite dedup_rels_in. exact Hx.
    + intros _ h Hh.
      assert (Hin : In h (map fst (combine hs (List.seq (S (S (gs_ng s))) (List.length hs))))).
      { rewrite map_fst_combine_seq. unfold hs. rewrite dedup_rels_in. exact Hh. }
      destruct (fold_set_tab_in _ (gs_ctx s) h Hin) as [i [Hi Ei]].
      exists i. split; [exact Ei |].
      destruct (in_combine_seq _ _ _ _ _ Hi) as [j [Ej ->]].
      destruct (all_some_nth_error _ _ _ _ _ ECs Ej) as [c [Lc ECj]].
      set (L0 := List.length (gs_defs s)).
      exists (L0 + 2 + j)%nat, (List.length hs), j, (L0 + 1)%nat.
      exists (XGlob (gs_ng s)), (glets (skipn (List.length (gs_defs s ++ [XIf (XGlob gv)
        (any_flag F (stratum_rels rs)) gtrue])) (gs_defs s2)) run), (map XGlob Cs), c.
      assert (Jn : (j < List.length hs)%nat) by (apply nth_error_Some; congruence).
      split; [rewrite Ng; unfold L0; lia |].
      split.
      { rewrite <- !app_assoc. replace (L0 + 2 + j)%nat with (List.length (gs_defs s) + (2 + j))%nat by (unfold L0; lia).
        rewrite nth_app_len. cbn [app nth_error Nat.add].
        rewrite nth_error_app1 by (unfold proj_defs; rewrite length_map, length_seq; exact Jn).
        unfold proj_defs. rewrite nth_error_map, (nth_error_seq' _ _ _ Jn). cbn [option_map Nat.add].
        rewrite Ng. unfold L0. do 3 f_equal. lia. }
      split.
      { rewrite <- !app_assoc. replace (L0 + 1)%nat with (List.length (gs_defs s) + 1)%nat by reflexivity.
        rewrite nth_app_len. reflexivity. }
      split; [rewrite nth_error_map, ECj; reflexivity |].
      rewrite <- !app_assoc. apply view_slot_app. exact (Vc h c (lookup_In _ _ _ Lc)).
  - destruct ms as [s F Cc gv]. unfold plain_stratum in H. cbn [ms_g ms_flags ms_cache ms_valid] in *.
    match type of H with context [cg_stratum ?f ?s1 ?r] =>
      destruct (cg_stratum f s1 r) as [s2|] eqn:E2; [| discriminate] end. cbn [obind] in H.
    injection H as <-. cbn [ms_g].
    split; [| intros D0; discriminate D0].
    intros x Hx. rewrite (cg_stratum_tab_frame _ _ _ _ E2 x Hx). reflexivity.
Qed.

Lemma wstrata_slots : forall fuel D ss ms ms' B nh, 0 < fuel -> wstrata fuel D ms ss = Some ms' -> wsi B ms ->
  strata_sep ss nh = true ->
  wsi B ms' /\ (exists more, gs_defs (ms_g ms') = gs_defs (ms_g ms) ++ more) /\ ms_cache ms' = ms_cache ms /\
  (forall x, ~ In x (flat_map heads ss) -> tabof (gs_ctx (ms_g ms')) x = tabof (gs_ctx (ms_g ms)) x) /\
  (forall rs h, In rs ss -> cacheable D rs = true -> In h (heads rs) ->
     exists g, tabof (gs_ctx (ms_g ms')) h = Some g /\ proj_slot B (gs_defs (ms_g ms')) g).
Proof.
  intros fuel D ss. induction ss as [|rs ss IH]; intros ms ms' B nh Hf H W Sep; cbn [wstrata] in H.
  - injection H as <-. split; [exact W |]. split; [exists []; rewrite app_nil_r; reflexivity |].
    split; [reflexivity |]. split; [reflexivity | intros rs h []].
  - destruct (wstratum fuel D ms rs) as [ms1|] eqn:E1; [| discriminate]. cbn [obind] in H.
    cbn [strata_sep] in Sep. apply andb_true_iff in Sep as [Sep Sep2]. apply andb_true_iff in Sep as [Sep1 _].
    destruct (wstratum_slots _ _ _ _ _ B Hf E1 W) as (W1 & [m1 Ed1] & Ec1 & Fr1 & Hd1).
    destruct (IH ms1 ms' B nh Hf H W1 Sep2) as (W2 & [m2 Ed2] & Ec2 & Fr2 & Hd2).
    split; [exact W2 |]. split; [exists (m1 ++ m2); rewrite Ed2, Ed1, app_assoc; reflexivity |].
    split; [rewrite Ec2; exact Ec1 |]. split.
    + intros x Hx. cbn [flat_map] in Hx. rewrite in_app_iff in Hx.
      rewrite (Fr2 x ltac:(tauto)). exact (Fr1 x ltac:(tauto)).
    + intros rs' h [<- | Hrs] Hc Hh.
      * destruct (Hd1 Hc h Hh) as [g [Eg Pg]]. exists g.
        assert (Later : ~ In h (flat_map heads ss)).
        { rewrite forallb_forall in Sep1. specialize (Sep1 h Hh). apply andb_true_iff in Sep1 as [N _].
          apply negb_true_iff in N. exact (mem_false_not_in _ _ N). }
        rewrite (Fr2 h Later). split; [exact Eg |]. rewrite Ed2. exact (proj_slot_app _ _ _ _ Pg).
      * exact (Hd2 rs' h Hrs Hc Hh).
Qed.

(** ** genw's next-state code *)

Lemma skip_next_slots : forall C gvalid F rs hs s acc s' nexts B,
  skip_next C gvalid F rs hs s acc = Some (s', nexts) ->
  gs_ng s = (B + List.length (gs_defs s))%nat ->
  Forall (fun x => proj_slot B (gs_defs s) (fst (fst x))) acc ->
  (forall h c i, In (h, (c, i)) hs -> view_slot B (gs_defs s) c) ->
  Forall (fun x => proj_slot B (gs_defs s') (fst (fst x))) nexts.
Proof.
  intros C gvalid F rs hs. induction hs as [|[h [c i]] hs IH]; intros s acc s' nexts B H Ng Acc Vh;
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
    eapply IH; [exact H | | | ].
    + cbn [add_def gs_defs gs_ng]. rewrite !length_app. cbn [List.length]. rewrite Ng.
      unfold proj_defs. rewrite length_map, length_seq. lia.
    + cbn [gs_defs]. rewrite Dfs. apply Forall_app. split.
      * eapply Forall_impl; [| exact Acc]. intros x Hx. rewrite <- app_assoc. exact (proj_slot_app _ _ _ _ Hx).
      * constructor; [| constructor]. cbn [fst].
        exists (L0 + 2)%nat, 3%nat, 0%nat, (L0 + 1)%nat, (XGlob (gs_ng s)),
          (glets (skipn (List.length (gs_defs (add_def s dn))) (gs_defs s2)) (XTup [XGlob gN; ad; dl])),
          [XGlob c; XNil; XNil], c.
        split; [cbn [add_def gs_ng]; rewrite Ng; unfold L0; lia |].
        split.
        { rewrite <- app_assoc. replace (L0 + 2)%nat with (List.length (gs_defs s) + 2)%nat by reflexivity.
          rewrite nth_app_len. cbn [app nth_error]. unfold proj_defs. cbn [List.seq map nth_error].
          cbn [add_def gs_ng]. rewrite Ng. unfold L0. do 3 f_equal. lia. }
        split.
        { rewrite <- app_assoc. replace (L0 + 1)%nat with (List.length (gs_defs s) + 1)%nat by reflexivity.
          rewrite nth_app_len. reflexivity. }
        split; [reflexivity |].
        rewrite <- !app_assoc. apply view_slot_app. exact (Vh h c i (or_introl eq_refl)).
    + intros h' c' i' Hin. cbn [gs_defs]. rewrite Dfs, <- app_assoc. apply view_slot_app.
      exact (Vh h' c' i' (or_intror Hin)).
Qed.

(** ** genw's next tables *)

Lemma in_seq_add : forall a n x, In x (List.seq a n) -> exists i, x = (a + i)%nat /\ (i < n)%nat.
Proof. intros a n x H. apply in_seq in H. exists (x - a)%nat. split; lia. Qed.

Theorem genw_tables_slots : forall fuel p g, genw fuel p = Some g ->
  exists es gl, gp_main (gk_step g) = XTup (es ++ map XGlob gl) /\
    List.length gl = List.length (gk_states g) /\
    Forall (tab_slot (List.length (gk_rels g) + List.length (gk_states g)) (gp_defs (gk_step g))) gl.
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
  (* the initial state: the views at [n + j] *)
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
  destruct (wstrata_slots _ _ _ _ _ B [] Hf E1 W0 Hsep) as ([Ng1 Vc1] & [m1 Ed1] & Ec1 & _ & Hd1).
  destruct (skip_next_ok _ _ _ _ _ _ _ _ _ E2) as [ds2 [tl [Ed2 [En2 [Ectx2 [Hn [Ltl _]]]]]]].
  cbn [app] in Hn. subst nexts.
  assert (Ng2 : gs_ng s2 = (B + List.length (gs_defs s2))%nat) by (rewrite En2, Ed2, Ng1, length_app; lia).
  pose proof (skip_next_slots _ _ _ _ _ _ _ _ _ B E2 Ng1 (Forall_nil _)) as Sl.
  match type of Sl with (forall h c i, In (h, (c, i)) ?hs -> _) -> _ =>
    assert (Vh : forall h c i, In (h, (c, i)) hs -> view_slot B (gs_defs (ms_g ms1)) c) end.
  { intros h c i Hin. apply in_combine_r in Hin. apply in_combine_l in Hin.
    destruct (in_seq_add _ _ _ Hin) as [j [-> Hj]].
    rewrite Ed1. apply view_slot_app.
    exists (n + j)%nat, (n + j)%nat. split; [rewrite EB; lia |].
    unfold ms0. cbn [ms_g gs_defs].
    rewrite (nth_app_len' _ _ _ _ Lenc). rewrite nth_error_app1 by (rewrite length_map, length_seq; lia).
    rewrite nth_error_map, nth_error_seq' by lia. reflexivity. }
  specialize (Sl Vh).
  exists (map (fun tt => dec_table (fst tt) (snd tt)) outt
            ++ (map (fun x => XGlob (snd (fst x))) tl ++ nils (S m))
            ++ (map (fun x => XGlob (snd x)) tl ++ nils (S m))).
  exists (map (fun x => fst (fst x)) tl ++ hT ++ [gs_ng s2]). split; [| split].
  - rewrite !map_app, map_map, <- !app_assoc. reflexivity.
  - rewrite !length_app, length_map, Ltl, !length_combine, length_seq.
    rewrite (all_some_length' _ _ _ Es), (all_some_length' _ _ _ EhT), wnames_length. cbn. repeat rewrite PeanoNat.Nat.min_id.
    unfold rel in *. lia.
  - fold B. apply Forall_app. split; [| apply Forall_app; split].
    + rewrite Forall_map. eapply Forall_impl; [| exact Sl]. intros x Hx. right. exact (proj_slot_app _ _ _ _ Hx).
    + apply Forall_forall. intros gh Hgh. apply In_nth_error in Hgh as [i Ei].
      assert (Hi : (i < List.length (wheads p))%nat).
      { rewrite <- (all_some_length' _ _ _ EhT). apply nth_error_Some. congruence. }
      destruct (nth_error (wheads p) i) as [h|] eqn:Ehi; [| apply nth_error_None in Ehi; lia].
      destruct (all_some_nth_error _ _ _ _ _ EhT Ehi) as [g' [Etab Eg']]. rewrite Ei in Eg'. injection Eg' as <-.
      rewrite Ectx2 in Etab.
      pose proof (nth_error_In _ _ Ehi) as Hh. unfold wheads in Hh. apply in_flat_map in Hh as [rs [Hrs Hh]].
      destruct (cacheable (decls p) rs) eqn:Ec; [| destruct Hh].
      rewrite dedup_rels_in in Hh.
      destruct (Hd1 rs h Hrs Ec Hh) as [g [Eg Pg]]. rewrite Etab in Eg. injection Eg as <-.
      right. rewrite Ed2. exact (proj_slot_app _ _ _ _ (proj_slot_app _ _ _ _ Pg)).
    + constructor; [| constructor]. left.
      exists (List.length (gs_defs s2)). eexists. split; [exact Ng2 |].
      rewrite nth_error_app2 by lia. rewrite Nat.sub_diag. reflexivity.
Qed.

Timeout 300 Print Assumptions genw_tables_slots.

(** ** The plan's next tables are arrays *)

Theorem step_tables_arrays_w : forall L, (forall ats rt f, pl_inst L PArr ats = Some (rt, f) -> exists te, rt = YA te) ->
  forall q p, step_pre_w L q -> plan_static L q p -> forallb isYA (cp_tgs p) = true.
Proof.
  intros L Arr q p Pre Static.
  pose proof Pre as (Gen & _ & _ & [[Cinv _] _] & _ & Enc & _ & _ & _ & state & inputs & Rep & Facts).
  apply genwx_genw in Gen.
  pose proof (pre_w_states_length L q Pre) as States.
  assert (Inputs : List.length (si_ins q) = List.length (gk_rels (si_gc q))).
  { rewrite (encode_rels_length _ _ _ _ Enc), Facts, length_split_rels. reflexivity. }
  destruct (genw_tables_slots _ _ _ Gen) as (es & gl & MainG & Lgl & Slots).
  pose proof Static as (_ & _ & _ & _ & Main & Tail & Tabs & _ & _ & _ & _ & _ & Defs & _ & _ & _ & _ & _ & _ & Code & _).
  pose proof Code as (_ & Input & tc & cc & cx & mk & cr & kr & c3 & c4 & epi & c5 & te & c6 & c7 & c8 & c9 & c10 &
    Ec & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Tg & _ & Ltc & _).
  assert (Tables : cp_tables p = map XGlob gl).
  { rewrite MainG in Main. injection Main as Main.
    symmetry. eapply equal_app_suffix; [exact Main |].
    rewrite length_map, Lgl, States, <- Ltc.
    exact (cexps_length _ _ _ _ _ _ _ _ _ Ec). }
  assert (LG : List.length (cp_Gi p ++ cp_Gt p) =
    (List.length (gk_rels (si_gc q)) + List.length (gk_states (si_gc q)))%nat).
  { destruct (in_globals_static _ _ _ _ _ _ Input) as [_ [Li _]].
    destruct (tab_globals_static _ _ _ _ _ _ Tabs) as [_ [Lt _]].
    rewrite length_app, Li, Lt, Inputs, States. reflexivity. }
  destruct (plan_tables_checked _ _ _ Static) as [Checked _].
  rewrite Tg. apply forallb_forall. intros ty Hty.
  apply In_nth_error in Hty as [j Ej].
  assert (J : (j < List.length (si_sts q))%nat) by (rewrite <- Ltc; apply nth_error_Some; congruence).
  destruct (nth_error (si_sts q) j) as [tys|] eqn:Etys; [| apply nth_error_None in Etys; lia].
  assert (Tty : ty = YA (tab_ty tys) \/ ty = YRef (tab_ty tys)).
  { eapply tab_type_ok_nth; [exact Checked | rewrite Tg; exact Ltc | rewrite Tg; exact Ej | exact Etys]. }
  rewrite Tables in Ec.
  assert (Jg : (j < List.length gl)%nat) by (rewrite Lgl, States; exact J).
  destruct (nth_error gl j) as [gj|] eqn:Egj; [| apply nth_error_None in Egj; lia].
  destruct (cexps_nth_glob L _ _ _ _ _ _ _ _ j gj Ec ltac:(rewrite nth_error_map, Egj; reflexivity))
    as (t & k & Egt & Etj). rewrite Ej in Etj. injection Etj as <-.
  rewrite Forall_forall in Slots. specialize (Slots gj (nth_error_In _ _ Egj)). rewrite <- LG in Slots.
  destruct (tab_slot_type L Arr _ _ _ _ _ _ _ _ _ _ Defs Slots Egt) as [-> | [te0 ->]]; [| reflexivity].
  destruct Tty; discriminate.
Qed.

Timeout 300 Print Assumptions step_tables_arrays_w.
