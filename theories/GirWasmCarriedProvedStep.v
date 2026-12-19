(** * The carried step under [proved_lib]: no state relation compiles

    genh's step definitions start with one entry per relation ([encs]).
    A state relation's entry merges the carried table read as a list,
    [XPrim PToList [XGlob c]]; [proved_lib] has no [PToList] instance (the
    carried table global is a [YRef], never [YBot]), so [cdefs] fails.
    Hence [step_pre proved_lib q] forces [si_sts q = []]: the proved
    library's carried step has no table, and every theorem specialized to
    it covers state-free programs only. (Making it cover stateful programs
    needs library instances for [PToList] and for merges/arrays of the
    generator's typed nil, [YL YBot].) *)
From Stdlib Require Import ZArith NArith List Bool Lia String.
From OC Require Import Types Order Expr Rules Plan Gir GirGen GirProof GirInPlace GirCarried
  WasmSub WasmCodec GirWasm WasmLib GirWasmProof GirWasmWrites GirWasmTick GirWasmCarried
  GirWasmCarriedOwn GirWasmCarriedStep.
Import ListNotations.
Set Default Timeout 20.

(** genh's [encs] entry for relation [fst ir] (input slot [snd ir]). *)
Definition enc_def (tys : list (rel * list ty)) (cidx : list (rel * nat)) (ir : rel * nat) : ge :=
  match lookup tys (fst ir) with
  | Some ts =>
      match lookup cidx (fst ir) with
      | Some c => XMatchL (XGlob (snd ir)) (XGlob c)
                    (XPrim PArr [XPrim (PMergeRows ts) [XPrim PToList [XGlob c]; GirGen.enc_rows (snd ir) ts]])
      | None => XPrim PArr [GirGen.enc_rows (snd ir) ts]
      end
  | None => XBail
  end.

(** The step's definitions start with [encs]. *)
Lemma genh_encs : forall fuel p g, genh fuel p = Some g ->
  exists tys ds,
    all_some (map (fun r => option_map (fun ts => (r, ts)) (cols (decls p) r)) (rsort (map rname (decls p)))) = Some tys /\
    gp_defs (gk_step g) =
      map (enc_def tys (combine (states_of p)
             (List.seq (List.length (rsort (map rname (decls p)))) (List.length (states_of p)))))
        (combine (rsort (map rname (decls p))) (List.seq 0 (List.length (rsort (map rname (decls p)))))) ++ ds /\
    gk_rels g = rsort (map rname (decls p)) /\ gk_states g = states_of p.
Proof.
  intros fuel p g H. unfold genh, genh_b in H; change (cgh_next_b true) with cgh_next in H.
  destruct (negb (wf_prog p && rstrict (rsort (map rname (decls p))) && Nat.ltb 0 fuel)) eqn:Ok; [discriminate |].
  assert (Fuel : (0 < fuel)%nat).
  { apply negb_false_iff in Ok. apply andb_true_iff in Ok as [_ Ok]. apply Nat.ltb_lt in Ok. exact Ok. }
  destruct (all_some (map (fun r => option_map (fun ts => (r, ts)) (cols (decls p) r))
    (rsort (map rname (decls p))))) as [tys|] eqn:Etys; [| discriminate]. cbn [obind] in H.
  match type of H with context [all_some (map (lookup tys) ?st)] =>
    destruct (all_some (map (lookup tys) st)) as [stys|]; [| discriminate] end.
  cbn [obind] in H.
  match type of H with context [all_some (map (lookup ?ridx) ?st)] =>
    destruct (all_some (map (lookup ridx) st)) as [sins|]; [| discriminate] end.
  cbn [obind] in H.
  match type of H with context [cg_strata ?f ?s0 ?ss] =>
    destruct (cg_strata f s0 ss) as [s1|] eqn:Estr; [| discriminate] end.
  cbn [obind] in H.
  match type of H with context [cgh_next ?C ?rs ?hs s1 []] =>
    destruct (cgh_next C rs hs s1 []) as [[s2 nexts]|] eqn:Enext; [| discriminate] end.
  cbn [obind] in H.
  match type of H with context [all_some ?outl] =>
    destruct (all_some outl) as [outt|]; [| discriminate] end.
  cbn [obind] in H. injection H as <-.
  destruct (cg_strata_ok _ _ _ _ Fuel Estr) as [ds1 [E1 _]].
  destruct (cgh_next_ok _ _ _ _ _ _ _ Enext) as [ds2 [tl [E2 _]]].
  exists tys, (ds1 ++ ds2). split; [reflexivity |].
  cbn [gk_step gp_defs gk_rels gk_states]. split; [| split; reflexivity].
  rewrite E2, E1. cbn [gs_defs]. rewrite app_assoc. reflexivity.
Qed.

Lemma all_some_pairs_lookup : forall (f : rel -> option (list ty)) R tys r,
  all_some (map (fun r => option_map (fun ts => (r, ts)) (f r)) R) = Some tys -> In r R ->
  exists ts, lookup tys r = Some ts.
Proof.
  intros f R. induction R as [|x R IH]; intros tys r H Hr; [destruct Hr |].
  cbn [map all_some] in H. destruct (f x) as [tx|]; cbn [option_map] in H; [| discriminate].
  destruct (all_some (map (fun r => option_map (fun ts => (r, ts)) (f r)) R)) as [tys'|] eqn:E; [| discriminate].
  injection H as <-. cbn [lookup]. destruct (String.eqb r x) eqn:Ex; [eexists; reflexivity |].
  destruct Hr as [-> | Hr]; [rewrite String.eqb_refl in Ex; discriminate |].
  exact (IH tys' r eq_refl Hr).
Qed.

Lemma length_split_rels : forall rs d, List.length (split_rels rs d) = List.length rs.
Proof.
  induction rs as [|r rs IH]; intros d; [reflexivity |]. cbn [split_rels].
  destruct (take_rel r d) as [a d']. cbn [List.length]. rewrite IH. reflexivity.
Qed.

Lemma enc_rels_at_length : forall ss fs a x, enc_rels_at ss fs a = Some x -> List.length ss = List.length fs.
Proof.
  induction ss as [|s ss IH]; intros [|f fs] a x H; cbn [enc_rels_at] in H; try discriminate; [reflexivity |].
  destruct (encode_facts s f a) as [[img h]|]; [| discriminate].
  destruct (enc_rels_at ss fs (a + List.length img)) as [[imgs hs]|] eqn:E; [| discriminate].
  cbn [List.length]. f_equal. exact (IH _ _ _ E).
Qed.

Lemma encode_rels_length : forall ss fs b img, encode_rels ss fs b = Some img -> List.length ss = List.length fs.
Proof.
  intros ss fs b img H. unfold encode_rels in H.
  destruct (enc_rels_at ss fs (b + 8 * List.length ss)) as [[imgs hs]|] eqn:E; [| discriminate].
  exact (enc_rels_at_length _ _ _ _ E).
Qed.

(** Every definition [cdefs] compiles, in the context of the ones before it. *)
Lemma cdefs_nth : forall L db ds Gs c Gs' code c' i d,
  cdefs L db Gs ds c = Some (Gs', code, c') -> nth_error ds i = Some d ->
  exists Gx ci r, cexp L db (Gs ++ Gx) [] d ci = Some r.
Proof.
  intros L db ds. induction ds as [|d0 ds IH]; intros Gs c Gs' code c' i d H Hi; [destruct i; discriminate |].
  cbn [cdefs] in H. destruct (cexp L db Gs [] d0 c) as [[[t cd] c1]|] eqn:E0; [| discriminate].
  destruct (fresh t c1) as [k c2].
  destruct (cdefs L db (Gs ++ [(t, k)]) ds c2) as [[[Gs2 codes] c3]|] eqn:E2; [| discriminate].
  destruct i as [|i]; cbn [nth_error] in Hi.
  - injection Hi as <-. exists [], c. rewrite app_nil_r. eexists. exact E0.
  - destruct (IH _ _ _ _ _ i d E2 Hi) as (Gx & ci & r & Er).
    exists ([(t, k)] ++ Gx), ci, r. rewrite app_assoc. exact Er.
Qed.

(** [proved_lib] has no [PToList] instance, on a table or anything but [YBot]. *)
Lemma cprim_toList_none : forall t c, t <> YBot -> cprim proved_lib PToList [t] c = None.
Proof.
  intros t c Ht. destruct t; try (exfalso; apply Ht; reflexivity); reflexivity.
Qed.

Lemma cexp_toList_glob_none : forall db Gs Rs n tn yn c, nth_error Gs n = Some (tn, yn) -> tn <> YBot ->
  cexp proved_lib db Gs Rs (XPrim PToList [XGlob n]) c = None.
Proof.
  intros db Gs Rs n tn yn c En Ht.
  rewrite (cexp_prim_gen proved_lib db Gs Rs PToList [XGlob n] c) by (intros a b [E _]; discriminate).
  rewrite cexps_cons. cbn [cexp]. rewrite En. cbn beta iota.
  rewrite cexps_nil. cbn beta iota.
  rewrite cprim_toList_none by exact Ht. reflexivity.
Qed.

Lemma cexp_prim_first_none : forall L db Gs Rs p e es c,
  (forall a b, ~ (p = PBin OConcat /\ e :: es = [a; b])) ->
  cexp L db Gs Rs e c = None -> cexp L db Gs Rs (XPrim p (e :: es)) c = None.
Proof.
  intros L db Gs Rs p e es c Hp He. rewrite (cexp_prim_gen L db Gs Rs p (e :: es) c Hp).
  rewrite cexps_cons, He. reflexivity.
Qed.

Lemma cexp_matchl_none : forall L db Gs Rs l n0 c0 c tl cl c1,
  cexp L db Gs Rs l c = Some (tl, cl, c1) -> tl <> YBot ->
  (forall Rs' c', cexp L db Gs Rs' c0 c' = None) ->
  cexp L db Gs Rs (XMatchL l n0 c0) c = None.
Proof.
  intros L db Gs Rs l n0 c0 c tl cl c1 El Htl Hc. cbn [cexp]. rewrite El. cbn beta iota.
  destruct tl; try (exfalso; apply Htl; reflexivity); try reflexivity;
    repeat match goal with
    | |- context [cexp L db Gs ?R c0 ?x] => rewrite (Hc R x)
    | |- context [fresh_vt ?t ?x] => destruct (fresh_vt t x)
    | |- context [fresh ?t ?x] => destruct (fresh t x)
    | |- context [match cexp ?L' ?db' ?G ?R ?e ?x with _ => _ end] =>
        destruct (cexp L' db' G R e x) as [[[? ?] ?]|]
    end; reflexivity.
Qed.

(** A state relation's [encs] entry never compiles under [proved_lib]. *)
Lemma cexp_state_enc_none : forall db Gs Rs c i0 n ts e x y tn yn,
  nth_error Gs i0 = Some (x, y) -> x <> YBot -> nth_error Gs n = Some (tn, yn) -> tn <> YBot ->
  cexp proved_lib db Gs Rs (XMatchL (XGlob i0) (XGlob n)
    (XPrim PArr [XPrim (PMergeRows ts) [XPrim PToList [XGlob n]; e]])) c = None.
Proof.
  intros db Gs Rs c i0 n ts e x y tn yn Ei Hx En Ht.
  apply (cexp_matchl_none proved_lib db Gs Rs (XGlob i0) (XGlob n) _ c x (get_vars y (nflat x)) c).
  - cbn [cexp]. rewrite Ei. reflexivity.
  - exact Hx.
  - intros Rs' c'. apply cexp_prim_first_none; [intros a b [E _]; discriminate |].
    apply cexp_prim_first_none; [intros a b [E _]; discriminate |].
    exact (cexp_toList_glob_none db Gs Rs' n tn yn c' En Ht).
Qed.

(** Under [proved_lib], a compiled carried step has no table. *)
Theorem proved_step_stateless : forall q p,
  step_pre proved_lib q -> plan_static proved_lib q p -> si_sts q = [].
Proof.
  intros q p Pre Static.
  destruct Pre as (Gen & _ & _ & [[C _] _] & _ & Enc & _ & _ & _ & state & inputs & Rep & Facts).
  destruct C as (hp & g1 & g' & _ & _ & _ & _ & Len & _).
  destruct Rep as [LenS _]. rewrite length_map in LenS.
  pose proof Static as (_ & _ & _ & _ & _ & _ & Tabs & _ & _ & _ & _ & _ & Defs & _ & _ & _ & _ & _ & _ & Code & _).
  destruct Code as (_ & Input & _).
  unfold genh_checked_b in Gen. destruct (genh_b true (si_fuel q) (si_prog q)) as [g|] eqn:Eg; [| discriminate].
  match type of Gen with (if ?b then _ else _) = _ => destruct b; [| discriminate] end.
  injection Gen as Eg'. subst g.
  destruct (genh_encs _ _ _ Eg) as (tys & ds & Etys & Edefs & Erels & Estates).
  assert (Hst : forall r, In r (states_of (si_prog q)) -> In r (rsort (map rname (decls (si_prog q))))).
  { intros r Hin. unfold states_of in Hin. apply filter_In in Hin as [Hin _]. exact Hin. }
  set (R := rsort (map rname (decls (si_prog q)))) in *.
  destruct (si_sts q) as [|t0 sts'] eqn:Es; [reflexivity | exfalso].
  destruct (states_of (si_prog q)) as [|r0 S'] eqn:ES; [cbn [List.length] in Len, LenS; lia |].
  assert (Hr0 : In r0 R) by (apply Hst; left; reflexivity).
  destruct (In_nth_error R r0 Hr0) as [i0 Ei0].
  assert (Li0 : (i0 < List.length R)%nat) by (apply nth_error_Some; congruence).
  destruct (all_some_pairs_lookup _ R tys r0 Etys Hr0) as [ts Ets].
  (* the entry of r0 *)
  set (cidx := combine (r0 :: S') (List.seq (List.length R) (List.length (r0 :: S')))) in *.
  assert (Ec : lookup cidx r0 = Some (List.length R)).
  { unfold cidx. cbn [List.length List.seq combine lookup]. rewrite String.eqb_refl. reflexivity. }
  assert (Ed : nth_error (gp_defs (gk_step (si_gc q))) i0 = Some
    (XMatchL (XGlob i0) (XGlob (List.length R))
      (XPrim PArr [XPrim (PMergeRows ts) [XPrim PToList [XGlob (List.length R)]; GirGen.enc_rows i0 ts]]))).
  { rewrite Edefs, nth_error_app1 by (rewrite length_map, length_combine, length_seq; lia).
    rewrite nth_error_map.
    rewrite (nth_error_combine' R (List.seq 0 (List.length R)) i0 r0 i0 Ei0) by (rewrite nth_error_seq' by exact Li0; reflexivity).
    cbn [option_map]. unfold enc_def. cbn [fst snd]. rewrite Ets. fold cidx. rewrite Ec. reflexivity. }
  destruct (cdefs_nth _ _ _ _ _ _ _ _ _ _ Defs Ed) as (Gx & ci & r & Er).
  (* the globals: the inputs, then the carried tables *)
  destruct (in_globals_static _ _ _ _ _ _ Input) as [_ [LGi NGi]].
  destruct (tab_globals_static _ _ _ _ _ _ Tabs) as [_ [LGt NGt]].
  assert (Lins : List.length (si_ins q) = List.length R).
  { rewrite (encode_rels_length _ _ _ _ Enc), Facts, length_split_rels, Erels. reflexivity. }
  destruct (nth_error (si_ins q) i0) as [tyi|] eqn:Eti.
  2: { apply nth_error_None in Eti. lia. }
  pose proof (NGi i0 tyi Eti) as Gi0.
  pose proof (NGt 0%nat t0 eq_refl) as Gt0.
  assert (E1 : nth_error ((cp_Gi p ++ cp_Gt p) ++ Gx) i0 = nth_error (cp_Gi p) i0).
  { rewrite <- app_assoc. apply nth_error_app1. lia. }
  rewrite Gi0 in E1.
  assert (E2 : nth_error ((cp_Gi p ++ cp_Gt p) ++ Gx) (List.length R) = nth_error (cp_Gt p) 0).
  { rewrite <- app_assoc, nth_error_app2 by lia. rewrite LGi, Lins, Nat.sub_diag.
    apply nth_error_app1. rewrite LGt. cbn [List.length]. lia. }
  rewrite Gt0 in E2.
  rewrite (cexp_state_enc_none _ _ _ _ _ _ _ _ _ _ _ _ E1 ltac:(discriminate) E2 ltac:(discriminate)) in Er.
  discriminate.
Qed.

Timeout 300 Print Assumptions genh_encs.
Timeout 300 Print Assumptions cdefs_nth.
Timeout 300 Print Assumptions cexp_state_enc_none.
Timeout 300 Print Assumptions proved_step_stateless.
