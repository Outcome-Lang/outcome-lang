(** * Correctness of the carried-state code (M4)

    [GirGen.genc] keeps the state between ticks as the generated code's own
    tables. [crep p tabs s]: the tables [tabs] stand for the state [s] (one
    sorted table per state relation, its rows exactly the relation's facts).
    From such tables, a tick through the generated step program that
    returns gives [tick]'s outputs, next tables that stand for [tick]'s next
    state, and exactly the facts the state gained and lost
    ([genc_tick_spec]); loading a state gives tables that stand for it
    ([genc_load_spec]), and dumping tables gives the state they stand for
    ([genc_dump_spec]). *)

From Stdlib Require Import ZArith String List Bool Lia Sorting.Sorted.
From OC Require Import Types Order Expr Rules Safety Plan IncrProof Gir GirFacts GirGen GirProof.
Import ListNotations.

Local Notation "'do' x <- a ; b" := (obind a (fun x => b))
  (at level 200, x name, a at level 100, b at level 200).

(** ** The representation *)

Definition states_of (p : prog) : list rel :=
  filter (fun r => match grole_of (decls p) r with Some State => true | _ => false end) (rsort (map rname (decls p))).

Definition crep (p : prog) (tabs : ctabs) (s : db) : Prop :=
  length tabs = length (states_of p) /\ StronglySorted flt s /\ (forall f, In f s -> In (fst f) (states_of p)) /\
  forall j r, nth_error (states_of p) j = Some r ->
    exists gs ts, nth_error tabs j = Some (GA gs) /\ cols (decls p) r = Some ts /\
      all_some (map row_args gs) = Some (rel_args r s) /\ Forall (fun vs => length vs = length ts) (rel_args r s).

(** ** Copy rules *)

Lemma copy_of_head : forall r x n, copy_of r = Some (x, n) -> x = head r.
Proof.
  intros r x n H. unfold copy_of in H. destruct (ragg r); [discriminate |].
  destruct (body r) as [|[R ps| | | |] [|l ls]]; try discriminate.
  destruct (pvars ps); [| discriminate]. destruct (evars (head_args r)); [| discriminate].
  match type of H with context [if ?c then _ else _] => destruct c eqn:E end; [| discriminate].
  injection H as <- _. apply andb_true_iff in E as [E _]. apply andb_true_iff in E as [E _].
  apply String.eqb_eq in E. symmetry. exact E.
Qed.

Lemma copy_n_out : forall m r d, copy_n m r = true ->
  forall f, In f (rule_out d r) <-> In f d /\ fst f = head r /\ length (snd f) = m.
Proof.
  intros m r d H f. unfold copy_n in H. destruct (copy_of r) as [[x n]|] eqn:E; [| discriminate].
  apply PeanoNat.Nat.eqb_eq in H. subst n. pose proof (copy_of_head r x m E) as Hx. subst x.
  unfold rule_out. rewrite E. unfold copy_out. rewrite filter_rel_eq, filter_In, andb_true_iff, String.eqb_eq, PeanoNat.Nat.eqb_eq.
  tauto.
Qed.

(** ** Encoding the inputs, with the carried tables *)

Lemma enc_rows_ok : forall G rho i ts rows v, nth_error G i = Some (raw_rows rows) ->
  geval G rho (enc_rows i ts) = Some v ->
  exists gs, v = GL gs /\ all_some (map row_args gs) = Some rows /\ Forall (fun vs => length vs = length ts) rows.
Proof.
  intros G rho i ts rows v Hi Hg. unfold enc_rows in Hg. rewrite geval_foldr in Hg. cbn [geval] in Hg.
  rewrite Hi in Hg. unfold raw_rows in Hg. clear Hi.
  revert v Hg. induction rows as [|vs rows IH]; intros v Hf; cbn in Hf.
  - injection Hf as <-. exists []. split; [reflexivity |]. split; [reflexivity | constructor].
  - destruct (foldr_go G rho _ (GL []) (map (fun vs => GL (map GRaw vs)) rows)) as [a|] eqn:Ea; [| discriminate].
    destruct (IH a eq_refl) as [gs [-> [Hr Hl]]].
    rewrite raws_map in Hf.
    destruct (row_enc ts vs) as [g|] eqn:Er; [| discriminate]. cbn in Hf. injection Hf as <-.
    exists (GT g :: gs). split; [reflexivity |]. cbn. rewrite (row_enc_decs _ _ _ Er), Hr. split; [reflexivity |].
    constructor; [exact (proj2 (row_enc_length _ _ _ Er)) | exact Hl].
Qed.

(** The rows of [r] in [add_facts inputs s]: those of the inputs and of [s]. *)
Lemma rel_args_add : forall r inputs s vs,
  In vs (rel_args r (add_facts inputs s)) <-> In vs (rel_args r (norm inputs)) \/ In vs (rel_args r s).
Proof.
  intros r inputs s vs. rewrite !rel_args_slice, !in_slice. split.
  - intros H. apply in_add_facts in H as [H | H]; [left; apply (proj1 (norm_spec inputs)), H | right; exact H].
  - intros [H | H]; [apply add_facts_in, (proj1 (norm_spec inputs)), H | apply add_facts_keep, H].
Qed.

Lemma rel_args_sorted : forall r d, StronglySorted flt d -> StronglySorted rlt (rel_args r d).
Proof. intros r d S. rewrite rel_args_slice. apply slice_sorted, S. Qed.

(** Native rows standing for two sorted row lists: their merge stands for
    the sorted union. *)
Lemma merge_rows_ok : forall a b va vb, all_some (map row_args a) = Some va -> all_some (map row_args b) = Some vb ->
  StronglySorted rlt va -> StronglySorted rlt vb ->
  exists vm, all_some (map row_args (gmerge row_cmp a b)) = Some vm /\ StronglySorted rlt vm /\
    forall vs, In vs vm <-> In vs va \/ In vs vb.
Proof.
  intros a b va vb Ha Hb Sa Sb.
  pose proof (good_rows a va Ha) as Ga. pose proof (good_rows b vb Hb) as Gb.
  pose proof (rows_native_sorted a va Ha Sa) as Na. pose proof (rows_native_sorted b vb Hb Sb) as Nb.
  assert (Im : forall g, In g (gmerge row_cmp a b) <-> In g a \/ In g b)
    by exact (gmerge_in row_cmp good_row row_cmp_heq a b Ga Gb).
  assert (Gm : Forall good_row (gmerge row_cmp a b)).
  { apply Forall_forall. intros g Hg. apply Im in Hg as [Hg | Hg];
      [exact (proj1 (Forall_forall _ _) Ga g Hg) | exact (proj1 (Forall_forall _ _) Gb g Hg)]. }
  destruct (decoded_exists _ Gm) as [vm Hm]. exists vm. split; [exact Hm |]. split.
  - apply (rows_decoded_sorted _ vm Hm).
    exact (gmerge_sorted row_cmp good_row row_cmp_heq row_cmp_hanti row_cmp_htrans a b Ga Gb Na Nb).
  - intros vs. rewrite (decoded_in _ vm vs Hm), (decoded_in a va vs Ha), (decoded_in b vb vs Hb). split.
    + intros [g [Hg Rg]]. apply Im in Hg as [Hg | Hg]; [left | right]; exists g; auto.
    + intros [[g [Hg Rg]] | [g [Hg Rg]]]; exists g; (split; [apply Im | exact Rg]); auto.
Qed.

(** The encoding definition of one relation, as [genc] builds it. *)
Definition enc_c (tys : list (rel * list ty)) (cidx : list (rel * nat)) (ir : rel * nat) : ge :=
  match lookup tys (fst ir) with
  | Some ts =>
      match lookup cidx (fst ir) with
      | Some c => XMatchL (XGlob (snd ir)) (XGlob c)
                    (XPrim PArr [XPrim (PMergeRows ts) [XPrim PToList [XGlob c]; enc_rows (snd ir) ts]])
      | None => XPrim PArr [enc_rows (snd ir) ts]
      end
  | None => XBail
  end.

Lemma enc_c_ok : forall G tys cidx r i inputs s g,
  StronglySorted flt s -> nth_error G i = Some (raw_rows (rel_args r (norm inputs))) ->
  (forall c, lookup cidx r = Some c -> exists gs ts, nth_error G c = Some (GA gs) /\ lookup tys r = Some ts /\
       all_some (map row_args gs) = Some (rel_args r s) /\ Forall (fun vs => length vs = length ts) (rel_args r s)) ->
  (lookup cidx r = None -> rel_args r s = []) ->
  geval G [] (enc_c tys cidx (r, i)) = Some g ->
  exists gs ts, g = GA gs /\ lookup tys r = Some ts /\ all_some (map row_args gs) = Some (rel_args r (add_facts inputs s)) /\
    Forall (fun vs => length vs = length ts) (rel_args r (add_facts inputs s)).
Proof.
  intros G tys cidx r i inputs s g Ss Hi Hc Hn Hg. unfold enc_c in Hg. cbn [fst snd] in Hg.
  destruct (lookup tys r) as [ts|] eqn:Hts; [| discriminate].
  set (d0 := add_facts inputs s).
  assert (Sd0 : StronglySorted flt d0) by (apply add_facts_sorted, Ss).
  assert (Sin : StronglySorted flt (norm inputs)) by exact (proj2 (norm_spec inputs)).
  destruct (lookup cidx r) as [c|] eqn:Ec.
  - destruct (Hc c eq_refl) as [gc [ts' [HGc [Hts' [Hgc Lc]]]]]. injection Hts' as <-.
    rewrite geval_matchl in Hg. cbn [geval] in Hg. rewrite Hi in Hg. unfold raw_rows in Hg.
    destruct (rel_args r (norm inputs)) as [|vs0 rest] eqn:Er.
    + cbn [map] in Hg. rewrite HGc in Hg. injection Hg as <-. exists gc, ts. split; [reflexivity |]. split; [first [exact Hts | reflexivity] |].
      assert (E : rel_args r d0 = rel_args r s).
      { apply rlt_unique; [apply rel_args_sorted, Sd0 | apply rel_args_sorted, Ss |].
        intros vs. unfold d0. rewrite rel_args_add, Er. cbn. tauto. }
      rewrite E. auto.
    + cbn [map] in Hg. repeat (rewrite geval_prim in Hg; cbn [gevals] in Hg).
      cbn [geval nth_error] in Hg. rewrite HGc in Hg. cbn [prim_sem] in Hg.
      destruct (geval G (GL (map GRaw vs0) :: GL (map (fun vs => GL (map GRaw vs)) rest) :: []) (enc_rows i ts))
        as [ve|] eqn:Ee; [| discriminate].
      destruct (enc_rows_ok G _ i ts (vs0 :: rest) ve Hi Ee) as [gi [-> [Hgi Li]]].
      cbn [prim_sem] in Hg. injection Hg as <-.
      destruct (merge_rows_ok gc gi (rel_args r s) (vs0 :: rest) Hgc Hgi
                  (rel_args_sorted r s Ss) ltac:(rewrite <- Er; apply rel_args_sorted, Sin)) as [vm [Hvm [Svm Ivm]]].
      exists (gmerge row_cmp gc gi), ts. split; [reflexivity |]. split; [first [exact Hts | reflexivity] |].
      assert (E : vm = rel_args r d0).
      { apply rlt_unique; [exact Svm | apply rel_args_sorted, Sd0 |].
        intros vs. unfold d0. rewrite Ivm, rel_args_add, Er. tauto. }
      rewrite <- E. split; [exact Hvm |].
      apply Forall_forall. intros vs Hvs. rewrite E in Hvs. unfold d0 in Hvs. apply rel_args_add in Hvs as [Hvs | Hvs].
      * rewrite Er in Hvs. exact (proj1 (Forall_forall _ _) Li vs Hvs).
      * exact (proj1 (Forall_forall _ _) Lc vs Hvs).
  - rewrite geval_prim in Hg. cbn [gevals] in Hg.
    destruct (geval G [] (enc_rows i ts)) as [ve|] eqn:Ee; [| discriminate].
    destruct (enc_rows_ok G [] i ts _ ve Hi Ee) as [gi [-> [Hgi Li]]]. cbn [prim_sem] in Hg. injection Hg as <-.
    assert (E : rel_args r (norm inputs) = rel_args r d0).
    { apply rlt_unique; [apply rel_args_sorted, Sin | apply rel_args_sorted, Sd0 |].
      intros vs. unfold d0. rewrite rel_args_add, (Hn eq_refl). cbn. tauto. }
    exists gi, ts. split; [reflexivity |]. split; [first [exact Hts | reflexivity] |]. rewrite <- E. auto.
Qed.

(** The encoding definitions of relations [ps] (relation, input index), run in order. *)
Lemma encs_c_ok : forall (Gin : list gv) tys cidx inputs s (ps : list (rel * nat)) G G',
  StronglySorted flt s ->
  (forall r i, In (r, i) ps -> nth_error Gin i = Some (raw_rows (rel_args r (norm inputs)))) ->
  (forall r i c, In (r, i) ps -> lookup cidx r = Some c -> exists gs ts, nth_error Gin c = Some (GA gs) /\
       lookup tys r = Some ts /\ all_some (map row_args gs) = Some (rel_args r s) /\
       Forall (fun vs => length vs = length ts) (rel_args r s)) ->
  (forall r i, In (r, i) ps -> lookup cidx r = None -> rel_args r s = []) ->
  (exists acc, G = Gin ++ acc) ->
  run_defs G (map (enc_c tys cidx) ps) = Some G' ->
  exists tbls, G' = G ++ tbls /\ length tbls = length ps /\
    forall j r i, nth_error ps j = Some (r, i) -> exists gs ts, nth_error tbls j = Some (GA gs) /\ lookup tys r = Some ts /\
      all_some (map row_args gs) = Some (rel_args r (add_facts inputs s)) /\
      Forall (fun vs => length vs = length ts) (rel_args r (add_facts inputs s)).
Proof.
  intros Gin tys cidx inputs s ps. induction ps as [|[r i] ps IH]; intros G G' Ss Hin Hc Hn [acc HG] Hr; cbn in Hr.
  - injection Hr as <-. exists []. rewrite app_nil_r. split; [reflexivity |]. split; [reflexivity |].
    intros j r i Hj. destruct j; discriminate.
  - destruct (geval G [] (enc_c tys cidx (r, i))) as [g|] eqn:Hg; [| discriminate].
    assert (HGi : nth_error G i = Some (raw_rows (rel_args r (norm inputs)))).
    { subst G. apply nth_error_app_l, Hin. left. reflexivity. }
    assert (HGc : forall c, lookup cidx r = Some c -> exists gs ts, nth_error G c = Some (GA gs) /\ lookup tys r = Some ts /\
                    all_some (map row_args gs) = Some (rel_args r s) /\ Forall (fun vs => length vs = length ts) (rel_args r s)).
    { intros c Ec. destruct (Hc r i c (or_introl eq_refl) Ec) as [gs [ts [H1 H2]]]. exists gs, ts.
      split; [subst G; apply nth_error_app_l, H1 | exact H2]. }
    destruct (enc_c_ok G tys cidx r i inputs s g Ss HGi HGc (Hn r i (or_introl eq_refl)) Hg) as [gs [ts [-> [Hts Hgs]]]].
    assert (HGx : G ++ [GA gs] = Gin ++ (acc ++ [GA gs])) by (rewrite HG, <- app_assoc; reflexivity).
    destruct (IH (G ++ [GA gs]) G' Ss (fun r' i' H => Hin r' i' (or_intror H)) (fun r' i' c H => Hc r' i' c (or_intror H))
                (fun r' i' H => Hn r' i' (or_intror H)) (ex_intro _ (acc ++ [GA gs]) HGx) Hr) as [tbls [-> [Hlen Ht]]].
    exists (GA gs :: tbls). split; [rewrite <- app_assoc; reflexivity |]. split; [cbn; lia |].
    intros [|j] r' i' Hj; cbn in Hj.
    + injection Hj as <- <-. exists gs, ts. auto.
    + exact (Ht j r' i' Hj).
Qed.

(** ** The next state and its deltas *)

Lemma dec_rows_ok : forall G rho e ts gs v, geval G rho e = Some (GL gs) -> geval G rho (dec_rows e ts) = Some v ->
  exists vss, v = raw_rows vss /\ all_some (map row_args gs) = Some vss.
Proof.
  intros G rho e ts gs v He Hg. unfold dec_rows in Hg. rewrite geval_foldr, He in Hg. cbn [geval] in Hg. clear He.
  revert v Hg. induction gs as [|g gs IH]; intros v Hf; cbn in Hf.
  - injection Hf as <-. exists []. auto.
  - destruct (foldr_go G rho _ (GL []) gs) as [a|] eqn:Ea; [| discriminate].
    destruct (IH a eq_refl) as [vss [-> Hv]].
    destruct g as [| | | | l | | | | | |]; cbn in Hf; try discriminate.
    destruct (row_dec ts l) as [vs|] eqn:Ed; [| discriminate]. cbn in Hf. injection Hf as <-.
    exists (vs :: vss). split; [reflexivity |]. cbn. rewrite (row_dec_decs _ _ _ Ed), Hv. reflexivity.
Qed.

Lemma minus_rows_ok : forall a b va vb, all_some (map row_args a) = Some va -> all_some (map row_args b) = Some vb ->
  StronglySorted rlt va -> StronglySorted rlt vb ->
  exists vm, all_some (map row_args (gminus row_cmp a b)) = Some vm /\ StronglySorted rlt vm /\
    forall vs, In vs vm <-> In vs va /\ ~ In vs vb.
Proof.
  intros a b va vb Ha Hb Sa Sb.
  pose proof (good_rows a va Ha) as Ga. pose proof (good_rows b vb Hb) as Gb.
  pose proof (rows_native_sorted a va Ha Sa) as Na. pose proof (rows_native_sorted b vb Hb Sb) as Nb.
  assert (Im : forall g, In g (gminus row_cmp a b) <-> In g a /\ ~ In g b)
    by exact (gminus_in row_cmp good_row row_cmp_heq row_cmp_hrefl row_cmp_htrans a b Ga Gb Na Nb).
  assert (Gm : Forall good_row (gminus row_cmp a b)).
  { apply Forall_forall. intros g Hg. apply Im in Hg as [Hg _]. exact (proj1 (Forall_forall _ _) Ga g Hg). }
  destruct (decoded_exists _ Gm) as [vm Hm]. exists vm. split; [exact Hm |]. split.
  - apply (rows_decoded_sorted _ vm Hm). apply (gminus_sorted row_cmp), Na.
  - intros vs. rewrite (decoded_in _ vm vs Hm), (decoded_in a va vs Ha), (decoded_in b vb vs Hb). split.
    + intros [g [Hg Rg]]. apply Im in Hg as [Hg Hn]. split; [exists g; auto |].
      intros [g' [Hg' Rg']]. apply Hn. rewrite (row_args_inj g g' vs Rg Rg'). exact Hg'.
    + intros [[g [Hg Rg]] Hn]. exists g. split; [| exact Rg]. apply Im. split; [exact Hg |].
      intros Hg'. apply Hn. exists g. auto.
Qed.

(** The decoded difference of two tables. *)
Lemma delta_ok : forall G rho X Y ts a b va vb v,
  nth_error G X = Some (GA a) -> nth_error G Y = Some (GA b) ->
  all_some (map row_args a) = Some va -> all_some (map row_args b) = Some vb ->
  StronglySorted rlt va -> StronglySorted rlt vb ->
  geval G rho (dec_rows (XPrim (PMinusRows ts) [XPrim PToList [XGlob X]; XPrim PToList [XGlob Y]]) ts) = Some v ->
  exists vr, v = raw_rows vr /\ StronglySorted rlt vr /\ forall vs, In vs vr <-> In vs va /\ ~ In vs vb.
Proof.
  intros G rho X Y ts a b va vb v HX HY Ha Hb Sa Sb Hg.
  assert (He : geval G rho (XPrim (PMinusRows ts) [XPrim PToList [XGlob X]; XPrim PToList [XGlob Y]]) =
               Some (GL (gminus row_cmp a b))).
  { repeat (rewrite geval_prim; cbn [gevals]). cbn [geval]. rewrite HX, HY. reflexivity. }
  destruct (dec_rows_ok G rho _ ts _ v He Hg) as [vss [-> Hv]].
  destruct (minus_rows_ok a b va vb Ha Hb Sa Sb) as [vm [Hm [Sm Im]]]. rewrite Hm in Hv. injection Hv as <-.
  exists vm. auto.
Qed.

(** What a next-state entry of [cgc_next] gives, for a state relation [h]
    whose carried rows are [cvs] and input rows [ivs]: its next table (the
    next state's facts of [h]) in [G'], and the expressions of the rows
    added and removed. *)
Definition next_entry (rs : list rule) (d : db) (G' : list gv) (h : rel) (ts : list ty) (cvs : list (list value))
    (Gf : list gv) (e : nat * (ge * ge)) : Prop :=
  exists ol ovs, nth_error G' (fst e) = Some (GA ol) /\ all_some (map row_args ol) = Some ovs /\
    StronglySorted rlt ovs /\ Forall (fun vs => length vs = length ts) ovs /\
    (forall vs, In vs ovs <-> exists r, In r (rules_of rs h) /\ In (h, vs) (rule_out d r)) /\
    (forall v, geval Gf [] (fst (snd e)) = Some v ->
       exists vr, v = raw_rows vr /\ StronglySorted rlt vr /\ forall vs, In vs vr <-> In vs ovs /\ ~ In vs cvs) /\
    (forall v, geval Gf [] (snd (snd e)) = Some v ->
       exists vr, v = raw_rows vr /\ StronglySorted rlt vr /\ forall vs, In vs vr <-> In vs cvs /\ ~ In vs ovs).

Lemma geval_nil : forall G rho, geval G rho XNil = Some (GL []).
Proof. reflexivity. Qed.

Lemma raw_rows_nil : raw_rows [] = GL [].
Proof. reflexivity. Qed.

Lemma cgc_next_ok : forall C rs hs s acc s' nexts,
  cgc_next C rs hs s acc = Some (s', nexts) ->
  exists ds tl, gs_defs s' = gs_defs s ++ ds /\ gs_ng s' = gs_ng s + length ds /\ gs_ctx s' = gs_ctx s /\
    nexts = acc ++ tl /\ length tl = length hs /\
    forall G d, length G = gs_ng s -> tabs_ok G C d -> arity_ok C d -> StronglySorted flt d ->
    forall G', run_defs G ds = Some G' -> forall Gf, (exists x, Gf = G' ++ x) ->
    forall j h c i ts cs cvs ivs, nth_error hs j = Some (h, (c, i)) -> tyof C h = Some ts ->
      nth_error G c = Some (GA cs) -> all_some (map row_args cs) = Some cvs -> StronglySorted rlt cvs ->
      nth_error G i = Some (raw_rows ivs) -> (forall vs, In (h, vs) d <-> In vs cvs \/ In vs ivs) ->
      exists e, nth_error tl j = Some e /\ next_entry rs d G' h ts cvs Gf e.
Proof.
  intros C rs hs. induction hs as [|[h [c i]] hs IH]; intros s acc s' nexts Hc; cbn [cgc_next] in Hc.
  - injection Hc as <- <-. exists [], []. rewrite !app_nil_r, PeanoNat.Nat.add_0_r. repeat split; auto.
    intros G d _ _ _ _ G' _ Gf _ j h c i ts cs cvs ivs Hj. destruct j; discriminate.
  - destruct (tyof C h) as [ts|] eqn:Hts; [| discriminate]. cbn [obind] in Hc.
    destruct (tabof C h) as [T|] eqn:HT; [| discriminate]. cbn [obind] in Hc.
    destruct (existsb (copy_n (length ts)) (rules_of rs h)) eqn:Hcp.
    + (* a copy rule: the delta next state *)
      destruct (cg_merge (fun _ => C) ts (filter (fun r => negb (copy_n (length ts) r)) (rules_of rs h)) XNil)
        as [da|] eqn:Hda; [| discriminate]. cbn [obind] in Hc.
      set (gA := gs_ng s) in Hc. set (s1 := add_def s da) in Hc. set (gN := gs_ng s1) in Hc.
      set (dn := XMatchL (XGlob gA) (XGlob T) (XPrim PArr [XPrim (PMergeRows ts) [XPrim PToList [XGlob T]; XGlob gA]])) in Hc.
      set (addg := dec_rows (XPrim (PMinusRows ts) [XPrim PToList [XGlob gN]; XPrim PToList [XGlob c]]) ts) in Hc.
      set (ent := (gN, (XMatchL (XGlob gA) (XMatchL (XGlob i) XNil addg) addg, XNil))) in Hc.
      destruct (IH (add_def s1 dn) (acc ++ [ent]) s' nexts Hc) as [ds [tl [Hds [Hng [Hctx [Hn [Ltl Hsem]]]]]]].
      exists (da :: dn :: ds), (ent :: tl). cbn [add_def gs_defs gs_ng gs_ctx] in Hds, Hng, Hctx. unfold s1 in Hds, Hng, Hctx.
      cbn [add_def gs_defs gs_ng gs_ctx] in Hds, Hng, Hctx.
      split; [rewrite Hds, <- !app_assoc; reflexivity |]. split; [rewrite Hng; cbn; lia |]. split; [exact Hctx |].
      split; [rewrite Hn, <- app_assoc; reflexivity |]. split; [cbn; lia |].
      intros G d HG Ht Ha Sd G' HG' Gf HGf j h' c' i' ts' cs cvs ivs Hj Hts' HGc Hcs Scvs HGi Hdh.
      rewrite !run_defs_cons in HG'.
      destruct (geval G [] da) as [va|] eqn:Gva; [| discriminate]. rewrite run_defs_cons in HG'.
      destruct (geval (G ++ [va]) [] dn) as [vn|] eqn:Gvn; [| discriminate].
      assert (HrA : forall r, In r (filter (fun r => negb (copy_n (length ts) r)) (rules_of rs h)) ->
                     tabs_ok G C d /\ arity_ok C d /\ StronglySorted flt d /\ tyof C (head r) = Some ts).
      { intros r Hr. apply filter_In in Hr as [Hr _]. unfold rules_of in Hr. apply filter_In in Hr as [_ E].
        apply String.eqb_eq in E. rewrite E. auto. }
      destruct (cg_merge_ok (fun _ => C) (fun _ => d) ts _ XNil da G [] [] [] Hda HrA eq_refl eq_refl
                  (SSorted_nil _) (Forall_nil _) va Gva) as [olA [ovA [-> [HoA [SoA [LoA IoA]]]]]].
      destruct (run_defs_prefix ds _ _ HG') as [Gr HGr].
      assert (HG'' : exists x, Gf = (G ++ [GL olA]) ++ [vn] ++ x).
      { destruct HGf as [x ->]. exists (Gr ++ x). rewrite HGr, <- !app_assoc. reflexivity. }
      (* the tick's table of h, and the next one *)
      destruct (Ht h T HT) as [gT [HgT [gsT [-> HgsT]]]].
      assert (Sh : StronglySorted rlt (map snd (slice d h))) by apply (slice_sorted d h Sd).
      assert (Lh : Forall (fun vs => length vs = length ts) (map snd (slice d h))).
      { apply Forall_forall. intros vs Hvs. apply in_map_iff in Hvs as [[x ws] [<- Hf]].
        exact (Ha h ts (x, ws) Hts Hf). }
      assert (Hcopy : forall vs, In (h, vs) d -> exists r, In r (rules_of rs h) /\ In (h, vs) (rule_out d r)).
      { intros vs Hvs. apply existsb_exists in Hcp as [r [Hr Hcr]]. exists r. split; [exact Hr |].
        apply (copy_n_out _ r d Hcr). unfold rules_of in Hr. apply filter_In in Hr as [_ E]. apply String.eqb_eq in E.
        split; [exact Hvs |]. split; [exact (eq_sym E) |].
        apply (Ha h ts (h, vs) Hts). unfold slice. apply filter_In. split; [exact Hvs | apply String.eqb_refl]. }
      assert (Hnext : forall vs, (exists r, In r (rules_of rs h) /\ In (h, vs) (rule_out d r)) <-> In (h, vs) d \/ In vs ovA).
      { intros vs. rewrite IoA. split.
        - intros [r [Hr Hf]]. destruct (copy_n (length ts) r) eqn:Hcr.
          + left. apply (copy_n_out _ r d Hcr) in Hf as [Hf _]. exact Hf.
          + right. right. exists r. split; [apply filter_In; split; [exact Hr | rewrite Hcr; reflexivity] |].
            unfold rules_of in Hr. apply filter_In in Hr as [_ E]. apply String.eqb_eq in E. rewrite E. exact Hf.
        - intros [Hf | [[] | [r [Hr Hf]]]]; [exact (Hcopy vs Hf) |].
          apply filter_In in Hr as [Hr _]. exists r. split; [exact Hr |].
          unfold rules_of in Hr. apply filter_In in Hr as [_ E]. apply String.eqb_eq in E. rewrite <- E. exact Hf. }
      assert (LG : length (G ++ [GL olA]) = gN) by (unfold gN, s1, add_def; cbn; rewrite length_app, HG; cbn; lia).
      assert (HTG : nth_error (G ++ [GL olA]) T = Some (GA gsT)) by (apply nth_error_app_l, HgT).
      assert (HAG : nth_error (G ++ [GL olA]) gA = Some (GL olA))
        by (unfold gA; rewrite nth_error_app2, <- HG, PeanoNat.Nat.sub_diag by lia; reflexivity).
      (* the next table *)
      assert (Hvn : exists ol ovs, vn = GA ol /\ all_some (map row_args ol) = Some ovs /\ StronglySorted rlt ovs /\
                      Forall (fun vs => length vs = length ts) ovs /\ (forall vs, In vs ovs <-> In (h, vs) d \/ In vs ovA) /\
                      (olA = [] -> ol = gsT)).
      { unfold dn in Gvn. rewrite geval_matchl in Gvn. cbn [geval] in Gvn. rewrite HAG in Gvn.
        destruct olA as [|g0 olA'] eqn:EA.
        - rewrite HTG in Gvn. injection Gvn as <-. cbn in HoA. injection HoA as <-.
          exists gsT, (map snd (slice d h)). split; [reflexivity |]. split; [exact HgsT |]. split; [exact Sh |].
          split; [exact Lh |]. split; [| auto]. intros vs. rewrite in_slice. cbn. tauto.
        - repeat (rewrite geval_prim in Gvn; cbn [gevals] in Gvn). cbn [geval nth_error] in Gvn.
          rewrite HTG in Gvn. cbn [prim_sem] in Gvn. injection Gvn as <-.
          destruct (merge_rows_ok gsT (g0 :: olA') _ ovA HgsT HoA Sh SoA) as [vm [Hvm [Svm Ivm]]].
          exists (gmerge row_cmp gsT (g0 :: olA')), vm. split; [reflexivity |]. split; [exact Hvm |].
          split; [exact Svm |]. split.
          + apply Forall_forall. intros vs Hvs. apply Ivm in Hvs as [Hvs | Hvs];
              [exact (proj1 (Forall_forall _ _) Lh vs Hvs) | exact (proj1 (Forall_forall _ _) LoA vs Hvs)].
          + split; [| discriminate]. intros vs. rewrite Ivm, in_slice. reflexivity. }
      destruct Hvn as [ol [ovs [-> [Hod [So [Lo [Io Hnil]]]]]]].
      destruct j as [|j]; cbn in Hj.
      * injection Hj as <- <- <-. rewrite Hts in Hts'. injection Hts' as <-.
        exists ent. split; [reflexivity |].
        assert (HNf : nth_error Gf gN = Some (GA ol)).
        { destruct HG'' as [x ->]. rewrite nth_error_app2 by lia. rewrite LG, PeanoNat.Nat.sub_diag. reflexivity. }
        assert (HAf : nth_error Gf gA = Some (GL olA)).
        { destruct HG'' as [x ->]. apply nth_error_app_l, HAG. }
        assert (HNG' : nth_error G' gN = Some (GA ol)).
        { rewrite HGr, <- app_assoc, nth_error_app2 by lia. rewrite LG, PeanoNat.Nat.sub_diag. reflexivity. }
        assert (Hext : forall k x, nth_error G k = Some x -> nth_error Gf k = Some x).
        { intros k x Hk. destruct HG'' as [y ->]. rewrite <- !app_assoc. apply nth_error_app_l, Hk. }
        assert (Inext : forall vs, In vs ovs <-> exists r, In r (rules_of rs h) /\ In (h, vs) (rule_out d r)).
        { intros vs. rewrite Hnext, Io. reflexivity. }
        exists ol, ovs. split; [exact HNG' |]. split; [exact Hod |]. split; [exact So |]. split; [exact Lo |].
        split; [exact Inext |]. split.
        -- (* added *)
           intros v Hv. unfold ent in Hv. cbn [fst snd] in Hv. rewrite geval_matchl in Hv. cbn [geval] in Hv.
           rewrite HAf in Hv.
           assert (Haddg : forall rho v, geval Gf rho addg = Some v ->
                     exists vr, v = raw_rows vr /\ StronglySorted rlt vr /\ forall vs, In vs vr <-> In vs ovs /\ ~ In vs cvs).
           { intros rho v' Hv'. exact (delta_ok Gf rho gN c ts ol cs ovs cvs v' HNf (Hext c _ HGc) Hod Hcs So Scvs Hv'). }
           destruct olA as [|g0 olA']; cbv beta iota in Hv.
           ++ rewrite (Hext i _ HGi) in Hv. unfold raw_rows in Hv.
              destruct ivs as [|vs0 ivs']; cbv beta iota in Hv.
              ** cbn in Hv. injection Hv as <-. exists []. split; [reflexivity |]. split; [constructor |].
                 intros vs. split; [intros [] |]. intros [Hin Hno]. apply Hno.
                 apply Io in Hin as [Hin | Hin]; [| cbn in HoA; injection HoA as <-; destruct Hin].
                 apply Hdh in Hin as [Hin | []]. exact Hin.
              ** exact (Haddg _ v Hv).
           ++ exact (Haddg _ v Hv).
        -- (* removed: nothing *)
           intros v Hv. unfold ent in Hv. cbn [fst snd geval] in Hv. injection Hv as <-.
           exists []. split; [reflexivity |]. split; [constructor |].
           intros vs. split; [intros [] |]. intros [Hin Hno]. apply Hno, Io. left. apply Hdh. left. exact Hin.
      * refine (Hsem ((G ++ [GL olA]) ++ [GA ol]) d _ (tabs_ok_app _ _ _ _ (tabs_ok_app _ _ _ _ Ht)) Ha Sd G' HG' Gf HGf
                  j h' c' i' ts' cs cvs ivs Hj Hts' _ Hcs Scvs _ Hdh).
        -- rewrite !length_app, HG. cbn. lia.
        -- apply nth_error_app_l, nth_error_app_l, HGc.
        -- apply nth_error_app_l, nth_error_app_l, HGi.
    + (* no copy rule: the next table from the rules, both deltas *)
      destruct (cg_head C rs h XNil) as [def|] eqn:Hdef; [| discriminate]. cbn [obind] in Hc.
      set (gN := gs_ng s) in Hc.
      set (ent := (gN, (dec_rows (XPrim (PMinusRows ts) [XPrim PToList [XGlob gN]; XPrim PToList [XGlob c]]) ts,
                        dec_rows (XPrim (PMinusRows ts) [XPrim PToList [XGlob c]; XPrim PToList [XGlob gN]]) ts))) in Hc.
      destruct (IH (add_def s def) (acc ++ [ent]) s' nexts Hc) as [ds [tl [Hds [Hng [Hctx [Hn [Ltl Hsem]]]]]]].
      exists (def :: ds), (ent :: tl). cbn [add_def gs_defs gs_ng gs_ctx] in Hds, Hng, Hctx.
      split; [rewrite Hds, <- app_assoc; reflexivity |]. split; [rewrite Hng; cbn; lia |]. split; [exact Hctx |].
      split; [rewrite Hn, <- app_assoc; reflexivity |]. split; [cbn; lia |].
      intros G d HG Ht Ha Sd G' HG' Gf HGf j h' c' i' ts' cs cvs ivs Hj Hts' HGc Hcs Scvs HGi Hdh.
      rewrite run_defs_cons in HG'. destruct (geval G [] def) as [g|] eqn:Hg; [| discriminate].
      destruct j as [|j]; cbn in Hj.
      * injection Hj as <- <- <-. rewrite Hts in Hts'. injection Hts' as <-.
        destruct (cg_head_ok C rs h XNil def G [] d ts [] [] g Hdef Hts Ht Ha Sd eq_refl eq_refl
                    (SSorted_nil _) (Forall_nil _) Hg) as [ol [ovs [-> [Hod [So [Lo Io]]]]]].
        destruct (run_defs_prefix ds _ _ HG') as [Gr HGr].
        assert (HNG' : nth_error G' gN = Some (GA ol))
          by (rewrite HGr; apply nth_error_app_l; unfold gN; rewrite nth_error_app2, <- HG, PeanoNat.Nat.sub_diag by lia; reflexivity).
        assert (HNf : nth_error Gf gN = Some (GA ol)) by (destruct HGf as [x ->]; apply nth_error_app_l, HNG').
        assert (HCf : nth_error Gf c = Some (GA cs)).
        { destruct HGf as [x ->]. rewrite HGr, <- !app_assoc. apply nth_error_app_l, HGc. }
        exists ent. split; [reflexivity |]. exists ol, ovs. split; [exact HNG' |]. split; [exact Hod |].
        split; [exact So |]. split; [exact Lo |]. split; [intros vs; rewrite Io; cbn; tauto |]. split.
        -- intros v Hv. exact (delta_ok Gf [] gN c ts ol cs ovs cvs v HNf HCf Hod Hcs So Scvs Hv).
        -- intros v Hv. exact (delta_ok Gf [] c gN ts cs ol cvs ovs v HCf HNf Hcs Hod Scvs So Hv).
      * refine (Hsem (G ++ [g]) d _ (tabs_ok_app _ _ _ _ Ht) Ha Sd G' HG' Gf HGf j h' c' i' ts' cs cvs ivs Hj Hts' _ Hcs Scvs _ Hdh).
        -- rewrite length_app, HG. cbn. lia.
        -- apply nth_error_app_l, HGc.
        -- apply nth_error_app_l, HGi.
Qed.

(** ** The theorem *)

Lemma strata_head_not_state : forall p r, wf_prog p = true -> In r (concat (strata p)) ->
  grole_of (decls p) (head r) <> Some State.
Proof.
  intros p r Hwf Hr. unfold wf_prog in Hwf. repeat rewrite andb_true_iff in Hwf.
  destruct Hwf as [[[[Hc Hw] _] _] _]. rewrite forallb_forall in Hc, Hw.
  specialize (Hc r Hr). specialize (Hw r Hr). unfold check_rule in Hc.
  destruct (find_decl (decls p) (head r)) as [dl|] eqn:Ed; [| discriminate].
  destruct (check_body (decls p) [] (body r)); [| discriminate].
  apply andb_true_iff in Hc as [Hro _]. unfold grole_of. rewrite Ed. cbn.
  destruct (rwhen r); [| discriminate]. destruct (rrole dl); cbn in Hro; congruence.
Qed.

(** The state relations' facts are the same after the strata. *)
Lemma strata_keep_states : forall fuel p d df h vs, wf_prog p = true -> run_strata fuel (strata p) d = Some df ->
  grole_of (decls p) h = Some State -> (In (h, vs) df <-> In (h, vs) d).
Proof.
  intros fuel p d df h vs Hwf Hrun Hh. destruct (run_strata_frozen fuel (strata p) d df Hrun) as [_ F].
  symmetry. apply F. intros Hin. apply in_flat_map in Hin as [rs [Hrs Hin]]. unfold heads in Hin.
  apply in_map_iff in Hin as [r [<- Hr]].
  apply (strata_head_not_state p r Hwf); [apply in_concat; exists rs; auto | exact Hh].
Qed.

Lemma rel_args_nil : forall r s, (forall f, In f s -> fst f <> r) -> rel_args r s = [].
Proof.
  intros r s H. destruct (rel_args r s) as [|vs rest] eqn:E; [reflexivity |]. exfalso.
  assert (Hin : In vs (rel_args r s)) by (rewrite E; left; reflexivity).
  rewrite rel_args_slice, in_slice in Hin. exact (H _ Hin eq_refl).
Qed.

Lemma in_rel_args : forall r d vs, In vs (rel_args r d) <-> In (r, vs) d.
Proof. intros. rewrite rel_args_slice. apply in_slice. Qed.

Lemma states_in : forall p h, In h (states_of p) <-> In h (map rname (decls p)) /\ grole_of (decls p) h = Some State.
Proof.
  intros p h. unfold states_of. rewrite filter_In, rsort_in.
  destruct (grole_of (decls p) h) as [[]|]; split; intros [H1 H2]; split; auto; congruence.
Qed.

Theorem genc_tick_spec : forall fuel p g tabs s inputs tabs' a dl outs,
  genc fuel p = Some g -> crep p tabs s ->
  genc_tick g tabs inputs = Some (tabs', a, dl, outs) ->
  exists s', tick fuel p s inputs = Some (s', outs) /\ crep p tabs' s' /\ a = fresh s' s /\ dl = fresh s s'.
Proof.
  intros fuel p g tabs s inputs tabs' a dl outs Hg [Ltabs [Ss [Hsr Hst]]] Hr.
  unfold genc in Hg.
  destruct (wf_prog p && rstrict (rsort (map rname (decls p))) && Nat.ltb 0 fuel) eqn:Hok; [| discriminate].
  cbn [negb] in Hg.
  apply andb_true_iff in Hok as [Hok Hfuel]. apply andb_true_iff in Hok as [Hwf Hrs]. apply PeanoNat.Nat.ltb_lt in Hfuel.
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
  destruct (all_some (map (lookup tys) states)) as [stys|] eqn:Hstys; [| discriminate]. cbn [obind] in Hg.
  set (cidx := combine states (seq n k)) in *. set (ridx := combine R (seq 0 n)) in *.
  destruct (all_some (map (lookup ridx) states)) as [sins|] eqn:Hsins; [| discriminate]. cbn [obind] in Hg.
  set (C0 := mk_cctx (combine R (seq (n + k) n)) tys) in *.
  change (map (fun ir => match lookup tys (fst ir) with
                         | Some ts => match lookup cidx (fst ir) with
                                      | Some c => XMatchL (XGlob (snd ir)) (XGlob c)
                                                    (XPrim PArr [XPrim (PMergeRows ts) [XPrim PToList [XGlob c]; enc_rows (snd ir) ts]])
                                      | None => XPrim PArr [enc_rows (snd ir) ts]
                                      end
                         | None => XBail end) ridx)
    with (map (enc_c tys cidx) ridx) in Hg.
  set (encs := map (enc_c tys cidx) ridx) in *.
  set (s0 := mk_gstate encs (n + k + n) C0) in *.
  destruct (cg_strata fuel s0 (strata p)) as [s1|] eqn:Hs1; [| discriminate]. cbn [obind] in Hg.
  set (hs := combine states (combine (seq n k) sins)) in *.
  destruct (cgc_next (gs_ctx s1) (next_rules p) hs s1 []) as [[s2 nexts]|] eqn:Hs2; [| discriminate].
  cbn [obind] in Hg.
  destruct (all_some (map (fun r => match tabof (gs_ctx s2) r, lookup tys r with
                                    | Some T, Some ts => Some (T, ts) | _, _ => None end) outs0)) as [outt|] eqn:Hout;
    [| discriminate].
  cbn [obind] in Hg. injection Hg as <-.
  unfold genc_tick in Hr. cbn [gk_step gk_rels gk_outs gk_states gp_defs gp_main] in Hr.
  assert (Sin : StronglySorted flt (norm inputs)) by exact (proj2 (norm_spec inputs)).
  rewrite (split_rels_spec R (norm inputs) Sin SR) in Hr.
  unfold ir_step, ir_step_ref, run_prog in Hr. cbn [gp_defs gp_main] in Hr.
  set (Gr0 := map raw_rows (map (fun r => rel_args r (norm inputs)) R)) in *.
  set (Gin := Gr0 ++ tabs) in *.
  assert (LGr0 : length Gr0 = n) by (unfold Gr0; rewrite !length_map; reflexivity).
  assert (LGin : length Gin = n + k) by (unfold Gin; rewrite length_app, LGr0, Ltabs; reflexivity).
  destruct (cg_strata_ok fuel (strata p) s0 s1 Hfuel Hs1) as [ds1 [Hds1 [Hng1 [Hty1 [Hdom1 Hsem1]]]]].
  destruct (cgc_next_ok (gs_ctx s1) (next_rules p) hs s1 [] s2 nexts Hs2) as [ds2 [tl [Hds2 [Hng2 [Hctx2 [Hn [Ltl Hsem2]]]]]]].
  cbn [app] in Hn. subst nexts.
  rewrite Hds2, Hds1 in Hr. cbn [gs_defs s0] in Hr. rewrite !run_defs_app in Hr.
  destruct (run_defs Gin encs) as [G1|] eqn:HG1; [| discriminate].
  destruct (run_defs G1 ds1) as [G2|] eqn:HG2; [| discriminate].
  destruct (run_defs G2 ds2) as [Gf|] eqn:HGf; [| discriminate].
  (* the carried tables, as inputs *)
  assert (Hcar : forall j h, nth_error states j = Some h -> exists gs ts, nth_error Gin (n + j) = Some (GA gs) /\
             lookup tys h = Some ts /\ all_some (map row_args gs) = Some (rel_args h s) /\
             Forall (fun vs => length vs = length ts) (rel_args h s)).
  { intros j h Hj. destruct (Hst j h ltac:(rewrite <- Est; exact Hj)) as [gs [ts [Htj [Hts [Hgs Hl]]]]].
    exists gs, ts. split; [unfold Gin; rewrite nth_error_app2, LGr0 by lia; replace (n + j - n) with j by lia; exact Htj |].
    split; [| auto]. rewrite (lookup_tys D R tys Htys h); [exact Hts |].
    apply nth_error_In in Hj. unfold states in Hj. apply filter_In in Hj as [Hj _]. exact Hj. }
  assert (Hrow : forall r i, nth_error R i = Some r -> nth_error Gin i = Some (raw_rows (rel_args r (norm inputs)))).
  { intros r i Hi. unfold Gin. rewrite nth_error_app1 by (rewrite LGr0; apply nth_error_Some_length' in Hi; exact Hi).
    unfold Gr0. rewrite !nth_error_map, Hi. reflexivity. }
  (* the encoded tables *)
  destruct (encs_c_ok Gin tys cidx inputs s (combine R (seq 0 n)) Gin G1 Ss) as [tbls [-> [Lt Ht0]]].
  { intros r i Hin. apply in_combine_seq in Hin as [_ Hi]. rewrite PeanoNat.Nat.sub_0_r in Hi. exact (Hrow r i Hi). }
  { intros r i c _ Ec. unfold cidx in Ec. apply (lookup_combine_seq states n r NdS c) in Ec as [j [Hj ->]].
    exact (Hcar j r Hj). }
  { intros r i _ Ec. apply rel_args_nil. intros f Hf Efr.
    assert (Hin : In (fst f) states) by (rewrite Est; exact (Hsr f Hf)).
    rewrite Efr in Hin. destruct (In_nth_error states r Hin) as [j Hj].
    assert (E : lookup cidx r = Some (n + j))
      by exact (proj2 (lookup_combine_seq states n r NdS (n + j)) (ex_intro _ j (conj Hj eq_refl))).
    congruence. }
  { exists []. rewrite app_nil_r. reflexivity. }
  { exact HG1. }
  (* the tables of the tick *)
  set (d0 := add_facts inputs s) in *.
  assert (Sd0 : StronglySorted flt d0) by (apply add_facts_sorted, Ss).
  assert (HT0 : tabs_ok (Gin ++ tbls) C0 d0).
  { intros r T ET. unfold tabof, C0 in ET. cbn [cc_tab] in ET.
    apply (lookup_combine_seq R (n + k) r NdR T) in ET as [i [Hi ->]].
    destruct (Ht0 i r i ltac:(exact (nth_combine_seq R 0 i r Hi))) as [gs [ts [Hgs [_ [Hrows _]]]]].
    exists (GA gs). split; [rewrite nth_error_app2, LGin by lia; replace (n + k + i - (n + k)) with i by lia; exact Hgs |].
    exists gs. split; [reflexivity | exact Hrows]. }
  assert (HA0 : arity_ok C0 d0).
  { intros r ts f Hts Hf. unfold tyof, C0 in Hts. cbn [cc_ty] in Hts.
    pose proof (lookup_some_in tys r ts Hts) as Hr0. rewrite (tys_keys D R tys Htys) in Hr0.
    destruct (In_nth_error R r Hr0) as [i Hi].
    destruct (Ht0 i r i ltac:(exact (nth_combine_seq R 0 i r Hi))) as [gs [ts' [_ [Hts' [_ Hl]]]]].
    rewrite Hts in Hts'. injection Hts' as <-. apply (proj1 (Forall_forall _ _) Hl).
    rewrite rel_args_slice. apply in_map, Hf. }
  destruct (Hsem1 (Gin ++ tbls) d0 ltac:(cbn [gs_ng s0]; rewrite length_app, LGin, Lt, length_combine, length_seq; lia)
              HT0 HA0 Sd0 G2 HG2) as [df [Hrun [Sdf [LG2 [Htf Haf]]]]].
  destruct (run_defs_prefix ds2 G2 Gf HGf) as [G3 HG3].
  destruct (run_defs_prefix ds1 _ G2 HG2) as [G4 HG4].
  assert (HGin2 : forall x v, nth_error Gin x = Some v -> nth_error G2 x = Some v).
  { intros x v Hx. rewrite HG4, <- !app_assoc. apply nth_error_app_l, Hx. }
  assert (Lsins : length sins = k) by exact (all_some_length' _ _ _ Hsins).
  assert (Lhs : length hs = k) by (unfold hs; rewrite !length_combine, length_seq, Lsins; lia).
  (* each state relation's next table and deltas *)
  assert (Hnext : forall j h, nth_error states j = Some h -> exists e ts, nth_error tl j = Some e /\
            lookup tys h = Some ts /\ next_entry (next_rules p) df Gf h ts (rel_args h s) Gf e).
  { intros j h Hj. assert (Hjk : j < k) by (apply nth_error_Some_length' in Hj; exact Hj).
    destruct (all_some_nth (lookup ridx) states sins j h Hsins Hj) as [i [Hri Hsi]].
    apply (lookup_combine_seq R 0 h NdR i) in Hri as [i' [Hi' Ei]]. cbn in Ei. subst i'.
    assert (Hhs : nth_error hs j = Some (h, (n + j, i))).
    { unfold hs. apply nth_error_combine'; [exact Hj |]. apply nth_error_combine'; [apply nth_error_seq'; exact Hjk | exact Hsi]. }
    destruct (Hcar j h Hj) as [cs [ts [HGc [Hts [Hcs Lcs]]]]].
    assert (Hts1 : tyof (gs_ctx s1) h = Some ts) by (unfold tyof; rewrite Hty1; exact Hts).
    assert (Hst_h : grole_of D h = Some State).
    { apply nth_error_In in Hj. rewrite Est in Hj. apply states_in in Hj as [_ Hj]. exact Hj. }
    assert (Hdh : forall vs, In (h, vs) df <-> In vs (rel_args h s) \/ In vs (rel_args h (norm inputs))).
    { intros vs. rewrite (strata_keep_states fuel p d0 df h vs Hwf Hrun Hst_h).
      rewrite <- in_rel_args. unfold d0. rewrite rel_args_add. tauto. }
    destruct (Hsem2 G2 df LG2 Htf Haf Sdf Gf HGf Gf (ex_intro _ [] (eq_sym (app_nil_r Gf))) j h (n + j) i ts cs
                (rel_args h s) (rel_args h (norm inputs)) Hhs Hts1 (HGin2 _ _ HGc) Hcs (rel_args_sorted h s Ss)
                (HGin2 _ _ (Hrow h i Hi')) Hdh) as [e [He Hent]].
    exists e, ts. auto. }
  (* tick's next state *)
  set (s' := fst (apply_all df (next_rules p) [])).
  destruct (apply_all_spec df (next_rules p) []) as [Hall [_ [Hsrt _]]].
  assert (Ss' : StronglySorted flt s') by (apply Hsrt; constructor).
  assert (Hs'st : forall f, In f s' -> In (fst f) states).
  { intros f Hf. unfold s' in Hf. apply Hall in Hf as [[] | Hf]. apply in_flat_map in Hf as [r [Hr0 Hf]].
    rewrite (apply_rule_head _ _ _ Hf). rewrite Est. apply states_in. exact (next_head_state p r Hwf Hr0). }
  assert (Hs'iff : forall h vs, In (h, vs) s' <-> exists r, In r (rules_of (next_rules p) h) /\ In (h, vs) (rule_out df r)).
  { intros h vs. unfold s'. rewrite Hall. split.
    - intros [[] | Hf]. apply in_flat_map in Hf as [r [Hr0 Hf]]. exists r.
      pose proof (apply_rule_head _ _ _ Hf) as Hhd. cbn in Hhd.
      split; [unfold rules_of; apply filter_In; split; [exact Hr0 | rewrite Hhd; apply String.eqb_refl] |].
      apply rule_out_iff. exact Hf.
    - intros [r [Hr0 Hf]]. right. apply in_flat_map. exists r.
      unfold rules_of in Hr0. apply filter_In in Hr0 as [Hr0 _]. split; [exact Hr0 |]. apply rule_out_iff. exact Hf. }
  (* the step's results *)
  rewrite geval_tup in Hr.
  set (L1 := map (fun tt => dec_table (fst tt) (snd tt)) outt) in Hr.
  set (L2 := map (fun x => fst (snd x)) tl) in Hr.
  set (L3 := map (fun x => snd (snd x)) tl) in Hr.
  set (L4 := map (fun x => XGlob (fst x)) tl) in Hr.
  destruct (gevals Gf [] (L1 ++ L2 ++ L3 ++ L4)) as [res|] eqn:Hev; [| discriminate].
  cbv beta iota zeta in Hr.
  destruct (all_some (map unrows (firstn (length res - length tabs) res))) as [rows|] eqn:Hrows; [| discriminate].
  cbv beta iota zeta in Hr. injection Hr as Htabs' Ha Hdl Houts.
  set (no := length outs0) in *.
  assert (Lout : length outt = no) by exact (all_some_length' _ _ _ Hout).
  assert (Ltl' : length tl = k) by (rewrite Ltl; exact Lhs).
  assert (Lres : length res = no + k + k + k).
  { rewrite (gevals_length _ _ _ _ Hev). unfold L1, L2, L3, L4. rewrite !length_app, !length_map, Lout, Ltl'. lia. }
  assert (Lnr : length res - length tabs = no + k + k) by (rewrite Lres, Ltabs, <- Est; fold k; lia).
  rewrite Lnr in Hrows, Htabs'.
  assert (Hcomp : forall x e, nth_error (L1 ++ L2 ++ L3 ++ L4) x = Some e -> exists v, nth_error res x = Some v /\ geval Gf [] e = Some v).
  { intros x e Hx. destruct (gevals_nth Gf [] _ res x e Hev Hx) as [v [Hv Gv]]. eauto. }
  assert (Hrowx : forall x v vr, x < no + k + k -> nth_error res x = Some v -> v = raw_rows vr -> nth_error rows x = Some vr).
  { intros x v vr Hx Hv ->. assert (Hf : nth_error (firstn (no + k + k) res) x = Some (raw_rows vr)).
    { rewrite nth_error_firstn. rewrite (proj2 (PeanoNat.Nat.ltb_lt x (no + k + k)) Hx). exact Hv. }
    destruct (all_some_nth unrows _ rows x _ Hrows Hf) as [y [Hy Ny]]. rewrite unrows_raw in Hy. injection Hy as <-. exact Ny. }
  assert (EL1 : length L1 = no) by (unfold L1; rewrite length_map; exact Lout).
  assert (EL2 : length L2 = k) by (unfold L2; rewrite length_map; exact Ltl').
  assert (EL3 : length L3 = k) by (unfold L3; rewrite length_map; exact Ltl').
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
    assert (HgTf : nth_error Gf T = Some (GA gs)) by (rewrite HG3; apply nth_error_app_l, HgT).
    destruct (Hcomp i (dec_table T ts)) as [v [Hv' Gv]].
    { rewrite nth_error_app1 by lia. unfold L1. rewrite nth_error_map, Nt. reflexivity. }
    destruct (dec_table_ok Gf T ts gs v HgTf Gv) as [vss' [-> Hvss]].
    rewrite (Hrowx i _ vss' ltac:(lia) Hv' eq_refl) in Hv. injection Hv as <-. rewrite Hgs in Hvss. injection Hvss as <-.
    split; [apply slice_sorted, Sdf |]. intros vs. apply in_slice. }
  (* the deltas, and the next tables *)
  assert (Hdelta : forall j h, nth_error states j = Some h -> exists e ts ol ovs, nth_error tl j = Some e /\
            cols D h = Some ts /\ nth_error Gf (fst e) = Some (GA ol) /\ all_some (map row_args ol) = Some ovs /\
            ovs = rel_args h s' /\ Forall (fun vs => length vs = length ts) ovs /\
            (exists va, nth_error rows (no + j) = Some va /\ StronglySorted rlt va /\
               forall vs, In vs va <-> In (h, vs) s' /\ ~ In (h, vs) s) /\
            (exists vd, nth_error rows (no + k + j) = Some vd /\ StronglySorted rlt vd /\
               forall vs, In vs vd <-> In (h, vs) s /\ ~ In (h, vs) s')).
  { intros j h Hj. assert (Hjk : j < k) by (apply nth_error_Some_length' in Hj; exact Hj).
    destruct (Hnext j h Hj) as [e [ts [He [Hts [ol [ovs [HN [Hod [So [Lo [Io [Hadd Hrem]]]]]]]]]]]].
    assert (Iovs : forall vs, In vs ovs <-> In (h, vs) s') by (intros vs; rewrite Io, Hs'iff; reflexivity).
    exists e, ts, ol, ovs. split; [exact He |].
    split; [rewrite <- (lookup_tys D R tys Htys h); [exact Hts |];
            apply nth_error_In in Hj; unfold states in Hj; apply filter_In in Hj as [Hj _]; exact Hj |].
    split; [exact HN |]. split; [exact Hod |].
    split; [apply rlt_unique; [exact So | apply rel_args_sorted, Ss' |]; intros vs; rewrite in_rel_args; apply Iovs |].
    split; [exact Lo |]. split.
    - destruct (Hcomp (no + j) (fst (snd e))) as [v [Hv Gv]].
      { rewrite nth_error_app2 by lia. replace (no + j - length L1) with j by lia.
        rewrite nth_error_app1 by lia. unfold L2. rewrite nth_error_map, He. reflexivity. }
      destruct (Hadd v Gv) as [vr [-> [Svr Ivr]]]. exists vr. split; [exact (Hrowx (no + j) _ vr ltac:(lia) Hv eq_refl) |].
      split; [exact Svr |]. intros vs. rewrite Ivr, Iovs, in_rel_args. reflexivity.
    - destruct (Hcomp (no + k + j) (snd (snd e))) as [v [Hv Gv]].
      { rewrite nth_error_app2 by lia. replace (no + k + j - length L1) with (k + j) by lia.
        rewrite nth_error_app2 by lia. replace (k + j - length L2) with j by lia.
        rewrite nth_error_app1 by lia. unfold L3. rewrite nth_error_map, He. reflexivity. }
      destruct (Hrem v Gv) as [vr [-> [Svr Ivr]]]. exists vr. split; [exact (Hrowx (no + k + j) _ vr ltac:(lia) Hv eq_refl) |].
      split; [exact Svr |]. intros vs. rewrite Ivr, Iovs, in_rel_args. reflexivity. }
  (* the facts *)
  assert (Lrows : length rows = no + k + k) by (rewrite (all_some_length' _ _ _ Hrows), length_firstn; lia).
  assert (Fa : Forall2 (fun h vss => StronglySorted rlt vss /\ forall vs, In vs vss <-> In (h, vs) s' /\ ~ In (h, vs) s)
                 states (firstn k (skipn no rows))).
  { apply Forall2_nth_iff; [rewrite length_firstn, length_skipn, Lrows; fold k; lia |].
    intros j h vss Hj Hv. rewrite nth_error_firstn in Hv. destruct (Nat.ltb j k) eqn:Lj; [| discriminate].
    rewrite nth_error_skipn in Hv.
    destruct (Hdelta j h Hj) as [e [ts [ol [ovs [_ [_ [_ [_ [_ [_ [[va [Hva [Sva Iva]]] _]]]]]]]]]]].
    rewrite Hva in Hv. injection Hv as <-. auto. }
  assert (Fd : Forall2 (fun h vss => StronglySorted rlt vss /\ forall vs, In vs vss <-> In (h, vs) s /\ ~ In (h, vs) s')
                 states (skipn (no + k) rows)).
  { apply Forall2_nth_iff; [rewrite length_skipn, Lrows; fold k; lia |].
    intros j h vss Hj Hv. rewrite nth_error_skipn in Hv.
    destruct (Hdelta j h Hj) as [e [ts [ol [ovs [_ [_ [_ [_ [_ [_ [_ [vd [Hvd [Svd Ivd]]]]]]]]]]]]]].
    rewrite Hvd in Hv. injection Hv as <-. auto. }
  destruct (facts_of_spec _ outs0 _ (filter_sorted_sub _ R SR) Fo) as [So' Io'].
  destruct (facts_of_spec _ states _ SS Fa) as [Sa' Ia'].
  destruct (facts_of_spec _ states _ SS Fd) as [Sd' Id'].
  assert (Hsr' : forall f, In f s -> In (fst f) states) by (intros f Hf; rewrite Est; exact (Hsr f Hf)).
  exists s'. split; [| split; [| split]].
  - assert (Eo : outputs D df = outs).
    { rewrite <- Houts, outputs_eq. apply fsorted_unique; [apply sorted_filter, Sdf | exact So' |].
      intros [x vs]. rewrite filter_In, Io'. cbn [fst snd]. unfold outs0. rewrite filter_In.
      rewrite has_role_out. unfold R. rewrite rsort_in. fold D.
      destruct (grole_of D x) as [[]|]; split; intros H; intuition congruence. }
    rewrite tick_eq. fold d0. fold D. rewrite Hrun. cbv zeta. rewrite Eo. reflexivity.
  - split; [rewrite <- Htabs', length_skipn, Lres, <- Est; fold k; lia |].
    split; [exact Ss' |]. split; [intros f Hf; rewrite <- Est; exact (Hs'st f Hf) |].
    intros j h Hj. rewrite <- Est in Hj.
    destruct (Hdelta j h Hj) as [e [ts [ol [ovs [He [Hts [HN [Hod [Eovs [Lo _]]]]]]]]]].
    exists ol, ts. split.
    + rewrite <- Htabs', nth_error_skipn.
      destruct (Hcomp (no + k + k + j) (XGlob (fst e))) as [v [Hv Gv]].
      { rewrite nth_error_app2 by lia. replace (no + k + k + j - length L1) with (k + k + j) by lia.
        rewrite nth_error_app2 by lia. replace (k + k + j - length L2) with (k + j) by lia.
        rewrite nth_error_app2 by lia. replace (k + j - length L3) with j by lia.
        unfold L4. rewrite nth_error_map, He. reflexivity. }
      cbn [geval] in Gv. rewrite HN in Gv. injection Gv as <-. exact Hv.
    + split; [exact Hts |]. rewrite <- Eovs. auto.
  - rewrite <- Ha. apply fsorted_unique; [exact Sa' | apply fresh_sorted, Ss' |].
    intros f. rewrite (fresh_iff s' s f Ss' Ss). etransitivity; [exact (Ia' f) |]. destruct f as [x vs]. cbn [fst snd]. split.
    + intros [_ H]. exact H.
    + intros [H1 H2]. split; [exact (Hs'st _ H1) | auto].
  - rewrite <- Hdl. apply fsorted_unique; [exact Sd' | apply fresh_sorted, Ss |].
    intros f. rewrite (fresh_iff s s' f Ss Ss'). etransitivity; [exact (Id' f) |]. destruct f as [x vs]. cbn [fst snd]. split.
    + intros [_ H]. exact H.
    + intros [H1 H2]. split; [exact (Hsr' _ H1) | auto].
Qed.

(** ** Loading and dumping *)

Lemma genc_shape : forall fuel p g, genc fuel p = Some g ->
  exists tys stys, all_some (map (fun r => option_map (fun ts => (r, ts)) (cols (decls p) r)) (rsort (map rname (decls p)))) = Some tys /\
    all_some (map (lookup tys) (states_of p)) = Some stys /\ gk_states g = states_of p /\
    rstrict (rsort (map rname (decls p))) = true /\
    gk_load g = mk_gprog (map (fun jt => XPrim PArr [enc_rows (fst jt) (snd jt)]) (combine (seq 0 (length (states_of p))) stys))
                         (XTup (map XGlob (seq (length (states_of p)) (length (states_of p))))) /\
    gk_dump g = mk_gprog [] (XTup (map (fun jt => dec_table (fst jt) (snd jt)) (combine (seq 0 (length (states_of p))) stys))).
Proof.
  intros fuel p g Hg. unfold genc in Hg.
  destruct (wf_prog p && rstrict (rsort (map rname (decls p))) && Nat.ltb 0 fuel) eqn:Hok; [| discriminate].
  cbn [negb] in Hg. apply andb_true_iff in Hok as [Hok _]. apply andb_true_iff in Hok as [_ Hrs].
  destruct (all_some (map (fun r => option_map (fun ts => (r, ts)) (cols (decls p) r)) (rsort (map rname (decls p)))))
    as [tys|] eqn:Htys; [| discriminate]. cbn [obind] in Hg.
  match type of Hg with context [all_some (map (lookup tys) ?st)] => destruct (all_some (map (lookup tys) st)) as [stys|] eqn:Hstys; [| discriminate] end. cbn [obind] in Hg.
  match type of Hg with context [all_some ?l] =>
    match l with map (lookup _) _ => destruct (all_some l) as [sins|]; [| discriminate] end end.
  cbn [obind] in Hg.
  match type of Hg with context [cg_strata ?f ?s0 ?ss] => destruct (cg_strata f s0 ss) as [s1|]; [| discriminate] end.
  cbn [obind] in Hg.
  match type of Hg with context [cgc_next ?C ?rs ?hs ?s ?a] => destruct (cgc_next C rs hs s a) as [[s2 nexts]|]; [| discriminate] end.
  cbn [obind] in Hg.
  match type of Hg with context [all_some ?l] => destruct (all_some l) as [outt|]; [| discriminate] end.
  cbn [obind] in Hg. injection Hg as <-.
  exists tys, stys. repeat split; auto.
Qed.

Lemma run_defs_nth : forall ds G G', run_defs G ds = Some G' ->
  exists vs, G' = G ++ vs /\ length vs = length ds /\
    forall j d, nth_error ds j = Some d -> exists v, nth_error vs j = Some v /\ geval (G ++ firstn j vs) [] d = Some v.
Proof.
  induction ds as [|d ds IH]; intros G G' H; cbn [run_defs] in H.
  - injection H as <-. exists []. rewrite app_nil_r. split; [reflexivity |]. split; [reflexivity |].
    intros j d Hj. destruct j; discriminate.
  - destruct (geval G [] d) as [v|] eqn:Hv; [| discriminate].
    destruct (IH (G ++ [v]) G' H) as [vs [-> [L Hn]]].
    exists (v :: vs). split; [rewrite <- app_assoc; reflexivity |]. split; [cbn; lia |].
    intros [|j] d' Hj; cbn in Hj.
    + injection Hj as <-. exists v. split; [reflexivity |]. cbn. rewrite app_nil_r. exact Hv.
    + destruct (Hn j d' Hj) as [w [Hw Gw]]. exists w. split; [exact Hw |]. cbn [firstn]. rewrite <- app_assoc in Gw. exact Gw.
Qed.

Theorem genc_load_spec : forall fuel p g s tabs,
  genc fuel p = Some g -> StronglySorted flt s -> (forall f, In f s -> In (fst f) (states_of p)) ->
  genc_load g s = Some tabs -> crep p tabs s.
Proof.
  intros fuel p g s tabs Hg Ss Hsr Hl.
  destruct (genc_shape fuel p g Hg) as [tys [stys [Htys [Hstys [Hst [Hrs [Hload _]]]]]]].
  set (states := states_of p) in *. set (k := length states) in *.
  assert (SR : StronglySorted slt (rsort (map rname (decls p)))) by exact (rstrict_sorted _ Hrs).
  assert (SS : StronglySorted slt states) by apply (filter_sorted_sub _ _ SR).
  unfold genc_load in Hl. rewrite Hst, (split_rels_spec states s Ss SS), Hload in Hl.
  unfold ir_load, ir_load_ref, run_prog in Hl. cbn [gp_defs gp_main] in Hl.
  set (Gin := map raw_rows (map (fun r => rel_args r s) states)) in *.
  assert (LGin : length Gin = k) by (unfold Gin; rewrite !length_map; reflexivity).
  destruct (run_defs Gin _) as [G'|] eqn:HG'; [| discriminate].
  destruct (run_defs_nth _ Gin G' HG') as [vs [-> [Lvs Hvs]]].
  rewrite length_map, length_combine, length_seq, (all_some_length' _ _ _ Hstys) in Lvs. fold k in Lvs.
  replace (Init.Nat.min k k) with k in Lvs by lia.
  rewrite geval_tup in Hl. destruct (gevals (Gin ++ vs) [] (map XGlob (seq k k))) as [tv|] eqn:Hev; [| discriminate].
  injection Hl as <-.
  assert (Ltv : length tv = k) by (rewrite (gevals_length _ _ _ _ Hev), length_map, length_seq; reflexivity).
  split; [exact Ltv |]. split; [exact Ss |]. split; [exact Hsr |].
  intros j h Hj. fold states in Hj. assert (Hjk : j < k) by (apply nth_error_Some_length' in Hj; exact Hj).
  destruct (all_some_nth (lookup tys) states stys j h Hstys Hj) as [ts [Hts Hsj]].
  destruct (Hvs j (XPrim PArr [enc_rows j ts])) as [v [Hv Gv]].
  { rewrite nth_error_map. rewrite (nth_error_combine' (seq 0 k) stys j j ts); [reflexivity | | exact Hsj].
    rewrite nth_error_seq' by exact Hjk. reflexivity. }
  assert (HGi : nth_error (Gin ++ firstn j vs) j = Some (raw_rows (rel_args h s))).
  { rewrite nth_error_app1 by lia. unfold Gin. rewrite !nth_error_map, Hj. reflexivity. }
  destruct (enc_def_ok _ j ts (rel_args h s) v HGi Gv) as [gs [-> [Hgs Hl']]].
  exists gs, ts. split.
  - destruct (gevals_nth _ [] _ tv j (XGlob (k + j)) Hev) as [w [Hw Gw]].
    { rewrite nth_error_map, nth_error_seq' by exact Hjk. reflexivity. }
    cbn [geval] in Gw. rewrite nth_error_app2 in Gw by lia. replace (k + j - length Gin) with j in Gw by lia.
    rewrite Hv in Gw. injection Gw as <-. exact Hw.
  - split; [| auto]. rewrite <- (lookup_tys (decls p) _ tys Htys h); [exact Hts |].
    apply nth_error_In in Hj. unfold states, states_of in Hj. apply filter_In in Hj as [Hj _]. exact Hj.
Qed.

Theorem genc_dump_spec : forall fuel p g tabs s s2,
  genc fuel p = Some g -> crep p tabs s -> genc_dump g tabs = Some s2 -> s2 = s.
Proof.
  intros fuel p g tabs s s2 Hg [Ltabs [Ss [Hsr Hst]]] Hd.
  destruct (genc_shape fuel p g Hg) as [tys [stys [Htys [Hstys [Hgst [Hrs [_ Hdump]]]]]]].
  set (states := states_of p) in *. set (k := length states) in *.
  assert (SR : StronglySorted slt (rsort (map rname (decls p)))) by exact (rstrict_sorted _ Hrs).
  assert (SS : StronglySorted slt states) by apply (filter_sorted_sub _ _ SR).
  unfold genc_dump in Hd. rewrite Hgst, Hdump in Hd. unfold ir_dump, ir_dump_ref, run_prog in Hd. cbn [gp_defs gp_main run_defs] in Hd.
  rewrite geval_tup in Hd.
  set (L := map (fun jt => dec_table (fst jt) (snd jt)) (combine (seq 0 k) stys)) in Hd.
  destruct (gevals tabs [] L) as [res|] eqn:Hev; [| discriminate].
  cbv beta iota in Hd. destruct (all_some (map unrows res)) as [rows|] eqn:Hrows; [| discriminate].
  cbn [option_map] in Hd. injection Hd as <-.
  assert (Lst : length stys = k) by exact (all_some_length' _ _ _ Hstys).
  assert (Lres : length res = k) by (rewrite (gevals_length _ _ _ _ Hev); unfold L; rewrite length_map, length_combine, length_seq; lia).
  assert (F : Forall2 (fun h vss => StronglySorted rlt vss /\ forall vs, In vs vss <-> In (h, vs) s) states rows).
  { apply Forall2_nth_iff; [rewrite (all_some_length' _ _ _ Hrows); lia |].
    intros j h vss Hj Hv. assert (Hjk : j < k) by (apply nth_error_Some_length' in Hj; exact Hj).
    destruct (all_some_nth (lookup tys) states stys j h Hstys Hj) as [ts [_ Hsj]].
    destruct (gevals_nth tabs [] L res j (dec_table j ts) Hev) as [v [Hv' Gv]].
    { unfold L. rewrite nth_error_map, (nth_error_combine' (seq 0 k) stys j j ts); [reflexivity | | exact Hsj].
      rewrite nth_error_seq' by exact Hjk. reflexivity. }
    destruct (Hst j h Hj) as [gs [ts' [Hgs [_ [Hrg _]]]]].
    destruct (dec_table_ok tabs j ts gs v Hgs Gv) as [vss' [-> Hvss]]. rewrite Hrg in Hvss. injection Hvss as <-.
    destruct (all_some_nth unrows res rows j _ Hrows Hv') as [y [Hy Ny]]. rewrite unrows_raw in Hy. injection Hy as <-.
    rewrite Hv in Ny. injection Ny as ->. split; [apply rel_args_sorted, Ss |]. intros vs. apply in_rel_args. }
  destruct (facts_of_spec _ states rows SS F) as [Sf If].
  apply fsorted_unique; [exact Sf | exact Ss |]. intros f. rewrite If. destruct f as [x vs]. cbn [fst snd].
  split; [intros [_ H]; exact H | intros H; split; [exact (Hsr _ H) | exact H]].
Qed.
