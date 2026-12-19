(** * The in-place insertions of a generated step succeed

    [GirInPlace.cgh_next_ok] describes a next table only if it evaluates;
    for an in-place insertion ([PInsRows] on the carried table) whether it
    evaluates is the question: [prim_sem (PInsRows _)] fails unless the
    inserted rows are strictly sorted and none is in the table. Here, for
    every step genh generates, on carried tables that stand for a state
    ([crep]) and whose definitions all evaluated: each insertion's inserted
    list (the [not_in] definition [gI]) is strictly sorted and has no row of
    the carried table, so the insertion evaluates. The argument is the copy
    case of [cgh_next_ok] ([not_in_ok], [merge_rows_ok]), on its own. The
    Wasm suffix needs it for [pins_pre] (its [prim_sem] success and the
    inserted rows' order) and for [ir_step]'s success at the next tables. *)
From Stdlib Require Import ZArith String List Bool Lia Sorting.Sorted.
From OC Require Import Types Order Expr Rules Safety Plan IncrProof Gir GirFacts GirGen GirProof GirCarried GirFrame
  GirInPlace.
Import ListNotations.

Local Notation "'do' x <- a ; b" := (obind a (fun x => b))
  (at level 200, x name, a at level 100, b at level 200).

(** A next table, if it is an insertion: its carried table and inserted
    list in [Gf], the list strictly sorted, none of its rows in the table. *)
Definition next_ins_h (Gf : list gv) (e : ge) : Prop :=
  match e with
  | XPrim (PInsRows _) [XGlob c; XGlob gI] =>
      exists cs insl, nth_error Gf c = Some (GA cs) /\ nth_error Gf gI = Some (GL insl) /\
        StronglySorted (fun a b => row_cmp a b = Lt) insl /\
        gsorted row_cmp insl = true /\ forallb (fun x => negb (gmem row_cmp x cs)) insl = true
  | _ => True
  end.

Lemma next_ins_h_eval : forall Gf ts c gI, next_ins_h Gf (XPrim (PInsRows ts) [XGlob c; XGlob gI]) ->
  exists cs insl, nth_error Gf c = Some (GA cs) /\ nth_error Gf gI = Some (GL insl) /\
    StronglySorted (fun a b => row_cmp a b = Lt) insl /\
    geval Gf [] (XPrim (PInsRows ts) [XGlob c; XGlob gI]) = Some (GA (gmerge row_cmp cs insl)).
Proof.
  intros Gf ts c gI (cs & insl & Hc & Hi & S & Gs & Ab).
  exists cs, insl. split; [exact Hc |]. split; [exact Hi |]. split; [exact S |].
  rewrite geval_prim. cbn [gevals geval]. rewrite Hc, Hi. cbn [prim_sem]. rewrite Gs, Ab. reflexivity.
Qed.

Lemma cgh_next_ins_ok : forall C rs hs s acc s' nexts,
  cgh_next C rs hs s acc = Some (s', nexts) ->
  exists ds tl, gs_defs s' = gs_defs s ++ ds /\ nexts = acc ++ tl /\ length tl = length hs /\
    forall G d, length G = gs_ng s -> tabs_ok G C d -> arity_ok C d -> StronglySorted flt d ->
    forall G', run_defs G ds = Some G' -> forall Gf, (exists x, Gf = G' ++ x) ->
    forall j h c i ts cs cvs ivs, nth_error hs j = Some (h, (c, i)) -> tyof C h = Some ts ->
      nth_error G c = Some (GA cs) -> all_some (map row_args cs) = Some cvs -> StronglySorted rlt cvs ->
      nth_error G i = Some (raw_rows ivs) -> StronglySorted rlt ivs ->
      exists e, nth_error tl j = Some e /\ next_ins_h Gf (fst e).
Proof.
  intros C rs hs. induction hs as [|[h [c i]] hs IH]; intros s acc s' nexts Hc; unfold cgh_next in Hc; cbn [cgh_next_b] in Hc.
  - injection Hc as <- <-. exists [], []. rewrite !app_nil_r. repeat split; auto.
    intros G d _ _ _ _ G' _ Gf _ j h c i ts cs cvs ivs Hj. destruct j; discriminate.
  - destruct (tyof C h) as [ts|] eqn:Hts; [| discriminate]. cbn [obind] in Hc.
    destruct (existsb (copy_n (length ts)) (rules_of rs h)) eqn:Hcp.
    + destruct (cg_merge (fun _ => C) ts (filter (fun r => negb (copy_n (length ts) r)) (rules_of rs h)) XNil)
        as [da|] eqn:Hda; [| discriminate]. cbn [obind] in Hc.
      set (gI := gs_ng s) in Hc.
      set (dI := not_in c ts (XPrim (PMergeRows ts) [enc_rows i ts; da])) in Hc.
      set (ent := (XPrim (PInsRows ts) [XGlob c; XGlob gI], (dec_rows (XGlob gI) ts, XNil))) in Hc.
      destruct (IH (add_def s dI) (acc ++ [ent]) s' nexts Hc) as [ds [tl [Hds [Hn [Ltl Hsem]]]]].
      exists (dI :: ds), (ent :: tl). cbn [add_def gs_defs gs_ng gs_ctx] in Hds.
      split; [rewrite Hds, <- app_assoc; reflexivity |].
      split; [rewrite Hn, <- app_assoc; reflexivity |]. split; [cbn; lia |].
      intros G d HG Ht Ha Sd G' HG' Gf HGf j h' c' i' ts' cs cvs ivs Hj Hts' HGc Hcs Scvs HGi Sivs.
      rewrite run_defs_cons in HG'. destruct (geval G [] dI) as [vI|] eqn:GvI; [| discriminate].
      destruct j as [|j]; cbn in Hj.
      * injection Hj as <- <- <-. rewrite Hts in Hts'. injection Hts' as <-.
        assert (HrA : forall r, In r (filter (fun r => negb (copy_n (length ts) r)) (rules_of rs h)) ->
                       tabs_ok G C d /\ arity_ok C d /\ StronglySorted flt d /\ tyof C (head r) = Some ts).
        { intros r Hr. apply filter_In in Hr as [Hr _]. unfold rules_of in Hr. apply filter_In in Hr as [_ E].
          apply String.eqb_eq in E. rewrite E. auto. }
        unfold dI in GvI.
        assert (Hl : exists ml, geval G [] (XPrim (PMergeRows ts) [enc_rows i ts; da]) = Some (GL ml)).
        { unfold not_in in GvI. rewrite geval_foldr in GvI.
          destruct (geval G [] (XPrim (PMergeRows ts) [enc_rows i ts; da])) as [[| | | | | | | ml | | |]|];
            try discriminate; eauto. }
        destruct Hl as [ml Hl].
        rewrite geval_prim in Hl. cbn [gevals] in Hl.
        destruct (geval G [] (enc_rows i ts)) as [ve|] eqn:Ge; [| discriminate].
        destruct (geval G [] da) as [va|] eqn:Ga; [| discriminate].
        destruct (enc_rows_ok G [] i ts ivs ve HGi Ge) as [gi [-> [Hgi Li]]].
        destruct (cg_merge_ok (fun _ => C) (fun _ => d) ts _ XNil da G [] [] [] Hda HrA eq_refl eq_refl
                    (SSorted_nil _) (Forall_nil _) va Ga) as [olA [ovA [-> [HoA [SoA [LoA IoA]]]]]].
        cbn [prim_sem] in Hl. injection Hl as Hl.
        destruct (merge_rows_ok gi olA ivs ovA Hgi HoA Sivs SoA) as [mvs [Hmvs [Smvs Imvs]]].
        rewrite Hl in Hmvs.
        assert (Hl' : geval G [] (XPrim (PMergeRows ts) [enc_rows i ts; da]) = Some (GL ml)).
        { rewrite geval_prim. cbn [gevals]. rewrite Ge, Ga. cbn [prim_sem]. rewrite Hl. reflexivity. }
        destruct (not_in_ok G [] c ts cs cvs _ ml mvs vI HGc Hcs Scvs Hl' Hmvs GvI) as [insl [insv [-> [Hins Eins]]]].
        assert (Sins : StronglySorted rlt insv) by (rewrite Eins; apply sorted_filter_rlt, Smvs).
        destruct (run_defs_prefix ds _ _ HG') as [Gr HGr].
        assert (HCf : nth_error Gf c = Some (GA cs)).
        { destruct HGf as [y ->]. rewrite HGr, <- !app_assoc. apply nth_error_app_l, HGc. }
        assert (HIf : nth_error Gf gI = Some (GL insl)).
        { destruct HGf as [y ->]. rewrite HGr, <- !app_assoc. rewrite nth_error_app2 by (unfold gI; lia).
          unfold gI. rewrite <- HG, PeanoNat.Nat.sub_diag. reflexivity. }
        exists ent. split; [reflexivity |]. unfold ent. cbn [fst next_ins_h].
        pose proof (good_rows cs cvs Hcs) as Gcs. pose proof (good_rows insl insv Hins) as Gins.
        pose proof (rows_native_sorted insl insv Hins Sins) as SN.
        exists cs, insl. split; [exact HCf |]. split; [exact HIf |]. split; [exact SN |].
        split; [exact (gsorted_true row_cmp insl SN) |].
        apply forallb_forall. intros x Hx. apply negb_true_iff.
        apply gmem_absent; [exact (proj1 (Forall_forall _ _) Gins x Hx) | exact Gcs |].
        intros Hxc. destruct (proj1 (Forall_forall _ _) Gins x Hx) as [lx [vx [-> Dx]]].
        assert (Hvx : In vx insv) by (apply (decoded_in insl insv vx Hins); exists (GT lx); auto).
        rewrite Eins in Hvx. apply filter_In in Hvx as [_ Hnc].
        unfold inb in Hnc. destruct (in_dec (list_eq_dec value_eq_dec) vx cvs) as [Hin | Hnin]; [discriminate |].
        apply Hnin. apply (decoded_in cs cvs vx Hcs). exists (GT lx); auto.
      * refine (Hsem (G ++ [vI]) d _ (tabs_ok_app _ _ _ _ Ht) Ha Sd G' HG' Gf HGf j h' c' i' ts' cs cvs ivs Hj Hts' _ Hcs Scvs _ Sivs).
        -- rewrite length_app, HG. cbn. lia.
        -- apply nth_error_app_l, HGc.
        -- apply nth_error_app_l, HGi.
    + destruct (cg_head C rs h XNil) as [def|] eqn:Hdef; [| discriminate]. cbn [obind] in Hc.
      set (gN := gs_ng s) in Hc.
      set (ent := (XGlob gN, (dec_rows (XPrim (PMinusRows ts) [XPrim PToList [XGlob gN]; XPrim PToList [XGlob c]]) ts,
                              dec_rows (XPrim (PMinusRows ts) [XPrim PToList [XGlob c]; XPrim PToList [XGlob gN]]) ts))) in Hc.
      destruct (IH (add_def s def) (acc ++ [ent]) s' nexts Hc) as [ds [tl [Hds [Hn [Ltl Hsem]]]]].
      exists (def :: ds), (ent :: tl). cbn [add_def gs_defs gs_ng gs_ctx] in Hds.
      split; [rewrite Hds, <- app_assoc; reflexivity |].
      split; [rewrite Hn, <- app_assoc; reflexivity |]. split; [cbn; lia |].
      intros G d HG Ht Ha Sd G' HG' Gf HGf j h' c' i' ts' cs cvs ivs Hj Hts' HGc Hcs Scvs HGi Sivs.
      rewrite run_defs_cons in HG'. destruct (geval G [] def) as [g|] eqn:Hg; [| discriminate].
      destruct j as [|j]; cbn in Hj.
      * exists ent. split; [reflexivity |]. exact I.
      * refine (Hsem (G ++ [g]) d _ (tabs_ok_app _ _ _ _ Ht) Ha Sd G' HG' Gf HGf j h' c' i' ts' cs cvs ivs Hj Hts' _ Hcs Scvs _ Sivs).
        -- rewrite length_app, HG. cbn. lia.
        -- apply nth_error_app_l, HGc.
        -- apply nth_error_app_l, HGi.
Qed.

Timeout 300 Print Assumptions next_ins_h_eval.
Timeout 300 Print Assumptions cgh_next_ins_ok.

(** Every insertion of the generated step evaluates, on carried tables that
    stand for a state, once the step's definitions have all evaluated. The
    setup is [genh_tick_spec]'s, up to the next tables. *)
Theorem genh_ins_eval : forall fuel p g tabs s inputs Gf,
  genh fuel p = Some g -> crep p tabs s ->
  run_defs (map raw_rows (split_rels (gk_rels g) (norm inputs)) ++ tabs) (gp_defs (gk_step g)) = Some Gf ->
  exists es (tl : list (ge * (ge * ge))), gp_main (gk_step g) = XTup (es ++ map fst tl) /\
    length tl = length (gk_states g) /\
    forall j e, nth_error tl j = Some e -> next_ins_h Gf (fst e).
Proof.
  intros fuel p g tabs s inputs Gf Hg [Ltabs [Ss [Hsr Hst]]] Hr.
  unfold genh, genh_b in Hg; change (cgh_next_b true) with cgh_next in Hg.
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
  destruct (cgh_next (gs_ctx s1) (next_rules p) hs s1 []) as [[s2 nexts]|] eqn:Hs2; [| discriminate].
  cbn [obind] in Hg.
  destruct (all_some (map (fun r => match tabof (gs_ctx s2) r, lookup tys r with
                                    | Some T, Some ts => Some (T, ts) | _, _ => None end) outs0)) as [outt|] eqn:Hout;
    [| discriminate].
  cbn [obind] in Hg. injection Hg as <-.
  cbn [gk_step gk_rels gk_outs gk_states gp_defs gp_main] in Hr |- *.
  assert (Sin : StronglySorted flt (norm inputs)) by exact (proj2 (norm_spec inputs)).
  rewrite (split_rels_spec R (norm inputs) Sin SR) in Hr.
  set (Gr0 := map raw_rows (map (fun r => rel_args r (norm inputs)) R)) in *.
  set (Gin := Gr0 ++ tabs) in *.
  assert (LGr0 : length Gr0 = n) by (unfold Gr0; rewrite !length_map; reflexivity).
  assert (LGin : length Gin = n + k) by (unfold Gin; rewrite length_app, LGr0, Ltabs; reflexivity).
  destruct (cg_strata_ok fuel (strata p) s0 s1 Hfuel Hs1) as [ds1 [Hds1 [Hng1 [Hty1 [Hdom1 Hsem1]]]]].
  destruct (cgh_next_ins_ok (gs_ctx s1) (next_rules p) hs s1 [] s2 nexts Hs2) as [ds2 [tl [Hds2 [Hn [Ltl Hins]]]]].
  cbn [app] in Hn. subst nexts.
  rewrite Hds2, Hds1 in Hr. cbn [gs_defs s0] in Hr. rewrite !run_defs_app in Hr.
  destruct (run_defs Gin encs) as [G1|] eqn:HG1; [| discriminate].
  destruct (run_defs G1 ds1) as [G2|] eqn:HG2; [| discriminate].
  rename Hr into HGf.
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
  destruct (run_defs_prefix ds1 _ G2 HG2) as [G4 HG4].
  assert (HGin2 : forall x v, nth_error Gin x = Some v -> nth_error G2 x = Some v).
  { intros x v Hx. rewrite HG4, <- !app_assoc. apply nth_error_app_l, Hx. }
  assert (Lsins : length sins = k) by exact (all_some_length' _ _ _ Hsins).
  assert (Lhs : length hs = k) by (unfold hs; rewrite !length_combine, length_seq, Lsins; lia).
  exists (map (fun tt => dec_table (fst tt) (snd tt)) outt ++ map (fun x => fst (snd x)) tl ++
    map (fun x => snd (snd x)) tl), tl.
  split; [rewrite <- !app_assoc; reflexivity |].
  split; [rewrite Ltl; exact Lhs |].
  intros j e Ej.
  assert (Hjk : j < k) by (rewrite <- Lhs, <- Ltl; apply nth_error_Some; congruence).
  destruct (nth_error states j) as [h|] eqn:Hj; [| apply nth_error_None in Hj; unfold k in Hjk; lia].
  destruct (all_some_nth (lookup ridx) states sins j h Hsins Hj) as [i [Hri Hsi]].
  apply (lookup_combine_seq R 0 h NdR i) in Hri as [i0 [Hi0 Ei]]. cbn in Ei. subst i0.
  assert (Hhs : nth_error hs j = Some (h, (n + j, i))).
  { unfold hs. apply nth_error_combine'; [exact Hj |].
    apply nth_error_combine'; [apply nth_error_seq'; exact Hjk | exact Hsi]. }
  destruct (Hcar j h Hj) as [cs [ts [HGc [Hts [Hcs Lcs]]]]].
  assert (Hts1 : tyof (gs_ctx s1) h = Some ts) by (unfold tyof; rewrite Hty1; exact Hts).
  destruct (Hins G2 df LG2 Htf Haf Sdf Gf HGf Gf (ex_intro _ [] (eq_sym (app_nil_r Gf))) j h (n + j) i ts cs
              (rel_args h s) (rel_args h (norm inputs)) Hhs Hts1 (HGin2 _ _ HGc) Hcs (rel_args_sorted h s Ss)
              (HGin2 _ _ (Hrow h i Hi0)) (rel_args_sorted h _ Sin)) as [e0 [He0 Hent]].
  rewrite Ej in He0. injection He0 as <-. exact Hent.
Qed.

Timeout 300 Print Assumptions genh_ins_eval.

(** ** On the carried tables the step runs on ([GRef], [GirFrame.tagged]) *)

Lemma erase_GL_inv : forall y l', erase y = GL l' -> exists l, y = GL l /\ map erase l = l'.
Proof.
  intros y l' E. destruct y; cbn [erase] in E; try discriminate.
  injection E as <-. exists l. split; [reflexivity |]. symmetry. apply erase_es.
Qed.

Lemma sorted_map_erase : forall l, StronglySorted (fun a b => row_cmp a b = Lt) (map erase l) ->
  StronglySorted (fun a b => row_cmp a b = Lt) l.
Proof.
  induction l as [|x l IH]; intros S; [constructor |].
  cbn [map] in S. inversion S as [| ? ? Sl Fl]; subst. constructor; [exact (IH Sl) |].
  apply Forall_forall. intros y Hy. rewrite <- row_cmp_erase.
  exact (proj1 (Forall_forall _ _) Fl (erase y) (in_map _ _ _ Hy)).
Qed.

Theorem genh_ins_eval_tagged : forall fuel p g rows s inputs G,
  genh_checked fuel p = Some g -> crep p (map GA rows) s ->
  run_defs (map raw_rows (split_rels (gk_rels g) (norm inputs)) ++ tagged rows) (gp_defs (gk_step g)) = Some G ->
  exists es (tl : list (ge * (ge * ge))), gp_main (gk_step g) = XTup (es ++ map fst tl) /\
    length tl = length (gk_states g) /\
    forall j e ts c gI, nth_error tl j = Some e -> fst e = XPrim (PInsRows ts) [XGlob c; XGlob gI] ->
      exists ins, nth_error G gI = Some (GL ins) /\ StronglySorted (fun a b => row_cmp a b = Lt) ins /\
        forall jj old, nth_error G c = Some (GRef jj old) ->
          prim_sem (PInsRows ts) [GRef jj old; GL ins] = Some (GRef jj (gmerge row_cmp old ins)).
Proof.
  intros fuel p g rows s inputs G Hg Hc HG.
  unfold genh_checked in Hg. destruct (genh fuel p) as [g'|] eqn:Hh; [| discriminate].
  destruct (refree_prog (gk_step g') && frame_ok (gk_step g') (length (gk_rels g')) (length (gk_states g'))) eqn:Hok;
    [| discriminate]. injection Hg as ->. apply andb_true_iff in Hok as [Hrf _].
  unfold refree_prog in Hrf. apply andb_true_iff in Hrf as [Hrd _].
  assert (Rrows : forall j l, nth_error rows j = Some l -> map erase l = l).
  { intros j l Hj. destruct Hc as [Lc [_ [_ Hst]]].
    assert (Hjk : j < length (states_of p)) by (rewrite <- Lc, length_map; eapply nth_error_Some_length'; eauto).
    destruct (nth_error (states_of p) j) as [r|] eqn:Hr; [| apply nth_error_None in Hr; lia].
    destruct (Hst j r Hr) as [gs [ts [Hgs [_ [Hrows _]]]]]. rewrite nth_error_map, Hj in Hgs. injection Hgs as <-.
    exact (map_erase_refree l (rows_refree l _ Hrows)). }
  assert (Etag : map erase (tagged rows) = map GA rows).
  { unfold tagged. rewrite map_map. apply nth_error_ext. intros j. rewrite !nth_error_map.
    destruct (nth_error rows j) as [l|] eqn:Hj.
    - rewrite (nth_error_combine' (seq 0 (length rows)) rows j j l); [| | exact Hj].
      + cbn [option_map fst snd]. rewrite erase_GRef, (Rrows j l Hj). reflexivity.
      + apply nth_error_seq'. eapply nth_error_Some_length'; eauto.
    - destruct (nth_error (combine (seq 0 (length rows)) rows) j) eqn:E; [| reflexivity].
      exfalso. apply nth_error_None in Hj. apply nth_error_Some_length' in E.
      rewrite length_combine in E. lia. }
  pose proof (run_defs_erase _ _ _ Hrd HG) as HA.
  rewrite map_app, Etag, map_map in HA.
  replace (map (fun x => erase (raw_rows x)) (split_rels (gk_rels g) (norm inputs)))
    with (map raw_rows (split_rels (gk_rels g) (norm inputs))) in HA
    by (apply map_ext; intros; symmetry; apply raw_rows_refree).
  destruct (genh_ins_eval fuel p g (map GA rows) s inputs (map erase G) Hh Hc HA) as (es & tl & Main & Ltl & Hnext).
  exists es, tl. split; [exact Main |]. split; [exact Ltl |].
  intros j e ts c gI Ej Ee.
  pose proof (Hnext j e Ej) as N. rewrite Ee in N. cbn [next_ins_h] in N.
  destruct N as (cs & insl & Hcs & Hins & Sins & Gs & Ab).
  rewrite nth_error_map in Hcs, Hins.
  destruct (nth_error G gI) as [y|] eqn:Ey; [| discriminate]. cbn [option_map] in Hins. injection Hins as Hy.
  destruct (erase_GL_inv y insl Hy) as [ins [-> Eins]].
  exists ins. split; [reflexivity |]. split; [apply sorted_map_erase; rewrite Eins; exact Sins |].
  intros jj old Eold. rewrite Eold in Hcs. cbn [option_map] in Hcs.
  assert (Ecs : map erase old = cs).
  { rewrite erase_GRef in Hcs. injection Hcs as <-. reflexivity. }
  cbn [prim_sem]. rewrite <- ins_cond_erase, Eins, Ecs, Gs, Ab. reflexivity.
Qed.

Timeout 300 Print Assumptions genh_ins_eval_tagged.
