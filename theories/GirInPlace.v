(** * Correctness of the in-place carried-state code (M5)

    [GirGen.genh] is [genc] with, for a state relation that has a copy rule,
    the carried table itself as the next table, with the rows it gains
    inserted ([PInsRows]): the rows of the tick's input facts and of its
    other next rules that it does not have, found by binary search over
    whole rows ([mem_row]). [genh_tick_spec]: from carried tables that stand
    for a state, a tick that returns gives [tick]'s outputs, next tables that
    stand for [tick]'s next state, and exactly the facts gained and lost. *)

From Stdlib Require Import ZArith String List Bool Lia Sorting.Sorted.
From OC Require Import Types Order Expr Rules Safety Plan IncrProof Gir GirFacts GirGen GirProof GirCarried.
Import ListNotations.

Local Notation "'do' x <- a ; b" := (obind a (fun x => b))
  (at level 200, x name, a at level 100, b at level 200).

(** ** Binary search over whole rows *)

(** A row below the key. *)
Definition rbelow (kv vs : list value) : bool := match vals_cmp vs kv with Lt => true | _ => false end.

Lemma vals_cmp_trans : forall a b c, vals_cmp a b = Lt -> vals_cmp b c = Lt -> vals_cmp a c = Lt.
Proof. intros a b c H1 H2. rewrite vals_cmp_enc in *. eapply value_cmp_trans; eauto. Qed.

Lemma rbelow_prefix : forall kv (vss : list (list value)) i j vi vj,
  StronglySorted rlt vss -> i < j -> nth_error vss i = Some vi -> nth_error vss j = Some vj ->
  rbelow kv vj = true -> rbelow kv vi = true.
Proof.
  intros kv vss i j vi vj S Hij Hi Hj Hb.
  assert (Lt' : vals_cmp vi vj = Lt).
  { clear Hb. revert i j Hij Hi Hj. induction S as [| x l S IH F]; intros i j Hij Hi Hj; [destruct i; discriminate |].
    destruct i as [|i]; destruct j as [|j]; try lia; cbn in Hi, Hj.
    - injection Hi as <-. rewrite Forall_forall in F. apply F. eapply nth_error_In; eauto.
    - apply (IH i j); auto; lia. }
  unfold rbelow in *. destruct (vals_cmp vj kv) eqn:E; try discriminate.
  rewrite (vals_cmp_trans _ _ _ Lt' E). reflexivity.
Qed.

Lemma sorted_nth_lt : forall (vss : list (list value)) i j a b,
  StronglySorted rlt vss -> i < j -> nth_error vss i = Some a -> nth_error vss j = Some b -> vals_cmp a b = Lt.
Proof.
  intros vss i j a b S. revert i j. induction S as [| x l S IH F]; intros i j Hij Hi Hj; [destruct i; discriminate |].
  destruct i as [|i]; destruct j as [|j]; try lia; cbn in Hi, Hj.
  - injection Hi as <-. rewrite Forall_forall in F. apply F. eapply nth_error_In; eauto.
  - apply (IH i j); auto; lia.
Qed.

Definition rbs_inv (gs : list gv) (vss : list (list value)) (kv : list value) (st : gv) : Prop :=
  exists lo hi, st = GT [GI lo; GI hi] /\ (0 <= lo <= hi)%Z /\ (hi <= Z.of_nat (length gs))%Z /\
    (forall i vs, nth_error vss i = Some vs -> (Z.of_nat i < lo)%Z -> rbelow kv vs = true) /\
    (forall i vs, nth_error vss i = Some vs -> (hi <= Z.of_nat i)%Z -> rbelow kv vs = false).

Lemma rbs_step : forall G E T ts gs vss kg kv st st',
  nth_error G T = Some (GA gs) -> all_some (map row_args gs) = Some vss -> StronglySorted rlt vss ->
  row_args kg = Some kv -> rbs_inv gs vss kv st ->
  geval G (st :: kg :: E) (XPrim (PBin OLt) [XProj 2 0 (XVar 0); XProj 2 1 (XVar 0)]) = Some (GB true) ->
  geval G (st :: kg :: E)
    (XLet (XPrim (PBin ODiv) [XPrim (PBin OAdd) [XProj 2 0 (XVar 0); XProj 2 1 (XVar 0)]; XConst (GI 2)])
       (XIf (XPrim (PBin OLt) [XPrim (PRowCmp ts) [XPrim PGet [XGlob T; XVar 0]; XVar 2]; XConst (GI 0)])
            (XTup [XPrim (PBin OAdd) [XVar 0; XConst (GI 1)]; XProj 2 1 (XVar 1)])
            (XTup [XProj 2 0 (XVar 1); XVar 0]))) = Some st' ->
  rbs_inv gs vss kv st'.
Proof.
  intros G E T ts gs vss kg kv st st' HT Hv S Dk [lo [hi [-> [Hlo [Hhi [Hl Hr]]]]]] Hc Hb.
  cbn in Hc. injection Hc as Hc. apply Z.ltb_lt in Hc.
  cbn in Hb.
  destruct (in_range (lo + hi)); [| discriminate]. cbn in Hb.
  destruct (in_range ((lo + hi) / 2)) eqn:Rm; [| discriminate]. cbn in Hb.
  rewrite HT in Hb. cbn in Hb.
  assert (Hm : (lo <= (lo + hi) / 2 < hi)%Z)
    by (split; [apply Z.div_le_lower_bound | apply Z.div_lt_upper_bound]; lia).
  rewrite (proj2 (Z.leb_le 0 ((lo + hi) / 2))) in Hb by lia.
  set (m := ((lo + hi) / 2)%Z) in *.
  destruct (nth_error gs (Z.to_nat m)) as [x|] eqn:Ex; [| discriminate].
  destruct (all_some_nth_error _ _ _ _ _ Hv Ex) as [vsm [Rx Nm]].
  destruct x as [| | | | l | | | | | |]; try discriminate. cbn [row_args] in Rx.
  destruct kg as [| | | | lk | | | | | |]; try discriminate. cbn [row_args] in Dk.
  cbn in Hb. rewrite Rx, Dk in Hb. cbn in Hb.
  assert (Hbel : forall b, Z.ltb (cmp_int (vals_cmp vsm kv)) 0 = b -> rbelow kv vsm = b).
  { intros b <-. unfold rbelow. rewrite cmp_int_lt. destruct (vals_cmp vsm kv); reflexivity. }
  destruct (Z.ltb (cmp_int (vals_cmp vsm kv)) 0) eqn:Et; cbn in Hb.
  - destruct (in_range (m + 1)); [| discriminate]. cbn in Hb. injection Hb as <-.
    pose proof (Hbel true eq_refl) as B.
    exists (m + 1)%Z, hi. split; [reflexivity |]. split; [lia |]. split; [lia |]. split; [| exact Hr].
    intros i vs Hi Hlt. destruct (PeanoNat.Nat.eq_dec i (Z.to_nat m)) as [-> | Hne].
    + rewrite Nm in Hi. injection Hi as <-. exact B.
    + exact (rbelow_prefix _ vss i (Z.to_nat m) vs _ S ltac:(lia) Hi Nm B).
  - injection Hb as <-. pose proof (Hbel false eq_refl) as B.
    exists lo, m. split; [reflexivity |]. split; [lia |]. split; [lia |]. split; [exact Hl |].
    intros i vs Hi Hge. destruct (PeanoNat.Nat.eq_dec i (Z.to_nat m)) as [-> | Hne].
    + rewrite Nm in Hi. injection Hi as <-. exact B.
    + destruct (rbelow kv vs) eqn:Bv; [| reflexivity].
      rewrite (rbelow_prefix _ vss (Z.to_nat m) i _ vs S ltac:(lia) Nm Hi Bv) in B. discriminate.
Qed.

Theorem rbsearch_ok : forall G E T ts gs vss kg kv lo,
  nth_error G T = Some (GA gs) -> all_some (map row_args gs) = Some vss -> StronglySorted rlt vss ->
  row_args kg = Some kv ->
  geval G (kg :: E) (rbsearch T ts) = Some (GI lo) ->
  (0 <= lo <= Z.of_nat (length gs))%Z /\
  forall i vs, nth_error vss i = Some vs -> ((Z.of_nat i < lo)%Z <-> rbelow kv vs = true).
Proof.
  intros G E T ts gs vss kg kv lo HT Hv S Dk Hg. unfold rbsearch in Hg.
  rewrite geval_proj in Hg. match type of Hg with context [geval ?a ?b ?w] => destruct (geval a b w) as [sf|] eqn:W; [| discriminate] end.
  rewrite geval_while in W. cbn [geval] in W.
  rewrite HT in W. cbn [prim_sem] in W.
  destruct (in_range (Z.of_nat (length gs))) eqn:Rl; [| discriminate].
  apply (while_inv G (kg :: E) _ _ (rbs_inv gs vss kv)) in W.
  - destruct W as [[lo' [hi' [-> [Hlo [Hhi [Hl Hr]]]]]] Hc].
    cbn in Hg. injection Hg as <-. cbn in Hc. injection Hc as Hc. apply Z.ltb_ge in Hc.
    split; [lia |]. intros i vs Hi. split; [apply Hl, Hi |].
    intros Hb. destruct (Z_lt_le_dec (Z.of_nat i) lo') as [L | L]; [exact L |].
    rewrite (Hr i vs Hi ltac:(lia)) in Hb. discriminate.
  - exists 0%Z, (Z.of_nat (length gs)). split; [reflexivity |]. split; [lia |]. split; [lia |].
    split; [intros i vs _ H; lia |].
    intros i vs Hi H. exfalso. apply nth_error_Some_length' in Hi. rewrite (all_some_length' _ _ _ Hv) in Hi. lia.
  - intros st st' Hinv Hc Hb. apply (rbs_step G E T ts gs vss kg kv st st' HT Hv S Dk Hinv Hc Hb).
Qed.

(** Membership of the row at local 0, by the search. *)
Theorem mem_row_ok : forall G E T ts gs vss kg kv b,
  nth_error G T = Some (GA gs) -> all_some (map row_args gs) = Some vss -> StronglySorted rlt vss ->
  row_args kg = Some kv ->
  geval G (kg :: E) (mem_row T ts) = Some b ->
  b = GB (if in_dec (list_eq_dec value_eq_dec) kv vss then true else false).
Proof.
  intros G E T ts gs vss kg kv b HT Hv S Dk Hg. unfold mem_row in Hg. rewrite geval_let in Hg.
  destruct (geval G (kg :: E) (rbsearch T ts)) as [lov|] eqn:Hlo; [| discriminate].
  assert (Hlov : exists lo, lov = GI lo).
  { unfold rbsearch in Hlo. rewrite geval_proj in Hlo.
    match type of Hlo with context [geval ?a ?b ?w] => destruct (geval a b w) as [sf|] eqn:W; [| discriminate] end.
    rewrite geval_while in W. cbn [geval] in W. rewrite HT in W. cbn [prim_sem] in W.
    destruct (in_range (Z.of_nat (length gs))); [| discriminate].
    apply (while_inv G (kg :: E) _ _ (rbs_inv gs vss kv)) in W.
    - destruct W as [[lo' [hi' [-> _]]] _]. cbn in Hlo. injection Hlo as <-. eauto.
    - exists 0%Z, (Z.of_nat (length gs)). split; [reflexivity |]. split; [lia |]. split; [lia |].
      split; [intros i vs _ H; lia |].
      intros i vs Hi H. exfalso. apply nth_error_Some_length' in Hi. rewrite (all_some_length' _ _ _ Hv) in Hi. lia.
    - intros st st' Hinv Hc Hb. apply (rbs_step G E T ts gs vss kg kv st st' HT Hv S Dk Hinv Hc Hb). }
  destruct Hlov as [lo ->].
  destruct (rbsearch_ok G E T ts gs vss kg kv lo HT Hv S Dk Hlo) as [Hb0 Hbel].
  assert (Lg : length vss = length gs) by exact (all_some_length' _ _ _ Hv).
  rewrite geval_if in Hg. cbn [geval nth_error] in Hg. rewrite HT in Hg. cbn [prim_sem] in Hg.
  destruct (in_range (Z.of_nat (length gs))); [| discriminate]. cbn in Hg.
  destruct (Z.ltb lo (Z.of_nat (length gs))) eqn:Llt; cbn in Hg.
  - apply Z.ltb_lt in Llt.
    rewrite (proj2 (Z.leb_le 0 lo)) in Hg by lia.
    destruct (nth_error gs (Z.to_nat lo)) as [x|] eqn:Ex; [| discriminate].
    destruct (all_some_nth_error _ _ _ _ _ Hv Ex) as [vsx [Rx Nx]].
    destruct x as [| | | | l | | | | | |]; try discriminate. cbn [row_args] in Rx.
    destruct kg as [| | | | lk | | | | | |]; try discriminate. cbn [row_args] in Dk.
    cbn in Hg. rewrite Rx, Dk in Hg. cbn in Hg. injection Hg as <-.
    f_equal.
    destruct (in_dec (list_eq_dec value_eq_dec) kv vss) as [Hin | Hnin].
    + destruct (In_nth_error _ _ Hin) as [j Hj].
      (* rows before lo are below kv, the row at lo is not *)
      assert (Bx : rbelow kv vsx = false).
      { destruct (rbelow kv vsx) eqn:B; [| reflexivity]. apply (proj2 (Hbel _ _ Nx)) in B. lia. }
      assert (Bj : rbelow kv kv = false) by (unfold rbelow; rewrite vals_cmp_refl; reflexivity).
      assert (Hjlo : ~ (Z.of_nat j < lo)%Z) by (intros H; rewrite (proj1 (Hbel j kv Hj) H) in Bj; discriminate).
      destruct (PeanoNat.Nat.eq_dec j (Z.to_nat lo)) as [-> | Hne].
      * rewrite Nx in Hj. injection Hj as ->. rewrite vals_cmp_refl. reflexivity.
      * (* j > lo: the row at lo is strictly below the one at j, which is kv *)
        exfalso. assert (Hn : Z.to_nat lo < j) by lia.
        unfold rbelow in Bx. rewrite (sorted_nth_lt vss _ _ _ _ S Hn Nx Hj) in Bx. discriminate.
    + destruct (vals_cmp vsx kv) eqn:Ec; try reflexivity.
      apply vals_cmp_eq in Ec. subst. exfalso. apply Hnin. eapply nth_error_In; eauto.
  - injection Hg as <-. f_equal. apply Z.ltb_ge in Llt.
    destruct (in_dec (list_eq_dec value_eq_dec) kv vss) as [Hin | Hnin]; [| reflexivity].
    exfalso. destruct (In_nth_error _ _ Hin) as [j Hj].
    assert (Hjl : j < length gs) by (rewrite <- Lg; eapply nth_error_Some_length'; eauto).
    assert (Bj : rbelow kv kv = false) by (unfold rbelow; rewrite vals_cmp_refl; reflexivity).
    rewrite (proj1 (Hbel j kv Hj) ltac:(lia)) in Bj. discriminate.
Qed.

Lemma foldr_go_nil : forall G rho b vi, foldr_go G rho b vi [] = Some vi.
Proof. reflexivity. Qed.

Lemma foldr_go_cons : forall G rho b vi x xs, foldr_go G rho b vi (x :: xs) =
  match foldr_go G rho b vi xs with Some acc => geval G (x :: acc :: rho) b | None => None end.
Proof. reflexivity. Qed.

Definition inb (vss : list (list value)) (vs : list value) : bool :=
  if in_dec (list_eq_dec value_eq_dec) vs vss then true else false.

(** The rows of a list that a table does not have, in order. *)
Theorem not_in_ok : forall G E T ts gs vss l ml mvs v,
  nth_error G T = Some (GA gs) -> all_some (map row_args gs) = Some vss -> StronglySorted rlt vss ->
  geval G E l = Some (GL ml) -> all_some (map row_args ml) = Some mvs ->
  geval G E (not_in T ts l) = Some v ->
  exists ol ovs, v = GL ol /\ all_some (map row_args ol) = Some ovs /\ ovs = filter (fun vs => negb (inb vss vs)) mvs.
Proof.
  intros G E T ts gs vss l ml mvs v HT Hv S Hl Hm Hg. unfold not_in in Hg. rewrite geval_foldr, Hl in Hg.
  cbn [geval] in Hg. clear Hl. revert mvs v Hm Hg.
  induction ml as [|x ml IH]; intros mvs v Hm Hg.
  - rewrite foldr_go_nil in Hg. injection Hg as <-. cbn in Hm. injection Hm as <-. exists [], []. auto.
  - rewrite foldr_go_cons in Hg. destruct (foldr_go G E _ (GL []) ml) as [a|] eqn:Ea; [| discriminate].
    cbn [map all_some] in Hm. destruct (row_args x) as [vsx|] eqn:Rx; [| discriminate].
    destruct (all_some (map row_args ml)) as [mvs'|] eqn:Hm'; [| discriminate]. injection Hm as <-.
    destruct (IH mvs' a eq_refl eq_refl) as [ol [ovs [-> [Ho Eo]]]].
    rewrite geval_if in Hg. destruct (geval G (x :: GL ol :: E) (mem_row T ts)) as [b|] eqn:Hb; [| discriminate].
    rewrite (mem_row_ok G (GL ol :: E) T ts gs vss x vsx b HT Hv S Rx Hb) in Hg.
    cbn [filter]. unfold inb at 1. destruct (in_dec (list_eq_dec value_eq_dec) vsx vss) as [Hin | Hnin]; cbn in Hg.
    + injection Hg as <-. exists ol, ovs. auto.
    + injection Hg as <-. exists (x :: ol), (vsx :: ovs). split; [reflexivity |]. cbn. rewrite Rx, Ho, Eo. auto.
Qed.

Lemma gsorted_true : forall (cmp : gv -> gv -> comparison) l, StronglySorted (fun a b => cmp a b = Lt) l -> gsorted cmp l = true.
Proof.
  intros cmp l S. induction S as [| x l S IH F]; [reflexivity |]. destruct l as [|y l]; [reflexivity |].
  cbn. inversion F as [| ? ? Fy _]; subst. rewrite Fy. exact IH.
Qed.

Lemma gmem_absent : forall x cs, good_row x -> Forall good_row cs -> ~ In x cs -> gmem row_cmp x cs = false.
Proof.
  intros x cs Gx Gc Hn. unfold gmem. apply not_true_iff_false. intros H. apply existsb_exists in H as [y [Hy E]].
  destruct (row_cmp x y) eqn:C; try discriminate.
  apply Hn. rewrite (row_cmp_heq x y Gx (proj1 (Forall_forall _ _) Gc y Hy) C). exact Hy.
Qed.

(** The facts of [h] its next rules give. *)
Definition nfacts (rs : list rule) (d : db) (h : rel) (vs : list value) : Prop :=
  exists r, In r (rules_of rs h) /\ In (h, vs) (rule_out d r).

Definition next_entry_h (rs : list rule) (d : db) (h : rel) (ts : list ty) (cvs : list (list value))
    (Gf : list gv) (e : ge * (ge * ge)) : Prop :=
  (forall v, geval Gf [] (fst e) = Some v ->
     exists ol ovs, v = GA ol /\ all_some (map row_args ol) = Some ovs /\ StronglySorted rlt ovs /\
       Forall (fun vs => length vs = length ts) ovs /\ (forall vs, In vs ovs <-> nfacts rs d h vs)) /\
  (forall v, geval Gf [] (fst (snd e)) = Some v ->
     exists vr, v = raw_rows vr /\ StronglySorted rlt vr /\ forall vs, In vs vr <-> nfacts rs d h vs /\ ~ In vs cvs) /\
  (forall v, geval Gf [] (snd (snd e)) = Some v ->
     exists vr, v = raw_rows vr /\ StronglySorted rlt vr /\ forall vs, In vs vr <-> In vs cvs /\ ~ nfacts rs d h vs).

Lemma sorted_filter_rlt : forall (f : list value -> bool) l, StronglySorted rlt l -> StronglySorted rlt (filter f l).
Proof.
  intros f l S. induction S as [| x l S IH F]; [constructor |]. cbn. destruct (f x); [| exact IH].
  constructor; [exact IH |]. rewrite Forall_forall in *. intros y Hy. apply filter_In in Hy as [Hy _]. exact (F y Hy).
Qed.

Lemma cgh_next_ok : forall C rs hs s acc s' nexts,
  cgh_next C rs hs s acc = Some (s', nexts) ->
  exists ds tl, gs_defs s' = gs_defs s ++ ds /\ gs_ng s' = gs_ng s + length ds /\ gs_ctx s' = gs_ctx s /\
    nexts = acc ++ tl /\ length tl = length hs /\
    forall G d, length G = gs_ng s -> tabs_ok G C d -> arity_ok C d -> StronglySorted flt d ->
    forall G', run_defs G ds = Some G' -> forall Gf, (exists x, Gf = G' ++ x) ->
    forall j h c i ts cs cvs ivs, nth_error hs j = Some (h, (c, i)) -> tyof C h = Some ts ->
      nth_error G c = Some (GA cs) -> all_some (map row_args cs) = Some cvs -> StronglySorted rlt cvs ->
      nth_error G i = Some (raw_rows ivs) -> StronglySorted rlt ivs ->
      (forall vs, In (h, vs) d <-> In vs cvs \/ In vs ivs) ->
      exists e, nth_error tl j = Some e /\ next_entry_h rs d h ts cvs Gf e.
Proof.
  intros C rs hs. induction hs as [|[h [c i]] hs IH]; intros s acc s' nexts Hc; cbn [cgh_next] in Hc.
  - injection Hc as <- <-. exists [], []. rewrite !app_nil_r, PeanoNat.Nat.add_0_r. repeat split; auto.
    intros G d _ _ _ _ G' _ Gf _ j h c i ts cs cvs ivs Hj. destruct j; discriminate.
  - destruct (tyof C h) as [ts|] eqn:Hts; [| discriminate]. cbn [obind] in Hc.
    destruct (existsb (copy_n (length ts)) (rules_of rs h)) eqn:Hcp.
    + (* a copy rule: the carried table with the rows it gains *)
      destruct (cg_merge (fun _ => C) ts (filter (fun r => negb (copy_n (length ts) r)) (rules_of rs h)) XNil)
        as [da|] eqn:Hda; [| discriminate]. cbn [obind] in Hc.
      set (gI := gs_ng s) in Hc.
      set (dI := not_in c ts (XPrim (PMergeRows ts) [enc_rows i ts; da])) in Hc.
      set (ent := (XPrim (PInsRows ts) [XGlob c; XGlob gI], (dec_rows (XGlob gI) ts, XNil))) in Hc.
      destruct (IH (add_def s dI) (acc ++ [ent]) s' nexts Hc) as [ds [tl [Hds [Hng [Hctx [Hn [Ltl Hsem]]]]]]].
      exists (dI :: ds), (ent :: tl). cbn [add_def gs_defs gs_ng gs_ctx] in Hds, Hng, Hctx.
      split; [rewrite Hds, <- app_assoc; reflexivity |]. split; [rewrite Hng; cbn; lia |]. split; [exact Hctx |].
      split; [rewrite Hn, <- app_assoc; reflexivity |]. split; [cbn; lia |].
      intros G d HG Ht Ha Sd G' HG' Gf HGf j h' c' i' ts' cs cvs ivs Hj Hts' HGc Hcs Scvs HGi Sivs Hdh.
      rewrite run_defs_cons in HG'. destruct (geval G [] dI) as [vI|] eqn:GvI; [| discriminate].
      destruct j as [|j]; cbn in Hj.
      * injection Hj as <- <- <-. rewrite Hts in Hts'. injection Hts' as <-.
        (* the other rules' rows *)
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
        assert (Iins : forall vs, In vs insv <-> (In vs ivs \/ In vs ovA) /\ ~ In vs cvs).
        { intros vs. rewrite Eins, filter_In, Imvs. unfold inb.
          destruct (in_dec (list_eq_dec value_eq_dec) vs cvs); cbn; intuition discriminate. }
        (* the copy rule's rows are h's facts *)
        assert (Hcopy : forall vs, In (h, vs) d -> nfacts rs d h vs).
        { intros vs Hvs. apply existsb_exists in Hcp as [r [Hr Hcr]]. exists r. split; [exact Hr |].
          apply (copy_n_out _ r d Hcr). unfold rules_of in Hr. apply filter_In in Hr as [_ E]. apply String.eqb_eq in E.
          split; [exact Hvs |]. split; [exact (eq_sym E) |].
          apply (Ha h ts (h, vs) Hts). unfold slice. apply filter_In. split; [exact Hvs | apply String.eqb_refl]. }
        assert (Hnext : forall vs, nfacts rs d h vs <-> In vs cvs \/ In vs ivs \/ In vs ovA).
        { intros vs. rewrite <- or_assoc, <- Hdh. unfold nfacts. rewrite IoA. split.
          - intros [r [Hr Hf]]. destruct (copy_n (length ts) r) eqn:Hcr.
            + left. apply (copy_n_out _ r d Hcr) in Hf as [Hf _]. exact Hf.
            + right. right. exists r. split; [apply filter_In; split; [exact Hr | rewrite Hcr; reflexivity] |].
              unfold rules_of in Hr. apply filter_In in Hr as [_ E]. apply String.eqb_eq in E. rewrite E. exact Hf.
          - intros [Hf | [[] | [r [Hr Hf]]]]; [exact (Hcopy vs Hf) |].
            apply filter_In in Hr as [Hr _]. exists r. split; [exact Hr |].
            unfold rules_of in Hr. apply filter_In in Hr as [_ E]. apply String.eqb_eq in E. rewrite <- E. exact Hf. }
        assert (Lh : forall vs, In (h, vs) d -> length vs = length ts).
        { intros vs Hvs. apply (Ha h ts (h, vs) Hts). unfold slice. apply filter_In. split; [exact Hvs | apply String.eqb_refl]. }
        destruct (run_defs_prefix ds _ _ HG') as [Gr HGr].
        assert (Hext : forall k x, nth_error G k = Some x -> nth_error Gf k = Some x).
        { intros k x Hk. destruct HGf as [y ->]. rewrite HGr, <- !app_assoc. apply nth_error_app_l, Hk. }
        assert (HIf : nth_error Gf gI = Some (GL insl)).
        { destruct HGf as [y ->]. rewrite HGr, <- !app_assoc. rewrite nth_error_app2 by (unfold gI; lia).
          unfold gI. rewrite <- HG, PeanoNat.Nat.sub_diag. reflexivity. }
        exists ent. split; [reflexivity |]. split; [| split].
        -- (* the next table *)
           intros v Hv. unfold ent in Hv. cbn [fst] in Hv. rewrite geval_prim in Hv. cbn [gevals geval] in Hv.
           rewrite (Hext c _ HGc), HIf in Hv. cbn [prim_sem] in Hv.
           pose proof (good_rows cs cvs Hcs) as Gcs. pose proof (good_rows insl insv Hins) as Gins.
           rewrite (gsorted_true row_cmp insl (rows_native_sorted insl insv Hins Sins)) in Hv.
           assert (Hab : forallb (fun x => negb (gmem row_cmp x cs)) insl = true).
           { apply forallb_forall. intros x Hx. apply negb_true_iff.
             apply gmem_absent; [exact (proj1 (Forall_forall _ _) Gins x Hx) | exact Gcs |].
             intros Hxc. destruct (proj1 (Forall_forall _ _) Gins x Hx) as [lx [vx [-> Dx]]].
             assert (Hvx : In vx insv) by (apply (decoded_in insl insv vx Hins); exists (GT lx); auto).
             apply Iins in Hvx as [_ Hnc]. apply Hnc. apply (decoded_in cs cvs vx Hcs). exists (GT lx); auto. }
           rewrite Hab in Hv. cbn in Hv. injection Hv as <-.
           destruct (merge_rows_ok cs insl cvs insv Hcs Hins Scvs Sins) as [vm [Hvm [Svm Ivm]]].
           exists (gmerge row_cmp cs insl), vm. split; [reflexivity |]. split; [exact Hvm |]. split; [exact Svm |].
           assert (Inx : forall vs, In vs vm <-> nfacts rs d h vs).
           { intros vs. rewrite Ivm, Iins, Hnext.
             destruct (in_dec (list_eq_dec value_eq_dec) vs cvs); tauto. }
           split; [| exact Inx].
           apply Forall_forall. intros vs Hvs. apply Inx, Hnext in Hvs as [Hvs | [Hvs | Hvs]].
           ++ apply Lh, Hdh. left. exact Hvs.
           ++ apply Lh, Hdh. right. exact Hvs.
           ++ exact (proj1 (Forall_forall _ _) LoA vs Hvs).
        -- (* added: the rows inserted *)
           intros v Hv. unfold ent in Hv. cbn [fst snd] in Hv.
           assert (HGI : geval Gf [] (XGlob gI) = Some (GL insl)) by exact HIf.
           destruct (dec_rows_ok Gf [] (XGlob gI) ts insl v HGI Hv) as [vss [-> Hvss]].
           rewrite Hins in Hvss. injection Hvss as <-. exists insv. split; [reflexivity |]. split; [exact Sins |].
           intros vs. rewrite Iins, Hnext. destruct (in_dec (list_eq_dec value_eq_dec) vs cvs); tauto.
        -- (* removed: nothing *)
           intros v Hv. unfold ent in Hv. cbn [fst snd geval] in Hv. injection Hv as <-.
           exists []. split; [reflexivity |]. split; [constructor |].
           intros vs. split; [intros [] |]. intros [Hin Hno]. apply Hno, Hnext. left. exact Hin.
      * refine (Hsem (G ++ [vI]) d _ (tabs_ok_app _ _ _ _ Ht) Ha Sd G' HG' Gf HGf j h' c' i' ts' cs cvs ivs Hj Hts' _ Hcs Scvs _ Sivs Hdh).
        -- rewrite length_app, HG. cbn. lia.
        -- apply nth_error_app_l, HGc.
        -- apply nth_error_app_l, HGi.
    + (* no copy rule: the next table from the rules, both deltas *)
      destruct (cg_head C rs h XNil) as [def|] eqn:Hdef; [| discriminate]. cbn [obind] in Hc.
      set (gN := gs_ng s) in Hc.
      set (ent := (XGlob gN, (dec_rows (XPrim (PMinusRows ts) [XPrim PToList [XGlob gN]; XPrim PToList [XGlob c]]) ts,
                              dec_rows (XPrim (PMinusRows ts) [XPrim PToList [XGlob c]; XPrim PToList [XGlob gN]]) ts))) in Hc.
      destruct (IH (add_def s def) (acc ++ [ent]) s' nexts Hc) as [ds [tl [Hds [Hng [Hctx [Hn [Ltl Hsem]]]]]]].
      exists (def :: ds), (ent :: tl). cbn [add_def gs_defs gs_ng gs_ctx] in Hds, Hng, Hctx.
      split; [rewrite Hds, <- app_assoc; reflexivity |]. split; [rewrite Hng; cbn; lia |]. split; [exact Hctx |].
      split; [rewrite Hn, <- app_assoc; reflexivity |]. split; [cbn; lia |].
      intros G d HG Ht Ha Sd G' HG' Gf HGf j h' c' i' ts' cs cvs ivs Hj Hts' HGc Hcs Scvs HGi Sivs Hdh.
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
        assert (Io' : forall vs, In vs ovs <-> nfacts rs d h vs) by (intros vs; rewrite Io; cbn; unfold nfacts; tauto).
        exists ent. split; [reflexivity |]. split; [| split].
        -- intros v Hv. unfold ent in Hv. cbn [fst geval] in Hv. rewrite HNf in Hv. injection Hv as <-.
           exists ol, ovs. auto.
        -- intros v Hv. destruct (delta_ok Gf [] gN c ts ol cs ovs cvs v HNf HCf Hod Hcs So Scvs Hv) as [vr [-> [Svr Ivr]]].
           exists vr. split; [reflexivity |]. split; [exact Svr |]. intros vs. rewrite Ivr, Io'. reflexivity.
        -- intros v Hv. destruct (delta_ok Gf [] c gN ts cs ol cvs ovs v HCf HNf Hcs Hod Scvs So Hv) as [vr [-> [Svr Ivr]]].
           exists vr. split; [reflexivity |]. split; [exact Svr |]. intros vs. rewrite Ivr, Io'. reflexivity.
      * refine (Hsem (G ++ [g]) d _ (tabs_ok_app _ _ _ _ Ht) Ha Sd G' HG' Gf HGf j h' c' i' ts' cs cvs ivs Hj Hts' _ Hcs Scvs _ Sivs Hdh).
        -- rewrite length_app, HG. cbn. lia.
        -- apply nth_error_app_l, HGc.
        -- apply nth_error_app_l, HGi.
Qed.

(** ** The theorem *)

Theorem genh_tick_spec : forall fuel p g tabs s inputs tabs' a dl outs,
  genh fuel p = Some g -> crep p tabs s ->
  genc_tick g tabs inputs = Some (tabs', a, dl, outs) ->
  exists s', tick fuel p s inputs = Some (s', outs) /\ crep p tabs' s' /\ a = fresh s' s /\ dl = fresh s s'.
Proof.
  intros fuel p g tabs s inputs tabs' a dl outs Hg [Ltabs [Ss [Hsr Hst]]] Hr.
  unfold genh in Hg.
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
  unfold genc_tick in Hr. cbn [gk_step gk_rels gk_outs gk_states gp_defs gp_main] in Hr.
  assert (Sin : StronglySorted flt (norm inputs)) by exact (proj2 (norm_spec inputs)).
  rewrite (split_rels_spec R (norm inputs) Sin SR) in Hr.
  unfold ir_step, ir_step_ref, run_prog in Hr. cbn [gp_defs gp_main] in Hr.
  set (Gr0 := map raw_rows (map (fun r => rel_args r (norm inputs)) R)) in *.
  set (Gin := Gr0 ++ tabs) in *.
  assert (LGr0 : length Gr0 = n) by (unfold Gr0; rewrite !length_map; reflexivity).
  assert (LGin : length Gin = n + k) by (unfold Gin; rewrite length_app, LGr0, Ltabs; reflexivity).
  destruct (cg_strata_ok fuel (strata p) s0 s1 Hfuel Hs1) as [ds1 [Hds1 [Hng1 [Hty1 [Hdom1 Hsem1]]]]].
  destruct (cgh_next_ok (gs_ctx s1) (next_rules p) hs s1 [] s2 nexts Hs2) as [ds2 [tl [Hds2 [Hng2 [Hctx2 [Hn [Ltl Hsem2]]]]]]].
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
            lookup tys h = Some ts /\ next_entry_h (next_rules p) df h ts (rel_args h s) Gf e).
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
                (HGin2 _ _ (Hrow h i Hi')) (rel_args_sorted h _ Sin) Hdh) as [e [He Hent]].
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
  set (L4 := map fst tl) in Hr.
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
            cols D h = Some ts /\ nth_error res (no + k + k + j) = Some (GA ol) /\ all_some (map row_args ol) = Some ovs /\
            ovs = rel_args h s' /\ Forall (fun vs => length vs = length ts) ovs /\
            (exists va, nth_error rows (no + j) = Some va /\ StronglySorted rlt va /\
               forall vs, In vs va <-> In (h, vs) s' /\ ~ In (h, vs) s) /\
            (exists vd, nth_error rows (no + k + j) = Some vd /\ StronglySorted rlt vd /\
               forall vs, In vs vd <-> In (h, vs) s /\ ~ In (h, vs) s')).
  { intros j h Hj. assert (Hjk : j < k) by (apply nth_error_Some_length' in Hj; exact Hj).
    destruct (Hnext j h Hj) as [e [ts [He [Hts [Htab [Hadd Hrem]]]]]].
    destruct (Hcomp (no + k + k + j) (fst e)) as [vt [Hvt Gvt]].
    { rewrite nth_error_app2 by lia. replace (no + k + k + j - length L1) with (k + k + j) by lia.
      rewrite nth_error_app2 by lia. replace (k + k + j - length L2) with (k + j) by lia.
      rewrite nth_error_app2 by lia. replace (k + j - length L3) with j by lia.
      unfold L4. rewrite nth_error_map, He. reflexivity. }
    destruct (Htab vt Gvt) as [ol [ovs [-> [Hod [So [Lo Io]]]]]].
    assert (Hnf : forall vs, nfacts (next_rules p) df h vs <-> In (h, vs) s') by (intros vs; rewrite Hs'iff; reflexivity).
    assert (Iovs : forall vs, In vs ovs <-> In (h, vs) s') by (intros vs; rewrite Io; apply Hnf).
    exists e, ts, ol, ovs. split; [exact He |].
    split; [rewrite <- (lookup_tys D R tys Htys h); [exact Hts |];
            apply nth_error_In in Hj; unfold states in Hj; apply filter_In in Hj as [Hj _]; exact Hj |].
    split; [exact Hvt |]. split; [exact Hod |].
    split; [apply rlt_unique; [exact So | apply rel_args_sorted, Ss' |]; intros vs; rewrite in_rel_args; apply Iovs |].
    split; [exact Lo |]. split.
    - destruct (Hcomp (no + j) (fst (snd e))) as [v [Hv Gv]].
      { rewrite nth_error_app2 by lia. replace (no + j - length L1) with j by lia.
        rewrite nth_error_app1 by lia. unfold L2. rewrite nth_error_map, He. reflexivity. }
      destruct (Hadd v Gv) as [vr [-> [Svr Ivr]]]. exists vr. split; [exact (Hrowx (no + j) _ vr ltac:(lia) Hv eq_refl) |].
      split; [exact Svr |]. intros vs. rewrite Ivr, Hnf, in_rel_args. reflexivity.
    - destruct (Hcomp (no + k + j) (snd (snd e))) as [v [Hv Gv]].
      { rewrite nth_error_app2 by lia. replace (no + k + j - length L1) with (k + j) by lia.
        rewrite nth_error_app2 by lia. replace (k + j - length L2) with j by lia.
        rewrite nth_error_app1 by lia. unfold L3. rewrite nth_error_map, He. reflexivity. }
      destruct (Hrem v Gv) as [vr [-> [Svr Ivr]]]. exists vr. split; [exact (Hrowx (no + k + j) _ vr ltac:(lia) Hv eq_refl) |].
      split; [exact Svr |]. intros vs. rewrite Ivr, Hnf, in_rel_args. reflexivity. }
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
    + rewrite <- Htabs', nth_error_skipn. exact HN.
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

(** ** Loading and dumping (the same programs as [genc]'s) *)

Lemma genh_shape : forall fuel p g, genh fuel p = Some g ->
  exists tys stys, all_some (map (fun r => option_map (fun ts => (r, ts)) (cols (decls p) r)) (rsort (map rname (decls p)))) = Some tys /\
    all_some (map (lookup tys) (states_of p)) = Some stys /\ gk_states g = states_of p /\
    rstrict (rsort (map rname (decls p))) = true /\
    gk_load g = mk_gprog (map (fun jt => XPrim PArr [enc_rows (fst jt) (snd jt)]) (combine (seq 0 (length (states_of p))) stys))
                         (XTup (map XGlob (seq (length (states_of p)) (length (states_of p))))) /\
    gk_dump g = mk_gprog [] (XTup (map (fun jt => dec_table (fst jt) (snd jt)) (combine (seq 0 (length (states_of p))) stys))).
Proof.
  intros fuel p g Hg. unfold genh in Hg.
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
  match type of Hg with context [cgh_next ?C ?rs ?hs ?s ?a] => destruct (cgh_next C rs hs s a) as [[s2 nexts]|]; [| discriminate] end.
  cbn [obind] in Hg.
  match type of Hg with context [all_some ?l] => destruct (all_some l) as [outt|]; [| discriminate] end.
  cbn [obind] in Hg. injection Hg as <-.
  exists tys, stys. repeat split; auto.
Qed.

Theorem genh_load_spec : forall fuel p g s tabs,
  genh fuel p = Some g -> StronglySorted flt s -> (forall f, In f s -> In (fst f) (states_of p)) ->
  genc_load g s = Some tabs -> crep p tabs s.
Proof.
  intros fuel p g s tabs Hg Ss Hsr Hl.
  destruct (genh_shape fuel p g Hg) as [tys [stys [Htys [Hstys [Hst [Hrs [Hload _]]]]]]].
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

Theorem genh_dump_spec : forall fuel p g tabs s s2,
  genh fuel p = Some g -> crep p tabs s -> genc_dump g tabs = Some s2 -> s2 = s.
Proof.
  intros fuel p g tabs s s2 Hg [Ltabs [Ss [Hsr Hst]]] Hd.
  destruct (genh_shape fuel p g Hg) as [tys [stys [Htys [Hstys [Hgst [Hrs [_ Hdump]]]]]]].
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
