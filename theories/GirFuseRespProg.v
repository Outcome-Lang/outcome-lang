(** * Fusion, part (iii)-(iv): the view replaced by a light table

    After [GirFuseView.view_prog], app's [response] is [XGLet dp B]: [dp]
    is [items]' code (per request, the group's code over the todos builds
    each todo's string and the list of values [V], then the pairs are
    sorted and grouped), [B] reads the view's rows (one per request with
    [V <> []]: the request id and [V]) in two places: [R1] scans them and
    writes each request's page from [V] (the loop [LOOP] appends the
    strings to "<ul>"), [MEMB] is the binary-searched membership test of a
    request id (rows with that first column).

    The rewrite here ([rrw], at the definition level: [rdefs], [resp_prog],
    [fuse_resp]) replaces [XGLet dp B] by

      [XIf (PLen g9 = 0) (XGLet T B') XBail]

    where [T] is a light table built by one scan of the requests: per
    request, the group's code runs twice, rewritten by [GirFuseResp.psub]:
    LIGHT (the values' first fields only, checked increasing and counted:
    [lstep]) and PAGE (each todo's pieces appended straight onto the page,
    started at the loop's "<ul>"); when LIGHT found values, the row
    [(rid, page)] is put in front, checked below the next row's id. [B'] is
    [B] with [R1]'s [LOOP] replaced by the row's page ([rwt]); [MEMB] reads
    only the rows' first columns, which are the same.

    Correctness ([rrw_ok], a refinement): when the fused code returns,
    - [scan_go]: each request's round gave its row, id, values [V] (sorted,
      decodable, counted in range) and page ([foldp V "<ul>"]), and the
      group's code puts [map (pk [rid]) V] in front of any list
      ([GirFuseResp.psub_ok], [lstep_ok], [vals_sorted]); the ids of the
      requests with values are strictly increasing;
    - [items_ok]: then [dp] returns the array of [(rid, V)] for those
      requests ([range_concat] for the pairs, [es_props]: sorted, keys
      decodable, [gfold] one group per request with values; the group
      code by [gc_ok]/[mb_ok], the sorts the identity, the merge with the
      empty [g9]);
    - [rwt_ok]: [B] over that array returns what [B'] returns over [T]
      ([r1_ok]: the page loop over [V] is the row's page; [mm_ok]: the
      searches and first columns agree). *)

From Stdlib Require Import ZArith String List Bool Lia.
From OC Require Import Types Order Expr Rules Plan Gir GirGen GirFuse GirFuseGroup GirFuseView GirFuseResp.
From OC Require GirProof.
Import ListNotations.

(** ** The light table's scan *)

(** One request's round, after its row (local 1) and id (local 0): LIGHT,
    PAGE, then the row [(rid, page)] in front when LIGHT found values. *)
Definition inner (o : string) (l p : ge) : ge :=
  XLet (XWith [XVar 0; XVar 1; XVar 2; XInl (XConst GU); XNil] l)
   (XLet (XWith [XVar 1; XVar 2; XVar 3; XConst (GS o); XNil] p)
    (XCase (XVar 1) (XVar 6)
      (XMatchL (XVar 6)
        (XIf (XPrim PRowEq [XTup [XVar 3]; XTup [XVar 3]]) (XCons (XTup [XVar 3; XVar 1]) XNil) XBail)
        (XIf (XPrim (PBin OEq) [XPrim PCmp [XVar 5; XProj 2 0 (XVar 0)]; XConst (GI (-1))])
             (XCons (XTup [XVar 5; XVar 3]) (XVar 8)) XBail)))).

Definition wrec : Type := (gv * gv * list gv * gv)%type.
Definition wrid (w : wrec) : gv := match w with (_, r, _, _) => r end.
Definition wV (w : wrec) : list gv := match w with (_, _, V, _) => V end.
Definition nz (w : wrec) : bool := match w with (_, _, [], _) => false | _ => true end.
Definition xrow (w : wrec) : gv := match w with (_, r, _, p) => GT [r; p] end.
Definition grow (w : wrec) : gv := match w with (_, r, V, _) => GT [r; GL V] end.
Definition wd : wrec := (GU, GU, [], GU).

Definition dok (v : gv) : Prop := exists u, dec v = Some u.

(** What one round of the scan established, at index [t]. *)
Definition rfact (G : list gv) (a1 a2 s : ge) (o : string) (t : Z) (w : wrec) : Prop :=
  match w with (row, rid, V, pr) =>
  (forall a, geval G [GI t; a; GL []] a1 = Some row) /\
  (forall a, geval G [row; GI t; a; GL []] a2 = Some rid) /\
  (forall l, geval G [rid; row; GI t; GL l; GL []] s = Some (GL (map (pk [rid]) V ++ l))) /\
  foldp V (GS o) = Some pr /\ gsorted gcmp V = true /\ Forall dok V /\
  in_range (Z.of_nat (length V)) = true
  end.

Lemma pcmp_dec1 : forall x y z, prim_sem PCmp [x; y] = Some z -> dok x.
Proof. intros x y z H. cbn [prim_sem] in H. destruct (dec x) as [u|] eqn:D; [exists u; exact D | discriminate]. Qed.

Lemma in_range_0 : in_range (Z.of_nat 0) = true.
Proof. reflexivity. Qed.

Lemma map_fst2_nil : forall V, map fst2 V = [] -> V = [].
Proof. intros [|v V] H; [reflexivity | discriminate]. Qed.

Theorem scan_go : forall G a1 a2 s o L P nh,
  uses 1 a1 = false -> uses 2 a2 = false ->
  psub true lstep 3 [0] s = Some P -> psub false lstep 3 [0] s = Some L ->
  forall m r, range_go G [GL []] (XLet a1 (XLet a2 (inner o L P))) nh (GL []) m = Some r ->
  exists Ws, length Ws = m /\
    (forall i, i < m -> rfact G a1 a2 s o (nh - Z.of_nat m + Z.of_nat i) (nth i Ws wd)) /\
    r = GL (map xrow (filter nz Ws)) /\
    gsorted gcmp (map wrid (filter nz Ws)) = true /\ Forall (fun w => dok (wrid w)) (filter nz Ws).
Proof.
  intros G a1 a2 s o L P nh U1 U2 B1 B2. induction m as [|m IH]; intros r H.
  - cbn in H. injection H as <-. exists []. split; [reflexivity |]. split; [intros; lia |].
    split; [reflexivity | split; [reflexivity | constructor]].
  - cbn [range_go] in H.
    destruct (range_go G [GL []] _ nh (GL []) m) as [acc|] eqn:Em; [| discriminate].
    destruct (IH acc eq_refl) as [Ws [LW [RW [-> [SW DW]]]]].
    set (t := (nh - Z.of_nat (S m))%Z) in H.
    set (acc := GL (map xrow (filter nz Ws))) in H.
    destruct (geval G [GI t; acc; GL []] a1) as [row|] eqn:E1; [| rewrite (let_none _ _ _ _ E1) in H; discriminate].
    rewrite (let_some _ _ _ _ _ E1) in H.
    destruct (geval G [row; GI t; acc; GL []] a2) as [rid|] eqn:E2; [| rewrite (let_none _ _ _ _ E2) in H; discriminate].
    rewrite (let_some _ _ _ _ _ E2) in H.
    assert (F1 : forall a, geval G [GI t; a; GL []] a1 = Some row).
    { intros a. rewrite <- E1. exact (geval_upd G a1 [GI t] [GL []] a acc U1). }
    assert (F2 : forall a, geval G [row; GI t; a; GL []] a2 = Some rid).
    { intros a. rewrite <- E2. exact (geval_upd G a2 [row; GI t] [GL []] a acc U2). }
    unfold inner in H.
    assert (W1 : gevals G [rid; row; GI t; acc; GL []] [XVar 0; XVar 1; XVar 2; XInl (XConst GU); XNil] =
                 Some [rid; row; GI t; GInl GU; GL []]) by reflexivity.
    rewrite GirFuseGroup.geval_let, geval_with, W1 in H.
    destruct (geval G [rid; row; GI t; GInl GU; GL []] L) as [lr|] eqn:EL; [| discriminate].
    assert (W2 : gevals G [lr; rid; row; GI t; acc; GL []] [XVar 1; XVar 2; XVar 3; XConst (GS o); XNil] =
                 Some [rid; row; GI t; GS o; GL []]) by reflexivity.
    rewrite GirFuseGroup.geval_let, geval_with, W2 in H.
    destruct (geval G [rid; row; GI t; GS o; GL []] P) as [pr|] eqn:EP; [| discriminate].
    destruct (psub_ok lstep s 3 [0] P L B1 B2 G [rid; row; GI t] [GL []] (Some [rid]) (GS o) (GInl GU) pr lr
                eq_refl (fun b => eq_refl) EP EL) as [V [FV [LV HV]]].
    assert (HV' : forall l, geval G [rid; row; GI t; GL l; GL []] s = Some (GL (map (pk [rid]) V ++ l)))
      by (intros l; exact (HV [rid] (or_intror eq_refl) l)).
    rewrite geval_case, geval_var in H. cbn [nth_error] in H.
    destruct (lstep_ok G (map fst2 V) lr LV) as [[V0 ->] | [y [-> [Rn [Si Di]]]]].
    + (* no values: the accumulator as it was *)
      apply map_fst2_nil in V0. subst V. rewrite geval_var in H. cbn [nth_error] in H. injection H as <-.
      exists ((row, rid, [], pr) :: Ws). split; [cbn; lia |]. split.
      * intros [|i] Hi.
        -- cbn [nth]. replace (nh - Z.of_nat (S m) + Z.of_nat 0)%Z with t by (unfold t; lia).
           cbn [rfact]. split; [exact F1 | split; [exact F2 | split; [exact HV' |]]].
           split; [exact FV | split; [reflexivity | split; [constructor | reflexivity]]].
        -- cbn [nth]. replace (nh - Z.of_nat (S m) + Z.of_nat (S i))%Z with (nh - Z.of_nat m + Z.of_nat i)%Z by lia.
           apply RW. lia.
      * cbn [filter nz]. split; [reflexivity | split; [exact SW | exact DW]].
    + (* values: the row in front, its id below the next row's *)
      rewrite length_map in Rn.
      destruct (vals_sorted V (foldp_shape V _ _ FV) Si Di) as [SV DV].
      assert (NZ : nz (row, rid, V, pr) = true) by (destruct V; [discriminate | reflexivity]).
      assert (RF0 : rfact G a1 a2 s o t (row, rid, V, pr)).
      { cbn [rfact]. split; [exact F1 | split; [exact F2 | split; [exact HV' |]]].
        split; [exact FV | split; [exact SV | split; [exact DV | exact Rn]]]. }
      assert (RWs : forall i, i < S m -> rfact G a1 a2 s o (nh - Z.of_nat (S m) + Z.of_nat i) (nth i ((row, rid, V, pr) :: Ws) wd)).
      { intros [|i] Hi.
        - cbn [nth]. replace (nh - Z.of_nat (S m) + Z.of_nat 0)%Z with t by (unfold t; lia). exact RF0.
        - cbn [nth]. replace (nh - Z.of_nat (S m) + Z.of_nat (S i))%Z with (nh - Z.of_nat m + Z.of_nat i)%Z by lia.
          apply RW. lia. }
      rewrite geval_matchl', geval_var in H. cbn [nth_error] in H. unfold acc in H.
      destruct (filter nz Ws) as [|w0 Fs] eqn:EF.
      * cbn [map] in H. rewrite geval_if, geval_prim in H. cbn [gevals] in H. rewrite !geval_tup in H.
        cbn [gevals geval nth_error] in H.
        destruct (prim_sem PRowEq [GT [rid]; GT [rid]]) as [[| [] | | | | | | | | |]|] eqn:Eq; try discriminate.
        all: try (rewrite geval_bail in H; discriminate).
        destruct (roweq_true [rid] Eq) as [u Du]. unfold decs in Du. cbn [map all_some] in Du.
        destruct (dec rid) as [dr|] eqn:Dr; [| discriminate].
        cbn in H. injection H as <-.
        exists ((row, rid, V, pr) :: Ws). split; [cbn; lia |]. split; [exact RWs |].
        cbn [filter]. rewrite NZ, EF. cbn [map].
        split; [reflexivity | split; [reflexivity | constructor; [exists dr; exact Dr | constructor]]].
      * destruct w0 as [[[row0 rid0] V0] pr0]. cbn [map xrow] in H.
        rewrite geval_if, geval_prim in H. cbn [gevals] in H. rewrite geval_prim in H. cbn [gevals] in H.
        rewrite geval_proj, !geval_var, geval_const in H. cbn [nth_error length Nat.eqb] in H. cbv beta iota in H.
        destruct (prim_sem PCmp [rid; rid0]) as [z|] eqn:Ez; cbv beta iota in H; [| discriminate].
        destruct (prim_sem (PBin OEq) [z; GI (-1)]) as [[| [] | | | | | | | | |]|] eqn:Eq; cbv beta iota in H; try discriminate.
        all: try (rewrite geval_bail in H; discriminate).
        apply eq_m1 in Eq. subst z.
        cbn in H. injection H as <-.
        exists ((row, rid, V, pr) :: Ws). split; [cbn; lia |]. split; [exact RWs |].
        cbn [filter]. rewrite NZ, EF. cbn [map xrow wrid].
        split; [reflexivity |]. split.
        -- rewrite gsorted_cons2, (pcmp_lt rid rid0 Ez). exact SW.
        -- constructor; [exact (pcmp_dec1 _ _ _ Ez) |]. exact DW.
Qed.

Print Assumptions scan_go.

(** ** The view's value, from the scan's rounds *)

Definition wes (w : wrec) : list gv := map (pk [wrid w]) (wV w).

(** The group's pairs: each round's, in index order. *)
Lemma pc_val : forall G a1 a2 s o lo hi nl nh Ws,
  geval G [GL []] lo = Some (GI nl) -> geval G [GL []] hi = Some (GI nh) ->
  length Ws = Z.to_nat (nh - nl) ->
  (forall i, i < length Ws -> rfact G a1 a2 s o (nh - Z.of_nat (length Ws) + Z.of_nat i) (nth i Ws wd)) ->
  geval G [GL []] (XRange lo hi (XVar 0) (XLet a1 (XLet a2 s))) = Some (GL (concat (map wes Ws))).
Proof.
  intros G a1 a2 s o lo hi nl nh Ws Elo Ehi LW RW.
  rewrite geval_range, Elo, Ehi. cbn [geval nth_error].
  rewrite <- (app_nil_r (concat (map wes Ws))).
  apply (range_concat G [GL []] _ nl nh (map wes Ws)); [rewrite length_map; exact LW |].
  intros j l Hj. rewrite length_map in Hj. specialize (RW j Hj).
  assert (Hz : Z.of_nat (length Ws) = (nh - nl)%Z).
  { rewrite LW in Hj |- *. destruct (nh - nl)%Z eqn:D; cbn [Z.to_nat] in Hj |- *;
      [reflexivity | apply positive_nat_Z | lia]. }
  replace (nh - Z.of_nat (length Ws) + Z.of_nat j)%Z with (nl + Z.of_nat j)%Z in RW by lia.
  replace (nth j (map wes Ws) []) with (wes (nth j Ws wd)) by (rewrite <- (map_nth wes Ws wd j); reflexivity).
  destruct (nth j Ws wd) as [[[row rid] V] pr]. cbn [rfact] in RW. destruct RW as [F1 [F2 [F3 _]]].
  rewrite (let_some _ _ _ _ _ (F1 (GL l))), (let_some _ _ _ _ _ (F2 (GL l))). exact (F3 l).
Qed.

Lemma hd_es : forall Ws, (filter nz Ws = [] -> concat (map wes Ws) = []) /\
  (forall w Fs, filter nz Ws = w :: Fs -> exists x P', concat (map wes Ws) = pk [wrid w] x :: P').
Proof.
  induction Ws as [|w Ws [IH1 IH2]]; [split; [reflexivity | discriminate] |].
  destruct w as [[[row rid] V] pr]. destruct V as [|x V].
  - cbn [filter nz map concat wes wV app]. split; [exact IH1 | exact IH2].
  - cbn [filter nz]. split; [discriminate |].
    intros w Fs E. injection E as <- _. exists x, (map (pk [rid]) V ++ concat (map wes Ws)). reflexivity.
Qed.

(** The pairs are sorted, their keys decode, and [gfold] makes one group
    per request with values. *)
Lemma es_props : forall Ws, Forall (fun w => gsorted gcmp (wV w) = true) Ws ->
  gsorted gcmp (map wrid (filter nz Ws)) = true -> Forall (fun w => dok (wrid w)) (filter nz Ws) ->
  gsorted pair_cmp (concat (map wes Ws)) = true /\ Forall (kok 1) (concat (map wes Ws)) /\
  GirProof.gfold (concat (map wes Ws)) = map (fun w => GT [GT [wrid w]; GL (wV w)]) (filter nz Ws).
Proof.
  induction Ws as [|w Ws IH]; intros HV HR HD; [split; [reflexivity | split; [constructor | reflexivity]] |].
  inversion HV as [|? ? Hw HV']; subst.
  destruct w as [[[row rid] V] pr]. destruct V as [|x V].
  - cbn [filter nz map concat wes wV app] in HR, HD |- *. exact (IH HV' HR HD).
  - change (concat (map wes ((row, rid, x :: V, pr) :: Ws))) with (map (pk [rid]) (x :: V) ++ concat (map wes Ws)).
    cbn [filter nz] in HR, HD |- *. cbn [map wrid] in HR. cbn [wV] in Hw.
    inversion HD as [|? ? [u Du] HD']; subst. cbn [wrid] in Du.
    destruct (IH HV' (gsorted_tail _ _ _ HR) HD') as [S1 [K1 G1]].
    assert (Dk : decs [rid] = Some [u]) by (unfold decs; cbn [map all_some]; rewrite Du; reflexivity).
    (* the next request with values: its id above *)
    assert (NX : forall w' Fs, filter nz Ws = w' :: Fs -> exists u', dec (wrid w') = Some u' /\ value_cmp u u' = Lt).
    { intros w' Fs EF. rewrite EF in HR, HD'. cbn [map] in HR. rewrite gsorted_cons2 in HR.
      destruct (gcmp rid (wrid w')) eqn:C; try discriminate.
      inversion HD' as [|? ? [u' Du'] _]; subst. exists u'. split; [exact Du' |].
      unfold gcmp in C. rewrite Du, Du' in C. exact C. }
    split; [| split].
    + apply (sorted_grp [rid] [u]); [exact Dk | exact Hw | exact S1 |].
      intros p P' Ep y. destruct (filter nz Ws) as [|w' Fs] eqn:EF.
      * rewrite (proj1 (hd_es Ws) EF) in Ep. discriminate.
      * destruct (proj2 (hd_es Ws) w' Fs EF) as [x' [P'' Ep']]. rewrite Ep in Ep'. injection Ep' as -> _.
        destruct (NX w' Fs eq_refl) as [u' [Du' C]].
        unfold pair_cmp, pk. cbn [row_cmp]. unfold decs. cbn [map all_some]. rewrite Du, Du'. cbn [vals_cmp]. rewrite C. reflexivity.
    + apply Forall_app. split; [| exact K1].
      apply Forall_forall. intros p Hp. apply in_map_iff in Hp as [v [<- _]].
      exists [rid], v, [u]. split; [reflexivity | split; [reflexivity | exact Dk]].
    + assert (Hh : GirProof.gfold (concat (map wes Ws)) = [] \/ exists K' vs rest u',
                   GirProof.gfold (concat (map wes Ws)) = GT [GT K'; GL vs] :: rest /\ decs K' = Some u' /\ vals_eqb u' [u] = false).
      { rewrite G1. destruct (filter nz Ws) as [|w' Fs] eqn:EF; [left; reflexivity | right].
        destruct (NX w' Fs eq_refl) as [u' [Du' C]].
        exists [wrid w'], (wV w'), (map (fun w => GT [GT [wrid w]; GL (wV w)]) Fs), [u'].
        split; [reflexivity | split; [unfold decs; cbn [map all_some]; rewrite Du'; reflexivity |]].
        destruct (vals_eqb [u'] [u]) eqn:Ev; [| reflexivity].
        apply GirProof.vals_eqb_true in Ev. injection Ev as ->. rewrite value_cmp_refl in C. discriminate. }
      rewrite (gfold_grp [rid] [u] (x :: V) _ Dk ltac:(discriminate) Hh), G1. reflexivity.
Qed.

(** The group code over sorted pairs whose keys decode (as in
    [GirFuseGroup.grw_ok]). *)
Lemma grp_val : forall G rho ts t pc E,
  geval G [GL []] pc = Some (GL E) -> gsorted pair_cmp E = true -> Forall (kok 1) E ->
  geval G rho (XFoldR (XFoldR (XPrim (PSortPairs ts t) [XWith [XNil] pc]) XNil gbody) XNil (mbody 1)) =
    Some (GL (map rowg (GirProof.gfold E))).
Proof.
  intros G rho ts t pc E HE SE FE.
  rewrite !geval_foldr. rewrite (prim1_eval _ _ _ _ (GL E)).
  2:{ rewrite geval_with. cbn [gevals geval]. exact HE. }
  replace (prim_sem (PSortPairs ts t) [GL E]) with (Some (GL E)) by (cbn [prim_sem]; unfold sort_dedup; rewrite SE; reflexivity).
  rewrite geval_nil. cbv beta iota.
  rewrite (gc_ok G rho 1 E FE). cbv beta iota.
  rewrite (mb_ok G rho 1 _ (proj1 (gfold_ok _ E FE))). reflexivity.
Qed.

Lemma copy_ok : forall G rho xs, foldr_go G rho (XCons (XVar 0) (XVar 1)) (GL []) xs = Some (GL xs).
Proof. intros G rho xs. induction xs as [|x xs IH]; [reflexivity |]. cbn [foldr_go]. rewrite IH. reflexivity. Qed.

Lemma decs_all : forall V, Forall dok V -> exists vs, decs V = Some vs.
Proof.
  induction 1 as [|v V [u Du] _ [vs IH]]; [exists []; reflexivity |].
  exists (u :: vs). unfold decs in *. cbn [map all_some]. rewrite Du, IH. reflexivity.
Qed.

Lemma rows_sorted : forall Fs, Forall (fun w => Forall dok (wV w)) Fs ->
  gsorted gcmp (map wrid Fs) = true -> Forall (fun w => dok (wrid w)) Fs ->
  gsorted row_cmp (map grow Fs) = true.
Proof.
  induction Fs as [|w Fs IH]; intros HV HR HD; [reflexivity |].
  inversion HV as [|? ? Hw HV']; subst. inversion HD as [|? ? Dw HD']; subst.
  destruct Fs as [|w' Fs']; [reflexivity |].
  pose proof (IH HV' (gsorted_tail _ _ _ HR) HD') as IH'.
  cbn [map] in HR |- *. rewrite gsorted_cons2 in HR |- *.
  destruct (gcmp (wrid w) (wrid w')) eqn:C; try discriminate.
  inversion HV' as [|? ? Hw' _]; subst. inversion HD' as [|? ? Dw' _]; subst.
  destruct w as [[[row rid] V] pr]. destruct w' as [[[row' rid'] V'] pr']. cbn [wrid wV grow] in *.
  destruct Dw as [u Du]. destruct Dw' as [u' Du']. destruct (decs_all V Hw) as [vs Dv]. destruct (decs_all V' Hw') as [vs' Dv'].
  unfold gcmp in C. rewrite Du, Du' in C.
  assert (D1 : decs [rid; GL V] = Some [u; list_to_value vs]) by (unfold decs; cbn [map all_some]; rewrite Du, dec_gl, Dv; reflexivity).
  assert (D2 : decs [rid'; GL V'] = Some [u'; list_to_value vs']) by (unfold decs; cbn [map all_some]; rewrite Du', dec_gl, Dv'; reflexivity).
  unfold row_cmp. rewrite D1, D2. cbn [vals_cmp]. rewrite C. exact IH'.
Qed.

Lemma g9_empty : forall G rho g9, geval G rho (XPrim (PBin OEq) [XPrim PLen [XGlob g9]; XConst (GI 0)]) = Some (GB true) ->
  geval G rho (XPrim PToList [XGlob g9]) = Some (GL []).
Proof.
  intros G rho g9 H. rewrite geval_prim in H. cbn [gevals] in H. rewrite geval_prim in H. cbn [gevals geval] in H.
  rewrite geval_prim. cbn [gevals geval].
  destruct (nth_error G g9) as [tg|]; [| discriminate].
  destruct (prim_sem PLen [tg]) as [z|] eqn:Ez; [| discriminate].
  apply eq_z in H. subst z.
  destruct tg; cbn [prim_sem] in Ez |- *; try discriminate.
  all: destruct (in_range _); [| discriminate]; injection Ez as Ez.
  all: match goal with l : list gv |- _ => destruct l; [reflexivity | cbn [length] in Ez; lia] end.
Qed.

(** [items]' code, as GirGen leaves it after [GirFuse]: its row input
    merged with the sorted rows of the group code over the pairs of [pc]. *)
Definition itm (m1 m2 : list ty) (g9 : nat) (ts : list ty) (t : ty) (pc : ge) : ge :=
  XPrim PArr [XPrim (PMergeRows m1) [XPrim PToList [XGlob g9];
    XPrim (PSortRows m2) [XWith [XNil] (XFoldR (XFoldR (XFoldR (XPrim (PSortPairs ts t) [XWith [XNil] pc]) XNil gbody) XNil (mbody 1))
                                            (XVar 0) (XCons (XVar 0) (XVar 1)))]]].

Lemma Forall_filter' : forall (A : Type) (P : A -> Prop) f l, Forall P l -> Forall P (filter f l).
Proof. intros A P f l H. apply Forall_forall. intros x Hx. apply filter_In in Hx as [Hx _]. exact (proj1 (Forall_forall P l) H x Hx). Qed.

Theorem items_ok : forall G rho m1 m2 g9 ts t lo hi a1 a2 s o nl nh Ws,
  geval G rho (XPrim (PBin OEq) [XPrim PLen [XGlob g9]; XConst (GI 0)]) = Some (GB true) ->
  geval G [GL []] lo = Some (GI nl) -> geval G [GL []] hi = Some (GI nh) ->
  length Ws = Z.to_nat (nh - nl) ->
  (forall i, i < length Ws -> rfact G a1 a2 s o (nh - Z.of_nat (length Ws) + Z.of_nat i) (nth i Ws wd)) ->
  gsorted gcmp (map wrid (filter nz Ws)) = true -> Forall (fun w => dok (wrid w)) (filter nz Ws) ->
  geval G rho (itm m1 m2 g9 ts t (XRange lo hi (XVar 0) (XLet a1 (XLet a2 s)))) = Some (GA (map grow (filter nz Ws))).
Proof.
  intros G rho m1 m2 g9 ts t lo hi a1 a2 s o nl nh Ws C9 Elo Ehi LW RW HR HD.
  assert (FW : Forall (fun w => gsorted gcmp (wV w) = true /\ Forall dok (wV w)) Ws).
  { apply Forall_forall. intros w Hw. destruct (In_nth Ws w wd Hw) as [i [Hi <-]]. specialize (RW i Hi).
    destruct (nth i Ws wd) as [[[row rid] V] pr]. cbn [rfact] in RW. cbn [wV]. tauto. }
  pose proof (pc_val G a1 a2 s o lo hi nl nh Ws Elo Ehi LW RW) as PC.
  destruct (es_props Ws (Forall_impl _ (fun w H => proj1 H) FW) HR HD) as [SE [FE GE]].
  pose proof (grp_val G [GL []] ts t _ _ PC SE FE) as GV.
  rewrite GE, map_map in GV.
  replace (map (fun x => rowg (GT [GT [wrid x]; GL (wV x)])) (filter nz Ws)) with (map grow (filter nz Ws)) in GV
    by (apply map_ext; intros [[[? ?] ?] ?]; reflexivity).
  pose proof (rows_sorted (filter nz Ws) (Forall_filter' _ _ _ _ (Forall_impl _ (fun w H => proj2 H) FW)) HR HD) as RS.
  set (rows := map grow (filter nz Ws)) in *.
  unfold itm. set (W := XWith [XNil] (XFoldR _ _ _)).
  assert (CP : geval G rho W = Some (GL rows)).
  { unfold W. rewrite geval_with. change (gevals G rho [XNil]) with (Some [GL []]). cbv beta iota.
    rewrite geval_foldr, GV. cbn [geval nth_error]. exact (copy_ok G [GL []] rows). }
  rewrite (prim1_eval G rho PArr _ (GL rows)); [reflexivity |].
  rewrite (prim2_eval G rho (PMergeRows m1) _ _ (GL []) (GL rows)); [reflexivity | apply (g9_empty G rho g9 C9) |].
  rewrite (prim1_eval G rho (PSortRows m2) W (GL rows) CP). cbn [prim_sem]. unfold sort_dedup. rewrite RS. reflexivity.
Qed.

Print Assumptions items_ok.
