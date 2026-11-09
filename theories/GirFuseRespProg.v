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
