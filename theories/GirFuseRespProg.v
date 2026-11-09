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
    LIGHT (the values' first fields only, checked increasing: [lsi], an
    unboxed integer state, or [lsg]; [lchoose]) and PAGE (each todo's
    pieces appended straight onto the page, started at the loop's "<ul>",
    then [R1]'s close "</ul>" appended in place: the page is at the arena
    top then); the page's length says whether values came and bounds how
    many (each adds a byte); with values, the row [(rid, page)] is put in
    front, checked below the next row's id.
    [B'] is [B] with [R1]'s page ([concat (PAppend [] LOOP) "</ul>"])
    replaced by the row's finished page ([rwt]): no copy of the page is
    left in [B']; [MEMB] reads only the rows' first columns, which are the
    same.

    Correctness ([rrw_ok], a refinement): when the fused code returns,
    - [scan_go]: each request's round gave its row, id, values [V] (sorted,
      decodable, their number in range) and page ([foldp V "<ul>"] then
      "</ul>"), and the group's code puts [map (pk [rid]) V] in front of
      any list ([GirFuseResp.psub_ok], [lchoose_ok], [vals_sorted],
      [foldp_len]); the ids of the requests with values are strictly
      increasing;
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

(** One request's round, after its row (local 1) and id (local 0): LIGHT
    (the values' order, from the state [zi]), PAGE (started at the open
    string [o], closed in place by [cl]: the page is then at the arena top,
    so the close is no copy); the page's length says whether values came
    (each adds a byte: [GirFuseResp.nelit]) and bounds how many (in range,
    or [PUn OStrLen] fails); with values, the row [(rid, page)] in front. *)
Definition inner (o cl : string) (zi l p : ge) : ge :=
  XLet (XWith [XVar 0; XVar 1; XVar 2; zi; XNil] l)
   (XLet (XPrim (PAppend [RLit cl]) [XWith [XVar 1; XVar 2; XVar 3; XConst (GS o); XNil] p])
    (XIf (XPrim (PBin OEq) [XPrim (PUn OStrLen) [XVar 0]; XConst (GI (Z.of_nat (String.length o + String.length cl)))])
      (XVar 5)
      (XMatchL (XVar 5)
        (XIf (XPrim PRowEq [XTup [XVar 2]; XTup [XVar 2]]) (XCons (XTup [XVar 2; XVar 0]) XNil) XBail)
        (XIf (XPrim (PBin OEq) [XPrim PCmp [XVar 4; XProj 2 0 (XVar 0)]; XConst (GI (-1))])
             (XCons (XTup [XVar 4; XVar 2]) (XVar 7)) XBail)))).

(** LIGHT's step [c] from the state [zi] checks the values' first fields
    increasing and decodable. *)
Definition lgood (zi c : ge) : Prop := forall G rho z ids r, geval G rho zi = Some z ->
  foldlc G c ids z = Some r -> gsorted gcmp ids = true /\ Forall (fun v => exists u, dec v = Some u) ids.

(** Which LIGHT (untrusted: any choice is proved): the unboxed one when the
    values' first fields are integers (GirGen's type of the pairs' values). *)
Definition lchoose (t : ty) : ge * ge :=
  match t with TProd TInt _ => (XConst (GI int_min), lsi) | _ => (XInl (XConst GU), lsg) end.

Lemma lchoose_ok : forall t, lgood (fst (lchoose t)) (snd (lchoose t)).
Proof.
  intros t G rho z ids r Ez Hf. unfold lchoose in *.
  destruct t as [| | | | a b | |]; try (destruct a); cbn [fst snd] in Ez, Hf;
    try (cbn in Ez; injection Ez as <-; exact (lsg_ok G ids r Hf)).
  cbn in Ez. injection Ez as <-. destruct (lsi_ok G ids _ r Hf) as [S F]. split; [exact (gsorted_tail _ _ _ S) | exact F].
Qed.

Lemma strlen_sem : forall s, prim_sem (PUn OStrLen) [GS s] =
  if in_range (Z.of_nat (String.length s)) then Some (GI (Z.of_nat (String.length s))) else None.
Proof. reflexivity. Qed.

Lemma eqint_refl : forall n, prim_sem (PBin OEq) [GI n; GI n] = Some (GB true).
Proof.
  intros n. change (prim_sem (PBin OEq) [GI n; GI n]) with (enc (VBool (value_eqb (VInt n) (VInt n)))).
  rewrite (proj2 (GirProof.value_eqb_true (VInt n) (VInt n)) eq_refl). reflexivity.
Qed.

Lemma in_range_le : forall a b, (0 <= a <= b)%Z -> in_range b = true -> in_range a = true.
Proof.
  intros a b Hab H. unfold in_range, int_min, int_max in *. apply andb_true_iff in H as [H1 H2].
  apply Z.leb_le in H1, H2. apply andb_true_iff. split; apply Z.leb_le; lia.
Qed.

Definition wrec : Type := (gv * gv * list gv * gv)%type.
Definition wrid (w : wrec) : gv := match w with (_, r, _, _) => r end.
Definition wV (w : wrec) : list gv := match w with (_, _, V, _) => V end.
Definition nz (w : wrec) : bool := match w with (_, _, [], _) => false | _ => true end.
Definition xrow (w : wrec) : gv := match w with (_, r, _, p) => GT [r; p] end.
Definition grow (w : wrec) : gv := match w with (_, r, V, _) => GT [r; GL V] end.
Definition wd : wrec := (GU, GU, [], GU).

Definition dok (v : gv) : Prop := exists u, dec v = Some u.

(** What one round of the scan established, at index [t]. *)
Definition rfact (G : list gv) (a1 a2 s : ge) (o cl : string) (t : Z) (w : wrec) : Prop :=
  match w with (row, rid, V, pr) =>
  (forall a, geval G [GI t; a; GL []] a1 = Some row) /\
  (forall a, geval G [row; GI t; a; GL []] a2 = Some rid) /\
  (forall l, geval G [rid; row; GI t; GL l; GL []] s = Some (GL (map (pk [rid]) V ++ l))) /\
  (exists ps, foldp V (GS o) = Some (GS ps) /\ pr = GS (String.append ps cl)) /\ gsorted gcmp V = true /\ Forall dok V /\
  in_range (Z.of_nat (length V)) = true
  end.

Lemma foldp_gs : forall V p r, foldp V (GS p) = Some r -> exists s, r = GS s.
Proof.
  induction V as [|v V IH]; intros p r H; cbn [foldp] in H; [injection H as <-; exists p; reflexivity |].
  unfold pstep in H at 1.
  repeat (match goal with H : context [match ?x with _ => _ end] |- _ => is_var x; destruct x end); try discriminate.
  exact (IH _ _ H).
Qed.

(** The close appended to the page. *)
Lemma close_eval : forall G rho e ps cl, geval G rho e = Some (GS ps) ->
  geval G rho (XPrim (PAppend [RLit cl]) [e]) = Some (GS (String.append ps cl)).
Proof.
  intros G rho e ps cl H. rewrite geval_prim. cbn [gevals]. rewrite H. cbv beta iota.
  rewrite append_sem. cbn [render piece]. rewrite append_nil_r. reflexivity.
Qed.

Lemma close_none : forall G rho e, geval G rho e = None -> forall cl, geval G rho (XPrim (PAppend [RLit cl]) [e]) = None.
Proof. intros G rho e H cl. rewrite geval_prim. cbn [gevals]. rewrite H. reflexivity. Qed.

Lemma pcmp_dec1 : forall x y z, prim_sem PCmp [x; y] = Some z -> dok x.
Proof. intros x y z H. cbn [prim_sem] in H. destruct (dec x) as [u|] eqn:D; [exists u; exact D | discriminate]. Qed.

Lemma in_range_0 : in_range (Z.of_nat 0) = true.
Proof. reflexivity. Qed.


Theorem scan_go : forall G a1 a2 s o cl zi c L P nh,
  uses 1 a1 = false -> uses 2 a2 = false -> lgood zi c ->
  psub true c 3 [0] s = Some P -> psub false c 3 [0] s = Some L ->
  forall m r, range_go G [GL []] (XLet a1 (XLet a2 (inner o cl zi L P))) nh (GL []) m = Some r ->
  exists Ws, length Ws = m /\
    (forall i, i < m -> rfact G a1 a2 s o cl (nh - Z.of_nat m + Z.of_nat i) (nth i Ws wd)) /\
    r = GL (map xrow (filter nz Ws)) /\
    gsorted gcmp (map wrid (filter nz Ws)) = true /\ Forall (fun w => dok (wrid w)) (filter nz Ws).
Proof.
  intros G a1 a2 s o cl zi c L P nh U1 U2 LG B1 B2. induction m as [|m IH]; intros r H.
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
    assert (W1 : forall z, geval G [rid; row; GI t; acc; GL []] zi = Some z ->
      gevals G [rid; row; GI t; acc; GL []] [XVar 0; XVar 1; XVar 2; zi; XNil] = Some [rid; row; GI t; z; GL []]).
    { intros z Ez. cbn [gevals geval nth_error]. rewrite Ez. reflexivity. }
    assert (W0 : geval G [rid; row; GI t; acc; GL []] zi = None ->
      gevals G [rid; row; GI t; acc; GL []] [XVar 0; XVar 1; XVar 2; zi; XNil] = None).
    { intros Ez. cbn [gevals geval nth_error]. rewrite Ez. reflexivity. }
    rewrite GirFuseGroup.geval_let, geval_with in H.
    destruct (geval G [rid; row; GI t; acc; GL []] zi) as [zv|] eqn:Ezi;
      [rewrite (W1 zv eq_refl) in H | rewrite (W0 eq_refl) in H; discriminate].
    destruct (geval G [rid; row; GI t; zv; GL []] L) as [lr|] eqn:EL; [| discriminate].
    assert (EW : geval G [lr; rid; row; GI t; acc; GL []] (XWith [XVar 1; XVar 2; XVar 3; XConst (GS o); XNil] P) =
                 geval G [rid; row; GI t; GS o; GL []] P) by reflexivity.
    rewrite GirFuseGroup.geval_let in H.
    destruct (geval G [rid; row; GI t; GS o; GL []] P) as [pr0|] eqn:EP;
      [| rewrite (close_none G _ _ EW) in H; discriminate].
    destruct (psub_ok c s 3 [0] P L B1 B2 G [rid; row; GI t] [GL []] (Some [rid]) (GS o) zv pr0 lr
                eq_refl (fun b => eq_refl) EP EL) as [V [FV [LV [NV HV]]]].
    destruct (LG G _ zv (map fst2 V) lr Ezi LV) as [Si Di].
    destruct (foldp_gs V o pr0 FV) as [ps ->].
    pose proof (foldp_len V o ps FV NV) as LN.
    rewrite (close_eval G _ _ ps cl EW) in H.
    set (pr := GS (String.append ps cl)) in H.
    assert (FV' : exists ps', foldp V (GS o) = Some (GS ps') /\ pr = GS (String.append ps' cl)) by (exists ps; split; [exact FV | reflexivity]).
    assert (HV' : forall l, geval G [rid; row; GI t; GL l; GL []] s = Some (GL (map (pk [rid]) V ++ l)))
      by (intros l; exact (HV [rid] (or_intror eq_refl) l)).
    (* the page's length: in range, and the open and close strings' alone iff no values *)
    set (n9 := Z.of_nat (String.length o + String.length cl)) in H.
    set (lp := Z.of_nat (String.length (String.append ps cl))).
    assert (EC : geval G [pr; lr; rid; row; GI t; acc; GL []] (XPrim (PBin OEq) [XPrim (PUn OStrLen) [XVar 0]; XConst (GI n9)]) =
                 if in_range lp then prim_sem (PBin OEq) [GI lp; GI n9] else None).
    { rewrite geval_prim. cbn [gevals]. rewrite geval_prim. cbn [gevals geval nth_error]. unfold pr. rewrite strlen_sem.
      unfold lp. destruct (in_range _); reflexivity. }
    rewrite geval_if, EC in H.
    destruct (in_range lp) eqn:Rp; [| discriminate].
    destruct (prim_sem (PBin OEq) [GI lp; GI n9]) as [[| [] | | | | | | | | |]|] eqn:E9; try discriminate.
    + (* no values: the accumulator as it was *)
      apply eq_z in E9. injection E9 as E9. unfold lp, n9 in E9. rewrite slen_app in E9.
      assert (V = []) as -> by (destruct V; [reflexivity | cbn [length] in LN; lia]).
      rewrite geval_var in H. cbn [nth_error] in H. injection H as <-.
      exists ((row, rid, [], pr) :: Ws). split; [cbn; lia |]. split.
      * intros [|i] Hi.
        -- cbn [nth]. replace (nh - Z.of_nat (S m) + Z.of_nat 0)%Z with t by (unfold t; lia).
           cbn [rfact]. split; [exact F1 | split; [exact F2 | split; [exact HV' |]]].
           split; [exact FV' | split; [reflexivity | split; [constructor | reflexivity]]].
        -- cbn [nth]. replace (nh - Z.of_nat (S m) + Z.of_nat (S i))%Z with (nh - Z.of_nat m + Z.of_nat i)%Z by lia.
           apply RW. lia.
      * cbn [filter nz]. split; [reflexivity | split; [exact SW | exact DW]].
    + (* values: the row in front, its id below the next row's *)
      assert (VN : V <> []).
      { intros ->. cbn [foldp] in FV. injection FV as <-. unfold lp, n9 in E9. rewrite slen_app, eqint_refl in E9.
        discriminate. }
      assert (Rn : in_range (Z.of_nat (length V)) = true).
      { apply (in_range_le _ lp); [unfold lp; rewrite slen_app; lia | exact Rp]. }
      destruct (vals_sorted V (foldp_shape V _ _ FV) Si Di) as [SV DV].
      assert (NZ : nz (row, rid, V, pr) = true) by (destruct V; [exfalso; exact (VN eq_refl) | reflexivity]).
      assert (RF0 : rfact G a1 a2 s o cl t (row, rid, V, pr)).
      { cbn [rfact]. split; [exact F1 | split; [exact F2 | split; [exact HV' |]]].
        split; [exact FV' | split; [exact SV | split; [exact DV | exact Rn]]]. }
      assert (RWs : forall i, i < S m -> rfact G a1 a2 s o cl (nh - Z.of_nat (S m) + Z.of_nat i) (nth i ((row, rid, V, pr) :: Ws) wd)).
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
Lemma pc_val : forall G a1 a2 s o cl lo hi nl nh Ws,
  geval G [GL []] lo = Some (GI nl) -> geval G [GL []] hi = Some (GI nh) ->
  length Ws = Z.to_nat (nh - nl) ->
  (forall i, i < length Ws -> rfact G a1 a2 s o cl (nh - Z.of_nat (length Ws) + Z.of_nat i) (nth i Ws wd)) ->
  geval G [GL []] (XRange lo hi (XVar 0) (XLet a1 (XLet a2 s))) = Some (GL (concat (map wes Ws))).
Proof.
  intros G a1 a2 s o cl lo hi nl nh Ws Elo Ehi LW RW.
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

Theorem items_ok : forall G rho m1 m2 g9 ts t lo hi a1 a2 s o cl nl nh Ws,
  geval G rho (XPrim (PBin OEq) [XPrim PLen [XGlob g9]; XConst (GI 0)]) = Some (GB true) ->
  geval G [GL []] lo = Some (GI nl) -> geval G [GL []] hi = Some (GI nh) ->
  length Ws = Z.to_nat (nh - nl) ->
  (forall i, i < length Ws -> rfact G a1 a2 s o cl (nh - Z.of_nat (length Ws) + Z.of_nat i) (nth i Ws wd)) ->
  gsorted gcmp (map wrid (filter nz Ws)) = true -> Forall (fun w => dok (wrid w)) (filter nz Ws) ->
  geval G rho (itm m1 m2 g9 ts t (XRange lo hi (XVar 0) (XLet a1 (XLet a2 s)))) = Some (GA (map grow (filter nz Ws))).
Proof.
  intros G rho m1 m2 g9 ts t lo hi a1 a2 s o cl nl nh Ws C9 Elo Ehi LW RW HR HD.
  assert (FW : Forall (fun w => gsorted gcmp (wV w) = true /\ Forall dok (wV w)) Ws).
  { apply Forall_forall. intros w Hw. destruct (In_nth Ws w wd Hw) as [i [Hi <-]]. specialize (RW i Hi).
    destruct (nth i Ws wd) as [[[row rid] V] pr]. cbn [rfact] in RW. cbn [wV]. tauto. }
  pose proof (pc_val G a1 a2 s o cl lo hi nl nh Ws Elo Ehi LW RW) as PC.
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

(** ** The readers' templates *)

(** Equality on the expressions the templates are made of. *)
Definition gveq (a b : gv) : bool :=
  match a, b with
  | GI x, GI y => Z.eqb x y | GS x, GS y => String.eqb x y | GB x, GB y => Bool.eqb x y | GU, GU => true
  | _, _ => false
  end.

Definition primeq (p q : prim) : bool :=
  match p, q with
  | PBin OSub, PBin OSub | PBin OConcat, PBin OConcat | PBin OEq, PBin OEq => true
  | PLen, PLen | PGet, PGet | PArr, PArr => true
  | PBsearch n u, PBsearch n' u' => Nat.eqb n n' && Bool.eqb u u'
  | PAppend [], PAppend [] => true
  | PAppend [RStr 0], PAppend [RStr 0] => true
  | _, _ => false
  end.

Fixpoint teq (a b : ge) {struct a} : bool :=
  match a, b with
  | XVar i, XVar j | XGlob i, XGlob j => Nat.eqb i j
  | XConst x, XConst y => gveq x y
  | XNil, XNil => true
  | XLet x y, XLet x' y' | XCons x y, XCons x' y' => teq x x' && teq y y'
  | XWith es x, XWith fs y => lbeq teq es fs && teq x y
  | XTup es, XTup fs => lbeq teq es fs
  | XProj n i x, XProj m j y => Nat.eqb n m && Nat.eqb i j && teq x y
  | XIf c x y, XIf c' x' y' => teq c c' && teq x x' && teq y y'
  | XRange a b c d, XRange a' b' c' d' => teq a a' && teq b b' && teq c c' && teq d d'
  | XPrim p es, XPrim q fs => primeq p q && lbeq teq es fs
  | _, _ => false
  end.

Lemma gveq_ok : forall a b, gveq a b = true -> a = b.
Proof.
  intros a b H. destruct a, b; cbn [gveq] in H; try discriminate;
  repeat match goal with
  | H : Z.eqb _ _ = true |- _ => apply Z.eqb_eq in H
  | H : String.eqb _ _ = true |- _ => apply String.eqb_eq in H
  | H : Bool.eqb _ _ = true |- _ => apply Bool.eqb_prop in H
  end; subst; reflexivity.
Qed.

Lemma primeq_ok : forall p q, primeq p q = true -> p = q.
Proof.
  intros p q H. unfold primeq in H.
  repeat (match goal with H : context [match ?x with _ => _ end] |- _ => is_var x; destruct x end); try discriminate;
  repeat match goal with
  | H : (_ && _) = true |- _ => apply andb_true_iff in H as [? ?]
  | H : Nat.eqb _ _ = true |- _ => apply Nat.eqb_eq in H
  | H : Bool.eqb _ _ = true |- _ => apply Bool.eqb_prop in H
  end; subst; reflexivity.
Qed.

Lemma lbeq_ok' : forall es, Forall (fun a => forall b, teq a b = true -> a = b) es ->
  forall fs, lbeq teq es fs = true -> es = fs.
Proof.
  induction 1 as [|e es He F IH]; intros [|g fs] H; cbn [lbeq] in H; try discriminate; [reflexivity |].
  apply andb_true_iff in H as [H1 H2]. rewrite (He g H1), (IH fs H2). reflexivity.
Qed.

Lemma teq_ok : forall a b, teq a b = true -> a = b.
Proof.
  induction a as [ i | i | c | a1 b1 IHa IHb | es b1 IHes IHb | c a1 b1 IHc IHa IHb | es IHes | n i a1 IHa | a1 IHa | a1 IHa
                 | a1 l r IHa IHl IHr | | h t IHh IHt | l i b1 IHl IHi IHb | lo hi i b1 IHlo IHhi IHi IHb
                 | n s c b1 IHn IHs IHc IHb | a1 b1 IHa IHb | l n c IHl IHn IHc | p es IHes | ] using fge_ind;
    intros [] H; cbn [teq] in H; try discriminate;
    repeat rewrite andb_true_iff in H;
    repeat match goal with
    | H : _ /\ _ |- _ => destruct H
    | H : Nat.eqb _ _ = true |- _ => apply Nat.eqb_eq in H; subst
    | H : gveq _ _ = true |- _ => apply gveq_ok in H; subst
    | H : primeq _ _ = true |- _ => apply primeq_ok in H; subst
    | IH : forall b, teq ?x b = true -> ?x = b, H : teq ?x ?y = true |- _ => apply IH in H; subst
    | IH : Forall _ ?es, H : lbeq teq ?es ?fs = true |- _ => apply (lbeq_ok' es IH) in H; subst
    end; reflexivity.
Qed.

(** [R1]: a scan of the view's rows (global [c]) writing a row per view
    row; its last field is the page, [z] of the values: the loop [loopt o]
    in [B], the row's page in [B']. *)
Definition loopt (o : string) : ge :=
  XLet (XPrim PArr [XVar 0]) (XRange (XConst (GI 0)) (XPrim PLen [XVar 0]) (XConst (GS o))
    (XLet (XPrim PGet [XVar 2; len_minus_1_minus (XVar 2) (XVar 0)]) (XPrim (PAppend [RStr 0]) [XVar 2; XProj 2 1 (XVar 0)]))).

Definition rowexp (m1 m2 cl : gv) (z : ge) : ge :=
  XCons (XTup [XVar 2; XConst m1; XConst m2; XLet (XVar 1) (XPrim (PBin OConcat) [XPrim (PAppend []) [z]; XConst cl])]) (XVar 0).

(** In [B']: the row's page is already closed, taken as it is. *)
Definition rowexp2 (m1 m2 : gv) : ge := XCons (XTup [XVar 2; XConst m1; XConst m2; XVar 1]) (XVar 0).

Definition r1g (c : nat) (rw : ge) : ge :=
  XWith [XNil] (XRange (XConst (GI 0)) (XPrim PLen [XGlob c]) (XVar 0)
    (XLet (XPrim PGet [XGlob c; XVar 0]) (XLet (XProj 2 0 (XVar 0)) (XLet (XProj 2 1 (XVar 1))
      (XWith [XVar 4; XVar 0; XVar 1] rw))))).

Definition r1t (c : nat) (m1 m2 cl : gv) (z : ge) : ge := r1g c (rowexp m1 m2 cl z).

(** [MEMB]: whether a row with a key's first column holds a value, by the
    binary-searched range of the view. *)
Definition memt (c n1 n2 r r' : nat) (u1 u2 : bool) (i0 a1 : gv) : ge :=
  XRange (XLet (XVar r) (XPrim (PBsearch n1 u1) [XGlob c; XVar 0])) (XLet (XVar r) (XPrim (PBsearch n2 u2) [XGlob c; XVar 0]))
    (XConst i0) (XLet (XPrim PGet [XGlob c; XVar 0]) (XIf (XPrim (PBin OEq) [XProj 2 0 (XVar 0); XVar (S r')]) (XConst a1) (XVar 2))).

(** The matchers: a shallow look for the parameters (untrusted), then the
    template checked by [teq]. *)
Definition r1p (e : ge) : option (gv * gv) :=
  match e with
  | XWith _ (XRange _ _ _ (XLet _ (XLet _ (XLet _ (XWith _ (XCons (XTup [_; XConst m1; XConst m2; _]) _)))))) =>
      Some (m1, m2)
  | _ => None
  end.

(** [oc]: the loop's open string and the close string after it. *)
Definition r1m (c : nat) (oc : string * string) (e : ge) : option (gv * gv) :=
  match r1p e with
  | Some (m1, m2) => if teq e (r1t c m1 m2 (GS (snd oc)) (loopt (fst oc))) then Some (m1, m2) else None
  | None => None
  end.

Lemma r1m_ok : forall c oc e m1 m2, r1m c oc e = Some (m1, m2) -> e = r1t c m1 m2 (GS (snd oc)) (loopt (fst oc)).
Proof.
  intros c oc e m1 m2. unfold r1m. destruct (r1p e) as [[a b]|]; [| discriminate].
  destruct (teq e (r1t c a b (GS (snd oc)) (loopt (fst oc)))) eqn:T; [| discriminate]. intros H. injection H as <- <-.
  exact (teq_ok _ _ T).
Qed.

Definition mmp (e : ge) : option (nat * nat * nat * nat * bool * bool * gv * gv) :=
  match e with
  | XRange (XLet (XVar r) (XPrim (PBsearch n1 u1) _)) (XLet _ (XPrim (PBsearch n2 u2) _)) (XConst i0)
      (XLet _ (XIf (XPrim _ [_; XVar (S r')]) (XConst a1) _)) => Some (n1, n2, r, r', u1, u2, i0, a1)
  | _ => None
  end.

Definition mm (c : nat) (e : ge) : bool :=
  match mmp e with
  | Some (n1, n2, r, r', u1, u2, i0, a1) => teq e (memt c n1 n2 r r' u1 u2 i0 a1)
  | None => false
  end.

Lemma mm_ok : forall c e, mm c e = true -> exists n1 n2 r r' u1 u2 i0 a1, e = memt c n1 n2 r r' u1 u2 i0 a1.
Proof.
  intros c e. unfold mm. destruct (mmp e) as [[[[[[[[n1 n2] r] r'] u1] u2] i0] a1]|]; [| discriminate].
  intros T. exists n1, n2, r, r', u1, u2, i0, a1. exact (teq_ok _ _ T).
Qed.

(** ** The templates over the two tables *)

Definition wpr (w : wrec) : gv := match w with (_, _, _, p) => p end.
Definition fok (oc : string * string) (w : wrec) : Prop :=
  (exists ps, foldp (wV w) (GS (fst oc)) = Some (GS ps) /\ wpr w = GS (String.append ps (snd oc))) /\
  in_range (Z.of_nat (length (wV w))) = true.

Lemma app_step : forall G x i a rest,
  geval G (x :: GI i :: a :: rest) (XPrim (PAppend [RStr 0]) [XVar 2; XProj 2 1 (XVar 0)]) = pstep a x.
Proof.
  intros G x i a rest. rewrite geval_prim. cbn [gevals geval nth_error]. unfold pstep.
  repeat (cbn [Nat.eqb length nth_error]; first
      [ match goal with |- context [match ?x with _ => _ end] => is_var x; destruct x end
      | match goal with |- context [length ?l] => is_var l; destruct l end ]);
    cbn; rewrite ?append_nil_r; reflexivity.
Qed.

(** The page loop over values whose page fold returns: that page. *)
Lemma loop_val : forall G rho V o pr, foldp V (GS o) = Some pr -> in_range (Z.of_nat (length V)) = true ->
  geval G (GL V :: rho) (loopt o) = Some pr.
Proof.
  intros G rho V o pr FV RV. unfold loopt.
  rewrite (let_some _ _ _ _ (GA V)) by reflexivity.
  assert (HL : geval G (GA V :: GL V :: rho) (XPrim PLen [XVar 0]) = Some (GI (Z.of_nat (length V))))
    by (rewrite (prim1_eval G (GA V :: GL V :: rho) PLen (XVar 0) (GA V) eq_refl), len_sem, RV; reflexivity).
  rewrite geval_range, geval_const, HL, geval_const. replace (Z.of_nat (length V) - 0)%Z with (Z.of_nat (length V)) by lia.
  rewrite Nat2Z.id.
  assert (RO : forall m, m <= length V -> range_go G (GA V :: GL V :: rho)
      (XLet (XPrim PGet [XVar 2; len_minus_1_minus (XVar 2) (XVar 0)]) (XPrim (PAppend [RStr 0]) [XVar 2; XProj 2 1 (XVar 0)]))
      (Z.of_nat (length V)) (GS o) m = foldp (firstn m V) (GS o)).
  { induction m as [|m IHm]; intros Hm; [reflexivity |]. cbn [range_go]. rewrite IHm by lia.
    destruct (nth_error V m) as [x|] eqn:Ex; [| apply nth_error_None in Ex; lia].
    rewrite (firstn_snoc V m x Ex), foldp_app. destruct (foldp (firstn m V) (GS o)) as [a|]; [| reflexivity].
    rewrite (let_some _ _ _ _ x (eq_trans (idx_ok G (GL V :: rho) V m a RV ltac:(lia)) Ex)).
    rewrite app_step. cbn [foldp]. destruct (pstep a x); reflexivity. }
  rewrite (RO (length V) (le_n _)), firstn_all. exact FV.
Qed.

Lemma r1_round : forall G1 G2 acc rid V ps m1 m2 cl o, geval G1 [GL V; acc; GL V; rid] (loopt o) = Some (GS ps) ->
  geval G2 [acc; GS (String.append ps cl); rid] (rowexp2 m1 m2) = geval G1 [acc; GL V; rid] (rowexp m1 m2 (GS cl) (loopt o)).
Proof.
  intros G1 G2 acc rid V ps m1 m2 cl o H. unfold rowexp, rowexp2. rewrite !geval_cons, !geval_tup. cbn [gevals].
  rewrite !geval_var, !geval_const. cbn [nth_error].
  rewrite (let_some G1 [acc; GL V; rid] (XVar 1) _ (GL V) eq_refl).
  rewrite geval_prim. cbn [gevals]. rewrite geval_prim. cbn [gevals]. rewrite H, geval_const. cbv beta iota.
  rewrite append_sem. cbn [render]. rewrite append_nil_r, concat_sem. reflexivity.
Qed.

Lemma glob_last : forall (G : list gv) X, nth_error (G ++ [X]) (length G) = Some X.
Proof. intros G X. rewrite nth_error_app2, Nat.sub_diag by lia. reflexivity. Qed.

Lemma r1_body : forall Gx c T i acc rho0 R, nth_error Gx c = Some (GA T) ->
  geval Gx (GI i :: acc :: rho0)
    (XLet (XPrim PGet [XGlob c; XVar 0]) (XLet (XProj 2 0 (XVar 0)) (XLet (XProj 2 1 (XVar 1)) (XWith [XVar 4; XVar 0; XVar 1] R)))) =
  match (if Z.leb 0 i then nth_error T (Z.to_nat i) else None) with
  | Some x => match x with GT [a; b] => geval Gx [acc; b; a] R | _ => None end
  | None => None
  end.
Proof.
  intros Gx c T i acc rho0 R Hc. rewrite GirFuseGroup.geval_let, geval_prim. cbn [gevals geval nth_error]. rewrite Hc.
  cbn [prim_sem]. destruct (Z.leb 0 i); [| reflexivity]. destruct (nth_error T (Z.to_nat i)) as [x|]; [| reflexivity].
  repeat (cbn [Nat.eqb length nth_error]; first
      [ match goal with |- context [match ?x with _ => _ end] => is_var x; destruct x end
      | match goal with |- context [length ?l] => is_var l; destruct l end ]);
    reflexivity.
Qed.

Lemma r1_ok : forall G Fs oc m1 m2 rho, Forall (fok oc) Fs ->
  geval (G ++ [GA (map xrow Fs)]) rho (r1g (length G) (rowexp2 m1 m2)) =
  geval (G ++ [GA (map grow Fs)]) rho (r1t (length G) m1 m2 (GS (snd oc)) (loopt (fst oc))).
Proof.
  intros G Fs oc m1 m2 rho HF. unfold r1t, r1g. rewrite !geval_with. cbn [gevals]. rewrite !geval_nil. cbv beta iota.
  rewrite !geval_range, !geval_const, !geval_var, !geval_prim. cbn [gevals nth_error geval]. rewrite !glob_last.
  rewrite !len_sem, !length_map. destruct (in_range _); [| reflexivity]. cbv beta iota.
  match goal with |- context [Z.to_nat ?x] => induction (Z.to_nat x) as [|k IHk] end; [reflexivity |].
  cbn [range_go]. rewrite IHk. destruct (range_go (G ++ [GA (map grow Fs)]) _ _ _ _ k) as [acc|]; [| reflexivity].
  rewrite !(r1_body _ (length G) _ _ _ _ _ (glob_last _ _)).
  destruct (Z.leb 0 _); [| reflexivity]. rewrite !nth_error_map.
  destruct (nth_error Fs (Z.to_nat _)) as [w|] eqn:Ew; [| reflexivity].
  apply nth_error_In in Ew. destruct (proj1 (Forall_forall _ Fs) HF _ Ew) as [[ps [FV Ep]] RV].
  destruct w as [[[row rid] V] pr]. cbn [option_map xrow grow wV wpr] in *. subst pr.
  apply r1_round. exact (loop_val _ _ _ _ _ FV RV).
Qed.

Lemma gbs_same : forall fuel f g T1 T2 lo hi, length T1 = length T2 ->
  (forall i x y, nth_error T1 i = Some x -> nth_error T2 i = Some y -> f x = g y) ->
  gbs fuel f T1 lo hi = gbs fuel g T2 lo hi.
Proof.
  induction fuel as [|fuel IH]; intros f g T1 T2 lo hi L H; [reflexivity |]. cbn [gbs].
  destruct (Nat.ltb lo hi); [| reflexivity].
  destruct (nth_error T1 (Nat.div2 (lo + hi))) as [x|] eqn:E1;
  destruct (nth_error T2 (Nat.div2 (lo + hi))) as [y|] eqn:E2.
  - rewrite (H _ x y E1 E2). destruct (g y); apply IH; assumption.
  - apply nth_error_None in E2. assert (nth_error T1 (Nat.div2 (lo + hi)) <> None) by congruence.
    apply nth_error_Some in H0. lia.
  - apply nth_error_None in E1. assert (nth_error T2 (Nat.div2 (lo + hi)) <> None) by congruence.
    apply nth_error_Some in H0. lia.
  - reflexivity.
Qed.

Lemma mm_eval : forall G Fs n1 n2 r r' u1 u2 i0 a1 rho,
  geval (G ++ [GA (map xrow Fs)]) rho (memt (length G) n1 n2 r r' u1 u2 i0 a1) =
  geval (G ++ [GA (map grow Fs)]) rho (memt (length G) n1 n2 r r' u1 u2 i0 a1).
Proof.
  intros. unfold memt. rewrite !geval_range.
  assert (LH : forall n u, geval (G ++ [GA (map xrow Fs)]) rho (XLet (XVar r) (XPrim (PBsearch n u) [XGlob (length G); XVar 0])) =
                         geval (G ++ [GA (map grow Fs)]) rho (XLet (XVar r) (XPrim (PBsearch n u) [XGlob (length G); XVar 0]))).
  { intros n u. rewrite !GirFuseGroup.geval_let, !geval_var. destruct (nth_error rho r) as [k|]; [| reflexivity].
    rewrite !geval_prim. cbn [gevals geval nth_error]. rewrite !glob_last, !prim_bsearch_GA, !length_map.
    rewrite (gbs_same bs_fuel (first_below u k) (first_below u k) (map xrow Fs) (map grow Fs) 0 (length Fs));
      [reflexivity | rewrite !length_map; reflexivity |].
    intros i x y Ex Ey. rewrite nth_error_map in Ex, Ey. destruct (nth_error Fs i) as [w|]; [| discriminate].
    injection Ex as <-. injection Ey as <-. destruct w as [[[? ?] ?] ?]. reflexivity. }
  rewrite !LH, !geval_const.
  destruct (geval (G ++ [GA (map grow Fs)]) rho (XLet (XVar r) (XPrim (PBsearch n1 u1) _))) as [[]|]; try reflexivity.
  destruct (geval (G ++ [GA (map grow Fs)]) rho (XLet (XVar r) (XPrim (PBsearch n2 u2) _))) as [[]|]; try reflexivity.
  match goal with |- context [Z.to_nat ?x] => induction (Z.to_nat x) as [|k IHk] end; [reflexivity |].
  cbn [range_go]. rewrite IHk. destruct (range_go (G ++ [GA (map grow Fs)]) _ _ _ _ k) as [acc|]; [| reflexivity].
  rewrite !GirFuseGroup.geval_let, !geval_prim. cbn [gevals geval nth_error]. rewrite !glob_last. cbn [prim_sem].
  destruct (Z.leb 0 _); [| reflexivity]. rewrite !nth_error_map.
  destruct (nth_error Fs _) as [[[[row rid] V] pr]|]; [| reflexivity]. reflexivity.
Qed.

(** ** The reader rewritten: [R1] over the light table, the rest as is *)

(** At each node: [R1] replaced, [MEMB] kept, else [d] (the node with its
    parts rewritten). *)
Definition sel (c : nat) (o : string * string) (e d : ge) : ge :=
  match r1m c o e with Some (m1, m2) => r1g c (rowexp2 m1 m2) | None => if mm c e then e else d end.

Fixpoint rwt (c : nat) (o : string * string) (e : ge) {struct e} : ge :=
  match e with
  | XVar _ | XGlob _ | XConst _ | XNil | XBail => sel c o e e
  | XLet a b => sel c o e (XLet (rwt c o a) (rwt c o b))
  | XWith es b => sel c o e (XWith (map (rwt c o) es) (rwt c o b))
  | XIf a b d => sel c o e (XIf (rwt c o a) (rwt c o b) (rwt c o d))
  | XTup es => sel c o e (XTup (map (rwt c o) es))
  | XProj n i a => sel c o e (XProj n i (rwt c o a))
  | XInl a => sel c o e (XInl (rwt c o a))
  | XInr a => sel c o e (XInr (rwt c o a))
  | XCase a l r => sel c o e (XCase (rwt c o a) (rwt c o l) (rwt c o r))
  | XCons h t => sel c o e (XCons (rwt c o h) (rwt c o t))
  | XFoldR l i b => sel c o e (XFoldR (rwt c o l) (rwt c o i) (rwt c o b))
  | XRange lo hi i b => sel c o e (XRange (rwt c o lo) (rwt c o hi) (rwt c o i) (rwt c o b))
  | XWhile n s d b => sel c o e (XWhile (rwt c o n) (rwt c o s) (rwt c o d) (rwt c o b))
  | XGLet a b => sel c o e (XGLet (rwt c o a) (rwt c o b))
  | XMatchL l n d => sel c o e (XMatchL (rwt c o l) (rwt c o n) (rwt c o d))
  | XPrim p es => sel c o e (XPrim p (map (rwt c o) es))
  end.

Definition selb (c : nat) (o : string * string) (e : ge) (d : bool) : bool :=
  match r1m c o e with Some _ => true | None => if mm c e then true else d end.

(** The view (global [c]) read only inside the templates, no [XGLet]. *)
Fixpoint okc (c : nat) (o : string * string) (e : ge) {struct e} : bool :=
  match e with
  | XGlob j => selb c o e (negb (Nat.eqb j c))
  | XVar _ | XConst _ | XNil | XBail => selb c o e true
  | XGLet _ _ => selb c o e false
  | XLet a b | XCons a b => selb c o e (okc c o a && okc c o b)
  | XWith es b => selb c o e (forallb (okc c o) es && okc c o b)
  | XTup es | XPrim _ es => selb c o e (forallb (okc c o) es)
  | XProj _ _ a | XInl a | XInr a => selb c o e (okc c o a)
  | XIf a b d | XCase a b d | XFoldR a b d | XMatchL a b d => selb c o e (okc c o a && okc c o b && okc c o d)
  | XRange a b d f | XWhile a b d f => selb c o e (okc c o a && okc c o b && okc c o d && okc c o f)
  end.

Lemma gevals_rwt : forall es c o G Fs rho,
  Forall (fun e => forall c o G Fs rho, c = length G -> Forall (fok o) Fs -> okc c o e = true ->
            geval (G ++ [GA (map xrow Fs)]) rho (rwt c o e) = geval (G ++ [GA (map grow Fs)]) rho e) es ->
  c = length G -> Forall (fok o) Fs -> forallb (okc c o) es = true ->
  gevals (G ++ [GA (map xrow Fs)]) rho (map (rwt c o) es) = gevals (G ++ [GA (map grow Fs)]) rho es.
Proof.
  induction es as [|e es IH]; intros c o G Fs rho F Hc HF K; [reflexivity |].
  inversion F; subst. cbn [forallb] in K. andb_split. cbn [map gevals].
  erewrite H1 by (first [reflexivity | eassumption]). erewrite IH by (first [reflexivity | eassumption]). reflexivity.
Qed.

Ltac tmpl_pre :=
  lazymatch goal with
  | Hc : ?c = length ?G, HF : Forall (fok ?o) ?Fs, K : okc ?c ?o ?e = true |- geval _ _ (rwt ?c ?o ?e) = _ =>
    let M := fresh "M" in let Mm := fresh "Mm" in
    destruct (r1m c o e) as [[? ?]|] eqn:M;
    [ cbn [rwt]; unfold sel; rewrite M; rewrite (r1m_ok _ _ _ _ _ M); subst c; apply r1_ok; exact HF
    | destruct (mm c e) eqn:Mm;
      [ cbn [rwt]; unfold sel; rewrite M, Mm; destruct (mm_ok _ _ Mm) as [? [? [? [? [? [? [? [? Em]]]]]]]];
        rewrite Em; subst c; apply mm_eval
      | cbn [okc] in K; unfold selb in K; rewrite M, Mm in K; cbn [rwt]; unfold sel; rewrite M, Mm ] ]
  end.

Theorem rwt_ok : forall e c o G Fs rho, c = length G -> Forall (fok o) Fs -> okc c o e = true ->
  geval (G ++ [GA (map xrow Fs)]) rho (rwt c o e) = geval (G ++ [GA (map grow Fs)]) rho e.
Proof.
  induction e as [ i | i | c0 | a b IHa IHb | es b IHes IHb | c0 a b IHc IHa IHb | es IHes | n i a IHa | a IHa | a IHa
                 | a l r IHa IHl IHr | | h t IHh IHt | l i b IHl IHi IHb | lo hi i b IHlo IHhi IHi IHb
                 | n s c0 b IHn IHs IHc IHb | a b IHa IHb | l n c0 IHl IHn IHc | p es IHes | ] using fge_ind;
    intros c o G Fs rho Hc HF K; tmpl_pre; andb_split.
  - reflexivity.
  - cbn [geval]. apply negb_true_iff, Nat.eqb_neq in K. subst c.
    destruct (Nat.lt_ge_cases i (length G)) as [Lt|Ge].
    + rewrite !nth_error_app1 by exact Lt. reflexivity.
    + rewrite !nth_error_app2 by exact Ge. destruct (i - length G) as [|k] eqn:E; [lia |]. destruct k; reflexivity.
  - reflexivity.
  - cbn [geval]. erewrite IHa by eassumption. destruct (geval _ rho a); [| reflexivity]. eapply IHb; eassumption.
  - rewrite !geval_with. erewrite gevals_rwt by eassumption. destruct (gevals _ rho es); [| reflexivity]. eapply IHb; eassumption.
  - cbn [geval]. erewrite IHc, IHa, IHb by eassumption. reflexivity.
  - rewrite !geval_tup. erewrite gevals_rwt by eassumption. reflexivity.
  - cbn [geval]. erewrite IHa by eassumption. reflexivity.
  - cbn [geval]. erewrite IHa by eassumption. reflexivity.
  - cbn [geval]. erewrite IHa by eassumption. reflexivity.
  - cbn [geval]. erewrite IHa by eassumption. destruct (geval _ rho a) as [[]|]; try reflexivity; eapply IHl || eapply IHr; eassumption.
  - reflexivity.
  - cbn [geval]. erewrite IHh, IHt by eassumption. reflexivity.
  - rewrite !geval_foldr. erewrite IHl, IHi by eassumption.
    destruct (geval _ rho l) as [[]|]; try reflexivity. destruct (geval _ rho i) as [vi|]; [| reflexivity].
    induction l0 as [|x xs IHx]; [reflexivity |]. cbn [foldr_go]. rewrite IHx.
    destruct (foldr_go _ rho b vi xs); [eapply IHb; eassumption | reflexivity].
  - rewrite !geval_range. erewrite IHlo, IHhi, IHi by eassumption.
    destruct (geval _ rho lo) as [[]|]; try reflexivity. destruct (geval _ rho hi) as [[]|]; try reflexivity.
    destruct (geval _ rho i) as [vi|]; [| reflexivity].
    induction (Z.to_nat (n0 - n)) as [|k IHk]; [reflexivity |]. cbn [range_go]. rewrite IHk.
    destruct (range_go _ rho b n0 vi k); [eapply IHb; eassumption | reflexivity].
  - rewrite !geval_while'. erewrite IHn, IHs by eassumption.
    destruct (geval _ rho n) as [[]|]; try reflexivity. destruct (geval _ rho s) as [s0|]; [| reflexivity].
    generalize s0. induction (Z.to_nat n0) as [|k IHk]; intros st; [reflexivity |]. cbn [while_go].
    erewrite IHc, IHb by eassumption.
    destruct (geval _ (st :: rho) c0) as [[| [] | | | | | | | | |]|]; try reflexivity.
    destruct (geval _ (st :: rho) b); [apply IHk | reflexivity].
  - discriminate.
  - rewrite !geval_matchl'. erewrite IHl by eassumption.
    destruct (geval _ rho l) as [[| | | | | | | [|h t] | | |]|]; try reflexivity; [eapply IHn | eapply IHc]; eassumption.
  - rewrite !geval_prim. erewrite gevals_rwt by eassumption. reflexivity.
  - reflexivity.
Qed.

Print Assumptions rwt_ok.

(** ** The definition rewritten *)

(** [items]' code's parts (untrusted; [ip_ok] gives the shape). *)
Definition ip (e : ge) : option (list ty * list ty * nat * list ty * ty * ge * ge * ge * ge * ge * ge * ge) :=
  match e with
  | XPrim PArr [XPrim (PMergeRows m1) [XPrim PToList [XGlob g9];
      XPrim (PSortRows m2) [XWith [XNil] (XFoldR (XFoldR (XFoldR (XPrim (PSortPairs ts t)
          [XWith [XNil] (XRange lo hi (XVar 0) (XLet a1 (XLet a2 s)))]) XNil gb) XNil mb) (XVar 0) (XCons (XVar 0) (XVar 1)))]]] =>
      Some (m1, m2, g9, ts, t, lo, hi, a1, a2, s, gb, mb)
  | _ => None
  end.

Lemma ip_ok : forall e m1 m2 g9 ts t lo hi a1 a2 s gb mb, ip e = Some (m1, m2, g9, ts, t, lo, hi, a1, a2, s, gb, mb) ->
  e = XPrim PArr [XPrim (PMergeRows m1) [XPrim PToList [XGlob g9];
      XPrim (PSortRows m2) [XWith [XNil] (XFoldR (XFoldR (XFoldR (XPrim (PSortPairs ts t)
          [XWith [XNil] (XRange lo hi (XVar 0) (XLet a1 (XLet a2 s)))]) XNil gb) XNil mb) (XVar 0) (XCons (XVar 0) (XVar 1)))]]].
Proof.
  intros e. unfold ip.
  repeat (match goal with |- context [match ?x with _ => _ end] => is_var x; destruct x end);
    intros; try discriminate; congruence.
Qed.

(** The open string of [R1]'s loop and the close string after it
    (untrusted: [r1m] checks them). *)
Definition r1o (e : ge) : option (string * string) :=
  match e with
  | XWith _ (XRange _ _ _ (XLet _ (XLet _ (XLet _ (XWith _ (XCons (XTup [_; _; _; XLet _ (XPrim _
      [XPrim _ [XLet _ (XRange _ _ (XConst (GS o)) _)]; XConst (GS cl)])]) _)))))) => Some (o, cl)
  | _ => None
  end.

Fixpoint findo (e : ge) : option (string * string) :=
  let fl := fix fl (es : list ge) : option (string * string) :=
    match es with [] => None | x :: r => match findo x with Some o => Some o | None => fl r end end in
  match r1o e with
  | Some o => Some o
  | None =>
    match e with
    | XLet a b | XCons a b | XGLet a b => match findo a with Some o => Some o | None => findo b end
    | XWith es b => match fl es with Some o => Some o | None => findo b end
    | XTup es | XPrim _ es => fl es
    | XProj _ _ a | XInl a | XInr a => findo a
    | XIf a b d | XCase a b d | XFoldR a b d | XMatchL a b d =>
        match findo a with Some o => Some o | None => match findo b with Some o => Some o | None => findo d end end
    | XRange a b d f | XWhile a b d f =>
        match findo a with Some o => Some o | None => match findo b with Some o => Some o | None =>
          match findo d with Some o => Some o | None => findo f end end end
    | _ => None
    end
  end.

Definition chk9 (g9 : nat) : ge := XPrim (PBin OEq) [XPrim PLen [XGlob g9]; XConst (GI 0)].

(** [XGLet dp b] at global [c]: the light table instead of [dp], [b]'s
    [R1] over it. *)
Definition rrw (c : nat) (e : ge) : option ge :=
  match e with
  | XGLet dp b =>
      match ip dp, findo b with
      | Some (m1, m2, g9, ts, t, lo, hi, a1, a2, s, gb, mb), Some (o, cl) =>
          let zi := fst (lchoose t) in let lc := snd (lchoose t) in
          match psub true lc 3 [0] s, psub false lc 3 [0] s with
          | Some P, Some L =>
              if peq gb gbody && peq mb (mbody 1) && negb (uses 1 a1) && negb (uses 2 a2) && okc c (o, cl) b then
                Some (XIf (chk9 g9)
                        (XGLet (XPrim PArr [XWith [XNil] (XRange lo hi (XVar 0) (XLet a1 (XLet a2 (inner o cl zi L P))))])
                               (rwt c (o, cl) b))
                        XBail)
              else None
          | _, _ => None
          end
      | _, _ => None
      end
  | _ => None
  end.

Lemma geval_glet : forall G rho a b, geval G rho (XGLet a b) =
  match geval G rho a with Some v => geval (G ++ [v]) rho b | None => None end.
Proof. reflexivity. Qed.

Theorem rrw_ok : forall c e e', rrw c e = Some e' -> forall G rho v, length G = c -> geval G rho e' = Some v -> geval G rho e = Some v.
Proof.
  intros c e e' B G rho v Lc H. unfold rrw in B.
  destruct e as [ i | i | c0 | a0 b0 | es b0 | c0 a0 b0 | es | n i a0 | a0 | a0 | a0 l r | | h t | l i b0 | lo hi i b0
                | n s c0 b0 | dp b | l n c0 | p es | ]; try discriminate.
  destruct (ip dp) as [[[[[[[[[[[[m1 m2] g9] ts] t] lo] hi] a1] a2] s] gb] mb]|] eqn:Ip; [| discriminate].
  destruct (findo b) as [[o cl]|]; [| discriminate].
  pose proof (lchoose_ok t) as LG. cbv zeta in B.
  destruct (lchoose t) as [zi lc]. cbn [fst snd] in B, LG.
  destruct (psub true lc 3 [0] s) as [P|] eqn:B1; [| discriminate].
  destruct (psub false lc 3 [0] s) as [L|] eqn:B2; [| discriminate].
  destruct (peq gb gbody && peq mb (mbody 1) && negb (uses 1 a1) && negb (uses 2 a2) && okc c (o, cl) b) eqn:C; [| discriminate].
  injection B as <-.
  repeat rewrite andb_true_iff in C. destruct C as [[[[Cg Cm] U1] U2] K].
  apply peq_ok in Cg, Cm. apply negb_true_iff in U1, U2. subst gb mb.
  apply ip_ok in Ip. subst dp.
  rewrite geval_if in H.
  destruct (geval G rho (chk9 g9)) as [[| [] | | | | | | | | |]|] eqn:C9; try discriminate.
  all: try (rewrite geval_bail in H; discriminate).
  rewrite geval_glet in H.
  destruct (geval G rho (XPrim PArr [XWith [XNil] (XRange lo hi (XVar 0) (XLet a1 (XLet a2 (inner o cl zi L P))))])) as [X2|] eqn:EX;
    [| discriminate].
  rewrite geval_prim in EX. cbn [gevals] in EX. rewrite geval_with in EX.
  change (gevals G rho [XNil]) with (Some [GL []]) in EX. cbv beta iota in EX.
  destruct (geval G [GL []] (XRange lo hi (XVar 0) (XLet a1 (XLet a2 (inner o cl zi L P))))) as [r0|] eqn:ER; [| discriminate].
  destruct r0; cbn [prim_sem] in EX; try discriminate. injection EX as <-.
  rewrite geval_range in ER.
  destruct (geval G [GL []] lo) as [[| | nl | | | | | | | |]|] eqn:Elo; try discriminate.
  destruct (geval G [GL []] hi) as [[| | nh | | | | | | | |]|] eqn:Ehi; try discriminate.
  cbn [geval nth_error] in ER.
  destruct (scan_go G a1 a2 s o cl zi lc L P nh U1 U2 LG B1 B2 _ _ ER) as [Ws [LW [RW [Er [SW DW]]]]].
  injection Er as ->. rewrite <- LW in RW.
  assert (FF : Forall (fok (o, cl)) (filter nz Ws)).
  { apply Forall_filter'. apply Forall_forall. intros w Hw. destruct (In_nth Ws w wd Hw) as [i [Hi <-]]. specialize (RW i Hi).
    destruct (nth i Ws wd) as [[[row rid] V] pr]. cbn [rfact] in RW. unfold fok. cbn [wV wpr fst snd]. tauto. }
  unfold chk9 in C9.
  pose proof (items_ok G rho m1 m2 g9 ts t lo hi a1 a2 s o cl nl nh Ws C9 Elo Ehi LW RW SW DW) as IV. unfold itm in IV.
  rewrite geval_glet, IV.
  rewrite <- (rwt_ok b c (o, cl) G (filter nz Ws) rho (eq_sym Lc) FF K). exact H.
Qed.

Print Assumptions rrw_ok.

(** ** The pass *)

Fixpoint rdefs (c : nat) (ds : list ge) : list ge :=
  match ds with
  | [] => []
  | d :: r => match rrw c d with Some d' => d' | None => d end :: rdefs (S c) r
  end.

Lemma rdefs_ok : forall ds c G G', length G = c -> run_defs G (rdefs c ds) = Some G' -> run_defs G ds = Some G'.
Proof.
  induction ds as [|d ds IH]; intros c G G' L H; [exact H |]. cbn [rdefs run_defs] in H |- *.
  destruct (rrw c d) as [d'|] eqn:R.
  - destruct (geval G [] d') as [v|] eqn:E; [| discriminate]. rewrite (rrw_ok c d d' R G [] v L E).
    apply (IH (S c) (G ++ [v])); [rewrite length_app, L; cbn; lia | exact H].
  - destruct (geval G [] d) as [v|] eqn:E; [| discriminate].
    apply (IH (S c) (G ++ [v])); [rewrite length_app, L; cbn; lia | exact H].
Qed.

Definition resp_prog (ni : nat) (p : gprog) : gprog := mk_gprog (rdefs ni (gp_defs p)) (gp_main p).

Theorem resp_prog_ok : forall p inputs v, run_prog (resp_prog (length inputs) p) inputs = Some v -> run_prog p inputs = Some v.
Proof.
  intros [ds m] inputs v H. unfold run_prog, resp_prog in *. cbn [gp_defs gp_main] in *.
  destruct (run_defs inputs (rdefs (length inputs) ds)) as [G|] eqn:E; [| discriminate].
  rewrite (rdefs_ok ds (length inputs) inputs G eq_refl E). exact H.
Qed.

(** The whole pass for a step program of [ni] inputs: GirFuse's rewrites,
    the view moved into its reader, the reader's view replaced by the light
    table, then the group points on what is left. *)
Definition fuse_resp (ni : nat) (p : gprog) : gprog := gz_prog (resp_prog ni (view_prog ni (fuse_prog p))).

Theorem fuse_resp_ok : forall p inputs v, run_prog (fuse_resp (length inputs) p) inputs = Some v -> run_prog p inputs = Some v.
Proof. intros p inputs v H. apply fuse_prog_ok, view_prog_ok, resp_prog_ok, gz_prog_ok, H. Qed.

Corollary fuse_resp_step_ok : forall p ins tabs r,
  GirGen.ir_step_ref (fuse_resp (length ins + length tabs) p) ins tabs = Some r -> GirGen.ir_step_ref p ins tabs = Some r.
Proof.
  intros p ins tabs r H. unfold GirGen.ir_step_ref in *.
  assert (L : length ins + length tabs = length (map raw_rows ins ++ tabs)) by (rewrite length_app, length_map; reflexivity).
  rewrite L in H. destruct (run_prog (fuse_resp _ p) _) as [v|] eqn:E; [| discriminate].
  rewrite (fuse_resp_ok _ _ _ E). exact H.
Qed.

Print Assumptions fuse_resp_ok.
Print Assumptions fuse_resp_step_ok.
