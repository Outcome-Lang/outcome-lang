(** * Fusion, report's lines straight into the response body

    After [GirFuseFold.fold_prog] (before the group points), report's step
    has three definitions in a row (globals [c], [c+1], [c+2]):

    - [line] ([d9]): [if (chk9 g16) (glet (PArr (PGroupFold .. [pairs]))
      LINE) bail], LINE a scan of the grouped sums writing, per sum and
      customer with its key (two binary searches), a row [(c, text)] with a
      fresh string [text = name " " sum "\n"], sorted, merged with the
      view's (empty) input;
    - [lines] ([d10]): the group code over the pairs [(rid, (c, text))] of
      the requests passing the guards, one row [(rid, V)] per request;
    - [response] ([d11]): per [lines] row, the row [(rid, 200, ctype,
      body)] with [body] the join of [V]'s texts (a loop copying each text).

    The step here ([blk], [lscan], [lines_prog], [fuse_lines]) replaces
    them by [if C xnil d9], [if C xnil d10], [if C F d11]: under the check
    [C] (one request, passing the guards; the views' inputs empty) the two
    views are not computed at all and the response is [F]: one loop over
    [PGroupFoldT]'s rows (rewrite 7 over the order table) appending each
    line's pieces straight onto the body ([PAppend] in place: no per-line
    string, no list cell, no copy), then the one response row.

    Correctness: [blk_ok] (program level: the dead globals are read by
    nothing after the block) from [bsem] (expression level: when [C] holds
    and [F] returns, the three original definitions return, the last with
    [F]'s value), proved for the templates by [lrw_ok]. *)

From Stdlib Require Import ZArith String List Bool Lia.
From OC Require Import Types Order Expr Rules Plan Gir GirGen GirFuse GirFuseGroup GirFuseView GirFuseResp GirFuseRespProg GirFuseFold GirFuseTab.
From OC Require GirProof WasmSearch.
Import ListNotations.

(** ** Equality on the templates' expressions ([GirFuseFold.teq2] with [OSub]) *)

Definition is_sub (p : prim) : bool := match p with PBin OSub => true | _ => false end.

Definition primeq3 (p q : prim) : bool := (is_sub p && is_sub q) || primeq2 p q.

Lemma is_sub_ok : forall p, is_sub p = true -> p = PBin OSub.
Proof. intros p H. destruct p; try discriminate. destruct o; try discriminate. reflexivity. Qed.

Fixpoint teq3 (a b : ge) {struct a} : bool :=
  match a, b with
  | XVar i, XVar j | XGlob i, XGlob j => Nat.eqb i j
  | XConst x, XConst y => gveq x y
  | XNil, XNil | XBail, XBail => true
  | XLet x y, XLet x' y' | XCons x y, XCons x' y' => teq3 x x' && teq3 y y'
  | XWith es x, XWith fs y => lbeq teq3 es fs && teq3 x y
  | XTup es, XTup fs => lbeq teq3 es fs
  | XProj n i x, XProj m j y => Nat.eqb n m && Nat.eqb i j && teq3 x y
  | XIf c x y, XIf c' x' y' | XCase c x y, XCase c' x' y' | XFoldR c x y, XFoldR c' x' y' =>
      teq3 c c' && teq3 x x' && teq3 y y'
  | XRange a b c d, XRange a' b' c' d' => teq3 a a' && teq3 b b' && teq3 c c' && teq3 d d'
  | XPrim p es, XPrim q fs => primeq3 p q && lbeq teq3 es fs
  | _, _ => false
  end.

Lemma primeq3_ok : forall p q, primeq3 p q = true -> p = q.
Proof.
  intros p q H. unfold primeq3 in H. apply orb_true_iff in H as [H | H].
  - apply andb_true_iff in H as [A B]. rewrite (is_sub_ok p A), (is_sub_ok q B). reflexivity.
  - exact (primeq2_ok p q H).
Qed.

Lemma lbeq3_ok : forall es, Forall (fun a => forall b, teq3 a b = true -> a = b) es ->
  forall fs, lbeq teq3 es fs = true -> es = fs.
Proof.
  induction 1 as [|e es He F IH]; intros [|g fs] H; cbn [lbeq] in H; try discriminate; [reflexivity |].
  apply andb_true_iff in H as [H1 H2]. rewrite (He g H1), (IH fs H2). reflexivity.
Qed.

Lemma teq3_ok : forall a b, teq3 a b = true -> a = b.
Proof.
  induction a as [ i | i | c | a1 b1 IHa IHb | es b1 IHes IHb | c a1 b1 IHc IHa IHb | es IHes | n i a1 IHa | a1 IHa | a1 IHa
                 | a1 l r IHa IHl IHr | | h t IHh IHt | l i b1 IHl IHi IHb | lo hi i b1 IHlo IHhi IHi IHb
                 | n s c b1 IHn IHs IHc IHb | a1 b1 IHa IHb | l n c IHl IHn IHc | p es IHes | ] using fge_ind;
    intros [] H; cbn [teq3] in H; try discriminate;
    repeat rewrite andb_true_iff in H;
    repeat match goal with
    | H : _ /\ _ |- _ => destruct H
    | H : Nat.eqb _ _ = true |- _ => apply Nat.eqb_eq in H; subst
    | H : gveq _ _ = true |- _ => apply gveq_ok in H; subst
    | H : primeq3 _ _ = true |- _ => apply primeq3_ok in H; subst
    | IH : forall b, teq3 ?x b = true -> ?x = b, H : teq3 ?x ?y = true |- _ => apply IH in H; subst
    | IH : Forall _ ?es, H : lbeq teq3 ?es ?fs = true |- _ => apply (lbeq3_ok es IH) in H; subst
    end; reflexivity.
Qed.

(** ** A block of three definitions, the first two dead under a check *)

Lemma geval_pre : forall e G X rho, GirFuseView.gok (fun j => Nat.ltb j (length G)) e = true ->
  geval (G ++ X) rho e = geval G rho e.
Proof.
  intros e G X rho K. rewrite <- (gren_id e _ K) at 1.
  apply (geval_gren e _ (fun j => j) G (G ++ X) rho K).
  intros j Hj. apply Nat.ltb_lt in Hj. rewrite nth_error_app1 by exact Hj. reflexivity.
Qed.

(** What the templates must give: under [C], when [F] returns (the two
    dead globals empty), the originals return, the last with [F]'s value. *)
Definition bsem (c : nat) (C F d9 d10 d11 : ge) : Prop :=
  forall G, length G = c -> geval G [] C = Some (GB true) -> forall w,
    geval (G ++ [GA []; GA []]) [] F = Some w ->
    exists X9 X10, geval G [] d9 = Some X9 /\ geval (G ++ [X9]) [] d10 = Some X10 /\
      geval (G ++ [X9; X10]) [] d11 = Some w.

Definition blk (C F d9 d10 d11 : ge) : list ge := [XIf C xnil_arr d9; XIf C xnil_arr d10; XIf C F d11].

(** [C] reads only earlier globals; nothing after the block reads the two dead ones. *)
Definition bcond (c : nat) (C : ge) (post : list ge) (m : ge) : bool :=
  GirFuseView.gok (fun j => Nat.ltb j c) C &&
  forallb (fun d => negb (rdc c d) && negb (rdc (S c) d)) post && negb (rdc c m) && negb (rdc (S c) m).

Lemma xnil_eval : forall G rho, geval G rho xnil_arr = Some (GA []).
Proof. reflexivity. Qed.

Theorem blk_ok : forall pre post m C F d9 d10 d11 inputs v,
  bcond (length inputs + length pre) C post m = true -> bsem (length inputs + length pre) C F d9 d10 d11 ->
  run_prog (mk_gprog (pre ++ blk C F d9 d10 d11 ++ post) m) inputs = Some v ->
  run_prog (mk_gprog (pre ++ [d9; d10; d11] ++ post) m) inputs = Some v.
Proof.
  intros pre post m C F d9 d10 d11 inputs v B Hs H. unfold run_prog in *. cbn [gp_defs gp_main] in *.
  rewrite run_defs_app in H |- *.
  destruct (run_defs inputs pre) as [G0|] eqn:R0; [| discriminate].
  destruct (run_defs_ext _ _ _ R0) as [e0 [EG0 Le0]].
  assert (L0 : length G0 = length inputs + length pre) by (rewrite EG0, length_app, Le0; reflexivity).
  set (c := length inputs + length pre) in *.
  unfold bcond in B. repeat rewrite andb_true_iff in B. destruct B as [[[KC Fp] Hm1] Hm2].
  apply negb_true_iff in Hm1, Hm2.
  assert (KC' : GirFuseView.gok (fun j => Nat.ltb j (length G0)) C = true) by (rewrite L0; exact KC).
  rewrite run_defs_app in H |- *. unfold blk in H. cbn [run_defs] in H |- *.
  rewrite geval_if in H.
  destruct (geval G0 [] C) as [[| [] | | | | | | | | |]|] eqn:EC; cbv beta iota in H; try discriminate.
  - (* the check holds: the two views dead, the response [F] *)
    rewrite xnil_eval in H. cbv beta iota in H.
    rewrite geval_if, (geval_pre C G0 [GA []] [] KC'), EC, xnil_eval in H. cbv beta iota in H.
    repeat rewrite <- app_assoc in H. cbn [app] in H.
    rewrite geval_if, (geval_pre C G0 [GA []; GA []] [] KC'), EC in H. cbv beta iota in H.
    destruct (geval (G0 ++ [GA []; GA []]) [] F) as [w|] eqn:EF; cbv beta iota in H; [| discriminate].
    destruct (Hs G0 L0 EC w EF) as [X9 [X10 [E9 [E10 E11]]]].
    rewrite E9. cbv beta iota. rewrite E10. cbv beta iota. repeat rewrite <- app_assoc. cbn [app]. rewrite E11.
    cbv beta iota. repeat rewrite <- app_assoc. cbn [app].
    repeat rewrite <- app_assoc in H. cbn [app] in H.
    (* the definitions after: the original run has [X9; X10] where the fused has the empty arrays *)
    destruct (run_defs (G0 ++ [GA []; GA []; w]) post) as [G2f|] eqn:R2; cbv beta iota in H; [| discriminate].
    assert (Fc : forallb (fun d => negb (rdc c d)) post = true).
    { apply forallb_forall. intros d Hd. pose proof (proj1 (forallb_forall _ post) Fp d Hd) as Hx.
      apply andb_true_iff in Hx as [Hx _]. exact Hx. }
    assert (Fs : forallb (fun d => negb (rdc (S c) d)) post = true).
    { apply forallb_forall. intros d Hd. pose proof (proj1 (forallb_forall _ post) Fp d Hd) as Hx.
      apply andb_true_iff in Hx as [_ Hx]. exact Hx. }
    assert (X1 : exc (S c) (G0 ++ [GA []; X10; w]) (G0 ++ [GA []; GA []; w])).
    { split; [rewrite !length_app; reflexivity |]. split; [rewrite length_app; cbn; lia |].
      intros j Hj. destruct (Nat.lt_ge_cases j (length G0)) as [Lt|Ge].
      - rewrite !nth_error_app1 by lia. reflexivity.
      - rewrite !nth_error_app2 by lia. destruct (j - length G0) as [|[|k]] eqn:Ek; try reflexivity. lia. }
    destruct (run_defs_exc post (S c) _ _ G2f X1 Fs R2) as [G2m [R2m X2m]].
    assert (X0 : exc c (G0 ++ [X9; X10; w]) (G0 ++ [GA []; X10; w])).
    { split; [rewrite !length_app; reflexivity |]. split; [rewrite length_app; cbn; lia |].
      intros j Hj. destruct (Nat.lt_ge_cases j (length G0)) as [Lt|Ge].
      - rewrite !nth_error_app1 by lia. reflexivity.
      - rewrite !nth_error_app2 by lia. destruct (j - length G0) as [|k] eqn:Ek; [lia | reflexivity]. }
    destruct (run_defs_exc post c _ _ G2m X0 Fc R2m) as [G2o [R2o X2o]].
    rewrite R2o. rewrite <- H.
    rewrite (geval_exc m (S c) G2m G2f [] X2m Hm2). symmetry. exact (geval_exc m c G2o G2m [] X2o Hm1).
  - (* the check fails: the originals *)
    destruct (geval G0 [] d9) as [x9|]; cbv beta iota in H |- *; [| discriminate].
    rewrite geval_if, (geval_pre C G0 [x9] [] KC'), EC in H. cbv beta iota in H.
    destruct (geval (G0 ++ [x9]) [] d10) as [x10|]; cbv beta iota in H |- *; [| discriminate].
    repeat rewrite <- app_assoc in H |- *. cbn [app] in H |- *.
    rewrite geval_if, (geval_pre C G0 [x9; x10] [] KC'), EC in H. cbv beta iota in H. exact H.
Qed.

Print Assumptions blk_ok.

(** ** The body loop

    Per row [(k, s)] of the grouped sums (array global [cS], read in
    increasing index order), the customers with key [k] (the two binary
    searches of [line]'s code; at most one row between them, or the loop
    bails), the line's pieces appended to the body. *)

Definition lbody (g10 : nat) (ps : list rpiece) : ge :=
  XLet (XPrim PGet [XGlob g10; XVar 0])
    (XIf (XPrim (PBin OEq) [XProj 2 0 (XVar 0); XVar 4])
      (XPrim (PAppend ps) [XVar 2; XProj 2 1 (XVar 0); XCase (XVar 3) (XVar 0) XBail])
      (XVar 2)).

(** Locals: the body, the row's sum, its key. *)
Definition ainner (g10 n1 n2 : nat) (u1 u2 : bool) (ps : list rpiece) : ge :=
  XLet (bnd g10 n1 u1)
   (XLet (XLet (XVar 3) (XPrim (PBsearch n2 u2) [XGlob g10; XVar 0]))
    (XIf (XPrim (PBin OEq) [XVar 0; XVar 1]) (XVar 2)
     (XIf (XPrim (PBin OEq) [XVar 0; XPrim (PBin OAdd) [XVar 1; XConst (GI 1)]])
        (XWith [XVar 1; XVar 2; XVar 3; XVar 4] (lbody g10 ps))
        XBail))).

Definition around (cS g10 n1 n2 : nat) (u1 u2 : bool) (ps : list rpiece) : ge :=
  XLet (XPrim PGet [XGlob cS; len_minus_1_minus (XGlob cS) (XVar 0)])
    (XLet (XProj 2 0 (XVar 0)) (XLet (XProj 2 1 (XVar 1))
      (XWith [XVar 4; XVar 0; XVar 1] (ainner g10 n1 n2 u1 u2 ps)))).

Definition aloop (cS g10 n1 n2 : nat) (u1 u2 : bool) (ps : list rpiece) : ge :=
  XRange (XConst (GI 0)) (XPrim PLen [XGlob cS]) (XConst (GS EmptyString)) (around cS g10 n1 n2 u1 u2 ps).

(** A sum row's lines: none, or one with its key (decodable) and a nonempty text. *)
Definition lshape (k : gv) (line : list gv) : Prop :=
  line = [] \/ exists t u, line = [GT [k; GS t]] /\ dec k = Some u /\ 0 < String.length t.

Lemma eqint_sem : forall a b, prim_sem (PBin OEq) [GI a; GI b] = Some (GB (Z.eqb a b)).
Proof.
  intros a b. change (prim_sem (PBin OEq) [GI a; GI b]) with (enc (VBool (value_eqb (VInt a) (VInt b)))).
  destruct (Z.eqb a b) eqn:E.
  - apply Z.eqb_eq in E. subst b. rewrite (proj2 (GirProof.value_eqb_true (VInt a) (VInt a)) eq_refl). reflexivity.
  - destruct (value_eqb (VInt a) (VInt b)) eqn:V; [| reflexivity].
    apply GirProof.value_eqb_true in V. injection V as ->. rewrite Z.eqb_refl in E. discriminate.
Qed.

Lemma eq_dec_l : forall a b v, prim_sem (PBin OEq) [a; b] = Some v -> exists u, dec b = Some u.
Proof.
  intros a b v H. cbn [prim_sem] in H. destruct (dec a); [| discriminate].
  destruct (dec b) as [u|]; [exists u; reflexivity | discriminate].
Qed.

(** The element a round reads, by the index from the end. *)
Lemma gidx_ok : forall G rho cS xs m acc, nth_error G cS = Some (GA xs) ->
  in_range (Z.of_nat (length xs)) = true -> m < length xs ->
  geval G (GI (Z.of_nat (length xs) - Z.of_nat (S m)) :: acc :: rho)
    (XPrim PGet [XGlob cS; len_minus_1_minus (XGlob cS) (XVar 0)]) = nth_error xs m.
Proof.
  intros G rho cS xs m acc Ec Hr Hm.
  rewrite <- (idx_ok G rho xs m acc Hr Hm).
  rewrite !geval_prim. cbn [gevals geval nth_error]. rewrite Ec. unfold len_minus_1_minus.
  rewrite !geval_prim. cbn [gevals geval nth_error]. rewrite Ec. reflexivity.
Qed.

Lemma bs_result_gi : forall r v, bs_result r = Some v -> exists z, v = GI z.
Proof.
  intros r v H. destruct r as [n|]; cbn [bs_result] in H; [| discriminate].
  destruct (in_range (Z.of_nat n)); [| discriminate]. injection H as <-. eexists; reflexivity.
Qed.

Lemma bnd_gi : forall G env g10 n u v, geval G env (bnd g10 n u) = Some v -> exists z, v = GI z.
Proof.
  intros G env g10 n u v H. unfold bnd in H. rewrite GirFuseGroup.geval_let, geval_var in H.
  destruct (nth_error env 2) as [k|]; [| discriminate].
  rewrite geval_prim in H. cbn [gevals geval nth_error] in H.
  destruct (nth_error G g10) as [tg|]; [| discriminate]. rewrite prim_bsearch in H.
  destruct (tab_rows tg) as [t|]; [| discriminate]. exact (bs_result_gi _ _ H).
Qed.

Lemma eq_add1 : forall G rho a b nh nl, geval G rho a = Some (GI nh) -> geval G rho b = Some (GI nl) ->
  geval G rho (XPrim (PBin OEq) [a; XPrim (PBin OAdd) [b; XConst (GI 1)]]) =
  if in_range (nl + 1) then Some (GB (Z.eqb nh (nl + 1))) else None.
Proof.
  intros G rho a b nh nl Ha Hb. rewrite geval_prim. cbn [gevals]. rewrite Ha, geval_prim. cbn [gevals]. rewrite Hb, geval_const.
  cbv beta iota.
  destruct (prim_sem (PBin OAdd) [GI nl; GI 1]) as [va|] eqn:EV.
  - destruct (add_inv _ _ _ EV) as [-> R]. rewrite R. apply eqint_sem.
  - destruct (in_range (nl + 1)) eqn:R; [| reflexivity]. exfalso. cbn in EV. rewrite R in EV. discriminate.
Qed.

(** One round: the fused appends what the original's inner loop puts in front. *)
Lemma round_ok : forall G1 G2 cS g10 n1 n2 u1 u2 ps X m a w rho,
  nth_error G2 cS = Some (GA X) -> in_range (Z.of_nat (length X)) = true -> m < length X ->
  nth_error G1 g10 = nth_error G2 g10 -> nelit ps = true ->
  geval G2 (GI (Z.of_nat (length X) - Z.of_nat (S m)) :: GS a :: rho) (around cS g10 n1 n2 u1 u2 ps) = Some w ->
  exists k s line, nth_error X m = Some (GT [k; s]) /\ lshape k line /\ foldp line (GS a) = Some w /\
    forall l, geval G1 [GL l; s; k] (innert g10 n1 n2 u1 u2 ps caseF) = Some (GL (line ++ l)).
Proof.
  intros G1 G2 cS g10 n1 n2 u1 u2 ps X m a w rho Ec Hr Hm EG N H.
  destruct (nth_error X m) as [x|] eqn:Ex; [| apply nth_error_None in Ex; lia].
  pose proof (gidx_ok G2 rho cS X m (GS a) Ec Hr Hm) as Gx. rewrite Ex in Gx.
  unfold around in H. rewrite (let_some _ _ _ _ _ Gx) in H.
  rewrite GirFuseGroup.geval_let in H. rewrite geval_proj, geval_var in H. cbn [nth_error] in H.
  destruct x as [| | | | xs | | | | | | ]; try discriminate.
  destruct xs as [|k [|s [|y xs]]]; cbn [length Nat.eqb nth_error] in H; try discriminate.
  rewrite GirFuseGroup.geval_let in H. rewrite geval_proj, geval_var in H. cbn [nth_error length Nat.eqb] in H.
  rewrite geval_with in H. cbn [gevals geval nth_error] in H.
  exists k, s. unfold ainner in H.
  (* the two searches, the same in both *)
  assert (EB : forall n u env1 env2, nth_error env1 2 = Some k -> nth_error env2 2 = Some k ->
             geval G1 env1 (bnd g10 n u) = geval G2 env2 (bnd g10 n u)).
  { intros n u env1 env2 E1 E2. unfold bnd. rewrite !GirFuseGroup.geval_let, !geval_var, E1, E2. cbv beta iota.
    rewrite !geval_prim. cbn [gevals geval nth_error]. rewrite EG. reflexivity. }
  rewrite GirFuseGroup.geval_let in H.
  destruct (geval G2 [GS a; s; k] (bnd g10 n1 u1)) as [lo|] eqn:Elo; [| discriminate].
  rewrite GirFuseGroup.geval_let in H.
  assert (Ehi : geval G2 [lo; GS a; s; k] (XLet (XVar 3) (XPrim (PBsearch n2 u2) [XGlob g10; XVar 0])) =
                geval G2 [GS a; s; k] (bnd g10 n2 u2)).
  { unfold bnd. rewrite !GirFuseGroup.geval_let, !geval_var. cbn [nth_error].
    rewrite !geval_prim. reflexivity. }
  rewrite Ehi in H.
  destruct (geval G2 [GS a; s; k] (bnd g10 n2 u2)) as [hi|] eqn:Ehi2; [| discriminate].
  assert (L1 : forall l, geval G1 [GL l; s; k] (bnd g10 n1 u1) = Some lo)
    by (intros l; rewrite <- Elo; apply EB; reflexivity).
  assert (L2 : forall l, geval G1 [GL l; s; k] (bnd g10 n2 u2) = Some hi)
    by (intros l; rewrite <- Ehi2; apply EB; reflexivity).
  destruct (bnd_gi _ _ _ _ _ _ Elo) as [nl ->]. destruct (bnd_gi _ _ _ _ _ _ Ehi2) as [nh ->].
  rewrite geval_if in H.
  rewrite (prim2_eval G2 [GI nh; GI nl; GS a; s; k] (PBin OEq) (XVar 0) (XVar 1) (GI nh) (GI nl) eq_refl eq_refl) in H.
  rewrite eqint_sem in H. destruct (Z.eqb nh nl) eqn:E0.
  - (* no customer row between the searches *)
    apply Z.eqb_eq in E0. subst nh. rewrite geval_var in H. cbn [nth_error] in H.
    injection H as <-. exists []. split; [first [exact Ex | reflexivity] |]. split; [left; reflexivity |]. split; [reflexivity |].
    intros l. unfold innert. rewrite geval_range, (L1 l), (L2 l), geval_var. cbn [nth_error]. rewrite Z.sub_diag. reflexivity.
  - rewrite geval_if in H.
    rewrite (eq_add1 G2 [GI nh; GI nl; GS a; s; k] (XVar 0) (XVar 1) nh nl eq_refl eq_refl) in H.
    destruct (in_range (nl + 1)); [| discriminate].
    destruct (Z.eqb nh (nl + 1)) eqn:E1; [| rewrite geval_bail in H; discriminate].
    apply Z.eqb_eq in E1. subst nh.
    rewrite geval_with in H. cbn [gevals geval nth_error] in H.
    (* the one round of the original's loop *)
    assert (RG : forall l, geval G1 [GL l; s; k] (innert g10 n1 n2 u1 u2 ps caseF) =
                 geval G1 [GI nl; GL l; GL l; s; k] (bodyt g10 ps caseF)).
    { intros l. unfold innert. rewrite geval_range, (L1 l), (L2 l), geval_var. cbn [nth_error].
      replace (nl + 1 - nl)%Z with 1%Z by lia. change (Z.to_nat 1) with 1%nat. cbn [range_go].
      replace (nl + 1 - Z.of_nat 1)%Z with nl by lia. reflexivity. }
    unfold lbody in H. unfold bodyt.
    assert (EP : forall l, geval G1 [GI nl; GL l; GL l; s; k] (XPrim PGet [XGlob g10; XVar 0]) =
                         geval G2 [GI nl; GS a; s; k] (XPrim PGet [XGlob g10; XVar 0]))
      by (intros l; rewrite !geval_prim; cbn [gevals geval nth_error]; rewrite EG; reflexivity).
    rewrite GirFuseGroup.geval_let in H.
    destruct (geval G2 [GI nl; GS a; s; k] (XPrim PGet [XGlob g10; XVar 0])) as [crow|] eqn:Ec2; [| discriminate].
    rewrite geval_if in H.
    assert (EQ : forall l, geval G1 [crow; GI nl; GL l; GL l; s; k] (XPrim (PBin OEq) [XProj 2 0 (XVar 0); XVar 5]) =
                         geval G2 [crow; GI nl; GS a; s; k] (XPrim (PBin OEq) [XProj 2 0 (XVar 0); XVar 4]))
      by (intros l; rewrite !geval_prim; reflexivity).
    destruct (geval G2 [crow; GI nl; GS a; s; k] (XPrim (PBin OEq) [XProj 2 0 (XVar 0); XVar 4]))
      as [[| [] | | | | | | | | |]|] eqn:Eq2; try discriminate.
    + (* the customer's key is the row's: one line *)
      rewrite geval_prim in H. cbn [gevals geval nth_error] in H.
      destruct crow as [| | | | cs | | | | | | ]; try discriminate.
      destruct cs as [|c0 [|name [|z cs]]]; cbn [length Nat.eqb nth_error] in H; try discriminate.
      assert (Dk : exists u, dec k = Some u).
      { rewrite geval_prim in Eq2. cbn [gevals geval nth_error length Nat.eqb] in Eq2. exact (eq_dec_l _ _ _ Eq2). }
      destruct Dk as [u Du].
      destruct s as [| | | | | sv | sv | | | | ]; cbn [nth_error] in H; try discriminate.
      rewrite append_sem in H.
      destruct (render [name; sv] ps) as [t|] eqn:Rt; [| discriminate]. injection H as <-.
      exists [GT [k; GS t]]. split; [first [exact Ex | reflexivity] |].
      split; [right; exists t, u; split; [reflexivity | split; [exact Du | exact (render_ne _ _ _ N Rt)]] |].
      split; [cbn [foldp pstep]; reflexivity |].
      intros l. rewrite RG. unfold bodyt. rewrite GirFuseGroup.geval_let, EP. cbv beta iota.
      rewrite geval_if, EQ. cbv beta iota.
      rewrite GirFuseGroup.geval_let, geval_proj, geval_var. cbn [nth_error length Nat.eqb]. rewrite geval_with. cbn [gevals geval nth_error].
      unfold tailt, caseF. rewrite geval_cons, geval_tup. cbn [gevals]. rewrite geval_prim. cbn [gevals geval nth_error].
      rewrite append_sem, Rt. reflexivity.
    + (* another key: no line *)
      rewrite geval_var in H. cbn [nth_error] in H. injection H as <-.
      exists []. split; [first [exact Ex | reflexivity] |]. split; [left; reflexivity |]. split; [reflexivity |].
      intros l. rewrite RG. unfold bodyt. rewrite GirFuseGroup.geval_let, EP. cbv beta iota.
      rewrite geval_if, EQ. cbv beta iota. rewrite geval_var. reflexivity.
Qed.

Print Assumptions round_ok.

(** What the loop established about row [j] and its lines. *)
Definition rfacts (G1 : list gv) (g10 n1 n2 : nat) (u1 u2 : bool) (ps : list rpiece) (X : list gv) (j : nat) (line : list gv) : Prop :=
  exists k s, nth_error X j = Some (GT [k; s]) /\ lshape k line /\
    forall l, geval G1 [GL l; s; k] (innert g10 n1 n2 u1 u2 ps caseF) = Some (GL (line ++ l)).

(** The loop, [m] rounds in: rows [0 .. m-1], their lines appended in order. *)
Lemma aloop_go : forall G1 G2 cS g10 n1 n2 u1 u2 ps X rho m w,
  nth_error G2 cS = Some (GA X) -> in_range (Z.of_nat (length X)) = true ->
  nth_error G1 g10 = nth_error G2 g10 -> nelit ps = true -> m <= length X ->
  range_go G2 rho (around cS g10 n1 n2 u1 u2 ps) (Z.of_nat (length X)) (GS EmptyString) m = Some w ->
  exists Ls, length Ls = m /\ foldp (concat Ls) (GS EmptyString) = Some w /\
    forall j, j < m -> rfacts G1 g10 n1 n2 u1 u2 ps X j (nth j Ls []).
Proof.
  intros G1 G2 cS g10 n1 n2 u1 u2 ps X rho m. induction m as [|m IH]; intros w Ec Hr EG N Hm H.
  - cbn in H. injection H as <-. exists []. split; [reflexivity | split; [reflexivity | intros; lia]].
  - cbn [range_go] in H.
    destruct (range_go G2 rho (around cS g10 n1 n2 u1 u2 ps) (Z.of_nat (length X)) (GS EmptyString) m) as [acc|] eqn:Em;
      [| discriminate].
    destruct (IH acc Ec Hr EG N ltac:(lia) ltac:(first [exact Em | reflexivity])) as [Ls [LL [FL RL]]].
    destruct (foldp_gs _ _ _ FL) as [a ->].
    destruct (round_ok G1 G2 cS g10 n1 n2 u1 u2 ps X m a w rho Ec Hr ltac:(lia) EG N H) as [k [s [line [Ex [Sh [Fw Il]]]]]].
    exists (Ls ++ [line]). split; [rewrite length_app, LL; cbn; lia |]. split.
    + rewrite concat_app, foldp_app, FL. cbn [concat]. rewrite app_nil_r. exact Fw.
    + intros j Hj. destruct (Nat.lt_ge_cases j m) as [Lt0|Ge].
      * rewrite app_nth1 by lia. exact (RL j Lt0).
      * assert (j = m) by lia. subst j. rewrite app_nth2 by lia. rewrite LL, Nat.sub_diag. cbn [nth].
        unfold rfacts. exists k, s. split; [exact Ex | split; [exact Sh | exact Il]].
Qed.

(** The original's scan of the sums ([r1g] over the inner loop), from the loop's facts. *)
Lemma line_scan : forall G X g10 n1 n2 u1 u2 ps Ls rho, in_range (Z.of_nat (length X)) = true ->
  length Ls = length X -> (forall j, j < length X -> rfacts (G ++ [GA X]) g10 n1 n2 u1 u2 ps X j (nth j Ls [])) ->
  geval (G ++ [GA X]) rho (r1g (length G) (innert g10 n1 n2 u1 u2 ps caseF)) = Some (GL (concat Ls)).
Proof.
  intros G X g10 n1 n2 u1 u2 ps Ls rho Hr LL RF. unfold r1g. rewrite geval_with. cbn [gevals]. rewrite geval_nil.
  cbv beta iota. rewrite geval_range, geval_const, geval_var, geval_prim. cbn [gevals nth_error geval].
  rewrite glob_last, len_sem, Hr. cbv beta iota.
  rewrite <- (app_nil_r (concat Ls)).
  apply (range_concat (G ++ [GA X]) [GL []] _ 0 (Z.of_nat (length X)) Ls); [rewrite LL; lia |].
  intros j l Hj. rewrite LL in Hj. destruct (RF j Hj) as [k [s [Ex [_ Il]]]].
  rewrite (r1_body _ (length G) _ _ _ _ _ (glob_last _ _)).
  replace (0 + Z.of_nat j)%Z with (Z.of_nat j) by lia.
  destruct (Z.leb_spec 0 (Z.of_nat j)) as [_|]; [| lia]. rewrite Nat2Z.id, Ex. exact (Il l).
Qed.

(** ** The keys checked increasing *)

Definition key2 (x : gv) : gv := match x with GT [k; _] => k | _ => GU end.

(** The keys integers, strictly increasing ([PBin OLt]: a native compare). *)
Definition kstep (cS : nat) : ge :=
  XIf (XPrim (PBin OLt) [XProj 2 0 (XPrim PGet [XGlob cS; XPrim (PBin OSub) [XVar 0; XConst (GI 1)]]);
                          XProj 2 0 (XPrim PGet [XGlob cS; XVar 0])])
      (XVar 1) XBail.

Definition kchk (cS : nat) : ge := XRange (XConst (GI 1)) (XPrim PLen [XGlob cS]) (XConst (GB true)) (kstep cS).

Lemma lt_gcmp : forall a b, prim_sem (PBin OLt) [a; b] = Some (GB true) -> gcmp a b = Lt.
Proof.
  intros a b H. cbn [prim_sem] in H. unfold gcmp.
  destruct (dec a) as [x|]; [| discriminate]. destruct (dec b) as [y|]; [| discriminate].
  destruct x; destruct y; cbn in H; try discriminate.
  injection H as H. cbn [value_cmp]. apply Z.compare_lt_iff. apply Z.ltb_lt. exact H.
Qed.

Lemma kchk_go : forall G rho cS X m v, nth_error G cS = Some (GA X) -> in_range (Z.of_nat (length X)) = true ->
  range_go G rho (kstep cS) (Z.of_nat (length X)) (GB true) m = Some v ->
  forall i, length X - m <= i -> 1 <= i < length X -> gcmp (key2 (nth (i - 1) X GU)) (key2 (nth i X GU)) = Lt.
Proof.
  intros G rho cS X m. induction m as [|m IH]; intros v Ec Hr H i Hi Hb; [lia |].
  cbn [range_go] in H.
  destruct (range_go G rho (kstep cS) (Z.of_nat (length X)) (GB true) m) as [acc|] eqn:Em; [| discriminate].
  destruct (Nat.eq_dec i (length X - S m)) as [-> | Ne]; [| apply (IH acc Ec Hr ltac:(first [exact Em | reflexivity])); lia].
  set (t := (Z.of_nat (length X) - Z.of_nat (S m))%Z) in H.
  assert (Et : t = Z.of_nat (length X - S m)) by (unfold t; lia).
  unfold kstep in H. rewrite geval_if in H.
  destruct (geval G (GI t :: acc :: rho) (XPrim (PBin OLt) [XProj 2 0 (XPrim PGet [XGlob cS; XPrim (PBin OSub) [XVar 0; XConst (GI 1)]]);
                          XProj 2 0 (XPrim PGet [XGlob cS; XVar 0])])) as [[| [] | | | | | | | | |]|] eqn:E; try discriminate;
    try (rewrite geval_bail in H; discriminate).
  clear H.
  rewrite geval_prim in E. cbn [gevals] in E. rewrite !geval_proj in E. rewrite !geval_prim in E. cbn [gevals] in E.
  rewrite !geval_prim in E. cbn [gevals geval nth_error] in E. rewrite Ec in E.
  rewrite Et in E.
  assert (Ep : prim_sem (PBin OSub) [GI (Z.of_nat (length X - S m)); GI 1] = Some (GI (Z.of_nat (length X - S m - 1)))).
  { assert (R : in_range (Z.of_nat (length X - S m) - 1) = true).
    { apply in_range_between. pose proof (in_range_nat _ Hr). unfold int_min, int_max in *. lia. }
    rewrite (sub_sem _ _ R). f_equal. f_equal. lia. }
  rewrite Ep in E. cbn [prim_sem] in E.
  destruct (Z.leb_spec 0 (Z.of_nat (length X - S m - 1))) as [_|]; [| lia].
  destruct (Z.leb_spec 0 (Z.of_nat (length X - S m))) as [_|]; [| lia].
  rewrite !Nat2Z.id in E.
  destruct (nth_error X (length X - S m - 1)) as [x0|] eqn:E0; [| apply nth_error_None in E0; lia].
  destruct (nth_error X (length X - S m)) as [x1|] eqn:E1; [| apply nth_error_None in E1; lia].
  rewrite (nth_error_nth X (length X - S m - 1) GU E0), (nth_error_nth X (length X - S m) GU E1).
  destruct x0 as [| | | | l0 | | | | | | ]; try discriminate.
  destruct l0 as [|k0 [|s0 [|? ?]]]; cbn [length Nat.eqb nth_error] in E; try discriminate.
  destruct x1 as [| | | | l1 | | | | | | ]; try discriminate.
  destruct l1 as [|k1 [|s1 [|? ?]]]; cbn [length Nat.eqb nth_error] in E; try discriminate.
  exact (lt_gcmp k0 k1 E).
Qed.

Lemma kchk_ok : forall G rho cS X v, nth_error G cS = Some (GA X) -> geval G rho (kchk cS) = Some v ->
  in_range (Z.of_nat (length X)) = true /\
  forall i, 1 <= i < length X -> gcmp (key2 (nth (i - 1) X GU)) (key2 (nth i X GU)) = Lt.
Proof.
  intros G rho cS X v Ec H. unfold kchk in H. rewrite geval_range, geval_const, geval_prim in H.
  cbn [gevals geval] in H. rewrite Ec, len_sem in H.
  destruct (in_range (Z.of_nat (length X))) eqn:Hr; [| discriminate]. split; [reflexivity |].
  intros i Hi.
  destruct (Nat.eq_dec (length X) 0) as [L0|L0]; [lia |].
  apply (kchk_go G rho cS X (Z.to_nat (Z.of_nat (length X) - 1)) v Ec Hr H); lia.
Qed.

Print Assumptions kchk_ok.

Lemma gcmp_trans : forall a b c, gcmp a b = Lt -> gcmp b c = Lt -> gcmp a c = Lt.
Proof.
  intros a b c H1 H2. unfold gcmp in *.
  destruct (dec a) as [x|]; [| discriminate]. destruct (dec b) as [y|]; [| discriminate].
  destruct (dec c) as [z|]; [| discriminate]. exact (value_cmp_trans x y z H1 H2).
Qed.

(** The keys pairwise increasing. *)
Lemma keys_lt : forall X, (forall i, 1 <= i < length X -> gcmp (key2 (nth (i - 1) X GU)) (key2 (nth i X GU)) = Lt) ->
  forall i j, i < j < length X -> gcmp (key2 (nth i X GU)) (key2 (nth j X GU)) = Lt.
Proof.
  intros X K i j. induction j as [|j IH]; intros Hj; [lia |].
  destruct (Nat.eq_dec i j) as [-> | Ne].
  - specialize (K (S j) ltac:(lia)). replace (S j - 1) with j in K by lia. exact K.
  - apply (gcmp_trans _ (key2 (nth j X GU))); [apply IH; lia |].
    specialize (K (S j) ltac:(lia)). replace (S j - 1) with j in K by lia. exact K.
Qed.

(** ** The lines sorted *)

Fixpoint ssorted (l : list gv) : Prop :=
  match l with [] => True | k :: r => Forall (fun k' => gcmp k k' = Lt) r /\ ssorted r end.

Lemma ssorted_nth : forall l, (forall i j, i < j < length l -> gcmp (nth i l GU) (nth j l GU) = Lt) -> ssorted l.
Proof.
  induction l as [|k l IH]; intros H; [exact I |]. split.
  - apply Forall_forall. intros k' Hk. destruct (In_nth l k' GU Hk) as [j [Hj <-]].
    exact (H 0 (S j) ltac:(cbn; lia)).
  - apply IH. intros i j Hij. exact (H (S i) (S j) ltac:(cbn; lia)).
Qed.

Lemma forall2_nth : forall (P : gv -> list gv -> Prop) A B, length A = length B ->
  (forall j, j < length A -> P (nth j A GU) (nth j B [])) -> Forall2 P A B.
Proof.
  induction A as [|a A IH]; intros [|b B] L H; cbn in L; try discriminate; [constructor |].
  constructor; [exact (H 0 ltac:(cbn; lia)) |]. apply IH; [lia |]. intros j Hj. exact (H (S j) ltac:(cbn; lia)).
Qed.

Definition lrow (v : gv) : Prop := exists k t u, v = GT [k; GS t] /\ dec k = Some u /\ 0 < String.length t.

Lemma lines_sorted_go : forall Ks Ls, Forall2 lshape Ks Ls -> ssorted Ks ->
  gsorted gcmp (map fst2 (concat Ls)) = true /\ gsorted row_cmp (concat Ls) = true /\
  Forall lrow (concat Ls) /\ Forall (fun v => In (fst2 v) Ks) (concat Ls).
Proof.
  intros Ks Ls F. induction F as [|k line Ks Ls Sh F IH]; intros SS; [split; [reflexivity | split; [reflexivity | split; constructor]] |].
  destruct SS as [Hk SS]. destruct (IH SS) as [S1 [S2 [R1 I1]]].
  destruct Sh as [-> | [t [u [-> [Du Lt0]]]]].
  - cbn [concat app]. split; [exact S1 | split; [exact S2 | split; [exact R1 |]]].
    apply Forall_forall. intros v Hv. right. exact (proj1 (Forall_forall _ _) I1 v Hv).
  - cbn [concat app]. remember (concat Ls) as cl eqn:EL. clear EL.
    split; [| split; [| split]].
    + destruct cl as [|v rest]; [reflexivity |]. cbn [map fst2]. rewrite gsorted_cons2.
      inversion I1 as [|? ? Iv _]; subst. rewrite (proj1 (Forall_forall _ _) Hk _ Iv). exact S1.
    + destruct cl as [|v rest]; [reflexivity |]. rewrite gsorted_cons2.
      inversion I1 as [|? ? Iv _]; subst. inversion R1 as [|? ? [k' [t' [u' [-> [Du' _]]]]] _]; subst.
      pose proof (proj1 (Forall_forall _ _) Hk _ Iv) as C. cbn [fst2] in C. unfold gcmp in C. rewrite Du, Du' in C.
      unfold row_cmp, decs. cbn [map all_some dec]. rewrite Du, Du'. cbn [vals_cmp]. rewrite C. exact S2.
    + constructor; [exists k, t, u; auto | exact R1].
    + constructor; [left; reflexivity |]. apply Forall_forall. intros v Hv. right. exact (proj1 (Forall_forall _ _) I1 v Hv).
Qed.

Lemma lrow_props : forall V, Forall lrow V ->
  Forall (fun v => exists x s, v = GT [x; GS s]) V /\ Forall (fun v => exists u, dec v = Some u) (map fst2 V) /\
  Forall (fun v => 0 < slen v) V.
Proof.
  induction 1 as [|v V [k [t [u [-> [Du L]]]]] _ [A [B C]]]; [split; [constructor | split; constructor] |].
  split; [constructor; [eauto | exact A] |]. split; [constructor; [exists u; exact Du | exact B] |].
  constructor; [cbn; exact L | exact C].
Qed.

(** ** The customers aligned with the sums: no searches (deliverable 2)

    When the customer table has as many rows as the sums and row [j]'s
    first column equals sum [j]'s key ([achk], one pass of native
    compares), the sums' keys being strictly increasing ([kchk]) make the
    customers strictly increasing too, so sum [j]'s two binary searches
    return [j] and [j + 1] ([bs_aligned], by [GirProof.gbs_spec]): the body
    loop takes customer [j] directly ([aloopF]). Otherwise the searching
    loop ([aloop]). *)

Definition aroundF (cS g10 : nat) (ps : list rpiece) : ge :=
  XLet (len_minus_1_minus (XGlob cS) (XVar 0))
   (XLet (XPrim PGet [XGlob cS; XVar 0])
    (XLet (XPrim PGet [XGlob g10; XVar 1])
     (XPrim (PAppend ps) [XVar 4; XProj 2 1 (XVar 0); XCase (XProj 2 1 (XVar 1)) (XVar 0) XBail]))).

Definition aloopF (cS g10 : nat) (ps : list rpiece) : ge :=
  XRange (XConst (GI 0)) (XPrim PLen [XGlob cS]) (XConst (GS EmptyString)) (aroundF cS g10 ps).

Definition astep (cS g10 : nat) : ge :=
  XIf (XPrim (PBin OEq) [XProj 2 0 (XPrim PGet [XGlob g10; XVar 0]); XProj 2 0 (XPrim PGet [XGlob cS; XVar 0])])
      (XVar 1) (XConst (GB false)).

Definition achk (cS g10 : nat) : ge :=
  XIf (XPrim (PBin OEq) [XPrim PLen [XGlob g10]; XPrim PLen [XGlob cS]])
    (XRange (XConst (GI 0)) (XPrim PLen [XGlob cS]) (XConst (GB true)) (astep cS g10))
    (XConst (GB false)).

Definition bodyx (cS g10 n1 n2 : nat) (u1 u2 : bool) (ps : list rpiece) : ge :=
  XIf (achk cS g10) (aloopF cS g10 ps) (aloop cS g10 n1 n2 u1 u2 ps).

(** Row [j] of the customers: two fields, the first equal to sum [j]'s key. *)
Definition aligned (T X : list gv) : Prop :=
  length T = length X /\
  forall j, j < length X -> exists c nm, nth j T GU = GT [c; nm] /\ prim_sem (PBin OEq) [c; key2 (nth j X GU)] = Some (GB true).

Lemma eq_dec_eq : forall a b, prim_sem (PBin OEq) [a; b] = Some (GB true) -> exists u, dec a = Some u /\ dec b = Some u.
Proof.
  intros a b H. cbn [prim_sem] in H. destruct (dec a) as [x|]; [| discriminate]. destruct (dec b) as [y|]; [| discriminate].
  cbn in H. injection H as H. apply GirProof.value_eqb_true in H. subst y. exists x. split; reflexivity.
Qed.

(** Under the alignment, the searches for sum [j]'s key. *)
Lemma bs_aligned : forall T X j, aligned T X -> in_range (Z.of_nat (length T)) = true -> j < length X ->
  (forall i i', i < i' < length X -> gcmp (key2 (nth i X GU)) (key2 (nth i' X GU)) = Lt) ->
  forall u, bs_result (gbs bs_fuel (first_below u (key2 (nth j X GU))) T 0 (length T)) =
            Some (GI (Z.of_nat (if u then S j else j))).
Proof.
  intros T X j [LT AL] Hr Hj KS u.
  (* the decoded keys *)
  destruct (AL j Hj) as [cj [nmj [Ej Qj]]]. destruct (eq_dec_eq _ _ Qj) as [uj [Dcj Dkj]].
  assert (BEL : forall i, i < length T -> first_below u (key2 (nth j X GU)) (nth i T GU) =
                (if u then Nat.leb i j else Nat.ltb i j)).
  { intros i Hi. rewrite LT in Hi. destruct (AL i Hi) as [ci [nmi [Ei Qi]]]. destruct (eq_dec_eq _ _ Qi) as [ui [Dci Dki]].
    rewrite Ei. cbn [first_below]. rewrite Dci, Dkj.
    destruct (Nat.lt_total i j) as [Lt0 | [-> | Gt0]].
    - pose proof (KS i j ltac:(lia)) as C. unfold gcmp in C. rewrite Dki, Dkj in C. rewrite C.
      destruct u; symmetry; [apply Nat.leb_le | apply Nat.ltb_lt]; lia.
    - rewrite Dki in Dkj. injection Dkj as ->. rewrite value_cmp_refl.
      destruct u; symmetry; [apply Nat.leb_le | apply Nat.ltb_ge]; lia.
    - pose proof (KS j i ltac:(lia)) as C. unfold gcmp in C. rewrite Dkj, Dki in C.
      rewrite value_cmp_antisym, C. cbn [CompOpp].
      destruct u; symmetry; [apply Nat.leb_gt | apply Nat.ltb_ge]; lia. }
  assert (R63 : (Z.of_nat (length T - 0) < 2 ^ Z.of_nat 63)%Z).
  { rewrite Nat.sub_0_r. pose proof (in_range_nat _ Hr) as M. unfold int_max in M.
    assert ((2 ^ 62 <= 2 ^ Z.of_nat 63)%Z) by (apply Z.pow_le_mono_r; lia). lia. }
  set (k := key2 (nth j X GU)) in *.
  destruct (WasmSearch.gbs_some (first_below u k) T 63 0 (length T) ltac:(lia) R63) as [r [Er Rr]].
  rewrite bs_fuel_eq, Er.
  assert (Mono : forall i i' xi xi', i < i' -> nth_error T i = Some xi -> nth_error T i' = Some xi' ->
                   first_below u k xi' = true -> first_below u k xi = true).
  { intros i i' xi xi' Hii Ei Ei' B.
    assert (Li' : i' < length T) by (apply nth_error_Some; rewrite Ei'; discriminate).
    apply (nth_error_nth T i GU) in Ei. apply (nth_error_nth T i' GU) in Ei'. subst xi xi'.
    rewrite (BEL i') in B by lia. rewrite (BEL i) by lia.
    destruct u; [apply Nat.leb_le in B; apply Nat.leb_le | apply Nat.ltb_lt in B; apply Nat.ltb_lt]; lia. }
  assert (H3 : forall i x, nth_error T i = Some x -> i < 0 -> first_below u k x = true) by (intros; exfalso; lia).
  assert (H4 : forall i x, nth_error T i = Some x -> length T <= i -> first_below u k x = false).
  { intros i x Hi L. exfalso. assert (i < length T) by (apply nth_error_Some; rewrite Hi; discriminate). lia. }
  destruct (GirProof.gbs_spec (S 63) (first_below u k) T 0 (length T) r Mono ltac:(lia) H3 H4 Er) as [Rl Rc].
  assert (Hrj : r = (if u then S j else j)).
  { destruct (Nat.lt_total r (if u then S j else j)) as [L | [E | L]]; [exfalso | exact E | exfalso].
    - assert (Lr : r < length T) by (destruct u; lia).
      destruct (nth_error T r) as [x|] eqn:Ex; [| apply nth_error_None in Ex; lia].
      pose proof (proj2 (Rc r x Ex)) as C. apply (nth_error_nth T r GU) in Ex. subst x.
      rewrite (BEL r Lr) in C.
      destruct u; cbn in L; [specialize (C (proj2 (Nat.leb_le r j) ltac:(lia))) | specialize (C (proj2 (Nat.ltb_lt r j) L))]; lia.
    - assert (Lb : (if u then S j else j) < length T) by lia.
      destruct (nth_error T (if u then S j else j)) as [x|] eqn:Ex; [| apply nth_error_None in Ex; lia].
      pose proof (proj1 (Rc _ x Ex) L) as C. apply (nth_error_nth T _ GU) in Ex. subst x.
      rewrite (BEL _ Lb) in C. destruct u; [apply Nat.leb_le in C | apply Nat.ltb_lt in C]; lia. }
  rewrite Hrj. cbn [bs_result].
  replace (in_range (Z.of_nat (if u then S j else j))) with true; [reflexivity |].
  symmetry. apply (in_range_le _ (Z.of_nat (length T))); [destruct u; lia | exact Hr].
Qed.

(** The index a round reads. *)
Lemma jidx : forall G rho cS xs m acc, nth_error G cS = Some (GA xs) -> in_range (Z.of_nat (length xs)) = true -> m < length xs ->
  geval G (GI (Z.of_nat (length xs) - Z.of_nat (S m)) :: acc :: rho) (len_minus_1_minus (XGlob cS) (XVar 0)) =
  Some (GI (Z.of_nat m)).
Proof.
  intros G rho cS xs m acc Ec Hr Hm. pose proof (in_range_nat _ Hr) as Hmax.
  assert (Hb : (int_max = 4611686018427387903 /\ int_min = -4611686018427387904)%Z)
    by (unfold int_max, int_min; split; reflexivity).
  unfold len_minus_1_minus. rewrite geval_prim. cbn [gevals]. rewrite geval_prim. cbn [gevals]. rewrite geval_prim.
  cbn [gevals geval nth_error]. rewrite Ec, len_sem, Hr. cbv beta iota.
  rewrite sub_sem by (apply in_range_between; lia). cbv beta iota.
  rewrite sub_sem by (apply in_range_between; lia). f_equal. f_equal. lia.
Qed.

Lemma get_tab : forall G rho g tg T m x, nth_error G g = Some tg -> tab_rows tg = Some T -> nth_error T m = Some x ->
  geval G (GI (Z.of_nat m) :: rho) (XPrim PGet [XGlob g; XVar 0]) = Some x.
Proof.
  intros G rho g tg T m x E TT Ex. rewrite geval_prim. cbn [gevals geval nth_error]. rewrite E.
  rewrite (tab_get tg T m TT). exact Ex.
Qed.

(** One round of the aligned loop: what the original's inner loop puts in front. *)
Lemma roundF_ok : forall G1 G2 cS g10 n1 n2 ps X T tg m a w rho,
  nth_error G2 cS = Some (GA X) -> in_range (Z.of_nat (length X)) = true -> m < length X ->
  nth_error G1 g10 = Some tg -> nth_error G2 g10 = Some tg -> tab_rows tg = Some T -> aligned T X ->
  (forall i i', i < i' < length X -> gcmp (key2 (nth i X GU)) (key2 (nth i' X GU)) = Lt) ->
  nelit ps = true ->
  geval G2 (GI (Z.of_nat (length X) - Z.of_nat (S m)) :: GS a :: rho) (aroundF cS g10 ps) = Some w ->
  exists k s line, nth_error X m = Some (GT [k; s]) /\ lshape k line /\ foldp line (GS a) = Some w /\
    forall l, geval G1 [GL l; s; k] (innert g10 n1 n2 false true ps caseF) = Some (GL (line ++ l)).
Proof.
  intros G1 G2 cS g10 n1 n2 ps X T tg m a w rho Ec Hr Hm E1 E2 TT AL KS N H.
  destruct AL as [LT AL'].
  destruct (AL' m Hm) as [c [nm [Tm Qm]]].
  assert (Hr' : in_range (Z.of_nat (length T)) = true) by (rewrite LT; exact Hr).
  assert (Tm' : nth_error T m = Some (GT [c; nm])) by (rewrite <- Tm; apply nth_error_nth'; lia).
  unfold aroundF in H. rewrite (let_some _ _ _ _ _ (jidx G2 rho cS X m (GS a) Ec Hr Hm)) in H.
  destruct (nth_error X m) as [x|] eqn:Ex; [| apply nth_error_None in Ex; lia].
  rewrite (let_some _ _ _ _ _ (get_tab G2 _ cS (GA X) X m x Ec eq_refl Ex)) in H.
  rewrite (let_some _ _ _ _ (GT [c; nm])) in H.
  2:{ rewrite geval_prim. cbn [gevals geval nth_error]. rewrite E2, (tab_get tg T m TT). exact Tm'. }
  rewrite geval_prim in H. cbn [gevals geval nth_error length Nat.eqb] in H.
  destruct x as [| | | | xs | | | | | | ]; try discriminate.
  destruct xs as [|k [|s [|y xs]]]; cbn [length Nat.eqb nth_error] in H; try discriminate.
  destruct s as [| | | | | sv | sv | | | | ]; cbn [nth_error] in H; try discriminate.
  rewrite append_sem in H. destruct (render [nm; sv] ps) as [t|] eqn:Rt; [| discriminate]. injection H as <-.
  assert (Km : key2 (nth m X GU) = k) by (rewrite (nth_error_nth X m GU Ex); reflexivity).
  rewrite Km in Qm. destruct (eq_dec_eq _ _ Qm) as [uk [_ Dk]].
  exists k, (GInl sv), [GT [k; GS t]].
  split; [first [exact Ex | reflexivity] |]. split; [right; exists t, uk; split; [reflexivity | split; [exact Dk | exact (render_ne _ _ _ N Rt)]] |].
  split; [cbn [foldp pstep]; reflexivity |].
  intros l. unfold innert.
  (* the searches: [m] and [m + 1] *)
  assert (BL : forall u n, geval G1 [GL l; GInl sv; k] (bnd g10 n u) = Some (GI (Z.of_nat (if u then S m else m)))).
  { intros u n. unfold bnd. rewrite GirFuseGroup.geval_let, geval_var. cbn [nth_error]. cbv beta iota.
    rewrite geval_prim. cbn [gevals geval nth_error]. rewrite E1, prim_bsearch, TT. rewrite <- Km.
    exact (bs_aligned T X m (conj LT AL') Hr' Hm KS u). }
  rewrite geval_range, (BL false n1), (BL true n2), geval_var. cbn [nth_error].
  replace (Z.of_nat (S m) - Z.of_nat m)%Z with 1%Z by lia. change (Z.to_nat 1) with 1%nat. cbn [range_go].
  replace (Z.of_nat (S m) - Z.of_nat 1)%Z with (Z.of_nat m) by lia.
  unfold bodyt. rewrite (let_some _ _ _ _ _ (get_tab G1 _ g10 tg T m _ E1 TT Tm')).
  rewrite geval_if.
  rewrite (prim2_eval G1 [GT [c; nm]; GI (Z.of_nat m); GL l; GL l; GInl sv; k] (PBin OEq) (XProj 2 0 (XVar 0)) (XVar 5) c k
             eq_refl eq_refl), Qm. cbv beta iota.
  rewrite GirFuseGroup.geval_let, geval_proj, geval_var. cbn [nth_error length Nat.eqb]. rewrite geval_with. cbn [gevals geval nth_error].
  unfold tailt, caseF. rewrite geval_cons, geval_tup. cbn [gevals]. rewrite geval_prim. cbn [gevals geval nth_error].
  rewrite append_sem, Rt. reflexivity.
Qed.

Lemma aloopF_go : forall G1 G2 cS g10 n1 n2 ps X T tg rho m w,
  nth_error G2 cS = Some (GA X) -> in_range (Z.of_nat (length X)) = true ->
  nth_error G1 g10 = Some tg -> nth_error G2 g10 = Some tg -> tab_rows tg = Some T -> aligned T X ->
  (forall i i', i < i' < length X -> gcmp (key2 (nth i X GU)) (key2 (nth i' X GU)) = Lt) ->
  nelit ps = true -> m <= length X ->
  range_go G2 rho (aroundF cS g10 ps) (Z.of_nat (length X)) (GS EmptyString) m = Some w ->
  exists Ls, length Ls = m /\ foldp (concat Ls) (GS EmptyString) = Some w /\
    forall j, j < m -> rfacts G1 g10 n1 n2 false true ps X j (nth j Ls []).
Proof.
  intros G1 G2 cS g10 n1 n2 ps X T tg rho m. induction m as [|m IH]; intros w Ec Hr E1 E2 TT AL KS N Hm H.
  - cbn in H. injection H as <-. exists []. split; [reflexivity | split; [reflexivity | intros; lia]].
  - cbn [range_go] in H.
    destruct (range_go G2 rho (aroundF cS g10 ps) (Z.of_nat (length X)) (GS EmptyString) m) as [acc|] eqn:Em;
      [| discriminate].
    destruct (IH acc Ec Hr E1 E2 TT AL KS N ltac:(lia) ltac:(first [exact Em | reflexivity])) as [Ls [LL [FL RL]]].
    destruct (foldp_gs _ _ _ FL) as [a ->].
    destruct (roundF_ok G1 G2 cS g10 n1 n2 ps X T tg m a w rho Ec Hr ltac:(lia) E1 E2 TT AL KS N H)
      as [k [s [line [Ex [Sh [Fw Il]]]]]].
    exists (Ls ++ [line]). split; [rewrite length_app, LL; cbn; lia |]. split.
    + rewrite concat_app, foldp_app, FL. cbn [concat]. rewrite app_nil_r. exact Fw.
    + intros j Hj. destruct (Nat.lt_ge_cases j m) as [Lt0|Ge].
      * rewrite app_nth1 by lia. exact (RL j Lt0).
      * assert (j = m) by lia. subst j. rewrite app_nth2 by lia. rewrite LL, Nat.sub_diag. cbn [nth].
        unfold rfacts. exists k, s. split; [exact Ex | split; [exact Sh | exact Il]].
Qed.

(** The alignment check. *)
Lemma astep_go : forall G rho cS g10 X tg T m, nth_error G cS = Some (GA X) -> nth_error G g10 = Some tg -> tab_rows tg = Some T ->
  m <= length X -> range_go G rho (astep cS g10) (Z.of_nat (length X)) (GB true) m = Some (GB true) ->
  forall j, length X - m <= j < length X ->
    exists c nm, nth j T GU = GT [c; nm] /\ prim_sem (PBin OEq) [c; key2 (nth j X GU)] = Some (GB true).
Proof.
  intros G rho cS g10 X tg T m Ec E10 TT. induction m as [|m IH]; intros Hm H j Hj; [lia |].
  cbn [range_go] in H.
  destruct (range_go G rho (astep cS g10) (Z.of_nat (length X)) (GB true) m) as [acc|] eqn:Em; [| discriminate].
  unfold astep in H. rewrite geval_if in H.
  destruct (geval G (GI (Z.of_nat (length X) - Z.of_nat (S m)) :: acc :: rho)
             (XPrim (PBin OEq) [XProj 2 0 (XPrim PGet [XGlob g10; XVar 0]); XProj 2 0 (XPrim PGet [XGlob cS; XVar 0])]))
    as [[| [] | | | | | | | | |]|] eqn:E; try discriminate.
  - rewrite geval_var in H. cbn [nth_error] in H. injection H as ->.
    destruct (Nat.eq_dec j (length X - S m)) as [-> | Ne]; [| apply (IH ltac:(lia) ltac:(first [exact Em | reflexivity])); lia].
    replace (Z.of_nat (length X) - Z.of_nat (S m))%Z with (Z.of_nat (length X - S m)) in E by lia.
    rewrite geval_prim in E. cbn [gevals] in E. rewrite !geval_proj in E. rewrite !geval_prim in E.
    cbn [gevals geval nth_error] in E. rewrite Ec, E10 in E.
    rewrite (tab_get tg T _ TT), (tab_get (GA X) X _ eq_refl) in E.
    destruct (nth_error T (length X - S m)) as [r|] eqn:Er; [| discriminate].
    destruct r as [| | | | rs | | | | | | ]; try discriminate.
    destruct rs as [|c [|nm [|? ?]]]; cbn [length Nat.eqb nth_error] in E; try discriminate.
    destruct (nth_error X (length X - S m)) as [x|] eqn:Ex; [| discriminate].
    destruct x as [| | | | xs | | | | | | ]; try discriminate.
    destruct xs as [|k [|s [|? ?]]]; cbn [length Nat.eqb nth_error] in E; try discriminate.
    exists c, nm. rewrite (nth_error_nth T _ GU Er), (nth_error_nth X _ GU Ex). split; [reflexivity | exact E].
  all: rewrite geval_const in H; discriminate.
Qed.

Lemma len_val : forall tg T v, tab_rows tg = Some T -> prim_sem PLen [tg] = Some v ->
  v = GI (Z.of_nat (length T)) /\ in_range (Z.of_nat (length T)) = true.
Proof.
  intros tg T v TT H. destruct tg; cbn [tab_rows] in TT; try discriminate; injection TT as ->; cbn [prim_sem] in H.
  all: destruct (in_range (Z.of_nat (length T))) eqn:R; [injection H as <-; split; reflexivity | discriminate].
Qed.

Lemma achk_ok : forall G rho cS g10 X tg T, nth_error G cS = Some (GA X) -> nth_error G g10 = Some tg -> tab_rows tg = Some T ->
  geval G rho (achk cS g10) = Some (GB true) -> aligned T X.
Proof.
  intros G rho cS g10 X tg T Ec E10 TT H. unfold achk in H. rewrite geval_if in H.
  assert (EQL : geval G rho (XPrim (PBin OEq) [XPrim PLen [XGlob g10]; XPrim PLen [XGlob cS]]) =
                match prim_sem PLen [tg], prim_sem PLen [GA X] with
                | Some a, Some b => prim_sem (PBin OEq) [a; b] | _, _ => None end).
  { rewrite geval_prim. cbn [gevals]. rewrite !geval_prim. cbn [gevals geval]. rewrite Ec, E10.
    destruct (prim_sem PLen [tg]); destruct (prim_sem PLen [GA X]); reflexivity. }
  rewrite EQL in H. clear EQL.
  destruct (prim_sem PLen [tg]) as [v1|] eqn:L1; [| discriminate].
  destruct (len_val tg T v1 TT L1) as [-> _].
  destruct (prim_sem PLen [GA X]) as [v2|] eqn:L2; [| discriminate].
  destruct (len_val (GA X) X v2 eq_refl L2) as [-> Hr].
  rewrite eqint_sem in H. destruct (Z.eqb_spec (Z.of_nat (length T)) (Z.of_nat (length X))) as [EL|]; [| discriminate].
  apply Nat2Z.inj in EL. split; [exact EL |].
  rewrite geval_range, geval_const, geval_prim, geval_const in H. cbn [gevals geval] in H. rewrite Ec, L2 in H.
  cbv beta iota in H. replace (Z.of_nat (length X) - 0)%Z with (Z.of_nat (length X)) in H by lia. rewrite Nat2Z.id in H.
  intros j Hj. apply (astep_go G rho cS g10 X tg T (length X) Ec E10 TT (le_n _) H). lia.
Qed.

Print Assumptions achk_ok.

(** What a body loop must give (the facts of [aloop_go]), in the fused
    response's environment: the line view's globals [c], [c+1] empty, the
    sums at [c+2]. *)
Definition bok (c g10 n1 n2 : nat) (u1 u2 : bool) (ps : list rpiece) (bd : ge) : Prop :=
  forall G X rho w, length G = c -> in_range (Z.of_nat (length X)) = true ->
    (forall i i', i < i' < length X -> gcmp (key2 (nth i X GU)) (key2 (nth i' X GU)) = Lt) ->
    geval ((G ++ [GA []; GA []]) ++ [GA X]) rho bd = Some w ->
    exists Ls, length Ls = length X /\ foldp (concat Ls) (GS EmptyString) = Some w /\
      forall j, j < length X -> rfacts (G ++ [GA X]) g10 n1 n2 u1 u2 ps X j (nth j Ls []).

Lemma g3_sums : forall G X, nth_error ((G ++ [GA []; GA []]) ++ [GA X]) (S (S (length G))) = Some (GA X).
Proof.
  intros G X. rewrite <- app_assoc, nth_error_app2 by lia. replace (S (S (length G)) - length G) with 2 by lia. reflexivity.
Qed.

Lemma g3_pre : forall G X j, j < length G -> nth_error ((G ++ [GA []; GA []]) ++ [GA X]) j = nth_error G j.
Proof. intros G X j L. rewrite <- app_assoc. apply nth_error_app1, L. Qed.

Lemma loop_range : forall G rho cS X b w, nth_error G cS = Some (GA X) -> in_range (Z.of_nat (length X)) = true ->
  geval G rho (XRange (XConst (GI 0)) (XPrim PLen [XGlob cS]) (XConst (GS EmptyString)) b) = Some w ->
  range_go G rho b (Z.of_nat (length X)) (GS EmptyString) (length X) = Some w.
Proof.
  intros G rho cS X b w E Hr H. rewrite geval_range, geval_const, geval_prim in H. cbn [gevals geval] in H.
  rewrite E, len_sem, Hr in H. cbv beta iota in H.
  replace (Z.of_nat (length X) - 0)%Z with (Z.of_nat (length X)) in H by lia. rewrite Nat2Z.id in H. exact H.
Qed.

Lemma aloop_bok : forall c g10 n1 n2 u1 u2 ps, g10 < c -> nelit ps = true ->
  bok c g10 n1 n2 u1 u2 ps (aloop (S (S c)) g10 n1 n2 u1 u2 ps).
Proof.
  intros c g10 n1 n2 u1 u2 ps L10 N G X rho w LG Hr KS EB. subst c.
  apply (loop_range _ _ _ X _ _ (g3_sums G X) Hr) in EB.
  assert (E10 : nth_error (G ++ [GA X]) g10 = nth_error ((G ++ [GA []; GA []]) ++ [GA X]) g10)
    by (rewrite g3_pre, nth_error_app1 by lia; reflexivity).
  exact (aloop_go (G ++ [GA X]) _ _ g10 n1 n2 u1 u2 ps X rho (length X) w (g3_sums G X) Hr E10 N (le_n _) EB).
Qed.

Lemma achk_tab : forall G rho cS g10 v, geval G rho (achk cS g10) = Some v ->
  exists tg T, nth_error G g10 = Some tg /\ tab_rows tg = Some T.
Proof.
  intros G rho cS g10 v H. unfold achk in H. rewrite geval_if in H.
  rewrite geval_prim in H. cbn [gevals] in H. rewrite !geval_prim in H. cbn [gevals geval] in H.
  destruct (nth_error G g10) as [tg|]; [| discriminate].
  exists tg. destruct tg; cbn [tab_rows]; try (eexists; split; reflexivity); cbn [prim_sem] in H; discriminate.
Qed.

Lemma bodyx_bok : forall c g10 n1 n2 ps, g10 < c -> nelit ps = true ->
  bok c g10 n1 n2 false true ps (bodyx (S (S c)) g10 n1 n2 false true ps).
Proof.
  intros c g10 n1 n2 ps L10 N G X rho w LG Hr KS EB. subst c.
  unfold bodyx in EB. rewrite geval_if in EB.
  destruct (geval ((G ++ [GA []; GA []]) ++ [GA X]) rho (achk (S (S (length G))) g10)) as [[| [] | | | | | | | | |]|] eqn:EA;
    try discriminate.
  - (* aligned: customer [j] directly *)
    destruct (achk_tab _ _ _ _ _ EA) as [tg [T [E2 TT]]].
    pose proof (achk_ok _ _ _ _ X tg T (g3_sums G X) E2 TT EA) as AL.
    apply (loop_range _ _ _ X _ _ (g3_sums G X) Hr) in EB.
    assert (E1 : nth_error (G ++ [GA X]) g10 = Some tg) by (rewrite nth_error_app1 by lia; rewrite <- E2, g3_pre by lia; reflexivity).
    exact (aloopF_go (G ++ [GA X]) _ _ g10 n1 n2 ps X T tg rho (length X) w (g3_sums G X) Hr E1 E2 TT AL KS N (le_n _) EB).
  - (* not: the searches *)
    exact (aloop_bok (length G) g10 n1 n2 false true ps L10 N G X rho w eq_refl Hr KS EB).
Qed.

(** ** The checks *)

Lemma gtest_all : forall G rho cs, geval G rho (gtest cs) = Some (GB true) ->
  Forall (fun c => geval G rho c = Some (GB true)) cs.
Proof.
  intros G rho. induction cs as [|c cs IH]; intros H; [constructor |].
  cbn [gtest fold_right] in H. fold (gtest cs) in H. rewrite geval_if in H.
  destruct (geval G rho c) as [[| [] | | | | | | | | |]|] eqn:E; try discriminate.
  constructor; [exact E | exact (IH H)].
Qed.

Lemma chk_pre : forall G X g rho, g < length G -> geval (G ++ X) rho (chk9 g) = geval G rho (chk9 g).
Proof.
  intros G X g rho L. unfold chk9. rewrite !geval_prim. cbn [gevals]. rewrite !geval_prim. cbn [gevals geval].
  rewrite nth_error_app1 by exact L. reflexivity.
Qed.

(** ** The line view's value *)

Definition d9t (g16 : nat) (ts : list ty) (t : ty) (z : Z) (g14 : nat) (cs : list ge) (g13 kc v1 v2 : nat)
  (l1 l2 : list ty) (g11 c g10 n1 n2 : nat) (u1 u2 : bool) (ps : list rpiece) : ge :=
  XIf (chk9 g16)
    (XGLet (XPrim PArr [XPrim (PGroupFold ts t cadd (VInt z)) [XWith [XNil] (outp g14 cs (innp g13 kc v1 v2))]])
           (linet l1 l2 g11 c (innert g10 n1 n2 u1 u2 ps caseF)))
    XBail.

Lemma d9_ok : forall G g16 ts t z g14 cs g13 kc v1 v2 l1 l2 g11 g10 n1 n2 u1 u2 ps X Ls,
  kc < 3 -> v1 < 3 -> v2 < 3 -> g11 < length G ->
  geval G [] (chk9 g16) = Some (GB true) -> geval G [] (chk9 g11) = Some (GB true) ->
  geval G [] (gcond g14 cs) = Some (GB true) ->
  geval G [] (XPrim (PGroupFoldT cadd (VInt z) 3 kc v1 v2) [XGlob g13]) = Some (GL X) ->
  in_range (Z.of_nat (length X)) = true -> length Ls = length X ->
  (forall j, j < length X -> rfacts (G ++ [GA X]) g10 n1 n2 u1 u2 ps X j (nth j Ls [])) ->
  gsorted row_cmp (concat Ls) = true ->
  geval G [] (d9t g16 ts t z g14 cs g13 kc v1 v2 l1 l2 g11 (length G) g10 n1 n2 u1 u2 ps) = Some (GA (concat Ls)).
Proof.
  intros G g16 ts t z g14 cs g13 kc v1 v2 l1 l2 g11 g10 n1 n2 u1 u2 ps X Ls Lk L1 L2 L11 C16 C11 Cg EX Hr LL RF SR.
  unfold d9t. rewrite geval_if, C16, geval_glet.
  assert (EF : geval G [] (XPrim (PGroupFold ts t cadd (VInt z)) [XWith [XNil] (outp g14 cs (innp g13 kc v1 v2))]) = Some (GL X)).
  { apply (tgf_ok G [] cadd (VInt z) ts t g14 g13 kc v1 v2 cs (GL X) Lk L1 L2).
    unfold tgf. rewrite geval_if, Cg. exact EX. }
  rewrite (prim1_eval _ _ _ _ _ EF). cbn [prim_sem]. cbv beta iota.
  unfold linet.
  rewrite (prim1_eval _ _ PArr _ (GL (concat Ls))); [reflexivity |].
  rewrite (prim2_eval _ _ (PMergeRows l1) _ _ (GL []) (GL (concat Ls))); [reflexivity | |].
  - apply g9_empty. fold (chk9 g11). rewrite chk_pre by exact L11. exact C11.
  - rewrite (prim1_eval _ _ (PSortRows l2) _ (GL (concat Ls))).
    + cbn [prim_sem]. unfold sort_dedup. rewrite SR. reflexivity.
    + exact (line_scan G X g10 n1 n2 u1 u2 ps Ls [] Hr LL RF).
Qed.

Print Assumptions d9_ok.

(** ** The response's value

    [response]'s code (after [GirFuse]'s join rewrite): per [lines] row
    [(rid, V)], the row [(rid, m1, m2, body)], [body] the loop appending
    [V]'s texts (locals of the row: the accumulator, [V], [rid]). *)

Definition jloop : ge :=
  XLet (XPrim PArr [XVar 1]) (XRange (XConst (GI 0)) (XPrim PLen [XVar 0]) (XConst (GS EmptyString))
    (XLet (XPrim PGet [XVar 2; len_minus_1_minus (XVar 2) (XVar 0)]) (XPrim (PAppend [RStr 0]) [XVar 2; XProj 2 1 (XVar 0)]))).

Definition rowj (m1 m2 : gv) : ge := XCons (XTup [XVar 2; XConst m1; XConst m2; jloop]) (XVar 0).

Lemma jloop_val : forall G a rho V pr, foldp V (GS EmptyString) = Some pr -> in_range (Z.of_nat (length V)) = true ->
  geval G (a :: GL V :: rho) jloop = Some pr.
Proof.
  intros G a rho V pr FV RV. unfold jloop.
  rewrite (let_some _ _ _ _ (GA V)) by reflexivity.
  assert (HL : geval G (GA V :: a :: GL V :: rho) (XPrim PLen [XVar 0]) = Some (GI (Z.of_nat (length V))))
    by (rewrite (prim1_eval G (GA V :: a :: GL V :: rho) PLen (XVar 0) (GA V) eq_refl), len_sem, RV; reflexivity).
  rewrite geval_range, geval_const, HL, geval_const. replace (Z.of_nat (length V) - 0)%Z with (Z.of_nat (length V)) by lia.
  rewrite Nat2Z.id.
  assert (RO : forall m, m <= length V -> range_go G (GA V :: a :: GL V :: rho)
      (XLet (XPrim PGet [XVar 2; len_minus_1_minus (XVar 2) (XVar 0)]) (XPrim (PAppend [RStr 0]) [XVar 2; XProj 2 1 (XVar 0)]))
      (Z.of_nat (length V)) (GS EmptyString) m = foldp (firstn m V) (GS EmptyString)).
  { induction m as [|m IHm]; intros Hm; [reflexivity |]. cbn [range_go]. rewrite IHm by lia.
    destruct (nth_error V m) as [x|] eqn:Ex; [| apply nth_error_None in Ex; lia].
    rewrite (firstn_snoc V m x Ex), foldp_app. destruct (foldp (firstn m V) (GS EmptyString)) as [b|]; [| reflexivity].
    rewrite (let_some _ _ _ _ x (eq_trans (idx_ok G (a :: GL V :: rho) V m b RV ltac:(lia)) Ex)).
    rewrite app_step. cbn [foldp]. destruct (pstep b x); reflexivity. }
  rewrite (RO (length V) (le_n _)), firstn_all. exact FV.
Qed.

Definition d11t (l1 l2 : list ty) (g15 c : nat) (m1 m2 : gv) : ge := linet l1 l2 g15 c (rowj m1 m2).

Lemma sort1 : forall x, sort_dedup row_cmp [x] = [x].
Proof. reflexivity. Qed.

Lemma d11_ok : forall G l1 l2 g15 m1 m2 R body, g15 < length G ->
  geval G [] (chk9 g15) = Some (GB true) ->
  (R = [] /\ body = EmptyString \/ exists rid V, R = [GT [rid; GL V]] /\ foldp V (GS EmptyString) = Some (GS body) /\
     in_range (Z.of_nat (length V)) = true) ->
  geval (G ++ [GA R]) [] (d11t l1 l2 g15 (length G) m1 m2) =
    Some (GA (match R with GT [rid; _] :: _ => [GT [rid; m1; m2; GS body]] | _ => [] end)).
Proof.
  intros G l1 l2 g15 m1 m2 R body L15 C15 HR. unfold d11t, linet.
  assert (E15 : geval (G ++ [GA R]) [] (XPrim PToList [XGlob g15]) = Some (GL [])).
  { apply g9_empty. fold (chk9 g15). rewrite chk_pre by exact L15. exact C15. }
  destruct HR as [[-> ->] | [rid [V [-> [FV RV]]]]].
  - rewrite (prim1_eval _ _ PArr _ (GL [])); [reflexivity |].
    rewrite (prim2_eval _ _ (PMergeRows l1) _ _ (GL []) (GL []) E15); [reflexivity |].
    rewrite (prim1_eval _ _ (PSortRows l2) _ (GL [])); [reflexivity |].
    unfold r1g. rewrite geval_with. cbn [gevals]. rewrite geval_nil. cbv beta iota.
    rewrite geval_range, geval_const, geval_var, geval_prim. cbn [gevals nth_error geval].
    rewrite glob_last, len_sem. reflexivity.
  - rewrite (prim1_eval _ _ PArr _ (GL [GT [rid; m1; m2; GS body]])); [reflexivity |].
    rewrite (prim2_eval _ _ (PMergeRows l1) _ _ (GL []) (GL [GT [rid; m1; m2; GS body]]) E15); [reflexivity |].
    rewrite (prim1_eval _ _ (PSortRows l2) _ (GL [GT [rid; m1; m2; GS body]])); [reflexivity |].
    unfold r1g. rewrite geval_with. cbn [gevals]. rewrite geval_nil. cbv beta iota.
    rewrite geval_range, geval_const, geval_var, geval_prim. cbn [gevals nth_error geval].
    rewrite glob_last, len_sem. cbn [length]. change (in_range (Z.of_nat 1)) with true. cbv beta iota.
    change (Z.to_nat (Z.of_nat 1 - 0)) with 1. cbn [range_go].
    rewrite (r1_body _ (length G) _ _ _ _ _ (glob_last _ _)). change (Z.of_nat 1 - Z.of_nat 1)%Z with 0%Z.
    change (Z.leb 0 0) with true. change (Z.to_nat 0) with O. cbn [nth_error]. cbv beta iota.
    unfold rowj. rewrite geval_cons, geval_tup. cbn [gevals].
    rewrite (jloop_val _ _ _ V _ FV RV). cbn [geval nth_error]. reflexivity.
Qed.

Print Assumptions d11_ok.

(** ** The [lines] view's value

    Its pair code: per request (row [a1], id [a2]) passing the guards
    [cs] (locals: the id, the row, the index, the accumulator), the tick
    rows with that id ([g17], by its two searches), and for each one the
    scan of [line]'s rows ([g19]) putting [((rid), (c, t))] in front. *)

Definition gtree3 (cs : list ge) (x : ge) : ge := fold_right (fun c e => XIf c e (XVar 3)) x cs.

Definition scan19 (g19 : nat) : ge :=
  XRange (XConst (GI 0)) (XPrim PLen [XGlob g19]) (XVar 0)
    (XLet (XPrim PGet [XGlob g19; XVar 0]) (XLet (XProj 2 0 (XVar 0)) (XLet (XProj 2 1 (XVar 1))
      (XWith [XVar 4; XVar 0; XVar 1; XVar 6] (XCons (XTup [XTup [XVar 3]; XTup [XVar 2; XVar 1]]) (XVar 0)))))).

Definition tkt (g17 n1 n2 g19 : nat) : ge :=
  XRange (XLet (XVar 1) (XPrim (PBsearch n1 false) [XGlob g17; XVar 0])) (XLet (XVar 1) (XPrim (PBsearch n2 true) [XGlob g17; XVar 0]))
    (XVar 0) (XLet (XPrim PGet [XGlob g17; XVar 0])
      (XIf (XPrim (PBin OEq) [XProj 1 0 (XVar 0); XVar 4]) (XWith [XVar 2; XVar 4] (scan19 g19)) (XVar 2))).

Definition a1t (g14 : nat) : ge := XPrim PGet [XGlob g14; XVar 0].
Definition a2t : ge := XProj 3 0 (XVar 0).

Definition pc10t (g14 : nat) (cs : list ge) (g17 n1 n2 g19 : nat) : ge :=
  XRange (XConst (GI 0)) (XPrim PLen [XGlob g14]) (XVar 0)
    (XLet (a1t g14) (XLet a2t (gtree3 cs (XWith [XVar 3; XVar 0] (tkt g17 n1 n2 g19))))).

Lemma gtree3_ok : forall G rho cs x, geval G rho (gtest cs) = Some (GB true) -> geval G rho (gtree3 cs x) = geval G rho x.
Proof.
  intros G rho cs x. induction cs as [|c cs IH]; intros H; [reflexivity |].
  cbn [gtest gtree3 fold_right] in H |- *. fold (gtest cs) in H. fold (gtree3 cs x).
  rewrite geval_if in H |- *.
  destruct (geval G rho c) as [[| [] | | | | | | | | |]|]; try discriminate.
  exact (IH H).
Qed.

Lemma scan19_ok : forall G g19 Lr rid l, nth_error G g19 = Some (GA Lr) -> in_range (Z.of_nat (length Lr)) = true ->
  Forall lrow Lr -> geval G [GL l; rid] (scan19 g19) = Some (GL (map (pk [rid]) Lr ++ l)).
Proof.
  intros G g19 Lr rid l E R F. unfold scan19.
  rewrite geval_range, geval_const, geval_var, geval_prim. cbn [gevals geval nth_error]. rewrite E, len_sem, R.
  cbv beta iota. rewrite <- (concat_single (map (pk [rid]) Lr)), map_map.
  apply (range_concat G [GL l; rid] _ 0 (Z.of_nat (length Lr)) (map (fun x => [pk [rid] x]) Lr)); [rewrite length_map; lia |].
  intros j l' Hj. rewrite length_map in Hj.
  destruct (nth_error Lr j) as [r|] eqn:Er; [| apply nth_error_None in Er; lia].
  replace (nth j (map (fun x => [pk [rid] x]) Lr) []) with [pk [rid] r].
  2:{ symmetry. apply nth_error_nth. rewrite nth_error_map, Er. reflexivity. }
  replace (0 + Z.of_nat j)%Z with (Z.of_nat j) by lia.
  pose proof (proj1 (Forall_forall _ _) F r (nth_error_In _ _ Er)) as [c [t [u [-> _]]]].
  rewrite (let_some _ _ _ _ (GT [c; GS t])).
  2:{ rewrite geval_prim. cbn [gevals geval nth_error]. rewrite E. cbn [prim_sem].
      destruct (Z.leb_spec 0 (Z.of_nat j)) as [_|]; [| lia]. rewrite Nat2Z.id. exact Er. }
  rewrite (let_some _ _ _ _ c) by reflexivity. rewrite (let_some _ _ _ _ (GS t)) by reflexivity.
  rewrite geval_with. cbn [gevals geval nth_error]. reflexivity.
Qed.

Lemma gbs1 : forall below r, gbs bs_fuel below [r] 0 1 = Some (if below r then 1 else 0).
Proof. intros below r. rewrite bs_fuel_eq. cbn. destruct (below r); reflexivity. Qed.

(** The tick lookup over a one-row table holding the id: the scan once. *)
Lemma tk_ok : forall G g17 n1 n2 g19 tg rid' rid Lr l, nth_error G g17 = Some tg -> tab_rows tg = Some [GT [rid']] ->
  prim_sem (PBin OEq) [rid'; rid] = Some (GB true) ->
  nth_error G g19 = Some (GA Lr) -> in_range (Z.of_nat (length Lr)) = true -> Forall lrow Lr ->
  geval G [GL l; rid] (tkt g17 n1 n2 g19) = Some (GL (map (pk [rid]) Lr ++ l)).
Proof.
  intros G g17 n1 n2 g19 tg rid' rid Lr l E17 T Eq E19 R F.
  assert (D : exists x, dec rid' = Some x /\ dec rid = Some x).
  { cbn [prim_sem] in Eq. destruct (dec rid') as [x|]; [| discriminate]. destruct (dec rid) as [y|]; [| discriminate].
    cbn in Eq. injection Eq as Eq. apply GirProof.value_eqb_true in Eq. subst y. exists x. split; reflexivity. }
  destruct D as [x [D1 D2]].
  assert (FB : forall u, first_below u rid (GT [rid']) = u).
  { intros u. cbn [first_below]. rewrite D1, D2, value_cmp_refl. reflexivity. }
  unfold tkt. rewrite geval_range.
  rewrite (let_some _ _ _ _ rid) by reflexivity. rewrite (let_some _ _ _ _ rid) by reflexivity.
  rewrite !geval_prim. cbn [gevals geval nth_error]. rewrite E17, !prim_bsearch, T. cbn [length].
  rewrite !gbs1, !FB. cbv beta iota. cbn [bs_result]. change (in_range (Z.of_nat 0)) with true. change (in_range (Z.of_nat 1)) with true.
  cbv beta iota. change (Z.to_nat (Z.of_nat 1 - Z.of_nat 0)) with 1. cbn [range_go].
  change (Z.of_nat 1 - Z.of_nat 1)%Z with 0%Z.
  rewrite (let_some _ _ _ _ (GT [rid'])).
  2:{ rewrite geval_prim. cbn [gevals geval nth_error]. rewrite E17.
      destruct tg; cbn [tab_rows] in T; try discriminate; injection T as ->; reflexivity. }
  rewrite geval_if.
  rewrite (prim2_eval G [GT [rid']; GI 0; GL l; GL l; rid] (PBin OEq) (XProj 1 0 (XVar 0)) (XVar 4) rid' rid eq_refl eq_refl), Eq.
  cbv beta iota. rewrite geval_with. cbn [gevals geval nth_error]. exact (scan19_ok G g19 Lr rid l E19 R F).
Qed.

Print Assumptions tk_ok.

(** ** The check and the fused response *)

(** One tick row, request 0 passing [lines]' guards, the tick row's id the request's. *)
Definition gcond10 (g14 : nat) (cs : list ge) (g17 : nat) : ge :=
  XIf (XPrim (PBin OEq) [XPrim PLen [XGlob g17]; XConst (GI 1)])
    (XWith [XConst (GI 0); XNil; XNil] (XLet (a1t g14) (XLet a2t
       (XIf (gtest cs) (XPrim (PBin OEq) [XProj 1 0 (XPrim PGet [XGlob g17; XConst (GI 0)]); XVar 0]) (XConst (GB false))))))
    (XConst (GB false)).

Definition ct (g16 g11 g12 g15 g14 : nat) (cs9 cs10 : list ge) (g17 : nat) : ge :=
  gtest [chk9 g16; chk9 g11; chk9 g12; chk9 g15; gcond g14 cs9; gcond10 g14 cs10 g17].

(** The response row from the body (locals: the body, the request id). *)
Definition fresp (m1 m2 : gv) : ge :=
  XIf (XPrim (PBin OEq) [XPrim (PUn OStrLen) [XVar 0]; XConst (GI 0)]) xnil_arr
      (XPrim PArr [XCons (XTup [XVar 1; XConst m1; XConst m2; XVar 0]) XNil]).

(** The fused response at global [c + 2] ([c] the line view's). *)
Definition ft (c : nat) (z : Z) (kc v1 v2 g13 g14 : nat) (bd : ge) (m1 m2 : gv) : ge :=
  XGLet (XPrim PArr [XPrim (PGroupFoldT cadd (VInt z) 3 kc v1 v2) [XGlob g13]])
    (XIf (kchk (S (S c)))
      (XWith [XConst (GI 0); XNil; XNil]
        (XLet (a1t g14) (XLet a2t (XLet bd (fresp m1 m2)))))
      XBail).

Lemma gtest_uses : forall cs i, forallb (fun e => negb (uses i e)) cs = true -> uses i (gtest cs) = false.
Proof.
  induction cs as [|c cs IH]; intros i H; [reflexivity |]. cbn [forallb] in H. apply andb_true_iff in H as [H1 H2].
  apply negb_true_iff in H1. cbn [gtest fold_right uses]. fold (gtest cs). rewrite H1, (IH i H2). reflexivity.
Qed.

Lemma get0 : forall G rho g14 row, geval G [GI 0; GL []; GL []] (a1t g14) = Some row ->
  forall G' a, (forall j, j <= g14 -> nth_error G' j = nth_error G j) -> geval G' (GI 0 :: a :: rho) (a1t g14) = Some row.
Proof.
  intros G rho g14 row H G' a A. unfold a1t in *. rewrite geval_prim in H |- *. cbn [gevals geval nth_error] in H |- *.
  rewrite A by lia. exact H.
Qed.

Lemma len_one : forall G rho g, geval G rho (XPrim (PBin OEq) [XPrim PLen [XGlob g]; XConst (GI 1)]) = Some (GB true) ->
  exists tg r, nth_error G g = Some tg /\ tab_rows tg = Some [r].
Proof.
  intros G rho g H. rewrite geval_prim in H. cbn [gevals] in H. rewrite geval_prim in H. cbn [gevals geval] in H.
  destruct (nth_error G g) as [tg|]; [| discriminate].
  destruct (prim_sem PLen [tg]) as [x|] eqn:Ex; [| discriminate]. apply eq_z in H. subst x.
  exists tg. destruct tg; cbn [prim_sem tab_rows] in Ex |- *; try discriminate.
  all: destruct (in_range _); [| discriminate]; injection Ex as Ex.
  all: match goal with l : list gv |- _ => destruct l as [|r [|r' l]]; cbn [length] in Ex; try lia end.
  all: exists r; split; reflexivity.
Qed.

Lemma len1 : forall G rho g, geval G rho (XPrim (PBin OEq) [XPrim PLen [XGlob g]; XConst (GI 1)]) = Some (GB true) ->
  forall G' rho', nth_error G' g = nth_error G g -> geval G' rho' (XPrim PLen [XGlob g]) = Some (GI 1).
Proof.
  intros G rho g H G' rho' E. rewrite geval_prim in H. cbn [gevals] in H. rewrite geval_prim in H. cbn [gevals geval] in H.
  rewrite geval_prim. cbn [gevals geval]. rewrite E.
  destruct (nth_error G g) as [tg|]; [| discriminate].
  destruct (prim_sem PLen [tg]) as [x|] eqn:Ex; [| discriminate]. apply eq_z in H. subst x. first [exact Ex | reflexivity].
Qed.

Lemma strlen_eval : forall G body rho, geval G (GS body :: rho) (XPrim (PUn OStrLen) [XVar 0]) =
  if in_range (Z.of_nat (String.length body)) then Some (GI (Z.of_nat (String.length body))) else None.
Proof. intros G body rho. rewrite geval_prim. cbn [gevals geval nth_error]. apply strlen_sem. Qed.

Theorem lsem_ok : forall c g16 ts t z g14 cs9 g13 kc v1 v2 l1 l2 g11 g10 n1 n2 u1 u2 ps
                          m1' m2' g12 ts' t' cs10 g17 n1' n2' l1'' l2'' g15 m1 m2 bd,
  kc < 3 -> v1 < 3 -> v2 < 3 -> g10 < c -> g11 < c -> g12 < c -> g13 < c -> g14 < c -> g15 < c -> g17 < c ->
  bok c g10 n1 n2 u1 u2 ps bd -> forallb (fun e => negb (uses 3 e)) cs10 = true ->
  GirFuseView.gok (fun j => Nat.ltb j c) (gtest cs10) = true ->
  bsem c (ct g16 g11 g12 g15 g14 cs9 cs10 g17)
    (ft c z kc v1 v2 g13 g14 bd m1 m2)
    (d9t g16 ts t z g14 cs9 g13 kc v1 v2 l1 l2 g11 c g10 n1 n2 u1 u2 ps)
    (itm m1' m2' g12 ts' t' (pc10t g14 cs10 g17 n1' n2' c))
    (d11t l1'' l2'' g15 (S c) m1 m2).
Proof.
  intros c g16 ts t z g14 cs9 g13 kc v1 v2 l1 l2 g11 g10 n1 n2 u1 u2 ps m1' m2' g12 ts' t' cs10 g17 n1' n2' l1'' l2'' g15 m1 m2 bd
    Lk L1 L2 L10 L11 L12 L13 L14 L15 L17 BK U10 K10 G LG HC w HF.
  subst c.
  (* the checks *)
  pose proof (gtest_all _ _ _ HC) as FC.
  inversion FC as [|? ? C16 FC1]; subst. inversion FC1 as [|? ? C11 FC2]; subst. inversion FC2 as [|? ? C12 FC3]; subst.
  inversion FC3 as [|? ? C15 FC4]; subst. inversion FC4 as [|? ? Cg FC5]; subst. inversion FC5 as [|? ? C10 _]; subst.
  clear FC FC1 FC2 FC3 FC4 FC5.
  (* one request *)
  pose proof Cg as Cg'. unfold gcond in Cg'. rewrite geval_if in Cg'.
  destruct (geval G [] (XPrim (PBin OEq) [XPrim PLen [XGlob g14]; XConst (GI 1)])) as [[| [] | | | | | | | | |]|] eqn:E14;
    try discriminate.
  clear Cg'.
  (* one tick row, holding request 0's id; request 0 passes [lines]' guards *)
  unfold gcond10 in C10. rewrite geval_if in C10.
  destruct (geval G [] (XPrim (PBin OEq) [XPrim PLen [XGlob g17]; XConst (GI 1)])) as [[| [] | | | | | | | | |]|] eqn:E17;
    try discriminate.
  rewrite geval_with in C10. change (gevals G [] [XConst (GI 0); XNil; XNil]) with (Some [GI 0; GL []; GL []]) in C10.
  cbv beta iota in C10.
  rewrite GirFuseGroup.geval_let in C10. destruct (geval G [GI 0; GL []; GL []] (a1t g14)) as [row|] eqn:Erow; [| discriminate].
  rewrite GirFuseGroup.geval_let in C10. destruct (geval G [row; GI 0; GL []; GL []] a2t) as [rid|] eqn:Erid; [| discriminate].
  rewrite geval_if in C10.
  destruct (geval G [rid; row; GI 0; GL []; GL []] (gtest cs10)) as [[| [] | | | | | | | | |]|] eqn:Eg10; try discriminate.
  destruct (len_one _ _ _ E17) as [tg17 [r17 [N17 T17]]].
  rewrite geval_prim in C10. cbn [gevals] in C10. rewrite geval_proj, geval_prim in C10. cbn [gevals geval nth_error] in C10.
  rewrite N17 in C10.
  assert (EG17 : prim_sem PGet [tg17; GI 0] = Some r17)
    by (destruct tg17; cbn [tab_rows] in T17; try discriminate; injection T17 as ->; reflexivity).
  rewrite EG17 in C10. destruct r17 as [| | | | l17 | | | | | | ]; try discriminate.
  destruct l17 as [|rid' [|? ?]]; cbn [length Nat.eqb nth_error] in C10; try discriminate.
  (* the fused response: its sums [X] *)
  set (G2 := G ++ [GA []; GA []]) in HF.
  assert (A2 : forall j, j < length G -> nth_error G2 j = nth_error G j) by (intros j Hj; unfold G2; apply nth_error_app1, Hj).
  unfold ft in HF. rewrite geval_glet in HF.
  destruct (geval G2 [] (XPrim PArr [XPrim (PGroupFoldT cadd (VInt z) 3 kc v1 v2) [XGlob g13]])) as [XS|] eqn:EXS; [| discriminate].
  rewrite geval_prim in EXS. cbn [gevals] in EXS. rewrite geval_prim in EXS. cbn [gevals geval] in EXS. rewrite (A2 g13 L13) in EXS.
  destruct (nth_error G g13) as [tg13|] eqn:N13; [| discriminate].
  destruct (prim_sem (PGroupFoldT cadd (VInt z) 3 kc v1 v2) [tg13]) as [[| | | | | | | X | | |]|] eqn:EP; try discriminate.
  cbn [prim_sem] in EXS. injection EXS as <-.
  assert (EPX : geval G [] (XPrim (PGroupFoldT cadd (VInt z) 3 kc v1 v2) [XGlob g13]) = Some (GL X))
    by (rewrite geval_prim; cbn [gevals geval]; rewrite N13; exact EP).
  set (G3 := G2 ++ [GA X]) in HF.
  assert (A3 : forall j, j < length G -> nth_error G3 j = nth_error G j)
    by (intros j Hj; unfold G3, G2; rewrite <- app_assoc; apply nth_error_app1, Hj).
  assert (E3 : nth_error G3 (S (S (length G))) = Some (GA X))
    by (unfold G3, G2; rewrite <- app_assoc; rewrite nth_error_app2 by lia; replace (S (S (length G)) - length G) with 2 by lia; reflexivity).
  (* the keys checked *)
  rewrite geval_if in HF.
  destruct (geval G3 [] (kchk (S (S (length G))))) as [kv|] eqn:EK; [| discriminate].
  destruct (kchk_ok G3 [] _ X kv E3 EK) as [Hr KX].
  destruct kv as [| [] | | | | | | | | |]; try discriminate; try (rewrite geval_bail in HF; discriminate).
  rewrite geval_with in HF. change (gevals G3 [] [XConst (GI 0); XNil; XNil]) with (Some [GI 0; GL []; GL []]) in HF.
  cbv beta iota in HF.
  rewrite (let_some _ _ _ _ row) in HF by (apply (get0 G [GL []] g14 row Erow G3 (GL [])); intros j Hj; apply A3; lia).
  rewrite (let_some _ _ _ _ rid) in HF by (unfold a2t in *; rewrite geval_proj, geval_var in Erid |- *; exact Erid).
  rewrite GirFuseGroup.geval_let in HF.
  destruct (geval G3 [rid; row; GI 0; GL []; GL []] bd) as [bw|] eqn:EB; [| discriminate].
  (* the loop: the lines *)
  set (G1 := G ++ [GA X]).
  destruct (BK G X _ bw eq_refl Hr (keys_lt X KX) EB) as [Ls [LL [FB RF]]].
  destruct (foldp_gs _ _ _ FB) as [body ->].
  (* sorted, shaped *)
  assert (SS : ssorted (map key2 X)).
  { apply ssorted_nth. intros i j Hij. rewrite length_map in Hij.
    change (nth i (map key2 X) GU) with (nth i (map key2 X) (key2 GU)).
    change (nth j (map key2 X) GU) with (nth j (map key2 X) (key2 GU)). rewrite !map_nth.
    exact (keys_lt X KX i j Hij). }
  assert (F2 : Forall2 lshape (map key2 X) Ls).
  { apply forall2_nth; [rewrite length_map, LL; reflexivity |]. intros j Hj. rewrite length_map in Hj.
    destruct (RF j Hj) as [k [s [Ex [Sh _]]]].
    change (nth j (map key2 X) GU) with (nth j (map key2 X) (key2 GU)). rewrite map_nth.
    rewrite (nth_error_nth X j GU Ex). exact Sh. }
  destruct (lines_sorted_go _ _ F2 SS) as [SK [SR [LR _]]].
  (* the line view *)
  pose proof (d9_ok G g16 ts t z g14 cs9 g13 kc v1 v2 l1 l2 g11 g10 n1 n2 u1 u2 ps X Ls Lk L1 L2 L11 C16 C11 Cg EPX Hr LL
                (fun j Hj => RF j Hj) SR) as D9.
  set (Lr := concat Ls) in *. clearbody Lr.
  destruct (lrow_props Lr LR) as [Sh [DK SL]].
  destruct (vals_sorted Lr Sh SK DK) as [SV DV].
  (* the response row's test *)
  unfold fresp in HF. rewrite geval_if in HF. rewrite geval_prim in HF. cbn [gevals] in HF.
  rewrite strlen_eval, geval_const in HF.
  destruct (in_range (Z.of_nat (String.length body))) eqn:RB; [| discriminate].
  cbv beta iota in HF. rewrite eqint_sem in HF.
  assert (RL : in_range (Z.of_nat (length Lr)) = true).
  { apply (in_range_le _ (Z.of_nat (String.length body))); [| exact RB].
    pose proof (foldp_len Lr EmptyString body FB SL) as H. cbn [String.length] in H. lia. }
  (* the lines view *)
  set (Gl := G ++ [GA Lr]).
  assert (Al : forall j, j < length G -> nth_error Gl j = nth_error G j) by (intros j Hj; unfold Gl; apply nth_error_app1, Hj).
  set (w0 := (row, rid, Lr, GS (String.append body EmptyString))).
  assert (Drid : dok rid) by (exact (eq_dec_l _ _ _ C10)).
  assert (D10 : geval Gl [] (itm m1' m2' g12 ts' t' (pc10t g14 cs10 g17 n1' n2' (length G))) = Some (GA (map grow (filter nz [w0])))).
  { unfold pc10t. apply (items_ok Gl [] m1' m2' g12 ts' t' (XConst (GI 0)) (XPrim PLen [XGlob g14]) (a1t g14) a2t _
                          EmptyString EmptyString 0 1 [w0]).
    - fold (chk9 g12). unfold Gl. rewrite chk_pre by exact L12. exact C12.
    - reflexivity.
    - apply (len1 G [] g14 E14). apply Al. exact L14.
    - reflexivity.
    - intros i Hi. cbn [length] in Hi. assert (i = 0) by lia. subst i.
      change (1 - Z.of_nat (length [w0]) + Z.of_nat 0)%Z with 0%Z. change (nth 0 [w0] wd) with w0. unfold w0. cbn [rfact].
      split; [| split; [| split; [| split; [| split; [| split]]]]].
      + intros a. apply (get0 G [GL []] g14 row Erow Gl a). intros j Hj. apply Al. lia.
      + intros a. unfold a2t in *. rewrite geval_proj, geval_var in Erid |- *. exact Erid.
      + intros l. rewrite gtree3_ok.
        * rewrite geval_with. cbn [gevals geval nth_error].
          apply (tk_ok Gl g17 n1' n2' (length G) tg17 rid' rid Lr l); [| exact T17 | exact C10 | | exact RL | exact LR].
          -- rewrite (Al g17 L17). exact N17.
          -- unfold Gl. apply glob_last.
        * change [rid; row; GI 0; GL l; GL []] with ([rid; row; GI 0] ++ GL l :: [GL []]).
          rewrite (geval_upd Gl (gtest cs10) [rid; row; GI 0] [GL []] (GL l) (GL []) (gtest_uses cs10 3 U10)).
          cbn [app]. unfold Gl. rewrite (geval_pre (gtest cs10) G [GA Lr]) by exact K10. exact Eg10.
      + exists body. split; [exact FB | reflexivity].
      + exact SV.
      + exact DV.
      + exact RL.
    - unfold w0. cbn [filter nz map wrid]. destruct Lr; reflexivity.
    - unfold w0. cbn [filter nz]. destruct Lr; [constructor | constructor; [exact Drid | constructor]]. }
  (* the response *)
  assert (D11 : geval (Gl ++ [GA (map grow (filter nz [w0]))]) [] (d11t l1'' l2'' g15 (length Gl) m1 m2) =
                Some (GA (match map grow (filter nz [w0]) with GT [rid0; _] :: _ => [GT [rid0; m1; m2; GS body]] | _ => [] end))).
  { apply d11_ok.
    - unfold Gl. rewrite length_app. lia.
    - unfold Gl. rewrite chk_pre by exact L15. exact C15.
    - unfold w0. cbn [filter nz map grow]. destruct Lr as [|r0 Lr'] eqn:ELr.
      + left. split; [reflexivity |]. cbn [foldp] in FB. injection FB as <-. reflexivity.
      + right. exists rid, (r0 :: Lr'). split; [reflexivity |]. split; [exact FB | exact RL]. }
  exists (GA Lr), (GA (map grow (filter nz [w0]))). split; [exact D9 | split; [exact D10 |]].
  unfold Gl in D11. rewrite <- app_assoc in D11. cbn [app] in D11.
  replace (S (length G)) with (length (G ++ [GA Lr])) by (rewrite length_app; cbn; lia).
  rewrite D11. clear D11 D10.
  (* the fused response's value *)
  unfold w0. cbn [filter nz map grow].
  destruct Lr as [|r0 Lr'] eqn:ELr.
  - cbn [foldp] in FB. injection FB as <-. cbn in HF. injection HF as <-. reflexivity.
  - pose proof (foldp_len (r0 :: Lr') EmptyString body FB SL) as HL. cbn [String.length length] in HL.
    destruct (Z.eqb_spec (Z.of_nat (String.length body)) 0) as [E0|E0]; [lia |].
    rewrite geval_prim in HF. cbn [gevals geval nth_error] in HF. cbn [prim_sem] in HF. injection HF as <-. reflexivity.
Qed.

Print Assumptions lsem_ok.

(** ** Where (the parameters untrusted, the templates checked) *)

Definition d9par (d : ge) : option (nat * list ty * ty * Z * ge * ge) :=
  match d with
  | XIf (XPrim (PBin OEq) [XPrim PLen [XGlob g16]; XConst (GI 0)])
        (XGLet (XPrim PArr [XPrim (PGroupFold ts t (CBin OAdd (CVar 1) (CSnd (CVar 0))) (VInt z)) [XWith [XNil] pc]]) lb) XBail =>
      Some (g16, ts, t, z, pc, lb)
  | _ => None
  end.

Lemma d9par_ok : forall d g16 ts t z pc lb, d9par d = Some (g16, ts, t, z, pc, lb) ->
  d = XIf (chk9 g16) (XGLet (XPrim PArr [XPrim (PGroupFold ts t cadd (VInt z)) [XWith [XNil] pc]]) lb) XBail.
Proof.
  intros d. unfold d9par, chk9, cadd.
  repeat (match goal with |- context [match ?x with _ => _ end] => is_var x; destruct x end);
    intros; try discriminate; congruence.
Qed.

Definition lpar2 (b : ge) : option (list ty * list ty * nat * nat * nat * nat * bool * bool * list rpiece) :=
  match b with
  | XPrim PArr [XPrim (PMergeRows l1) [XPrim PToList [XGlob g11]; XPrim (PSortRows l2) [XWith _ (XRange _ _ _
      (XLet _ (XLet _ (XLet _ (XWith _ (XRange (XLet _ (XPrim (PBsearch n1 u1) [XGlob g10; _])) (XLet _ (XPrim (PBsearch n2 u2) _)) _
        (XLet _ (XIf _ (XLet _ (XWith _ (XCons (XTup [_; XPrim (PAppend ps) _]) _))) _))))))))]]] =>
      Some (l1, l2, g11, g10, n1, n2, u1, u2, ps)
  | _ => None
  end.

Fixpoint gcs3 (e : ge) : option (list ge * ge) :=
  match e with
  | XIf c x (XVar 3) => match gcs3 x with Some (cs, y) => Some (c :: cs, y) | None => None end
  | XWith [XVar 3; XVar 0] _ => Some ([], e)
  | _ => None
  end.

Definition d10p (pc : ge) : option (nat * list ge * nat * nat * nat * nat) :=
  match pc with
  | XRange _ (XPrim PLen [XGlob g14]) _ (XLet _ (XLet _ body)) =>
      match gcs3 body with
      | Some (cs, XWith _ (XRange (XLet _ (XPrim (PBsearch n1 _) [XGlob g17; _])) (XLet _ (XPrim (PBsearch n2 _) _)) _
            (XLet _ (XIf _ (XWith _ (XRange _ (XPrim PLen [XGlob g19]) _ _)) _)))) =>
          Some (g14, cs, g17, n1, n2, g19)
      | _ => None
      end
  | _ => None
  end.

Definition d10par (d : ge) : option (list ty * list ty * nat * list ty * ty * ge * nat * list ge * nat * nat * nat * nat) :=
  match ip2 d with
  | Some (m1, m2, g12, ts, t, pc, gb, mb) =>
      if peq gb gbody && peq mb (mbody 1) then
        match d10p pc with
        | Some (g14, cs, g17, n1, n2, g19) => Some (m1, m2, g12, ts, t, pc, g14, cs, g17, n1, n2, g19)
        | None => None
        end
      else None
  | None => None
  end.

Lemma d10par_ok : forall d m1 m2 g12 ts t pc g14 cs g17 n1 n2 g19,
  d10par d = Some (m1, m2, g12, ts, t, pc, g14, cs, g17, n1, n2, g19) -> d = itm m1 m2 g12 ts t pc.
Proof.
  intros d m1 m2 g12 ts t pc g14 cs g17 n1 n2 g19 H. unfold d10par in H.
  destruct (ip2 d) as [[[[[[[[a1 a2] a3] a4] a5] a6] gb] mb]|] eqn:E; [| discriminate].
  destruct (peq gb gbody && peq mb (mbody 1)) eqn:P; [| discriminate].
  apply andb_true_iff in P as [P1 P2]. apply peq_ok in P1, P2. subst gb mb.
  destruct (d10p a6) as [[[[[[b1 b2] b3] b4] b5] b6]|]; [| discriminate].
  injection H as <- <- <- <- <- <- _ _ _ _ _ _.
  exact (ip2_ok _ _ _ _ _ _ _ _ _ E).
Qed.

Definition d11par (d : ge) : option (list ty * list ty * nat * gv * gv) :=
  match d with
  | XPrim PArr [XPrim (PMergeRows l1) [XPrim PToList [XGlob g15]; XPrim (PSortRows l2) [XWith _ (XRange _ _ _
      (XLet _ (XLet _ (XLet _ (XWith _ (XCons (XTup [_; XConst m1; XConst m2; _]) _))))))]]] => Some (l1, l2, g15, m1, m2)
  | _ => None
  end.

Definition lsel (al : bool) (c g10 n1 n2 : nat) (u1 u2 : bool) (ps : list rpiece) : ge :=
  if al && negb u1 && u2 then bodyx (S (S c)) g10 n1 n2 false true ps else aloop (S (S c)) g10 n1 n2 u1 u2 ps.

Lemma lsel_bok : forall al c g10 n1 n2 u1 u2 ps, g10 < c -> nelit ps = true ->
  bok c g10 n1 n2 u1 u2 ps (lsel al c g10 n1 n2 u1 u2 ps).
Proof.
  intros al c g10 n1 n2 u1 u2 ps L N. unfold lsel.
  destruct (al && negb u1 && u2) eqn:A; [| exact (aloop_bok c g10 n1 n2 u1 u2 ps L N)].
  apply andb_true_iff in A as [A U2]. apply andb_true_iff in A as [_ U1]. apply negb_true_iff in U1. subst u1 u2.
  exact (bodyx_bok c g10 n1 n2 ps L N).
Qed.

Definition lrw (al : bool) (c : nat) (d9 d10 d11 : ge) : option (ge * ge) :=
  match d9par d9, d10par d10, d11par d11 with
  | Some (g16, ts, t, z, pc, lb), Some (m1', m2', g12, ts', t', pc10, g14', cs10, g17, n1', n2', g19),
    Some (l1'', l2'', g15, m1, m2) =>
      match tpar pc, lpar2 lb with
      | Some (g14, g13, kc, v1, v2, cs9), Some (l1, l2, g11, g10, n1, n2, u1, u2, ps) =>
          if tchoose kc v1 v2 && Nat.ltb kc 3 && Nat.ltb v1 3 && Nat.ltb v2 3 && Nat.eqb g14' g14 && Nat.eqb g19 c &&
             teq2 pc (outp g14 cs9 (innp g13 kc v1 v2)) &&
             teq3 lb (linet l1 l2 g11 c (innert g10 n1 n2 u1 u2 ps caseF)) &&
             teq3 pc10 (pc10t g14 cs10 g17 n1' n2' c) &&
             teq3 d11 (d11t l1'' l2'' g15 (S c) m1 m2) &&
             Nat.ltb g10 c && Nat.ltb g11 c && Nat.ltb g12 c && Nat.ltb g13 c && Nat.ltb g14 c && Nat.ltb g15 c &&
             Nat.ltb g17 c && nelit ps && forallb (fun e => negb (uses 3 e)) cs10 &&
             GirFuseView.gok (fun j => Nat.ltb j c) (gtest cs10)
          then Some (ct g16 g11 g12 g15 g14 cs9 cs10 g17, ft c z kc v1 v2 g13 g14 (lsel al c g10 n1 n2 u1 u2 ps) m1 m2)
          else None
      | _, _ => None
      end
  | _, _, _ => None
  end.

Theorem lrw_ok : forall al c d9 d10 d11 C F, lrw al c d9 d10 d11 = Some (C, F) -> bsem c C F d9 d10 d11.
Proof.
  intros al c d9 d10 d11 C F H. unfold lrw in H.
  destruct (d9par d9) as [[[[[[g16 ts] t] z] pc] lb]|] eqn:P9; [| discriminate].
  destruct (d10par d10) as [[[[[[[[[[[[m1' m2'] g12] ts'] t'] pc10] g14'] cs10] g17] n1'] n2'] g19]|] eqn:P10; [| discriminate].
  destruct (d11par d11) as [[[[[l1'' l2''] g15] m1] m2]|] eqn:P11; [| discriminate].
  destruct (tpar pc) as [[[[[[g14 g13] kc] v1] v2] cs9]|]; [| discriminate].
  destruct (lpar2 lb) as [[[[[[[[[l1 l2] g11] g10] n1] n2] u1] u2] ps]|]; [| discriminate].
  match type of H with (if ?b then _ else _) = _ => destruct b eqn:B; [| discriminate] end.
  injection H as <- <-. repeat rewrite andb_true_iff in B.
  destruct B as [[[[[[[[[[[[[[[[[[[_ Lk] L1] L2] E14] E19] T9] TL] T10] T11] L10] L11] L12] L13] L14] L15] L17] N] U10] K10].
  apply Nat.ltb_lt in Lk, L1, L2, L10, L11, L12, L13, L14, L15, L17. apply Nat.eqb_eq in E14, E19. subst g14' g19.
  apply teq2_ok in T9. apply teq3_ok in TL, T10, T11. subst pc lb d11.
  apply d9par_ok in P9. apply d10par_ok in P10. subst d9 d10 pc10.
  exact (lsem_ok c g16 ts t z g14 cs9 g13 kc v1 v2 l1 l2 g11 g10 n1 n2 u1 u2 ps m1' m2' g12 ts' t' cs10 g17 n1' n2' l1'' l2''
           g15 m1 m2 _ Lk L1 L2 L10 L11 L12 L13 L14 L15 L17 (lsel_bok al c g10 n1 n2 u1 u2 ps L10 N) U10 K10).
Qed.

Print Assumptions lrw_ok.

(** ** The pass *)

Fixpoint lscan (al : bool) (c : nat) (pre ds : list ge) (m : ge) : option (list ge) :=
  match ds with
  | d9 :: ((d10 :: d11 :: post) as r) =>
      match lrw al c d9 d10 d11 with
      | Some (C, F) => if bcond c C post m then Some (rev pre ++ blk C F d9 d10 d11 ++ post) else lscan al (S c) (d9 :: pre) r m
      | None => lscan al (S c) (d9 :: pre) r m
      end
  | _ => None
  end.

Lemma lscan_ok : forall al ds c pre m ds' inputs v, c = length inputs + length pre -> lscan al c pre ds m = Some ds' ->
  run_prog (mk_gprog ds' m) inputs = Some v -> run_prog (mk_gprog (rev pre ++ ds) m) inputs = Some v.
Proof.
  intros al. induction ds as [|d9 r IH]; intros c pre m ds' inputs v Lc H Hr; cbn [lscan] in H; [discriminate |].
  destruct r as [|d10 [|d11 post]]; try discriminate.
  assert (Rec : lscan al (S c) (d9 :: pre) (d10 :: d11 :: post) m = Some ds' ->
                run_prog (mk_gprog (rev pre ++ d9 :: d10 :: d11 :: post) m) inputs = Some v).
  { intros H'. replace (rev pre ++ d9 :: d10 :: d11 :: post) with (rev (d9 :: pre) ++ d10 :: d11 :: post)
      by (cbn [rev]; rewrite <- app_assoc; reflexivity).
    apply (IH (S c) (d9 :: pre) m ds' inputs v); [cbn [length]; lia | exact H' | exact Hr]. }
  destruct (lrw al c d9 d10 d11) as [[C F]|] eqn:L; [| exact (Rec H)].
  destruct (bcond c C post m) eqn:B; [| exact (Rec H)].
  injection H as <-. subst c.
  rewrite <- (length_rev pre) in B, L.
  apply (blk_ok (rev pre) post m C F d9 d10 d11 inputs v B (lrw_ok _ _ _ _ _ _ _ L) Hr).
Qed.

Definition lines_prog (al : bool) (ni : nat) (p : gprog) : gprog :=
  match lscan al ni [] (gp_defs p) (gp_main p) with Some ds' => mk_gprog ds' (gp_main p) | None => p end.

Theorem lines_prog_ok : forall al p inputs v, run_prog (lines_prog al (length inputs) p) inputs = Some v -> run_prog p inputs = Some v.
Proof.
  intros al [ds m] inputs v H. unfold lines_prog in H. cbn [gp_defs gp_main] in H.
  destruct (lscan al (length inputs) [] ds m) as [ds'|] eqn:E; [| exact H].
  exact (lscan_ok al ds (length inputs) [] m ds' inputs v ltac:(cbn; lia) E H).
Qed.

(** The whole pass for a step program of [ni] inputs: [fuse_tab]'s stages
    with this step before the group points ([lines]' group code is still
    [GirFuseRespProg.itm]-shaped there). Where it does not apply, it is
    [fuse_tab]. *)
Definition fuse_lines (al : bool) (ni : nat) (p : gprog) : gprog :=
  tab_prog (gz_prog (lines_prog al ni (fold_prog ni (resp_prog ni (view_prog ni (fuse_prog p)))))).

Theorem fuse_lines_ok : forall al p inputs v, run_prog (fuse_lines al (length inputs) p) inputs = Some v -> run_prog p inputs = Some v.
Proof.
  intros al p inputs v H.
  apply fuse_prog_ok, view_prog_ok, resp_prog_ok, fold_prog_ok, (lines_prog_ok al), gz_prog_ok, tab_prog_ok, H.
Qed.

Corollary fuse_lines_step_ok : forall al p ins tabs r,
  GirGen.ir_step_ref (fuse_lines al (length ins + length tabs) p) ins tabs = Some r -> GirGen.ir_step_ref p ins tabs = Some r.
Proof.
  intros al p ins tabs r H. unfold GirGen.ir_step_ref in *.
  assert (L : length ins + length tabs = length (map raw_rows ins ++ tabs)) by (rewrite length_app, length_map; reflexivity).
  rewrite L in H. destruct (run_prog (fuse_lines al _ p) _) as [v|] eqn:E; [| discriminate].
  rewrite (fuse_lines_ok _ _ _ _ E). exact H.
Qed.

Print Assumptions fuse_lines_ok.
Print Assumptions fuse_lines_step_ok.
