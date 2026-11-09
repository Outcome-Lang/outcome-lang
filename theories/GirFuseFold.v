(** * Fusion, rewrite 7: a fold per group ([PGroupFold])

    After [GirFuseView.view_prog], report's [line] is [XGLet dp B]: [dp] is
    [spent]'s code (the pairs [(c, (o, a))] of the orders, sorted
    ([PSortPairs]), grouped by GirGen's group code into rows [(c, xs)]),
    [B] is [line]'s, which reads each row's [xs] only to sum it ([foldr(xs;
    0; v1 + proj1(v0))]) for the customer's line.

    The rewrite here ([frw], at the definition level: [fdefs], [fold_prog],
    [fuse_fold]) replaces [XGLet dp B] by

      [XIf (PLen g16 = 0) (XGLet (PArr (PGroupFold ts t cadd z [pairs])) B') XBail]

    where [PGroupFold] (Gir.v) is by definition what the group code makes
    of the pairs, each row's values then folded by the step [cadd] (the
    same sum, over decoded values, from the right, as the original's
    [foldr]): rows [(c, GInl sum)], or [(c, GInr GU)] where a step fails;
    [B'] is [B] with the sum replaced by [case(v2; v0; bail)] (it bails
    where the original's sum failed, or where [pgf_step] is stricter).

    Correctness ([frw_ok], a refinement): [spent_ok] (the view's rows [R]
    from [dp]; [PGroupFold]'s rows are [map grefold R], by definition and
    [GirFuseGroup.gc_ok]/[mb_ok]), [line_ok] ([B'] over [map grefold R]
    returns what [B] returns over [R]: [inner_ok] per row, [cfold_add] for
    the sum). Templates ([linet], [innert]) checked by [teq2]; the Wasm
    instance of [PGroupFold] (hash grouping) is the bench library's
    ([WasmGroupFold], not proved). *)

From Stdlib Require Import ZArith String List Bool Lia.
From OC Require Import Types Order Expr Rules Plan Gir GirGen GirFuse GirFuseGroup GirFuseView GirFuseResp GirFuseRespProg.
From OC Require GirProof.
Import ListNotations.

(** ** The templates *)

(** The original's step ([t + x.1]) and its decoded form. *)
Definition fstep : ge := XPrim (PBin OAdd) [XVar 1; XProj 2 1 (XVar 0)].
Definition cadd : ctree := CBin OAdd (CVar 1) (CSnd (CVar 0)).

Definition foldF (z : Z) : ge := XFoldR (XVar 2) (XConst (GI z)) fstep.
Definition caseF : ge := XCase (XVar 2) (XVar 0) XBail.

Definition tailt (ps : list rpiece) (F : ge) : ge :=
  XCons (XTup [XVar 3; XPrim (PAppend ps) [XConst (GS EmptyString); XVar 1; F]]) (XVar 0).

Definition bodyt (g10 : nat) (ps : list rpiece) (F : ge) : ge :=
  XLet (XPrim PGet [XGlob g10; XVar 0])
    (XIf (XPrim (PBin OEq) [XProj 2 0 (XVar 0); XVar 5])
      (XLet (XProj 2 1 (XVar 0)) (XWith [XVar 3; XVar 0; XVar 5; XVar 6] (tailt ps F)))
      (XVar 2)).

Definition bnd (g10 n : nat) (u : bool) : ge := XLet (XVar 2) (XPrim (PBsearch n u) [XGlob g10; XVar 0]).

(** Per view row (locals: the accumulator, the row's values, its key): the
    customers with that key, each a line. *)
Definition innert (g10 n1 n2 : nat) (u1 u2 : bool) (ps : list rpiece) (F : ge) : ge :=
  XRange (bnd g10 n1 u1) (bnd g10 n2 u2) (XVar 0) (bodyt g10 ps F).

Definition linet (m1 m2 : list ty) (g11 c : nat) (inner : ge) : ge :=
  XPrim PArr [XPrim (PMergeRows m1) [XPrim PToList [XGlob g11]; XPrim (PSortRows m2) [r1g c inner]]].

(** ** Equality on the templates' expressions *)

Definition tyl_eqb (a b : list ty) : bool := if list_eq_dec ty_eq_dec a b then true else false.

Definition rp_eq_dec : forall a b : rpiece, {a = b} + {a <> b}.
Proof. decide equality; first [apply string_dec | apply Nat.eq_dec]. Defined.

Definition rpl_eqb (a b : list rpiece) : bool := if list_eq_dec rp_eq_dec a b then true else false.

Definition primeq2 (p q : prim) : bool :=
  match p, q with
  | PBin OAdd, PBin OAdd | PBin OEq, PBin OEq => true
  | PLen, PLen | PGet, PGet | PArr, PArr | PToList, PToList => true
  | PBsearch n u, PBsearch n' u' => Nat.eqb n n' && Bool.eqb u u'
  | PMergeRows a, PMergeRows b | PSortRows a, PSortRows b => tyl_eqb a b
  | PAppend a, PAppend b => rpl_eqb a b
  | _, _ => false
  end.

Fixpoint teq2 (a b : ge) {struct a} : bool :=
  match a, b with
  | XVar i, XVar j | XGlob i, XGlob j => Nat.eqb i j
  | XConst x, XConst y => gveq x y
  | XNil, XNil | XBail, XBail => true
  | XLet x y, XLet x' y' | XCons x y, XCons x' y' => teq2 x x' && teq2 y y'
  | XWith es x, XWith fs y => lbeq teq2 es fs && teq2 x y
  | XTup es, XTup fs => lbeq teq2 es fs
  | XProj n i x, XProj m j y => Nat.eqb n m && Nat.eqb i j && teq2 x y
  | XIf c x y, XIf c' x' y' | XCase c x y, XCase c' x' y' | XFoldR c x y, XFoldR c' x' y' =>
      teq2 c c' && teq2 x x' && teq2 y y'
  | XRange a b c d, XRange a' b' c' d' => teq2 a a' && teq2 b b' && teq2 c c' && teq2 d d'
  | XPrim p es, XPrim q fs => primeq2 p q && lbeq teq2 es fs
  | _, _ => false
  end.

Lemma primeq2_ok : forall p q, primeq2 p q = true -> p = q.
Proof.
  intros p q H. unfold primeq2 in H.
  repeat (match goal with H : context [match ?x with _ => _ end] |- _ => is_var x; destruct x end); try discriminate;
  repeat match goal with
  | H : (_ && _) = true |- _ => apply andb_true_iff in H as [? ?]
  | H : Nat.eqb _ _ = true |- _ => apply Nat.eqb_eq in H
  | H : Bool.eqb _ _ = true |- _ => apply Bool.eqb_prop in H
  | H : tyl_eqb ?a ?b = true |- _ => unfold tyl_eqb in H; destruct (list_eq_dec ty_eq_dec a b); [| discriminate]
  | H : rpl_eqb ?a ?b = true |- _ => unfold rpl_eqb in H; destruct (list_eq_dec rp_eq_dec a b); [| discriminate]
  end; subst; reflexivity.
Qed.

Lemma lbeq2_ok : forall es, Forall (fun a => forall b, teq2 a b = true -> a = b) es ->
  forall fs, lbeq teq2 es fs = true -> es = fs.
Proof.
  induction 1 as [|e es He F IH]; intros [|g fs] H; cbn [lbeq] in H; try discriminate; [reflexivity |].
  apply andb_true_iff in H as [H1 H2]. rewrite (He g H1), (IH fs H2). reflexivity.
Qed.

Lemma teq2_ok : forall a b, teq2 a b = true -> a = b.
Proof.
  induction a as [ i | i | c | a1 b1 IHa IHb | es b1 IHes IHb | c a1 b1 IHc IHa IHb | es IHes | n i a1 IHa | a1 IHa | a1 IHa
                 | a1 l r IHa IHl IHr | | h t IHh IHt | l i b1 IHl IHi IHb | lo hi i b1 IHlo IHhi IHi IHb
                 | n s c b1 IHn IHs IHc IHb | a1 b1 IHa IHb | l n c IHl IHn IHc | p es IHes | ] using fge_ind;
    intros [] H; cbn [teq2] in H; try discriminate;
    repeat rewrite andb_true_iff in H;
    repeat match goal with
    | H : _ /\ _ |- _ => destruct H
    | H : Nat.eqb _ _ = true |- _ => apply Nat.eqb_eq in H; subst
    | H : gveq _ _ = true |- _ => apply gveq_ok in H; subst
    | H : primeq2 _ _ = true |- _ => apply primeq2_ok in H; subst
    | IH : forall b, teq2 ?x b = true -> ?x = b, H : teq2 ?x ?y = true |- _ => apply IH in H; subst
    | IH : Forall _ ?es, H : lbeq teq2 ?es ?fs = true |- _ => apply (lbeq2_ok es IH) in H; subst
    end; reflexivity.
Qed.

(** ** The sum *)

Lemma dec_pair_inv : forall v p q, dec v = Some (VPair p q) -> exists x y, v = GT [x; y] /\ dec x = Some p /\ dec y = Some q.
Proof.
  intros v p q H. destruct v as [| | | | l | a | a | l | l | w | n l]; cbn [dec] in H; try discriminate.
  - destruct l as [|x [|y [|w l]]]; try discriminate.
    destruct (dec x) as [a|] eqn:Dx; [| discriminate]. destruct (dec y) as [b|] eqn:Dy; [| discriminate].
    injection H as <- <-. exists x, y. auto.
  - destruct (dec a); discriminate.
  - destruct (dec a); discriminate.
  - destruct l as [|h t]; [cbn in H; discriminate |]. cbn in H. destruct (dec h); [| discriminate].
    match type of H with context [match ?x with _ => _ end] => destruct x end; discriminate.
Qed.

Lemma pgf_step_add : forall G rho b v a, pgf_step cadd b v = Some a -> geval G (v :: b :: rho) fstep = Some a.
Proof.
  intros G rho b v a H. unfold pgf_step, decs in H. cbn [map all_some] in H.
  destruct (dec v) as [dv|] eqn:Dv; [| discriminate]. destruct (dec b) as [db|] eqn:Db; [| discriminate].
  cbn [teval nth_error] in H. destruct dv as [| | | | p q | | | |]; try discriminate.
  destruct (dec_pair_inv v p q Dv) as [x [y [-> [Dx Dy]]]].
  unfold fstep. rewrite geval_prim. cbn [gevals geval nth_error length Nat.eqb].
  cbn [prim_sem]. rewrite Db, Dy. exact H.
Qed.

Lemma cfold_add : forall G rho z vs a, cfold cadd (VInt z) vs = Some a -> foldr_go G rho fstep (GI z) vs = Some a.
Proof.
  intros G rho z vs. induction vs as [|v vs IH]; intros a H; cbn [cfold] in H.
  - cbn [enc] in H. destruct (in_range z); [injection H as <-; reflexivity | discriminate].
  - destruct (cfold cadd (VInt z) vs) as [b|] eqn:E; [| discriminate].
    cbn [foldr_go]. fold (foldr_go G rho fstep (GI z) vs). rewrite (IH b eq_refl). exact (pgf_step_add G rho b v a H).
Qed.

Definition fres (z : Z) (vs : list gv) : gv :=
  match cfold cadd (VInt z) vs with Some a => GInl a | None => GInr GU end.

(** The case on the group's sum refines the original's fold. *)
Lemma case_fold : forall G1 G2 z vs a name k w,
  geval G2 [a; name; fres z vs; k] caseF = Some w -> geval G1 [a; name; GL vs; k] (foldF z) = Some w.
Proof.
  intros G1 G2 z vs a name k w H. unfold caseF, fres in H. rewrite geval_case, geval_var in H. cbn [nth_error] in H.
  destruct (cfold cadd (VInt z) vs) as [s|] eqn:E; cbv beta iota in H; [| rewrite geval_bail in H; discriminate].
  rewrite geval_var in H. cbn [nth_error] in H. injection H as <-.
  unfold foldF. rewrite geval_foldr, geval_var, geval_const. cbn [nth_error]. exact (cfold_add _ _ _ _ _ E).
Qed.

(** ** The reader over the new rows *)

Lemma tail_ok : forall G1 G2 ps F1 F2 a name X Y k,
  (forall w, geval G2 [a; name; Y; k] F2 = Some w -> geval G1 [a; name; X; k] F1 = Some w) ->
  forall v, geval G2 [a; name; Y; k] (tailt ps F2) = Some v -> geval G1 [a; name; X; k] (tailt ps F1) = Some v.
Proof.
  intros G1 G2 ps F1 F2 a name X Y k HF v H. unfold tailt in *.
  rewrite geval_cons, geval_tup in H |- *. cbn [gevals] in H |- *. rewrite geval_prim in H |- *. cbn [gevals] in H |- *.
  rewrite !geval_var, !geval_const in H |- *. cbn [nth_error] in H |- *.
  destruct (geval G2 [a; name; Y; k] F2) as [w|] eqn:E2; [| discriminate].
  rewrite (HF w eq_refl). exact H.
Qed.

Lemma body_ok : forall G1 G2 g10 ps F1 F2 X Y k acc, nth_error G1 g10 = nth_error G2 g10 ->
  (forall a name w, geval G2 [a; name; Y; k] F2 = Some w -> geval G1 [a; name; X; k] F1 = Some w) ->
  forall i a v, geval G2 (GI i :: a :: [acc; Y; k]) (bodyt g10 ps F2) = Some v ->
    geval G1 (GI i :: a :: [acc; X; k]) (bodyt g10 ps F1) = Some v.
Proof.
  intros G1 G2 g10 ps F1 F2 X Y k acc EG HF i a v H. unfold bodyt in *.
  assert (EP : geval G1 (GI i :: a :: [acc; X; k]) (XPrim PGet [XGlob g10; XVar 0]) =
               geval G2 (GI i :: a :: [acc; Y; k]) (XPrim PGet [XGlob g10; XVar 0]))
    by (rewrite !geval_prim; cbn [gevals geval nth_error]; rewrite EG; reflexivity).
  rewrite GirFuseGroup.geval_let in H |- *. rewrite EP.
  destruct (geval G2 (GI i :: a :: [acc; Y; k]) (XPrim PGet [XGlob g10; XVar 0])) as [crow|]; [| discriminate].
  rewrite geval_if in H |- *.
  assert (EC : geval G1 [crow; GI i; a; acc; X; k] (XPrim (PBin OEq) [XProj 2 0 (XVar 0); XVar 5]) =
               geval G2 [crow; GI i; a; acc; Y; k] (XPrim (PBin OEq) [XProj 2 0 (XVar 0); XVar 5])) by reflexivity.
  rewrite EC. destruct (geval G2 [crow; GI i; a; acc; Y; k] (XPrim (PBin OEq) [XProj 2 0 (XVar 0); XVar 5]))
    as [[| [] | | | | | | | | |]|]; try discriminate; cbv beta iota in H |- *.
  - rewrite GirFuseGroup.geval_let in H |- *.
    assert (EN : geval G1 [crow; GI i; a; acc; X; k] (XProj 2 1 (XVar 0)) = geval G2 [crow; GI i; a; acc; Y; k] (XProj 2 1 (XVar 0)))
      by reflexivity.
    rewrite EN. destruct (geval G2 [crow; GI i; a; acc; Y; k] (XProj 2 1 (XVar 0))) as [name|]; [| discriminate].
    cbv beta iota in H |- *. rewrite geval_with in H |- *.
    change (gevals G1 [name; crow; GI i; a; acc; X; k] [XVar 3; XVar 0; XVar 5; XVar 6]) with (Some [a; name; X; k]).
    change (gevals G2 [name; crow; GI i; a; acc; Y; k] [XVar 3; XVar 0; XVar 5; XVar 6]) with (Some [a; name; Y; k]) in H.
    exact (tail_ok G1 G2 ps F1 F2 a name X Y k (HF a name) v H).
  - rewrite geval_var in H |- *. exact H.
Qed.

Theorem inner_ok : forall G1 G2 g10 n1 n2 u1 u2 ps F1 F2 X Y k acc, nth_error G1 g10 = nth_error G2 g10 ->
  (forall a name w, geval G2 [a; name; Y; k] F2 = Some w -> geval G1 [a; name; X; k] F1 = Some w) ->
  forall v, geval G2 [acc; Y; k] (innert g10 n1 n2 u1 u2 ps F2) = Some v ->
    geval G1 [acc; X; k] (innert g10 n1 n2 u1 u2 ps F1) = Some v.
Proof.
  intros G1 G2 g10 n1 n2 u1 u2 ps F1 F2 X Y k acc EG HF v H. unfold innert in *.
  assert (EB : forall n u, geval G1 [acc; X; k] (bnd g10 n u) = geval G2 [acc; Y; k] (bnd g10 n u))
    by (intros n u; unfold bnd; rewrite !GirFuseGroup.geval_let, !geval_var; cbn [nth_error];
        rewrite !geval_prim; cbn [gevals geval nth_error]; rewrite EG; reflexivity).
  rewrite geval_range in H |- *. rewrite !EB, geval_var. rewrite geval_var in H. cbn [nth_error] in H |- *.
  destruct (geval G2 [acc; Y; k] (bnd g10 n1 u1)) as [[| | nl | | | | | | | |]|]; try discriminate.
  destruct (geval G2 [acc; Y; k] (bnd g10 n2 u2)) as [[| | nh | | | | | | | |]|]; try discriminate.
  cbv beta iota in H |- *.
  revert v H. generalize (Z.to_nat (nh - nl)) as m. induction m as [|m IH]; intros v H; [exact H |].
  cbn [range_go] in H |- *.
  destruct (range_go G2 [acc; Y; k] (bodyt g10 ps F2) nh acc m) as [a|] eqn:E2; [| discriminate].
  rewrite (IH a eq_refl). cbv beta iota in H |- *. exact (body_ok G1 G2 g10 ps F1 F2 X Y k acc EG HF _ a v H).
Qed.

(** A row of the view: its key and values. *)
Definition rshape (r : gv) : Prop := exists k vs, r = GT [k; GL vs].

Lemma r1g_ok : forall G R z g10 n1 n2 u1 u2 ps rho v, g10 < length G -> Forall rshape R ->
  geval (G ++ [GA (map (grefold cadd (VInt z)) R)]) rho (r1g (length G) (innert g10 n1 n2 u1 u2 ps caseF)) = Some v ->
  geval (G ++ [GA R]) rho (r1g (length G) (innert g10 n1 n2 u1 u2 ps (foldF z))) = Some v.
Proof.
  intros G R z g10 n1 n2 u1 u2 ps rho v Lg FR H. unfold r1g in *. rewrite !geval_with in *. cbn [gevals] in *.
  rewrite !geval_nil in *. cbv beta iota in *.
  rewrite !geval_range, !geval_const, !geval_var, !geval_prim in *. cbn [gevals nth_error geval] in *. rewrite !glob_last in *.
  rewrite !len_sem, !length_map in *. destruct (in_range _); [| discriminate]. cbv beta iota in *.
  revert v H. match goal with |- context [Z.to_nat ?x] => generalize (Z.to_nat x) as m end.
  induction m as [|m IH]; intros v H; [exact H |]. cbn [range_go] in H |- *.
  match type of H with context [range_go ?Gx ?r ?b ?h ?vi m] => destruct (range_go Gx r b h vi m) as [acc|] eqn:E2 end;
    [| discriminate].
  rewrite (IH acc eq_refl). cbv beta iota in H |- *.
  rewrite (r1_body _ (length G) _ _ _ _ _ (glob_last _ _)) in H.
  rewrite (r1_body _ (length G) _ _ _ _ _ (glob_last _ _)).
  destruct (Z.leb 0 _); [| discriminate]. rewrite nth_error_map in H.
  destruct (nth_error R (Z.to_nat _)) as [r|] eqn:Er; [| discriminate].
  apply nth_error_In in Er. destruct (proj1 (Forall_forall _ R) FR r Er) as [k [vs ->]].
  cbn [option_map grefold] in H. cbv beta iota in H |- *. fold (fres z vs) in H.
  apply (inner_ok (G ++ [GA R]) (G ++ [GA (map (grefold cadd (VInt z)) R)]) g10 n1 n2 u1 u2 ps (foldF z) caseF
           (GL vs) (fres z vs) k acc).
  - rewrite !nth_error_app1 by exact Lg. reflexivity.
  - intros a name w Hw. exact (case_fold _ _ z vs a name k w Hw).
  - exact H.
Qed.

Theorem line_ok : forall G R m1 m2 g11 z g10 n1 n2 u1 u2 ps rho v, g11 < length G -> g10 < length G -> Forall rshape R ->
  geval (G ++ [GA (map (grefold cadd (VInt z)) R)]) rho (linet m1 m2 g11 (length G) (innert g10 n1 n2 u1 u2 ps caseF)) = Some v ->
  geval (G ++ [GA R]) rho (linet m1 m2 g11 (length G) (innert g10 n1 n2 u1 u2 ps (foldF z))) = Some v.
Proof.
  intros G R m1 m2 g11 z g10 n1 n2 u1 u2 ps rho v L11 L10 FR H. unfold linet in *.
  assert (E11 : geval (G ++ [GA R]) rho (XPrim PToList [XGlob g11]) =
                geval (G ++ [GA (map (grefold cadd (VInt z)) R)]) rho (XPrim PToList [XGlob g11])).
  { rewrite !geval_prim. cbn [gevals geval]. rewrite !nth_error_app1 by exact L11. reflexivity. }
  rewrite geval_prim in H |- *. cbn [gevals] in H |- *. rewrite geval_prim in H |- *. cbn [gevals] in H |- *.
  rewrite E11. destruct (geval (G ++ [GA (map (grefold cadd (VInt z)) R)]) rho (XPrim PToList [XGlob g11])) as [a|];
    [| discriminate].
  rewrite geval_prim in H |- *. cbn [gevals] in H |- *.
  destruct (geval (G ++ [GA (map (grefold cadd (VInt z)) R)]) rho (r1g (length G) (innert g10 n1 n2 u1 u2 ps caseF)))
    as [L|] eqn:E2; [| discriminate].
  rewrite (r1g_ok G R z g10 n1 n2 u1 u2 ps rho L L10 FR E2). exact H.
Qed.

Print Assumptions line_ok.

(** ** The view's rows, and [PGroupFold]'s *)

Lemma gins_in : forall cmp z m x, In x (gins cmp z m) -> z = x \/ In x m.
Proof.
  intros cmp z m x. induction m as [|w m IH]; cbn [gins]; [intros [<- | []]; left; reflexivity |].
  destruct (cmp z w); intros Hx.
  - right. exact Hx.
  - destruct Hx as [<- | Hx]; [left; reflexivity | right; exact Hx].
  - destruct Hx as [<- | Hx]; [right; left; reflexivity |]. destruct (IH Hx) as [<- | Hx']; [left; reflexivity | right; right; exact Hx'].
Qed.

Lemma sort_dedup_in : forall cmp l x, In x (sort_dedup cmp l) -> In x l.
Proof.
  intros cmp l x. unfold sort_dedup. destruct (gsorted cmp l); [auto |].
  induction l as [|y l IH]; [auto |]. cbn [fold_right]. intros Hx.
  destruct (gins_in _ _ _ _ Hx) as [<- | Hx']; [left; reflexivity | right; exact (IH Hx')].
Qed.

Lemma kdec1_kok : forall s, forallb kdec1 s = true -> Forall (kok 1) s.
Proof.
  induction s as [|p s IH]; intros H; [constructor |]. cbn [forallb] in H. apply andb_true_iff in H as [H1 H2].
  constructor; [| exact (IH H2)].
  unfold kdec1 in H1.
  repeat (match goal with H : context [match ?x with _ => _ end] |- _ => is_var x; destruct x end); try discriminate.
  match type of H1 with context [dec ?k] => destruct (dec k) as [u|] eqn:Dk end; [| discriminate].
  do 3 eexists. split; [reflexivity | split; [reflexivity |]]. unfold decs. cbn [map all_some]. rewrite Dk. reflexivity.
Qed.

(** [items]' code shape (as [GirFuseRespProg.itm], any pair code [pc]). *)
Lemma spent_ok : forall G rho m1 m2 g9 ts t pc z X',
  geval G rho (chk9 g9) = Some (GB true) ->
  geval G rho (XPrim PArr [XPrim (PGroupFold ts t cadd (VInt z)) [XWith [XNil] pc]]) = Some X' ->
  exists R, X' = GA (map (grefold cadd (VInt z)) R) /\ Forall rshape R /\
    geval G rho (itm m1 m2 g9 ts t pc) = Some (GA R).
Proof.
  intros G rho m1 m2 g9 ts t pc z X' C9 H.
  rewrite geval_prim in H. cbn [gevals] in H. rewrite geval_prim in H. cbn [gevals] in H.
  rewrite geval_with in H. change (gevals G rho [XNil]) with (Some [GL []]) in H. cbv beta iota in H.
  destruct (geval G [GL []] pc) as [r0|] eqn:Epc; [| discriminate].
  destruct r0 as [| | | | | | | l | | |]; try discriminate.
  cbn [prim_sem] in H. destruct (forallb kdec1 (sort_dedup pair_cmp l)) eqn:K; [| discriminate].
  cbn [prim_sem] in H. injection H as <-.
  remember (sort_dedup pair_cmp l) as s eqn:Es.
  set (R := sort_dedup row_cmp (map growg (ggroup s))).
  exists R. split; [reflexivity |].
  pose proof (kdec1_kok s K) as KS. destruct (gfold_ok 1 s KS) as [GS _].
  split.
  - apply Forall_forall. intros r Hr. apply sort_dedup_in, in_map_iff in Hr. destruct Hr as [g [<- Hg]].
    change (ggroup s) with (GirProof.gfold s) in Hg.
    destruct (proj1 (Forall_forall _ _) GS g Hg) as [K0 [vs [u [-> [LK _]]]]].
    destruct K0 as [|k [|k2 K0]]; try discriminate. exists k, vs. reflexivity.
  - unfold itm. unfold chk9 in C9.
    assert (CP : geval G rho (XWith [XNil] (XFoldR (XFoldR (XFoldR (XPrim (PSortPairs ts t) [XWith [XNil] pc]) XNil gbody)
                   XNil (mbody 1)) (XVar 0) (XCons (XVar 0) (XVar 1)))) = Some (GL (map growg (ggroup s)))).
    { rewrite geval_with. change (gevals G rho [XNil]) with (Some [GL []]). cbv beta iota.
      rewrite !geval_foldr. rewrite (prim1_eval _ _ _ _ (GL l)).
      2:{ rewrite geval_with. cbn [gevals geval]. exact Epc. }
      cbn [prim_sem]. rewrite <- Es. rewrite geval_nil. cbv beta iota.
      rewrite (gc_ok G [GL []] 1 s KS). cbv beta iota.
      rewrite (mb_ok G [GL []] 1 _ GS). cbn [geval nth_error]. exact (copy_ok G [GL []] _). }
    rewrite (prim1_eval G rho PArr _ (GL R)); [reflexivity |].
    rewrite (prim2_eval G rho (PMergeRows m1) _ _ (GL []) (GL R)); [reflexivity | apply (g9_empty G rho g9 C9) |].
    rewrite (prim1_eval G rho (PSortRows m2) _ _ CP). reflexivity.
Qed.

Print Assumptions spent_ok.

(** ** The definition rewritten *)

Definition ip2 (e : ge) : option (list ty * list ty * nat * list ty * ty * ge * ge * ge) :=
  match e with
  | XPrim PArr [XPrim (PMergeRows m1) [XPrim PToList [XGlob g9];
      XPrim (PSortRows m2) [XWith [XNil] (XFoldR (XFoldR (XFoldR (XPrim (PSortPairs ts t)
          [XWith [XNil] pc]) XNil gb) XNil mb) (XVar 0) (XCons (XVar 0) (XVar 1)))]]] =>
      Some (m1, m2, g9, ts, t, pc, gb, mb)
  | _ => None
  end.

Lemma ip2_ok : forall e m1 m2 g9 ts t pc gb mb, ip2 e = Some (m1, m2, g9, ts, t, pc, gb, mb) ->
  e = XPrim PArr [XPrim (PMergeRows m1) [XPrim PToList [XGlob g9];
      XPrim (PSortRows m2) [XWith [XNil] (XFoldR (XFoldR (XFoldR (XPrim (PSortPairs ts t)
          [XWith [XNil] pc]) XNil gb) XNil mb) (XVar 0) (XCons (XVar 0) (XVar 1)))]]].
Proof.
  intros e. unfold ip2.
  repeat (match goal with |- context [match ?x with _ => _ end] => is_var x; destruct x end);
    intros; try discriminate; congruence.
Qed.

(** The reader's parameters (untrusted: [teq2] checks the template). *)
Definition lpar (b : ge) : option (list ty * list ty * nat * nat * nat * nat * bool * bool * list rpiece * Z) :=
  match b with
  | XPrim PArr [XPrim (PMergeRows l1) [XPrim PToList [XGlob g11]; XPrim (PSortRows l2) [XWith _ (XRange _ _ _
      (XLet _ (XLet _ (XLet _ (XWith _ (XRange (XLet _ (XPrim (PBsearch n1 u1) [XGlob g10; _])) (XLet _ (XPrim (PBsearch n2 u2) _)) _
        (XLet _ (XIf _ (XLet _ (XWith _ (XCons (XTup [_; XPrim (PAppend ps) [_; _; XFoldR _ (XConst (GI z)) _]]) _))) _))))))))]]] =>
      Some (l1, l2, g11, g10, n1, n2, u1, u2, ps, z)
  | _ => None
  end.

(** Where the bench library has [PGroupFold]'s instance (untrusted). *)
Definition fchoose (ts : list ty) (t : ty) : bool :=
  match ts, t with [TInt], TProd TInt TInt => true | _, _ => false end.

Definition frw (c : nat) (e : ge) : option ge :=
  match e with
  | XGLet dp b =>
      match ip2 dp, lpar b with
      | Some (m1, m2, g16, ts, t, pc, gb, mb), Some (l1, l2, g11, g10, n1, n2, u1, u2, ps, z) =>
          if peq gb gbody && peq mb (mbody 1) && fchoose ts t && Nat.ltb g10 c && Nat.ltb g11 c &&
             teq2 b (linet l1 l2 g11 c (innert g10 n1 n2 u1 u2 ps (foldF z))) then
            Some (XIf (chk9 g16)
                    (XGLet (XPrim PArr [XPrim (PGroupFold ts t cadd (VInt z)) [XWith [XNil] pc]])
                           (linet l1 l2 g11 c (innert g10 n1 n2 u1 u2 ps caseF)))
                    XBail)
          else None
      | _, _ => None
      end
  | _ => None
  end.

Theorem frw_ok : forall c e e', frw c e = Some e' -> forall G rho v, length G = c -> geval G rho e' = Some v -> geval G rho e = Some v.
Proof.
  intros c e e' B G rho v Lc H. unfold frw in B.
  destruct e as [ i | i | c0 | a0 b0 | es b0 | c0 a0 b0 | es | n i a0 | a0 | a0 | a0 l r | | h t | l i b0 | lo hi i b0
                | n s c0 b0 | dp b | l n c0 | p es | ]; try discriminate.
  destruct (ip2 dp) as [[[[[[[[m1 m2] g16] ts] t] pc] gb] mb]|] eqn:Ip; [| discriminate].
  destruct (lpar b) as [[[[[[[[[[l1 l2] g11] g10] n1] n2] u1] u2] ps] z]|]; [| discriminate].
  destruct (peq gb gbody && peq mb (mbody 1) && fchoose ts t && Nat.ltb g10 c && Nat.ltb g11 c &&
            teq2 b (linet l1 l2 g11 c (innert g10 n1 n2 u1 u2 ps (foldF z)))) eqn:C; [| discriminate].
  injection B as <-.
  repeat rewrite andb_true_iff in C. destruct C as [[[[[Cg Cm] _] L10] L11] T].
  apply peq_ok in Cg, Cm. subst gb mb. apply ip2_ok in Ip. subst dp. apply teq2_ok in T. subst b.
  apply Nat.ltb_lt in L10, L11. subst c.
  rewrite geval_if in H.
  destruct (geval G rho (chk9 g16)) as [[| [] | | | | | | | | |]|] eqn:C9; try discriminate.
  all: try (rewrite geval_bail in H; discriminate).
  rewrite geval_glet in H.
  destruct (geval G rho (XPrim PArr [XPrim (PGroupFold ts t cadd (VInt z)) [XWith [XNil] pc]])) as [X'|] eqn:EX;
    [| discriminate].
  destruct (spent_ok G rho m1 m2 g16 ts t pc z X' C9 EX) as [R [-> [FR ER]]].
  unfold itm in ER. rewrite geval_glet, ER.
  exact (line_ok G R l1 l2 g11 z g10 n1 n2 u1 u2 ps rho v L11 L10 FR H).
Qed.

Print Assumptions frw_ok.

(** ** The pass *)

Fixpoint fdefs (c : nat) (ds : list ge) : list ge :=
  match ds with
  | [] => []
  | d :: r => match frw c d with Some d' => d' | None => d end :: fdefs (S c) r
  end.

Lemma fdefs_ok : forall ds c G G', length G = c -> run_defs G (fdefs c ds) = Some G' -> run_defs G ds = Some G'.
Proof.
  induction ds as [|d ds IH]; intros c G G' L H; [exact H |]. cbn [fdefs run_defs] in H |- *.
  destruct (frw c d) as [d'|] eqn:R.
  - destruct (geval G [] d') as [v|] eqn:E; [| discriminate]. rewrite (frw_ok c d d' R G [] v L E).
    apply (IH (S c) (G ++ [v])); [rewrite length_app, L; cbn; lia | exact H].
  - destruct (geval G [] d) as [v|] eqn:E; [| discriminate].
    apply (IH (S c) (G ++ [v])); [rewrite length_app, L; cbn; lia | exact H].
Qed.

Definition fold_prog (ni : nat) (p : gprog) : gprog := mk_gprog (fdefs ni (gp_defs p)) (gp_main p).

Theorem fold_prog_ok : forall p inputs v, run_prog (fold_prog (length inputs) p) inputs = Some v -> run_prog p inputs = Some v.
Proof.
  intros [ds m] inputs v H. unfold run_prog, fold_prog in *. cbn [gp_defs gp_main] in *.
  destruct (run_defs inputs (fdefs (length inputs) ds)) as [G|] eqn:E; [| discriminate].
  rewrite (fdefs_ok ds (length inputs) inputs G eq_refl E). exact H.
Qed.

(** The whole pass for a step program of [ni] inputs: [fuse_resp]'s, with
    rewrite 7 after the light table. *)
Definition fuse_fold (ni : nat) (p : gprog) : gprog :=
  gz_prog (fold_prog ni (resp_prog ni (view_prog ni (fuse_prog p)))).

Theorem fuse_fold_ok : forall p inputs v, run_prog (fuse_fold (length inputs) p) inputs = Some v -> run_prog p inputs = Some v.
Proof. intros p inputs v H. apply fuse_prog_ok, view_prog_ok, resp_prog_ok, fold_prog_ok, gz_prog_ok, H. Qed.

Corollary fuse_fold_step_ok : forall p ins tabs r,
  GirGen.ir_step_ref (fuse_fold (length ins + length tabs) p) ins tabs = Some r -> GirGen.ir_step_ref p ins tabs = Some r.
Proof.
  intros p ins tabs r H. unfold GirGen.ir_step_ref in *.
  assert (L : length ins + length tabs = length (map raw_rows ins ++ tabs)) by (rewrite length_app, length_map; reflexivity).
  rewrite L in H. destruct (run_prog (fuse_fold _ p) _) as [v|] eqn:E; [| discriminate].
  rewrite (fuse_fold_ok _ _ _ E). exact H.
Qed.

Print Assumptions fuse_fold_ok.
Print Assumptions fuse_fold_step_ok.
