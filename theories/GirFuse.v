(** * The fusion pass: GIR to GIR, for the Wasm backend

    docs/archive/research/wasm_backend.md, "Fusion pass". The pass rewrites the
    GIR program [GirGen] made, so that rendering writes each piece of text
    once, into a string that grows in place ([PAppend], the string
    builder), instead of making a string per piece and copying them.

    This file has the first two rewrites (the design's 6, and the
    concatenation chains it needs):
    - a chain of concatenations whose operands include [show], [escape] or
      a choice between two constants becomes one [PAppend] from [""]
      ([chain_eq]: the same value, an equation);
    - [join] of a fold that maps a list to strings,
      [PUn OJoin [XFoldR l XNil (XCons h (XVar 1))]], becomes a loop over the
      list as an array in increasing index order, appending each element's
      text to an accumulator that starts at [""] ([join_ok]).

    [fuse_prog_ok]: when the fused program returns, the original returns
    the same value. It is a refinement rather than an equation in one case
    only: the fused loop takes the list's length with [PLen], which bails
    on a list of [2^62] elements or more, where the original does not. So
    every theorem about [run_prog p] ([GirProof.gen_run_spec],
    [GirFrame.genh_inplace_spec], ...) holds of the fused program's results
    as they are. *)

From Stdlib Require Import ZArith String List Bool Lia.
From OC Require Import Types Order Expr Rules Plan Gir.
From OC Require GirGen.
Import ListNotations.

(** ** Induction on expressions (lists of subexpressions included) *)

Section GeInd.
  Variable P : ge -> Prop.
  Hypotheses (HVar : forall i, P (XVar i)) (HGlob : forall i, P (XGlob i)) (HConst : forall c, P (XConst c))
    (HLet : forall a b, P a -> P b -> P (XLet a b)) (HWith : forall es b, Forall P es -> P b -> P (XWith es b))
    (HIf : forall c a b, P c -> P a -> P b -> P (XIf c a b)) (HTup : forall es, Forall P es -> P (XTup es))
    (HProj : forall n i a, P a -> P (XProj n i a)) (HInl : forall a, P a -> P (XInl a)) (HInr : forall a, P a -> P (XInr a))
    (HCase : forall a l r, P a -> P l -> P r -> P (XCase a l r)) (HNil : P XNil)
    (HCons : forall h t, P h -> P t -> P (XCons h t))
    (HFold : forall l i b, P l -> P i -> P b -> P (XFoldR l i b))
    (HRange : forall lo hi i b, P lo -> P hi -> P i -> P b -> P (XRange lo hi i b))
    (HWhile : forall n s c b, P n -> P s -> P c -> P b -> P (XWhile n s c b))
    (HGLet : forall a b, P a -> P b -> P (XGLet a b)) (HMatch : forall l n c, P l -> P n -> P c -> P (XMatchL l n c))
    (HPrim : forall p es, Forall P es -> P (XPrim p es)) (HBail : P XBail).

  Fixpoint fge_ind (e : ge) : P e :=
    let fix go (l : list ge) : Forall P l :=
      match l with [] => Forall_nil P | x :: r => Forall_cons x (fge_ind x) (go r) end in
    match e with
    | XVar i => HVar i | XGlob i => HGlob i | XConst c => HConst c
    | XLet a b => HLet a b (fge_ind a) (fge_ind b)
    | XWith es b => HWith es b (go es) (fge_ind b)
    | XIf c a b => HIf c a b (fge_ind c) (fge_ind a) (fge_ind b)
    | XTup es => HTup es (go es)
    | XProj n i a => HProj n i a (fge_ind a)
    | XInl a => HInl a (fge_ind a) | XInr a => HInr a (fge_ind a)
    | XCase a l r => HCase a l r (fge_ind a) (fge_ind l) (fge_ind r)
    | XNil => HNil
    | XCons h t => HCons h t (fge_ind h) (fge_ind t)
    | XFoldR l i b => HFold l i b (fge_ind l) (fge_ind i) (fge_ind b)
    | XRange lo hi i b => HRange lo hi i b (fge_ind lo) (fge_ind hi) (fge_ind i) (fge_ind b)
    | XWhile n s c b => HWhile n s c b (fge_ind n) (fge_ind s) (fge_ind c) (fge_ind b)
    | XGLet a b => HGLet a b (fge_ind a) (fge_ind b)
    | XMatchL l n c => HMatch l n c (fge_ind l) (fge_ind n) (fge_ind c)
    | XPrim p es => HPrim p es (go es)
    | XBail => HBail
    end.
End GeInd.

(** ** Loops, unfolded *)

Definition while_go (G rho : list gv) (c b : ge) : nat -> gv -> option gv :=
  fix go (k : nat) (st : gv) : option gv :=
    match k with
    | O => None
    | S k' =>
        match geval G (st :: rho) c with
        | Some (GB true) => match geval G (st :: rho) b with Some st' => go k' st' | None => None end
        | Some (GB false) => Some st
        | _ => None
        end
    end.

Lemma geval_while' : forall G rho n s c b, geval G rho (XWhile n s c b) =
  match geval G rho n, geval G rho s with
  | Some (GI k), Some s0 => while_go G rho c b (Z.to_nat k) s0
  | _, _ => None
  end.
Proof. reflexivity. Qed.

Lemma geval_matchl' : forall G rho l n c, geval G rho (XMatchL l n c) =
  match geval G rho l with
  | Some (GL []) => geval G rho n
  | Some (GL (h :: t)) => geval G (h :: GL t :: rho) c
  | _ => None
  end.
Proof. reflexivity. Qed.

(** ** Which locals an expression reads, and renaming them *)

Fixpoint uses (k : nat) (e : ge) {struct e} : bool :=
  match e with
  | XVar i => Nat.eqb i k
  | XGlob _ | XConst _ | XNil | XBail => false
  | XLet a b => uses k a || uses (S k) b
  | XWith es _ => existsb (uses k) es
  | XIf a b c => uses k a || uses k b || uses k c
  | XTup es | XPrim _ es => existsb (uses k) es
  | XProj _ _ a | XInl a | XInr a => uses k a
  | XCase a l r => uses k a || uses (S k) l || uses (S k) r
  | XCons a b | XGLet a b => uses k a || uses k b
  | XFoldR l i b => uses k l || uses k i || uses (S (S k)) b
  | XRange lo hi i b => uses k lo || uses k hi || uses k i || uses (S (S k)) b
  | XWhile n s c b => uses k n || uses k s || uses (S k) c || uses (S k) b
  | XMatchL l n c => uses k l || uses k n || uses (S (S k)) c
  end.

Definition up (f : nat -> nat) (i : nat) : nat := match i with O => O | S j => S (f j) end.

Fixpoint ren (f : nat -> nat) (e : ge) {struct e} : ge :=
  match e with
  | XVar i => XVar (f i)
  | XGlob _ | XConst _ | XNil | XBail => e
  | XLet a b => XLet (ren f a) (ren (up f) b)
  | XWith es b => XWith (map (ren f) es) b
  | XIf a b c => XIf (ren f a) (ren f b) (ren f c)
  | XTup es => XTup (map (ren f) es)
  | XProj n i a => XProj n i (ren f a)
  | XInl a => XInl (ren f a)
  | XInr a => XInr (ren f a)
  | XCase a l r => XCase (ren f a) (ren (up f) l) (ren (up f) r)
  | XCons a b => XCons (ren f a) (ren f b)
  | XFoldR l i b => XFoldR (ren f l) (ren f i) (ren (up (up f)) b)
  | XRange lo hi i b => XRange (ren f lo) (ren f hi) (ren f i) (ren (up (up f)) b)
  | XWhile n s c b => XWhile (ren f n) (ren f s) (ren (up f) c) (ren (up f) b)
  | XGLet a b => XGLet (ren f a) (ren f b)
  | XMatchL l n c => XMatchL (ren f l) (ren f n) (ren (up (up f)) c)
  | XPrim p es => XPrim p (map (ren f) es)
  end.

(** Two environments that agree on what [e] reads, through [f]. *)
Definition agree (e : ge) (f : nat -> nat) (rho rho' : list gv) : Prop :=
  forall i, uses i e = true -> nth_error rho' (f i) = nth_error rho i.

Lemma agree_sub : forall e e' f rho rho', (forall i, uses i e' = true -> uses i e = true) ->
  agree e f rho rho' -> agree e' f rho rho'.
Proof. intros e e' f rho rho' S A i H. apply A, S, H. Qed.

Lemma agree_up : forall e e' f rho rho' v, (forall i, uses (S i) e' = true -> uses i e = true) ->
  agree e f rho rho' -> agree e' (up f) (v :: rho) (v :: rho').
Proof. intros e e' f rho rho' v S A [|i] H; [reflexivity |]. cbn [up nth_error]. apply A, S, H. Qed.

Lemma agree_up2 : forall e e' f rho rho' v w, (forall i, uses (S (S i)) e' = true -> uses i e = true) ->
  agree e f rho rho' -> agree e' (up (up f)) (v :: w :: rho) (v :: w :: rho').
Proof. intros e e' f rho rho' v w S A [|[|i]] H; try reflexivity. cbn [up nth_error]. apply A, S, H. Qed.

Lemma gevals_map_ren : forall es f G rho rho',
  Forall (fun e => forall f G rho rho', agree e f rho rho' -> geval G rho' (ren f e) = geval G rho e) es ->
  (forall i, existsb (uses i) es = true -> nth_error rho' (f i) = nth_error rho i) ->
  gevals G rho' (map (ren f) es) = gevals G rho es.
Proof.
  induction es as [|e es IH]; intros f G rho rho' F A; [reflexivity |].
  inversion F as [|? ? He Hes]; subst. cbn [map gevals].
  rewrite (He f G rho rho') by (intros i Hi; apply A; cbn [existsb]; rewrite Hi; reflexivity).
  rewrite (IH f G rho rho' Hes) by (intros i Hi; apply A; cbn [existsb]; rewrite Hi, orb_true_r; reflexivity).
  reflexivity.
Qed.

Ltac orb_split :=
  repeat match goal with
  | H : (_ || _) = true |- _ => apply orb_true_iff in H as [H|H]
  end.

Ltac sub_tac := intros ? ?; cbn [uses]; repeat rewrite orb_true_iff; tauto.

Theorem geval_ren : forall e f G rho rho', agree e f rho rho' -> geval G rho' (ren f e) = geval G rho e.
Proof.
  induction e as [ i | i | c | a b IHa IHb | es b IHes IHb | c a b IHc IHa IHb | es IHes | n i a IHa | a IHa | a IHa
                 | a l r IHa IHl IHr | | h t IHh IHt | l i b IHl IHi IHb | lo hi i b IHlo IHhi IHi IHb
                 | n s c b IHn IHs IHc IHb | a b IHa IHb | l n c IHl IHn IHc | p es IHes | ] using fge_ind;
    intros f G rho rho' A; cbn [ren].
  - cbn [geval]. apply A. cbn [uses]. apply PeanoNat.Nat.eqb_refl.
  - reflexivity.
  - reflexivity.
  - cbn [geval]. rewrite (IHa f G rho rho') by (eapply agree_sub; [| exact A]; sub_tac).
    destruct (geval G rho a) as [v|]; [| reflexivity].
    apply IHb. eapply agree_up; [| exact A]. intros j Hj. cbn [uses]. rewrite Hj, orb_true_r. reflexivity.
  - rewrite !geval_with. rewrite (gevals_map_ren es f G rho rho' IHes) by (intros i Hi; apply A; exact Hi). reflexivity.
  - cbn [geval]. rewrite (IHc f G rho rho') by (eapply agree_sub; [| exact A]; sub_tac).
    rewrite (IHa f G rho rho') by (eapply agree_sub; [| exact A]; sub_tac).
    rewrite (IHb f G rho rho') by (eapply agree_sub; [| exact A]; sub_tac). reflexivity.
  - rewrite !geval_tup. rewrite (gevals_map_ren es f G rho rho' IHes) by (intros i Hi; apply A; exact Hi). reflexivity.
  - cbn [geval]. rewrite (IHa f G rho rho') by (eapply agree_sub; [| exact A]; sub_tac). reflexivity.
  - cbn [geval]. rewrite (IHa f G rho rho') by (eapply agree_sub; [| exact A]; sub_tac). reflexivity.
  - cbn [geval]. rewrite (IHa f G rho rho') by (eapply agree_sub; [| exact A]; sub_tac). reflexivity.
  - cbn [geval]. rewrite (IHa f G rho rho') by (eapply agree_sub; [| exact A]; sub_tac).
    destruct (geval G rho a) as [[]|]; try reflexivity.
    + apply IHl. eapply agree_up; [| exact A]. intros j Hj. cbn [uses]. rewrite Hj, orb_true_r. reflexivity.
    + apply IHr. eapply agree_up; [| exact A]. intros j Hj. cbn [uses]. rewrite Hj, !orb_true_r. reflexivity.
  - reflexivity.
  - cbn [geval]. rewrite (IHh f G rho rho') by (eapply agree_sub; [| exact A]; sub_tac).
    rewrite (IHt f G rho rho') by (eapply agree_sub; [| exact A]; sub_tac). reflexivity.
  - rewrite !geval_foldr. rewrite (IHl f G rho rho') by (eapply agree_sub; [| exact A]; sub_tac).
    rewrite (IHi f G rho rho') by (eapply agree_sub; [| exact A]; sub_tac).
    destruct (geval G rho l) as [[]|]; try reflexivity. destruct (geval G rho i) as [vi|]; [| reflexivity].
    induction l0 as [|x xs IHx]; [reflexivity |]. cbn [foldr_go]. rewrite IHx.
    destruct (foldr_go G rho b vi xs) as [acc|]; [| reflexivity]. apply IHb.
    eapply agree_up2; [| exact A]. intros j Hj. cbn [uses]. rewrite Hj, !orb_true_r. reflexivity.
  - rewrite !geval_range. rewrite (IHlo f G rho rho') by (eapply agree_sub; [| exact A]; sub_tac).
    rewrite (IHhi f G rho rho') by (eapply agree_sub; [| exact A]; sub_tac).
    rewrite (IHi f G rho rho') by (eapply agree_sub; [| exact A]; sub_tac).
    destruct (geval G rho lo) as [[]|]; try reflexivity. destruct (geval G rho hi) as [[]|]; try reflexivity.
    destruct (geval G rho i) as [vi|]; [| reflexivity].
    induction (Z.to_nat (n0 - n)) as [|k IHk]; [reflexivity |]. cbn [range_go]. rewrite IHk.
    destruct (range_go G rho b n0 vi k) as [acc|]; [| reflexivity]. apply IHb.
    eapply agree_up2; [| exact A]. intros j Hj. cbn [uses]. rewrite Hj, !orb_true_r. reflexivity.
  - rewrite !geval_while'. rewrite (IHn f G rho rho') by (eapply agree_sub; [| exact A]; sub_tac).
    rewrite (IHs f G rho rho') by (eapply agree_sub; [| exact A]; sub_tac).
    destruct (geval G rho n) as [[]|]; try reflexivity. destruct (geval G rho s) as [s0|]; [| reflexivity].
    generalize s0. induction (Z.to_nat n0) as [|k IHk]; intros st; [reflexivity |]. cbn [while_go].
    rewrite (IHc (up f) G (st :: rho) (st :: rho'))
      by (eapply agree_up; [| exact A]; intros j Hj; cbn [uses]; rewrite Hj, !orb_true_r; reflexivity).
    rewrite (IHb (up f) G (st :: rho) (st :: rho'))
      by (eapply agree_up; [| exact A]; intros j Hj; cbn [uses]; rewrite Hj, !orb_true_r; reflexivity).
    destruct (geval G (st :: rho) c) as [[| [] | | | | | | | | |]|]; try reflexivity.
    destruct (geval G (st :: rho) b); [apply IHk | reflexivity].
  - cbn [geval]. rewrite (IHa f G rho rho') by (eapply agree_sub; [| exact A]; sub_tac).
    destruct (geval G rho a) as [v|]; [| reflexivity].
    apply IHb. eapply agree_sub; [| exact A]. sub_tac.
  - rewrite !geval_matchl'. rewrite (IHl f G rho rho') by (eapply agree_sub; [| exact A]; sub_tac).
    destruct (geval G rho l) as [[| | | | | | | [|h t] | | |]|]; try reflexivity.
    + apply IHn. eapply agree_sub; [| exact A]. sub_tac.
    + apply IHc. eapply agree_up2; [| exact A]. intros j Hj. cbn [uses]. rewrite Hj, !orb_true_r. reflexivity.
  - rewrite !geval_prim. rewrite (gevals_map_ren es f G rho rho' IHes) by (intros i Hi; apply A; exact Hi). reflexivity.
  - reflexivity.
Qed.

(** ** Strings *)

Lemma append_nil_r : forall s, String.append s EmptyString = s.
Proof. induction s as [|c s IH]; [reflexivity | cbn; rewrite IH; reflexivity]. Qed.

Lemma append_assoc : forall a b c, String.append (String.append a b) c = String.append a (String.append b c).
Proof. induction a as [|x a IH]; intros b c; [reflexivity | cbn; rewrite IH; reflexivity]. Qed.

(** [String.concat ""] is the right fold of [append]. *)
Lemma concat_fold : forall l, String.concat EmptyString l = fold_right String.append EmptyString l.
Proof.
  induction l as [|x [|y l] IH]; [reflexivity | cbn; rewrite append_nil_r; reflexivity |].
  change (String.concat EmptyString (x :: y :: l)) with (String.append x (String.append EmptyString (String.concat EmptyString (y :: l)))).
  cbn [String.append]. rewrite IH. reflexivity.
Qed.

Lemma fold_append_snoc : forall l s,
  fold_right String.append EmptyString (l ++ [s]) = String.append (fold_right String.append EmptyString l) s.
Proof.
  induction l as [|x l IH]; intros s; cbn [app fold_right].
  - rewrite append_nil_r. reflexivity.
  - rewrite IH, append_assoc. reflexivity.
Qed.

(** The string a value is, if it is one. *)
Definition strv (g : option gv) : option string := match g with Some (GS s) => Some s | _ => None end.

Lemma dec_str : forall g s, dec g = Some (VStr s) -> g = GS s.
Proof.
  intros g s H. destruct g as [| | | s' | l | a | a | l | | |];
    try (rewrite dec_gl in H; destruct (decs l) as [[|? ?]|]; discriminate);
    cbn [dec] in H; try discriminate.
  - injection H as ->. reflexivity.
  - destruct l as [| a [| b [| ? ?]]]; try discriminate. destruct (dec a), (dec b); discriminate.
  - destruct (dec a); discriminate.
  - destruct (dec a); discriminate.
Qed.

Lemma dec_int : forall g n, dec g = Some (VInt n) -> g = GI n.
Proof.
  intros g n H. destruct g as [| | n' | | l | a | a | l | | |];
    try (rewrite dec_gl in H; destruct (decs l) as [[|? ?]|]; discriminate);
    cbn [dec] in H; try discriminate.
  - injection H as ->. reflexivity.
  - destruct l as [| a [| b [| ? ?]]]; try discriminate. destruct (dec a), (dec b); discriminate.
  - destruct (dec a); discriminate.
  - destruct (dec a); discriminate.
Qed.


(** ** Evaluation, one step at a time *)

Lemma prim1_eval : forall G rho p a x, geval G rho a = Some x -> geval G rho (XPrim p [a]) = prim_sem p [x].
Proof. intros G rho p a x H. rewrite geval_prim. cbn [gevals]. rewrite H. reflexivity. Qed.

Lemma prim1_none : forall G rho p a, geval G rho a = None -> geval G rho (XPrim p [a]) = None.
Proof. intros G rho p a H. rewrite geval_prim. cbn [gevals]. rewrite H. reflexivity. Qed.

Lemma prim2_eval : forall G rho p a b x y, geval G rho a = Some x -> geval G rho b = Some y ->
  geval G rho (XPrim p [a; b]) = prim_sem p [x; y].
Proof. intros G rho p a b x y Ha Hb. rewrite geval_prim. cbn [gevals]. rewrite Ha, Hb. reflexivity. Qed.

Lemma let_some : forall G rho a b va, geval G rho a = Some va -> geval G rho (XLet a b) = geval G (va :: rho) b.
Proof. intros G rho a b va H. cbn [geval]. rewrite H. reflexivity. Qed.

Lemma let_none : forall G rho a b, geval G rho a = None -> geval G rho (XLet a b) = None.
Proof. intros G rho a b H. cbn [geval]. rewrite H. reflexivity. Qed.

Lemma range_some : forall G rho lo hi i b l h vi, geval G rho lo = Some (GI l) -> geval G rho hi = Some (GI h) ->
  geval G rho i = Some vi -> geval G rho (XRange lo hi i b) = range_go G rho b h vi (Z.to_nat (h - l)).
Proof. intros G rho lo hi i b l h vi Hl Hh Hi. rewrite geval_range, Hl, Hh, Hi. reflexivity. Qed.

Lemma range_hi_none : forall G rho lo hi i b, geval G rho hi = None -> geval G rho (XRange lo hi i b) = None.
Proof.
  intros G rho lo hi i b H. rewrite geval_range, H.
  destruct (geval G rho lo) as [[]|]; reflexivity.
Qed.

Lemma concat_binop : forall x y, eval_binop OConcat x y =
  match x, y with VStr a, VStr b => Some (VStr (String.append a b)) | _, _ => None end.
Proof. intros x y. destruct x, y; reflexivity. Qed.

Lemma not_str_none : forall a, (forall s, a <> GS s) -> match a with GS _ => true | _ => false end = false.
Proof. intros a H. destruct a; try reflexivity. exfalso. eapply H. reflexivity. Qed.

Lemma concat_sem : forall a b, prim_sem (PBin OConcat) [a; b] =
  match a, b with GS x, GS y => Some (GS (String.append x y)) | _, _ => None end.
Proof.
  intros a b. cbn [prim_sem].
  destruct (dec a) as [x|] eqn:Da.
  - destruct (dec b) as [y|] eqn:Db.
    + cbv beta iota. rewrite concat_binop. destruct x; try (destruct a; try reflexivity; cbn in Da; discriminate).
      destruct y; try (destruct b; destruct a; try reflexivity; cbn in Db; discriminate).
      rewrite (dec_str _ _ Da), (dec_str _ _ Db). reflexivity.
    + destruct b; destruct a; try reflexivity; cbn in Db; discriminate.
  - destruct a; try reflexivity; cbn in Da; discriminate.
Qed.

Lemma show_sem : forall a, prim_sem (PUn OShow) [a] = match a with GI n => Some (GS (show_int n)) | _ => None end.
Proof.
  intros a. cbn [prim_sem]. destruct (dec a) as [x|] eqn:Da.
  - destruct x; cbn [eval_unop]; try (destruct a; try reflexivity; cbn in Da; discriminate).
    rewrite (dec_int _ _ Da). reflexivity.
  - destruct a; try reflexivity; cbn in Da; discriminate.
Qed.

Lemma escape_sem : forall a, prim_sem (PUn OEscape) [a] = match a with GS s => Some (GS (escape s)) | _ => None end.
Proof.
  intros a. cbn [prim_sem]. destruct (dec a) as [x|] eqn:Da.
  - destruct x; cbn [eval_unop]; try (destruct a; try reflexivity; cbn in Da; discriminate).
    rewrite (dec_str _ _ Da). reflexivity.
  - destruct a; try reflexivity; cbn in Da; discriminate.
Qed.

(** ** Pieces *)

Definition pok (n : nat) (p : rpiece) : bool :=
  match p with RLit _ => true | RStr a | RShow a | REsc a | RIf a _ _ => Nat.ltb a n end.

Definition shiftp (k : nat) (p : rpiece) : rpiece :=
  match p with
  | RLit s => RLit s
  | RStr a => RStr (k + a)
  | RShow a => RShow (k + a)
  | REsc a => REsc (k + a)
  | RIf a t e => RIf (k + a) t e
  end.

Lemma render_app : forall args p1 p2, render args (p1 ++ p2) =
  match render args p1, render args p2 with Some x, Some y => Some (String.append x y) | _, _ => None end.
Proof.
  intros args p1 p2. induction p1 as [|p p1 IH]; cbn [app render].
  - destruct (render args p2); reflexivity.
  - rewrite IH. destruct (piece args p); [| reflexivity].
    destruct (render args p1); [| reflexivity]. destruct (render args p2); [| reflexivity].
    rewrite append_assoc. reflexivity.
Qed.

Lemma render_shift : forall pre vs post ps, forallb (pok (length vs)) ps = true ->
  render (pre ++ vs ++ post) (map (shiftp (length pre)) ps) = render vs ps.
Proof.
  intros pre vs post ps. induction ps as [|p ps IH]; intros H; [reflexivity |].
  cbn [forallb] in H. apply andb_true_iff in H as [Hp H]. cbn [map render]. rewrite (IH H).
  assert (E : piece (pre ++ vs ++ post) (shiftp (length pre) p) = piece vs p).
  { destruct p; cbn [shiftp piece pok] in *; try reflexivity; apply PeanoNat.Nat.ltb_lt in Hp;
      rewrite nth_error_app2 by lia; replace (length pre + a - length pre) with a by lia;
      rewrite nth_error_app1 by exact Hp; reflexivity. }
  rewrite E. reflexivity.
Qed.

Lemma gevals_app' : forall G rho a b, gevals G rho (a ++ b) =
  match gevals G rho a, gevals G rho b with Some x, Some y => Some (x ++ y) | _, _ => None end.
Proof.
  intros G rho a b. induction a as [|x a IH]; cbn [app gevals].
  - destruct (gevals G rho b); reflexivity.
  - rewrite IH. destruct (geval G rho x); [| reflexivity].
    destruct (gevals G rho a); [| reflexivity]. destruct (gevals G rho b); reflexivity.
Qed.

Lemma gevals_length : forall G rho es vs, gevals G rho es = Some vs -> length vs = length es.
Proof.
  induction es as [|e es IH]; intros vs H; cbn [gevals] in H.
  - injection H as <-. reflexivity.
  - destruct (geval G rho e); [| discriminate]. destruct (gevals G rho es) as [r|] eqn:E; [| discriminate].
    injection H as <-. cbn. f_equal. exact (IH r eq_refl).
Qed.

(** Views of the shapes the pass looks for. *)
Definition lit (e : ge) : option string := match e with XConst (GS s) => Some s | _ => None end.

Lemma lit_ok : forall e s, lit e = Some s -> e = XConst (GS s).
Proof. intros e s H. destruct e; try discriminate. destruct c; try discriminate. injection H as ->. reflexivity. Qed.

Definition app_parts (h : ge) : option (list rpiece * list ge) :=
  match h with XPrim (PAppend ps) (XConst (GS EmptyString) :: args) => Some (ps, args) | _ => None end.

Lemma app_parts_ok : forall h ps args, app_parts h = Some (ps, args) ->
  h = XPrim (PAppend ps) (XConst (GS EmptyString) :: args).
Proof.
  intros h ps args H. unfold app_parts in H.
  repeat match type of H with
  | context [match ?x with _ => _ end] => is_var x; destruct x; try discriminate
  end.
  injection H as <- <-. reflexivity.
Qed.

Definition join_parts (e : ge) : option (ge * ge) :=
  match e with XPrim (PUn OJoin) [XFoldR l XNil (XCons h (XVar 1))] => Some (l, h) | _ => None end.

Lemma join_parts_ok : forall e lx hx, join_parts e = Some (lx, hx) ->
  e = XPrim (PUn OJoin) [XFoldR lx XNil (XCons hx (XVar 1))].
Proof.
  intros e lx hx H. unfold join_parts in H.
  repeat match type of H with
  | context [match ?x with _ => _ end] => is_var x; destruct x; try discriminate
  end.
  injection H as <- <-. reflexivity.
Qed.

(** The operands of a chain of concatenations, as pieces over arguments
    numbered from [k]. *)
Fixpoint pc (k : nat) (e : ge) {struct e} : list rpiece * list ge :=
  match e with
  | XPrim (PBin OConcat) [x; y] =>
      let (p1, a1) := pc k x in
      let (p2, a2) := pc (k + length a1) y in
      (p1 ++ p2, a1 ++ a2)
  | XPrim (PUn OShow) [x] => ([RShow k], [x])
  | XPrim (PUn OEscape) [x] => ([REsc k], [x])
  | XPrim (PAppend _) _ =>
      match app_parts e with
      | Some (ps, args) => if forallb (pok (length args)) ps then (map (shiftp k) ps, args) else ([RStr k], [e])
      | None => ([RStr k], [e])
      end
  | XConst (GS s) => ([RLit s], [])
  | XIf c a b =>
      match lit a, lit b with
      | Some s, Some t => ([RIf k s t], [c])
      | _, _ => ([RStr k], [e])
      end
  | _ => ([RStr k], [e])
  end.

Lemma pc_rstr : forall G rho e pre post vs, gevals G rho [e] = Some vs ->
  render (pre ++ vs ++ post) [RStr (length pre)] = strv (geval G rho e).
Proof.
  intros G rho e pre post vs H. cbn [gevals] in H. destruct (geval G rho e) as [v|]; [| discriminate].
  injection H as <-. cbn [render piece]. rewrite nth_error_app2, PeanoNat.Nat.sub_diag by lia. cbn [app nth_error].
  destruct v; try reflexivity. cbn [strv]. rewrite append_nil_r. reflexivity.
Qed.

Lemma pc_rstr_none : forall G rho e, gevals G rho [e] = None -> strv (geval G rho e) = None.
Proof. intros G rho e H. cbn [gevals] in H. destruct (geval G rho e); [discriminate | reflexivity]. Qed.

Lemma append_sem : forall ps acc args, prim_sem (PAppend ps) (GS acc :: args) =
  match render args ps with Some s => Some (GS (String.append acc s)) | None => None end.
Proof. reflexivity. Qed.

Ltac dflt := split; [intros ? ? ? ?Hl ?Hv; subst; apply pc_rstr; assumption | intros ?Hv; apply pc_rstr_none; assumption].

Theorem pc_ok : forall e k G rho,
  (forall pre post vs, length pre = k -> gevals G rho (snd (pc k e)) = Some vs ->
     render (pre ++ vs ++ post) (fst (pc k e)) = strv (geval G rho e)) /\
  (gevals G rho (snd (pc k e)) = None -> strv (geval G rho e) = None).
Proof.
  induction e as [ i | i | c | a b IHa IHb | es b IHes IHb | c a b IHc IHa IHb | es IHes | n i a IHa | a IHa | a IHa
                 | a l r IHa IHl IHr | | h t IHh IHt | l i b IHl IHi IHb | lo hi i b IHlo IHhi IHi IHb
                 | n s c b IHn IHs IHc IHb | a b IHa IHb | l n c IHl IHn IHc | p es IHes | ] using fge_ind;
    intros k G rho; try (cbn [pc fst snd]; dflt; fail).
  - (* XConst *) destruct c; try (cbn [pc fst snd]; dflt; fail).
    cbn [pc fst snd]. split.
    + intros pre post vs _ Hv. cbn in Hv. injection Hv as <-. cbn [render piece app strv geval].
      rewrite append_nil_r. reflexivity.
    + intros Hv. discriminate.
  - (* XIf *) cbn [pc]. destruct (lit a) as [s|] eqn:La; [| cbn [fst snd]; dflt].
    destruct (lit b) as [t|] eqn:Lb; [| cbn [fst snd]; dflt].
    rewrite (lit_ok _ _ La), (lit_ok _ _ Lb). cbn [fst snd]. split.
    + intros pre post vs Hl Hv. subst k. cbn [gevals] in Hv. destruct (geval G rho c) as [vc|] eqn:Ec; [| discriminate].
      injection Hv as <-. cbn [render piece]. rewrite nth_error_app2, PeanoNat.Nat.sub_diag by lia. cbn [app nth_error geval].
      rewrite Ec. destruct vc as [| [] | | | | | | | | |]; cbn [strv]; rewrite ?append_nil_r; reflexivity.
    + intros Hv. cbn [gevals] in Hv. cbn [geval]. destruct (geval G rho c); [discriminate | reflexivity].
  - (* XPrim *) destruct p; try (cbn [pc fst snd]; dflt; fail).
    + (* PUn *) destruct o; try (cbn [pc fst snd]; dflt; fail);
        (destruct es as [|x es]; [cbn [pc fst snd]; dflt |]);
        (destruct es; [| cbn [pc fst snd]; dflt]);
        cbn [pc fst snd]; (split;
        [ intros pre post vs Hl Hv; subst k; cbn [gevals] in Hv; destruct (geval G rho x) as [vx|] eqn:Ex; [| discriminate];
          injection Hv as <-; cbn [render piece]; rewrite nth_error_app2, PeanoNat.Nat.sub_diag by lia; cbn [app nth_error];
          rewrite (prim1_eval _ _ _ _ _ Ex), ?show_sem, ?escape_sem;
          destruct vx; cbn [strv]; rewrite ?append_nil_r; reflexivity
        | intros Hv; cbn [gevals] in Hv; rewrite geval_prim; cbn [gevals];
          destruct (geval G rho x); [discriminate | reflexivity] ]).
    + (* PBin *) destruct o; try (cbn [pc fst snd]; dflt; fail).
      destruct es as [|x es]; [cbn [pc fst snd]; dflt |].
      destruct es as [|y es]; [cbn [pc fst snd]; dflt |].
      destruct es; [| cbn [pc fst snd]; dflt].
      inversion IHes as [|? ? IHx IHy']; subst. inversion IHy' as [|? ? IHy _]; subst.
      cbn [pc]. destruct (pc k x) as [p1 a1] eqn:E1. destruct (pc (k + length a1) y) as [p2 a2] eqn:E2. cbn [fst snd].
      destruct (IHx k G rho) as [Sx Nx]. destruct (IHy (k + length a1) G rho) as [Sy Ny].
      rewrite E1 in Sx, Nx. rewrite E2 in Sy, Ny. cbn [fst snd] in Sx, Nx, Sy, Ny.
      assert (Ecat : strv (geval G rho (XPrim (PBin OConcat) [x; y])) =
                     match strv (geval G rho x), strv (geval G rho y) with
                     | Some u, Some w => Some (String.append u w) | _, _ => None end).
      { destruct (geval G rho x) as [vx|] eqn:Ex; [rewrite geval_prim; cbn [gevals]; rewrite Ex |
          rewrite geval_prim; cbn [gevals]; rewrite Ex; reflexivity].
        destruct (geval G rho y) as [vy|] eqn:Ey; [| destruct vx; reflexivity].
        cbv beta iota. rewrite concat_sem. destruct vx; destruct vy; reflexivity. }
      rewrite Ecat. split.
      * intros pre post vs Hl Hv. rewrite gevals_app' in Hv.
        destruct (gevals G rho a1) as [v1|] eqn:V1; [| discriminate].
        destruct (gevals G rho a2) as [v2|] eqn:V2; [| discriminate]. injection Hv as <-.
        rewrite render_app. rewrite <- app_assoc.
        rewrite (Sx pre (v2 ++ post) v1 Hl eq_refl).
        rewrite app_assoc.
        rewrite (Sy (pre ++ v1) post v2 ltac:(rewrite length_app, (gevals_length _ _ _ _ V1); lia) eq_refl).
        reflexivity.
      * intros Hv. rewrite gevals_app' in Hv.
        destruct (gevals G rho a1) as [v1|] eqn:V1.
        -- destruct (gevals G rho a2) as [v2|] eqn:V2; [discriminate |]. rewrite (Ny eq_refl).
           destruct (strv (geval G rho x)); reflexivity.
        -- rewrite (Nx eq_refl). reflexivity.
    + (* PAppend *) cbn [pc]. destruct (app_parts (XPrim (PAppend ps) es)) as [[ps' args]|] eqn:Ea;
        [| cbn [fst snd]; dflt].
      destruct (forallb (pok (length args)) ps') eqn:Hok; cbn [fst snd]; [| dflt].
      rewrite (app_parts_ok _ _ _ Ea).
      assert (Ev : strv (geval G rho (XPrim (PAppend ps') (XConst (GS EmptyString) :: args))) =
                   match gevals G rho args with Some vs => render vs ps' | None => None end).
      { rewrite geval_prim. cbn [gevals geval]. destruct (gevals G rho args) as [vs|]; [| reflexivity].
        cbv beta iota. rewrite append_sem. destruct (render vs ps'); reflexivity. }
      rewrite Ev. split.
      * intros pre post vs Hl Hv. rewrite Hv. subst k. apply render_shift.
        rewrite (gevals_length _ _ _ _ Hv). exact Hok.
      * intros Hv. rewrite Hv. reflexivity.
Qed.

(** A chain is worth a [PAppend] when it writes a number, an escape or a
    choice: those would otherwise each be a string of their own. *)
Definition writes (p : rpiece) : bool := match p with RShow _ | REsc _ | RIf _ _ _ => true | _ => false end.

Definition chain_rw (e : ge) : ge :=
  let (ps, args) := pc 0 e in
  if existsb writes ps then XPrim (PAppend ps) (XConst (GS EmptyString) :: args) else e.

Theorem chain_eq : forall G rho x y,
  geval G rho (chain_rw (XPrim (PBin OConcat) [x; y])) = geval G rho (XPrim (PBin OConcat) [x; y]).
Proof.
  intros G rho x y. unfold chain_rw. set (e := XPrim (PBin OConcat) [x; y]).
  destruct (pc_ok e 0 G rho) as [S N]. revert S N. destruct (pc 0 e) as [ps args] eqn:Ep. cbn [fst snd]. intros S N.
  destruct (existsb writes ps); [| reflexivity].
  assert (Hs : geval G rho e = match strv (geval G rho e) with Some s => Some (GS s) | None => None end).
  { unfold e. rewrite geval_prim. cbn [gevals]. destruct (geval G rho x) as [vx|] eqn:Ex; [| reflexivity].
    destruct (geval G rho y) as [vy|] eqn:Ey; [| reflexivity].
    cbv beta iota. rewrite concat_sem. destruct vx; destruct vy; reflexivity. }
  rewrite Hs. rewrite geval_prim. cbn [gevals geval]. destruct (gevals G rho args) as [vs|] eqn:V.
  - cbv beta iota. rewrite append_sem. rewrite <- (S [] [] vs eq_refl eq_refl). rewrite app_nil_r. cbn [app].
    destruct (render vs ps); reflexivity.
  - rewrite (N eq_refl). reflexivity.
Qed.

(** ** [join] of a map, as an appending loop *)

(** Under the loop's two binders and the element's: [h]'s element stays
    local 0, its accumulator (which it does not read) is anything, and its
    outer locals move up by 2 (past the index and the array). *)
Definition jf (i : nat) : nat := if Nat.ltb i 2 then i else i + 2.

(** The element's text, appended to the accumulator (local 2). *)
Definition jbody (h : ge) : ge :=
  match app_parts h with
  | Some (ps, args) =>
      if forallb (pok (length args)) ps then XPrim (PAppend ps) (XVar 2 :: map (ren jf) args)
      else XPrim (PAppend [RStr 0]) [XVar 2; ren jf h]
  | None => XPrim (PAppend [RStr 0]) [XVar 2; ren jf h]
  end.

Definition len_minus_1_minus (arr k : ge) : ge :=
  XPrim (PBin OSub) [XPrim (PBin OSub) [XPrim PLen [arr]; XConst (GI 1)]; k].

Definition jstep (h : ge) : ge := XLet (XPrim PGet [XVar 2; len_minus_1_minus (XVar 2) (XVar 0)]) (jbody h).

Definition join_loop (l h : ge) : ge :=
  XLet (XPrim PArr [l]) (XRange (XConst (GI 0)) (XPrim PLen [XVar 0]) (XConst (GS EmptyString)) (jstep h)).

Definition join_rw (e : ge) : ge :=
  match join_parts e with
  | Some (l, h) => if uses 1 h then e else join_loop l h
  | None => e
  end.

(** The element's text, whatever the accumulator. *)
Definition htext (G rho : list gv) (h : ge) (x : gv) (s : string) : Prop :=
  forall d, geval G (x :: d :: rho) h = Some (GS s).

Lemma agree_jf : forall h rho x d k acc arr, uses 1 h = false ->
  agree h jf (x :: d :: rho) (x :: k :: acc :: arr :: rho).
Proof.
  intros h rho x d k acc arr Hu [|[|i]] Hi; try reflexivity.
  - rewrite Hu in Hi. discriminate.
  - unfold jf. cbn [Nat.ltb Nat.leb]. replace (S (S i) + 2) with (S (S (S (S i)))) by lia. reflexivity.
Qed.

Lemma uses_any : forall h d d' G rho x, uses 1 h = false -> geval G (x :: d :: rho) h = geval G (x :: d' :: rho) h.
Proof.
  intros h d d' G rho x Hu.
  rewrite <- (geval_ren h (fun i => i) G (x :: d :: rho) (x :: d :: rho)) by (intros i _; reflexivity).
  apply geval_ren. intros [|[|i]] Hi; try reflexivity. rewrite Hu in Hi. discriminate.
Qed.

Lemma jbody_ok : forall h G rho x k acc arr w, uses 1 h = false ->
  geval G (x :: k :: GS acc :: arr :: rho) (jbody h) = Some w ->
  exists t, w = GS (String.append acc t) /\ htext G rho h x t.
Proof.
  intros h G rho x k acc arr w Hu H.
  assert (R : forall e, (forall i, uses i e = true -> uses i h = true) ->
                geval G (x :: k :: GS acc :: arr :: rho) (ren jf e) = geval G (x :: GU :: rho) e).
  { intros e Se. apply geval_ren. eapply agree_sub; [exact Se |]. apply agree_jf; assumption. }
  assert (Gen : geval G (x :: k :: GS acc :: arr :: rho) (XPrim (PAppend [RStr 0]) [XVar 2; ren jf h]) = Some w ->
                exists t, w = GS (String.append acc t) /\ htext G rho h x t).
  { intros H1. destruct (geval G (x :: GU :: rho) h) as [v|] eqn:Ev.
    - rewrite (prim2_eval G (x :: k :: GS acc :: arr :: rho) (PAppend [RStr 0]) (XVar 2) (ren jf h) (GS acc) v eq_refl) in H1 by (rewrite (R h (fun i Hi => Hi)); exact Ev).
      rewrite append_sem in H1. destruct v; cbn [render piece nth_error] in H1; try discriminate.
      injection H1 as <-. rewrite append_nil_r. exists s. split; [reflexivity |].
      intros d. rewrite (uses_any h d GU G rho x Hu). exact Ev.
    - rewrite geval_prim in H1. cbn [gevals geval nth_error] in H1. rewrite (R h (fun i Hi => Hi)), Ev in H1.
      discriminate. }
  unfold jbody in H. destruct (app_parts h) as [[ps args]|] eqn:Eh; [| apply Gen; exact H].
  destruct (forallb (pok (length args)) ps) eqn:Hok; [| apply Gen; exact H].
  pose proof (app_parts_ok _ _ _ Eh) as Eq.
  assert (Ea : gevals G (x :: k :: GS acc :: arr :: rho) (map (ren jf) args) = gevals G (x :: GU :: rho) args).
  { assert (Sub : forall i, existsb (uses i) args = true -> uses i h = true).
    { intros i Hi. rewrite Eq. cbn [uses existsb]. exact Hi. }
    clear H Hok Eh Eq. induction args as [|e l IH]; [reflexivity |].
    cbn [map gevals]. rewrite (R e) by (intros i Hi; apply Sub; cbn [existsb]; rewrite Hi; reflexivity).
    rewrite IH by (intros i Hi; apply Sub; cbn [existsb]; rewrite Hi, orb_true_r; reflexivity). reflexivity. }
  rewrite geval_prim in H. cbn [gevals geval nth_error] in H. rewrite Ea in H.
  destruct (gevals G (x :: GU :: rho) args) as [vs|] eqn:V; [| discriminate].
  cbv beta iota in H. rewrite append_sem in H. destruct (render vs ps) as [t|] eqn:Rt; [| discriminate].
  injection H as <-. exists t. split; [reflexivity |].
  intros d. rewrite (uses_any _ d GU G rho x Hu). rewrite Eq, geval_prim. cbn [gevals geval]. rewrite V.
  cbv beta iota. rewrite append_sem, Rt. reflexivity.
Qed.

Lemma in_range_nat : forall n, in_range (Z.of_nat n) = true -> (Z.of_nat n <= int_max)%Z.
Proof. intros n H. unfold in_range in H. apply andb_true_iff in H as [_ H]. apply Z.leb_le in H. exact H. Qed.

Lemma in_range_between : forall z, (int_min <= z <= int_max)%Z -> in_range z = true.
Proof. intros z [A B]. unfold in_range. apply andb_true_iff. split; apply Z.leb_le; assumption. Qed.

Lemma sub_sem : forall a b, in_range (a - b) = true ->
  prim_sem (PBin OSub) [GI a; GI b] = Some (GI (a - b)).
Proof. intros a b H. cbn. rewrite H. reflexivity. Qed.

Lemma len_sem : forall xs, prim_sem PLen [GA xs] =
  if in_range (Z.of_nat (length xs)) then Some (GI (Z.of_nat (length xs))) else None.
Proof. reflexivity. Qed.

Lemma get_sem : forall xs i, prim_sem PGet [GA xs; GI i] = if Z.leb 0 i then nth_error xs (Z.to_nat i) else None.
Proof. reflexivity. Qed.

(** The element the loop reads at round [m]: element [m]. *)
Lemma idx_ok : forall G rho xs m acc, in_range (Z.of_nat (length xs)) = true -> m < length xs ->
  geval G (GI (Z.of_nat (length xs) - Z.of_nat (S m)) :: acc :: GA xs :: rho)
    (XPrim PGet [XVar 2; len_minus_1_minus (XVar 2) (XVar 0)]) = nth_error xs m.
Proof.
  intros G rho xs m acc Hr Hm. pose proof (in_range_nat _ Hr) as Hmax.
  assert (Hb : (int_max = 4611686018427387903 /\ int_min = -4611686018427387904)%Z)
    by (unfold int_max, int_min; split; reflexivity).
  set (env := GI (Z.of_nat (length xs) - Z.of_nat (S m)) :: acc :: GA xs :: rho).
  assert (V0 : geval G env (XVar 0) = Some (GI (Z.of_nat (length xs) - Z.of_nat (S m)))) by reflexivity.
  assert (V2 : geval G env (XVar 2) = Some (GA xs)) by reflexivity.
  assert (L : geval G env (XPrim PLen [XVar 2]) = Some (GI (Z.of_nat (length xs)))).
  { rewrite (prim1_eval _ _ _ _ _ V2), len_sem, Hr. reflexivity. }
  assert (E1 : in_range (Z.of_nat (length xs) - 1) = true)
    by (apply in_range_between; lia).
  assert (S1 : geval G env (XPrim (PBin OSub) [XPrim PLen [XVar 2]; XConst (GI 1)]) = Some (GI (Z.of_nat (length xs) - 1))).
  { rewrite (prim2_eval G env (PBin OSub) (XPrim PLen [XVar 2]) (XConst (GI 1)) _ (GI 1) L eq_refl). exact (sub_sem _ _ E1). }
  assert (E2 : in_range (Z.of_nat (length xs) - 1 - (Z.of_nat (length xs) - Z.of_nat (S m))) = true)
    by (apply in_range_between; lia).
  assert (S2 : geval G env (len_minus_1_minus (XVar 2) (XVar 0)) =
               Some (GI (Z.of_nat (length xs) - 1 - (Z.of_nat (length xs) - Z.of_nat (S m))))).
  { unfold len_minus_1_minus. rewrite (prim2_eval _ _ _ _ _ _ _ S1 V0). exact (sub_sem _ _ E2). }
  rewrite (prim2_eval _ _ _ _ _ _ _ V2 S2), get_sem.
  replace (Z.of_nat (length xs) - 1 - (Z.of_nat (length xs) - Z.of_nat (S m)))%Z with (Z.of_nat m) by lia.
  destruct (Z.leb_spec 0 (Z.of_nat m)) as [_|]; [| lia]. rewrite Nat2Z.id. reflexivity.
Qed.

Lemma firstn_snoc : forall (l : list gv) m x, nth_error l m = Some x -> firstn (S m) l = firstn m l ++ [x].
Proof.
  intros l m. revert l. induction m as [|m IH]; intros [|y l] x H; cbn in H; try discriminate.
  - injection H as ->. reflexivity.
  - change (firstn (S (S m)) (y :: l)) with (y :: firstn (S m) l). rewrite (IH l x H). reflexivity.
Qed.

(** The loop, [m] rounds in: the texts of the first [m] elements, appended. *)
Lemma loop_ok : forall G rho h xs m v, uses 1 h = false -> in_range (Z.of_nat (length xs)) = true -> m <= length xs ->
  range_go G (GA xs :: rho) (jstep h) (Z.of_nat (length xs)) (GS EmptyString) m = Some v ->
  exists ss, Forall2 (htext G rho h) (firstn m xs) ss /\ v = GS (fold_right String.append EmptyString ss).
Proof.
  intros G rho h xs m. induction m as [|m IH]; intros v Hu Hr Hm H.
  - cbn in H. injection H as <-. exists []. split; [constructor | reflexivity].
  - cbn [range_go] in H.
    destruct (range_go G (GA xs :: rho) (jstep h) (Z.of_nat (length xs)) (GS EmptyString) m) as [acc|] eqn:Ea;
      [| discriminate].
    destruct (IH acc Hu Hr ltac:(lia) eq_refl) as [ss [F ->]].
    destruct (nth_error xs m) as [x|] eqn:Ex; [| apply nth_error_None in Ex; lia].
    pose proof (idx_ok G rho xs m (GS (fold_right String.append EmptyString ss)) Hr ltac:(lia)) as Ix.
    rewrite Ex in Ix. unfold jstep in H. rewrite (let_some _ _ _ _ _ Ix) in H.
    destruct (jbody_ok h G rho x _ _ _ v Hu H) as [t [-> Ht]].
    exists (ss ++ [t]). rewrite (firstn_snoc xs m x Ex). split.
    + apply Forall2_app; [exact F | constructor; [exact Ht | constructor]].
    + rewrite fold_append_snoc. reflexivity.
Qed.

Lemma decs_strs : forall ss, decs (map GS ss) = Some (map VStr ss).
Proof. induction ss as [|s ss IH]; [reflexivity |]. unfold decs in *. cbn. rewrite IH. reflexivity. Qed.

Lemma strs_list : forall ss, strs_of (list_to_value (map VStr ss)) = Some ss.
Proof. induction ss as [|s ss IH]; [reflexivity |]. cbn. rewrite IH. reflexivity. Qed.

Lemma join_sem : forall ss, prim_sem (PUn OJoin) [GL (map GS ss)] = Some (GS (fold_right String.append EmptyString ss)).
Proof.
  intros ss. cbn [prim_sem]. rewrite dec_gl, decs_strs. cbn [eval_unop]. rewrite strs_list.
  cbn [enc]. rewrite concat_fold. reflexivity.
Qed.

Lemma fold_map_ok : forall G rho h xs ss, Forall2 (htext G rho h) xs ss ->
  foldr_go G rho (XCons h (XVar 1)) (GL []) xs = Some (GL (map GS ss)).
Proof.
  intros G rho h xs ss F. induction F as [|x s xs ss Hx F IH]; [reflexivity |].
  cbn [foldr_go]. rewrite IH. cbn [geval nth_error]. rewrite (Hx (GL (map GS ss))). reflexivity.
Qed.

Theorem join_ok : forall G rho e v, geval G rho (join_rw e) = Some v -> geval G rho e = Some v.
Proof.
  intros G rho e v H. unfold join_rw in H.
  destruct (join_parts e) as [[l h]|] eqn:Ej; [| exact H].
  destruct (uses 1 h) eqn:Hu; [exact H |].
  rewrite (join_parts_ok _ _ _ Ej). unfold join_loop in H.
  destruct (geval G rho l) as [vl|] eqn:El; [| rewrite (let_none _ _ _ _ (prim1_none _ _ _ _ El)) in H; discriminate].
  pose proof (prim1_eval G rho PArr l vl El) as A.
  destruct vl as [| | | | | | | xs | | |]; cbn [prim_sem] in A; try (rewrite (let_none _ _ _ _ A) in H; discriminate).
  rewrite (let_some _ _ _ _ _ A) in H.
  pose proof (prim1_eval G (GA xs :: rho) PLen (XVar 0) (GA xs) eq_refl) as Lh. rewrite len_sem in Lh.
  revert Lh. destruct (in_range (Z.of_nat (length xs))) eqn:Hr; intros Lh;
    [| rewrite (range_hi_none _ _ _ _ _ _ Lh) in H; discriminate].
  rewrite (range_some G (GA xs :: rho) (XConst (GI 0)) (XPrim PLen [XVar 0]) (XConst (GS EmptyString)) (jstep h)
    0 _ (GS EmptyString) eq_refl Lh eq_refl) in H. rewrite Z.sub_0_r, Nat2Z.id in H.
  destruct (loop_ok G rho h xs (length xs) v Hu Hr (le_n _) H) as [ss [F ->]].
  rewrite firstn_all in F.
  rewrite (prim1_eval G rho (PUn OJoin) _ (GL (map GS ss))); [apply join_sem |].
  rewrite geval_foldr, El. exact (fold_map_ok G rho h xs ss F).
Qed.

(** ** A loop as the rest of a chain: its seed

    [p ++ loop ++ s], where [loop] appends to an accumulator that starts at
    [""] (the [join] loop above), becomes the loop started at [p], then
    [s] appended: the text the loop wrote is not copied again. *)

Lemma geval_irrel : forall G e rho rho', (forall i, uses i e = true -> nth_error rho' i = nth_error rho i) ->
  geval G rho' e = geval G rho e.
Proof.
  intros G e rho rho' A.
  rewrite <- (geval_ren e (fun i => i) G rho' rho') by (intros i _; reflexivity).
  apply geval_ren. exact A.
Qed.

Lemma gevals_irrel : forall G es rho rho', (forall i, existsb (uses i) es = true -> nth_error rho' i = nth_error rho i) ->
  gevals G rho' es = gevals G rho es.
Proof.
  intros G es rho rho' A. induction es as [|e es IH]; [reflexivity |]. cbn [gevals].
  rewrite (geval_irrel G e rho rho') by (intros i Hi; apply A; cbn [existsb]; rewrite Hi; reflexivity).
  rewrite IH by (intros i Hi; apply A; cbn [existsb]; rewrite Hi, orb_true_r; reflexivity). reflexivity.
Qed.

(** A loop body (index 0, accumulator 1) that binds a value it computes
    without the accumulator, then appends to the accumulator, reading it
    nowhere else. *)
Definition abody_parts (b : ge) : option (ge * list rpiece * list ge) :=
  match b with XLet g (XPrim (PAppend ps) (XVar 2 :: args)) => Some (g, ps, args) | _ => None end.

Lemma abody_parts_ok : forall b g ps args, abody_parts b = Some (g, ps, args) ->
  b = XLet g (XPrim (PAppend ps) (XVar 2 :: args)).
Proof.
  intros b g ps args H. unfold abody_parts in H.
  repeat match type of H with
  | context [match ?x with _ => _ end] => is_var x; destruct x; try discriminate
  end.
  injection H as <- <- <-. reflexivity.
Qed.

Definition abody (b : ge) : bool :=
  match abody_parts b with
  | Some (g, _, args) => negb (uses 1 g) && negb (existsb (uses 2) args)
  | None => false
  end.

(** Such a body's text does not depend on the accumulator. *)
Lemma abody_eq : forall G b k a rest, abody b = true ->
  geval G (k :: GS a :: rest) b =
  match geval G (k :: GS EmptyString :: rest) b with Some (GS t) => Some (GS (String.append a t)) | _ => None end.
Proof.
  intros G b k a rest Hb. unfold abody in Hb.
  destruct (abody_parts b) as [[[g ps] args]|] eqn:E; [| discriminate].
  rewrite (abody_parts_ok _ _ _ _ E). apply andb_true_iff in Hb as [Hg Ha]. apply negb_true_iff in Hg, Ha.
  assert (Eg : geval G (k :: GS a :: rest) g = geval G (k :: GS EmptyString :: rest) g).
  { apply geval_irrel. intros [|[|i]] Hi; try reflexivity. rewrite Hg in Hi. discriminate. }
  destruct (geval G (k :: GS EmptyString :: rest) g) as [x|] eqn:Ex;
    [| rewrite (let_none _ _ _ _ Ex), (let_none _ _ _ _ Eg); reflexivity].
  rewrite (let_some _ _ _ _ _ Ex), (let_some _ _ _ _ _ Eg).
  assert (Ea : gevals G (x :: k :: GS a :: rest) args = gevals G (x :: k :: GS EmptyString :: rest) args).
  { apply gevals_irrel. intros [|[|[|i]]] Hi; try reflexivity. rewrite Ha in Hi. discriminate. }
  rewrite !geval_prim. cbn [gevals geval nth_error]. rewrite Ea.
  destruct (gevals G (x :: k :: GS EmptyString :: rest) args) as [vs|]; [| reflexivity].
  cbv beta iota. rewrite !append_sem. destruct (render vs ps); reflexivity.
Qed.

Lemma seed_go : forall G rho b hh p m v, abody b = true -> range_go G rho b hh (GS p) m = Some v ->
  exists t, v = GS (String.append p t) /\ range_go G rho b hh (GS EmptyString) m = Some (GS t).
Proof.
  intros G rho b hh p m v Hb. revert v. induction m as [|m IH]; intros v H.
  - cbn in H. injection H as <-. exists EmptyString. rewrite append_nil_r. split; reflexivity.
  - cbn [range_go] in H |- *. destruct (range_go G rho b hh (GS p) m) as [acc|] eqn:Ea; [| discriminate].
    destruct (IH acc eq_refl) as [t1 [-> E1]]. rewrite E1.
    rewrite (abody_eq G b _ (String.append p t1) rho Hb) in H. rewrite (abody_eq G b _ t1 rho Hb).
    destruct (geval G (GI (hh - Z.of_nat (S m)) :: GS EmptyString :: rho) b) as [[| | | t | | | | | | |]|];
      cbv beta iota in H; try discriminate.
    injection H as <-. exists (String.append t1 t). rewrite append_assoc. split; reflexivity.
Qed.

Lemma seed_range : forall G rho lo hi b p v, abody b = true ->
  geval G rho (XRange lo hi (XConst (GS p)) b) = Some v ->
  exists t, v = GS (String.append p t) /\ geval G rho (XRange lo hi (XConst (GS EmptyString)) b) = Some (GS t).
Proof.
  intros G rho lo hi b p v Hb H. rewrite geval_range in H |- *. cbn [geval] in H |- *.
  destruct (geval G rho lo) as [[| | l | | | | | | | |]|]; try discriminate.
  destruct (geval G rho hi) as [[| | h | | | | | | | |]|]; try discriminate.
  exact (seed_go _ _ _ _ _ _ _ Hb H).
Qed.

(** The loop [J] started at [p] instead of [""]. *)
Definition seed_r (R : ge) (p : string) : option ge :=
  match R with
  | XRange lo hi (XConst (GS EmptyString)) b => if abody b then Some (XRange lo hi (XConst (GS p)) b) else None
  | _ => None
  end.

Definition seed (J : ge) (p : string) : option ge :=
  match J with
  | XLet a R => option_map (XLet a) (seed_r R p)
  | _ => seed_r J p
  end.

Lemma seed_r_ok : forall G rho R p R' v, seed_r R p = Some R' -> geval G rho R' = Some v ->
  exists t, v = GS (String.append p t) /\ geval G rho R = Some (GS t).
Proof.
  intros G rho R p R' v H Hv. unfold seed_r in H.
  repeat match type of H with
  | context [match ?x with _ => _ end] => is_var x; destruct x; try discriminate
  end.
  match type of H with context [abody ?b] => destruct (abody b) eqn:Hb end; [| discriminate].
  injection H as <-. exact (seed_range _ _ _ _ _ _ _ Hb Hv).
Qed.

Lemma seed_ok : forall G rho J p J' v, seed J p = Some J' -> geval G rho J' = Some v ->
  exists t, v = GS (String.append p t) /\ geval G rho J = Some (GS t).
Proof.
  intros G rho J p J' v H Hv. destruct J; try exact (seed_r_ok _ _ _ _ _ _ H Hv).
  cbn [seed] in H. destruct (seed_r J2 p) as [R'|] eqn:E; [| discriminate]. injection H as <-.
  cbn [geval] in Hv |- *. destruct (geval G rho J1) as [w|]; [| discriminate]. exact (seed_r_ok _ _ _ _ _ _ E Hv).
Qed.

Definition pge1 (p : rpiece) : bool :=
  match p with RLit _ => true | RStr a | RShow a | REsc a | RIf a _ _ => Nat.ltb 0 a end.

Definition unshiftp (p : rpiece) : rpiece :=
  match p with
  | RLit s => RLit s
  | RStr a => RStr (pred a)
  | RShow a => RShow (pred a)
  | REsc a => REsc (pred a)
  | RIf a t e => RIf (pred a) t e
  end.

Lemma unshift_ok : forall ps, forallb pge1 ps = true -> map (shiftp 1) (map unshiftp ps) = ps.
Proof.
  induction ps as [|p ps IH]; intros H; [reflexivity |]. cbn [forallb] in H. apply andb_true_iff in H as [Hp H].
  cbn [map]. rewrite (IH H). f_equal.
  destruct p as [s | a | a | a | a t e]; cbn [pge1] in Hp; try reflexivity;
    (destruct a; [discriminate | reflexivity]).
Qed.

(** A chain is the string its pieces render. *)
Lemma concat_strv : forall G rho x y, geval G rho (XPrim (PBin OConcat) [x; y]) =
  match strv (geval G rho (XPrim (PBin OConcat) [x; y])) with Some s => Some (GS s) | None => None end.
Proof.
  intros G rho x y. rewrite geval_prim. cbn [gevals]. destruct (geval G rho x) as [vx|] eqn:Ex; [| reflexivity].
  destruct (geval G rho y) as [vy|] eqn:Ey; [| reflexivity].
  cbv beta iota. rewrite concat_sem. destruct vx; destruct vy; reflexivity.
Qed.

(** A chain that starts with a constant and then an expression. *)
Definition seed_parts (ps : list rpiece) (args : list ge) : option (string * list rpiece * ge * list ge) :=
  match ps, args with RLit p :: RStr O :: rest, J :: args' => Some (p, rest, J, args') | _, _ => None end.

Lemma seed_parts_ok : forall ps args p rest J args', seed_parts ps args = Some (p, rest, J, args') ->
  ps = RLit p :: RStr 0 :: rest /\ args = J :: args'.
Proof.
  intros ps args p rest J args' H. unfold seed_parts in H.
  repeat match type of H with
  | context [match ?x with _ => _ end] => is_var x; destruct x; try discriminate
  end.
  injection H as <- <- <- <-. split; reflexivity.
Qed.

Definition seed_rw (e : ge) : option ge :=
  let (ps, args0) := pc 0 e in
  match seed_parts ps args0 with
  | Some (p, rest, J, args) =>
      match seed J p with
      | Some J' =>
          if forallb pge1 rest && forallb (pok (length args)) (map unshiftp rest)
          then Some (XPrim (PAppend (map unshiftp rest)) (J' :: args)) else None
      | None => None
      end
  | None => None
  end.

Theorem seed_rw_ok : forall G rho x y e' v, seed_rw (XPrim (PBin OConcat) [x; y]) = Some e' ->
  geval G rho e' = Some v -> geval G rho (XPrim (PBin OConcat) [x; y]) = Some v.
Proof.
  intros G rho x y e' v H Hv. set (e := XPrim (PBin OConcat) [x; y]) in *. unfold seed_rw in H.
  destruct (pc_ok e 0 G rho) as [S _]. revert S H. destruct (pc 0 e) as [ps args0] eqn:Ep. cbn [fst snd]. intros S H.
  destruct (seed_parts ps args0) as [[[[s rest] J] args]|] eqn:Sp; [| discriminate].
  destruct (seed_parts_ok _ _ _ _ _ _ Sp) as [-> ->].
  destruct (seed J s) as [J'|] eqn:Es; [| discriminate].
  destruct (forallb pge1 rest && forallb (pok (length args)) (map unshiftp rest)) eqn:Hc; [| discriminate].
  apply andb_true_iff in Hc as [H1 H2]. injection H as <-.
  rewrite geval_prim in Hv. cbn [gevals] in Hv.
  destruct (geval G rho J') as [vJ|] eqn:EJ'; cbv beta iota in Hv; [| discriminate].
  destruct (seed_ok _ _ _ _ _ _ Es EJ') as [t [-> EJ]].
  destruct (gevals G rho args) as [vs|] eqn:Vs; cbv beta iota in Hv; [| discriminate].
  rewrite append_sem in Hv. destruct (render vs (map unshiftp rest)) as [r|] eqn:Rr; [| discriminate].
  injection Hv as <-.
  assert (Rr' : render (GS t :: vs) rest = Some r).
  { rewrite <- (unshift_ok rest H1).
    pose proof (render_shift [GS t] vs [] (map unshiftp rest)) as RS. rewrite app_nil_r in RS. cbn [app length] in RS.
    rewrite RS by (rewrite (gevals_length _ _ _ _ Vs); exact H2). exact Rr. }
  specialize (S [] [] (GS t :: vs) eq_refl). cbn [gevals] in S. rewrite EJ, Vs in S. specialize (S eq_refl).
  rewrite app_nil_r in S. cbn [app render piece nth_error] in S. rewrite Rr' in S. cbv beta iota in S.
  unfold e in S |- *. rewrite concat_strv, <- S. rewrite append_assoc. reflexivity.
Qed.

(** ** Emitting in front of an accumulator: foldr/build (rewrites 3-4, part (i))

    The code GirGen makes for a rule's body puts the rule's rows in front
    of an accumulator: each round of a scan conses its rows onto what the
    rounds after it made ([XRange] evaluates its body from the last index
    down). [bsub c k e] checks that [e], with the accumulator at local [k],
    has that shape: [XVar k], [XCons h (XVar k)], [XIf], [XLet], [XWith]
    passing local [k] through at one position, [XRange lo hi (XVar k) b]
    with [b] of the shape at local 1, reading the accumulator nowhere else.
    And it replaces each emission [XCons h (XVar k)] by the step [c] of a
    right fold over the emitted rows, [c] seeing exactly the row as local 0
    and the accumulator as local 1. [bsub_ok]: [e] puts a list [E] of rows
    in front of any list, the same [E] whatever the list, and the
    substituted expression is the right fold of [c] over [E] ([foldc]).
    [bfuse_ok]: so a right fold over [XWith [XNil] e] (how GirGen wraps a
    rule's rows) is [e] with the fold's step in place of its emissions (the
    foldr/build fusion: no list is built). *)

(** All the locals [e] reads are below [n]. *)
Fixpoint fvl (n : nat) (e : ge) {struct e} : bool :=
  match e with
  | XVar i => Nat.ltb i n
  | XGlob _ | XConst _ | XNil | XBail => true
  | XLet a b => fvl n a && fvl (S n) b
  | XWith es _ => forallb (fvl n) es
  | XIf a b c => fvl n a && fvl n b && fvl n c
  | XTup es | XPrim _ es => forallb (fvl n) es
  | XProj _ _ a | XInl a | XInr a => fvl n a
  | XCase a l r => fvl n a && fvl (S n) l && fvl (S n) r
  | XCons a b | XGLet a b => fvl n a && fvl n b
  | XFoldR l i b => fvl n l && fvl n i && fvl (S (S n)) b
  | XRange lo hi i b => fvl n lo && fvl n hi && fvl n i && fvl (S (S n)) b
  | XWhile m s c b => fvl n m && fvl n s && fvl (S n) c && fvl (S n) b
  | XMatchL l m c => fvl n l && fvl n m && fvl (S (S n)) c
  end.

Lemma fvl_list : forall es n i, Forall (fun e => forall n i, fvl n e = true -> n <= i -> uses i e = false) es ->
  forallb (fvl n) es = true -> n <= i -> existsb (uses i) es = false.
Proof.
  intros es n i F. induction F as [|e es He F IH]; intros H L; [reflexivity |].
  cbn [forallb existsb] in H |- *. apply andb_true_iff in H as [H1 H2].
  rewrite (He n i H1 L). exact (IH H2 L).
Qed.

Lemma fvl_uses : forall e n i, fvl n e = true -> n <= i -> uses i e = false.
Proof.
  induction e as [ j | j | c | a b IHa IHb | es b IHes IHb | c a b IHc IHa IHb | es IHes | m j a IHa | a IHa | a IHa
                 | a l r IHa IHl IHr | | h t IHh IHt | l i0 b IHl IHi IHb | lo hi i0 b IHlo IHhi IHi IHb
                 | m s c b IHm IHs IHc IHb | a b IHa IHb | l m c IHl IHm IHc | p es IHes | ] using fge_ind;
    intros n i H L; cbn [fvl uses] in H |- *; try reflexivity;
    repeat match goal with Hx : _ && _ = true |- _ => apply andb_true_iff in Hx as [? ?] end;
    try (apply fvl_list with n; assumption);
    repeat match goal with
    | IH : forall n i, fvl n ?x = true -> _ -> uses i ?x = false, Hx : fvl ?m ?x = true |- context [uses ?j ?x] =>
        rewrite (IH m j Hx) by lia
    end; try reflexivity.
  apply Nat.ltb_lt in H. apply Nat.eqb_neq. lia.
Qed.

Lemma nth_mid : forall (pre post : list gv) a, nth_error (pre ++ a :: post) (length pre) = Some a.
Proof. induction pre as [|x pre IH]; intros; [reflexivity | exact (IH post a)]. Qed.

Lemma nth_upd : forall (pre post : list gv) a b i, i <> length pre ->
  nth_error (pre ++ a :: post) i = nth_error (pre ++ b :: post) i.
Proof.
  induction pre as [|x pre IH]; intros post a b i H.
  - destruct i; [cbn in H; lia | reflexivity].
  - destruct i; [reflexivity |]. cbn [app nth_error]. apply IH. cbn in H. lia.
Qed.

(** An expression that does not read local [length pre] does not see what is there. *)
Lemma geval_upd : forall G e pre post a b, uses (length pre) e = false ->
  geval G (pre ++ a :: post) e = geval G (pre ++ b :: post) e.
Proof.
  intros G e pre post a b U. apply geval_irrel. intros i Hi. symmetry. apply nth_upd.
  intros ->. rewrite U in Hi. discriminate.
Qed.

Lemma gevals_upd : forall G es pre post a b, existsb (uses (length pre)) es = false ->
  gevals G (pre ++ a :: post) es = gevals G (pre ++ b :: post) es.
Proof.
  intros G es pre post a b U. apply gevals_irrel. intros i Hi. symmetry. apply nth_upd.
  intros ->. rewrite U in Hi. discriminate.
Qed.

(** The one position of [es] that passes local [k] through (no other reads it). *)
Fixpoint wpos (k : nat) (es : list ge) : option nat :=
  match es with
  | [] => None
  | e :: r =>
      if uses k e then
        match e with
        | XVar i => if Nat.eqb i k && negb (existsb (uses k) r) then Some 0 else None
        | _ => None
        end
      else option_map S (wpos k r)
  end.

Lemma wpos_evals : forall G k es j pre post a vs, wpos k es = Some j -> length pre = k ->
  gevals G (pre ++ a :: post) es = Some vs ->
  exists pre' post', length pre' = j /\ forall b, gevals G (pre ++ b :: post) es = Some (pre' ++ b :: post').
Proof.
  intros G k es. induction es as [|e r IH]; intros j pre post a vs W L H; cbn [wpos] in W; [discriminate |].
  cbn [gevals] in H. destruct (uses k e) eqn:U.
  - destruct e; try discriminate. destruct (Nat.eqb i k && negb (existsb (uses k) r)) eqn:C; [| discriminate].
    injection W as <-. apply andb_true_iff in C as [C1 C2]. apply Nat.eqb_eq in C1. subst i.
    apply negb_true_iff in C2. rewrite <- L in C2.
    destruct (gevals G (pre ++ a :: post) r) as [vr|] eqn:Er; [| destruct (geval _ _ _); discriminate].
    exists [], vr. split; [reflexivity |]. intros b. cbn [gevals geval app]. rewrite <- L, nth_mid.
    rewrite (gevals_upd G r pre post b a C2), Er. reflexivity.
  - destruct (wpos k r) as [j'|] eqn:W'; [| discriminate]. injection W as <-.
    destruct (geval G (pre ++ a :: post) e) as [ve|] eqn:Ee; [| discriminate].
    destruct (gevals G (pre ++ a :: post) r) as [vr|] eqn:Er; [| discriminate].
    destruct (IH j' pre post a vr eq_refl L Er) as [p' [q' [Lp Hb]]].
    exists (ve :: p'), q'. split; [cbn; lia |]. intros b. cbn [gevals]. rewrite <- L in U.
    rewrite (geval_upd G e pre post b a U), Ee, Hb. reflexivity.
Qed.

(** The check of the shape, and the substitution of [c] for the emissions. *)
Fixpoint bsub (c : ge) (k : nat) (e : ge) {struct e} : option ge :=
  match e with
  | XVar i => if Nat.eqb i k then Some (XVar k) else None
  | XCons h (XVar i) => if Nat.eqb i k && negb (uses k h) then Some (XWith [h; XVar k] c) else None
  | XIf a b d =>
      if uses k a then None else
      match bsub c k b, bsub c k d with Some b', Some d' => Some (XIf a b' d') | _, _ => None end
  | XLet a b => if uses k a then None else match bsub c (S k) b with Some b' => Some (XLet a b') | None => None end
  | XWith es b =>
      match wpos k es with
      | Some j => match bsub c j b with Some b' => Some (XWith es b') | None => None end
      | None => None
      end
  | XRange lo hi (XVar i) b =>
      if Nat.eqb i k && negb (uses k lo) && negb (uses k hi) && negb (uses (S (S k)) b) then
        match bsub c 1 b with Some b' => Some (XRange lo hi (XVar k) b') | None => None end
      else None
  | _ => None
  end.

(** The right fold of the step [c] over [E], from [a]. *)
Fixpoint foldc (G : list gv) (c : ge) (E : list gv) (a : gv) : option gv :=
  match E with
  | [] => Some a
  | x :: E' => match foldc G c E' a with Some acc => geval G [x; acc] c | None => None end
  end.

Lemma foldc_app : forall G c E1 E2 a,
  foldc G c (E1 ++ E2) a = match foldc G c E2 a with Some x => foldc G c E1 x | None => None end.
Proof.
  intros G c E1 E2 a. induction E1 as [|x E1 IH]; cbn [app foldc].
  - destruct (foldc G c E2 a); reflexivity.
  - rewrite IH. destruct (foldc G c E2 a); reflexivity.
Qed.

Theorem bsub_ok : forall c e k e', bsub c k e = Some e' ->
  forall G pre post a r, length pre = k -> geval G (pre ++ a :: post) e' = Some r ->
  exists E, (forall l, geval G (pre ++ GL l :: post) e = Some (GL (E ++ l))) /\ foldc G c E a = Some r.
Proof.
  intros c e.
  induction e as [ i | i | cc | a0 b IHa IHb | es b IHes IHb | cd a0 b IHc IHa IHb | es IHes | n i a0 IHa | a0 IHa | a0 IHa
                 | a0 l0 r0 IHa IHl IHr | | h t IHh IHt | l0 i0 b IHl IHi IHb | lo hi i0 b IHlo IHhi IHi IHb
                 | n s cw b IHn IHs IHc IHb | a0 b IHa IHb | l0 n cm IHl IHn IHc | p es IHes | ] using fge_ind;
    intros k e' B G pre post acc r L H; cbn [bsub] in B; try discriminate.
  - (* the accumulator: nothing emitted *)
    destruct (Nat.eqb i k) eqn:Ei; [| discriminate]. apply Nat.eqb_eq in Ei. subst i. injection B as <-.
    cbn [geval] in H. rewrite <- L, nth_mid in H. injection H as <-. exists []. split; [| reflexivity].
    intros l. cbn [geval app]. rewrite <- L, nth_mid. reflexivity.
  - (* XLet *)
    destruct (uses k a0) eqn:Ua; [discriminate |]. destruct (bsub c (S k) b) as [b'|] eqn:Eb; [| discriminate].
    injection B as <-. rewrite <- L in Ua.
    destruct (geval G (pre ++ acc :: post) a0) as [va|] eqn:Ea; [| rewrite (let_none _ _ _ _ Ea) in H; discriminate].
    rewrite (let_some _ _ _ _ _ Ea) in H.
    destruct (IHb (S k) b' Eb G (va :: pre) post acc r (f_equal S L) H) as [E [HE HF]].
    exists E. split; [| exact HF]. intros l.
    rewrite (let_some G _ a0 b va); [exact (HE l) |]. rewrite (geval_upd G a0 pre post (GL l) acc Ua). exact Ea.
  - (* XWith *)
    destruct (wpos k es) as [j|] eqn:W; [| discriminate]. destruct (bsub c j b) as [b'|] eqn:Eb; [| discriminate].
    injection B as <-. rewrite geval_with in H.
    destruct (gevals G (pre ++ acc :: post) es) as [vs|] eqn:Es; [| discriminate].
    destruct (wpos_evals G k es j pre post acc vs W L Es) as [pre' [post' [Lp Hb]]].
    rewrite (Hb acc) in Es. injection Es as <-.
    destruct (IHb j b' Eb G pre' post' acc r Lp H) as [E [HE HF]]. exists E. split; [| exact HF].
    intros l. rewrite geval_with, (Hb (GL l)). exact (HE l).
  - (* XIf *)
    destruct (uses k cd) eqn:Uc; [discriminate |]. destruct (bsub c k a0) as [a'|] eqn:Ea; [| discriminate].
    destruct (bsub c k b) as [b'|] eqn:Eb; [| discriminate]. injection B as <-. rewrite <- L in Uc.
    cbn [geval] in H. destruct (geval G (pre ++ acc :: post) cd) as [vc|] eqn:Ec; [| discriminate].
    assert (Ec' : forall l, geval G (pre ++ GL l :: post) cd = Some vc)
      by (intros l; rewrite (geval_upd G cd pre post (GL l) acc Uc); exact Ec).
    destruct vc as [| [] | | | | | | | | |]; try discriminate.
    + destruct (IHa k a' Ea G pre post acc r L H) as [E [HE HF]]. exists E. split; [| exact HF].
      intros l. cbn [geval]. rewrite Ec'. exact (HE l).
    + destruct (IHb k b' Eb G pre post acc r L H) as [E [HE HF]]. exists E. split; [| exact HF].
      intros l. cbn [geval]. rewrite Ec'. exact (HE l).
  - (* an emission *)
    destruct t; try discriminate. destruct (Nat.eqb i k && negb (uses k h)) eqn:C; [| discriminate].
    injection B as <-. apply andb_true_iff in C as [C1 C2]. apply Nat.eqb_eq in C1. subst i.
    apply negb_true_iff in C2. rewrite <- L in C2.
    rewrite geval_with in H. cbn [gevals] in H.
    destruct (geval G (pre ++ acc :: post) h) as [vh|] eqn:Eh; [| discriminate].
    cbn [geval] in H. rewrite <- L, nth_mid in H. exists [vh]. split.
    + intros l. cbn [geval]. rewrite (geval_upd G h pre post (GL l) acc C2), Eh, <- L, nth_mid. reflexivity.
    + cbn [foldc]. exact H.
  - (* a scan *)
    destruct i0 as [iv | | | | | | | | | | | | | | | | | | | ]; try discriminate.
    destruct (Nat.eqb iv k && negb (uses k lo) && negb (uses k hi) && negb (uses (S (S k)) b)) eqn:C; [| discriminate].
    destruct (bsub c 1 b) as [b'|] eqn:Eb; [| discriminate]. injection B as <-.
    repeat rewrite andb_true_iff in C. destruct C as [[[C1 C2] C3] C4].
    apply Nat.eqb_eq in C1. subst iv. apply negb_true_iff in C2, C3, C4. rewrite <- L in C2, C3, C4.
    rewrite geval_range in H. cbn [geval] in H. rewrite <- L, nth_mid in H.
    destruct (geval G (pre ++ acc :: post) lo) as [[| | nl | | | | | | | |]|] eqn:Elo; try discriminate.
    destruct (geval G (pre ++ acc :: post) hi) as [[| | nh | | | | | | | |]|] eqn:Ehi; try discriminate.
    assert (RG : forall m r0, range_go G (pre ++ acc :: post) b' nh acc m = Some r0 ->
      exists E, (forall l, range_go G (pre ++ GL l :: post) b nh (GL l) m = Some (GL (E ++ l))) /\
        foldc G c E acc = Some r0).
    { induction m as [|m IHm]; intros r0 Hm.
      - cbn in Hm. injection Hm as <-. exists []. split; [intros l; reflexivity | reflexivity].
      - cbn [range_go] in Hm |- *.
        destruct (range_go G (pre ++ acc :: post) b' nh acc m) as [x|] eqn:Ex; [| discriminate].
        destruct (IHm x eq_refl) as [E1 [HE1 HF1]].
        destruct (IHb 1 b' Eb G [GI (nh - Z.of_nat (S m))] (pre ++ acc :: post) x r0 eq_refl Hm) as [E2 [HE2 HF2]].
        exists (E2 ++ E1). split.
        + intros l. rewrite (HE1 l). rewrite <- app_assoc.
          pose proof (geval_upd G b (GI (nh - Z.of_nat (S m)) :: GL (E1 ++ l) :: pre) post (GL l) acc C4) as U.
          cbn [app] in U. rewrite U. exact (HE2 (E1 ++ l)).
        + rewrite foldc_app, HF1. exact HF2. }
    destruct (RG _ _ H) as [E [HE HF]]. exists E. split; [| exact HF].
    intros l. rewrite geval_range. cbn [geval].
    rewrite (geval_upd G lo pre post (GL l) acc C2), Elo, (geval_upd G hi pre post (GL l) acc C3), Ehi, <- L, nth_mid.
    exact (HE l).
Qed.

Lemma foldc_foldr : forall G rho c a E, fvl 2 c = true -> foldr_go G rho c a E = foldc G c E a.
Proof.
  intros G rho c a E Fc. induction E as [|x E IH]; [reflexivity |]. cbn [foldr_go foldc]. rewrite IH.
  destruct (foldc G c E a) as [acc|]; [| reflexivity]. apply geval_irrel.
  intros [|[|i]] Hi; try reflexivity. rewrite (fvl_uses c 2 (S (S i)) Fc) in Hi by lia. discriminate.
Qed.

(** foldr/build: a right fold over the rows a rule's code emits, as the
    rule's code with the fold's step in place of its emissions. *)
Definition bfuse (l z c : ge) : option ge :=
  match l with
  | XWith [XNil] e => if fvl 2 c then match bsub c 0 e with Some e' => Some (XWith [z] e') | None => None end else None
  | _ => None
  end.

Theorem bfuse_ok : forall l z c e', bfuse l z c = Some e' ->
  forall G rho v, geval G rho e' = Some v -> geval G rho (XFoldR l z c) = Some v.
Proof.
  intros l z c e' B G rho v H. unfold bfuse in B.
  destruct l; try discriminate. destruct es as [|x [|? ?]]; try discriminate; [| destruct x; discriminate].
  destruct x; try discriminate.
  destruct (fvl 2 c) eqn:Fc; [| discriminate]. destruct (bsub c 0 l) as [e0|] eqn:Eb; [| discriminate].
  injection B as <-. rewrite geval_with in H. cbn [gevals] in H.
  destruct (geval G rho z) as [vz|] eqn:Ez; [| discriminate].
  destruct (bsub_ok c l 0 e0 Eb G [] [] vz v eq_refl H) as [E [HE HF]].
  specialize (HE []). rewrite app_nil_r in HE.
  rewrite geval_foldr, geval_with. cbn [gevals geval app] in HE |- *. rewrite HE, Ez.
  rewrite foldc_foldr by exact Fc. exact HF.
Qed.

Print Assumptions bsub_ok.
Print Assumptions bfuse_ok.

(** *** In increasing order: foldl/build

    A builder (a string the rows are appended to) needs the rows in the
    order of the list, first row first: a left fold. [rsub c k e] is
    [bsub] with every scan on the way to an emission turned around: the
    body of [XRange lo hi (XVar k) b] reads the index [(hi - 1) - (t - lo)]
    in round [t] (rounds run from [hi - 1] down), so the rounds see
    [lo, lo + 1, ...] and the emissions reach the step in list order
    ([rsub_ok]). *)

Definition sh2 : ge -> ge := ren (fun i => S (S i)).

Definition rix (lo hi : ge) : ge :=
  XPrim (PBin OSub) [XPrim (PBin OSub) [sh2 hi; XConst (GI 1)]; XPrim (PBin OSub) [XVar 0; sh2 lo]].

Fixpoint rsub (c : ge) (k : nat) (e : ge) {struct e} : option ge :=
  match e with
  | XVar i => if Nat.eqb i k then Some (XVar k) else None
  | XCons h (XVar i) => if Nat.eqb i k && negb (uses k h) then Some (XWith [h; XVar k] c) else None
  | XIf a b d =>
      if uses k a then None else
      match rsub c k b, rsub c k d with Some b', Some d' => Some (XIf a b' d') | _, _ => None end
  | XLet a b => if uses k a then None else match rsub c (S k) b with Some b' => Some (XLet a b') | None => None end
  | XWith es b =>
      match wpos k es with
      | Some j => match rsub c j b with Some b' => Some (XWith es b') | None => None end
      | None => None
      end
  | XRange lo hi (XVar i) b =>
      if Nat.eqb i k && negb (uses k lo) && negb (uses k hi) && negb (uses (S (S k)) b) then
        match rsub c 1 b with
        | Some b' => Some (XRange lo hi (XVar k) (XLet (rix lo hi) (ren (up S) b')))
        | None => None
        end
      else None
  | _ => None
  end.

(** The left fold of the step [c] over [E], from [a]. *)
Fixpoint foldlc (G : list gv) (c : ge) (E : list gv) (a : gv) : option gv :=
  match E with
  | [] => Some a
  | x :: E' => match geval G [x; a] c with Some a' => foldlc G c E' a' | None => None end
  end.

Lemma foldlc_app : forall G c E1 E2 a,
  foldlc G c (E1 ++ E2) a = match foldlc G c E1 a with Some x => foldlc G c E2 x | None => None end.
Proof.
  intros G c E1. induction E1 as [|x E1 IH]; intros E2 a; cbn [app foldlc]; [reflexivity |].
  destruct (geval G [x; a] c); [apply IH | reflexivity].
Qed.

Lemma sub_inv : forall a b v, prim_sem (PBin OSub) [GI a; GI b] = Some v -> v = GI (a - b).
Proof.
  intros a b v H. destruct (in_range (a - b)) eqn:E.
  - rewrite (sub_sem a b E) in H. injection H as <-. reflexivity.
  - cbn in H. rewrite E in H. discriminate.
Qed.

Lemma sh2_eval : forall G e x y rho, geval G (x :: y :: rho) (sh2 e) = geval G rho e.
Proof. intros. unfold sh2. apply geval_ren. intros i _. reflexivity. Qed.

Lemma skipn_nth : forall (Es : list (list gv)) j, j < length Es -> skipn j Es = nth j Es [] :: skipn (S j) Es.
Proof.
  induction Es as [|x Es IH]; intros j H; [cbn in H; lia |].
  destruct j; [reflexivity |]. cbn [skipn nth]. apply IH. cbn in H. lia.
Qed.

Theorem rsub_ok : forall c e k e', rsub c k e = Some e' ->
  forall G pre post a r, length pre = k -> geval G (pre ++ a :: post) e' = Some r ->
  exists E, (forall l, geval G (pre ++ GL l :: post) e = Some (GL (E ++ l))) /\ foldlc G c E a = Some r.
Proof.
  intros c e.
  induction e as [ i | i | cc | a0 b IHa IHb | es b IHes IHb | cd a0 b IHc IHa IHb | es IHes | n i a0 IHa | a0 IHa | a0 IHa
                 | a0 l0 r0 IHa IHl IHr | | h t IHh IHt | l0 i0 b IHl IHi IHb | lo hi i0 b IHlo IHhi IHi IHb
                 | n s cw b IHn IHs IHc IHb | a0 b IHa IHb | l0 n cm IHl IHn IHc | p es IHes | ] using fge_ind;
    intros k e' B G pre post acc r L H; cbn [rsub] in B; try discriminate.
  - destruct (Nat.eqb i k) eqn:Ei; [| discriminate]. apply Nat.eqb_eq in Ei. subst i. injection B as <-.
    cbn [geval] in H. rewrite <- L, nth_mid in H. injection H as <-. exists []. split; [| reflexivity].
    intros l. cbn [geval app]. rewrite <- L, nth_mid. reflexivity.
  - destruct (uses k a0) eqn:Ua; [discriminate |]. destruct (rsub c (S k) b) as [b'|] eqn:Eb; [| discriminate].
    injection B as <-. rewrite <- L in Ua.
    destruct (geval G (pre ++ acc :: post) a0) as [va|] eqn:Ea; [| rewrite (let_none _ _ _ _ Ea) in H; discriminate].
    rewrite (let_some _ _ _ _ _ Ea) in H.
    destruct (IHb (S k) b' Eb G (va :: pre) post acc r (f_equal S L) H) as [E [HE HF]].
    exists E. split; [| exact HF]. intros l.
    rewrite (let_some G _ a0 b va); [exact (HE l) |]. rewrite (geval_upd G a0 pre post (GL l) acc Ua). exact Ea.
  - destruct (wpos k es) as [j|] eqn:W; [| discriminate]. destruct (rsub c j b) as [b'|] eqn:Eb; [| discriminate].
    injection B as <-. rewrite geval_with in H.
    destruct (gevals G (pre ++ acc :: post) es) as [vs|] eqn:Es; [| discriminate].
    destruct (wpos_evals G k es j pre post acc vs W L Es) as [pre' [post' [Lp Hb]]].
    rewrite (Hb acc) in Es. injection Es as <-.
    destruct (IHb j b' Eb G pre' post' acc r Lp H) as [E [HE HF]]. exists E. split; [| exact HF].
    intros l. rewrite geval_with, (Hb (GL l)). exact (HE l).
  - destruct (uses k cd) eqn:Uc; [discriminate |]. destruct (rsub c k a0) as [a'|] eqn:Ea; [| discriminate].
    destruct (rsub c k b) as [b'|] eqn:Eb; [| discriminate]. injection B as <-. rewrite <- L in Uc.
    cbn [geval] in H. destruct (geval G (pre ++ acc :: post) cd) as [vc|] eqn:Ec; [| discriminate].
    assert (Ec' : forall l, geval G (pre ++ GL l :: post) cd = Some vc)
      by (intros l; rewrite (geval_upd G cd pre post (GL l) acc Uc); exact Ec).
    destruct vc as [| [] | | | | | | | | |]; try discriminate.
    + destruct (IHa k a' Ea G pre post acc r L H) as [E [HE HF]]. exists E. split; [| exact HF].
      intros l. cbn [geval]. rewrite Ec'. exact (HE l).
    + destruct (IHb k b' Eb G pre post acc r L H) as [E [HE HF]]. exists E. split; [| exact HF].
      intros l. cbn [geval]. rewrite Ec'. exact (HE l).
  - destruct t; try discriminate. destruct (Nat.eqb i k && negb (uses k h)) eqn:C; [| discriminate].
    injection B as <-. apply andb_true_iff in C as [C1 C2]. apply Nat.eqb_eq in C1. subst i.
    apply negb_true_iff in C2. rewrite <- L in C2.
    rewrite geval_with in H. cbn [gevals] in H.
    destruct (geval G (pre ++ acc :: post) h) as [vh|] eqn:Eh; [| discriminate].
    cbn [geval] in H. rewrite <- L, nth_mid in H. exists [vh]. split.
    + intros l. cbn [geval]. rewrite (geval_upd G h pre post (GL l) acc C2), Eh, <- L, nth_mid. reflexivity.
    + cbn [foldlc]. rewrite H. reflexivity.
  - destruct i0 as [iv | | | | | | | | | | | | | | | | | | | ]; try discriminate.
    destruct (Nat.eqb iv k && negb (uses k lo) && negb (uses k hi) && negb (uses (S (S k)) b)) eqn:C; [| discriminate].
    destruct (rsub c 1 b) as [b'|] eqn:Eb; [| discriminate]. injection B as <-.
    repeat rewrite andb_true_iff in C. destruct C as [[[C1 C2] C3] C4].
    apply Nat.eqb_eq in C1. subst iv. apply negb_true_iff in C2, C3, C4. rewrite <- L in C2, C3, C4.
    rewrite geval_range in H. cbn [geval] in H. rewrite <- L, nth_mid in H.
    destruct (geval G (pre ++ acc :: post) lo) as [[| | nl | | | | | | | |]|] eqn:Elo; try discriminate.
    destruct (geval G (pre ++ acc :: post) hi) as [[| | nh | | | | | | | |]|] eqn:Ehi; try discriminate.
    remember (Z.to_nat (nh - nl)) as n eqn:Hn.
    (* the turned-around loop: round [m] is the original's index [nl + m] *)
    assert (RF : forall m r0, range_go G (pre ++ acc :: post) (XLet (rix lo hi) (ren (up S) b')) nh acc m = Some r0 ->
      exists Es, length Es = m /\
        (forall j l l', j < m -> geval G (GI (nl + Z.of_nat j) :: GL l' :: pre ++ GL l :: post) b = Some (GL (nth j Es [] ++ l'))) /\
        foldlc G c (concat Es) acc = Some r0).
    { induction m as [|m IHm]; intros r0 Hm.
      - cbn in Hm. injection Hm as <-. exists []. split; [reflexivity |]. split; [intros; lia | reflexivity].
      - cbn [range_go] in Hm.
        destruct (range_go G (pre ++ acc :: post) (XLet (rix lo hi) (ren (up S) b')) nh acc m) as [x|] eqn:Ex; [| discriminate].
        destruct (IHm x eq_refl) as [Es [LE [PE FE]]].
        set (t := (nh - Z.of_nat (S m))%Z) in Hm.
        assert (Ri : forall vr, geval G (GI t :: x :: pre ++ acc :: post) (rix lo hi) = Some vr ->
          vr = GI (nl + Z.of_nat m)).
        { intros vr Er. unfold rix in Er. rewrite geval_prim in Er. cbn [gevals] in Er.
          rewrite !geval_prim in Er. cbn [gevals geval nth_error] in Er.
          rewrite !sh2_eval, Ehi, Elo in Er. cbv beta iota in Er.
          destruct (prim_sem (PBin OSub) [GI nh; GI 1]) as [v1|] eqn:V1; [| discriminate].
          apply sub_inv in V1. subst v1.
          destruct (prim_sem (PBin OSub) [GI t; GI nl]) as [v2|] eqn:V2; [| discriminate].
          apply sub_inv in V2. subst v2. apply sub_inv in Er. rewrite Er. f_equal. unfold t. lia. }
        destruct (geval G (GI t :: x :: pre ++ acc :: post) (rix lo hi)) as [vr|] eqn:Er;
          [| rewrite (let_none _ _ _ _ Er) in Hm; discriminate].
        rewrite (let_some _ _ _ _ _ Er), (Ri vr eq_refl) in Hm.
        rewrite (geval_ren b' (up S) G (GI (nl + Z.of_nat m) :: x :: pre ++ acc :: post)
                   (GI (nl + Z.of_nat m) :: GI t :: x :: pre ++ acc :: post)) in Hm
          by (intros [|i] _; reflexivity).
        destruct (IHb 1 b' Eb G [GI (nl + Z.of_nat m)] (pre ++ acc :: post) x r0 eq_refl Hm) as [E2 [HE2 HF2]].
        exists (Es ++ [E2]). split; [rewrite length_app, LE; cbn; lia |]. split.
        + intros j l l' Hj. destruct (Nat.lt_ge_cases j m) as [Lt | Ge].
          * rewrite app_nth1 by lia. exact (PE j l l' Lt).
          * assert (j = m) by lia. subst j. rewrite app_nth2 by lia. rewrite LE, Nat.sub_diag. cbn [nth].
            pose proof (geval_upd G b (GI (nl + Z.of_nat m) :: GL l' :: pre) post (GL l) acc C4) as U.
            cbn [app] in U. rewrite U. exact (HE2 l').
        + rewrite concat_app, foldlc_app, FE. cbn [concat]. rewrite app_nil_r. exact HF2. }
    (* the original loop, from the last index down *)
    assert (RO : forall Es, length Es = n ->
      (forall j l l', j < n -> geval G (GI (nl + Z.of_nat j) :: GL l' :: pre ++ GL l :: post) b = Some (GL (nth j Es [] ++ l'))) ->
      forall l m, m <= n -> range_go G (pre ++ GL l :: post) b nh (GL l) m = Some (GL (concat (skipn (n - m) Es) ++ l))).
    { intros Es LE PE l m. induction m as [|m IHm]; intros Hm.
      - cbn [range_go]. rewrite Nat.sub_0_r, <- LE, skipn_all. reflexivity.
      - cbn [range_go]. rewrite IHm by lia.
        replace (nh - Z.of_nat (S m))%Z with (nl + Z.of_nat (n - S m))%Z by lia.
        rewrite (PE (n - S m) l (concat (skipn (n - m) Es) ++ l)) by lia.
        rewrite (skipn_nth Es (n - S m)) by lia. replace (S (n - S m)) with (n - m) by lia.
        cbn [concat]. rewrite app_assoc. reflexivity. }
    destruct (RF n r H) as [Es [LE [PE FE]]]. exists (concat Es). split; [| exact FE].
    intros l. rewrite geval_range. cbn [geval].
    rewrite (geval_upd G lo pre post (GL l) acc C2), Elo, (geval_upd G hi pre post (GL l) acc C3), Ehi, <- L, nth_mid.
    rewrite <- Hn, (RO Es LE PE l n (le_n n)), Nat.sub_diag. reflexivity.
Qed.

Print Assumptions rsub_ok.

(** ** The pass *)

(** At a primitive whose arguments are fused: a [join] of a map, or a chain
    (seeding a loop it starts with, or into one [PAppend]). *)
Definition rw (e : ge) : ge :=
  match e with
  | XPrim (PBin OConcat) [_; _] => match seed_rw e with Some e' => e' | None => chain_rw e end
  | XPrim (PUn OJoin) _ => join_rw e
  | _ => e
  end.

Lemma rw_ok : forall G rho e v, geval G rho (rw e) = Some v -> geval G rho e = Some v.
Proof.
  intros G rho e v H. unfold rw in H.
  destruct e; try exact H. destruct p; try exact H; destruct o; try exact H.
  - exact (join_ok _ _ _ _ H).
  - destruct es as [|x es]; try exact H. destruct es as [|y es]; try exact H. destruct es; try exact H.
    destruct (seed_rw (XPrim (PBin OConcat) [x; y])) as [e'|] eqn:Es.
    + exact (seed_rw_ok _ _ _ _ _ _ Es H).
    + rewrite chain_eq in H. exact H.
Qed.

Fixpoint fz (e : ge) : ge :=
  match e with
  | XVar _ | XGlob _ | XConst _ | XNil | XBail => e
  | XLet a b => XLet (fz a) (fz b)
  | XWith es b => XWith (map fz es) (fz b)
  | XIf c a b => XIf (fz c) (fz a) (fz b)
  | XTup es => XTup (map fz es)
  | XProj n i a => XProj n i (fz a)
  | XInl a => XInl (fz a)
  | XInr a => XInr (fz a)
  | XCase a l r => XCase (fz a) (fz l) (fz r)
  | XCons h t => XCons (fz h) (fz t)
  | XFoldR l i b => XFoldR (fz l) (fz i) (fz b)
  | XRange lo hi i b => XRange (fz lo) (fz hi) (fz i) (fz b)
  | XWhile n s c b => XWhile (fz n) (fz s) (fz c) (fz b)
  | XGLet a b => XGLet (fz a) (fz b)
  | XMatchL l n c => XMatchL (fz l) (fz n) (fz c)
  | XPrim p es => rw (XPrim p (map fz es))
  end.

(** Refinement: where the fused expression has a value, the original has
    the same one. *)
Definition refines (e' e : ge) : Prop := forall G rho v, geval G rho e' = Some v -> geval G rho e = Some v.

Lemma gevals_refine : forall es, Forall (fun e => refines (fz e) e) es ->
  forall G rho vs, gevals G rho (map fz es) = Some vs -> gevals G rho es = Some vs.
Proof.
  induction es as [|e es IH]; intros F G rho vs H; [exact H |].
  inversion F as [|? ? He Hes]; subst. cbn [map gevals] in H |- *.
  destruct (geval G rho (fz e)) as [v|] eqn:E; [| discriminate].
  destruct (gevals G rho (map fz es)) as [r|] eqn:R; [| discriminate].
  rewrite (He _ _ _ E), (IH Hes _ _ _ R). exact H.
Qed.

Ltac sm H E := let x := fresh "v" in destruct (geval _ _ _) as [x|] eqn:E in H; [| discriminate].

Theorem fz_ok : forall e, refines (fz e) e.
Proof.
  induction e as [ i | i | c | a b IHa IHb | es b IHes IHb | c a b IHc IHa IHb | es IHes | n i a IHa | a IHa | a IHa
                 | a l r IHa IHl IHr | | h t IHh IHt | l i b IHl IHi IHb | lo hi i b IHlo IHhi IHi IHb
                 | n s c b IHn IHs IHc IHb | a b IHa IHb | l n c IHl IHn IHc | p es IHes | ] using fge_ind;
    intros G rho v H; cbn [fz] in H; try exact H.
  - cbn [geval] in H |- *. destruct (geval G rho (fz a)) as [va|] eqn:Ea; [| discriminate].
    rewrite (IHa _ _ _ Ea). exact (IHb _ _ _ H).
  - rewrite geval_with in H |- *. destruct (gevals G rho (map fz es)) as [vs|] eqn:Es; [| discriminate].
    rewrite (gevals_refine es IHes _ _ _ Es). exact (IHb _ _ _ H).
  - cbn [geval] in H |- *. destruct (geval G rho (fz c)) as [vc|] eqn:Ec; [| discriminate].
    rewrite (IHc _ _ _ Ec). destruct vc as [| [] | | | | | | | | |]; try discriminate.
    + exact (IHa _ _ _ H).
    + exact (IHb _ _ _ H).
  - rewrite geval_tup in H |- *. destruct (gevals G rho (map fz es)) as [vs|] eqn:Es; [| discriminate].
    rewrite (gevals_refine es IHes _ _ _ Es). exact H.
  - cbn [geval] in H |- *. destruct (geval G rho (fz a)) as [va|] eqn:Ea; [| discriminate].
    rewrite (IHa _ _ _ Ea). exact H.
  - cbn [geval] in H |- *. destruct (geval G rho (fz a)) as [va|] eqn:Ea; [| discriminate].
    rewrite (IHa _ _ _ Ea). exact H.
  - cbn [geval] in H |- *. destruct (geval G rho (fz a)) as [va|] eqn:Ea; [| discriminate].
    rewrite (IHa _ _ _ Ea). exact H.
  - cbn [geval] in H |- *. destruct (geval G rho (fz a)) as [va|] eqn:Ea; [| discriminate].
    rewrite (IHa _ _ _ Ea). destruct va; try discriminate.
    + exact (IHl _ _ _ H).
    + exact (IHr _ _ _ H).
  - cbn [geval] in H |- *. destruct (geval G rho (fz h)) as [vh|] eqn:Eh; [| discriminate].
    destruct (geval G rho (fz t)) as [vt|] eqn:Et; [| discriminate].
    rewrite (IHh _ _ _ Eh), (IHt _ _ _ Et). exact H.
  - rewrite geval_foldr in H |- *. destruct (geval G rho (fz l)) as [vl|] eqn:El; [| discriminate].
    destruct (geval G rho (fz i)) as [vi|] eqn:Ei; [| destruct vl; discriminate].
    rewrite (IHl _ _ _ El), (IHi _ _ _ Ei). destruct vl as [| | | | | | | xs | | |]; try discriminate.
    assert (FG : forall ys w, foldr_go G rho (fz b) vi ys = Some w -> foldr_go G rho b vi ys = Some w).
    { induction ys as [|x ys IHx]; intros w Hf; [exact Hf |]. cbn [foldr_go] in Hf |- *.
      destruct (foldr_go G rho (fz b) vi ys) as [acc|] eqn:Ea; [| discriminate].
      rewrite (IHx acc eq_refl). exact (IHb _ _ _ Hf). }
    exact (FG xs v H).
  - rewrite geval_range in H |- *. destruct (geval G rho (fz lo)) as [vlo|] eqn:Elo; [| discriminate].
    destruct (geval G rho (fz hi)) as [vhi|] eqn:Ehi; [| destruct vlo; discriminate].
    destruct (geval G rho (fz i)) as [vi|] eqn:Ei; [| destruct vlo; try discriminate; destruct vhi; discriminate].
    rewrite (IHlo _ _ _ Elo), (IHhi _ _ _ Ehi), (IHi _ _ _ Ei).
    destruct vlo as [| | nlo | | | | | | | |]; try discriminate. destruct vhi as [| | nhi | | | | | | | |]; try discriminate.
    assert (RG : forall k w, range_go G rho (fz b) nhi vi k = Some w -> range_go G rho b nhi vi k = Some w).
    { induction k as [|k IHk]; intros w Hf; [exact Hf |]. cbn [range_go] in Hf |- *.
      destruct (range_go G rho (fz b) nhi vi k) as [acc|] eqn:Ea; [| discriminate].
      rewrite (IHk acc eq_refl). exact (IHb _ _ _ Hf). }
    exact (RG _ v H).
  - rewrite geval_while' in H |- *. destruct (geval G rho (fz n)) as [vn|] eqn:En; [| discriminate].
    destruct (geval G rho (fz s)) as [vs|] eqn:Es; [| destruct vn; discriminate].
    rewrite (IHn _ _ _ En), (IHs _ _ _ Es). destruct vn as [| | k | | | | | | | |]; try discriminate.
    assert (WG : forall m st w, while_go G rho (fz c) (fz b) m st = Some w -> while_go G rho c b m st = Some w).
    { induction m as [|m IHm]; intros st w Hf; [discriminate |]. cbn [while_go] in Hf |- *.
      destruct (geval G (st :: rho) (fz c)) as [vc|] eqn:Ec; [| discriminate].
      rewrite (IHc _ _ _ Ec). destruct vc as [| [] | | | | | | | | |]; try discriminate.
      - destruct (geval G (st :: rho) (fz b)) as [st'|] eqn:Eb; [| discriminate].
        rewrite (IHb _ _ _ Eb). exact (IHm _ _ Hf).
      - exact Hf. }
    exact (WG _ _ v H).
  - cbn [geval] in H |- *. destruct (geval G rho (fz a)) as [va|] eqn:Ea; [| discriminate].
    rewrite (IHa _ _ _ Ea). exact (IHb _ _ _ H).
  - rewrite geval_matchl' in H |- *. destruct (geval G rho (fz l)) as [vl|] eqn:El; [| discriminate].
    rewrite (IHl _ _ _ El). destruct vl as [| | | | | | | [|x xs] | | |]; try discriminate.
    + exact (IHn _ _ _ H).
    + exact (IHc _ _ _ H).
  - apply rw_ok in H. rewrite geval_prim in H |- *.
    destruct (gevals G rho (map fz es)) as [vs|] eqn:Es; [| discriminate].
    rewrite (gevals_refine es IHes _ _ _ Es). exact H.
Qed.

Definition fuse_prog (p : gprog) : gprog := mk_gprog (map fz (gp_defs p)) (fz (gp_main p)).

Lemma run_defs_fz : forall ds G G', run_defs G (map fz ds) = Some G' -> run_defs G ds = Some G'.
Proof.
  induction ds as [|d ds IH]; intros G G' H; [exact H |].
  cbn [map run_defs] in H |- *. destruct (geval G [] (fz d)) as [v|] eqn:E; [| discriminate].
  rewrite (fz_ok d _ _ _ E). exact (IH _ _ H).
Qed.

Theorem fuse_prog_ok : forall p inputs v, run_prog (fuse_prog p) inputs = Some v -> run_prog p inputs = Some v.
Proof.
  intros p inputs v H. unfold run_prog, fuse_prog in *. cbn [gp_defs gp_main] in H.
  destruct (run_defs inputs (map fz (gp_defs p))) as [G|] eqn:E; [| discriminate].
  rewrite (run_defs_fz _ _ _ E). exact (fz_ok _ _ _ _ H).
Qed.

(** As the generated code's entry points use them. *)
Corollary fuse_exec_ok : forall p ins r, GirGen.ir_exec_ref (fuse_prog p) ins = Some r -> GirGen.ir_exec_ref p ins = Some r.
Proof.
  intros p ins r H. unfold GirGen.ir_exec_ref in *.
  destruct (run_prog (fuse_prog p) _) as [v|] eqn:E; [| discriminate].
  rewrite (fuse_prog_ok _ _ _ E). exact H.
Qed.

Corollary fuse_step_ok : forall p ins tabs r, GirGen.ir_step_ref (fuse_prog p) ins tabs = Some r -> GirGen.ir_step_ref p ins tabs = Some r.
Proof.
  intros p ins tabs r H. unfold GirGen.ir_step_ref in *.
  destruct (run_prog (fuse_prog p) _) as [v|] eqn:E; [| discriminate].
  rewrite (fuse_prog_ok _ _ _ E). exact H.
Qed.

Print Assumptions fuse_prog_ok.
Print Assumptions fuse_exec_ok.
Print Assumptions fuse_step_ok.
Print Assumptions chain_eq.
