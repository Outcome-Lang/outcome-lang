(** Checked free-variable covers for native helper extraction and memoization. *)
From Stdlib Require Import ZArith List Bool.
From OC Require Import Gir.
Import ListNotations.

Section DepsGeInd.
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

  Fixpoint deps_ge_ind (e : ge) : P e :=
    let fix go (l : list ge) : Forall P l :=
      match l with [] => Forall_nil P | x :: r => Forall_cons x (deps_ge_ind x) (go r) end in
    match e with
    | XVar i => HVar i | XGlob i => HGlob i | XConst c => HConst c
    | XLet a b => HLet a b (deps_ge_ind a) (deps_ge_ind b)
    | XWith es b => HWith es b (go es) (deps_ge_ind b)
    | XIf c a b => HIf c a b (deps_ge_ind c) (deps_ge_ind a) (deps_ge_ind b)
    | XTup es => HTup es (go es)
    | XProj n i a => HProj n i a (deps_ge_ind a)
    | XInl a => HInl a (deps_ge_ind a) | XInr a => HInr a (deps_ge_ind a)
    | XCase a l r => HCase a l r (deps_ge_ind a) (deps_ge_ind l) (deps_ge_ind r)
    | XNil => HNil
    | XCons h t => HCons h t (deps_ge_ind h) (deps_ge_ind t)
    | XFoldR l i b => HFold l i b (deps_ge_ind l) (deps_ge_ind i) (deps_ge_ind b)
    | XRange lo hi i b => HRange lo hi i b (deps_ge_ind lo) (deps_ge_ind hi) (deps_ge_ind i) (deps_ge_ind b)
    | XWhile n s c b => HWhile n s c b (deps_ge_ind n) (deps_ge_ind s) (deps_ge_ind c) (deps_ge_ind b)
    | XGLet a b => HGLet a b (deps_ge_ind a) (deps_ge_ind b)
    | XMatchL l n c => HMatch l n c (deps_ge_ind l) (deps_ge_ind n) (deps_ge_ind c)
    | XPrim p es => HPrim p es (go es)
    | XBail => HBail
    end.
End DepsGeInd.

Definition lift_scope (p : nat -> bool) (i : nat) : bool :=
  match i with O => true | S j => p j end.

(** A cover may contain extra indices. XWith resets the local environment;
    global extension preserves the common environment length. *)
Fixpoint covers (gp lp : nat -> bool) (e : ge) : bool :=
  match e with
  | XVar i => lp i
  | XGlob i => gp i
  | XConst _ | XNil | XBail => true
  | XLet a b => covers gp lp a && covers gp (lift_scope lp) b
  | XWith es b => forallb (covers gp lp) es && covers gp (fun _ => true) b
  | XIf c a b => covers gp lp c && covers gp lp a && covers gp lp b
  | XTup es | XPrim _ es => forallb (covers gp lp) es
  | XProj _ _ a | XInl a | XInr a => covers gp lp a
  | XCase a l r => covers gp lp a && covers gp (lift_scope lp) l && covers gp (lift_scope lp) r
  | XCons h t => covers gp lp h && covers gp lp t
  | XFoldR l i b | XMatchL l i b =>
      covers gp lp l && covers gp lp i && covers gp (lift_scope (lift_scope lp)) b
  | XRange lo hi i b => covers gp lp lo && covers gp lp hi && covers gp lp i &&
      covers gp (lift_scope (lift_scope lp)) b
  | XWhile n s c b => covers gp lp n && covers gp lp s &&
      covers gp (lift_scope lp) c && covers gp (lift_scope lp) b
  | XGLet a b => covers gp lp a && covers gp lp b
  end.

Definition agrees (p : nat -> bool) (xs ys : list gv) : Prop :=
  forall i, p i = true -> nth_error xs i = nth_error ys i.

Lemma agrees_refl : forall p xs, agrees p xs xs.
Proof. intros p xs i Hi. reflexivity. Qed.

Lemma agrees_cons : forall p xs ys x, agrees p xs ys ->
  agrees (lift_scope p) (x :: xs) (x :: ys).
Proof. intros p xs ys x H [|i] Hi; cbn; [reflexivity | apply H; exact Hi]. Qed.


Lemma agrees_append : forall p xs ys x, agrees p xs ys -> length xs = length ys ->
  agrees p (xs ++ [x]) (ys ++ [x]).
Proof.
  intros p xs ys x H Hlen i Hi.
  destruct (Nat.lt_ge_cases i (length xs)) as [Hlt|Hge].
  - rewrite !nth_error_app1; [apply H; exact Hi | rewrite <- Hlen; exact Hlt | exact Hlt].
  - rewrite !nth_error_app2; [rewrite Hlen; reflexivity | rewrite <- Hlen; exact Hge | exact Hge].
Qed.

Definition deps_sim (e : ge) : Prop := forall gp lp G G' rho rho',
  covers gp lp e = true -> agrees gp G G' -> agrees lp rho rho' -> length G = length G' ->
  geval G rho e = geval G' rho' e.

Lemma deps_gevals : forall es, Forall deps_sim es -> forall gp lp G G' rho rho',
  forallb (covers gp lp) es = true -> agrees gp G G' -> agrees lp rho rho' -> length G = length G' ->
  gevals G rho es = gevals G' rho' es.
Proof.
  intros es H. induction H as [|e es He Hs IH]; intros gp lp G G' rho rho' HC HG HL Hlen;
    cbn in HC; cbn [gevals]; [reflexivity |].
  apply andb_true_iff in HC as [HeC HsC].
  rewrite (He gp lp G G' rho rho' HeC HG HL Hlen), (IH gp lp G G' rho rho' HsC HG HL Hlen).
  reflexivity.
Qed.

Definition deps_while_go G rho c b : nat -> gv -> option gv :=
  fix go k st := match k with
  | O => None
  | S k' => match geval G (st :: rho) c with
      | Some (GB true) => match geval G (st :: rho) b with Some st' => go k' st' | None => None end
      | Some (GB false) => Some st
      | _ => None
      end
  end.

Lemma deps_geval_while : forall G rho n s c b,
  geval G rho (XWhile n s c b) =
  match geval G rho n, geval G rho s with
  | Some (GI k), Some st => deps_while_go G rho c b (Z.to_nat k) st
  | _, _ => None
  end.
Proof. reflexivity. Qed.

Theorem covers_sound : forall e, deps_sim e.
Proof.
  intros e. induction e using deps_ge_ind; intros gp lp G G' rho rho' HC HG HL Hlen;
    cbn [covers] in HC; repeat rewrite andb_true_iff in HC.
  - cbn [geval]. apply HL. exact HC.
  - cbn [geval]. apply HG. exact HC.
  - reflexivity.
  - destruct HC as [Ha Hb]. cbn [geval]. rewrite (IHe1 gp lp G G' rho rho' Ha HG HL Hlen).
    destruct (geval G' rho' e1) as [v|]; [|reflexivity].
    eapply IHe2; eauto using agrees_cons.
  - destruct HC as [Hes Hb]. rewrite !geval_with, (deps_gevals es H gp lp G G' rho rho' Hes HG HL Hlen).
    destruct (gevals G' rho' es) as [vs|]; [|reflexivity].
    eapply IHe; eauto using agrees_refl.
  - destruct HC as [[Hc Ha] Hb]. cbn [geval]. rewrite (IHe1 gp lp G G' rho rho' Hc HG HL Hlen).
    destruct (geval G' rho' e1) as [v|]; [|reflexivity].
    destruct v as [|[|]| | | | | | | | | ]; try reflexivity.
    + eapply IHe2; eauto.
    + eapply IHe3; eauto.
  - rewrite !geval_tup, (deps_gevals es H gp lp G G' rho rho' HC HG HL Hlen). reflexivity.
  - cbn [geval]. rewrite (IHe gp lp G G' rho rho' HC HG HL Hlen). reflexivity.
  - cbn [geval]. rewrite (IHe gp lp G G' rho rho' HC HG HL Hlen). reflexivity.
  - cbn [geval]. rewrite (IHe gp lp G G' rho rho' HC HG HL Hlen). reflexivity.
  - destruct HC as [[Ha Hl] Hr]. cbn [geval]. rewrite (IHe1 gp lp G G' rho rho' Ha HG HL Hlen).
    destruct (geval G' rho' e1) as [v|]; [|reflexivity].
    destruct v; try reflexivity.
    + eapply IHe2; eauto using agrees_cons.
    + eapply IHe3; eauto using agrees_cons.
  - reflexivity.
  - destruct HC as [Hh Ht]. cbn [geval].
    rewrite (IHe1 gp lp G G' rho rho' Hh HG HL Hlen), (IHe2 gp lp G G' rho rho' Ht HG HL Hlen). reflexivity.
  - destruct HC as [[Hl Hi] Hb]. rewrite !geval_foldr,
      (IHe1 gp lp G G' rho rho' Hl HG HL Hlen), (IHe2 gp lp G G' rho rho' Hi HG HL Hlen).
    destruct (geval G' rho' e1) as [v|]; [|reflexivity].
    destruct (geval G' rho' e2) as [vi|]; [|destruct v; reflexivity].
    destruct v as [| | | | | | |xs| | | ]; try reflexivity.
    induction xs as [|x xs IH]; [reflexivity |].
    cbn [foldr_go]. rewrite IH. destruct (foldr_go G' rho' e3 vi xs) as [acc|]; [|reflexivity].
    eapply IHe3; eauto using agrees_cons.
  - destruct HC as [[[Hlo Hhi] Hi] Hb]. rewrite !geval_range,
      (IHe1 gp lp G G' rho rho' Hlo HG HL Hlen), (IHe2 gp lp G G' rho rho' Hhi HG HL Hlen),
      (IHe3 gp lp G G' rho rho' Hi HG HL Hlen).
    destruct (geval G' rho' e1) as [vl|]; [|reflexivity].
    destruct (geval G' rho' e2) as [vh|]; [|destruct vl; reflexivity].
    destruct (geval G' rho' e3) as [vi|]; [|destruct vl; destruct vh; reflexivity].
    destruct vl; try reflexivity. destruct vh; try reflexivity.
    induction (Z.to_nat (n0 - n)) as [|k IH]; [reflexivity |].
    cbn [range_go]. rewrite IH. destruct (range_go G' rho' e4 n0 vi k) as [acc|]; [|reflexivity].
    eapply IHe4; eauto using agrees_cons.
  - destruct HC as [[[Hn Hs] Hc] Hb]. rewrite !deps_geval_while,
      (IHe1 gp lp G G' rho rho' Hn HG HL Hlen), (IHe2 gp lp G G' rho rho' Hs HG HL Hlen).
    destruct (geval G' rho' e1) as [vn|]; [|reflexivity].
    destruct (geval G' rho' e2) as [st|]; [|destruct vn; reflexivity].
    destruct vn; try reflexivity.
    generalize (Z.to_nat n). intros k. revert st. induction k as [|k IH]; intros st; [reflexivity |].
    cbn [deps_while_go]. rewrite (IHe3 gp (lift_scope lp) G G' (st::rho) (st::rho') Hc HG (agrees_cons _ _ _ _ HL) Hlen).
    destruct (geval G' (st::rho') e3) as [v|]; [|reflexivity].
    destruct v as [|[|]| | | | | | | | | ]; try reflexivity.
    rewrite (IHe4 gp (lift_scope lp) G G' (st::rho) (st::rho') Hb HG (agrees_cons _ _ _ _ HL) Hlen).
    destruct (geval G' (st::rho') e4) as [st'|]; [|reflexivity]. apply IH.
  - destruct HC as [Ha Hb]. cbn [geval]. rewrite (IHe1 gp lp G G' rho rho' Ha HG HL Hlen).
    destruct (geval G' rho' e1) as [v|]; [|reflexivity].
    eapply IHe2; eauto using agrees_append.
    rewrite !length_app, Hlen. reflexivity.
  - destruct HC as [[Hl Hn] Hc]. cbn [geval]. rewrite (IHe1 gp lp G G' rho rho' Hl HG HL Hlen).
    destruct (geval G' rho' e1) as [v|]; [|reflexivity]. destruct v; try reflexivity.
    destruct l as [|h t].
    + eapply IHe2; eauto.
    + eapply IHe3; eauto using agrees_cons.
  - rewrite !geval_prim, (deps_gevals es H gp lp G G' rho rho' HC HG HL Hlen). reflexivity.
  - reflexivity.
Qed.

Print Assumptions covers_sound.

Definition key (indices : list nat) (values : list gv) : list (option gv) :=
  map (nth_error values) indices.
Definition member (indices : list nat) (i : nat) : bool := existsb (Nat.eqb i) indices.

Lemma key_agrees : forall indices xs ys, key indices xs = key indices ys ->
  agrees (member indices) xs ys.
Proof.
  intros indices xs ys H i Hi. unfold member in Hi.
  apply existsb_exists in Hi as [j [Hj E]]. apply Nat.eqb_eq in E. subst j.
  unfold key in H. induction indices as [|j rest IH]; [contradiction |].
  cbn in H. injection H as Hfirst Hrest. destruct Hj as [<-|Hj]; [exact Hfirst|].
  apply IH; assumption.
Qed.

(** This is the semantic obligation for a memo hit or a shared helper:
    agreeing captured inputs give the same result, including None (bail). *)
Theorem captured_inputs_sound : forall e globals locals G G' rho rho',
  covers (member globals) (member locals) e = true ->
  key globals G = key globals G' -> key locals rho = key locals rho' ->
  length G = length G' ->
  geval G rho e = geval G' rho' e.
Proof.
  intros e globals locals G G' rho rho' HC HG HL Hlen.
  eapply covers_sound; [exact HC | apply key_agrees; exact HG | apply key_agrees; exact HL | exact Hlen].
Qed.

Print Assumptions captured_inputs_sound.
