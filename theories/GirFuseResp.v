(** * Fusion, part (iii): a page written straight from the emissions

    The page of app's [response] is built from [items]' values: the group's
    code builds each todo's string and the list of values, [response] then
    appends the strings to the page. Written straight from the emissions,
    the page needs neither: each emission's pieces are appended to the page
    as the emission is made, in increasing index order ([GirFuse.rsub]'s
    turned-around scans).

    That drops the order check the values had ([GirFuseGroup.vstep]: each
    value below the next one, which makes [items]' sort the identity): it
    is made by a second, light run of the group's code, over the values'
    first fields only (the todo ids), with no string built.

    This file: the two substitutions of one emitting code [e] ([psub]: the
    page's, [m = true], and the light run's, [m = false]) and their joint
    meaning ([psub_ok]): when both return, [e] puts the same values [V] in
    front of every list (with the key [K] its emissions are traced to, as
    [GirFuseGroup.vsub] does), the page is the left fold of [pstep] over
    [V], and the light run is the left fold of its step over [V]'s first
    fields.

    - [ren_uses], [pmerge_uses], [psub_uses]: what the rewritten code reads.
    - [pmerge]: a string written by [PAppend ps] from [""] (under [XLet]s)
      written onto the page instead ([pmerge_ok]).
    - [psub], [psub_ok]. *)

From Stdlib Require Import ZArith String List Bool Lia.
From OC Require Import Types Order Expr Rules Plan Gir GirGen GirFuse GirFuseGroup.
Import ListNotations.

(** ** Renaming, and the locals read *)

Lemma up_pre : forall f i (P : nat -> bool), (forall j, f j = i -> P (S j) = false) ->
  forall j, up f j = S i -> P j = false.
Proof. intros f i P H [|j] E; cbn [up] in E; [discriminate | injection E as E; apply H, E]. Qed.

Lemma up2_pre : forall f i (P : nat -> bool), (forall j, f j = i -> P (S (S j)) = false) ->
  forall j, up (up f) j = S (S i) -> P j = false.
Proof. intros f i P H [|[|j]] E; cbn [up] in E; try discriminate. injection E as E. apply H, E. Qed.

Lemma rens_uses : forall es f i,
  Forall (fun e => forall f i, (forall j, f j = i -> uses j e = false) -> uses i (ren f e) = false) es ->
  (forall j, f j = i -> existsb (uses j) es = false) -> existsb (uses i) (map (ren f) es) = false.
Proof.
  induction es as [|e es IH]; intros f i F H; [reflexivity |]. inversion F as [|? ? F1 F2]; subst.
  cbn [map existsb]. apply orb_false_iff. split.
  - apply F1. intros j Hj. specialize (H j Hj). cbn [existsb] in H. apply orb_false_iff in H. apply H.
  - apply IH; [exact F2 |]. intros j Hj. specialize (H j Hj). cbn [existsb] in H. apply orb_false_iff in H. apply H.
Qed.

Ltac ru_prem H :=
  first
    [ let j := fresh "j" in let Hj := fresh "Hj" in
      intros j Hj; specialize (H j Hj); cbn [uses] in H; repeat rewrite orb_false_iff in H; tauto
    | apply up_pre; let j := fresh "j" in let Hj := fresh "Hj" in
      intros j Hj; specialize (H j Hj); cbn [uses] in H; repeat rewrite orb_false_iff in H; tauto
    | apply up2_pre; let j := fresh "j" in let Hj := fresh "Hj" in
      intros j Hj; specialize (H j Hj); cbn [uses] in H; repeat rewrite orb_false_iff in H; tauto ].

Lemma ren_uses : forall e f i, (forall j, f j = i -> uses j e = false) -> uses i (ren f e) = false.
Proof.
  induction e as [ i0 | i0 | c0 | a b IHa IHb | es b IHes IHb | c0 a b IHc IHa IHb | es IHes | n i0 a IHa | a IHa | a IHa
                 | a l r IHa IHl IHr | | h t IHh IHt | l i0 b IHl IHi IHb | lo hi i0 b IHlo IHhi IHi IHb
                 | n s c0 b IHn IHs IHc IHb | a b IHa IHb | l n c0 IHl IHn IHc | p es IHes | ] using fge_ind;
    intros f i H; cbn [ren uses].
  - destruct (Nat.eqb (f i0) i) eqn:E; [| reflexivity]. apply Nat.eqb_eq in E. specialize (H i0 E).
    cbn [uses] in H. rewrite Nat.eqb_refl in H. discriminate.
  - reflexivity.
  - reflexivity.
  - apply orb_false_iff. split; [apply IHa | apply IHb]; ru_prem H.
  - apply rens_uses; [exact IHes |]. intros j Hj. specialize (H j Hj). cbn [uses] in H. exact H.
  - repeat (apply orb_false_iff; split); [apply IHc | apply IHa | apply IHb]; ru_prem H.
  - apply rens_uses; [exact IHes |]. intros j Hj. specialize (H j Hj). cbn [uses] in H. exact H.
  - apply IHa; ru_prem H.
  - apply IHa; ru_prem H.
  - apply IHa; ru_prem H.
  - repeat (apply orb_false_iff; split); [apply IHa | apply IHl | apply IHr]; ru_prem H.
  - reflexivity.
  - apply orb_false_iff. split; [apply IHh | apply IHt]; ru_prem H.
  - repeat (apply orb_false_iff; split); [apply IHl | apply IHi | apply IHb]; ru_prem H.
  - repeat (apply orb_false_iff; split); [apply IHlo | apply IHhi | apply IHi | apply IHb]; ru_prem H.
  - repeat (apply orb_false_iff; split); [apply IHn | apply IHs | apply IHc | apply IHb]; ru_prem H.
  - apply orb_false_iff. split; [apply IHa | apply IHb]; ru_prem H.
  - repeat (apply orb_false_iff; split); [apply IHl | apply IHn | apply IHc]; ru_prem H.
  - apply rens_uses; [exact IHes |]. intros j Hj. specialize (H j Hj). cbn [uses] in H. exact H.
  - reflexivity.
Qed.

(** ** A string written onto the page instead *)

(** A piece list with a nonempty constant: its text is never empty, so each
    value's string adds at least a byte to the page (the page's length then
    bounds the number of values, [GirFuseRespProg]). *)
Definition nelit (ps : list rpiece) : bool :=
  existsb (fun p => match p with RLit (String _ _) => true | _ => false end) ps.

Lemma slen_app : forall a b, String.length (String.append a b) = String.length a + String.length b.
Proof. induction a as [|c a IH]; intros b; cbn; [reflexivity | rewrite IH; reflexivity]. Qed.

Lemma render_ne : forall args ps s, nelit ps = true -> render args ps = Some s -> 0 < String.length s.
Proof.
  intros args ps. induction ps as [|p ps IH]; intros s N R; [discriminate |].
  cbn [render] in R. cbn [nelit existsb] in N.
  destruct (piece args p) as [x|] eqn:Px; [| discriminate].
  destruct (render args ps) as [y|] eqn:Ry; [| discriminate]. injection R as <-. rewrite slen_app.
  apply orb_true_iff in N as [N | N].
  - destruct p as [[|c t] | | | |]; try discriminate. cbn in Px. injection Px as <-. cbn. lia.
  - pose proof (IH y N eq_refl). lia.
Qed.

(** [b] is [PAppend ps] from [""] under [XLet]s, [ps] with a nonempty
    constant; [pmerge j b] appends the same pieces to the string at local
    [j] (the page) instead. *)
Fixpoint pmerge (j : nat) (b : ge) {struct b} : option ge :=
  match b with
  | XLet x b' => match pmerge (S j) b' with Some b'' => Some (XLet x b'') | None => None end
  | XPrim (PAppend ps) (XConst (GS EmptyString) :: args) =>
      if nelit ps then Some (XPrim (PAppend ps) (XVar j :: args)) else None
  | _ => None
  end.

Lemma pmerge_ok : forall b j b', pmerge j b = Some b' -> forall G rho r, geval G rho b' = Some r ->
  exists p s, nth_error rho j = Some (GS p) /\ geval G rho b = Some (GS s) /\ r = GS (String.append p s) /\
    0 < String.length s.
Proof.
  induction b as [ i | i | c0 | a b IHa IHb | es b IHes IHb | c0 a b IHc IHa IHb | es IHes | n i a IHa | a IHa | a IHa
                 | a l0 r0 IHa IHl IHr | | h t IHh IHt | l i b IHl IHi IHb | lo hi i b IHlo IHhi IHi IHb
                 | n s c0 b IHn IHs IHc IHb | a b IHa IHb | l n c0 IHl IHn IHc | p es IHes | ] using fge_ind;
    intros j b' B G rho r H; cbn [pmerge] in B; try discriminate.
  - destruct (pmerge (S j) b) as [b''|] eqn:E; [| discriminate]. injection B as <-.
    destruct (geval G rho a) as [va|] eqn:Ea; [| rewrite (let_none _ _ _ _ Ea) in H; discriminate].
    rewrite (let_some _ _ _ _ _ Ea) in H.
    destruct (IHb (S j) b'' E G (va :: rho) r H) as [p [s [Hp [Hs [-> Hn]]]]].
    exists p, s. split; [exact Hp |]. split; [| split; [reflexivity | exact Hn]]. rewrite (let_some _ _ _ _ _ Ea). exact Hs.
  - repeat (match goal with B : context [match ?x with _ => _ end] |- _ => is_var x; destruct x end); try discriminate.
    match goal with B : context [nelit ?q] |- _ => destruct (nelit q) eqn:NE end; [| discriminate].
    injection B as <-. rewrite geval_prim in H |- *. cbn [gevals geval] in H |- *.
    destruct (nth_error rho j) as [vj|] eqn:Ej; [| discriminate].
    match goal with H : context [gevals G rho ?a] |- _ => destruct (gevals G rho a) as [vs|] end; [| discriminate].
    destruct vj as [| | | p0 | | | | | | |]; try (cbn in H; discriminate).
    rewrite append_sem in H |- *.
    match goal with H : context [render vs ?q] |- _ => destruct (render vs q) as [s|] eqn:Rs end; [| discriminate].
    injection H as <-. exists p0, s. split; [reflexivity | split; [reflexivity | split; [reflexivity |]]].
    exact (render_ne _ _ _ NE Rs).
Qed.

Lemma pmerge_uses : forall b j b', pmerge j b = Some b' -> forall i, i <> j -> uses i b' = true -> uses i b = true.
Proof.
  induction b as [ i0 | i0 | c0 | a b IHa IHb | es b IHes IHb | c0 a b IHc IHa IHb | es IHes | n i0 a IHa | a IHa | a IHa
                 | a l r IHa IHl IHr | | h t IHh IHt | l i0 b IHl IHi IHb | lo hi i0 b IHlo IHhi IHi IHb
                 | n s c0 b IHn IHs IHc IHb | a b IHa IHb | l n c0 IHl IHn IHc | p es IHes | ] using fge_ind;
    intros j b' B i Hi U; cbn [pmerge] in B; try discriminate.
  - destruct (pmerge (S j) b) as [b''|] eqn:E; [| discriminate]. injection B as <-.
    cbn [uses] in U |- *. apply orb_true_iff in U as [U | U]; [rewrite U; reflexivity |].
    rewrite (IHb (S j) b'' E (S i)); [apply orb_true_r | lia | exact U].
  - repeat (match goal with B : context [match ?x with _ => _ end] |- _ => is_var x; destruct x end); try discriminate.
    match goal with B : context [nelit ?q] |- _ => destruct (nelit q) end; [| discriminate].
    injection B as <-. cbn [uses existsb] in U |- *. apply orb_true_iff in U as [U | U].
    + apply Nat.eqb_eq in U. lia.
    + exact U.
Qed.

(** ** The two substitutions *)

(** An emission of a pair whose key is the locals [kc] and whose value is
    a two-field tuple: the value's fields. *)
Definition emv (kc : list nat) (h : ge) : option (ge * ge) :=
  match h with
  | XTup [XTup ks; XTup [a; b]] => if vars_eq ks kc then Some (a, b) else None
  | _ => None
  end.

Lemma emv_ok : forall kc h a b, emv kc h = Some (a, b) -> h = XTup [XTup (map XVar kc); XTup [a; b]].
Proof.
  intros kc h a b. unfold emv.
  repeat (match goal with |- context [match ?x with _ => _ end] => is_var x; destruct x end); try discriminate.
  match goal with |- context [vars_eq ?l kc] => destruct (vars_eq l kc) eqn:V end; [| discriminate].
  intros E. injection E as <- <-. apply vars_eq_ok in V. subst. reflexivity.
Qed.

(** [GirFuse.rix] (the index a turned-around scan reads in round [t]:
    [(hi - 1) - (t - lo)]) with one checked subtraction fewer when the scan
    starts at the constant 0, as every scan of a whole table does:
    [(hi - 1) - t]. *)
Definition lo0 (lo : ge) : bool := match lo with XConst (GI 0) => true | _ => false end.

Definition rixp (lo hi : ge) : ge :=
  if lo0 lo then XPrim (PBin OSub) [XPrim (PBin OSub) [sh2 hi; XConst (GI 1)]; XVar 0] else rix lo hi.

(** [m = true]: each emission's string ([b], written from [""]) appended to
    the page at local [k] ([pmerge]), its first field [a] evaluated (bound)
    on the way. [m = false]: the step [c] (row at local 0, accumulator at
    1) of the first field only. Scans turned around as in [GirFuse.rsub]. *)
Fixpoint psub (m : bool) (c : ge) (k : nat) (kc : list nat) (e : ge) {struct e} : option ge :=
  match e with
  | XVar i => if Nat.eqb i k then Some (XVar k) else None
  | XCons h (XVar i) =>
      if Nat.eqb i k && negb (uses k h) then
        match emv kc h with
        | Some (a, b) =>
            if m then match pmerge (S k) (ren S b) with Some b' => Some (XLet a b') | None => None end
            else Some (XWith [a; XVar k] c)
        | None => None
        end
      else None
  | XIf a b d =>
      if uses k a then None else
      match psub m c k kc b, psub m c k kc d with Some b', Some d' => Some (XIf a b' d') | _, _ => None end
  | XLet a b =>
      if uses k a then None else
      match psub m c (S k) (map S kc) b with Some b' => Some (XLet a b') | None => None end
  | XWith es b =>
      match wpos k es, vpos es kc with
      | Some j, Some kc' => match psub m c j kc' b with Some b' => Some (XWith es b') | None => None end
      | _, _ => None
      end
  | XRange lo hi (XVar i) b =>
      if Nat.eqb i k && negb (uses k lo) && negb (uses k hi) && negb (uses (S (S k)) b) then
        match psub m c 1 (map (fun i => S (S i)) kc) b with
        | Some b' => Some (XRange lo hi (XVar k) (XLet (rixp lo hi) (ren (up S) b')))
        | None => None
        end
      else None
  | _ => None
  end.

Lemma rix_uses : forall lo hi i, uses i lo = false -> uses i hi = false -> uses (S (S i)) (rix lo hi) = false.
Proof.
  intros lo hi i Ul Uh. unfold rix, sh2. cbn [uses existsb].
  rewrite !ren_uses; [reflexivity | |]; intros j Hj; injection Hj as ->; assumption.
Qed.

Lemma lo0_ok : forall lo, lo0 lo = true -> lo = XConst (GI 0).
Proof.
  intros lo H. destruct lo; cbn in H; try discriminate.
  match goal with g : gv |- _ => destruct g; try discriminate end.
  match goal with z : Z |- _ => destruct z; try discriminate end. reflexivity.
Qed.

Lemma rixp_uses : forall lo hi i, uses i lo = false -> uses i hi = false -> uses (S (S i)) (rixp lo hi) = false.
Proof.
  intros lo hi i Ul Uh. unfold rixp. destruct (lo0 lo); [| exact (rix_uses lo hi i Ul Uh)].
  unfold sh2. cbn [uses existsb].
  rewrite ren_uses; [reflexivity |]; intros j Hj; injection Hj as ->; assumption.
Qed.

Lemma psub_uses : forall m c e k kc e', psub m c k kc e = Some e' ->
  forall i, i <> k -> uses i e' = true -> uses i e = true.
Proof.
  intros m c e.
  induction e as [ i0 | i0 | c0 | a0 b IHa IHb | es b IHes IHb | cd a0 b IHc IHa IHb | es IHes | n i0 a0 IHa | a0 IHa | a0 IHa
                 | a0 l0 r0 IHa IHl IHr | | h t IHh IHt | l0 i0 b IHl IHi IHb | lo hi i0 b IHlo IHhi IHi IHb
                 | n s cw b IHn IHs IHc IHb | a0 b IHa IHb | l0 n cm IHl IHn IHc | p es IHes | ] using fge_ind;
    intros k kc e' B i Hi U; cbn [psub] in B; try discriminate.
  - destruct (Nat.eqb i0 k) eqn:E; [| discriminate]. injection B as <-. cbn [uses] in U |- *.
    apply Nat.eqb_eq in E. apply Nat.eqb_eq in U. lia.
  - destruct (uses k a0) eqn:Ua; [discriminate |]. destruct (psub m c (S k) (map S kc) b) as [b'|] eqn:Eb; [| discriminate].
    injection B as <-. cbn [uses] in U |- *. apply orb_true_iff in U as [U | U]; [rewrite U; reflexivity |].
    rewrite (IHb (S k) (map S kc) b' Eb (S i)); [apply orb_true_r | lia | exact U].
  - destruct (wpos k es) as [j|]; [| discriminate]. destruct (vpos es kc) as [kc'|]; [| discriminate].
    destruct (psub m c j kc' b) as [b'|]; [| discriminate]. injection B as <-. exact U.
  - destruct (uses k cd) eqn:Uc; [discriminate |].
    destruct (psub m c k kc a0) as [a'|] eqn:Ea; [| discriminate].
    destruct (psub m c k kc b) as [b'|] eqn:Eb; [| discriminate]. injection B as <-.
    cbn [uses] in U |- *. repeat rewrite orb_true_iff in U |- *.
    destruct U as [[U | U] | U]; [left; left; exact U | left; right; exact (IHa k kc a' Ea i Hi U) | right; exact (IHb k kc b' Eb i Hi U)].
  - destruct t as [iv | | | | | | | | | | | | | | | | | | | ]; try discriminate.
    destruct (Nat.eqb iv k && negb (uses k h)) eqn:C; [| discriminate].
    destruct (emv kc h) as [[a b]|] eqn:Em; [| discriminate]. apply emv_ok in Em. subst h.
    cbn [uses] in U |- *. apply orb_true_iff. left.
    cbn [uses existsb]. destruct m.
    + destruct (pmerge (S k) (ren S b)) as [b'|] eqn:Pm; [| discriminate]. injection B as <-.
      cbn [uses] in U. apply orb_true_iff in U as [U | U]; [rewrite U; rewrite !orb_true_r; reflexivity |].
      pose proof (pmerge_uses _ _ _ Pm (S i) ltac:(lia) U) as U2.
      destruct (uses i b) eqn:Ub; [rewrite !orb_true_r; reflexivity |].
      rewrite (ren_uses b S (S i)) in U2; [discriminate |]. intros j Hj. injection Hj as ->. exact Ub.
    + injection B as <-. cbn [uses existsb] in U. rewrite orb_false_r in U.
      apply orb_true_iff in U as [U | U]; [rewrite U; rewrite !orb_true_r; reflexivity |].
      apply Nat.eqb_eq in U. lia.
  - destruct i0 as [iv | | | | | | | | | | | | | | | | | | | ]; try discriminate.
    destruct (Nat.eqb iv k && negb (uses k lo) && negb (uses k hi) && negb (uses (S (S k)) b)) eqn:C; [| discriminate].
    destruct (psub m c 1 (map (fun i => S (S i)) kc) b) as [b'|] eqn:Eb; [| discriminate]. injection B as <-.
    repeat rewrite andb_true_iff in C. destruct C as [[[C1 _] _] _]. apply Nat.eqb_eq in C1. subst iv.
    cbn [uses] in U |- *. repeat rewrite orb_true_iff in U |- *.
    destruct U as [[[U | U] | U] | U]; [left; left; left; exact U | left; left; right; exact U | left; right; exact U |].
    cbn [uses] in U. apply orb_true_iff in U as [U | U].
    + destruct (uses i lo) eqn:Ul; [left; left; left; reflexivity |].
      destruct (uses i hi) eqn:Uh; [left; left; right; reflexivity |].
      rewrite (rixp_uses lo hi i Ul Uh) in U. discriminate.
    + right. destruct (uses (S (S i)) b') eqn:Ub'.
      * exact (IHb 1 _ b' Eb (S (S i)) ltac:(lia) Ub').
      * rewrite (ren_uses b' (up S) (S (S (S i)))) in U; [discriminate |].
        intros j Hj. destruct j as [|j]; cbn [up] in Hj; [discriminate |]. injection Hj as ->. exact Ub'.
Qed.

(** ** What they compute *)

(** The page's step: the value's second field (a string) appended. *)
Definition pstep (acc v : gv) : option gv :=
  match acc, v with GS p, GT [_; GS s] => Some (GS (String.append p s)) | _, _ => None end.

Fixpoint foldp (V : list gv) (a : gv) : option gv :=
  match V with
  | [] => Some a
  | v :: V' => match pstep a v with Some a' => foldp V' a' | None => None end
  end.

Lemma foldp_app : forall V W a, foldp (V ++ W) a = match foldp V a with Some x => foldp W x | None => None end.
Proof.
  induction V as [|v V IH]; intros W a; cbn [app foldp]; [reflexivity |].
  destruct (pstep a v); [apply IH | reflexivity].
Qed.

Definition fst2 (v : gv) : gv := match v with GT [x; _] => x | _ => GU end.

Lemma rix_eval : forall G rho lo hi nl nh t x vr,
  geval G rho lo = Some (GI nl) -> geval G rho hi = Some (GI nh) ->
  geval G (GI t :: x :: rho) (rix lo hi) = Some vr -> vr = GI ((nh - 1) - (t - nl)).
Proof.
  intros G rho lo hi nl nh t x vr Elo Ehi Er. unfold rix in Er. rewrite geval_prim in Er. cbn [gevals] in Er.
  rewrite !geval_prim in Er. cbn [gevals geval nth_error] in Er.
  rewrite !sh2_eval, Ehi, Elo in Er. cbv beta iota in Er.
  destruct (prim_sem (PBin OSub) [GI nh; GI 1]) as [v1|] eqn:V1; [| discriminate].
  apply sub_inv in V1. subst v1.
  destruct (prim_sem (PBin OSub) [GI t; GI nl]) as [v2|] eqn:V2; [| discriminate].
  apply sub_inv in V2. subst v2. apply sub_inv in Er. exact Er.
Qed.

Lemma rixp_eval : forall G rho lo hi nl nh t x vr,
  geval G rho lo = Some (GI nl) -> geval G rho hi = Some (GI nh) ->
  geval G (GI t :: x :: rho) (rixp lo hi) = Some vr -> vr = GI ((nh - 1) - (t - nl)).
Proof.
  intros G rho lo hi nl nh t x vr Elo Ehi Er. unfold rixp in Er.
  destruct (lo0 lo) eqn:L; [| exact (rix_eval G rho lo hi nl nh t x vr Elo Ehi Er)].
  apply lo0_ok in L. subst lo. rewrite geval_const in Elo. injection Elo as <-.
  rewrite geval_prim in Er. cbn [gevals] in Er.
  rewrite !geval_prim in Er. cbn [gevals geval nth_error] in Er.
  rewrite !sh2_eval, Ehi in Er. cbv beta iota in Er.
  destruct (prim_sem (PBin OSub) [GI nh; GI 1]) as [v1|] eqn:V1; [| discriminate].
  apply sub_inv in V1. subst v1. apply sub_inv in Er. subst vr. f_equal. lia.
Qed.

(** A value's string's length (its second field). *)
Definition slen (v : gv) : nat := match v with GT [_; GS s] => String.length s | _ => 0 end.

(** Both substitutions returned: [e] puts [map (pk K) V] in front of every
    list, the page is [V]'s strings appended in order (none empty), the
    light run is its step's left fold over [V]'s first fields. *)
Theorem psub_ok : forall c e k kc e1 e2, psub true c k kc e = Some e1 -> psub false c k kc e = Some e2 ->
  forall G pre post KK a1 a2 r1 r2, length pre = k ->
  (forall b, gevals G (pre ++ b :: post) (map XVar kc) = KK) ->
  geval G (pre ++ a1 :: post) e1 = Some r1 -> geval G (pre ++ a2 :: post) e2 = Some r2 ->
  exists V, foldp V a1 = Some r1 /\ foldlc G c (map fst2 V) a2 = Some r2 /\ Forall (fun v => 0 < slen v) V /\
    forall K, (V = [] \/ KK = Some K) -> forall l, geval G (pre ++ GL l :: post) e = Some (GL (map (pk K) V ++ l)).
Proof.
  intros c e.
  induction e as [ i | i | cc | a0 b IHa IHb | es b IHes IHb | cd a0 b IHc IHa IHb | es IHes | n i a0 IHa | a0 IHa | a0 IHa
                 | a0 l0 r0 IHa IHl IHr | | h t IHh IHt | l0 i0 b IHl IHi IHb | lo hi i0 b IHlo IHhi IHi IHb
                 | n s cw b IHn IHs IHc IHb | a0 b IHa IHb | l0 n cm IHl IHn IHc | p es IHes | ] using fge_ind;
    intros k kc e1 e2 B1 B2 G pre post KK a1 a2 r1 r2 L HK H1 H2; cbn [psub] in B1, B2; try discriminate.
  - (* the accumulator *)
    destruct (Nat.eqb i k) eqn:Ei; [| discriminate]. apply Nat.eqb_eq in Ei. subst i.
    injection B1 as <-. injection B2 as <-.
    rewrite geval_var, <- L, nth_mid in H1, H2. injection H1 as <-. injection H2 as <-.
    exists []. split; [reflexivity | split; [reflexivity | split; [constructor |]]].
    intros K _ l. rewrite geval_var, <- L, nth_mid. reflexivity.
  - (* XLet *)
    destruct (uses k a0) eqn:Ua; [discriminate |].
    destruct (psub true c (S k) (map S kc) b) as [b1|] eqn:Eb1; [| discriminate].
    destruct (psub false c (S k) (map S kc) b) as [b2|] eqn:Eb2; [| discriminate].
    injection B1 as <-. injection B2 as <-. rewrite <- L in Ua.
    destruct (geval G (pre ++ a1 :: post) a0) as [va|] eqn:Ea; [| rewrite (let_none _ _ _ _ Ea) in H1; discriminate].
    rewrite (let_some _ _ _ _ _ Ea) in H1.
    rewrite (let_some G _ a0 b2 va) in H2 by (rewrite (geval_upd G a0 pre post a2 a1 Ua); exact Ea).
    assert (HK' : forall bb, gevals G ((va :: pre) ++ bb :: post) (map XVar (map S kc)) = KK)
      by (intros bb; cbn [app]; rewrite gevals_vars_S; apply HK).
    destruct (IHb (S k) (map S kc) b1 b2 Eb1 Eb2 G (va :: pre) post KK a1 a2 r1 r2 (f_equal S L) HK' H1 H2)
      as [V [F1 [F2 [FN HE]]]].
    exists V. split; [exact F1 | split; [exact F2 | split; [exact FN |]]]. intros K HKK l.
    rewrite (let_some G _ a0 b va); [exact (HE K HKK l) |]. rewrite (geval_upd G a0 pre post (GL l) a1 Ua). exact Ea.
  - (* XWith *)
    destruct (wpos k es) as [j|] eqn:W; [| discriminate]. destruct (vpos es kc) as [kc'|] eqn:Vp; [| discriminate].
    destruct (psub true c j kc' b) as [b1|] eqn:Eb1; [| discriminate].
    destruct (psub false c j kc' b) as [b2|] eqn:Eb2; [| discriminate].
    injection B1 as <-. injection B2 as <-. rewrite geval_with in H1, H2.
    destruct (gevals G (pre ++ a1 :: post) es) as [vs|] eqn:Es; [| discriminate].
    destruct (wpos_evals G k es j pre post a1 vs W L Es) as [pre' [post' [Lp Hb]]].
    rewrite (Hb a1) in Es. injection Es as <-. rewrite (Hb a2) in H2.
    assert (HK' : forall bb, gevals G (pre' ++ bb :: post') (map XVar kc') = KK)
      by (intros bb; rewrite (vpos_ok G (pre ++ bb :: post) es _ kc kc' Vp (Hb bb)); apply HK).
    destruct (IHb j kc' b1 b2 Eb1 Eb2 G pre' post' KK a1 a2 r1 r2 Lp HK' H1 H2) as [V [F1 [F2 [FN HE]]]].
    exists V. split; [exact F1 | split; [exact F2 | split; [exact FN |]]]. intros K HKK l.
    rewrite geval_with, (Hb (GL l)). exact (HE K HKK l).
  - (* XIf *)
    destruct (uses k cd) eqn:Uc; [discriminate |].
    destruct (psub true c k kc a0) as [x1|] eqn:Ex1; [| discriminate].
    destruct (psub true c k kc b) as [y1|] eqn:Ey1; [| discriminate].
    destruct (psub false c k kc a0) as [x2|] eqn:Ex2; [| discriminate].
    destruct (psub false c k kc b) as [y2|] eqn:Ey2; [| discriminate].
    injection B1 as <-. injection B2 as <-. rewrite <- L in Uc.
    rewrite geval_if in H1, H2. rewrite (geval_upd G cd pre post a2 a1 Uc) in H2.
    destruct (geval G (pre ++ a1 :: post) cd) as [vc|] eqn:Ec; [| discriminate].
    assert (Ec' : forall l, geval G (pre ++ GL l :: post) cd = Some vc)
      by (intros l; rewrite (geval_upd G cd pre post (GL l) a1 Uc); exact Ec).
    destruct vc as [| [] | | | | | | | | |]; try discriminate.
    + destruct (IHa k kc x1 x2 Ex1 Ex2 G pre post KK a1 a2 r1 r2 L HK H1 H2) as [V [F1 [F2 [FN HE]]]].
      exists V. split; [exact F1 | split; [exact F2 | split; [exact FN |]]]. intros K HKK l.
      rewrite geval_if, Ec'. exact (HE K HKK l).
    + destruct (IHb k kc y1 y2 Ey1 Ey2 G pre post KK a1 a2 r1 r2 L HK H1 H2) as [V [F1 [F2 [FN HE]]]].
      exists V. split; [exact F1 | split; [exact F2 | split; [exact FN |]]]. intros K HKK l.
      rewrite geval_if, Ec'. exact (HE K HKK l).
  - (* an emission *)
    destruct t as [iv | | | | | | | | | | | | | | | | | | | ]; try discriminate.
    destruct (Nat.eqb iv k && negb (uses k h)) eqn:C; [| discriminate].
    destruct (emv kc h) as [[a b]|] eqn:Em; [| discriminate].
    destruct (pmerge (S k) (ren S b)) as [b'|] eqn:Pm; [| discriminate].
    injection B1 as <-. injection B2 as <-.
    apply andb_true_iff in C as [C1 C2]. apply Nat.eqb_eq in C1. subst iv. apply negb_true_iff in C2.
    apply emv_ok in Em. subst h. rewrite <- L in C2. cbn [uses existsb] in C2. rewrite !orb_false_r in C2.
    apply orb_false_iff in C2 as [Ck C2]. apply orb_false_iff in C2 as [Ua Ub].
    destruct (geval G (pre ++ a1 :: post) a) as [va|] eqn:Ea; [| rewrite (let_none _ _ _ _ Ea) in H1; discriminate].
    rewrite (let_some _ _ _ _ _ Ea) in H1.
    destruct (pmerge_ok _ _ _ Pm G _ r1 H1) as [p [s [Hp [Hs [-> Hn]]]]].
    cbn [nth_error] in Hp. rewrite <- L, nth_mid in Hp. injection Hp as ->.
    rewrite (geval_ren b S G (pre ++ GS p :: post) (va :: pre ++ GS p :: post)) in Hs by (intros i _; reflexivity).
    rewrite geval_with in H2. cbn [gevals] in H2. rewrite (geval_upd G a pre post a2 (GS p) Ua), Ea in H2.
    rewrite geval_var, <- L, nth_mid in H2.
    exists [GT [va; GS s]]. split; [reflexivity | split; [cbn [map fst2 foldlc]; rewrite H2; reflexivity |]].
    split; [constructor; [exact Hn | constructor] |].
    intros K [HKK | HKK] l; [discriminate |].
    rewrite geval_cons, geval_tup. cbn [gevals]. rewrite geval_tup, (HK (GL l)), HKK, geval_tup. cbn [gevals].
    rewrite (geval_upd G a pre post (GL l) (GS p) Ua), Ea, (geval_upd G b pre post (GL l) (GS p) Ub), Hs.
    rewrite geval_var, <- L, nth_mid. reflexivity.
  - (* a scan *)
    destruct i0 as [iv | | | | | | | | | | | | | | | | | | | ]; try discriminate.
    destruct (Nat.eqb iv k && negb (uses k lo) && negb (uses k hi) && negb (uses (S (S k)) b)) eqn:C; [| discriminate].
    destruct (psub true c 1 (map (fun i => S (S i)) kc) b) as [b1|] eqn:Eb1; [| discriminate].
    destruct (psub false c 1 (map (fun i => S (S i)) kc) b) as [b2|] eqn:Eb2; [| discriminate].
    injection B1 as <-. injection B2 as <-.
    repeat rewrite andb_true_iff in C. destruct C as [[[C1 C2] C3] C4].
    apply Nat.eqb_eq in C1. subst iv. apply negb_true_iff in C2, C3, C4. rewrite <- L in C2, C3, C4.
    assert (U1 : uses (S (S (length pre))) b1 = false).
    { destruct (uses (S (S (length pre))) b1) eqn:U; [| reflexivity].
      rewrite (psub_uses _ _ _ _ _ _ Eb1 (S (S (length pre))) ltac:(lia) U) in C4. discriminate. }
    assert (U2 : uses (S (S (length pre))) b2 = false).
    { destruct (uses (S (S (length pre))) b2) eqn:U; [| reflexivity].
      rewrite (psub_uses _ _ _ _ _ _ Eb2 (S (S (length pre))) ltac:(lia) U) in C4. discriminate. }
    rewrite geval_range in H1, H2. cbn [geval] in H1, H2. rewrite <- L, nth_mid in H1, H2.
    rewrite (geval_upd G lo pre post a1 (GL []) C2), (geval_upd G hi pre post a1 (GL []) C3) in H1.
    rewrite (geval_upd G lo pre post a2 (GL []) C2), (geval_upd G hi pre post a2 (GL []) C3) in H2.
    destruct (geval G (pre ++ GL [] :: post) lo) as [[| | nl | | | | | | | |]|] eqn:Elo; try discriminate.
    destruct (geval G (pre ++ GL [] :: post) hi) as [[| | nh | | | | | | | |]|] eqn:Ehi; try discriminate.
    remember (Z.to_nat (nh - nl)) as n eqn:Hn.
    (* one round of a turned-around loop: the original's round at index [nl + m] *)
    assert (RB : forall (bb : ge) aa m x r0, uses (S (S (length pre))) bb = false ->
      geval G (GI (nh - Z.of_nat (S m)) :: x :: pre ++ aa :: post) (XLet (rixp lo hi) (ren (up S) bb)) = Some r0 ->
      geval G (GI (nl + Z.of_nat m) :: x :: pre ++ GL [] :: post) bb = Some r0).
    { intros bb aa m x r0 Ub Hm.
      destruct (geval G (GI (nh - Z.of_nat (S m)) :: x :: pre ++ aa :: post) (rixp lo hi)) as [vr|] eqn:Er;
        [| rewrite (let_none _ _ _ _ Er) in Hm; discriminate].
      assert (Elo' : geval G (pre ++ aa :: post) lo = Some (GI nl)) by (rewrite (geval_upd G lo pre post aa (GL []) C2); exact Elo).
      assert (Ehi' : geval G (pre ++ aa :: post) hi = Some (GI nh)) by (rewrite (geval_upd G hi pre post aa (GL []) C3); exact Ehi).
      pose proof (rixp_eval G _ lo hi nl nh _ x vr Elo' Ehi' Er) as ->.
      rewrite (let_some _ _ _ _ _ Er) in Hm.
      rewrite (geval_ren bb (up S) G (GI (nh - 1 - (nh - Z.of_nat (S m) - nl)) :: x :: pre ++ aa :: post)) in Hm
        by (intros [|i] _; reflexivity).
      replace (nh - 1 - (nh - Z.of_nat (S m) - nl))%Z with (nl + Z.of_nat m)%Z in Hm by lia.
      pose proof (geval_upd G bb (GI (nl + Z.of_nat m) :: x :: pre) post aa (GL []) ltac:(cbn [length]; exact Ub)) as U.
      cbn [app] in U. rewrite <- U. exact Hm. }
    assert (HK' : forall x bb, gevals G ([GI x] ++ bb :: pre ++ GL [] :: post) (map XVar (map (fun i => S (S i)) kc)) = KK)
      by (intros x bb; cbn [app]; rewrite gevals_vars_SS; apply HK).
    assert (RF : forall m r1 r2,
      range_go G (pre ++ a1 :: post) (XLet (rixp lo hi) (ren (up S) b1)) nh a1 m = Some r1 ->
      range_go G (pre ++ a2 :: post) (XLet (rixp lo hi) (ren (up S) b2)) nh a2 m = Some r2 ->
      exists Vs, length Vs = m /\
        (forall j, j < m -> forall K, (nth j Vs [] = [] \/ KK = Some K) -> forall l l',
           geval G (GI (nl + Z.of_nat j) :: GL l' :: pre ++ GL l :: post) b = Some (GL (map (pk K) (nth j Vs []) ++ l'))) /\
        foldp (concat Vs) a1 = Some r1 /\ foldlc G c (map fst2 (concat Vs)) a2 = Some r2 /\
        Forall (fun v => 0 < slen v) (concat Vs)).
    { induction m as [|m IHm]; intros q1 q2 Hm1 Hm2.
      - cbn in Hm1, Hm2. injection Hm1 as <-. injection Hm2 as <-. exists [].
        split; [reflexivity | split; [intros; lia | split; [reflexivity | split; [reflexivity | constructor]]]].
      - cbn [range_go] in Hm1, Hm2.
        destruct (range_go G (pre ++ a1 :: post) (XLet (rixp lo hi) (ren (up S) b1)) nh a1 m) as [x1|] eqn:Ex1; [| discriminate].
        destruct (range_go G (pre ++ a2 :: post) (XLet (rixp lo hi) (ren (up S) b2)) nh a2 m) as [x2|] eqn:Ex2; [| discriminate].
        destruct (IHm x1 x2 eq_refl eq_refl) as [Vs [LV [PV [F1 [F2 FN]]]]].
        pose proof (RB b1 a1 m x1 q1 U1 Hm1) as R1. pose proof (RB b2 a2 m x2 q2 U2 Hm2) as R2.
        destruct (IHb 1 _ b1 b2 Eb1 Eb2 G [GI (nl + Z.of_nat m)] (pre ++ GL [] :: post) KK x1 x2 q1 q2 eq_refl
                    (HK' (nl + Z.of_nat m)%Z) R1 R2) as [V2 [G1 [G2 [GN HE2]]]].
        exists (Vs ++ [V2]). split; [rewrite length_app, LV; cbn; lia |]. split.
        + intros j Hj K HKK l l'. destruct (Nat.lt_ge_cases j m) as [Lt | Ge].
          * rewrite app_nth1 in HKK |- * by lia. exact (PV j Lt K HKK l l').
          * assert (j = m) by lia. subst j. rewrite app_nth2 in HKK |- * by lia. rewrite LV, Nat.sub_diag in HKK |- *.
            cbn [nth] in HKK |- *.
            pose proof (geval_upd G b (GI (nl + Z.of_nat m) :: GL l' :: pre) post (GL l) (GL []) C4) as U.
            cbn [app] in U. rewrite U. exact (HE2 K HKK l').
        + rewrite concat_app, foldp_app, F1, map_app, foldlc_app, F2. cbn [concat]. rewrite app_nil_r.
          split; [assumption | split; [assumption | apply Forall_app; split; assumption]]. }
    (* the original loop, from the last index down *)
    assert (RO : forall Vs K, length Vs = n -> (concat Vs = [] \/ KK = Some K) ->
      (forall j, j < n -> forall K, (nth j Vs [] = [] \/ KK = Some K) -> forall l l',
         geval G (GI (nl + Z.of_nat j) :: GL l' :: pre ++ GL l :: post) b = Some (GL (map (pk K) (nth j Vs []) ++ l'))) ->
      forall l m, m <= n -> range_go G (pre ++ GL l :: post) b nh (GL l) m = Some (GL (map (pk K) (concat (skipn (n - m) Vs)) ++ l))).
    { intros Vs K LV HKK PV l m. induction m as [|m IHm]; intros Hm.
      - cbn [range_go]. rewrite Nat.sub_0_r, <- LV, skipn_all. reflexivity.
      - cbn [range_go]. rewrite IHm by lia.
        replace (nh - Z.of_nat (S m))%Z with (nl + Z.of_nat (n - S m))%Z by lia.
        assert (HKj : nth (n - S m) Vs [] = [] \/ KK = Some K).
        { destruct HKK as [HKK | HKK]; [left | right; exact HKK].
          destruct (nth (n - S m) Vs []) as [|v w] eqn:Nv; [reflexivity |].
          assert (In v (concat Vs)) as Hin; [| rewrite HKK in Hin; destruct Hin].
          apply in_concat. exists (nth (n - S m) Vs []). split; [apply nth_In; lia | rewrite Nv; left; reflexivity]. }
        rewrite (PV (n - S m) ltac:(lia) K HKj l (map (pk K) (concat (skipn (n - m) Vs)) ++ l)).
        rewrite (skipn_nth Vs (n - S m)) by lia. replace (S (n - S m)) with (n - m) by lia.
        cbn [concat]. rewrite map_app, app_assoc. reflexivity. }
    destruct (RF n r1 r2 H1 H2) as [Vs [LV [PV [F1 [F2 FN]]]]]. exists (concat Vs).
    split; [exact F1 | split; [exact F2 | split; [exact FN |]]].
    intros K HKK l. rewrite geval_range. cbn [geval].
    rewrite (geval_upd G lo pre post (GL l) (GL []) C2), Elo, (geval_upd G hi pre post (GL l) (GL []) C3), Ehi, <- L, nth_mid.
    rewrite <- Hn, (RO Vs K LV HKK PV l n (le_n n)), Nat.sub_diag. reflexivity.
Qed.

Print Assumptions psub_ok.

(** ** The light run's steps: first fields increasing

    The light run checks the values' order only (each next first field
    above the last by [PCmp], which also decodes it); how many values came
    is bounded by the page's length instead ([nelit]: each value adds a
    byte; [GirFuseRespProg.inner] checks the length). Two steps (row at
    local 0, accumulator at 1):
    - [lsi], when the first fields are integers: the accumulator is the
      last one, started at a constant below them all ([Gir.int_min]; a
      first field equal to it bails), each next one above it by the native
      integer comparison ([PBin OLt], which the Wasm compiler emits inline:
      [lt_step]). No allocation, no call.
    - [lsg], for any first fields: [GInl GU] before the first value (which
      must decode: [PRowEq] of it with itself), then [GInr last]. *)
Definition lsi : ge :=
  XIf (XPrim (PBin OLt) [XVar 1; XVar 0]) (XVar 0) XBail.

Definition lsg : ge :=
  XCase (XVar 1)
    (XIf (XPrim PRowEq [XTup [XVar 1]; XTup [XVar 1]]) (XInr (XVar 1)) XBail)
    (XIf (XPrim (PBin OEq) [XPrim PCmp [XVar 0; XVar 1]; XConst (GI (-1))]) (XInr (XVar 1)) XBail).

Lemma geval_case : forall G rho a l r, geval G rho (XCase a l r) =
  match geval G rho a with Some (GInl v) => geval G (v :: rho) l | Some (GInr v) => geval G (v :: rho) r | _ => None end.
Proof. reflexivity. Qed.

Lemma geval_inr : forall G rho a, geval G rho (XInr a) = match geval G rho a with Some v => Some (GInr v) | None => None end.
Proof. reflexivity. Qed.

Lemma add_inv : forall a b v, prim_sem (PBin OAdd) [GI a; GI b] = Some v -> v = GI (a + b) /\ in_range (a + b) = true.
Proof.
  intros a b v H. destruct (in_range (a + b)) eqn:E.
  - cbn in H. rewrite E in H. injection H as <-. split; reflexivity.
  - cbn in H. rewrite E in H. discriminate.
Qed.

Lemma pcmp_dec2 : forall x y z, prim_sem PCmp [x; y] = Some z -> exists u, dec y = Some u.
Proof.
  intros x y z H. cbn [prim_sem] in H. destruct (dec x); [| discriminate].
  destruct (dec y) as [w|]; [exists w; reflexivity | discriminate].
Qed.

(** One checked step: [PCmp x v = -1] then [k]. *)
Lemma cmp_step : forall G rho x v k r,
  geval G rho (XIf (XPrim (PBin OEq) [XPrim PCmp [x; v]; XConst (GI (-1))]) k XBail) = Some r ->
  exists a b, geval G rho x = Some a /\ geval G rho v = Some b /\ gcmp a b = Lt /\ (exists u, dec b = Some u) /\
    geval G rho k = Some r.
Proof.
  intros G rho x v k r H. rewrite geval_if, geval_prim in H. cbn [gevals] in H. rewrite geval_prim in H. cbn [gevals] in H.
  rewrite geval_const in H.
  destruct (geval G rho x) as [a|]; [| discriminate]. destruct (geval G rho v) as [b|]; [| discriminate].
  cbv beta iota in H.
  destruct (prim_sem PCmp [a; b]) as [z|] eqn:Ez; cbv beta iota in H; [| discriminate].
  destruct (prim_sem (PBin OEq) [z; GI (-1)]) as [[| [] | | | | | | | | |]|] eqn:Eq; cbv beta iota in H; try discriminate.
  all: try (rewrite geval_bail in H; discriminate).
  apply eq_m1 in Eq. subst z. exists a, b.
  split; [reflexivity | split; [reflexivity | split; [exact (pcmp_lt a b Ez) | split; [exact (pcmp_dec2 a b _ Ez) | exact H]]]].
Qed.

(** One checked step on integers: [x < v] (the native comparison: no call)
    then [k]. [PBin OLt] returns only on two integers, where it is
    [value_cmp]'s [Lt]. *)
Lemma lt_step : forall G rho x v k r,
  geval G rho (XIf (XPrim (PBin OLt) [x; v]) k XBail) = Some r ->
  exists a b, geval G rho x = Some a /\ geval G rho v = Some b /\ gcmp a b = Lt /\ (exists u, dec b = Some u) /\
    geval G rho k = Some r.
Proof.
  intros G rho x v k r H. rewrite geval_if, geval_prim in H. cbn [gevals] in H.
  destruct (geval G rho x) as [a|]; [| discriminate]. destruct (geval G rho v) as [b|]; [| discriminate].
  cbv beta iota in H.
  destruct (prim_sem (PBin OLt) [a; b]) as [[| [] | | | | | | | | |]|] eqn:E; cbv beta iota in H; try discriminate.
  all: try (rewrite geval_bail in H; discriminate).
  exists a, b. cbn [prim_sem] in E. unfold gcmp.
  destruct (dec a) as [u|]; [| discriminate]. destruct (dec b) as [w|]; [| discriminate].
  split; [reflexivity | split; [reflexivity |]].
  destruct u; destruct w; cbn in E; try discriminate.
  split; [| split; [eexists; reflexivity | exact H]].
  injection E as E. apply Z.ltb_lt in E. cbn. apply Z.compare_lt_iff. exact E.
Qed.

Lemma lsi_ok : forall G ids z r, foldlc G lsi ids z = Some r ->
  gsorted gcmp (z :: ids) = true /\ Forall (fun v => exists u, dec v = Some u) ids.
Proof.
  intros G ids. induction ids as [|v ids IH]; intros z r H; cbn [foldlc] in H; [split; [reflexivity | constructor] |].
  destruct (geval G [v; z] lsi) as [a'|] eqn:E; [| discriminate].
  destruct (lt_step _ _ _ _ _ _ E) as [a [b [Ha [Hb [C [D Hk]]]]]].
  cbn in Ha, Hb, Hk. injection Ha as <-. injection Hb as <-. injection Hk as <-.
  destruct (IH v r H) as [S F]. split; [rewrite gsorted_cons2, C; exact S | constructor; [exact D | exact F]].
Qed.

Lemma lsg_go : forall G ids x r, foldlc G lsg ids (GInr x) = Some r ->
  gsorted gcmp (x :: ids) = true /\ Forall (fun v => exists u, dec v = Some u) ids.
Proof.
  intros G ids. induction ids as [|v ids IH]; intros x r H; cbn [foldlc] in H; [split; [reflexivity | constructor] |].
  destruct (geval G [v; GInr x] lsg) as [a'|] eqn:E; [| discriminate].
  unfold lsg in E. rewrite geval_case, geval_var in E. cbn [nth_error] in E.
  destruct (cmp_step _ _ _ _ _ _ E) as [a [b [Ha [Hb [C [D Hk]]]]]].
  cbn in Ha, Hb, Hk. injection Ha as <-. injection Hb as <-. injection Hk as <-.
  destruct (IH v r H) as [S F]. split; [rewrite gsorted_cons2, C; exact S | constructor; [exact D | exact F]].
Qed.

Lemma lsg_ok : forall G ids r, foldlc G lsg ids (GInl GU) = Some r ->
  gsorted gcmp ids = true /\ Forall (fun v => exists u, dec v = Some u) ids.
Proof.
  intros G [|v ids] r H; cbn [foldlc] in H; [split; [reflexivity | constructor] |].
  destruct (geval G [v; GInl GU] lsg) as [a'|] eqn:E; [| discriminate].
  unfold lsg in E. rewrite geval_case, geval_var in E. cbn [nth_error] in E.
  rewrite geval_if, geval_prim in E. cbn [gevals] in E. rewrite !geval_tup in E. cbn [gevals] in E.
  rewrite geval_var in E. cbn [nth_error] in E.
  destruct (prim_sem PRowEq [GT [v]; GT [v]]) as [[| [] | | | | | | | | |]|] eqn:Eq; cbv beta iota in E; try discriminate.
  all: try (rewrite geval_bail in E; discriminate).
  destruct (roweq_true [v] Eq) as [u Du]. unfold decs in Du. cbn [map all_some] in Du.
  destruct (dec v) as [dv|] eqn:Dv; [| discriminate].
  rewrite geval_inr, geval_var in E. cbn [nth_error] in E. injection E as <-.
  destruct (lsg_go G ids v r H) as [S F]. split; [exact S | constructor; [exists dv; exact Dv | exact F]].
Qed.

Print Assumptions lsi_ok.
Print Assumptions lsg_ok.

(** The page's length bounds the number of values when none adds an empty
    string. *)
Lemma foldp_len : forall V o ps, foldp V (GS o) = Some (GS ps) -> Forall (fun v => 0 < slen v) V ->
  String.length o + length V <= String.length ps.
Proof.
  induction V as [|v V IH]; intros o ps H N; cbn [foldp] in H.
  - injection H as <-. cbn [length]. lia.
  - inversion N as [|? ? Nv N']; subst. unfold pstep in H.
    repeat (match goal with H : context [match ?x with _ => _ end] |- _ => is_var x; destruct x end); try discriminate.
    cbn [slen] in Nv. pose proof (IH _ _ H N') as L. rewrite slen_app in L. cbn [length]. lia.
Qed.

(** ** The values, sorted (plan step (b))

    The page's fold gives each value's shape [GT [x; GS s]]; the light
    run's gives the [x]s sorted and decodable; then the values are sorted
    and decodable (a pair compares its first fields first). *)

Lemma foldp_shape : forall V a r, foldp V a = Some r -> Forall (fun v => exists x s, v = GT [x; GS s]) V.
Proof.
  induction V as [|v V IH]; intros a r H; [constructor |]. cbn [foldp] in H.
  destruct (pstep a v) as [a'|] eqn:P; [| discriminate].
  constructor; [| exact (IH a' r H)].
  unfold pstep in P.
  repeat (match goal with P : context [match ?x with _ => _ end] |- _ => is_var x; destruct x end); try discriminate.
  eexists; eexists; reflexivity.
Qed.

Lemma gcmp_pairs : forall a b s t da db, dec a = Some da -> dec b = Some db -> value_cmp da db = Lt ->
  gcmp (GT [a; GS s]) (GT [b; GS t]) = Lt.
Proof. intros a b s t da db Da Db C. unfold gcmp. cbn [dec]. rewrite Da, Db. cbn [value_cmp]. rewrite C. reflexivity. Qed.

Lemma vals_sorted : forall V, Forall (fun v => exists x s, v = GT [x; GS s]) V ->
  gsorted gcmp (map fst2 V) = true -> Forall (fun v => exists u, dec v = Some u) (map fst2 V) ->
  gsorted gcmp V = true /\ Forall (fun v => exists u, dec v = Some u) V.
Proof.
  induction V as [|v V IH]; intros Sh So De; [split; [reflexivity | constructor] |].
  inversion Sh as [|? ? [x [s Ev]] Sh']; subst. inversion De as [|? ? [dx Dx] De']; subst.
  cbn [map fst2] in So, Dx.
  destruct (IH Sh' (gsorted_tail _ _ _ So) De') as [S1 D1]. split.
  - destruct V as [|w V']; [reflexivity |].
    inversion Sh' as [|? ? [y [t Ew]] _]; subst. cbn [map fst2] in So. rewrite gsorted_cons2 in So |- *.
    destruct (gcmp x y) eqn:C; try discriminate. unfold gcmp in C.
    rewrite Dx in C. destruct (dec y) as [dy|] eqn:Dy; [| discriminate].
    rewrite (gcmp_pairs x y s t dx dy Dx Dy C). exact S1.
  - constructor; [exists (VPair dx (VStr s)); cbn [dec]; rewrite Dx; reflexivity | exact D1].
Qed.

Print Assumptions vals_sorted.

(** ** A scan from its rounds (plan step (a))

    A scan whose round at index [nl + j] puts [nth j Es []] in front of
    any accumulator returns the rounds' lists in increasing index order:
    the rounds run from the last index down, each in front. *)
Lemma range_concat : forall G rho b nl nh (Es : list (list gv)), length Es = Z.to_nat (nh - nl) ->
  (forall j l, j < length Es -> geval G (GI (nl + Z.of_nat j) :: GL l :: rho) b = Some (GL (nth j Es [] ++ l))) ->
  forall l, range_go G rho b nh (GL l) (Z.to_nat (nh - nl)) = Some (GL (concat Es ++ l)).
Proof.
  intros G rho b nl nh Es LE PE l.
  assert (RO : forall m, m <= length Es ->
    range_go G rho b nh (GL l) m = Some (GL (concat (skipn (length Es - m) Es) ++ l))).
  { induction m as [|m IHm]; intros Hm.
    - cbn [range_go]. rewrite Nat.sub_0_r, skipn_all. reflexivity.
    - cbn [range_go]. rewrite IHm by lia.
      replace (nh - Z.of_nat (S m))%Z with (nl + Z.of_nat (length Es - S m))%Z by lia.
      rewrite (PE (length Es - S m) (concat (skipn (length Es - m) Es) ++ l)) by lia.
      rewrite (skipn_nth Es (length Es - S m)) by lia. replace (S (length Es - S m)) with (length Es - m) by lia.
      cbn [concat]. rewrite app_assoc. reflexivity. }
  rewrite <- LE, (RO (length Es) (le_n _)), Nat.sub_diag. reflexivity.
Qed.

Print Assumptions range_concat.
