(** * Facts about GIR values: decoding, rows, sorting *)

From Stdlib Require Import ZArith String List Bool Lia Sorting.Sorted.
From OC Require Import Types Order Expr Rules Safety Gir.
Import ListNotations.

(** An induction principle that sees inside lists. *)
Section GvInd.
  Variable P : gv -> Prop.
  Hypotheses (HU : P GU) (HB : forall b, P (GB b)) (HI : forall n, P (GI n)) (HS : forall s, P (GS s))
    (HT : forall l, Forall P l -> P (GT l)) (HInl : forall a, P a -> P (GInl a)) (HInr : forall a, P a -> P (GInr a))
    (HL : forall l, Forall P l -> P (GL l)) (HA : forall l, Forall P l -> P (GA l)) (HRaw : forall v, P (GRaw v))
    (HRef : forall n l, Forall P l -> P (GRef n l)).

  Fixpoint gv_ind' (g : gv) : P g :=
    let fix go (l : list gv) : Forall P l :=
      match l with [] => Forall_nil P | x :: r => Forall_cons x (gv_ind' x) (go r) end in
    match g with
    | GU => HU | GB b => HB b | GI n => HI n | GS s => HS s
    | GT l => HT l (go l) | GInl a => HInl a (gv_ind' a) | GInr a => HInr a (gv_ind' a)
    | GL l => HL l (go l) | GA l => HA l (go l) | GRaw v => HRaw v | GRef n l => HRef n l (go l)
    end.
End GvInd.

(** The native form of a value, ignoring the integer range. *)
Fixpoint nat_of (v : value) : gv :=
  match v with
  | VUnit => GU | VBool b => GB b | VInt z => GI z | VStr s => GS s
  | VPair a b => GT [nat_of a; nat_of b]
  | VInl a => GInl (nat_of a) | VInr a => GInr (nat_of a)
  | VNil => GL []
  | VCons h t => match nat_of t with GL l => GL (nat_of h :: l) | _ => GT [] end
  end.

Lemma dec_nat : forall g v, dec g = Some v -> g = nat_of v.
Proof.
  induction g as [| b | n | s | l IH | a IH | a IH | l IH | l IH | w | rn rl IHr] using gv_ind'; intros v H; cbn [dec] in H;
    try discriminate; try (injection H as <-; reflexivity).
  - destruct l as [| a [| b [| ? ?]]]; try discriminate.
    inversion IH as [| ? ? Ha Hr]; subst. inversion Hr as [| ? ? Hb _]; subst.
    destruct (dec a) as [x|] eqn:Ea; [| discriminate]. destruct (dec b) as [y|] eqn:Eb; [| discriminate].
    injection H as <-. cbn. rewrite <- (Ha x eq_refl), <- (Hb y eq_refl). reflexivity.
  - destruct (dec a) as [x|] eqn:Ea; [| discriminate]. injection H as <-. cbn. rewrite <- (IH x eq_refl). reflexivity.
  - destruct (dec a) as [x|] eqn:Ea; [| discriminate]. injection H as <-. cbn. rewrite <- (IH x eq_refl). reflexivity.
  - revert v H. induction l as [| h t IHl]; intros v H; [injection H as <-; reflexivity |].
    inversion IH as [| ? ? Hh Ht]; subst.
    change (match dec h, dec (GL t) with Some x, Some y => Some (VCons x y) | _, _ => None end = Some v) in H.
    destruct (dec h) as [x|] eqn:Eh; [| discriminate]. destruct (dec (GL t)) as [y|] eqn:Et; [| discriminate].
    injection H as <-. cbn. rewrite <- (IHl Ht y Et). rewrite <- (Hh x eq_refl). reflexivity.
Qed.

Lemma dec_cons_inv : forall g x y, dec g = Some (VCons x y) ->
  exists a l, g = GL (a :: l) /\ dec a = Some x /\ dec (GL l) = Some y.
Proof.
  intros g x y H. pose proof (dec_nat _ _ H) as E. subst g. cbn [nat_of] in *.
  destruct (nat_of y) eqn:Ey; try (cbn in H; discriminate H).
  exists (nat_of x), l. split; [reflexivity |].
  change (match dec (nat_of x), dec (GL l) with Some x, Some y => Some (VCons x y) | _, _ => None end = Some (VCons x y)) in H.
  destruct (dec (nat_of x)) eqn:Dx; [| discriminate]. destruct (dec (GL l)) eqn:Dl; [| discriminate].
  injection H as -> ->. auto.
Qed.

Lemma dec_inj : forall a b v, dec a = Some v -> dec b = Some v -> a = b.
Proof. intros a b v Ha Hb. rewrite (dec_nat _ _ Ha), (dec_nat _ _ Hb). reflexivity. Qed.

Lemma decs_inj : forall a b vs, decs a = Some vs -> decs b = Some vs -> a = b.
Proof.
  unfold decs. induction a as [|x a IH]; intros [|y b] vs Ha Hb; cbn in *.
  - reflexivity.
  - injection Ha as <-. destruct (dec y); [| discriminate]. destruct (all_some (map dec b)); discriminate.
  - injection Hb as <-. destruct (dec x); [| discriminate]. destruct (all_some (map dec a)); discriminate.
  - destruct (dec x) as [u|] eqn:Ex; [| discriminate]. destruct (all_some (map dec a)) as [us|] eqn:Ea; [| discriminate].
    destruct (dec y) as [w|] eqn:Ey; [| discriminate]. destruct (all_some (map dec b)) as [ws|] eqn:Eb; [| discriminate].
    injection Ha as <-. injection Hb as Hw Hl. subst w ws.
    rewrite (dec_inj _ _ _ Ex Ey), (IH b us eq_refl Eb). reflexivity.
Qed.

Lemma dec_ty_dec : forall t g v, dec_ty t g = Some v -> dec g = Some v.
Proof.
  induction t as [| | | | ta IHa tb IHb | ta IHa tb IHb | te IHe]; intros g v H;
    destruct g as [| b | n | s | l | a | a | l | l | w |]; cbn [dec_ty] in H; try discriminate;
    try (injection H as <-; reflexivity).
  - destruct l as [| a [| b [| ? ?]]]; try discriminate.
    destruct (dec_ty ta a) as [x|] eqn:Ea; [| discriminate]. destruct (dec_ty tb b) as [y|] eqn:Eb; [| discriminate].
    injection H as <-. cbn. rewrite (IHa _ _ Ea), (IHb _ _ Eb). reflexivity.
  - destruct (dec_ty ta a) as [x|] eqn:Ea; [| discriminate]. injection H as <-. cbn. rewrite (IHa _ _ Ea). reflexivity.
  - destruct (dec_ty tb a) as [x|] eqn:Ea; [| discriminate]. injection H as <-. cbn. rewrite (IHb _ _ Ea). reflexivity.
  - revert v H. induction l as [| h r IH]; intros v H; [injection H as <-; reflexivity |].
    transitivity (match dec h, dec (GL r) with Some x, Some y => Some (VCons x y) | _, _ => None end); [reflexivity |].
    change (match dec_ty te h, dec_ty (TList te) (GL r) with Some x, Some y => Some (VCons x y) | _, _ => None end = Some v) in H.
    destruct (dec_ty te h) as [x|] eqn:Eh; [| discriminate].
    destruct (dec_ty (TList te) (GL r)) as [y|] eqn:Er; [| discriminate].
    injection H as <-. rewrite (IHe _ _ Eh), (IH y Er). reflexivity.
Qed.

Lemma all_some_length : forall {A} (l : list (option A)) xs, all_some l = Some xs -> length xs = length l.
Proof.
  intros A l. induction l as [|[x|] l IH]; intros xs H; cbn in H; [injection H as <-; reflexivity | | discriminate].
  destruct (all_some l) as [ys|] eqn:E; [| discriminate]. injection H as <-. cbn. f_equal. apply IH. reflexivity.
Qed.

Lemma all_some_app : forall {A} (a b : list (option A)),
  all_some (a ++ b) = match all_some a, all_some b with Some x, Some y => Some (x ++ y) | _, _ => None end.
Proof.
  intros A a b. induction a as [|[x|] a IH]; cbn.
  - destruct (all_some b); reflexivity.
  - rewrite IH. destruct (all_some a), (all_some b); reflexivity.
  - reflexivity.
Qed.

Lemma all_some_in : forall {A} (l : list (option A)) xs x, all_some l = Some xs -> In x xs <-> In (Some x) l.
Proof.
  intros A l. induction l as [|[y|] l IH]; intros xs x H; cbn in H; [injection H as <-; cbn; tauto | | discriminate].
  destruct (all_some l) as [ys|] eqn:E; [| discriminate]. injection H as <-. cbn.
  rewrite (IH ys x eq_refl). split; intros [H | H]; auto; left; congruence.
Qed.

Lemma row_enc_decs : forall ts vs gs, row_enc ts vs = Some gs -> decs gs = Some vs.
Proof.
  induction ts as [|t ts IH]; intros [|v vs] gs H; cbn in H; try discriminate.
  - injection H as <-. reflexivity.
  - destruct (enc_ty t v) as [g|] eqn:E; [| discriminate]. destruct (row_enc ts vs) as [gs'|] eqn:E2; [| discriminate].
    injection H as <-. unfold decs. cbn. rewrite (enc_ty_dec _ _ _ E). fold (decs gs'). rewrite (IH _ _ E2). reflexivity.
Qed.

Lemma row_dec_decs : forall ts gs vs, row_dec ts gs = Some vs -> decs gs = Some vs.
Proof.
  induction ts as [|t ts IH]; intros [|g gs] vs H; cbn in H; try discriminate.
  - injection H as <-. reflexivity.
  - destruct (dec_ty t g) as [v|] eqn:E; [| discriminate]. destruct (row_dec ts gs) as [vs'|] eqn:E2; [| discriminate].
    injection H as <-. unfold decs. cbn. rewrite (dec_ty_dec _ _ _ E). fold (decs gs). rewrite (IH _ _ E2). reflexivity.
Qed.

(** ** Sorting *)

Section Sort.
  Variable cmp : gv -> gv -> comparison.
  Variable P : gv -> Prop.
  Hypothesis Heq : forall a b, P a -> P b -> cmp a b = Eq -> a = b.
  Hypothesis Hrefl : forall a, P a -> cmp a a = Eq.
  Hypothesis Hanti : forall a b, P a -> P b -> cmp b a = CompOpp (cmp a b).
  Hypothesis Htrans : forall a b c, P a -> P b -> P c -> cmp a b = Lt -> cmp b c = Lt -> cmp a c = Lt.

  Definition glt (a b : gv) : Prop := cmp a b = Lt.

  Lemma gins_in : forall x l y, In y (gins cmp x l) -> y = x \/ In y l.
  Proof.
    intros x l. induction l as [|z l IH]; intros y H; cbn in H.
    - destruct H as [H | []]; left; symmetry; exact H.
    - destruct (cmp x z).
      + right; exact H.
      + destruct H as [H | H]; [left; symmetry; exact H | right; exact H].
      + destruct H as [H | H]; [right; left; exact H |]. destruct (IH y H); auto. right; right; auto.
  Qed.

  Lemma gins_in2 : forall x l y, P x -> Forall P l -> y = x \/ In y l -> In y (gins cmp x l).
  Proof.
    intros x l. induction l as [|z l IH]; intros y Px Pl H; cbn.
    - destruct H as [H | []]; left; symmetry; exact H.
    - inversion Pl as [| ? ? Pz Pl']; subst.
      destruct (cmp x z) eqn:E.
      + apply (Heq _ _ Px Pz) in E. subst z. destruct H as [H | H]; [left; symmetry; exact H | exact H].
      + destruct H as [H | H]; [left; symmetry; exact H | right; exact H].
      + destruct H as [H | [H | H]]; [right; apply IH; auto | left; exact H | right; apply IH; auto].
  Qed.

  Lemma gins_sorted : forall x l, P x -> Forall P l -> StronglySorted glt l -> StronglySorted glt (gins cmp x l).
  Proof.
    intros x l. induction l as [|z l IH]; intros Px Pl S; cbn.
    - repeat constructor.
    - inversion Pl as [| ? ? Pz Pl']; subst. inversion S as [| ? ? S' Fz]; subst.
      destruct (cmp x z) eqn:E.
      + exact S.
      + constructor; [exact S |]. constructor; [exact E |].
        rewrite Forall_forall in *. intros w Hw. specialize (Fz w Hw). unfold glt in *.
        apply (Htrans x z w); auto.
      + constructor; [apply IH; auto |].
        rewrite Forall_forall in *. intros w Hw. apply gins_in in Hw as [-> | Hw]; [| apply Fz, Hw].
        unfold glt. rewrite (Hanti x z Px Pz), E. reflexivity.
  Qed.

  Lemma gsorted_ok : forall l, Forall P l -> gsorted cmp l = true -> StronglySorted glt l.
  Proof.
    intros l. induction l as [|x l IH]; intros Pl H; [constructor |].
    inversion Pl as [| ? ? Px Pl']; subst.
    destruct l as [|y l]; [repeat constructor |].
    cbn in H. destruct (cmp x y) eqn:E; try discriminate.
    pose proof (IH Pl' H) as S. constructor; [exact S |].
    inversion S as [| ? ? S' Fy]; subst. inversion Pl' as [| ? ? Py Pl'']; subst.
    constructor; [exact E |]. rewrite Forall_forall in *. intros w Hw. unfold glt in *.
    apply (Htrans x y w); auto.
  Qed.

  Lemma fold_gins_ok : forall l, Forall P l ->
    StronglySorted glt (fold_right (gins cmp) [] l) /\ Forall P (fold_right (gins cmp) [] l) /\
    (forall y, In y (fold_right (gins cmp) [] l) <-> In y l).
  Proof.
    induction l as [|x l IH]; intros Pl; [split; [constructor | split; [constructor | tauto]] |].
    inversion Pl as [| ? ? Px Pl']; subst. destruct (IH Pl') as [S [F I]]. cbn [fold_right].
    split; [apply gins_sorted; auto |].
    split.
    - rewrite Forall_forall in *. intros w Hw. apply gins_in in Hw as [-> | Hw]; auto.
    - intros y. split.
      + intros Hy. apply gins_in in Hy as [-> | Hy]; [left; auto | right; apply I, Hy].
      + intros [<- | Hy]; apply gins_in2; auto. right. apply I, Hy.
  Qed.

  Theorem sort_dedup_ok : forall l, Forall P l ->
    StronglySorted glt (sort_dedup cmp l) /\ (forall y, In y (sort_dedup cmp l) <-> In y l).
  Proof.
    intros l Pl. unfold sort_dedup. destruct (gsorted cmp l) eqn:E.
    - split; [apply gsorted_ok; auto | tauto].
    - destruct (fold_gins_ok l Pl) as [S [_ I]]. auto.
  Qed.
End Sort.

(** Rows: tuples whose fields decode. *)
Definition good_row (g : gv) : Prop := exists l vs, g = GT l /\ decs l = Some vs.

Lemma row_cmp_dec : forall l1 l2 u w, decs l1 = Some u -> decs l2 = Some w -> row_cmp (GT l1) (GT l2) = vals_cmp u w.
Proof. intros l1 l2 u w H1 H2. unfold row_cmp. rewrite H1, H2. reflexivity. Qed.

Lemma vals_cmp_eq : forall a b, vals_cmp a b = Eq -> a = b.
Proof. intros a b H. rewrite vals_cmp_enc in H. apply list_to_value_inj, value_cmp_eq, H. Qed.

Lemma sort_rows_ok : forall l, Forall good_row l ->
  StronglySorted (fun a b => row_cmp a b = Lt) (sort_dedup row_cmp l) /\
  (forall y, In y (sort_dedup row_cmp l) <-> In y l).
Proof.
  apply (sort_dedup_ok row_cmp good_row).
  - intros a b [l1 [u [-> H1]]] [l2 [w [-> H2]]] E. rewrite (row_cmp_dec _ _ _ _ H1 H2) in E.
    apply vals_cmp_eq in E. subst w. rewrite (decs_inj _ _ _ H1 H2). reflexivity.
  - intros a [l1 [u [-> H1]]]. rewrite (row_cmp_dec _ _ _ _ H1 H1), vals_cmp_enc. apply value_cmp_refl.
  - intros a b [l1 [u [-> H1]]] [l2 [w [-> H2]]]. rewrite (row_cmp_dec _ _ _ _ H1 H2), (row_cmp_dec _ _ _ _ H2 H1).
    rewrite !vals_cmp_enc. apply value_cmp_antisym.
  - intros a b c [l1 [u [-> H1]]] [l2 [w [-> H2]]] [l3 [x [-> H3]]].
    rewrite (row_cmp_dec _ _ _ _ H1 H2), (row_cmp_dec _ _ _ _ H2 H3), (row_cmp_dec _ _ _ _ H1 H3).
    rewrite !vals_cmp_enc. apply value_cmp_trans.
Qed.

(** ** Merging and subtracting sorted lists *)

Section Merge.
  Variable cmp : gv -> gv -> comparison.
  Variable P : gv -> Prop.
  Hypothesis Heq : forall a b, P a -> P b -> cmp a b = Eq -> a = b.
  Hypothesis Hrefl : forall a, P a -> cmp a a = Eq.
  Hypothesis Hanti : forall a b, P a -> P b -> cmp b a = CompOpp (cmp a b).
  Hypothesis Htrans : forall a b c, P a -> P b -> P c -> cmp a b = Lt -> cmp b c = Lt -> cmp a c = Lt.

  Local Definition lt' (a b : gv) : Prop := cmp a b = Lt.

  Lemma gmerge_cons_cons : forall x a y b, gmerge cmp (x :: a) (y :: b) =
    match cmp x y with
    | Lt => x :: gmerge cmp a (y :: b)
    | Eq => x :: gmerge cmp a b
    | Gt => y :: gmerge cmp (x :: a) b
    end.
  Proof. reflexivity. Qed.

  Lemma gmerge_nil_r : forall a, gmerge cmp a [] = a.
  Proof. intros [|x a]; reflexivity. Qed.

  Lemma gmerge_in : forall a b, Forall P a -> Forall P b -> forall z, In z (gmerge cmp a b) <-> In z a \/ In z b.
  Proof.
    induction a as [|x a IHa]; intros b Pa Pb z; [cbn; tauto |].
    induction b as [|y b IHb]; [rewrite gmerge_nil_r; cbn; tauto |].
    inversion Pa as [| ? ? Px Pa']; subst. inversion Pb as [| ? ? Py Pb']; subst.
    rewrite gmerge_cons_cons. destruct (cmp x y) eqn:E.
    - apply (Heq x y Px Py) in E. subst y. cbn. rewrite (IHa b Pa' Pb' z). tauto.
    - cbn. rewrite (IHa (y :: b) Pa' Pb z). cbn. tauto.
    - cbn. rewrite (IHb Pb'). cbn. tauto.
  Qed.

  Lemma gmerge_sorted : forall a b, Forall P a -> Forall P b ->
    StronglySorted lt' a -> StronglySorted lt' b -> StronglySorted lt' (gmerge cmp a b).
  Proof.
    induction a as [|x a IHa]; intros b Pa Pb Sa Sb; [exact Sb |].
    induction b as [|y b IHb]; [rewrite gmerge_nil_r; exact Sa |].
    inversion Pa as [| ? ? Px Pa']; subst. inversion Pb as [| ? ? Py Pb']; subst.
    inversion Sa as [| ? ? Sa' Fa]; subst. inversion Sb as [| ? ? Sb' Fb]; subst.
    rewrite Forall_forall in Fa, Fb.
    rewrite gmerge_cons_cons. destruct (cmp x y) eqn:E.
    - apply (Heq x y Px Py) in E. subst y. constructor; [apply IHa; auto |].
      apply Forall_forall. intros z Hz. apply (gmerge_in a b Pa' Pb' z) in Hz as [Hz | Hz]; [apply Fa | apply Fb]; auto.
    - constructor; [apply IHa; auto |].
      apply Forall_forall. intros z Hz. apply (gmerge_in a (y :: b) Pa' Pb z) in Hz as [Hz | [<- | Hz]]; [apply Fa; auto | exact E |].
      rewrite Forall_forall in Pb'. apply (Htrans x y z Px Py (Pb' z Hz) E), Fb, Hz.
    - assert (Ey : cmp y x = Lt) by (rewrite (Hanti x y Px Py), E; reflexivity).
      constructor; [apply IHb; auto |].
      apply Forall_forall. intros z Hz. apply (gmerge_in (x :: a) b Pa Pb' z) in Hz as [[<- | Hz] | Hz]; [exact Ey | | apply Fb; auto].
      rewrite Forall_forall in Pa'. apply (Htrans y x z Py Px (Pa' z Hz) Ey), Fa, Hz.
  Qed.

  Lemma gminus_cons_cons : forall x a y b, gminus cmp (x :: a) (y :: b) =
    match cmp x y with
    | Lt => x :: gminus cmp a (y :: b)
    | Eq => gminus cmp a b
    | Gt => gminus cmp (x :: a) b
    end.
  Proof. reflexivity. Qed.

  Lemma gminus_nil_r : forall a, gminus cmp a [] = a.
  Proof. intros [|x a]; reflexivity. Qed.

  Lemma gminus_incl : forall a b z, In z (gminus cmp a b) -> In z a.
  Proof.
    induction a as [|x a IHa]; intros b z H; [destruct H |].
    induction b as [|y b IHb]; [rewrite gminus_nil_r in H; exact H |].
    rewrite gminus_cons_cons in H. destruct (cmp x y).
    - right. exact (IHa b z H).
    - destruct H as [<- | H]; [left; reflexivity | right; exact (IHa _ z H)].
    - exact (IHb H).
  Qed.

  Lemma gminus_in : forall a b, Forall P a -> Forall P b -> StronglySorted lt' a -> StronglySorted lt' b ->
    forall z, In z (gminus cmp a b) <-> In z a /\ ~ In z b.
  Proof.
    induction a as [|x a IHa]; intros b Pa Pb Sa Sb z; [cbn; tauto |].
    induction b as [|y b IHb]; [rewrite gminus_nil_r; cbn; tauto |].
    inversion Pa as [| ? ? Px Pa']; subst. inversion Pb as [| ? ? Py Pb']; subst.
    inversion Sa as [| ? ? Sa' Fa]; subst. inversion Sb as [| ? ? Sb' Fb]; subst.
    rewrite Forall_forall in Fa, Fb, Pa', Pb'. unfold lt' in Fa, Fb.
    rewrite gminus_cons_cons. destruct (cmp x y) eqn:E.
    - apply (Heq x y Px Py) in E. subst y.
      rewrite (IHa b (proj2 (Forall_forall _ _) Pa') (proj2 (Forall_forall _ _) Pb') Sa' Sb' z). cbn. split.
      + intros [Ha Hb]. split; [right; exact Ha |]. intros [Exz | Hz]; [| contradiction]. subst.
        specialize (Fa _ Ha). rewrite Hrefl in Fa by auto. discriminate.
      + intros [[<- | Ha] Hn]; [exfalso; apply Hn; left; reflexivity |]. split; [exact Ha | intros Hb; apply Hn; right; exact Hb].
    - cbn. rewrite (IHa (y :: b) (proj2 (Forall_forall _ _) Pa') Pb Sa' Sb z). split.
      + intros [<- | [Ha Hn]].
        * split; [left; reflexivity |]. intros [<- | Hz]; [rewrite Hrefl in E by auto; discriminate |].
          specialize (Fb x Hz). pose proof (Htrans x y x Px Py (Pb' x Hz) E Fb) as L. rewrite Hrefl in L by auto. discriminate.
        * split; [right; exact Ha | exact Hn].
      + intros [[<- | Ha] Hn]; [left; reflexivity | right; split; [exact Ha | exact Hn]].
    - rewrite (IHb (proj2 (Forall_forall _ _) Pb') Sb'). cbn. split.
      + intros [Ha Hn]. split; [exact Ha |]. intros [<- | Hz]; [| contradiction].
        destruct Ha as [<- | Ha]; [rewrite Hrefl in E by auto; discriminate |].
        specialize (Fa y Ha). congruence.
      + intros [Ha Hn]. split; [exact Ha | intros Hb; apply Hn; right; exact Hb].
  Qed.

  Lemma gminus_sorted : forall a b, StronglySorted lt' a -> StronglySorted lt' (gminus cmp a b).
  Proof.
    induction a as [|x a IHa]; intros b Sa; [constructor |].
    induction b as [|y b IHb]; [rewrite gminus_nil_r; exact Sa |].
    inversion Sa as [| ? ? Sa' Fa]; subst. rewrite gminus_cons_cons. destruct (cmp x y).
    - apply IHa, Sa'.
    - constructor; [apply IHa, Sa' |]. rewrite Forall_forall in *. intros z Hz. apply Fa, (gminus_incl a _ z Hz).
    - apply IHb.
  Qed.
End Merge.
