(** * CostAnalysis: a program's per-tick bound

    From a program, the bounds of every relation and the bound [W] on what a
    tick costs, as [bexp]s over a few symbols:

    - 0: the largest value of an input or of the state;
    - 1: the facts of an input relation in one tick (the platform's
      one-per-event relations have one);
    - 2: the state's facts;
    - for each declared relation, at [3 + 3 i], [4 + 3 i] and [5 + 3 i],
      its number of facts and its largest value in a tick, and how many
      facts of it a tick's inputs may have;
    - after them, [lgs]: [logk] of a bound on every list a tick sorts;
    - then the integer limit: the magnitude of an integer in an integer
      column of an input or of the state;
    - then, for each stratum, [logk] of a bound on what it sorts.

    The relation symbols are defined by constraints ([bcon]), each over
    earlier ones: base relations by the limits, a stratum's relations by its
    rules' bounds. A server computes the symbols' values once, exactly
    (Zarith), checks the constraints ([TickLimit]), and evaluates [W]. *)

From Stdlib Require Import String List Arith Lia Bool Sorting.Sorted ZArith.
From OC Require Import Types Order Expr Rules Safety Semantics Outcomes Cost Bound Props Incr IncrProof Plan IvmTick IncrState Carried
  CostBase CostMap CostRmap CostExpr CostPlan CostAgg CostRule CostKeys CostStratum CostStrata CostIx CostNext CostIncr.
Import ListNotations.
Set Default Timeout 120.

(** ** Symbols *)

Fixpoint index_of (x : rel) (l : list rel) : option nat :=
  match l with
  | [] => None
  | y :: l' => if String.eqb x y then Some 0 else option_map S (index_of x l')
  end.

Lemma index_of_lt : forall x l i, index_of x l = Some i -> i < length l.
Proof.
  intros x. induction l as [|y l IH]; intros i H; cbn [index_of] in H; [discriminate |].
  destruct (String.eqb x y); [injection H as <-; cbn; lia |].
  destruct (index_of x l) as [j|] eqn:E; cbn in H; [injection H as <-; specialize (IH j eq_refl); cbn; lia | discriminate].
Qed.

Lemma index_of_none : forall x l, index_of x l = None -> ~ In x l.
Proof.
  intros x. induction l as [|y l IH]; intros H Hin; [exact Hin |]. cbn [index_of] in H.
  destruct (String.eqb x y) eqn:E; [discriminate |].
  destruct (index_of x l) eqn:E'; [discriminate |]. destruct Hin as [<- | Hin]; [rewrite String.eqb_refl in E; discriminate |].
  exact (IH eq_refl Hin).
Qed.

Section Syms.
  Variable R : list rel.
  (** The number of strata: each has a symbol for [logk] of what it sorts. *)
  Variable ns : nat.

  Definition ctb (x : rel) : bexp := match index_of x R with Some i => BV (3 + 3 * i) | None => BC 0 end.
  Definition szb (x : rel) : bexp := match index_of x R with Some i => BV (4 + 3 * i) | None => BC 0 end.
  Definition ilb (x : rel) : bexp := match index_of x R with Some i => BV (5 + 3 * i) | None => BC 0 end.
  Definition lgsym : nat := 3 + 3 * length R.
  Definition lgb : bexp := BV lgsym.
  Definition izsym : nat := 4 + 3 * length R.
  Definition slgsym (j : nat) : nat := 5 + 3 * length R + j.
  Definition nfresh : nat := 5 + 3 * length R + ns.

  Lemma szb_fresh : forall x, bfresh nfresh (szb x) = true.
  Proof.
    intros x. unfold szb, nfresh. destruct (index_of x R) as [i|] eqn:E; [| reflexivity].
    pose proof (index_of_lt x R i E). cbn [bfresh]. apply Nat.ltb_lt. lia.
  Qed.

  Lemma ctb_fresh : forall x, bfresh nfresh (ctb x) = true.
  Proof.
    intros x. unfold ctb, nfresh. destruct (index_of x R) as [i|] eqn:E; [| reflexivity].
    pose proof (index_of_lt x R i E). cbn [bfresh]. apply Nat.ltb_lt. lia.
  Qed.

  Lemma lgb_fresh : bfresh nfresh lgb = true.
  Proof. unfold lgb, lgsym, nfresh. cbn [bfresh]. apply Nat.ltb_lt. lia. Qed.

  Lemma izb_fresh : bfresh nfresh (BV izsym) = true.
  Proof. unfold izsym, nfresh. cbn [bfresh]. apply Nat.ltb_lt. lia. Qed.
End Syms.

(** ** Constraints *)

Inductive bcon : Type :=
| CGe (i : nat) (b : bexp)     (* the symbol is at least the bound *)
| CLog (i : nat) (b : bexp).   (* at least [logk] of it *)

Definition cok (sg : nat -> nat) (c : bcon) : Prop :=
  match c with CGe i b => beval sg b <= sg i | CLog i b => logk (beval sg b) <= sg i end.

(** ** Freshness of a rule's bounds *)

Lemma gfresh_nil : forall n, gfresh n [].
Proof. intros n x p []. Qed.

Lemma vlsize_seq : forall vs (g : nat -> nat), (forall k v, nth_error vs k = Some v -> vsize v <= g k) ->
  vlsize vs <= 1 + list_sum (map (fun k => 1 + g k) (seq 0 (length vs))).
Proof.
  unfold vlsize. induction vs as [|v vs IH]; intros g H; [simpl; lia |].
  cbn [length seq map]. rewrite !lsum_cons. rewrite <- seq_shift, map_map.
  specialize (IH (fun k => g (S k)) (fun k w Hk => H (S k) w Hk)). pose proof (H 0 v eq_refl). lia.
Qed.

Lemma check_values_len : forall vs ts, check_values vs ts = true -> length vs = length ts.
Proof.
  induction vs as [|v vs IH]; intros [|t ts] H; cbn [check_values] in H; try discriminate; [reflexivity |].
  apply andb_true_iff in H as [_ H]. cbn [length]. f_equal. apply IH, H.
Qed.

Lemma sumb_fresh : forall n l, (forall b, In b l -> bfresh n b = true) -> bfresh n (sumb l) = true.
Proof.
  intros n. induction l as [|b l IH]; intros H; [reflexivity |]. cbn [sumb bfresh].
  rewrite (H b (or_introl eq_refl)), IH by (intros c Hc; apply H; right; exact Hc). reflexivity.
Qed.

Lemma maxb_fresh : forall n l, (forall b, In b l -> bfresh n b = true) -> bfresh n (maxb l) = true.
Proof.
  intros n. induction l as [|b l IH]; intros H; [reflexivity |]. cbn [maxb bfresh].
  rewrite (H b (or_introl eq_refl)), IH by (intros c Hc; apply H; right; exact Hc). reflexivity.
Qed.

Section Fresh.
  Variable ct sz : rel -> bexp.
  Variable kz : rel -> list (list nat).
  Variable cols : rel -> nat -> shape.
  Variable dm : rel -> nat -> bexp.
  Variables A L MCc n : nat.
  Hypothesis Hc : forall x, bfresh n (ct x) = true.
  Hypothesis Hs : forall x, bfresh n (sz x) = true.
  Hypothesis Hcf : forall x k, sfresh n (cols x k) = true.

  Lemma lgamma_fresh : forall ls G Gf, lgamma cols n G ls = Some Gf -> gfresh n G -> gfresh n Gf.
  Proof.
    induction ls as [|l ls IH]; intros G Gf Hg HG; cbn [lgamma] in Hg; [injection Hg as <-; exact HG |].
    destruct l as [r ps | r ps | x e | e | x e].
    - eapply IH; [exact Hg |]. exact (gfresh_pshapes cols n r ps 0 G HG (Hcf r)).
    - eapply IH; eauto.
    - destruct (ebound n G e) as [[s c]|] eqn:He; [| discriminate].
      eapply IH; [exact Hg |]. apply gfresh_cons; [exact HG | apply (ebound_fresh e n G s c He HG)].
    - eapply IH; [exact Hg | apply gref_fresh, HG].
    - destruct (ebound n G e) as [[s c]|] eqn:He; [| discriminate].
      eapply IH; [exact Hg |]. apply gfresh_cons; [exact HG |]. apply each_shape_fresh, (ebound_fresh e n G s c He HG).
  Qed.

  Lemma lbound_fresh : forall K ls G cb sb, lbound ct sz kz cols A L K MCc n G ls = Some (cb, sb) -> gfresh n G -> bfresh n sb = true.
  Proof.
    intros K. induction ls as [|l ls IH]; intros G cb sb Hb HG; cbn [lbound] in Hb; [injection Hb as <- <-; reflexivity |].
    destruct l as [r ps | r ps | x e | e | x e].
    - destruct (lbound ct sz kz cols A L K MCc n _ ls) as [[cb' sb']|] eqn:H'; [| discriminate].
      destruct (keyed kz G r ps); [destruct (fkey kz G r ps) | destruct (pinned kz G r ps ls)]; injection Hb as <- <-;
        [exact (IH _ cb' sb' H' (gfresh_pshapes cols n r ps 0 G HG (Hcf r))) | exact (IH _ cb' sb' H' (gfresh_pshapes cols n r ps 0 G HG (Hcf r))) |
         exact (IH _ cb' sb' H' (gfresh_pshapes cols n r ps 0 G HG (Hcf r))) |].
      cbn [bfresh]. rewrite Hc, (IH _ cb' sb' H' (gfresh_pshapes cols n r ps 0 G HG (Hcf r))). reflexivity.
    - destruct (lbound ct sz kz cols A L K MCc n G ls) as [[cb' sb']|] eqn:H'; [| discriminate].
      destruct (fkey kz G r ps); injection Hb as <- <-; eapply IH; eauto.
    - destruct (ebound n G e) as [[s c]|] eqn:He; [| discriminate].
      destruct (lbound ct sz kz cols A L K MCc n ((x, s) :: G) ls) as [[cb' sb']|] eqn:H'; [| discriminate]. injection Hb as <- <-.
      eapply IH; [exact H' |]. apply gfresh_cons; [exact HG | apply (ebound_fresh e n G s c He HG)].
    - destruct (ebound n G e) as [[s c]|] eqn:He; [| discriminate].
      destruct (lbound ct sz kz cols A L K MCc n (gref G e) ls) as [[cb' sb']|] eqn:H'; [| discriminate]. injection Hb as <- <-.
      eapply IH; [exact H' | apply gref_fresh, HG].
    - destruct (ebound n G e) as [[s c]|] eqn:He; [| discriminate].
      destruct (lbound ct sz kz cols A L K MCc n ((x, each_shape s) :: G) ls) as [[cb' sb']|] eqn:H'; [| discriminate]. injection Hb as <- <-.
      cbn [bfresh]. pose proof (each_count_fresh s n (proj1 (ebound_fresh e n G s c He HG))) as Fs. rewrite Fs.
      rewrite (IH _ cb' sb' H'); [reflexivity |]. apply gfresh_cons; [exact HG | apply each_shape_fresh, (ebound_fresh e n G s c He HG)].
  Qed.

  Lemma ebounds_fresh : forall es G hs, ebounds n G es = Some hs -> gfresh n G -> forall p, In p hs -> sfresh n (fst p) = true.
  Proof.
    induction es as [|e es IH]; intros G hs Hb HG p Hp; cbn [ebounds] in Hb; [injection Hb as <-; contradiction |].
    destruct (ebound n G e) as [[s c]|] eqn:He; [| discriminate].
    destruct (ebounds n G es) as [hs'|] eqn:Hs'; [| discriminate]. injection Hb as <-.
    destruct Hp as [<- | Hp]; [apply (ebound_fresh e n G s c He HG) | eapply IH; eauto].
  Qed.

  Lemma rbound_fresh : forall lg r c k z, rbound ct sz kz cols dm A L MCc n lg r = Some (c, k, z) -> bfresh n z = true.
  Proof.
    intros lg r c k z Hb. unfold rbound in Hb.
    destruct (copy_of r) as [[x _]|]; [injection Hb as _ _ <-; apply Hs |].
    destruct (lbound ct sz kz cols A L (rule_K r) MCc n [] (body r)) as [[cb sb]|] eqn:Hl; [| discriminate].
    destruct (lgamma cols n [] (body r)) as [Gf|] eqn:Hg; [| discriminate].
    destruct (ebounds n Gf (head_args r)) as [hs|] eqn:He; [| discriminate].
    pose proof (lgamma_fresh _ _ _ Hg (gfresh_nil n)) as HGf.
    assert (Hz : bfresh n (sumb (map (fun p => BAdd (BC 1) (flat (fst p))) hs)) = true).
    { apply sumb_fresh. intros b Hb'. apply in_map_iff in Hb' as [p [<- Hp]].
      cbn [bfresh]. apply flat_fresh, (ebounds_fresh _ _ _ He HGf), Hp. }
    destruct (ragg r) as [e|].
    - destruct (ebound n Gf e) as [[se ce]|] eqn:Hee; [| discriminate]. injection Hb as _ _ <-.
      cbn [bfresh]. rewrite Hz, (lbound_fresh _ _ _ _ _ Hl (gfresh_nil n)), (flat_fresh se n (proj1 (ebound_fresh e n Gf se ce Hee HGf))).
      reflexivity.
    - injection Hb as _ _ <-. cbn [bfresh]. rewrite Hz. reflexivity.
  Qed.
End Fresh.

(** ** The bounds as [bexp]s

    The bounds of [CostIncr] and [CostStratum], over [bexp]s for the
    numbers they take: each [beval]s to its [nat] bound. *)

Lemma sumb_map_eq : forall sg {X : Type} (f : X -> bexp) (g : X -> nat) l,
  (forall x, beval sg (f x) = g x) -> beval sg (sumb (map f l)) = list_sum (map g l).
Proof.
  intros sg X f g l H. induction l as [|x l IH]; [reflexivity |]. cbn [map sumb beval]. rewrite lsum_cons, IH, H. reflexivity.
Qed.

Lemma maxb_map_eq : forall sg {X : Type} (f : X -> bexp) (g : X -> nat) l,
  (forall x, beval sg (f x) = g x) -> beval sg (maxb (map f l)) = lmax g l.
Proof.
  intros sg X f g l H. induction l as [|x l IH]; [reflexivity |]. cbn [map maxb beval lmax fold_right]. rewrite H.
  unfold lmax in IH. rewrite IH. reflexivity.
Qed.

Section Mirror.
  Variable ct sz : rel -> bexp.
  Variables A L MCc : nat.
  Variable KS : list value.
  Variable nb : nplan -> bexp * bexp * bexp * bexp.
  Variables CTMb LGb DLb NIb NSb : bexp.
  (** Bounds on the inputs' facts, the state's and the next step's, the outputs'. *)
  Variables FIb FDb FOb : bexp.
  Variable sg : nat -> nat.

  Definition FSb (z : bexp) : bexp := BAdd (BAdd (BC 2) (BC L)) z.
  Definition FRb (r : rel) : bexp := FSb (sz r).

  Lemma FSb_eq : forall z, beval sg (FSb z) = FS L (beval sg z).
  Proof. reflexivity. Qed.
  Lemma FRb_eq : forall r, beval sg (FRb r) = FR sz L sg r.
  Proof. reflexivity. Qed.

  (** Reading a relation's facts. *)
  Definition rdB (r : rel) : bexp := BAdd (BAdd (BC 4) (BC (2 * MCc))) (BMul (BAdd (ct r) (BC 1)) (BAdd (FRb r) (BC 1))).
  (** Indexing a relation by its first key. *)
  Definition ixB (r : rel) : bexp := BAdd (BC (2 * MCc)) (BMul (BMul (BC 3) (BAdd (ct r) (BC 1))) (BAdd (FRb r) (BC 6))).

  Lemma rd_sum : forall l, beval sg (sumb (map rdB l)) =
    list_sum (map (fun y => 4 + 2 * MCc + (beval sg (ct y) + 1) * (FR sz L sg y + 1)) l).
  Proof. intros l. apply sumb_map_eq. reflexivity. Qed.

  (** Indexing a relation by its first two columns ([Rules.rm_index_cols1]). *)
  Definition cixB (rc : rel * list nat) : bexp :=
    BAdd (BC (2 * MCc)) (BMul (BMul (BC 8) (BAdd (ct (fst rc)) (BC 1))) (BAdd (FRb (fst rc)) (BC 9))).

  Lemma cix_sum : forall l, beval sg (sumb (map cixB l)) =
    list_sum (map (fun rc => 2 * MCc + 8 * (beval sg (ct (fst rc)) + 1) * (FS L (beval sg (sz (fst rc))) + 9)) l).
  Proof. intros l. apply sumb_map_eq. reflexivity. Qed.

  Lemma ix_sum : forall l, beval sg (sumb (map ixB l)) =
    list_sum (map (fun r => 2 * MCc + 3 * (beval sg (ct r) + 1) * (FR sz L sg r + 6)) l).
  Proof. intros l. apply sumb_map_eq. reflexivity. Qed.

  Lemma ix_sum' : forall l, beval sg (sumb (map ixB l)) =
    list_sum (map (fun r => 2 * MCc + 3 * (beval sg (ct r) + 1) * (FS L (beval sg (sz r)) + 6)) l).
  Proof. intros l. apply sumb_map_eq. reflexivity. Qed.

  Definition SKBb (np : nplan) : bexp := BAdd (BAdd (BC 3) (BMul DLb (BC (2 + L)))) (sumb (map rdB (np_reads np))).

  Lemma SKBb_eq : forall np, beval sg (SKBb np) = SKB ct sz L MCc sg (beval sg DLb) np.
  Proof. intros np. unfold SKBb, SKB. cbn [beval]. rewrite rd_sum. reflexivity. Qed.

  Definition nbcB (np : nplan) : bexp :=
    let x := np_rel np in
    let '(c, na, nr, F) := nb np in
    BAdd (BAdd (BAdd (BAdd (BAdd c (BC (2 * MCc + 6))) (BMul (BAdd (ct x) (BC 1)) (BAdd F (BC 1))))
                      (BMul (BAdd (BAdd (ct x) nr) (BC 1)) (BAdd F (BC 1))))
                (BMul (BAdd na (BAdd (ct x) (BC 1))) (BAdd F (BC 1))))
          (BAdd na nr).
  Definition naB (np : nplan) : bexp := let '(_, na, _, _) := nb np in na.
  Definition nrB (np : nplan) : bexp := let '(_, _, nr, _) := nb np in nr.
  Definition nfB (np : nplan) : bexp := let '(_, _, _, F) := nb np in F.

  Lemma nbcB_eq : forall np, beval sg (nbcB np) = nb_c ct MCc sg nb np.
  Proof. intros np. unfold nbcB, nb_c. destruct (nb np) as [[[c na] nr] F]. reflexivity. Qed.

  Lemma na_sum : forall l, beval sg (sumb (map naB l)) = list_sum (map (nb_a sg nb) l).
  Proof. intros l. apply sumb_map_eq. intros np. unfold naB, nb_a. destruct (nb np) as [[[c na] nr] F]. reflexivity. Qed.

  Lemma nr_sum : forall l, beval sg (sumb (map nrB l)) = list_sum (map (nb_r sg nb) l).
  Proof. intros l. apply sumb_map_eq. intros np. unfold nrB, nb_r. destruct (nb np) as [[[c na] nr] F]. reflexivity. Qed.

  Lemma nfB_eq : forall np, beval sg (nfB np) = nb_f sg nb np.
  Proof. intros np. unfold nfB, nb_f. destruct (nb np) as [[[c na] nr] F]. reflexivity. Qed.

  Definition afterB (pl : iplan) : bexp :=
    let nps := ip_next pl in
    let NA := sumb (map naB nps) in
    let NR := sumb (map nrB nps) in
    let k := BC (length KS) in
    let sixD := BMul (BMul (BC 6) (BAdd FDb (BC 1))) LGb in
    let sixO := BMul (BMul (BC 6) (BAdd FOb (BC 1))) LGb in
    sumb [BAdd (BC 1) (sumb (map ixB (ip_nix pl)));
          BAdd (BC 1) (sumb (map (fun np => BAdd (SKBb np) (nbcB np)) nps));
          k; BAdd (BC 1) (BMul (BAdd k NIb) (BC (MCc + 1))); k; BC (length nps); BC 2;
          BMul sixD (BAdd NA (BC 1));
          BC 1; BMul sixD (BAdd NR (BC 1));
          BAdd (BC 1) (sumb (map (fun r => BAdd (BC (MCc + 1)) (ct r)) (ip_outs pl)));
          BMul sixO (BAdd (sumb (map ct (ip_outs pl))) (BC 1))].

  Lemma afterB_eq : forall pl, beval sg (afterB pl) =
    after_b ct sz L MCc sg KS nb (beval sg LGb) (beval sg DLb) (beval sg NIb) (beval sg FDb) (beval sg FOb) pl.
  Proof.
    intros pl. unfold afterB, after_b. cbv zeta. cbn [sumb beval].
    rewrite ix_sum, na_sum, nr_sum.
    rewrite (sumb_map_eq sg (fun np => BAdd (SKBb np) (nbcB np))
               (fun np => SKB ct sz L MCc sg (beval sg DLb) np + nb_c ct MCc sg nb np))
      by (intros np; cbn [beval]; rewrite SKBb_eq, nbcB_eq; reflexivity).
    rewrite (sumb_map_eq sg (fun r => BAdd (BC (MCc + 1)) (ct r)) (fun r => MCc + 1 + beval sg (ct r))) by reflexivity.
    rewrite (sumb_map_eq sg ct (fun r => beval sg (ct r))) by reflexivity.
    ring.
  Qed.

  Definition stepB (sp : splan) (scb : bexp) : bexp :=
    let SMb := BC (1 + SM L KS) in
    sumb [BC 1; BMul (BC (length (sp_reads sp))) SMb; BC 1;
          BAdd (BC 1) (BMul (BC (length (sp_heads sp))) (BC (MCc + 1))); scb;
          BAdd (BC 1) (sumb (map rdB (sp_heads sp)));
          BAdd (BC 1) (BMul (BC (length (sp_heads sp))) SMb)].

  Lemma stepB_eq : forall sp scb, beval sg (stepB sp scb) = step_c ct sz L MCc sg KS sp (beval sg scb).
  Proof. intros sp scb. unfold stepB, step_c. cbn [sumb beval]. rewrite rd_sum. ring. Qed.

  (** [step_rc]: a stratum's bound with the readers table. *)
  Definition stepRB (NS RN : nat) (sp : splan) (scb : bexp) : bexp :=
    sumb [stepB sp scb; BC (2 * (NS + 1) + 1); BC (length (sp_heads sp) * (1 + DA1 L KS NS RN))].

  Lemma stepRB_eq : forall NS RN sp scb, beval sg (stepRB NS RN sp scb) = step_rc ct sz L MCc sg KS NS RN sp (beval sg scb).
  Proof. intros NS RN sp scb. unfold stepRB, step_rc. cbn [sumb beval]. rewrite stepB_eq. ring. Qed.

  Lemma stepsR_sum : forall NS RN (sps : list (splan * list prule)) scbs,
    beval sg (sumb (map (fun p => stepRB NS RN (fst (fst p)) (snd p)) (combine sps scbs))) =
    list_sum (map (fun p => step_rc ct sz L MCc sg KS NS RN (fst (fst p)) (snd p)) (combine sps (map (beval sg) scbs))).
  Proof.
    intros NS RN. induction sps as [|p sps IH]; intros scbs; [reflexivity |]. destruct scbs as [|b scbs]; [reflexivity |].
    cbn [combine map sumb beval fst snd]. rewrite lsum_cons, IH, stepRB_eq. reflexivity.
  Qed.

  Lemma steps_sum : forall (sps : list (splan * list prule)) scbs,
    beval sg (sumb (map (fun p => stepB (fst (fst p)) (snd p)) (combine sps scbs))) =
    list_sum (map (fun p => step_c ct sz L MCc sg KS (fst (fst p)) (snd p)) (combine sps (map (beval sg) scbs))).
  Proof.
    induction sps as [|p sps IH]; intros scbs; [reflexivity |]. destruct scbs as [|b scbs]; [reflexivity |].
    cbn [combine map sumb beval fst snd]. rewrite lsum_cons, IH, stepB_eq. reflexivity.
  Qed.

  Definition goB (pl : iplan) (sps : list (splan * list prule)) (scbs : list bexp) : bexp :=
    let k := BC (length KS) in
    let NI1 := BAdd NIb (BC 1) in
    sumb [BMul NI1 (BAdd (BC 3) (BMul NIb (BC (2 + L))));
          BAdd (BAdd (BC 1) (BC (2 * length KS + 1))) (BMul k (BC (4 + length (ip_nh pl) * (2 + L) + MCc)));
          sumb [BMul (BMul (BMul (BC 6) (BAdd FIb (BC 1))) LGb) NI1; BMul NI1 (BC (L + 3)); BC 1;
                BMul NIb (BAdd (BC (2 * MCc + 1)) (BMul (BC 2) (BAdd FIb (BC 1))))];
          BAdd NI1 (BMul (BAdd NIb DLb) (BC (1 + SM L KS)));
          BAdd (BC (dsof_b L KS (length sps) (rdn sps)))
            (BAdd (BC 1) (sumb (map (fun p => stepRB (length sps) (rdn sps) (fst (fst p)) (snd p)) (combine sps scbs))));
          afterB pl].

  Lemma goB_eq : forall pl sps scbs, beval sg (goB pl sps scbs) =
    go_b ct sz L MCc sg KS nb (beval sg LGb) (beval sg DLb) (beval sg NIb) (beval sg FIb) (beval sg FDb) (beval sg FOb)
      pl sps (map (beval sg) scbs).
  Proof. intros pl sps scbs. unfold goB, go_b. cbn [sumb beval]. rewrite stepsR_sum, afterB_eq. ring. Qed.

  Definition istB (D : list reldecl) (pl : iplan) (sps : list (splan * list prule)) (scbs : list bexp) : bexp :=
    let NA := sumb (map naB (ip_next pl)) in
    let NR := sumb (map nrB (ip_next pl)) in
    let k := BC (length KS) in
    let dmI := BAdd (BAdd (BC 2) (BMul (BC (length D)) (BAdd (BC 2) FIb))) FIb in
    let dmD := BAdd (BAdd (BC 2) (BMul (BC (length D)) (BAdd (BC 2) FDb))) FDb in
    let NS1 := BAdd NSb (BC 1) in
    let FD1 := BAdd FDb (BC 1) in
    sumb [BAdd (BC 1) (BMul NIb dmI); BC 1;
          sumb [BC 3; BMul NS1 FD1; BAdd (BC 1) (BMul NSb dmD); BMul NS1 (BC (L + 3)); BC 1; BMul NSb (BC (2 * MC KS L + 3))];
          sumb [BC 2; BMul (BAdd NIb (BC 1)) (BAdd (BC 3) (BMul NIb (BC (2 + L))));
                BMul NIb (BC (4 + length (ip_hs pl) * (2 + L) + length (ip_nh pl) * (2 + L)));
                BAdd (BC 1) (BC (length (ip_hs pl) * (3 + MCc)))];
          sumb [BC 2; BMul (BAdd NIb (BC 1)) (BAdd (BC 3) (BMul NIb (BC (2 + L))));
                BMul NIb (BC (2 + (length (ip_hs pl) + length (ip_nh pl) + 1) * (L + 1)));
                BAdd (BC 1) (BC (length (ip_hs pl) * (3 + MCc)))];
          goB pl sps scbs; BC 2;
          BMul (BAdd (BAdd NSb NR) (BC 1)) FD1;
          BMul (BAdd (BAdd NA NSb) (BC 1)) FD1; BC 1].

  Lemma istB_eq : forall D pl sps scbs, beval sg (istB D pl sps scbs) =
    ist_b ct sz L MCc sg KS nb (beval sg LGb) (beval sg DLb) (beval sg NIb) (beval sg NSb)
      (beval sg FIb) (beval sg FDb) (beval sg FOb) D pl sps (map (beval sg) scbs).
  Proof. intros D pl sps scbs. unfold istB, ist_b. cbv zeta. cbn [sumb beval]. rewrite goB_eq, na_sum, nr_sum. ring. Qed.
End Mirror.

(** ** A stratum's cost *)

Section StratB.
  Variable ct sz : rel -> bexp.
  Variable kz : rel -> list (list nat).
  Variable cols : rel -> nat -> shape.
  Variable dm : rel -> nat -> bexp.
  Variables A L MCc n : nat.
  Variable sg : nat -> nat.
  Variable KS : list value.
  Hypothesis HKL : forall k, In k KS -> vsize k <= L.
  Hypothesis Hz : forall x, bfresh n (sz x) = true.
  Hypothesis Hcsf : forall x k, sfresh n (cols x k) = true.
  Variable rb : rule -> bexp * bexp * bexp.
  Variable lg : bexp.

  Definition rcB (r : rule) : bexp := fst (fst (rb r)).
  Definition rkB (r : rule) : bexp := snd (fst (rb r)).
  Definition rzB (r : rule) : bexp := snd (rb r).

  Definition nfS (sp : splan) : bexp := sumb (map rkB (sp_rules sp)).

  Definition stratB (sp : splan) : bexp :=
    let rs := sp_rules sp in
    let NF := nfS sp in
    let FO := FSb L (maxb (map rzB rs)) in
    sumb [BC 1; sumb (map (ixB ct sz L MCc) (sp_ix sp)); BAdd (BC 1) (sumb (map (cixB ct sz L MCc) (sp_cix sp))); BC 1;
          sumb (map (fun r => BAdd (rcB r) (rkB r)) rs);
          sumb [BMul (BMul (BMul (BC 6) (BAdd FO (BC 1))) lg) (BAdd NF (BC 1)); BMul (BAdd NF (BC 1)) (BC (L + 3)); BC 1;
                BMul NF (BAdd (BC (2 * MCc + 1)) (BMul (BC 2) (BAdd FO (BC 1))))]].

  Lemma stratB_eq : forall sp,
    let rcost := fun r => let '(c, _, _) := rb r in beval sg c in
    let rcnt := fun r => let '(_, k, _) := rb r in beval sg k in
    let rsz := fun r => let '(_, _, z) := rb r in beval sg z in
    let NF := list_sum (map rcnt (sp_rules sp)) in
    let FO := FS L (lmax rsz (sp_rules sp)) in
    beval sg (stratB sp) =
    1 + list_sum (map (fun r => 2 * MCc + 3 * (beval sg (ct r) + 1) * (FS L (beval sg (sz r)) + 6)) (sp_ix sp)) +
    (1 + list_sum (map (fun rc => 2 * MCc + 8 * (beval sg (ct (fst rc)) + 1) * (FS L (beval sg (sz (fst rc))) + 9)) (sp_cix sp))) + 1 +
    list_sum (map (fun r => rcost r + rcnt r) (sp_rules sp)) +
    (6 * (FO + 1) * beval sg lg * (NF + 1) + (NF + 1) * (L + 3) + 1 + NF * (2 * MCc + 1 + 2 * (FO + 1))).
  Proof.
    intros sp rcost rcnt rsz NF FO. unfold stratB, nfS, NF, FO. cbn [sumb beval]. rewrite FSb_eq, ix_sum', cix_sum.
    rewrite (sumb_map_eq sg (fun r => BAdd (rcB r) (rkB r)) (fun r => rcost r + rcnt r))
      by (intros r; unfold rcost, rcnt, rcB, rkB; cbn [beval]; destruct (rb r) as [[c k] z]; reflexivity).
    rewrite (sumb_map_eq sg rkB rcnt) by (intros r; unfold rcnt, rkB; destruct (rb r) as [[c k] z]; reflexivity).
    rewrite (maxb_map_eq sg rzB rsz) by (intros r; unfold rsz, rzB; destruct (rb r) as [[c k] z]; reflexivity).
    ring.
  Qed.

  Theorem stratum_ok_of : forall fuel sp,
    sp_own sp = false ->
    (forall h K, In h (sp_heads sp) -> In K (kz h) ->
       (exists r e, (forall r', In r' (sp_rules sp) -> head r' = h -> r' = r) /\ ragg r = Some e /\ K = seq 0 (length (head_args r))) \/
       (K = [0] /\ forall r', In r' (sp_rules sp) -> head r' = h -> ragg r' = None /\ length (head_args r') = 1) \/
       (exists r, (forall r', In r' (sp_rules sp) -> head r' = h -> r' = r) /\ dep_rule kz r K = true)) ->
    (forall r, In r (sp_rules sp) -> rbound ct sz kz cols dm A L MCc n lg r = Some (rb r)) ->
    (forall r, In r (sp_rules sp) -> logk (beval sg (rsols ct sz kz cols A L MCc n r)) <= beval sg lg) ->
    (forall r, In r (sp_rules sp) ->
       (forall x, In x (body_rels (body r)) -> In (VStr x) KS) /\ In (head r) (sp_heads sp) /\
       In (VStr (head r)) KS /\ length (head_args r) + 1 <= A) ->
    (forall x, In x (sp_ix sp) -> In (VStr x) KS) ->
    (forall rc, In rc (sp_cix sp) -> snd rc = [0; 1] /\ In (VStr (fst rc)) KS) ->
    logk (beval sg (nfS sp)) <= beval sg lg ->
    (forall h, In h (sp_heads sp) ->
       (beval sg (sumb (map rkB (filter (fun r => String.eqb (head r) h) (sp_rules sp)))) <= beval sg (ct h) \/
        (((forall r, In r (sp_rules sp) -> head r = h -> ragg r = None /\ head_args r = []) \/
          dep_head kz (sp_rules sp) h [] = true) /\ 1 <= beval sg (ct h))) /\
       forall r, In r (sp_rules sp) -> head r = h -> beval sg (rzB r) <= beval sg (sz h)) ->
    (forall r, In r (sp_rules sp) -> forall k v, vsize v <= beval sg (rzB r) ->
       (k < length (head_args r) -> fits sg v (rcol cols n r k)) ->
       (k = length (head_args r) -> fits sg v (racol ct sz kz cols A L MCc n r)) -> fits sg v (cols (head r) k)) ->
    (forall h k, In h (sp_heads sp) -> k < A ->
       beval sg (sumb (map (fun r => match csrc r k with Some (x, j) => dm x j | None => rkB r end)
                           (filter (fun r => String.eqb (head r) h) (sp_rules sp)))) <= beval sg (dm h k)) ->
    stratum_ok ct sz kz cols dm A L MCc sg KS (S fuel) sp (map compile_rule (sp_rules sp)) (beval sg (stratB sp)).
  Proof.
    intros fuel sp Hown Hkh Hrb Hlg Hr Hix Hcix Hnf Hnew Hch Hdn m Hm Hs Hkf Hcf Hdf He.
    assert (Hnf' : logk (list_sum (map (fun r => let '(_, k, _) := rb r in beval sg k) (sp_rules sp))) <= beval sg lg).
    { unfold nfS in Hnf. rewrite (sumb_map_eq sg rkB (fun r => let '(_, k, _) := rb r in beval sg k)) in Hnf
        by (intros r; unfold rkB; destruct (rb r) as [[c k] z]; reflexivity). exact Hnf. }
    assert (Hnew' : forall h, In h (sp_heads sp) ->
       (list_sum (map (fun r => let '(_, k, _) := rb r in beval sg k) (filter (fun r => String.eqb (head r) h) (sp_rules sp))) <= beval sg (ct h) \/
        (((forall r, In r (sp_rules sp) -> head r = h -> ragg r = None /\ head_args r = []) \/
          dep_head kz (sp_rules sp) h [] = true) /\ 1 <= beval sg (ct h))) /\
       forall r, In r (sp_rules sp) -> head r = h -> (let '(_, _, z) := rb r in beval sg z) <= beval sg (sz h)).
    { intros h Hh. destruct (Hnew h Hh) as [H1 H2]. split.
      - destruct H1 as [H1 | H1]; [left | right; exact H1].
        rewrite (sumb_map_eq sg rkB (fun r => let '(_, k, _) := rb r in beval sg k)) in H1
          by (intros r; unfold rkB; destruct (rb r) as [[c k] z]; reflexivity). exact H1.
      - intros r Hin Eh. specialize (H2 r Hin Eh). unfold rzB in H2. destruct (rb r) as [[c k] z]. exact H2. }
    assert (Hch' : forall r, In r (sp_rules sp) -> forall k v, vsize v <= (let '(_, _, z) := rb r in beval sg z) ->
       (k < length (head_args r) -> fits sg v (rcol cols n r k)) ->
       (k = length (head_args r) -> fits sg v (racol ct sz kz cols A L MCc n r)) -> fits sg v (cols (head r) k)).
    { intros r Hin k v Hv. apply (Hch r Hin k v). unfold rzB. destruct (rb r) as [[c k0] z]. exact Hv. }
    assert (Hdn' : forall h k, In h (sp_heads sp) -> k < A ->
       list_sum (map (fun r => match csrc r k with Some (x, j) => beval sg (dm x j) | None => let '(_, k, _) := rb r in beval sg k end)
                     (filter (fun r => String.eqb (head r) h) (sp_rules sp))) <= beval sg (dm h k)).
    { intros h k Hh Hk. specialize (Hdn h k Hh Hk).
      rewrite (sumb_map_eq sg _ (fun r => match csrc r k with Some (x, j) => beval sg (dm x j) | None => let '(_, k, _) := rb r in beval sg k end)) in Hdn
        by (intros r; destruct (csrc r k) as [[x j]|]; [reflexivity | unfold rkB; destruct (rb r) as [[c k0] z]; reflexivity]).
      exact Hdn. }
    destruct (stratum_le ct sz ct sz kz cols dm dm A L MCc n sg KS sp m rb (fun _ => lg) lg fuel HKL Hm Hs Hkf Hcf Hdf Hkh Hown He Hrb Hlg Hr Hix Hcix Hz Hcsf
                Hnf' (fun x _ => conj (le_n _) (le_n _)) Hnew' Hch' (fun x k _ => le_n _) Hdn') as [C [E [M [S [K [Cf Df]]]]]].
    split.
    - rewrite stratB_eq. exact C.
    - eexists. split; [exact E |]. split; [exact M | split; [exact S | split; [exact K | split; [exact Cf | exact Df]]]].
  Qed.
End StratB.

(** ** The columns of rules' heads

    A head's column has the join of the shapes its rules give it ([hcol]),
    computed stratum by stratum into a table ([tab_upto]), each stratum's
    from the columns of what it reads. *)

Fixpoint joinl (d : shape) (l : list shape) : shape :=
  match l with [] => d | [s] => s | s :: l' => join s (joinl d l') end.

Lemma fits_joinl : forall sg v d l s, In s l -> fits sg v s -> fits sg v (joinl d l).
Proof.
  intros sg v d. induction l as [|s0 l IH]; intros s Hin Hf; [destruct Hin |].
  destruct l as [|s1 l'].
  - destruct Hin as [<- | []]. exact Hf.
  - cbn [joinl]. destruct Hin as [<- | Hin]; [apply fits_join_l, Hf | apply fits_join_r, (IH s Hin Hf)].
Qed.

Lemma sfresh_joinl : forall n d l, sfresh n d = true -> (forall s, In s l -> sfresh n s = true) -> sfresh n (joinl d l) = true.
Proof.
  intros n d. induction l as [|s0 l IH]; intros Hd H; [exact Hd |].
  destruct l as [|s1 l']; [apply H; left; reflexivity |].
  cbn [joinl]. apply sfresh_join; [apply H; left; reflexivity | apply IH; [exact Hd | intros s Hs; apply H; right; exact Hs]].
Qed.

Lemma pshapes_ext : forall c c' r ps j, (forall k, c r k = c' r k) -> pshapes c r j ps = pshapes c' r j ps.
Proof.
  intros c c' r. induction ps as [|q ps IH]; intros j H; [reflexivity |].
  destruct q as [x | | v]; cbn [pshapes]; [rewrite H, (IH (S j) H) | apply IH, H | apply IH, H]; reflexivity.
Qed.

Lemma lgamma_ext : forall c c' n ls G, (forall x k, In x (body_rels ls) -> c x k = c' x k) -> lgamma c n G ls = lgamma c' n G ls.
Proof.
  intros c c' n. induction ls as [|l ls IH]; intros G H; [reflexivity |].
  destruct l as [r ps | r ps | x e | e | x e]; cbn [lgamma body_rels] in *.
  - rewrite (pshapes_ext c c' r ps 0 (fun k => H r k (or_introl eq_refl))). apply IH. intros y k Hy. apply H. right. exact Hy.
  - apply IH. intros y k Hy. apply H. right. exact Hy.
  - destruct (ebound n G e) as [[s0 c0]|]; [apply IH; exact H | reflexivity].
  - apply IH, H.
  - destruct (ebound n G e) as [[s0 c0]|]; [apply IH; exact H | reflexivity].
Qed.

Lemma rcol_ext : forall c c' n r k, (forall x j, In x (body_rels (body r)) -> c x j = c' x j) -> rcol c n r k = rcol c' n r k.
Proof.
  intros c c' n r k H. unfold rcol. destruct (copy_of r) as [[x j]|] eqn:Hcp.
  - destruct (copy_of_spec r x j Hcp) as [_ [_ [_ [ps Hb]]]]. apply H. rewrite Hb. left. reflexivity.
  - rewrite (lgamma_ext c c' n (body r) [] H). reflexivity.
Qed.

Lemma lbound_ext : forall ct sz kz c c' A L K MCc n ls G, (forall x k, In x (body_rels ls) -> c x k = c' x k) ->
  lbound ct sz kz c A L K MCc n G ls = lbound ct sz kz c' A L K MCc n G ls.
Proof.
  intros ct sz kz c c' A L K MCc n. induction ls as [|l ls IH]; intros G H; [reflexivity |].
  destruct l as [r ps | r ps | x e | e | x e]; cbn [lbound body_rels] in *.
  - rewrite (pshapes_ext c c' r ps 0 (fun k => H r k (or_introl eq_refl))).
    rewrite (IH _ (fun y k Hy => H y k (or_intror Hy))). unfold EC, FZ. rewrite (H r 0 (or_introl eq_refl)), (H r 1 (or_introl eq_refl)). reflexivity.
  - rewrite (IH G (fun y k Hy => H y k (or_intror Hy))). unfold EC, FZ. rewrite (H r 0 (or_introl eq_refl)), (H r 1 (or_introl eq_refl)). reflexivity.
  - destruct (ebound n G e) as [[s0 c0]|]; [rewrite (IH _ H) |]; reflexivity.
  - destruct (ebound n G e) as [[s0 c0]|]; [rewrite (IH _ H) |]; reflexivity.
  - destruct (ebound n G e) as [[s0 c0]|]; [rewrite (IH _ H) |]; reflexivity.
Qed.

Lemma racol_ext : forall ct sz kz c c' A L MCc n r, (forall x j, In x (body_rels (body r)) -> c x j = c' x j) ->
  racol ct sz kz c A L MCc n r = racol ct sz kz c' A L MCc n r.
Proof.
  intros ct sz kz c c' A L MCc n r H. unfold racol, rsols.
  rewrite (lgamma_ext c c' n (body r) [] H), (lbound_ext ct sz kz c c' A L (rule_K r) MCc n (body r) [] H). reflexivity.
Qed.

Lemma racol_fresh : forall ct sz kz c A L MCc n r, (forall x, bfresh n (ct x) = true) -> (forall x, bfresh n (sz x) = true) ->
  (forall x j, sfresh n (c x j) = true) -> sfresh n (racol ct sz kz c A L MCc n r) = true.
Proof.
  intros ct sz kz c A L MCc n r Hct Hsz Hc. unfold racol.
  destruct (ragg r) as [e|]; [| reflexivity]. destruct (lgamma c n [] (body r)) as [Gf|] eqn:Hg; [| reflexivity].
  destruct (ebound n Gf e) as [[se ce]|] eqn:He; [| reflexivity].
  pose proof (lgamma_fresh c n Hc (body r) [] Gf Hg (gfresh_nil n)) as HGf.
  cbn [sfresh]. rewrite (proj1 (ebound_fresh e n Gf se ce He HGf)), andb_true_r. unfold rsols.
  destruct (lbound ct sz kz c A L (rule_K r) MCc n [] (body r)) as [[cb sb]|] eqn:Hl; [| reflexivity].
  exact (lbound_fresh ct sz kz c A L MCc n Hct Hc (rule_K r) (body r) [] cb sb Hl (gfresh_nil n)).
Qed.

Lemma rcol_fresh : forall c n r k, (forall x j, sfresh n (c x j) = true) -> sfresh n (rcol c n r k) = true.
Proof.
  intros c n r k Hc. unfold rcol. destruct (copy_of r) as [[x j]|]; [apply Hc |].
  destruct (lgamma c n [] (body r)) as [Gf|] eqn:Hg; [| reflexivity].
  destruct (ebounds n Gf (head_args r)) as [hs|] eqn:Hh; [| reflexivity].
  destruct (nth_error hs k) as [[s0 c0]|] eqn:Hn; [| reflexivity].
  pose proof (lgamma_fresh c n Hc (body r) [] Gf Hg (gfresh_nil n)) as HGf.
  exact (ebounds_fresh n (head_args r) Gf hs Hh HGf (s0, c0) (nth_error_In _ _ Hn)).
Qed.

Lemma find_map_head : forall {X : Type} (F : rel -> X) hs (t : list (rel * X)) h, In h hs ->
  find (fun p => String.eqb (fst p) h) (map (fun h' => (h', F h')) hs ++ t) = Some (h, F h).
Proof.
  intros X F. induction hs as [|a hs IH]; intros t h Hin; [destruct Hin |]. cbn [map app find fst].
  destruct (String.eqb a h) eqn:E; [apply String.eqb_eq in E; subst; reflexivity |].
  destruct Hin as [-> | Hin]; [rewrite String.eqb_refl in E; discriminate | apply IH, Hin].
Qed.

Lemma find_map_out : forall {X : Type} (F : rel -> X) hs (t : list (rel * X)) x, ~ In x hs ->
  find (fun p => String.eqb (fst p) x) (map (fun h' => (h', F h')) hs ++ t) = find (fun p => String.eqb (fst p) x) t.
Proof.
  intros X F. induction hs as [|a hs IH]; intros t x H; [reflexivity |]. cbn [map app find fst].
  destruct (String.eqb a x) eqn:E; [apply String.eqb_eq in E; subst; exfalso; apply H; left; reflexivity |].
  apply IH. intros H'. apply H. right. exact H'.
Qed.

Lemma nth_map_seq : forall {X : Type} (G : nat -> X) A k d, k < A -> nth k (map G (seq 0 A)) d = G k.
Proof.
  intros X G A k d H. rewrite nth_indep with (d' := G 0) by (rewrite length_map, length_seq; exact H).
  rewrite map_nth, seq_nth by exact H. reflexivity.
Qed.

(** Strata in order: a head is no later stratum's head, and a stratum's
    rules read no head of it or of a later stratum. *)
Fixpoint strat_okb (sps : list splan) : bool :=
  match sps with
  | [] => true
  | sp :: sps' =>
      forallb (fun h => forallb (fun sp' => negb (mem h (sp_heads sp'))) sps') (sp_heads sp) &&
      forallb (fun r => forallb (fun x => forallb (fun sp' => negb (mem x (sp_heads sp'))) sps) (body_rels (body r))) (sp_rules sp) &&
      strat_okb sps'
  end.

Lemma strat_okb_app : forall pre sp post, strat_okb (pre ++ sp :: post) = true ->
  (forall h, In h (sp_heads sp) -> forall sp', In sp' post -> ~ In h (sp_heads sp')) /\
  (forall r x, In r (sp_rules sp) -> In x (body_rels (body r)) -> forall sp', In sp' (sp :: post) -> ~ In x (sp_heads sp')).
Proof.
  induction pre as [|a pre IH]; intros sp post H; cbn [app strat_okb] in H.
  - apply andb_true_iff in H as [H _]. apply andb_true_iff in H as [H1 H2]. rewrite forallb_forall in H1, H2. split.
    + intros h Hh sp' Hsp' Hin. specialize (H1 h Hh). rewrite forallb_forall in H1. specialize (H1 sp' Hsp').
      apply negb_true_iff in H1. apply mem_iff in Hin. congruence.
    + intros r x Hr Hx sp' Hsp' Hin. specialize (H2 r Hr). rewrite forallb_forall in H2. specialize (H2 x Hx).
      rewrite forallb_forall in H2. specialize (H2 sp' Hsp'). apply negb_true_iff in H2. apply mem_iff in Hin. congruence.
  - apply andb_true_iff in H as [_ H]. exact (IH sp post H).
Qed.

(** ** The analysis of a plan *)

Definition rbd (o : option (bexp * bexp * bexp)) : bexp * bexp * bexp :=
  match o with Some t => t | None => (BC 0, BC 0, BC 0) end.
Definition nbd (o : option (bexp * bexp * bexp * bexp)) : bexp * bexp * bexp * bexp :=
  match o with Some t => t | None => (BC 0, BC 0, BC 0, BC 0) end.
Definition is_some {X : Type} (o : option X) : bool := match o with Some _ => true | None => false end.

Definition cands (np : nplan) : list rule := match np_mode np with KAnti cs => cs | _ => [] end.

(** The state within the caps. *)
Definition caps_ok (caps : list (rel * nat)) (d : db) : Prop :=
  forall x c, In (x, c) caps -> length (filter (fun f => String.eqb (fst f) x) d) <= c.

Section An.
  Variable cp : cplan.
  (** The keys the server checks: of state relations on each state it commits,
      of input relations on each tick's inputs. *)
  Variable keys : list (rel * list nat).
  (** Limits on the columns of inputs and of the state, [(r, k, b)]: every
      value in column [k] of [r] has size at most [b] (the server checks
      them, as it does keys). *)
  Variable lims : list (rel * nat * nat).
  (** Caps on state relations, [(r, c)]: the state holds at most [c] facts
      of [r] (the server checks them on what each tick commits). *)
  Variable caps : list (rel * nat).

  Definition an_pl : iplan := cp_ip cp.
  Definition an_D : list reldecl := decls (ip_prog an_pl).
  Definition an_R : list rel := map rname an_D.
  Definition an_KS : list value := map VStr an_R.
  Definition an_L : nat := fold_right Nat.max 0 (map vsize an_KS).
  Definition an_MC : nat := MC an_KS an_L.
  Definition an_srules : list rule := flat_map (fun p => sp_rules (fst p)) (cp_strata cp).
  Definition an_nrules : list rule := flat_map (fun np => np_gens np ++ cands np) (ip_next an_pl).
  Definition an_A : nat :=
    S (Nat.max (fold_right Nat.max 0 (map (fun d => length (rcols d)) an_D))
               (fold_right Nat.max 0 (map (fun r => length (head_args r)) (an_srules ++ an_nrules)))).
  Definition an_ct : rel -> bexp := ctb an_R.
  Definition an_sz : rel -> bexp := szb an_R.
  Definition an_lg : bexp := lgb an_R.
  Definition an_n : nat := nfresh an_R (length (cp_strata cp)).

  (** A column's shape: an integer column of a relation no rule defines
      (an input's or the state's) has magnitudes within the integer limit,
      a column of one with a limit, values within it; any other column,
      values within its relation's size. *)
  Definition int_col (r : rel) (k : nat) : bool :=
    negb (mem r (ip_hs an_pl)) &&
    match cols an_D r with Some ts => match nth_error ts k with Some TInt => true | _ => false end | None => false end.
  Definition an_iz : bexp := BV (izsym an_R).
  Definition col_lim (r : rel) (k : nat) : option nat :=
    if mem r (ip_hs an_pl) then None
    else option_map snd (find (fun l => String.eqb (fst (fst l)) r && Nat.eqb (snd (fst l)) k) lims).
  Definition an_ukz (r : rel) : list (list nat) := map snd (filter (fun k => String.eqb (fst k) r) keys).
  (** An aggregate's group keys: a key of its head, when it is the head's only rule. *)
  Definition agg_key (h : rel) : list (list nat) :=
    match filter (fun r => String.eqb (head r) h) an_srules with
    | [r] => match ragg r with Some _ => [seq 0 (length (head_args r))] | None => [] end
    | _ => []
    end.
  (** A relation of one column: its column is a key. *)
  Definition ar1_key (r : rel) : list (list nat) :=
    if mem r (ip_hs an_pl) then
      if forallb (fun ru => negb (String.eqb (head ru) r) || (negb (is_some (ragg ru)) && Nat.eqb (length (head_args ru)) 1)) an_srules
      then [[0]] else []
    else match cols an_D r with Some [_] => [[0]] | _ => [] end.
  Definition base_keys (r : rel) : list (list nat) := an_ukz r ++ agg_key r ++ ar1_key r.
  Definition dep_keys_at (t : list (rel * list (list nat))) (r : rel) : list (list nat) :=
    match find (fun p => String.eqb (fst p) r) t with Some (_, ks) => ks | None => [] end.
  Fixpoint dep_keys_upto (t : list (rel * list (list nat))) (sps : list splan) : list (rel * list (list nat)) :=
    match sps with
    | [] => t
    | sp :: rest =>
        let kz := fun r => base_keys r ++ dep_keys_at t r in
        dep_keys_upto (map (fun h => (h, filter (dep_head kz (sp_rules sp) h) [[]; [0]])) (uniq (sp_heads sp)) ++ t) rest
    end.
  Definition an_deptab := dep_keys_upto [] (map fst (cp_strata cp)).
  Definition dep_keys (r : rel) : list (list nat) :=
    if mem r (ip_hs an_pl) then dep_keys_at an_deptab r else [].
  Definition auto_keys (r : rel) : list (list nat) := ar1_key r ++ dep_keys r.
  Definition an_kz (r : rel) : list (list nat) := an_ukz r ++ agg_key r ++ auto_keys r.

  (** A bool or unit column of such a relation: values of size 1. *)
  Definition unit_col (r : rel) (k : nat) : bool :=
    negb (mem r (ip_hs an_pl)) &&
    match cols an_D r with Some ts => match nth_error ts k with Some TBool | Some TUnit => true | _ => false end | None => false end.
  Definition an_cs0 (r : rel) (k : nat) : shape :=
    if int_col r k then SN an_iz
    else if unit_col r k then SL (BC 1)
    else match col_lim r k with Some b => SL (BC b) | None => if mem r (ip_hs an_pl) then SL (an_sz r) else SL (BV 0) end.

  (** A relation's declared arity, and (no rule defining it) its row's size:
      its columns' shapes. *)
  Definition arity (r : rel) : nat := match cols an_D r with Some ts => length ts | None => 0 end.
  Definition rowb (r : rel) : bexp := BAdd (BC 1) (sumb (map (fun k => BAdd (BC 1) (flat (an_cs0 r k))) (seq 0 (arity r)))).
  Definition an_rz0 (r : rel) : bexp := if mem r (ip_hs an_pl) then BC 0 else rowb r.

  (** A rule's shape for its head's column [k]: its argument's, or (an
      aggregate's) the head's size. *)
  Definition rcolz (c : rel -> nat -> shape) (r : rule) (k : nat) : shape :=
    if Nat.ltb k (length (head_args r)) then rcol c an_n r k
    else if Nat.eqb k (length (head_args r)) && is_some (ragg r) then racol an_ct an_sz an_kz c an_A an_L an_MC an_n r
    else SL (an_sz (head r)).
  Definition hcol (c : rel -> nat -> shape) (sp : splan) (h : rel) (k : nat) : shape :=
    joinl (SL (an_sz h)) (map (fun r => rcolz c r k) (filter (fun r => String.eqb (head r) h) (sp_rules sp))).
  Definition tcol (t : list (rel * list shape)) (r : rel) (k : nat) : shape :=
    match find (fun p => String.eqb (fst p) r) t with Some (_, ss) => nth k ss (an_cs0 r k) | None => an_cs0 r k end.
  Fixpoint tab_upto (t : list (rel * list shape)) (sps : list splan) : list (rel * list shape) :=
    match sps with
    | [] => t
    | sp :: sps' => tab_upto (map (fun h => (h, map (fun k => hcol (tcol t) sp h k) (seq 0 an_A))) (sp_heads sp) ++ t) sps'
    end.
  Definition an_tab : list (rel * list shape) := tab_upto [] (map fst (cp_strata cp)).
  (* Share the immutable table across the column lookups of one analysis.
     Keeping the let outside the lambdas avoids rebuilding it per lookup in
     the strict extracted runtime; this is definitionally the same function. *)
  Definition an_cs : rel -> nat -> shape :=
    let table := an_tab in fun r k => tcol table r k.

  Lemma tcol_out : forall sps t x k, (forall sp, In sp sps -> ~ In x (sp_heads sp)) -> tcol (tab_upto t sps) x k = tcol t x k.
  Proof.
    induction sps as [|sp sps IH]; intros t x k H; [reflexivity |]. cbn [tab_upto].
    rewrite IH by (intros sp' H'; apply H; right; exact H'). unfold tcol. rewrite find_map_out by (apply H; left; reflexivity).
    reflexivity.
  Qed.

  Lemma tcol_head : forall t sp sps h k, In h (sp_heads sp) -> (forall sp', In sp' sps -> ~ In h (sp_heads sp')) ->
    tcol (tab_upto t (sp :: sps)) h k = if Nat.ltb k an_A then hcol (tcol t) sp h k else an_cs0 h k.
  Proof.
    intros t sp sps h k Hh Hs. cbn [tab_upto]. rewrite tcol_out by exact Hs. unfold tcol at 1. rewrite find_map_head by exact Hh.
    destruct (Nat.ltb k an_A) eqn:E; [apply Nat.ltb_lt in E; apply nth_map_seq, E |].
    apply Nat.ltb_ge in E. apply nth_overflow. rewrite length_map, length_seq. exact E.
  Qed.

  Lemma tab_upto_app : forall pre post t, tab_upto t (pre ++ post) = tab_upto (tab_upto t pre) post.
  Proof. induction pre as [|sp pre IH]; intros post t; [reflexivity | apply IH]. Qed.

  (** A column's distinct values: at most its relation's facts; a head's
      column (below the arity), at most the sum over its rules of their
      source column's values, or their facts. Computed stratum by stratum,
      like the shapes. *)
  Definition rdomb (d : rel -> nat -> bexp) (r : rule) (k : nat) : bexp :=
    match csrc r k with
    | Some (x, j) => d x j
    | None => snd (fst (rbd (rbound an_ct an_sz an_kz an_cs d an_A an_L an_MC an_n an_lg r)))
    end.
  Definition hdom (d : rel -> nat -> bexp) (sp : splan) (h : rel) (k : nat) : bexp :=
    sumb (map (fun r => rdomb d r k) (filter (fun r => String.eqb (head r) h) (sp_rules sp))).
  Definition tdom (t : list (rel * list bexp)) (r : rel) (k : nat) : bexp :=
    match find (fun p => String.eqb (fst p) r) t with Some (_, ds) => nth k ds (an_ct r) | None => an_ct r end.
  Fixpoint dtab_upto (t : list (rel * list bexp)) (sps : list splan) : list (rel * list bexp) :=
    match sps with
    | [] => t
    | sp :: sps' => dtab_upto (map (fun h => (h, map (fun k => hdom (tdom t) sp h k) (seq 0 an_A))) (sp_heads sp) ++ t) sps'
    end.
  Definition an_dm : rel -> nat -> bexp :=
    let table := dtab_upto [] (map fst (cp_strata cp)) in fun r k => tdom table r k.

  Lemma tdom_out : forall sps t x k, (forall sp, In sp sps -> ~ In x (sp_heads sp)) -> tdom (dtab_upto t sps) x k = tdom t x k.
  Proof.
    induction sps as [|sp sps IH]; intros t x k H; [reflexivity |]. cbn [dtab_upto].
    rewrite IH by (intros sp' H'; apply H; right; exact H'). unfold tdom. rewrite find_map_out by (apply H; left; reflexivity).
    reflexivity.
  Qed.

  Lemma tdom_head : forall t sp sps h k, In h (sp_heads sp) -> (forall sp', In sp' sps -> ~ In h (sp_heads sp')) ->
    tdom (dtab_upto t (sp :: sps)) h k = if Nat.ltb k an_A then hdom (tdom t) sp h k else an_ct h.
  Proof.
    intros t sp sps h k Hh Hs. cbn [dtab_upto]. rewrite tdom_out by exact Hs. unfold tdom at 1. rewrite find_map_head by exact Hh.
    destruct (Nat.ltb k an_A) eqn:E; [apply Nat.ltb_lt in E; apply nth_map_seq, E |].
    apply Nat.ltb_ge in E. apply nth_overflow. rewrite length_map, length_seq. exact E.
  Qed.

  Lemma dtab_upto_app : forall pre post t, dtab_upto t (pre ++ post) = dtab_upto (dtab_upto t pre) post.
  Proof. induction pre as [|sp pre IH]; intros post t; [reflexivity | apply IH]. Qed.



  Definition an_rbl (l : bexp) (r : rule) : bexp * bexp * bexp := rbd (rbound an_ct an_sz an_kz an_cs an_dm an_A an_L an_MC an_n l r).
  Definition an_rb (r : rule) : bexp * bexp * bexp := an_rbl an_lg r.
  Definition an_nb (np : nplan) : bexp * bexp * bexp * bexp := nbd (dbound an_ct an_sz an_kz an_cs an_dm an_A an_L an_MC an_n an_lg np).
  (** Stratum [j]'s bound, its sorts with its own [logk] symbol. *)
  Definition an_slb (j : nat) : bexp := BV (slgsym an_R j).
  Definition an_scbs : list bexp :=
    map (fun j => match nth_error (cp_strata cp) j with
                  | Some p => stratB an_ct an_sz an_L an_MC (an_rbl (an_slb j)) (an_slb j) (fst p)
                  | None => BC 0
                  end) (seq 0 (length (cp_strata cp))).

  Definition an_NI : bexp := BV 1.
  Definition an_NS : bexp := BV 2.
  Definition an_CTM : bexp := maxb (map an_ct an_R).
  (** An input's or a state's fact has values within the limit, [BV 0]. *)
  (** An input's fact: at most [an_A] values within the limit (inputs are
      checked for types only by the tick); the state's: a base row. *)
  Definition an_FI : bexp := FSb an_L (BAdd (BC 1) (BMul (BC an_A) (BAdd (BC 1) (BV 0)))).
  Definition an_RZ : bexp := maxb (map an_rz0 (ip_nh an_pl)).
  Definition an_FD : bexp := BMax (FSb an_L an_RZ) (maxb (map (nfB an_nb) (ip_next an_pl))).
  Definition an_FO : bexp := maxb (map (FRb an_sz an_L) (ip_outs an_pl)).
  Definition an_DL : bexp := BAdd (BC (length an_KS + length (ip_next an_pl))) an_NI.

  (** The bound on a tick's cost. *)
  Definition an_W : bexp :=
    istB an_ct an_sz an_L an_MC an_KS an_nb an_lg an_DL an_NI an_NS an_FI an_FD an_FO an_D an_pl (cp_strata cp) an_scbs.

  Definition gcntb (rs : list rule) : bexp :=
    match gbounds an_ct an_sz an_kz an_cs an_dm an_A an_L an_MC an_n an_lg rs with Some gs => gcnt gs | None => BC 0 end.

  (** A bound on every list a tick sorts. *)
  Definition an_TB : bexp :=
    sumb [an_NI; sumb (map (naB an_nb) (ip_next an_pl));
          sumb (map (nrB an_nb) (ip_next an_pl));
          sumb (map an_ct (ip_outs an_pl));
          sumb (map (rsols an_ct an_sz an_kz an_cs an_A an_L an_MC an_n) an_srules);
          sumb (map (fun p => nfS an_rb (fst p)) (cp_strata cp));
          sumb (map (fun r => BAdd (isols an_ct an_sz an_kz an_cs an_A an_L an_MC an_n r) (rsols an_ct an_sz an_kz an_cs an_A an_L an_MC an_n r)) an_nrules);
          sumb (map (fun np => BAdd (gcntb (np_gens np)) (gcntb (cands np))) (ip_next an_pl))].

  Definition ctc (x : rel) (b : bexp) : list bcon :=
    match index_of x an_R with Some i => [CGe (3 + 3 * i) b] | None => [] end.
  Definition szc (x : rel) (b : bexp) : list bcon :=
    match index_of x an_R with Some i => [CGe (4 + 3 * i) b] | None => [] end.

  (** Base relations by the limits: a value's size, the inputs' and the
      state's facts. *)
  Definition capb (x : rel) : option nat := option_map snd (find (fun c => String.eqb (fst c) x) caps).

  Definition an_base : list bcon :=
    flat_map (fun x => szc x (an_rz0 x) ++
                       ctc x (if mem x (ip_nh an_pl) then match capb x with Some c => BC c | None => BV 2 end
                              else if mem x (ip_hs an_pl) then BC 0 else ilb an_R x)) an_R.

  (** A stratum's relations by its rules' bounds. *)
  (** A head's facts: its rules', or one, when they all make facts of no columns. *)
  Definition nocol (sp : splan) (h : rel) : bool :=
    forallb (fun r => negb (String.eqb (head r) h) || (negb (is_some (ragg r)) && Nat.eqb (length (head_args r)) 0)) (sp_rules sp).
  Definition hcnt (sp : splan) (h : rel) : bexp :=
    if nocol sp h || dep_head an_kz (sp_rules sp) h [] then BC 1
    else sumb (map (rkB an_rb) (filter (fun r => String.eqb (head r) h) (sp_rules sp))).

  Definition an_derived : list bcon :=
    flat_map (fun p => let sp := fst p in
                flat_map (fun h => ctc h (hcnt sp h)) (sp_heads sp) ++
                flat_map (fun r => szc (head r) (rzB an_rb r)) (sp_rules sp)) (cp_strata cp).

  (** Each stratum's [logk] symbol: of its facts and its rules' solutions. *)
  Definition an_sbody (j : nat) : bexp :=
    match nth_error (cp_strata cp) j with
    | Some p => BAdd (nfS an_rb (fst p)) (sumb (map (rsols an_ct an_sz an_kz an_cs an_A an_L an_MC an_n) (sp_rules (fst p))))
    | None => BC 0
    end.
  Definition an_slog : list bcon := map (fun j => CLog (slgsym an_R j) (an_sbody j)) (seq 0 (length (cp_strata cp))).

  (** The constraints on the symbols, in an order a single pass meets. *)
  Definition an_cons : list bcon := an_base ++ an_derived ++ an_slog ++ [CLog (lgsym an_R) an_TB].

Definition cols01 (cs : list nat) : bool := match cs with [0; 1] => true | _ => false end.

Lemma cols01_eq : forall cs, cols01 cs = true -> cs = [0; 1].
Proof. intros [|[|[|]] [|[|[|]] [|]]]; cbn; congruence. Qed.

  (** What the bounds need of the plan. *)
  Definition subR (l : list rel) : bool := forallb (fun x => mem x an_R) l.

  Definition rule_okb (x : option rel) (r : rule) : bool :=
    subR (body_rels (body r)) && mem (head r) an_R && Nat.leb (length (head_args r) + 1) an_A &&
    match x with Some h => String.eqb (head r) h | None => true end.

  Definition sp_okb (sp : splan) : bool :=
    negb (sp_own sp) && subR (sp_reads sp) && subR (sp_heads sp) && subR (sp_ix sp) &&
    forallb (fun rc => mem (fst rc) an_R && cols01 (snd rc)) (sp_cix sp) &&
    forallb (fun h => negb (existsb (fun k => String.eqb (fst k) h) keys)) (sp_heads sp) &&
    forallb (fun h => mem h (ip_hs an_pl)) (sp_heads sp) &&
    forallb (fun h => forallb (dep_head an_kz (sp_rules sp) h) (dep_keys h)) (sp_heads sp) &&
    forallb (fun r => rule_okb None r && mem (head r) (sp_heads sp) &&
                      is_some (rbound an_ct an_sz an_kz an_cs an_dm an_A an_L an_MC an_n an_lg r)) (sp_rules sp).

  Definition np_okb (np : nplan) : bool :=
    is_some (dbound an_ct an_sz an_kz an_cs an_dm an_A an_L an_MC an_n an_lg np) && mem (np_rel np) an_R && subR (np_reads np) &&
    forallb (rule_okb (Some (np_rel np))) (np_gens np ++ cands np) &&
    forallb (fun k => subR (body_rels (snd k))) (np_keeps np).

  Definition an_ok : bool :=
    forallb (fun p => sp_okb (fst p)) (cp_strata cp) && forallb np_okb (ip_next an_pl) &&
    subR (ip_nix an_pl) && subR (ip_outs an_pl) && subR (ip_hs an_pl) && subR (ip_nh an_pl) &&
    forallb (fun k => negb (mem (fst k) (ip_hs an_pl))) keys &&
    forallb (fun d => Nat.leb (length (rcols d)) an_A) an_D &&
    strat_okb (map fst (cp_strata cp)) && forallb (fun x => negb (mem x (ip_hs an_pl))) (ip_nh an_pl).
End An.

Lemma cv_nth : forall vs ts k v t, check_values vs ts = true -> nth_error vs k = Some v -> nth_error ts k = Some t -> check_value v t = true.
Proof.
  induction vs as [|a vs IH]; intros ts k v t H Hv Ht; [destruct k; discriminate |].
  destruct ts as [|b ts]; [discriminate |]. cbn [check_values] in H. apply andb_true_iff in H as [H1 H2].
  destruct k as [|k]; cbn [nth_error] in Hv, Ht; [injection Hv as <-; injection Ht as <-; exact H1 | exact (IH ts k v t H2 Hv Ht)].
Qed.

Lemma an_cs0_fresh : forall cp lims x k, sfresh (an_n cp) (an_cs0 cp lims x k) = true.
Proof.
  intros cp lims x k. unfold an_cs0, an_n, an_iz, an_sz.
  destruct (int_col cp x k); [cbn [sfresh]; apply izb_fresh |].
  destruct (unit_col cp x k); [reflexivity |].
  destruct (col_lim cp lims x k); cbn [sfresh]; [reflexivity | destruct (mem x (ip_hs (an_pl cp))); [apply szb_fresh | reflexivity]].
Qed.

Lemma tcol_fresh : forall cp lims t, (forall p, In p t -> forall s, In s (snd p) -> sfresh (an_n cp) s = true) ->
  forall x k, sfresh (an_n cp) (tcol cp lims t x k) = true.
Proof.
  intros cp lims t Ht x k. unfold tcol. destruct (find (fun p => String.eqb (fst p) x) t) as [[h ss]|] eqn:E; [| apply an_cs0_fresh].
  apply find_some in E as [E _]. destruct (nth_in_or_default k ss (an_cs0 cp lims x k)) as [Hin | ->]; [exact (Ht _ E _ Hin) | apply an_cs0_fresh].
Qed.

Lemma hcol_fresh : forall cp keys c sp h k, (forall x j, sfresh (an_n cp) (c x j) = true) -> sfresh (an_n cp) (hcol cp keys c sp h k) = true.
Proof.
  intros cp keys c sp h k Hc. unfold hcol. apply sfresh_joinl; [apply szb_fresh |].
  intros s Hs. apply in_map_iff in Hs as [r [<- _]]. unfold rcolz. destruct (Nat.ltb k (length (head_args r))); [apply rcol_fresh, Hc |].
  destruct (Nat.eqb k (length (head_args r)) && is_some (ragg r)); [| apply szb_fresh].
  apply racol_fresh; [apply ctb_fresh | apply szb_fresh | exact Hc].
Qed.

Lemma tab_upto_fresh : forall cp keys lims sps t, (forall p, In p t -> forall s, In s (snd p) -> sfresh (an_n cp) s = true) ->
  forall p, In p (tab_upto cp keys lims t sps) -> forall s, In s (snd p) -> sfresh (an_n cp) s = true.
Proof.
  intros cp keys lims. induction sps as [|sp sps IH]; intros t Ht; [exact Ht |]. cbn [tab_upto]. apply IH.
  intros p Hp s Hs. apply in_app_or in Hp as [Hp | Hp]; [| exact (Ht p Hp s Hs)].
  apply in_map_iff in Hp as [h [<- _]]. cbn [snd] in Hs. apply in_map_iff in Hs as [k [<- _]].
  apply hcol_fresh, tcol_fresh, Ht.
Qed.

Lemma an_cs_fresh : forall cp keys lims x k, sfresh (an_n cp) (an_cs cp keys lims x k) = true.
Proof. intros cp keys lims x k. unfold an_cs, an_tab. apply tcol_fresh, tab_upto_fresh. intros p []. Qed.

(** A fact's values, from its [k]-th on: in an integer column, within [Zl];
    in a column with a limit, within it. *)
Fixpoint ints_vals (cp : cplan) (lims : list (rel * nat * nat)) (Zl : Z) (r : rel) (k : nat) (vs : list value) : bool :=
  match vs with
  | [] => true
  | v :: vs' => (negb (int_col cp r k) || match v with VInt z => Z.leb (Z.abs z) Zl | _ => false end) &&
                match col_lim cp lims r k with Some b => Nat.leb (vsize v) b | None => true end &&
                ints_vals cp lims Zl r (S k) vs'
  end.

Lemma ints_vals_lim : forall cp lims Zl r vs k j v b, ints_vals cp lims Zl r k vs = true -> nth_error vs j = Some v ->
  col_lim cp lims r (k + j) = Some b -> vsize v <= b.
Proof.
  intros cp lims Zl r. induction vs as [|w vs IH]; intros k j v b H Hj Hl; [destruct j; discriminate |].
  cbn [ints_vals] in H. apply andb_true_iff in H as [Hw H]. apply andb_true_iff in Hw as [_ Hw].
  destruct j as [|j]; cbn [nth_error] in Hj.
  - injection Hj as <-. rewrite Nat.add_0_r in Hl. rewrite Hl in Hw. apply Nat.leb_le, Hw.
  - apply (IH (S k) j v b H Hj). rewrite <- Hl. f_equal. lia.
Qed.

Lemma ints_vals_ok : forall cp lims Zl r vs k j v, ints_vals cp lims Zl r k vs = true -> nth_error vs j = Some v -> int_col cp r (k + j) = true ->
  exists z, v = VInt z /\ (Z.abs z <= Zl)%Z.
Proof.
  intros cp lims Zl r. induction vs as [|w vs IH]; intros k j v H Hj Hi; [destruct j; discriminate |].
  cbn [ints_vals] in H. apply andb_true_iff in H as [Hw H]. apply andb_true_iff in Hw as [Hw _].
  destruct j as [|j]; cbn [nth_error] in Hj.
  - injection Hj as <-. rewrite Nat.add_0_r in Hi. rewrite Hi in Hw. cbn [negb orb] in Hw.
    destruct w; cbn in Hw; try discriminate. eexists. split; [reflexivity | apply Z.leb_le, Hw].
  - apply (IH (S k) j v H Hj). rewrite <- Hi. f_equal. lia.
Qed.

(** Every fact of [d] has its integer columns within the integer limit,
    and its columns with a limit within it. *)
Definition ints_ok (cp : cplan) (lims : list (rel * nat * nat)) (sg : nat -> nat) (d : db) : Prop :=
  forall f, In f d -> ints_vals cp lims (Z.of_nat (sg (izsym (an_R cp)))) (fst f) 0 (snd f) = true.

Lemma rbound_lg : forall ct sz kz cols dm A L MCc n lg lg' r c k z, rbound ct sz kz cols dm A L MCc n lg r = Some (c, k, z) ->
  exists c', rbound ct sz kz cols dm A L MCc n lg' r = Some (c', k, z).
Proof.
  intros ct sz kz cols dm A L MCc n lg lg' r c k z H. unfold rbound in *.
  destruct (copy_of r) as [[x j]|]; [injection H as <- <- <-; eexists; reflexivity |].
  destruct (lbound ct sz kz cols A L (rule_K r) MCc n [] (body r)) as [[cb sb]|]; [| discriminate].
  destruct (lgamma cols n [] (body r)) as [Gf|]; [| discriminate].
  destruct (ebounds n Gf (head_args r)) as [hs|]; [| discriminate].
  destruct (ragg r) as [e|]; [destruct (ebound n Gf e) as [[se ce]|]; [| discriminate] |];
    injection H as <- <- <-; eexists; reflexivity.
Qed.

Lemma an_rbl_kz : forall cp keys lims l l' r,
  rkB (an_rbl cp keys lims l) r = rkB (an_rbl cp keys lims l') r /\ rzB (an_rbl cp keys lims l) r = rzB (an_rbl cp keys lims l') r.
Proof.
  intros cp keys lims l l' r. unfold an_rbl, rkB, rzB.
  destruct (rbound (an_ct cp) (an_sz cp) (an_kz cp keys) (an_cs cp keys lims) (an_dm cp keys lims) (an_A cp) (an_L cp) (an_MC cp) (an_n cp) l r)
    as [[[c k] z]|] eqn:E1.
  - destruct (rbound_lg _ _ _ _ _ _ _ _ _ _ l' r c k z E1) as [c' E2]. rewrite E2. auto.
  - destruct (rbound (an_ct cp) (an_sz cp) (an_kz cp keys) (an_cs cp keys lims) (an_dm cp keys lims) (an_A cp) (an_L cp) (an_MC cp) (an_n cp) l' r)
      as [[[c k] z]|] eqn:E2; [| auto].
    destruct (rbound_lg _ _ _ _ _ _ _ _ _ _ l r c k z E2) as [c' E3]. congruence.
Qed.

Lemma nth_error_seq0 : forall n j, j < n -> nth_error (seq 0 n) j = Some j.
Proof. intros n j H. rewrite nth_error_nth' with (d := 0) by (rewrite length_seq; exact H). rewrite seq_nth by exact H. reflexivity. Qed.

Lemma ar1_key_head : forall cp r K, In K (ar1_key cp r) -> In r (ip_hs (an_pl cp)) ->
  K = [0] /\ forall ru, In ru (an_srules cp) -> head ru = r -> ragg ru = None /\ length (head_args ru) = 1.
Proof.
  intros cp r K HK Hh. unfold ar1_key in HK. assert (E : mem r (ip_hs (an_pl cp)) = true) by (apply mem_iff, Hh). rewrite E in HK.
  destruct (forallb _ _) eqn:Ef; [| destruct HK]. destruct HK as [<- | []]. split; [reflexivity |].
  intros ru Hru Eh. rewrite forallb_forall in Ef. specialize (Ef ru Hru). rewrite Eh, String.eqb_refl in Ef. cbn [negb orb] in Ef.
  apply andb_true_iff in Ef as [E1 E2]. destruct (ragg ru); [discriminate |]. split; [reflexivity | apply Nat.eqb_eq, E2].
Qed.

Lemma ar1_key_base : forall cp r K, In K (ar1_key cp r) -> ~ In r (ip_hs (an_pl cp)) ->
  K = [0] /\ exists t, cols (an_D cp) r = Some [t].
Proof.
  intros cp r K HK Hh. unfold ar1_key in HK. destruct (mem r (ip_hs (an_pl cp))) eqn:E; [apply mem_iff in E; contradiction |].
  destruct (cols (an_D cp) r) as [[|t [|t2 l]]|] eqn:Ec; [destruct HK | | destruct HK | destruct HK]. destruct HK as [<- | []]. eauto.
Qed.

Lemma auto_keys_base : forall cp keys r K, In K (auto_keys cp keys r) -> ~ In r (ip_hs (an_pl cp)) ->
  K = [0] /\ exists t, cols (an_D cp) r = Some [t].
Proof.
  intros cp keys r K HK Hh. unfold auto_keys, dep_keys in HK.
  destruct (mem r (ip_hs (an_pl cp))) eqn:E; [apply mem_iff in E; contradiction |].
  rewrite app_nil_r in HK. exact (ar1_key_base cp r K HK Hh).
Qed.

Lemma db_arity : forall D d f ts, db_ok D d -> In f d -> cols D (fst f) = Some ts -> length (snd f) = length ts.
Proof. intros D d f ts H Hf Hc. destruct (H f Hf) as [ts' [Hc' Hv]]. rewrite Hc in Hc'. injection Hc' as <-. apply (check_values_length _ _ Hv). Qed.

Lemma one_col_eq : forall f g : fact, fst f = fst g -> length (snd f) = 1 -> length (snd g) = 1 -> kproj [0] (snd f) = kproj [0] (snd g) -> f = g.
Proof.
  intros [fr [|a [|]]] [gr [|b [|]]] E Lf Lg Hp; cbn [fst snd length kproj map nth_error] in *; try lia.
  injection Hp as ->. subst. reflexivity.
Qed.

(** ** What the checks and the constraints give *)

Lemma index_of_in : forall x l, In x l -> exists i, index_of x l = Some i.
Proof.
  intros x. induction l as [|y l IH]; intros H; [contradiction |]. cbn [index_of].
  destruct (String.eqb x y) eqn:E; [eauto |]. destruct H as [<- | H]; [rewrite String.eqb_refl in E; discriminate |].
  destruct (IH H) as [i Hi]. rewrite Hi. cbn. eauto.
Qed.

Lemma uniq_in_r : forall l x, In x l -> In x (uniq l).
Proof.
  induction l as [|y l IH]; intros x H; [contradiction |]. cbn [uniq].
  destruct (mem y l) eqn:E.
  - destruct H as [<- | H]; [apply IH, mem_iff, E | apply IH, H].
  - destruct H as [<- | H]; [left; reflexivity | right; apply IH, H].
Qed.

Lemma in_sumb : forall sg b l, In b l -> beval sg b <= beval sg (sumb l).
Proof. intros sg b l. induction l as [|c l IH]; intros H; [contradiction |]. cbn [sumb beval]. destruct H as [<- | H]; [lia | specialize (IH H); lia]. Qed.

Lemma in_sumb_map : forall sg {X : Type} (f : X -> bexp) l x, In x l -> beval sg (f x) <= beval sg (sumb (map f l)).
Proof. intros sg X f l x H. apply in_sumb, in_map, H. Qed.

Lemma fold_max_in : forall l x, In x l -> x <= fold_right Nat.max 0 l.
Proof. induction l as [|y l IH]; intros x H; [contradiction |]. cbn [fold_right]. destruct H as [<- | H]; [lia | specialize (IH x H); lia]. Qed.

Lemma subR_in : forall R l, forallb (fun x => mem x R) l = true -> forall x, In x l -> In x R.
Proof. intros R l H x Hx. rewrite forallb_forall in H. apply mem_iff, H, Hx. Qed.

Lemma rm_get_out : forall KS (m : rmap) k, keys_in KS m -> ~ In k KS -> rm_get m k = [].
Proof.
  intros KS m k Hk Hn. unfold rm_get. destruct (RMap.find k m) as [[fs ki]|] eqn:E; [| reflexivity].
  exfalso. apply Hn, Hk. apply RMapF.in_find_iff. rewrite E. discriminate.
Qed.

Lemma find_decl_in : forall D x d, find_decl D x = Some d -> In d D.
Proof.
  induction D as [|d' D IH]; intros x d H; cbn [find_decl] in H; [discriminate |].
  destruct (String.eqb (rname d') x); [injection H as <-; left; reflexivity | right; eapply IH; eauto].
Qed.

Lemma an_ukz_nil : forall keys h, existsb (fun k => String.eqb (fst k) h) keys = false -> an_ukz keys h = [].
Proof.
  intros keys h H. unfold an_ukz. induction keys as [|k keys IH]; [reflexivity |]. cbn [existsb filter] in *.
  apply orb_false_iff in H as [H1 H2]. rewrite H1. apply IH, H2.
Qed.

Section AnProof.
  Variable cp : cplan.
  Variable keys : list (rel * list nat).
  Variable lims : list (rel * nat * nat).
  Variable caps : list (rel * nat).
  Variable sg : nat -> nat.
  Hypothesis Hok : an_ok cp keys lims = true.
  Hypothesis Hcs : forall c, In c (an_cons cp keys lims caps) -> cok sg c.

  Let R := an_R cp.
  Let KS := an_KS cp.
  Let pl := an_pl cp.

  Lemma an_KS_iff : forall x, In (VStr x) KS <-> In x R.
  Proof.
    intros x. unfold KS, an_KS. fold R. split; [intros H; apply in_map_iff in H as [y [Ey Hy]]; injection Ey as ->; exact Hy | apply in_map].
  Qed.

  Lemma an_HKL : forall k, In k KS -> vsize k <= an_L cp.
  Proof. intros k H. unfold an_L. apply fold_max_in, in_map, H. Qed.

  Lemma an_sub : forall l, subR cp l = true -> forall x, In x l -> In (VStr x) KS.
  Proof. intros l H x Hx. apply an_KS_iff. exact (subR_in _ _ H x Hx). Qed.

  Lemma an_checks :
    forallb (fun p => sp_okb cp keys lims (fst p)) (cp_strata cp) = true /\ forallb (np_okb cp keys lims) (ip_next pl) = true /\
    subR cp (ip_nix pl) = true /\ subR cp (ip_outs pl) = true /\ subR cp (ip_hs pl) = true /\ subR cp (ip_nh pl) = true /\
    forallb (fun d => Nat.leb (length (rcols d)) (an_A cp)) (an_D cp) = true /\
    forallb (fun k => negb (mem (fst k) (ip_hs pl))) keys = true.
  Proof. unfold an_ok in Hok. repeat (apply andb_true_iff in Hok as [Hok ?]). repeat split; assumption. Qed.

  Lemma an_order : strat_okb (map fst (cp_strata cp)) = true /\ forall x, In x (ip_nh pl) -> ~ In x (ip_hs pl).
  Proof.
    unfold an_ok in Hok. repeat (apply andb_true_iff in Hok as [Hok ?]). split; [assumption |].
    intros x Hx Hh. match goal with H : forallb (fun x => negb (mem x (ip_hs _))) (ip_nh _) = true |- _ =>
      rewrite forallb_forall in H; specialize (H x Hx); apply negb_true_iff in H; apply mem_iff in Hh; unfold pl in Hh; congruence end.
  Qed.

  (** The columns of a relation no rule defines: its own. *)
  Lemma an_dm_base : forall x k, ~ In x (ip_hs pl) -> an_dm cp keys lims x k = an_ct cp x.
  Proof.
    intros x k Hx. unfold an_dm. rewrite tdom_out; [unfold tdom; reflexivity |].
    intros sp Hsp Hh. apply in_map_iff in Hsp as [[sp' prs] [Esp Hin]]. cbn [fst] in Esp. subst sp'.
    destruct an_checks as [Hsp _]. rewrite forallb_forall in Hsp. specialize (Hsp _ Hin). cbn [fst] in Hsp.
    unfold sp_okb in Hsp. repeat (apply andb_true_iff in Hsp as [Hsp ?]).
    match goal with H : forallb (fun h => mem h (ip_hs _)) (sp_heads sp) = true |- _ =>
      rewrite forallb_forall in H; apply Hx, mem_iff, H, Hh end.
  Qed.

  Lemma an_cs_base : forall x k, ~ In x (ip_hs pl) -> an_cs cp keys lims x k = an_cs0 cp lims x k.
  Proof.
    intros x k Hx. unfold an_cs, an_tab. rewrite tcol_out; [unfold tcol; reflexivity |].
    intros sp Hsp Hh. apply in_map_iff in Hsp as [[sp' prs] [Esp Hin]]. cbn [fst] in Esp. subst sp'.
    destruct an_checks as [Hsp _]. rewrite forallb_forall in Hsp. specialize (Hsp _ Hin). cbn [fst] in Hsp.
    unfold sp_okb in Hsp. repeat (apply andb_true_iff in Hsp as [Hsp ?]).
    match goal with H : forallb (fun h => mem h (ip_hs _)) (sp_heads sp) = true |- _ =>
      rewrite forallb_forall in H; apply Hx, mem_iff, H, Hh end.
  Qed.

  Lemma agg_key_head : forall r K, In K (agg_key cp r) -> In r (ip_hs pl).
  Proof.
    intros r K HK. unfold agg_key in HK.
    destruct (filter (fun r0 => String.eqb (head r0) r) (an_srules cp)) as [|r0 [|r2 l]] eqn:Ef; [cbn in HK; destruct HK | | cbn in HK; destruct HK].
    assert (Hr0 : In r0 (filter (fun r1 => String.eqb (head r1) r) (an_srules cp))) by (rewrite Ef; left; reflexivity).
    apply filter_In in Hr0 as [Hin Eh]. apply String.eqb_eq in Eh. subst r.
    unfold an_srules in Hin. apply in_flat_map in Hin as [[sp prs] [Hsp Hr]]. cbn [fst] in Hr.
    destruct an_checks as [Hs _]. rewrite forallb_forall in Hs. specialize (Hs _ Hsp). cbn [fst] in Hs.
    unfold sp_okb in Hs. apply andb_true_iff in Hs as [Hs Hrules]. repeat (apply andb_true_iff in Hs as [Hs ?]).
    rewrite forallb_forall in Hrules. specialize (Hrules r0 Hr). apply andb_true_iff in Hrules as [Hrules _].
    apply andb_true_iff in Hrules as [_ Hmh]. apply mem_iff in Hmh.
    match goal with H : forallb (fun h => mem h (ip_hs _)) (sp_heads sp) = true |- _ =>
      rewrite forallb_forall in H; apply mem_iff, H, Hmh end.
  Qed.

  Lemma an_cols : forall r ts, cols (an_D cp) r = Some ts -> In r R /\ length ts <= an_A cp.
  Proof.
    intros r ts H. unfold cols in H. destruct (find_decl (an_D cp) r) as [d|] eqn:E; [| discriminate]. injection H as <-.
    split; [exact (find_decl_name _ _ _ E) |]. pose proof (find_decl_in _ _ _ E) as Hd.
    destruct an_checks as [_ [_ [_ [_ [_ [_ [Hdc _]]]]]]]. rewrite forallb_forall in Hdc. apply Nat.leb_le, Hdc, Hd.
  Qed.

  Lemma an_db_ok : forall d, db_ok (an_D cp) d -> forall f, In f d -> In (fst f) R /\ length (snd f) <= an_A cp.
  Proof.
    intros d H f Hf. destruct (H f Hf) as [ts [Hc Hv]]. destruct (an_cols _ _ Hc) as [Hr Hl].
    rewrite (check_values_length _ _ Hv). auto.
  Qed.

  (** The symbols. *)
  Lemma an_ct_ge : forall x b, In x R -> (forall c, In c (ctc cp x b) -> cok sg c) -> beval sg b <= beval sg (an_ct cp x).
  Proof.
    intros x b Hx H. destruct (index_of_in x R Hx) as [i Hi]. unfold an_ct, ctb. fold R. rewrite Hi.
    unfold ctc in H. fold R in H. rewrite Hi in H. exact (H _ (or_introl eq_refl)).
  Qed.

  Lemma an_sz_ge : forall x b, In x R -> (forall c, In c (szc cp x b) -> cok sg c) -> beval sg b <= beval sg (an_sz cp x).
  Proof.
    intros x b Hx H. destruct (index_of_in x R Hx) as [i Hi]. unfold an_sz, szb. fold R. rewrite Hi.
    unfold szc in H. fold R in H. rewrite Hi in H. exact (H _ (or_introl eq_refl)).
  Qed.

  Lemma an_base_ok : forall x, In x R ->
    beval sg (an_rz0 cp lims x) <= beval sg (an_sz cp x) /\
    beval sg (if mem x (ip_nh pl) then match capb caps x with Some c => BC c | None => BV 2 end
              else if mem x (ip_hs pl) then BC 0 else ilb R x) <= beval sg (an_ct cp x).
  Proof.
    intros x Hx.
    assert (H : forall c, In c (szc cp x (an_rz0 cp lims x) ++ ctc cp x (if mem x (ip_nh pl) then match capb caps x with Some c => BC c | None => BV 2 end
                                  else if mem x (ip_hs pl) then BC 0 else ilb R x)) -> cok sg c).
    { intros c Hc. apply Hcs. unfold an_cons. apply in_or_app. left. unfold an_base. apply in_flat_map. exists x. split; [exact Hx | exact Hc]. }
    split.
    - apply (an_sz_ge x (an_rz0 cp lims x) Hx). intros c Hc. apply H, in_or_app. left. exact Hc.
    - apply an_ct_ge; [exact Hx |]. intros c Hc. apply H, in_or_app. right. exact Hc.
  Qed.

  Lemma an_sz_S : forall x, In x R -> ~ In x (ip_hs pl) -> beval sg (rowb cp lims x) <= beval sg (an_sz cp x).
  Proof.
    intros x Hx Hh. pose proof (proj1 (an_base_ok x Hx)) as H. unfold an_rz0 in H.
    destruct (mem x (ip_hs (an_pl cp))) eqn:E; [apply mem_iff in E; contradiction | exact H].
  Qed.

  (** A state relation's facts in a state within the quota and the caps. *)
  Lemma an_ct_nh : forall x (d : db), In x (ip_nh pl) -> length d <= sg 2 -> caps_ok caps d ->
    length (filter (fun f => String.eqb (fst f) x) d) <= beval sg (an_ct cp x).
  Proof.
    intros x d Hx Hd Hc. destruct an_checks as [_ [_ [_ [_ [_ [Hnh _]]]]]]. pose proof (subR_in _ _ Hnh x Hx) as HR.
    destruct (an_base_ok x HR) as [_ H]. assert (E : mem x (ip_nh pl) = true) by (apply mem_iff, Hx). rewrite E in H.
    unfold capb in H. destruct (find (fun c => String.eqb (fst c) x) caps) as [[y c]|] eqn:Ef; cbn [option_map beval] in H.
    - apply find_some in Ef as [Ein Ey]. apply String.eqb_eq in Ey. cbn [fst] in Ey. subst y.
      eapply Nat.le_trans; [exact (Hc x c Ein) | exact H].
    - cbn in H. eapply Nat.le_trans; [apply filter_length_le | eapply Nat.le_trans; [exact Hd | exact H]].
  Qed.

  Lemma an_ct_in : forall x, In x R -> ~ In x (ip_nh pl) -> ~ In x (ip_hs pl) -> beval sg (ilb R x) <= beval sg (an_ct cp x).
  Proof.
    intros x HR Hn Hh. destruct (an_base_ok x HR) as [_ H].
    destruct (mem x (ip_nh pl)) eqn:E1; [apply mem_iff in E1; contradiction |].
    destruct (mem x (ip_hs pl)) eqn:E2; [apply mem_iff in E2; contradiction |]. exact H.
  Qed.

  Lemma an_derived_ok : forall sp prs, In (sp, prs) (cp_strata cp) ->
    (forall h, In h (sp_heads sp) ->
       beval sg (hcnt cp keys lims sp h) <= beval sg (an_ct cp h) /\
       forall r, In r (sp_rules sp) -> head r = h -> beval sg (rzB (an_rb cp keys lims) r) <= beval sg (an_sz cp h)).
  Proof.
    intros sp prs Hin h Hh.
    destruct an_checks as [Hsp _]. rewrite forallb_forall in Hsp. specialize (Hsp _ Hin). cbn [fst] in Hsp.
    unfold sp_okb in Hsp. repeat (apply andb_true_iff in Hsp as [Hsp ?]).
    assert (Hd : forall c, In c (flat_map (fun h => ctc cp h (hcnt cp keys lims sp h)) (sp_heads sp) ++
                                 flat_map (fun r => szc cp (head r) (rzB (an_rb cp keys lims) r)) (sp_rules sp)) -> cok sg c).
    { intros c Hc. apply Hcs. unfold an_cons. apply in_or_app. right. apply in_or_app. left. unfold an_derived.
      apply in_flat_map. exists (sp, prs). split; [exact Hin | exact Hc]. }
    assert (HhR : In h R) by (apply (subR_in _ _ ltac:(match goal with H : subR _ (sp_heads sp) = true |- _ => exact H end) h Hh)).
    split.
    - apply an_ct_ge; [exact HhR |]. intros c Hc. apply Hd, in_or_app. left. apply in_flat_map. exists h. auto.
    - intros r Hr Eh. rewrite <- Eh. apply an_sz_ge; [rewrite Eh; exact HhR |].
      intros c Hc. apply Hd, in_or_app. right. apply in_flat_map. exists r. auto.
  Qed.

  Lemma an_lg_ok : forall k, k <= beval sg (an_TB cp keys lims) -> logk k <= beval sg (an_lg cp).
  Proof.
    intros k Hk. assert (H : cok sg (CLog (lgsym R) (an_TB cp keys lims))).
    { apply Hcs. unfold an_cons. apply in_or_app. right. apply in_or_app. right. apply in_or_app. right. left. reflexivity. }
    cbn [cok] in H. unfold an_lg, lgb. cbn [beval]. fold R. eapply Nat.le_trans; [apply logk_mono, Hk | exact H].
  Qed.
End AnProof.

Lemma index_of_some_in : forall x l i, index_of x l = Some i -> In x l.
Proof.
  intros x. induction l as [|y l IH]; intros i H; cbn [index_of] in H; [discriminate |].
  destruct (String.eqb x y) eqn:E; [apply String.eqb_eq in E; left; congruence |].
  destruct (index_of x l) as [j|] eqn:E'; [right; eapply IH; eauto | discriminate].
Qed.

Lemma gbounds_fresh : forall ct sz kz cols dm A L MCc n lg, (forall x, bfresh n (ct x) = true) -> (forall x, bfresh n (sz x) = true) ->
  (forall x k, sfresh n (cols x k) = true) ->
  forall rs gs, gbounds ct sz kz cols dm A L MCc n lg rs = Some gs -> bfresh n (gsz gs) = true.
Proof.
  intros ct sz kz cols dm A L MCc n lg Hc Hs Hcf. induction rs as [|r rs IH]; intros gs H; cbn [gbounds] in H; [injection H as <-; reflexivity |].
  destruct (rbound ct sz kz cols dm A L MCc n lg r) as [[[c' k] z]|] eqn:Hb; [| discriminate].
  destruct (gbounds ct sz kz cols dm A L MCc n lg rs) as [bs|] eqn:Hbs; [| discriminate]. injection H as <-.
  unfold gsz. cbn [map maxb bfresh]. rewrite (rbound_fresh ct sz kz cols dm A L MCc n Hc Hs Hcf lg r c' k z Hb). apply (IH bs eq_refl).
Qed.

Section AnProof2.
  Variable cp : cplan.
  Variable keys : list (rel * list nat).
  Variable lims : list (rel * nat * nat).
  Variable caps : list (rel * nat).
  Variable sg : nat -> nat.
  Hypothesis Hok : an_ok cp keys lims = true.
  Hypothesis Hcs : forall c, In c (an_cons cp keys lims caps) -> cok sg c.

  Local Notation R := (an_R cp).
  Local Notation KS := (an_KS cp).
  Local Notation pl := (an_pl cp).

  (** A fact with values within the limit. *)
  Lemma an_FS0 : forall f, length (snd f) <= an_A cp -> In (fst f) R -> (forall v, In v (snd f) -> vsize v <= sg 0) ->
    fsize f <= beval sg (an_FI cp).
  Proof.
    intros f HA HR HV.
    assert (Hvl : vlsize (snd f) <= 1 + an_A cp * (1 + sg 0)).
    { unfold vlsize.
      assert (list_sum (map (fun v => 1 + vsize v) (snd f)) <= length (snd f) * (1 + sg 0))
        by (apply list_sum_mul_le; intros v Hv; specialize (HV v Hv); lia).
      assert (length (snd f) * (1 + sg 0) <= an_A cp * (1 + sg 0)) by (apply Nat.mul_le_mono_r; exact HA). lia. }
    pose proof (fsize_le f (an_L cp) _ (name_le KS (an_L cp) (an_HKL cp) _ (proj2 (an_KS_iff cp _) HR)) Hvl) as H.
    unfold an_FI, FSb. cbn [beval]. unfold FS in H. lia.
  Qed.

  Lemma an_HFO : forall r, In r (ip_outs pl) -> FR (an_sz cp) (an_L cp) sg r <= beval sg (an_FO cp).
  Proof. intros r Hr. unfold an_FO. rewrite <- FRb_eq. apply maxb_in, in_map, Hr. Qed.

  Lemma an_HCTM : forall r, beval sg (an_ct cp r) <= beval sg (an_CTM cp).
  Proof.
    intros r. unfold an_CTM.  destruct (index_of r R) as [i|] eqn:E.
    - apply maxb_in, in_map, (index_of_some_in _ _ _ E).
    - unfold an_ct, ctb.  rewrite E. cbn [beval]. lia.
  Qed.

  Lemma an_TB_le : forall b, In b
    [an_NI; sumb (map (naB (an_nb cp keys lims)) (ip_next pl));
     sumb (map (nrB (an_nb cp keys lims)) (ip_next pl));
     sumb (map (an_ct cp) (ip_outs pl));
     sumb (map (rsols (an_ct cp) (an_sz cp) (an_kz cp keys) (an_cs cp keys lims) (an_A cp) (an_L cp) (an_MC cp) (an_n cp)) (an_srules cp));
     sumb (map (fun p => nfS (an_rb cp keys lims) (fst p)) (cp_strata cp));
     sumb (map (fun r => BAdd (isols (an_ct cp) (an_sz cp) (an_kz cp keys) (an_cs cp keys lims) (an_A cp) (an_L cp) (an_MC cp) (an_n cp) r)
                              (rsols (an_ct cp) (an_sz cp) (an_kz cp keys) (an_cs cp keys lims) (an_A cp) (an_L cp) (an_MC cp) (an_n cp) r)) (an_nrules cp));
     sumb (map (fun np => BAdd (gcntb cp keys lims (np_gens np)) (gcntb cp keys lims (cands np))) (ip_next pl))] ->
    beval sg b <= beval sg (an_TB cp keys lims).
  Proof. intros b Hb. unfold an_TB. apply in_sumb, Hb. Qed.

  Lemma an_lg_le : forall b, In b
    [an_NI; sumb (map (naB (an_nb cp keys lims)) (ip_next pl));
     sumb (map (nrB (an_nb cp keys lims)) (ip_next pl));
     sumb (map (an_ct cp) (ip_outs pl));
     sumb (map (rsols (an_ct cp) (an_sz cp) (an_kz cp keys) (an_cs cp keys lims) (an_A cp) (an_L cp) (an_MC cp) (an_n cp)) (an_srules cp));
     sumb (map (fun p => nfS (an_rb cp keys lims) (fst p)) (cp_strata cp));
     sumb (map (fun r => BAdd (isols (an_ct cp) (an_sz cp) (an_kz cp keys) (an_cs cp keys lims) (an_A cp) (an_L cp) (an_MC cp) (an_n cp) r)
                              (rsols (an_ct cp) (an_sz cp) (an_kz cp keys) (an_cs cp keys lims) (an_A cp) (an_L cp) (an_MC cp) (an_n cp) r)) (an_nrules cp));
     sumb (map (fun np => BAdd (gcntb cp keys lims (np_gens np)) (gcntb cp keys lims (cands np))) (ip_next pl))] ->
    forall k, k <= beval sg b -> logk k <= beval sg (an_lg cp).
  Proof. intros b Hb k Hk. apply (an_lg_ok cp keys lims caps sg Hcs). eapply Nat.le_trans; [exact Hk | apply an_TB_le, Hb]. Qed.

  Ltac tb_in := cbn [In]; tauto.

  Lemma an_strata : forall fuel,
    (forall sp prs, In (sp, prs) (cp_strata cp) -> prs = map compile_rule (sp_rules sp)) ->
    forall j sp prs sc, nth_error (cp_strata cp) j = Some (sp, prs) -> nth_error (map (beval sg) (an_scbs cp keys lims)) j = Some sc ->
      stratum_ok (an_ct cp) (an_sz cp) (an_kz cp keys) (an_cs cp keys lims) (an_dm cp keys lims) (an_A cp) (an_L cp) (an_MC cp) sg KS (S fuel) sp prs sc /\
      (forall x, In x (sp_reads sp) -> In (VStr x) KS) /\ (forall x, In x (sp_heads sp) -> In (VStr x) KS).
  Proof.
    intros fuel Hprs j sp prs sc Hj Hsc.
    pose proof (nth_error_In _ _ Hj) as Hin.
    assert (Hjl : j < length (cp_strata cp)) by (apply nth_error_Some; rewrite Hj; discriminate).
    unfold an_scbs in Hsc. rewrite map_map, nth_error_map, nth_error_seq0 in Hsc by exact Hjl. cbn [option_map] in Hsc.
    rewrite Hj in Hsc. cbn [fst] in Hsc. injection Hsc as <-.
    (* the stratum's log symbol *)
    assert (Hsl : logk (beval sg (an_sbody cp keys lims j)) <= beval sg (an_slb cp j)).
    { assert (H : cok sg (CLog (slgsym R j) (an_sbody cp keys lims j))).
      { apply Hcs. unfold an_cons. apply in_or_app. right. apply in_or_app. right. apply in_or_app. left.
        unfold an_slog. apply in_map_iff. exists j. split; [reflexivity | apply in_seq; lia]. }
      exact H. }
    unfold an_sbody in Hsl. rewrite Hj in Hsl. cbn [fst beval] in Hsl.
    assert (Hlog : forall b, beval sg b <= beval sg (nfS (an_rb cp keys lims) sp) + beval sg (sumb (map (rsols (an_ct cp) (an_sz cp) (an_kz cp keys) (an_cs cp keys lims) (an_A cp) (an_L cp) (an_MC cp) (an_n cp)) (sp_rules sp))) ->
                   logk (beval sg b) <= beval sg (an_slb cp j))
      by (intros b Hb; eapply Nat.le_trans; [apply logk_mono, Hb | exact Hsl]).
    assert (Ekz : forall r, rkB (an_rbl cp keys lims (an_slb cp j)) r = rkB (an_rb cp keys lims) r /\
                            rzB (an_rbl cp keys lims (an_slb cp j)) r = rzB (an_rb cp keys lims) r)
      by (intros r; apply an_rbl_kz).
    rewrite (Hprs sp prs Hin).
    destruct (an_checks cp keys lims Hok) as [Hsp _]. rewrite forallb_forall in Hsp. pose proof (Hsp _ Hin) as Hs. cbn [fst] in Hs.
    unfold sp_okb in Hs. apply andb_true_iff in Hs as [Hs Hrules]. repeat (apply andb_true_iff in Hs as [Hs ?]).
    rewrite forallb_forall in Hrules.
    split; [| split; [apply (an_sub cp); assumption | apply (an_sub cp); assumption]].
    assert (Hsr : forall r, In r (sp_rules sp) -> In r (an_srules cp)).
    { intros r Hr. unfold an_srules. apply in_flat_map. exists (sp, prs). auto. }
    apply (stratum_ok_of (an_ct cp) (an_sz cp) (an_kz cp keys) (an_cs cp keys lims) (an_dm cp keys lims) (an_A cp) (an_L cp) (an_MC cp) (an_n cp) sg KS (an_HKL cp) (szb_fresh (an_R cp) (length (cp_strata cp)))
             (an_cs_fresh cp keys lims) (an_rbl cp keys lims (an_slb cp j)) (an_slb cp j)).
    - apply negb_true_iff. assumption.
    - intros h K Hh HK. unfold an_kz in HK.
      rewrite an_ukz_nil in HK by (match goal with H : forallb (fun h => negb (existsb _ keys)) (sp_heads sp) = true |- _ =>
        rewrite forallb_forall in H; specialize (H h Hh); apply negb_true_iff in H; exact H end).
      cbn [app] in HK. apply in_app_or in HK as [HK | HK].
      2: { right. unfold auto_keys in HK. apply in_app_or in HK as [HK | HK].
           2: { right. apply dep_head_spec.
                match goal with H : forallb (fun h => forallb _ (dep_keys cp keys h)) (sp_heads sp) = true |- _ =>
                  rewrite forallb_forall in H; specialize (H h Hh); rewrite forallb_forall in H; exact (H K HK) end. }
           left. assert (Hh' : In h (ip_hs (an_pl cp))).
           { match goal with H : forallb (fun h => mem h (ip_hs _)) (sp_heads sp) = true |- _ =>
               rewrite forallb_forall in H; apply mem_iff, H, Hh end. }
           destruct (ar1_key_head cp h K HK Hh') as [-> Har]. split; [reflexivity |].
           intros r' Hr' Eh. exact (Har r' (Hsr r' Hr') Eh). }
      left. unfold agg_key in HK.
      destruct (filter (fun r => String.eqb (head r) h) (an_srules cp)) as [|r [|r2 l]] eqn:Ef; [cbn in HK; destruct HK | | cbn in HK; destruct HK].
      destruct (ragg r) as [e|] eqn:Ha; [| destruct HK]. destruct HK as [<- | []].
      exists r, e. split; [| split; [exact Ha | reflexivity]].
      intros r' Hr' Eh.
      assert (Hf : In r' (filter (fun r => String.eqb (head r) h) (an_srules cp))) by (apply filter_In; split; [apply Hsr, Hr' | apply String.eqb_eq, Eh]).
      rewrite Ef in Hf. destruct Hf as [<- | []]. reflexivity.
    - intros r Hr. specialize (Hrules r Hr). apply andb_true_iff in Hrules as [_ Hb]. unfold an_rbl.
      destruct (rbound _ _ _ _ _ _ _ _ _ (an_slb cp j) r) as [t|] eqn:E; [reflexivity | exfalso].
      unfold is_some in Hb. destruct (rbound _ _ _ _ _ _ _ _ _ (an_lg cp) r) as [[[c0 k0] z0]|] eqn:E0; [| discriminate].
      destruct (rbound_lg _ _ _ _ _ _ _ _ _ _ (an_slb cp j) r c0 k0 z0 E0) as [c' E']. congruence.
    - intros r Hr. apply Hlog.
      assert (beval sg (rsols (an_ct cp) (an_sz cp) (an_kz cp keys) (an_cs cp keys lims) (an_A cp) (an_L cp) (an_MC cp) (an_n cp) r) <=
              beval sg (sumb (map (rsols (an_ct cp) (an_sz cp) (an_kz cp keys) (an_cs cp keys lims) (an_A cp) (an_L cp) (an_MC cp) (an_n cp)) (sp_rules sp))))
        by (apply in_sumb_map, Hr). lia.
    - intros r Hr. specialize (Hrules r Hr). apply andb_true_iff in Hrules as [Hrules _]. apply andb_true_iff in Hrules as [Hro Hmh].
      unfold rule_okb in Hro. repeat (apply andb_true_iff in Hro as [Hro ?]).
      split; [apply (an_sub cp); assumption |]. split; [apply mem_iff; assumption |].
      split; [apply (an_KS_iff cp), mem_iff; assumption | apply Nat.leb_le; assumption].
    - apply (an_sub cp). assumption.
    - intros rc Hrc.
      match goal with H : forallb _ (sp_cix sp) = true |- _ =>
        rewrite forallb_forall in H; specialize (H rc Hrc); cbv beta in H; apply andb_true_iff in H as [Q1 Q2] end.
      split; [apply cols01_eq, Q2 | apply (an_KS_iff cp), mem_iff, Q1].
    - unfold nfS. rewrite (map_ext _ _ (fun r => proj1 (Ekz r))). apply Hlog. fold (nfS (an_rb cp keys lims) sp). lia.
    - intros h Hh. destruct (an_derived_ok cp keys lims caps sg Hok Hcs sp prs Hin h Hh) as [D1 D2]. split.
      + unfold hcnt in D1. destruct (nocol sp h || dep_head (an_kz cp keys) (sp_rules sp) h []) eqn:En.
        * right. split; [| exact D1]. apply orb_true_iff in En as [En | En]; [left | right; exact En].
          intros r Hr Eh. unfold nocol in En. rewrite forallb_forall in En. specialize (En r Hr).
          rewrite Eh, String.eqb_refl in En. cbn [negb orb] in En. apply andb_true_iff in En as [E1 E2].
          destruct (ragg r); [discriminate |]. split; [reflexivity |]. apply Nat.eqb_eq, length_zero_iff_nil in E2. exact E2.
        * left. rewrite (map_ext _ _ (fun r => proj1 (Ekz r))). exact D1.
      + intros r Hr Eh. rewrite (proj2 (Ekz r)). exact (D2 r Hr Eh).
    - (* a head's columns: the join of its rules' *)
      intros r Hr k v Hv Hk' Ha'. rewrite (proj2 (Ekz r)) in Hv. specialize (Hrules r Hr). apply andb_true_iff in Hrules as [Hrules _].
      apply andb_true_iff in Hrules as [_ Hmh]. apply mem_iff in Hmh.
      assert (Hh : mem (head r) (ip_hs (an_pl cp)) = true).
      { match goal with H : forallb (fun h => mem h (ip_hs _)) (sp_heads sp) = true |- _ =>
          rewrite forallb_forall in H; exact (H _ Hmh) end. }
      assert (Hz' : vsize v <= beval sg (an_sz cp (head r)))
        by (eapply Nat.le_trans; [exact Hv | exact (proj2 (an_derived_ok cp keys lims caps sg Hok Hcs sp prs Hin (head r) Hmh) r Hr eq_refl)]).
      destruct (in_split sp (map fst (cp_strata cp)) (in_map fst _ _ Hin)) as [pre [post Hsplit]].
      pose proof (proj1 (an_order cp keys lims Hok)) as Ho. rewrite Hsplit in Ho.
      destruct (strat_okb_app pre sp post Ho) as [Sh Sb].
      assert (Ecs : forall x i, an_cs cp keys lims x i = tcol cp lims (tab_upto cp keys lims (tab_upto cp keys lims [] pre) (sp :: post)) x i)
        by (intros x i; unfold an_cs, an_tab; rewrite Hsplit, tab_upto_app; reflexivity).
      rewrite Ecs, (tcol_head cp keys lims _ sp post (head r) k Hmh (Sh _ Hmh)).
      destruct (Nat.ltb k (an_A cp)).
      + unfold hcol. apply (fits_joinl sg v _ _ (rcolz cp keys (tcol cp lims (tab_upto cp keys lims [] pre)) r k)).
        * apply in_map_iff. exists r. split; [reflexivity | apply filter_In; split; [exact Hr | apply String.eqb_refl]].
        * assert (Ex : forall x i, In x (body_rels (body r)) -> tcol cp lims (tab_upto cp keys lims [] pre) x i = an_cs cp keys lims x i).
          { intros x i Hx. rewrite Ecs. symmetry. apply tcol_out. intros sp' H'. exact (Sb r x Hr Hx sp' H'). }
          unfold rcolz. destruct (Nat.ltb k (length (head_args r))) eqn:Ek.
          -- apply Nat.ltb_lt in Ek. specialize (Hk' Ek). rewrite (rcol_ext _ _ (an_n cp) r k Ex). exact Hk'.
          -- destruct (Nat.eqb k (length (head_args r)) && is_some (ragg r)) eqn:Ea; [| exact Hz'].
             apply andb_true_iff in Ea as [Ea _]. apply Nat.eqb_eq in Ea. specialize (Ha' Ea).
             rewrite (racol_ext _ _ _ _ _ _ _ _ _ r Ex). exact Ha'.
      + unfold an_cs0, int_col, unit_col, col_lim. rewrite Hh. cbn [negb andb]. cbn [fits]. exact Hz'.
    - (* a head's domains: the sum of its rules' *)
      intros h k Hh Hk.
      destruct (in_split sp (map fst (cp_strata cp)) (in_map fst _ _ Hin)) as [pre [post Hsplit]].
      pose proof (proj1 (an_order cp keys lims Hok)) as Ho. rewrite Hsplit in Ho.
      destruct (strat_okb_app pre sp post Ho) as [Sh Sb].
      set (t := dtab_upto cp keys lims [] pre).
      assert (Edm : forall x i, an_dm cp keys lims x i = tdom cp (dtab_upto cp keys lims t (sp :: post)) x i)
        by (intros x i; unfold an_dm, t; rewrite Hsplit, dtab_upto_app; reflexivity).
      rewrite (Edm h k), (tdom_head cp keys lims t sp post h k Hh (Sh _ Hh)).
      assert (Ek : Nat.ltb k (an_A cp) = true) by (apply Nat.ltb_lt, Hk). rewrite Ek. unfold hdom.
      assert (Hag : forall r, In r (filter (fun r => String.eqb (head r) h) (sp_rules sp)) ->
                (match csrc r k with Some (x, j0) => an_dm cp keys lims x j0 | None => rkB (an_rbl cp keys lims (an_slb cp j)) r end) =
                rdomb cp keys lims (tdom cp t) r k).
      { intros r Hr. apply filter_In in Hr as [Hr _].
        assert (Ex : forall x i, In x (body_rels (body r)) -> tdom cp t x i = an_dm cp keys lims x i).
        { intros x i Hx. rewrite Edm. symmetry. apply tdom_out. intros sp' H'. exact (Sb r x Hr Hx sp' H'). }
        unfold rdomb. destruct (csrc r k) as [[x j0]|] eqn:Ec.
        - symmetry. apply Ex, (csrc_in r k x j0 Ec).
        - rewrite (proj1 (Ekz r)). unfold rkB, an_rb, an_rbl.
          rewrite (rbound_dm_ext _ _ _ _ (an_dm cp keys lims) (tdom cp t)); [reflexivity |].
          intros x i Hx. symmetry. apply Ex, Hx. }
      rewrite (map_ext_in _ (fun r => rdomb cp keys lims (tdom cp t) r k) _ Hag). apply le_n.
  Qed.

  Lemma an_rules_ok : forall np rs, In np (ip_next pl) -> incl rs (np_gens np ++ cands np) ->
    forallb (rule_okb cp (Some (np_rel np))) (np_gens np ++ cands np) = true ->
    rules_ok (an_ct cp) (an_sz cp) (an_kz cp keys) (an_cs cp keys lims) (an_A cp) (an_L cp) (an_MC cp) (an_n cp) (an_lg cp) sg KS (np_rel np) rs.
  Proof.
    intros np rs Hnp Hrs Hb r Hr. rewrite forallb_forall in Hb. pose proof (Hb r (Hrs r Hr)) as Hro.
    unfold rule_okb in Hro. repeat (apply andb_true_iff in Hro as [Hro ?]).
    assert (Hn : In r (an_nrules cp)) by (unfold an_nrules; apply in_flat_map; exists np; split; [exact Hnp | apply Hrs, Hr]).
    pose proof (in_sumb_map sg (fun r => BAdd (isols (an_ct cp) (an_sz cp) (an_kz cp keys) (an_cs cp keys lims) (an_A cp) (an_L cp) (an_MC cp) (an_n cp) r)
                              (rsols (an_ct cp) (an_sz cp) (an_kz cp keys) (an_cs cp keys lims) (an_A cp) (an_L cp) (an_MC cp) (an_n cp) r)) _ r Hn) as Hle.
    cbn [beval] in Hle.
    split; [apply (an_sub cp); assumption |].
    split; [eapply an_lg_le; [| apply Nat.le_trans with (2 := Hle); apply Nat.le_add_r]; tb_in |].
    split; [eapply an_lg_le; [| apply Nat.le_trans with (2 := Hle); apply Nat.le_add_l]; tb_in |].
    split; [apply String.eqb_eq; assumption | apply Nat.leb_le; assumption].
  Qed.

  Lemma an_next : forall np, In np (ip_next pl) ->
    dbound (an_ct cp) (an_sz cp) (an_kz cp keys) (an_cs cp keys lims) (an_dm cp keys lims) (an_A cp) (an_L cp) (an_MC cp) (an_n cp) (an_lg cp) np = Some (an_nb cp keys lims np) /\
    np_ok (an_ct cp) (an_sz cp) (an_kz cp keys) (an_cs cp keys lims) (an_dm cp keys lims) (an_A cp) (an_L cp) (an_MC cp) (an_n cp) (an_lg cp) sg KS np /\
    nb_f sg (an_nb cp keys lims) np <= beval sg (an_FD cp keys lims) /\ (forall y, In y (np_reads np) -> In (VStr y) KS).
  Proof.
    intros np Hnp. destruct (an_checks cp keys lims Hok) as [_ [Hn _]]. rewrite forallb_forall in Hn. pose proof (Hn np Hnp) as Hb.
    unfold np_okb in Hb. repeat (apply andb_true_iff in Hb as [Hb ?]).
    assert (Hgc : forall rs gs, gbounds (an_ct cp) (an_sz cp) (an_kz cp keys) (an_cs cp keys lims) (an_dm cp keys lims) (an_A cp) (an_L cp) (an_MC cp) (an_n cp) (an_lg cp) rs = Some gs ->
                  (rs = np_gens np \/ rs = cands np) -> logk (beval sg (gcnt gs)) <= beval sg (an_lg cp)).
    { intros rs gs Hg Hrs.
      pose proof (in_sumb_map sg (fun np => BAdd (gcntb cp keys lims (np_gens np)) (gcntb cp keys lims (cands np))) _ np Hnp) as Hle. cbn [beval] in Hle.
      eapply (an_lg_le (sumb (map (fun np => BAdd (gcntb cp keys lims (np_gens np)) (gcntb cp keys lims (cands np))) (ip_next pl)))); [tb_in |].
      eapply Nat.le_trans; [| exact Hle].
      destruct Hrs as [-> | ->]; unfold gcntb; rewrite Hg; lia. }
    split; [unfold an_nb; destruct (dbound _ _ _ _ _ _ _ _ _ _ np); [reflexivity | discriminate] |].
    split.
    - split; [apply (an_KS_iff cp), mem_iff; assumption |].
      split; [apply (an_rules_ok np); [exact Hnp | intros r Hr; apply in_or_app; left; exact Hr | assumption] |].
      split; [intros gs Hg; apply (Hgc _ gs Hg); left; reflexivity |].
      split.
      + intros cs Hm. assert (Ec : cands np = cs) by (unfold cands; rewrite Hm; reflexivity).
        split; [apply (an_rules_ok np); [exact Hnp | intros r Hr; apply in_or_app; right; rewrite Ec; exact Hr | assumption] |].
        intros gc Hg. split; [apply (Hgc _ gc Hg); right; symmetry; exact Ec |].
        apply (gbounds_fresh _ _ _ _ _ _ _ _ _ _ (ctb_fresh (an_R cp) (length (cp_strata cp))) (szb_fresh (an_R cp) (length (cp_strata cp))) (an_cs_fresh cp keys lims) cs gc Hg).
      + intros k y Hk Hy. rewrite forallb_forall in H. apply (an_sub cp (body_rels (snd k))); [apply H, Hk | exact Hy].
    - split; [| apply (an_sub cp); assumption].
      rewrite <- nfB_eq. unfold an_FD. cbn [beval].
      pose proof (maxb_in sg (map (nfB (an_nb cp keys lims)) (ip_next pl)) _ (in_map _ _ _ Hnp)). lia.
  Qed.

  Lemma an_TB_facts :
    sg 1 <= beval sg (an_TB cp keys lims) /\
    list_sum (map (nb_a sg (an_nb cp keys lims)) (ip_next pl)) <= beval sg (an_TB cp keys lims) /\
    list_sum (map (nb_r sg (an_nb cp keys lims)) (ip_next pl)) <= beval sg (an_TB cp keys lims) /\
    list_sum (map (fun r => beval sg (an_ct cp r)) (ip_outs pl)) <= beval sg (an_TB cp keys lims).
  Proof.
    split; [apply (an_TB_le an_NI); tb_in |].
    split; [rewrite <- na_sum; apply (an_TB_le (sumb (map (naB (an_nb cp keys lims)) (ip_next pl)))); tb_in |].
    split; [rewrite <- nr_sum; apply (an_TB_le (sumb (map (nrB (an_nb cp keys lims)) (ip_next pl)))); tb_in |].
    rewrite <- (sumb_map_eq sg (an_ct cp) (fun r => beval sg (an_ct cp r))) by reflexivity.
    apply (an_TB_le (sumb (map (an_ct cp) (ip_outs pl)))). tb_in.
  Qed.
End AnProof2.

(** ** Every tick within the bound *)

Definition an_mbd (cp : cplan) (sg : nat -> nat) (m : rmap) : Prop :=
  mbd (an_ct cp) (an_sz cp) (an_A cp) (an_L cp) (an_MC cp) sg (an_KS cp) m.

(** No two facts of [d] of a relation agree on one of its keys. *)
Definition skeys (kz : rel -> list (list nat)) (d : db) : Prop :=
  forall r K f g, In K (kz r) -> In f d -> In g d -> fst f = r -> fst g = r -> kproj K (snd f) = kproj K (snd g) -> f = g.

Lemma skeys_check : forall kz d, (forall r K, In K (kz r) -> key_check d r K = true) -> skeys kz d.
Proof.
  intros kz d H r K [fr fvs] [gr gvs] HK Hf Hg Ef Eg Hp. cbn [fst snd] in *. subst fr gr.
  pose proof (proj1 (key_check_correct d r K) (H r K HK)) as Hh. unfold key_holds, in_db in Hh.
  rewrite (Hh fvs gvs Hf Hg Hp). reflexivity.
Qed.

Lemma check_skeys : forall kz d r K, In K (kz r) -> skeys kz d -> key_check d r K = true.
Proof.
  intros kz d r K HK H. apply key_check_correct. unfold key_holds, in_db. intros vs1 vs2 H1 H2 Hp.
  pose proof (H r K (r, vs1) (r, vs2) HK H1 H2 eq_refl eq_refl Hp) as E. injection E. auto.
Qed.

Lemma an_ukz_in : forall keys r K, In K (an_ukz keys r) -> In (r, K) keys.
Proof.
  intros keys r K H. unfold an_ukz in H. apply in_map_iff in H as [[kr kks] [Ek Hk]]. apply filter_In in Hk as [Hk Er].
  cbn [fst snd] in *. apply String.eqb_eq in Er. subst. exact Hk.
Qed.

(** What a server keeps true of its carried state between ticks: the
    state within the limits, and what an incremental tick carries within the
    bounds. *)
(** What a tick on names carries ([IncrState.COld]): its [pstate], and the
    previous final map. *)
Definition ist_ps (i : ist) : option pstate := match ist_c i with COld ps _ => Some ps | _ => None end.
Definition ist_po (i : ist) : option rmap := match ist_c i with COld _ Po => Po | _ => None end.

Lemma ist_start_po : forall i ps Po, ist_start i = Some (ps, Po) -> ist_po i = Po /\ (ist_ps i = Some ps \/ Po = None).
Proof.
  intros i ps Po H. unfold ist_start in H. unfold ist_po, ist_ps. destruct (ist_c i) as [| ps0 Po0 | T M chd P0 K | ix].
  - destruct (ist_wf i && sorted_b (ist_db i) && db_okb (decls (ist_prog i)) (ist_db i)); [| discriminate].
    injection H as <- <-. split; [reflexivity | right; reflexivity].
  - injection H as <- <-. split; [reflexivity | left; reflexivity].
  - discriminate.
  - destruct (ist_wf i && sorted_b (ist_db i) && db_okb (decls (ist_prog i)) (ist_db i)); [| discriminate].
    injection H as <- <-. split; [reflexivity | right; reflexivity].
Qed.

Definition IB (cp : cplan) (keys : list (rel * list nat)) (lims : list (rel * nat * nat)) (caps : list (rel * nat)) (sg : nat -> nat) (i : ist) : Prop :=
  ist_ok i /\ ist_cplan i = cp /\ (exists f, ist_fuel i = S f) /\
  length (ist_db i) <= sg 2 /\ db_ok (an_D cp) (ist_db i) /\
  (forall f, In f (ist_db i) -> In (fst f) (ip_nh (an_pl cp)) /\ forall v, In v (snd f) -> vsize v <= sg 0) /\
  skeys (an_ukz keys) (ist_db i) /\ ints_ok cp lims sg (ist_db i) /\
  (forall ps, ist_ps i = Some ps -> an_mbd cp sg (ps_map ps) /\ msorted (ps_map ps) /\ cfits (an_cs cp keys lims) sg (ps_map ps) /\
     kfun (an_kz cp keys) (ps_map ps) /\
     (forall chp, ps_dirty ps = Some chp -> length chp <= beval sg (an_DL cp) /\ forall x, In x chp -> In (VStr x) (an_KS cp)) /\
     dfits (an_dm cp keys lims) sg (ps_map ps)) /\
  (forall P, ist_po i = Some P -> an_mbd cp sg P /\ msorted P) /\ caps_ok caps (ist_db i).

(** The limits on a tick's inputs, and on what it commits. *)
Definition inputs_ok (cp : cplan) (keys : list (rel * list nat)) (lims : list (rel * nat * nat)) (sg : nat -> nat) (inputs : db) : Prop :=
  length inputs <= sg 1 /\
  (forall r, In r (an_R cp) -> length (filter (fun f => String.eqb (fst f) r) inputs) <= beval sg (ilb (an_R cp) r)) /\
  skeys (an_ukz keys) inputs /\ ints_ok cp lims sg inputs /\
  forall f, In f inputs -> In (fst f) (an_R cp) /\ length (snd f) <= an_A cp /\ forall v, In v (snd f) -> vsize v <= sg 0.

Definition commit_ok (cp : cplan) (keys : list (rel * list nat)) (lims : list (rel * nat * nat)) (caps : list (rel * nat)) (sg : nat -> nat) (s' adds : db) : Prop :=
  (forall r K, In K (an_ukz keys r) -> key_inc adds s' r K = true) /\
  (adds = [] \/ (length s' <= sg 2 /\ caps_ok caps s' /\ (forall f, In f adds -> forall v, In v (snd f) -> vsize v <= sg 0) /\ ints_ok cp lims sg adds)).

(** Domains from counts, but for the relations [hs]. *)
Lemma dfits_split : forall (ct : rel -> bexp) (D : rel -> nat -> bexp) sg (hs : list rel) m,
  (forall r k, ~ In r hs -> D r k = ct r) ->
  (forall r, ~ In r hs -> length (rm_get m (VStr r)) <= beval sg (ct r)) ->
  (forall r k, In r hs -> exists Lv : list value, length Lv <= beval sg (D r k) /\
     forall f v, In f (rm_get m (VStr r)) -> nth_error (snd f) k = Some v -> In v Lv) ->
  dfits D sg m.
Proof.
  intros ct D sg hs m HD Hc Hh r k. destruct (in_dec string_dec r hs) as [H | H]; [exact (Hh r k H) |].
  destruct (dfits_count m r k) as [Lv [L1 L2]]. exists Lv. split; [rewrite (HD r k H); specialize (Hc r H); lia | exact L2].
Qed.

Lemma pst_ok_entry : forall fuel p ps s r f, pst_ok fuel p ps s -> ~ In r (flat_map heads (strata p)) ->
  In f (rm_get (ps_map ps) (VStr r)) -> In f s /\ fst f = r.
Proof.
  intros fuel p ps s r f [_ [_ H]] Hr Hf. destruct (ps_dirty ps) as [ch|].
  - destruct H as [_ [A _]]. apply (A r f Hr), Hf.
  - apply (H r f I), Hf.
Qed.

Lemma filter_nil : forall {X : Type} (q : X -> bool) l, (forall x, In x l -> q x = false) -> filter q l = [].
Proof. intros X q l H. induction l as [|x l IH]; [reflexivity |]. cbn [filter]. rewrite H by (left; reflexivity). apply IH. intros y Hy. apply H. right. exact Hy. Qed.

Lemma length_none : forall {X : Type} (l : list X), (forall x, ~ In x l) -> length l = 0.
Proof. intros X [|x l] H; [reflexivity |]. exfalso. apply (H x). left. reflexivity. Qed.

Lemma map_np_rel : forall rs nh, map np_rel (map (nplan_of rs) nh) = nh.
Proof. intros rs nh. rewrite map_map. induction nh as [|x nh IH]; [reflexivity |]. cbn [map]. rewrite IH. reflexivity. Qed.

Section Final.
  Variable cp : cplan.
  Variable keys : list (rel * list nat).
  Variable lims : list (rel * nat * nat).
  Variable caps : list (rel * nat).
  Variable sg : nat -> nat.
  Hypothesis Hok : an_ok cp keys lims = true.
  Hypothesis Hcs : forall c, In c (an_cons cp keys lims caps) -> cok sg c.

  Local Notation R := (an_R cp).
  Local Notation KS := (an_KS cp).
  Local Notation pl := (an_pl cp).

  (** A fact of an input or of the state fits the columns' shapes. *)
  Lemma an_cs_fits : forall f, In (fst f) R -> ~ In (fst f) (ip_hs pl) -> (forall v, In v (snd f) -> vsize v <= sg 0) ->
    ints_vals cp lims (Z.of_nat (sg (izsym R))) (fst f) 0 (snd f) = true ->
    (exists ts, cols (an_D cp) (fst f) = Some ts /\ check_values (snd f) ts = true) ->
    forall k v, nth_error (snd f) k = Some v -> fits sg v (an_cs cp keys lims (fst f) k).
  Proof.
    intros f HR Hb HV HI HT k v Hk. rewrite (an_cs_base cp keys lims Hok (fst f) k Hb). unfold an_cs0. destruct (int_col cp (fst f) k) eqn:Ei.
    - destruct (ints_vals_ok cp lims _ (fst f) (snd f) 0 k v HI Hk Ei) as [z [-> Hz]]. cbn [fits]. unfold an_iz. cbn [beval]. exact Hz.
    - destruct (unit_col cp (fst f) k) eqn:Eu.
      { unfold unit_col in Eu. apply andb_true_iff in Eu as [_ Eu]. destruct HT as [ts [Hts Hcv]]. rewrite Hts in Eu.
        destruct (nth_error ts k) as [t|] eqn:Et; [| discriminate]. pose proof (cv_nth _ _ _ _ _ Hcv Hk Et) as Hc.
        cbn [fits beval]. destruct t; try discriminate; destruct v; cbn in Hc; try discriminate; cbn; lia. }
      destruct (col_lim cp lims (fst f) k) as [b|] eqn:El.
      + cbn [fits beval]. exact (ints_vals_lim cp lims _ (fst f) (snd f) 0 k v b HI Hk El).
      + destruct (mem (fst f) (ip_hs (an_pl cp))) eqn:Em; [apply mem_iff in Em; contradiction |].
        cbn [fits beval]. apply HV, (nth_error_In _ _ Hk).
  Qed.

  (** A base fact's row: within its columns' shapes. *)
  Lemma an_row_le : forall f, In (fst f) R -> ~ In (fst f) (ip_hs pl) -> (forall v, In v (snd f) -> vsize v <= sg 0) ->
    ints_vals cp lims (Z.of_nat (sg (izsym R))) (fst f) 0 (snd f) = true ->
    (exists ts, cols (an_D cp) (fst f) = Some ts /\ check_values (snd f) ts = true) ->
    vlsize (snd f) <= beval sg (rowb cp lims (fst f)).
  Proof.
    intros f HR Hb HV HI HT. pose proof HT as [ts [Hts Hcv]].
    assert (Hfit : forall k v, nth_error (snd f) k = Some v -> vsize v <= beval sg (flat (an_cs0 cp lims (fst f) k))).
    { intros k v Hk. rewrite <- (an_cs_base cp keys lims Hok (fst f) k Hb). apply fits_flat, (an_cs_fits f HR Hb HV HI HT k v Hk). }
    pose proof (vlsize_seq (snd f) (fun k => beval sg (flat (an_cs0 cp lims (fst f) k))) Hfit) as H.
    unfold rowb, arity. rewrite Hts, <- (check_values_len _ _ Hcv). cbn [beval].
    rewrite (sumb_map_eq sg _ (fun k => 1 + beval sg (flat (an_cs0 cp lims (fst f) k)))) by reflexivity. exact H.
  Qed.

  Lemma an_row_sz : forall f, In (fst f) R -> ~ In (fst f) (ip_hs pl) -> (forall v, In v (snd f) -> vsize v <= sg 0) ->
    ints_vals cp lims (Z.of_nat (sg (izsym R))) (fst f) 0 (snd f) = true ->
    (exists ts, cols (an_D cp) (fst f) = Some ts /\ check_values (snd f) ts = true) ->
    vlsize (snd f) <= beval sg (an_sz cp (fst f)).
  Proof. intros f HR Hb HV HI HT. eapply Nat.le_trans; [exact (an_row_le f HR Hb HV HI HT) | exact (an_sz_S cp keys lims caps sg Hcs _ HR Hb)]. Qed.

  (** A state's fact: within [an_FD]. *)
  Lemma an_FSd : forall f, In (fst f) R -> In (fst f) (ip_nh pl) -> ~ In (fst f) (ip_hs pl) -> (forall v, In v (snd f) -> vsize v <= sg 0) ->
    ints_vals cp lims (Z.of_nat (sg (izsym R))) (fst f) 0 (snd f) = true ->
    (exists ts, cols (an_D cp) (fst f) = Some ts /\ check_values (snd f) ts = true) ->
    fsize f <= beval sg (an_FD cp keys lims).
  Proof.
    intros f HR Hn Hb HV HI HT. pose proof (an_row_le f HR Hb HV HI HT) as H.
    assert (Hz : beval sg (rowb cp lims (fst f)) <= beval sg (an_RZ cp lims)).
    { unfold an_RZ. eapply Nat.le_trans; [| apply maxb_in, in_map, Hn]. unfold an_rz0.
      destruct (mem (fst f) (ip_hs (an_pl cp))) eqn:E; [apply mem_iff in E; contradiction | apply le_n]. }
    pose proof (fsize_le f (an_L cp) _ (name_le KS (an_L cp) (an_HKL cp) _ (proj2 (an_KS_iff cp _) HR)) H) as Hf.
    unfold an_FD, FSb. cbn [beval]. unfold FS in Hf. lia.
  Qed.

  (** The carried map a tick starts from is within the bounds. *)
  Lemma an_start : forall i ps Po, IB cp keys lims caps sg i -> ist_start i = Some (ps, Po) ->
    an_mbd cp sg (ps_map ps) /\ msorted (ps_map ps) /\ cfits (an_cs cp keys lims) sg (ps_map ps) /\ kfun (an_kz cp keys) (ps_map ps) /\
    (forall chp, ps_dirty ps = Some chp -> length chp <= beval sg (an_DL cp) /\ forall x, In x chp -> In (VStr x) KS) /\
    dfits (an_dm cp keys lims) sg (ps_map ps).
  Proof.
    intros i ps Po [Hiok [Hcp [_ [HNS [_ [Hst [Hsk [Hint [Hps [_ Hcap]]]]]]]]]] Hs.
    pose proof Hiok as [Hcpo _].
    set (p := ist_prog i) in *.
    assert (Ecp : cp = cplan_of p) by (rewrite <- Hcp; exact Hcpo).
    assert (Epl : pl = iplan_of p) by (rewrite Ecp; reflexivity).
    assert (ED : an_D cp = decls p) by (unfold an_D; rewrite Epl; reflexivity).
    destruct (ist_start_ok i ps Po Hiok Hs) as [_ [Hdbs [Hpst _]]]. fold p in Hdbs, Hpst.
    pose proof Hpst as [Hsorted _].
    assert (Hdbs' : forall f, In f (ist_db i) -> In (fst f) R /\ length (snd f) <= an_A cp)
      by (apply (an_db_ok cp keys lims Hok); rewrite ED; exact Hdbs).
    unfold ist_ps in Hps. destruct (ist_c i) as [| ps0 Po0 | T M chd P0 K | ix] eqn:Eps.
      2: { unfold ist_start in Hs. rewrite Eps in Hs. injection Hs as <- <-. apply Hps. reflexivity. }
      2: { unfold ist_start in Hs. rewrite Eps in Hs. discriminate. }
      - unfold ist_start in Hs. rewrite Eps in Hs.
        destruct (ist_wf i && sorted_b (ist_db i) && db_okb (decls (ist_prog i)) (ist_db i)); [| discriminate]. injection Hs as <- <-.
        cbn [ps_map ps_dirty].
        match goal with |- ?M /\ _ => assert (Hmb : M) end.
        { apply (mbd_build (an_ct cp) (an_sz cp) (an_A cp) (an_L cp) (an_MC cp) sg KS (an_HKL cp) (le_n _) (ist_db i) Hsorted).
          * intros f Hf. destruct (Hdbs' f Hf) as [HR HA]. split; [apply (an_KS_iff cp), HR |]. split; [exact HA |].
            apply an_row_sz; [exact HR | exact (proj2 (an_order cp keys lims Hok) _ (proj1 (Hst f Hf))) |
                              exact (proj2 (Hst f Hf)) | apply Hint, Hf | rewrite ED; exact (Hdbs f Hf)].
          * intros r. destruct (in_dec string_dec r (ip_nh pl)) as [Hr | Hr].
            -- exact (an_ct_nh cp keys lims caps sg Hok Hcs r _ Hr HNS Hcap).
            -- rewrite filter_nil; [cbn; lia |]. intros f Hf. destruct (String.eqb (fst f) r) eqn:E; [| reflexivity].
               apply String.eqb_eq in E. exfalso. apply Hr. rewrite <- E. apply (Hst f Hf). }
        split; [exact Hmb | split; [| split; [| split; [| split; [intros chp Hc; discriminate |]]]]].
        + apply (mbd_build (an_ct cp) (an_sz cp) (an_A cp) (an_L cp) (an_MC cp) sg KS (an_HKL cp) (le_n _) (ist_db i) Hsorted).
          * intros f Hf. destruct (Hdbs' f Hf) as [HR HA]. split; [apply (an_KS_iff cp), HR |]. split; [exact HA |].
            apply an_row_sz; [exact HR | exact (proj2 (an_order cp keys lims Hok) _ (proj1 (Hst f Hf))) |
                              exact (proj2 (Hst f Hf)) | apply Hint, Hf | rewrite ED; exact (Hdbs f Hf)].
          * intros r. destruct (in_dec string_dec r (ip_nh pl)) as [Hr | Hr].
            -- exact (an_ct_nh cp keys lims caps sg Hok Hcs r _ Hr HNS Hcap).
            -- rewrite filter_nil; [cbn; lia |]. intros f Hf. destruct (String.eqb (fst f) r) eqn:E; [| reflexivity].
               apply String.eqb_eq in E. exfalso. apply Hr. rewrite <- E. apply (Hst f Hf).
        + intros r f Hf k v Hk. apply (proj2 (build_rmap_entry (ist_db i) r Hsorted) f) in Hf as [Hf Ef]. subst r.
          apply an_cs_fits; [exact (proj1 (Hdbs' f Hf)) | exact (proj2 (an_order cp keys lims Hok) _ (proj1 (Hst f Hf))) |
                             exact (proj2 (Hst f Hf)) | apply Hint, Hf | rewrite ED; exact (Hdbs f Hf) | exact Hk].
        + intros r K f g HK Hf Hg Hp. apply (proj2 (build_rmap_entry (ist_db i) r Hsorted) f) in Hf as [Hf Ef].
          apply (proj2 (build_rmap_entry (ist_db i) r Hsorted) g) in Hg as [Hg Eg].
          unfold an_kz in HK. apply in_app_or in HK as [HK | HK]; [exact (Hsk r K f g HK Hf Hg Ef Eg Hp) |].
          apply in_app_or in HK as [HK | HK].
          { exfalso. apply (proj2 (an_order cp keys lims Hok) r); [rewrite <- Ef; apply (Hst f Hf) | exact (agg_key_head cp keys lims Hok r K HK)]. }
          assert (Hnh : ~ In r (ip_hs pl)) by (rewrite <- Ef; exact (proj2 (an_order cp keys lims Hok) _ (proj1 (Hst f Hf)))).
          destruct (auto_keys_base cp keys r K HK Hnh) as [-> [t Ht]].
          assert (Hd : db_ok (an_D cp) (ist_db i)) by (rewrite ED; exact Hdbs).
          apply one_col_eq; [congruence | rewrite (db_arity _ _ f [t] Hd Hf ltac:(rewrite Ef; exact Ht)); reflexivity |
                             rewrite (db_arity _ _ g [t] Hd Hg ltac:(rewrite Eg; exact Ht)); reflexivity | exact Hp].
        + (* domains: no head has facts yet *)
          apply (dfits_split (an_ct cp) _ sg (ip_hs pl)).
          * intros r k Hr. apply (an_dm_base cp keys lims Hok), Hr.
          * intros r _. pose proof Hmb as [_ [_ [_ Hrel]]]. apply (Hrel r).
          * intros r k Hr. exists []. split; [cbn; lia |]. intros f v Hf _.
            apply (proj2 (build_rmap_entry (ist_db i) r Hsorted) f) in Hf as [Hf Ef]. exfalso.
            apply (proj2 (an_order cp keys lims Hok) _ (proj1 (Hst f Hf))). rewrite Ef. exact Hr.
      - unfold ist_start in Hs. rewrite Eps in Hs.
        destruct (ist_wf i && sorted_b (ist_db i) && db_okb (decls (ist_prog i)) (ist_db i)); [| discriminate]. injection Hs as <- <-.
        cbn [ps_map ps_dirty].
        match goal with |- ?M /\ _ => assert (Hmb : M) end.
        { apply (mbd_build (an_ct cp) (an_sz cp) (an_A cp) (an_L cp) (an_MC cp) sg KS (an_HKL cp) (le_n _) (ist_db i) Hsorted).
          * intros f Hf. destruct (Hdbs' f Hf) as [HR HA]. split; [apply (an_KS_iff cp), HR |]. split; [exact HA |].
            apply an_row_sz; [exact HR | exact (proj2 (an_order cp keys lims Hok) _ (proj1 (Hst f Hf))) |
                              exact (proj2 (Hst f Hf)) | apply Hint, Hf | rewrite ED; exact (Hdbs f Hf)].
          * intros r. destruct (in_dec string_dec r (ip_nh pl)) as [Hr | Hr].
            -- exact (an_ct_nh cp keys lims caps sg Hok Hcs r _ Hr HNS Hcap).
            -- rewrite filter_nil; [cbn; lia |]. intros f Hf. destruct (String.eqb (fst f) r) eqn:E; [| reflexivity].
               apply String.eqb_eq in E. exfalso. apply Hr. rewrite <- E. apply (Hst f Hf). }
        split; [exact Hmb | split; [| split; [| split; [| split; [intros chp Hc; discriminate |]]]]].
        + apply (mbd_build (an_ct cp) (an_sz cp) (an_A cp) (an_L cp) (an_MC cp) sg KS (an_HKL cp) (le_n _) (ist_db i) Hsorted).
          * intros f Hf. destruct (Hdbs' f Hf) as [HR HA]. split; [apply (an_KS_iff cp), HR |]. split; [exact HA |].
            apply an_row_sz; [exact HR | exact (proj2 (an_order cp keys lims Hok) _ (proj1 (Hst f Hf))) |
                              exact (proj2 (Hst f Hf)) | apply Hint, Hf | rewrite ED; exact (Hdbs f Hf)].
          * intros r. destruct (in_dec string_dec r (ip_nh pl)) as [Hr | Hr].
            -- exact (an_ct_nh cp keys lims caps sg Hok Hcs r _ Hr HNS Hcap).
            -- rewrite filter_nil; [cbn; lia |]. intros f Hf. destruct (String.eqb (fst f) r) eqn:E; [| reflexivity].
               apply String.eqb_eq in E. exfalso. apply Hr. rewrite <- E. apply (Hst f Hf).
        + intros r f Hf k v Hk. apply (proj2 (build_rmap_entry (ist_db i) r Hsorted) f) in Hf as [Hf Ef]. subst r.
          apply an_cs_fits; [exact (proj1 (Hdbs' f Hf)) | exact (proj2 (an_order cp keys lims Hok) _ (proj1 (Hst f Hf))) |
                             exact (proj2 (Hst f Hf)) | apply Hint, Hf | rewrite ED; exact (Hdbs f Hf) | exact Hk].
        + intros r K f g HK Hf Hg Hp. apply (proj2 (build_rmap_entry (ist_db i) r Hsorted) f) in Hf as [Hf Ef].
          apply (proj2 (build_rmap_entry (ist_db i) r Hsorted) g) in Hg as [Hg Eg].
          unfold an_kz in HK. apply in_app_or in HK as [HK | HK]; [exact (Hsk r K f g HK Hf Hg Ef Eg Hp) |].
          apply in_app_or in HK as [HK | HK].
          { exfalso. apply (proj2 (an_order cp keys lims Hok) r); [rewrite <- Ef; apply (Hst f Hf) | exact (agg_key_head cp keys lims Hok r K HK)]. }
          assert (Hnh : ~ In r (ip_hs pl)) by (rewrite <- Ef; exact (proj2 (an_order cp keys lims Hok) _ (proj1 (Hst f Hf)))).
          destruct (auto_keys_base cp keys r K HK Hnh) as [-> [t Ht]].
          assert (Hd : db_ok (an_D cp) (ist_db i)) by (rewrite ED; exact Hdbs).
          apply one_col_eq; [congruence | rewrite (db_arity _ _ f [t] Hd Hf ltac:(rewrite Ef; exact Ht)); reflexivity |
                             rewrite (db_arity _ _ g [t] Hd Hg ltac:(rewrite Eg; exact Ht)); reflexivity | exact Hp].
        + (* domains: no head has facts yet *)
          apply (dfits_split (an_ct cp) _ sg (ip_hs pl)).
          * intros r k Hr. apply (an_dm_base cp keys lims Hok), Hr.
          * intros r _. pose proof Hmb as [_ [_ [_ Hrel]]]. apply (Hrel r).
          * intros r k Hr. exists []. split; [cbn; lia |]. intros f v Hf _.
            apply (proj2 (build_rmap_entry (ist_db i) r Hsorted) f) in Hf as [Hf Ef]. exfalso.
            apply (proj2 (an_order cp keys lims Hok) _ (proj1 (Hst f Hf))). rewrite Ef. exact Hr.
  Qed.

  Theorem an_tick : forall i inputs, ist_ids i = false -> IB cp keys lims caps sg i -> fast_path i inputs = true -> inputs_ok cp keys lims sg inputs ->
    ist_tick_c i inputs <= beval sg (an_W cp keys lims) /\
    exists i' adds dels outs, ist_tick i inputs = Some (i', adds, dels, outs) /\
      (commit_ok cp keys lims caps sg (ist_db i') adds -> IB cp keys lims caps sg i').
  Proof.
    intros i inputs Hids HIB Hfp [HNI [Hil [Hik [Hii Hinv]]]]. pose proof HIB as [Hiok [Hcp [[fuel Hfu] [HNS [_ [Hst [Hsk [Hint [Hps [HPo Hcap]]]]]]]]]].
    pose proof Hiok as [Hcpo _].
    set (p := ist_prog i) in *.
    assert (Ecp : cp = cplan_of p) by (rewrite <- Hcp; exact Hcpo).
    assert (Epl : pl = iplan_of p) by (rewrite Ecp; reflexivity).
    assert (ED : an_D cp = decls p) by (unfold an_D; rewrite Epl; reflexivity).
    pose proof Hfp as Hfp'. unfold fast_path in Hfp'. apply andb_true_iff in Hfp' as [Hdb Hfp'].
    assert (Hfp2 : match ist_start i with Some (ps, _) => itick_ok (cp_ip (ist_cplan i)) ps inputs | None => false end = true)
      by (destruct (ist_c i); [exact Hfp' | exact Hfp' | discriminate | exact Hfp']).
    clear Hfp'.
    destruct (ist_start i) as [[ps Po]|] eqn:Hs; [| discriminate].
    assert (Hit : itick_ok pl ps inputs = true) by (rewrite <- Hcp; exact Hfp2).
    destruct (ist_start_ok i ps Po Hiok Hs) as [Hwf [Hdbs [Hpst _]]]. fold p in Hwf, Hdbs, Hpst.
    pose proof Hpst as [Hsorted _].
    assert (Hdbs' : forall f, In f (ist_db i) -> In (fst f) R /\ length (snd f) <= an_A cp)
      by (apply (an_db_ok cp keys lims Hok); rewrite ED; exact Hdbs).
    assert (Hin' : forall f, In f inputs -> In (fst f) R /\ length (snd f) <= an_A cp).
    { apply (an_db_ok cp keys lims Hok). rewrite ED. apply db_okb_ok. exact Hdb. }
    assert (Ehs : ip_hs pl = flat_map heads (strata p)) by (rewrite Epl; reflexivity).
    (* the inputs of a relation a rule defines: none *)
    assert (Hino : forall r, In r (ip_hs pl ++ ip_nh pl) -> filter (fun f => String.eqb (fst f) r) inputs = []).
    { intros r Hr. apply filter_nil. intros f Hf. destruct (String.eqb (fst f) r) eqn:E; [| reflexivity]. exfalso.
      apply String.eqb_eq in E. unfold itick_ok in Hit. apply andb_true_iff in Hit as [Hit _]. apply andb_true_iff in Hit as [_ Hit].
      apply negb_true_iff in Hit. assert (Hx : In r (fact_rels inputs)) by (apply uniq_in_r; rewrite <- E; apply in_map, Hf).
      assert (existsb (fun r => mem r (ip_hs pl) || mem r (ip_nh pl)) (fact_rels inputs) = true).
      { apply existsb_exists. exists r. split; [exact Hx |]. apply in_app_or in Hr as [Hr | Hr]; apply orb_true_iff; [left | right]; apply mem_iff, Hr. }
      congruence. }
    destruct (an_start i ps Po HIB Hs) as [Hpm [Hpso [Hcfp [Hkfp [Hdl Hdfp]]]]].
    assert (Hcin : forall f, In f inputs -> forall k v, nth_error (snd f) k = Some v -> fits sg v (an_cs cp keys lims (fst f) k)).
    { intros f Hf. apply an_cs_fits; [exact (proj1 (Hin' f Hf)) | | exact (proj2 (proj2 (Hinv f Hf))) | apply Hii, Hf |
                                      rewrite ED; exact (db_okb_ok _ _ Hdb f Hf)].
      intros Hh. assert (Hff : In f (filter (fun f0 => String.eqb (fst f0) (fst f)) inputs))
        by (apply filter_In; split; [exact Hf | apply String.eqb_refl]).
      rewrite (Hino (fst f) (in_or_app _ _ _ (or_introl Hh))) in Hff. exact Hff. }
    assert (Hic : forall r, length (rm_get (ps_map ps) (VStr r)) + length (filter (fun f => String.eqb (fst f) r) inputs) <= beval sg (an_ct cp r)).
    { intros r. destruct (in_dec string_dec r (ip_hs pl ++ ip_nh pl)) as [Hr | Hr].
      - rewrite (Hino r Hr). cbn [length]. pose proof Hpm as [_ [_ [_ Hrel]]]. destruct (Hrel r) as [Hc _]. lia.
      - assert (E0 : length (rm_get (ps_map ps) (VStr r)) = 0).
        { apply length_none. intros f Hf. rewrite Ehs in Hr.
          destruct (pst_ok_entry _ _ _ _ r f Hpst (fun H => Hr (in_or_app _ _ _ (or_introl H))) Hf) as [Hf' Ef].
          apply Hr. apply in_or_app. right. rewrite <- Ef. apply (Hst f Hf'). }
        rewrite E0. cbn [Nat.add].
        destruct (in_dec string_dec r R) as [HR | HR].
        + eapply Nat.le_trans; [apply (Hil r HR) |].
          apply (an_ct_in cp keys lims caps sg Hcs r HR); intros H; apply Hr, in_or_app; [right | left]; exact H.
        + rewrite filter_nil; [cbn; lia |]. intros f Hf. destruct (String.eqb (fst f) r) eqn:E; [| reflexivity].
          apply String.eqb_eq in E. exfalso. apply HR. rewrite <- E. apply (Hin' f Hf). }
    (* the domains of the map with the inputs: a head's carried, any other's by its count *)
    assert (Hdin : dfits (an_dm cp keys lims) sg (rm_add inputs (ps_map ps))).
    { apply (dfits_split (an_ct cp) _ sg (ip_hs pl)).
      - intros r k Hr. apply (an_dm_base cp keys lims Hok), Hr.
      - intros r _. pose proof (rm_add_count inputs (ps_map ps) r (Hpso r)) as [_ Lc]. pose proof (Hic r). lia.
      - intros r k Hr. destruct (Hdfp r k) as [Lv [L1 L2]]. exists Lv. split; [exact L1 |].
        intros f v Hf Hv. rewrite rm_get_add_other in Hf; [exact (L2 f v Hf Hv) |].
        intros g Hg Eg. pose proof (Hino r (in_or_app _ _ _ (or_introl Hr))) as E.
        assert (Hgf : In g (filter (fun f0 => String.eqb (fst f0) r) inputs)) by (apply filter_In; split; [exact Hg | apply String.eqb_eq, Eg]).
        rewrite E in Hgf. exact Hgf. }
    set (scs := map (beval sg) (an_scbs cp keys lims)).
    assert (Hprs : forall sp prs, In (sp, prs) (cp_strata cp) -> prs = map compile_rule (sp_rules sp)).
    { intros sp prs H. rewrite Ecp in H. unfold cplan_of, plans_of in H. cbn [cp_strata] in H.
      apply in_map_iff in H as [sp' [E _]]. injection E as -> <-. reflexivity. }
    destruct (an_checks cp keys lims Hok) as [_ [_ [Cnix [Couts [Chs [Cnh _]]]]]].
    (* the relations neither a stratum nor the next step defines have no facts carried *)
    assert (Hempty : forall r, ~ In r (ip_hs pl ++ ip_nh pl) -> forall g, ~ In g (rm_get (ps_map ps) (VStr r))).
    { intros r Hr g Hg. rewrite Ehs in Hr.
      destruct (pst_ok_entry _ _ _ _ r g Hpst (fun H => Hr (in_or_app _ _ _ (or_introl H))) Hg) as [Hg' Eg].
      apply Hr. apply in_or_app. right. rewrite <- Eg. apply (Hst g Hg'). }
    assert (Hjunk : junk_of pl ps = []).
    { unfold junk_of. destruct (ps_dirty ps) as [chp|] eqn:Ed; [reflexivity |]. apply filter_nil. intros r _.
      destruct (mem r (ip_nh pl)) eqn:Em; [reflexivity |]. cbn [negb andb].
      destruct (rfacts (ps_map ps) r) as [|g gs] eqn:Er; [reflexivity | exfalso].
      destruct (in_dec string_dec r (ip_hs pl)) as [Hh | Hh].
      - pose proof Hit as Hit2. unfold itick_ok in Hit2. apply andb_true_iff in Hit2 as [_ Hit2]. rewrite Ed in Hit2.
        apply negb_true_iff in Hit2.
        assert (existsb (fun r => nonempty (rfacts (ps_map ps) r)) (ip_hs pl) = true)
          by (apply existsb_exists; exists r; rewrite Er; auto).
        congruence.
      - apply (Hempty r) with (g := g).
        + intros H. apply in_app_or in H as [H | H]; [exact (Hh H) | apply mem_iff in H; congruence].
        + unfold rfacts in Er. rewrite Er. left. reflexivity. }
    assert (HFE : forall f, In f inputs -> rm_get (ps_map ps) (VStr (fst f)) = []).
    { intros f Hf. destruct (rm_get (ps_map ps) (VStr (fst f))) as [|g gs] eqn:Eg; [reflexivity | exfalso].
      apply (Hempty (fst f)) with (g := g); [| rewrite Eg; left; reflexivity]. intros H. pose proof (Hino (fst f) H) as E.
      assert (Hff : In f (filter (fun f0 => String.eqb (fst f0) (fst f)) inputs))
        by (apply filter_In; split; [exact Hf | apply String.eqb_refl]).
      rewrite E in Hff. exact Hff. }
    assert (Hkin : forall r K f g, In K (an_kz cp keys r) -> (In f (rm_get (ps_map ps) (VStr r)) \/ (In f inputs /\ fst f = r)) ->
       (In g (rm_get (ps_map ps) (VStr r)) \/ (In g inputs /\ fst g = r)) -> kproj K (snd f) = kproj K (snd g) -> f = g).
    { intros r K f g HK Hf Hg Hp. unfold an_kz in HK. apply in_app_or in HK as [HK | HK].
      2: { apply in_app_or in HK as [HK | HK].
           2: { (* one column's key *)
                destruct (in_dec string_dec r (ip_hs pl)) as [Hh | Hh].
                - assert (Hni : forall x, In x inputs -> fst x = r -> False).
                  { intros x Hx Ex. pose proof (Hino r (in_or_app _ _ _ (or_introl Hh))) as E.
                    assert (Hxf : In x (filter (fun f0 => String.eqb (fst f0) r) inputs)) by (apply filter_In; split; [exact Hx | apply String.eqb_eq, Ex]).
                    rewrite E in Hxf. exact Hxf. }
                  destruct Hf as [Hf | [Hf Ef]]; [| exfalso; exact (Hni f Hf Ef)].
                  destruct Hg as [Hg | [Hg Eg]]; [| exfalso; exact (Hni g Hg Eg)].
                  exact (Hkfp r K f g (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_intror HK)))) Hf Hg Hp).
                - destruct (auto_keys_base cp keys r K HK Hh) as [-> [t Ht]].
                  assert (HdD : db_ok (an_D cp) (ist_db i)) by (rewrite ED; exact Hdbs).
                  assert (HdI : db_ok (an_D cp) inputs) by (rewrite ED; apply db_okb_ok; exact Hdb).
                  assert (Lone : forall x, (In x (rm_get (ps_map ps) (VStr r)) \/ (In x inputs /\ fst x = r)) -> fst x = r /\ length (snd x) = 1).
                  { intros x [Hx | [Hx Ex]].
                    - destruct (in_dec string_dec r (ip_nh pl)) as [Hn | Hn].
                      + assert (Hh2 : ~ In r (flat_map heads (strata p))) by (rewrite <- Ehs; exact Hh).
                        destruct (pst_ok_entry _ _ _ _ r x Hpst Hh2 Hx) as [Hx' Ex]. split; [exact Ex |].
                        rewrite (db_arity _ _ x [t] HdD Hx' ltac:(rewrite Ex; exact Ht)). reflexivity.
                      + exfalso. apply (Hempty r) with (g := x); [| exact Hx]. intros H. apply in_app_or in H as [H | H]; contradiction.
                    - split; [exact Ex |]. rewrite (db_arity _ _ x [t] HdI Hx ltac:(rewrite Ex; exact Ht)). reflexivity. }
                  destruct (Lone f Hf) as [Ef Lf]. destruct (Lone g Hg) as [Eg Lg].
                  apply one_col_eq; [congruence | exact Lf | exact Lg | exact Hp]. }
           (* an aggregate's key: of a head, which no input has; the carried map keeps it *)
           pose proof (agg_key_head cp keys lims Hok r K HK) as Hh.
           assert (Hni : forall x, In x inputs -> fst x = r -> False).
           { intros x Hx Ex. pose proof (Hino r (in_or_app _ _ _ (or_introl Hh))) as E.
             assert (Hxf : In x (filter (fun f0 => String.eqb (fst f0) r) inputs)) by (apply filter_In; split; [exact Hx | apply String.eqb_eq, Ex]).
             rewrite E in Hxf. exact Hxf. }
           destruct Hf as [Hf | [Hf Ef]]; [| exfalso; exact (Hni f Hf Ef)].
           destruct Hg as [Hg | [Hg Eg]]; [| exfalso; exact (Hni g Hg Eg)].
           exact (Hkfp r K f g (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_introl HK)))) Hf Hg Hp). }
      assert (Hnhs : ~ In r (ip_hs pl)).
      { intros Hh. destruct (an_checks cp keys lims Hok) as [_ [_ [_ [_ [_ [_ [_ Ckh]]]]]]].
        unfold an_ukz in HK. apply in_map_iff in HK as [[kr kks] [_ Hk]]. apply filter_In in Hk as [Hk Ekr]. apply String.eqb_eq in Ekr.
        cbn [fst] in Ekr. subst kr.
        rewrite forallb_forall in Ckh. specialize (Ckh _ Hk). cbv beta in Ckh. cbn [fst] in Ckh. apply negb_true_iff in Ckh.
        apply mem_iff in Hh. congruence. }
      destruct (in_dec string_dec r (ip_nh pl)) as [Hnh | Hnh].
      - (* a state relation: no inputs, its facts the state's *)
        assert (Hni : forall x, In x inputs -> fst x = r -> False).
        { intros x Hx Ex. pose proof (Hino r (in_or_app _ _ _ (or_intror Hnh))) as E.
          assert (Hxf : In x (filter (fun f0 => String.eqb (fst f0) r) inputs)) by (apply filter_In; split; [exact Hx | apply String.eqb_eq, Ex]).
          rewrite E in Hxf. exact Hxf. }
        destruct Hf as [Hf | [Hf Ef]]; [| exfalso; exact (Hni f Hf Ef)].
        destruct Hg as [Hg | [Hg Eg]]; [| exfalso; exact (Hni g Hg Eg)].
        rewrite Ehs in Hnhs.
        destruct (pst_ok_entry _ _ _ _ r f Hpst Hnhs Hf) as [Hf' Ef].
        destruct (pst_ok_entry _ _ _ _ r g Hpst Hnhs Hg) as [Hg' Eg].
        exact (Hsk r K f g HK Hf' Hg' Ef Eg Hp).
      - (* otherwise nothing is carried: the inputs' facts *)
        assert (Hne : forall x, ~ In x (rm_get (ps_map ps) (VStr r))).
        { apply Hempty. intros H. apply in_app_or in H as [H | H]; [exact (Hnhs H) | exact (Hnh H)]. }
        destruct Hf as [Hf | [Hf Ef]]; [exfalso; exact (Hne f Hf) |].
        destruct Hg as [Hg | [Hg Eg]]; [exfalso; exact (Hne g Hg) |].
        exact (Hik r K f g HK Hf Hg Ef Eg Hp). }
    pose proof (ist_tick_le (an_ct cp) (an_sz cp) (an_kz cp keys) (an_cs cp keys lims) (an_dm cp keys lims) (an_A cp) (an_L cp) (an_MC cp) (an_n cp) (an_lg cp) sg KS
                  (an_HKL cp) (szb_fresh R (length (cp_strata cp))) (an_cs_fresh cp keys lims) (le_n _) (an_nb cp keys lims)
                  (beval sg (an_lg cp)) (beval sg (an_TB cp keys lims)) (beval sg (an_DL cp))
                  (sg 1) (sg 2) (beval sg (an_FI cp)) (beval sg (an_FD cp keys lims)) (beval sg (an_FO cp))
                  (an_lg_ok cp keys lims caps sg Hcs) i inputs scs) as T.
    rewrite Hcp, Hfu in T. cbv zeta in T.
    destruct (an_TB_facts cp keys lims sg) as [TB1 [TB2 [TB3 TB4]]].
    destruct T as [C [i' [adds [dels [outs [Et Hpost]]]]]].
    - exact Hids.
    - exact Hfp.
    - exact Ecp.
    - intros ps0 Po0 E. rewrite Hs in E. injection E as <- <-. exact (conj Hpm (conj Hpso (conj Hdl Hic))).
    - intros ps0 Po0 E. rewrite Hs in E. injection E as <- <-. exact (conj Hjunk (conj HFE (conj Hkin (conj Hcfp (conj Hcin Hdin))))).
    - intros ps0 P E. destruct (ist_start_po i ps0 (Some P) E) as [Ep _]. exact (HPo P Ep).
    - exact HNS.
    - intros f Hf. destruct (Hdbs' f Hf) as [HR HA].
      apply an_FSd; [exact HR | exact (proj1 (Hst f Hf)) | exact (proj2 (an_order cp keys lims Hok) _ (proj1 (Hst f Hf))) |
                     exact (proj2 (Hst f Hf)) | apply Hint, Hf | rewrite ED; exact (Hdbs f Hf)].
    - intros f Hf. apply (an_KS_iff cp), (Hdbs' f Hf).
    - intros f Hf. destruct (Hin' f Hf) as [HR HA]. split; [apply (an_KS_iff cp), HR |]. split; [exact HA |].
      apply an_row_sz; [exact HR | | exact (proj2 (proj2 (Hinv f Hf))) | apply Hii, Hf | rewrite ED; exact (db_okb_ok _ _ Hdb f Hf)].
      intros Hh. assert (Hff : In f (filter (fun f0 => String.eqb (fst f0) (fst f)) inputs))
        by (apply filter_In; split; [exact Hf | apply String.eqb_refl]).
      rewrite (Hino (fst f) (in_or_app _ _ _ (or_introl Hh))) in Hff. exact Hff.
    - intros f Hf. destruct (Hinv f Hf) as [HR [HA HV]]. apply an_FS0; assumption.
    - exact HNI.
    - exact TB1.
    - unfold scs, an_scbs. rewrite !length_map, length_seq. reflexivity.
    - apply (an_strata cp keys lims caps sg Hok Hcs fuel Hprs).
    - apply (an_sub cp), Cnix.
    - apply (an_sub cp), Couts.
    - apply an_HFO.
    - apply (an_sub cp), Chs.
    - apply (an_next cp keys lims caps sg Hok Hcs).
    - exact TB2.
    - exact TB3.
    - exact TB4.
    - split; [unfold an_W; rewrite istB_eq, ED; exact C |].
      exists i', adds, dels, outs. split; [exact Et |]. intros [Hck Hcommit].
      pose proof (ist_tick_spec i inputs Hiok) as Sp. rewrite Et in Sp. destruct Sp as [_ [Hiok' [Hp' [Hf' [Ead _]]]]].
      destruct Hpost as [mf [Hmf [Hsmf [Hkfm [Hcfm [Hdfm [ps' [P' [Ec' [Hprev [Kps' [Wps' [Sps' [Hent [chp [Ech [Lch Kch]]]]]]]]]]]]]]]]].
      assert (Eps' : ist_ps i' = Some ps') by (unfold ist_ps; rewrite Ec'; reflexivity).
      pose proof Hiok' as [Hcpo' [_ [_ Hb']]]. rewrite Ec' in Hb'. cbn [carry_ok] in Hb'. destruct Hb' as [_ [Hdb' [Hpst' _]]].
      rewrite Hp' in Hdb', Hpst'. fold p in Hdb', Hpst'.
      pose proof Hpst' as [Hsort' [Hwf' Hd']]. rewrite Ech in Hd'. destruct Hd' as [Hsep [Hag [Hnh' _]]].
      assert (Hsub : forall f, In f (ist_db i') -> In f (ist_db i) \/ In f adds).
      { intros f Hf. destruct (in_dec fact_eq_dec f (ist_db i)) as [H | H]; [left; exact H | right].
        rewrite Ead. apply (fresh_iff _ _ _ Hsort' Hsorted). auto. }
      assert (Hlen : length (ist_db i') <= sg 2).
      { destruct Hcommit as [E | [H _]]; [| exact H]. eapply Nat.le_trans; [| exact HNS].
        apply NoDup_incl_length; [apply sorted_nodup, Hsort' |]. intros f Hf. destruct (Hsub f Hf) as [H | H]; [exact H |].
        rewrite E in H. contradiction. }
      assert (Hcap' : caps_ok caps (ist_db i')).
      { destruct Hcommit as [E | [_ [H _]]]; [| exact H]. intros x c Hxc. eapply Nat.le_trans; [| exact (Hcap x c Hxc)].
        apply NoDup_incl_length; [apply NoDup_filter, sorted_nodup, Hsort' |]. intros f Hf. apply filter_In in Hf as [Hf Ef].
        apply filter_In. split; [| exact Ef]. destruct (Hsub f Hf) as [H | H]; [exact H |]. rewrite E in H. contradiction. }
      assert (Hval : forall f, In f (ist_db i') -> forall v, In v (snd f) -> vsize v <= sg 0).
      { intros f Hf. destruct (Hsub f Hf) as [H | H]; [apply (Hst f H) |].
        destruct Hcommit as [E | [_ [_ [Hv _]]]]; [rewrite E in H; contradiction | apply Hv, H]. }
      assert (Hint' : ints_ok cp lims sg (ist_db i')).
      { intros f Hf. destruct (Hsub f Hf) as [H | H]; [apply (Hint f H) |].
        destruct Hcommit as [E | [_ [_ [_ Hi]]]]; [rewrite E in H; contradiction | apply Hi, H]. }
      assert (Hdbs2 : forall f, In f (ist_db i') -> In (fst f) R /\ length (snd f) <= an_A cp)
        by (apply (an_db_ok cp keys lims Hok); rewrite ED; exact Hdb').
      assert (Hsk' : skeys (an_ukz keys) (ist_db i')).
      { apply skeys_check. intros r K HK.
        apply (proj1 (key_inc_iff (ist_db i) (ist_db i') adds r K (check_skeys _ _ r K HK Hsk) Hsub
                        (fun f Hf => ltac:(rewrite Ead in Hf; exact (fresh_incl _ _ _ Hf))))), Hck, HK. }
      split; [exact Hiok' |].
      split; [rewrite Hcpo', Hp'; symmetry; exact Ecp |].
      split; [exists fuel; rewrite Hf'; exact Hfu |].
      split; [exact Hlen |].
      split; [rewrite ED; exact Hdb' |].
      split; [intros f Hf; split; [rewrite Epl; apply Hnh', Hf | apply Hval, Hf] |].
      split; [exact Hsk' |].
      split; [exact Hint' |].
      split.
      + intros ps0 E. rewrite Eps' in E. injection E as <-.
        split; [| split; [exact Sps' | split; [| split; [| split]]]].
        * split; [exact Kps' |]. split; [exact Wps' |]. split; [apply le_n |]. intros r.
          destruct (in_dec string_dec r (map np_rel (ip_next pl))) as [Hr | Hr].
          -- assert (Hnh : In r (ip_nh pl)).
             { rewrite Epl in Hr |- *. unfold iplan_of in Hr |- *. cbn [ip_next ip_nh] in Hr |- *. rewrite map_np_rel in Hr. exact Hr. }
             assert (Hnh2 : In r (ip_nh (iplan_of p))) by (rewrite <- Epl; exact Hnh).
             assert (Hnot : ~ In r (flat_map heads (strata p))) by (intros H; exact (strata_sep_nh _ _ _ Hsep H Hnh2)).
             assert (HR : In r R) by (apply (subR_in _ _ Cnh r Hnh)).
             split.
             ++ eapply Nat.le_trans; [| exact (an_ct_nh cp keys lims caps sg Hok Hcs r _ Hnh Hlen Hcap')].
                apply NoDup_incl_length; [apply sorted_nodup, Sps' |]. intros f Hf. apply (Hag r f Hnot) in Hf as [Hf Ef].
                apply filter_In. split; [exact Hf | apply String.eqb_eq, Ef].
             ++ intros f Hf. apply (Hag r f Hnot) in Hf as [Hf Ef].
                split; [exact Ef |]. split; [apply (Hdbs2 f Hf) |].
                split; [apply (name_le KS (an_L cp) (an_HKL cp)), (an_KS_iff cp), HR |].
                rewrite <- Ef. apply an_row_sz; [rewrite Ef; exact HR | rewrite Ef; exact (proj2 (an_order cp keys lims Hok) _ Hnh) |
                                                 exact (Hval f Hf) | apply Hint', Hf | rewrite ED; exact (Hdb' f Hf)].
          -- destruct (Hent r Hr) as [E | E]; rewrite E.
             ++ split; [cbn [length]; lia | intros f []].
             ++ pose proof Hmf as [_ [_ [_ Hrel]]]. apply Hrel.
        * (* columns: the state's facts, or what the strata made *)
          intros r f Hf k v Hk.
          destruct (in_dec string_dec r (map np_rel (ip_next pl))) as [Hr | Hr].
          -- assert (Hnh : In r (ip_nh pl)).
             { rewrite Epl in Hr |- *. unfold iplan_of in Hr |- *. cbn [ip_next ip_nh] in Hr |- *. rewrite map_np_rel in Hr. exact Hr. }
             assert (Hnh2 : In r (ip_nh (iplan_of p))) by (rewrite <- Epl; exact Hnh).
             assert (Hnot : ~ In r (flat_map heads (strata p))) by (intros H; exact (strata_sep_nh _ _ _ Hsep H Hnh2)).
             apply (Hag r f Hnot) in Hf as [Hf Ef]. subst r.
             apply an_cs_fits; [exact (proj1 (Hdbs2 f Hf)) | exact (proj2 (an_order cp keys lims Hok) _ Hnh) | apply (Hval f Hf) | apply Hint', Hf | rewrite ED; exact (Hdb' f Hf) | exact Hk].
          -- destruct (Hent r Hr) as [E | E]; rewrite E in Hf; [destruct Hf | exact (Hcfm r f Hf k v Hk)].
        * (* keys: the state's, checked, or what the strata made *)
          intros r K f g HK Hf Hg Hp.
          destruct (in_dec string_dec r (map np_rel (ip_next pl))) as [Hr | Hr].
          -- assert (Hnh : In r (ip_nh pl)).
             { rewrite Epl in Hr |- *. unfold iplan_of in Hr |- *. cbn [ip_next ip_nh] in Hr |- *. rewrite map_np_rel in Hr. exact Hr. }
             assert (Hnh2 : In r (ip_nh (iplan_of p))) by (rewrite <- Epl; exact Hnh).
             assert (Hnot : ~ In r (flat_map heads (strata p))) by (intros H; exact (strata_sep_nh _ _ _ Hsep H Hnh2)).
             apply (Hag r f Hnot) in Hf as [Hf Ef]. apply (Hag r g Hnot) in Hg as [Hg Eg].
             unfold an_kz in HK. apply in_app_or in HK as [HK | HK]; [exact (Hsk' r K f g HK Hf Hg Ef Eg Hp) |].
             apply in_app_or in HK as [HK | HK]; [exfalso; exact (proj2 (an_order cp keys lims Hok) r Hnh (agg_key_head cp keys lims Hok r K HK)) |].
             destruct (auto_keys_base cp keys r K HK (proj2 (an_order cp keys lims Hok) r Hnh)) as [-> [t Ht]].
             assert (Hd : db_ok (an_D cp) (ist_db i')) by (rewrite ED; exact Hdb').
             apply one_col_eq; [congruence | rewrite (db_arity _ _ f [t] Hd Hf ltac:(rewrite Ef; exact Ht)); reflexivity |
                                rewrite (db_arity _ _ g [t] Hd Hg ltac:(rewrite Eg; exact Ht)); reflexivity | exact Hp].
          -- destruct (Hent r Hr) as [E | E]; rewrite E in Hf, Hg; [destruct Hf | exact (Hkfm r K f g HK Hf Hg Hp)].
        * intros chp' E. rewrite Ech in E. injection E as <-. split; [| exact Kch]. unfold an_DL, an_NI. cbn [beval]. exact Lch.
        * (* domains: the state's by its counts, or what the strata made *)
          apply (dfits_split (an_ct cp) _ sg (ip_hs pl)).
          -- intros r k Hr. apply (an_dm_base cp keys lims Hok), Hr.
          -- intros r _. destruct (in_dec string_dec r (map np_rel (ip_next pl))) as [Hr | Hr].
             ++ assert (Hnh : In r (ip_nh pl)).
                { rewrite Epl in Hr |- *. unfold iplan_of in Hr |- *. cbn [ip_next ip_nh] in Hr |- *. rewrite map_np_rel in Hr. exact Hr. }
                assert (Hnh2 : In r (ip_nh (iplan_of p))) by (rewrite <- Epl; exact Hnh).
                assert (Hnot : ~ In r (flat_map heads (strata p))) by (intros H; exact (strata_sep_nh _ _ _ Hsep H Hnh2)).
                eapply Nat.le_trans; [| exact (an_ct_nh cp keys lims caps sg Hok Hcs r _ Hnh Hlen Hcap')].
                apply NoDup_incl_length; [apply sorted_nodup, Sps' |]. intros f Hf. apply (Hag r f Hnot) in Hf as [Hf Ef].
                apply filter_In. split; [exact Hf | apply String.eqb_eq, Ef].
             ++ destruct (Hent r Hr) as [E | E]; rewrite E; [cbn [length]; lia | pose proof Hmf as [_ [_ [_ Hrel]]]; apply Hrel].
          -- intros r k Hh. destruct (in_dec string_dec r (map np_rel (ip_next pl))) as [Hr | Hr].
             ++ exfalso. assert (Hnh : In r (ip_nh pl)).
                { rewrite Epl in Hr |- *. unfold iplan_of in Hr |- *. cbn [ip_next ip_nh] in Hr |- *. rewrite map_np_rel in Hr. exact Hr. }
                exact (proj2 (an_order cp keys lims Hok) r Hnh Hh).
             ++ destruct (Hdfm r k) as [Lv [L1 L2]]. exists Lv. split; [exact L1 |].
                destruct (Hent r Hr) as [E | E]; rewrite E; [intros f v [] | exact L2].
      + split; [| exact Hcap'].
        intros P E. unfold ist_po in E. rewrite Ec' in E.
        destruct Hprev as [Hp0 | Hp0]; rewrite Hp0 in E; [discriminate | injection E as <-; exact (conj Hmf Hsmf)].
  Qed.

  (** Checking for the fast path costs no more than the bound either. *)
  Theorem an_fast : forall i inputs, IB cp keys lims caps sg i -> inputs_ok cp keys lims sg inputs -> fast_path_c i inputs <= beval sg (an_W cp keys lims).
  Proof.
    intros i inputs HIB [HNI [_ [_ [_ Hinv]]]]. pose proof HIB as [Hiok [Hcp [_ [HNS [Hdbi [Hst [_ [Hint _]]]]]]]].
    pose proof Hiok as [Hcpo _].
    set (p := ist_prog i) in *.
    assert (Ecp : cp = cplan_of p) by (rewrite <- Hcp; exact Hcpo).
    assert (Epl : pl = iplan_of p) by (rewrite Ecp; reflexivity).
    assert (ED : an_D cp = decls p) by (unfold an_D; rewrite Epl; reflexivity).
    destruct (an_checks cp keys lims Hok) as [_ [_ [_ [_ [Chs _]]]]].
    pose proof (fast_path_c_le (an_ct cp) (an_sz cp) (an_A cp) (an_L cp) (an_MC cp) sg KS (an_HKL cp) (le_n _) (an_nb cp keys lims)
                  (beval sg (an_lg cp)) (beval sg (an_DL cp))
                  (sg 1) (sg 2) (beval sg (an_FI cp)) (beval sg (an_FD cp keys lims)) (beval sg (an_FO cp))
                  i inputs (map (beval sg) (an_scbs cp keys lims))) as T.
    rewrite Hcp in T. cbv zeta in T.
    unfold an_W. rewrite istB_eq, ED. apply T.
    - intros ps Po Hs. apply (an_start i ps Po HIB Hs).
    - exact HNS.
    - intros f Hf. destruct (an_db_ok cp keys lims Hok _ Hdbi f Hf) as [HR HA].
      apply an_FSd; [exact HR | exact (proj1 (Hst f Hf)) | exact (proj2 (an_order cp keys lims Hok) _ (proj1 (Hst f Hf))) |
                     exact (proj2 (Hst f Hf)) | apply Hint, Hf | exact (Hdbi f Hf)].
    - intros f Hf. apply (an_KS_iff cp), (an_db_ok cp keys lims Hok _ Hdbi f Hf).
    - intros f Hf. destruct (Hinv f Hf) as [HR [HA HV]]. apply an_FS0; assumption.
    - intros _ f Hf. apply (an_KS_iff cp), (Hinv f Hf).
    - exact HNI.
    - apply (an_sub cp), Chs.
  Qed.
End Final.
