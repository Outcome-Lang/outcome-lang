(** * Incremental maintenance of non-recursive strata

    When a non-recursive stratum must be re-evaluated because some relations
    it reads changed, most of its output is usually what it was. This file
    computes the new output from the old one and the facts that changed
    (delete-and-rederive):

    - every derivation (body solution) that holds in one database and not
      in the other uses, at some atom, a fact that changed: a positive atom
      matched a changed fact, or a negated atom is matched by one. So the
      heads of all such derivations are among the heads found by evaluating
      the body once per atom, that atom reading only the changed facts
      ([evd]); the other positive atoms read both databases, the other
      negated atoms are dropped ([evd_superset]). These are the candidates.
    - an old head that is not a candidate still holds; a candidate holds iff
      the rule derives it in the new database, decided by evaluating the
      body with the head's variables bound ([recheck], [recheck_iff]).

    [ivm_spec]: the result is exactly (as a set) what the rules derive from
    the new database. Rules with an aggregate, or a head argument that is
    not a variable or a constant, or a body that uses a variable before
    binding it or binds one twice, are not maintained this way ([ivm_ok]);
    a stratum with such a rule is recomputed. *)

From Stdlib Require Import String List Bool Lia Setoid.
From OC Require Import Types Order Expr Rules Safety Incr IncrProof.
Import ListNotations.

(** ** Evaluation with one atom reading the changed facts *)

(** [Some 0]: this literal is the delta atom; [Some (S k)]: the delta atom
    is further on; [None]: there is none (left). Positive atoms other than
    the delta one read [U]; negated atoms other than the delta one are
    dropped. A negated delta atom holds when a changed fact matches it. *)
Fixpoint evd (U dl : db) (i : option nat) (ls : list literal) (E : env) : list env :=
  let nx := match i with Some (S k) => Some k | _ => None end in
  match ls with
  | [] => [E]
  | l :: ls' =>
      match l with
      | LPos r ps =>
          flat_map (fun f =>
            if String.eqb (fst f) r then
              match match_pats E ps (snd f) with
              | Some E' => evd U dl nx ls' E'
              | None => []
              end
            else []) (match i with Some 0 => dl | _ => U end)
      | LNeg r ps =>
          match i with
          | Some 0 => if existsb (matches E r ps) dl then evd U dl None ls' E else []
          | _ => evd U dl nx ls' E
          end
      | LBind x e =>
          match eval E e with
          | Some v => evd U dl nx ls' ((x, v) :: E)
          | None => []
          end
      | LGuard e =>
          match eval E e with
          | Some (VBool true) => evd U dl nx ls' E
          | _ => []
          end
      | LIn x e =>
          match eval E e with
          | Some l => flat_map (fun v => evd U dl nx ls' ((x, v) :: E)) (elems l)
          | None => []
          end
      end
  end.

(** With no delta atom: every solution over a smaller database. *)
Lemma evd_relax : forall ls (d U dl : db) E E', (forall f, In f d -> In f U) ->
  In E' (eval_body d ls E) -> In E' (evd U dl None ls E).
Proof.
  induction ls as [|l ls IH]; intros d U dl E E' Hd H; [exact H |].
  destruct l as [r ps | r ps | x e | e | x e]; cbn [eval_body evd] in *.
  - apply in_flat_map in H as [f [Hf H]]. apply in_flat_map. exists f. split; [apply Hd, Hf |].
    destruct (String.eqb (fst f) r); [| contradiction].
    destruct (match_pats E ps (snd f)); [eapply IH; eassumption | contradiction].
  - destruct (existsb _ _); [contradiction | eapply IH; eassumption].
  - destruct (eval E e); [eapply IH; eassumption | contradiction].
  - destruct (eval E e) as [[]|]; try contradiction. destruct b; [eapply IH; eassumption | contradiction].
  - destruct (eval E e) as [l|]; [| contradiction].
    apply in_flat_map in H as [v [Hv H]]. apply in_flat_map. exists v. split; [exact Hv | eapply IH; eassumption].
Qed.

(** The delta atom of a derivation: a relational literal at position [k],
    of a relation with a changed fact. *)
Definition delta_at (dl : db) (ls : list literal) (k : nat) : Prop :=
  exists r ps, (nth_error ls k = Some (LPos r ps) \/ nth_error ls k = Some (LNeg r ps)) /\
               exists f, In f dl /\ fst f = r.

(** A solution over [d1] that is not one over [d2] is found with some atom
    reading the changed facts. *)
Theorem evd_superset : forall ls (d1 d2 U dl : db) E E',
  (forall f, In f d1 -> In f U) ->
  (forall f, In f d1 -> ~ In f d2 -> In f dl) ->
  (forall f, In f d2 -> ~ In f d1 -> In f dl) ->
  In E' (eval_body d1 ls E) -> ~ In E' (eval_body d2 ls E) ->
  exists k, delta_at dl ls k /\ In E' (evd U dl (Some k) ls E).
Proof.
  induction ls as [|l ls IH]; intros d1 d2 U dl E E' HU H12 H21 H1 H2.
  { cbn in H1, H2. destruct H1 as [<- | []]. exfalso. apply H2. left. reflexivity. }
  assert (shift : forall k, delta_at dl ls k -> delta_at dl (l :: ls) (S k)).
  { intros k [r [ps [Hn Hf]]]. exists r, ps. split; [exact Hn | exact Hf]. }
  destruct l as [r ps | r ps | x e | e | x e]; cbn [eval_body] in H1, H2.
  - apply in_flat_map in H1 as [f [Hf H1]].
    destruct (String.eqb (fst f) r) eqn:Hr; [| contradiction].
    destruct (match_pats E ps (snd f)) as [E1|] eqn:Hm; [| contradiction].
    destruct (in_dec fact_eq_dec f d2) as [Hf2 | Hf2].
    + assert (H2' : ~ In E' (eval_body d2 ls E1)).
      { intros C. apply H2. apply in_flat_map. exists f. split; [exact Hf2 |]. rewrite Hr, Hm. exact C. }
      destruct (IH d1 d2 U dl E1 E' HU H12 H21 H1 H2') as [k [Hk Hin]].
      exists (S k). split; [apply shift, Hk |]. cbn [evd]. apply in_flat_map. exists f.
      split; [apply HU, Hf |]. rewrite Hr, Hm. exact Hin.
    + exists 0. split.
      * exists r, ps. split; [left; reflexivity |]. exists f. split; [apply H12; assumption |].
        apply String.eqb_eq, Hr.
      * cbn [evd]. apply in_flat_map. exists f. split; [apply H12; assumption |]. rewrite Hr, Hm.
        eapply evd_relax; eassumption.
  - destruct (existsb (matches E r ps) d1) eqn:E1; [contradiction |].
    destruct (existsb (matches E r ps) d2) eqn:E2.
    + apply existsb_exists in E2 as [f [Hf2 Hm]].
      assert (Hf1 : ~ In f d1).
      { intros C. assert (existsb (matches E r ps) d1 = true) by (apply existsb_exists; eauto). congruence. }
      exists 0. split.
      * exists r, ps. split; [right; reflexivity |]. exists f. split; [apply H21; assumption |].
        unfold matches in Hm. apply andb_true_iff in Hm as [Hm _]. apply String.eqb_eq, Hm.
      * cbn [evd]. rewrite (proj2 (existsb_exists _ _)) by (exists f; split; [apply H21; assumption | exact Hm]).
        eapply evd_relax; eassumption.
    + destruct (IH d1 d2 U dl E E' HU H12 H21 H1 H2) as [k [Hk Hin]].
      exists (S k). split; [apply shift, Hk | exact Hin].
  - destruct (eval E e) as [v|] eqn:He; [| contradiction].
    destruct (IH d1 d2 U dl _ E' HU H12 H21 H1 H2) as [k [Hk Hin]].
    exists (S k). split; [apply shift, Hk |]. cbn [evd]. rewrite He. exact Hin.
  - destruct (eval E e) as [[]|] eqn:He; try contradiction. destruct b; [| contradiction].
    destruct (IH d1 d2 U dl E E' HU H12 H21 H1 H2) as [k [Hk Hin]].
    exists (S k). split; [apply shift, Hk |]. cbn [evd]. rewrite He. exact Hin.
  - destruct (eval E e) as [l|] eqn:He; [| contradiction].
    apply in_flat_map in H1 as [v [Hv H1]].
    assert (H2' : ~ In E' (eval_body d2 ls ((x, v) :: E))).
    { intros C. apply H2. apply in_flat_map. exists v. split; assumption. }
    destruct (IH d1 d2 U dl _ E' HU H12 H21 H1 H2') as [k [Hk Hin]].
    exists (S k). split; [apply shift, Hk |]. cbn [evd]. rewrite He. apply in_flat_map. exists v. split; assumption.
Qed.

(** ** Scoping: every variable bound before it is used, none bound twice *)

Fixpoint escoped (B : list string) (e : expr) : bool :=
  match e with
  | EVar x => mem x B
  | EConst _ _ => true
  | EUn _ a => escoped B a
  | EBin _ a b => escoped B a && escoped B b
  | EPair a b => escoped B a && escoped B b
  | EFst a => escoped B a
  | ESnd a => escoped B a
  | EInl _ a => escoped B a
  | EInr _ a => escoped B a
  | ECase a x l y r => escoped B a && escoped (x :: B) l && escoped (y :: B) r
  | EIf c a b => escoped B c && escoped B a && escoped B b
  | ELet x a b => escoped B a && escoped (x :: B) b
  | ENil _ => true
  | ECons h t => escoped B h && escoped B t
  | EFold l i x acc b => escoped B l && escoped B i && escoped (x :: acc :: B) b
  end.

Definition agree (B : list string) (E1 E2 : env) : Prop := forall y, In y B -> lookup E1 y = lookup E2 y.

Lemma agree_cons : forall B E1 E2 x v, agree B E1 E2 -> agree (x :: B) ((x, v) :: E1) ((x, v) :: E2).
Proof.
  intros B E1 E2 x v H y Hy. cbn. destruct (String.eqb y x) eqn:Eyx; [reflexivity |].
  destruct Hy as [Hy | Hy]; [subst y; rewrite String.eqb_refl in Eyx; discriminate | apply H, Hy].
Qed.

Lemma eval_agree : forall e B E1 E2, escoped B e = true -> agree B E1 E2 -> eval E1 e = eval E2 e.
Proof.
  induction e as [x | v t | o a IHa | o a IHa b IHb | a IHa b IHb | a IHa | a IHa | t a IHa | t a IHa
                 | a IHa x l IHl y r IHr | c IHc a IHa b IHb | x a IHa b IHb | t | h IHh tl IHt
                 | l IHl i IHi x acc b IHb];
    intros B E1 E2 Hs H; cbn [escoped eval] in *; repeat rewrite andb_true_iff in Hs.
  - apply H, mem_In, Hs.
  - reflexivity.
  - rewrite (IHa B E1 E2 Hs H). reflexivity.
  - destruct Hs as [Ha Hb]. rewrite (IHa B E1 E2 Ha H), (IHb B E1 E2 Hb H). reflexivity.
  - destruct Hs as [Ha Hb]. rewrite (IHa B E1 E2 Ha H), (IHb B E1 E2 Hb H). reflexivity.
  - rewrite (IHa B E1 E2 Hs H). reflexivity.
  - rewrite (IHa B E1 E2 Hs H). reflexivity.
  - rewrite (IHa B E1 E2 Hs H). reflexivity.
  - rewrite (IHa B E1 E2 Hs H). reflexivity.
  - destruct Hs as [[Ha Hl] Hr]. rewrite (IHa B E1 E2 Ha H).
    destruct (eval E2 a) as [[]|]; try reflexivity.
    + apply (IHl (x :: B)); [exact Hl | apply agree_cons, H].
    + apply (IHr (y :: B)); [exact Hr | apply agree_cons, H].
  - destruct Hs as [[Hc Ha] Hb]. rewrite (IHc B E1 E2 Hc H).
    destruct (eval E2 c) as [[]|]; try reflexivity. destruct b0; [apply (IHa B) | apply (IHb B)]; assumption.
  - destruct Hs as [Ha Hb]. rewrite (IHa B E1 E2 Ha H). destruct (eval E2 a); [| reflexivity].
    apply (IHb (x :: B)); [exact Hb | apply agree_cons, H].
  - reflexivity.
  - destruct Hs as [Hh Ht]. rewrite (IHh B E1 E2 Hh H), (IHt B E1 E2 Ht H). reflexivity.
  - destruct Hs as [[Hl Hi] Hb]. rewrite (IHl B E1 E2 Hl H), (IHi B E1 E2 Hi H).
    destruct (eval E2 l) as [vl|]; [| reflexivity]. destruct (eval E2 i) as [vi|]; [| reflexivity].
    induction vl as [| | | | | | | | hd IHhd tl IHtl]; try reflexivity.
    rewrite IHtl.
    match goal with |- match ?o with Some _ => _ | None => None end = _ => destruct o end; [| reflexivity].
    apply (IHb (x :: acc :: B)); [exact Hb | apply agree_cons, agree_cons, H].
Qed.

Lemma eval_exprs_agree : forall es B E1 E2, forallb (escoped B) es = true -> agree B E1 E2 ->
  eval_exprs E1 es = eval_exprs E2 es.
Proof.
  induction es as [|e es IH]; intros B E1 E2 Hs H; [reflexivity |].
  cbn [forallb eval_exprs] in *. apply andb_true_iff in Hs as [He Hs].
  rewrite (eval_agree e B E1 E2 He H), (IH B E1 E2 Hs H). reflexivity.
Qed.

Fixpoint bscoped (B : list string) (ls : list literal) : option (list string) :=
  match ls with
  | [] => Some B
  | LPos _ ps :: ls' => bscoped (pat_vars ps ++ B) ls'
  | LNeg _ ps :: ls' => if forallb (fun x => mem x B) (pat_vars ps) then bscoped B ls' else None
  | LBind x e :: ls' => if negb (mem x B) && escoped B e then bscoped (x :: B) ls' else None
  | LGuard e :: ls' => if escoped B e then bscoped B ls' else None
  | LIn x e :: ls' => if negb (mem x B) && escoped B e then bscoped (x :: B) ls' else None
  end.

(** ** Solutions with the head's variables bound *)

(** The pairing of a solution [E] found from the empty environment with one
    [F] found from the head's environment [E0]: they agree on the variables
    bound so far ([B]), and [F] is [E0] elsewhere. *)
Definition Rel (E0 : env) (B : list string) (E F : env) : Prop :=
  forall y, (In y B -> lookup E y <> None /\ lookup F y = lookup E y) /\
            (~ In y B -> lookup E y = None /\ lookup F y = lookup E0 y).

Definition compat (E0 E : env) : Prop := forall y u, lookup E0 y = Some u -> lookup E y <> None -> lookup E y = Some u.

Lemma Rel_ext : forall E0 B1 B2 E F, (forall y, In y B1 <-> In y B2) -> Rel E0 B1 E F -> Rel E0 B2 E F.
Proof.
  intros E0 B1 B2 E F HB H y. destruct (H y) as [H1 H2]. split; intros Hy.
  - apply H1, HB, Hy.
  - apply H2. intros C. apply Hy, HB, C.
Qed.

Lemma Rel_agree : forall E0 B E F, Rel E0 B E F -> agree B E F.
Proof. intros E0 B E F H y Hy. symmetry. apply (proj1 (H y) Hy). Qed.

Lemma Rel_cons : forall E0 B E F x v, Rel E0 B E F -> ~ In x B -> Rel E0 (x :: B) ((x, v) :: E) ((x, v) :: F).
Proof.
  intros E0 B E F x v H Hx y. cbn. destruct (String.eqb y x) eqn:Eyx.
  - apply String.eqb_eq in Eyx. subst y. split; [intros _; split; [discriminate | reflexivity] |].
    intros C. exfalso. apply C. left. reflexivity.
  - assert (Hyx : y <> x) by (intros C; subst; rewrite String.eqb_refl in Eyx; discriminate).
    destruct (H y) as [H1 H2]. split.
    + intros [C | Hy]; [congruence | apply H1, Hy].
    + intros Hy. apply H2. intros C. apply Hy. right. exact C.
Qed.

(** Patterns. *)
Lemma pats_corr : forall E0 ps B E F vs,
  Rel E0 B E F ->
  (forall E1, match_pats E ps vs = Some E1 -> compat E0 E1 ->
     exists F1, match_pats F ps vs = Some F1 /\ Rel E0 (pat_vars ps ++ B) E1 F1) /\
  (forall F1, match_pats F ps vs = Some F1 ->
     exists E1, match_pats E ps vs = Some E1 /\ Rel E0 (pat_vars ps ++ B) E1 F1).
Proof.
  intros E0. induction ps as [|p ps IH]; intros B E F vs H.
  - destruct vs; cbn; [| split; intros; discriminate].
    split; intros ? Hm; injection Hm as <-; [intros _ |]; eexists; split; try reflexivity; exact H.
  - destruct vs as [|v vs]; [destruct p; cbn; split; intros; discriminate |].
    destruct p as [x | | c]; cbn [match_pats pat_vars].
    + destruct (in_dec string_dec x B) as [HxB | HxB].
      * (* bound: both compare with the same value *)
        destruct (proj1 (H x) HxB) as [_ HFE]. rewrite HFE.
        destruct (lookup E x) as [w|] eqn:Ex; [| destruct (proj1 (H x) HxB) as [C _]; congruence].
        destruct (value_eqb w v); [| split; intros; discriminate].
        destruct (IH B E F vs H) as [IA IB].
        assert (HB : forall y, In y (pat_vars ps ++ B) <-> In y ((x :: pat_vars ps) ++ B)).
        { intros y. cbn. rewrite !in_app_iff. split; [tauto |]. intros [<- | [Hy | Hy]]; auto. }
        split.
        -- intros E1 Hm Hc. destruct (IA E1 Hm Hc) as [F1 [HF R]]. exists F1. split; [exact HF |].
           eapply Rel_ext; [exact HB | exact R].
        -- intros F1 Hm. destruct (IB F1 Hm) as [E1 [HE R]]. exists E1. split; [exact HE |].
           eapply Rel_ext; [exact HB | exact R].
      * destruct (proj2 (H x) HxB) as [HEx HFx]. rewrite HEx, HFx.
        assert (HB : forall y, In y (pat_vars ps ++ x :: B) <-> In y ((x :: pat_vars ps) ++ B)).
        { intros y. cbn. rewrite !in_app_iff. cbn. tauto. }
        destruct (lookup E0 x) as [u|] eqn:E0x.
        -- (* the head binds x: F compares, E binds *)
           assert (Hr : Rel E0 (x :: B) ((x, v) :: E) F \/ True) by (right; exact I).
           split.
           ++ intros E1 Hm Hc.
              assert (Huv : u = v).
              { pose proof (match_pats_ext ps vs ((x, v) :: E) E1 Hm x v) as Hx1. cbn in Hx1.
                rewrite String.eqb_refl in Hx1. specialize (Hx1 eq_refl).
                specialize (Hc x u E0x). rewrite Hx1 in Hc. specialize (Hc ltac:(discriminate)). congruence. }
              subst u. assert (Hvv : value_eqb v v = true) by (unfold value_eqb; destruct (value_eq_dec v v); congruence).
              rewrite Hvv.
              assert (R1 : Rel E0 (x :: B) ((x, v) :: E) F).
              { intros y. cbn. destruct (String.eqb y x) eqn:Eyx.
                - apply String.eqb_eq in Eyx. subst y. split; [intros _; split; [discriminate | congruence] |].
                  intros C. exfalso. apply C. left. reflexivity.
                - assert (Hyx : y <> x) by (intros C; subst; rewrite String.eqb_refl in Eyx; discriminate).
                  destruct (H y) as [H1 H2]. split; [intros [C | Hy]; [congruence | apply H1, Hy] |].
                  intros Hy. apply H2. intros C. apply Hy. right. exact C. }
              destruct (proj1 (IH (x :: B) ((x, v) :: E) F vs R1) E1 Hm Hc) as [F1 [HF R]].
              exists F1. split; [exact HF |]. eapply Rel_ext; [exact HB | exact R].
           ++ intros F1 Hm. destruct (value_eqb u v) eqn:Huv; [| discriminate].
              apply value_eqb_eq in Huv. subst u.
              assert (R1 : Rel E0 (x :: B) ((x, v) :: E) F).
              { intros y. cbn. destruct (String.eqb y x) eqn:Eyx.
                - apply String.eqb_eq in Eyx. subst y. split; [intros _; split; [discriminate | congruence] |].
                  intros C. exfalso. apply C. left. reflexivity.
                - assert (Hyx : y <> x) by (intros C; subst; rewrite String.eqb_refl in Eyx; discriminate).
                  destruct (H y) as [H1 H2]. split; [intros [C | Hy]; [congruence | apply H1, Hy] |].
                  intros Hy. apply H2. intros C. apply Hy. right. exact C. }
              destruct (proj2 (IH (x :: B) ((x, v) :: E) F vs R1) F1 Hm) as [E1 [HE R]].
              exists E1. split; [exact HE |]. eapply Rel_ext; [exact HB | exact R].
        -- (* both bind x *)
           pose proof (Rel_cons E0 B E F x v H HxB) as R1.
           destruct (IH (x :: B) ((x, v) :: E) ((x, v) :: F) vs R1) as [IA IB].
           split.
           ++ intros E1 Hm Hc. destruct (IA E1 Hm Hc) as [F1 [HF R]]. exists F1. split; [exact HF |].
              eapply Rel_ext; [exact HB | exact R].
           ++ intros F1 Hm. destruct (IB F1 Hm) as [E1 [HE R]]. exists E1. split; [exact HE |].
              eapply Rel_ext; [exact HB | exact R].
    + exact (IH B E F vs H).
    + destruct (value_eqb c v); [exact (IH B E F vs H) | split; intros; discriminate].
Qed.

(** Negated atoms whose variables are all bound decide the same in both. *)
Lemma match_pats_bound : forall ps vs E F,
  (forall x, In x (pat_vars ps) -> lookup E x <> None /\ lookup E x = lookup F x) ->
  (match_pats E ps vs = None <-> match_pats F ps vs = None).
Proof.
  induction ps as [|p ps IH]; intros vs E F H.
  - destruct vs; cbn; split; intros; congruence.
  - destruct vs as [|v vs]; [destruct p; cbn; tauto |].
    destruct p as [x | | c]; cbn [match_pats pat_vars] in *.
    + destruct (H x (or_introl eq_refl)) as [Hn He]. rewrite <- He.
      destruct (lookup E x) as [w|]; [| congruence].
      destruct (value_eqb w v); [| tauto]. apply IH. intros y Hy. apply H. right. exact Hy.
    + apply IH. exact H.
    + destruct (value_eqb c v); [apply IH; exact H | tauto].
Qed.

Lemma Rel_bound : forall E0 B E F y, Rel E0 B E F -> (lookup E y <> None <-> In y B).
Proof.
  intros E0 B E F y H. destruct (H y) as [H1 H2]. split.
  - intros Hy. destruct (in_dec string_dec y B) as [Hb | Hb]; [exact Hb |]. exfalso. apply Hy, (H2 Hb).
  - intros Hy. apply (H1 Hy).
Qed.

Lemma match_pats_dom : forall ps vs E E1 z, match_pats E ps vs = Some E1 -> lookup E1 z <> None ->
  lookup E z <> None \/ In z (pat_vars ps).
Proof.
  induction ps as [|p ps IH]; intros vs E E1 z Hm Hz.
  - destruct vs; cbn in Hm; [injection Hm as <-; left; exact Hz | discriminate].
  - destruct vs as [|v vs]; [destruct p; discriminate |]. destruct p as [x | | c]; cbn in Hm |- *.
    + destruct (lookup E x) as [w|] eqn:Ex.
      * destruct (value_eqb w v); [| discriminate].
        destruct (IH vs E E1 z Hm Hz) as [H | H]; [left; exact H | right; right; exact H].
      * destruct (IH vs ((x, v) :: E) E1 z Hm Hz) as [H | H]; [| right; right; exact H].
        cbn in H. destruct (String.eqb z x) eqn:Ezx; [right; left; symmetry; apply String.eqb_eq; exact Ezx | left; exact H].
    + destruct (IH vs E E1 z Hm Hz) as [H | H]; [left | right]; assumption.
    + destruct (value_eqb c v); [| discriminate].
      destruct (IH vs E E1 z Hm Hz) as [H | H]; [left | right]; assumption.
Qed.

(** Solutions only add variables they did not have. *)
Lemma eval_body_keeps : forall d ls B B' E E', bscoped B ls = Some B' ->
  (forall y, lookup E y <> None -> In y B) -> In E' (eval_body d ls E) ->
  forall y v, lookup E y = Some v -> lookup E' y = Some v.
Proof.
  intros d. induction ls as [|l ls IH]; intros B B' E E' Hs HB H y v Hy.
  { cbn in H. destruct H as [<- | []]. exact Hy. }
  destruct l as [r ps | r ps | x e | e | x e]; cbn [bscoped eval_body] in *.
  - apply in_flat_map in H as [f [_ H]]. destruct (String.eqb (fst f) r); [| contradiction].
    destruct (match_pats E ps (snd f)) as [E1|] eqn:Hm; [| contradiction].
    eapply (IH _ B' E1 E' Hs); [| exact H | exact (match_pats_ext ps (snd f) E E1 Hm y v Hy)].
    intros z Hz. apply in_app_iff.
    destruct (match_pats_dom ps (snd f) E E1 z Hm Hz) as [Hz' | Hz']; [right; apply HB, Hz' | left; exact Hz'].
  - destruct (forallb _ _); [| discriminate]. destruct (existsb _ _); [contradiction | eapply IH; eassumption].
  - destruct (negb (mem x B) && escoped B e) eqn:Hc; [| discriminate].
    apply andb_true_iff in Hc as [Hx _]. apply negb_true_iff in Hx.
    destruct (eval E e) as [w|]; [| contradiction].
    eapply (IH _ B' _ E' Hs); [| exact H |].
    + intros z Hz. cbn in Hz. destruct (String.eqb z x) eqn:Ezx; [left; symmetry; apply String.eqb_eq, Ezx | right; apply HB, Hz].
    + cbn. destruct (String.eqb y x) eqn:Eyx; [| exact Hy].
      apply String.eqb_eq in Eyx. subst y. exfalso.
      assert (In x B) by (apply HB; congruence). apply mem_In in H0. congruence.
  - destruct (escoped B e); [| discriminate].
    destruct (eval E e) as [[]|]; try contradiction. destruct b; [eapply IH; eassumption | contradiction].
  - destruct (negb (mem x B) && escoped B e) eqn:Hc; [| discriminate].
    apply andb_true_iff in Hc as [Hx _]. apply negb_true_iff in Hx.
    destruct (eval E e) as [l|]; [| contradiction]. apply in_flat_map in H as [w [_ H]].
    eapply (IH _ B' _ E' Hs); [| exact H |].
    + intros z Hz. cbn in Hz. destruct (String.eqb z x) eqn:Ezx; [left; symmetry; apply String.eqb_eq, Ezx | right; apply HB, Hz].
    + cbn. destruct (String.eqb y x) eqn:Eyx; [| exact Hy].
      apply String.eqb_eq in Eyx. subst y. exfalso.
      assert (In x B) by (apply HB; congruence). apply mem_In in H0. congruence.
Qed.

Lemma existsb_ext_local : forall {A} (f g : A -> bool) (l : list A), (forall x, f x = g x) -> existsb f l = existsb g l.
Proof. intros A f g l H. induction l as [|x l IH]; [reflexivity |]. cbn. rewrite H, IH. reflexivity. Qed.

Lemma compat_keep : forall E0 E1 E', compat E0 E' -> (forall y v, lookup E1 y = Some v -> lookup E' y = Some v) ->
  compat E0 E1.
Proof.
  intros E0 E1 E' Hc Hk y u H0 Hn. destruct (lookup E1 y) as [w|] eqn:E1y; [| congruence].
  pose proof (Hk y w E1y) as H'. rewrite (Hc y u H0) in H' by congruence. symmetry. exact H'.
Qed.

Lemma Rel_dom : forall E0 B E F, Rel E0 B E F -> forall y, lookup E y <> None -> In y B.
Proof. intros E0 B E F H y Hy. apply (Rel_bound E0 B E F y H), Hy. Qed.

(** Solutions from the empty environment and from the head's environment
    correspond. *)
Lemma body_corr : forall E0 d ls B B' E F, bscoped B ls = Some B' -> Rel E0 B E F ->
  (forall E', In E' (eval_body d ls E) -> compat E0 E' ->
     exists F', In F' (eval_body d ls F) /\ Rel E0 B' E' F') /\
  (forall F', In F' (eval_body d ls F) -> exists E', In E' (eval_body d ls E) /\ Rel E0 B' E' F').
Proof.
  intros E0 d. induction ls as [|l ls IH]; intros B B' E F Hs H.
  { cbn in Hs |- *. injection Hs as <-. split.
    - intros E' [<- | []] _. exists F. split; [left; reflexivity | exact H].
    - intros F' [<- | []]. exists E. split; [left; reflexivity | exact H]. }
  destruct l as [r ps | r ps | x e | e | x e]; cbn [bscoped eval_body] in *.
  - split.
    + intros E' HE Hc. apply in_flat_map in HE as [f [Hf HE]].
      destruct (String.eqb (fst f) r) eqn:Hr; [| contradiction].
      destruct (match_pats E ps (snd f)) as [E1|] eqn:Hm; [| contradiction].
      assert (Hdom1 : forall y, lookup E1 y <> None -> In y (pat_vars ps ++ B)).
      { intros y Hy. apply in_app_iff. destruct (match_pats_dom ps (snd f) E E1 y Hm Hy) as [Hy' | Hy'];
          [right; apply (Rel_dom E0 B E F H y Hy') | left; exact Hy']. }
      pose proof (compat_keep E0 E1 E' Hc (eval_body_keeps d ls _ B' E1 E' Hs Hdom1 HE)) as Hc1.
      destruct (proj1 (pats_corr E0 ps B E F (snd f) H) E1 Hm Hc1) as [F1 [HF1 R1]].
      destruct (proj1 (IH _ B' E1 F1 Hs R1) E' HE Hc) as [F' [HF' R']].
      exists F'. split; [| exact R']. apply in_flat_map. exists f. split; [exact Hf |]. rewrite Hr, HF1. exact HF'.
    + intros F' HF. apply in_flat_map in HF as [f [Hf HF]].
      destruct (String.eqb (fst f) r) eqn:Hr; [| contradiction].
      destruct (match_pats F ps (snd f)) as [F1|] eqn:Hm; [| contradiction].
      destruct (proj2 (pats_corr E0 ps B E F (snd f) H) F1 Hm) as [E1 [HE1 R1]].
      destruct (proj2 (IH _ B' E1 F1 Hs R1) F' HF) as [E' [HE' R']].
      exists E'. split; [| exact R']. apply in_flat_map. exists f. split; [exact Hf |]. rewrite Hr, HE1. exact HE'.
  - destruct (forallb (fun x => mem x B) (pat_vars ps)) eqn:Hv; [| discriminate].
    assert (Hx : existsb (matches E r ps) d = existsb (matches F r ps) d).
    { apply existsb_ext_local. intros f. unfold matches. destruct (String.eqb (fst f) r); [cbn | reflexivity].
      assert (Hb : forall x, In x (pat_vars ps) -> lookup E x <> None /\ lookup E x = lookup F x).
      { intros x Hx. rewrite forallb_forall in Hv. pose proof (proj1 (mem_In x B) (Hv x Hx)) as Hv'.
        destruct (proj1 (H x) Hv') as [Hn He]. split; [exact Hn | symmetry; exact He]. }
      pose proof (match_pats_bound ps (snd f) E F Hb) as Bm.
      destruct (match_pats E ps (snd f)) eqn:M1, (match_pats F ps (snd f)) eqn:M2; try reflexivity; exfalso.
      - discriminate (proj2 Bm eq_refl).
      - discriminate (proj1 Bm eq_refl). }
    rewrite Hx. destruct (existsb (matches F r ps) d).
    + split; [intros ? [] | intros ? []].
    + exact (IH B B' E F Hs H).
  - destruct (negb (mem x B) && escoped B e) eqn:Hc; [| discriminate].
    apply andb_true_iff in Hc as [Hx He]. apply negb_true_iff in Hx.
    rewrite (eval_agree e B E F He (Rel_agree E0 B E F H)).
    destruct (eval F e) as [v|]; [| split; [intros ? [] | intros ? []]].
    assert (Hxn : ~ In x B) by (intros C; apply mem_In in C; congruence).
    exact (IH (x :: B) B' _ _ Hs (Rel_cons E0 B E F x v H Hxn)).
  - destruct (escoped B e) eqn:He; [| discriminate].
    rewrite (eval_agree e B E F He (Rel_agree E0 B E F H)).
    destruct (eval F e) as [[]|]; try (split; [intros ? [] | intros ? []]).
    destruct b; [exact (IH B B' E F Hs H) | split; [intros ? [] | intros ? []]].
  - destruct (negb (mem x B) && escoped B e) eqn:Hc; [| discriminate].
    apply andb_true_iff in Hc as [Hx He]. apply negb_true_iff in Hx.
    rewrite (eval_agree e B E F He (Rel_agree E0 B E F H)).
    destruct (eval F e) as [l|]; [| split; [intros ? [] | intros ? []]].
    assert (Hxn : ~ In x B) by (intros C; apply mem_In in C; congruence).
    split.
    + intros E' HE Hc. apply in_flat_map in HE as [v [Hv HE]].
      destruct (proj1 (IH (x :: B) B' _ _ Hs (Rel_cons E0 B E F x v H Hxn)) E' HE Hc) as [F' [HF' R']].
      exists F'. split; [apply in_flat_map; exists v; split; assumption | exact R'].
    + intros F' HF. apply in_flat_map in HF as [v [Hv HF]].
      destruct (proj2 (IH (x :: B) B' _ _ Hs (Rel_cons E0 B E F x v H Hxn)) F' HF) as [E' [HE' R']].
      exists E'. split; [apply in_flat_map; exists v; split; assumption | exact R'].
Qed.

Definition prod_eqdec_local : forall a b : string * value, {a = b} + {a <> b}.
Proof. decide equality; auto using string_dec, value_eq_dec. Defined.

Lemma existsb_false_local : forall {A} (f : A -> bool) (l : list A), existsb f l = false ->
  forall x, In x l -> f x = true -> False.
Proof. intros A f l H x Hx Hf. assert (existsb f l = true) by (apply existsb_exists; eauto). congruence. Qed.

(** ** Rechecking a candidate head *)

Definition hpat (e : expr) : pat := match e with EVar x => PVar x | EConst c _ => PConst c | _ => PWild end.

(** Does rule [r] derive [h] from [d]? The body is evaluated with the
    head's variables bound to [h]'s values. *)
Definition recheck (d : db) (r : rule) (h : fact) : bool :=
  String.eqb (fst h) (head r) &&
  match match_pats [] (map hpat (head_args r)) (snd h) with
  | Some E0 =>
      existsb (fun F => match eval_exprs F (head_args r) with Some vs => vals_eqb vs (snd h) | None => false end)
              (eval_body d (body r) E0)
  | None => false
  end.

(** Every variable of the body bound before it is used and none twice, and
    the head's arguments over the body's variables. *)
Definition rule_scoped (r : rule) : bool :=
  match bscoped [] (body r) with Some B => forallb (escoped B) (head_args r) | None => false end.

(** The rules maintained incrementally. A head argument may be computed
    (not a variable or a constant): a candidate head is then rechecked with
    the variables of the other arguments bound, and the computed ones
    compared. *)
Definition ivm_ok (r : rule) : bool :=
  match ragg r with None => true | Some _ => false end && rule_scoped r.

Lemma head_match : forall args E vs A, eval_exprs E args = Some vs ->
  (forall y u, lookup A y = Some u -> lookup E y = Some u) ->
  exists E0, match_pats A (map hpat args) vs = Some E0 /\ (forall y u, lookup E0 y = Some u -> lookup E y = Some u).
Proof.
  induction args as [|e args IH]; intros E vs A He HA.
  - cbn in He. injection He as <-. exists A. split; [reflexivity | exact HA].
  - cbn [eval_exprs] in He. destruct (eval E e) as [v|] eqn:Hv; [| discriminate].
    destruct (eval_exprs E args) as [vs'|] eqn:Hvs; [| discriminate]. injection He as <-.
    destruct e as [x | c t | | | | | | | | | | | | |]; cbn [map hpat match_pats];
      try exact (IH E vs' A Hvs HA).
    + cbn in Hv. destruct (lookup A x) as [u|] eqn:Ax.
      * rewrite (HA x u Ax) in Hv. injection Hv as ->.
        assert (Hvv : value_eqb v v = true) by (unfold value_eqb; destruct (value_eq_dec v v); congruence).
        rewrite Hvv. exact (IH E vs' A Hvs HA).
      * apply (IH E vs' ((x, v) :: A) Hvs). intros y u Hy. cbn in Hy.
        destruct (String.eqb y x) eqn:Eyx; [injection Hy as <-; apply String.eqb_eq in Eyx; subst y; exact Hv | exact (HA y u Hy)].
    + cbn in Hv. injection Hv as <-.
      assert (Hvv : value_eqb c c = true) by (unfold value_eqb; destruct (value_eq_dec c c); congruence).
      rewrite Hvv. exact (IH E vs' A Hvs HA).
Qed.

Lemma agree_sym : forall B E1 E2, agree B E1 E2 -> agree B E2 E1.
Proof. intros B E1 E2 H y Hy. symmetry. apply H, Hy. Qed.

Theorem recheck_iff : forall d r h, ivm_ok r = true ->
  (recheck d r h = true <-> In h (plain_of (eval_body d (body r) []) r)).
Proof.
  intros d r h Hok. unfold ivm_ok, rule_scoped in Hok. apply andb_true_iff in Hok as [Hagg Hsc].
  destruct (bscoped [] (body r)) as [B'|] eqn:Hb; [| discriminate].
  assert (R0 : forall E0, Rel E0 [] [] E0) by (intros E0 y; split; [intros [] | intros _; split; reflexivity]).
  unfold recheck, plain_of. split.
  - intros H. apply andb_true_iff in H as [Hh H]. apply String.eqb_eq in Hh.
    destruct (match_pats [] (map hpat (head_args r)) (snd h)) as [E0|] eqn:Hm; [| discriminate].
    apply existsb_exists in H as [F' [HF' Hv]].
    destruct (eval_exprs F' (head_args r)) as [vs|] eqn:Hvs; [| discriminate]. apply vals_eqb_iff in Hv. subst vs.
    destruct (proj2 (body_corr E0 d (body r) [] B' [] E0 Hb (R0 E0)) F' HF') as [E' [HE' R']].
    apply in_flat_map. exists E'. split; [exact HE' |].
    rewrite (eval_exprs_agree (head_args r) B' E' F' Hsc (Rel_agree E0 B' E' F' R')), Hvs.
    left. destruct h as [hr hv]. cbn in Hh |- *. rewrite Hh. reflexivity.
  - intros H. apply in_flat_map in H as [E' [HE' H]].
    destruct (eval_exprs E' (head_args r)) as [vs|] eqn:Hvs; [| contradiction].
    destruct H as [<- | []]. cbn [fst snd].
    rewrite String.eqb_refl. cbn.
    destruct (head_match (head_args r) E' vs [] Hvs (fun y u H => ltac:(discriminate H))) as [E0 [Hm H0]].
    rewrite Hm.
    assert (Hc : compat E0 E') by (intros y u Hy _; apply H0, Hy).
    destruct (proj1 (body_corr E0 d (body r) [] B' [] E0 Hb (R0 E0)) E' HE' Hc) as [F' [HF' R']].
    apply existsb_exists. exists F'. split; [exact HF' |].
    rewrite <- (eval_exprs_agree (head_args r) B' E' F' Hsc (Rel_agree E0 B' E' F' R')), Hvs.
    apply vals_eqb_iff. reflexivity.
Qed.

(** ** The new output from the old one *)

(** The heads found with each atom on a changed relation reading the
    changed facts. *)
Definition cand_rule (U dl : db) (ch : list rel) (r : rule) : db :=
  flat_map (fun k => match nth_error (body r) k with
                     | Some (LPos x _) | Some (LNeg x _) =>
                         if mem x ch then plain_of (evd U dl (Some k) (body r) []) r else []
                     | _ => []
                     end) (seq 0 (length (body r))).

Definition cands (U dl : db) (ch : list rel) (rs : list rule) : db := flat_map (cand_rule U dl ch) rs.

(** Any list of candidates that contains the head of every derivation that
    holds over one database and not the other will do. *)
Definition cand_ok (dold dnew : db) (rs : list rule) (C : db) : Prop :=
  forall r E' vs, In r rs -> eval_exprs E' (head_args r) = Some vs ->
    (In E' (eval_body dold (body r) []) /\ ~ In E' (eval_body dnew (body r) [])) \/
    (In E' (eval_body dnew (body r) []) /\ ~ In E' (eval_body dold (body r) [])) ->
    In (head r, vs) C.

Definition ivm_out_c (dnew : db) (rs : list rule) (O C : db) : db :=
  filter (fun h => negb (existsb (fact_eqb h) C)) O ++ filter (fun h => existsb (fun r => recheck dnew r h) rs) C.

Definition ivm_out (dnew U dl : db) (ch : list rel) (rs : list rule) (O : db) : db :=
  ivm_out_c dnew rs O (cands U dl ch rs).

Lemma rule_out_plain : forall d r f, ragg r = None ->
  (In f (rule_out d r) <-> In f (plain_of (eval_body d (body r) []) r)).
Proof.
  intros d r f Hagg. rewrite rule_out_iff, (plain_rule_iff d r f Hagg). unfold plain_of. rewrite in_flat_map. tauto.
Qed.

Lemma fact_eqb_iff : forall a b, fact_eqb a b = true <-> a = b.
Proof. intros a b. unfold fact_eqb. destruct (fact_eq_dec a b); split; congruence. Qed.

(** A derivation's head, when that derivation holds in one database and not
    in the other, is a candidate. *)
Lemma cand_complete : forall (d1 d2 U dl : db) ch r E' vs,
  (forall f, In f d1 -> In f U) -> (forall f, In f d1 -> ~ In f d2 -> In f dl) ->
  (forall f, In f d2 -> ~ In f d1 -> In f dl) -> (forall f, In f dl -> In (fst f) ch) ->
  In E' (eval_body d1 (body r) []) -> ~ In E' (eval_body d2 (body r) []) ->
  eval_exprs E' (head_args r) = Some vs -> In (head r, vs) (cand_rule U dl ch r).
Proof.
  intros d1 d2 U dl ch r E' vs HU H12 H21 Hch H1 H2 Hvs.
  destruct (evd_superset (body r) d1 d2 U dl [] E' HU H12 H21 H1 H2) as [k [[x [ps [Hn [f [Hf Hx]]]]] Hin]].
  unfold cand_rule. apply in_flat_map. exists k.
  assert (Hk : k < length (body r)).
  { destruct Hn as [Hn | Hn]; apply nth_error_Some; congruence. }
  split; [apply in_seq; lia |].
  assert (Hm : mem x ch = true) by (apply mem_In; rewrite <- Hx; apply Hch, Hf).
  assert (Hp : In (head r, vs) (plain_of (evd U dl (Some k) (body r) []) r)).
  { unfold plain_of. apply in_flat_map. exists E'. split; [exact Hin |]. rewrite Hvs. left. reflexivity. }
  destruct Hn as [Hn | Hn]; rewrite Hn, Hm; exact Hp.
Qed.

Lemma cands_ok : forall rs (dold dnew U dl : db) ch,
  (forall f, In f dold -> In f U) -> (forall f, In f dnew -> In f U) ->
  (forall f, In f dold -> ~ In f dnew -> In f dl) -> (forall f, In f dnew -> ~ In f dold -> In f dl) ->
  (forall f, In f dl -> In (fst f) ch) -> cand_ok dold dnew rs (cands U dl ch rs).
Proof.
  intros rs dold dnew U dl ch HUo HUn Hon Hno Hch r E' vs Hr Hvs H.
  unfold cands. rewrite ?first2_E_eq, ?first2M_eq in *. apply in_flat_map. exists r. split; [exact Hr |].
  destruct H as [[H1 H2] | [H1 H2]].
  - exact (cand_complete dold dnew U dl ch r E' vs HUo Hon Hno Hch H1 H2 Hvs).
  - exact (cand_complete dnew dold U dl ch r E' vs HUn Hno Hon Hch H1 H2 Hvs).
Qed.

(** Delete and rederive, with any complete candidates: exactly the rules'
    output on the new database. *)
Theorem ivm_spec_c : forall rs (dold dnew : db) O C,
  forallb ivm_ok rs = true -> cand_ok dold dnew rs C ->
  (forall f, In f O <-> In f (flat_map (rule_out dold) rs)) ->
  forall f, In f (ivm_out_c dnew rs O C) <-> In f (flat_map (rule_out dnew) rs).
Proof.
  intros rs dold dnew O C Hok HC HO f.
  assert (Hagg : forall r, In r rs -> ragg r = None).
  { intros r Hr. rewrite forallb_forall in Hok. specialize (Hok r Hr). unfold ivm_ok in Hok.
    destruct (ragg r); [discriminate | reflexivity]. }
  assert (Hokr : forall r, In r rs -> ivm_ok r = true) by (rewrite forallb_forall in Hok; exact Hok).
  unfold ivm_out_c. rewrite in_app_iff, !filter_In, in_flat_map. split.
  - intros [[Hf Hn] | [Hc Hr]].
    + apply HO in Hf. apply in_flat_map in Hf as [r [Hr Hf]]. exists r. split; [exact Hr |].
      apply (rule_out_plain dnew r f (Hagg r Hr)). apply (rule_out_plain dold r f (Hagg r Hr)) in Hf.
      unfold plain_of in *. apply in_flat_map in Hf as [E' [HE' Hf]].
      destruct (eval_exprs E' (head_args r)) as [vs|] eqn:Hvs; [| contradiction]. destruct Hf as [<- | []].
      apply in_flat_map. exists E'. rewrite Hvs. split; [| left; reflexivity].
      destruct (in_dec (list_eq_dec prod_eqdec_local) E' (eval_body dnew (body r) [])) as [Hin | Hin]; [exact Hin |].
      exfalso. apply negb_true_iff in Hn. apply (existsb_false_local _ _ Hn (head r, vs)).
      * exact (HC r E' vs Hr Hvs (or_introl (conj HE' Hin))).
      * apply fact_eqb_iff. reflexivity.
    + apply existsb_exists in Hr as [r [Hr Hrc]]. exists r. split; [exact Hr |].
      apply (rule_out_plain dnew r f (Hagg r Hr)). apply (recheck_iff dnew r f (Hokr r Hr)), Hrc.
  - intros [r [Hr Hf]].
    apply (rule_out_plain dnew r f (Hagg r Hr)) in Hf.
    destruct (existsb (fact_eqb f) C) eqn:Hc.
    + right. split.
      * apply existsb_exists in Hc as [g [Hg Hfg]]. apply fact_eqb_iff in Hfg. subst g. exact Hg.
      * apply existsb_exists. exists r. split; [exact Hr |]. apply (recheck_iff dnew r f (Hokr r Hr)), Hf.
    + left. split; [| reflexivity]. apply HO. apply in_flat_map. exists r. split; [exact Hr |].
      apply (rule_out_plain dold r f (Hagg r Hr)).
      unfold plain_of in *. apply in_flat_map in Hf as [E' [HE' Hf]].
      destruct (eval_exprs E' (head_args r)) as [vs|] eqn:Hvs; [| contradiction]. destruct Hf as [<- | []].
      apply in_flat_map. exists E'. rewrite Hvs. split; [| left; reflexivity].
      destruct (in_dec (list_eq_dec prod_eqdec_local) E' (eval_body dold (body r) [])) as [Hin | Hin]; [exact Hin |].
      exfalso. apply (existsb_false_local _ _ Hc (head r, vs)).
      * exact (HC r E' vs Hr Hvs (or_intror (conj HE' Hin))).
      * apply fact_eqb_iff. reflexivity.
Qed.

Theorem ivm_spec : forall rs (dold dnew U dl : db) ch O,
  forallb ivm_ok rs = true ->
  (forall f, In f dold -> In f U) -> (forall f, In f dnew -> In f U) ->
  (forall f, In f dold -> ~ In f dnew -> In f dl) -> (forall f, In f dnew -> ~ In f dold -> In f dl) ->
  (forall f, In f dl -> In (fst f) ch) ->
  (forall f, In f O <-> In f (flat_map (rule_out dold) rs)) ->
  forall f, In f (ivm_out dnew U dl ch rs O) <-> In f (flat_map (rule_out dnew) rs).
Proof.
  intros rs dold dnew U dl ch O Hok HUo HUn Hon Hno Hch HO. apply (ivm_spec_c rs dold dnew O); [exact Hok | | exact HO].
  apply cands_ok; assumption.
Qed.

(** ** On relation maps *)

(** [evd] with the atoms other than the delta one reading candidates from a
    function (an index, two maps, ...). *)
Fixpoint evd_c (cU : env -> rel -> list pat -> list fact) (dl : db) (i : option nat) (ls : list literal) (E : env)
    : list env :=
  let nx := match i with Some (S k) => Some k | _ => None end in
  match ls with
  | [] => [E]
  | l :: ls' =>
      match l with
      | LPos r ps =>
          flat_map (fun f =>
            if String.eqb (fst f) r then
              match match_pats E ps (snd f) with
              | Some E' => evd_c cU dl nx ls' E'
              | None => []
              end
            else []) (match i with Some 0 => dl | _ => cU E r ps end)
      | LNeg r ps =>
          match i with
          | Some 0 => if existsb (matches E r ps) dl then evd_c cU dl None ls' E else []
          | _ => evd_c cU dl nx ls' E
          end
      | LBind x e =>
          match eval E e with
          | Some v => evd_c cU dl nx ls' ((x, v) :: E)
          | None => []
          end
      | LGuard e =>
          match eval E e with
          | Some (VBool true) => evd_c cU dl nx ls' E
          | _ => []
          end
      | LIn x e =>
          match eval E e with
          | Some l => flat_map (fun v => evd_c cU dl nx ls' ((x, v) :: E)) (elems l)
          | None => []
          end
      end
  end.

(** Candidates that, for the relations [Q] accepts, contain every fact of
    [U] an atom matches, and only facts of [U]. *)
Definition srcs_ok (Q : rel -> Prop) (cU : env -> rel -> list pat -> list fact) (U : db) : Prop :=
  (forall E r ps f, Q r -> In f (cU E r ps) -> In f U) /\
  (forall E r ps f E1, Q r -> In f U -> fst f = r -> match_pats E ps (snd f) = Some E1 -> In f (cU E r ps)).

Lemma fm_iff : forall (S1 S2 : list fact) r ps E (g1 g2 : env -> list env) E',
  (forall f, In f S1 -> In f S2) ->
  (forall f E1, In f S2 -> fst f = r -> match_pats E ps (snd f) = Some E1 -> In f S1) ->
  (forall E1, In E' (g1 E1) <-> In E' (g2 E1)) ->
  (In E' (flat_map (fun f => if String.eqb (fst f) r then
                               match match_pats E ps (snd f) with Some E1 => g1 E1 | None => [] end else []) S1)
   <-> In E' (flat_map (fun f => if String.eqb (fst f) r then
                               match match_pats E ps (snd f) with Some E1 => g2 E1 | None => [] end else []) S2)).
Proof.
  intros S1 S2 r ps E g1 g2 E' H12 H21 Hg. rewrite !in_flat_map. split; intros [f [Hf H]].
  - exists f. split; [apply H12, Hf |]. destruct (String.eqb (fst f) r); [| contradiction].
    destruct (match_pats E ps (snd f)); [apply Hg, H | contradiction].
  - exists f. destruct (String.eqb (fst f) r) eqn:Hr; [| contradiction].
    destruct (match_pats E ps (snd f)) as [E1|] eqn:Hm; [| contradiction].
    split; [exact (H21 f E1 Hf (proj1 (String.eqb_eq _ _) Hr) Hm) | apply Hg, H].
Qed.

Lemma evd_c_iff : forall Q cU U dl ls i E E', srcs_ok Q cU U -> (forall r, In r (body_rels ls) -> Q r) ->
  (In E' (evd_c cU dl i ls E) <-> In E' (evd U dl i ls E)).
Proof.
  intros Q cU U dl ls. induction ls as [|l ls IH]; intros i E E' Hok HQ; [cbn; tauto |].
  pose proof Hok as [Hs Hc].
  destruct l as [r ps | r ps | x e | e | x e]; cbn [evd_c evd body_rels] in *.
  - assert (HQr : Q r) by (apply HQ; left; reflexivity).
    assert (HQ' : forall r', In r' (body_rels ls) -> Q r') by (intros r' Hr'; apply HQ; right; exact Hr').
    destruct i as [[|k]|]; apply fm_iff; try (intros; apply IH; assumption); auto.
    + intros f Hf. exact (Hs E r ps f HQr Hf).
    + intros f E1 Hf Hr Hm. exact (Hc E r ps f E1 HQr Hf Hr Hm).
    + intros f Hf. exact (Hs E r ps f HQr Hf).
    + intros f E1 Hf Hr Hm. exact (Hc E r ps f E1 HQr Hf Hr Hm).
  - assert (HQ' : forall r', In r' (body_rels ls) -> Q r') by (intros r' Hr'; apply HQ; right; exact Hr').
    destruct i as [[|k]|].
    + destruct (existsb _ _); [apply IH; assumption | tauto].
    + apply IH; assumption.
    + apply IH; assumption.
  - destruct (eval E e); [apply IH; assumption | tauto].
  - destruct (eval E e) as [[]|]; try tauto. destruct b; [apply IH; assumption | tauto].
  - destruct (eval E e) as [l|]; [| tauto]. rewrite !in_flat_map.
    split; intros [v [Hv H]]; exists v; split; try exact Hv; apply (IH _ _ _ Hok HQ); exact H.
Qed.

(** *** Candidates from two relation maps *)

Definition cands_rm (M : rmap) (E : env) (r : rel) (ps : list pat) : list fact :=
  match ps with
  | p0 :: _ => match bound_val E p0 with Some v => rm_first M (VPair (VStr r) v) | None => rm_get M (VStr r) end
  | [] => rm_get M (VStr r)
  end.

Definition cU2 (P m : rmap) (E : env) (r : rel) (ps : list pat) : list fact := cands_rm P E r ps ++ cands_rm m E r ps.

Lemma cands_rm_sound : forall M E r ps f, rm_wf M -> In f (cands_rm M E r ps) -> In f (rm_get M (VStr r)).
Proof.
  intros M E r ps f W H. unfold cands_rm in H. destruct ps as [|p0 ps]; [exact H |].
  destruct (bound_val E p0) as [v|]; [| exact H]. apply (rm_first_spec M r v f W) in H. apply H.
Qed.

Lemma match_first_val : forall E p0 ps vs E1 v, match_pats E (p0 :: ps) vs = Some E1 -> bound_val E p0 = Some v ->
  exists w ws, vs = w :: ws /\ w = v.
Proof.
  intros E p0 ps vs E1 v Hm Hb. destruct vs as [|w ws]; [destruct p0; discriminate |]. exists w, ws. split; [reflexivity |].
  destruct p0 as [x | | c]; cbn in Hm, Hb; try discriminate.
  - rewrite Hb in Hm. destruct (value_eqb v w) eqn:Ev; [| discriminate]. apply value_eqb_eq in Ev. congruence.
  - injection Hb as <-. destruct (value_eqb c w) eqn:Ev; [| discriminate]. apply value_eqb_eq in Ev. congruence.
Qed.

Lemma cands_rm_complete : forall M E r ps f E1, rm_wf M -> In f (rm_get M (VStr r)) -> fst f = r ->
  match_pats E ps (snd f) = Some E1 -> In f (cands_rm M E r ps).
Proof.
  intros M E r ps f E1 W Hf Hr Hm. unfold cands_rm. destruct ps as [|p0 ps]; [exact Hf |].
  destruct (bound_val E p0) as [v|] eqn:Hb; [| exact Hf].
  destruct (match_first_val E p0 ps (snd f) E1 v Hm Hb) as [w [ws [Hs <-]]].
  apply (rm_first_spec M r w f W). split; [exact Hf |].
  destruct f as [fr fvs]. cbn in Hs, Hr. subst fr fvs. reflexivity.
Qed.

Lemma cU2_ok : forall (Q : rel -> Prop) P m dold dnew, rm_wf P -> rm_wf m ->
  agree_on Q P dold -> agree_on Q m dnew -> srcs_ok Q (cU2 P m) (dold ++ dnew).
Proof.
  intros Q P m dold dnew WP Wm AP Am. split.
  - intros E r ps f HQ H. unfold cU2 in H. apply in_app_iff in H. apply in_app_iff.
    destruct H as [H | H]; [left; apply (AP r f HQ), (cands_rm_sound P E r ps f WP H) |
                             right; apply (Am r f HQ), (cands_rm_sound m E r ps f Wm H)].
  - intros E r ps f E1 HQ Hf Hr Hm. unfold cU2. apply in_app_iff. apply in_app_iff in Hf. destruct Hf as [Hf | Hf].
    + left. apply (cands_rm_complete P E r ps f E1 WP); [apply (AP r f HQ); auto | exact Hr | exact Hm].
    + right. apply (cands_rm_complete m E r ps f E1 Wm); [apply (Am r f HQ); auto | exact Hr | exact Hm].
Qed.

(** *** Lookups by the columns that are bound

    An atom whose patterns have several positions bound is looked up
    through an index by those columns when the map has one ([sp_index]
    builds those [rules_cix] names), else as before. *)

Fixpoint bound_cols (E : env) (ps : list pat) (i : nat) : list nat * list value :=
  match ps with
  | [] => ([], [])
  | p :: ps' =>
      let bc := bound_cols E ps' (S i) in
      match bound_val E p with Some v => (i :: fst bc, v :: snd bc) | None => bc end
  end.

Definition cands_c (M : rmap) (E : env) (r : rel) (ps : list pat) : list fact :=
  let bc := bound_cols E ps 0 in
  let n := Nat.min 2 (prefix_len (fst bc) 0) in
  let cs := firstn n (fst bc) in
  if cols_worth cs && rm_has_cols M r cs then rm_cols M r cs (firstn n (snd bc))
  else cands_rm M E r ps.

(** A pattern matching [vs] (from an environment that extends [E]) has
    [vs]'s values at the positions [E] binds. *)
Lemma bound_cols_vals : forall ps vs E E' E1 pre,
  (forall y v, lookup E y = Some v -> lookup E' y = Some v) ->
  match_pats E' ps vs = Some E1 ->
  map (fun j => nth j (pre ++ vs) VUnit) (fst (bound_cols E ps (length pre))) = snd (bound_cols E ps (length pre)).
Proof.
  induction ps as [|p ps IH]; intros vs E E' E1 pre HE Hm; [reflexivity |].
  destruct vs as [|v vs]; [destruct p; discriminate |].
  cbn [bound_cols].
  assert (Hrest : forall E'', (forall y w, lookup E y = Some w -> lookup E'' y = Some w) ->
            match_pats E'' ps vs = Some E1 ->
            map (fun j => nth j (pre ++ v :: vs) VUnit) (fst (bound_cols E ps (S (length pre)))) =
            snd (bound_cols E ps (S (length pre)))).
  { intros E'' HE'' Hm''. replace (pre ++ v :: vs) with ((pre ++ [v]) ++ vs) by (rewrite <- app_assoc; reflexivity).
    replace (S (length pre)) with (length (pre ++ [v])) by (rewrite length_app; cbn; lia).
    apply (IH vs E E'' E1 (pre ++ [v]) HE'' Hm''). }
  destruct p as [x | | c]; cbn [match_pats bound_val] in *.
  - destruct (lookup E x) as [w|] eqn:Ex.
    + rewrite (HE x w Ex) in Hm. destruct (value_eqb w v) eqn:Ew; [| discriminate]. apply value_eqb_eq in Ew. subst w.
      cbn [fst snd map]. rewrite nth_middle. f_equal. apply (Hrest E'); assumption.
    + destruct (lookup E' x) as [w|] eqn:E'x.
      * destruct (value_eqb w v); [| discriminate]. apply (Hrest E'); assumption.
      * apply (Hrest ((x, v) :: E')); [| exact Hm].
        intros y u Hy. cbn. destruct (String.eqb y x) eqn:Eyx; [| apply HE, Hy].
        apply String.eqb_eq in Eyx. subst y. rewrite Ex in Hy. discriminate.
  - apply (Hrest E'); assumption.
  - destruct (value_eqb c v) eqn:Ec; [| discriminate]. apply value_eqb_eq in Ec. subst c.
    cbn [fst snd map]. rewrite nth_middle. f_equal. apply (Hrest E'); assumption.
Qed.

Lemma cands_c_sound : forall M E r ps f, rm_wf M -> In f (cands_c M E r ps) -> In f (rm_get M (VStr r)).
Proof.
  intros M E r ps f W H. unfold cands_c in H.
  destruct (cols_worth _ && rm_has_cols _ _ _); [apply (rm_cols_spec M r _ _ f W) in H; apply H |].
  exact (cands_rm_sound M E r ps f W H).
Qed.

Lemma cands_c_complete : forall M E r ps f E1, rm_wf M -> In f (rm_get M (VStr r)) -> fst f = r ->
  match_pats E ps (snd f) = Some E1 -> In f (cands_c M E r ps).
Proof.
  intros M E r ps f E1 W Hf Hr Hm. unfold cands_c.
  destruct (cols_worth _ && rm_has_cols _ _ _); [| exact (cands_rm_complete M E r ps f E1 W Hf Hr Hm)].
  apply (rm_cols_spec M r _ _ f W). split; [exact Hf |].
  unfold cols_key. rewrite Hr. f_equal. f_equal.
  rewrite <- firstn_map. f_equal.
  apply (bound_cols_vals ps (snd f) E E E1 [] (fun y v H => H) Hm).
Qed.

(** Candidates from the new map, and the changed facts: every fact of the
    old database a pattern matches is in the new one or among them. *)
Definition cUd (M Ml : rmap) (E : env) (r : rel) (ps : list pat) : list fact :=
  cands_c M E r ps ++ cands_c Ml E r ps.

(** The changed facts, by relation and first key. *)
Definition dl_map (dl : db) (chs : list rel) : rmap := rm_index chs (build_rmap dl).

Lemma dl_map_ok : forall dl chs, rm_ok (dl_map dl chs) dl.
Proof. intros dl chs. unfold dl_map. apply rm_index_ok, build_rmap_ok. Qed.

Lemma cUd_ok : forall (Q : rel -> Prop) M Ml (dold dnew dl : db), rm_wf M -> agree_on Q M dnew -> rm_ok Ml dl ->
  (forall f, In f dl -> In f dold \/ In f dnew) ->
  (forall f, In f dold -> ~ In f dnew -> Q (fst f) -> In f dl) ->
  srcs_ok Q (cUd M Ml) (dold ++ dnew).
Proof.
  intros Q M Ml dold dnew dl W A [Wl Al] Hdl Hon. split.
  - intros E r ps f HQ H. unfold cUd in H. apply in_app_iff in H as [H | H]; apply in_app_iff.
    + right. apply (A r f HQ), (cands_c_sound M E r ps f W H).
    + apply (cands_c_sound Ml E r ps f Wl), Al in H as [H _]. destruct (Hdl f H); auto.
  - intros E r ps f E1 HQ Hf Hr Hm. unfold cUd. apply in_app_iff.
    destruct (in_dec fact_eq_dec f dnew) as [Hn | Hn].
    + left. apply (cands_c_complete M E r ps f E1 W); [apply (A r f HQ); auto | exact Hr | exact Hm].
    + right. apply in_app_iff in Hf as [Hf | Hf]; [| contradiction].
      apply (cands_c_complete Ml E r ps f E1 Wl); [| exact Hr | exact Hm].
      apply Al. split; [apply Hon; [exact Hf | exact Hn | rewrite Hr; exact HQ] | exact Hr].
Qed.

(** A body evaluated with each atom's candidates from [cS]. *)
Fixpoint eval_body_c (cS : env -> rel -> list pat -> list fact) (ls : list literal) (E : env) : list env :=
  match ls with
  | [] => [E]
  | l :: ls' =>
      match l with
      | LPos r ps =>
          flat_map (fun f =>
            if String.eqb (fst f) r then
              match match_pats E ps (snd f) with
              | Some E' => eval_body_c cS ls' E'
              | None => []
              end
            else []) (cS E r ps)
      | LNeg r ps => if existsb (matches E r ps) (cS E r ps) then [] else eval_body_c cS ls' E
      | LBind x e =>
          match eval E e with
          | Some v => eval_body_c cS ls' ((x, v) :: E)
          | None => []
          end
      | LGuard e =>
          match eval E e with
          | Some (VBool true) => eval_body_c cS ls' E
          | _ => []
          end
      | LIn x e =>
          match eval E e with
          | Some l => flat_map (fun v => eval_body_c cS ls' ((x, v) :: E)) (elems l)
          | None => []
          end
      end
  end.

Lemma eval_body_c_iff : forall Q cS d ls E E', srcs_ok Q cS d -> (forall r, In r (body_rels ls) -> Q r) ->
  (In E' (eval_body_c cS ls E) <-> In E' (eval_body d ls E)).
Proof.
  intros Q cS d ls. induction ls as [|l ls IH]; intros E E' Hok HQ; [cbn; tauto |].
  pose proof Hok as [Hs Hc].
  destruct l as [r ps | r ps | x e | e | x e]; cbn [eval_body_c eval_body body_rels] in *.
  - assert (HQr : Q r) by (apply HQ; left; reflexivity).
    assert (HQ' : forall r', In r' (body_rels ls) -> Q r') by (intros r' Hr'; apply HQ; right; exact Hr').
    apply fm_iff.
    + intros f Hf. exact (Hs E r ps f HQr Hf).
    + intros f E1 Hf Hr Hm. exact (Hc E r ps f E1 HQr Hf Hr Hm).
    + intros E1. apply IH; assumption.
  - assert (HQr : Q r) by (apply HQ; left; reflexivity).
    assert (HQ' : forall r', In r' (body_rels ls) -> Q r') by (intros r' Hr'; apply HQ; right; exact Hr').
    assert (Hx : existsb (matches E r ps) (cS E r ps) = existsb (matches E r ps) d).
    { apply Bool.eq_iff_eq_true. rewrite !existsb_exists. split; intros [f [Hf Hm]]; exists f.
      - split; [exact (Hs E r ps f HQr Hf) | exact Hm].
      - split; [| exact Hm]. unfold matches in Hm. apply andb_true_iff in Hm as [Hr Hm].
        destruct (match_pats E ps (snd f)) as [E1|] eqn:Hmp; [| discriminate].
        exact (Hc E r ps f E1 HQr Hf (proj1 (String.eqb_eq _ _) Hr) Hmp). }
    rewrite Hx. destruct (existsb _ d); [tauto | apply IH; assumption].
  - destruct (eval E e); [apply IH; assumption | tauto].
  - destruct (eval E e) as [[]|]; try tauto. destruct b; [apply IH; assumption | tauto].
  - destruct (eval E e) as [l|]; [| tauto]. rewrite !in_flat_map.
    split; intros [v [Hv H]]; exists v; split; try exact Hv; apply (IH _ _ Hok HQ); exact H.
Qed.

(** The map's own candidates are right about a database it agrees with. *)
Lemma cands_c_ok : forall (Q : rel -> Prop) M d, rm_wf M -> agree_on Q M d ->
  srcs_ok Q (cands_c M) d.
Proof.
  intros Q M d W A. split.
  - intros E r ps f HQ H. apply (A r f HQ), (cands_c_sound M E r ps f W H).
  - intros E r ps f E1 HQ Hf Hr Hm. apply (cands_c_complete M E r ps f E1 W); [apply (A r f HQ); auto | exact Hr | exact Hm].
Qed.

Lemma ex_iff_local : forall {A} (P Q : A -> Prop), (forall x, P x <-> Q x) -> ((exists x, P x) <-> (exists x, Q x)).
Proof. intros A P Q H. split; intros [x Hx]; exists x; apply H, Hx. Qed.

Lemma filter_ext_in_local : forall {A} (f g : A -> bool) (l : list A), (forall x, In x l -> f x = g x) -> filter f l = filter g l.
Proof.
  intros A f g l H. induction l as [|x l IH]; [reflexivity |]. cbn. rewrite H by (left; reflexivity).
  rewrite IH by (intros y Hy; apply H; right; exact Hy). reflexivity.
Qed.

Lemma existsb_ext_in_local : forall {A} (f g : A -> bool) (l : list A), (forall x, In x l -> f x = g x) -> existsb f l = existsb g l.
Proof.
  intros A f g l H. induction l as [|x l IH]; [reflexivity |]. cbn. rewrite H by (left; reflexivity).
  rewrite IH by (intros y Hy; apply H; right; exact Hy). reflexivity.
Qed.

(** *** Delete and rederive on relation maps

    [P] holds the previous database, [m] the new one; [chs] are the
    relations (of those the rules read) whose facts may differ. *)

Definition dl_of (P m : rmap) (chs : list rel) : db :=
  flat_map (fun x => let o := norm (rm_get P (VStr x)) in let n := norm (rm_get m (VStr x)) in
                     fresh o n ++ fresh n o) chs.

(** One relation's part of [dl_of]. *)
Definition dl1 (P m : rmap) (x : rel) : db :=
  let o := norm (rm_get P (VStr x)) in let n := norm (rm_get m (VStr x)) in fresh o n ++ fresh n o.

Lemma dl_of_dl1 : forall P m chs, dl_of P m chs = flat_map (dl1 P m) chs.
Proof. reflexivity. Qed.

Definition recheck_m (m : rmap) (r : rule) (h : fact) : bool :=
  String.eqb (fst h) (head r) &&
  match match_pats [] (map hpat (head_args r)) (snd h) with
  | Some E0 =>
      existsb (fun F => match eval_exprs F (head_args r) with Some vs => vals_eqb vs (snd h) | None => false end)
              (eval_body_c (cands_c m) (body r) E0)
  | None => false
  end.

Lemma existsb_In_ext : forall {A} (g : A -> bool) l1 l2, (forall x, In x l1 <-> In x l2) -> existsb g l1 = existsb g l2.
Proof.
  intros A g l1 l2 H. destruct (existsb g l1) eqn:E1; destruct (existsb g l2) eqn:E2; auto.
  - apply existsb_exists in E1 as [x [Hx Hg]]. assert (existsb g l2 = true) by (apply existsb_exists; exists x; split; [apply H, Hx | exact Hg]). congruence.
  - apply existsb_exists in E2 as [x [Hx Hg]]. assert (existsb g l1 = true) by (apply existsb_exists; exists x; split; [apply H, Hx | exact Hg]). congruence.
Qed.

Lemma recheck_m_eq : forall m (qs : list rel) d r h, rm_wf m -> agree_on (fun x => In x qs) m d ->
  (forall x, In x (body_rels (body r)) -> In x qs) -> recheck_m m r h = recheck d r h.
Proof.
  intros m qs d r h W A Hq. unfold recheck_m, recheck. f_equal.
  destruct (match_pats [] (map hpat (head_args r)) (snd h)) as [E0|]; [| reflexivity].
  apply existsb_In_ext. intros F.
  apply (eval_body_c_iff (fun x => In x qs)); [apply cands_c_ok; assumption | exact Hq].
Qed.



(** *** Seeded candidates

    Evaluating the body from the empty environment with one atom reading
    the changed facts scans the atoms before it in full. Instead, each
    changed fact the delta atom matches seeds the evaluation: its pattern's
    variables are bound first ([match_pats []]), so the atoms before it are
    looked up by their bound first arguments. A body solution found the
    plain way is found from its seed too ([evd_corr], [evd_seed]). *)

Lemma evd_keeps : forall U dl ls i B B' E E', bscoped B ls = Some B' ->
  (forall y, lookup E y <> None -> In y B) -> In E' (evd U dl i ls E) ->
  forall y v, lookup E y = Some v -> lookup E' y = Some v.
Proof.
  intros U dl. induction ls as [|l ls IH]; intros i B B' E E' Hs HB H y v Hy.
  { cbn in H. destruct H as [<- | []]. exact Hy. }
  destruct l as [r ps | r ps | x e | e | x e]; cbn [bscoped evd] in *.
  - apply in_flat_map in H as [f [_ H]]. destruct (String.eqb (fst f) r); [| contradiction].
    destruct (match_pats E ps (snd f)) as [E1|] eqn:Hm; [| contradiction].
    eapply (IH _ _ B' E1 E' Hs); [| exact H | exact (match_pats_ext ps (snd f) E E1 Hm y v Hy)].
    intros z Hz. apply in_app_iff.
    destruct (match_pats_dom ps (snd f) E E1 z Hm Hz) as [Hz' | Hz']; [right; apply HB, Hz' | left; exact Hz'].
  - destruct (forallb _ _); [| discriminate].
    destruct i as [[|k]|]; [destruct (existsb _ _); [| contradiction] | |]; eapply IH; eassumption.
  - destruct (negb (mem x B) && escoped B e) eqn:Hc; [| discriminate].
    apply andb_true_iff in Hc as [Hx _]. apply negb_true_iff in Hx.
    destruct (eval E e) as [w|]; [| contradiction].
    eapply (IH _ _ B' _ E' Hs); [| exact H |].
    + intros z Hz. cbn in Hz. destruct (String.eqb z x) eqn:Ezx; [left; symmetry; apply String.eqb_eq, Ezx | right; apply HB, Hz].
    + cbn. destruct (String.eqb y x) eqn:Eyx; [| exact Hy].
      apply String.eqb_eq in Eyx. subst y. exfalso.
      assert (In x B) by (apply HB; congruence). apply mem_In in H0. congruence.
  - destruct (escoped B e); [| discriminate].
    destruct (eval E e) as [[]|]; try contradiction. destruct b; [eapply IH; eassumption | contradiction].
  - destruct (negb (mem x B) && escoped B e) eqn:Hc; [| discriminate].
    apply andb_true_iff in Hc as [Hx _]. apply negb_true_iff in Hx.
    destruct (eval E e) as [l|]; [| contradiction]. apply in_flat_map in H as [w [_ H]].
    eapply (IH _ _ B' _ E' Hs); [| exact H |].
    + intros z Hz. cbn in Hz. destruct (String.eqb z x) eqn:Ezx; [left; symmetry; apply String.eqb_eq, Ezx | right; apply HB, Hz].
    + cbn. destruct (String.eqb y x) eqn:Eyx; [| exact Hy].
      apply String.eqb_eq in Eyx. subst y. exfalso.
      assert (In x B) by (apply HB; congruence). apply mem_In in H0. congruence.
Qed.

(** A solution from the empty environment, paired with one from a seed. *)
Lemma evd_corr : forall E0 U dl ls i B B' E F E', bscoped B ls = Some B' -> Rel E0 B E F ->
  In E' (evd U dl i ls E) -> compat E0 E' -> exists F', In F' (evd U dl i ls F) /\ Rel E0 B' E' F'.
Proof.
  intros E0 U dl. induction ls as [|l ls IH]; intros i B B' E F E' Hs H HE Hc.
  { cbn in Hs, HE |- *. injection Hs as <-. destruct HE as [<- | []]. exists F. split; [left; reflexivity | exact H]. }
  destruct l as [r ps | r ps | x e | e | x e]; cbn [bscoped evd] in *.
  - apply in_flat_map in HE as [f [Hf HE]].
    destruct (String.eqb (fst f) r) eqn:Hr; [| contradiction].
    destruct (match_pats E ps (snd f)) as [E1|] eqn:Hm; [| contradiction].
    assert (Hdom1 : forall y, lookup E1 y <> None -> In y (pat_vars ps ++ B)).
    { intros y Hy. apply in_app_iff. destruct (match_pats_dom ps (snd f) E E1 y Hm Hy) as [Hy' | Hy'];
        [right; apply (Rel_dom E0 B E F H y Hy') | left; exact Hy']. }
    pose proof (compat_keep E0 E1 E' Hc (evd_keeps U dl ls _ _ B' E1 E' Hs Hdom1 HE)) as Hc1.
    destruct (proj1 (pats_corr E0 ps B E F (snd f) H) E1 Hm Hc1) as [F1 [HF1 R1]].
    destruct (IH _ _ B' E1 F1 E' Hs R1 HE Hc) as [F' [HF' R']].
    exists F'. split; [| exact R']. apply in_flat_map. exists f. split; [exact Hf |]. rewrite Hr, HF1. exact HF'.
  - destruct (forallb (fun x => mem x B) (pat_vars ps)) eqn:Hv; [| discriminate].
    destruct i as [[|k]|].
    + assert (Hx : existsb (matches E r ps) dl = existsb (matches F r ps) dl).
      { apply existsb_ext_local. intros f. unfold matches. destruct (String.eqb (fst f) r); [cbn | reflexivity].
        assert (Hb : forall x, In x (pat_vars ps) -> lookup E x <> None /\ lookup E x = lookup F x).
        { intros x Hx. rewrite forallb_forall in Hv. pose proof (proj1 (mem_In x B) (Hv x Hx)) as Hv'.
          destruct (proj1 (H x) Hv') as [Hn He]. split; [exact Hn | symmetry; exact He]. }
        pose proof (match_pats_bound ps (snd f) E F Hb) as Bm.
        destruct (match_pats E ps (snd f)) eqn:M1, (match_pats F ps (snd f)) eqn:M2; try reflexivity; exfalso.
        - discriminate (proj2 Bm eq_refl).
        - discriminate (proj1 Bm eq_refl). }
      rewrite Hx in HE. destruct (existsb (matches F r ps) dl); [| contradiction].
      exact (IH None B B' E F E' Hs H HE Hc).
    + exact (IH _ B B' E F E' Hs H HE Hc).
    + exact (IH _ B B' E F E' Hs H HE Hc).
  - destruct (negb (mem x B) && escoped B e) eqn:Hcx; [| discriminate].
    apply andb_true_iff in Hcx as [Hx He]. apply negb_true_iff in Hx.
    rewrite (eval_agree e B E F He (Rel_agree E0 B E F H)) in HE.
    destruct (eval F e) as [v|]; [| contradiction].
    assert (Hxn : ~ In x B) by (intros C; apply mem_In in C; congruence).
    exact (IH _ (x :: B) B' _ _ E' Hs (Rel_cons E0 B E F x v H Hxn) HE Hc).
  - destruct (escoped B e) eqn:He; [| discriminate].
    rewrite (eval_agree e B E F He (Rel_agree E0 B E F H)) in HE.
    destruct (eval F e) as [[]|]; try contradiction. destruct b; [| contradiction].
    exact (IH _ B B' E F E' Hs H HE Hc).
  - destruct (negb (mem x B) && escoped B e) eqn:Hcx; [| discriminate].
    apply andb_true_iff in Hcx as [Hx He]. apply negb_true_iff in Hx.
    rewrite (eval_agree e B E F He (Rel_agree E0 B E F H)) in HE.
    destruct (eval F e) as [l|]; [| contradiction].
    assert (Hxn : ~ In x B) by (intros C; apply mem_In in C; congruence).
    apply in_flat_map in HE as [v [Hv HE]].
    destruct (IH _ (x :: B) B' _ _ E' Hs (Rel_cons E0 B E F x v H Hxn) HE Hc) as [F' [HF' R']].
    exists F'. split; [apply in_flat_map; exists v; split; assumption | exact R'].
Qed.

(** Matching from the empty environment binds what the pattern binds. *)
Lemma match_from_empty : forall ps vs A A1, match_pats A ps vs = Some A1 ->
  forall C, (forall y u, lookup C y = Some u -> lookup A1 y = Some u) ->
  exists C1, match_pats C ps vs = Some C1 /\ (forall y u, lookup C1 y = Some u -> lookup A1 y = Some u).
Proof.
  induction ps as [|p ps IH]; intros vs A A1 Hm C HC.
  - destruct vs; cbn in Hm; [injection Hm as <-; exists C; split; [reflexivity | exact HC] | discriminate].
  - destruct vs as [|v vs]; [destruct p; discriminate |]. destruct p as [x | | c]; cbn in Hm |- *.
    + destruct (lookup C x) as [w|] eqn:Cx.
      * assert (Hw : lookup A1 x = Some w) by (apply HC, Cx).
        destruct (lookup A x) as [u|] eqn:Ax.
        -- destruct (value_eqb u v) eqn:Huv; [| discriminate]. apply value_eqb_eq in Huv. subst u.
           pose proof (match_pats_ext ps vs A A1 Hm x v Ax) as Hx. rewrite Hw in Hx. injection Hx as ->.
           rewrite veqb_refl. exact (IH vs A A1 Hm C HC).
        -- pose proof (match_pats_ext ps vs ((x, v) :: A) A1 Hm x v) as Hx. cbn in Hx. rewrite String.eqb_refl in Hx.
           rewrite (Hx eq_refl) in Hw. injection Hw as ->. rewrite veqb_refl. exact (IH vs _ A1 Hm C HC).
      * assert (Hv : lookup A1 x = Some v).
        { destruct (lookup A x) as [u|] eqn:Ax.
          - destruct (value_eqb u v) eqn:Huv; [| discriminate]. apply value_eqb_eq in Huv. subst u.
            exact (match_pats_ext ps vs A A1 Hm x v Ax).
          - apply (match_pats_ext ps vs ((x, v) :: A) A1 Hm x v). cbn. rewrite String.eqb_refl. reflexivity. }
        apply (IH vs (match lookup A x with Some _ => A | None => (x, v) :: A end) A1).
        -- destruct (lookup A x) as [u|]; [destruct (value_eqb u v); [exact Hm | discriminate] | exact Hm].
        -- intros y u Hy. cbn in Hy. destruct (String.eqb y x) eqn:Eyx; [injection Hy as <-; apply String.eqb_eq in Eyx; subst y; exact Hv | exact (HC y u Hy)].
    + exact (IH vs A A1 Hm C HC).
    + destruct (value_eqb c v); [exact (IH vs A A1 Hm C HC) | discriminate].
Qed.

Lemma match_pats_binds : forall ps vs E E1, match_pats E ps vs = Some E1 ->
  forall y, In y (pat_vars ps) -> lookup E1 y <> None.
Proof.
  induction ps as [|p ps IH]; intros vs E E1 Hm y Hy; [destruct Hy |].
  destruct vs as [|v vs]; [destruct p; discriminate |]. destruct p as [x | | c]; cbn in Hm, Hy.
  - destruct (lookup E x) as [w|] eqn:Ex.
    + destruct (value_eqb w v); [| discriminate]. destruct Hy as [<- | Hy].
      * rewrite (match_pats_ext ps vs E E1 Hm x w Ex). discriminate.
      * exact (IH vs E E1 Hm y Hy).
    + destruct Hy as [<- | Hy].
      * rewrite (match_pats_ext ps vs ((x, v) :: E) E1 Hm x v) by (cbn; rewrite String.eqb_refl; reflexivity). discriminate.
      * exact (IH vs _ E1 Hm y Hy).
  - exact (IH vs E E1 Hm y Hy).
  - destruct (value_eqb c v); [exact (IH vs E E1 Hm y Hy) | discriminate].
Qed.

Lemma match_bound_same : forall ps vs E E1, (forall x, In x (pat_vars ps) -> lookup E x <> None) ->
  match_pats E ps vs = Some E1 -> E1 = E.
Proof.
  induction ps as [|p ps IH]; intros vs E E1 Hb Hm.
  - destruct vs; cbn in Hm; [injection Hm as <-; reflexivity | discriminate].
  - destruct vs as [|v vs]; [destruct p; discriminate |]. destruct p as [x | | c]; cbn in Hm.
    + destruct (lookup E x) as [w|] eqn:Ex; [| exfalso; apply (Hb x (or_introl eq_refl)), Ex].
      destruct (value_eqb w v); [| discriminate]. apply (IH vs E E1); [intros y Hy; apply Hb; right; exact Hy | exact Hm].
    + exact (IH vs E E1 Hb Hm).
    + destruct (value_eqb c v); [exact (IH vs E E1 Hb Hm) | discriminate].
Qed.

(** A solution found with the delta atom at [k] has a seed: a changed fact
    the atom matches, whose bindings agree with the solution. *)
Lemma evd_seed : forall U dl ls k x ps B B' E E', bscoped B ls = Some B' ->
  (forall y, lookup E y <> None <-> In y B) ->
  (nth_error ls k = Some (LPos x ps) \/ nth_error ls k = Some (LNeg x ps)) ->
  In E' (evd U dl (Some k) ls E) ->
  exists f E0, In f dl /\ fst f = x /\ match_pats [] ps (snd f) = Some E0 /\
    (forall y u, lookup E0 y = Some u -> lookup E' y = Some u).
Proof.
  intros U dl. induction ls as [|l ls IH]; intros k x ps B B' E E' Hs HB Hn H.
  { destruct k; destruct Hn as [Hn | Hn]; discriminate. }
  destruct k as [|k].
  - cbn in Hn. destruct Hn as [Hn | Hn]; injection Hn as Hl; subst l; cbn [bscoped evd] in Hs, H.
    + apply in_flat_map in H as [f [Hf H]]. destruct (String.eqb (fst f) x) eqn:Hx; [| contradiction].
      destruct (match_pats E ps (snd f)) as [E1|] eqn:Hm; [| contradiction].
      assert (Hdom1 : forall y, lookup E1 y <> None -> In y (pat_vars ps ++ B)).
      { intros y Hy. apply in_app_iff. destruct (match_pats_dom ps (snd f) E E1 y Hm Hy) as [Hy' | Hy'];
          [right; apply HB, Hy' | left; exact Hy']. }
      pose proof (evd_keeps U dl ls None _ B' E1 E' Hs Hdom1 H) as Hk.
      destruct (match_from_empty ps (snd f) E E1 Hm [] (fun y u Hy => ltac:(discriminate Hy))) as [E0 [Hm0 H0]].
      exists f, E0. split; [exact Hf |]. split; [apply String.eqb_eq, Hx |]. split; [exact Hm0 |].
      intros y u Hy. apply Hk, H0, Hy.
    + destruct (forallb (fun y => mem y B) (pat_vars ps)) eqn:Hv; [| discriminate].
      destruct (existsb (matches E x ps) dl) eqn:He; [| contradiction].
      apply existsb_exists in He as [f [Hf Hmf]]. unfold matches in Hmf. apply andb_true_iff in Hmf as [Hx Hmf].
      destruct (match_pats E ps (snd f)) as [E1|] eqn:Hm; [| discriminate].
      assert (HE1 : E1 = E).
      { apply (match_bound_same ps (snd f) E E1); [| exact Hm].
        intros y Hy. rewrite forallb_forall in Hv. apply HB, mem_In, Hv, Hy. }
      subst E1.
      pose proof (evd_keeps U dl ls None B B' E E' Hs (fun y => proj1 (HB y)) H) as Hk.
      destruct (match_from_empty ps (snd f) E E Hm [] (fun y u Hy => ltac:(discriminate Hy))) as [E0 [Hm0 H0]].
      exists f, E0. split; [exact Hf |]. split; [apply String.eqb_eq, Hx |]. split; [exact Hm0 |].
      intros y u Hy. apply Hk, H0, Hy.
  - cbn in Hn. destruct l as [r qs | r qs | y e | e | y e]; cbn [bscoped evd] in Hs, H.
    + apply in_flat_map in H as [f [_ H]]. destruct (String.eqb (fst f) r); [| contradiction].
      destruct (match_pats E qs (snd f)) as [E1|] eqn:Hm; [| contradiction].
      apply (IH k x ps _ B' E1 E' Hs); [| exact Hn | exact H].
      intros z. rewrite in_app_iff. split.
      * intros Hz. destruct (match_pats_dom qs (snd f) E E1 z Hm Hz) as [Hz' | Hz']; [right; apply HB, Hz' | left; exact Hz'].
      * intros [Hz | Hz]; [apply (match_pats_binds qs (snd f) E E1 Hm z Hz) |].
        intros C. apply HB in Hz. destruct (lookup E z) as [w|] eqn:Ez; [| apply Hz; reflexivity].
        rewrite (match_pats_ext qs (snd f) E E1 Hm z w Ez) in C. discriminate.
    + destruct (forallb _ _); [| discriminate]. exact (IH k x ps B B' E E' Hs HB Hn H).
    + destruct (negb (mem y B) && escoped B e); [| discriminate].
      destruct (eval E e) as [v|]; [| contradiction].
      apply (IH k x ps (y :: B) B' ((y, v) :: E) E' Hs); [| exact Hn | exact H].
      intros z. cbn. destruct (String.eqb z y) eqn:Ezy.
      * apply String.eqb_eq in Ezy. subst z. split; [intros _; left; reflexivity | intros _; discriminate].
      * rewrite HB. split; [intros Hz; right; exact Hz | intros [C | Hz]; [subst z; rewrite String.eqb_refl in Ezy; discriminate | exact Hz]].
    + destruct (escoped B e); [| discriminate].
      destruct (eval E e) as [[]|]; try contradiction. destruct b; [| contradiction].
      exact (IH k x ps B B' E E' Hs HB Hn H).
    + destruct (negb (mem y B) && escoped B e); [| discriminate].
      destruct (eval E e) as [l|]; [| contradiction]. apply in_flat_map in H as [v [_ H]].
      apply (IH k x ps (y :: B) B' ((y, v) :: E) E' Hs); [| exact Hn | exact H].
      intros z. cbn. destruct (String.eqb z y) eqn:Ezy.
      * apply String.eqb_eq in Ezy. subst z. split; [intros _; left; reflexivity | intros _; discriminate].
      * rewrite HB. split; [intros Hz; right; exact Hz | intros [C | Hz]; [subst z; rewrite String.eqb_refl in Ezy; discriminate | exact Hz]].
Qed.

(** The candidates of a rule, seeded by the changed facts. *)
Definition cand_rule_s (cU : env -> rel -> list pat -> list fact) (dl : db) (chs : list rel) (r : rule) : db :=
  flat_map (fun k => match nth_error (body r) k with
                     | Some (LPos x ps) | Some (LNeg x ps) =>
                         if mem x chs then
                           flat_map (fun f =>
                             if String.eqb (fst f) x then
                               match match_pats [] ps (snd f) with
                               | Some E0 => plain_of (evd_c cU dl (Some k) (body r) E0) r
                               | None => []
                               end
                             else []) dl
                         else []
                     | _ => []
                     end) (seq 0 (length (body r))).

Lemma empty_bound : forall y, lookup ([] : env) y <> None <-> In y ([] : list string).
Proof. intros y. split; [intros H; exfalso; apply H; reflexivity | intros []]. Qed.

Lemma cand_rule_seed : forall cU (qs : list rel) U dl chs r h, rule_scoped r = true ->
  srcs_ok (fun x => In x qs) cU U -> (forall x, In x (body_rels (body r)) -> In x qs) ->
  In h (cand_rule U dl chs r) -> In h (cand_rule_s cU dl chs r).
Proof.
  intros cU qs U dl chs r h Hsc Hs Hq H.
  unfold rule_scoped in Hsc.
  destruct (bscoped [] (body r)) as [B'|] eqn:Hb; [| discriminate].
  assert (R0 : forall E0, Rel E0 [] [] E0) by (intros E0 y; split; [intros [] | intros _; split; reflexivity]).
  unfold cand_rule, cand_rule_s in *. apply in_flat_map in H as [k [Hk H]]. apply in_flat_map. exists k. split; [exact Hk |].
  destruct (nth_error (body r) k) as [l|] eqn:Hn; [| exact H].
  assert (Hcase : forall x ps, (nth_error (body r) k = Some (LPos x ps) \/ nth_error (body r) k = Some (LNeg x ps)) ->
            In h (plain_of (evd U dl (Some k) (body r) []) r) ->
            In h (flat_map (fun f => if String.eqb (fst f) x then
                                       match match_pats [] ps (snd f) with
                                       | Some E0 => plain_of (evd_c cU dl (Some k) (body r) E0) r
                                       | None => [] end else []) dl)).
  { intros x ps Hnk Hh. unfold plain_of in Hh. apply in_flat_map in Hh as [E' [HE' Hh]].
    destruct (eval_exprs E' (head_args r)) as [vs|] eqn:Hvs; [| contradiction].
    destruct (evd_seed U dl (body r) k x ps [] B' [] E' Hb empty_bound Hnk HE')
      as [f [E0 [Hf [Hfx [Hm H0]]]]].
    assert (Hc : compat E0 E') by (intros y u Hy _; apply H0, Hy).
    destruct (evd_corr E0 U dl (body r) (Some k) [] B' [] E0 E' Hb (R0 E0) HE' Hc) as [F' [HF' R']].
    apply in_flat_map. exists f. split; [exact Hf |].
    assert (Hx1 : String.eqb (@fst string (list value) f) x = true) by (apply String.eqb_eq; exact Hfx).
    change (match_pats [] ps (@snd string (list value) f) = Some E0) in Hm.
    rewrite Hx1, Hm.
    unfold plain_of. apply in_flat_map. exists F'. split.
    - apply (evd_c_iff _ cU U dl (body r) (Some k) E0 F' Hs Hq). exact HF'.
    - rewrite <- (eval_exprs_agree (head_args r) B' E' F' Hsc (Rel_agree E0 B' E' F' R')), Hvs. exact Hh. }
  destruct l as [x ps | x ps | | |]; try exact H; destruct (mem x chs); try exact H;
    apply (Hcase x ps); [left; exact Hn | exact H | right; exact Hn | exact H].
Qed.

(** *** Delete and rederive on relation maps, with seeded candidates *)

(** With the changed facts [dl] already computed ([dl_of]). *)
(** The old output less the candidates (a linear pass over sorted lists),
    merged with the candidates that recheck: the result stays sorted when
    the old output is, so adding it to the map does not sort it again. *)
(** With the candidates [C] (sorted) already found. *)
Definition ivm_out_cs (m : rmap) (rs : list rule) (O C : db) : db :=
  fst (merge (filter (fun h => existsb (fun r => recheck_m m r h) rs) C) (fresh (norm O) C)).

Definition ivm_out_dl (P m : rmap) (dl : db) (chs : list rel) (rs : list rule) (O : db) : db :=
  ivm_out_cs m rs O (norm (flat_map (cand_rule_s (cUd m (dl_map dl chs)) dl chs) rs)).

Lemma ivm_out_dl_iff : forall P m dl chs rs O f,
  In f (ivm_out_dl P m dl chs rs O) <->
  In f (let C := flat_map (cand_rule_s (cUd m (dl_map dl chs)) dl chs) rs in
        filter (fun h => negb (existsb (fact_eqb h) C)) O ++ filter (fun h => existsb (fun r => recheck_m m r h) rs) C).
Proof.
  intros P m dl chs rs O f. unfold ivm_out_dl, ivm_out_cs.
  set (C0 := flat_map (cand_rule_s (cUd m (dl_map dl chs)) dl chs) rs).
  rewrite (proj1 (merge_spec _ _)), in_app_iff, !filter_In.
  rewrite (fresh_iff _ _ _ (proj2 (norm_spec O)) (proj2 (norm_spec C0))).
  rewrite !(proj1 (norm_spec _)).
  assert (HC : existsb (fact_eqb f) C0 = true <-> In f C0).
  { rewrite existsb_exists. split; [intros [g [Hg E]]; apply fact_eqb_iff in E; subst; exact Hg | intros H; exists f; split; [exact H | apply fact_eqb_iff; reflexivity]]. }
  rewrite negb_true_iff. destruct (existsb (fact_eqb f) C0) eqn:E.
  - split; [intros [[Hc Hr] | [Ho Hn]]; [right; auto | exfalso; apply Hn, (proj1 HC eq_refl)] | intros [[_ Hd] | H]; [discriminate | left; exact H]].
  - assert (~ In f C0) by (intros C; apply HC in C; congruence).
    split; [intros [[Hc Hr] | [Ho Hn]]; [contradiction | left; auto] | intros [[Ho _] | [Hc Hr]]; [right; auto | contradiction]].
Qed.

Definition ivm_out_m (P m : rmap) (chs : list rel) (rs : list rule) (O : db) : db :=
  ivm_out_dl P m (dl_of P m chs) chs rs O.

Theorem ivm_m_spec : forall rs P m (dold dnew : db) (qs chs : list rel) O,
  forallb ivm_ok rs = true -> rm_wf P -> rm_wf m ->
  agree_on (fun x => In x qs) P dold -> agree_on (fun x => In x qs) m dnew ->
  (forall r x, In r rs -> In x (body_rels (body r)) -> In x qs) ->
  (forall x, In x chs -> In x qs) ->
  (forall x f, In x qs -> ~ In x chs -> (In f (rm_get P (VStr x)) <-> In f (rm_get m (VStr x)))) ->
  (forall f, In f O <-> In f (flat_map (rule_out dold) rs)) ->
  forall f, In f (ivm_out_m P m chs rs O) <-> In f (flat_map (rule_out dnew) rs).
Proof.
  intros rs P m dold dnew qs chs O Hok WP Wm AP Am Hq Hch Hsame HO.
  set (dqo := filter (fun f => mem (fst f) qs) dold).
  set (dqn := filter (fun f => mem (fst f) qs) dnew).
  assert (Hdqo : forall f, In f dqo <-> In f dold /\ In (fst f) qs) by (intros f; unfold dqo; rewrite filter_In, mem_iff; tauto).
  assert (Hdqn : forall f, In f dqn <-> In f dnew /\ In (fst f) qs) by (intros f; unfold dqn; rewrite filter_In, mem_iff; tauto).
  assert (AQo : agree_on (fun x => In x qs) P dqo) by (intros x f Hx; rewrite (AP x f Hx), Hdqo; split; [intros [H <-]; tauto | tauto]).
  assert (AQn : agree_on (fun x => In x qs) m dqn) by (intros x f Hx; rewrite (Am x f Hx), Hdqn; split; [intros [H <-]; tauto | tauto]).
  assert (Hro : forall r f, In r rs -> (In f (rule_out dold r) <-> In f (rule_out dqo r))).
  { intros r f Hr. rewrite !rule_out_iff. apply apply_rule_same. intros x vs Hx. rewrite Hdqo. cbn [fst].
    assert (In x qs) by (apply (Hq r x Hr), Hx). tauto. }
  assert (Hrn : forall r f, In r rs -> (In f (rule_out dnew r) <-> In f (rule_out dqn r))).
  { intros r f Hr. rewrite !rule_out_iff. apply apply_rule_same. intros x vs Hx. rewrite Hdqn. cbn [fst].
    assert (In x qs) by (apply (Hq r x Hr), Hx). tauto. }
  set (dl := dl_of P m chs).
  assert (Hdl : forall f, In f dl <-> exists x, In x chs /\
             ((In f (rm_get P (VStr x)) /\ ~ In f (rm_get m (VStr x))) \/ (In f (rm_get m (VStr x)) /\ ~ In f (rm_get P (VStr x))))).
  { intros f. unfold dl, dl_of. rewrite in_flat_map. apply ex_iff_local. intros x. rewrite in_app_iff.
    rewrite !fresh_iff by apply (proj2 (norm_spec _)). rewrite !(proj1 (norm_spec _)). tauto. }
  assert (Hdlr : forall f, In f dl -> In (fst f) chs).
  { intros f Hf. apply Hdl in Hf as [x [Hx [[H _] | [H _]]]];
      [apply (AP x f (Hch x Hx)) in H | apply (Am x f (Hch x Hx)) in H]; destruct H as [_ <-]; exact Hx. }
  assert (Hon : forall f, In f dqo -> ~ In f dqn -> In f dl).
  { intros f Hf Hn. apply Hdl. apply Hdqo in Hf as [Hf Hfq]. exists (fst f).
    assert (HP : In f (rm_get P (VStr (fst f)))) by (apply (AP _ f Hfq); auto).
    assert (Hm : ~ In f (rm_get m (VStr (fst f)))) by (intros C; apply Hn, Hdqn; split; [apply (Am _ f Hfq) in C; apply C | exact Hfq]).
    destruct (in_dec string_dec (fst f) chs) as [Hc | Hc]; [split; [exact Hc | left; auto] |].
    exfalso. apply Hm, (Hsame _ f Hfq Hc), HP. }
  assert (Hno : forall f, In f dqn -> ~ In f dqo -> In f dl).
  { intros f Hf Hn. apply Hdl. apply Hdqn in Hf as [Hf Hfq]. exists (fst f).
    assert (Hm : In f (rm_get m (VStr (fst f)))) by (apply (Am _ f Hfq); auto).
    assert (HP : ~ In f (rm_get P (VStr (fst f)))) by (intros C; apply Hn, Hdqo; split; [apply (AP _ f Hfq) in C; apply C | exact Hfq]).
    destruct (in_dec string_dec (fst f) chs) as [Hc | Hc]; [split; [exact Hc | right; auto] |].
    exfalso. apply HP, (Hsame _ f Hfq Hc), Hm. }
  set (U := dold ++ dnew).
  assert (HUo : forall f, In f dqo -> In f U) by (intros f Hf; apply in_app_iff; left; apply Hdqo, Hf).
  assert (HUn : forall f, In f dqn -> In f U) by (intros f Hf; apply in_app_iff; right; apply Hdqn, Hf).
  assert (Hsrc : srcs_ok (fun x => In x qs) (cUd m (dl_map dl chs)) U).
  { apply (cUd_ok _ m (dl_map dl chs) dold dnew dl); [exact Wm | exact Am | apply dl_map_ok | |].
    - intros f Hf. apply Hdl in Hf as [x [Hx [[H _] | [H _]]]].
      + left. apply (AP x f (Hch x Hx)) in H. apply H.
      + right. apply (Am x f (Hch x Hx)) in H. apply H.
    - intros f Hf Hn HQ. apply Hon; [apply Hdqo; split; assumption | intros C; apply Hn; apply Hdqn in C; apply C]. }
  set (C := flat_map (cand_rule_s (cUd m (dl_map dl chs)) dl chs) rs).
  assert (HC : cand_ok dqo dqn rs C).
  { intros r E' vs Hr Hvs Hd. unfold C. apply in_flat_map. exists r. split; [exact Hr |].
    apply (cand_rule_seed (cUd m (dl_map dl chs)) qs U dl chs r (head r, vs));
      [rewrite forallb_forall in Hok; pose proof (Hok r Hr) as Ho; apply andb_true_iff in Ho as [_ Hs']; exact Hs'
      | exact Hsrc | intros x Hx; exact (Hq r x Hr Hx) |].
    destruct Hd as [[H1 H2] | [H1 H2]];
      [exact (cand_complete dqo dqn U dl chs r E' vs HUo Hon Hno Hdlr H1 H2 Hvs) |
       exact (cand_complete dqn dqo U dl chs r E' vs HUn Hno Hon Hdlr H1 H2 Hvs)]. }
  assert (HOq : forall f, In f O <-> In f (flat_map (rule_out dqo) rs)).
  { intros f. rewrite HO, !in_flat_map. split; intros [r [Hr Hf]]; exists r; split; auto; apply (Hro r f Hr); auto. }
  pose proof (ivm_spec_c rs dqo dqn O C Hok HC HOq) as Hspec.
  intros f. unfold ivm_out_m. rewrite ivm_out_dl_iff. cbv zeta. fold dl. fold C.
  assert (Hfil : filter (fun h => existsb (fun r => recheck_m m r h) rs) C = filter (fun h => existsb (fun r => recheck dqn r h) rs) C).
  { apply filter_ext_in_local. intros h _. apply existsb_ext_in_local. intros r Hr.
    apply (recheck_m_eq m qs dqn r h Wm AQn). intros x Hx. apply (Hq r x Hr Hx). }
  rewrite Hfil. change (In f (ivm_out_c dqn rs O C) <-> In f (flat_map (rule_out dnew) rs)).
  rewrite Hspec, !in_flat_map. split; intros [r [Hr Hf]]; exists r; split; auto; apply (Hrn r f Hr); auto.
Qed.

(** ** Aggregates, group by group

    An aggregate rule's output has one fact per group key: the key, and the
    canonical list of the values its solutions give. A group whose
    solutions are the same in both databases keeps its fact. Every solution
    that holds in one database and not the other has its key among the
    candidates, the same ones as for a plain rule ([cand_ok]: a candidate is
    the rule's relation with a key, its head without the aggregate column).
    So the old facts of the other groups are kept, and each candidate group
    is evaluated again with its key bound ([regroup]): exactly the rule's
    output on the new database ([ivm_agg_spec_c], [ivm_agg_m_spec]). *)

Definition ivm_agg_ok (r : rule) : bool :=
  match ragg r with
  | Some e =>
      match bscoped [] (body r) with
      | Some B => forallb (escoped B) (head_args r) && escoped B e
      | None => false
      end
  | None => false
  end.

Lemma ivm_agg_scoped : forall r, ivm_agg_ok r = true -> rule_scoped r = true.
Proof.
  intros r H. unfold ivm_agg_ok in H. unfold rule_scoped.
  destruct (ragg r); [| discriminate]. destruct (bscoped [] (body r)); [| discriminate].
  apply andb_true_iff in H as [H _]. exact H.
Qed.

(** The values solutions [sl] give group [k]. *)
Definition grp_vals (sl : list env) (r : rule) (e : expr) (k : list value) : list value :=
  flat_map (fun F => match eval_exprs F (head_args r), eval F e with
                     | Some k1, Some v => if vals_eqb k1 k then [v] else []
                     | _, _ => []
                     end) sl.

(** A group's fact, when it has values. *)
Definition grp_fact (h : rel) (k : list value) (vs : list value) : db :=
  match vs with [] => [] | _ :: _ => [(h, k ++ [list_to_value (canon vs)])] end.

(** Group [k] of rule [r] (aggregating [e]) on [d]: the body evaluated with
    the key's variables bound. *)
Definition regroup (d : db) (r : rule) (e : expr) (k : list value) : db :=
  match match_pats [] (map hpat (head_args r)) k with
  | Some E0 => grp_fact (head r) k (grp_vals (eval_body d (body r) E0) r e k)
  | None => []
  end.

Lemma in_grp_vals : forall sl r e k v,
  In v (grp_vals sl r e k) <-> exists F, In F sl /\ eval_exprs F (head_args r) = Some k /\ eval F e = Some v.
Proof.
  intros sl r e k v. unfold grp_vals. rewrite in_flat_map. split.
  - intros [F [HF H]]. destruct (eval_exprs F (head_args r)) as [k1|] eqn:Hk; [| contradiction].
    destruct (eval F e) as [w|] eqn:Hw; [| contradiction].
    destruct (vals_eqb k1 k) eqn:Ek; [| contradiction]. apply vals_eqb_iff in Ek. subst k1.
    destruct H as [<- | []]. exists F. auto.
  - intros [F [HF [Hk Hv]]]. exists F. split; [exact HF |]. rewrite Hk, Hv.
    rewrite (proj2 (vals_eqb_iff k k) eq_refl). left. reflexivity.
Qed.

Lemma grp_fact_ext : forall h k vs1 vs2, (forall v, In v vs1 <-> In v vs2) -> grp_fact h k vs1 = grp_fact h k vs2.
Proof.
  intros h k [|v1 vs1] [|v2 vs2] H; cbn; try reflexivity.
  - exfalso. apply (proj2 (H v2)). left. reflexivity.
  - exfalso. apply (proj1 (H v1)). left. reflexivity.
  - rewrite (canon_ext (v1 :: vs1) (v2 :: vs2) H). reflexivity.
Qed.

(** The values found with the key bound are the group's. *)
Lemma regroup_vals : forall d r e k v, ivm_agg_ok r = true -> ragg r = Some e ->
  (exists E0, match_pats [] (map hpat (head_args r)) k = Some E0 /\ In v (grp_vals (eval_body d (body r) E0) r e k))
  <-> In (k, v) (agg_pairs d r e).
Proof.
  intros d r e k v Hok He. unfold ivm_agg_ok in Hok. rewrite He in Hok.
  destruct (bscoped [] (body r)) as [B1|] eqn:Hb; [| discriminate].
  apply andb_true_iff in Hok as [Hsc Hse].
  assert (R0 : forall E0, Rel E0 [] [] E0) by (intros E0 y; split; [intros [] | intros _; split; reflexivity]).
  rewrite in_agg_pairs. split.
  - intros [E0 [Hm Hv]]. apply in_grp_vals in Hv as [F [HF [Hk Hv]]].
    destruct (proj2 (body_corr E0 d (body r) [] B1 [] E0 Hb (R0 E0)) F HF) as [E1 [HE1 R1]].
    exists E1. split; [exact HE1 |].
    rewrite (eval_exprs_agree (head_args r) B1 E1 F Hsc (Rel_agree E0 B1 E1 F R1)),
            (eval_agree e B1 E1 F Hse (Rel_agree E0 B1 E1 F R1)).
    split; assumption.
  - intros [E1 [HE1 [Hk Hv]]].
    destruct (head_match (head_args r) E1 k [] Hk (fun y u H => ltac:(discriminate H))) as [E0 [Hm H0]].
    assert (Hc : compat E0 E1) by (intros y u Hy _; apply H0, Hy).
    destruct (proj1 (body_corr E0 d (body r) [] B1 [] E0 Hb (R0 E0)) E1 HE1 Hc) as [F1 [HF1 R1]].
    exists E0. split; [exact Hm |]. apply in_grp_vals. exists F1. split; [exact HF1 |].
    rewrite <- (eval_exprs_agree (head_args r) B1 E1 F1 Hsc (Rel_agree E0 B1 E1 F1 R1)),
            <- (eval_agree e B1 E1 F1 Hse (Rel_agree E0 B1 E1 F1 R1)).
    split; assumption.
Qed.

Lemma regroup_iff : forall d r e k f, ivm_agg_ok r = true -> ragg r = Some e ->
  In f (regroup d r e k) <->
  (exists v, In (k, v) (agg_pairs d r e)) /\ f = (head r, k ++ [list_to_value (group (agg_pairs d r e) k)]).
Proof.
  intros d r e k f Hok He. unfold regroup.
  destruct (match_pats [] (map hpat (head_args r)) k) as [E0|] eqn:Hm.
  - remember (grp_vals (eval_body d (body r) E0) r e k) as vs eqn:Ev.
    assert (Hvs : forall v, In v vs <-> In (k, v) (agg_pairs d r e)).
    { intros v. rewrite <- (regroup_vals d r e k v Hok He). subst vs. split.
      - intros H. exists E0. split; [exact Hm | exact H].
      - intros [E1 [Hm1 H]]. rewrite Hm in Hm1. injection Hm1 as <-. exact H. }
    assert (Hg : canon vs = group (agg_pairs d r e) k).
    { unfold group. apply canon_ext. intros v. rewrite Hvs, in_flat_map. split.
      - intros H. exists (k, v). cbn. rewrite (proj2 (vals_eqb_iff k k) eq_refl). split; [exact H | left; reflexivity].
      - intros [[k1 w] [Hin Hw]]. cbn in Hw. destruct (vals_eqb k1 k) eqn:E; [| contradiction].
        apply vals_eqb_iff in E. subst k1. destruct Hw as [<- | []]. exact Hin. }
    clear Ev. destruct vs as [|v0 vs1]; cbn [grp_fact].
    + split; [intros [] |]. intros [[v Hv] _]. apply Hvs in Hv. destruct Hv.
    + rewrite Hg. split.
      * intros [<- | []]. split; [exists v0; apply Hvs; left; reflexivity | reflexivity].
      * intros [_ ->]. left. reflexivity.
  - split; [intros [] |]. intros [[v Hv] _].
    apply (regroup_vals d r e k v Hok He) in Hv as [E1 [Hm1 _]]. congruence.
Qed.

(** Is a fact's key (its first [n] values) one of the candidates'? *)
Definition key_in (n : nat) (f : fact) (C : db) : bool :=
  existsb (fun c => vals_eqb (firstn n (snd f)) (snd c)) C.

(** The old output less the candidate groups, and the candidate groups
    evaluated again. *)
Definition ivm_agg_out_c (dnew : db) (r : rule) (e : expr) (O C : db) : db :=
  filter (fun f => negb (key_in (length (head_args r)) f C)) O ++ flat_map (fun c => regroup dnew r e (snd c)) C.

Lemma eval_exprs_length : forall E es vs, eval_exprs E es = Some vs -> length vs = length es.
Proof.
  intros E. induction es as [|e es IH]; intros vs H; cbn in H.
  - injection H as <-. reflexivity.
  - destruct (eval E e); [| discriminate]. destruct (eval_exprs E es) as [vs1|] eqn:Hs; [| discriminate].
    injection H as <-. cbn. f_equal. apply IH. reflexivity.
Qed.

Lemma rule_out_agg : forall d r e f, ragg r = Some e -> (In f (rule_out d r) <-> In f (apply_agg d r e)).
Proof. intros d r e f He. rewrite rule_out_iff. unfold apply_rule. rewrite He. tauto. Qed.

Lemma group_ext_local : forall ps1 ps2 k,
  (forall v, In (k, v) ps1 <-> In (k, v) ps2) -> group ps1 k = group ps2 k.
Proof.
  intros ps1 ps2 k H. apply sorted_unique; [unfold group; apply canon_sorted | unfold group; apply canon_sorted |].
  intros v. rewrite !in_group. apply H.
Qed.

(** A group no candidate names has the same solutions in both databases. *)
Lemma agg_same_group : forall dold dnew r e C k v, cand_ok dold dnew [r] C -> ~ In (head r, k) C ->
  (In (k, v) (agg_pairs dold r e) <-> In (k, v) (agg_pairs dnew r e)).
Proof.
  intros dold dnew r e C k v HC Hn. rewrite !in_agg_pairs. split.
  - intros [E [HE [Hk Hv]]]. exists E. split; [| auto].
    destruct (in_dec (list_eq_dec prod_eqdec_local) E (eval_body dnew (body r) [])) as [Hin | Hin]; [exact Hin |].
    exfalso. apply Hn. exact (HC r E k (or_introl eq_refl) Hk (or_introl (conj HE Hin))).
  - intros [E [HE [Hk Hv]]]. exists E. split; [| auto].
    destruct (in_dec (list_eq_dec prod_eqdec_local) E (eval_body dold (body r) [])) as [Hin | Hin]; [exact Hin |].
    exfalso. apply Hn. exact (HC r E k (or_introl eq_refl) Hk (or_intror (conj HE Hin))).
Qed.

Lemma pairs_key_length : forall d r e k v, In (k, v) (agg_pairs d r e) -> length k = length (head_args r).
Proof.
  intros d r e k v H. apply in_agg_pairs in H as [E [_ [Hk _]]]. exact (eval_exprs_length E _ _ Hk).
Qed.

Theorem ivm_agg_spec_c : forall r e (dold dnew : db) O C,
  ivm_agg_ok r = true -> ragg r = Some e -> cand_ok dold dnew [r] C ->
  (forall c, In c C -> fst c = head r) ->
  (forall f, In f O <-> In f (rule_out dold r)) ->
  forall f, In f (ivm_agg_out_c dnew r e O C) <-> In f (rule_out dnew r).
Proof.
  intros r e dold dnew O C Hok He HC HCh HO f.
  assert (Hkey : forall k lv, length k = length (head_args r) ->
            (key_in (length (head_args r)) (head r, k ++ [lv]) C = true <-> In (head r, k) C)).
  { intros k lv Hl. unfold key_in. cbn [snd].
    assert (Hf : firstn (length (head_args r)) (k ++ [lv]) = k).
    { rewrite <- Hl, firstn_app, PeanoNat.Nat.sub_diag, firstn_all. cbn. apply app_nil_r. }
    rewrite Hf, existsb_exists. split.
    - intros [[ch ck] [Hc Hv]]. apply vals_eqb_iff in Hv. cbn in Hv. subst ck.
      pose proof (HCh _ Hc) as Hch. cbn in Hch. subst ch. exact Hc.
    - intros Hc. exists (head r, k). split; [exact Hc | apply vals_eqb_iff; reflexivity]. }
  rewrite (rule_out_agg dnew r e f He). unfold ivm_agg_out_c. rewrite in_app_iff, filter_In, in_flat_map, in_apply_agg.
  split.
  - intros [[Hf Hn] | [c [Hc Hf]]].
    + apply HO in Hf. rewrite (rule_out_agg dold r e f He), in_apply_agg in Hf.
      destruct Hf as [k [Hk ->]]. apply in_map_iff in Hk as [[k1 v] [Hk1 Hkv]]. cbn in Hk1. subst k1.
      pose proof (pairs_key_length _ _ _ _ _ Hkv) as Hl.
      assert (HnC : ~ In (head r, k) C).
      { intros C1. apply (proj2 (Hkey k (list_to_value (group (agg_pairs dold r e) k)) Hl)) in C1. rewrite C1 in Hn. discriminate. }
      exists k. split.
      * apply in_map_iff. exists (k, v). split; [reflexivity |]. apply (agg_same_group dold dnew r e C k v HC HnC), Hkv.
      * rewrite (group_ext_local (agg_pairs dold r e) (agg_pairs dnew r e) k
                   (fun w => agg_same_group dold dnew r e C k w HC HnC)). reflexivity.
    + apply (regroup_iff dnew r e (snd c) f Hok He) in Hf as [[v Hv] ->].
      exists (snd c). split; [| reflexivity]. apply in_map_iff. exists (snd c, v). split; [reflexivity | exact Hv].
  - intros [k [Hk ->]]. apply in_map_iff in Hk as [[k1 v] [Hk1 Hkv]]. cbn in Hk1. subst k1.
    pose proof (pairs_key_length _ _ _ _ _ Hkv) as Hl.
    destruct (in_dec fact_eq_dec (head r, k) C) as [HinC | HnC].
    + right. exists (head r, k). split; [exact HinC |]. apply (regroup_iff dnew r e k _ Hok He).
      split; [exists v; exact Hkv | reflexivity].
    + left. split.
      * apply HO. rewrite (rule_out_agg dold r e _ He), in_apply_agg. exists k. split.
        -- apply in_map_iff. exists (k, v). split; [reflexivity |]. apply (agg_same_group dold dnew r e C k v HC HnC), Hkv.
        -- rewrite (group_ext_local (agg_pairs dold r e) (agg_pairs dnew r e) k
                      (fun w => agg_same_group dold dnew r e C k w HC HnC)). reflexivity.
      * apply negb_true_iff. destruct (key_in _ _ C) eqn:E; [| reflexivity]. exfalso.
        apply HnC. apply (Hkey k (list_to_value (group (agg_pairs dnew r e) k)) Hl), E.
Qed.

(** *** Aggregates on relation maps *)

(** [regroup] with the body evaluated on the map's index. *)
Definition regroup_m (m : rmap) (r : rule) (e : expr) (k : list value) : db :=
  match match_pats [] (map hpat (head_args r)) k with
  | Some E0 => grp_fact (head r) k (grp_vals (eval_body_c (cands_c m) (body r) E0) r e k)
  | None => []
  end.

Lemma regroup_m_eq : forall m (qs : list rel) d r e k, rm_wf m -> agree_on (fun x => In x qs) m d ->
  (forall x, In x (body_rels (body r)) -> In x qs) -> regroup_m m r e k = regroup d r e k.
Proof.
  intros m qs d r e k W A Hq. unfold regroup_m, regroup.
  destruct (match_pats [] (map hpat (head_args r)) k) as [E0|]; [| reflexivity].
  apply grp_fact_ext. intros v. rewrite !in_grp_vals.
  split; intros [F [HF H]]; exists F; split; try exact H.
  - apply (eval_body_c_iff (fun x => In x qs) (cands_c m) d); [apply cands_c_ok; assumption | exact Hq | exact HF].
  - apply (eval_body_c_iff (fun x => In x qs) (cands_c m) d); [apply cands_c_ok; assumption | exact Hq | exact HF].
Qed.

Lemma plain_of_head : forall sl r c, In c (plain_of sl r) -> fst c = head r.
Proof.
  intros sl r c H. unfold plain_of in H. apply in_flat_map in H as [E [_ H]].
  destruct (eval_exprs E (head_args r)); [destruct H as [<- | []]; reflexivity | destruct H].
Qed.

Lemma cand_rule_s_head : forall cU dl chs r c, In c (cand_rule_s cU dl chs r) -> fst c = head r.
Proof.
  intros cU dl chs r c H. unfold cand_rule_s in H. apply in_flat_map in H as [k [_ H]].
  destruct (nth_error (body r) k) as [l|]; [| destruct H].
  assert (G : forall x ps, In c (if mem x chs then
                 flat_map (fun f => if String.eqb (fst f) x then
                                      match match_pats [] ps (snd f) with
                                      | Some E0 => plain_of (evd_c cU dl (Some k) (body r) E0) r
                                      | None => [] end else []) dl else []) -> fst c = head r).
  { intros x ps G. destruct (mem x chs); [| destruct G]. apply in_flat_map in G as [f [_ G]].
    destruct (String.eqb (fst f) x); [| destruct G]. destruct (match_pats [] ps (snd f)); [| destruct G].
    exact (plain_of_head _ _ _ G). }
  destruct l as [x ps | x ps | | |]; try destruct H; exact (G x ps H).
Qed.

(** Delete and rederive for an aggregate rule, with the changed facts [dl]. *)
(** The candidates' keys as a set (so each old fact is looked up, not
    compared with every candidate). *)
Definition key_set (C : db) : ValueSet.t :=
  fold_left (fun (s : ValueSet.t) (c : fact) => ValueSet.add (list_to_value (snd c)) s) C ValueSet.empty.

Lemma key_set_go : forall C s v,
  ValueSet.In v (fold_left (fun (s : ValueSet.t) (c : fact) => ValueSet.add (list_to_value (snd c)) s) C s) <->
  ValueSet.In v s \/ exists c, In c C /\ list_to_value (snd c) = v.
Proof.
  induction C as [|c C IH]; intros s v; cbn [fold_left].
  - split; [intros H; left; exact H | intros [H | [c [[] _]]]; exact H].
  - rewrite IH, ValueSet.add_spec. unfold ValueOT.eq. split.
    + intros [[H | H] | [c1 [Hc1 H]]]; [right; exists c; split; [left; reflexivity | symmetry; exact H] | left; exact H |].
      right. exists c1. split; [right; exact Hc1 | exact H].
    + intros [H | [c1 [[<- | Hc1] H]]]; [left; right; exact H | left; left; symmetry; exact H |].
      right. exists c1. split; [exact Hc1 | exact H].
Qed.

Lemma key_in_set : forall n f C, ValueSet.mem (list_to_value (firstn n (snd f))) (key_set C) = key_in n f C.
Proof.
  intros n f C. unfold key_in, key_set. apply Bool.eq_iff_eq_true.
  rewrite ValueSet.mem_spec, key_set_go, existsb_exists. split.
  - intros [H | [c [Hc Hv]]]; [destruct (ValueSet.empty_spec H) |].
    apply list_to_value_inj in Hv. exists c. split; [exact Hc | apply vals_eqb_iff; symmetry; exact Hv].
  - intros [c [Hc Hv]]. apply vals_eqb_iff in Hv. right. exists c. split; [exact Hc | rewrite Hv; reflexivity].
Qed.

(** With the candidates [C] already found. *)
Definition ivm_agg_out_cs (m : rmap) (r : rule) (e : expr) (O C : db) : db :=
  let S := key_set C in
  filter (fun f => negb (ValueSet.mem (list_to_value (firstn (length (head_args r)) (snd f))) S)) O
  ++ flat_map (fun c => regroup_m m r e (snd c)) C.

Definition ivm_agg_out_dl (P m : rmap) (dl : db) (chs : list rel) (r : rule) (e : expr) (O : db) : db :=
  ivm_agg_out_cs m r e O (norm (cand_rule_s (cUd m (dl_map dl chs)) dl chs r)).

Definition ivm_agg_out_m (P m : rmap) (chs : list rel) (r : rule) (e : expr) (O : db) : db :=
  ivm_agg_out_dl P m (dl_of P m chs) chs r e O.

Theorem ivm_agg_m_spec : forall r e P m (dold dnew : db) (qs chs : list rel) O,
  ivm_agg_ok r = true -> ragg r = Some e -> rm_wf P -> rm_wf m ->
  agree_on (fun x => In x qs) P dold -> agree_on (fun x => In x qs) m dnew ->
  (forall x, In x (body_rels (body r)) -> In x qs) ->
  (forall x, In x chs -> In x qs) ->
  (forall x f, In x qs -> ~ In x chs -> (In f (rm_get P (VStr x)) <-> In f (rm_get m (VStr x)))) ->
  (forall f, In f O <-> In f (rule_out dold r)) ->
  forall f, In f (ivm_agg_out_m P m chs r e O) <-> In f (rule_out dnew r).
Proof.
  intros r e P m dold dnew qs chs O Hok He WP Wm AP Am Hq Hch Hsame HO.
  set (dqo := filter (fun f => mem (fst f) qs) dold).
  set (dqn := filter (fun f => mem (fst f) qs) dnew).
  assert (Hdqo : forall f, In f dqo <-> In f dold /\ In (fst f) qs) by (intros f; unfold dqo; rewrite filter_In, mem_iff; tauto).
  assert (Hdqn : forall f, In f dqn <-> In f dnew /\ In (fst f) qs) by (intros f; unfold dqn; rewrite filter_In, mem_iff; tauto).
  assert (AQo : agree_on (fun x => In x qs) P dqo) by (intros x f Hx; rewrite (AP x f Hx), Hdqo; split; [intros [H <-]; tauto | tauto]).
  assert (AQn : agree_on (fun x => In x qs) m dqn) by (intros x f Hx; rewrite (Am x f Hx), Hdqn; split; [intros [H <-]; tauto | tauto]).
  assert (Hro : forall f, In f (rule_out dold r) <-> In f (rule_out dqo r)).
  { intros f. rewrite !rule_out_iff. apply apply_rule_same. intros x vs Hx. rewrite Hdqo. cbn [fst].
    assert (In x qs) by (apply (Hq x), Hx). tauto. }
  assert (Hrn : forall f, In f (rule_out dnew r) <-> In f (rule_out dqn r)).
  { intros f. rewrite !rule_out_iff. apply apply_rule_same. intros x vs Hx. rewrite Hdqn. cbn [fst].
    assert (In x qs) by (apply (Hq x), Hx). tauto. }
  set (dl := dl_of P m chs).
  assert (Hdl : forall f, In f dl <-> exists x, In x chs /\
             ((In f (rm_get P (VStr x)) /\ ~ In f (rm_get m (VStr x))) \/ (In f (rm_get m (VStr x)) /\ ~ In f (rm_get P (VStr x))))).
  { intros f. unfold dl, dl_of. rewrite in_flat_map. apply ex_iff_local. intros x. rewrite in_app_iff.
    rewrite !fresh_iff by apply (proj2 (norm_spec _)). rewrite !(proj1 (norm_spec _)). tauto. }
  assert (Hdlr : forall f, In f dl -> In (fst f) chs).
  { intros f Hf. apply Hdl in Hf as [x [Hx [[H _] | [H _]]]];
      [apply (AP x f (Hch x Hx)) in H | apply (Am x f (Hch x Hx)) in H]; destruct H as [_ <-]; exact Hx. }
  assert (Hon : forall f, In f dqo -> ~ In f dqn -> In f dl).
  { intros f Hf Hn. apply Hdl. apply Hdqo in Hf as [Hf Hfq]. exists (fst f).
    assert (HP : In f (rm_get P (VStr (fst f)))) by (apply (AP _ f Hfq); auto).
    assert (Hm : ~ In f (rm_get m (VStr (fst f)))) by (intros C; apply Hn, Hdqn; split; [apply (Am _ f Hfq) in C; apply C | exact Hfq]).
    destruct (in_dec string_dec (fst f) chs) as [Hc | Hc]; [split; [exact Hc | left; auto] |].
    exfalso. apply Hm, (Hsame _ f Hfq Hc), HP. }
  assert (Hno : forall f, In f dqn -> ~ In f dqo -> In f dl).
  { intros f Hf Hn. apply Hdl. apply Hdqn in Hf as [Hf Hfq]. exists (fst f).
    assert (Hm : In f (rm_get m (VStr (fst f)))) by (apply (Am _ f Hfq); auto).
    assert (HP : ~ In f (rm_get P (VStr (fst f)))) by (intros C; apply Hn, Hdqo; split; [apply (AP _ f Hfq) in C; apply C | exact Hfq]).
    destruct (in_dec string_dec (fst f) chs) as [Hc | Hc]; [split; [exact Hc | right; auto] |].
    exfalso. apply HP, (Hsame _ f Hfq Hc), Hm. }
  set (U := dold ++ dnew).
  assert (HUo : forall f, In f dqo -> In f U) by (intros f Hf; apply in_app_iff; left; apply Hdqo, Hf).
  assert (HUn : forall f, In f dqn -> In f U) by (intros f Hf; apply in_app_iff; right; apply Hdqn, Hf).
  assert (Hsrc : srcs_ok (fun x => In x qs) (cUd m (dl_map dl chs)) U).
  { apply (cUd_ok _ m (dl_map dl chs) dold dnew dl); [exact Wm | exact Am | apply dl_map_ok | |].
    - intros f Hf. apply Hdl in Hf as [x [Hx [[H _] | [H _]]]].
      + left. apply (AP x f (Hch x Hx)) in H. apply H.
      + right. apply (Am x f (Hch x Hx)) in H. apply H.
    - intros f Hf Hn HQ. apply Hon; [apply Hdqo; split; assumption | intros C; apply Hn; apply Hdqn in C; apply C]. }
  set (C := norm (cand_rule_s (cUd m (dl_map dl chs)) dl chs r)).
  assert (HC : cand_ok dqo dqn [r] C).
  { intros r1 E1 vs [<- | []] Hvs Hd. unfold C. apply (proj1 (norm_spec _)).
    apply (cand_rule_seed (cUd m (dl_map dl chs)) qs U dl chs r (head r, vs)); [exact (ivm_agg_scoped r Hok) | exact Hsrc | exact Hq |].
    destruct Hd as [[H1 H2] | [H1 H2]];
      [exact (cand_complete dqo dqn U dl chs r E1 vs HUo Hon Hno Hdlr H1 H2 Hvs) |
       exact (cand_complete dqn dqo U dl chs r E1 vs HUn Hno Hon Hdlr H1 H2 Hvs)]. }
  assert (HCh : forall c, In c C -> fst c = head r).
  { intros c Hc. apply (cand_rule_s_head (cUd m (dl_map dl chs)) dl chs r c).
    apply (proj1 (norm_spec (cand_rule_s (cUd m (dl_map dl chs)) dl chs r))). exact Hc. }
  assert (HOq : forall f, In f O <-> In f (rule_out dqo r)) by (intros f; rewrite HO; apply Hro).
  pose proof (ivm_agg_spec_c r e dqo dqn O C Hok He HC HCh HOq) as Hspec.
  assert (Hreg : forall c : fact, regroup_m m r e (snd c) = regroup dqn r e (snd c)).
  { intros c. apply (regroup_m_eq m qs dqn r e (snd c) Wm AQn Hq). }
  assert (Hout : forall g, In g (ivm_agg_out_dl P m dl chs r e O) <-> In g (ivm_agg_out_c dqn r e O C)).
  { intros g. unfold ivm_agg_out_dl, ivm_agg_out_cs, ivm_agg_out_c. cbv zeta. rewrite !in_app_iff, !in_flat_map, !filter_In, key_in_set.
    split; (intros [H | [c [Hc H]]]; [left; exact H | right; exists c; split; [exact Hc |]]);
      [rewrite <- Hreg | rewrite Hreg]; exact H. }
  intros f. unfold ivm_agg_out_m. fold dl. rewrite Hout, Hspec. symmetry. apply Hrn.
Qed.
