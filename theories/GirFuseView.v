(** * Fusion, part (iii) foundation: a view moved into its only reader

    GirGen computes each view (a rule's rows) as its own definition, a
    global that later definitions read. A view read by one definition only
    (app's [items], global 15, read only by [response]) can be computed
    inside that reader instead: the reader [dq] becomes [XGLet dp dq'],
    [dq'] being [dq] with the view's global [c] renamed to the [XGLet]'s
    own ([c'], the reader's position), and the view's definition becomes
    the empty array ([XPrim PArr [XNil]]: [compile] refuses [GA] constants).

    That is a program-level step, not a rewrite of one expression: the
    globals of the fused run differ from the original's at [c], and every
    other definition and the main must not read [c] ([rdc]). The view and
    the reader must not contain [XGLet] ([gok]: their globals are renamed)
    and must read only globals before their own position, as GirGen's do.

    It changes no work by itself (the view is computed once either way);
    it makes the cross-definition fusion of (iii)-(iv) an expression-level
    one: the reader's code and the view's code are one expression, which
    the expression passes ([refines], [GirFuse.fz], [GirFuseGroup.gz]) can
    rewrite, e.g. dropping the view's code once the reader no longer reads
    it (the reader's success then has to imply the view's).

    - [geval_exc]: an expression that does not read global [c] evaluates
      alike in two global environments that differ only at [c].
    - [geval_gren]: renaming globals ([gren]) is evaluation in a global
      environment that agrees through the renaming.
    - [inl]: the step for chosen positions [p < q], checked;
      [inl_ok]: a refinement of the program, for [ni] = the number of
      inputs. [vpick] chooses the positions (untrusted); [view_prog],
      [fuse_view] (after [GirFuseGroup.fuse_all]), [fuse_view_ok] and its
      corollary for the step programs ([fuse_view_step_ok]). *)

From Stdlib Require Import ZArith String List Bool Lia.
From OC Require Import Types Order Expr Rules Plan Gir GirGen GirFuse GirFuseGroup.
Import ListNotations.

(** ** Which globals an expression reads *)

Fixpoint rdc (c : nat) (e : ge) {struct e} : bool :=
  match e with
  | XGlob j => Nat.eqb j c
  | XVar _ | XConst _ | XNil | XBail => false
  | XWith es b => existsb (rdc c) es || rdc c b
  | XTup es | XPrim _ es => existsb (rdc c) es
  | XProj _ _ a | XInl a | XInr a => rdc c a
  | XLet a b | XCons a b | XGLet a b => rdc c a || rdc c b
  | XIf a b d | XCase a b d | XFoldR a b d | XMatchL a b d => rdc c a || rdc c b || rdc c d
  | XRange a b d f | XWhile a b d f => rdc c a || rdc c b || rdc c d || rdc c f
  end.

(** No [XGLet], and every global read satisfies [P]. *)
Fixpoint gok (P : nat -> bool) (e : ge) {struct e} : bool :=
  match e with
  | XGlob j => P j
  | XVar _ | XConst _ | XNil | XBail => true
  | XGLet _ _ => false
  | XWith es b => forallb (gok P) es && gok P b
  | XTup es | XPrim _ es => forallb (gok P) es
  | XProj _ _ a | XInl a | XInr a => gok P a
  | XLet a b | XCons a b => gok P a && gok P b
  | XIf a b d | XCase a b d | XFoldR a b d | XMatchL a b d => gok P a && gok P b && gok P d
  | XRange a b d f | XWhile a b d f => gok P a && gok P b && gok P d && gok P f
  end.

Fixpoint gren (s : nat -> nat) (e : ge) {struct e} : ge :=
  match e with
  | XGlob j => XGlob (s j)
  | XVar _ | XConst _ | XNil | XBail => e
  | XLet a b => XLet (gren s a) (gren s b)
  | XWith es b => XWith (map (gren s) es) (gren s b)
  | XIf a b d => XIf (gren s a) (gren s b) (gren s d)
  | XTup es => XTup (map (gren s) es)
  | XProj n i a => XProj n i (gren s a)
  | XInl a => XInl (gren s a)
  | XInr a => XInr (gren s a)
  | XCase a l r => XCase (gren s a) (gren s l) (gren s r)
  | XCons a b => XCons (gren s a) (gren s b)
  | XFoldR l i b => XFoldR (gren s l) (gren s i) (gren s b)
  | XRange lo hi i b => XRange (gren s lo) (gren s hi) (gren s i) (gren s b)
  | XWhile n st c b => XWhile (gren s n) (gren s st) (gren s c) (gren s b)
  | XGLet a b => XGLet (gren s a) (gren s b)
  | XMatchL l n c => XMatchL (gren s l) (gren s n) (gren s c)
  | XPrim p es => XPrim p (map (gren s) es)
  end.

Ltac andb_split :=
  repeat match goal with
  | H : (_ && _) = true |- _ => apply andb_true_iff in H as [? ?]
  | H : (_ || _) = false |- _ => apply orb_false_iff in H as [? ?]
  end.

(** ** Global environments that differ at [c] only *)

Definition exc (c : nat) (G G' : list gv) : Prop :=
  length G = length G' /\ c < length G /\ forall j, j <> c -> nth_error G' j = nth_error G j.

Lemma exc_app : forall c G G' v, exc c G G' -> exc c (G ++ [v]) (G' ++ [v]).
Proof.
  intros c G G' v [L [C A]]. split; [rewrite !length_app; cbn; lia |]. split; [rewrite length_app; cbn; lia |].
  intros j Hj. destruct (Nat.lt_ge_cases j (length G)) as [Lt|Ge].
  - rewrite !nth_error_app1 by lia. apply A, Hj.
  - rewrite !nth_error_app2 by lia. rewrite L. reflexivity.
Qed.

Lemma gevals_exc : forall es c G G' rho,
  Forall (fun e => forall c G G' rho, exc c G G' -> rdc c e = false -> geval G' rho e = geval G rho e) es ->
  exc c G G' -> existsb (rdc c) es = false -> gevals G' rho es = gevals G rho es.
Proof.
  induction es as [|e es IH]; intros c G G' rho F X R; [reflexivity |].
  inversion F; subst. cbn [existsb] in R. andb_split. cbn [gevals].
  erewrite H1 by eassumption. erewrite IH by eassumption. reflexivity.
Qed.

Theorem geval_exc : forall e c G G' rho, exc c G G' -> rdc c e = false -> geval G' rho e = geval G rho e.
Proof.
  induction e as [ i | i | c0 | a b IHa IHb | es b IHes IHb | c0 a b IHc IHa IHb | es IHes | n i a IHa | a IHa | a IHa
                 | a l r IHa IHl IHr | | h t IHh IHt | l i b IHl IHi IHb | lo hi i b IHlo IHhi IHi IHb
                 | n s c0 b IHn IHs IHc IHb | a b IHa IHb | l n c0 IHl IHn IHc | p es IHes | ] using fge_ind;
    intros c G G' rho X R; cbn [rdc] in R; andb_split.
  - reflexivity.
  - cbn [geval]. destruct X as [_ [_ A]]. apply A. intros ->. rewrite Nat.eqb_refl in R. discriminate.
  - reflexivity.
  - cbn [geval]. erewrite IHa by eassumption. destruct (geval G rho a); [| reflexivity]. eapply IHb; eassumption.
  - rewrite !geval_with. erewrite gevals_exc by eassumption. destruct (gevals G rho es); [| reflexivity].
    eapply IHb; eassumption.
  - cbn [geval]. erewrite IHc, IHa, IHb by eassumption. reflexivity.
  - rewrite !geval_tup. erewrite gevals_exc by eassumption. reflexivity.
  - cbn [geval]. erewrite IHa by eassumption. reflexivity.
  - cbn [geval]. erewrite IHa by eassumption. reflexivity.
  - cbn [geval]. erewrite IHa by eassumption. reflexivity.
  - cbn [geval]. erewrite IHa by eassumption. destruct (geval G rho a) as [[]|]; try reflexivity; eapply IHl || eapply IHr; eassumption.
  - reflexivity.
  - cbn [geval]. erewrite IHh, IHt by eassumption. reflexivity.
  - rewrite !geval_foldr. erewrite IHl, IHi by eassumption.
    destruct (geval G rho l) as [[]|]; try reflexivity. destruct (geval G rho i) as [vi|]; [| reflexivity].
    induction l0 as [|x xs IHx]; [reflexivity |]. cbn [foldr_go]. rewrite IHx.
    destruct (foldr_go G rho b vi xs); [eapply IHb; eassumption | reflexivity].
  - rewrite !geval_range. erewrite IHlo, IHhi, IHi by eassumption.
    destruct (geval G rho lo) as [[]|]; try reflexivity. destruct (geval G rho hi) as [[]|]; try reflexivity.
    destruct (geval G rho i) as [vi|]; [| reflexivity].
    induction (Z.to_nat (n0 - n)) as [|k IHk]; [reflexivity |]. cbn [range_go]. rewrite IHk.
    destruct (range_go G rho b n0 vi k); [eapply IHb; eassumption | reflexivity].
  - rewrite !geval_while'. erewrite IHn, IHs by eassumption.
    destruct (geval G rho n) as [[]|]; try reflexivity. destruct (geval G rho s) as [s0|]; [| reflexivity].
    generalize s0. induction (Z.to_nat n0) as [|k IHk]; intros st; [reflexivity |]. cbn [while_go].
    erewrite IHc, IHb by eassumption.
    destruct (geval G (st :: rho) c0) as [[| [] | | | | | | | | |]|]; try reflexivity.
    destruct (geval G (st :: rho) b); [apply IHk | reflexivity].
  - cbn [geval]. erewrite IHa by eassumption. destruct (geval G rho a) as [v|]; [| reflexivity].
    eapply IHb; [apply exc_app; exact X | eassumption].
  - rewrite !geval_matchl'. erewrite IHl by eassumption.
    destruct (geval G rho l) as [[| | | | | | | [|h t] | | |]|]; try reflexivity; [eapply IHn | eapply IHc]; eassumption.
  - rewrite !geval_prim. erewrite gevals_exc by eassumption. reflexivity.
  - reflexivity.
Qed.

(** ** Renaming globals *)

Definition gagree (P : nat -> bool) (s : nat -> nat) (G G' : list gv) : Prop :=
  forall j, P j = true -> nth_error G' (s j) = nth_error G j.

Lemma gevals_gren : forall es P s G G' rho,
  Forall (fun e => forall P s G G' rho, gok P e = true -> gagree P s G G' -> geval G' rho (gren s e) = geval G rho e) es ->
  forallb (gok P) es = true -> gagree P s G G' -> gevals G' rho (map (gren s) es) = gevals G rho es.
Proof.
  induction es as [|e es IH]; intros P s G G' rho F K A; [reflexivity |].
  inversion F; subst. cbn [forallb] in K. andb_split. cbn [map gevals].
  erewrite H1 by eassumption. erewrite IH by eassumption. reflexivity.
Qed.

Theorem geval_gren : forall e P s G G' rho, gok P e = true -> gagree P s G G' -> geval G' rho (gren s e) = geval G rho e.
Proof.
  induction e as [ i | i | c0 | a b IHa IHb | es b IHes IHb | c0 a b IHc IHa IHb | es IHes | n i a IHa | a IHa | a IHa
                 | a l r IHa IHl IHr | | h t IHh IHt | l i b IHl IHi IHb | lo hi i b IHlo IHhi IHi IHb
                 | n s0 c0 b IHn IHs IHc IHb | a b IHa IHb | l n c0 IHl IHn IHc | p es IHes | ] using fge_ind;
    intros P s G G' rho K A; cbn [gok] in K; andb_split; cbn [gren].
  - reflexivity.
  - cbn [geval]. apply A, K.
  - reflexivity.
  - cbn [geval]. erewrite IHa by eassumption. destruct (geval G rho a); [| reflexivity]. eapply IHb; eassumption.
  - rewrite !geval_with. erewrite gevals_gren by eassumption. destruct (gevals G rho es); [| reflexivity].
    eapply IHb; eassumption.
  - cbn [geval]. erewrite IHc, IHa, IHb by eassumption. reflexivity.
  - rewrite !geval_tup. erewrite gevals_gren by eassumption. reflexivity.
  - cbn [geval]. erewrite IHa by eassumption. reflexivity.
  - cbn [geval]. erewrite IHa by eassumption. reflexivity.
  - cbn [geval]. erewrite IHa by eassumption. reflexivity.
  - cbn [geval]. erewrite IHa by eassumption. destruct (geval G rho a) as [[]|]; try reflexivity; eapply IHl || eapply IHr; eassumption.
  - reflexivity.
  - cbn [geval]. erewrite IHh, IHt by eassumption. reflexivity.
  - rewrite !geval_foldr. erewrite IHl, IHi by eassumption.
    destruct (geval G rho l) as [[]|]; try reflexivity. destruct (geval G rho i) as [vi|]; [| reflexivity].
    induction l0 as [|x xs IHx]; [reflexivity |]. cbn [foldr_go]. rewrite IHx.
    destruct (foldr_go G rho b vi xs); [eapply IHb; eassumption | reflexivity].
  - rewrite !geval_range. erewrite IHlo, IHhi, IHi by eassumption.
    destruct (geval G rho lo) as [[]|]; try reflexivity. destruct (geval G rho hi) as [[]|]; try reflexivity.
    destruct (geval G rho i) as [vi|]; [| reflexivity].
    induction (Z.to_nat (n0 - n)) as [|k IHk]; [reflexivity |]. cbn [range_go]. rewrite IHk.
    destruct (range_go G rho b n0 vi k); [eapply IHb; eassumption | reflexivity].
  - rewrite !geval_while'. erewrite IHn, IHs by eassumption.
    destruct (geval G rho n) as [[]|]; try reflexivity. destruct (geval G rho s0) as [st0|]; [| reflexivity].
    generalize st0. induction (Z.to_nat n0) as [|k IHk]; intros st; [reflexivity |]. cbn [while_go].
    erewrite IHc, IHb by eassumption.
    destruct (geval G (st :: rho) c0) as [[| [] | | | | | | | | |]|]; try reflexivity.
    destruct (geval G (st :: rho) b); [apply IHk | reflexivity].
  - discriminate.
  - rewrite !geval_matchl'. erewrite IHl by eassumption.
    destruct (geval G rho l) as [[| | | | | | | [|h t] | | |]|]; try reflexivity; [eapply IHn | eapply IHc]; eassumption.
  - rewrite !geval_prim. erewrite gevals_gren by eassumption. reflexivity.
  - reflexivity.
Qed.

(** ** Runs of definitions *)

Lemma run_defs_app : forall A B G, run_defs G (A ++ B) =
  match run_defs G A with Some G1 => run_defs G1 B | None => None end.
Proof.
  induction A as [|d A IH]; intros B G; [reflexivity |]. cbn [app run_defs].
  destruct (geval G [] d); [apply IH | reflexivity].
Qed.

Lemma run_defs_ext : forall A G G1, run_defs G A = Some G1 -> exists ext, G1 = G ++ ext /\ length ext = length A.
Proof.
  induction A as [|d A IH]; intros G G1 H; cbn [run_defs] in H.
  - injection H as <-. exists []. rewrite app_nil_r. split; reflexivity.
  - destruct (geval G [] d) as [v|]; [| discriminate]. destruct (IH _ _ H) as [ext [-> L]].
    exists (v :: ext). rewrite <- app_assoc. split; [reflexivity | cbn; rewrite L; reflexivity].
Qed.

Lemma run_defs_exc : forall ds c G G' G1', exc c G G' -> forallb (fun d => negb (rdc c d)) ds = true ->
  run_defs G' ds = Some G1' -> exists G1, run_defs G ds = Some G1 /\ exc c G1 G1'.
Proof.
  induction ds as [|d ds IH]; intros c G G' G1' X F H; cbn [run_defs] in *.
  - injection H as <-. exists G. split; [reflexivity | exact X].
  - cbn [forallb] in F. apply andb_true_iff in F as [Fd F]. apply negb_true_iff in Fd.
    rewrite (geval_exc d c G G' [] X Fd) in H. destruct (geval G [] d) as [v|]; [| discriminate].
    eapply IH; [apply exc_app, X | exact F | exact H].
Qed.

Lemma grens_id : forall es P, Forall (fun e => forall P, gok P e = true -> gren (fun j => j) e = e) es ->
  forallb (gok P) es = true -> map (gren (fun j => j)) es = es.
Proof.
  induction es as [|e es IH]; intros P F K; [reflexivity |]. inversion F; subst. cbn [forallb] in K. andb_split.
  cbn [map]. erewrite H1 by eassumption. erewrite IH by eassumption. reflexivity.
Qed.

Lemma gren_id : forall e P, gok P e = true -> gren (fun j => j) e = e.
Proof.
  induction e as [ i | i | c0 | a b IHa IHb | es b IHes IHb | c0 a b IHc IHa IHb | es IHes | n i a IHa | a IHa | a IHa
                 | a l r IHa IHl IHr | | h t IHh IHt | l i b IHl IHi IHb | lo hi i b IHlo IHhi IHi IHb
                 | n s0 c0 b IHn IHs IHc IHb | a b IHa IHb | l n c0 IHl IHn IHc | p es IHes | ] using fge_ind;
    intros P K; cbn [gok] in K; andb_split; cbn [gren]; try discriminate;
    repeat match goal with
    | IH : forall P, gok P ?x = true -> gren _ ?x = ?x, H : gok _ ?x = true |- _ => rewrite (IH _ H); clear IH
    | IH : Forall _ ?es, H : forallb (gok _) ?es = true |- _ => rewrite (grens_id es _ IH H); clear IH
    end; reflexivity.
Qed.

(** ** The step *)

Definition xnil_arr : ge := XPrim PArr [XNil].

Definition vsig (c c' j : nat) : nat := if Nat.eqb j c then c' else j.

(** Definition [p] (global [ni + p]) moved into definition [q], its only
    reader. *)
Definition inl (ni p q : nat) (ds : list ge) (m : ge) : option (list ge) :=
  let c := ni + p in
  let c' := ni + q in
  match skipn p ds with
  | dp :: rest =>
      match skipn (q - S p) rest with
      | dq :: post =>
          let mid := firstn (q - S p) rest in
          if Nat.ltb p q && gok (fun j => Nat.ltb j c) dp && gok (fun j => Nat.ltb j c') dq
             && forallb (fun d => negb (rdc c d)) (mid ++ post) && negb (rdc c m)
          then Some (firstn p ds ++ xnil_arr :: mid ++ XGLet dp (gren (vsig c c') dq) :: post)
          else None
      | [] => None
      end
  | [] => None
  end.

Theorem inl_ok : forall ni p q ds m ds' inputs v, length inputs = ni -> inl ni p q ds m = Some ds' ->
  run_prog (mk_gprog ds' m) inputs = Some v -> run_prog (mk_gprog ds m) inputs = Some v.
Proof.
  intros ni p q ds m ds' inputs v Ln Hi Hr. unfold inl in Hi.
  destruct (skipn p ds) as [|dp rest] eqn:E1; [discriminate |].
  destruct (skipn (q - S p) rest) as [|dq post] eqn:E2; [discriminate |].
  set (mid := firstn (q - S p) rest) in Hi.
  destruct (Nat.ltb p q && _ && _ && _ && _) eqn:C; [| discriminate].
  apply andb_true_iff in C as [C Hm]. apply andb_true_iff in C as [C Hf]. apply andb_true_iff in C as [C Hq].
  apply andb_true_iff in C as [Hpq Hp].
  apply Nat.ltb_lt in Hpq. apply negb_true_iff in Hm. injection Hi as <-.
  assert (Lp : length (firstn p ds) = p).
  { apply firstn_length_le. destruct (Nat.le_gt_cases p (length ds)) as [|G]; [assumption |].
    rewrite skipn_all2 in E1 by lia. discriminate. }
  assert (Lm : length mid = q - S p).
  { unfold mid. apply firstn_length_le. destruct (Nat.le_gt_cases (q - S p) (length rest)) as [|G]; [assumption |].
    rewrite skipn_all2 in E2 by lia. discriminate. }
  assert (Ed : ds = firstn p ds ++ dp :: mid ++ dq :: post).
  { unfold mid. rewrite <- E2, firstn_skipn, <- E1, firstn_skipn. reflexivity. }
  rewrite forallb_app in Hf. apply andb_true_iff in Hf as [Hmid Hpost].
  unfold run_prog in *. cbn [gp_defs gp_main] in *. rewrite Ed. rewrite run_defs_app in *.
  destruct (run_defs inputs (firstn p ds)) as [G0|] eqn:R0; [| discriminate].
  destruct (run_defs_ext _ _ _ R0) as [e0 [-> Le0]].
  set (G0 := inputs ++ e0) in *.
  assert (LG0 : length G0 = ni + p) by (unfold G0; rewrite length_app; lia).
  cbn [run_defs] in Hr. unfold xnil_arr in Hr. rewrite geval_prim in Hr. cbn [gevals geval prim_sem] in Hr. rewrite run_defs_app in Hr.
  destruct (run_defs (G0 ++ [GA []]) mid) as [G1'|] eqn:R1; [| discriminate].
  cbn [run_defs geval] in Hr.
  destruct (geval G1' [] dp) as [X|] eqn:EX; [| discriminate].
  destruct (geval (G1' ++ [X]) [] (gren (vsig (ni + p) (ni + q)) dq)) as [Y|] eqn:EY; [| discriminate].
  destruct (run_defs_ext _ _ _ R1) as [e1 [EG1' Le1]].
  (* the view's value, in the original run *)
  assert (EX0 : geval G0 [] dp = Some X).
  { rewrite <- EX. pose proof (geval_gren dp _ (fun j => j) G0 G1' [] Hp) as Hg. rewrite (gren_id dp _ Hp) in Hg.
    symmetry. apply Hg.
    intros j Hj. apply Nat.ltb_lt in Hj. rewrite EG1', <- app_assoc, nth_error_app1 by lia. reflexivity. }
  cbn [run_defs]. rewrite EX0, run_defs_app.
  (* the definitions between: the original run has [X] at [ni + p], the fused [GA []] *)
  assert (X0 : exc (ni + p) (G0 ++ [X]) (G0 ++ [GA []])).
  { split; [rewrite !length_app; reflexivity |]. split; [rewrite length_app; cbn; lia |].
    intros j Hj. destruct (Nat.lt_ge_cases j (length G0)) as [Lt|Ge].
    - rewrite !nth_error_app1 by lia. reflexivity.
    - rewrite !nth_error_app2 by lia. destruct (j - length G0) as [|k] eqn:Ek; [lia | destruct k; reflexivity]. }
  destruct (run_defs_exc mid (ni + p) (G0 ++ [X]) (G0 ++ [GA []]) G1' X0 Hmid R1) as [G1 [R1o X1]].
  rewrite R1o. cbn [run_defs].
  destruct (run_defs_ext _ _ _ R1o) as [e1o [EG1 _]].
  assert (LG1' : length G1' = ni + q) by (rewrite EG1', !length_app, Le1; cbn; lia).
  assert (EY0 : geval G1 [] dq = Some Y).
  { rewrite <- EY. symmetry. eapply geval_gren; [exact Hq |]. intros j Hj. apply Nat.ltb_lt in Hj. unfold vsig.
    destruct (Nat.eqb j (ni + p)) eqn:Ej.
    - apply Nat.eqb_eq in Ej. subst j. rewrite nth_error_app2, LG1', Nat.sub_diag by lia. cbn.
      rewrite EG1, <- app_assoc, nth_error_app2 by lia. rewrite LG0, Nat.sub_diag. reflexivity.
    - apply Nat.eqb_neq in Ej. rewrite nth_error_app1 by lia. destruct X1 as [_ [_ A1]]. apply A1, Ej. }
  rewrite EY0.
  destruct (run_defs (G1' ++ [Y]) post) as [G2'|] eqn:R2; [| discriminate].
  destruct (run_defs_exc post (ni + p) (G1 ++ [Y]) (G1' ++ [Y]) G2' (exc_app _ _ _ _ X1) Hpost R2) as [G2 [R2o X2]].
  rewrite R2o. rewrite <- Hr. symmetry. apply (geval_exc m (ni + p) G2 G2' [] X2 Hm).
Qed.

(** ** Where (untrusted) *)

(** A view as GirGen leaves it after the group point: its row input
    merged with its sorted rows. *)
Definition vshape (e : ge) : bool :=
  match e with
  | XPrim PArr [XPrim (PMergeRows _) [XPrim PToList [XGlob _]; XPrim (PSortRows _) [_]]] => true
  | _ => false
  end.

Fixpoint readers (c i : nat) (ds : list ge) : list nat :=
  match ds with
  | [] => []
  | d :: r => if rdc c d then i :: readers c (S i) r else readers c (S i) r
  end.

Fixpoint vpick_go (ni i : nat) (ds rest : list ge) (m : ge) : option (nat * nat) :=
  match rest with
  | [] => None
  | d :: r =>
      match vshape d, readers (ni + i) 0 ds with
      | true, [q] => if negb (rdc (ni + i) m) then Some (i, q) else vpick_go ni (S i) ds r m
      | _, _ => vpick_go ni (S i) ds r m
      end
  end.

Definition view_prog (ni : nat) (pr : gprog) : gprog :=
  match vpick_go ni 0 (gp_defs pr) (gp_defs pr) (gp_main pr) with
  | Some (p, q) =>
      match inl ni p q (gp_defs pr) (gp_main pr) with
      | Some ds' => mk_gprog ds' (gp_main pr)
      | None => pr
      end
  | None => pr
  end.

Theorem view_prog_ok : forall pr inputs v, run_prog (view_prog (length inputs) pr) inputs = Some v -> run_prog pr inputs = Some v.
Proof.
  intros [ds m] inputs v H. unfold view_prog in H. cbn [gp_defs gp_main] in H.
  destruct (vpick_go _ _ _ _ _) as [[p q]|]; [| exact H].
  destruct (inl _ p q ds m) as [ds'|] eqn:E; [| exact H].
  exact (inl_ok _ p q ds m ds' inputs v eq_refl E H).
Qed.

(** The whole pass, for a program of [ni] inputs. *)
Definition fuse_view (ni : nat) (p : gprog) : gprog := view_prog ni (fuse_all p).

Theorem fuse_view_ok : forall p inputs v, run_prog (fuse_view (length inputs) p) inputs = Some v -> run_prog p inputs = Some v.
Proof. intros p inputs v H. apply fuse_all_ok, view_prog_ok, H. Qed.

Corollary fuse_view_step_ok : forall p ins tabs r,
  GirGen.ir_step_ref (fuse_view (length ins + length tabs) p) ins tabs = Some r -> GirGen.ir_step_ref p ins tabs = Some r.
Proof.
  intros p ins tabs r H. unfold GirGen.ir_step_ref in *.
  assert (L : length ins + length tabs = length (map raw_rows ins ++ tabs)) by (rewrite length_app, length_map; reflexivity).
  rewrite L in H. destruct (run_prog (fuse_view _ p) _) as [v|] eqn:E; [| discriminate].
  rewrite (fuse_view_ok _ _ _ E). exact H.
Qed.

Print Assumptions fuse_view_ok.
Print Assumptions fuse_view_step_ok.
