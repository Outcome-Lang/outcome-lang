(** * The code generator: ol programs to GIR, and its correctness

    A program is compiled into one GIR program ([gen]) that computes a whole
    tick: its inputs are the facts of every declared relation (as lists of
    boxed arguments), it converts them into native tables (sorted arrays of
    rows), evaluates each stratum's rules as loops over the tables, and
    returns the output and next-state relations' rows. [gen_run_spec]: when
    the generated program returns, it returns exactly [tick]'s next state
    and outputs.

    Rule bodies are compiled from the plans of [Plan.gbody], whose solutions
    are proved to be the reference solutions over any sound candidate
    source ([Plan.gbody_iff]); here the source is a table, and the GIR loops
    compute exactly [Plan.gexec] over it. *)

From Stdlib Require Import ZArith String List Bool Lia Sorting.Sorted.
From OC Require Import Types Order Expr Rules Safety Plan Gir GirFacts.
Import ListNotations.

Definition obind {A B} (o : option A) (f : A -> option B) : option B :=
  match o with Some x => f x | None => None end.

Local Notation "'do' x <- a ; b" := (obind a (fun x => b))
  (at level 200, x name, a at level 100, b at level 200).

(** ** Expressions *)

Definition lift (pos : nat -> nat) (i : nat) : nat := match i with O => O | S j => S (pos j) end.

(** Integer arithmetic nested in integer arithmetic is fused into one
    [PArith]: its intermediate values are the evaluator's, so they may leave
    the native range as long as the result does not ([PArith]'s template,
    over the leaves as arguments). *)
Definition is_arith (o : binop) : bool := match o with OAdd | OSub | OMul | ODiv | OMod => true | _ => false end.

(** Code as a template over arguments, when it is integer arithmetic. *)
Definition as_arith (x : ge) : option (ctree * list ge) :=
  match x with
  | XPrim (PArith t) xs => Some (t, xs)
  | XPrim (PBin o) [p; q] => if is_arith o then Some (CBin o (CVar 0) (CVar 1), [p; q]) else None
  | _ => None
  end.

Definition arith_part (x : ge) : ctree * list ge := match as_arith x with Some r => r | None => (CVar 0, [x]) end.

(** A template's arguments shifted by [k]. *)
Fixpoint tshift (k : nat) (t : ctree) : ctree :=
  match t with
  | CVar i => CVar (k + i)
  | CBin o a b => CBin o (tshift k a) (tshift k b)
  | _ => t
  end.

Fixpoint cg_expr (ns : nat) (pos : nat -> nat) (e : ctree) : option ge :=
  match e with
  | CVar i => Some (if Nat.ltb i ns then XVar (pos i) else XBail)
  | CNone => Some XBail
  | CConst v => match enc v with Some g => Some (XConst g) | None => None end
  | CUn o a => do a' <- cg_expr ns pos a; Some (XPrim (PUn o) [a'])
  | CBin o a b =>
      do a' <- cg_expr ns pos a; do b' <- cg_expr ns pos b;
      Some (if is_arith o then
              match as_arith a', as_arith b' with
              | None, None => XPrim (PBin o) [a'; b']
              | _, _ => XPrim (PArith (CBin o (fst (arith_part a')) (tshift (length (snd (arith_part a'))) (fst (arith_part b')))))
                              (snd (arith_part a') ++ snd (arith_part b'))
              end
            else XPrim (PBin o) [a'; b'])
  | CPair a b => do a' <- cg_expr ns pos a; do b' <- cg_expr ns pos b; Some (XTup [a'; b'])
  | CFst a => do a' <- cg_expr ns pos a; Some (XProj 2 0 a')
  | CSnd a => do a' <- cg_expr ns pos a; Some (XProj 2 1 a')
  | CInl a => do a' <- cg_expr ns pos a; Some (XInl a')
  | CInr a => do a' <- cg_expr ns pos a; Some (XInr a')
  | CCase a l r =>
      do a' <- cg_expr ns pos a; do l' <- cg_expr (S ns) (lift pos) l; do r' <- cg_expr (S ns) (lift pos) r;
      Some (XCase a' l' r')
  | CIf c a b => do c' <- cg_expr ns pos c; do a' <- cg_expr ns pos a; do b' <- cg_expr ns pos b; Some (XIf c' a' b')
  | CLet a b => do a' <- cg_expr ns pos a; do b' <- cg_expr (S ns) (lift pos) b; Some (XLet a' b')
  | CNil => Some XNil
  | CCons h t => do h' <- cg_expr ns pos h; do t' <- cg_expr ns pos t; Some (XCons h' t')
  | CFold l i b =>
      do l' <- cg_expr ns pos l; do i' <- cg_expr ns pos i; do b' <- cg_expr (S (S ns)) (lift (lift pos)) b;
      Some (XFoldR l' i' b')
  end.

(** A native local environment standing for a slot list. *)
Definition envr (ns : nat) (pos : nat -> nat) (rho : list gv) (sv : list value) : Prop :=
  length sv = ns /\ forall i, i < ns -> exists g, nth_error rho (pos i) = Some g /\ dec g = nth_error sv i.

Lemma envr_lift : forall ns pos rho sv g v, envr ns pos rho sv -> dec g = Some v ->
  envr (S ns) (lift pos) (g :: rho) (v :: sv).
Proof.
  intros ns pos rho sv g v [Hl H] Hg. split; [cbn; f_equal; exact Hl |].
  intros [|i] Hi; cbn [lift nth_error]; [exists g; auto |]. apply H. lia.
Qed.

Ltac obind_inv :=
  repeat match goal with
  | H : obind ?o _ = Some _ |- _ =>
      let x := fresh "x" in let E := fresh "E" in destruct o as [x|] eqn:E; [cbn [obind] in H | discriminate H]
  | H : Some _ = Some _ |- _ => injection H as <-
  end.

Lemma dec_list_inv : forall xs v, dec (GL xs) = Some v ->
  exists vs, decs xs = Some vs /\ v = list_to_value vs.
Proof.
  intros xs v H. rewrite dec_gl in H. destruct (decs xs) as [vs|]; [| discriminate].
  injection H as <-. eauto.
Qed.

(** A template over arguments standing for an expression. *)
Fixpoint tmpl_ok (t : ctree) (n : nat) : bool :=
  match t with
  | CVar i => Nat.ltb i n
  | CBin o a b => tmpl_ok a n && tmpl_ok b n
  | _ => false
  end.

Definition tmpl_rep (ns : nat) (pos : nat -> nat) (e t : ctree) (xs : list ge) : Prop :=
  tmpl_ok t (length xs) = true /\
  forall G rho sv gs, envr ns pos rho sv -> gevals G rho xs = Some gs -> exists vs, decs gs = Some vs /\ teval vs t = teval sv e.

Lemma tmpl_app_l : forall t vs1 vs2, tmpl_ok t (length vs1) = true -> teval (vs1 ++ vs2) t = teval vs1 t.
Proof.
  induction t; intros vs1 vs2 H; cbn in H |- *; try discriminate.
  - apply PeanoNat.Nat.ltb_lt in H. apply nth_error_app1, H.
  - apply andb_true_iff in H as [H1 H2]. rewrite (IHt1 vs1 vs2 H1), (IHt2 vs1 vs2 H2). reflexivity.
Qed.

Lemma tmpl_shift : forall t vs1 vs2, tmpl_ok t (length vs2) = true -> teval (vs1 ++ vs2) (tshift (length vs1) t) = teval vs2 t.
Proof.
  induction t; intros vs1 vs2 H; cbn in H |- *; try discriminate.
  - rewrite nth_error_app2 by lia. f_equal. lia.
  - apply andb_true_iff in H as [H1 H2]. rewrite (IHt1 vs1 vs2 H1), (IHt2 vs1 vs2 H2). reflexivity.
Qed.

Lemma tmpl_shift_ok : forall t k n, tmpl_ok t n = true -> tmpl_ok (tshift k t) (k + n) = true.
Proof.
  induction t; intros k n H; cbn in H |- *; try discriminate.
  - apply PeanoNat.Nat.ltb_lt in H. apply PeanoNat.Nat.ltb_lt. lia.
  - apply andb_true_iff in H as [H1 H2]. rewrite (IHt1 k n H1), (IHt2 k n H2). reflexivity.
Qed.

Lemma tmpl_weak : forall t n m, tmpl_ok t n = true -> n <= m -> tmpl_ok t m = true.
Proof.
  induction t; intros n m H L; cbn in H |- *; try discriminate.
  - apply PeanoNat.Nat.ltb_lt in H. apply PeanoNat.Nat.ltb_lt. lia.
  - apply andb_true_iff in H as [H1 H2]. rewrite (IHt1 n m H1 L), (IHt2 n m H2 L). reflexivity.
Qed.

Lemma gevals_length' : forall G rho es vs, gevals G rho es = Some vs -> length vs = length es.
Proof.
  induction es as [|e es IH]; intros vs H; cbn in H.
  - injection H as <-. reflexivity.
  - destruct (geval G rho e); [| discriminate]. destruct (gevals G rho es) as [r|] eqn:E; [| discriminate].
    injection H as <-. cbn. f_equal. exact (IH r eq_refl).
Qed.

Lemma decs_app : forall a b, decs (a ++ b) = match decs a, decs b with Some u, Some w => Some (u ++ w) | _, _ => None end.
Proof.
  unfold decs. induction a as [|x a IH]; intros b; cbn [app map all_some].
  - destruct (all_some (map dec b)); reflexivity.
  - destruct (dec x); [| reflexivity]. rewrite IH. destruct (all_some (map dec a)); [| reflexivity].
    destruct (all_some (map dec b)); reflexivity.
Qed.

Lemma gevals_app : forall G rho a b gs, gevals G rho (a ++ b) = Some gs ->
  exists ga gb, gevals G rho a = Some ga /\ gevals G rho b = Some gb /\ gs = ga ++ gb /\ length ga = length a.
Proof.
  induction a as [|x a IH]; intros b gs H; cbn [app gevals] in H |- *.
  - exists [], gs. auto.
  - destruct (geval G rho x) as [v|]; [| discriminate]. destruct (gevals G rho (a ++ b)) as [r|] eqn:E; [| discriminate].
    injection H as <-. destruct (IH b r E) as [ga [gb [Ea [Eb [-> L]]]]]. exists (v :: ga), gb. rewrite Ea.
    split; [reflexivity |]. split; [exact Eb |]. split; [reflexivity | cbn; f_equal; exact L].
Qed.

Lemma arith_part_rep : forall ns pos e x,
  (forall G rho sv g, envr ns pos rho sv -> geval G rho x = Some g -> exists v, dec g = Some v /\ teval sv e = Some v) ->
  (forall t xs, as_arith x = Some (t, xs) -> tmpl_rep ns pos e t xs) ->
  tmpl_rep ns pos e (fst (arith_part x)) (snd (arith_part x)).
Proof.
  intros ns pos e x M A. unfold arith_part. destruct (as_arith x) as [[t xs]|] eqn:E; [exact (A t xs eq_refl) |].
  cbn [fst snd]. split; [reflexivity |]. intros G rho sv gs Hr Hg. cbn [gevals] in Hg.
  destruct (geval G rho x) as [g|] eqn:Gx; [| discriminate]. injection Hg as <-.
  destruct (M G rho sv g Hr Gx) as [v [Dv Cv]]. exists [v]. unfold decs. cbn. rewrite Dv. split; [reflexivity | symmetry; exact Cv].
Qed.

Lemma fuse_rep : forall ns pos o a b ta xa tb xb, is_arith o = true -> tmpl_rep ns pos a ta xa -> tmpl_rep ns pos b tb xb ->
  tmpl_rep ns pos (CBin o a b) (CBin o ta (tshift (length xa) tb)) (xa ++ xb).
Proof.
  intros ns pos o a b ta xa tb xb _ [Ta Ra] [Tb Rb]. split.
  - cbn [tmpl_ok]. rewrite length_app, (tmpl_weak ta (length xa) (length xa + length xb) Ta ltac:(lia)), (tmpl_shift_ok tb (length xa) _ Tb). reflexivity.
  - intros G rho sv gs Hr Hg. destruct (gevals_app G rho xa xb gs Hg) as [ga [gb [Ea [Eb [-> La]]]]].
    destruct (Ra G rho sv ga Hr Ea) as [va [Da Ca]]. destruct (Rb G rho sv gb Hr Eb) as [vb [Db Cb]].
    exists (va ++ vb). rewrite decs_app, Da, Db. split; [reflexivity |].
    assert (Lva : length va = length xa) by (unfold decs in Da; rewrite (all_some_length _ _ Da), length_map; exact La).
    cbn [teval]. rewrite tmpl_app_l by (rewrite Lva; exact Ta). rewrite <- Lva, tmpl_shift.
    + rewrite Ca, Cb. reflexivity.
    + assert (Lvb : length vb = length xb).
      { unfold decs in Db. rewrite (all_some_length _ _ Db), length_map. exact (gevals_length' _ _ _ _ Eb). }
      rewrite Lvb. exact Tb.
Qed.

Lemma fuse_main : forall ns pos e t xs G rho sv g, tmpl_rep ns pos e t xs -> envr ns pos rho sv ->
  geval G rho (XPrim (PArith t) xs) = Some g -> exists v, dec g = Some v /\ teval sv e = Some v.
Proof.
  intros ns pos e t xs G rho sv g [_ R] Hr Hg. rewrite geval_prim in Hg.
  destruct (gevals G rho xs) as [gs|] eqn:Gs; [| discriminate].
  destruct (R G rho sv gs Hr Gs) as [vs [Dvs Cvs]]. cbn [prim_sem] in Hg. rewrite Dvs, Cvs in Hg.
  destruct (teval sv e) as [v|]; [| discriminate]. exists v. split; [apply enc_dec, Hg | reflexivity].
Qed.

Theorem cg_expr_ok2 : forall e ns pos x, cg_expr ns pos e = Some x ->
  (forall G rho sv g, envr ns pos rho sv -> geval G rho x = Some g -> exists v, dec g = Some v /\ teval sv e = Some v) /\
  (forall t xs, as_arith x = Some (t, xs) -> tmpl_rep ns pos e t xs).
Proof.
  induction e as [i | | v | o a IHa | o a IHa b IHb | a IHa b IHb | a IHa | a IHa | a IHa | a IHa
                 | a IHa l IHl r IHr | c IHc a IHa b IHb | a IHa b IHb | | h IHh t IHt | l IHl i IHi b IHb];
    intros ns pos x Hc; cbn [cg_expr] in Hc; obind_inv.
  - split; [| intros t0 xs0 Hax; exfalso; try (match type of Hc with context [enc ?w] => destruct (enc w); [injection Hc as <- | discriminate] end); repeat match type of Hax with context [if ?c then _ else _] => destruct c end; cbn in Hax; discriminate].
    intros G rho sv g Hr Hg; cbn [teval]. pose proof Hr as Hr0. destruct (Nat.ltb i ns) eqn:Hi; [| discriminate].
    apply PeanoNat.Nat.ltb_lt in Hi. destruct Hr as [_ Hr]. destruct (Hr i Hi) as [g' [Hn Hd]].
    cbn in Hg. rewrite Hn in Hg. injection Hg as <-.
    destruct (nth_error sv i) as [vi|] eqn:En; [exists vi; auto |].
    apply nth_error_None in En. destruct Hr0 as [Hl _]. lia.
  - split; [| intros t0 xs0 Hax; exfalso; try (match type of Hc with context [enc ?w] => destruct (enc w); [injection Hc as <- | discriminate] end); repeat match type of Hax with context [if ?c then _ else _] => destruct c end; cbn in Hax; discriminate].
    intros G rho sv g Hr Hg; cbn [teval]. discriminate.
  - split; [| intros t0 xs0 Hax; exfalso; try (match type of Hc with context [enc ?w] => destruct (enc w); [injection Hc as <- | discriminate] end); repeat match type of Hax with context [if ?c then _ else _] => destruct c end; cbn in Hax; discriminate].
    intros G rho sv g Hr Hg; cbn [teval]. destruct (enc v) as [g'|] eqn:Ev; [| discriminate]. injection Hc as <-. cbn in Hg. injection Hg as <-.
    exists v. split; [apply enc_dec, Ev | reflexivity].
  - split; [| intros t0 xs0 Hax; exfalso; try (match type of Hc with context [enc ?w] => destruct (enc w); [injection Hc as <- | discriminate] end); repeat match type of Hax with context [if ?c then _ else _] => destruct c end; cbn in Hax; discriminate].
    intros G rho sv g Hr Hg; cbn [teval]. rewrite geval_prim in Hg. cbn [gevals] in Hg.
    destruct (geval G rho x0) as [ga|] eqn:Ga; [| discriminate].
    destruct (proj1 (IHa _ _ _ E) _ _ _ _ Hr Ga) as [va [Da Ca]]. rewrite Ca.
    cbn [prim_sem] in Hg. rewrite Da in Hg. destruct (eval_unop o va) as [r|]; [| discriminate].
    exists r. split; [apply enc_dec, Hg | reflexivity].
  - (* CBin *) destruct (IHa _ _ _ E) as [Ma Aa]. destruct (IHb _ _ _ E0) as [Mb Ab].
    pose proof (arith_part_rep _ _ _ _ Ma Aa) as Ra. pose proof (arith_part_rep _ _ _ _ Mb Ab) as Rb.
    destruct (is_arith o) eqn:Ho.
    + assert (Hfu : tmpl_rep ns pos (CBin o a b) (CBin o (fst (arith_part x0)) (tshift (length (snd (arith_part x0))) (fst (arith_part x1))))
                      (snd (arith_part x0) ++ snd (arith_part x1))) by exact (fuse_rep _ _ _ _ _ _ _ _ _ Ho Ra Rb).
      destruct (as_arith x0) as [[ta xa]|] eqn:Ha0; destruct (as_arith x1) as [[tb xb]|] eqn:Hb0.
      1-3: split; [intros G rho sv g Hr Hg; exact (fuse_main _ _ _ _ _ _ _ _ _ Hfu Hr Hg) |
                   intros t xs Hax; cbn in Hax; injection Hax as <- <-; exact Hfu].
      (* neither is arithmetic: one operator, its arguments as they are *)
      unfold arith_part in Hfu. rewrite Ha0, Hb0 in Hfu. cbn [fst snd tshift app length plus] in Hfu.
      split.
      * intros G rho sv g Hr Hg. rewrite geval_prim in Hg. cbn [gevals] in Hg.
        destruct (geval G rho x0) as [ga|] eqn:Ga; [| discriminate].
        destruct (geval G rho x1) as [gb|] eqn:Gb; [| discriminate].
        destruct (Ma G rho sv ga Hr Ga) as [va [Da Ca]]. destruct (Mb G rho sv gb Hr Gb) as [vb [Db Cb]].
        cbn [teval]. rewrite Ca, Cb. cbn [prim_sem] in Hg. rewrite Da, Db in Hg. destruct (eval_binop o va vb) as [r|]; [| discriminate].
        exists r. split; [apply enc_dec, Hg | reflexivity].
      * intros t xs Hax. cbn [as_arith] in Hax. rewrite Ho in Hax. injection Hax as <- <-. exact Hfu.
    + split.
      * intros G rho sv g Hr Hg. rewrite geval_prim in Hg. cbn [gevals] in Hg.
        destruct (geval G rho x0) as [ga|] eqn:Ga; [| discriminate].
        destruct (geval G rho x1) as [gb|] eqn:Gb; [| discriminate].
        destruct (Ma G rho sv ga Hr Ga) as [va [Da Ca]]. destruct (Mb G rho sv gb Hr Gb) as [vb [Db Cb]].
        cbn [teval]. rewrite Ca, Cb. cbn [prim_sem] in Hg. rewrite Da, Db in Hg. destruct (eval_binop o va vb) as [r|]; [| discriminate].
        exists r. split; [apply enc_dec, Hg | reflexivity].
      * intros t xs Hax. cbn [as_arith] in Hax. rewrite Ho in Hax. discriminate.
  - split; [| intros t0 xs0 Hax; exfalso; try (match type of Hc with context [enc ?w] => destruct (enc w); [injection Hc as <- | discriminate] end); repeat match type of Hax with context [if ?c then _ else _] => destruct c end; cbn in Hax; discriminate].
    intros G rho sv g Hr Hg; cbn [teval]. rewrite geval_tup in Hg. cbn [gevals] in Hg.
    destruct (geval G rho x0) as [ga|] eqn:Ga; [| discriminate].
    destruct (geval G rho x1) as [gb|] eqn:Gb; [| discriminate]. injection Hg as <-.
    destruct (proj1 (IHa _ _ _ E) _ _ _ _ Hr Ga) as [va [Da Ca]]. destruct (proj1 (IHb _ _ _ E0) _ _ _ _ Hr Gb) as [vb [Db Cb]].
    rewrite Ca, Cb. exists (VPair va vb). cbn. rewrite Da, Db. auto.
  - split; [| intros t0 xs0 Hax; exfalso; try (match type of Hc with context [enc ?w] => destruct (enc w); [injection Hc as <- | discriminate] end); repeat match type of Hax with context [if ?c then _ else _] => destruct c end; cbn in Hax; discriminate].
    intros G rho sv g Hr Hg; cbn [teval]. cbn [geval] in Hg. destruct (geval G rho x0) as [[]|] eqn:Ga; try discriminate.
    destruct (PeanoNat.Nat.eqb (length l) 2) eqn:Hl; [| discriminate]. apply PeanoNat.Nat.eqb_eq in Hl.
    destruct l as [| p [| q [| ? ?]]]; try discriminate. cbn in Hg. injection Hg as <-.
    destruct (proj1 (IHa _ _ _ E) _ _ _ _ Hr Ga) as [va [Da Ca]]. rewrite Ca.
    cbn [dec] in Da. destruct (dec p) as [x|] eqn:Dx; [| discriminate].
    destruct (dec q) as [y|] eqn:Dy; [| discriminate]. injection Da as <-. exists x. auto.
  - split; [| intros t0 xs0 Hax; exfalso; try (match type of Hc with context [enc ?w] => destruct (enc w); [injection Hc as <- | discriminate] end); repeat match type of Hax with context [if ?c then _ else _] => destruct c end; cbn in Hax; discriminate].
    intros G rho sv g Hr Hg; cbn [teval]. cbn [geval] in Hg. destruct (geval G rho x0) as [[]|] eqn:Ga; try discriminate.
    destruct (PeanoNat.Nat.eqb (length l) 2) eqn:Hl; [| discriminate]. apply PeanoNat.Nat.eqb_eq in Hl.
    destruct l as [| p [| q [| ? ?]]]; try discriminate. cbn in Hg. injection Hg as <-.
    destruct (proj1 (IHa _ _ _ E) _ _ _ _ Hr Ga) as [va [Da Ca]]. rewrite Ca.
    cbn [dec] in Da. destruct (dec p) as [x|] eqn:Dx; [| discriminate].
    destruct (dec q) as [y|] eqn:Dy; [| discriminate]. injection Da as <-. exists y. auto.
  - split; [| intros t0 xs0 Hax; exfalso; try (match type of Hc with context [enc ?w] => destruct (enc w); [injection Hc as <- | discriminate] end); repeat match type of Hax with context [if ?c then _ else _] => destruct c end; cbn in Hax; discriminate].
    intros G rho sv g Hr Hg; cbn [teval]. cbn [geval] in Hg. destruct (geval G rho x0) as [ga|] eqn:Ga; [| discriminate]. injection Hg as <-.
    destruct (proj1 (IHa _ _ _ E) _ _ _ _ Hr Ga) as [va [Da Ca]]. rewrite Ca. exists (VInl va). cbn. rewrite Da. auto.
  - split; [| intros t0 xs0 Hax; exfalso; try (match type of Hc with context [enc ?w] => destruct (enc w); [injection Hc as <- | discriminate] end); repeat match type of Hax with context [if ?c then _ else _] => destruct c end; cbn in Hax; discriminate].
    intros G rho sv g Hr Hg; cbn [teval]. cbn [geval] in Hg. destruct (geval G rho x0) as [ga|] eqn:Ga; [| discriminate]. injection Hg as <-.
    destruct (proj1 (IHa _ _ _ E) _ _ _ _ Hr Ga) as [va [Da Ca]]. rewrite Ca. exists (VInr va). cbn. rewrite Da. auto.
  - split; [| intros t0 xs0 Hax; exfalso; try (match type of Hc with context [enc ?w] => destruct (enc w); [injection Hc as <- | discriminate] end); repeat match type of Hax with context [if ?c then _ else _] => destruct c end; cbn in Hax; discriminate].
    intros G rho sv g Hr Hg; cbn [teval]. cbn [geval] in Hg. destruct (geval G rho x0) as [ga|] eqn:Ga; [| discriminate].
    destruct (proj1 (IHa _ _ _ E) _ _ _ _ Hr Ga) as [va [Da Ca]]. rewrite Ca.
    destruct ga as [| | | | | ga | ga | | | |]; try discriminate.
    + cbn [dec] in Da. destruct (dec ga) as [w|] eqn:Dw; [| discriminate]. injection Da as <-.
      exact (proj1 (IHl _ _ _ E0) _ _ _ _ (envr_lift _ _ _ _ _ _ Hr Dw) Hg).
    + cbn [dec] in Da. destruct (dec ga) as [w|] eqn:Dw; [| discriminate]. injection Da as <-.
      exact (proj1 (IHr _ _ _ E1) _ _ _ _ (envr_lift _ _ _ _ _ _ Hr Dw) Hg).
  - split; [| intros t0 xs0 Hax; exfalso; try (match type of Hc with context [enc ?w] => destruct (enc w); [injection Hc as <- | discriminate] end); repeat match type of Hax with context [if ?c then _ else _] => destruct c end; cbn in Hax; discriminate].
    intros G rho sv g Hr Hg; cbn [teval]. cbn [geval] in Hg. destruct (geval G rho x0) as [gc|] eqn:Gc; [| discriminate].
    destruct (proj1 (IHc _ _ _ E) _ _ _ _ Hr Gc) as [vc [Dc Cc]]. rewrite Cc.
    destruct gc as [| [|] | | | | | | | | |]; try discriminate; cbn in Dc; injection Dc as <-.
    + exact (proj1 (IHa _ _ _ E0) _ _ _ _ Hr Hg).
    + exact (proj1 (IHb _ _ _ E1) _ _ _ _ Hr Hg).
  - split; [| intros t0 xs0 Hax; exfalso; try (match type of Hc with context [enc ?w] => destruct (enc w); [injection Hc as <- | discriminate] end); repeat match type of Hax with context [if ?c then _ else _] => destruct c end; cbn in Hax; discriminate].
    intros G rho sv g Hr Hg; cbn [teval]. cbn [geval] in Hg. destruct (geval G rho x0) as [ga|] eqn:Ga; [| discriminate].
    destruct (proj1 (IHa _ _ _ E) _ _ _ _ Hr Ga) as [va [Da Ca]]. rewrite Ca.
    exact (proj1 (IHb _ _ _ E0) _ _ _ _ (envr_lift _ _ _ _ _ _ Hr Da) Hg).
  - split; [| intros t0 xs0 Hax; exfalso; try (match type of Hc with context [enc ?w] => destruct (enc w); [injection Hc as <- | discriminate] end); repeat match type of Hax with context [if ?c then _ else _] => destruct c end; cbn in Hax; discriminate].
    intros G rho sv g Hr Hg; cbn [teval]. cbn in Hg. injection Hg as <-. exists VNil. auto.
  - split; [| intros t0 xs0 Hax; exfalso; try (match type of Hc with context [enc ?w] => destruct (enc w); [injection Hc as <- | discriminate] end); repeat match type of Hax with context [if ?c then _ else _] => destruct c end; cbn in Hax; discriminate].
    intros G rho sv g Hr Hg; cbn [teval]. cbn [geval] in Hg. destruct (geval G rho x0) as [gh|] eqn:Gh; [| discriminate].
    destruct (geval G rho x1) as [[]|] eqn:Gt; try discriminate. injection Hg as <-.
    destruct (proj1 (IHh _ _ _ E) _ _ _ _ Hr Gh) as [vh [Dh Ch]]. destruct (proj1 (IHt _ _ _ E0) _ _ _ _ Hr Gt) as [vt [Dt Ct]].
    rewrite Ch, Ct. exists (VCons vh vt). split; [| reflexivity].
    change (match dec gh, dec (GL l) with Some x, Some y => Some (VCons x y) | _, _ => None end = Some (VCons vh vt)).
    rewrite Dh, Dt. reflexivity.
  - split; [| intros t0 xs0 Hax; exfalso; try (match type of Hc with context [enc ?w] => destruct (enc w); [injection Hc as <- | discriminate] end); repeat match type of Hax with context [if ?c then _ else _] => destruct c end; cbn in Hax; discriminate].
    intros G rho sv g Hr Hg; cbn [teval]. rewrite geval_foldr in Hg.
    destruct (geval G rho x0) as [[| ? | ? | ? | ? | ? | ? | xs | ? | ? |]|] eqn:Gl; try discriminate.
    destruct (geval G rho x1) as [gi|] eqn:Gi; [| discriminate].
    destruct (proj1 (IHl _ _ _ E) _ _ _ _ Hr Gl) as [vl [Dl Cl]]. destruct (proj1 (IHi _ _ _ E0) _ _ _ _ Hr Gi) as [vi [Di Ci]].
    rewrite Cl, Ci. clear Cl Gl. revert g vl Dl Hg.
    induction xs as [| gx xs IHxs]; intros g vl Dl Hg.
    + cbn in Hg. injection Hg as <-. cbn in Dl. injection Dl as <-. exists vi. auto.
    + cbn [foldr_go] in Hg. destruct (foldr_go G rho x2 gi xs) as [ga|] eqn:Ga; [| discriminate].
      change (match dec gx, dec (GL xs) with Some x, Some y => Some (VCons x y) | _, _ => None end = Some vl) in Dl.
      destruct (dec gx) as [vx|] eqn:Dx; [| discriminate].
      destruct (dec (GL xs)) as [vr|] eqn:Dr; [| discriminate]. injection Dl as <-.
      destruct (IHxs ga _ eq_refl eq_refl) as [va [Da Ca]].
      rewrite Ca.
      exact (proj1 (IHb _ _ _ E1) _ _ _ _ (envr_lift _ _ _ _ _ _ (envr_lift _ _ _ _ _ _ Hr Da) Dx) Hg).
Qed.

Theorem cg_expr_ok : forall e ns pos x G rho sv g,
  cg_expr ns pos e = Some x -> envr ns pos rho sv -> geval G rho x = Some g ->
  exists v, dec g = Some v /\ teval sv e = Some v.
Proof. intros e ns pos x G rho sv g Hc Hr Hg. exact (proj1 (cg_expr_ok2 e ns pos x Hc) G rho sv g Hr Hg). Qed.

(** A compiled expression's code: its tree's. *)
Definition cg_ce (ns : nat) (pos : nat -> nat) (e : cexpr) : option ge := cg_expr ns pos (ce_t e).

Theorem cg_ce_ok : forall e ns pos x G rho sv g,
  cg_ce ns pos e = Some x -> envr ns pos rho sv -> geval G rho x = Some g ->
  exists v, dec g = Some v /\ ceval sv e = Some v.
Proof. intros e ns pos x G rho sv g Hc Hr Hg. rewrite ceval_t. exact (cg_expr_ok _ ns pos x G rho sv g Hc Hr Hg). Qed.

(** ** Compilation context: where each relation's current table is, and its column types *)

Record cctx : Type := mk_cctx {
  cc_tab : list (rel * nat);
  cc_ty : list (rel * list ty)
}.

Definition tabof (C : cctx) (r : rel) : option nat := lookup (cc_tab C) r.
Definition tyof (C : cctx) (r : rel) : option (list ty) := lookup (cc_ty C) r.

(** Atoms are looked up by their first column when it is known. *)
Definition sel0 (r : rel) (ks : keys) : keys :=
  match find (fun k => Nat.eqb (fst k) 0) ks with Some k => [k] | None => [] end.

(** The key of a lookup, in the scan's environment (accumulator, then slots). *)
Definition key_code (ns : nat) (ks : keys) : option (option ge) :=
  match ks with
  | [] => Some None
  | [(O, KConst c)] => match enc c with Some g => Some (Some (XConst g)) | None => None end
  | [(O, KSlot j)] => Some (Some (if Nat.ltb j ns then XVar (S j) else XBail))
  | _ => None
  end.

(** Binary search in table [T] (rows of [n] columns, sorted), with the key
    as local 0: the first row whose first column is at least the key
    ([upper = false]) or greater than it ([upper = true]). *)
Definition bsearch (T n : nat) (upper : bool) : ge := XPrim (PBsearch n upper) [XGlob T; XVar 0].

(** The index range of an atom's candidates. *)
Definition cand_range (T n : nat) (kx : option ge) : ge * ge :=
  match kx with
  | Some k => (XLet k (bsearch T n false), XLet k (bsearch T n true))
  | None => (XConst (GI 0), XPrim PLen [XGlob T])
  end.

(** The column actions of an atom on the row at local [nb], after [nb]
    columns bound; slot [j] is at [j] if bound by this atom, else at
    [j + off]. [fl nb]: no match; [sc nb]: matched. *)
Fixpoint cg_cols (n i nb ns off : nat) (os : list colop) (fl sc : nat -> ge) : option ge :=
  match os with
  | [] => Some (sc nb)
  | o :: os' =>
      let col := XProj n i (XVar nb) in
      match o with
      | OSkip => cg_cols n (S i) nb ns off os' fl sc
      | OConst c =>
          match enc c with
          | Some g => do r <- cg_cols n (S i) nb ns off os' fl sc;
                      Some (XIf (XPrim (PBin OEq) [col; XConst g]) r (fl nb))
          | None => None
          end
      | OSlot j =>
          do r <- cg_cols n (S i) nb ns off os' fl sc;
          Some (if Nat.ltb j (nb + ns)
                then XIf (XPrim (PBin OEq) [col; XVar (if Nat.ltb j nb then j else j + off)]) r (fl nb)
                else fl nb)
      | OBind => do r <- cg_cols n (S i) (S nb) ns off os' fl sc; Some (XLet col r)
      end
  end.

Definition nbinds (os : list colop) : nat := length (filter (fun o => match o with OBind => true | _ => false end) os).

(** A plan, in an environment of the accumulator then [ns] slots; [hd ns]
    adds the head's rows to the accumulator. *)
Fixpoint cg_plan (C : cctx) (ns : nat) (p : gplan) (hd : nat -> option ge) : option ge :=
  match p with
  | [] => hd ns
  | GScan r ks os :: p' =>
      do T <- tabof C r; do ts <- tyof C r;
      if negb (Nat.eqb (length os) (length ts)) then None else
      do rest <- cg_plan C (ns + nbinds os) p' hd;
      do body <- cg_cols (length ts) 0 0 ns 4 os (fun nb => XVar (nb + 2))
                   (fun nb => XWith (XVar (nb + 2) :: map XVar (seq 0 nb) ++ map (fun j => XVar (nb + 4 + j)) (seq 0 ns)) rest);
      do kx <- key_code ns ks;
      Some (XRange (fst (cand_range T (length ts) kx)) (snd (cand_range T (length ts) kx)) (XVar 0)
              (XLet (XPrim PGet [XGlob T; XVar 0]) body))
  | GNot r ks os :: p' =>
      do T <- tabof C r; do ts <- tyof C r;
      if negb (Nat.eqb (length os) (length ts)) then None else
      do rest <- cg_plan C ns p' hd;
      do test <- cg_cols (length ts) 0 0 ns 4 os (fun nb => XVar (nb + 2)) (fun _ => XConst (GB true));
      do kx <- key_code ns ks;
      Some (XIf (XRange (fst (cand_range T (length ts) kx)) (snd (cand_range T (length ts) kx)) (XConst (GB false))
                   (XLet (XPrim PGet [XGlob T; XVar 0]) test))
                (XVar 0) rest)
  | GLet e :: p' =>
      do e' <- cg_ce ns S e; do rest <- cg_plan C (S ns) p' hd;
      Some (XWith (XVar 0 :: e' :: map (fun j => XVar (S j)) (seq 0 ns)) rest)
  | GIf e :: p' =>
      do e' <- cg_ce ns S e; do rest <- cg_plan C ns p' hd; Some (XIf e' rest (XVar 0))
  | GIn e :: p' =>
      do e' <- cg_ce ns S e; do rest <- cg_plan C (S ns) p' hd;
      Some (XFoldR e' (XVar 0) (XWith (XVar 1 :: XVar 0 :: map (fun j => XVar (j + 3)) (seq 0 ns)) rest))
  end.

(** ** Rules *)

(** Sorted (key row, value) pairs into groups (key row, values), then rows. *)
Definition group_code (sorted : ge) : ge :=
  XFoldR sorted XNil
    (XMatchL (XVar 1)
       (XCons (XTup [XProj 2 0 (XVar 0); XCons (XProj 2 1 (XVar 0)) XNil]) XNil)
       (XIf (XPrim PRowEq [XProj 2 0 (XVar 0); XProj 2 0 (XVar 2)])
            (XCons (XTup [XProj 2 0 (XVar 0); XCons (XProj 2 1 (XVar 2)) (XProj 2 1 (XVar 0))]) (XVar 1))
            (XCons (XTup [XProj 2 0 (XVar 2); XCons (XProj 2 1 (XVar 2)) XNil]) (XCons (XVar 0) (XVar 1))))).

Definition rows_of_groups (nk : nat) (groups : ge) : ge :=
  XFoldR groups XNil
    (XCons (XTup (map (fun i => XProj nk i (XProj 2 0 (XVar 0))) (seq 0 nk) ++ [XProj 2 1 (XVar 0)])) (XVar 1)).

Definition elem_ty (t : ty) : ty := match t with TList te => te | _ => TUnit end.

(** A rule's code, in the environment [acc]: [acc] with the rule's rows added. *)
Definition cg_rule (C : cctx) (r : rule) : option ge :=
  let (p, cx) := gbody sel0 [] (body r) in
  do ts <- tyof C (head r);
  match ragg r with
  | None =>
      if negb (Nat.eqb (length (head_args r)) (length ts)) then None else
      cg_plan C 0 p (fun ns =>
        do args <- all_some (map (cg_ce ns S) (map (cexp cx) (head_args r)));
        Some (XCons (XTup args) (XVar 0)))
  | Some e =>
      let nk := length (head_args r) in
      if negb (Nat.eqb (S nk) (length ts)) then None else
      do pc <- cg_plan C 0 p (fun ns =>
        do ks <- all_some (map (cg_ce ns S) (map (cexp cx) (head_args r)));
        do v <- cg_ce ns S (cexp cx e);
        Some (XCons (XTup [XTup ks; v]) (XVar 0)));
      Some (XFoldR (rows_of_groups nk (group_code (XPrim (PSortPairs (firstn nk ts) (elem_ty (last ts TUnit)))
                                                    [XWith [XNil] pc])))
                   (XVar 0) (XCons (XVar 0) (XVar 1)))
  end.

(** The rules [rs]' rows, each rule's sorted, merged in order into the
    sorted list [base]; [ctx r] is the context rule [r] reads through. *)
Fixpoint cg_merge (ctx : rule -> cctx) (ts : list ty) (rs : list rule) (base : ge) : option ge :=
  match rs with
  | [] => Some base
  | r :: rs' =>
      do c <- cg_rule (ctx r) r;
      cg_merge ctx ts rs' (XPrim (PMergeRows ts) [base; XPrim (PSortRows ts) [XWith [XNil] c]])
  end.

Definition rules_of (rs : list rule) (h : rel) : list rule := filter (fun r => String.eqb (head r) h) rs.

(** An empty replacement still has its declared row schema. Sorting an
    empty list preserves its value and lets a backend give it that schema. *)
Definition typed_empty_rows (ts : list ty) (e : ge) : ge :=
  match e with XNil => XPrim (PSortRows ts) [XNil] | _ => e end.

Lemma typed_empty_rows_sem : forall ts e G rho,
  geval G rho (typed_empty_rows ts e) = geval G rho e.
Proof. intros ts e G rho. destruct e; reflexivity. Qed.

(** A head's new table: [base] (a sorted list) with its rules' rows. *)
Definition cg_head (C : cctx) (rs : list rule) (h : rel) (base : ge) : option ge :=
  do ts <- tyof C h;
  do m <- cg_merge (fun _ => C) ts (rules_of rs h) base;
  Some (XPrim PArr [typed_empty_rows ts m]).

Fixpoint dedup_rels (l : list rel) : list rel :=
  match l with
  | [] => []
  | x :: r => if mem x r then dedup_rels r else x :: dedup_rels r
  end.

(** ** Programs *)

(** The generator's state: the definitions so far, and the context. *)
Record gstate : Type := mk_gstate {
  gs_defs : list ge;
  gs_ng : nat;         (* globals so far: inputs and definitions *)
  gs_ctx : cctx
}.

Definition add_def (s : gstate) (d : ge) : gstate :=
  mk_gstate (gs_defs s ++ [d]) (S (gs_ng s)) (gs_ctx s).

Definition set_tab (C : cctx) (r : rel) (i : nat) : cctx := mk_cctx ((r, i) :: cc_tab C) (cc_ty C).

(** A stratum that reads none of its heads: each head's table once. *)
Fixpoint cg_heads (C0 : cctx) (rs : list rule) (hs : list rel) (s : gstate) : option gstate :=
  match hs with
  | [] => Some s
  | h :: hs' =>
      do T <- tabof C0 h;
      do d <- cg_head C0 rs h (XPrim PToList [XGlob T]);
      cg_heads C0 rs hs' (mk_gstate (gs_defs s ++ [d]) (S (gs_ng s)) (set_tab (gs_ctx s) h (gs_ng s)))
  end.

(** *** Recursive strata: semi-naive rounds, as [Safety.sat_split] does them

    The first round applies every rule to the whole database; later rounds
    skip rules that read only relations of earlier strata, and apply each
    linear rule (one positive literal on the stratum's own relations, no
    negated one) to the facts the previous round added for that literal.
    A round's state is: whether it added anything, each head's table, and
    each head's facts that round added (its delta). *)

Definition own_ctx (C : cctx) (hs : list rel) (gs : list nat) : cctx :=
  mk_cctx (combine hs gs ++ cc_tab C) (cc_ty C).

(** Each head's rows that are new this round (sorted lists): the rules' rows
    not already in the head's table [T]. *)
Fixpoint sn_news (Cl Cn : cctx) (rs : list rule) (hs : list rel) (tots : list nat) (first : bool) : option (list ge) :=
  match hs, tots with
  | [], [] => Some []
  | h :: hs', T :: tots' =>
      do ts <- tyof Cn h;
      let rh := filter (fun r => first || negb (body_frozen rs r)) (rules_of rs h) in
      do outs <- cg_merge (fun r => if first then Cn else if linear rs r then Cl else Cn) ts rh XNil;
      do rest <- sn_news Cl Cn rs hs' tots' first;
      Some (XPrim (PMinusRows ts) [outs; XPrim PToList [XGlob T]] :: rest)
  | _, _ => None
  end.

Fixpoint lets (ds : list ge) (b : ge) : ge :=
  match ds with [] => b | d :: ds' => XLet d (lets ds' b) end.

(** After [lets] of [k] news: whether any is nonempty. *)
Fixpoint any_new (k j : nat) : ge :=
  match j with
  | O => XConst (GB false)
  | S j' => XMatchL (XVar (k - j)) (any_new k j') (XConst (GB true))
  end.

(** The next state: added?, the tables [tabs] with the news merged in, the news. *)
Definition round_tup (k : nat) (tss : list (list ty)) (tabs : list nat) : ge :=
  XTup (any_new k k
        :: map (fun jt => XPrim PArr [XPrim (PMergeRows (snd (snd jt))) [XPrim PToList [XGlob (fst (snd jt))]; XVar (k - S (fst jt))]])
               (combine (seq 0 k) (combine tabs tss))
        ++ map (fun j => XPrim PArr [XVar (k - S j)]) (seq 0 k)).

(** [i] more globals: fields [n - i + 1 ..] of the state at local 0. *)
Fixpoint xglets (n i : nat) (b : ge) : ge :=
  match i with
  | O => b
  | S i' => XGLet (XProj (S n) (n - i') (XVar 0)) (xglets n i' b)
  end.

Definition cg_rec (fuel : nat) (rs : list rule) (hs : list rel) (s : gstate) : option gstate :=
  let k := length hs in
  let ng := gs_ng s in
  let C := gs_ctx s in
  do tabs <- all_some (map (tabof C) hs);
  do tss <- all_some (map (tyof C) hs);
  do news1 <- sn_news C C rs hs tabs true;
  let round1 := lets news1 (round_tup k tss tabs) in
  (* in the loop's body, the state's tables and deltas are globals [S ng ..] *)
  let tots := seq (S ng) k in
  let dels := seq (S ng + k) k in
  do news <- sn_news (own_ctx C hs dels) (own_ctx C hs tots) rs hs tots false;
  let body := xglets (k + k) (k + k) (lets news (round_tup k tss tots)) in
  let loop := XWhile (XConst (GI (Z.of_nat (fuel - 1)))) (XGlob ng) (XProj (S (k + k)) 0 (XVar 0)) body in
  let s2 := add_def (add_def s round1) loop in
  Some (fold_left (fun st (hi : rel * nat) =>
          mk_gstate (gs_defs st ++ [XProj (S (k + k)) (S (snd hi)) (XGlob (S ng))]) (S (gs_ng st))
                    (set_tab (gs_ctx st) (fst hi) (gs_ng st)))
        (combine hs (seq 0 k)) s2).

Definition cg_stratum (fuel : nat) (s : gstate) (rs : list rule) : option gstate :=
  let hs := dedup_rels (map head rs) in
  if reads_own rs then cg_rec fuel rs hs s else cg_heads (gs_ctx s) rs hs s.

Fixpoint cg_strata (fuel : nat) (s : gstate) (ss : list (list rule)) : option gstate :=
  match ss with
  | [] => Some s
  | rs :: ss' => do s' <- cg_stratum fuel s rs; cg_strata fuel s' ss'
  end.

(** Relation names in [str_cmp] order (the order of a sorted database). *)
Fixpoint rins (x : rel) (l : list rel) : list rel :=
  match l with
  | [] => [x]
  | y :: r => match str_cmp x y with Gt => y :: rins x r | _ => x :: l end
  end.

Definition rsort (l : list rel) : list rel := fold_right rins [] l.

Fixpoint rstrict (l : list rel) : bool :=
  match l with
  | x :: ((y :: _) as r) => match str_cmp x y with Lt => rstrict r | _ => false end
  | _ => true
  end.

Definition grole_of (D : list reldecl) (r : rel) : option role := option_map rrole (find_decl D r).

(** A table as the facts' arguments, in order. *)
Definition dec_table (T : nat) (ts : list ty) : ge :=
  XRange (XConst (GI 0)) (XPrim PLen [XGlob T]) XNil
    (XCons (XPrim (PRowDec ts) [XPrim PGet [XGlob T; XVar 0]]) (XVar 1)).

Record gcode : Type := mk_gcode {
  gc_prog : gprog;
  gc_rels : list rel;     (* the inputs, one per declared relation *)
  gc_outs : list rel;     (* the results: output relations, then state relations *)
  gc_states : list rel
}.

Fixpoint cg_next (C : cctx) (rs : list rule) (hs : list rel) (s : gstate) (acc : list (nat * list ty))
    : option (gstate * list (nat * list ty)) :=
  match hs with
  | [] => Some (s, acc)
  | h :: hs' =>
      do ts <- tyof C h; do d <- cg_head C rs h XNil;
      cg_next C rs hs' (add_def s d) (acc ++ [(gs_ng s, ts)])
  end.

Definition gen (fuel : nat) (p : prog) : option gcode :=
  let D := decls p in
  let R := rsort (map rname D) in
  if negb (wf_prog p && rstrict R && Nat.ltb 0 fuel) then None else
  let n := length R in
  do tys <- all_some (map (fun r => option_map (fun ts => (r, ts)) (cols D r)) R);
  let C0 := mk_cctx (combine R (seq n n)) tys in
  let encs := map (fun ir => match lookup tys (fst ir) with
                             | Some ts => XPrim PArr [XFoldR (XGlob (snd ir)) XNil (XCons (XPrim (PRowEnc ts) [XVar 0]) (XVar 1))]
                             | None => XBail
                             end) (combine R (seq 0 n)) in
  let s0 := mk_gstate encs (n + n) C0 in
  do s1 <- cg_strata fuel s0 (strata p);
  let outs := filter (fun r => match grole_of D r with Some Output => true | _ => false end) R in
  let states := filter (fun r => match grole_of D r with Some State => true | _ => false end) R in
  do s2n <- cg_next (gs_ctx s1) (next_rules p) states s1 [];
  let (s2, nexts) := s2n in
  do outt <- all_some (map (fun r => match tabof (gs_ctx s2) r, lookup tys r with
                                     | Some T, Some ts => Some (T, ts) | _, _ => None end) outs);
  Some (mk_gcode (mk_gprog (gs_defs s2) (XTup (map (fun tt => dec_table (fst tt) (snd tt)) (outt ++ nexts))))
                 R outs states).

(** ** Running it *)

(** The facts of [r] in [d], as the generated program takes them. *)
Definition rel_args (r : rel) (d : db) : list (list value) :=
  map snd (filter (fun f => String.eqb (fst f) r) d).

(** The same for every relation of [rs] (in [str_cmp] order), in one pass
    over a sorted database: facts of a relation before [r] are skipped. *)
Fixpoint take_rel (r : rel) (d : db) : list (list value) * db :=
  match d with
  | [] => ([], [])
  | f :: d' =>
      match str_cmp (fst f) r with
      | Lt => take_rel r d'
      | Eq => let (a, d'') := take_rel r d' in (snd f :: a, d'')
      | Gt => ([], d)
      end
  end.

Fixpoint split_rels (rs : list rel) (d : db) : list (list (list value)) :=
  match rs with
  | [] => []
  | r :: rs' => let (a, d') := take_rel r d in a :: split_rels rs' d'
  end.

Definition unrows (g : gv) : option (list (list value)) :=
  match g with
  | GL rows => all_some (map (fun row => match row with GL l => raws l | _ => None end) rows)
  | _ => None
  end.

(** The generated program on plain data: the facts' arguments of each input
    relation in, those of each result relation out. Extraction runs the
    compiled form of [p] when one is linked for it, else this definition
    ([runtime/gen/gir_hook.ml]). *)
Definition ir_exec_ref (p : gprog) (ins : list (list (list value))) : option (list (list (list value))) :=
  match run_prog p (map (fun rows => GL (map (fun vs => GL (map GRaw vs)) rows)) ins) with
  | Some (GT outs) => all_some (map unrows outs)
  | _ => None
  end.

Definition ir_exec (p : gprog) (ins : list (list (list value))) : option (list (list (list value))) :=
  ir_exec_ref p ins.

Fixpoint facts_of (rs : list rel) (rows : list (list (list value))) : db :=
  match rs, rows with
  | r :: rs', vs :: rows' => map (fun a => (r, a)) vs ++ facts_of rs' rows'
  | _, _ => []
  end.

(** One tick through the generated program: the next state and the outputs. *)
Definition gen_run (g : gcode) (state inputs : db) : option (db * db) :=
  let d := add_facts inputs state in
  match ir_exec (gc_prog g) (split_rels (gc_rels g) d) with
  | Some res =>
      let no := length (gc_outs g) in
      Some (facts_of (gc_states g) (skipn no res), facts_of (gc_outs g) (firstn no res))
  | None => None
  end.

(** As the server needs it: also the facts the state gained and lost. *)
Definition gen_tick (g : gcode) (state inputs : db) : option (db * db * db * db) :=
  match gen_run g state inputs with
  | Some (s', outs) => Some (s', fresh s' state, fresh state s', outs)
  | None => None
  end.

(** ** Carried native state (M4)

    The state between ticks kept as the generated code's own tables (one
    sorted array of native rows per state relation), so a tick neither
    encodes the whole state nor decodes the whole next state: three GIR
    programs per ol program.
    - [gk_step]: inputs, the input facts' arguments of each relation, then
      the carried table of each state relation; each state relation's table
      for the tick is the carried one merged with that relation's input rows
      (just the carried one when there are none). Results: the output
      relations' rows, then each state relation's added rows, then its
      removed rows (next table minus carried one, and back, natively; only
      these are decoded), then the next tables.
    - [gk_load]: a state's facts to tables; [gk_dump]: tables to facts. *)

Definition enc_rows (i : nat) (ts : list ty) : ge :=
  XFoldR (XGlob i) XNil (XCons (XPrim (PRowEnc ts) [XVar 0]) (XVar 1)).

Definition dec_rows (e : ge) (ts : list ty) : ge :=
  XFoldR e XNil (XCons (XPrim (PRowDec ts) [XVar 0]) (XVar 1)).

Record gcodec : Type := mk_gcodec {
  gk_step : gprog;
  gk_load : gprog;
  gk_dump : gprog;
  gk_rels : list rel;     (* the step's row inputs, one per declared relation *)
  gk_outs : list rel;
  gk_states : list rel    (* the carried tables, one per state relation *)
}.

(** A copy rule [next R(x1, ..., xn) :- R(x1, ..., xn).] ([Rules.copy_of],
    which [rule_out] evaluates by filtering) of [R]'s arity [m]: its rows
    are exactly [R]'s. *)
Definition copy_n (m : nat) (r : rule) : bool :=
  match copy_of r with Some (_, n) => Nat.eqb n m | None => false end.

(** Each state relation's next table and its added and removed rows (as
    expressions decoding them). [hs]: each state relation with its carried
    table's global and its row input's global. When a pure copy rule is
    among the relation's next rules (a delta next state), the next table is
    the tick's table itself, merged with the other rules' rows only when
    there are some; nothing is removed (the carried table is part of the
    tick's table, which the next one contains); and the added rows are
    computed only when something can have been added (rows from the other
    rules, or input facts of the relation). Otherwise the next table is
    built from the rules, and both deltas computed. *)
Fixpoint cgc_next (C : cctx) (rs : list rule) (hs : list (rel * (nat * nat))) (s : gstate)
    (acc : list (nat * (ge * ge))) : option (gstate * list (nat * (ge * ge))) :=
  match hs with
  | [] => Some (s, acc)
  | (h, (c, i)) :: hs' =>
      do ts <- tyof C h;
      do T <- tabof C h;
      let rh := rules_of rs h in
      if existsb (copy_n (length ts)) rh then
        do da <- cg_merge (fun _ => C) ts (filter (fun r => negb (copy_n (length ts) r)) rh) XNil;
        let gA := gs_ng s in
        let s1 := add_def s da in
        let gN := gs_ng s1 in
        let s2 := add_def s1 (XMatchL (XGlob gA) (XGlob T)
                                (XPrim PArr [XPrim (PMergeRows ts) [XPrim PToList [XGlob T]; XGlob gA]])) in
        let addg := dec_rows (XPrim (PMinusRows ts) [XPrim PToList [XGlob gN]; XPrim PToList [XGlob c]]) ts in
        cgc_next C rs hs' s2 (acc ++ [(gN, (XMatchL (XGlob gA) (XMatchL (XGlob i) XNil addg) addg, XNil))])
      else
        do d <- cg_head C rs h XNil;
        let gN := gs_ng s in
        cgc_next C rs hs' (add_def s d)
          (acc ++ [(gN, (dec_rows (XPrim (PMinusRows ts) [XPrim PToList [XGlob gN]; XPrim PToList [XGlob c]]) ts,
                         dec_rows (XPrim (PMinusRows ts) [XPrim PToList [XGlob c]; XPrim PToList [XGlob gN]]) ts))])
  end.

Definition genc (fuel : nat) (p : prog) : option gcodec :=
  let D := decls p in
  let R := rsort (map rname D) in
  if negb (wf_prog p && rstrict R && Nat.ltb 0 fuel) then None else
  let n := length R in
  do tys <- all_some (map (fun r => option_map (fun ts => (r, ts)) (cols D r)) R);
  let outs := filter (fun r => match grole_of D r with Some Output => true | _ => false end) R in
  let states := filter (fun r => match grole_of D r with Some State => true | _ => false end) R in
  let k := length states in
  do stys <- all_some (map (lookup tys) states);
  let cidx := combine states (seq n k) in
  let ridx := combine R (seq 0 n) in
  do sins <- all_some (map (lookup ridx) states);
  let C0 := mk_cctx (combine R (seq (n + k) n)) tys in
  let encs := map (fun ir => match lookup tys (fst ir) with
                             | Some ts =>
                                 match lookup cidx (fst ir) with
                                 | Some c => XMatchL (XGlob (snd ir)) (XGlob c)
                                               (XPrim PArr [XPrim (PMergeRows ts) [XPrim PToList [XGlob c]; enc_rows (snd ir) ts]])
                                 | None => XPrim PArr [enc_rows (snd ir) ts]
                                 end
                             | None => XBail
                             end) (combine R (seq 0 n)) in
  let s0 := mk_gstate encs (n + k + n) C0 in
  do s1 <- cg_strata fuel s0 (strata p);
  do s2n <- cgc_next (gs_ctx s1) (next_rules p) (combine states (combine (seq n k) sins)) s1 [];
  let (s2, nexts) := s2n in
  do outt <- all_some (map (fun r => match tabof (gs_ctx s2) r, lookup tys r with
                                     | Some T, Some ts => Some (T, ts) | _, _ => None end) outs);
  let step := mk_gprog (gs_defs s2)
                (XTup (map (fun tt => dec_table (fst tt) (snd tt)) outt
                       ++ map (fun x => fst (snd x)) nexts ++ map (fun x => snd (snd x)) nexts
                       ++ map (fun x => XGlob (fst x)) nexts)) in
  let load := mk_gprog (map (fun jt => XPrim PArr [enc_rows (fst jt) (snd jt)]) (combine (seq 0 k) stys))
                       (XTup (map XGlob (seq k k))) in
  let dump := mk_gprog [] (XTup (map (fun jt => dec_table (fst jt) (snd jt)) (combine (seq 0 k) stys))) in
  Some (mk_gcodec step load dump R outs states).

Definition raw_rows (rows : list (list value)) : gv := GL (map (fun vs => GL (map GRaw vs)) rows).

(** The carried tables, as the GIR semantics sees them. Extraction runs the
    compiled forms of the three programs when they are linked (all three or
    none: one printed module registers them together), and then these
    values are that module's own arrays, which only it reads. *)
Definition ctabs := list gv.

Definition ir_step_ref (p : gprog) (ins : list (list (list value))) (tabs : ctabs)
    : option (list (list (list value)) * ctabs) :=
  match run_prog p (map raw_rows ins ++ tabs) with
  | Some (GT res) =>
      let nr := length res - length tabs in
      match all_some (map unrows (firstn nr res)) with
      | Some rows => Some (rows, skipn nr res)
      | None => None
      end
  | _ => None
  end.

Definition ir_load_ref (p : gprog) (ins : list (list (list value))) : option ctabs :=
  match run_prog p (map raw_rows ins) with Some (GT tabs) => Some tabs | _ => None end.

Definition ir_dump_ref (p : gprog) (tabs : ctabs) : option (list (list (list value))) :=
  match run_prog p tabs with Some (GT res) => all_some (map unrows res) | _ => None end.

Definition ir_step (p : gprog) (ins : list (list (list value))) (tabs : ctabs) := ir_step_ref p ins tabs.
Definition ir_load (p : gprog) (ins : list (list (list value))) := ir_load_ref p ins.
Definition ir_dump (p : gprog) (tabs : ctabs) := ir_dump_ref p tabs.

(** A state's carried tables, and back. *)
Definition genc_load (g : gcodec) (s : db) : option ctabs := ir_load (gk_load g) (split_rels (gk_states g) s).

Definition genc_dump (g : gcodec) (tabs : ctabs) : option db :=
  option_map (facts_of (gk_states g)) (ir_dump (gk_dump g) tabs).

(** One tick on carried tables: the next tables, the facts the state gained
    and lost, and the outputs. *)
Definition genc_tick (g : gcodec) (tabs : ctabs) (inputs : db) : option (ctabs * db * db * db) :=
  match ir_step (gk_step g) (split_rels (gk_rels g) (norm inputs)) tabs with
  | Some (rows, tabs') =>
      let no := length (gk_outs g) in
      let k := length (gk_states g) in
      Some (tabs', facts_of (gk_states g) (firstn k (skipn no rows)),
            facts_of (gk_states g) (skipn (no + k) rows), facts_of (gk_outs g) (firstn no rows))
  | None => None
  end.

(** ** Carried state updated in place (M5)

    As [genc], but a state relation with a copy rule gets, as its next
    table, its carried table with the rows it gains inserted
    ([PInsRows], in place in the printed code): the rows of its input facts
    and of its other next rules that the carried table does not have, found
    by binary search. The next state then costs the rows gained, not the
    table. *)

(** The first index whose row is not below the row at local 0 (lower bound). *)
Definition rbsearch (T : nat) (ts : list ty) : ge := XPrim (PRBsearch ts) [XGlob T; XVar 0].

(** Whether table [T] has the row at local 0. *)
Definition mem_row (T : nat) (ts : list ty) : ge :=
  XLet (rbsearch T ts)
    (XIf (XPrim (PBin OLt) [XVar 0; XPrim PLen [XGlob T]])
         (XPrim (PBin OEq) [XPrim (PRowCmp ts) [XPrim PGet [XGlob T; XVar 0]; XVar 1]; XConst (GI 0)])
         (XConst (GB false))).

(** The rows of list [l] that table [T] does not have, in order. *)
Definition not_in (T : nat) (ts : list ty) (l : ge) : ge :=
  XFoldR l XNil (XIf (mem_row T ts) (XVar 1) (XCons (XVar 0) (XVar 1))).

(** Each state relation's next table and its added and removed rows; [hs]:
    each state relation with its carried table's global and its row input's
    global. When [use_ins] is [true], a state relation with a bare copy rule
    updates its carried table in place via [PInsRows]; when [use_ins] is
    [false], every state relation builds a fresh next table via [cg_head] and
    computes both deltas with [PMinusRows], emitting no [PInsRows]. *)
Fixpoint cgh_next_b (use_ins : bool) (C : cctx) (rs : list rule) (hs : list (rel * (nat * nat))) (s : gstate)
    (acc : list (ge * (ge * ge))) : option (gstate * list (ge * (ge * ge))) :=
  match hs with
  | [] => Some (s, acc)
  | (h, (c, i)) :: hs' =>
      do ts <- tyof C h;
      let rh := rules_of rs h in
      if use_ins && existsb (copy_n (length ts)) rh then
        do da <- cg_merge (fun _ => C) ts (filter (fun r => negb (copy_n (length ts) r)) rh) XNil;
        let gI := gs_ng s in
        let s1 := add_def s (not_in c ts (XPrim (PMergeRows ts) [enc_rows i ts; da])) in
        cgh_next_b use_ins C rs hs' s1
          (acc ++ [(XPrim (PInsRows ts) [XGlob c; XGlob gI], (dec_rows (XGlob gI) ts, XNil))])
      else
        do d <- cg_head C rs h XNil;
        let gN := gs_ng s in
        cgh_next_b use_ins C rs hs' (add_def s d)
          (acc ++ [(XGlob gN, (dec_rows (XPrim (PMinusRows ts) [XPrim PToList [XGlob gN]; XPrim PToList [XGlob c]]) ts,
                               dec_rows (XPrim (PMinusRows ts) [XPrim PToList [XGlob c]; XPrim PToList [XGlob gN]]) ts))])
  end.

Definition cgh_next := cgh_next_b true.

Definition genh_b (use_ins : bool) (fuel : nat) (p : prog) : option gcodec :=
  let D := decls p in
  let R := rsort (map rname D) in
  if negb (wf_prog p && rstrict R && Nat.ltb 0 fuel) then None else
  let n := length R in
  do tys <- all_some (map (fun r => option_map (fun ts => (r, ts)) (cols D r)) R);
  let outs := filter (fun r => match grole_of D r with Some Output => true | _ => false end) R in
  let states := filter (fun r => match grole_of D r with Some State => true | _ => false end) R in
  let k := length states in
  do stys <- all_some (map (lookup tys) states);
  let cidx := combine states (seq n k) in
  let ridx := combine R (seq 0 n) in
  do sins <- all_some (map (lookup ridx) states);
  let C0 := mk_cctx (combine R (seq (n + k) n)) tys in
  let encs := map (fun ir => match lookup tys (fst ir) with
                             | Some ts =>
                                 match lookup cidx (fst ir) with
                                 | Some c => XMatchL (XGlob (snd ir)) (XGlob c)
                                               (XPrim PArr [XPrim (PMergeRows ts) [XPrim PToList [XGlob c]; enc_rows (snd ir) ts]])
                                 | None => XPrim PArr [enc_rows (snd ir) ts]
                                 end
                             | None => XBail
                             end) ridx in
  let s0 := mk_gstate encs (n + k + n) C0 in
  do s1 <- cg_strata fuel s0 (strata p);
  do s2n <- cgh_next_b use_ins (gs_ctx s1) (next_rules p) (combine states (combine (seq n k) sins)) s1 [];
  let (s2, nexts) := s2n in
  do outt <- all_some (map (fun r => match tabof (gs_ctx s2) r, lookup tys r with
                                     | Some T, Some ts => Some (T, ts) | _, _ => None end) outs);
  let step := mk_gprog (gs_defs s2)
                (XTup (map (fun tt => dec_table (fst tt) (snd tt)) outt
                       ++ map (fun x => fst (snd x)) nexts ++ map (fun x => snd (snd x)) nexts
                       ++ map fst nexts)) in
  let load := mk_gprog (map (fun jt => XPrim PArr [enc_rows (fst jt) (snd jt)]) (combine (seq 0 k) stys))
                       (XTup (map XGlob (seq k k))) in
  let dump := mk_gprog [] (XTup (map (fun jt => dec_table (fst jt) (snd jt)) (combine (seq 0 k) stys))) in
  Some (mk_gcodec step load dump R outs states).

Definition genh := genh_b true.
Definition genh_st := genh_b false.

(** No carried table ([GRef]) in a value, or in a program's constants. The
    in-place step runs only programs whose constants have none
    ([genh_checked]), so a carried table enters a run only as an input. *)
Fixpoint refree (g : gv) : bool :=
  let fix es (l : list gv) : bool := match l with [] => true | x :: r => refree x && es r end in
  match g with
  | GT l | GL l | GA l => es l
  | GInl a | GInr a => refree a
  | GRef _ _ => false
  | _ => true
  end.

Fixpoint refree_ge (e : ge) : bool :=
  let fix es (l : list ge) : bool := match l with [] => true | x :: r => refree_ge x && es r end in
  match e with
  | XVar _ | XGlob _ | XNil | XBail => true
  | XConst c => refree c
  | XLet a b | XCons a b | XGLet a b => refree_ge a && refree_ge b
  | XWith l b => es l && refree_ge b
  | XIf a b c | XCase a b c | XMatchL a b c => refree_ge a && refree_ge b && refree_ge c
  | XTup l | XPrim _ l => es l
  | XProj _ _ a | XInl a | XInr a => refree_ge a
  | XFoldR a b c => refree_ge a && refree_ge b && refree_ge c
  | XRange a b c d | XWhile a b c d => refree_ge a && refree_ge b && refree_ge c && refree_ge d
  end.

Definition refree_prog (p : gprog) : bool := forallb refree_ge (gp_defs p) && refree_ge (gp_main p).

(** The step's table results, checked: result [j] of the last [k] is either
    [PInsRows] on the carried table of slot [j] (global [nr + j], after the
    [nr] row inputs), or a definition that builds a new table ([PArr]). *)
Definition tab_ok (nr nin j : nat) (ds : list ge) (e : ge) : bool :=
  match e with
  | XPrim (PInsRows _) [XGlob c; XGlob _] => Nat.eqb c (nr + j)
  | XGlob g => Nat.leb nin g && match nth_error ds (g - nin) with Some (XPrim PArr [_]) => true | _ => false end
  | _ => false
  end.

Definition frame_ok (p : gprog) (nr k : nat) : bool :=
  match gp_main p with
  | XTup es =>
      Nat.leb k (length es) &&
      forallb (fun je => tab_ok nr (nr + k) (fst je) (gp_defs p) (snd je)) (combine (seq 0 k) (skipn (length es - k) es))
  | _ => false
  end.

Definition genh_checked_b (use_ins : bool) (fuel : nat) (p : prog) : option gcodec :=
  match genh_b use_ins fuel p with
  | Some g => if refree_prog (gk_step g) && frame_ok (gk_step g) (length (gk_rels g)) (length (gk_states g))
              then Some g else None
  | None => None
  end.

Definition genh_checked (fuel : nat) (p : prog) : option gcodec :=
  match genh fuel p with
  | Some g => if refree_prog (gk_step g) && frame_ok (gk_step g) (length (gk_rels g)) (length (gk_states g))
              then Some g else None
  | None => None
  end.

Definition genh_st_checked (fuel : nat) (p : prog) : option gcodec :=
  genh_checked_b false fuel p.
