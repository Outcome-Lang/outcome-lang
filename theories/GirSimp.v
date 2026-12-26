(** * GirSimp: tests already decided on the way are not made again

    The generators compose code: a view's scan narrows a table by a key and
    tests it, then runs a rule's own body, which tests the same key again
    (GirDeltaSub's overlaid scans test each row's key twice; on Friendzi
    half of all instructions are string comparisons, most of them such
    equalities). [simp] walks an expression with what is known at each
    point:
    - each local's symbolic value ([av]): a symbol (a value met on the way
      in), a constant, a global, or a field of one of these, so that copies
      ([XLet (XVar i)], [XWith]) and repeated projections are the same
      value;
    - the outcomes of the enclosing equality tests, as facts about symbolic
      values (they hold wherever the values do, also inside loops and
      under [XWith], which renames the locals).
    A test whose outcome is known is replaced by the branch it takes.

    [simp_ok]: where the expression has a value, the simplified one has the
    same. [simp_prog]: every definition and the main expression. *)
From Stdlib Require Import ZArith String List Bool Lia.
From OC Require Import Types Order Expr Rules Plan Gir GirFacts GirFrame.
Import ListNotations.

(** ** Symbolic values *)

Inductive av : Type :=
| AU                          (* nothing known *)
| AV (s : nat)                (* a symbol: the [s]-th value met on the way in *)
| AC (c : gv)
| AG (g : nat)
| AP (n i : nat) (a : av).    (* field [i] of a tuple of [n] *)

Fixpoint known (a : av) : bool :=
  match a with AU => false | AP _ _ a => known a | _ => true end.

(** [Y]: the symbols' values. *)
Fixpoint den (G Y : list gv) (a : av) : option gv :=
  match a with
  | AU => None
  | AV s => nth_error Y s
  | AC c => Some c
  | AG g => nth_error G g
  | AP n i a =>
      match den G Y a with
      | Some (GT l) => if Nat.eqb (length l) n then nth_error l i else None
      | _ => None
      end
  end.

(** Equality of symbolic values, by structure; constants only of the
    simple kinds. *)
Definition gc_eqb (a b : gv) : bool :=
  match a, b with
  | GI x, GI y => Z.eqb x y
  | GB x, GB y => Bool.eqb x y
  | GS x, GS y => String.eqb x y
  | _, _ => false
  end.

Fixpoint av_eqb (a b : av) : bool :=
  match a, b with
  | AV s, AV s' => Nat.eqb s s'
  | AC c, AC c' => gc_eqb c c'
  | AG g, AG g' => Nat.eqb g g'
  | AP n i a, AP n' i' a' => Nat.eqb n n' && Nat.eqb i i' && av_eqb a a'
  | _, _ => false
  end.

Lemma gc_eqb_eq : forall a b, gc_eqb a b = true -> a = b.
Proof.
  intros a b H. destruct a, b; try discriminate; cbn in H.
  all: first [ apply Z.eqb_eq in H | apply eqb_prop in H | apply String.eqb_eq in H ]; now subst.
Qed.

Lemma av_eqb_eq : forall a b, av_eqb a b = true -> a = b.
Proof.
  induction a as [| s | c | g | n i a IH]; intros [| s' | c' | g' | n' i' a'] H; try discriminate; cbn in H.
  - apply Nat.eqb_eq in H. now subst.
  - apply gc_eqb_eq in H. now subst.
  - apply Nat.eqb_eq in H. now subst.
  - apply andb_true_iff in H as [H H3]. apply andb_true_iff in H as [H1 H2].
    apply Nat.eqb_eq in H1, H2. apply IH in H3. now subst.
Qed.

(** What an expression's value is, when it can be named. *)
Fixpoint absx (E : list av) (e : ge) : av :=
  match e with
  | XVar i => nth i E AU
  | XGlob g => AG g
  | XConst c => AC c
  | XProj n i a => AP n i (absx E a)
  | _ => AU
  end.

(** ** Facts: outcomes of equality tests *)

Definition fact : Type := (av * av * bool)%type.

Definition fact_is (x y : av) (f : fact) : bool :=
  let '(a, b, _) := f in av_eqb a x && av_eqb b y.

Definition outcome_of (K : list fact) (x y : av) : option bool :=
  match find (fact_is x y) K with Some (_, _, r) => Some r | None => None end.

(** The symbolic sides of an equality test. *)
Definition test_of (E : list av) (c : ge) : option (av * av) :=
  match c with
  | XPrim (PBin OEq) [a; b] =>
      let x := absx E a in let y := absx E b in
      if known x && known y then Some (x, y) else None
  | _ => None
  end.

(** The symbolic value of a bound expression: its name, or the next symbol. *)
Definition bind (n : nat) (x : av) : av * nat := if known x then (x, n) else (AV n, S n).

Fixpoint binds (n : nat) (xs : list av) : list av * nat :=
  match xs with
  | [] => ([], n)
  | x :: xs' => let '(a, n1) := bind n x in let '(r, n2) := binds n1 xs' in (a :: r, n2)
  end.

Fixpoint simp (n : nat) (E : list av) (K : list fact) (e : ge) {struct e} : ge :=
  match e with
  | XVar _ | XGlob _ | XConst _ | XNil | XBail => e
  | XLet a b => let '(x, n') := bind n (absx E a) in XLet (simp n E K a) (simp n' (x :: E) K b)
  | XWith es b => let '(E', n') := binds n (map (absx E) es) in XWith (map (simp n E K) es) (simp n' E' K b)
  | XIf c a b =>
      match test_of E c with
      | Some (x, y) =>
          match outcome_of K x y with
          | Some true => simp n E K a
          | Some false => simp n E K b
          | None => XIf (simp n E K c) (simp n E ((x, y, true) :: K) a) (simp n E ((x, y, false) :: K) b)
          end
      | None => XIf (simp n E K c) (simp n E K a) (simp n E K b)
      end
  | XTup es => XTup (map (simp n E K) es)
  | XProj k i a => XProj k i (simp n E K a)
  | XInl a => XInl (simp n E K a)
  | XInr a => XInr (simp n E K a)
  | XCase a l r => XCase (simp n E K a) (simp (S n) (AV n :: E) K l) (simp (S n) (AV n :: E) K r)
  | XCons h t => XCons (simp n E K h) (simp n E K t)
  | XFoldR l i b => XFoldR (simp n E K l) (simp n E K i) (simp (S (S n)) (AV n :: AV (S n) :: E) K b)
  | XRange lo hi i b =>
      XRange (simp n E K lo) (simp n E K hi) (simp n E K i) (simp (S (S n)) (AV n :: AV (S n) :: E) K b)
  | XWhile k s c b =>
      XWhile (simp n E K k) (simp n E K s) (simp (S n) (AV n :: E) K c) (simp (S n) (AV n :: E) K b)
  | XGLet a b => XGLet (simp n E K a) (simp n E K b)
  | XMatchL l a c => XMatchL (simp n E K l) (simp n E K a) (simp (S (S n)) (AV n :: AV (S n) :: E) K c)
  | XPrim p es => XPrim p (map (simp n E K) es)
  end.

(** ** What the symbols and the facts say of a run *)

Definition okv (G Y : list gv) (a : av) (v : gv) : Prop := known a = true -> den G Y a = Some v.

Definition oke (G Y : list gv) (E : list av) (rho : list gv) : Prop :=
  length E = length rho /\ forall i v, nth_error rho i = Some v -> okv G Y (nth i E AU) v.

Definition okf (G Y : list gv) (f : fact) : Prop :=
  let '(a, b, r) := f in
  exists va vb, den G Y a = Some va /\ den G Y b = Some vb /\ prim_sem (PBin OEq) [va; vb] = Some (GB r).

(** Later symbols and globals change nothing said before. *)
Lemma den_more : forall G Y G' Y' a v, den G Y a = Some v -> den (G ++ G') (Y ++ Y') a = Some v.
Proof.
  intros G Y G' Y'. induction a as [| s | c | g | n i a IH]; intros v H; cbn [den] in *; try discriminate; try assumption.
  - rewrite nth_error_app1; [exact H |]. apply nth_error_Some. congruence.
  - rewrite nth_error_app1; [exact H |]. apply nth_error_Some. congruence.
  - destruct (den G Y a) as [w|]; [| discriminate]. rewrite (IH w eq_refl). exact H.
Qed.

Lemma okv_more : forall G Y G' Y' a v, okv G Y a v -> okv (G ++ G') (Y ++ Y') a v.
Proof. intros G Y G' Y' a v H K. apply den_more. exact (H K). Qed.

Lemma oke_more : forall G Y G' Y' E rho, oke G Y E rho -> oke (G ++ G') (Y ++ Y') E rho.
Proof. intros G Y G' Y' E rho [L H]. split; [exact L |]. intros i v Ev. apply okv_more. exact (H i v Ev). Qed.

Lemma okf_more : forall G Y G' Y' K, Forall (okf G Y) K -> Forall (okf (G ++ G') (Y ++ Y')) K.
Proof.
  intros G Y G' Y' K H. eapply Forall_impl; [| exact H]. intros [[a b] r] (va & vb & Da & Db & P).
  exists va, vb. split; [apply den_more; exact Da |]. split; [apply den_more; exact Db | exact P].
Qed.

Lemma oke_syms : forall G Y Y' E rho, oke G Y E rho -> oke G (Y ++ Y') E rho.
Proof. intros G Y Y' E rho H. rewrite <- (app_nil_r G). apply oke_more. exact H. Qed.

Lemma okf_syms : forall G Y Y' K, Forall (okf G Y) K -> Forall (okf G (Y ++ Y')) K.
Proof. intros G Y Y' K H. rewrite <- (app_nil_r G). apply okf_more. exact H. Qed.

Lemma oke_cons : forall G Y E rho a v, okv G Y a v -> oke G Y E rho -> oke G Y (a :: E) (v :: rho).
Proof.
  intros G Y E rho a v Ha [L H]. split; [cbn; now rewrite L |].
  intros [|i] w Ew; [injection Ew as <-; exact Ha | exact (H i w Ew)].
Qed.

Lemma okv_new : forall G Y v Y', okv G (Y ++ v :: Y') (AV (length Y)) v.
Proof. intros G Y v Y' _. cbn [den]. rewrite nth_error_app2, Nat.sub_diag by lia. reflexivity. Qed.

Lemma absx_ok : forall G Y E rho e v, oke G Y E rho -> geval G rho e = Some v -> okv G Y (absx E e) v.
Proof.
  intros G Y E rho e. induction e; intros v He H; cbn [absx]; try (intros K; discriminate K).
  - exact (proj2 He i v H).
  - intros _. exact H.
  - intros _. exact H.
  - intros K. cbn [known] in K. cbn [geval] in H. cbn [den].
    destruct (geval G rho e) as [w|]; [| discriminate].
    rewrite (IHe w He eq_refl K). exact H.
Qed.

(** A named value is the expression's: naming loses no failure. *)
Lemma absx_conv : forall G Y E rho e v, oke G Y E rho -> known (absx E e) = true -> den G Y (absx E e) = Some v ->
  geval G rho e = Some v.
Proof.
  intros G Y E rho e. induction e; intros v He K D; cbn [absx] in *; try discriminate K.
  - destruct He as [L He]. cbn [geval]. destruct (nth_error rho i) as [w|] eqn:Ei.
    + rewrite (He i w Ei K) in D. exact D.
    + apply nth_error_None in Ei. rewrite nth_overflow in K by lia. discriminate K.
  - exact D.
  - exact D.
  - cbn [known] in K. cbn [den] in D. cbn [geval]. destruct (den G Y (absx E e)) as [w|]; [| discriminate].
    rewrite (IHe w He K eq_refl). exact D.
Qed.

(** One value bound: its symbolic value, and the symbols after it. *)
Lemma bind_ok : forall G Y x v a n', bind (length Y) x = (a, n') -> okv G Y x v ->
  exists Y', length (Y ++ Y') = n' /\ okv G (Y ++ Y') a v.
Proof.
  intros G Y x v a n' B Hx. unfold bind in B. destruct (known x) eqn:Kx; injection B as <- <-.
  - exists []. rewrite app_nil_r. split; [reflexivity | exact Hx].
  - exists [v]. split; [rewrite length_app; cbn; lia | apply okv_new].
Qed.

Lemma binds_ok : forall G xs vs Y E n', binds (length Y) xs = (E, n') -> Forall2 (okv G Y) xs vs ->
  exists Y', length (Y ++ Y') = n' /\ oke G (Y ++ Y') E vs.
Proof.
  intros G xs. induction xs as [|x xs IH]; intros vs Y E n' B F; cbn [binds] in B.
  - injection B as <- <-. inversion F; subst. exists []. rewrite app_nil_r. split; [reflexivity |].
    split; [reflexivity |]. intros [|i] v Ev; discriminate Ev.
  - destruct (bind (length Y) x) as [a n1] eqn:B1. destruct (binds n1 xs) as [r n2] eqn:B2.
    injection B as <- <-. inversion F as [| x0 v xs0 vs' Hx Hxs]; subst.
    destruct (bind_ok G Y x v a n1 B1 Hx) as (Y1 & L1 & Ha). subst n1.
    destruct (IH vs' (Y ++ Y1) r n2 B2) as (Y2 & L2 & Hr).
    { eapply Forall2_impl; [| exact Hxs]. intros z w Hz. rewrite <- (app_nil_r G). apply okv_more. exact Hz. }
    exists (Y1 ++ Y2). rewrite app_assoc. split; [exact L2 |].
    apply oke_cons; [| exact Hr]. rewrite <- (app_nil_r G). apply okv_more. exact Ha.
Qed.

Lemma test_ok : forall G Y E rho c x y r, oke G Y E rho -> test_of E c = Some (x, y) ->
  geval G rho c = Some (GB r) -> okf G Y (x, y, r).
Proof.
  intros G Y E rho c x y r He T H. destruct c; try discriminate. destruct p; try discriminate. destruct o; try discriminate.
  destruct es as [|a [|b [|? ?]]]; try discriminate. cbn [test_of] in T.
  destruct (known (absx E a)) eqn:Ka; [| discriminate]. destruct (known (absx E b)) eqn:Kb; [| discriminate].
  cbn [andb] in T. injection T as <- <-.
  rewrite geval_prim in H. cbn [gevals] in H.
  destruct (geval G rho a) as [va|] eqn:Ea; [| discriminate]. destruct (geval G rho b) as [vb|] eqn:Eb; [| discriminate].
  exists va, vb. split; [exact (absx_ok G Y E rho a va He Ea Ka) |].
  split; [exact (absx_ok G Y E rho b vb He Eb Kb) | exact H].
Qed.

(** A known outcome is the test's, which has a value. *)
Lemma outcome_ok : forall G Y E rho K c x y r, oke G Y E rho -> Forall (okf G Y) K -> test_of E c = Some (x, y) ->
  outcome_of K x y = Some r -> geval G rho c = Some (GB r).
Proof.
  intros G Y E rho K c x y r He HK T O. unfold outcome_of in O.
  destruct (find (fact_is x y) K) as [[[a b] r0]|] eqn:F; [| discriminate]. injection O as <-.
  destruct (find_some _ _ F) as [Hin Is]. cbn [fact_is] in Is. apply andb_true_iff in Is as [I1 I2].
  apply av_eqb_eq in I1, I2. subst a b.
  rewrite Forall_forall in HK. destruct (HK _ Hin) as (va & vb & Da & Db & P).
  destruct c; try discriminate. destruct p; try discriminate. destruct o; try discriminate.
  destruct es as [|a [|b [|? ?]]]; try discriminate. cbn [test_of] in T.
  destruct (known (absx E a)) eqn:Ka; [| discriminate]. destruct (known (absx E b)) eqn:Kb; [| discriminate].
  cbn [andb] in T. injection T as <- <-.
  rewrite geval_prim. cbn [gevals].
  rewrite (absx_conv G Y E rho a va He Ka Da), (absx_conv G Y E rho b vb He Kb Db). exact P.
Qed.

(** ** The simplified expression has the same value, or fails as well *)

Definition simp_spec (e : ge) : Prop :=
  forall G Y E K rho, oke G Y E rho -> Forall (okf G Y) K -> geval G rho (simp (length Y) E K e) = geval G rho e.

Lemma simp_es : forall es, Forall simp_spec es -> forall G Y E K rho,
  oke G Y E rho -> Forall (okf G Y) K -> gevals G rho (map (simp (length Y) E K) es) = gevals G rho es.
Proof.
  intros es F. induction F as [| e es He F IH]; intros G Y E K rho Hr HK; cbn [gevals map]; [reflexivity |].
  rewrite (He G Y E K rho Hr HK), (IH G Y E K rho Hr HK). reflexivity.
Qed.

Lemma absx_es : forall G Y E rho es vs, oke G Y E rho -> gevals G rho es = Some vs -> Forall2 (okv G Y) (map (absx E) es) vs.
Proof.
  intros G Y E rho. induction es as [|e es IH]; intros vs Hr H; cbn [gevals map] in *; [injection H as <-; constructor |].
  destruct (geval G rho e) as [v|] eqn:Ee; [| discriminate].
  destruct (gevals G rho es) as [ws|] eqn:Es; [| discriminate]. injection H as <-.
  constructor; [exact (absx_ok G Y E rho e v Hr Ee) | exact (IH ws Hr eq_refl)].
Qed.

(** One and two values met on the way in. *)
Lemma step1 : forall G Y E K rho x, oke G Y E rho -> Forall (okf G Y) K ->
  length (Y ++ [x]) = S (length Y) /\ oke G (Y ++ [x]) (AV (length Y) :: E) (x :: rho) /\ Forall (okf G (Y ++ [x])) K.
Proof.
  intros G Y E K rho x Hr HK. split; [rewrite length_app; cbn; lia |].
  split; [apply oke_cons; [apply okv_new | apply oke_syms; exact Hr] | apply okf_syms; exact HK].
Qed.

Lemma step2 : forall G Y E K rho x w, oke G Y E rho -> Forall (okf G Y) K ->
  length (Y ++ [x; w]) = S (S (length Y)) /\
  oke G (Y ++ [x; w]) (AV (length Y) :: AV (S (length Y)) :: E) (x :: w :: rho) /\ Forall (okf G (Y ++ [x; w])) K.
Proof.
  intros G Y E K rho x w Hr HK. split; [rewrite length_app; cbn; lia |].
  split; [| apply okf_syms; exact HK].
  apply oke_cons; [apply okv_new |]. apply oke_cons; [| apply oke_syms; exact Hr].
  intros _. cbn [den]. rewrite nth_error_app2 by lia. replace (S (length Y) - length Y) with 1 by lia. reflexivity.
Qed.

Lemma simp1 : forall b, simp_spec b -> forall G Y E K rho x, oke G Y E rho -> Forall (okf G Y) K ->
  geval G (x :: rho) (simp (S (length Y)) (AV (length Y) :: E) K b) = geval G (x :: rho) b.
Proof.
  intros b Hb G Y E K rho x Hr HK. destruct (step1 G Y E K rho x Hr HK) as (L & He & HK'). rewrite <- L.
  exact (Hb G _ _ _ _ He HK').
Qed.

Lemma simp2 : forall b, simp_spec b -> forall G Y E K rho x w, oke G Y E rho -> Forall (okf G Y) K ->
  geval G (x :: w :: rho) (simp (S (S (length Y))) (AV (length Y) :: AV (S (length Y)) :: E) K b) = geval G (x :: w :: rho) b.
Proof.
  intros b Hb G Y E K rho x w Hr HK. destruct (step2 G Y E K rho x w Hr HK) as (L & He & HK'). rewrite <- L.
  exact (Hb G _ _ _ _ He HK').
Qed.

(** Loops whose bodies agree. *)
Lemma foldr_go_eq : forall G rho b b' vi, (forall x acc, geval G (x :: acc :: rho) b' = geval G (x :: acc :: rho) b) ->
  forall xs, foldr_go G rho b' vi xs = foldr_go G rho b vi xs.
Proof.
  intros G rho b b' vi Hb. induction xs as [|x xs IH]; cbn [foldr_go]; [reflexivity |].
  fold (foldr_go G rho b vi). fold (foldr_go G rho b' vi). rewrite IH.
  destruct (foldr_go G rho b vi xs) as [acc|]; [apply Hb | reflexivity].
Qed.

Lemma range_go_eq : forall G rho b b' h vi, (forall x acc, geval G (x :: acc :: rho) b' = geval G (x :: acc :: rho) b) ->
  forall k, range_go G rho b' h vi k = range_go G rho b h vi k.
Proof.
  intros G rho b b' h vi Hb. induction k as [|k IH]; cbn [range_go]; [reflexivity |].
  fold (range_go G rho b h vi). fold (range_go G rho b' h vi). rewrite IH.
  destruct (range_go G rho b h vi k) as [acc|]; [apply Hb | reflexivity].
Qed.

Lemma while_eq : forall G rho n n' s s' c c' b b',
  geval G rho n' = geval G rho n -> geval G rho s' = geval G rho s ->
  (forall x, geval G (x :: rho) c' = geval G (x :: rho) c) -> (forall x, geval G (x :: rho) b' = geval G (x :: rho) b) ->
  geval G rho (XWhile n' s' c' b') = geval G rho (XWhile n s c b).
Proof.
  intros G rho n n' s s' c c' b b' Hn Hs Hc Hb. cbn [geval]. rewrite Hn, Hs.
  destruct (geval G rho n) as [wn|]; [| reflexivity]. destruct wn as [| | z | | | | | | | |]; try reflexivity.
  destruct (geval G rho s) as [w|]; [| reflexivity].
  clear Hs. revert w. induction (Z.to_nat z) as [|k IH]; intros w; [reflexivity |].
  rewrite Hc, Hb. destruct (geval G (w :: rho) c) as [t|]; [| reflexivity].
  destruct t as [| r | | | | | | | | |]; try reflexivity. destruct r; [| reflexivity].
  destruct (geval G (w :: rho) b) as [w'|]; [apply IH | reflexivity].
Qed.

Theorem simp_ok : forall e, simp_spec e.
Proof.
  apply ge_ind'; unfold simp_spec.
  - (* XVar *) reflexivity.
  - (* XGlob *) reflexivity.
  - (* XConst *) reflexivity.
  - (* XLet *) intros a b IHa IHb G Y E K rho Hr HK. cbn [simp].
    destruct (bind (length Y) (absx E a)) as [x n'] eqn:B. cbn [geval]. rewrite (IHa G Y E K rho Hr HK).
    destruct (geval G rho a) as [va|] eqn:Ea; [| reflexivity].
    destruct (bind_ok G Y _ va x n' B (absx_ok G Y E rho a va Hr Ea)) as (Y' & L & Hx). rewrite <- L.
    apply IHb; [apply oke_cons; [exact Hx | apply oke_syms; exact Hr] | apply okf_syms; exact HK].
  - (* XWith *) intros es b IHes IHb G Y E K rho Hr HK. cbn [simp].
    destruct (binds (length Y) (map (absx E) es)) as [E' n'] eqn:B.
    rewrite !geval_with, (simp_es es IHes G Y E K rho Hr HK).
    destruct (gevals G rho es) as [vs|] eqn:Es; [| reflexivity].
    destruct (binds_ok G _ vs Y E' n' B (absx_es G Y E rho es vs Hr Es)) as (Y' & L & He).
    rewrite <- L. apply IHb; [exact He | apply okf_syms; exact HK].
  - (* XIf *) intros c a b IHc IHa IHb G Y E K rho Hr HK. cbn [simp].
    destruct (test_of E c) as [[x y]|] eqn:T.
    + destruct (outcome_of K x y) as [r0|] eqn:O.
      * pose proof (outcome_ok G Y E rho K c x y r0 Hr HK T O) as Ec. cbn [geval]. rewrite Ec.
        destruct r0; [exact (IHa G Y E K rho Hr HK) | exact (IHb G Y E K rho Hr HK)].
      * cbn [geval]. rewrite (IHc G Y E K rho Hr HK).
        destruct (geval G rho c) as [[| r | | | | | | | | |]|] eqn:Ec; try reflexivity.
        pose proof (test_ok G Y E rho c x y r Hr T Ec) as F.
        destruct r; [apply IHa | apply IHb]; try assumption; constructor; assumption.
    + cbn [geval]. rewrite (IHc G Y E K rho Hr HK), (IHa G Y E K rho Hr HK), (IHb G Y E K rho Hr HK). reflexivity.
  - (* XTup *) intros es IHes G Y E K rho Hr HK. cbn [simp]. rewrite !geval_tup, (simp_es es IHes G Y E K rho Hr HK). reflexivity.
  - (* XProj *) intros n i a IHa G Y E K rho Hr HK. cbn [simp geval]. rewrite (IHa G Y E K rho Hr HK). reflexivity.
  - (* XInl *) intros a IHa G Y E K rho Hr HK. cbn [simp geval]. rewrite (IHa G Y E K rho Hr HK). reflexivity.
  - (* XInr *) intros a IHa G Y E K rho Hr HK. cbn [simp geval]. rewrite (IHa G Y E K rho Hr HK). reflexivity.
  - (* XCase *) intros a l r IHa IHl IHr G Y E K rho Hr HK. cbn [simp geval]. rewrite (IHa G Y E K rho Hr HK).
    destruct (geval G rho a) as [w|]; [| reflexivity].
    destruct w; try reflexivity; [exact (simp1 l IHl G Y E K rho _ Hr HK) | exact (simp1 r IHr G Y E K rho _ Hr HK)].
  - (* XNil *) reflexivity.
  - (* XCons *) intros h t IHh IHt G Y E K rho Hr HK. cbn [simp geval].
    rewrite (IHh G Y E K rho Hr HK), (IHt G Y E K rho Hr HK). reflexivity.
  - (* XFoldR *) intros l i b IHl IHi IHb G Y E K rho Hr HK. cbn [simp].
    rewrite !geval_foldr, (IHl G Y E K rho Hr HK), (IHi G Y E K rho Hr HK).
    destruct (geval G rho l) as [w|]; [| reflexivity]. destruct w; try reflexivity.
    destruct (geval G rho i) as [vi|]; [| reflexivity].
    apply foldr_go_eq. intros x acc. exact (simp2 b IHb G Y E K rho x acc Hr HK).
  - (* XRange *) intros lo hi i b IHlo IHhi IHi IHb G Y E K rho Hr HK. cbn [simp].
    rewrite !geval_range, (IHlo G Y E K rho Hr HK), (IHhi G Y E K rho Hr HK), (IHi G Y E K rho Hr HK).
    destruct (geval G rho lo) as [w1|]; [| reflexivity]. destruct w1; try reflexivity.
    destruct (geval G rho hi) as [w2|]; [| reflexivity]. destruct w2; try reflexivity.
    destruct (geval G rho i) as [vi|]; [| reflexivity].
    apply range_go_eq. intros x acc. exact (simp2 b IHb G Y E K rho x acc Hr HK).
  - (* XWhile *) intros k s c b IHk IHs IHc IHb G Y E K rho Hr HK. cbn [simp]. apply while_eq.
    + exact (IHk G Y E K rho Hr HK).
    + exact (IHs G Y E K rho Hr HK).
    + intros x. exact (simp1 c IHc G Y E K rho x Hr HK).
    + intros x. exact (simp1 b IHb G Y E K rho x Hr HK).
  - (* XGLet *) intros a b IHa IHb G Y E K rho Hr HK. cbn [simp geval]. rewrite (IHa G Y E K rho Hr HK).
    destruct (geval G rho a) as [w|]; [| reflexivity]. apply IHb.
    + rewrite <- (app_nil_r Y). apply oke_more. exact Hr.
    + rewrite <- (app_nil_r Y). apply okf_more. exact HK.
  - (* XMatchL *) intros l a c IHl IHa IHc G Y E K rho Hr HK. cbn [simp geval].
    rewrite (IHl G Y E K rho Hr HK), (IHa G Y E K rho Hr HK).
    destruct (geval G rho l) as [w|]; [| reflexivity]. destruct w as [| | | | | | | xs | | |]; try reflexivity.
    destruct xs as [|x xs]; [reflexivity |]. exact (simp2 c IHc G Y E K rho x (GL xs) Hr HK).
  - (* XPrim *) intros p es IHes G Y E K rho Hr HK. cbn [simp]. rewrite !geval_prim, (simp_es es IHes G Y E K rho Hr HK). reflexivity.
  - (* XBail *) reflexivity.
Qed.

(** ** A program: every definition and the main expression *)

Definition simp0 (e : ge) : ge := simp 0 [] [] e.

Theorem simp0_eq : forall G e, geval G [] (simp0 e) = geval G [] e.
Proof.
  intros G e. apply (simp_ok e G [] [] [] []); [| constructor].
  split; [reflexivity |]. intros [|i] w Ew; discriminate Ew.
Qed.

Definition simp_prog (p : gprog) : gprog := mk_gprog (map simp0 (gp_defs p)) (simp0 (gp_main p)).

Lemma run_defs_simp : forall ds G, run_defs G (map simp0 ds) = run_defs G ds.
Proof.
  induction ds as [|d ds IH]; intros G; cbn [map run_defs]; [reflexivity |]. rewrite simp0_eq.
  destruct (geval G [] d); [apply IH | reflexivity].
Qed.

Theorem simp_prog_eq : forall p inputs, run_prog (simp_prog p) inputs = run_prog p inputs.
Proof.
  intros p inputs. unfold run_prog, simp_prog. cbn [gp_defs gp_main]. rewrite run_defs_simp.
  destruct (run_defs inputs (gp_defs p)); [apply simp0_eq | reflexivity].
Qed.

Print Assumptions simp_prog_eq.
