(** * Bound: static bounds on what an expression costs.

    [ebound n G e] computes two bounds for [e], as expressions over the sizes
    of its free variables ([G] gives each variable's size as such an
    expression): the size of its value, and its cost under [Expr.eval_b].
    Bounds are built from constants, sums, products and maxima, so they grow
    polynomially; the one construct that could grow faster, a fold whose body
    makes the accumulator more than a fixed amount bigger at each step
    (squaring it, [acc ++ acc], [(acc, acc)]), is refused ([lin]).

    Main result, [ebound_sound]: when the variables' values are no bigger than
    [G] says, [eval_b] costs at most the cost bound (so any budget at least
    that big lets it finish, [Cost.eval_b_cost]) and its value is no bigger
    than the size bound. *)

From Stdlib Require Import ZArith NArith String Ascii List Bool Lia.
From OC Require Import Types Crypto Expr Cost Rules.
Import ListNotations.

(** ** Sizes of values *)

Fixpoint vsize (v : value) : nat :=
  match v with
  | VUnit | VBool _ | VNil => 1
  | VInt z => S (zwords z)
  | VStr s => S (String.length s)
  | VPair a b | VCons a b => S (vsize a + vsize b)
  | VInl a | VInr a => S (vsize a)
  end.

Lemma vsize_pos : forall v, 1 <= vsize v.
Proof. destruct v; simpl; lia. Qed.

(** ** Bounds *)

Inductive bexp : Type :=
| BC (k : nat)
| BV (i : nat)          (* the size of symbolic variable [i] *)
| BAdd (p q : bexp)
| BMul (p q : bexp)
| BMax (p q : bexp)
| BW (p : bexp)         (* the machine words of an integer of at most [p] *)
| BDiv16 (p : bexp)     (* integer division by 16 (digits -> 64-bit words, parse_cost) *)
| BShowC (p : bexp).    (* exact show_cost of an integer of at most [p] words *)

(** The machine words of an integer of magnitude at most [k] ([zwords_def]). *)
Definition wds (k : nat) : nat := S ((Nat.log2 k + 1) / 64).

Lemma wds_mono : forall a b, a <= b -> wds a <= wds b.
Proof. intros a b H. unfold wds. apply le_n_S, Nat.div_le_mono; [lia |]. pose proof (Nat.log2_le_mono a b H). lia. Qed.

Lemma wds_le : forall k, wds k <= S k.
Proof.
  intros k. unfold wds. apply le_n_S. pose proof (Nat.log2_le_lin k). destruct k as [|k]; [cbn; lia |].
  assert ((Nat.log2 (S k) + 1) / 64 <= Nat.log2 (S k) + 1) by (apply Nat.div_le_upper_bound; lia).
  pose proof (Nat.log2_lt_lin (S k) ltac:(lia)). lia.
Qed.

Lemma show_cost_mono : forall a b, a <= b -> show_cost a <= show_cost b.
Proof.
  intros a b H. unfold show_cost, k_show1, k_show.
  destruct (Nat.leb a 1) eqn:Ea, (Nat.leb b 1) eqn:Eb;
    try apply Nat.leb_le in Ea; try apply Nat.leb_gt in Ea;
    try apply Nat.leb_le in Eb; try apply Nat.leb_gt in Eb; nia.
Qed.

Fixpoint beval (s : nat -> nat) (p : bexp) : nat :=
  match p with
  | BC k => k
  | BV i => s i
  | BAdd p q => beval s p + beval s q
  | BMul p q => beval s p * beval s q
  | BMax p q => Nat.max (beval s p) (beval s q)
  | BW p => wds (beval s p)
  | BDiv16 p => beval s p / 16
  | BShowC p => show_cost (beval s p)
  end.

Definition upd (s : nat -> nat) (i k : nat) : nat -> nat :=
  fun j => if Nat.eqb j i then k else s j.

(** Does [p] mention variable [i]? Are all its variables below [n]? *)
Fixpoint bment (i : nat) (p : bexp) : bool :=
  match p with
  | BC _ => false
  | BV j => Nat.eqb i j
  | BAdd p q | BMul p q | BMax p q => bment i p || bment i q
  | BW p | BDiv16 p | BShowC p => bment i p
  end.

Fixpoint bfresh (n : nat) (p : bexp) : bool :=
  match p with
  | BC _ => true
  | BV j => Nat.ltb j n
  | BAdd p q | BMul p q | BMax p q => bfresh n p && bfresh n q
  | BW p | BDiv16 p | BShowC p => bfresh n p
  end.

Fixpoint bsubst (i : nat) (q p : bexp) : bexp :=
  match p with
  | BC k => BC k
  | BV j => if Nat.eqb i j then q else BV j
  | BAdd a b => BAdd (bsubst i q a) (bsubst i q b)
  | BMul a b => BMul (bsubst i q a) (bsubst i q b)
  | BMax a b => BMax (bsubst i q a) (bsubst i q b)
  | BW a => BW (bsubst i q a)
  | BDiv16 a => BDiv16 (bsubst i q a)
  | BShowC a => BShowC (bsubst i q a)
  end.

Lemma beval_mono : forall p s s', (forall i, s i <= s' i) -> beval s p <= beval s' p.
Proof.
  induction p as [c|j|p1 IHp1 p2 IHp2|p1 IHp1 p2 IHp2|p1 IHp1 p2 IHp2|p1 IHp1|p1 IHp1|p1 IHp1]; intros s s' H; cbn [beval]; auto.
  - specialize (IHp1 s s' H). specialize (IHp2 s s' H). lia.
  - apply Nat.mul_le_mono; auto.
  - specialize (IHp1 s s' H). specialize (IHp2 s s' H). lia.
  - apply wds_mono; auto.
  - apply Nat.div_le_mono; [lia | auto].
  - apply show_cost_mono; auto.
Qed.

Lemma beval_upd_noment : forall p i k s, bment i p = false -> beval (upd s i k) p = beval s p.
Proof.
  induction p as [c|j|p1 IHp1 p2 IHp2|p1 IHp1 p2 IHp2|p1 IHp1 p2 IHp2|p1 IHp1|p1 IHp1|p1 IHp1]; intros i m s H; simpl in *; auto;
    try (rewrite IHp1 by assumption; reflexivity);
    try (apply orb_false_iff in H as [H1 H2]; rewrite IHp1, IHp2 by auto; reflexivity).
  unfold upd. rewrite Nat.eqb_sym, H. reflexivity.
Qed.

Lemma bfresh_noment : forall p n, bfresh n p = true -> bment n p = false.
Proof.
  induction p as [c|j|p1 IHp1 p2 IHp2|p1 IHp1 p2 IHp2|p1 IHp1 p2 IHp2|p1 IHp1|p1 IHp1|p1 IHp1]; intros n H; simpl in *; auto;
    try (apply andb_true_iff in H as [H1 H2]; rewrite IHp1, IHp2 by auto; reflexivity).
  apply Nat.ltb_lt in H. apply Nat.eqb_neq. lia.
Qed.

Lemma bfresh_le : forall p n m, n <= m -> bfresh n p = true -> bfresh m p = true.
Proof.
  induction p as [c|j|p1 IHp1 p2 IHp2|p1 IHp1 p2 IHp2|p1 IHp1 p2 IHp2|p1 IHp1|p1 IHp1|p1 IHp1]; intros n m Hle H; simpl in *; auto;
    try (eapply IHp1; eauto; fail);
    try (apply andb_true_iff in H as [H1 H2]; rewrite (IHp1 n m), (IHp2 n m) by auto; reflexivity).
  apply Nat.ltb_lt in H. apply Nat.ltb_lt. lia.
Qed.

Lemma beval_upd_fresh : forall p n k s, bfresh n p = true -> beval (upd s n k) p = beval s p.
Proof. intros. apply beval_upd_noment. apply bfresh_noment. auto. Qed.

Lemma beval_subst : forall p i q s, beval s (bsubst i q p) = beval (upd s i (beval s q)) p.
Proof.
  induction p as [c|j|p1 IHp1 p2 IHp2|p1 IHp1 p2 IHp2|p1 IHp1 p2 IHp2|p1 IHp1|p1 IHp1|p1 IHp1]; intros i q s; simpl; auto;
    try (rewrite IHp1; reflexivity).
  unfold upd. rewrite Nat.eqb_sym. destruct (Nat.eqb j i); reflexivity.
Qed.

Lemma bfresh_subst : forall p n q, bfresh (S n) p = true -> bfresh n q = true ->
  bfresh n (bsubst n q p) = true.
Proof.
  induction p as [c|j|p1 IHp1 p2 IHp2|p1 IHp1 p2 IHp2|p1 IHp1 p2 IHp2|p1 IHp1|p1 IHp1|p1 IHp1]; intros n q Hp Hq; simpl in *; auto;
    try (apply andb_true_iff in Hp as [H1 H2]; rewrite IHp1, IHp2 by auto; reflexivity).
  destruct (Nat.eqb n j) eqn:E; auto.
  apply Nat.eqb_neq in E. apply Nat.ltb_lt in Hp. apply Nat.ltb_lt. lia.
Qed.

Lemma bfresh_drop : forall p n, bfresh (S n) p = true -> bment n p = false -> bfresh n p = true.
Proof.
  induction p as [c|j|p1 IHp1 p2 IHp2|p1 IHp1 p2 IHp2|p1 IHp1 p2 IHp2|p1 IHp1|p1 IHp1|p1 IHp1]; intros n H1 H2; simpl in *; auto;
    try (apply andb_true_iff in H1 as [A B]; apply orb_false_iff in H2 as [C D];
         rewrite IHp1, IHp2 by auto; reflexivity).
  apply Nat.ltb_lt in H1. apply Nat.eqb_neq in H2. apply Nat.ltb_lt. lia.
Qed.

(** Syntactic predecessor: strips a leading/trailing 1-unit tag without
    simplifying the whole expression. *)
Definition bpred (b : bexp) : bexp :=
  match b with
  | BC k => BC (Nat.pred k)
  | BAdd (BC 1) p | BAdd p (BC 1) => p
  | BAdd (BC (S k)) p => BAdd (BC k) p
  | BAdd p (BC (S k)) => BAdd p (BC k)
  | _ => b
  end.

Lemma bpred_le : forall b sg, beval sg b <= S (beval sg (bpred b)).
Proof.
  intros b sg. destruct b as [k|j|a c|a c|a c|a|a|a]; cbn [bpred beval]; try lia.
  destruct a as [[|[|ka]]| | | | | | |]; cbn [beval]; try lia;
    destruct c as [[|[|kc]]| | | | | | |]; cbn [beval]; lia.
Qed.

Lemma bpred_fresh : forall b n, bfresh n b = true -> bfresh n (bpred b) = true.
Proof.
  intros b n H. destruct b as [k|j|a c|a c|a c|a|a|a]; cbn [bpred bfresh] in *; auto.
  apply andb_true_iff in H as [Ha Hc].
  destruct a as [[|[|ka]]| | | | | | |]; cbn [bfresh] in *; rewrite ?Ha, ?Hc; auto;
    destruct c as [[|[|kc]]| | | | | | |]; cbn [bfresh] in *; rewrite ?Ha, ?Hc; auto.
Qed.

(** ** The accumulator check

    [lin i p = Some r]: [p] is at most variable [i] plus [r], and [r] does
    not mention [i]. So a fold body whose size bound passes this check makes
    the accumulator at most [r] bigger per step. *)
Fixpoint lin (i : nat) (p : bexp) : option bexp :=
  if negb (bment i p) then Some p else
  match p with
  | BV _ => Some (BC 0)
  | BAdd a b =>
      if bment i a then
        if bment i b then None
        else match lin i a with Some r => Some (BAdd r b) | None => None end
      else match lin i b with Some r => Some (BAdd a r) | None => None end
  | BMax a b =>
      match lin i a, lin i b with
      | Some r1, Some r2 => Some (BMax r1 r2)
      | _, _ => None
      end
  | _ => None
  end.

Lemma lin_spec : forall p i r, lin i p = Some r ->
  bment i r = false /\ forall s, beval s p <= s i + beval s r.
Proof.
  induction p as [c|j|p1 IHp1 p2 IHp2|p1 IHp1 p2 IHp2|p1 IHp1 p2 IHp2|p1 IHp1|p1 IHp1|p1 IHp1]; intros i r H; simpl in H.
  - inversion H; subst. split; [reflexivity | intros; simpl; lia].
  - destruct (Nat.eqb i j) eqn:E; simpl in H; inversion H; subst.
    + apply Nat.eqb_eq in E. subst. split; [reflexivity | intros; simpl; lia].
    + simpl. rewrite E. split; [reflexivity | intros; simpl; lia].
  - destruct (bment i p1) eqn:E1; destruct (bment i p2) eqn:E2; simpl in H.
    + discriminate.
    + destruct (lin i p1) as [r1|] eqn:L1; [| discriminate]. inversion H; subst.
      destruct (IHp1 _ _ L1) as [N1 B1]. simpl. rewrite N1, E2. split; [reflexivity |].
      intro s. specialize (B1 s). lia.
    + destruct (lin i p2) as [r2|] eqn:L2; [| discriminate]. inversion H; subst.
      destruct (IHp2 _ _ L2) as [N2 B2]. simpl. rewrite E1, N2. split; [reflexivity |].
      intro s. specialize (B2 s). lia.
    + inversion H; subst. simpl. rewrite E1, E2. split; [reflexivity | intros; lia].
  - destruct (bment i p1 || bment i p2) eqn:E; simpl in H; [discriminate |].
    inversion H; subst. simpl. rewrite E. split; [reflexivity | intros; lia].
  - destruct (bment i p1 || bment i p2) eqn:E; simpl in H.
    + destruct (lin i p1) as [r1|] eqn:L1; [| discriminate].
      destruct (lin i p2) as [r2|] eqn:L2; [| discriminate]. inversion H; subst.
      destruct (IHp1 _ _ L1) as [N1 B1]. destruct (IHp2 _ _ L2) as [N2 B2].
      simpl. rewrite N1, N2. split; [reflexivity |].
      intro s. specialize (B1 s). specialize (B2 s). lia.
    + inversion H; subst. simpl. rewrite E. split; [reflexivity | intros; lia].
  - destruct (bment i p1) eqn:E; simpl in H; [discriminate |].
    inversion H; subst. simpl. rewrite E. split; [reflexivity | intros; lia].
  - destruct (bment i p1) eqn:E; simpl in H; [discriminate |].
    inversion H; subst. simpl. rewrite E. split; [reflexivity | intros; lia].
  - destruct (bment i p1) eqn:E; simpl in H; [discriminate |].
    inversion H; subst. simpl. rewrite E. split; [reflexivity | intros; lia].
Qed.

Lemma lin_fresh : forall p i n r, lin i p = Some r -> bfresh n p = true -> bfresh n r = true.
Proof.
  induction p as [c|j|p1 IHp1 p2 IHp2|p1 IHp1 p2 IHp2|p1 IHp1 p2 IHp2|p1 IHp1|p1 IHp1|p1 IHp1]; intros i n r H F; simpl in H.
  - inversion H; subst; auto.
  - destruct (Nat.eqb i j); simpl in H; inversion H; subst; auto.
  - simpl in F. apply andb_true_iff in F as [F1 F2].
    destruct (bment i p1) eqn:E1; destruct (bment i p2) eqn:E2; simpl in H.
    + discriminate.
    + destruct (lin i p1) eqn:L1; [| discriminate]. inversion H; subst.
      simpl. rewrite (IHp1 _ _ _ L1 F1), F2. reflexivity.
    + destruct (lin i p2) eqn:L2; [| discriminate]. inversion H; subst.
      simpl. rewrite (IHp2 _ _ _ L2 F2), F1. reflexivity.
    + inversion H; subst. simpl. rewrite F1, F2. reflexivity.
  - destruct (bment i p1 || bment i p2); simpl in H; [discriminate |].
    inversion H; subst; auto.
  - simpl in F. apply andb_true_iff in F as [F1 F2].
    destruct (bment i p1 || bment i p2); simpl in H.
    + destruct (lin i p1) eqn:L1; [| discriminate].
      destruct (lin i p2) eqn:L2; [| discriminate]. inversion H; subst.
      simpl. rewrite (IHp1 _ _ _ L1 F1), (IHp2 _ _ _ L2 F2). reflexivity.
    + inversion H; subst. simpl. rewrite F1, F2. reflexivity.
  - destruct (bment i p1); simpl in H; [discriminate |]. inversion H; subst; auto.
  - destruct (bment i p1); simpl in H; [discriminate |]. inversion H; subst; auto.
  - destruct (bment i p1); simpl in H; [discriminate |]. inversion H; subst; auto.
Qed.


(** ** Growth linear in one variable

    [ldec i p = Some (a, b)]: [p] is at most [a] plus [b] times variable
    [i], and neither mentions [i]. A fold step whose growth is linear in the
    element's size adds up, over the whole list, to at most the list's size
    times [a + b]: the elements' sizes add up to at most the list's. *)
Fixpoint ldec (i : nat) (p : bexp) : option (bexp * bexp) :=
  if negb (bment i p) then Some (p, BC 0) else
  match p with
  | BC _ => Some (p, BC 0)
  | BV _ => Some (BC 0, BC 1)
  | BAdd a b =>
      match ldec i a, ldec i b with Some (a1, b1), Some (a2, b2) => Some (BAdd a1 a2, BAdd b1 b2) | _, _ => None end
  | BMax a b =>
      match ldec i a, ldec i b with Some (a1, b1), Some (a2, b2) => Some (BMax a1 a2, BMax b1 b2) | _, _ => None end
  | BMul a b =>
      if bment i a then
        if bment i b then None
        else match ldec i a with Some (a1, b1) => Some (BMul a1 b, BMul b1 b) | None => None end
      else match ldec i b with Some (a2, b2) => Some (BMul a a2, BMul a b2) | None => None end
  | BW _ | BDiv16 _ | BShowC _ => None
  end.

Lemma ldec_spec : forall p i a b, ldec i p = Some (a, b) ->
  bment i a = false /\ bment i b = false /\ forall s, beval s p <= beval s a + beval s b * s i.
Proof.
  induction p as [c|j|p1 IHp1 p2 IHp2|p1 IHp1 p2 IHp2|p1 IHp1 p2 IHp2|p1 IHp1|p1 IHp1|p1 IHp1]; intros i a b H; cbn [ldec] in H.
  - cbn [bment negb] in H. injection H as <- <-. cbn. split; [reflexivity | split; [reflexivity | intros; lia]].
  - cbn [bment] in H. destruct (Nat.eqb i j) eqn:E; cbn [negb] in H; injection H as <- <-.
    + apply Nat.eqb_eq in E. subst j. cbn. split; [reflexivity | split; [reflexivity | intros; lia]].
    + cbn. rewrite E. split; [reflexivity | split; [reflexivity | intros; lia]].
  - cbn [bment] in *. destruct (bment i p1 || bment i p2) eqn:E; cbn [negb] in H.
    + destruct (ldec i p1) as [[a1 b1]|] eqn:E1; [| discriminate].
      destruct (ldec i p2) as [[a2 b2]|] eqn:E2; [| discriminate]. injection H as <- <-.
      destruct (IHp1 _ _ _ E1) as [N1 [M1 B1]]. destruct (IHp2 _ _ _ E2) as [N2 [M2 B2]].
      cbn [bment beval]. rewrite N1, N2, M1, M2. split; [reflexivity | split; [reflexivity |]].
      intros s. specialize (B1 s). specialize (B2 s). nia.
    + injection H as <- <-. cbn [bment]. rewrite E. split; [reflexivity | split; [reflexivity | intros; cbn; lia]].
  - cbn [bment] in *. destruct (bment i p1 || bment i p2) eqn:E; cbn [negb] in H.
    + destruct (bment i p1) eqn:E1.
      * destruct (bment i p2) eqn:E2; [discriminate |].
        destruct (ldec i p1) as [[a1 b1]|] eqn:L1; [| discriminate]. injection H as <- <-.
        destruct (IHp1 _ _ _ L1) as [N1 [M1 B1]]. cbn [bment beval]. rewrite N1, M1, E2.
        split; [reflexivity | split; [reflexivity |]]. intros s. specialize (B1 s).
        assert (beval s p1 * beval s p2 <= (beval s a1 + beval s b1 * s i) * beval s p2) by (apply Nat.mul_le_mono_r; exact B1). nia.
      * destruct (ldec i p2) as [[a2 b2]|] eqn:L2; [| discriminate]. injection H as <- <-.
        destruct (IHp2 _ _ _ L2) as [N2 [M2 B2]]. cbn [bment beval]. rewrite N2, M2, E1.
        split; [reflexivity | split; [reflexivity |]]. intros s. specialize (B2 s).
        assert (beval s p1 * beval s p2 <= beval s p1 * (beval s a2 + beval s b2 * s i)) by (apply Nat.mul_le_mono_l; exact B2). nia.
    + injection H as <- <-. cbn [bment]. rewrite E. split; [reflexivity | split; [reflexivity | intros; cbn; lia]].
  - cbn [bment] in *. destruct (bment i p1 || bment i p2) eqn:E; cbn [negb] in H.
    + destruct (ldec i p1) as [[a1 b1]|] eqn:E1; [| discriminate].
      destruct (ldec i p2) as [[a2 b2]|] eqn:E2; [| discriminate]. injection H as <- <-.
      destruct (IHp1 _ _ _ E1) as [N1 [M1 B1]]. destruct (IHp2 _ _ _ E2) as [N2 [M2 B2]].
      cbn [bment beval]. rewrite N1, N2, M1, M2. split; [reflexivity | split; [reflexivity |]].
      intros s. specialize (B1 s). specialize (B2 s).
      assert (beval s b1 * s i <= Nat.max (beval s b1) (beval s b2) * s i) by (apply Nat.mul_le_mono_r; lia).
      assert (beval s b2 * s i <= Nat.max (beval s b1) (beval s b2) * s i) by (apply Nat.mul_le_mono_r; lia).
      lia.
    + injection H as <- <-. cbn [bment]. rewrite E. split; [reflexivity | split; [reflexivity | intros; cbn; lia]].
  - cbn [bment] in H. destruct (bment i p1) eqn:E; cbn [negb] in H; [discriminate |]. injection H as <- <-.
    cbn [bment]. rewrite E. split; [reflexivity | split; [reflexivity | intros; cbn [beval]; lia]].
  - cbn [bment] in H. destruct (bment i p1) eqn:E; cbn [negb] in H; [discriminate |]. injection H as <- <-.
    cbn [bment]. rewrite E. split; [reflexivity | split; [reflexivity | intros; cbn [beval]; lia]].
  - cbn [bment] in H. destruct (bment i p1) eqn:E; cbn [negb] in H; [discriminate |]. injection H as <- <-.
    cbn [bment]. rewrite E. split; [reflexivity | split; [reflexivity | intros; cbn [beval]; lia]].
Qed.

Lemma ldec_fresh : forall p i n a b, ldec i p = Some (a, b) -> bfresh n p = true -> bfresh n a = true /\ bfresh n b = true.
Proof.
  induction p as [c|j|p1 IHp1 p2 IHp2|p1 IHp1 p2 IHp2|p1 IHp1 p2 IHp2|p1 IHp1|p1 IHp1|p1 IHp1]; intros i n a b H F; cbn [ldec] in H.
  - cbn [bment negb] in H. injection H as <- <-. auto.
  - cbn [bment] in H. destruct (Nat.eqb i j); cbn [negb] in H; injection H as <- <-; auto.
  - cbn [bment bfresh] in *. apply andb_true_iff in F as [F1 F2].
    destruct (bment i p1 || bment i p2); cbn [negb] in H.
    + destruct (ldec i p1) as [[a1 b1]|] eqn:E1; [| discriminate].
      destruct (ldec i p2) as [[a2 b2]|] eqn:E2; [| discriminate]. injection H as <- <-.
      destruct (IHp1 _ _ _ _ E1 F1), (IHp2 _ _ _ _ E2 F2). cbn [bfresh]. rewrite !andb_true_iff. auto.
    + injection H as <- <-. cbn [bfresh]. rewrite F1, F2. auto.
  - cbn [bment bfresh] in *. apply andb_true_iff in F as [F1 F2].
    destruct (bment i p1 || bment i p2); cbn [negb] in H.
    + destruct (bment i p1).
      * destruct (bment i p2); [discriminate |].
        destruct (ldec i p1) as [[a1 b1]|] eqn:L1; [| discriminate]. injection H as <- <-.
        destruct (IHp1 _ _ _ _ L1 F1). cbn [bfresh]. rewrite !andb_true_iff. auto.
      * destruct (ldec i p2) as [[a2 b2]|] eqn:L2; [| discriminate]. injection H as <- <-.
        destruct (IHp2 _ _ _ _ L2 F2). cbn [bfresh]. rewrite !andb_true_iff. auto.
    + injection H as <- <-. cbn [bfresh]. rewrite F1, F2. auto.
  - cbn [bment bfresh] in *. apply andb_true_iff in F as [F1 F2].
    destruct (bment i p1 || bment i p2); cbn [negb] in H.
    + destruct (ldec i p1) as [[a1 b1]|] eqn:E1; [| discriminate].
      destruct (ldec i p2) as [[a2 b2]|] eqn:E2; [| discriminate]. injection H as <- <-.
      destruct (IHp1 _ _ _ _ E1 F1), (IHp2 _ _ _ _ E2 F2). cbn [bfresh]. rewrite !andb_true_iff. auto.
    + injection H as <- <-. cbn [bfresh]. rewrite F1, F2. auto.
  - cbn [bment bfresh] in *. destruct (bment i p1); cbn [negb] in H; [discriminate |]. injection H as <- <-. auto.
  - cbn [bment bfresh] in *. destruct (bment i p1); cbn [negb] in H; [discriminate |]. injection H as <- <-. auto.
  - cbn [bment bfresh] in *. destruct (bment i p1); cbn [negb] in H; [discriminate |]. injection H as <- <-. auto.
Qed.

Lemma bsubst_noment : forall p i q, bment i q = false -> bment i (bsubst i q p) = false.
Proof.
  induction p as [c|j|p1 IHp1 p2 IHp2|p1 IHp1 p2 IHp2|p1 IHp1 p2 IHp2|p1 IHp1|p1 IHp1|p1 IHp1]; intros i q H; cbn [bsubst bment]; auto;
    try (rewrite IHp1, IHp2 by exact H; reflexivity).
  destruct (Nat.eqb i j) eqn:E; [exact H | cbn [bment]; exact E].
Qed.

(** Linear in [i] where it can be; otherwise with [i] at most [q]. *)
Definition ldsplit (i : nat) (q p : bexp) : bexp * bexp :=
  match ldec i p with Some ab => ab | None => (bsubst i q p, BC 0) end.

Lemma ldsplit_spec : forall i q p s, bment i q = false -> s i <= beval s q ->
  bment i (fst (ldsplit i q p)) = false /\ bment i (snd (ldsplit i q p)) = false /\
  beval s p <= beval s (fst (ldsplit i q p)) + beval s (snd (ldsplit i q p)) * s i.
Proof.
  intros i q p s Hq Hs. unfold ldsplit. destruct (ldec i p) as [[a b]|] eqn:E.
  { destruct (ldec_spec _ _ _ _ E) as [Na [Nb B]]. cbn [fst snd]. auto. }
  cbn [fst snd]. split; [apply bsubst_noment, Hq |]. split; [reflexivity |].
  rewrite beval_subst. cbn [beval]. assert (beval s p <= beval (upd s i (beval s q)) p); [| lia].
  apply beval_mono. intros j. unfold upd. destruct (Nat.eqb j i) eqn:Ej; [apply Nat.eqb_eq in Ej; subst; exact Hs | lia].
Qed.

Lemma ldsplit_fresh : forall i q p, bfresh (S i) p = true -> bfresh i q = true ->
  bfresh i (fst (ldsplit i q p)) = true /\ bfresh i (snd (ldsplit i q p)) = true.
Proof.
  intros i q p Hp Hq. unfold ldsplit. destruct (ldec i p) as [[a b]|] eqn:E.
  - destruct (ldec_fresh _ _ _ _ _ E Hp) as [Fa Fb]. destruct (ldec_spec _ _ _ _ E) as [Na [Nb _]].
    cbn [fst snd]. split; apply bfresh_drop; assumption.
  - cbn [fst snd]. split; [apply bfresh_subst; assumption | reflexivity].
Qed.

(** ** Superadditive growth

    [gok i g]: [g] is built from variable [i] by sums and products (and
    products with what does not mention [i]), so it is superadditive in
    [i]: [g(a) + g(b) <= g(a + b)]. [sdec i p]: [p] is at most a part that
    does not mention [i] plus such a part. A fold's steps whose cost grows
    so in the element's size add up to at most the part at the list's size,
    since the elements' sizes add up to at most the list's. *)
Fixpoint gok (i : nat) (g : bexp) : bool :=
  match g with
  | BC c => Nat.eqb c 0
  | BV j => Nat.eqb j i
  | BAdd a b => gok i a && gok i b
  | BMul a b => (gok i a && (gok i b || negb (bment i b))) || (negb (bment i a) && gok i b)
  | _ => false
  end.

Lemma gok_add : forall i a b, gok i a = true -> gok i b = true -> gok i (BAdd a b) = true.
Proof. intros i a b Ha Hb. cbn [gok]. rewrite Ha, Hb. reflexivity. Qed.

Lemma gok_mul : forall i a b, gok i a = true -> gok i b = true -> gok i (BMul a b) = true.
Proof. intros i a b Ha Hb. cbn [gok]. rewrite Ha, Hb. reflexivity. Qed.

Lemma gok_mul_l : forall i a b, bment i a = false -> gok i b = true -> gok i (BMul a b) = true.
Proof. intros i a b Ha Hb. cbn [gok]. rewrite Ha, Hb. cbn [negb andb]. apply orb_true_r. Qed.

Lemma gok_mul_r : forall i a b, gok i a = true -> bment i b = false -> gok i (BMul a b) = true.
Proof. intros i a b Ha Hb. cbn [gok]. rewrite Ha, Hb. cbn [negb andb]. rewrite orb_true_r. reflexivity. Qed.

Lemma gok_sadd : forall g i s a b, gok i g = true ->
  beval (upd s i a) g + beval (upd s i b) g <= beval (upd s i (a + b)) g.
Proof.
  induction g as [c|j|g1 IH1 g2 IH2|g1 IH1 g2 IH2|g1 IH1 g2 IH2|g1 IH1|g1 IH1|g1 IH1]; intros i s a b H; cbn [gok] in H; try discriminate.
  - apply Nat.eqb_eq in H. subst. cbn. lia.
  - apply Nat.eqb_eq in H. subst. cbn [beval]. unfold upd. rewrite Nat.eqb_refl. lia.
  - apply andb_true_iff in H as [H1 H2]. cbn [beval]. pose proof (IH1 i s a b H1). pose proof (IH2 i s a b H2). lia.
  - cbn [beval]. apply orb_true_iff in H as [H | H]; apply andb_true_iff in H as [H1 H2].
    + pose proof (IH1 i s a b H1) as A. apply orb_true_iff in H2 as [H2 | H2].
      * pose proof (IH2 i s a b H2) as B.
        assert ((beval (upd s i a) g1 + beval (upd s i b) g1) * (beval (upd s i a) g2 + beval (upd s i b) g2) <=
                beval (upd s i (a + b)) g1 * beval (upd s i (a + b)) g2) by (apply Nat.mul_le_mono; assumption).
        nia.
      * apply negb_true_iff in H2.
        rewrite (beval_upd_noment g2 i a s H2), (beval_upd_noment g2 i b s H2), (beval_upd_noment g2 i (a + b) s H2).
        assert ((beval (upd s i a) g1 + beval (upd s i b) g1) * beval s g2 <= beval (upd s i (a + b)) g1 * beval s g2)
          by (apply Nat.mul_le_mono_r; exact A). nia.
    + apply negb_true_iff in H1.
      rewrite (beval_upd_noment g1 i a s H1), (beval_upd_noment g1 i b s H1), (beval_upd_noment g1 i (a + b) s H1).
      pose proof (IH2 i s a b H2) as B.
      assert (beval s g1 * (beval (upd s i a) g2 + beval (upd s i b) g2) <= beval s g1 * beval (upd s i (a + b)) g2)
        by (apply Nat.mul_le_mono_l; exact B). nia.
Qed.

Fixpoint sdec (i : nat) (p : bexp) : bexp * bexp :=
  if negb (bment i p) then (p, BC 0) else
  match p with
  | BC _ => (p, BC 0)
  | BV _ => (BC 0, p)
  | BAdd a b => let (a1, g1) := sdec i a in let (a2, g2) := sdec i b in (BAdd a1 a2, BAdd g1 g2)
  | BMul a b => let (a1, g1) := sdec i a in let (a2, g2) := sdec i b in
                (BMul a1 a2, BAdd (BAdd (BMul a1 g2) (BMul g1 a2)) (BMul g1 g2))
  | BMax a b => let (a1, g1) := sdec i a in let (a2, g2) := sdec i b in (BMax a1 a2, BAdd g1 g2)
  | BW a => let (a1, g1) := sdec i a in (BAdd (BC 1) a1, g1)
  | BDiv16 a => let (a1, g1) := sdec i a in (a1, g1)
  | BShowC a => let (a1, g1) := sdec i a in
                (BAdd (BC k_show1) (BMul (BC k_show) (BMul a1 a1)),
                 BMul (BC k_show) (BAdd (BAdd (BMul a1 g1) (BMul g1 a1)) (BMul g1 g1)))
  end.

Lemma sdec_spec : forall p i, bment i (fst (sdec i p)) = false /\ gok i (snd (sdec i p)) = true /\
  forall s, beval s p <= beval s (fst (sdec i p)) + beval s (snd (sdec i p)).
Proof.
  induction p as [c|j|p1 IH1 p2 IH2|p1 IH1 p2 IH2|p1 IH1 p2 IH2|p1 IH1|p1 IH1|p1 IH1]; intros i; cbn [sdec].
  - cbn [bment negb fst snd gok]. split; [reflexivity | split; [reflexivity | intros s; cbn [beval]; lia]].
  - cbn [bment]. destruct (Nat.eqb i j) eqn:E; cbn [negb fst snd].
    + apply Nat.eqb_eq in E. subst j. cbn [bment gok]. rewrite Nat.eqb_refl.
      split; [reflexivity | split; [reflexivity | intros s; cbn [beval]; lia]].
    + cbn [bment gok]. rewrite E. split; [reflexivity | split; [reflexivity | intros s; cbn [beval]; lia]].
  - destruct (negb (bment i (BAdd p1 p2))) eqn:Em.
    + apply negb_true_iff in Em. cbn [fst snd gok]. split; [exact Em | split; [reflexivity | intros s; cbn [beval]; lia]].
    + specialize (IH1 i). specialize (IH2 i).
      destruct (sdec i p1) as [a1 g1], (sdec i p2) as [a2 g2]. cbn [fst snd] in *.
      destruct IH1 as [N1 [G1 B1]], IH2 as [N2 [G2 B2]].
      split; [cbn [bment]; rewrite N1, N2; reflexivity |]. split; [apply gok_add; assumption |].
      intros s. specialize (B1 s). specialize (B2 s). cbn [beval]. lia.
  - destruct (negb (bment i (BMul p1 p2))) eqn:Em.
    + apply negb_true_iff in Em. cbn [fst snd gok]. split; [exact Em | split; [reflexivity | intros s; cbn [beval]; lia]].
    + specialize (IH1 i). specialize (IH2 i).
      destruct (sdec i p1) as [a1 g1], (sdec i p2) as [a2 g2]. cbn [fst snd] in *.
      destruct IH1 as [N1 [G1 B1]], IH2 as [N2 [G2 B2]].
      split; [cbn [bment]; rewrite N1, N2; reflexivity |].
      split; [apply gok_add; [apply gok_add; [apply gok_mul_l | apply gok_mul_r] | apply gok_mul]; assumption |].
      intros s. specialize (B1 s). specialize (B2 s). cbn [beval].
      assert (beval s p1 * beval s p2 <= (beval s a1 + beval s g1) * (beval s a2 + beval s g2)) by (apply Nat.mul_le_mono; assumption).
      nia.
  - destruct (negb (bment i (BMax p1 p2))) eqn:Em.
    + apply negb_true_iff in Em. cbn [fst snd gok]. split; [exact Em | split; [reflexivity | intros s; cbn [beval]; lia]].
    + specialize (IH1 i). specialize (IH2 i).
      destruct (sdec i p1) as [a1 g1], (sdec i p2) as [a2 g2]. cbn [fst snd] in *.
      destruct IH1 as [N1 [G1 B1]], IH2 as [N2 [G2 B2]].
      split; [cbn [bment]; rewrite N1, N2; reflexivity |]. split; [apply gok_add; assumption |].
      intros s. specialize (B1 s). specialize (B2 s). cbn [beval]. lia.
  - destruct (negb (bment i (BW p1))) eqn:Em.
    + apply negb_true_iff in Em. cbn [fst snd gok]. split; [exact Em | split; [reflexivity | intros s; cbn [beval]; lia]].
    + specialize (IH1 i). destruct (sdec i p1) as [a1 g1]. cbn [fst snd] in *. destruct IH1 as [N1 [G1 B1]].
      split; [cbn [bment orb]; exact N1 |]. split; [exact G1 |].
      intros s. specialize (B1 s). cbn [beval]. pose proof (wds_le (beval s p1)). lia.
  - destruct (negb (bment i (BDiv16 p1))) eqn:Em.
    + apply negb_true_iff in Em. cbn [fst snd gok]. split; [exact Em | split; [reflexivity | intros s; cbn [beval]; lia]].
    + specialize (IH1 i). destruct (sdec i p1) as [a1 g1]. cbn [fst snd] in *. destruct IH1 as [N1 [G1 B1]].
      split; [exact N1 |]. split; [exact G1 |].
      intros s. specialize (B1 s). cbn [beval].
      pose proof (Nat.div_le_upper_bound (beval s p1) 16 (beval s p1) ltac:(lia) ltac:(lia)). lia.
  - destruct (negb (bment i (BShowC p1))) eqn:Em.
    + apply negb_true_iff in Em. cbn [fst snd gok]. split; [exact Em | split; [reflexivity | intros s; cbn [beval]; lia]].
    + specialize (IH1 i). destruct (sdec i p1) as [a1 g1]. cbn [fst snd] in *. destruct IH1 as [N1 [G1 B1]].
      split; [cbn [bment orb]; rewrite N1; reflexivity |].
      split; [apply gok_mul_l; [reflexivity | apply gok_add; [apply gok_add; [apply gok_mul_l | apply gok_mul_r] | apply gok_mul]; assumption] |].
      intros s. specialize (B1 s). cbn [beval].
      assert (Hsc : show_cost (beval s p1) <= k_show1 + k_show * (beval s p1 * beval s p1))
        by (unfold show_cost; destruct (Nat.leb (beval s p1) 1); nia).
      assert (Hsq : beval s p1 * beval s p1 <= (beval s a1 + beval s g1) * (beval s a1 + beval s g1))
        by (apply Nat.mul_le_mono; assumption).
      nia.
Qed.

Lemma sdec_fresh : forall p i n, bfresh n p = true -> bfresh n (fst (sdec i p)) = true /\ bfresh n (snd (sdec i p)) = true.
Proof.
  induction p as [c|j|p1 IH1 p2 IH2|p1 IH1 p2 IH2|p1 IH1 p2 IH2|p1 IH1|p1 IH1|p1 IH1]; intros i n F; cbn [sdec].
  - cbn [bment negb fst snd]. auto.
  - cbn [bment]. destruct (Nat.eqb i j); cbn [negb fst snd]; auto.
  - cbn [bfresh] in F. apply andb_true_iff in F as [F1 F2].
    destruct (negb (bment i (BAdd p1 p2))); [cbn [fst snd bfresh]; rewrite F1, F2; auto |].
    specialize (IH1 i n F1). specialize (IH2 i n F2). destruct (sdec i p1) as [a1 g1], (sdec i p2) as [a2 g2].
    cbn [fst snd bfresh] in *. destruct IH1 as [A1 B1], IH2 as [A2 B2]. rewrite A1, A2, B1, B2. auto.
  - cbn [bfresh] in F. apply andb_true_iff in F as [F1 F2].
    destruct (negb (bment i (BMul p1 p2))); [cbn [fst snd bfresh]; rewrite F1, F2; auto |].
    specialize (IH1 i n F1). specialize (IH2 i n F2). destruct (sdec i p1) as [a1 g1], (sdec i p2) as [a2 g2].
    cbn [fst snd bfresh] in *. destruct IH1 as [A1 B1], IH2 as [A2 B2]. rewrite A1, A2, B1, B2. auto.
  - cbn [bfresh] in F. apply andb_true_iff in F as [F1 F2].
    destruct (negb (bment i (BMax p1 p2))); [cbn [fst snd bfresh]; rewrite F1, F2; auto |].
    specialize (IH1 i n F1). specialize (IH2 i n F2). destruct (sdec i p1) as [a1 g1], (sdec i p2) as [a2 g2].
    cbn [fst snd bfresh] in *. destruct IH1 as [A1 B1], IH2 as [A2 B2]. rewrite A1, A2, B1, B2. auto.
  - cbn [bfresh] in F.
    destruct (negb (bment i (BW p1))); [cbn [fst snd bfresh]; rewrite F; auto |].
    specialize (IH1 i n F). destruct (sdec i p1) as [a1 g1]. cbn [fst snd bfresh] in *. destruct IH1 as [A1 B1].
    rewrite A1, B1. auto.
  - cbn [bfresh] in F.
    destruct (negb (bment i (BDiv16 p1))); [cbn [fst snd bfresh]; rewrite F; auto |].
    specialize (IH1 i n F). destruct (sdec i p1) as [a1 g1]. cbn [fst snd bfresh] in *. destruct IH1 as [A1 B1].
    rewrite A1, B1. auto.
  - cbn [bfresh] in F.
    destruct (negb (bment i (BShowC p1))); [cbn [fst snd bfresh]; rewrite F; auto |].
    specialize (IH1 i n F). destruct (sdec i p1) as [a1 g1]. cbn [fst snd bfresh] in *. destruct IH1 as [A1 B1].
    rewrite A1, B1. auto.
Qed.

(** ** The words of an integer, as computed *)

Lemma below_iff : forall x k, (0 < x)%N -> below x k = true <-> (N.log2 x + 1 < 64 * k)%N.
Proof.
  intros x k Hx. unfold below, n64. rewrite N.eqb_eq, N.shiftr_eq_0_iff. split.
  - intros [H0 | [Hp Hl]]; lia.
  - intro H. right. split; lia.
Qed.

Lemma wup_spec : forall fuel x k hi, (0 < x)%N -> (1 <= k)%N -> wup fuel x k = Some hi ->
  below x hi = true /\ (1 <= hi)%N /\ (hi = k \/ below x (N.div hi 2) = false).
Proof.
  induction fuel as [|f IH]; intros x k hi Hx Hk H; simpl in H; [discriminate |].
  destruct (below x k) eqn:Bk.
  - inversion H; subst. auto.
  - destruct (IH x (N.mul 2 k) hi Hx ltac:(lia) H) as [B [L [E | E]]].
    + subst. split; [exact B |]. split; [lia |]. right.
      rewrite N.mul_comm, N.div_mul by lia. exact Bk.
    + split; [exact B |]. split; [lia | right; exact E].
Qed.

Lemma half : forall a, exists q r, a = (2 * q + r)%N /\ (r < 2)%N /\ N.div a 2 = q.
Proof.
  intro a. exists (N.div a 2), (N.modulo a 2).
  split; [apply N.div_mod; lia |]. split; [apply N.mod_lt; lia | reflexivity].
Qed.

Lemma wbin_spec : forall fuel x lo hi r, (0 < x)%N -> below x lo = false -> below x hi = true ->
  (lo < hi)%N -> wbin fuel x lo hi = Some r ->
  below x r = true /\ below x (r - 1) = false /\ (1 <= r)%N.
Proof.
  induction fuel as [|f IH]; intros x lo hi r Hx Bl Bh Hlt H; simpl in H; [discriminate |].
  destruct (N.eqb (N.add lo 1) hi) eqn:E.
  - apply N.eqb_eq in E. inversion H; subst. split; [exact Bh |].
    replace (lo + 1 - 1)%N with lo by lia. split; [exact Bl | lia].
  - apply N.eqb_neq in E.
    destruct (half (N.add lo hi)) as [q [rm [Hq [Hr Hd]]]]. rewrite Hd in H.
    destruct (below x q) eqn:Bq.
    + eapply IH; [exact Hx | exact Bl | exact Bq | lia | exact H].
    + eapply IH; [exact Hx | exact Bq | exact Bh | lia | exact H].
Qed.

Lemma log2_of_N : forall x, Z.log2 (Z.of_N x) = Z.of_N (N.log2 x).
Proof. intros [|p]; [reflexivity |]. destruct p; reflexivity. Qed.

Lemma log2_of_nat : forall k, N.log2 (N.of_nat k) = N.of_nat (Nat.log2 k).
Proof.
  intros k. destruct k as [|k]; [reflexivity |].
  destruct (Nat.log2_spec (S k) ltac:(lia)) as [Hlo Hhi].
  apply N.log2_unique; [lia |].
  assert (E1 : (2 ^ N.of_nat (Nat.log2 (S k)) = N.of_nat (2 ^ Nat.log2 (S k)))%N) by (rewrite Nat2N.inj_pow; reflexivity).
  assert (E2 : (2 ^ N.succ (N.of_nat (Nat.log2 (S k))) = N.of_nat (2 ^ S (Nat.log2 (S k))))%N)
    by (rewrite Nat2N.inj_pow, (Nat2N.inj_succ (Nat.log2 _)); reflexivity).
  rewrite E1, E2. lia.
Qed.

Lemma zlog2_of_nat : forall k, Z.log2 (Z.of_nat k) = Z.of_nat (Nat.log2 k).
Proof. intros k. rewrite <- nat_N_Z, log2_of_N, log2_of_nat, nat_N_Z. reflexivity. Qed.

Lemma zwords_eq : forall z, zwords z = zwords_def z.
Proof.
  intro z. unfold zwords. destruct (Z.ltb (Z.abs z) z62) eqn:E.
  - unfold zwords_def. apply Z.ltb_lt in E.
    replace z62 with (2 ^ 62)%Z in E by reflexivity.
    assert (L : (Z.log2 (Z.abs z) < 62)%Z).
    { destruct (Z.eq_dec (Z.abs z) 0) as [E0|E0].
      - rewrite E0. simpl. lia.
      - apply Z.log2_lt_pow2; [pose proof (Z.abs_nonneg z); lia | exact E]. }
    pose proof (Z.log2_nonneg (Z.abs z)).
    rewrite Nat.div_small; [reflexivity |]. lia.
  - apply Z.ltb_ge in E. replace z62 with (2 ^ 62)%Z in E by reflexivity.
    set (x := Z.to_N (Z.abs z)).
    assert (Ex : Z.abs z = Z.of_N x) by (unfold x; rewrite Z2N.id; [reflexivity | apply Z.abs_nonneg]).
    assert (Hx : (0 < x)%N) by lia.
    destruct (wup fuel64 x 1) as [hi|] eqn:W; [| reflexivity].
    destruct (wbin fuel64 x (N.div hi 2) hi) as [r|] eqn:B; [| reflexivity].
    destruct (wup_spec fuel64 x 1 hi Hx ltac:(lia) W) as [Bh [Hh1 Hlo]].
    assert (Blo : below x (N.div hi 2) = false).
    { destruct Hlo as [Hlo | Hlo]; [| exact Hlo]. subst hi.
      replace (N.div 1 2) with 0%N by reflexivity.
      destruct (below x 0) eqn:B0; [| reflexivity]. apply below_iff in B0; [lia | exact Hx]. }
    assert (Hlt : (N.div hi 2 < hi)%N).
    { destruct (half hi) as [q [rm [Hq [Hr Hd]]]]. rewrite Hd. lia. }
    destruct (wbin_spec _ _ _ _ _ Hx Blo Bh Hlt B) as [Br [Br1 Hr1]].
    apply below_iff in Br; [| exact Hx].
    assert (Nr : ~ (N.log2 x + 1 < 64 * (r - 1))%N).
    { intro C. apply below_iff in C; [congruence | exact Hx]. }
    unfold zwords_def. rewrite Ex, log2_of_N.
    replace (Z.to_nat (Z.of_N (N.log2 x) + 1)) with (N.to_nat (N.log2 x) + 1) by lia.
    set (a := N.to_nat (N.log2 x) + 1).
    assert (A1 : a < 64 * N.to_nat r) by (unfold a; lia).
    assert (A2 : 64 * (N.to_nat r - 1) <= a) by (unfold a; lia).
    rewrite <- (Nat.div_unique a 64 (N.to_nat r - 1) (a - 64 * (N.to_nat r - 1))); lia.
Qed.

(** ** Sizes of integers *)

Lemma div64_add : forall a b, (a + b) / 64 <= a / 64 + b / 64 + 1.
Proof.
  intros a b.
  pose proof (Nat.div_mod a 64 ltac:(lia)) as Ha.
  pose proof (Nat.div_mod b 64 ltac:(lia)) as Hb.
  pose proof (Nat.mod_upper_bound a 64 ltac:(lia)).
  pose proof (Nat.mod_upper_bound b 64 ltac:(lia)).
  assert ((a + b) / 64 < a / 64 + b / 64 + 2); [| lia].
  apply Nat.div_lt_upper_bound; lia.
Qed.

Lemma div64_le : forall a, a / 64 <= a.
Proof. intro a. apply Nat.div_le_upper_bound; lia. Qed.

Lemma zwords_le_sum : forall z a b,
  (Z.log2 (Z.abs z) <= Z.log2 (Z.abs a) + Z.log2 (Z.abs b) + 1)%Z ->
  zwords z <= zwords a + zwords b.
Proof.
  intros z a b H. rewrite !zwords_eq. unfold zwords_def.
  pose proof (Z.log2_nonneg (Z.abs z)). pose proof (Z.log2_nonneg (Z.abs a)).
  pose proof (Z.log2_nonneg (Z.abs b)).
  assert (H3 : Z.to_nat (Z.log2 (Z.abs z) + 1) <=
          Z.to_nat (Z.log2 (Z.abs a) + 1) + Z.to_nat (Z.log2 (Z.abs b) + 1)).
  { rewrite <- Z2Nat.inj_add by lia. apply Z2Nat.inj_le; lia. }
  pose proof (Nat.div_le_mono _ _ 64 ltac:(lia) H3).
  pose proof (div64_add (Z.to_nat (Z.log2 (Z.abs a) + 1)) (Z.to_nat (Z.log2 (Z.abs b) + 1))).
  lia.
Qed.

Lemma zwords_mono : forall a b, (Z.abs a <= Z.abs b)%Z -> zwords a <= zwords b.
Proof.
  intros a b H. rewrite !zwords_eq. unfold zwords_def. apply le_n_S. apply Nat.div_le_mono; [lia |].
  pose proof (Z.log2_le_mono _ _ H). pose proof (Z.log2_nonneg (Z.abs a)).
  apply Z2Nat.inj_le; lia.
Qed.

Lemma zwords_opp : forall z, zwords (- z) = zwords z.
Proof. intro z. rewrite !zwords_eq. unfold zwords_def. rewrite Z.abs_opp. reflexivity. Qed.

Lemma zwords_tri : forall z a b, (Z.abs z <= Z.abs a + Z.abs b)%Z -> zwords z <= zwords a + zwords b.
Proof.
  intros z a b H. apply zwords_le_sum.
  pose proof (Z.log2_nonneg (Z.abs a)). pose proof (Z.log2_nonneg (Z.abs b)).
  pose proof (Z.abs_nonneg a). pose proof (Z.abs_nonneg b).
  destruct (Z.eq_dec (Z.max (Z.abs a) (Z.abs b)) 0) as [E|E].
  - assert (Ez : Z.abs z = 0%Z) by lia. rewrite Ez. simpl. lia.
  - assert (Hm : (Z.abs z <= 2 * Z.max (Z.abs a) (Z.abs b))%Z) by lia.
    pose proof (Z.log2_le_mono _ _ Hm) as Hl.
    rewrite Z.log2_double in Hl by lia.
    destruct (Z.max_spec (Z.abs a) (Z.abs b)) as [[_ M] | [_ M]]; rewrite M in Hl; lia.
Qed.

(** An integer of magnitude at most [k] has at most [wds k] words. *)
Lemma zwords_wds : forall z k, (Z.abs z <= Z.of_nat k)%Z -> zwords z <= wds k.
Proof.
  intros z k H. rewrite zwords_eq. unfold zwords_def, wds. apply le_n_S, Nat.div_le_mono; [lia |].
  destruct (Z.eq_dec (Z.abs z) 0) as [E | E].
  - rewrite E. cbn. lia.
  - assert (L : (Z.log2 (Z.abs z) <= Z.log2 (Z.of_nat k))%Z) by (apply Z.log2_le_mono; exact H).
    rewrite zlog2_of_nat in L. pose proof (Z.log2_nonneg (Z.abs z)). lia.
Qed.

Lemma zwords_mul : forall a b, zwords (a * b) <= zwords a + zwords b.
Proof.
  intros a b. apply zwords_le_sum. rewrite Z.abs_mul.
  apply Z.log2_mul_above; apply Z.abs_nonneg.
Qed.

Ltac zabs :=
  repeat match goal with
  | |- context [Z.abs ?x] => destruct (Z.abs_spec x) as [[? ->] | [? ->]]
  end.

Lemma div_abs : forall p q, (Z.abs (p / q) <= Z.abs p + Z.abs q)%Z.
Proof.
  intros p q. destruct (Z.eq_dec q 0) as [->|Hq].
  - rewrite Zdiv_0_r. simpl. pose proof (Z.abs_nonneg p). lia.
  - pose proof (Z.div_mod p q Hq) as D.
    assert (Bm : (0 <= p mod q < q \/ q < p mod q <= 0)%Z).
    { destruct (Z.lt_ge_cases 0 q).
      - left. apply Z.mod_pos_bound. lia.
      - right. apply Z.mod_neg_bound. lia. }
    set (d := (p / q)%Z) in *. set (m := (p mod q)%Z) in *.
    clearbody d m. zabs; nia.
Qed.

Lemma mod_abs : forall p q, (Z.abs (p mod q) <= Z.abs p + Z.abs q)%Z.
Proof.
  intros p q. destruct (Z.eq_dec q 0) as [->|Hq].
  - rewrite Zmod_0_r. simpl. lia.
  - assert (Bm : (0 <= p mod q < q \/ q < p mod q <= 0)%Z).
    { destruct (Z.lt_ge_cases 0 q).
      - left. apply Z.mod_pos_bound. lia.
      - right. apply Z.mod_neg_bound. lia. }
    set (m := (p mod q)%Z) in *. clearbody m. zabs; lia.
Qed.

Lemma div_abs_left : forall p q, (Z.abs (p / q) <= Z.abs p)%Z.
Proof.
  intros p q. destruct (Z.eq_dec q 0) as [->|Hq].
  - rewrite Zdiv_0_r. cbn. apply Z.abs_nonneg.
  - pose proof (Z.div_mod p q Hq) as D.
    assert (Bm : (0 <= p mod q < q \/ q < p mod q <= 0)%Z).
    { destruct (Z.lt_ge_cases 0 q).
      - left. apply Z.mod_pos_bound. lia.
      - right. apply Z.mod_neg_bound. lia. }
    set (d := (p / q)%Z) in *. set (m := (p mod q)%Z) in *.
    clearbody d m. zabs; nia.
Qed.

Lemma mod_abs_max : forall p q, (Z.abs (p mod q) <= Z.max (Z.abs p) (Z.abs q))%Z.
Proof.
  intros p q. destruct (Z.eq_dec q 0) as [->|Hq].
  - rewrite Zmod_0_r. lia.
  - assert (Bm : (0 <= p mod q < q \/ q < p mod q <= 0)%Z).
    { destruct (Z.lt_ge_cases 0 q).
      - left. apply Z.mod_pos_bound. lia.
      - right. apply Z.mod_neg_bound. lia. }
    set (m := (p mod q)%Z) in *. clearbody m. zabs; lia.
Qed.

Lemma zwords_of_nat : forall n, zwords (Z.of_nat n) <= S n.
Proof.
  intro n. rewrite zwords_eq. unfold zwords_def. apply le_n_S.
  destruct n as [|n].
  - simpl. lia.
  - rewrite Z.abs_eq by lia.
    pose proof (Z.log2_lt_lin (Z.of_nat (S n)) ltac:(lia)).
    pose proof (Z.log2_nonneg (Z.of_nat (S n))).
    assert (Z.to_nat (Z.log2 (Z.of_nat (S n)) + 1) <= S n).
    { replace (S n) with (Z.to_nat (Z.of_nat (S n))) at 2 by apply Nat2Z.id.
      apply Z2Nat.inj_le; lia. }
    pose proof (div64_le (Z.to_nat (Z.log2 (Z.of_nat (S n)) + 1))). lia.
Qed.

(** An integer below [10^n] has at most [1 + n / 16] 64-bit words. *)
Lemma zwords_pow10 : forall z n, (Z.abs z < 10 ^ Z.of_nat n)%Z -> zwords z <= S (n / 16).
Proof.
  intros z n H. rewrite zwords_eq. unfold zwords_def. apply le_n_S.
  destruct (Z.eq_dec (Z.abs z) 0) as [E|E].
  - rewrite E. simpl. lia.
  - assert (P : (10 ^ Z.of_nat n <= 2 ^ (4 * Z.of_nat n))%Z).
    { rewrite Z.pow_mul_r by lia. apply Z.pow_le_mono_l. lia. }
    assert (L : (Z.log2 (Z.abs z) < 4 * Z.of_nat n)%Z).
    { apply Z.log2_lt_pow2; [pose proof (Z.abs_nonneg z); lia | lia]. }
    pose proof (Z.log2_nonneg (Z.abs z)).
    assert (Hb : Z.to_nat (Z.log2 (Z.abs z) + 1) <= 4 * n).
    { replace (4 * n) with (Z.to_nat (4 * Z.of_nat n)) by lia.
      apply Z2Nat.inj_le; lia. }
    assert (H64 : Z.to_nat (Z.log2 (Z.abs z) + 1) / 64 <= (4 * n) / 64)
      by (apply Nat.div_le_mono; [lia | exact Hb]).
    assert (H16 : (4 * n) / 64 = n / 16).
    { replace 64 with (4 * 16) by lia. rewrite Nat.mul_comm, (Nat.mul_comm 4 16), Nat.div_mul_cancel_r by lia. reflexivity. }
    lia.
Qed.

(** ** Sizes of strings *)

Lemma slength_app : forall s t, String.length (s ++ t) = String.length s + String.length t.
Proof. induction s; intros t; simpl; auto. Qed.

Lemma length_list_ascii : forall s, List.length (list_ascii_of_string s) = String.length s.
Proof. induction s; simpl; auto. Qed.

Lemma length_string_of_list : forall l, String.length (string_of_list_ascii l) = List.length l.
Proof. induction l; simpl; auto. Qed.

Lemma str_rewrite_len : forall f k s,
  1 <= k -> (forall c t, f c = Some t -> String.length t <= k) ->
  String.length (str_rewrite f s) <= k * String.length s.
Proof.
  intros f k s Hk Hf. unfold str_rewrite. rewrite length_string_of_list.
  induction s as [|c s IH]; simpl; [lia |].
  rewrite List.length_app. destruct (f c) as [t|] eqn:E.
  - rewrite length_list_ascii. specialize (Hf _ _ E). lia.
  - simpl. lia.
Qed.

Lemma escape_len : forall s, String.length (escape s) <= 6 * String.length s.
Proof.
  intro s. apply str_rewrite_len; [lia |].
  intros c t H. unfold esc_char in H.
  repeat match type of H with
         | (if ?b then _ else _) = _ => destruct b
         end; inversion H; subst; simpl; lia.
Qed.

Lemma lower_len : forall s, String.length (lower s) <= String.length s.
Proof.
  intro s. rewrite <- (Nat.mul_1_l (String.length s)). apply str_rewrite_len; [lia |].
  intros [b0 b1 b2 b3 b4 b5 b6 b7] t H. unfold low_char in H.
  destruct (letter_bits b0 b1 b2 b3 b4 b6 b7 && negb b5); inversion H; subst; simpl; lia.
Qed.

Lemma upper_len : forall s, String.length (upper s) <= String.length s.
Proof.
  intro s. rewrite <- (Nat.mul_1_l (String.length s)). apply str_rewrite_len; [lia |].
  intros [b0 b1 b2 b3 b4 b5 b6 b7] t H. unfold up_char in H.
  destruct (letter_bits b0 b1 b2 b3 b4 b6 b7 && b5); inversion H; subst; simpl; lia.
Qed.

Lemma chars_val_size : forall l, vsize (chars_val l) = 3 * List.length l + 1.
Proof. induction l; simpl; [reflexivity | rewrite IHl; lia]. Qed.

Lemma concat_len : forall l,
  String.length (String.concat "" l) = list_sum (map String.length l).
Proof.
  induction l as [|x l IH]; [reflexivity |].
  destruct l as [|y l']; simpl.
  - lia.
  - rewrite slength_app. simpl in IH. rewrite IH. reflexivity.
Qed.

Lemma strs_of_size : forall v l, strs_of v = Some l -> S (list_sum (map String.length l)) <= vsize v.
Proof.
  induction v; simpl; intros l H; try discriminate.
  - inversion H; subst. simpl. lia.
  - destruct v1; try discriminate.
    destruct (strs_of v2) as [l'|] eqn:E; [| discriminate].
    inversion H; subst. specialize (IHv2 _ eq_refl). simpl. lia.
Qed.

(** Decimal printing: at most one digit per bit, and a sign. *)
Lemma dbl_add_len : forall ds c, List.length (dbl_add ds c) <= S (List.length ds).
Proof.
  induction ds as [|d ds IH]; intros c; simpl.
  - destruct (Nat.eqb c 0); simpl; lia.
  - pose proof (IH 0). pose proof (IH 1).
    match goal with |- context [if ?b then _ else _] => destruct b end; simpl; lia.
Qed.

Lemma pos_digits_len : forall p, List.length (pos_digits p) <= Pos.size_nat p.
Proof.
  induction p; simpl.
  - pose proof (dbl_add_len (pos_digits p) 1). lia.
  - pose proof (dbl_add_len (pos_digits p) 0). lia.
  - lia.
Qed.

Lemma size_nat_log2 : forall p, Z.of_nat (Pos.size_nat p) = (Z.log2 (Zpos p) + 1)%Z.
Proof.
  induction p.
  - rewrite Pos2Z.inj_xI, Z.log2_succ_double by lia. simpl Pos.size_nat. lia.
  - rewrite Pos2Z.inj_xO, Z.log2_double by lia. simpl Pos.size_nat. lia.
  - reflexivity.
Qed.

Lemma digits_str_len : forall ds, String.length (digits_str ds) = List.length ds.
Proof.
  intro ds. unfold digits_str.
  assert (G : forall acc, String.length (fold_left (fun acc d => String (digit_char d) acc) ds acc)
                          = List.length ds + String.length acc).
  { induction ds as [|d ds IH]; intros acc; simpl; [reflexivity |]. rewrite IH. simpl. lia. }
  rewrite G. simpl. lia.
Qed.

Lemma lval_pow10 : forall l, canon_d l -> (10 ^ Z.of_nat (Nat.pred (List.length l)) <= lval l)%Z.
Proof.
  intros l H. induction H as [d Hd | d r Hd Hr IH]; cbn [List.length Nat.pred lval].
  - cbn. lia.
  - destruct r as [|d' r']; [inversion Hr |].
    cbn [List.length Nat.pred] in IH |- *.
    rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. lia.
Qed.

Lemma show_len : forall z, String.length (show_int z) <= 1 + 20 * zwords z.
Proof.
  intro z. rewrite show_int_eq, zwords_eq. unfold show_int_ref, zwords_def.
  assert (D : forall p, List.length (pos_digits p) <= 20 * S (Z.to_nat (Z.log2 (Zpos p) + 1) / 64)).
  { intro p.
    destruct (pos_digits_ok p) as [Cp Lp].
    pose proof (lval_pow10 _ Cp) as H10. rewrite length_map, Lp in H10.
    set (w := S (Z.to_nat (Z.log2 (Zpos p) + 1) / 64)).
    pose proof (Z.log2_nonneg (Zpos p)) as Hln.
    pose proof (Nat.div_mod (Z.to_nat (Z.log2 (Zpos p) + 1)) 64 ltac:(lia)) as Hdm.
    pose proof (Nat.mod_upper_bound (Z.to_nat (Z.log2 (Zpos p) + 1)) 64 ltac:(lia)) as Hmu.
    assert (Hbits : (Z.log2 (Zpos p) + 1 <= 64 * Z.of_nat w)%Z).
    { unfold w. assert (Z.to_nat (Z.log2 (Zpos p) + 1) < 64 * S (Z.to_nat (Z.log2 (Zpos p) + 1) / 64)) by lia.
      lia. }
    assert (Hp2 : (Zpos p < 2 ^ (64 * Z.of_nat w))%Z).
    { eapply Z.lt_le_trans; [apply (proj2 (Z.log2_spec (Zpos p) ltac:(lia))) |].
      apply Z.pow_le_mono_r; lia. }
    assert (H210 : (2 ^ (64 * Z.of_nat w) <= 10 ^ (20 * Z.of_nat w))%Z).
    { rewrite !Z.pow_mul_r by lia. apply Z.pow_le_mono_l.
      assert (2 ^ 64 <= 10 ^ 20)%Z by (apply Z.leb_le; vm_compute; reflexivity). lia. }
    assert (Hlt : (10 ^ Z.of_nat (Nat.pred (List.length (pos_digits p))) < 10 ^ Z.of_nat (20 * w))%Z).
    { replace (Z.of_nat (20 * w)) with (20 * Z.of_nat w)%Z by lia. lia. }
    apply Z.pow_lt_mono_r_iff in Hlt; [| lia | lia].
    lia. }
  destruct z as [|p|p]; simpl String.length.
  - lia.
  - rewrite digits_str_len. specialize (D p). simpl Z.abs in *. lia.
  - rewrite digits_str_len. specialize (D p). simpl Z.abs in *. lia.
Qed.

(** Decimal parsing: [n] digits make a number below [10^n]. *)
Lemma parse_digits_bound : forall l acc, (0 <= acc)%Z ->
  (0 <= parse_digits l acc < (acc + 1) * 10 ^ Z.of_nat (List.length l))%Z.
Proof.
  induction l as [|c l IH]; intros acc Hacc.
  - simpl. lia.
  - change (List.length (c :: l)) with (S (List.length l)).
    rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia.
    pose proof (Z.pow_pos_nonneg 10 (Z.of_nat (List.length l)) ltac:(lia) ltac:(lia)).
    cbn [parse_digits].
    destruct (Nat.leb 48 (nat_of_ascii c) && Nat.leb (nat_of_ascii c) 57)%bool eqn:E.
    + apply andb_true_iff in E as [E1 E2]. apply Nat.leb_le in E1, E2.
      unfold z_ten.
      set (d := Z.of_nat (nat_of_ascii c - 48)).
      assert (Hd : (0 <= d <= 9)%Z) by (unfold d; lia).
      destruct (IH (acc * 10 + d)%Z ltac:(lia)) as [H1 H2].
      split; [lia | nia].
    + split; [lia | nia].
Qed.

Lemma parse_int_bound : forall s, (Z.abs (parse_int s) < 10 ^ Z.of_nat (String.length s))%Z.
Proof.
  intro s. rewrite parse_int_eq. unfold parse_int_ref. rewrite <- length_list_ascii.
  destruct (list_ascii_of_string s) as [|c l].
  - simpl. lia.
  - destruct (Ascii.eqb c "-"%char).
    + destruct (parse_digits_bound l 0 ltac:(lia)) as [H1 H2].
      simpl List.length. rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia.
      rewrite Z.abs_opp, Z.abs_eq by lia. lia.
    + destruct (parse_digits_bound (c :: l) 0 ltac:(lia)) as [H1 H2].
      rewrite Z.abs_eq by lia. lia.
Qed.

(** ** Bounded costs *)

(** [costs_le f o C]: [f] answers [o] at some cost no more than [C]. *)
Definition costs_le {A} (f : nat -> res A) (o : option A) (C : nat) : Prop :=
  exists c, costs f o c /\ c <= C.

Lemma le_weaken : forall A (f : nat -> res A) o C C', costs_le f o C -> C <= C' -> costs_le f o C'.
Proof. intros A f o C C' [c [H1 H2]] H. exists c. split; [exact H1 | lia]. Qed.

Lemma ok_le : forall A (a : A), costs_le (fun b => ROk a b) (Some a) 0.
Proof. intros. exists 0. split; [apply ok_costs | lia]. Qed.

Lemma stuck_le : forall A, costs_le (fun b => @RStuck A b) None 0.
Proof. intros. exists 0. split; [apply stuck_costs | lia]. Qed.

Lemma spend_le : forall A c (k : nat -> res A) o C,
  costs_le k o C -> costs_le (fun b => spend c b k) o (c + C).
Proof. intros A c k o C [c' [H1 H2]]. exists (c + c'). split; [apply spend_costs; exact H1 | lia]. Qed.

Lemma rbind_some_le : forall A B (f : nat -> res A) (k : A -> nat -> res B) a C1 r C2,
  costs_le f (Some a) C1 -> costs_le (k a) r C2 -> costs_le (fun b => rbind (f b) k) r (C1 + C2).
Proof.
  intros A B f k a C1 r C2 [c1 [H1 L1]] [c2 [H2 L2]].
  exists (c1 + c2). split; [eapply rbind_some_costs; eauto | lia].
Qed.

Lemma rbind_none_le : forall A B (f : nat -> res A) (k : A -> nat -> res B) C1,
  costs_le f None C1 -> costs_le (fun b => rbind (f b) k) None C1.
Proof.
  intros A B f k C1 [c1 [H1 L1]]. exists c1. split; [apply rbind_none_costs; exact H1 | exact L1].
Qed.

Ltac bstep := first [ eapply spend_le | apply ok_le | apply stuck_le ].

(** ** Operators *)

Lemma veq_b_le : forall x y, costs_le (veq_b x y) (Some (value_eqb x y)) (vsize x).
Proof.
  induction x as [| p | p | s | a1 IH1 a2 IH2 | a IH | a IH | | a1 IH1 a2 IH2];
    intros y; destruct y as [| q | q | t | c1 c2 | c | c | | c1 c2];
    cbn [veq_b];
    try (eapply le_weaken; [bstep; rewrite value_eqb_false by discriminate; bstep | cbn [vsize beval]; lia]; fail).
  - rewrite value_eqb_refl. eapply le_weaken; [bstep; bstep | cbn [vsize beval]; lia].
  - replace (value_eqb (VBool p) (VBool q)) with (Bool.eqb p q).
    + eapply le_weaken; [bstep; bstep | cbn [vsize beval]; lia].
    + apply Bool.eq_true_iff_eq. rewrite value_eqb_iff, Bool.eqb_true_iff. split; congruence.
  - replace (value_eqb (VInt p) (VInt q)) with (Z.eqb p q).
    + eapply le_weaken; [bstep; bstep; bstep | cbn [vsize beval]; lia].
    + apply Bool.eq_true_iff_eq. rewrite value_eqb_iff, Z.eqb_eq. split; congruence.
  - replace (value_eqb (VStr s) (VStr t)) with (String.eqb s t).
    + eapply le_weaken; [bstep; bstep; bstep | cbn [vsize beval]; lia].
    + apply Bool.eq_true_iff_eq. rewrite value_eqb_iff, String.eqb_eq. split; congruence.
  - rewrite (value_eqb_two VPair) by (intros ? ? ? ? H; inversion H; auto).
    pose proof (IH1 c1) as H1. destruct (value_eqb a1 c1) eqn:E1; try rewrite E1 in H1.
    + eapply le_weaken; [bstep; eapply rbind_some_le; [exact H1 | exact (IH2 c2)] | cbn [vsize beval]; lia].
    + eapply le_weaken; [bstep; eapply rbind_some_le; [exact H1 | bstep] | cbn [vsize beval]; lia].
  - rewrite (value_eqb_one VInl) by (intros ? ? H; inversion H; auto).
    eapply le_weaken; [bstep; exact (IH c) | cbn [vsize beval]; lia].
  - rewrite (value_eqb_one VInr) by (intros ? ? H; inversion H; auto).
    eapply le_weaken; [bstep; exact (IH c) | cbn [vsize beval]; lia].
  - rewrite value_eqb_refl. eapply le_weaken; [bstep; bstep | cbn [vsize beval]; lia].
  - rewrite (value_eqb_two VCons) by (intros ? ? ? ? H; inversion H; auto).
    pose proof (IH1 c1) as H1. destruct (value_eqb a1 c1) eqn:E1; try rewrite E1 in H1.
    + eapply le_weaken; [bstep; eapply rbind_some_le; [exact H1 | exact (IH2 c2)] | cbn [vsize beval]; lia].
    + eapply le_weaken; [bstep; eapply rbind_some_le; [exact H1 | bstep] | cbn [vsize beval]; lia].
Qed.

Lemma strs_of_b_le : forall v, costs_le (strs_of_b v) (strs_of v) (vsize v).
Proof.
  induction v as [| | | | | | | | h IHh t IHt]; cbn [strs_of_b strs_of];
    try (eapply le_weaken; [bstep; bstep | cbn [vsize beval]; lia]; fail).
  destruct h; cbn [strs_of_b strs_of]; try (eapply le_weaken; [bstep; bstep | cbn [vsize beval]; lia]; fail).
  destruct (strs_of t) as [l|] eqn:Et; try rewrite Et in IHt.
  - eapply le_weaken; [bstep; bstep; eapply rbind_some_le; [exact IHt | bstep] | cbn [vsize beval]; lia].
  - eapply le_weaken; [bstep; bstep; apply rbind_none_le; exact IHt | cbn [vsize beval]; lia].
Qed.

Lemma char_count_le : forall t, char_count t <= String.length t.
Proof.
  intros t. unfold char_count. rewrite <- (length_list_ascii t). induction (list_ascii_of_string t) as [|c l IH];
    simpl; [lia |]. destruct (cont c); simpl; lia.
Qed.

(** The operations with a bound: all operations except [repeat] (whose output
    size grows with the integer argument's value rather than its representation size). *)
Definition uok (o : unop) : bool := true.
Definition bok (o : binop) : bool := match o with ORepeat => false | _ => true end.

(** The size and the cost of a unary operation, from its operand's size. *)
Definition usize (o : unop) (s : bexp) : bexp :=
  match o with
  | OSha256 => BC 65
  | OFromByte => BC 2
  | ONot => BC 1
  | ONeg | OJoin | OLower | OUpper | ORev => s
  | OStrLen | OCharLen => BAdd s (BC 1)
  | OParseInt => BAdd (BC 2) (BDiv16 (bpred s))
  | OShow => BAdd (BC 2) (BMul (BC 20) (bpred s))
  | OEscape => BMul (BC 6) s
  | OChars => BMul (BC 3) s
  end.

Definition ucost (o : unop) (s : bexp) : bexp :=
  match o with
  | OSha256 => BAdd s (BC 65)
  | ORev => BAdd s s
  | OFromByte => BAdd s (BC 2)
  | ONot | OStrLen => BC 0
  | ONeg | OJoin | OCharLen => s
  | OShow => BShowC (bpred s)
  | OEscape | OLower | OUpper => BMul (BC 2) s
  | OParseInt => let n := bpred s in BAdd (BMul (BC 3) n) (BMul n (BAdd (BDiv16 n) (BC 1)))
  | OChars => BMul (BC 10) s
  end.

Definition bsize (o : binop) (s1 s2 : bexp) : bexp :=
  match o with
  | OAdd | OSub | OMul | ODiv | OMod | OConcat => BAdd s1 s2
  | OLt | OLe | OEq | OAnd | OOr | OPrefix => BC 1
  | OSlice | OSliceChars => s1
  | OByte => BC 2
  | OFind => BAdd s1 (BC 1)
  | OSplit => BMul (BC 3) s1
  | OHmac | OPwHash => BC 65
  | ORepeat => BC 0
  end.

Definition bcost (o : binop) (s1 s2 : bexp) : bexp :=
  match o with
  | OAdd | OSub | OLt | OLe | OConcat => BAdd s1 s2
  | OMul | ODiv | OMod => BAdd (BMul s1 s2) (BAdd s1 s2)
  | OEq | OPrefix => s1
  | OAnd | OOr => BC 0
  | OSlice | OSliceChars => BAdd s1 (BAdd s2 s1)
  | OByte => BAdd s1 (BAdd s2 (BC 2))
  | OFind => BAdd s1 (BAdd s2 (BAdd s1 (BC 1)))
  | OSplit => BAdd s1 (BAdd s2 (BMul (BC 3) s1))
  | OHmac | OPwHash => BAdd s1 (BAdd s2 (BC 65))
  | ORepeat => BC 0
  end.

Lemma show_cost_le : forall w, show_cost w <= k_show1 + k_show * (w * w).
Proof. intro w. unfold show_cost. destruct (Nat.leb w 1); nia. Qed.

Lemma parse_cost_le : forall n, parse_cost n <= 4 * n + n * n.
Proof.
  intro n. unfold parse_cost, k16. change (4 * 4) with 16. pose proof (Nat.div_le_upper_bound n 16 n ltac:(lia) ltac:(lia)). nia.
Qed.

Lemma vbytes_size : forall v, vbytes v = vsize v.
Proof. induction v; cbn [vbytes vsize]; congruence. Qed.
Lemma of_byte_size : forall z, vsize (VStr (str_of_byte z)) <= 2.
Proof.
  intro z. cbn [vsize]. unfold str_of_byte, of_byte_l. rewrite length_string_of_list.
  destruct (Z.leb 0 z && Z.leb z 255)%bool; cbn; lia.
Qed.
Lemma byte_size : forall s i, vsize (VInt (str_byte s i)) <= 2.
Proof.
  intros s i. unfold str_byte. pose proof (byte_l_range (list_ascii_of_string s) i) as H.
  assert (A : (Z.abs (byte_l (list_ascii_of_string s) i) <= Z.of_nat 255)%Z) by (apply Z.abs_le; lia).
  pose proof (zwords_wds _ _ A). change (wds 255) with 1 in H0. cbn [vsize]. lia.
Qed.
Lemma slice_size : forall s i n, vsize (VStr (str_slice s i n)) <= vsize (VStr s).
Proof.
  intros s i n. cbn [vsize]. unfold str_slice. rewrite length_string_of_list.
  pose proof (slice_l_length (list_ascii_of_string s) i n). rewrite length_list_ascii in H. lia.
Qed.

Lemma cslice_l_length : forall l k i n, List.length (cslice_l l k i n) <= List.length l.
Proof.
  induction l as [|c r IH]; intros k i n; simpl; [lia |].
  destruct (Z.leb 0 _ && Z.leb i _ && Z.ltb _ (i + n))%bool; simpl; specialize (IH (if cont c then k else (k + 1)%Z) i n); lia.
Qed.

Lemma slice_chars_size : forall s i n, vsize (VStr (str_slice_chars s i n)) <= vsize (VStr s).
Proof.
  intros s i n. cbn [vsize]. unfold str_slice_chars. rewrite length_string_of_list.
  pose proof (cslice_l_length (list_ascii_of_string s) (-1)%Z i n). rewrite length_list_ascii in H. lia.
Qed.

Lemma find_l_bound : forall l sub from k, (0 <= k)%Z ->
  (-1 <= find_l l sub from k <= k + Z.of_nat (List.length l))%Z.
Proof.
  induction l as [|c r IH]; intros sub from k Hk; simpl.
  - destruct (Z.leb from k && pre_l sub [])%bool; lia.
  - destruct (Z.leb from k && pre_l sub (c :: r))%bool; [lia |].
    specialize (IH sub from (k + 1)%Z ltac:(lia)). lia.
Qed.

Lemma find_size : forall s sub from, vsize (VInt (str_find s sub from)) <= vsize (VStr s) + 1.
Proof.
  intros s sub from. unfold str_find.
  pose proof (find_l_bound (list_ascii_of_string s) (list_ascii_of_string sub) from 0%Z ltac:(lia)) as Hb.
  rewrite length_list_ascii in Hb. cbn [vsize].
  set (z := find_l (list_ascii_of_string s) (list_ascii_of_string sub) from 0%Z) in *.
  destruct (Z.lt_ge_cases z 0) as [Hneg | Hnonneg].
  - assert (Ez : z = (-1)%Z) by lia. rewrite Ez.
    assert (H1 : (Z.abs (-1) <= Z.of_nat 1)%Z) by lia.
    pose proof (zwords_wds (-1)%Z 1 H1) as Hw. change (wds 1) with 1 in Hw. lia.
  - pose proof (zwords_of_nat (Z.to_nat z)) as Hw. rewrite Z2Nat.id in Hw by exact Hnonneg.
    assert (Hzn : Z.to_nat z <= String.length s) by lia. lia.
Qed.

Lemma rev_val_size : forall v acc r, rev_val v acc = Some r -> vsize r + 1 = vsize v + vsize acc.
Proof.
  induction v; intros acc r H; simpl in H; try discriminate.
  - injection H as <-. simpl. lia.
  - specialize (IHv2 (VCons v1 acc) r H). cbn [vsize] in *. lia.
Qed.

Fixpoint sum_lengths (ps : list (list ascii)) : nat :=
  match ps with [] => 0 | p :: r => List.length p + sum_lengths r end.

Lemma strs_val_map_size : forall ps,
  vsize (strs_val (map string_of_list_ascii ps)) = 1 + 2 * List.length ps + sum_lengths ps.
Proof.
  induction ps as [|p r IH]; simpl; [lia |].
  rewrite length_string_of_list, IH. lia.
Qed.

Lemma split_go_size : forall sep l skip cur,
  2 * List.length (split_go sep l skip cur) + sum_lengths (split_go sep l skip cur) <=
  2 + List.length cur + 3 * List.length l.
Proof.
  intros sep l. induction l as [|c r IH]; intros skip cur; simpl.
  - rewrite length_rev. lia.
  - destruct skip as [|k].
    + destruct (pre_l sep (c :: r)).
      * simpl. rewrite length_rev. specialize (IH (pred (List.length sep)) []). simpl in IH. lia.
      * specialize (IH O (c :: cur)). simpl in IH. lia.
    + specialize (IH k cur). lia.
Qed.

Lemma split_size : forall s sep, vsize (strs_val (str_splits s sep)) <= 3 * vsize (VStr s).
Proof.
  intros s sep. unfold str_splits. rewrite strs_val_map_size.
  cbn [vsize]. rewrite <- length_list_ascii.
  unfold split_l. destruct (list_ascii_of_string sep) as [|a sep'].
  - simpl. lia.
  - pose proof (split_go_size (a :: sep') (list_ascii_of_string s) O []). simpl in H. lia.
Qed.

Lemma round_len : forall s kw, List.length s = 8 -> List.length (round s kw) = 8.
Proof.
  intros s kw H.
  destruct s as [|a [|b [|c [|d [|e [|f [|g [|h [|? ?]]]]]]]]]; simpl in H; try lia; reflexivity.
Qed.

Lemma fold_left_round_len : forall l s, List.length s = 8 -> List.length (fold_left round l s) = 8.
Proof.
  induction l as [|kw l IH]; intros s H; simpl; [exact H | apply IH, round_len, H].
Qed.

Lemma compress_len : forall hs blk, List.length hs = 8 -> List.length (compress hs blk) = 8.
Proof.
  intros hs blk H. unfold compress.
  rewrite length_map, length_combine, fold_left_round_len by exact H. lia.
Qed.

Lemma fold_left_compress_len : forall bs hs, List.length hs = 8 -> List.length (fold_left compress bs hs) = 8.
Proof.
  induction bs as [|b bs IH]; intros hs H; simpl; [exact H | apply IH, compress_len, H].
Qed.

Lemma flat_map_be_bytes_len : forall ws, List.length (flat_map be_bytes ws) = 4 * List.length ws.
Proof.
  induction ws as [|w ws IH]; simpl; [lia | rewrite IH; lia].
Qed.

Lemma string_of_len : forall bs, String.length (string_of bs) = List.length bs.
Proof. intro bs. unfold string_of. rewrite length_string_of_list, length_map. reflexivity. Qed.

Lemma bytes_of_len : forall s, List.length (bytes_of s) = String.length s.
Proof. intro s. unfold bytes_of. rewrite length_map, length_list_ascii. reflexivity. Qed.

Lemma sha256_len : forall s, String.length (sha256 s) = 32.
Proof.
  intro s. unfold sha256. rewrite string_of_len, flat_map_be_bytes_len, fold_left_compress_len; reflexivity.
Qed.

Lemma hmac_len : forall k m, String.length (hmac k m) = 32.
Proof. intros k m. unfold hmac. apply sha256_len. Qed.

Lemma xor_bytes_len : forall a b, List.length (xor_bytes a b) = Nat.min (List.length a) (List.length b).
Proof. intros a b. unfold xor_bytes. rewrite length_map, length_combine. reflexivity. Qed.

Lemma pbkdf2_len : forall p s c, String.length (pbkdf2 p s c) = 32.
Proof.
  intros p s c. unfold pbkdf2.
  set (u1 := hmac p (s ++ string_of [0%N; 0%N; 0%N; 1%N])%string).
  set (step := fun ut : string * string =>
    let u := hmac p (fst ut) in (u, string_of (xor_bytes (bytes_of (snd ut)) (bytes_of u)))).
  assert (Hinv : forall n, String.length (snd (N.iter n step (u1, u1))) = 32).
  { intro n. induction n using N.peano_ind.
    - simpl. unfold u1. apply hmac_len.
    - rewrite N.iter_succ. unfold step at 1. cbn [snd].
      rewrite string_of_len, xor_bytes_len, !bytes_of_len, IHn, hmac_len. reflexivity. }
  apply Hinv.
Qed.

Lemma flat_map_hex_len : forall bs,
  List.length (flat_map (fun b => [hex_digit (b / 16)%N; hex_digit (b mod 16)%N]) bs) = 2 * List.length bs.
Proof. induction bs as [|b bs IH]; simpl; [lia | rewrite IH; lia]. Qed.

Lemma hex_len : forall s, String.length (hex s) = 2 * String.length s.
Proof.
  intro s. unfold hex. rewrite length_string_of_list, flat_map_hex_len, bytes_of_len. reflexivity.
Qed.

Lemma sha256_hex_size : forall s, vsize (VStr (sha256_hex s)) <= 65.
Proof. intro s. cbn [vsize]. unfold sha256_hex, sha256_hex_ref. rewrite hex_len, sha256_len. lia. Qed.

Lemma hmac_hex_size : forall k m, vsize (VStr (hmac_hex k m)) <= 65.
Proof. intros k m. cbn [vsize]. unfold hmac_hex, hmac_hex_ref. rewrite hex_len, hmac_len. lia. Qed.

Lemma password_hash_hex_size : forall p s, vsize (VStr (password_hash_hex p s)) <= 65.
Proof. intros p s. cbn [vsize]. unfold password_hash_hex, pbkdf2_hex, pbkdf2_hex_ref. rewrite hex_len, pbkdf2_len. lia. Qed.
Lemma opu_le : forall o v a r,
  vsize v <= a -> (forall w, eval_unop o v = Some w -> vsize w <= r) ->
  costs_le (opu o v) (eval_unop o v) (a + r).
Proof.
  intros o v a r Hv Hw. unfold opu. destruct (eval_unop o v) as [w|] eqn:E.
  - eapply le_weaken; [bstep; bstep | rewrite (vbytes_size v), (vbytes_size w); specialize (Hw w eq_refl); lia].
  - eapply le_weaken; [bstep | lia].
Qed.
Lemma opb_le : forall o x y a b r,
  vsize x <= a -> vsize y <= b -> (forall w, eval_binop o x y = Some w -> vsize w <= r) ->
  costs_le (opb o x y) (eval_binop o x y) (a + b + r).
Proof.
  intros o x y a b r Hx Hy Hw. unfold opb. destruct (eval_binop o x y) as [w|] eqn:E.
  - eapply le_weaken; [bstep; bstep | rewrite (vbytes_size x), (vbytes_size y), (vbytes_size w); specialize (Hw w eq_refl); lia].
  - eapply le_weaken; [bstep | lia].
Qed.

Lemma unop_le : forall o v s sg, uok o = true -> vsize v <= beval sg s ->
  costs_le (unop_b o v) (eval_unop o v) (beval sg (ucost o s)) /\
  (forall r, eval_unop o v = Some r -> vsize r <= beval sg (usize o s)).
Proof.
  intros o v s sg Hu Hv. destruct o.
  11: { (* sha256 *)
    assert (B : forall r, eval_unop OSha256 v = Some r -> vsize r <= 65).
    { intros r H. destruct v; cbn [eval_unop] in H; try discriminate. injection H as <-. apply sha256_hex_size. }
    split; [change (costs_le (opu OSha256 v) (eval_unop OSha256 v) (beval sg s + 65)); apply opu_le; assumption | exact B]. }
  13: { (* rev *)
    assert (B : forall r, eval_unop ORev v = Some r -> vsize r <= beval sg s).
    { intros r H. cbn [eval_unop] in H. pose proof (rev_val_size v VNil r H) as Hs. cbn [vsize] in Hs. lia. }
    split; [change (costs_le (opu ORev v) (eval_unop ORev v) (beval sg s + beval sg s)); apply opu_le; assumption | exact B]. }
  12: { (* from_byte *)
    assert (B : forall r, eval_unop OFromByte v = Some r -> vsize r <= 2).
    { intros r H. destruct v; cbn [eval_unop] in H; try discriminate. injection H as <-. apply of_byte_size. }
    split; [change (costs_le (opu OFromByte v) (eval_unop OFromByte v) (beval sg s + 2)); apply opu_le; assumption | exact B]. }
  6: { (* join *)
    pose proof (strs_of_b_le v) as Hk. unfold unop_b, eval_unop. cbv beta iota.
    split.
    - destruct (strs_of v) as [l|] eqn:E; try rewrite E in Hk.
      + eapply le_weaken; [eapply rbind_some_le; [exact Hk | bstep] | cbn [vsize beval ucost usize bcost bsize]; lia].
      + eapply le_weaken; [apply rbind_none_le; exact Hk | cbn [vsize beval ucost usize bcost bsize]; lia].
    - intros r H. destruct (strs_of v) as [l|] eqn:E; [| discriminate].
      inversion H; subst. simpl. rewrite concat_len.
      pose proof (strs_of_size _ _ E). lia. }
  all: destruct v; unfold unop_b, eval_unop; cbv beta iota; cbn [vsize] in Hv;
    (split; [eapply le_weaken; [repeat bstep | cbn [beval ucost usize bcost bsize]] | intros r H; inversion H; subst; cbn [beval ucost usize bcost bsize]]);
    cbn [vsize]; try lia.
  all: first
    [ rewrite zwords_opp; lia
    | match goal with |- context [zwords (Z.of_nat (char_count ?t))] =>
        pose proof (zwords_of_nat (char_count t)); pose proof (char_count_le t); lia end
    | match goal with |- context [zwords (Z.of_nat ?n)] => pose proof (zwords_of_nat n); lia end
    | match goal with |- context [show_cost (zwords ?z)] =>
        pose proof (bpred_le s sg); pose proof (show_cost_mono (zwords z) (beval sg (bpred s)) ltac:(lia)); lia end
    | match goal with |- context [show_int ?z] =>
        pose proof (show_len z); pose proof (bpred_le s sg); lia end
    | match goal with |- context [escape ?t] => pose proof (escape_len t); lia end
    | match goal with |- context [parse_cost (String.length ?t)] =>
        unfold parse_cost, k16; change (4 * 4) with 16;
        pose proof (bpred_le s sg);
        assert (Hlen : String.length t <= beval sg (bpred s)) by lia;
        assert (Hdiv : String.length t / 16 <= beval sg (bpred s) / 16) by (apply Nat.div_le_mono; lia);
        assert (Hmul : String.length t * (String.length t / 16 + 1) <= beval sg (bpred s) * (beval sg (bpred s) / 16 + 1))
          by (apply Nat.mul_le_mono; lia);
        lia end
    | match goal with |- context [parse_int ?t] =>
        pose proof (zwords_pow10 _ _ (parse_int_bound t)); pose proof (bpred_le s sg);
        assert (String.length t / 16 <= beval sg (bpred s) / 16) by (apply Nat.div_le_mono; lia); lia end
    | rewrite chars_val_size, length_list_ascii; lia
    | match goal with |- context [lower ?t] => pose proof (lower_len t); lia end
    | match goal with |- context [upper ?t] => pose proof (upper_len t); lia end ].
Qed.

Lemma binop_le : forall o x y s1 s2 sg, bok o = true -> vsize x <= beval sg s1 -> vsize y <= beval sg s2 ->
  costs_le (binop_b o x y) (eval_binop o x y) (beval sg (bcost o s1 s2)) /\
  (forall r, eval_binop o x y = Some r -> vsize r <= beval sg (bsize o s1 s2)).
Proof.
  intros o x y s1 s2 sg Hb Hx Hy. destruct o.
  19: discriminate Hb.
  13: { (* hmac *)
    assert (B : forall r, eval_binop OHmac x y = Some r -> vsize r <= 65).
    { intros r H. destruct x, y; cbn [eval_binop] in H; try discriminate. injection H as <-. apply hmac_hex_size. }
    split; [change (costs_le (opb OHmac x y) (eval_binop OHmac x y) (beval sg s1 + (beval sg s2 + 65))) | exact B].
    replace (beval sg s1 + (beval sg s2 + 65)) with (beval sg s1 + beval sg s2 + 65) by lia. apply opb_le; assumption. }
  13: { (* pwhash *)
    assert (B : forall r, eval_binop OPwHash x y = Some r -> vsize r <= 65).
    { intros r H. destruct x, y; cbn [eval_binop] in H; try discriminate. injection H as <-. apply password_hash_hex_size. }
    split; [change (costs_le (opb OPwHash x y) (eval_binop OPwHash x y) (beval sg s1 + (beval sg s2 + 65))) | exact B].
    replace (beval sg s1 + (beval sg s2 + 65)) with (beval sg s1 + beval sg s2 + 65) by lia. apply opb_le; assumption. }
  14: { (* byte *)
    assert (B : forall r, eval_binop OByte x y = Some r -> vsize r <= 2).
    { intros r H. destruct x, y; cbn [eval_binop] in H; try discriminate. injection H as <-. apply byte_size. }
    split; [change (costs_le (opb OByte x y) (eval_binop OByte x y) (beval sg s1 + (beval sg s2 + 2))) | exact B].
    replace (beval sg s1 + (beval sg s2 + 2)) with (beval sg s1 + beval sg s2 + 2) by lia. apply opb_le; assumption. }
  13: { (* slice *)
    assert (B : forall r, eval_binop OSlice x y = Some r -> vsize r <= beval sg s1).
    { intros r H. destruct x, y; cbn [eval_binop] in H; try discriminate.
      destruct y1, y2; cbn [eval_binop] in H; try discriminate. injection H as <-.
      eapply Nat.le_trans; [apply slice_size | exact Hx]. }
    split; [change (costs_le (opb OSlice x y) (eval_binop OSlice x y) (beval sg s1 + (beval sg s2 + beval sg s1))) | exact B].
    replace (beval sg s1 + (beval sg s2 + beval sg s1)) with (beval sg s1 + beval sg s2 + beval sg s1) by lia. apply opb_le; assumption. }
  13: { (* find *)
    assert (B : forall r, eval_binop OFind x y = Some r -> vsize r <= beval sg s1 + 1).
    { intros r H. destruct x, y; cbn [eval_binop] in H; try discriminate.
      destruct y1, y2; cbn [eval_binop] in H; try discriminate. injection H as <-.
      pose proof (find_size s s0 z). lia. }
    split; [change (costs_le (opb OFind x y) (eval_binop OFind x y) (beval sg s1 + (beval sg s2 + (beval sg s1 + 1)))) | exact B].
    replace (beval sg s1 + (beval sg s2 + (beval sg s1 + 1))) with (beval sg s1 + beval sg s2 + (beval sg s1 + 1)) by lia. apply opb_le; assumption. }
  13: { (* split *)
    assert (B : forall r, eval_binop OSplit x y = Some r -> vsize r <= 3 * beval sg s1).
    { intros r H. destruct x, y; cbn [eval_binop] in H; try discriminate. injection H as <-.
      pose proof (split_size s s0). lia. }
    split; [change (costs_le (opb OSplit x y) (eval_binop OSplit x y) (beval sg s1 + (beval sg s2 + 3 * beval sg s1))) | exact B].
    replace (beval sg s1 + (beval sg s2 + 3 * beval sg s1)) with (beval sg s1 + beval sg s2 + 3 * beval sg s1) by lia. apply opb_le; assumption. }
  13: { (* slice_chars *)
    assert (B : forall r, eval_binop OSliceChars x y = Some r -> vsize r <= beval sg s1).
    { intros r H. destruct x, y; cbn [eval_binop] in H; try discriminate.
      destruct y1, y2; cbn [eval_binop] in H; try discriminate. injection H as <-.
      eapply Nat.le_trans; [apply slice_chars_size | exact Hx]. }
    split; [change (costs_le (opb OSliceChars x y) (eval_binop OSliceChars x y) (beval sg s1 + (beval sg s2 + beval sg s1))) | exact B].
    replace (beval sg s1 + (beval sg s2 + beval sg s1)) with (beval sg s1 + beval sg s2 + beval sg s1) by lia. apply opb_le; assumption. }
  8: { (* equality *)
    unfold binop_b, eval_binop. cbv beta iota. split.
    - eapply le_weaken; [eapply rbind_some_le; [exact (veq_b_le x y) | bstep] | cbn [vsize beval ucost usize bcost bsize]; lia].
    - intros r H. inversion H; subst. simpl. lia. }
  all: destruct x, y; unfold binop_b, eval_binop; cbv beta iota; cbn [vsize] in Hx, Hy;
    (split; [eapply le_weaken; [repeat bstep | cbn [beval ucost usize bcost bsize]] | intros r H; inversion H; subst; cbn [beval ucost usize bcost bsize]]);
    cbn [vsize]; try lia; try nia.
  - pose proof (zwords_tri (z + z0) z z0 (Z.abs_triangle z z0)). lia.
  - assert (T : (Z.abs (z - z0) <= Z.abs z + Z.abs z0)%Z)
      by (rewrite <- (Z.abs_opp z0); replace (z - z0)%Z with (z + - z0)%Z by lia; apply Z.abs_triangle).
    pose proof (zwords_tri _ _ _ T). lia.
  - pose proof (zwords_mul z z0). lia.
  - pose proof (zwords_tri _ _ _ (div_abs z z0)). lia.
  - pose proof (zwords_tri _ _ _ (mod_abs z z0)). lia.
  - rewrite slength_app. lia.
Qed.

(** ** Shapes

    A bound on a value is a shape: a size bound, or, for a pair, a shape for
    each side. Keeping pairs apart matters for folds over tuples, where each
    part of the accumulator grows on its own ([acc.0] stays a number while
    [acc.1] collects rows). *)

Inductive shape : Type :=
| SL (b : bexp)
| SP (s1 s2 : shape)
| SN (b : bexp)         (* an integer of magnitude at most [b] *)
| SV (b : bexp) (e : shape).  (* a list of at most [b] elements, each of shape [e] *)

(** A list value's elements; [None] if it does not end in [VNil]. *)
Fixpoint vlist (v : value) : option (list value) :=
  match v with VNil => Some [] | VCons h t => option_map (cons h) (vlist t) | _ => None end.

Fixpoint flat (s : shape) : bexp :=
  match s with
  | SL b => b
  | SP a c => BAdd (BC 1) (BAdd (flat a) (flat c))
  | SN b => BAdd (BC 1) (BW b)
  | SV b e => BAdd (BC 1) (BMul b (BAdd (BC 1) (flat e)))
  end.

Fixpoint fits (sg : nat -> nat) (v : value) (s : shape) {struct s} : Prop :=
  match s with
  | SL b => vsize v <= beval sg b
  | SP s1 s2 => match v with VPair a c => fits sg a s1 /\ fits sg c s2 | _ => False end
  | SN b => match v with VInt z => (Z.abs z <= Z.of_nat (beval sg b))%Z | _ => False end
  | SV b e => match vlist v with
              | Some l => length l <= beval sg b /\ forall h, In h l -> fits sg h e
              | None => False
              end
  end.

Fixpoint sfresh (n : nat) (s : shape) : bool :=
  match s with
  | SL b | SN b => bfresh n b
  | SP a c => sfresh n a && sfresh n c
  | SV b e => bfresh n b && sfresh n e
  end.

Lemma vlist_size : forall v l E, vlist v = Some l -> (forall h, In h l -> vsize h <= E) -> vsize v <= 1 + length l * (1 + E).
Proof.
  induction v; intros l E H B; cbn [vlist] in H; try discriminate.
  - injection H as <-. cbn. lia.
  - destruct (vlist v2) as [l'|] eqn:E2; cbn [option_map] in H; [| discriminate]. injection H as <-.
    specialize (IHv2 l' E eq_refl (fun h Hh => B h (or_intror Hh))). pose proof (B v1 (or_introl eq_refl)).
    cbn [vsize length]. nia.
Qed.

Lemma fits_flat : forall s v sg, fits sg v s -> vsize v <= beval sg (flat s).
Proof.
  induction s as [b | s1 IH1 s2 IH2 | b | b e IHs]; intros v sg H; simpl in *; [exact H | | |].
  - destruct v; try contradiction. destruct H as [H1 H2].
    specialize (IH1 _ _ H1). specialize (IH2 _ _ H2). simpl. lia.
  - destruct v; try contradiction. cbn [vsize]. pose proof (zwords_wds z _ H). lia.
  - destruct (vlist v) as [l|] eqn:El; [| contradiction]. destruct H as [Hl Hh]. cbn [beval].
    pose proof (vlist_size v l (beval sg (flat e)) El (fun h H => IHs h sg (Hh h H))).
    assert (length l * (1 + beval sg (flat e)) <= beval sg b * (1 + beval sg (flat e))) by (apply Nat.mul_le_mono_r; exact Hl). lia.
Qed.

Lemma flat_fresh : forall s n, sfresh n s = true -> bfresh n (flat s) = true.
Proof.
  induction s; simpl; intros n H; auto.
  - apply andb_true_iff in H as [H1 H2]. rewrite IHs1, IHs2 by auto. reflexivity.
  - apply andb_true_iff in H as [H1 H2]. rewrite H1, IHs by auto. reflexivity.
Qed.

Lemma sfresh_le : forall s n m, n <= m -> sfresh n s = true -> sfresh m s = true.
Proof.
  induction s; simpl; intros n m Hle H; [eapply bfresh_le; eauto | | eapply bfresh_le; eauto |].
  - apply andb_true_iff in H as [H1 H2]. rewrite (IHs1 n m), (IHs2 n m) by auto. reflexivity.
  - apply andb_true_iff in H as [H1 H2]. rewrite (bfresh_le b n m), (IHs n m) by auto. reflexivity.
Qed.

Lemma beval_agree : forall p n sg sg', bfresh n p = true -> (forall i, i < n -> sg i = sg' i) ->
  beval sg p = beval sg' p.
Proof.
  induction p as [c|j|p1 IHp1 p2 IHp2|p1 IHp1 p2 IHp2|p1 IHp1 p2 IHp2|p1 IHp1|p1 IHp1|p1 IHp1]; cbn [beval bfresh]; intros n sg sg' F H; auto;
    try (rewrite (IHp1 n sg sg') by auto; reflexivity);
    try (apply andb_true_iff in F as [F1 F2]; rewrite (IHp1 n sg sg'), (IHp2 n sg sg') by auto; reflexivity).
  apply H. apply Nat.ltb_lt. exact F.
Qed.

Lemma fits_agree : forall s n sg sg' v, sfresh n s = true -> (forall i, i < n -> sg i = sg' i) ->
  fits sg v s -> fits sg' v s.
Proof.
  induction s as [b | s1 IH1 s2 IH2 | b | b e IHe]; simpl; intros n sg sg' v F H Hf.
  - rewrite <- (beval_agree b n sg sg'); auto.
  - apply andb_true_iff in F as [F1 F2]. destruct v; try contradiction.
    destruct Hf. split; eauto.
  - destruct v; try contradiction. rewrite <- (beval_agree b n sg sg'); auto.
  - apply andb_true_iff in F as [F1 F2]. destruct (vlist v); [| contradiction]. destruct Hf as [Hl Hh].
    split; [rewrite <- (beval_agree b n sg sg'); auto | intros h0 Hi0; eauto].
Qed.

Lemma fits_mono : forall s sg sg' v, (forall i, sg i <= sg' i) -> fits sg v s -> fits sg' v s.
Proof.
  induction s as [b | s1 IH1 s2 IH2 | b | b e IHe]; simpl; intros sg sg' v H Hf.
  - pose proof (beval_mono b sg sg' H). lia.
  - destruct v; try contradiction. destruct Hf. split; eauto.
  - destruct v; try contradiction. pose proof (beval_mono b sg sg' H). lia.
  - destruct (vlist v); [| contradiction]. destruct Hf as [Hl Hh]. pose proof (beval_mono b sg sg' H).
    split; [lia | intros h0 Hi0; eauto].
Qed.

Definition bzero (b : bexp) : bool := match b with BC 0 => true | _ => false end.
Lemma bzero_eval : forall b sg, bzero b = true -> beval sg b = 0.
Proof. intros b sg H. destruct b; cbn [bzero] in H; try discriminate. destruct k; [reflexivity | discriminate]. Qed.

Fixpoint join (s t : shape) : shape :=
  match s, t with
  | SP s1 s2, SP t1 t2 => SP (join s1 t1) (join s2 t2)
  | SN b, SN c => SN (BMax b c)
  | SV b e, SV c f => SV (BMax b c) (if bzero b then f else if bzero c then e else join e f)
  | _, _ => SL (BMax (flat s) (flat t))
  end.

Lemma fits_join_l : forall s t sg v, fits sg v s -> fits sg v (join s t).
Proof.
  induction s as [b | s1 IH1 s2 IH2 | b | b e IHe]; intros t sg v H; pose proof (fits_flat _ v sg H) as F.
  - destruct t; cbn [join fits beval flat] in *; lia.
  - destruct t as [c | t1 t2 | c | c f].
    + cbn [join fits beval]. lia.
    + cbn [join fits] in *. destruct v; try contradiction. destruct H. split; auto.
    + cbn [join fits beval]. lia.
    + cbn [join fits beval]. lia.
  - destruct t as [c | t1 t2 | c | c f]; cbn [join fits beval] in *; [lia | lia | | lia].
    destruct v; try contradiction. lia.
  - destruct t as [c | t1 t2 | c | c f]; cbn [join fits beval] in *; [lia | lia | lia |].
    destruct (vlist v) as [vs|]; [| contradiction]. destruct H as [Hl Hh]. split; [lia |].
    destruct (bzero b) eqn:Eb.
    + rewrite (bzero_eval b sg Eb) in Hl. destruct vs; [intros h0 [] | cbn in Hl; lia].
    + destruct (bzero c); [exact Hh | intros h0 Hi0; apply IHe, Hh, Hi0].
Qed.

Lemma fits_join_r : forall s t sg v, fits sg v t -> fits sg v (join s t).
Proof.
  induction s as [b | s1 IH1 s2 IH2 | b | b e IHe]; intros t sg v H; pose proof (fits_flat t v sg H) as F.
  - destruct t; cbn [join fits beval flat] in *; lia.
  - destruct t as [c | t1 t2 | c | c f].
    + cbn [join fits beval flat] in *. lia.
    + cbn [join fits] in *. destruct v; try contradiction. destruct H. split; auto.
    + cbn [join fits beval flat] in *. lia.
    + cbn [join fits beval flat] in *. lia.
  - destruct t as [c | t1 t2 | c | c f]; cbn [join fits beval flat] in *; [lia | lia | | lia].
    destruct v; try contradiction. lia.
  - destruct t as [c | t1 t2 | c | c f]; cbn [join fits beval flat] in *; [lia | lia | lia |].
    destruct (vlist v) as [vs|]; [| contradiction]. destruct H as [Hl Hh]. split; [lia |].
    destruct (bzero b); [exact Hh |]. destruct (bzero c) eqn:Ec.
    + rewrite (bzero_eval c sg Ec) in Hl. destruct vs; [intros h0 [] | cbn in Hl; lia].
    + intros h0 Hi0. apply IHe, Hh, Hi0.
Qed.

Lemma sfresh_join : forall s t n, sfresh n s = true -> sfresh n t = true -> sfresh n (join s t) = true.
Proof.
  induction s; intros t n Hs Ht; destruct t; simpl in *;
    repeat match goal with H : _ && _ = true |- _ => apply andb_true_iff in H as [? ?] end;
    repeat rewrite andb_true_iff; repeat split; auto using flat_fresh;
    try (apply flat_fresh; simpl; repeat rewrite andb_true_iff; auto; fail).
  destruct (bzero b); [assumption |]. destruct (bzero b0); [assumption |]. auto.
Qed.

(** [h :: t]: onto a list of shape [SV b e], one of at most [b + 1]
    elements of [e] or [h]'s shape; otherwise sizes. *)
Definition cshape (sa sd : shape) : shape :=
  match sd with
  | SV b e => SV (BAdd b (BC 1)) (if bzero b then sa else join sa e)
  | _ => SL (BAdd (BC 1) (BAdd (flat sa) (flat sd)))
  end.

Lemma fits_cons : forall sa sd sg va vd, fits sg va sa -> fits sg vd sd -> fits sg (VCons va vd) (cshape sa sd).
Proof.
  intros sa sd sg va vd Ha Hd. pose proof (fits_flat _ _ _ Ha). pose proof (fits_flat _ _ _ Hd).
  destruct sd as [b | s1 s2 | b | b e]; cbn [cshape]; try (cbn [fits vsize beval] in *; lia).
  cbn [fits vlist] in *. destruct (vlist vd) as [l|]; [| contradiction]. destruct Hd as [Hl Hh]. cbn [option_map length beval].
  split; [lia |]. destruct (bzero b) eqn:Eb.
  - rewrite (bzero_eval b sg Eb) in Hl. destruct l; [intros h [<- | []]; exact Ha | cbn in Hl; lia].
  - intros h [<- | Hin]; [apply fits_join_l, Ha | apply fits_join_r, Hh, Hin].
Qed.

Lemma cshape_fresh : forall sa sd n, sfresh n sa = true -> sfresh n sd = true -> sfresh n (cshape sa sd) = true.
Proof.
  intros sa sd n Ha Hd. destruct sd as [b | s1 s2 | b | b e]; cbn [cshape sfresh bfresh];
    try (rewrite (flat_fresh _ _ Ha), (flat_fresh _ _ Hd); reflexivity).
  cbn [sfresh] in Hd. apply andb_true_iff in Hd as [H1 H2]. rewrite H1. cbn [andb].
  destruct (bzero b); [exact Ha | apply sfresh_join; assumption].
Qed.

(** An integer constant as a bound. A [nat] is a machine integer in the
    extracted code (31 bits on the smallest platform), so only a number
    below [big_base] is ever turned into one: a larger magnitude is written
    in base [big_base], and [None] (never reached: [big_fuel]) for one of
    more than [2 ^ 64] digits. *)
Definition big_base : Z := 536870912. (* 2^29 *)
Definition big_unit : nat := Z.to_nat big_base.

Definition zbound (z : Z) : option bexp :=
  if Z.ltb z big_base then Some (BC (Z.to_nat z))
  else match big_digits big_fuel big_base z with
       | Some (d :: ds) =>
           Some (fold_left (fun hi x => BAdd (BC (Z.to_nat x)) (BMul (BC big_unit) hi)) ds (BC (Z.to_nat d)))
       | _ => None
       end.

Lemma zbound_eval : forall z b sg, (0 <= z)%Z -> zbound z = Some b -> Z.of_nat (beval sg b) = z.
Proof.
  intros z b sg Hz H. unfold zbound in H. destruct (Z.ltb z big_base) eqn:E.
  - injection H as <-. cbn [beval]. apply Z2Nat.id, Hz.
  - apply Z.ltb_ge in E. assert (B : (1 < big_base)%Z) by reflexivity.
    destruct (big_digits big_fuel big_base z) as [[|d ds]|] eqn:D; try discriminate. injection H as <-.
    destruct (big_digits_ok big_fuel big_base z (d :: ds) B ltac:(lia) D) as [F [V _]].
    assert (U : Z.of_nat big_unit = big_base) by (apply Z2Nat.id; lia).
    assert (G : forall l hi, Forall (fun x => 0 <= x < big_base)%Z l ->
      Z.of_nat (beval sg (fold_left (fun hi x => BAdd (BC (Z.to_nat x)) (BMul (BC big_unit) hi)) l hi)) =
      (big_value_ref big_base (rev l) + big_base ^ Z.of_nat (List.length l) * Z.of_nat (beval sg hi))%Z).
    { clear - B U. induction l as [|x l IH]; intros hi Fl; [cbn [fold_left rev big_value_ref List.length Z.of_nat Z.pow]; lia |].
      inversion Fl as [|x' l' Hx Hl]; subst. cbn [fold_left rev List.length]. rewrite IH by exact Hl.
      rewrite big_value_app, length_rev, Nat2Z.inj_succ, Z.pow_succ_r by lia.
      cbn [beval big_value_ref]. rewrite Nat2Z.inj_add, Nat2Z.inj_mul, U, Z2Nat.id by lia. ring. }
    inversion F as [|x l Hd Hds]; subst x l. rewrite (G ds (BC (Z.to_nat d)) Hds). cbn [beval]. rewrite Z2Nat.id by lia.
    rewrite <- V. cbn [rev]. rewrite big_value_app, length_rev. cbn [big_value_ref]. ring.
Qed.

Lemma zbound_fresh : forall z b n, zbound z = Some b -> bfresh n b = true.
Proof.
  intros z b n H. unfold zbound in H. destruct (Z.ltb z big_base); [injection H as <-; reflexivity |].
  destruct (big_digits big_fuel big_base z) as [[|d ds]|]; try discriminate. injection H as <-.
  assert (G : forall l hi, bfresh n hi = true ->
    bfresh n (fold_left (fun hi x => BAdd (BC (Z.to_nat x)) (BMul (BC big_unit) hi)) l hi) = true).
  { induction l as [|x l IH]; intros hi Hh; [exact Hh |]. cbn [fold_left]. apply IH. cbn [bfresh]. rewrite Hh. reflexivity. }
  apply G. reflexivity.
Qed.

Fixpoint shape_of (v : value) : shape :=
  match v with
  | VPair a c => SP (shape_of a) (shape_of c)
  | VInt z => match zbound (Z.abs z) with Some b => SN b | None => SL (BC (vsize v)) end
  | _ => SL (BC (vsize v))
  end.

Lemma fits_shape_of : forall v sg, fits sg v (shape_of v).
Proof.
  induction v; intros sg; cbn [shape_of]; try (cbn [fits beval]; auto; fail).
  destruct (zbound (Z.abs z)) as [b|] eqn:E; [| cbn [fits beval]; auto].
  cbn [fits]. rewrite (zbound_eval _ _ sg (Z.abs_nonneg z) E). lia.
Qed.

Lemma sfresh_shape_of : forall v n, sfresh n (shape_of v) = true.
Proof.
  induction v; intros n; cbn [shape_of]; try reflexivity.
  - destruct (zbound (Z.abs z)) as [b|] eqn:E; [exact (zbound_fresh _ _ n E) | reflexivity].
  - cbn [sfresh]. rewrite IHv1, IHv2. reflexivity.
Qed.

Definition sfst (s : shape) : shape := match s with SP a _ => a | SL b => SL b | _ => SL (BC 0) end.
Definition ssnd (s : shape) : shape := match s with SP _ c => c | SL b => SL b | _ => SL (BC 0) end.

Lemma fits_fst : forall s sg a c, fits sg (VPair a c) s -> fits sg a (sfst s).
Proof. destruct s; simpl; intros sg a c H; [lia | tauto | contradiction | contradiction]. Qed.

Lemma fits_snd : forall s sg a c, fits sg (VPair a c) s -> fits sg c (ssnd s).
Proof. destruct s; simpl; intros sg a c H; [lia | tauto | contradiction | contradiction]. Qed.

Lemma sfresh_fst : forall s n, sfresh n s = true -> sfresh n (sfst s) = true.
Proof. destruct s; simpl; intros n H; auto. apply andb_true_iff in H. tauto. Qed.

Lemma sfresh_snd : forall s n, sfresh n s = true -> sfresh n (ssnd s) = true.
Proof. destruct s; simpl; intros n H; auto. apply andb_true_iff in H. tauto. Qed.

(** An integer's shape forgotten: its leaves, sizes. *)
Fixpoint desn (s : shape) : shape :=
  match s with SN b => SL (flat (SN b)) | SP a c => SP (desn a) (desn c) | SL b => SL b | SV b e => SV b e end.

Lemma fits_desn : forall s sg v, fits sg v s -> fits sg v (desn s).
Proof.
  induction s as [b | s1 IH1 s2 IH2 | b | b e IHe]; intros sg v H; cbn [desn]; [exact H | | | exact H].
  - cbn [fits] in *. destruct v; try contradiction. destruct H. split; auto.
  - apply (fits_flat (SN b)). exact H.
Qed.

(** ** Accumulators

    The accumulator of a fold gets one fresh variable per leaf of its
    initial value's shape, numbered from [n]: a size, or, at an integer leaf,
    a magnitude. *)

Fixpoint nleaves (s : shape) : nat :=
  match s with SP a c => nleaves a + nleaves c | _ => 1 end.

Fixpoint leaves (s : shape) : list bexp :=
  match s with SL b | SN b => [b] | SP a c => leaves a ++ leaves c | SV _ _ => [flat s] end.

(** The leaves themselves, which say how each is measured. *)
Fixpoint lkinds (s : shape) : list shape :=
  match s with SP a c => lkinds a ++ lkinds c | _ => [s] end.

(** A part at a leaf of kind [k], measured: within [m]. *)
Definition lok (k : shape) (v : value) (m : nat) : Prop :=
  match k with
  | SN _ => match v with VInt z => (Z.abs z <= Z.of_nat m)%Z | _ => False end
  | _ => vsize v <= m
  end.

Definition lmeas (k : shape) (v : value) : nat :=
  match k with SN _ => match v with VInt z => Z.to_nat (Z.abs z) | _ => 0 end | _ => vsize v end.

Lemma lok_mono : forall k v m m', lok k v m -> m <= m' -> lok k v m'.
Proof. intros [b | a c | b | b e] v m m' H Hle; cbn [lok] in *; try lia. destruct v; try contradiction. lia. Qed.

Lemma lok_meas : forall k v m, lok k v m -> lmeas k v <= m.
Proof. intros [b | a c | b | b e] v m H; cbn [lok lmeas] in *; try lia. destruct v; try contradiction. lia. Qed.

Lemma lok_self : forall k v m, lok k v m -> lok k v (lmeas k v).
Proof.
  intros [b | a c | b | b e] v m H; cbn [lok lmeas] in *; try lia. destruct v; try contradiction.
  rewrite Z2Nat.id by apply Z.abs_nonneg. lia.
Qed.

Fixpoint absh (s : shape) (k : nat) : shape :=
  match s with
  | SL _ | SV _ _ => SL (BV k)
  | SN _ => SN (BV k)
  | SP a c => SP (absh a k) (absh c (k + nleaves a))
  end.

(** The parts of a value at the leaves of [s]. *)
Fixpoint vcomps (s : shape) (v : value) : option (list value) :=
  match s with
  | SP a c =>
      match v with
      | VPair x y => match vcomps a x, vcomps c y with Some l1, Some l2 => Some (l1 ++ l2) | _, _ => None end
      | _ => None
      end
  | _ => Some [v]
  end.

(** The bounds of [t] at the leaves of [s], deeper parts of [t] flattened; at
    an integer leaf, [t] must be an integer too. *)
Fixpoint comps (s t : shape) : option (list bexp) :=
  match s with
  | SL _ | SV _ _ => Some [flat t]
  | SN _ => match t with SN b => Some [b] | _ => None end
  | SP a c =>
      match t with
      | SP t1 t2 => match comps a t1, comps c t2 with Some l1, Some l2 => Some (l1 ++ l2) | _, _ => None end
      | _ => None
      end
  end.

(** [s] with its leaves replaced, in order, by [l]. *)
Fixpoint fill (s : shape) (l : list bexp) : shape :=
  match s with
  | SL _ | SV _ _ => SL (nth 0 l (BC 0))
  | SN _ => SN (nth 0 l (BC 0))
  | SP a c => SP (fill a (firstn (nleaves a) l)) (fill c (skipn (nleaves a) l))
  end.

Lemma nleaves_pos : forall s, 1 <= nleaves s.
Proof. induction s; simpl; lia. Qed.

Lemma leaves_len : forall s, List.length (leaves s) = nleaves s.
Proof. induction s; simpl; auto. rewrite List.length_app. lia. Qed.

Lemma lkinds_len : forall s, List.length (lkinds s) = nleaves s.
Proof. induction s; simpl; auto. rewrite List.length_app. lia. Qed.

Lemma vcomps_len : forall s v cs, vcomps s v = Some cs -> List.length cs = nleaves s.
Proof.
  induction s as [b | a IHa c IHc | b | b e IHe]; simpl; intros v cs H; try (inversion H; subst; reflexivity).
  destruct v; try discriminate.
  destruct (vcomps a v1) eqn:E1; [| discriminate]. destruct (vcomps c v2) eqn:E2; [| discriminate].
  inversion H; subst. rewrite List.length_app. erewrite IHa, IHc; eauto.
Qed.

Lemma comps_len : forall s t C, comps s t = Some C -> List.length C = nleaves s.
Proof.
  induction s as [b | a IHa c IHc | b | b e IHe]; simpl; intros t C H.
  - inversion H; subst. reflexivity.
  - destruct t; try discriminate.
    destruct (comps a t1) eqn:E1; [| discriminate]. destruct (comps c t2) eqn:E2; [| discriminate].
    inversion H; subst. rewrite List.length_app. erewrite IHa, IHc; eauto.
  - destruct t; try discriminate. inversion H; subst. reflexivity.
  - inversion H; subst. reflexivity.
Qed.

Lemma nth_lkinds_app : forall a c j d, j < nleaves a ->
  nth j (lkinds a ++ lkinds c) d = nth j (lkinds a) d.
Proof. intros a c j d H. apply app_nth1. rewrite lkinds_len. exact H. Qed.

Lemma nth_lkinds_app2 : forall a c j d, nleaves a <= j ->
  nth j (lkinds a ++ lkinds c) d = nth (j - nleaves a) (lkinds c) d.
Proof. intros a c j d H. rewrite app_nth2 by (rewrite lkinds_len; exact H). rewrite lkinds_len. reflexivity. Qed.

(** A value that fits [t] has parts at the leaves of [s] within [comps s t]. *)
Lemma comps_fits : forall s t sg w C, fits sg w t -> comps s t = Some C ->
  exists cs, vcomps s w = Some cs /\
    forall j, j < nleaves s -> lok (nth j (lkinds s) (SL (BC 0))) (nth j cs VUnit) (beval sg (nth j C (BC 0))).
Proof.
  induction s as [b | a IHa c IHc | b | b e IHe]; simpl; intros t sg w C Hf H.
  - inversion H; subst. exists [w]. split; [reflexivity |].
    intros j Hj. destruct j; [| lia]. cbn [nth lok]. apply fits_flat. exact Hf.
  - destruct t as [| t1 t2 | |]; try discriminate.
    destruct (comps a t1) as [C1|] eqn:E1; [| discriminate].
    destruct (comps c t2) as [C2|] eqn:E2; [| discriminate].
    inversion H; subst. simpl in Hf. destruct w; try contradiction. destruct Hf as [F1 F2].
    destruct (IHa _ _ _ _ F1 E1) as [cs1 [V1 B1]].
    destruct (IHc _ _ _ _ F2 E2) as [cs2 [V2 B2]].
    exists (cs1 ++ cs2). rewrite V1, V2. split; [reflexivity |].
    pose proof (vcomps_len _ _ _ V1) as L1. pose proof (comps_len _ _ _ E1) as L1'.
    intros j Hj. destruct (Nat.lt_ge_cases j (nleaves a)).
    + rewrite nth_lkinds_app by exact H0. rewrite !app_nth1 by lia. apply B1. exact H0.
    + rewrite nth_lkinds_app2 by exact H0. rewrite !app_nth2 by lia. rewrite L1, L1'. apply B2. lia.
  - destruct t as [| | b' |]; try discriminate. inversion H; subst. exists [w]. split; [reflexivity |].
    intros j Hj. destruct j; [| lia]. cbn [nth lok]. exact Hf.
  - inversion H; subst. exists [w]. split; [reflexivity |].
    intros j Hj. destruct j; [| lia]. cbn [nth lok]. apply fits_flat. exact Hf.
Qed.

Lemma comps_self : forall s, comps s s = Some (leaves s).
Proof. induction s; simpl; auto. rewrite IHs1, IHs2. reflexivity. Qed.

(** The accumulator, with each leaf variable set to its part's measure. *)
Lemma fits_absh : forall s k sg v cs, vcomps s v = Some cs ->
  (forall j, j < nleaves s -> lok (nth j (lkinds s) (SL (BC 0))) (nth j cs VUnit) (sg (k + j))) -> fits sg v (absh s k).
Proof.
  induction s as [b | a IHa c IHc | b | b e IHe]; simpl; intros k sg v cs H B.
  - inversion H; subst. specialize (B 0 ltac:(lia)). cbn [nth lok] in B. rewrite Nat.add_0_r in B. exact B.
  - destruct v; try discriminate.
    destruct (vcomps a v1) as [cs1|] eqn:E1; [| discriminate].
    destruct (vcomps c v2) as [cs2|] eqn:E2; [| discriminate].
    inversion H; subst. pose proof (vcomps_len _ _ _ E1) as L1. split.
    + apply (IHa _ _ _ _ E1). intros j Hj. specialize (B j ltac:(lia)).
      rewrite nth_lkinds_app in B by exact Hj. rewrite app_nth1 in B by lia. exact B.
    + apply (IHc _ _ _ _ E2). intros j Hj. specialize (B (nleaves a + j) ltac:(lia)).
      rewrite nth_lkinds_app2 in B by lia. rewrite app_nth2 in B by lia. rewrite L1 in B.
      replace (nleaves a + j - nleaves a) with j in B by lia.
      rewrite Nat.add_assoc in B. exact B.
  - inversion H; subst. specialize (B 0 ltac:(lia)). cbn [nth lok] in B. rewrite Nat.add_0_r in B. exact B.
  - inversion H; subst. specialize (B 0 ltac:(lia)). cbn [nth lok] in B. rewrite Nat.add_0_r in B. exact B.
Qed.

Lemma absh_fresh : forall s k, sfresh (k + nleaves s) (absh s k) = true.
Proof.
  induction s as [b | a IHa c IHc | b | b e IHe]; simpl; intros k.
  - apply Nat.ltb_lt. lia.
  - rewrite andb_true_iff. split.
    + apply (sfresh_le _ (k + nleaves a)); [lia | apply IHa].
    + replace (k + (nleaves a + nleaves c)) with (k + nleaves a + nleaves c) by lia. apply IHc.
  - apply Nat.ltb_lt. lia.
  - apply Nat.ltb_lt. lia.
Qed.

(** A value whose parts are within [l] fits [fill s l]. *)
Lemma fill_fits : forall s sg v cs l, vcomps s v = Some cs ->
  (forall j, j < nleaves s -> lok (nth j (lkinds s) (SL (BC 0))) (nth j cs VUnit) (beval sg (nth j l (BC 0)))) ->
  fits sg v (fill s l).
Proof.
  induction s as [b | a IHa c IHc | b | b e IHe]; simpl; intros sg v cs l H B.
  - inversion H; subst. specialize (B 0 ltac:(lia)). exact B.
  - destruct v; try discriminate.
    destruct (vcomps a v1) as [cs1|] eqn:E1; [| discriminate].
    destruct (vcomps c v2) as [cs2|] eqn:E2; [| discriminate].
    inversion H; subst. pose proof (vcomps_len _ _ _ E1) as L1. split.
    + apply (IHa _ _ _ _ E1). intros j Hj. rewrite nth_firstn.
      replace (Nat.ltb j (nleaves a)) with true by (symmetry; apply Nat.ltb_lt; lia).
      specialize (B j ltac:(lia)). rewrite nth_lkinds_app in B by exact Hj. rewrite app_nth1 in B by lia. exact B.
    + apply (IHc _ _ _ _ E2). intros j Hj. rewrite nth_skipn.
      specialize (B (nleaves a + j) ltac:(lia)).
      rewrite nth_lkinds_app2 in B by lia. rewrite app_nth2 in B by lia. rewrite L1 in B.
      replace (nleaves a + j - nleaves a) with j in B by lia.
      exact B.
  - inversion H; subst. specialize (B 0 ltac:(lia)). exact B.
  - inversion H; subst. specialize (B 0 ltac:(lia)). exact B.
Qed.

Lemma fill_fresh : forall s n l, (forall j, bfresh n (nth j l (BC 0)) = true) -> sfresh n (fill s l) = true.
Proof.
  induction s as [b | a IHa c IHc | b | b e IHe]; simpl; intros n l H; [apply H | | apply H | apply H].
  rewrite andb_true_iff. split.
  - apply IHa. intro j. rewrite nth_firstn. destruct (Nat.ltb j (nleaves a)); auto.
  - apply IHc. intro j. rewrite nth_skipn. apply H.
Qed.

(** Substituting the accumulator's variables [n], [n + 1], ... by [F]. *)
Fixpoint msubst (n : nat) (F : list bexp) (p : bexp) : bexp :=
  match p with
  | BC k => BC k
  | BV i => if (Nat.leb n i && Nat.ltb i (n + List.length F))%bool then nth (i - n) F (BC 0) else BV i
  | BAdd a b => BAdd (msubst n F a) (msubst n F b)
  | BMul a b => BMul (msubst n F a) (msubst n F b)
  | BMax a b => BMax (msubst n F a) (msubst n F b)
  | BW a => BW (msubst n F a)
  | BDiv16 a => BDiv16 (msubst n F a)
  | BShowC a => BShowC (msubst n F a)
  end.

Definition aset (sg : nat -> nat) (n : nat) (ns : list nat) : nat -> nat :=
  fun i => if (Nat.leb n i && Nat.ltb i (n + List.length ns))%bool then nth (i - n) ns 0 else sg i.

Lemma msubst_eval : forall p n F sg, beval sg (msubst n F p) = beval (aset sg n (map (beval sg) F)) p.
Proof.
  induction p as [c|j|p1 IHp1 p2 IHp2|p1 IHp1 p2 IHp2|p1 IHp1 p2 IHp2|p1 IHp1|p1 IHp1|p1 IHp1]; cbn [msubst beval]; intros n F sg;
    try (rewrite IHp1; reflexivity); try (rewrite IHp1, IHp2; reflexivity); auto.
  unfold aset. rewrite length_map.
  destruct (Nat.leb n j && Nat.ltb j (n + List.length F))%bool; [| reflexivity].
  change 0 with (beval sg (BC 0)). rewrite map_nth. reflexivity.
Qed.

Lemma msubst_fresh : forall p n F, bfresh (n + List.length F) p = true ->
  (forall j, bfresh n (nth j F (BC 0)) = true) -> bfresh n (msubst n F p) = true.
Proof.
  induction p as [c|j|p1 IHp1 p2 IHp2|p1 IHp1 p2 IHp2|p1 IHp1 p2 IHp2|p1 IHp1|p1 IHp1|p1 IHp1]; simpl; intros n F Hp HF; auto;
    try (apply andb_true_iff in Hp as [H1 H2]; rewrite IHp1, IHp2 by auto; reflexivity).
  apply Nat.ltb_lt in Hp.
  destruct (Nat.leb n j) eqn:E1; destruct (Nat.ltb j (n + List.length F)) eqn:E2; simpl; auto;
    apply Nat.ltb_lt; [apply Nat.ltb_ge in E2 | apply Nat.leb_gt in E1 | apply Nat.leb_gt in E1]; lia.
Qed.

(** The growth of each part: [lin] for each leaf variable. *)
Fixpoint lins (n k : nat) (C : list bexp) : option (list bexp) :=
  match C with
  | [] => Some []
  | c :: C' => match lin (n + k) c, lins n (S k) C' with Some r, Some R => Some (r :: R) | _, _ => None end
  end.

Lemma lins_spec : forall C n k R, lins n k C = Some R ->
  List.length R = List.length C /\
  forall j, j < List.length C ->
    bment (n + k + j) (nth j R (BC 0)) = false /\
    forall sg, beval sg (nth j C (BC 0)) <= sg (n + k + j) + beval sg (nth j R (BC 0)).
Proof.
  induction C as [|c C IH]; simpl; intros n k R H.
  - inversion H; subst. split; [reflexivity | intros; lia].
  - destruct (lin (n + k) c) as [r|] eqn:E1; [| discriminate].
    destruct (lins n (S k) C) as [R'|] eqn:E2; [| discriminate].
    inversion H; subst. destruct (IH _ _ _ E2) as [L B]. simpl. split; [lia |].
    intros j Hj. destruct j as [|j].
    + simpl. rewrite Nat.add_0_r. apply lin_spec. exact E1.
    + simpl. replace (n + k + S j) with (n + S k + j) by lia. apply B. lia.
Qed.

Lemma lins_fresh : forall C n k m R, lins n k C = Some R ->
  (forall j, bfresh m (nth j C (BC 0)) = true) -> forall j, bfresh m (nth j R (BC 0)) = true.
Proof.
  induction C as [|c C IH]; simpl; intros n k m R H F j.
  - inversion H; subst. destruct j; reflexivity.
  - destruct (lin (n + k) c) as [r|] eqn:E1; [| discriminate].
    destruct (lins n (S k) C) as [R'|] eqn:E2; [| discriminate].
    inversion H; subst. destruct j as [|j].
    + simpl. eapply lin_fresh; [exact E1 | apply (F 0)].
    + simpl. eapply IH; [exact E2 | intro i; apply (F (S i))].
Qed.

(** The final bound of each part: its initial bound, plus, for each step, its
    growth with every part at its final bound. [fstep] maps candidate final
    bounds to the bounds they imply; the analysis iterates it and accepts a
    fixed point that mentions no accumulator variable. *)
Definition fstep (n : nat) (bl : bexp) (I R F : list bexp) : list bexp :=
  map (fun k => BAdd (nth k I (BC 0)) (BMul bl (msubst n F (nth k R (BC 0))))) (seq 0 (List.length I)).

Fixpoint iter (k : nat) (f : list bexp -> list bexp) (x : list bexp) : list bexp :=
  match k with O => x | S k' => iter k' f (f x) end.

Definition bexp_eq_dec : forall a b : bexp, {a = b} + {a <> b}.
Proof. decide equality; apply Nat.eq_dec. Defined.

(** Exact smart constructors. Constant arithmetic is deliberately capped
    before it is performed, including after extraction to machine naturals. *)
Definition simpl_limit : nat := 32767.
Definition badd_s (a b : bexp) : bexp :=
  match a, b with
  | BC 0, _ => b | _, BC 0 => a
  | BC x, BC y => if (Nat.leb x simpl_limit && Nat.leb y simpl_limit)%bool then BC (x + y) else BAdd a b
  | _, _ => BAdd a b
  end.
Definition bmul_s (a b : bexp) : bexp :=
  match a, b with
  | BC 0, _ | _, BC 0 => BC 0
  | BC 1, _ => b | _, BC 1 => a
  | BC x, BC y => if (Nat.leb x simpl_limit && Nat.leb y simpl_limit)%bool then BC (x * y) else BMul a b
  | _, _ => BMul a b
  end.
(** A maximum already containing a bound absorbs it. This is especially
    useful when an accumulator keeps either its old value or a replacement:
    the invariant must stop growing syntactically as well as numerically. *)
Fixpoint bmax_has (a b : bexp) : bool :=
  if bexp_eq_dec a b then true else
  match a, b with
  | BC 0, _ => true
  | BC x, BC y => Nat.leb x y
  | _, BMax l r => bmax_has a l || bmax_has a r
  | _, _ => false
  end.
Lemma bmax_has_le : forall b a sg, bmax_has a b = true -> beval sg a <= beval sg b.
Proof.
  induction b; intros a sg H; cbn [bmax_has] in H;
    (destruct (bexp_eq_dec a _) as [->|]; [lia|]).
  all: destruct a as [[|ka]|ia|a1 a2|a1 a2|a1 a2|a|a|a]; cbn [beval] in *; try discriminate; try lia.
  all: try (apply Nat.leb_le in H; lia).
  all: apply orb_true_iff in H as [H|H]; [specialize (IHb1 _ sg H)|specialize (IHb2 _ sg H)]; cbn [beval] in *; lia.
Qed.
Definition bmax_s (a b : bexp) : bexp :=
  if bmax_has a b then b else if bmax_has b a then a else BMax a b.
Definition bword_s (a : bexp) : bexp := match a with BC k => BC (wds k) | _ => BW a end.
Lemma bword_s_eval : forall a sg, beval sg (bword_s a) = wds (beval sg a).
Proof. intros a sg. destruct a; reflexivity. Qed.
Lemma bword_s_fresh : forall a n, bfresh n a = true -> bfresh n (bword_s a) = true.
Proof. intros a n H. destruct a; cbn [bword_s bfresh] in *; auto. Qed.
Definition bdiv16_s (a : bexp) : bexp := match a with BC k => BC (k / 16) | _ => BDiv16 a end.
Lemma bdiv16_s_eval : forall a sg, beval sg (bdiv16_s a) = beval sg a / 16.
Proof. intros a sg. destruct a; reflexivity. Qed.
Lemma bdiv16_s_fresh : forall a n, bfresh n a = true -> bfresh n (bdiv16_s a) = true.
Proof. intros a n H. destruct a; cbn [bdiv16_s bfresh] in *; auto. Qed.
Definition bshowc_s (a : bexp) : bexp :=
  match a with BC k => if Nat.leb k simpl_limit then BC (show_cost k) else BShowC a | _ => BShowC a end.
Lemma bshowc_s_eval : forall a sg, beval sg (bshowc_s a) = show_cost (beval sg a).
Proof. intros a sg. destruct a; cbn [bshowc_s]; [destruct (Nat.leb k simpl_limit) | ..]; reflexivity. Qed.
Lemma bshowc_s_fresh : forall a n, bfresh n a = true -> bfresh n (bshowc_s a) = true.
Proof. intros a n H. destruct a; cbn [bshowc_s bfresh] in *; [destruct (Nat.leb k simpl_limit) | ..]; auto. Qed.

Lemma badd_s_eval : forall a b sg, beval sg (badd_s a b) = beval sg a + beval sg b.
Proof.
  intros a b sg. destruct a, b; cbn [badd_s]; try reflexivity;
    repeat match goal with |- context [match ?x with 0 => _ | S _ => _ end] => destruct x end;
    repeat match goal with |- context [if ?x then _ else _] => destruct x end; cbn [beval]; lia.
Qed.
Lemma bmul_s_eval : forall a b sg, beval sg (bmul_s a b) = beval sg a * beval sg b.
Proof.
  intros a b sg. destruct a, b; cbn [bmul_s]; try reflexivity;
    repeat match goal with |- context [match ?x with 0 => _ | S _ => _ end] => destruct x end;
    repeat match goal with |- context [if ?x then _ else _] => destruct x end; cbn [beval]; lia.
Qed.
Lemma bmax_s_eval : forall a b sg, beval sg (bmax_s a b) = Nat.max (beval sg a) (beval sg b).
Proof.
  intros a b sg. unfold bmax_s. destruct (bmax_has a b) eqn:H.
  - pose proof (bmax_has_le b a sg H). lia.
  - destruct (bmax_has b a) eqn:H'; [pose proof (bmax_has_le a b sg H'); lia | reflexivity].
Qed.

Lemma badd_s_fresh : forall a b n, bfresh n a = true -> bfresh n b = true -> bfresh n (badd_s a b) = true.
Proof.
  intros a b n A B. destruct a, b; cbn [badd_s];
    repeat match goal with |- context [match ?x with 0 => _ | S _ => _ end] => destruct x end;
    repeat match goal with |- context [if ?x then _ else _] => destruct x end; cbn [bfresh] in *; rewrite ?A, ?B; reflexivity.
Qed.
Lemma bmul_s_fresh : forall a b n, bfresh n a = true -> bfresh n b = true -> bfresh n (bmul_s a b) = true.
Proof.
  intros a b n A B. destruct a, b; cbn [bmul_s];
    repeat match goal with |- context [match ?x with 0 => _ | S _ => _ end] => destruct x end;
    repeat match goal with |- context [if ?x then _ else _] => destruct x end; cbn [bfresh] in *; rewrite ?A, ?B; reflexivity.
Qed.
Lemma bmax_s_fresh : forall a b n, bfresh n a = true -> bfresh n b = true -> bfresh n (bmax_s a b) = true.
Proof.
  intros a b n A B. unfold bmax_s. destruct (bmax_has a b); [exact B |].
  destruct (bmax_has b a); [exact A |]. cbn [bfresh]. rewrite A, B. reflexivity.
Qed.

Fixpoint bsimpl (b : bexp) : bexp :=
  match b with
  | BC _ | BV _ => b
  | BAdd a c => badd_s (bsimpl a) (bsimpl c)
  | BMul a c => bmul_s (bsimpl a) (bsimpl c)
  | BMax a c => bmax_s (bsimpl a) (bsimpl c)
  | BW a => bword_s (bsimpl a)
  | BDiv16 a => bdiv16_s (bsimpl a)
  | BShowC a => bshowc_s (bsimpl a)
  end.
Lemma bsimpl_eval : forall b sg, beval sg (bsimpl b) = beval sg b.
Proof.
  induction b; intro sg; cbn [bsimpl]; rewrite ?badd_s_eval, ?bmul_s_eval, ?bmax_s_eval, ?bword_s_eval, ?bdiv16_s_eval, ?bshowc_s_eval;
    cbn [beval]; rewrite ?IHb, ?IHb1, ?IHb2; reflexivity.
Qed.
Lemma bsimpl_fresh : forall b n, bfresh n b = true -> bfresh n (bsimpl b) = true.
Proof.
  induction b; intros n H; cbn [bsimpl bfresh] in *; auto using bword_s_fresh, bdiv16_s_fresh, bshowc_s_fresh;
    apply andb_true_iff in H as [A B]; auto using badd_s_fresh, bmul_s_fresh, bmax_s_fresh.
Qed.

Fixpoint ssimpl (s : shape) : shape :=
  match s with
  | SL b => SL (bsimpl b) | SN b => SN (bsimpl b)
  | SP a b => SP (ssimpl a) (ssimpl b)
  | SV b e => SV (bsimpl b) (ssimpl e)
  end.
Lemma ssimpl_fits : forall s v sg, fits sg v s -> fits sg v (ssimpl s).
Proof.
  induction s; intros v sg H; cbn [ssimpl fits] in *; rewrite ?bsimpl_eval; auto.
  - destruct v; try contradiction. destruct H. split; auto.
  - destruct (vlist v); [| contradiction]. destruct H as [Hl Hh]. split; auto.
Qed.
Lemma ssimpl_fresh : forall s n, sfresh n s = true -> sfresh n (ssimpl s) = true.
Proof.
  induction s; intros n H; cbn [ssimpl sfresh] in *; try (apply bsimpl_fresh, H);
    apply andb_true_iff in H as [A B]; rewrite andb_true_iff; auto using bsimpl_fresh.
Qed.

Definition bexps_eqb (a b : list bexp) : bool :=
  if list_eq_dec bexp_eq_dec a b then true else false.

Definition fcheck (n : nat) (bl : bexp) (I R F : list bexp) : bool :=
  forallb (bfresh n) F && bexps_eqb F (fstep n bl I R F).

Lemma fcheck_spec : forall n bl I R F, fcheck n bl I R F = true ->
  List.length F = List.length I /\
  (forall j, bfresh n (nth j F (BC 0)) = true) /\
  forall j, j < List.length I ->
    nth j F (BC 0) = BAdd (nth j I (BC 0)) (BMul bl (msubst n F (nth j R (BC 0)))).
Proof.
  intros n bl I R F H. unfold fcheck in H. apply andb_true_iff in H as [H1 H2].
  unfold bexps_eqb in H2. destruct (list_eq_dec bexp_eq_dec F (fstep n bl I R F)) as [E|]; [| discriminate].
  assert (L : List.length F = List.length I) by (rewrite E; unfold fstep; rewrite length_map, length_seq; reflexivity).
  split; [exact L |]. split.
  - intro j. destruct (Nat.lt_ge_cases j (List.length F)) as [Hlt | Hge].
    + rewrite forallb_forall in H1. apply H1. apply nth_In. exact Hlt.
    + rewrite nth_overflow by lia. reflexivity.
  - intros j Hj. rewrite E at 1.
    set (f := fun k => BAdd (nth k I (BC 0)) (BMul bl (msubst n F (nth k R (BC 0))))).
    assert (Hn : forall d d', nth j (map f (seq 0 (List.length I))) d = nth j (map f (seq 0 (List.length I))) d')
      by (intros; apply nth_indep; rewrite length_map, length_seq; exact Hj).
    unfold fstep. fold f. rewrite (Hn (BC 0) (f 0)).
    rewrite map_nth, seq_nth by exact Hj. reflexivity.
Qed.

(** The shapes of an operation's result: integers keep a magnitude where they can. *)
(** A successful string operation excludes the value's one-unit tag. Only
    subtract from a known constant; symbolic bounds keep a safe fallback. *)
Definition payload_bound (b : bexp) : bexp := bpred (bsimpl b).
Lemma payload_bound_le : forall b sg, beval sg b <= S (beval sg (payload_bound b)).
Proof.
  intros b sg. unfold payload_bound. rewrite <- bsimpl_eval. apply bpred_le.
Qed.
Lemma payload_bound_fresh : forall b n, bfresh n b = true -> bfresh n (payload_bound b) = true.
Proof. intros b n H. unfold payload_bound. apply bpred_fresh, bsimpl_fresh, H. Qed.

Lemma chars_value_list : forall l,
  vlist (chars_val l) = Some (map (fun c => VStr (String c EmptyString)) l).
Proof.
  induction l as [|c l IH]; cbn [chars_val vlist map]; [reflexivity |].
  rewrite IH. reflexivity.
Qed.

Lemma strs_of_vlist : forall v l, strs_of v = Some l -> vlist v = Some (map VStr l).
Proof.
  induction v; intros l H; cbn [strs_of] in H; try discriminate.
  - injection H as <-. reflexivity.
  - destruct v1; try discriminate. destruct (strs_of v2) as [ls|] eqn:E; [| discriminate].
    injection H as <-. cbn [vlist map]. rewrite (IHv2 _ eq_refl). reflexivity.
Qed.
Lemma strings_sum_bound : forall l k, (forall s, In s l -> String.length s <= k) ->
  list_sum (map String.length l) <= List.length l * k.
Proof.
  induction l as [|s l IH]; intros k H; [cbn; lia |].
  specialize (IH k (fun s Hs => H s (or_intror Hs))). pose proof (H s (or_introl eq_refl)).
  change (String.length s + list_sum (map String.length l) <= S (List.length l) * k). nia.
Qed.
Lemma join_shape_fits : forall v l sg nl e,
  fits sg v (SV nl e) -> strs_of v = Some l ->
  vsize (VStr (String.concat "" l)) <= beval sg (BAdd (BC 1) (BMul nl (payload_bound (flat e)))).
Proof.
  intros v l sg nl e H E. cbn [fits] in H. rewrite (strs_of_vlist v l E) in H.
  destruct H as [L F]. rewrite length_map in L.
  assert (K : forall s, In s l -> String.length s <= beval sg (payload_bound (flat e))).
  { intros s Hs. pose proof (fits_flat _ _ _ (F (VStr s) (in_map VStr l s Hs))) as Fs.
    pose proof (payload_bound_le (flat e) sg). cbn [vsize] in Fs. lia. }
  pose proof (strings_sum_bound _ _ K). cbn [vsize beval]. rewrite concat_len.
  pose proof (Nat.mul_le_mono_r _ _ (beval sg (payload_bound (flat e))) L). lia.
Qed.

Lemma chars_value_shape : forall l sg b,
  List.length l <= beval sg b -> fits sg (chars_val l) (SV b (SL (BC 2))).
Proof.
  intros l sg b H. cbn [fits]. rewrite chars_value_list.
  split; [rewrite length_map; exact H |].
  intros h Hin. apply in_map_iff in Hin as [c [<- _]].
  cbn [fits vsize beval String.length]. lia.
Qed.

Definition ushape (o : unop) (sa : shape) : shape :=
  match o with
  | ONeg => match sa with SN m => SN m | _ => SL (usize o (flat sa)) end
  | OStrLen | OCharLen => SN (payload_bound (flat sa))
  | OChars => SV (payload_bound (flat sa)) (SL (BC 2))
  | OJoin => match sa with
             | SV nl e => SL (BAdd (BC 1) (BMul nl (payload_bound (flat e))))
             | _ => SL (usize o (flat sa))
             end
  | _ => SL (usize o (flat sa))
  end.

Definition bshape (o : binop) (sa sd : shape) : shape :=
  match o, sa, sd with
  | OAdd, SN a, SN d | OSub, SN a, SN d => SN (BAdd a d)
  | ODiv, SN a, SN d => SN a
  | OMod, SN a, SN d => SN (BMax a d)
  | OMul, SN a, SN d => SN (BMul a d)
  | _, _, _ => SL (bsize o (flat sa) (flat sd))
  end.

Lemma ushape_fits : forall o va sa w sg, uok o = true -> fits sg va sa -> eval_unop o va = Some w -> fits sg w (ushape o sa).
Proof.
  intros o va sa w sg Hu Hf He. pose proof (fits_flat _ _ _ Hf) as F.
  destruct (unop_le o va (flat sa) sg Hu F) as [_ So].
  destruct o; cbn [ushape]; try (apply So; exact He).
  - destruct sa as [b | a c | b | b e]; try (apply So; exact He).
    destruct va; try contradiction. cbn in He. injection He as <-. cbn [fits] in *. rewrite Z.abs_opp. exact Hf.
  - destruct va; try discriminate. cbn in He. injection He as <-. cbn [fits]. cbn [vsize] in F.
    pose proof (payload_bound_le (flat sa) sg). rewrite Z.abs_eq by lia. lia.
  - destruct sa as [b|a c|b|nl e]; try (apply So; exact He).
    cbn [eval_unop] in He. destruct (strs_of va) as [l|] eqn:El; [| discriminate]. injection He as <-.
    apply (join_shape_fits va l sg nl e Hf El).
  - destruct va; try discriminate. cbn in He. injection He as <-.
    apply chars_value_shape. rewrite length_list_ascii. cbn [vsize] in F. pose proof (payload_bound_le (flat sa) sg). lia.
  - destruct va; try discriminate. cbn in He. injection He as <-. cbn [fits]. cbn [vsize] in F.
    pose proof (char_count_le s). pose proof (payload_bound_le (flat sa) sg). rewrite Z.abs_eq by lia. lia.
Qed.

Lemma bshape_fits : forall o va vd sa sd w sg, bok o = true -> fits sg va sa -> fits sg vd sd -> eval_binop o va vd = Some w ->
  fits sg w (bshape o sa sd).
Proof.
  intros o va vd sa sd w sg Hb Ha Hd He.
  destruct (binop_le o va vd (flat sa) (flat sd) sg Hb (fits_flat _ _ _ Ha) (fits_flat _ _ _ Hd)) as [_ So].
  assert (Hsl : fits sg w (SL (bsize o (flat sa) (flat sd)))) by (apply So; exact He).
  destruct o; destruct sa as [a1 | a1 a2 | a1 | a1 a2]; destruct sd as [d1 | d1 d2 | d1 | d1 d2]; cbn [bshape]; try exact Hsl;
    destruct va; try contradiction; destruct vd; try contradiction; cbn in He; injection He as <-; cbn [fits beval] in *.
  - pose proof (Z.abs_triangle z z0). lia.
  - pose proof (Z.abs_triangle z (- z0)). rewrite Z.abs_opp in H. lia.
  - rewrite Z.abs_mul, Nat2Z.inj_mul. apply Z.mul_le_mono_nonneg; [apply Z.abs_nonneg | exact Ha | apply Z.abs_nonneg | exact Hd].
  - pose proof (div_abs_left z z0). lia.
  - pose proof (mod_abs_max z z0). rewrite Nat2Z.inj_max. lia.
Qed.

(** A fold whose accumulator starts with shape [s0]: each of its leaves
    grows, per step, by an amount that does not depend on itself ([lins]),
    and what grows linearly in the element's size adds up to at most the
    list's size ([ldsplit]); the final bounds must not depend on one another
    in a circle ([fcheck]). The steps' costs add up to at most their part
    that does not depend on the element for each step, and their part that
    does at the list's size ([sdec]). [eb] is the body's analysis. *)
Definition fold_try (n : nat) (G : list (string * shape)) (sl : shape) (cl : bexp) (s0 : shape) (ci : bexp)
    (x acc : string) (eb : nat -> list (string * shape) -> option (shape * bexp)) : option (shape * bexp) :=
  let m := nleaves s0 in
  let bl := flat sl in
  match eb (S (n + m)) ((x, SL (BV (n + m))) :: (acc, absh s0 n) :: G) with
  | Some (sb, cb) =>
      match comps s0 sb with
      | Some C =>
          match lins n 0 C with
          | Some R =>
              let D := map (fun r => BAdd (fst (ldsplit (n + m) bl r)) (snd (ldsplit (n + m) bl r))) R in
              let I := leaves s0 in
              let F := iter (S m) (fstep n bl I D) I in
              if fcheck n bl I D F then
                Some (fill s0 F,
                      BAdd (BC 2) (BAdd cl (BAdd ci (BAdd (BMul bl (BAdd (BC 1) (msubst n F (fst (sdec (n + m) cb)))))
                        (msubst n F (bsubst (n + m) bl (snd (sdec (n + m) cb))))))))
              else None
          | None => None
          end
      | None => None
      end
  | None => None
  end.

(** A fold over a list of at most [nl] elements of shape [e]: the element has
    shape [e], each leaf of the accumulator grows by an amount that does not
    depend on itself ([lins]), at most [nl] times. *)
Definition fold_v (n : nat) (G : list (string * shape)) (nl : bexp) (e : shape) (cl : bexp) (s0 : shape) (ci : bexp)
    (x acc : string) (eb : nat -> list (string * shape) -> option (shape * bexp)) : option (shape * bexp) :=
  let m := nleaves s0 in
  match eb (n + m) ((x, e) :: (acc, absh s0 n) :: G) with
  | Some (sb, cb) =>
      match comps s0 sb with
      | Some C =>
          match lins n 0 C with
          | Some R =>
              let I := leaves s0 in
              let F := iter (S m) (fstep n nl I R) I in
              if fcheck n nl I R F then
                Some (fill s0 F, BAdd (BC 2) (BAdd cl (BAdd ci (BMul nl (BAdd (BC 1) (msubst n F cb))))))
              else None
          | None => None
          end
      | None => None
      end
  | None => None
  end.

Definition splain (e : shape) : bool := match e with SL _ => true | _ => false end.

(** Try an inductive invariant before allowing per-step growth. Unlike the
    linear solver, replacement and maxima need not accumulate once per item.
    The candidate is only a heuristic: the fresh fixed-point check is the
    certificate, and failure falls back to the existing growth analysis. *)
Definition istep (n : nat) (I C F : list bexp) : list bexp :=
  map (fun k => bsimpl (BMax (nth k I (BC 0)) (msubst n F (nth k C (BC 0))))) (seq 0 (List.length I)).
Definition icheck (n : nat) (I C F : list bexp) : bool :=
  forallb (bfresh n) F && bexps_eqb F (istep n I C F).

Lemma icheck_spec : forall n I C F, icheck n I C F = true ->
  List.length F = List.length I /\
  (forall j, bfresh n (nth j F (BC 0)) = true) /\
  forall j sg, j < List.length I ->
    beval sg (nth j I (BC 0)) <= beval sg (nth j F (BC 0)) /\
    beval sg (msubst n F (nth j C (BC 0))) <= beval sg (nth j F (BC 0)).
Proof.
  intros n I C F H. unfold icheck in H. apply andb_true_iff in H as [H1 H2].
  unfold bexps_eqb in H2. destruct (list_eq_dec bexp_eq_dec F (istep n I C F)) as [E|]; [| discriminate].
  assert (L : List.length F = List.length I) by (rewrite E; unfold istep; rewrite length_map, length_seq; reflexivity).
  split; [exact L |]. split.
  - intro j. destruct (Nat.lt_ge_cases j (List.length F)) as [Hlt | Hge].
    + rewrite forallb_forall in H1. apply H1. apply nth_In. exact Hlt.
    + rewrite nth_overflow by lia. reflexivity.
  - intros j sg Hj.
    assert (EF : nth j F (BC 0) = bsimpl (BMax (nth j I (BC 0)) (msubst n F (nth j C (BC 0))))).
    { rewrite E at 1. unfold istep.
      set (f := fun k => bsimpl (BMax (nth k I (BC 0)) (msubst n F (nth k C (BC 0))))).
      rewrite (nth_indep _ (BC 0) (f 0)) by (rewrite length_map, length_seq; exact Hj).
      rewrite map_nth, seq_nth by exact Hj. reflexivity. }
    rewrite EF, bsimpl_eval. cbn [beval]. lia.
Qed.

Definition fold_fixed (n : nat) (G : list (string * shape)) (nl : bexp) (e : shape) (cl : bexp) (s0 : shape) (ci : bexp)
    (x acc : string) (eb : nat -> list (string * shape) -> option (shape * bexp)) : option (shape * bexp) :=
  let m := nleaves s0 in
  match eb (n + m) ((x, e) :: (acc, absh s0 n) :: G) with
  | Some (sb, cb) =>
      match comps s0 sb with
      | Some C =>
          let I := leaves s0 in
          let F := iter (S m) (istep n I C) I in
          if icheck n I C F then
            Some (fill s0 F, BAdd (BC 2) (BAdd cl (BAdd ci (BMul nl (BAdd (BC 1) (msubst n F cb))))))
          else None
      | None => None
      end
  | None => None
  end.

(** A pure sharing boundary: extraction may reuse identical body analyses
    while trying different accumulator certificates. *)
Definition memo_eb (eb : nat -> list (string * shape) -> option (shape * bexp)) := eb.

Definition collecting (x acc : string) (body : expr) : bool :=
  match body with
  | ECons _ (EVar a) => String.eqb acc a && negb (String.eqb acc x)
  | _ => false
  end.
Definition empty_shape (s : shape) : bool := match s with SV (BC 0) _ => true | _ => false end.
Definition fold_collect (n : nat) (G : list (string * shape)) (nl : bexp) (e : shape) (cl : bexp) (s0 : shape) (ci : bexp)
    (x acc : string) (body : expr) (eb : nat -> list (string * shape) -> option (shape * bexp)) : option (shape * bexp) :=
  if collecting x acc body && empty_shape s0 then
    match eb (S n) ((x, e) :: (acc, SL (BV n)) :: G) with
    | Some (sb, cb) =>
        match lin n (flat sb) with
        | Some r => if bfresh n r then
            let h := payload_bound r in
            let total := BAdd (BC 1) (BMul nl (BAdd (BC 1) h)) in
            Some (SV nl (SL h), BAdd (BC 2) (BAdd cl (BAdd ci (BMul nl (BAdd (BC 1) (bsubst n total cb))))))
          else None
        | None => None
        end
    | None => None
    end
  else None.

Definition shape_eq_dec : forall a b : shape, {a = b} + {a <> b}.
Proof. decide equality; apply bexp_eq_dec. Defined.

(** A list accumulator keeps its element shape and grows in cardinality.
    One trial supplies an element-shape candidate; a second analysis checks
    that candidate inductively. Neither trial is trusted without the check. *)
Definition fold_list (n : nat) (G : list (string * shape)) (nl : bexp) (e : shape) (cl : bexp) (s0 : shape) (ci : bexp)
    (x acc : string) (eb : nat -> list (string * shape) -> option (shape * bexp)) : option (shape * bexp) :=
  match s0 with
  | SV n0 e0 =>
    match eb n ((x,e) :: (acc,s0) :: G) with
    | Some (SV _ trial, _) =>
      let ec := ssimpl (if bzero n0 then trial else join e0 trial) in
      if bfresh n n0 && sfresh n ec then
        match eb (S n) ((x,e) :: (acc,SV (BV n) ec) :: G) with
        | Some (SV nb er, cb) =>
          if shape_eq_dec (ssimpl (join ec er)) ec then
            match lin n nb with
            | Some r => if bfresh n r then
                let total := BAdd n0 (BMul nl r) in
                Some (SV total ec, BAdd (BC 2) (BAdd cl (BAdd ci (BMul nl (BAdd (BC 1) (bsubst n total cb))))))
              else None
            | None => None
            end
          else None
        | _ => None
        end
      else None
    | _ => None
    end
  | _ => None
  end.

Definition fold_fallback (n : nat) (G : list (string * shape)) (sl : shape) (cl : bexp) (s0 : shape) (ci : bexp)
    (x acc : string) (eb : nat -> list (string * shape) -> option (shape * bexp)) : option (shape * bexp) :=
  match fold_try n G sl cl (desn s0) ci x acc eb with
  | Some r => Some r
  | None => fold_try n G sl cl (SL (flat s0)) ci x acc eb
  end.

(** A fold: over a list whose elements' shape says more than their size,
    with that shape; otherwise with its size, amortized ([fold_try]); with
    integers at the accumulator's leaves first, then only sizes. *)
Definition fold_all (n : nat) (G : list (string * shape)) (sl : shape) (cl : bexp) (s0 : shape) (ci : bexp)
    (x acc : string) (body : expr) (eb : nat -> list (string * shape) -> option (shape * bexp)) : option (shape * bexp) :=
  let eb := memo_eb eb in
  match match sl with
        | SV nl e => match fold_list n G nl e cl s0 ci x acc eb with
                     | Some r => Some r
                     | None => match fold_collect n G nl e cl s0 ci x acc body eb with
                     | Some r => Some r
                     | None => match fold_fixed n G nl e cl s0 ci x acc eb with
                     | Some r => Some r
                     | None => match fold_v n G nl e cl s0 ci x acc eb with
                       | Some r => Some r
                       | None => fold_v n G nl e cl (desn s0) ci x acc eb
                       end
                     end
                     end
                     end
        | _ => None
        end with
  | Some r => Some r
  | None => match fold_try n G sl cl s0 ci x acc eb with Some r => Some r | None => fold_fallback n G sl cl s0 ci x acc eb end
  end.

(** ** The analysis

    [ebound n G e]: the shape of [e]'s value and a bound on its cost, with
    [G] the shape of each variable's value; every variable in [G] is below
    [n]. A fold's accumulator gets variables [n], [n + 1], ... for the parts
    of its initial value; each part may grow at each step by an amount that
    does not depend on itself ([lins]), and the parts' final bounds must not
    depend on one another in a circle ([fcheck]). *)

(** Preserve the element shape of the standard enumeration fold. This is
    a result-shape refinement only; its cost still comes from the proved
    general fold analysis. Names are checked to prevent variable capture. *)
Definition bound_expr_eq_dec : forall a b : expr, {a = b} + {a <> b}.
Proof.
  decide equality; first [apply value_eq_dec | apply ty_eq_dec | apply string_dec | decide equality].
Defined.
Definition bound_enum_step (x a : string) : expr :=
  EPair (EBin OSub (EFst (EVar a)) (EConst (VInt 1) TInt))
    (ECons (EPair (EFst (EVar a)) (EVar x)) (ESnd (EVar a))).
Definition enum_refine (sl si : shape) (i : expr) (x acc : string) (body : expr) (s : shape) : shape :=
  match sl, si, i with
  | SV nl e, SP (SN initial) _, EPair _ (ENil _) =>
      if negb (String.eqb x acc) then
        if bound_expr_eq_dec body (bound_enum_step x acc) then
          SP (SN (BAdd initial nl)) (SV nl (SP (SN (BAdd initial nl)) e))
        else s
      else s
  | _, _, _ => s
  end.

Lemma enum_refine_fresh : forall sl si i x acc body s n,
  sfresh n sl = true -> sfresh n si = true -> sfresh n s = true ->
  sfresh n (enum_refine sl si i x acc body s) = true.
Proof.
  intros sl si i x acc body s n Hl Hi Hs.
  destruct sl as [b|a b|b|nl e]; cbn [enum_refine]; try exact Hs.
  destruct si as [b|s1 s2|b|b f]; cbn [enum_refine]; try exact Hs.
  destruct s1 as [b|a b|initial|b f]; cbn [enum_refine]; try exact Hs.
  destruct i; cbn [enum_refine]; try exact Hs.
  destruct i2; cbn [enum_refine]; try exact Hs.
  destruct (negb (String.eqb x acc)); [| exact Hs].
  destruct (bound_expr_eq_dec body (bound_enum_step x acc)); [| exact Hs].
  cbn [sfresh bfresh] in *. repeat rewrite andb_true_iff in *. intuition.
Qed.

Fixpoint ebound (n : nat) (G : list (string * shape)) (e : expr) : option (shape * bexp) :=
  match e with
  | EVar x => match lookup G x with Some p => Some (p, BC 1) | None => None end
  | EConst v _ => Some (shape_of v, BC 1)
  | EUn o a =>
      match ebound n G a with
      | Some (sa, ca) => if uok o then Some (ushape o sa, BAdd (BC 1) (BAdd ca (ucost o (flat sa)))) else None
      | None => None
      end
  | EBin o a d =>
      match ebound n G a, ebound n G d with
      | Some (sa, ca), Some (sd, cd) =>
          if bok o then
            Some (bshape o sa sd,
                  BAdd (BC 1) (BAdd ca (BAdd cd (bcost o (flat sa) (flat sd)))))
          else None
      | _, _ => None
      end
  | EPair a d =>
      match ebound n G a, ebound n G d with
      | Some (sa, ca), Some (sd, cd) => Some (SP sa sd, BAdd (BC 1) (BAdd ca cd))
      | _, _ => None
      end
  | ECons a d =>
      match ebound n G a, ebound n G d with
      | Some (sa, ca), Some (sd, cd) => Some (cshape sa sd, BAdd (BC 1) (BAdd ca cd))
      | _, _ => None
      end
  | EFst a => match ebound n G a with Some (sa, ca) => Some (sfst sa, BAdd (BC 1) ca) | None => None end
  | ESnd a => match ebound n G a with Some (sa, ca) => Some (ssnd sa, BAdd (BC 1) ca) | None => None end
  | EInl _ a | EInr _ a =>
      match ebound n G a with
      | Some (sa, ca) => Some (SL (BAdd (BC 1) (flat sa)), BAdd (BC 1) ca)
      | None => None
      end
  | ECase a x l y r =>
      match ebound n G a with
      | Some (sa, ca) =>
          match ebound n ((x, SL (flat sa)) :: G) l, ebound n ((y, SL (flat sa)) :: G) r with
          | Some (sl, cl), Some (sr, cr) => Some (join sl sr, BAdd (BC 1) (BAdd ca (BMax cl cr)))
          | _, _ => None
          end
      | None => None
      end
  | EIf c a d =>
      match ebound n G c, ebound n G a, ebound n G d with
      | Some (sc, cc), Some (sa, ca), Some (sd, cd) => Some (join sa sd, BAdd (BC 1) (BAdd cc (BMax ca cd)))
      | _, _, _ => None
      end
  | ELet x a d =>
      match ebound n G a with
      | Some (sa, ca) =>
          match ebound n ((x, sa) :: G) d with
          | Some (sd, cd) => Some (sd, BAdd (BC 1) (BAdd ca cd))
          | None => None
          end
      | None => None
      end
  | ENil _ => Some (SV (BC 0) (SL (BC 0)), BC 1)
  | EFold l i x acc body =>
      match ebound n G l, ebound n G i with
      | Some (sl, cl), Some (si, ci) =>
          match fold_all n G sl cl si ci x acc body (fun n' G' => ebound n' G' body) with
          | Some (s, c) => Some (ssimpl (enum_refine sl si i x acc body s), bsimpl c)
          | None => None
          end
      | _, _ => None
      end
  end.

(** ** Soundness *)

Definition envb (G : list (string * shape)) (E : env) (sg : nat -> nat) : Prop :=
  forall x p, lookup G x = Some p -> exists v, lookup E x = Some v /\ fits sg v p.

Definition gfresh (n : nat) (G : list (string * shape)) : Prop :=
  forall x p, In (x, p) G -> sfresh n p = true.

Lemma envb_cons : forall G E sg x p v,
  envb G E sg -> fits sg v p -> envb ((x, p) :: G) ((x, v) :: E) sg.
Proof.
  intros G E sg x p v HE Hv y q Hy. simpl in *.
  destruct (String.eqb y x); [inversion Hy; subst; eauto | eauto].
Qed.

Lemma gfresh_cons : forall n G x p, gfresh n G -> sfresh n p = true -> gfresh n ((x, p) :: G).
Proof. intros n G x p HG Hp y q [H|H]; [inversion H; subst; auto | eauto]. Qed.

Lemma gfresh_le : forall n m G, n <= m -> gfresh n G -> gfresh m G.
Proof. intros n m G Hle HG x p H. eapply sfresh_le; eauto. Qed.

Lemma lookup_in : forall A (G : list (string * A)) x p, lookup G x = Some p -> In (x, p) G.
Proof.
  induction G as [|[y q] G IH]; simpl; intros x p H; [discriminate |].
  destruct (String.eqb x y) eqn:E.
  - apply String.eqb_eq in E. inversion H; subst. auto.
  - right. auto.
Qed.

Lemma envb_agree : forall n G E sg sg', gfresh n G -> (forall i, i < n -> sg i = sg' i) ->
  envb G E sg -> envb G E sg'.
Proof.
  intros n G E sg sg' HG Hs HE x p Hx. destruct (HE x p Hx) as [v [Hl Hf]].
  exists v. split; auto. eapply fits_agree; [| exact Hs | exact Hf]. eapply HG. apply lookup_in. eauto.
Qed.

Lemma aset_below : forall sg n ns i, i < n -> aset sg n ns i = sg i.
Proof.
  intros sg n ns i H. unfold aset.
  replace (Nat.leb n i) with false by (symmetry; apply Nat.leb_gt; lia). reflexivity.
Qed.

Lemma aset_at : forall sg n ns j, j < List.length ns -> aset sg n ns (n + j) = nth j ns 0.
Proof.
  intros sg n ns j H. unfold aset.
  replace (Nat.leb n (n + j)) with true by (symmetry; apply Nat.leb_le; lia).
  replace (Nat.ltb (n + j) (n + List.length ns)) with true by (symmetry; apply Nat.ltb_lt; lia).
  simpl. f_equal. lia.
Qed.

Lemma aset_le : forall sg n ns ns', List.length ns = List.length ns' ->
  (forall j, j < List.length ns -> nth j ns 0 <= nth j ns' 0) ->
  forall i, aset sg n ns i <= aset sg n ns' i.
Proof.
  intros sg n ns ns' L H i. unfold aset. rewrite L.
  destruct (Nat.leb n i && Nat.ltb i (n + List.length ns'))%bool eqn:E; [| lia].
  apply andb_true_iff in E as [E1 E2]. apply Nat.leb_le in E1. apply Nat.ltb_lt in E2.
  apply H. lia.
Qed.

Lemma nth_map_vsize : forall cs j, j < List.length cs -> nth j (map vsize cs) 0 = vsize (nth j cs VUnit).
Proof.
  intros cs j H. rewrite (nth_indep _ _ (vsize VUnit)) by (rewrite length_map; exact H).
  apply map_nth.
Qed.

Lemma nth_map_beval : forall sg F j, nth j (map (beval sg) F) 0 = beval sg (nth j F (BC 0)).
Proof. intros. change 0 with (beval sg (BC 0)). apply map_nth. Qed.

Lemma usize_fresh : forall o n s, bfresh n s = true -> bfresh n (usize o s) = true.
Proof. intros o n s H. destruct o; simpl; rewrite ?H, ?(bpred_fresh _ _ H); reflexivity. Qed.

Lemma ucost_fresh : forall o n s, bfresh n s = true -> bfresh n (ucost o s) = true.
Proof. intros o n s H. destruct o; simpl; rewrite ?H, ?(bpred_fresh _ _ H); reflexivity. Qed.

Lemma bsize_fresh : forall o n s1 s2, bfresh n s1 = true -> bfresh n s2 = true -> bfresh n (bsize o s1 s2) = true.
Proof. intros o n s1 s2 H1 H2. destruct o; simpl; rewrite ?H1, ?H2; reflexivity. Qed.

Lemma bcost_fresh : forall o n s1 s2, bfresh n s1 = true -> bfresh n s2 = true -> bfresh n (bcost o s1 s2) = true.
Proof. intros o n s1 s2 H1 H2. destruct o; simpl; rewrite ?H1, ?H2; reflexivity. Qed.

Lemma leaves_fresh : forall s n j, sfresh n s = true -> bfresh n (nth j (leaves s) (BC 0)) = true.
Proof.
  induction s as [b | a IHa c IHc | b | b e IHe]; simpl; intros n j H.
  - destruct j as [|[|j]]; simpl; auto.
  - apply andb_true_iff in H as [H1 H2]. destruct (Nat.lt_ge_cases j (List.length (leaves a))).
    + rewrite app_nth1 by lia. auto.
    + rewrite app_nth2 by lia. auto.
  - destruct j as [|[|j]]; simpl; auto.
  - destruct j as [|j]; cbn [nth]; [apply (flat_fresh (SV b e)); exact H | destruct j; reflexivity].
Qed.

Lemma comps_fresh : forall s t n C, comps s t = Some C -> sfresh n t = true ->
  forall j, bfresh n (nth j C (BC 0)) = true.
Proof.
  induction s as [b | a IHa c IHc | b | b e IHe]; simpl; intros t n C H F j.
  - inversion H; subst. destruct j as [|[|j]]; simpl; auto using flat_fresh.
  - destruct t as [| t1 t2 | |]; try discriminate. simpl in F. apply andb_true_iff in F as [F1 F2].
    destruct (comps a t1) as [C1|] eqn:E1; [| discriminate].
    destruct (comps c t2) as [C2|] eqn:E2; [| discriminate].
    inversion H; subst. destruct (Nat.lt_ge_cases j (List.length C1)).
    + rewrite app_nth1 by lia. eapply IHa; eauto.
    + rewrite app_nth2 by lia. eapply IHc; eauto.
  - destruct t as [| | b' |]; try discriminate. inversion H; subst. cbn [sfresh] in F.
    destruct j as [|[|j]]; simpl; auto.
  - inversion H; subst. destruct j as [|[|j]]; simpl; auto using flat_fresh.
Qed.

Lemma ushape_fresh : forall o sa n, sfresh n sa = true -> sfresh n (ushape o sa) = true.
Proof.
  intros o sa n H. destruct o; cbn [ushape]; try (cbn [sfresh]; apply usize_fresh, flat_fresh, H);
    try (cbn [sfresh]; apply payload_bound_fresh, flat_fresh, H);
    try (cbn [sfresh bfresh]; rewrite (payload_bound_fresh _ _ (flat_fresh _ _ H)); reflexivity).
  - destruct sa; cbn [sfresh] in *; [apply usize_fresh, flat_fresh, H | apply usize_fresh, flat_fresh, H | exact H | apply usize_fresh, flat_fresh, H].
  - destruct sa; cbn [sfresh] in *; try (apply usize_fresh, flat_fresh, H).
    apply andb_true_iff in H as [Hb He]. cbn [bfresh]. rewrite Hb, (payload_bound_fresh _ _ (flat_fresh _ _ He)). reflexivity.
Qed.

Lemma bshape_fresh : forall o sa sd n, sfresh n sa = true -> sfresh n sd = true -> sfresh n (bshape o sa sd) = true.
Proof.
  intros o sa sd n H1 H2.
  destruct o, sa, sd; cbn [bshape];
    first [ exact H1 | cbn [sfresh]; apply bsize_fresh; apply flat_fresh; assumption
          | cbn [sfresh bfresh] in *; rewrite H1, H2; reflexivity ].
Qed.

Ltac fresh_fin :=
  simpl; repeat rewrite andb_true_iff; repeat split;
  auto using usize_fresh, ucost_fresh, bsize_fresh, bcost_fresh, flat_fresh, sfresh_join,
             sfresh_fst, sfresh_snd, sfresh_shape_of, ushape_fresh, bshape_fresh.

Lemma fold_list_fresh : forall n G nl e cl s0 ci x acc eb s c,
  fold_list n G nl e cl s0 ci x acc eb = Some (s,c) -> gfresh n G -> bfresh n nl = true -> sfresh n e = true ->
  bfresh n cl = true -> bfresh n ci = true ->
  (forall n' G' s' c', eb n' G' = Some (s',c') -> gfresh n' G' -> sfresh n' s' = true /\ bfresh n' c' = true) ->
  sfresh n s = true /\ bfresh n c = true.
Proof.
  intros n G nl e cl s0 ci x acc eb s c Hb HG Fnl Fe Fcl Fci Heb. unfold fold_list in Hb.
  destruct s0 as [b|a b|b|n0 e0]; try discriminate.
  destruct (eb n ((x,e)::(acc,SV n0 e0)::G)) as [[st ct]|]; [| discriminate]. destruct st as [b|a b|b|nt trial]; try discriminate.
  set (ec := ssimpl (if bzero n0 then trial else join e0 trial)) in *.
  destruct (bfresh n n0 && sfresh n ec)%bool eqn:F0; [| discriminate]. apply andb_true_iff in F0 as [Fn0 Fec].
  destruct (eb (S n) ((x,e)::(acc,SV (BV n) ec)::G)) as [[st cb]|] eqn:Eb; [| discriminate]. destruct st as [b|a b|b|nb er]; try discriminate.
  destruct (shape_eq_dec (ssimpl (join ec er)) ec); [| discriminate].
  destruct (lin n nb) as [r|]; [| discriminate]. destruct (bfresh n r) eqn:Fr; [| discriminate]. injection Hb as <- <-.
  assert (HG' : gfresh (S n) ((x,e)::(acc,SV (BV n) ec)::G)).
  { apply gfresh_cons; [apply gfresh_cons |].
    - apply (gfresh_le n); [lia | exact HG].
    - cbn [sfresh bfresh]. rewrite (sfresh_le ec n (S n) ltac:(lia) Fec). apply andb_true_iff. split; [apply Nat.ltb_lt; lia | reflexivity].
    - apply (sfresh_le _ n); [lia | exact Fe]. }
  destruct (Heb _ _ _ _ Eb HG') as [_ Fc].
  assert (Ft : bfresh n (BAdd n0 (BMul nl r)) = true) by (cbn [bfresh]; rewrite Fn0,Fnl,Fr; reflexivity).
  split; [cbn [sfresh]; rewrite Ft,Fec; reflexivity |].
  cbn [bfresh]. rewrite Fcl,Fci,Fnl. cbn [andb]. apply bfresh_subst; assumption.
Qed.

Lemma fold_collect_fresh : forall n G nl e cl s0 ci x acc body eb s c,
  fold_collect n G nl e cl s0 ci x acc body eb = Some (s, c) -> gfresh n G -> bfresh n nl = true -> sfresh n e = true ->
  bfresh n cl = true -> bfresh n ci = true ->
  (forall n' G' s' c', eb n' G' = Some (s', c') -> gfresh n' G' -> sfresh n' s' = true /\ bfresh n' c' = true) ->
  sfresh n s = true /\ bfresh n c = true.
Proof.
  intros n G nl e cl s0 ci x acc body eb s c Hb HG Fnl Fe Fcl Fci Heb.
  unfold fold_collect in Hb. destruct (collecting x acc body && empty_shape s0)%bool; [| discriminate].
  destruct (eb (S n) ((x, e) :: (acc, SL (BV n)) :: G)) as [[sb cb]|] eqn:Hbd; [| discriminate].
  destruct (lin n (flat sb)) as [r|] eqn:Hr; [| discriminate].
  destruct (bfresh n r) eqn:Fr; [| discriminate]. injection Hb as <- <-.
  assert (HG' : gfresh (S n) ((x, e) :: (acc, SL (BV n)) :: G)).
  { apply gfresh_cons; [apply gfresh_cons |].
    - apply (gfresh_le n); [lia | exact HG].
    - cbn [sfresh bfresh]. apply Nat.ltb_lt. lia.
    - apply (sfresh_le _ n); [lia | exact Fe]. }
  pose proof (payload_bound_fresh _ _ Fr) as Fh.
  destruct (Heb _ _ _ _ Hbd HG') as [_ Fc].
  split; [cbn [sfresh]; rewrite Fnl, Fh; reflexivity |].
  cbn [bfresh]. rewrite Fcl, Fci, Fnl. cbn [andb]. apply bfresh_subst; [exact Fc |].
  cbn [bfresh]. rewrite Fnl, Fh. reflexivity.
Qed.

Lemma fold_fixed_fresh : forall n G nl e cl s0 ci x acc eb s c,
  fold_fixed n G nl e cl s0 ci x acc eb = Some (s, c) -> gfresh n G -> bfresh n nl = true -> sfresh n e = true ->
  bfresh n cl = true -> bfresh n ci = true ->
  (forall n' G' s' c', eb n' G' = Some (s', c') -> gfresh n' G' -> sfresh n' s' = true /\ bfresh n' c' = true) ->
  sfresh n s = true /\ bfresh n c = true.
Proof.
  intros n G nl e cl s0 ci x acc eb s c Hb HG Fnl Fe Fcl Fci Heb. unfold fold_fixed in Hb. cbv zeta in Hb.
  set (m := nleaves s0) in *.
  assert (HG' : gfresh (n + m) ((x, e) :: (acc, absh s0 n) :: G)).
  { apply gfresh_cons; [apply gfresh_cons |].
    - apply (gfresh_le n); [lia | auto].
    - apply absh_fresh.
    - apply (sfresh_le _ n); [lia | exact Fe]. }
  destruct (eb (n + m) ((x, e) :: (acc, absh s0 n) :: G)) as [[sb cb]|] eqn:Hbd; [| discriminate].
  destruct (comps s0 sb) as [C|] eqn:HC; [| discriminate].
  match type of Hb with context [icheck ?a ?b ?c ?d] => destruct (icheck a b c d) eqn:HF end; [| discriminate].
  injection Hb as <- <-.
  destruct (icheck_spec _ _ _ _ HF) as [LF [FF EF]].
  destruct (Heb _ _ _ _ Hbd HG') as [Fsb Fcb].
  split; [apply fill_fresh; exact FF |].
  cbn [bfresh]. rewrite Fcl, Fci, Fnl. cbn [andb]. apply msubst_fresh; [| exact FF].
  match goal with |- bfresh (n + Datatypes.length ?X) _ = true =>
    replace (Datatypes.length X) with m; [exact Fcb | symmetry; etransitivity; [exact LF | apply leaves_len]] end.
Qed.

Lemma fold_v_fresh : forall n G nl e cl s0 ci x acc eb s c,
  fold_v n G nl e cl s0 ci x acc eb = Some (s, c) -> gfresh n G -> bfresh n nl = true -> sfresh n e = true ->
  bfresh n cl = true -> bfresh n ci = true ->
  (forall n' G' s' c', eb n' G' = Some (s', c') -> gfresh n' G' -> sfresh n' s' = true /\ bfresh n' c' = true) ->
  sfresh n s = true /\ bfresh n c = true.
Proof.
  intros n G nl e cl s0 ci x acc eb s c Hb HG Fnl Fe Fcl Fci Heb. unfold fold_v in Hb. cbv zeta in Hb.
  set (m := nleaves s0) in *.
  assert (HG' : gfresh (n + m) ((x, e) :: (acc, absh s0 n) :: G)).
  { apply gfresh_cons; [apply gfresh_cons |].
    - apply (gfresh_le n); [lia | auto].
    - apply absh_fresh.
    - apply (sfresh_le _ n); [lia | exact Fe]. }
  destruct (eb (n + m) ((x, e) :: (acc, absh s0 n) :: G)) as [[sb cb]|] eqn:Hbd; [| discriminate].
  destruct (comps s0 sb) as [C|] eqn:HC; [| discriminate].
  destruct (lins n 0 C) as [R|] eqn:HR; [| discriminate].
  match type of Hb with
  | context [fcheck ?a ?b ?c ?d ?e] => destruct (fcheck a b c d e) eqn:HF
  end; [| discriminate].
  injection Hb as <- <-.
  match type of HF with fcheck _ _ _ _ ?f = true => set (F := f) in * end.
  destruct (fcheck_spec _ _ _ _ _ HF) as [LF [FF EF]].
  destruct (Heb _ _ _ _ Hbd HG') as [Fsb Fcb].
  split; [apply fill_fresh; exact FF |].
  cbn [bfresh]. rewrite Fcl, Fci, Fnl. cbn [andb]. apply msubst_fresh; [| exact FF]. match goal with |- bfresh (n + Datatypes.length ?X) _ = true => replace (Datatypes.length X) with m; [exact Fcb | symmetry; etransitivity; [exact LF | apply leaves_len]] end.
Qed.

Lemma fold_try_fresh : forall n G sl cl s0 ci x acc eb s c,
  fold_try n G sl cl s0 ci x acc eb = Some (s, c) -> gfresh n G -> sfresh n sl = true ->
  bfresh n cl = true -> bfresh n ci = true ->
  (forall n' G' s' c', eb n' G' = Some (s', c') -> gfresh n' G' -> sfresh n' s' = true /\ bfresh n' c' = true) ->
  sfresh n s = true /\ bfresh n c = true.
Proof.
  intros n G sl cl s0 ci x acc eb s c Hb HG Fsl Fcl Fci Heb. unfold fold_try in Hb. cbv zeta in Hb.
  set (m := nleaves s0) in *.
  assert (HG' : gfresh (S (n + m)) ((x, SL (BV (n + m))) :: (acc, absh s0 n) :: G)).
  { apply gfresh_cons; [apply gfresh_cons |].
    - apply (gfresh_le n); [lia | auto].
    - apply (sfresh_le _ (n + m)); [lia | apply absh_fresh].
    - cbn [sfresh bfresh]. apply Nat.ltb_lt. lia. }
  assert (Fbl : bfresh (n + m) (flat sl) = true) by (apply (bfresh_le _ n); [lia | apply flat_fresh; auto]).
  destruct (eb (S (n + m)) ((x, SL (BV (n + m))) :: (acc, absh s0 n) :: G)) as [[sb cb]|] eqn:Hbd; [| discriminate].
  destruct (comps s0 sb) as [C|] eqn:HC; [| discriminate].
  destruct (lins n 0 C) as [R|] eqn:HR; [| discriminate].
  match type of Hb with
  | context [fcheck ?a ?b ?c ?d ?e] => destruct (fcheck a b c d e) eqn:HF
  end; [| discriminate].
  injection Hb as <- <-.
  match type of HF with fcheck _ _ _ _ ?f = true => set (F := f) in * end.
  destruct (fcheck_spec _ _ _ _ _ HF) as [LF [FF EF]].
  destruct (Heb _ _ _ _ Hbd HG') as [Fsb Fcb].
  destruct (sdec_fresh cb (n + m) (S (n + m)) Fcb) as [Fa0 Fg0].
  destruct (sdec_spec cb (n + m)) as [Na _].
  assert (Fa : bfresh (n + m) (fst (sdec (n + m) cb)) = true) by (apply bfresh_drop; assumption).
  assert (Fx : bfresh (n + m) (bsubst (n + m) (flat sl) (snd (sdec (n + m) cb))) = true) by (apply bfresh_subst; assumption).
  split.
  - apply fill_fresh. exact FF.
  - assert (Hm : forall p, bfresh (n + m) p = true -> bfresh n (msubst n F p) = true).
    { intros p Hp. apply msubst_fresh; [| exact FF]. rewrite LF, leaves_len. fold m. exact Hp. }
    cbn [bfresh]. rewrite Fcl, Fci, (flat_fresh _ _ Fsl). cbn [andb]. apply andb_true_iff. split; apply Hm; assumption.
Qed.

Lemma fold_fallback_fresh : forall n G sl cl s0 ci x acc eb s c,
  fold_fallback n G sl cl s0 ci x acc eb = Some (s, c) -> gfresh n G -> sfresh n sl = true ->
  bfresh n cl = true -> bfresh n ci = true ->
  (forall n' G' s' c', eb n' G' = Some (s', c') -> gfresh n' G' -> sfresh n' s' = true /\ bfresh n' c' = true) ->
  sfresh n s = true /\ bfresh n c = true.
Proof.
  intros n G sl cl s0 ci x acc eb s c H HG Fsl Fcl Fci Heb. unfold fold_fallback in H.
  destruct (fold_try n G sl cl (desn s0) ci x acc eb) as [[s' c']|] eqn:T.
  - injection H as <- <-. eapply fold_try_fresh; eauto.
  - eapply fold_try_fresh; eauto.
Qed.

Lemma ebound_fresh : forall e n G s c, ebound n G e = Some (s, c) -> gfresh n G ->
  sfresh n s = true /\ bfresh n c = true.
Proof.
  induction e as [x | v t | o a IHa | o a IHa d IHd | a IHa d IHd | a IHa | a IHa
                 | tr a IHa | tl a IHa | a IHa x l IHl y r IHr | c0 IHc a IHa d IHd
                 | x a IHa d IHd | t | h IHh tl IHtl | l IHl i IHi x acc body IHbody];
    intros n G s c Hb HG; simpl in Hb.
  - destruct (lookup G x) as [p|] eqn:L; inversion Hb; subst.
    split; [apply (HG x); apply lookup_in; exact L | reflexivity].
  - inversion Hb; subst. split; [apply sfresh_shape_of | reflexivity].
  - destruct (ebound n G a) as [[sa ca]|] eqn:Ha; [| discriminate].
    inversion Hb; subst.
    destruct (IHa _ _ _ _ Ha HG). fresh_fin.
  - destruct (ebound n G a) as [[sa ca]|] eqn:Ha; [| discriminate].
    destruct (ebound n G d) as [[sd cd]|] eqn:Hd; [| discriminate].
    destruct (bok o); inversion Hb; subst.
    destruct (IHa _ _ _ _ Ha HG). destruct (IHd _ _ _ _ Hd HG). fresh_fin.
  - destruct (ebound n G a) as [[sa ca]|] eqn:Ha; [| discriminate].
    destruct (ebound n G d) as [[sd cd]|] eqn:Hd; inversion Hb; subst.
    destruct (IHa _ _ _ _ Ha HG). destruct (IHd _ _ _ _ Hd HG). fresh_fin.
  - destruct (ebound n G a) as [[sa ca]|] eqn:Ha; inversion Hb; subst.
    destruct (IHa _ _ _ _ Ha HG). fresh_fin.
  - destruct (ebound n G a) as [[sa ca]|] eqn:Ha; inversion Hb; subst.
    destruct (IHa _ _ _ _ Ha HG). fresh_fin.
  - destruct (ebound n G a) as [[sa ca]|] eqn:Ha; inversion Hb; subst.
    destruct (IHa _ _ _ _ Ha HG). fresh_fin.
  - destruct (ebound n G a) as [[sa ca]|] eqn:Ha; inversion Hb; subst.
    destruct (IHa _ _ _ _ Ha HG). fresh_fin.
  - destruct (ebound n G a) as [[sa ca]|] eqn:Ha; [| discriminate].
    destruct (IHa _ _ _ _ Ha HG) as [Fa Fca].
    assert (Fx : sfresh n (SL (flat sa)) = true) by (simpl; apply flat_fresh; exact Fa).
    destruct (ebound n ((x, SL (flat sa)) :: G) l) as [[sl cl]|] eqn:Hl; [| discriminate].
    destruct (ebound n ((y, SL (flat sa)) :: G) r) as [[sr cr]|] eqn:Hr; inversion Hb; subst.
    destruct (IHl _ _ _ _ Hl (gfresh_cons _ _ _ _ HG Fx)).
    destruct (IHr _ _ _ _ Hr (gfresh_cons _ _ _ _ HG Fx)). fresh_fin.
  - destruct (ebound n G c0) as [[sc cc]|] eqn:Hc; [| discriminate].
    destruct (ebound n G a) as [[sa ca]|] eqn:Ha; [| discriminate].
    destruct (ebound n G d) as [[sd cd]|] eqn:Hd; inversion Hb; subst.
    destruct (IHc _ _ _ _ Hc HG). destruct (IHa _ _ _ _ Ha HG). destruct (IHd _ _ _ _ Hd HG). fresh_fin.
  - destruct (ebound n G a) as [[sa ca]|] eqn:Ha; [| discriminate].
    destruct (IHa _ _ _ _ Ha HG) as [Fa Fca].
    destruct (ebound n ((x, sa) :: G) d) as [[sd cd]|] eqn:Hd; inversion Hb; subst.
    destruct (IHd _ _ _ _ Hd (gfresh_cons _ _ _ _ HG Fa)). fresh_fin.
  - inversion Hb; subst. split; reflexivity.
  - destruct (ebound n G h) as [[sa ca]|] eqn:Ha; [| discriminate].
    destruct (ebound n G tl) as [[sd cd]|] eqn:Hd; inversion Hb; subst.
    destruct (IHh _ _ _ _ Ha HG) as [Fa Fca]. destruct (IHtl _ _ _ _ Hd HG) as [Fd Fcd].
    split; [apply cshape_fresh; assumption | cbn [bfresh]; rewrite Fca, Fcd; reflexivity].
  - destruct (ebound n G l) as [[sl cl]|] eqn:Hl; [| discriminate].
    destruct (ebound n G i) as [[si ci]|] eqn:Hi; [| discriminate].
    destruct (IHl _ _ _ _ Hl HG) as [Fsl Fcl]. destruct (IHi _ _ _ _ Hi HG) as [Fsi Fci].
    destruct (fold_all n G sl cl si ci x acc body (fun n' G' => ebound n' G' body)) as [[sb cb]|] eqn:HB; [| discriminate].
    injection Hb as <- <-.
    enough (sfresh n sb = true /\ bfresh n cb = true) as [Fs Fc].
    { split; [apply ssimpl_fresh, enum_refine_fresh; assumption | apply bsimpl_fresh, Fc]. }
    rename HB into Hb. unfold fold_all, memo_eb in Hb.
    assert (Old : fold_try n G sl cl si ci x acc (fun n' G' => ebound n' G' body) = Some (sb, cb) \/
                  fold_fallback n G sl cl si ci x acc (fun n' G' => ebound n' G' body) = Some (sb, cb) ->
                  sfresh n sb = true /\ bfresh n cb = true).
    { intros [T | T].
      - exact (fold_try_fresh _ _ _ _ _ _ _ _ _ _ _ T HG Fsl Fcl Fci IHbody).
      - exact (fold_fallback_fresh _ _ _ _ _ _ _ _ _ _ _ T HG Fsl Fcl Fci IHbody). }
    destruct sl as [b | s1 s2 | b | nl e];
      [ (cbv beta iota in Hb; match type of Hb with context [fold_try n G ?sl0 cl si ci x acc ?eb0] =>
             destruct (fold_try n G sl0 cl si ci x acc eb0) as [[s1' c1']|] eqn:T1 end; cbv beta iota in Hb;
           [injection Hb as <- <-; apply Old; left; first [exact T1 | reflexivity] | apply Old; right; exact Hb]) .. | ].
    cbn [sfresh] in Fsl. pose proof Fsl as Fsl'. apply andb_true_iff in Fsl' as [Fnl Fe].
    cbv beta iota in Hb.
    destruct (fold_list n G nl e cl si ci x acc (fun n' G' => ebound n' G' body)) as [[sf cf]|] eqn:VL.
    { injection Hb as <- <-. exact (fold_list_fresh _ _ _ _ _ _ _ _ _ _ _ _ VL HG Fnl Fe Fcl Fci IHbody). }
    destruct (fold_collect n G nl e cl si ci x acc body (fun n' G' => ebound n' G' body)) as [[sf cf]|] eqn:VC.
    { injection Hb as <- <-. exact (fold_collect_fresh _ _ _ _ _ _ _ _ _ _ _ _ _ VC HG Fnl Fe Fcl Fci IHbody). }
    destruct (fold_fixed n G nl e cl si ci x acc (fun n' G' => ebound n' G' body)) as [[sf cf]|] eqn:VF.
    { injection Hb as <- <-. exact (fold_fixed_fresh _ _ _ _ _ _ _ _ _ _ _ _ VF HG Fnl Fe Fcl Fci IHbody). }
    destruct (fold_v n G nl e cl si ci x acc (fun n' G' => ebound n' G' body)) as [[s1' c1']|] eqn:V1.
      { injection Hb as <- <-. exact (fold_v_fresh _ _ _ _ _ _ _ _ _ _ _ _ V1 HG Fnl Fe Fcl Fci IHbody). }
      destruct (fold_v n G nl e cl (desn si) ci x acc (fun n' G' => ebound n' G' body)) as [[s1' c1']|] eqn:V2.
      { injection Hb as <- <-. exact (fold_v_fresh _ _ _ _ _ _ _ _ _ _ _ _ V2 HG Fnl Fe Fcl Fci IHbody). }
      destruct (fold_try n G (SV nl e) cl si ci x acc (fun n' G' => ebound n' G' body)) as [[s1' c1']|] eqn:T1; cbv beta iota in Hb;
        [injection Hb as <- <-; apply Old; left; first [exact T1 | reflexivity] | apply Old; right; exact Hb].
Qed.

Fixpoint vlen (v : value) : nat := match v with VCons _ t => S (vlen t) | _ => 0 end.

Lemma vlen_lt : forall v, vlen v < vsize v.
Proof. induction v; simpl; lia. Qed.

(** The sizes of a list's elements, added up. *)
Fixpoint esum (v : value) : nat := match v with VCons h t => vsize h + esum t | _ => 0 end.

Lemma vlen_esum : forall v, vlen v + esum v < vsize v.
Proof. induction v; simpl; lia. Qed.

(** A fold whose steps cost [CA + CX] times the element's size each, and
    keep an invariant [P] of the steps taken and the elements' sizes. *)
Lemma fold_inv2 : forall ev evo vi (P : nat -> nat -> value -> Prop) SL CA CX,
  P 0 0 vi ->
  (forall t s h va, vsize h <= SL -> t < SL -> s < SL -> P t s va ->
     costs_le (ev h va) (evo h va) (CA + CX * vsize h) /\ (forall w, evo h va = Some w -> P (S t) (s + vsize h) w)) ->
  forall vl, vsize vl <= SL ->
  costs_le (fold_b ev vi vl) (fold_o evo vi vl) (1 + vsize vl * (1 + CA + CX)) /\
  (forall w, fold_o evo vi vl = Some w -> P (vlen vl) (esum vl) w).
Proof.
  intros ev evo vi P SL CA CX H0 Hev.
  induction vl as [| | | | | | | | h _ t IHt]; intros Hl; cbn [fold_b fold_o vlen esum];
    try (split; [eapply le_weaken; [bstep; bstep | cbn [vsize]; lia] | intros w Hw; discriminate]; fail).
  - split; [eapply le_weaken; [bstep; bstep | cbn [vsize]; lia] | intros w Hw; inversion Hw; subst; exact H0].
  - cbn [vsize] in Hl. pose proof (vsize_pos h). pose proof (vlen_esum t).
    destruct (IHt ltac:(lia)) as [Ct St].
    destruct (fold_o evo vi t) as [va|] eqn:Et; try rewrite Et in Ct.
    + specialize (St va eq_refl).
      destruct (Hev (vlen t) (esum t) h va ltac:(lia) ltac:(lia) ltac:(lia) St) as [Cb Sb].
      split.
      * eapply le_weaken; [bstep; eapply rbind_some_le; [exact Ct | exact Cb] | cbn [vsize]; nia].
      * intros w Hw. specialize (Sb w Hw). replace (vsize h + esum t) with (esum t + vsize h) by lia. exact Sb.
    + split.
      * eapply le_weaken; [bstep; apply rbind_none_le; exact Ct | cbn [vsize]; nia].
      * intros w Hw; discriminate.
Qed.

(** A fold whose steps cost [CA] plus [G] of the element's size each, with
    [G] superadditive. *)
Lemma fold_inv3 : forall ev evo vi (P : nat -> nat -> value -> Prop) SL CA (G : nat -> nat),
  (forall a b, G a + G b <= G (a + b)) ->
  P 0 0 vi ->
  (forall t s h va, vsize h <= SL -> t < SL -> s < SL -> P t s va ->
     costs_le (ev h va) (evo h va) (CA + G (vsize h)) /\ (forall w, evo h va = Some w -> P (S t) (s + vsize h) w)) ->
  forall vl, vsize vl <= SL ->
  costs_le (fold_b ev vi vl) (fold_o evo vi vl) (1 + vsize vl * (1 + CA) + G (esum vl)) /\
  (forall w, fold_o evo vi vl = Some w -> P (vlen vl) (esum vl) w).
Proof.
  intros ev evo vi P SL CA G HG H0 Hev.
  induction vl as [| | | | | | | | h _ t IHt]; intros Hl; cbn [fold_b fold_o vlen esum];
    try (split; [eapply le_weaken; [bstep; bstep | cbn [vsize]; lia] | intros w Hw; discriminate]; fail).
  - split; [eapply le_weaken; [bstep; bstep | cbn [vsize]; lia] | intros w Hw; inversion Hw; subst; exact H0].
  - cbn [vsize] in Hl. pose proof (vsize_pos h). pose proof (vlen_esum t). pose proof (HG (vsize h) (esum t)) as Gs.
    destruct (IHt ltac:(lia)) as [Ct St].
    destruct (fold_o evo vi t) as [va|] eqn:Et; try rewrite Et in Ct.
    + specialize (St va eq_refl).
      destruct (Hev (vlen t) (esum t) h va ltac:(lia) ltac:(lia) ltac:(lia) St) as [Cb Sb].
      split.
      * eapply le_weaken; [bstep; eapply rbind_some_le; [exact Ct | exact Cb] | cbn [vsize]; nia].
      * intros w Hw. specialize (Sb w Hw). replace (vsize h + esum t) with (esum t + vsize h) by lia. exact Sb.
    + split.
      * eapply le_weaken; [bstep; apply rbind_none_le; exact Ct | cbn [vsize]; nia].
      * intros w Hw; discriminate.
Qed.

(** A fold over a list of at most [NL] elements, each with [Q]. *)
Lemma fold_invn : forall ev evo vi (P : nat -> value -> Prop) (Q : value -> Prop) NL CB,
  P 0 vi ->
  (forall t h va, Q h -> t < NL -> P t va -> costs_le (ev h va) (evo h va) CB /\ (forall w, evo h va = Some w -> P (S t) w)) ->
  forall vl l, vlist vl = Some l -> (forall h, In h l -> Q h) -> length l <= NL ->
  costs_le (fold_b ev vi vl) (fold_o evo vi vl) (1 + length l * (1 + CB)) /\
  (forall w, fold_o evo vi vl = Some w -> P (length l) w).
Proof.
  intros ev evo vi P Q NL CB H0 Hev.
  induction vl as [| | | | | | | | h _ t IHt]; intros l El HQ Hl; cbn [vlist] in El; try discriminate.
  - injection El as <-. cbn [fold_b fold_o length].
    split; [eapply le_weaken; [bstep; bstep | lia] | intros w Hw; inversion Hw; subst; exact H0].
  - destruct (vlist t) as [l'|] eqn:Et; cbn [option_map] in El; [| discriminate]. injection El as <-.
    cbn [length] in Hl. destruct (IHt l' eq_refl (fun h0 H => HQ h0 (or_intror H)) ltac:(lia)) as [Ct St].
    cbn [fold_b fold_o length].
    destruct (fold_o evo vi t) as [va|] eqn:Eo; try rewrite Eo in Ct.
    + specialize (St va eq_refl). destruct (Hev (length l') h va (HQ h (or_introl eq_refl)) ltac:(lia) St) as [Cb Sb].
      split; [eapply le_weaken; [bstep; eapply rbind_some_le; [exact Ct | exact Cb] | nia] | exact Sb].
    + split; [eapply le_weaken; [bstep; apply rbind_none_le; exact Ct | nia] | intros w Hw; discriminate].
Qed.

(** A fold whose body keeps an invariant [P] step by step. *)
Lemma fold_inv : forall ev evo vi (P : nat -> value -> Prop) SL CB,
  P 0 vi ->
  (forall t h va, vsize h <= SL -> t < SL -> P t va ->
     costs_le (ev h va) (evo h va) CB /\ (forall w, evo h va = Some w -> P (S t) w)) ->
  forall vl, vsize vl <= SL ->
  costs_le (fold_b ev vi vl) (fold_o evo vi vl) (1 + vsize vl * (1 + CB)) /\
  (forall w, fold_o evo vi vl = Some w -> P (vlen vl) w).
Proof.
  intros ev evo vi P SL CB H0 Hev.
  induction vl as [| | | | | | | | h _ t IHt]; intros Hl; cbn [fold_b fold_o vlen];
    try (split; [eapply le_weaken; [bstep; bstep | cbn [vsize]; lia] | intros w Hw; discriminate]; fail).
  - split; [eapply le_weaken; [bstep; bstep | cbn [vsize]; lia] | intros w Hw; inversion Hw; subst; exact H0].
  - cbn [vsize] in Hl. pose proof (vsize_pos h). pose proof (vlen_lt t).
    destruct (IHt ltac:(lia)) as [Ct St].
    destruct (fold_o evo vi t) as [va|] eqn:Et; try rewrite Et in Ct.
    + specialize (St va eq_refl).
      destruct (Hev (vlen t) h va ltac:(lia) ltac:(lia) St) as [Cb Sb].
      split.
      * eapply le_weaken; [bstep; eapply rbind_some_le; [exact Ct | exact Cb] | cbn [vsize]; nia].
      * exact Sb.
    + split.
      * eapply le_weaken; [bstep; apply rbind_none_le; exact Ct | cbn [vsize]; nia].
      * intros w Hw; discriminate.
Qed.

Ltac nosome := let w := fresh "w" in let H := fresh "H" in intros w H; discriminate H.

Lemma fold_try_sound : forall n G sl cl s0 ci x acc body s c l i,
  fold_try n G sl cl s0 ci x acc (fun n' G' => ebound n' G' body) = Some (s, c) -> gfresh n G -> sfresh n sl = true ->
  (forall n' G' s' c', ebound n' G' body = Some (s', c') -> gfresh n' G' -> forall E sg, envb G' E sg ->
     costs_le (eval_b E body) (eval E body) (beval sg c') /\ (forall v, eval E body = Some v -> fits sg v s')) ->
  forall E sg, envb G E sg ->
  costs_le (eval_b E l) (eval E l) (beval sg cl) -> (forall v, eval E l = Some v -> fits sg v sl) ->
  costs_le (eval_b E i) (eval E i) (beval sg ci) -> (forall v, eval E i = Some v -> fits sg v s0) ->
  costs_le (eval_b E (EFold l i x acc body)) (eval E (EFold l i x acc body)) (beval sg c) /\
  (forall v, eval E (EFold l i x acc body) = Some v -> fits sg v s).
Proof.
  intros n G sl cl s0 ci x acc body s c l i Hb HG Fsl IHbody E sg HE Cl Sl Ci Si. unfold fold_try in Hb. cbv zeta in Hb.
  set (m := nleaves s0) in *.
  set (bl := flat sl) in *.
  destruct (ebound (S (n + m)) ((x, SL (BV (n + m))) :: (acc, absh s0 n) :: G) body) as [[sb cb]|] eqn:Hbd;
    [| discriminate].
  destruct (comps s0 sb) as [C|] eqn:HC; [| discriminate].
  destruct (lins n 0 C) as [R|] eqn:HR; [| discriminate].
  set (D := map (fun r => BAdd (fst (ldsplit (n + m) bl r)) (snd (ldsplit (n + m) bl r))) R) in *.
  match type of Hb with
  | context [fcheck ?a ?b ?c ?d ?e] => destruct (fcheck a b c d e) eqn:HF
  end; [| discriminate].
  injection Hb as Es Ec.
  match type of HF with fcheck _ _ _ _ ?f = true => set (F := f) in * end.
  destruct (fcheck_spec _ _ _ _ _ HF) as [LF [FF EF]].
  rewrite leaves_len in LF, EF. fold m in LF, EF.
  destruct (lins_spec _ _ _ _ HR) as [LR BR].
  pose proof (comps_len _ _ _ HC) as LC. fold m in LC.
  assert (Fbl : bfresh n bl = true) by (apply flat_fresh; exact Fsl).
  assert (NblX : bment (n + m) bl = false) by (apply bfresh_noment, (bfresh_le _ n); [lia | exact Fbl]).
  assert (HG' : gfresh (S (n + m)) ((x, SL (BV (n + m))) :: (acc, absh s0 n) :: G)).
  { apply gfresh_cons; [apply gfresh_cons |].
    - apply (gfresh_le n); [lia | auto].
    - apply (sfresh_le _ (n + m)); [lia | apply absh_fresh].
    - cbn [sfresh bfresh]. apply Nat.ltb_lt. lia. }
  set (kd := fun k => nth k (lkinds s0) (SL (BC 0))).
  set (Lb := beval sg bl).
  set (Ik := fun k => beval sg (nth k (leaves s0) (BC 0))).
  set (Ak := fun k => beval sg (msubst n F (fst (ldsplit (n + m) bl (nth k R (BC 0)))))).
  set (Bk := fun k => beval sg (msubst n F (snd (ldsplit (n + m) bl (nth k R (BC 0)))))).
  set (sgF := aset sg n (map (beval sg) F)).
  set (CA := beval sg (msubst n F (fst (sdec (n + m) cb)))).
  set (Gx := fun y => beval (upd sgF (n + m) y) (snd (sdec (n + m) cb))).
  assert (LbF : beval sgF bl = Lb).
  { unfold Lb. apply (beval_agree bl n); [exact Fbl |]. intros q Hq. unfold sgF. apply aset_below, Hq. }
  assert (EC : beval sg c = 2 + (beval sg cl + (beval sg ci + (Lb * (1 + CA) + Gx Lb)))).
  { assert (EG : beval sg (msubst n F (bsubst (n + m) bl (snd (sdec (n + m) cb)))) = Gx Lb).
    { rewrite msubst_eval, beval_subst. unfold Gx. f_equal. f_equal. exact LbF. }
    rewrite <- EG, <- Ec. reflexivity. }
  assert (GS : forall a b, Gx a + Gx b <= Gx (a + b)).
  { intros a b. unfold Gx. apply gok_sadd. apply (sdec_spec cb (n + m)). }
  assert (Fk : forall k, k < m -> beval sg (nth k F (BC 0)) = Ik k + Lb * (Ak k + Bk k)).
  { intros k Hk. rewrite (EF k Hk). cbn [beval].
    assert (ED : nth k D (BC 0) = BAdd (fst (ldsplit (n + m) bl (nth k R (BC 0)))) (snd (ldsplit (n + m) bl (nth k R (BC 0))))).
    { unfold D. rewrite (nth_indep _ (BC 0) ((fun r => BAdd (fst (ldsplit (n + m) bl r)) (snd (ldsplit (n + m) bl r))) (BC 0)))
        by (rewrite length_map; lia).
      apply (map_nth (fun r => BAdd (fst (ldsplit (n + m) bl r)) (snd (ldsplit (n + m) bl r)))). }
    rewrite ED. cbn [msubst beval]. reflexivity. }
  set (P := fun t s va => exists cs, vcomps s0 va = Some cs /\
              forall k, k < m -> lok (kd k) (nth k cs VUnit) (Ik k + t * Ak k + s * Bk k)).
  assert (Hev : forall t s h va, vsize h <= Lb -> t < Lb -> s < Lb -> P t s va ->
    costs_le (eval_b ((x, h) :: (acc, va) :: E) body) (eval ((x, h) :: (acc, va) :: E) body) (CA + Gx (vsize h)) /\
    (forall w, eval ((x, h) :: (acc, va) :: E) body = Some w -> P (S t) (s + vsize h) w)).
  { intros t s1 h va Hh Ht Hs [cs [Vcs Bcs]].
    pose proof (vcomps_len _ _ _ Vcs) as Lcs. fold m in Lcs.
    set (ms := map (fun j => lmeas (kd j) (nth j cs VUnit)) (seq 0 m)).
    assert (Lms : List.length ms = m) by (unfold ms; rewrite length_map, length_seq; reflexivity).
    assert (Nms : forall j, j < m -> nth j ms 0 = lmeas (kd j) (nth j cs VUnit)).
    { intros j Hj. unfold ms.
      rewrite (nth_indep _ 0 ((fun j => lmeas (kd j) (nth j cs VUnit)) 0)) by (rewrite length_map, length_seq; lia).
      rewrite (map_nth (fun j => lmeas (kd j) (nth j cs VUnit))), seq_nth by lia. reflexivity. }
    set (sgc := aset sg n ms).
    set (sgb := upd sgc (n + m) (vsize h)).
    assert (Below : forall q, q < n -> sg q = sgb q).
    { intros q Hq. unfold sgb, upd. replace (Nat.eqb q (n + m)) with false by (symmetry; apply Nat.eqb_neq; lia).
      unfold sgc. rewrite aset_below; auto. }
    assert (At : forall j, j < m -> sgb (n + j) = lmeas (kd j) (nth j cs VUnit)).
    { intros j Hj. unfold sgb, upd. replace (Nat.eqb (n + j) (n + m)) with false by (symmetry; apply Nat.eqb_neq; lia).
      unfold sgc. rewrite aset_at by lia. apply Nms, Hj. }
    assert (AtX : sgb (n + m) = vsize h) by (unfold sgb, upd; rewrite Nat.eqb_refl; reflexivity).
    assert (Lbb : beval sgb bl = Lb) by (unfold Lb; symmetry; apply (beval_agree bl n); [exact Fbl | exact Below]).
    assert (HE' : envb ((x, SL (BV (n + m))) :: (acc, absh s0 n) :: G) ((x, h) :: (acc, va) :: E) sgb).
    { apply envb_cons; [apply envb_cons |].
      - eapply envb_agree; [exact HG | exact Below | exact HE].
      - apply (fits_absh _ _ _ _ cs Vcs). intros j Hj. rewrite At by exact Hj.
        apply (lok_self _ _ _ (Bcs j Hj)).
      - cbn [fits beval]. lia. }
    (* the parts are below their final bounds *)
    assert (Le : forall q, sgc q <= sgF q).
    { intro q. unfold sgc, sgF. apply aset_le.
      - rewrite Lms, length_map. lia.
      - intros j Hj. rewrite Lms in Hj. rewrite Nms by exact Hj.
        rewrite nth_map_beval. rewrite Fk by lia. pose proof (lok_meas _ _ _ (Bcs j Hj)).
        assert (t * Ak j <= Lb * Ak j) by (apply Nat.mul_le_mono_r; lia).
        assert (s1 * Bk j <= Lb * Bk j) by (apply Nat.mul_le_mono_r; lia). lia. }
    (* a bound that does not mention the element is at most its final value *)
    assert (NoX : forall a, bment (n + m) a = false -> beval sgb a <= beval sg (msubst n F a)).
    { intros a Ha. unfold sgb. rewrite beval_upd_noment by exact Ha. rewrite msubst_eval. fold sgF.
      apply beval_mono. exact Le. }
    destruct (IHbody _ _ _ _ Hbd HG' _ _ HE') as [Cb Sb].
    split.
    - eapply le_weaken; [exact Cb |].
      destruct (sdec_spec cb (n + m)) as [Na [_ Bc]]. specialize (Bc sgb). pose proof (NoX _ Na).
      assert (beval sgb (snd (sdec (n + m) cb)) <= Gx (vsize h)).
      { unfold Gx. apply beval_mono. intros q. unfold sgb, upd. destruct (Nat.eqb q (n + m)); [lia | apply Le]. }
      unfold CA. lia.
    - intros w Hw. specialize (Sb w Hw).
      destruct (comps_fits _ _ _ _ _ Sb HC) as [cs' [Vcs' Bcs']].
      exists cs'. split; [exact Vcs' |].
      intros k Hk. specialize (Bcs' k Hk).
      destruct (BR k ltac:(lia)) as [_ Bk0]. specialize (Bk0 sgb). rewrite Nat.add_0_r in Bk0.
      rewrite At in Bk0 by exact Hk.
      destruct (ldsplit_spec (n + m) bl (nth k R (BC 0)) sgb NblX ltac:(rewrite AtX, Lbb; exact Hh)) as [Na [Nx Br]].
      rewrite AtX in Br. pose proof (NoX _ Na) as Ra. pose proof (NoX _ Nx) as Rb. fold (Ak k) in Ra. fold (Bk k) in Rb.
      assert (beval sgb (snd (ldsplit (n + m) bl (nth k R (BC 0)))) * vsize h <= Bk k * vsize h)
        by (apply Nat.mul_le_mono_r; exact Rb).
      pose proof (lok_meas _ _ _ (Bcs k Hk)).
      apply (lok_mono _ _ _ _ Bcs'). cbn [mult]. nia. }
  rewrite eval_fold_eq. cbn [eval_b].
  destruct (eval E l) as [vl|] eqn:El; try rewrite El in Cl.
  - destruct (eval E i) as [vi|] eqn:Ei; try rewrite Ei in Ci.
    + pose proof (fits_flat _ _ _ (Sl vl eq_refl)) as Svl. fold bl Lb in Svl.
      assert (P0 : P 0 0 vi).
      { destruct (comps_fits _ _ _ _ _ (Si vi eq_refl) (comps_self s0)) as [cs [Vcs Bcs]].
        exists cs. split; [exact Vcs |]. intros k Hk. specialize (Bcs k Hk).
        apply (lok_mono _ _ _ _ Bcs). unfold Ik. lia. }
      destruct (fold_inv3 (fun h va => eval_b ((x, h) :: (acc, va) :: E) body)
                 (fun h va => eval ((x, h) :: (acc, va) :: E) body) vi P Lb CA Gx GS P0 Hev vl Svl)
        as [Cf Sf].
      assert (Gx (esum vl) <= Gx Lb).
      { unfold Gx. apply beval_mono. intros q. unfold upd. destruct (Nat.eqb q (n + m)); [pose proof (vlen_esum vl); lia | lia]. }
      split.
      * eapply le_weaken; [bstep; eapply rbind_some_le; [exact Cl |];
           eapply rbind_some_le; [exact Ci | exact Cf] |].
         rewrite EC. nia.
      * intros w Hw. destruct (Sf w Hw) as [cs [Vcs Bcs]]. rewrite <- Es.
        apply (fill_fits _ _ _ cs _ Vcs). intros k Hk. fold m in Hk.
        rewrite Fk by exact Hk. specialize (Bcs k Hk). pose proof (vlen_esum vl).
        apply (lok_mono _ _ _ _ Bcs).
        assert (vlen vl * Ak k <= Lb * Ak k) by (apply Nat.mul_le_mono_r; lia).
        assert (esum vl * Bk k <= Lb * Bk k) by (apply Nat.mul_le_mono_r; lia). lia.
    + split; [| nosome].
      eapply le_weaken; [bstep; eapply rbind_some_le; [exact Cl |];
        apply rbind_none_le; exact Ci | rewrite EC; lia].
  - split; [eapply le_weaken; [bstep; apply rbind_none_le; exact Cl | rewrite EC; lia] | nosome].
Qed.

Lemma collecting_spec : forall x acc body, collecting x acc body = true ->
  exists h, body = ECons h (EVar acc) /\ String.eqb acc x = false.
Proof.
  intros x acc body H. destruct body; cbn [collecting] in H; try discriminate.
  destruct body2; try discriminate. apply andb_true_iff in H as [Ha Hx].
  apply String.eqb_eq in Ha. apply negb_true_iff in Hx. subst x0. eauto.
Qed.
Lemma empty_shape_nil : forall s v sg, empty_shape s = true -> fits sg v s -> v = VNil.
Proof.
  intros s v sg H F. destruct s; cbn [empty_shape] in H; try discriminate.
  destruct b; try discriminate. destruct k; try discriminate.
  cbn [fits] in F. destruct v; cbn [vlist] in F; try contradiction; try reflexivity.
  destruct (vlist v2); cbn [option_map length beval] in F; intuition lia.
Qed.

Lemma fold_list_sound : forall n G nl e cl s0 ci x acc body s c l i,
  fold_list n G nl e cl s0 ci x acc (fun n' G' => ebound n' G' body) = Some (s,c) -> gfresh n G -> sfresh n (SV nl e) = true ->
  (forall n' G' s' c', ebound n' G' body = Some (s',c') -> gfresh n' G' -> forall E sg, envb G' E sg ->
     costs_le (eval_b E body) (eval E body) (beval sg c') /\ (forall v, eval E body = Some v -> fits sg v s')) ->
  forall E sg, envb G E sg ->
  costs_le (eval_b E l) (eval E l) (beval sg cl) -> (forall v, eval E l = Some v -> fits sg v (SV nl e)) ->
  costs_le (eval_b E i) (eval E i) (beval sg ci) -> (forall v, eval E i = Some v -> fits sg v s0) ->
  costs_le (eval_b E (EFold l i x acc body)) (eval E (EFold l i x acc body)) (beval sg c) /\
  (forall v, eval E (EFold l i x acc body) = Some v -> fits sg v s).
Proof.
  intros n G nl e cl s0 ci x acc body s c l i Hb HG Fsl IHbody E sg HE Cl Sl Ci Si.
  unfold fold_list in Hb. destruct s0 as [b|a b|b|n0 e0]; try discriminate.
  destruct (ebound n ((x,e)::(acc,SV n0 e0)::G) body) as [[st ct]|]; [| discriminate]. destruct st as [b|a b|b|nt trial]; try discriminate.
  set (ec := ssimpl (if bzero n0 then trial else join e0 trial)) in *.
  destruct (bfresh n n0 && sfresh n ec)%bool eqn:F0; [| discriminate]. apply andb_true_iff in F0 as [Fn0 Fec].
  destruct (ebound (S n) ((x,e)::(acc,SV (BV n) ec)::G) body) as [[st cb]|] eqn:Eb; [| discriminate]. destruct st as [b|a b|b|nb er]; try discriminate.
  destruct (shape_eq_dec (ssimpl (join ec er)) ec) as [Eshape|]; [| discriminate].
  destruct (lin n nb) as [r|] eqn:Hr; [| discriminate]. destruct (bfresh n r) eqn:Fr; [| discriminate]. injection Hb as Es Ec.
  cbn [sfresh] in Fsl. apply andb_true_iff in Fsl as [Fnl Fe].
  destruct (lin_spec _ _ _ Hr) as [_ Br].
  set (total := BAdd n0 (BMul nl r)).
  set (CB := beval sg (bsubst n total cb)).
  set (P := fun t v => fits sg v (SV (BC (beval sg n0 + t * beval sg r)) ec)).
  assert (HG' : gfresh (S n) ((x,e)::(acc,SV (BV n) ec)::G)).
  { apply gfresh_cons; [apply gfresh_cons |].
    - apply (gfresh_le n); [lia | exact HG].
    - cbn [sfresh bfresh]. rewrite (sfresh_le ec n (S n) ltac:(lia) Fec). apply andb_true_iff. split; [apply Nat.ltb_lt; lia | reflexivity].
    - apply (sfresh_le _ n); [lia | exact Fe]. }
  assert (Hev : forall t h va, fits sg h e -> t < beval sg nl -> P t va ->
    costs_le (eval_b ((x,h)::(acc,va)::E) body) (eval ((x,h)::(acc,va)::E) body) CB /\
    (forall w, eval ((x,h)::(acc,va)::E) body = Some w -> P (S t) w)).
  { intros t h va Hh Ht Hp.
    set (cnt := beval sg n0 + t * beval sg r).
    set (sgc := upd sg n cnt).
    assert (Below : forall q, q < n -> sg q = sgc q).
    { intros q Hq. unfold sgc, upd. destruct (Nat.eqb q n) eqn:Eq; [apply Nat.eqb_eq in Eq; lia | reflexivity]. }
    assert (HE' : envb ((x,e)::(acc,SV (BV n) ec)::G) ((x,h)::(acc,va)::E) sgc).
    { apply envb_cons; [apply envb_cons |].
      - eapply envb_agree; [exact HG | exact Below | exact HE].
      - cbn [P fits] in Hp |- *. destruct (vlist va) as [vs|]; [| contradiction]. destruct Hp as [Hl Hv].
        split; [cbn [beval] in Hl |- *; unfold sgc,upd,cnt; rewrite Nat.eqb_refl; exact Hl |].
        intros v Hvi. exact (fits_agree ec n sg sgc v Fec Below (Hv v Hvi)).
      - exact (fits_agree e n sg sgc h Fe Below Hh). }
    destruct (IHbody _ _ _ _ Eb HG' _ _ HE') as [Cb Sb].
    split.
    - eapply le_weaken; [exact Cb |]. unfold CB. rewrite beval_subst. apply beval_mono.
      intro q. unfold sgc,upd. destruct (Nat.eqb q n); [unfold total,cnt; cbn [beval]; nia | lia].
    - intros w Hw. specialize (Sb w Hw). cbn [fits] in Sb. destruct (vlist w) as [vs|] eqn:Vs; [| contradiction].
      destruct Sb as [Lv Hv]. specialize (Br sgc).
      unfold sgc in Br. rewrite (beval_upd_fresh r n cnt sg Fr) in Br.
      replace (upd sg n cnt n) with cnt in Br by (unfold upd; rewrite Nat.eqb_refl; reflexivity).
      fold sgc in Br.
      cbn [P fits]. rewrite Vs. split; [cbn [beval]; unfold cnt in Br; nia |].
      intros v Hvi. apply (fits_agree ec n sgc sg v Fec); [intros q Hq; symmetry; apply Below,Hq |].
      rewrite <- Eshape. apply ssimpl_fits, fits_join_r, Hv, Hvi. }
  assert (Pinitial : forall v, fits sg v (SV n0 e0) -> P 0 v).
  { intros v Hv. cbn [P fits] in *. destruct (vlist v) as [vs|]; [| contradiction]. destruct Hv as [Hl Hvs].
    split; [cbn [beval]; lia |]. unfold ec. destruct (bzero n0) eqn:Ez.
    - rewrite (bzero_eval n0 sg Ez) in Hl. destruct vs; [intros w [] | cbn in Hl; lia].
    - intros w Hw. apply ssimpl_fits, fits_join_l, Hvs,Hw. }
  assert (EC : beval sg c = 2 + (beval sg cl + (beval sg ci + beval sg nl * (1 + CB)))) by (rewrite <- Ec; reflexivity).
  rewrite eval_fold_eq. cbn [eval_b].
  destruct (eval E l) as [vl|] eqn:El; try rewrite El in Cl.
  - destruct (eval E i) as [vi|] eqn:Ei; try rewrite Ei in Ci.
    + pose proof (Sl vl eq_refl) as Svl. cbn [fits] in Svl.
      destruct (vlist vl) as [lst|] eqn:Evl; [| contradiction]. destruct Svl as [Llst Hlst].
      destruct (fold_invn (fun h va => eval_b ((x,h)::(acc,va)::E) body)
        (fun h va => eval ((x,h)::(acc,va)::E) body) vi P (fun h => fits sg h e)
        (beval sg nl) CB (Pinitial vi (Si vi eq_refl)) Hev vl lst Evl Hlst Llst) as [Cf Sf].
      split.
      * eapply le_weaken; [bstep; eapply rbind_some_le; [exact Cl |]; eapply rbind_some_le; [exact Ci | exact Cf] |].
        rewrite EC. nia.
      * intros w Hw. pose proof (Sf w Hw) as Fw. rewrite <- Es. cbn [P fits] in Fw |- *.
        destruct (vlist w); [| contradiction]. destruct Fw as [Lw Hw']. split; [cbn [beval] in *; nia | exact Hw'].
    + split; [| nosome]. eapply le_weaken; [bstep; eapply rbind_some_le; [exact Cl |]; apply rbind_none_le; exact Ci | rewrite EC; lia].
  - split; [eapply le_weaken; [bstep; apply rbind_none_le; exact Cl | rewrite EC; lia] | nosome].
Qed.

Lemma fold_collect_sound : forall n G nl e cl s0 ci x acc body s c l i,
  fold_collect n G nl e cl s0 ci x acc body (fun n' G' => ebound n' G' body) = Some (s, c) -> gfresh n G -> sfresh n (SV nl e) = true ->
  (forall n' G' s' c', ebound n' G' body = Some (s', c') -> gfresh n' G' -> forall E sg, envb G' E sg ->
     costs_le (eval_b E body) (eval E body) (beval sg c') /\ (forall v, eval E body = Some v -> fits sg v s')) ->
  forall E sg, envb G E sg ->
  costs_le (eval_b E l) (eval E l) (beval sg cl) -> (forall v, eval E l = Some v -> fits sg v (SV nl e)) ->
  costs_le (eval_b E i) (eval E i) (beval sg ci) -> (forall v, eval E i = Some v -> fits sg v s0) ->
  costs_le (eval_b E (EFold l i x acc body)) (eval E (EFold l i x acc body)) (beval sg c) /\
  (forall v, eval E (EFold l i x acc body) = Some v -> fits sg v s).
Proof.
  intros n G nl e cl s0 ci x acc body s c l i Hb HG Fsl IHbody E sg HE Cl Sl Ci Si.
  unfold fold_collect in Hb. destruct (collecting x acc body && empty_shape s0)%bool eqn:Hguard; [| discriminate].
  apply andb_true_iff in Hguard as [Hcollect Hempty].
  destruct (ebound (S n) ((x, e) :: (acc, SL (BV n)) :: G) body) as [[sb cb]|] eqn:Hbd; [| discriminate].
  destruct (lin n (flat sb)) as [r|] eqn:Hr; [| discriminate].
  destruct (bfresh n r) eqn:Fr; [| discriminate]. injection Hb as Es Ec.
  cbn [sfresh] in Fsl. apply andb_true_iff in Fsl as [Fnl Fe].
  destruct (lin_spec _ _ _ Hr) as [Nr Br].
  set (hsize := payload_bound r).
  set (total := BAdd (BC 1) (BMul nl (BAdd (BC 1) hsize))).
  set (CB := beval sg (bsubst n total cb)).
  set (P := fun t v => fits sg v (SV (BC t) (SL hsize))).
  assert (HG' : gfresh (S n) ((x, e) :: (acc, SL (BV n)) :: G)).
  { apply gfresh_cons; [apply gfresh_cons |].
    - apply (gfresh_le n); [lia | exact HG].
    - cbn [sfresh bfresh]. apply Nat.ltb_lt. lia.
    - apply (sfresh_le _ n); [lia | exact Fe]. }
  assert (Hev : forall t h va, fits sg h e -> t < beval sg nl -> P t va ->
    costs_le (eval_b ((x, h) :: (acc, va) :: E) body) (eval ((x, h) :: (acc, va) :: E) body) CB /\
    (forall w, eval ((x, h) :: (acc, va) :: E) body = Some w -> P (S t) w)).
  { intros t h va Hh Ht Hp.
    set (sgc := upd sg n (vsize va)).
    assert (Below : forall q, q < n -> sg q = sgc q).
    { intros q Hq. unfold sgc, upd. destruct (Nat.eqb q n) eqn:Eq; [apply Nat.eqb_eq in Eq; lia | reflexivity]. }
    assert (HE' : envb ((x, e) :: (acc, SL (BV n)) :: G) ((x, h) :: (acc, va) :: E) sgc).
    { apply envb_cons; [apply envb_cons |].
      - eapply envb_agree; [exact HG | exact Below | exact HE].
      - cbn [fits beval]. unfold sgc, upd. rewrite Nat.eqb_refl. lia.
      - apply (fits_agree e n sg sgc h Fe Below Hh). }
    destruct (IHbody _ _ _ _ Hbd HG' _ _ HE') as [Cb Sb].
    pose proof (fits_flat _ _ _ Hp) as Va.
    assert (Vtotal : vsize va <= beval sg total).
    { unfold total. cbn [flat beval] in Va |- *. nia. }
    split.
    - eapply le_weaken; [exact Cb |]. unfold CB. rewrite beval_subst. apply beval_mono.
      intro q. unfold sgc, upd. destruct (Nat.eqb q n); lia.
    - intros w Hw. pose proof (fits_flat _ _ _ (Sb w Hw)) as Fw.
      specialize (Br sgc). unfold sgc in Br. rewrite (beval_upd_fresh r n (vsize va) sg Fr) in Br.
      replace (upd sg n (vsize va) n) with (vsize va) in Br by (unfold upd; rewrite Nat.eqb_refl; reflexivity).
      fold sgc in Br.
      destruct (collecting_spec _ _ _ Hcollect) as [head [Ebody Hax]]. subst body.
      cbn [eval] in Hw. destruct (eval ((x, h) :: (acc, va) :: E) head) as [vh|] eqn:Ehead; [| discriminate].
      cbn [lookup] in Hw. rewrite Hax, String.eqb_refl in Hw. injection Hw as <-.
      pose proof (payload_bound_le r sg) as R.
      cbn [vsize] in Fw. cbn [P fits] in Hp |- *.
      destruct (vlist va) as [vs|] eqn:Vs; [| contradiction]. destruct Hp as [Lv Hv].
      cbn [vlist]. rewrite Vs. cbn [option_map length beval]. split; [cbn [beval] in Lv; lia |].
      intros v [<-|Hi]; [cbn [fits]; unfold hsize; lia | apply Hv, Hi]. }
  assert (EC : beval sg c = 2 + (beval sg cl + (beval sg ci + beval sg nl * (1 + CB)))) by (rewrite <- Ec; reflexivity).
  rewrite eval_fold_eq. cbn [eval_b].
  destruct (eval E l) as [vl|] eqn:El; try rewrite El in Cl.
  - destruct (eval E i) as [vi|] eqn:Ei; try rewrite Ei in Ci.
    + pose proof (Sl vl eq_refl) as Svl. cbn [fits] in Svl.
      destruct (vlist vl) as [lst|] eqn:Evl; [| contradiction]. destruct Svl as [Llst Hlst].
      assert (P0 : P 0 vi).
      { rewrite (empty_shape_nil s0 vi sg Hempty (Si vi eq_refl)). cbn [P fits vlist beval length]. split; [lia | intros ? []]. }
      destruct (fold_invn (fun h va => eval_b ((x, h) :: (acc, va) :: E) body)
        (fun h va => eval ((x, h) :: (acc, va) :: E) body) vi P (fun h => fits sg h e)
        (beval sg nl) CB P0 Hev vl lst Evl Hlst Llst) as [Cf Sf].
      split.
      * eapply le_weaken; [bstep; eapply rbind_some_le; [exact Cl |]; eapply rbind_some_le; [exact Ci | exact Cf] |].
        rewrite EC. assert (length lst * (1 + CB) <= beval sg nl * (1 + CB)) by (apply Nat.mul_le_mono_r; exact Llst). lia.
      * intros w Hw. pose proof (Sf w Hw) as Fw. rewrite <- Es. cbn [P fits] in Fw |- *.
        destruct (vlist w); [| contradiction]. destruct Fw as [Lw Hw']. split; [cbn [beval] in Lw; lia | exact Hw'].
    + split; [| nosome]. eapply le_weaken; [bstep; eapply rbind_some_le; [exact Cl |]; apply rbind_none_le; exact Ci | rewrite EC; lia].
  - split; [eapply le_weaken; [bstep; apply rbind_none_le; exact Cl | rewrite EC; lia] | nosome].
Qed.

Lemma fold_fixed_sound : forall n G nl e cl s0 ci x acc body s c l i,
  fold_fixed n G nl e cl s0 ci x acc (fun n' G' => ebound n' G' body) = Some (s, c) -> gfresh n G -> sfresh n (SV nl e) = true ->
  (forall n' G' s' c', ebound n' G' body = Some (s', c') -> gfresh n' G' -> forall E sg, envb G' E sg ->
     costs_le (eval_b E body) (eval E body) (beval sg c') /\ (forall v, eval E body = Some v -> fits sg v s')) ->
  forall E sg, envb G E sg ->
  costs_le (eval_b E l) (eval E l) (beval sg cl) -> (forall v, eval E l = Some v -> fits sg v (SV nl e)) ->
  costs_le (eval_b E i) (eval E i) (beval sg ci) -> (forall v, eval E i = Some v -> fits sg v s0) ->
  costs_le (eval_b E (EFold l i x acc body)) (eval E (EFold l i x acc body)) (beval sg c) /\
  (forall v, eval E (EFold l i x acc body) = Some v -> fits sg v s).
Proof.
  intros n G nl e cl s0 ci x acc body s c l i Hb HG Fsl IHbody E sg HE Cl Sl Ci Si.
  unfold fold_fixed in Hb. cbv zeta in Hb.
  cbn [sfresh] in Fsl. apply andb_true_iff in Fsl as [Fnl Fe].
  set (m := nleaves s0) in *.
  destruct (ebound (n + m) ((x, e) :: (acc, absh s0 n) :: G) body) as [[sb cb]|] eqn:Hbd; [| discriminate].
  destruct (comps s0 sb) as [C|] eqn:HC; [| discriminate].
  match type of Hb with context [icheck ?a ?b ?c ?d] => destruct (icheck a b c d) eqn:HF end; [| discriminate].
  injection Hb as Es Ec.
  match type of HF with icheck _ _ _ ?f = true => set (F := f) in * end.
  destruct (icheck_spec _ _ _ _ HF) as [LF [FF EF]].
  rewrite leaves_len in LF, EF. fold m in LF, EF.
  assert (HG' : gfresh (n + m) ((x, e) :: (acc, absh s0 n) :: G)).
  { apply gfresh_cons; [apply gfresh_cons |].
    - apply (gfresh_le n); [lia | auto].
    - apply absh_fresh.
    - apply (sfresh_le _ n); [lia | exact Fe]. }
  set (sgF := aset sg n (map (beval sg) F)).
  set (CB := beval sg (msubst n F cb)).
  assert (Below : forall q, q < n -> sg q = sgF q) by (intros q Hq; unfold sgF; rewrite aset_below; auto).
  assert (At : forall j, j < m -> sgF (n + j) = beval sg (nth j F (BC 0))).
  { intros j Hj. unfold sgF. rewrite aset_at by (rewrite length_map; lia). apply nth_map_beval. }
  set (P := fun (_ : nat) va => exists cs, vcomps s0 va = Some cs /\
    forall j, j < m -> lok (nth j (lkinds s0) (SL (BC 0))) (nth j cs VUnit) (beval sg (nth j F (BC 0)))).
  assert (Hev : forall t h va, fits sg h e -> t < beval sg nl -> P t va ->
    costs_le (eval_b ((x, h) :: (acc, va) :: E) body) (eval ((x, h) :: (acc, va) :: E) body) CB /\
    (forall w, eval ((x, h) :: (acc, va) :: E) body = Some w -> P (S t) w)).
  { intros t h va Hh Ht [cs [Vcs Bcs]].
    assert (HE' : envb ((x, e) :: (acc, absh s0 n) :: G) ((x, h) :: (acc, va) :: E) sgF).
    { apply envb_cons; [apply envb_cons |].
      - eapply envb_agree; [exact HG | exact Below | exact HE].
      - apply (fits_absh _ _ _ _ cs Vcs). intros j Hj. rewrite At by exact Hj. apply Bcs, Hj.
      - apply (fits_agree e n sg sgF h Fe Below Hh). }
    destruct (IHbody _ _ _ _ Hbd HG' _ _ HE') as [Cb Sb].
    split.
    - unfold CB. rewrite msubst_eval. exact Cb.
    - intros w Hw. destruct (comps_fits _ _ _ _ _ (Sb w Hw) HC) as [cs' [Vcs' Bcs']].
      exists cs'. split; [exact Vcs' |]. intros j Hj.
      eapply lok_mono; [apply Bcs', Hj |].
      change (beval (aset sg n (map (beval sg) F)) (nth j C (BC 0)) <= beval sg (nth j F (BC 0))).
      rewrite <- msubst_eval. apply (proj2 (EF j sg Hj)). }
  assert (EC : beval sg c = 2 + (beval sg cl + (beval sg ci + beval sg nl * (1 + CB)))) by (rewrite <- Ec; reflexivity).
  rewrite eval_fold_eq. cbn [eval_b].
  destruct (eval E l) as [vl|] eqn:El; try rewrite El in Cl.
  - destruct (eval E i) as [vi|] eqn:Ei; try rewrite Ei in Ci.
    + pose proof (Sl vl eq_refl) as Svl. cbn [fits] in Svl.
      destruct (vlist vl) as [lst|] eqn:Evl; [| contradiction]. destruct Svl as [Llst Hlst].
      assert (P0 : P 0 vi).
      { destruct (comps_fits _ _ _ _ _ (Si vi eq_refl) (comps_self s0)) as [cs [Vcs Bcs]].
        exists cs. split; [exact Vcs |]. intros j Hj.
        eapply lok_mono; [apply Bcs, Hj |]. apply (proj1 (EF j sg Hj)). }
      destruct (fold_invn (fun h va => eval_b ((x, h) :: (acc, va) :: E) body)
        (fun h va => eval ((x, h) :: (acc, va) :: E) body) vi P (fun h => fits sg h e)
        (beval sg nl) CB P0 Hev vl lst Evl Hlst Llst) as [Cf Sf].
      split.
      * eapply le_weaken; [bstep; eapply rbind_some_le; [exact Cl |];
          eapply rbind_some_le; [exact Ci | exact Cf] |].
        rewrite EC. assert (length lst * (1 + CB) <= beval sg nl * (1 + CB)) by (apply Nat.mul_le_mono_r; exact Llst). lia.
      * intros w Hw. destruct (Sf w Hw) as [cs [Vcs Bcs]]. rewrite <- Es. apply (fill_fits _ _ _ cs _ Vcs), Bcs.
    + split; [| nosome]. eapply le_weaken; [bstep; eapply rbind_some_le; [exact Cl |]; apply rbind_none_le; exact Ci | rewrite EC; lia].
  - split; [eapply le_weaken; [bstep; apply rbind_none_le; exact Cl | rewrite EC; lia] | nosome].
Qed.

Lemma fold_v_sound : forall n G nl e cl s0 ci x acc body s c l i,
  fold_v n G nl e cl s0 ci x acc (fun n' G' => ebound n' G' body) = Some (s, c) -> gfresh n G -> sfresh n (SV nl e) = true ->
  (forall n' G' s' c', ebound n' G' body = Some (s', c') -> gfresh n' G' -> forall E sg, envb G' E sg ->
     costs_le (eval_b E body) (eval E body) (beval sg c') /\ (forall v, eval E body = Some v -> fits sg v s')) ->
  forall E sg, envb G E sg ->
  costs_le (eval_b E l) (eval E l) (beval sg cl) -> (forall v, eval E l = Some v -> fits sg v (SV nl e)) ->
  costs_le (eval_b E i) (eval E i) (beval sg ci) -> (forall v, eval E i = Some v -> fits sg v s0) ->
  costs_le (eval_b E (EFold l i x acc body)) (eval E (EFold l i x acc body)) (beval sg c) /\
  (forall v, eval E (EFold l i x acc body) = Some v -> fits sg v s).
Proof.
  intros n G nl e cl s0 ci x acc body s c l i Hb HG Fsl IHbody E sg HE Cl Sl Ci Si. unfold fold_v in Hb. cbv zeta in Hb.
  cbn [sfresh] in Fsl. apply andb_true_iff in Fsl as [Fnl Fe].
  set (m := nleaves s0) in *.
  destruct (ebound (n + m) ((x, e) :: (acc, absh s0 n) :: G) body) as [[sb cb]|] eqn:Hbd; [| discriminate].
  destruct (comps s0 sb) as [C|] eqn:HC; [| discriminate].
  destruct (lins n 0 C) as [R|] eqn:HR; [| discriminate].
  match type of Hb with
  | context [fcheck ?a ?b ?c ?d ?e] => destruct (fcheck a b c d e) eqn:HF
  end; [| discriminate].
  injection Hb as Es Ec.
  match type of HF with fcheck _ _ _ _ ?f = true => set (F := f) in * end.
  destruct (fcheck_spec _ _ _ _ _ HF) as [LF [FF EF]].
  rewrite leaves_len in LF, EF. fold m in LF, EF.
  destruct (lins_spec _ _ _ _ HR) as [LR BR].
  pose proof (comps_len _ _ _ HC) as LC. fold m in LC.
  assert (HG' : gfresh (n + m) ((x, e) :: (acc, absh s0 n) :: G)).
  { apply gfresh_cons; [apply gfresh_cons |].
    - apply (gfresh_le n); [lia | auto].
    - apply absh_fresh.
    - apply (sfresh_le _ n); [lia | exact Fe]. }
  set (kd := fun k => nth k (lkinds s0) (SL (BC 0))).
  set (Ln := beval sg nl).
  set (Ik := fun k => beval sg (nth k (leaves s0) (BC 0))).
  set (Ak := fun k => beval sg (msubst n F (nth k R (BC 0)))).
  set (sgF := aset sg n (map (beval sg) F)).
  set (CB := beval sg (msubst n F cb)).
  assert (EC : beval sg c = 2 + (beval sg cl + (beval sg ci + Ln * (1 + CB)))) by (rewrite <- Ec; reflexivity).
  assert (Fk : forall k, k < m -> beval sg (nth k F (BC 0)) = Ik k + Ln * Ak k).
  { intros k Hk. rewrite (EF k Hk). reflexivity. }
  set (P := fun t va => exists cs, vcomps s0 va = Some cs /\
              forall k, k < m -> lok (kd k) (nth k cs VUnit) (Ik k + t * Ak k)).
  assert (Hev : forall t h va, fits sg h e -> t < Ln -> P t va ->
    costs_le (eval_b ((x, h) :: (acc, va) :: E) body) (eval ((x, h) :: (acc, va) :: E) body) CB /\
    (forall w, eval ((x, h) :: (acc, va) :: E) body = Some w -> P (S t) w)).
  { intros t h va Hh Ht [cs [Vcs Bcs]].
    pose proof (vcomps_len _ _ _ Vcs) as Lcs. fold m in Lcs.
    set (ms := map (fun j => lmeas (kd j) (nth j cs VUnit)) (seq 0 m)).
    assert (Lms : List.length ms = m) by (unfold ms; rewrite length_map, length_seq; reflexivity).
    assert (Nms : forall j, j < m -> nth j ms 0 = lmeas (kd j) (nth j cs VUnit)).
    { intros j Hj. unfold ms.
      rewrite (nth_indep _ 0 ((fun j => lmeas (kd j) (nth j cs VUnit)) 0)) by (rewrite length_map, length_seq; lia).
      rewrite (map_nth (fun j => lmeas (kd j) (nth j cs VUnit))), seq_nth by lia. reflexivity. }
    set (sgc := aset sg n ms).
    assert (Below : forall q, q < n -> sg q = sgc q) by (intros q Hq; unfold sgc; rewrite aset_below; auto).
    assert (At : forall j, j < m -> sgc (n + j) = lmeas (kd j) (nth j cs VUnit)).
    { intros j Hj. unfold sgc. rewrite aset_at by lia. apply Nms, Hj. }
    assert (HE' : envb ((x, e) :: (acc, absh s0 n) :: G) ((x, h) :: (acc, va) :: E) sgc).
    { apply envb_cons; [apply envb_cons |].
      - eapply envb_agree; [exact HG | exact Below | exact HE].
      - apply (fits_absh _ _ _ _ cs Vcs). intros j Hj. rewrite At by exact Hj.
        apply (lok_self _ _ _ (Bcs j Hj)).
      - apply (fits_agree e n sg sgc h Fe Below Hh). }
    assert (Le : forall q, sgc q <= sgF q).
    { intro q. unfold sgc, sgF. apply aset_le.
      - rewrite Lms, length_map. lia.
      - intros j Hj. rewrite Lms in Hj. rewrite Nms by exact Hj.
        rewrite nth_map_beval. rewrite Fk by lia. pose proof (lok_meas _ _ _ (Bcs j Hj)).
        assert (t * Ak j <= Ln * Ak j) by (apply Nat.mul_le_mono_r; lia). lia. }
    assert (NoX : forall a, beval sgc a <= beval sg (msubst n F a)).
    { intros a. rewrite msubst_eval. fold sgF. apply beval_mono. exact Le. }
    destruct (IHbody _ _ _ _ Hbd HG' _ _ HE') as [Cb Sb].
    split.
    - eapply le_weaken; [exact Cb | apply NoX].
    - intros w Hw. specialize (Sb w Hw).
      destruct (comps_fits _ _ _ _ _ Sb HC) as [cs' [Vcs' Bcs']].
      exists cs'. split; [exact Vcs' |].
      intros k Hk. specialize (Bcs' k Hk).
      destruct (BR k ltac:(lia)) as [_ Bk0]. specialize (Bk0 sgc). rewrite Nat.add_0_r in Bk0.
      rewrite At in Bk0 by exact Hk. pose proof (NoX (nth k R (BC 0))) as Ra. fold (Ak k) in Ra.
      pose proof (lok_meas _ _ _ (Bcs k Hk)).
      apply (lok_mono _ _ _ _ Bcs'). cbn [mult]. lia. }
  rewrite eval_fold_eq. cbn [eval_b].
  destruct (eval E l) as [vl|] eqn:El; try rewrite El in Cl.
  - destruct (eval E i) as [vi|] eqn:Ei; try rewrite Ei in Ci.
    + pose proof (Sl vl eq_refl) as Svl. cbn [fits] in Svl.
      destruct (vlist vl) as [lst|] eqn:Evl; [| contradiction]. destruct Svl as [Llst Hlst]. fold Ln in Llst.
      assert (P0 : P 0 vi).
      { destruct (comps_fits _ _ _ _ _ (Si vi eq_refl) (comps_self s0)) as [cs [Vcs Bcs]].
        exists cs. split; [exact Vcs |]. intros k Hk. specialize (Bcs k Hk).
        apply (lok_mono _ _ _ _ Bcs). unfold Ik. lia. }
      destruct (fold_invn (fun h va => eval_b ((x, h) :: (acc, va) :: E) body)
                 (fun h va => eval ((x, h) :: (acc, va) :: E) body) vi P (fun h => fits sg h e) Ln CB P0 Hev vl lst Evl Hlst Llst)
        as [Cf Sf].
      split.
      * eapply le_weaken; [bstep; eapply rbind_some_le; [exact Cl |];
           eapply rbind_some_le; [exact Ci | exact Cf] |].
         rewrite EC. assert (length lst * (1 + CB) <= Ln * (1 + CB)) by (apply Nat.mul_le_mono_r; exact Llst). lia.
      * intros w Hw. destruct (Sf w Hw) as [cs [Vcs Bcs]]. rewrite <- Es.
        apply (fill_fits _ _ _ cs _ Vcs). intros k Hk. fold m in Hk.
        rewrite Fk by exact Hk. specialize (Bcs k Hk).
        apply (lok_mono _ _ _ _ Bcs).
        assert (length lst * Ak k <= Ln * Ak k) by (apply Nat.mul_le_mono_r; lia). lia.
    + split; [| nosome].
      eapply le_weaken; [bstep; eapply rbind_some_le; [exact Cl |];
        apply rbind_none_le; exact Ci | rewrite EC; lia].
  - split; [eapply le_weaken; [bstep; apply rbind_none_le; exact Cl | rewrite EC; lia] | nosome].
Qed.

Lemma bound_enum_fold : forall vl sg e initial nl E x acc z lst w,
  String.eqb x acc = false -> (Z.abs z <= Z.of_nat (beval sg initial))%Z ->
  vlist vl = Some lst -> length lst <= beval sg nl ->
  (forall h, In h lst -> fits sg h e) ->
  fold_o (fun h va => eval ((x, h) :: (acc, va) :: E) (bound_enum_step x acc)) (VPair (VInt z) VNil) vl = Some w ->
  fits sg w (SP (SN (BAdd initial (BC (length lst))))
    (SV (BC (length lst)) (SP (SN (BAdd initial nl)) e))).
Proof.
  induction vl as [|bv|iv|sv|p1 _ p2 _|il _|ir _| |h _ tl IH]; intros sg e initial nl E x acc z lst w Hxa Hz Hl Hlen Hel Hw;
    cbn [vlist] in Hl; try discriminate.
  - injection Hl as <-. cbn [fold_o] in Hw. injection Hw as <-.
    cbn [fits vlist length beval]. split; [lia | split; [lia | intros ? []]].
  - destruct (vlist tl) as [lt|] eqn:Ht; cbn [option_map] in Hl; [| discriminate]. injection Hl as <-.
    cbn [fold_o] in Hw.
    destruct (fold_o (fun h va => eval ((x, h) :: (acc, va) :: E) (bound_enum_step x acc)) (VPair (VInt z) VNil) tl) as [va|] eqn:Ha; [| discriminate].
    pose proof (IH sg e initial nl E x acc z lt va Hxa Hz eq_refl ltac:(cbn [length] in Hlen; lia)
      (fun h H => Hel h (or_intror H)) Ha) as F.
    destruct va; cbn [fits] in F; try contradiction. destruct F as [Fz Fl].
    destruct va1; cbn [fits] in Fz; try contradiction.
    assert (Hax : String.eqb acc x = false) by (rewrite String.eqb_sym; exact Hxa).
    cbn [bound_enum_step eval lookup] in Hw. rewrite Hax, !String.eqb_refl in Hw. cbn [eval_binop] in Hw. injection Hw as <-.
    cbn [fits vlist length beval]. split.
    + pose proof (Z.abs_triangle z0 (-1)). cbn [beval] in Fz. cbn [Z.abs] in H. lia.
    + destruct (vlist va2) as [vs|] eqn:Vs; [| contradiction]. destruct Fl as [Lv Fv].
      cbn [option_map length]. split; [cbn [beval] in Lv; lia |].
      intros v [<-|Hv]; [split; [cbn [fits beval]; cbn [beval] in Fz; cbn [length] in Hlen; lia | apply Hel; left; reflexivity] | apply Fv, Hv].
Qed.

Lemma enum_refine_fits : forall sl si i x acc body s E sg l w,
  (forall v, eval E l = Some v -> fits sg v sl) ->
  (forall v, eval E i = Some v -> fits sg v si) ->
  eval E (EFold l i x acc body) = Some w -> fits sg w s ->
  fits sg w (enum_refine sl si i x acc body s).
Proof.
  intros sl si i x acc body s E sg l w Hl Hi Hw Hs.
  destruct sl as [b|a b|b|nl e]; cbn [enum_refine]; try exact Hs.
  destruct si as [b|s1 s2|b|b f]; cbn [enum_refine]; try exact Hs.
  destruct s1 as [b|a b|initial|b f]; cbn [enum_refine]; try exact Hs.
  destruct i; cbn [enum_refine]; try exact Hs.
  destruct i2; cbn [enum_refine]; try exact Hs.
  destruct (String.eqb x acc) eqn:Hxa; cbn [negb]; [exact Hs |].
  destruct (bound_expr_eq_dec body (bound_enum_step x acc)) as [->|]; [| exact Hs].
  rewrite eval_fold_eq in Hw.
  destruct (eval E l) as [vl|] eqn:El; [| discriminate].
  cbn [eval] in Hi, Hw. destruct (eval E i1) as [vi|] eqn:Ei; [| discriminate].
  pose proof (Hi _ eq_refl) as Fi. cbn [fits] in Fi. destruct Fi as [Fz _].
  destruct vi; cbn [fits] in Fz; try contradiction.
  pose proof (Hl _ eq_refl) as Fl. cbn [fits] in Fl.
  destruct (vlist vl) as [lst|] eqn:Vl; [| contradiction]. destruct Fl as [Len Hel].
  pose proof (bound_enum_fold vl sg e initial nl E x acc z lst w Hxa Fz Vl Len Hel Hw) as F.
  destruct w; cbn [fits] in *; try contradiction. destruct F as [Fn Fl]. split.
  - destruct w1; try contradiction. cbn [beval] in *. lia.
  - destruct (vlist w2); [| contradiction]. destruct Fl as [Ll Hv]. split; [cbn [beval] in Ll; lia | exact Hv].
Qed.

Lemma fold_fallback_sound : forall n G sl cl s0 ci x acc body s c l i,
  fold_fallback n G sl cl s0 ci x acc (fun n' G' => ebound n' G' body) = Some (s, c) -> gfresh n G -> sfresh n sl = true ->
  (forall n' G' s' c', ebound n' G' body = Some (s', c') -> gfresh n' G' -> forall E sg, envb G' E sg ->
     costs_le (eval_b E body) (eval E body) (beval sg c') /\ (forall v, eval E body = Some v -> fits sg v s')) ->
  forall E sg, envb G E sg ->
  costs_le (eval_b E l) (eval E l) (beval sg cl) -> (forall v, eval E l = Some v -> fits sg v sl) ->
  costs_le (eval_b E i) (eval E i) (beval sg ci) -> (forall v, eval E i = Some v -> fits sg v s0) ->
  costs_le (eval_b E (EFold l i x acc body)) (eval E (EFold l i x acc body)) (beval sg c) /\
  (forall v, eval E (EFold l i x acc body) = Some v -> fits sg v s).
Proof.
  intros n G sl cl s0 ci x acc body s c l i H HG Fsl IHbody E sg HE Cl Sl Ci Si.
  unfold fold_fallback in H.
  destruct (fold_try n G sl cl (desn s0) ci x acc (fun n' G' => ebound n' G' body)) as [[s' c']|] eqn:T.
  - injection H as <- <-. eapply fold_try_sound; eauto. intros v Hv. apply fits_desn, Si, Hv.
  - eapply fold_try_sound; eauto. intros v Hv. apply fits_flat, Si, Hv.
Qed.

(** When every variable's value fits its shape in [G], an expression costs
    no more than its cost bound and its value fits its shape. *)
Theorem ebound_sound : forall e n G s c, ebound n G e = Some (s, c) -> gfresh n G ->
  forall E sg, envb G E sg ->
  costs_le (eval_b E e) (eval E e) (beval sg c) /\
  (forall v, eval E e = Some v -> fits sg v s).
Proof.
  induction e as [x | v t | o a IHa | o a IHa d IHd | a IHa d IHd | a IHa | a IHa
                 | tr a IHa | tl a IHa | a IHa x l IHl y r IHr | c0 IHc a IHa d IHd
                 | x a IHa d IHd | t | h IHh tl IHtl | l IHl i IHi x acc body IHbody];
    intros n G s c Hb HG E sg HE; simpl in Hb.
  - (* EVar *)
    destruct (lookup G x) as [p|] eqn:L; inversion Hb; subst.
    destruct (HE x _ L) as [v [Lv Sv]].
    cbn [eval_b eval]. rewrite Lv. split.
    + eapply le_weaken; [bstep; bstep | cbn [beval]; lia].
    + intros w Hw. inversion Hw; subst. exact Sv.
  - (* EConst *)
    inversion Hb; subst. cbn [eval_b eval]. split.
    + eapply le_weaken; [bstep; bstep | cbn [beval]; lia].
    + intros w Hw. inversion Hw; subst. apply fits_shape_of.
  - (* EUn *)
    destruct (ebound n G a) as [[sa ca]|] eqn:Ha; [| discriminate].
    assert (Hu : uok o = true) by reflexivity.
    inversion Hb; subst.
    destruct (IHa _ _ _ _ Ha HG E sg HE) as [Ca Sa].
    cbn [eval_b eval].
    destruct (eval E a) as [va|] eqn:Ea; try rewrite Ea in Ca.
    + destruct (unop_le o va (flat sa) sg Hu (fits_flat _ _ _ (Sa va eq_refl))) as [Co So]. split.
      * eapply le_weaken; [bstep; eapply rbind_some_le; [exact Ca | exact Co] | cbn [beval]; lia].
      * intros w Hw. exact (ushape_fits o va sa w sg Hu (Sa va eq_refl) Hw).
    + split; [eapply le_weaken; [bstep; apply rbind_none_le; exact Ca | cbn [beval]; lia] | nosome].
  - (* EBin *)
    destruct (ebound n G a) as [[sa ca]|] eqn:Ha; [| discriminate].
    destruct (ebound n G d) as [[sd cd]|] eqn:Hd; [| discriminate].
    destruct (bok o) eqn:Hbo; inversion Hb; subst.
    destruct (IHa _ _ _ _ Ha HG E sg HE) as [Ca Sa].
    destruct (IHd _ _ _ _ Hd HG E sg HE) as [Cd Sd].
    cbn [eval_b eval].
    destruct (eval E a) as [va|] eqn:Ea; try rewrite Ea in Ca.
    + destruct (eval E d) as [vd|] eqn:Ed; try rewrite Ed in Cd.
      * destruct (binop_le o va vd (flat sa) (flat sd) sg Hbo (fits_flat _ _ _ (Sa va eq_refl))
                    (fits_flat _ _ _ (Sd vd eq_refl))) as [Co So]. split.
        -- eapply le_weaken; [bstep; eapply rbind_some_le; [exact Ca |];
             eapply rbind_some_le; [exact Cd | exact Co] | cbn [beval]; lia].
        -- intros w Hw. exact (bshape_fits o va vd sa sd w sg Hbo (Sa va eq_refl) (Sd vd eq_refl) Hw).
      * split; [| nosome].
        eapply le_weaken; [bstep; eapply rbind_some_le; [exact Ca |];
          apply rbind_none_le; exact Cd | cbn [beval]; lia].
    + split; [eapply le_weaken; [bstep; apply rbind_none_le; exact Ca | cbn [beval]; lia] | nosome].
  - (* EPair *)
    destruct (ebound n G a) as [[sa ca]|] eqn:Ha; [| discriminate].
    destruct (ebound n G d) as [[sd cd]|] eqn:Hd; inversion Hb; subst.
    destruct (IHa _ _ _ _ Ha HG E sg HE) as [Ca Sa].
    destruct (IHd _ _ _ _ Hd HG E sg HE) as [Cd Sd].
    cbn [eval_b eval].
    destruct (eval E a) as [va|] eqn:Ea; try rewrite Ea in Ca.
    + destruct (eval E d) as [vd|] eqn:Ed; try rewrite Ed in Cd.
      * split.
        -- eapply le_weaken; [bstep; eapply rbind_some_le; [exact Ca |];
             eapply rbind_some_le; [exact Cd | bstep] | cbn [beval]; lia].
        -- intros w Hw. inversion Hw; subst. simpl. split; auto.
      * split; [| nosome].
        eapply le_weaken; [bstep; eapply rbind_some_le; [exact Ca |];
          apply rbind_none_le; exact Cd | cbn [beval]; lia].
    + split; [eapply le_weaken; [bstep; apply rbind_none_le; exact Ca | cbn [beval]; lia] | nosome].
  - (* EFst *)
    destruct (ebound n G a) as [[sa ca]|] eqn:Ha; inversion Hb; subst.
    destruct (IHa _ _ _ _ Ha HG E sg HE) as [Ca Sa].
    cbn [eval_b eval].
    destruct (eval E a) as [va|] eqn:Ea; try rewrite Ea in Ca.
    + specialize (Sa va eq_refl). split.
      * eapply le_weaken; [bstep; eapply rbind_some_le; [exact Ca | destruct va; bstep] | cbn [beval]; lia].
      * intros w Hw. destruct va; inversion Hw; subst. eapply fits_fst. exact Sa.
    + split; [eapply le_weaken; [bstep; apply rbind_none_le; exact Ca | cbn [beval]; lia] | nosome].
  - (* ESnd *)
    destruct (ebound n G a) as [[sa ca]|] eqn:Ha; inversion Hb; subst.
    destruct (IHa _ _ _ _ Ha HG E sg HE) as [Ca Sa].
    cbn [eval_b eval].
    destruct (eval E a) as [va|] eqn:Ea; try rewrite Ea in Ca.
    + specialize (Sa va eq_refl). split.
      * eapply le_weaken; [bstep; eapply rbind_some_le; [exact Ca | destruct va; bstep] | cbn [beval]; lia].
      * intros w Hw. destruct va; inversion Hw; subst. eapply fits_snd. exact Sa.
    + split; [eapply le_weaken; [bstep; apply rbind_none_le; exact Ca | cbn [beval]; lia] | nosome].
  - (* EInl *)
    destruct (ebound n G a) as [[sa ca]|] eqn:Ha; inversion Hb; subst.
    destruct (IHa _ _ _ _ Ha HG E sg HE) as [Ca Sa].
    cbn [eval_b eval].
    destruct (eval E a) as [va|] eqn:Ea; try rewrite Ea in Ca.
    + split.
      * eapply le_weaken; [bstep; eapply rbind_some_le; [exact Ca | bstep] | cbn [beval]; lia].
      * intros w Hw. inversion Hw; subst. pose proof (fits_flat _ _ _ (Sa va eq_refl)).
        cbn [fits vsize beval]. lia.
    + split; [eapply le_weaken; [bstep; apply rbind_none_le; exact Ca | cbn [beval]; lia] | nosome].
  - (* EInr *)
    destruct (ebound n G a) as [[sa ca]|] eqn:Ha; inversion Hb; subst.
    destruct (IHa _ _ _ _ Ha HG E sg HE) as [Ca Sa].
    cbn [eval_b eval].
    destruct (eval E a) as [va|] eqn:Ea; try rewrite Ea in Ca.
    + split.
      * eapply le_weaken; [bstep; eapply rbind_some_le; [exact Ca | bstep] | cbn [beval]; lia].
      * intros w Hw. inversion Hw; subst. pose proof (fits_flat _ _ _ (Sa va eq_refl)).
        cbn [fits vsize beval]. lia.
    + split; [eapply le_weaken; [bstep; apply rbind_none_le; exact Ca | cbn [beval]; lia] | nosome].
  - (* ECase *)
    destruct (ebound n G a) as [[sa ca]|] eqn:Ha; [| discriminate].
    destruct (ebound n ((x, SL (flat sa)) :: G) l) as [[sl cl]|] eqn:Hl; [| discriminate].
    destruct (ebound n ((y, SL (flat sa)) :: G) r) as [[sr cr]|] eqn:Hr; inversion Hb; subst.
    destruct (ebound_fresh _ _ _ _ _ Ha HG) as [Fa _].
    assert (Fx : sfresh n (SL (flat sa)) = true) by (simpl; apply flat_fresh; exact Fa).
    destruct (IHa _ _ _ _ Ha HG E sg HE) as [Ca Sa].
    cbn [eval_b eval].
    destruct (eval E a) as [va|] eqn:Ea; try rewrite Ea in Ca.
    + pose proof (fits_flat _ _ _ (Sa va eq_refl)) as Sva.
      destruct va as [| | | | | w | w | |];
        try (split; [eapply le_weaken; [bstep; eapply rbind_some_le; [exact Ca | bstep] | cbn [beval]; lia]
                    | nosome]; fail).
      * cbn [vsize] in Sva.
        assert (Fw : fits sg w (SL (flat sa))) by (cbn [fits]; lia).
        destruct (IHl _ _ _ _ Hl (gfresh_cons _ _ _ _ HG Fx) ((x, w) :: E) sg
                    (envb_cons _ _ _ _ _ _ HE Fw)) as [Cl Sl].
        split.
        -- eapply le_weaken; [bstep; eapply rbind_some_le; [exact Ca | exact Cl] | cbn [beval]; lia].
        -- intros v Hv. apply fits_join_l. exact (Sl v Hv).
      * cbn [vsize] in Sva.
        assert (Fw : fits sg w (SL (flat sa))) by (cbn [fits]; lia).
        destruct (IHr _ _ _ _ Hr (gfresh_cons _ _ _ _ HG Fx) ((y, w) :: E) sg
                    (envb_cons _ _ _ _ _ _ HE Fw)) as [Cr Sr].
        split.
        -- eapply le_weaken; [bstep; eapply rbind_some_le; [exact Ca | exact Cr] | cbn [beval]; lia].
        -- intros v Hv. apply fits_join_r. exact (Sr v Hv).
    + split; [eapply le_weaken; [bstep; apply rbind_none_le; exact Ca | cbn [beval]; lia] | nosome].
  - (* EIf *)
    destruct (ebound n G c0) as [[sc cc]|] eqn:Hc; [| discriminate].
    destruct (ebound n G a) as [[sa ca]|] eqn:Ha; [| discriminate].
    destruct (ebound n G d) as [[sd cd]|] eqn:Hd; inversion Hb; subst.
    destruct (IHc _ _ _ _ Hc HG E sg HE) as [Cc _].
    destruct (IHa _ _ _ _ Ha HG E sg HE) as [Ca Sa].
    destruct (IHd _ _ _ _ Hd HG E sg HE) as [Cd Sd].
    cbn [eval_b eval].
    destruct (eval E c0) as [vc|] eqn:Ec; try rewrite Ec in Cc.
    + destruct vc as [| [|] | | | | | | |];
        try (split; [eapply le_weaken; [bstep; eapply rbind_some_le; [exact Cc | bstep] | cbn [beval]; lia]
                    | nosome]; fail).
      * split.
        -- eapply le_weaken; [bstep; eapply rbind_some_le; [exact Cc | exact Ca] | cbn [beval]; lia].
        -- intros v Hv. apply fits_join_l. exact (Sa v Hv).
      * split.
        -- eapply le_weaken; [bstep; eapply rbind_some_le; [exact Cc | exact Cd] | cbn [beval]; lia].
        -- intros v Hv. apply fits_join_r. exact (Sd v Hv).
    + split; [eapply le_weaken; [bstep; apply rbind_none_le; exact Cc | cbn [beval]; lia] | nosome].
  - (* ELet *)
    destruct (ebound n G a) as [[sa ca]|] eqn:Ha; [| discriminate].
    destruct (ebound n ((x, sa) :: G) d) as [[sd cd]|] eqn:Hd; inversion Hb; subst.
    destruct (ebound_fresh _ _ _ _ _ Ha HG) as [Fa _].
    destruct (IHa _ _ _ _ Ha HG E sg HE) as [Ca Sa].
    cbn [eval_b eval].
    destruct (eval E a) as [va|] eqn:Ea; try rewrite Ea in Ca.
    + destruct (IHd _ _ _ _ Hd (gfresh_cons _ _ _ _ HG Fa) ((x, va) :: E) sg
                  (envb_cons _ _ _ _ _ _ HE (Sa va eq_refl))) as [Cd Sd].
      split.
      * eapply le_weaken; [bstep; eapply rbind_some_le; [exact Ca | exact Cd] | cbn [beval]; lia].
      * exact Sd.
    + split; [eapply le_weaken; [bstep; apply rbind_none_le; exact Ca | cbn [beval]; lia] | nosome].
  - (* ENil *)
    inversion Hb; subst. cbn [eval_b eval]. split.
    + eapply le_weaken; [bstep; bstep | cbn [beval]; lia].
    + intros w Hw. inversion Hw; subst. cbn [fits vlist length beval]. split; [lia | intros h []].
  - (* ECons *)
    destruct (ebound n G h) as [[sa ca]|] eqn:Ha; [| discriminate].
    destruct (ebound n G tl) as [[sd cd]|] eqn:Hd; inversion Hb; subst.
    destruct (IHh _ _ _ _ Ha HG E sg HE) as [Ca Sa].
    destruct (IHtl _ _ _ _ Hd HG E sg HE) as [Cd Sd].
    cbn [eval_b eval].
    destruct (eval E h) as [va|] eqn:Ea; try rewrite Ea in Ca.
    + destruct (eval E tl) as [vd|] eqn:Ed; try rewrite Ed in Cd.
      * split.
        -- eapply le_weaken; [bstep; eapply rbind_some_le; [exact Ca |];
             eapply rbind_some_le; [exact Cd | bstep] | cbn [beval]; lia].
        -- intros w Hw. inversion Hw; subst. apply fits_cons; [apply Sa | apply Sd]; reflexivity.
      * split; [| nosome].
        eapply le_weaken; [bstep; eapply rbind_some_le; [exact Ca |];
          apply rbind_none_le; exact Cd | cbn [beval]; lia].
    + split; [eapply le_weaken; [bstep; apply rbind_none_le; exact Ca | cbn [beval]; lia] | nosome].
  - (* EFold *)
    destruct (ebound n G l) as [[sl cl]|] eqn:Hl; [| discriminate].
    destruct (ebound n G i) as [[si ci]|] eqn:Hi; [| discriminate].
    destruct (IHl _ _ _ _ Hl HG E sg HE) as [Cl Sl].
    destruct (IHi _ _ _ _ Hi HG E sg HE) as [Ci Si].
    destruct (ebound_fresh _ _ _ _ _ Hl HG) as [Fsl _].
    destruct (fold_all n G sl cl si ci x acc body (fun n' G' => ebound n' G' body)) as [[sb cb]|] eqn:HB; [| discriminate].
    injection Hb as <- <-.
    enough (costs_le (eval_b E (EFold l i x acc body)) (eval E (EFold l i x acc body)) (beval sg cb) /\
      (forall v, eval E (EFold l i x acc body) = Some v -> fits sg v sb)) as [Cb Sb].
    { split; [rewrite bsimpl_eval; exact Cb | intros v Hv; apply ssimpl_fits; eapply enum_refine_fits; eauto]. }
    rename HB into Hb. unfold fold_all, memo_eb in Hb.
    assert (Old : fold_try n G sl cl si ci x acc (fun n' G' => ebound n' G' body) = Some (sb, cb) \/
                  fold_fallback n G sl cl si ci x acc (fun n' G' => ebound n' G' body) = Some (sb, cb) ->
                  costs_le (eval_b E (EFold l i x acc body)) (eval E (EFold l i x acc body)) (beval sg cb) /\
                  (forall v, eval E (EFold l i x acc body) = Some v -> fits sg v sb)).
    { intros [T | T].
      - exact (fold_try_sound n G sl cl si ci x acc body sb cb l i T HG Fsl IHbody E sg HE Cl Sl Ci Si).
      - exact (fold_fallback_sound n G sl cl si ci x acc body sb cb l i T HG Fsl IHbody E sg HE Cl Sl Ci Si). }
    destruct sl as [b | s1 s2 | b | nl e];
      try (cbv beta iota in Hb; match type of Hb with context [fold_try n G ?sl0 cl si ci x acc ?eb0] =>
             destruct (fold_try n G sl0 cl si ci x acc eb0) as [[s1' c1']|] eqn:T1 end; cbv beta iota in Hb;
           [injection Hb as <- <-; apply Old; left; first [exact T1 | reflexivity] | apply Old; right; exact Hb]).
    cbv beta iota in Hb.
    destruct (fold_list n G nl e cl si ci x acc (fun n' G' => ebound n' G' body)) as [[sf cf]|] eqn:VL.
    { injection Hb as <- <-. exact (fold_list_sound n G nl e cl si ci x acc body sf cf l i VL HG Fsl IHbody E sg HE Cl Sl Ci Si). }
    destruct (fold_collect n G nl e cl si ci x acc body (fun n' G' => ebound n' G' body)) as [[sf cf]|] eqn:VC.
    { injection Hb as <- <-. exact (fold_collect_sound n G nl e cl si ci x acc body sf cf l i VC HG Fsl IHbody E sg HE Cl Sl Ci Si). }
    destruct (fold_fixed n G nl e cl si ci x acc (fun n' G' => ebound n' G' body)) as [[sf cf]|] eqn:VF.
    { injection Hb as <- <-. exact (fold_fixed_sound n G nl e cl si ci x acc body sf cf l i VF HG Fsl IHbody E sg HE Cl Sl Ci Si). }
    destruct (fold_v n G nl e cl si ci x acc (fun n' G' => ebound n' G' body)) as [[s1' c1']|] eqn:V1.
      { injection Hb as <- <-. exact (fold_v_sound n G nl e cl si ci x acc body s1' c1' l i V1 HG Fsl IHbody E sg HE Cl Sl Ci Si). }
      destruct (fold_v n G nl e cl (desn si) ci x acc (fun n' G' => ebound n' G' body)) as [[s1' c1']|] eqn:V2.
      { injection Hb as <- <-. exact (fold_v_sound n G nl e cl (desn si) ci x acc body s1' c1' l i V2 HG Fsl IHbody E sg HE Cl Sl Ci
                                        (fun v Hv => fits_desn _ _ _ (Si v Hv))). }
      destruct (fold_try n G (SV nl e) cl si ci x acc (fun n' G' => ebound n' G' body)) as [[s1' c1']|] eqn:T1; cbv beta iota in Hb;
        [injection Hb as <- <-; apply Old; left; first [exact T1 | reflexivity] | apply Old; right; exact Hb].
Qed.

(** So with any budget at least the cost bound, [eval_b] does not give up. *)
Corollary ebound_enough : forall e n G s c E sg b,
  ebound n G e = Some (s, c) -> gfresh n G -> envb G E sg -> beval sg c <= b ->
  eval_b E e b <> ROver.
Proof.
  intros e n G s c E sg b Hb HG HE Hle.
  destruct (ebound_sound e n G s c Hb HG E sg HE) as [[k [Hk Hkle]] _].
  rewrite Hk. unfold run.
  replace (Nat.leb k b) with true by (symmetry; apply Nat.leb_le; lia).
  destruct (eval E e); discriminate.
Qed.

(** ** Rules

    A rule's bound: every expression it evaluates (bindings, guards, head
    arguments, its aggregate), each variable of the rule a symbol of its own,
    and the costs added up. [rule_bound_sound]: whenever the rule's variables
    have values, evaluating all of its expressions costs no more than the
    bound, with each symbol the size of its variable's value. A program is
    bounded when every rule is ([prog_bounded]). *)

Fixpoint fvs (bound : list string) (e : expr) : list string :=
  match e with
  | EVar x => if existsb (String.eqb x) bound then [] else [x]
  | EConst _ _ | ENil _ => []
  | EUn _ a | EFst a | ESnd a | EInl _ a | EInr _ a => fvs bound a
  | EBin _ a b | EPair a b | ECons a b => fvs bound a ++ fvs bound b
  | EIf c a b => fvs bound c ++ fvs bound a ++ fvs bound b
  | ECase a x l y r => fvs bound a ++ fvs (x :: bound) l ++ fvs (y :: bound) r
  | ELet x a b => fvs bound a ++ fvs (x :: bound) b
  | EFold l i x acc b => fvs bound l ++ fvs bound i ++ fvs (x :: acc :: bound) b
  end.

Definition lit_exprs (l : literal) : list expr :=
  match l with LBind _ e | LGuard e => [e] | _ => [] end.

Definition rule_exprs (r : rule) : list expr :=
  flat_map lit_exprs (body r) ++ head_args r ++ match ragg r with Some e => [e] | None => [] end.

Definition lit_vars (l : literal) : list string :=
  match l with LPos _ ps => pat_vars ps | LBind x _ => [x] | _ => [] end.

Definition rule_vars (r : rule) : list string :=
  flat_map lit_vars (body r) ++ flat_map (fvs []) (rule_exprs r).

Fixpoint gsyms (k : nat) (xs : list string) : list (string * shape) :=
  match xs with [] => [] | x :: xs' => (x, SL (BV k)) :: gsyms (S k) xs' end.

Fixpoint sum_costs (n : nat) (G : list (string * shape)) (es : list expr) : option bexp :=
  match es with
  | [] => Some (BC 0)
  | e :: es' =>
      match ebound n G e, sum_costs n G es' with
      | Some (_, c), Some t => Some (BAdd c t)
      | _, _ => None
      end
  end.

Definition rule_bound (r : rule) : option bexp :=
  let xs := rule_vars r in sum_costs (List.length xs) (gsyms 0 xs) (rule_exprs r).

Definition rules_of (p : prog) : list rule := concat (strata p) ++ next_rules p.

Definition prog_bounded (p : prog) : bool :=
  forallb (fun r => match rule_bound r with Some _ => true | None => false end) (rules_of p).

(** The sizes of the values of the variables [xs], as symbols [0, 1, ...]. *)
Definition rsg (E : env) (xs : list string) : nat -> nat :=
  fun i => match lookup E (nth i xs ""%string) with Some v => vsize v | None => 0 end.

Lemma gsyms_lookup : forall xs k x p, lookup (gsyms k xs) x = Some p ->
  exists i, p = SL (BV (k + i)) /\ nth i xs ""%string = x /\ i < List.length xs.
Proof.
  induction xs as [|y xs IH]; simpl; intros k x p H; [discriminate |].
  destruct (String.eqb x y) eqn:E.
  - apply String.eqb_eq in E. subst. inversion H; subst. exists 0. split; [f_equal; f_equal; lia | split; [reflexivity | lia]].
  - destruct (IH (S k) x p H) as [i [-> [N L]]]. exists (S i). split; [f_equal; f_equal; lia | split; [exact N | lia]].
Qed.

Lemma gsyms_in : forall xs k x p, In (x, p) (gsyms k xs) -> exists i, p = SL (BV (k + i)) /\ i < List.length xs.
Proof.
  induction xs as [|y xs IH]; simpl; intros k x p H; [contradiction |].
  destruct H as [H | H].
  - inversion H; subst. exists 0. split; [f_equal; f_equal; lia | lia].
  - destruct (IH (S k) x p H) as [i [-> L]]. exists (S i). split; [f_equal; f_equal; lia | lia].
Qed.

Lemma gsyms_fresh : forall xs, gfresh (List.length xs) (gsyms 0 xs).
Proof.
  intros xs x p H. destruct (gsyms_in xs 0 x p H) as [i [-> L]]. simpl. apply Nat.ltb_lt. lia.
Qed.

Lemma gsyms_envb : forall xs E, (forall x, In x xs -> exists v, lookup E x = Some v) ->
  envb (gsyms 0 xs) E (rsg E xs).
Proof.
  intros xs E H x p Hx. destruct (gsyms_lookup xs 0 x p Hx) as [i [-> [N L]]].
  assert (In x xs) by (rewrite <- N; apply nth_In; exact L).
  destruct (H x H0) as [v Hv]. exists v. split; [exact Hv |].
  simpl. unfold rsg. rewrite N, Hv. lia.
Qed.

Lemma sum_costs_sound : forall es n G T, sum_costs n G es = Some T -> gfresh n G ->
  forall E sg, envb G E sg ->
  exists cs, Forall2 (fun e c => costs (eval_b E e) (eval E e) c) es cs /\ list_sum cs <= beval sg T.
Proof.
  induction es as [|e es IH]; simpl; intros n G T H HG E sg HE.
  - inversion H; subst. exists []. split; [constructor | simpl; lia].
  - destruct (ebound n G e) as [[s c]|] eqn:He; [| discriminate].
    destruct (sum_costs n G es) as [t|] eqn:Ht; [| discriminate].
    inversion H; subst.
    destruct (ebound_sound e n G s c He HG E sg HE) as [[k [Hk Hle]] _].
    destruct (IH n G t Ht HG E sg HE) as [cs [F S]].
    exists (k :: cs). split; [constructor; assumption | simpl; lia].
Qed.

(** Evaluating all of a bounded rule's expressions, in any environment where
    its variables have values, costs no more than its bound. *)
Theorem rule_bound_sound : forall r C, rule_bound r = Some C ->
  forall E, (forall x, In x (rule_vars r) -> exists v, lookup E x = Some v) ->
  exists cs, Forall2 (fun e c => costs (eval_b E e) (eval E e) c) (rule_exprs r) cs /\
    list_sum cs <= beval (rsg E (rule_vars r)) C.
Proof.
  intros r C H E HE. unfold rule_bound in H.
  eapply sum_costs_sound; [exact H | apply gsyms_fresh | apply gsyms_envb; exact HE].
Qed.

Corollary prog_bounded_rules : forall p, prog_bounded p = true ->
  forall r, In r (rules_of p) -> exists C, rule_bound r = Some C.
Proof.
  intros p H r Hr. unfold prog_bounded in H. rewrite forallb_forall in H.
  specialize (H r Hr). destruct (rule_bound r) as [C|]; [eauto | discriminate].
Qed.

(** ** Bounds as polynomials

    What [ol check --bounds] prints: a bound as a sum of monomials, a maximum
    counted as the sum of its sides, equal monomials merged.
    [rule_poly_sound]: the polynomial is at least the bound. *)

Definition mono := list nat.
Definition poly := list (mono * nat).

Fixpoint meval (sg : nat -> nat) (m : mono) : nat :=
  match m with [] => 1 | i :: m' => sg i * meval sg m' end.

Definition peval (sg : nat -> nat) (p : poly) : nat :=
  list_sum (map (fun t => snd t * meval sg (fst t)) p).

Fixpoint minsert (i : nat) (m : mono) : mono :=
  match m with
  | [] => [i]
  | j :: m' => if Nat.leb i j then i :: m else j :: minsert i m'
  end.

Fixpoint mmul (a b : mono) : mono :=
  match a with [] => b | i :: a' => minsert i (mmul a' b) end.

Lemma minsert_eval : forall sg i m, meval sg (minsert i m) = sg i * meval sg m.
Proof.
  induction m as [|j m IH]; simpl; [reflexivity |].
  destruct (Nat.leb i j); simpl; [reflexivity |]. rewrite IH. lia.
Qed.

Lemma mmul_eval : forall sg a b, meval sg (mmul a b) = meval sg a * meval sg b.
Proof. induction a as [|i a IH]; intros b; simpl; [lia |]. rewrite minsert_eval, IH. lia. Qed.

Lemma peval_app : forall sg p q, peval sg (p ++ q) = peval sg p + peval sg q.
Proof. intros. unfold peval. rewrite map_app, list_sum_app. reflexivity. Qed.

Definition pmul (p q : poly) : poly :=
  flat_map (fun t => map (fun u => (mmul (fst t) (fst u), snd t * snd u)) q) p.

Lemma peval_scale : forall sg m c q,
  peval sg (map (fun u => (mmul m (fst u), c * snd u)) q) = c * meval sg m * peval sg q.
Proof.
  induction q as [|u q IH]; simpl; unfold peval in *; simpl; [lia |].
  rewrite IH, mmul_eval. nia.
Qed.

Lemma peval_mul : forall sg p q, peval sg (pmul p q) = peval sg p * peval sg q.
Proof.
  induction p as [|t p IH]; intros q; unfold pmul in *; simpl; [reflexivity |].
  rewrite peval_app, IH, peval_scale. unfold peval. simpl. nia.
Qed.

Definition mono_eqb (a b : mono) : bool := if list_eq_dec Nat.eq_dec a b then true else false.

Fixpoint padd1 (t : mono * nat) (p : poly) : poly :=
  match p with
  | [] => [t]
  | u :: p' => if mono_eqb (fst t) (fst u) then (fst u, snd t + snd u) :: p' else u :: padd1 t p'
  end.

Lemma padd1_eval : forall sg t p, peval sg (padd1 t p) = snd t * meval sg (fst t) + peval sg p.
Proof.
  induction p as [|u p IH]; simpl; unfold peval in *; simpl; [lia |].
  unfold mono_eqb. destruct (list_eq_dec Nat.eq_dec (fst t) (fst u)) as [E|E]; simpl.
  - rewrite E. lia.
  - rewrite IH. lia.
Qed.

Definition pnorm (p : poly) : poly :=
  filter (fun t => negb (Nat.eqb (snd t) 0)) (fold_right padd1 [] p).

Lemma pnorm_eval : forall sg p, peval sg (pnorm p) = peval sg p.
Proof.
  intros sg p. unfold pnorm.
  assert (F : forall q, peval sg (filter (fun t => negb (Nat.eqb (snd t) 0)) q) = peval sg q).
  { induction q as [|u q IH]; [reflexivity |]. simpl.
    destruct (Nat.eqb (snd u) 0) eqn:E; simpl; unfold peval in *; simpl.
    - apply Nat.eqb_eq in E. rewrite E, IH. lia.
    - rewrite IH. reflexivity. }
  rewrite F. induction p as [|t p IH]; [reflexivity |]. simpl. rewrite padd1_eval, IH.
  unfold peval. simpl. reflexivity.
Qed.

(** Like terms are combined after every step, so a bound such as a literal
    list's length, [1 + (1 + ...)], stays one term instead of multiplying the
    number of terms in every product it appears in. *)
Fixpoint bpoly (b : bexp) : poly :=
  match b with
  | BC 0 => []
  | BC k => [([], k)]
  | BV i => [([i], 1)]
  | BAdd p q | BMax p q => pnorm (bpoly p ++ bpoly q)
  | BMul p q => pnorm (pmul (bpoly p) (bpoly q))
  | BW p => pnorm (([], 1) :: bpoly p)
  | BDiv16 p => bpoly p
  | BShowC p => pnorm (([], k_show1) :: pmul [([], k_show)] (pmul (bpoly p) (bpoly p)))
  end.

Lemma bpoly_le : forall b sg, beval sg b <= peval sg (bpoly b).
Proof.
  induction b as [c|j|p IHp q IHq|p IHp q IHq|p IHp q IHq|p IHp|p IHp|p IHp]; intros sg; cbn [beval bpoly];
    try rewrite pnorm_eval.
  - destruct c; unfold peval; simpl; lia.
  - unfold peval. simpl. lia.
  - rewrite peval_app. specialize (IHp sg). specialize (IHq sg). lia.
  - rewrite peval_mul. apply Nat.mul_le_mono; auto.
  - rewrite peval_app. specialize (IHp sg). specialize (IHq sg). lia.
  - specialize (IHp sg). pose proof (wds_le (beval sg p)). unfold peval in *. simpl. lia.
  - specialize (IHp sg). pose proof (Nat.div_le_upper_bound (beval sg p) 16 (beval sg p) ltac:(lia) ltac:(lia)). lia.
  - specialize (IHp sg).
    change (peval sg (([], k_show1) :: pmul [([], k_show)] (pmul (bpoly p) (bpoly p))))
      with (k_show1 * 1 + peval sg (pmul [([], k_show)] (pmul (bpoly p) (bpoly p)))).
    rewrite !peval_mul.
    change (peval sg [([], k_show)]) with (k_show * 1 + 0).
    pose proof (show_cost_le (beval sg p)).
    assert (beval sg p * beval sg p <= peval sg (bpoly p) * peval sg (bpoly p)) by (apply Nat.mul_le_mono; exact IHp).
    nia.
Qed.

Definition rule_poly (r : rule) : option poly :=
  match rule_bound r with Some C => Some (pnorm (bpoly C)) | None => None end.

Theorem rule_poly_sound : forall r p, rule_poly r = Some p ->
  exists C, rule_bound r = Some C /\ forall sg, beval sg C <= peval sg p.
Proof.
  intros r p H. unfold rule_poly in H. destruct (rule_bound r) as [C|]; [| discriminate].
  inversion H; subst. exists C. split; [reflexivity |]. intro sg. rewrite pnorm_eval. apply bpoly_le.
Qed.
