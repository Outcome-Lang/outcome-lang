(** * Partitioned state: ticks of different partitions, in parallel.

    [partition lobby, stage by l.] says that facts of [lobby] and [stage]
    belong to the partition named by their [l] column (a lobby). The compiler
    finds the views and outputs that follow from them, and gives the core a
    partition spec [sp]: for each partitioned relation, its partition column.
    All other relations (inputs, other state, views without one) are global.

    A rule is local ([rule_local]) when all the partitioned facts it reads
    (with or without [not]) are in one partition, named by one variable, and
    its head is in that partition too (or it reads no partitioned facts at
    all). An output that no rule reads (a reply, a message to a connection)
    may also be made from one partition without naming it ([proj_head]).
    Other rules read across partitions. A tick is local ([tick_local]) when
    none of those can fire: each has a positive literal over a relation that
    cannot have facts in this tick (it is not an input present in the tick,
    nor state, nor derived by a rule that can fire; [live]). So rules that
    read across partitions are fine as long as they react to an event (a
    message that creates a lobby, a restart): those ticks just run alone.

    Main results:
    - [tick_part], [run_part]: for a local tick, what the tick makes (its
      derived facts, next state and outputs) in any set of partitions, and
      globally, depends only on the state in those partitions and the global
      state. In particular ([tick_decompose]) the tick restricted to
      partition [q] is the tick of the state restricted to [q] (and global
      facts), restricted to [q]. Each fact of an output made from one
      partition without naming it comes from an instance of one of its rules
      that reads one partition ([proj_facts]), and [proj_out] computes those
      of the instances that read a chosen set of partitions.
    - [resolve_correct]: the scheduler's step. A tick computed on state [S],
      when the state has since become [cur] (other ticks of its batch were
      committed first), is brought up to date by running it again only on
      the partitions where [cur] differs from [S], on those partitions alone
      ([resolve]; [splice_state], [patch_out]); the result is exactly the tick
      on [cur]. A tick that is not local, or a change of global state, means
      running it again in full.
    - [sched_serial], [sched_outputs]: so a batch commits a serial run of its
      ticks, in order, each a tick of a reachable state. *)

From Stdlib Require Import ZArith String List Bool Lia Arith Sorting.Sorted.
From OC Require Import Types Order Expr Rules Safety Semantics Termination Parallel.
From OC Require Platform Static.
Import ListNotations.

(** ** Partitions *)

(** Each partitioned relation, with its partition column. *)
Definition pspec := list (rel * nat).

Definition pcol (sp : pspec) (r : rel) : option nat := lookup sp r.

(** The partition of a fact, or [None] for a global fact. *)
Definition part_of (sp : pspec) (f : fact) : option value :=
  match pcol sp (fst f) with Some i => nth_error (snd f) i | None => None end.

(** The facts kept by a choice [pi] of partitions: the global ones, and those
    of a partition [pi] holds of. *)
Definition kept (sp : pspec) (pi : value -> Prop) (f : fact) : Prop :=
  match part_of sp f with Some v => pi v | None => True end.

(** ** Local rules *)

Definition lit_atom (l : literal) : option (rel * list pat) :=
  match l with LPos x ps => Some (x, ps) | LNeg x ps => Some (x, ps) | _ => None end.

(** The partition variable shared by every partitioned atom of a body:
    [Some None] when it has none, [None] when they do not share one (a
    wildcard, a constant, two different variables). *)
Fixpoint body_var (sp : pspec) (ls : list literal) : option (option string) :=
  match ls with
  | [] => Some None
  | l :: ls' =>
      match body_var sp ls' with
      | None => None
      | Some v =>
          match lit_atom l with
          | None => Some v
          | Some (x, ps) =>
              match pcol sp x with
              | None => Some v
              | Some i =>
                  match nth_error ps i, v with
                  | Some (PVar y), None => Some (Some y)
                  | Some (PVar y), Some z => if String.eqb y z then Some v else None
                  | _, _ => None
                  end
              end
          end
      end
  end.

Definition rule_local (sp : pspec) (r : rule) : bool :=
  match body_var sp (body r) with
  | None => false
  | Some None => true
  | Some (Some x) =>
      match pcol sp (head r) with
      | Some i => match nth_error (head_args r) i with Some (EVar y) => String.eqb y x | _ => false end
      | None => false
      end
  end.

Lemma body_var_none : forall sp ls l x ps, body_var sp ls = Some None -> In l ls -> lit_atom l = Some (x, ps) ->
  pcol sp x = None.
Proof.
  intros sp ls. induction ls as [|l0 ls IH]; intros l x ps Hb Hin Ha; [destruct Hin |].
  simpl in Hb. destruct (body_var sp ls) as [v|] eqn:Hv; [| discriminate].
  destruct Hin as [<- | Hin].
  - rewrite Ha in Hb. destruct (pcol sp x) as [i|]; [| reflexivity].
    destruct (nth_error ps i) as [[y| |c]|], v as [z|]; try discriminate.
    destruct (String.eqb y z); discriminate.
  - destruct (lit_atom l0) as [[x0 ps0]|]; [| inversion Hb; subst; eapply IH; eauto].
    destruct (pcol sp x0) as [i|]; [| inversion Hb; subst; eapply IH; eauto].
    destruct (nth_error ps0 i) as [[y| |c]|], v as [z|]; try discriminate.
    destruct (String.eqb y z); discriminate.
Qed.

Lemma body_var_some : forall sp ls l x ps i y, body_var sp ls = Some (Some y) -> In l ls -> lit_atom l = Some (x, ps) ->
  pcol sp x = Some i -> nth_error ps i = Some (PVar y).
Proof.
  intros sp ls. induction ls as [|l0 ls IH]; intros l x ps i y Hb Hin Ha Hc; [destruct Hin |].
  simpl in Hb. destruct (body_var sp ls) as [v|] eqn:Hv; [| discriminate].
  destruct (lit_atom l0) as [[x0 ps0]|] eqn:Ha0.
  - destruct (pcol sp x0) as [i0|] eqn:Hc0.
    + destruct (nth_error ps0 i0) as [[y0| |c]|] eqn:Hn0; try (destruct v; discriminate).
      destruct v as [z|].
      * destruct (String.eqb y0 z) eqn:E; [| discriminate]. inversion Hb; subst z.
        apply String.eqb_eq in E. subst y0.
        destruct Hin as [<- | Hin]; [| eapply IH; eauto].
        rewrite Ha in Ha0. inversion Ha0; subst. rewrite Hc in Hc0. inversion Hc0; subst. exact Hn0.
      * inversion Hb; subst y0.
        destruct Hin as [<- | Hin].
        -- rewrite Ha in Ha0. inversion Ha0; subst. rewrite Hc in Hc0. inversion Hc0; subst. exact Hn0.
        -- exfalso. rewrite (body_var_none sp ls l x ps Hv Hin Ha) in Hc. discriminate.
    + inversion Hb; subst v. destruct Hin as [<- | Hin]; [| eapply IH; eauto].
      rewrite Ha in Ha0. inversion Ha0; subst. rewrite Hc in Hc0. discriminate.
  - inversion Hb; subst v. destruct Hin as [<- | Hin]; [| eapply IH; eauto]. rewrite Ha in Ha0. discriminate.
Qed.

(** ** Which relations can have facts in a tick *)

Definition pos_rels (ls : list literal) : list rel :=
  flat_map (fun l => match l with LPos x _ => [x] | _ => [] end) ls.

(** A rule that reads a relation outside [L] positively can never fire. *)
Definition blocked (L : list rel) (r : rule) : bool := existsb (fun x => negb (mem x L)) (pos_rels (body r)).

Definition live_step (rs : list rule) (L : list rel) : list rel :=
  fold_left (fun acc r => if blocked acc r || mem (head r) acc then acc else head r :: acc) rs L.

(* until nothing changes (or [n] rounds) *)
Fixpoint live_iter (n : nat) (rs : list rule) (L : list rel) : list rel :=
  match n with
  | O => L
  | S n' => let L' := live_step rs L in if Nat.eqb (length L') (length L) then L else live_iter n' rs L'
  end.

Definition all_rules (p : prog) : list rule := concat (strata p) ++ next_rules p.

Definition state_rels (D : list reldecl) : list rel :=
  map rname (filter (fun d => role_eqb (rrole d) State) D).

(** The relations that may have facts in a tick with inputs [inp]: its
    inputs, the state, and what rules that are not blocked derive. *)
Definition live (p : prog) (inp : db) : list rel :=
  live_iter (S (length (all_rules p))) (all_rules p) (map fst inp ++ state_rels (decls p)).

Definition closed_b (L : list rel) (rs : list rule) : bool :=
  forallb (fun r => blocked L r || mem (head r) L) rs.

(** The relations a body reads (with or without [not]). *)
Definition body_rels (ls : list literal) : list rel :=
  flat_map (fun l => match lit_atom l with Some (x, _) => [x] | None => [] end) ls.

(** An output made from the facts of one partition without naming it, like
    the reply to a request: no rule reads it, it is not state and has no
    partition column, and the rules that make it are plain. In a local tick
    each of those rules that can fire reads at most one partition (it need
    not keep its value), and the scheduler brings such facts up to date by
    the partition each of their rule instances read ([proj_out]). *)
Definition proj_head (sp : pspec) (p : prog) (h : rel) : bool :=
  has_role (decls p) Output (h, [])
  && negb (mem h (state_rels (decls p)))
  && match pcol sp h with Some _ => false | None => true end
  && forallb (fun r => negb (mem h (body_rels (body r)))) (all_rules p)
  && forallb (fun r => negb (String.eqb (head r) h)) (next_rules p)
  && forallb (fun r => negb (String.eqb (head r) h) || match ragg r with None => true | Some _ => false end)
             (concat (strata p)).

(** A tick is local when every rule that can fire is local or makes such an
    output. ([closed_b] checks that [live] found every relation that can
    have facts.) *)
Definition tick_local (sp : pspec) (p : prog) (inp : db) : bool :=
  let L := live p inp in
  closed_b L (all_rules p)
  && forallb (fun r => rule_local sp r
                       || (proj_head sp p (head r) && match body_var sp (body r) with None => false | Some _ => true end)
                       || blocked L r) (all_rules p)
  && forallb (fun x => negb (proj_head sp p x)) (map fst inp).

Lemma live_step_incl : forall rs L x, In x L -> In x (live_step rs L).
Proof.
  unfold live_step. intros rs. induction rs as [|r rs IH]; intros L x Hx; simpl; [exact Hx |].
  apply IH. destruct (blocked L r || mem (head r) L); [exact Hx | right; exact Hx].
Qed.

Lemma live_iter_incl : forall n rs L x, In x L -> In x (live_iter n rs L).
Proof.
  induction n as [|n IH]; intros rs L x Hx; simpl; [exact Hx |].
  destruct (Nat.eqb _ _); [exact Hx | apply IH, live_step_incl, Hx].
Qed.

(** Whether a tick is local depends only on which relations its inputs have. *)
Lemma tick_local_names : forall sp p a b, map fst a = map fst b -> tick_local sp p a = tick_local sp p b.
Proof. intros sp p a b H. unfold tick_local, live. rewrite H. reflexivity. Qed.

(** It depends only on the set of those relations, so the runtime remembers
    it for each set. *)
Definition same_rels (L1 L2 : list rel) : Prop := forall x, In x L1 <-> In x L2.

Lemma existsb_ext' : forall {A} (f g : A -> bool) l, (forall x, f x = g x) -> existsb f l = existsb g l.
Proof. intros A f g l H. induction l as [|x l IH]; simpl; [reflexivity | rewrite H, IH; reflexivity]. Qed.

Lemma forallb_ext' : forall {A} (f g : A -> bool) l, (forall x, f x = g x) -> forallb f l = forallb g l.
Proof. intros A f g l H. induction l as [|x l IH]; simpl; [reflexivity | rewrite H, IH; reflexivity]. Qed.

Lemma forallb_same : forall {A} (f : A -> bool) l1 l2, (forall x, In x l1 <-> In x l2) -> forallb f l1 = forallb f l2.
Proof.
  intros A f l1 l2 H. destruct (forallb f l1) eqn:E1, (forallb f l2) eqn:E2; auto.
  - rewrite forallb_forall in E1. rewrite <- E2. symmetry. apply forallb_forall. intros x Hx. apply E1, H, Hx.
  - rewrite forallb_forall in E2. rewrite <- E1. apply forallb_forall. intros x Hx. apply E2, H, Hx.
Qed.

Lemma mem_same : forall L1 L2 x, same_rels L1 L2 -> mem x L1 = mem x L2.
Proof.
  intros L1 L2 x H. destruct (mem x L1) eqn:E1, (mem x L2) eqn:E2; auto.
  - apply mem_In, H, mem_In in E1. congruence.
  - apply mem_In, H, mem_In in E2. congruence.
Qed.

Lemma blocked_same : forall L1 L2 r, same_rels L1 L2 -> blocked L1 r = blocked L2 r.
Proof.
  intros L1 L2 r H. unfold blocked. apply existsb_ext'. intros x. rewrite (mem_same L1 L2 x H). reflexivity.
Qed.

Lemma closed_same : forall L1 L2 rs, same_rels L1 L2 -> closed_b L1 rs = closed_b L2 rs.
Proof.
  intros L1 L2 rs H. unfold closed_b. apply forallb_ext'. intros r.
  rewrite (blocked_same L1 L2 r H), (mem_same L1 L2 (head r) H). reflexivity.
Qed.

Lemma live_step_app : forall rs L, exists added, live_step rs L = added ++ L.
Proof.
  unfold live_step. induction rs as [|r rs IH]; intros L; simpl; [exists []; reflexivity |].
  destruct (blocked L r || mem (head r) L).
  - apply IH.
  - destruct (IH (head r :: L)) as [a Ha]. exists (a ++ [head r]). rewrite Ha, <- app_assoc. reflexivity.
Qed.

Lemma live_step_closed : forall rs L, closed_b L rs = true -> live_step rs L = L.
Proof.
  unfold live_step, closed_b. induction rs as [|r rs IH]; intros L H; simpl in *; [reflexivity |].
  apply andb_true_iff in H as [H1 H2]. rewrite H1. apply IH, H2.
Qed.

Lemma live_step_grows : forall rs L, closed_b L rs = false -> length L < length (live_step rs L).
Proof.
  unfold live_step, closed_b. induction rs as [|r rs IH]; intros L H; simpl in *; [discriminate |].
  destruct (blocked L r || mem (head r) L) eqn:E; simpl in H.
  - apply IH, H.
  - destruct (live_step_app rs (head r :: L)) as [a Ha]. unfold live_step in Ha. rewrite Ha.
    rewrite length_app. simpl. lia.
Qed.

Lemma live_step_same : forall rs L1 L2, same_rels L1 L2 -> same_rels (live_step rs L1) (live_step rs L2).
Proof.
  unfold live_step. induction rs as [|r rs IH]; intros L1 L2 H; simpl; [exact H |].
  rewrite (blocked_same L1 L2 r H), (mem_same L1 L2 (head r) H).
  destruct (blocked L2 r || mem (head r) L2); apply IH; [exact H |].
  intros x. simpl. rewrite (H x). tauto.
Qed.

Lemma live_iter_same : forall n rs L1 L2, same_rels L1 L2 -> same_rels (live_iter n rs L1) (live_iter n rs L2).
Proof.
  induction n as [|n IH]; intros rs L1 L2 H; simpl; [exact H |].
  assert (Hs : forall L, Nat.eqb (length (live_step rs L)) (length L) = closed_b L rs).
  { intros L. destruct (closed_b L rs) eqn:E.
    - rewrite (live_step_closed rs L E). apply Nat.eqb_refl.
    - apply Nat.eqb_neq. pose proof (live_step_grows rs L E). lia. }
  rewrite !Hs, (closed_same L1 L2 rs H).
  destruct (closed_b L2 rs); [exact H | apply IH, live_step_same, H].
Qed.

Lemma tick_local_set : forall sp p a b, (forall x, In x (map fst a) <-> In x (map fst b)) ->
  tick_local sp p a = tick_local sp p b.
Proof.
  intros sp p a b H. unfold tick_local, live.
  assert (Hl : same_rels (live_iter (S (length (all_rules p))) (all_rules p) (map fst a ++ state_rels (decls p)))
                         (live_iter (S (length (all_rules p))) (all_rules p) (map fst b ++ state_rels (decls p)))).
  { apply live_iter_same. intros x. rewrite !in_app_iff, (H x). tauto. }
  rewrite (closed_same _ _ _ Hl). f_equal; [f_equal |].
  - apply forallb_ext'. intros r. rewrite (blocked_same _ _ r Hl). reflexivity.
  - apply forallb_same. exact H.
Qed.

Lemma live_base : forall p inp x, In x (map fst inp ++ state_rels (decls p)) -> In x (live p inp).
Proof. intros. unfold live. apply live_iter_incl. exact H. Qed.

Lemma pos_rels_in : forall ls x ps, In (LPos x ps) ls -> In x (pos_rels ls).
Proof.
  intros ls x ps H. unfold pos_rels. apply in_flat_map. exists (LPos x ps). split; [exact H | left; reflexivity].
Qed.

Lemma pos_rels_inv : forall ls x, In x (pos_rels ls) -> exists ps, In (LPos x ps) ls.
Proof.
  intros ls x H. unfold pos_rels in H. apply in_flat_map in H as [l [Hl Hx]].
  destruct l; try contradiction. destruct Hx as [<- | []]. eauto.
Qed.

Lemma not_blocked : forall L r, blocked L r = false -> forall x ps, In (LPos x ps) (body r) -> In x L.
Proof.
  unfold blocked. intros L r H x ps Hin.
  assert (Hx := pos_rels_in _ _ _ Hin).
  destruct (mem x L) eqn:E; [apply mem_In; exact E |].
  exfalso. assert (existsb (fun x => negb (mem x L)) (pos_rels (body r)) = true).
  { apply existsb_exists. exists x. rewrite E. auto. }
  congruence.
Qed.

Lemma blocked_inv : forall L r, blocked L r = true -> exists x ps, In (LPos x ps) (body r) /\ ~ In x L.
Proof.
  unfold blocked. intros L r H. apply existsb_exists in H as [x [Hx Hn]].
  apply pos_rels_inv in Hx as [ps Hps]. exists x, ps. split; [exact Hps |].
  intros Hin. apply mem_In in Hin. rewrite Hin in Hn. discriminate.
Qed.

(** A rule's consequence needs a fact for each relation it reads positively. *)
Lemma consequence_pos : forall P r f, consequence P r f ->
  forall x ps, In (LPos x ps) (body r) -> exists vs, P (x, vs).
Proof.
  unfold consequence. intros P r f H x ps Hin.
  assert (Hb : exists s, Forall (holds P s) (body r)).
  { destruct (ragg r) as [e|].
    - destruct H as [k [l [[v [s [Hs _]]] _]]]. eauto.
    - destruct H as [s [vs [Hs _]]]. eauto. }
  destruct Hb as [s Hs]. rewrite Forall_forall in Hs. destruct (Hs _ Hin) as [vs [Hv _]]. eauto.
Qed.

(** Every fact of a stratum's least model is of a live relation. *)
Lemma lm_live : forall L rs B M,
  least_model rs B M -> neg_frozen rs ->
  (forall r, In r rs -> blocked L r = false -> In (head r) L) ->
  (forall f, B f -> In (fst f) L) ->
  forall f, M f -> In (fst f) L.
Proof.
  intros L rs B M [HB [HC [HF Hmin]]] Hfz HL HBL.
  set (N := fun f => M f /\ In (fst f) L).
  assert (Hsub : sub M N).
  { apply Hmin.
    - intros f Hf. split; [apply HB, Hf | apply HBL, Hf].
    - intros r f Hr Hc. split.
      + apply (HC r f Hr). eapply consequence_transfer; [| | | exact Hc].
        * intros x ps vs _ [H _]. exact H.
        * intros x ps vs Hn Hm. split; [exact Hm |].
          destruct (HF _ Hm) as [H | H]; [apply HBL, H | exfalso; eapply frozen_neg; eauto].
        * intros Ha x ps vs Hl. split; [intros [H _]; exact H |].
          intros Hm. split; [exact Hm |].
          destruct (HF _ Hm) as [H | H]; [apply HBL, H | exfalso; eapply frozen_agg; eauto].
      + rewrite (consequence_head _ _ _ Hc). apply HL; [exact Hr |].
        destruct (blocked L r) eqn:Hbl; [| reflexivity].
        destruct (blocked_inv _ _ Hbl) as [x [ps [Hin Hx]]].
        destruct (consequence_pos _ _ _ Hc x ps Hin) as [vs [_ Hvs]]. contradiction.
    - intros f [Hf _]. apply HF, Hf. }
  intros f Hf. apply (Hsub f Hf).
Qed.

Lemma sm_live : forall L ss B M,
  strata_model ss B M -> Forall neg_frozen ss ->
  (forall s r, In s ss -> In r s -> blocked L r = false -> In (head r) L) ->
  (forall f, B f -> In (fst f) L) ->
  forall f, M f -> In (fst f) L.
Proof.
  intros L ss B M H. induction H as [B M HS | s ss B M1 M Hl Hm IH]; intros Hfz HL HBL f Hf.
  - apply HBL, HS, Hf.
  - inversion Hfz; subst. apply IH; auto.
    + intros s' r Hs' Hr. apply (HL s' r); [right |]; auto.
    + eapply lm_live; eauto. intros r Hr. apply (HL s r); [left |]; auto.
Qed.

(** ** Local rules read only kept facts *)

Lemma forall2_nth : forall {A B} (R : A -> B -> Prop) l1 l2 j a,
  Forall2 R l1 l2 -> nth_error l1 j = Some a -> exists b, nth_error l2 j = Some b /\ R a b.
Proof.
  intros A B R l1 l2 j a H. revert j. induction H as [|x y l1 l2 Hxy H IH]; intros j Hj.
  - destruct j; discriminate.
  - destruct j as [|j]; simpl in Hj; simpl.
    + inversion Hj; subst. exists y. split; [reflexivity | exact Hxy].
    + apply IH, Hj.
Qed.

Lemma eval_exprs_nth : forall s es vs i e,
  eval_exprs s es = Some vs -> nth_error es i = Some e -> exists v, eval s e = Some v /\ nth_error vs i = Some v.
Proof.
  induction es as [|e0 es IH]; intros vs i e H Hi; [destruct i; discriminate |].
  simpl in H. destruct (eval s e0) as [v0|] eqn:He0; [| discriminate].
  destruct (eval_exprs s es) as [vs0|] eqn:Hes; [| discriminate]. inversion H; subst.
  destruct i as [|i]; simpl in Hi; [inversion Hi; subst; eauto |].
  destruct (IH vs0 i e eq_refl Hi) as [v [Hv Hn]]. eauto.
Qed.

Lemma nth_error_app_l : forall {A} (l1 l2 : list A) i v, nth_error l1 i = Some v -> nth_error (l1 ++ l2) i = Some v.
Proof. intros A l1. induction l1 as [|x l1 IH]; intros l2 i v H; destruct i; simpl in *; try discriminate; auto. Qed.

(** In a local rule, the instance [s] that makes a kept fact with head
    values [vs] reads only kept facts. *)
Lemma local_reads_kept : forall sp pi r s vs ext,
  rule_local sp r = true -> eval_exprs s (head_args r) = Some vs -> kept sp pi (head r, vs ++ ext) ->
  forall l x ps ws, In l (body r) -> lit_atom l = Some (x, ps) -> Forall2 (pmatch s) ps ws -> kept sp pi (x, ws).
Proof.
  unfold rule_local, kept, part_of. simpl. intros sp pi r s vs ext Hloc Hvs Hk l x ps ws Hl Ha Hm.
  destruct (body_var sp (body r)) as [[y|]|] eqn:Hb; [| | discriminate].
  - destruct (pcol sp (head r)) as [i|] eqn:Hci; [| discriminate].
    destruct (nth_error (head_args r) i) as [e|] eqn:Hni; [| discriminate].
    assert (He : e = EVar y) by (destruct e; try discriminate; apply String.eqb_eq in Hloc; subst; reflexivity).
    subst e.
    destruct (pcol sp x) as [j|] eqn:Hcj; [| exact I].
    pose proof (body_var_some sp _ l x ps j y Hb Hl Ha Hcj) as Hpj.
    destruct (forall2_nth _ _ _ _ _ Hm Hpj) as [w [Hw Hpw]]. simpl in Hpw.
    destruct (eval_exprs_nth _ _ _ _ _ Hvs Hni) as [v [Hev Hv]]. simpl in Hev.
    rewrite Hpw in Hev. inversion Hev; subst w.
    rewrite (nth_error_app_l _ ext _ _ Hv) in Hk. rewrite Hw. exact Hk.
  - rewrite (body_var_none sp _ l x ps Hb Hl Ha). exact I.
Qed.

Lemma lit_transfer : forall sp pi P Q s l,
  (forall x ps ws, lit_atom l = Some (x, ps) -> Forall2 (pmatch s) ps ws -> kept sp pi (x, ws)) ->
  (forall x ps vs, l = LPos x ps -> kept sp pi (x, vs) -> P (x, vs) -> Q (x, vs)) ->
  (forall x ps vs, l = LNeg x ps -> kept sp pi (x, vs) -> Q (x, vs) -> P (x, vs)) ->
  holds P s l -> holds Q s l.
Proof.
  intros sp pi P Q s l Hk Hpos Hneg H. destruct l as [x ps | x ps | y e | e | y e]; simpl in *; auto.
  - destruct H as [ws [Hw Hm]]. exists ws. split; [| exact Hm].
    eapply Hpos; [reflexivity | eapply Hk; [reflexivity | exact Hm] | exact Hw].
  - intros [ws [Hw Hm]]. apply H. exists ws. split; [| exact Hm].
    eapply Hneg; [reflexivity | eapply Hk; [reflexivity | exact Hm] | exact Hw].
Qed.

(** A local rule's kept consequences depend only on the kept facts it reads. *)
Lemma local_transfer : forall sp pi P Q r f,
  rule_local sp r = true -> kept sp pi f ->
  (forall x ps vs, In (LPos x ps) (body r) -> kept sp pi (x, vs) -> P (x, vs) -> Q (x, vs)) ->
  (forall x ps vs, In (LNeg x ps) (body r) -> kept sp pi (x, vs) -> Q (x, vs) -> P (x, vs)) ->
  (ragg r <> None -> forall x ps vs, In (LPos x ps) (body r) \/ In (LNeg x ps) (body r) ->
     kept sp pi (x, vs) -> (P (x, vs) <-> Q (x, vs))) ->
  consequence P r f -> consequence Q r f.
Proof.
  unfold consequence. intros sp pi P Q r f Hloc Hkf Hpos Hneg Hagg H.
  destruct (ragg r) as [e|] eqn:Hra.
  - assert (Hne : Some e <> None) by discriminate.
    destruct H as [k [l [[v Hv] [Hs [Hmem Hf]]]]]. subst f.
    assert (Hiff : forall s, eval_exprs s (head_args r) = Some k ->
              (Forall (holds P s) (body r) <-> Forall (holds Q s) (body r))).
    { intros s Hk. rewrite !Forall_forall.
      assert (Hrd := local_reads_kept sp pi r s k [list_to_value l] Hloc Hk Hkf).
      split; intros Hall lit Hl; specialize (Hall lit Hl).
      - eapply lit_transfer; [intros x ps ws Ha Hm; eapply Hrd; eauto | | | exact Hall].
        + intros x ps vs Heq Hk' Hp. subst lit. apply (Hagg Hne x ps vs); auto.
        + intros x ps vs Heq Hk' Hq. subst lit. apply (Hagg Hne x ps vs); auto.
      - eapply lit_transfer; [intros x ps ws Ha Hm; eapply Hrd; eauto | | | exact Hall].
        + intros x ps vs Heq Hk' Hp. subst lit. apply (Hagg Hne x ps vs); auto.
        + intros x ps vs Heq Hk' Hq. subst lit. apply (Hagg Hne x ps vs); auto. }
    assert (Hg : forall w, agg_group P r e k w <-> agg_group Q r e k w).
    { intros w. unfold agg_group. split; intros [s [Hb [Hk He]]]; exists s; repeat split; auto;
        apply (Hiff s Hk); exact Hb. }
    exists k, l. repeat split; auto.
    + exists v. apply Hg, Hv.
    + intros Hw. apply Hg, Hmem, Hw.
    + intros Hw. apply Hmem, Hg, Hw.
  - destruct H as [s [vs [Hall [Hvs Hf]]]]. subst f.
    exists s, vs. split; [| split; auto].
    assert (Hkf' : kept sp pi (head r, vs ++ [])) by (rewrite app_nil_r; exact Hkf).
    assert (Hrd := local_reads_kept sp pi r s vs [] Hloc Hvs Hkf').
    rewrite Forall_forall in *. intros lit Hl.
    eapply lit_transfer; [intros x ps ws Ha Hm; eapply Hrd; eauto | | | exact (Hall lit Hl)].
    + intros x ps ws Heq Hk' Hp. subst lit. eapply Hpos; eauto.
    + intros x ps ws Heq Hk' Hq. subst lit. eapply Hneg; eauto.
Qed.

(** ** One stratum, then all of them

    [H] holds of the relations whose facts are not claimed: the outputs made
    from one partition without naming it ([proj_head]). No rule reads them,
    so they do not matter to anything else. *)

Lemma lm_part : forall sp pi (H : rel -> bool) L rs B B2 M M2,
  least_model rs B M -> least_model rs B2 M2 -> neg_frozen rs ->
  (forall r, In r rs -> rule_local sp r = true \/ H (head r) = true \/ blocked L r = true) ->
  (forall r x ps, In r rs -> In (LPos x ps) (body r) \/ In (LNeg x ps) (body r) -> H x = false) ->
  (forall f, M f -> In (fst f) L) ->
  (forall f, kept sp pi f -> H (fst f) = false -> B f -> B2 f) ->
  (forall f, kept sp pi f -> H (fst f) = false -> B2 f -> B f) ->
  forall f, kept sp pi f -> H (fst f) = false -> M f -> M2 f.
Proof.
  intros sp pi H L rs B B2 M M2 [HB [HC [HF Hmin]]] [HB2 [HC2 [HF2 _]]] Hfz Hrs Hrd HML HBB HB2B.
  set (N := fun f => M f /\ (kept sp pi f -> H (fst f) = false -> M2 f)).
  (* a fact of a relation the stratum does not define is in the base *)
  assert (HfrN : forall x vs, ~ In x (heads rs) -> H x = false -> M2 (x, vs) -> kept sp pi (x, vs) -> N (x, vs)).
  { intros x vs Hx Hhx Hm Hk. split; [| intros _ _; exact Hm].
    destruct (HF2 _ Hm) as [Hb | Hb]; [apply HB, HB2B; [exact Hk | exact Hhx | exact Hb] | contradiction]. }
  assert (HfrM : forall x vs, ~ In x (heads rs) -> H x = false -> M (x, vs) -> N (x, vs)).
  { intros x vs Hx Hhx Hm. split; [exact Hm |]. intros Hk _.
    destruct (HF _ Hm) as [Hb | Hb]; [apply HB2, HBB; [exact Hk | exact Hhx | exact Hb] | contradiction]. }
  assert (Hsub : sub M N).
  { apply Hmin.
    - intros f Hf. split; [apply HB, Hf | intros Hk Hh; apply HB2, HBB; [exact Hk | exact Hh | exact Hf]].
    - intros r f Hr Hc. split.
      + apply (HC r f Hr). eapply consequence_transfer; [| | | exact Hc].
        * intros x ps vs _ [Hm _]. exact Hm.
        * intros x ps vs Hn Hm. apply HfrM; [eapply frozen_neg; eauto | apply (Hrd r x ps Hr); right; exact Hn | exact Hm].
        * intros Ha x ps vs Hl. split; [intros [Hm _]; exact Hm |].
          intros Hm. apply HfrM; [eapply frozen_agg; eauto | apply (Hrd r x ps Hr Hl) | exact Hm].
      + intros Hk Hh. apply (HC2 r f Hr).
        destruct (Hrs r Hr) as [Hloc | [Hhr | Hbl]].
        * eapply local_transfer; [exact Hloc | exact Hk | | | | exact Hc].
          -- intros x ps vs Hin Hk' [_ Hm]. apply Hm; [exact Hk' | apply (Hrd r x ps Hr); left; exact Hin].
          -- intros x ps vs Hn Hk' Hm. apply HfrN; [eapply frozen_neg; eauto | apply (Hrd r x ps Hr); right; exact Hn
                                                    | exact Hm | exact Hk'].
          -- intros Ha x ps vs Hl Hk'. split.
             ++ intros [_ Hm]. apply Hm; [exact Hk' | apply (Hrd r x ps Hr Hl)].
             ++ intros Hm. apply HfrN; [eapply frozen_agg; eauto | apply (Hrd r x ps Hr Hl) | exact Hm | exact Hk'].
        * exfalso. rewrite <- (consequence_head _ _ _ Hc) in Hhr. congruence.
        * exfalso. destruct (blocked_inv _ _ Hbl) as [x [ps [Hin Hx]]].
          destruct (consequence_pos _ _ _ Hc x ps Hin) as [vs [Hvs _]].
          apply Hx, (HML (x, vs)), Hvs.
    - intros f [Hf _]. apply HF, Hf. }
  intros f Hk Hh Hf. apply (Hsub f Hf); [exact Hk | exact Hh].
Qed.

Lemma sm_part : forall sp pi H L ss B B2 M M2,
  strata_model ss B M -> strata_model ss B2 M2 -> Forall neg_frozen ss ->
  (forall s r, In s ss -> In r s -> rule_local sp r = true \/ H (head r) = true \/ blocked L r = true) ->
  (forall s r x ps, In s ss -> In r s -> In (LPos x ps) (body r) \/ In (LNeg x ps) (body r) -> H x = false) ->
  (forall s r, In s ss -> In r s -> blocked L r = false -> In (head r) L) ->
  (forall f, B f -> In (fst f) L) -> (forall f, B2 f -> In (fst f) L) ->
  (forall f, kept sp pi f -> H (fst f) = false -> (B f <-> B2 f)) ->
  forall f, kept sp pi f -> H (fst f) = false -> (M f <-> M2 f).
Proof.
  intros sp pi H L ss B B2 M M2 Hsm. revert B2 M2.
  induction Hsm as [B M HS | s ss B M1 M Hl Hm IH]; intros B2 M2 H2 Hfz Hloc Hrd HL HBL HB2L HBB f Hk Hh;
    inversion H2 as [B0 M0 HS2 | s0 ss0 B0 M12 M0 Hl2 Hm2]; subst.
  - rewrite <- (HS f), <- (HS2 f). apply HBB; [exact Hk | exact Hh].
  - inversion Hfz as [| s1 ss1 Hfz0 Hfz1]; subst.
    assert (HL0 : forall r, In r s -> blocked L r = false -> In (head r) L)
      by (intros r Hr; apply (HL s r); [left; reflexivity | exact Hr]).
    assert (Hloc0 : forall r, In r s -> rule_local sp r = true \/ H (head r) = true \/ blocked L r = true)
      by (intros r Hr; apply (Hloc s r); [left; reflexivity | exact Hr]).
    assert (Hrd0 : forall r x ps, In r s -> In (LPos x ps) (body r) \/ In (LNeg x ps) (body r) -> H x = false)
      by (intros r x ps Hr; apply (Hrd s r x ps); [left; reflexivity | exact Hr]).
    assert (HM1L : forall f, M1 f -> In (fst f) L) by (eapply lm_live; eauto).
    assert (HM12L : forall f, M12 f -> In (fst f) L) by (eapply lm_live; eauto).
    apply (IH M12 M2 Hm2 Hfz1 (fun s' r Hs' Hr => Hloc s' r (or_intror Hs') Hr)
             (fun s' r x ps Hs' Hr => Hrd s' r x ps (or_intror Hs') Hr)
             (fun s' r Hs' Hr => HL s' r (or_intror Hs') Hr) HM1L HM12L); [| exact Hk | exact Hh].
    intros g Hg Hgh. split.
    + apply (lm_part sp pi H L s B B2 M1 M12 Hl Hl2 Hfz0 Hloc0 Hrd0 HM1L); auto;
        intros h Hh1 Hh2 Hh3; apply (HBB h Hh1 Hh2); exact Hh3.
    + apply (lm_part sp pi H L s B2 B M12 M1 Hl2 Hl Hfz0 Hloc0 Hrd0 HM12L); auto;
        intros h Hh1 Hh2 Hh3; apply (HBB h Hh1 Hh2); exact Hh3.
Qed.

(** ** Ticks *)

Lemma all_rules_strata : forall p s r, In s (strata p) -> In r s -> In r (all_rules p).
Proof. intros p s r Hs Hr. unfold all_rules. apply in_or_app. left. apply in_concat. eauto. Qed.

Lemma all_rules_next : forall p r, In r (next_rules p) -> In r (all_rules p).
Proof. intros p r Hr. unfold all_rules. apply in_or_app. right. exact Hr. Qed.

Definition state_only (D : list reldecl) (st : db) : Prop := forall f, In f st -> In (fst f) (state_rels D).

Lemma body_rels_in : forall ls l x ps, In l ls -> lit_atom l = Some (x, ps) -> In x (body_rels ls).
Proof.
  intros ls l x ps Hl Ha. unfold body_rels. apply in_flat_map. exists l. rewrite Ha. split; [exact Hl | left; reflexivity].
Qed.

Lemma proj_head_unread : forall sp p r x ps, In r (all_rules p) ->
  In (LPos x ps) (body r) \/ In (LNeg x ps) (body r) -> proj_head sp p x = false.
Proof.
  intros sp p r x ps Hr Hl. unfold proj_head.
  destruct (has_role (decls p) Output (x, [])); [| reflexivity].
  destruct (mem x (state_rels (decls p))); [reflexivity |].
  destruct (pcol sp x); [reflexivity |]. simpl.
  destruct (forallb (fun r0 => negb (mem x (body_rels (body r0)))) (all_rules p)) eqn:E; [| reflexivity].
  rewrite forallb_forall in E. specialize (E r Hr).
  assert (Hin : In x (body_rels (body r))) by (destruct Hl as [Hl | Hl]; eapply body_rels_in; eauto; reflexivity).
  apply mem_In in Hin. rewrite Hin in E. discriminate.
Qed.

Lemma proj_head_next : forall sp p r, In r (next_rules p) -> proj_head sp p (head r) = false.
Proof.
  intros sp p r Hr. unfold proj_head.
  destruct (has_role (decls p) Output (head r, [])); [| reflexivity].
  destruct (mem (head r) (state_rels (decls p))); [reflexivity |].
  destruct (pcol sp (head r)); [reflexivity |]. simpl.
  destruct (forallb (fun r0 => negb (mem (head r) (body_rels (body r0)))) (all_rules p)); [simpl | reflexivity].
  destruct (forallb (fun r0 => negb (String.eqb (head r0) (head r))) (next_rules p)) eqn:E; [| reflexivity].
  rewrite forallb_forall in E. specialize (E r Hr). rewrite String.eqb_refl in E. discriminate.
Qed.

Lemma proj_head_state : forall sp p x, In x (state_rels (decls p)) -> proj_head sp p x = false.
Proof.
  intros sp p x Hx. unfold proj_head. apply mem_In in Hx. rewrite Hx.
  destruct (has_role (decls p) Output (x, [])); reflexivity.
Qed.

Lemma tick_local_parts : forall sp p inp, tick_local sp p inp = true ->
  let L := live p inp in
  (forall r, In r (all_rules p) -> rule_local sp r = true \/ proj_head sp p (head r) = true \/ blocked L r = true) /\
  (forall r, In r (all_rules p) -> blocked L r = false -> In (head r) L) /\
  (forall x, In x (map fst inp) -> proj_head sp p x = false) /\
  (forall r, In r (all_rules p) -> rule_local sp r = true \/
     (proj_head sp p (head r) = true /\ body_var sp (body r) <> None) \/ blocked L r = true).
Proof.
  intros sp p inp H L. unfold tick_local in H. fold L in H.
  apply andb_true_iff in H as [H Hin]. apply andb_true_iff in H as [Hcl Hlc].
  unfold closed_b in Hcl. rewrite forallb_forall in Hcl, Hlc, Hin.
  assert (H4 : forall r, In r (all_rules p) -> rule_local sp r = true \/
                 (proj_head sp p (head r) = true /\ body_var sp (body r) <> None) \/ blocked L r = true).
  { intros r Hr. specialize (Hlc r Hr). repeat rewrite orb_true_iff in Hlc.
    destruct Hlc as [[Hl | Hp] | Hb]; [left; exact Hl | | right; right; exact Hb].
    apply andb_true_iff in Hp as [Hp Hb]. right. left. split; [exact Hp |].
    destruct (body_var sp (body r)); [discriminate | discriminate]. }
  split; [| split; [| split]].
  - intros r Hr. destruct (H4 r Hr) as [Hl | [[Hp _] | Hb]]; auto.
  - intros r Hr Hb. specialize (Hcl r Hr). rewrite Hb in Hcl. apply mem_In. exact Hcl.
  - intros x Hx. specialize (Hin x Hx). apply negb_true_iff in Hin. exact Hin.
  - exact H4.
Qed.

(** The derived facts of a local tick, in the kept partitions and globally,
    depend only on the kept facts of the state. *)
Theorem run_part : forall sp pi fuel p inp st1 st2 d1 d2,
  wf_prog p = true -> tick_local sp p inp = true ->
  state_only (decls p) st1 -> state_only (decls p) st2 ->
  (forall f, kept sp pi f -> (In f st1 <-> In f st2)) ->
  run_strata fuel (strata p) (add_facts inp st1) = Some d1 ->
  run_strata fuel (strata p) (add_facts inp st2) = Some d2 ->
  forall f, kept sp pi f -> proj_head sp p (fst f) = false -> (In f d1 <-> In f d2).
Proof.
  intros sp pi fuel p inp st1 st2 d1 d2 Hwf Hloc Hs1 Hs2 Hst Hr1 Hr2.
  destruct (tick_local_parts sp p inp Hloc) as [Hrl [Hcl [Hin _]]]. set (L := live p inp) in *.
  assert (Hfz : Forall neg_frozen (strata p)).
  { eapply Forall_impl; [| apply (wf_strata_ok p Hwf)]. intros s [_ Hn]. exact Hn. }
  assert (Hm1 := run_strata_model _ _ _ _ _ (wf_strata_ok p Hwf) Hr1).
  assert (Hm2 := run_strata_model _ _ _ _ _ (wf_strata_ok p Hwf) Hr2).
  assert (HBL : forall st, state_only (decls p) st -> forall f, in_db (add_facts inp st) f -> In (fst f) L).
  { intros st Hs f Hf. apply in_add_facts in Hf. apply live_base. apply in_or_app.
    destruct Hf as [Hf | Hf]; [left; apply in_map, Hf | right; apply Hs, Hf]. }
  eapply (sm_part sp pi (proj_head sp p) L (strata p)); [exact Hm1 | exact Hm2 | exact Hfz | | | | | |].
  - intros s r Hs Hr. apply Hrl. eapply all_rules_strata; eauto.
  - intros s r x ps Hs Hr Hl. eapply proj_head_unread; [eapply all_rules_strata; eauto | exact Hl].
  - intros s r Hs Hr. apply Hcl. eapply all_rules_strata; eauto.
  - apply HBL, Hs1.
  - apply HBL, Hs2.
  - intros f Hk _. unfold in_db. split; intros Hf; apply in_add_facts in Hf;
      (destruct Hf as [Hf | Hf]; [apply add_facts_in, Hf | apply add_facts_keep, Hst; [exact Hk | exact Hf]]).
Qed.

Lemma live_run : forall sp fuel p inp st d,
  wf_prog p = true -> tick_local sp p inp = true -> state_only (decls p) st ->
  run_strata fuel (strata p) (add_facts inp st) = Some d -> forall f, In f d -> In (fst f) (live p inp).
Proof.
  intros sp fuel p inp st d Hwf Hloc Hs Hr. destruct (tick_local_parts sp p inp Hloc) as [_ [Hcl _]].
  assert (Hfz : Forall neg_frozen (strata p)).
  { eapply Forall_impl; [| apply (wf_strata_ok p Hwf)]. intros s [_ Hn]. exact Hn. }
  eapply sm_live; [eapply run_strata_model; [apply (wf_strata_ok p Hwf) | exact Hr] | exact Hfz | |].
  - intros s r Hs' Hr'. apply Hcl. eapply all_rules_strata; eauto.
  - intros f Hf. apply in_add_facts in Hf. apply live_base. apply in_or_app.
    destruct Hf as [Hf | Hf]; [left; apply in_map, Hf | right; apply Hs, Hf].
Qed.

(** What a local tick makes in the kept partitions, and globally, depends
    only on the kept facts of the state: its next state, and the outputs
    other than those made from one partition without naming it. *)
Theorem tick_part : forall sp pi fuel p inp st1 st2 st1' out1 st2' out2,
  wf_prog p = true -> tick_local sp p inp = true ->
  state_only (decls p) st1 -> state_only (decls p) st2 ->
  (forall f, kept sp pi f -> (In f st1 <-> In f st2)) ->
  tick fuel p st1 inp = Some (st1', out1) -> tick fuel p st2 inp = Some (st2', out2) ->
  (forall f, kept sp pi f -> (In f st1' <-> In f st2')) /\
  (forall f, kept sp pi f -> proj_head sp p (fst f) = false -> (In f out1 <-> In f out2)).
Proof.
  intros sp pi fuel p inp st1 st2 st1' out1 st2' out2 Hwf Hloc Hs1 Hs2 Hst Ht1 Ht2.
  rewrite tick_eq in Ht1, Ht2.
  destruct (run_strata fuel (strata p) (add_facts inp st1)) as [d1|] eqn:Hr1; [| discriminate].
  destruct (run_strata fuel (strata p) (add_facts inp st2)) as [d2|] eqn:Hr2; [| discriminate].
  inversion Ht1; subst. inversion Ht2; subst.
  pose proof (run_part sp pi fuel p inp st1 st2 d1 d2 Hwf Hloc Hs1 Hs2 Hst Hr1 Hr2) as HD.
  destruct (tick_local_parts sp p inp Hloc) as [Hrl _].
  assert (HL1 := live_run sp fuel p inp st1 d1 Hwf Hloc Hs1 Hr1).
  assert (HL2 := live_run sp fuel p inp st2 d2 Hwf Hloc Hs2 Hr2).
  assert (Hnext_ok : rules_ok (decls p) (next_rules p)).
  { unfold wf_prog in Hwf. repeat rewrite andb_true_iff in Hwf.
    destruct Hwf as [[[[_ _] Hn] _] _]. rewrite forallb_forall in Hn. intros r Hr. apply Hn, Hr. }
  assert (Hnx : forall d f, In f (fst (apply_all d (next_rules p) [])) <->
                 exists r, In r (next_rules p) /\ consequence (in_db d) r f).
  { intros d f. rewrite (proj1 (apply_all_spec d (next_rules p) [])). simpl. split.
    - intros [[] | Hf]. apply in_flat_map in Hf as [r [Hr Hf]]. exists r. split; [exact Hr |].
      apply (apply_rule_iff (decls p)); [apply Hnext_ok, Hr | exact Hf].
    - intros [r [Hr Hc]]. right. apply in_flat_map. exists r. split; [exact Hr |].
      apply (apply_rule_iff (decls p)); [apply Hnext_ok, Hr | exact Hc]. }
  assert (Hmove : forall da db, (forall f, kept sp pi f -> proj_head sp p (fst f) = false -> (In f da <-> In f db)) ->
            (forall f, In f da -> In (fst f) (live p inp)) ->
            forall r f, In r (next_rules p) -> kept sp pi f -> consequence (in_db da) r f -> consequence (in_db db) r f).
  { intros da db Hab HaL r f Hr Hk Hc.
    assert (Hun : forall x ps, In (LPos x ps) (body r) \/ In (LNeg x ps) (body r) -> proj_head sp p x = false)
      by (intros x ps; apply proj_head_unread with (r := r); apply all_rules_next, Hr).
    destruct (Hrl r (all_rules_next p r Hr)) as [Hl | [Hh | Hbl]].
    - eapply local_transfer; [exact Hl | exact Hk | | | | exact Hc].
      + intros x ps vs Hin Hk' Hf. apply Hab; [exact Hk' | apply (Hun x ps); left; exact Hin | exact Hf].
      + intros x ps vs Hin Hk' Hf. apply Hab; [exact Hk' | apply (Hun x ps); right; exact Hin | exact Hf].
      + intros _ x ps vs Hin Hk'. apply Hab; [exact Hk' | apply (Hun x ps Hin)].
    - exfalso. rewrite (proj_head_next sp p r Hr) in Hh. discriminate.
    - exfalso. destruct (blocked_inv _ _ Hbl) as [x [ps [Hin Hx]]].
      destruct (consequence_pos _ _ _ Hc x ps Hin) as [vs Hvs]. apply Hx, (HaL (x, vs)), Hvs. }
  split; intros f Hk.
  - rewrite (Hnx d1 f), (Hnx d2 f). split; intros [r [Hr Hc]]; exists r; split; auto.
    + eapply (Hmove d1 d2); eauto.
    + eapply (Hmove d2 d1); eauto. intros g Hg Hgh. symmetry. apply HD; auto.
  - intros Hh. rewrite !outputs_eq, !filter_In, (HD f Hk Hh). tauto.
Qed.

(** ** Restricting a state to one partition *)

Definition part_restrict (sp : pspec) (q : value) (st : db) : db :=
  filter (fun f => match part_of sp f with Some v => value_eqb v q | None => true end) st.

Lemma value_eqb_refl' : forall v, value_eqb v v = true.
Proof. intros v. unfold value_eqb. destruct (value_eq_dec v v); congruence. Qed.

Lemma part_restrict_in : forall sp q st f, In f (part_restrict sp q st) <-> In f st /\ kept sp (eq q) f.
Proof.
  intros sp q st f. unfold part_restrict, kept. rewrite filter_In.
  destruct (part_of sp f) as [v|]; [| tauto].
  split; intros [Hf Hv]; split; auto.
  - symmetry. apply value_eqb_eq, Hv.
  - subst. apply value_eqb_refl'.
Qed.

Lemma state_only_restrict : forall D sp q st, state_only D st -> state_only D (part_restrict sp q st).
Proof. intros D sp q st H f Hf. apply part_restrict_in in Hf as [Hf _]. apply H, Hf. Qed.

(** The tick restricted to partition [q] is the tick of the state restricted
    to [q] (and the global facts), restricted to [q]. *)
Corollary tick_decompose : forall sp q fuel p inp st st' out st2 out2,
  wf_prog p = true -> tick_local sp p inp = true -> state_only (decls p) st ->
  tick fuel p st inp = Some (st', out) -> tick fuel p (part_restrict sp q st) inp = Some (st2, out2) ->
  forall f, kept sp (eq q) f ->
  (In f st' <-> In f st2) /\ (proj_head sp p (fst f) = false -> (In f out <-> In f out2)).
Proof.
  intros sp q fuel p inp st st' out st2 out2 Hwf Hloc Hs Ht Ht2 f Hk.
  destruct (tick_part sp (eq q) fuel p inp st (part_restrict sp q st) st' out st2 out2 Hwf Hloc Hs
              (state_only_restrict _ sp q st Hs)) as [H1 H2]; auto.
  intros g Hg. rewrite part_restrict_in. tauto.
Qed.


(** ** Outputs made from one partition without naming it

    Each instance of a rule that makes such an output reads one partition:
    the value of the rule's partition variable ([inst_part]), or none. *)

Definition inst_part (sp : pspec) (r : rule) (s : env) : option value :=
  match body_var sp (body r) with Some (Some x) => lookup s x | _ => None end.

Lemma inst_reads_kept : forall sp pi r s,
  body_var sp (body r) <> None ->
  match inst_part sp r s with Some v => pi v | None => True end ->
  forall l x ps ws, In l (body r) -> lit_atom l = Some (x, ps) -> Forall2 (pmatch s) ps ws -> kept sp pi (x, ws).
Proof.
  unfold inst_part, kept, part_of. simpl. intros sp pi r s Hb0 Hs l x ps ws Hl Ha Hm.
  destruct (body_var sp (body r)) as [[y|]|] eqn:Hb; [| | contradiction].
  - destruct (pcol sp x) as [j|] eqn:Hcj; [| exact I].
    pose proof (body_var_some sp _ l x ps j y Hb Hl Ha Hcj) as Hpj.
    destruct (forall2_nth _ _ _ _ _ Hm Hpj) as [w [Hw Hpw]]. simpl in Hpw.
    rewrite Hpw in Hs. rewrite Hw. exact Hs.
  - rewrite (body_var_none sp _ l x ps Hb Hl Ha). exact I.
Qed.

Lemma inst_transfer : forall sp pi P Q r s,
  body_var sp (body r) <> None ->
  match inst_part sp r s with Some v => pi v | None => True end ->
  (forall x ps vs, In (LPos x ps) (body r) \/ In (LNeg x ps) (body r) -> kept sp pi (x, vs) -> (P (x, vs) <-> Q (x, vs))) ->
  Forall (holds P s) (body r) -> Forall (holds Q s) (body r).
Proof.
  intros sp pi P Q r s Hb Hs Hiff Hall. rewrite Forall_forall in *. intros l Hl.
  eapply lit_transfer; [intros x ps ws Ha Hm; eapply inst_reads_kept; eauto | | | exact (Hall l Hl)].
  - intros x ps vs Heq Hk Hp. subst l. apply (Hiff x ps vs); [left; exact Hl | exact Hk | exact Hp].
  - intros x ps vs Heq Hk Hq. subst l. apply (Hiff x ps vs); [right; exact Hl | exact Hk | exact Hq].
Qed.

Lemma proj_head_parts : forall sp p h, proj_head sp p h = true ->
  has_role (decls p) Output (h, []) = true /\ pcol sp h = None /\
  (forall r, In r (concat (strata p)) -> head r = h -> ragg r = None).
Proof.
  unfold proj_head. intros sp p h H. repeat rewrite andb_true_iff in H.
  destruct H as [[[[[Hr _] Hc] _] _] Hs]. split; [exact Hr | split].
  - destruct (pcol sp h); [discriminate | reflexivity].
  - intros r Hin Hh. rewrite forallb_forall in Hs. specialize (Hs r Hin). subst h.
    rewrite String.eqb_refl in Hs. simpl in Hs. destruct (ragg r); [discriminate | reflexivity].
Qed.

(** A fact of such an output is made by an instance of one of its rules. *)
Lemma proj_facts : forall sp p B M h vs,
  wf_prog p = true -> strata_model (strata p) B M -> (forall f, B f -> proj_head sp p (fst f) = false) ->
  proj_head sp p h = true ->
  M (h, vs) <-> exists r, In r (concat (strata p)) /\ head r = h /\ plain_consequence M r (h, vs).
Proof.
  intros sp p B M h vs Hwf Hm HB Hh.
  destruct (proj_head_parts sp p h Hh) as [_ [_ Hplain]].
  assert (Hfz : Forall neg_frozen (strata p)).
  { eapply Forall_impl; [| apply (wf_strata_ok p Hwf)]. intros s [_ Hn]. exact Hn. }
  assert (Hcons : forall r, In r (concat (strata p)) -> head r = h ->
            forall f, consequence M r f <-> plain_consequence M r f).
  { intros r Hr Hhd f. unfold consequence. rewrite (Hplain r Hr Hhd). tauto. }
  split.
  - intros Hf. destruct (Static.strata_supported _ _ _ Hm (Static.wf_strat p Hwf) Hfz _ Hf) as [Hb | [r [Hr Hc]]].
    + exfalso. specialize (HB _ Hb). simpl in HB. congruence.
    + assert (Hhd := consequence_head _ _ _ Hc). simpl in Hhd.
      exists r. split; [exact Hr | split; [symmetry; exact Hhd | apply Hcons; [exact Hr | symmetry; exact Hhd | exact Hc]]].
  - intros [r [Hr [Hhd Hc]]]. eapply Static.strata_closed; [exact Hm | apply Static.wf_strat, Hwf | exact Hr |].
    apply Hcons; [exact Hr | exact Hhd | exact Hc].
Qed.

(** The facts of those outputs in [d] made by instances whose partition [sel]
    picks. *)
Definition proj_sel (sp : pspec) (sel : option value -> bool) (d : db) (r : rule) : db :=
  flat_map (fun E => if sel (inst_part sp r E) then
                       match eval_exprs E (head_args r) with Some vs => [(head r, vs)] | None => [] end
                     else []) (sols d r).

Definition proj_out (sp : pspec) (p : prog) (sel : option value -> bool) (d : db) : db :=
  flat_map (fun r => if proj_head sp p (head r) then proj_sel sp sel d r else []) (concat (strata p)).

Lemma check_body_ext : forall D ls G G', check_body D G ls = Some G' -> ctx_ext G G'.
Proof.
  intros D. induction ls as [|l ls IH]; intros G G' H; simpl in H.
  - inversion H; subst. intros x t Hx. exact Hx.
  - destruct l as [r ps | r ps | x e | e | x e].
    + destruct (cols D r) as [ts|]; [| discriminate].
      destruct (check_pats G ps ts) as [G1|] eqn:Hp; [| discriminate].
      destruct (check_pats_ext _ _ _ _ Hp) as [He _]. intros y t Hy. apply (IH G1 G' H), He, Hy.
    + destruct (cols D r) as [ts|]; [| discriminate].
      destruct (check_neg_pats G ps ts); [| discriminate]. apply (IH G G' H).
    + destruct (lookup G x) eqn:Hx; [discriminate |]. destruct (typeof G e) as [t|]; [| discriminate].
      intros y ty Hy. apply (IH _ G' H). simpl. destruct (String.eqb y x) eqn:E; [| exact Hy].
      apply String.eqb_eq in E. subst. congruence.
    + destruct (typeof G e) as [[]|]; try discriminate. apply (IH G G' H).
    + destruct (lookup G x) eqn:Hx; [discriminate |].
      destruct (typeof G e) as [[| | | | ? ? | ? ? | t]|]; try discriminate.
      intros y ty Hy. apply (IH _ G' H). simpl. destruct (String.eqb y x) eqn:E; [| exact Hy].
      apply String.eqb_eq in E. subst. congruence.
Qed.

Lemma check_body_bound : forall D ls G G', check_body D G ls = Some G' ->
  forall l y ps, In l ls -> lit_atom l = Some (y, ps) -> forall x, In (PVar x) ps -> lookup G' x <> None.
Proof.
  intros D. induction ls as [|l0 ls IH]; intros G G' H l y ps Hl Ha x Hx; [destruct Hl |]. simpl in H.
  destruct Hl as [<- | Hl].
  - destruct l0 as [r qs | r qs | z e | e | z e]; simpl in Ha; inversion Ha; subst.
    + destruct (cols D y) as [ts|]; [| discriminate].
      destruct (check_pats G ps ts) as [G1|] eqn:Hp; [| discriminate].
      destruct (check_pats_ext _ _ _ _ Hp) as [_ Hv]. specialize (Hv x Hx).
      destruct (lookup G1 x) as [t|] eqn:Hlx; [| contradiction].
      rewrite (check_body_ext _ _ _ _ H x t Hlx). discriminate.
    + destruct (cols D y) as [ts|]; [| discriminate].
      destruct (check_neg_pats G ps ts) eqn:Hn; [| discriminate].
      pose proof (check_neg_bound _ _ _ Hn x Hx) as Hb.
      destruct (lookup G x) as [t|] eqn:Hlx; [| contradiction].
      rewrite (check_body_ext _ _ _ _ H x t Hlx). discriminate.
  - destruct l0 as [r qs | r qs | z e | e | z e].
    + destruct (cols D r) as [ts|]; [| discriminate].
      destruct (check_pats G qs ts) as [G1|]; [| discriminate]. eapply IH; eauto.
    + destruct (cols D r) as [ts|]; [| discriminate].
      destruct (check_neg_pats G qs ts); [| discriminate]. eapply IH; eauto.
    + destruct (lookup G z); [discriminate |]. destruct (typeof G e); [| discriminate]. eapply IH; eauto.
    + destruct (typeof G e) as [[]|]; try discriminate. eapply IH; eauto.
    + destruct (lookup G z); [discriminate |].
      destruct (typeof G e) as [[| | | | ? ? | ? ? | ?]|]; try discriminate. eapply IH; eauto.
Qed.

Lemma body_var_occurs : forall sp ls x, body_var sp ls = Some (Some x) ->
  exists l y ps, In l ls /\ lit_atom l = Some (y, ps) /\ In (PVar x) ps.
Proof.
  intros sp. induction ls as [|l ls IH]; intros x H; simpl in H; [discriminate |].
  destruct (body_var sp ls) as [v|] eqn:Hv; [| discriminate].
  destruct (lit_atom l) as [[y ps]|] eqn:Ha.
  - destruct (pcol sp y) as [i|].
    + destruct (nth_error ps i) as [[z| |c]|] eqn:Hn; destruct v as [w|]; try discriminate.
      * destruct (String.eqb z w) eqn:E; [| discriminate]. inversion H; subst w.
        destruct (IH x eq_refl) as [l' [y' [ps' [H1 [H2 H3]]]]]. exists l', y', ps'. split; [right |]; auto.
      * inversion H; subst z. exists l, y, ps. split; [left; reflexivity | split; [exact Ha |]].
        eapply nth_error_In. exact Hn.
    + destruct (IH x H) as [l' [y' [ps' [H1 [H2 H3]]]]]. exists l', y', ps'. split; [right |]; auto.
  - destruct (IH x H) as [l' [y' [ps' [H1 [H2 H3]]]]]. exists l', y', ps'. split; [right |]; auto.
Qed.

Lemma rule_checked : forall p r, wf_prog p = true -> In r (concat (strata p)) -> check_rule (decls p) r = true.
Proof.
  intros p r Hwf Hr. apply in_concat in Hr as [s [Hs Hr]].
  pose proof (wf_strata_ok p Hwf) as Hok. unfold strata_ok in Hok. rewrite Forall_forall in Hok.
  destruct (Hok s Hs) as [Hrs _]. apply Hrs, Hr.
Qed.

Lemma proj_out_iff : forall sp p sel d f, wf_prog p = true ->
  In f (proj_out sp p sel d) <->
  exists r, In r (concat (strata p)) /\ proj_head sp p (head r) = true /\
    exists s vs, Forall (holds (in_db d) s) (body r) /\ eval_exprs s (head_args r) = Some vs /\
      f = (head r, vs) /\ sel (inst_part sp r s) = true.
Proof.
  intros sp p sel d f Hwf. unfold proj_out. rewrite in_flat_map. split.
  - intros [r [Hr Hf]]. destruct (proj_head sp p (head r)) eqn:Hh; [| contradiction].
    exists r. split; [exact Hr | split; [exact Hh |]].
    pose proof (rule_checked p r Hwf Hr) as Hc. unfold check_rule in Hc.
    destruct (find_decl (decls p) (head r)) as [dcl|]; [| discriminate].
    destruct (check_body (decls p) [] (body r)) as [G|] eqn:Hb; [| discriminate].
    unfold proj_sel in Hf. apply in_flat_map in Hf as [E [HE Hf]]. apply sols_iff in HE.
    destruct (sel (inst_part sp r E)) eqn:Hs; [| contradiction].
    destruct (eval_exprs E (head_args r)) as [vs|] eqn:Hvs; [| contradiction].
    destruct Hf as [<- | []].
    destruct (eval_body_sound _ _ _ _ _ _ _ Hb dom_eq_nil HE) as [_ [_ Hall]].
    exists E, vs. auto.
  - intros [r [Hr [Hh [s [vs [Hall [Hvs [-> Hs]]]]]]]]. exists r. split; [exact Hr |]. rewrite Hh.
    destruct (proj_head_parts sp p (head r) Hh) as [_ [_ Hpl]]. pose proof (Hpl r Hr eq_refl) as Hagg.
    pose proof (rule_checked p r Hwf Hr) as Hc. unfold check_rule, check_head in Hc. rewrite Hagg in Hc.
    destruct (find_decl (decls p) (head r)) as [dcl|]; [| discriminate].
    destruct (check_body (decls p) [] (body r)) as [G|] eqn:Hb; [| discriminate].
    apply andb_true_iff in Hc as [_ Hc].
    destruct (eval_body_complete _ _ _ _ _ _ _ Hb dom_eq_nil (agree_nil [] s) Hall) as [E [HE HA]].
    unfold proj_sel. apply in_flat_map. exists E. split; [apply sols_iff, HE |].
    assert (Hip : inst_part sp r E = inst_part sp r s).
    { unfold inst_part. destruct (body_var sp (body r)) as [[x|]|] eqn:Hbx; [| reflexivity | reflexivity].
      destruct (body_var_occurs sp _ x Hbx) as [l [y [ps [Hl [Ha Hx]]]]].
      pose proof (check_body_bound _ _ _ _ Hb l y ps Hl Ha x Hx) as Hg.
      destruct (lookup G x) as [t|] eqn:Hgx; [| contradiction]. apply (HA x t Hgx). }
    rewrite Hip, Hs, (eval_exprs_agree _ _ _ _ _ Hc HA), Hvs. left. reflexivity.
Qed.

Lemma proj_out_head : forall sp p sel d f, In f (proj_out sp p sel d) -> proj_head sp p (fst f) = true.
Proof.
  unfold proj_out. intros sp p sel d f H. apply in_flat_map in H as [r [_ H]].
  destruct (proj_head sp p (head r)) eqn:Hh; [| contradiction].
  unfold proj_sel in H. apply in_flat_map in H as [E [_ H]].
  destruct (sel (inst_part sp r E)); [| contradiction].
  destruct (eval_exprs E (head_args r)); [| contradiction]. destruct H as [<- | []]. exact Hh.
Qed.


(** ** Bringing a tick up to date *)

(** A tick with its derived facts: what the runtime's workers compute. *)
Definition tick_d (fuel : nat) (p : prog) (st inp : db) : option (db * (db * db)) :=
  match run_strata fuel (strata p) (add_facts inp st) with
  | Some d => Some (d, (fst (apply_all d (next_rules p) []), outputs (decls p) d))
  | None => None
  end.

Lemma tick_tick_d : forall fuel p st inp, tick fuel p st inp = option_map snd (tick_d fuel p st inp).
Proof. intros. rewrite tick_eq. unfold tick_d. destruct (run_strata fuel (strata p) (add_facts inp st)); reflexivity. Qed.

Definition step_d (ok : db -> db -> db -> bool) (fuel : nat) (p : prog) (st inp : db) : option db * option (db * db) :=
  match tick_d fuel p st inp with
  | Some (d, (st', out)) => (Some d, if ok inp st' out then Some (st', out) else None)
  | None => (None, None)
  end.

Lemma step_d_step : forall ok fuel p st inp, snd (step_d ok fuel p st inp) = step ok fuel p st inp.
Proof.
  intros. unfold step_d, step. rewrite tick_tick_d.
  destruct (tick_d fuel p st inp) as [[d [st' out]]|]; reflexivity.
Qed.

(** The partitions of some facts, or [None] if one of them is global. *)
Fixpoint parts_of (sp : pspec) (fs : db) : option (list value) :=
  match fs with
  | [] => Some []
  | f :: fs' =>
      match part_of sp f, parts_of sp fs' with
      | Some v, Some vs => Some (v :: vs)
      | _, _ => None
      end
  end.

(** The partitions where two states differ (each once), or [None] when they
    differ in a global fact. *)
Definition dirty (sp : pspec) (S cur : db) : option (list value) :=
  option_map canon (parts_of sp (fresh S cur ++ fresh cur S)).

Definition in_vals (v : value) (ds : list value) : bool := existsb (value_eqb v) ds.

Definition outside (sp : pspec) (ds : list value) (f : fact) : bool :=
  match part_of sp f with Some v => negb (in_vals v ds) | None => true end.

Definition part_is (sp : pspec) (q : value) (f : fact) : bool :=
  match part_of sp f with Some v => value_eqb v q | None => false end.

Definition outside_sel (ds : list value) (o : option value) : bool :=
  match o with Some v => negb (in_vals v ds) | None => true end.

Definition at_sel (q : value) (o : option value) : bool :=
  match o with Some v => value_eqb v q | None => false end.

(** A tick's facts outside the partitions [ds], then those of each partition
    [q] of [ds] from the run on partition [q]. *)
Definition splice (sp : pspec) (ds : list value) (full : db) (parts : list (value * db)) : db :=
  add_facts (flat_map (fun qd => filter (part_is sp (fst qd)) (snd qd)) parts) (filter (outside sp ds) full).

(** The tick on each partition of [ds] alone. *)
Fixpoint part_runs (fuel : nat) (p : prog) (sp : pspec) (ds : list value) (cur inp : db)
    : option (list (value * (db * (db * db)))) :=
  match ds with
  | [] => Some []
  | q :: ds' =>
      match tick_d fuel p (part_restrict sp q cur) inp, part_runs fuel p sp ds' cur inp with
      | Some r, Some rs => Some ((q, r) :: rs)
      | _, _ => None
      end
  end.

(** A tick's result [r] and derived facts [dS], computed on [S], when the
    state is [cur] now: [Some r'] is its result on [cur]; [None] means running
    it again. The next state, and the outputs in a partition or global, come
    from the old run outside the partitions where [cur] differs from [S], and
    from a run on each of those alone inside it; an output made from one
    partition without naming it comes from the run of the partition each of
    its instances reads. [loc] is [tick_local sp p inp] (which the runtime
    remembers for each set of input relations: [tick_local_set]). *)
Definition resolve (ok : db -> db -> db -> bool) (fuel : nat) (p : prog) (sp : pspec) (loc : bool)
    (S cur inp : db) (dS : option db) (r : option (db * db)) : option (option (db * db)) :=
  if db_eqb cur S then Some r
  else if negb loc then None
  else
    match r, dS, dirty sp S cur with
    | Some (st, out), Some d, Some ds =>
        match part_runs fuel p sp ds cur inp with
        | Some rs =>
            let st' := splice sp ds st (map (fun x => (fst x, fst (snd (snd x)))) rs) in
            let out' := add_facts (flat_map (fun x => filter (part_is sp (fst x)) (snd (snd (snd x)))) rs
                                   ++ proj_out sp p (outside_sel ds) d
                                   ++ flat_map (fun x => proj_out sp p (at_sel (fst x)) (fst (snd x))) rs)
                                  (filter (fun f => outside sp ds f && negb (proj_head sp p (fst f))) out) in
            Some (if ok inp st' out' then Some (st', out') else None)
        | None => None
        end
    | _, _, _ => None
    end.

Lemma parts_of_in : forall sp fs vs f, parts_of sp fs = Some vs -> In f fs ->
  exists v, part_of sp f = Some v /\ In v vs.
Proof.
  induction fs as [|g fs IH]; intros vs f H Hf; [destruct Hf |]. simpl in H.
  destruct (part_of sp g) as [v|] eqn:Hg; [| discriminate].
  destruct (parts_of sp fs) as [ws|] eqn:Hw; [| discriminate]. inversion H; subst.
  destruct Hf as [<- | Hf]; [exists v; split; [exact Hg | left; reflexivity] |].
  destruct (IH ws f eq_refl Hf) as [u [Hu Hin]]. exists u. split; [exact Hu | right; exact Hin].
Qed.

(** Two states agree outside the partitions [dirty] names. *)
Lemma dirty_spec : forall sp S cur ds, dirty sp S cur = Some ds ->
  forall f, kept sp (fun v => ~ In v ds) f -> (In f S <-> In f cur).
Proof.
  unfold dirty. intros sp S cur ds H f Hk.
  destruct (parts_of sp (fresh S cur ++ fresh cur S)) as [vs|] eqn:Hp; [| discriminate].
  inversion H; subst ds.
  assert (Hno : forall a b, (forall g, In g (fresh a b) -> In g (fresh S cur ++ fresh cur S)) ->
                 In f a -> In f b \/ False).
  { intros a b Hsub Hf. destruct (in_dec fact_eq_dec f b) as [Hb | Hb]; [left; exact Hb |].
    right. assert (Hin := Hsub f (fresh_complete a b f Hf Hb)).
    destruct (parts_of_in sp _ vs f Hp Hin) as [v [Hv Hvs]].
    unfold kept in Hk. rewrite Hv in Hk. apply Hk. apply canon_in. exact Hvs. }
  split; intros Hf.
  - destruct (Hno S cur (fun g Hg => in_or_app _ _ _ (or_introl Hg)) Hf) as [H1 | []]. exact H1.
  - destruct (Hno cur S (fun g Hg => in_or_app _ _ _ (or_intror Hg)) Hf) as [H1 | []]. exact H1.
Qed.

Lemma in_vals_iff : forall v ds, in_vals v ds = true <-> In v ds.
Proof.
  intros v ds. unfold in_vals. rewrite existsb_exists. split.
  - intros [w [Hw He]]. apply value_eqb_eq in He. subst. exact Hw.
  - intros H. exists v. split; [exact H | apply value_eqb_refl'].
Qed.

Lemma part_runs_spec : forall fuel p sp ds cur inp rs, part_runs fuel p sp ds cur inp = Some rs ->
  (forall q, In q ds -> exists r, In (q, r) rs) /\
  (forall q r, In (q, r) rs -> In q ds /\ tick_d fuel p (part_restrict sp q cur) inp = Some r).
Proof.
  induction ds as [|q ds IH]; intros cur inp rs H; simpl in H.
  - inversion H; subst. split; intros; contradiction.
  - destruct (tick_d fuel p (part_restrict sp q cur) inp) as [r|] eqn:Ht; [| discriminate].
    destruct (part_runs fuel p sp ds cur inp) as [rs'|] eqn:Hr; [| discriminate].
    inversion H; subst. destruct (IH cur inp rs' Hr) as [H1 H2]. split.
    + intros q' [<- | Hq]; [exists r; left; reflexivity |].
      destruct (H1 q' Hq) as [r' Hr']. exists r'. right. exact Hr'.
    + intros q' r' [Heq | Hin]; [inversion Heq; subst; split; [left; reflexivity | exact Ht] |].
      destruct (H2 q' r' Hin) as [Hq' Ht']. split; [right; exact Hq' | exact Ht'].
Qed.

Lemma ssorted_filter : forall (g : fact -> bool) l, StronglySorted flt l -> StronglySorted flt (filter g l).
Proof.
  intros g. induction l as [|x l IH]; intros H; simpl; [constructor |].
  inversion H as [|x' l' Hs Hf]; subst. destruct (g x); [| apply IH, Hs].
  constructor; [apply IH, Hs |]. rewrite Forall_forall in *. intros y Hy. apply filter_In in Hy as [Hy _]. auto.
Qed.

Lemma run_strata_sorted : forall fuel ss d M, StronglySorted flt d -> run_strata fuel ss d = Some M -> StronglySorted flt M.
Proof.
  intros fuel. induction ss as [|s ss IH]; intros d M Hd H; simpl in H; [inversion H; subst; exact Hd |].
  destruct (saturate fuel s d) as [d1|] eqn:Hs; [| discriminate].
  eapply IH; [eapply saturate_sorted; eauto | exact H].
Qed.

Lemma tick_out_sorted : forall fuel p st inp st' out, StronglySorted flt st ->
  tick fuel p st inp = Some (st', out) -> StronglySorted flt out.
Proof.
  intros fuel p st inp st' out Hst Ht. rewrite tick_eq in Ht.
  destruct (run_strata fuel (strata p) (add_facts inp st)) as [d|] eqn:Hr; [| discriminate].
  inversion Ht; subst. rewrite outputs_eq. apply ssorted_filter.
  eapply run_strata_sorted; [apply add_facts_sorted, Hst | exact Hr].
Qed.

Lemma norm_sorted_eq : forall l l2, StronglySorted flt l2 -> (forall f, In f l <-> In f l2) -> norm l = l2.
Proof.
  intros l l2 Hs H. apply fsorted_unique; [apply (proj2 (norm_spec l)) | exact Hs |].
  intros f. rewrite (proj1 (norm_spec l)). apply H.
Qed.

Lemma add_facts_eq : forall fs d l2, StronglySorted flt d -> StronglySorted flt l2 ->
  (forall f, In f d \/ In f fs <-> In f l2) -> add_facts fs d = l2.
Proof.
  intros fs d l2 Hd Hl H. apply fsorted_unique; [apply add_facts_sorted, Hd | exact Hl |].
  intros f. rewrite <- H. split.
  - intros Hf. apply in_add_facts in Hf. tauto.
  - intros [Hf | Hf]; [apply add_facts_keep, Hf | apply add_facts_in, Hf].
Qed.

Lemma tick_d_run : forall fuel p st inp d st' out, tick_d fuel p st inp = Some (d, (st', out)) ->
  run_strata fuel (strata p) (add_facts inp st) = Some d /\ out = outputs (decls p) d /\
  tick fuel p st inp = Some (st', out).
Proof.
  intros fuel p st inp d st' out H. pose proof (tick_tick_d fuel p st inp) as Ht. rewrite H in Ht. simpl in Ht.
  unfold tick_d in H. destruct (run_strata fuel (strata p) (add_facts inp st)); [| discriminate].
  inversion H; subst. auto.
Qed.

(** The spliced next state is the tick's on [cur]. *)
Lemma splice_state : forall fuel p sp S cur inp ds rs st out st1 out1,
  wf_prog p = true -> tick_local sp p inp = true ->
  state_only (decls p) S -> state_only (decls p) cur ->
  dirty sp S cur = Some ds -> part_runs fuel p sp ds cur inp = Some rs ->
  tick fuel p S inp = Some (st, out) -> tick fuel p cur inp = Some (st1, out1) ->
  splice sp ds st (map (fun x => (fst x, fst (snd (snd x)))) rs) = st1.
Proof.
  intros fuel p sp S cur inp ds rs st out st1 out1 Hwf Hloc HS Hc Hd Hr HtS Htc.
  destruct (part_runs_spec _ _ _ _ _ _ _ Hr) as [Hall Hrun].
  destruct (tick_part sp (fun v => ~ In v ds) fuel p inp S cur st out st1 out1 Hwf Hloc HS Hc
              (dirty_spec sp S cur ds Hd) HtS Htc) as [HoS _].
  apply add_facts_eq; [apply ssorted_filter; eapply tick_state_sorted; eauto | eapply tick_state_sorted; eauto |].
  intros f. rewrite filter_In, in_flat_map. unfold outside, part_is.
  destruct (part_of sp f) as [v|] eqn:Hv.
  - destruct (in_vals v ds) eqn:Hvd.
    + apply in_vals_iff in Hvd. destruct (Hall v Hvd) as [[dv [stv outv]] Hr0].
      destruct (Hrun v (dv, (stv, outv)) Hr0) as [_ Hrv].
      destruct (tick_d_run _ _ _ _ _ _ _ Hrv) as [_ [_ Htv]].
      assert (Hkv : kept sp (eq v) f) by (unfold kept; rewrite Hv; reflexivity).
      destruct (tick_decompose sp v fuel p inp cur st1 out1 stv outv Hwf Hloc Hc Htc Htv f Hkv) as [Hsv _].
      split.
      * intros [[_ Hf] | [qd [Hqd Hf]]]; [discriminate |].
        apply filter_In in Hf as [Hf Hq]. apply in_map_iff in Hqd as [[q [dq [stq outq]]] [Heq Hq']]. subst qd.
        simpl in *. rewrite Hv in Hq. apply value_eqb_eq in Hq. subst q.
        destruct (Hrun v _ Hq') as [_ Hrq]. rewrite Hrv in Hrq. inversion Hrq; subst. apply Hsv, Hf.
      * intros Hf. right. exists (v, stv). split; [apply in_map_iff; exists (v, (dv, (stv, outv))); split; auto |].
        simpl. apply filter_In. rewrite Hv. split; [apply Hsv, Hf | apply value_eqb_refl'].
    + assert (Hnv : ~ In v ds) by (intros H; apply in_vals_iff in H; congruence).
      assert (Hkf : kept sp (fun v => ~ In v ds) f) by (unfold kept; rewrite Hv; exact Hnv).
      split.
      * intros [[Hf _] | [qd [Hqd Hf]]]; [apply HoS; auto |].
        exfalso. apply filter_In in Hf as [_ Hq]. apply in_map_iff in Hqd as [[q r'] [Heq Hq']]. subst qd.
        simpl in Hq. rewrite Hv in Hq. apply value_eqb_eq in Hq. subst q.
        apply Hnv. apply (Hrun v r' Hq').
      * intros Hf. left. split; [apply HoS; auto | reflexivity].
  - assert (Hkf : kept sp (fun v => ~ In v ds) f) by (unfold kept; rewrite Hv; exact I).
    split.
    + intros [[Hf _] | [qd [Hqd Hf]]]; [apply HoS; auto |].
      apply filter_In in Hf as [_ Hq]. rewrite Hv in Hq. discriminate.
    + intros Hf. left. split; [apply HoS; auto | reflexivity].
Qed.

Lemma has_role_fst : forall D ro h vs, has_role D ro (h, vs) = has_role D ro (h, []).
Proof. reflexivity. Qed.

(** The run's base has none of the outputs made from one partition. *)
Lemma base_unproj : forall sp p inp st, tick_local sp p inp = true -> state_only (decls p) st ->
  forall f, in_db (add_facts inp st) f -> proj_head sp p (fst f) = false.
Proof.
  intros sp p inp st Hloc Hs f Hf. destruct (tick_local_parts sp p inp Hloc) as [_ [_ [Hin _]]].
  apply in_add_facts in Hf as [Hf | Hf]; [apply Hin, in_map, Hf | apply proj_head_state, Hs, Hf].
Qed.

(** In a local tick, an instance of a rule making such an output reads at
    most one partition. *)
Lemma inst_body_var : forall sp fuel p inp st d r s,
  wf_prog p = true -> tick_local sp p inp = true -> state_only (decls p) st ->
  run_strata fuel (strata p) (add_facts inp st) = Some d ->
  In r (concat (strata p)) -> proj_head sp p (head r) = true ->
  Forall (holds (in_db d) s) (body r) -> body_var sp (body r) <> None.
Proof.
  intros sp fuel p inp st d r s Hwf Hloc Hs Hrun Hr Hh Hall.
  destruct (tick_local_parts sp p inp Hloc) as [_ [_ [_ H4]]].
  assert (Hr' : In r (all_rules p)) by (unfold all_rules; apply in_or_app; left; exact Hr).
  destruct (H4 r Hr') as [Hl | [[_ Hb] | Hbl]].
  - destruct (proj_head_parts sp p (head r) Hh) as [_ [Hpc _]]. unfold rule_local in Hl. rewrite Hpc in Hl.
    destruct (body_var sp (body r)) as [[x|]|]; discriminate.
  - exact Hb.
  - exfalso. destruct (blocked_inv _ _ Hbl) as [x [ps [Hin Hx]]]. rewrite Forall_forall in Hall.
    destruct (Hall _ Hin) as [vs [Hf _]]. apply Hx. apply (live_run sp fuel p inp st d Hwf Hloc Hs Hrun (x, vs) Hf).
Qed.

(** The spliced outputs are the tick's on [cur]. *)
Lemma patch_out : forall fuel p sp S cur inp ds rs dS d1,
  wf_prog p = true -> tick_local sp p inp = true ->
  state_only (decls p) S -> state_only (decls p) cur -> StronglySorted flt S -> StronglySorted flt cur ->
  dirty sp S cur = Some ds -> part_runs fuel p sp ds cur inp = Some rs ->
  run_strata fuel (strata p) (add_facts inp S) = Some dS ->
  run_strata fuel (strata p) (add_facts inp cur) = Some d1 ->
  add_facts (flat_map (fun x => filter (part_is sp (fst x)) (snd (snd (snd x)))) rs
             ++ proj_out sp p (outside_sel ds) dS
             ++ flat_map (fun x => proj_out sp p (at_sel (fst x)) (fst (snd x))) rs)
            (filter (fun f => outside sp ds f && negb (proj_head sp p (fst f))) (outputs (decls p) dS))
  = outputs (decls p) d1.
Proof.
  intros fuel p sp S cur inp ds rs dS d1 Hwf Hloc HS Hc HsortS Hsort Hd Hr HrS Hr1.
  destruct (part_runs_spec _ _ _ _ _ _ _ Hr) as [Hall Hrun].
  (* the old run agrees with the run on cur outside the dirty partitions *)
  pose proof (run_part sp (fun v => ~ In v ds) fuel p inp S cur dS d1 Hwf Hloc HS Hc (dirty_spec sp S cur ds Hd) HrS Hr1)
    as HSc.
  (* the run on q alone agrees with the run on cur in q *)
  assert (Hq : forall q dq x, In (q, (dq, x)) rs ->
             run_strata fuel (strata p) (add_facts inp (part_restrict sp q cur)) = Some dq /\
             snd x = outputs (decls p) dq /\
             forall f, kept sp (eq q) f -> proj_head sp p (fst f) = false -> (In f d1 <-> In f dq)).
  { intros q dq [stq outq] Hin. destruct (Hrun q _ Hin) as [_ Ht]. destruct (tick_d_run _ _ _ _ _ _ _ Ht) as [Hrq [Ho _]].
    split; [exact Hrq | split; [exact Ho |]].
    apply (run_part sp (eq q) fuel p inp cur (part_restrict sp q cur) d1 dq Hwf Hloc Hc (state_only_restrict _ sp q cur Hc));
      [| exact Hr1 | exact Hrq]. intros g Hg. rewrite part_restrict_in. tauto. }
  assert (Hm := fun st d (H : run_strata fuel (strata p) (add_facts inp st) = Some d) =>
                  run_strata_model _ _ _ _ _ (wf_strata_ok p Hwf) H).
  assert (Hun : forall r x ps, In r (concat (strata p)) -> In (LPos x ps) (body r) \/ In (LNeg x ps) (body r) ->
             proj_head sp p x = false).
  { intros r x ps Hr0 Hl. eapply proj_head_unread; [| exact Hl]. unfold all_rules. apply in_or_app. left. exact Hr0. }
  (* a fact of an output made from one partition, in a run, is an instance of one of its rules *)
  assert (Hpf : forall st d h vs, state_only (decls p) st -> run_strata fuel (strata p) (add_facts inp st) = Some d ->
             proj_head sp p h = true ->
             (In (h, vs) d <-> exists r, In r (concat (strata p)) /\ head r = h /\ plain_consequence (in_db d) r (h, vs))).
  { intros st d h vs Hst Hrd Hh. apply (proj_facts sp p (in_db (add_facts inp st)) (in_db d) h vs Hwf (Hm st d Hrd)); [| exact Hh].
    apply base_unproj; assumption. }
  apply add_facts_eq.
  { apply ssorted_filter. rewrite outputs_eq. apply ssorted_filter.
    eapply run_strata_sorted; [apply add_facts_sorted, HsortS | exact HrS]. }
  { rewrite outputs_eq. apply ssorted_filter. eapply run_strata_sorted; [apply add_facts_sorted, Hsort | exact Hr1]. }
  intros [h vs]. rewrite !in_app_iff, filter_In, !in_flat_map, !outputs_eq, !filter_In.
  destruct (proj_head sp p h) eqn:Hh.
  - (* made from one partition without naming it *)
    destruct (proj_head_parts sp p h Hh) as [Hout [Hpc Hpl]].
    assert (Hpo : part_of sp (h, vs) = None) by (unfold part_of; simpl; rewrite Hpc; reflexivity).
    rewrite has_role_fst, Hout, (Hpf cur d1 h vs Hc Hr1 Hh).
    split.
    + intros [[_ Hf] | [[x [Hx Hf]] | [Hf | [x [Hx Hf]]]]].
      * simpl in Hf. rewrite Hh in Hf. rewrite andb_false_r in Hf. discriminate.
      * apply filter_In in Hf as [_ Hf]. unfold part_is in Hf. rewrite Hpo in Hf. discriminate.
      * apply proj_out_iff in Hf as [r [Hr0 [Hhr [s [ws [Hall0 [Hws [Heq Hsel]]]]]]]]; [| exact Hwf].
        injection Heq as Hhd Hvs. subst ws.
        split; [| reflexivity]. exists r. split; [exact Hr0 | split; [symmetry; exact Hhd |]].
        exists s, vs. split; [| split; [exact Hws | rewrite Hhd; reflexivity]].
        assert (Hbv := inst_body_var sp fuel p inp S dS r s Hwf Hloc HS HrS Hr0 Hhr Hall0).
        eapply (inst_transfer sp (fun v => ~ In v ds)); [exact Hbv | | | exact Hall0].
        -- unfold outside_sel in Hsel. destruct (inst_part sp r s) as [v|]; [| exact I].
           intros Hv. apply in_vals_iff in Hv. rewrite Hv in Hsel. discriminate.
        -- intros x ps ws Hl Hk. unfold in_db. apply HSc; [exact Hk | eapply Hun; eauto].
      * destruct x as [q [dq x]]. destruct (Hq q dq x Hx) as [Hrq [_ Hqc]].
        apply proj_out_iff in Hf as [r [Hr0 [Hhr [s [ws [Hall0 [Hws [Heq Hsel]]]]]]]]; [| exact Hwf].
        injection Heq as Hhd Hvs. subst ws. simpl in Hsel.
        split; [| reflexivity]. exists r. split; [exact Hr0 | split; [symmetry; exact Hhd |]].
        exists s, vs. split; [| split; [exact Hws | rewrite Hhd; reflexivity]].
        assert (Hbv := inst_body_var sp fuel p inp (part_restrict sp q cur) dq r s Hwf Hloc
                         (state_only_restrict _ sp q cur Hc) Hrq Hr0 Hhr Hall0).
        eapply (inst_transfer sp (eq q)); [exact Hbv | | | exact Hall0].
        -- unfold at_sel in Hsel. destruct (inst_part sp r s) as [v|]; [| discriminate].
           apply value_eqb_eq in Hsel. symmetry. exact Hsel.
        -- intros x0 ps ws Hl Hk. unfold in_db. symmetry. apply Hqc; [exact Hk | eapply Hun; eauto].
    + intros [[r [Hr0 [Hhd [s [ws [Hall0 [Hws Heq]]]]]]] _]. injection Heq as Hvs. subst ws.
      subst h. assert (Hbv := inst_body_var sp fuel p inp cur d1 r s Hwf Hloc Hc Hr1 Hr0 Hh Hall0).
      destruct (inst_part sp r s) as [v|] eqn:Hip.
      * destruct (in_vals v ds) eqn:Hvd.
        -- right. right. right. apply in_vals_iff in Hvd. destruct (Hall v Hvd) as [[dv xv] Hrv].
           exists (v, (dv, xv)). split; [exact Hrv |]. simpl.
           destruct (Hq v dv xv Hrv) as [_ [_ Hvc]].
           apply proj_out_iff; [exact Hwf |]. exists r. split; [exact Hr0 | split; [exact Hh |]].
           exists s, vs. split; [| split; [exact Hws | split; [reflexivity | rewrite Hip; apply value_eqb_refl']]].
           eapply (inst_transfer sp (eq v)); [exact Hbv | rewrite Hip; reflexivity | | exact Hall0].
           intros x ps ws Hl Hk. unfold in_db. apply Hvc; [exact Hk | eapply Hun; eauto].
        -- right. right. left. apply proj_out_iff; [exact Hwf |]. exists r. split; [exact Hr0 | split; [exact Hh |]].
           exists s, vs. split; [| split; [exact Hws | split; [reflexivity | rewrite Hip; simpl; rewrite Hvd; reflexivity]]].
           eapply (inst_transfer sp (fun v => ~ In v ds)); [exact Hbv | | | exact Hall0].
           ++ rewrite Hip. intros Hv. apply in_vals_iff in Hv. congruence.
           ++ intros x ps ws Hl Hk. unfold in_db. symmetry. apply HSc; [exact Hk | eapply Hun; eauto].
      * right. right. left. apply proj_out_iff; [exact Hwf |]. exists r. split; [exact Hr0 | split; [exact Hh |]].
        exists s, vs. split; [| split; [exact Hws | split; [reflexivity | rewrite Hip; reflexivity]]].
        eapply (inst_transfer sp (fun v => ~ In v ds)); [exact Hbv | rewrite Hip; exact I | | exact Hall0].
        intros x ps ws Hl Hk. unfold in_db. symmetry. apply HSc; [exact Hk | eapply Hun; eauto].
  - (* in a partition, or global *)
    assert (Hnp : forall f, In f (proj_out sp p (outside_sel ds) dS) -> fst f <> h).
    { intros f Hf Hfh. apply proj_out_head in Hf. rewrite Hfh in Hf. congruence. }
    assert (Hnq : forall (x : value * (db * (db * db))) f, In f (proj_out sp p (at_sel (fst x)) (fst (snd x))) -> fst f <> h).
    { intros x f Hf Hfh. apply proj_out_head in Hf. rewrite Hfh in Hf. congruence. }
    unfold outside, part_is. simpl. rewrite Hh. simpl.
    destruct (part_of sp (h, vs)) as [v|] eqn:Hv.
    + destruct (in_vals v ds) eqn:Hvd.
      * apply in_vals_iff in Hvd. destruct (Hall v Hvd) as [[dv [stv outv]] Hr0].
        destruct (Hq v dv (stv, outv) Hr0) as [_ [Ho Hvc]]. simpl in Ho.
        assert (Hkv : kept sp (eq v) (h, vs)) by (unfold kept; rewrite Hv; reflexivity).
        split.
        -- intros [[_ Hf] | [[x [Hx Hf]] | [Hf | [x [Hx Hf]]]]]; [discriminate | | exfalso; eapply Hnp; eauto; reflexivity
                                                                  | exfalso; eapply Hnq; eauto; reflexivity].
           apply filter_In in Hf as [Hf Hqv]. destruct x as [q [dq [stq outq]]]. simpl in *.
           rewrite Hv in Hqv. apply value_eqb_eq in Hqv. subst q.
           destruct (Hq v dq (stq, outq) Hx) as [_ [Hoq Hqc]]. simpl in Hoq. subst outq.
           rewrite outputs_eq, filter_In in Hf. destruct Hf as [Hf Hro]. split; [| exact Hro].
           apply Hqc; [exact Hkv | exact Hh | exact Hf].
        -- intros [Hf Hro]. right. left. exists (v, (dv, (stv, outv))). split; [exact Hr0 |]. simpl.
           apply filter_In. rewrite Hv. split; [| apply value_eqb_refl']. subst outv.
           rewrite outputs_eq, filter_In. split; [apply Hvc; [exact Hkv | exact Hh | exact Hf] | exact Hro].
      * assert (Hnv : ~ In v ds) by (intros H; apply in_vals_iff in H; congruence).
        assert (Hkf : kept sp (fun v => ~ In v ds) (h, vs)) by (unfold kept; rewrite Hv; exact Hnv).
        split.
        -- intros [[Hf _] | [[x [Hx Hf]] | [Hf | [x [Hx Hf]]]]];
             [ | | exfalso; eapply Hnp; eauto; reflexivity | exfalso; eapply Hnq; eauto; reflexivity].
           ++ destruct Hf as [Hf Hro]. split; [apply HSc; [exact Hkf | exact Hh | exact Hf] | exact Hro].
           ++ exfalso. apply filter_In in Hf as [_ Hqv]. destruct x as [q [dq x]]. simpl in *.
              rewrite Hv in Hqv. apply value_eqb_eq in Hqv. subst q.
              apply Hnv. apply (Hrun v (dq, x) Hx).
        -- intros [Hf Hro]. left. split; [| reflexivity]. split; [apply HSc; [exact Hkf | exact Hh | exact Hf] | exact Hro].
    + assert (Hkf : kept sp (fun v => ~ In v ds) (h, vs)) by (unfold kept; rewrite Hv; exact I).
      split.
      * intros [[Hf _] | [[x [Hx Hf]] | [Hf | [x [Hx Hf]]]]];
          [ | | exfalso; eapply Hnp; eauto; reflexivity | exfalso; eapply Hnq; eauto; reflexivity].
        -- destruct Hf as [Hf Hro]. split; [apply HSc; [exact Hkf | exact Hh | exact Hf] | exact Hro].
        -- apply filter_In in Hf as [_ Hqv]. rewrite Hv in Hqv. discriminate.
      * intros [Hf Hro]. left. split; [| reflexivity]. split; [apply HSc; [exact Hkf | exact Hh | exact Hf] | exact Hro].
Qed.

(** A tick brought up to date by [resolve] is the tick on the current state
    (when that tick finishes within the fuel bound, as every tick does for a
    large enough bound: [Termination.tick_terminates]). *)
Theorem resolve_correct : forall ok fuel p sp loc S cur inp r' x,
  wf_prog p = true -> state_only (decls p) S -> state_only (decls p) cur ->
  StronglySorted flt S -> StronglySorted flt cur ->
  (loc = true -> tick_local sp p inp = true) ->
  resolve ok fuel p sp loc S cur inp (fst (step_d ok fuel p S inp)) (snd (step_d ok fuel p S inp)) = Some r' ->
  tick fuel p cur inp = Some x ->
  r' = step ok fuel p cur inp.
Proof.
  unfold resolve. intros ok fuel p sp loc S cur inp r' x Hwf HS Hc HsortS Hsort Hloc0 Hres Htc.
  destruct (db_eqb cur S) eqn:Heq.
  - apply db_eqb_eq in Heq. subst cur. inversion Hres. apply step_d_step.
  - destruct loc; simpl in Hres; [| discriminate].
    assert (Hloc : tick_local sp p inp = true) by (apply Hloc0; reflexivity).
    unfold step_d in Hres.
    destruct (tick_d fuel p S inp) as [[dS [st out]]|] eqn:HdS; simpl in Hres; [| discriminate].
    destruct (ok inp st out); simpl in Hres; [| discriminate].
    destruct (dirty sp S cur) as [ds|] eqn:Hd; [| discriminate].
    destruct (part_runs fuel p sp ds cur inp) as [rs|] eqn:Hr; [| discriminate].
    inversion Hres; subst r'. clear Hres.
    destruct (tick_d_run _ _ _ _ _ _ _ HdS) as [HrS [HoS HtS]].
    destruct x as [st1 out1].
    pose proof (tick_tick_d fuel p cur inp) as Hc1. rewrite Htc in Hc1.
    destruct (tick_d fuel p cur inp) as [[d1 [st1' out1']]|] eqn:Hd1; [| discriminate].
    simpl in Hc1. inversion Hc1; subst st1' out1'. clear Hc1.
    destruct (tick_d_run _ _ _ _ _ _ _ Hd1) as [Hr1 [Ho1 _]].
    rewrite (splice_state fuel p sp S cur inp ds rs st out st1 out1 Hwf Hloc HS Hc Hd Hr HtS Htc).
    subst out out1. rewrite (patch_out fuel p sp S cur inp ds rs dS d1 Hwf Hloc HS Hc HsortS Hsort Hd Hr HrS Hr1).
    unfold step. rewrite Htc. reflexivity.
Qed.

(** ** The scheduler *)

(** A batch of ticks, all computed on [S] ([items]: each one's inputs, its
    derived facts and its result), committed in order while the state
    becomes [cur]: each is brought up to date by [resolve], until the first
    that has to run again. *)
Fixpoint sched (ok : db -> db -> db -> bool) (fuel : nat) (p : prog) (sp : pspec)
    (S cur : db) (items : list (db * (option db * option (db * db)))) : list (option (db * db)) :=
  match items with
  | [] => []
  | (inp, (dS, r)) :: items' =>
      match resolve ok fuel p sp (tick_local sp p inp) S cur inp dS r with
      | Some r' => r' :: sched ok fuel p sp S (after cur r') items'
      | None => []
      end
  end.

Lemma find_decl_some : forall D r d, find_decl D r = Some d -> rname d = r /\ In d D.
Proof.
  induction D as [|d0 D IH]; intros r d H; simpl in H; [discriminate |].
  destruct (String.eqb (rname d0) r) eqn:E.
  - inversion H; subst. apply String.eqb_eq in E. split; [exact E | left; reflexivity].
  - destruct (IH r d H) as [H1 H2]. split; [exact H1 | right; exact H2].
Qed.

Lemma has_role_state : forall D f, has_role D State f = true -> In (fst f) (state_rels D).
Proof.
  unfold has_role, state_rels. intros D f H.
  destruct (find_decl D (fst f)) as [d|] eqn:Hd; [| discriminate].
  destruct (find_decl_some D (fst f) d Hd) as [Hn Hin]. rewrite <- Hn. apply in_map.
  apply filter_In. split; [exact Hin | exact H].
Qed.

Lemma after_step_inv : forall ok fuel p cur inp,
  wf_prog p = true -> db_ok (decls p) cur -> state_only (decls p) cur -> StronglySorted flt cur ->
  db_ok (decls p) inp ->
  let c := after cur (step ok fuel p cur inp) in
  db_ok (decls p) c /\ state_only (decls p) c /\ StronglySorted flt c.
Proof.
  intros ok fuel p cur inp Hwf Hdb Hso Hs Hinp. unfold after, step.
  destruct (tick fuel p cur inp) as [[st' out]|] eqn:Ht; [| auto].
  destruct (ok inp st' out); [| auto].
  destruct (tick_sound fuel p cur inp st' out Hwf Hdb Hinp Ht) as [H1 [_ [H3 _]]].
  split; [exact H1 | split; [intros f Hf; apply has_role_state, H3, Hf | eapply tick_state_sorted; eauto]].
Qed.

(** What a batch commits is a serial run of its ticks, in order (when the
    ticks of that run finish within the fuel bound). *)
Theorem sched_serial : forall ok fuel p sp S ins cur,
  wf_prog p = true -> state_only (decls p) S -> StronglySorted flt S ->
  db_ok (decls p) cur -> state_only (decls p) cur -> StronglySorted flt cur ->
  (forall inp, In inp ins -> db_ok (decls p) inp) ->
  (forall c inp, In inp ins -> exists x, tick fuel p c inp = Some x) ->
  let rs := sched ok fuel p sp S cur (map (fun inp => (inp, step_d ok fuel p S inp)) ins) in
  rs = serial ok fuel p cur (firstn (length rs) ins).
Proof.
  intros ok fuel p sp S ins. induction ins as [|inp ins IH]; intros cur Hwf HS HsS Hdb Hso Hs Hinp Hterm; simpl;
    [reflexivity |].
  destruct (step_d ok fuel p S inp) as [dS r] eqn:Hsd.
  destruct (resolve ok fuel p sp (tick_local sp p inp) S cur inp dS r) as [r'|] eqn:Hres; [| reflexivity].
  destruct (Hterm cur inp (or_introl eq_refl)) as [x Hx].
  assert (Hres' : resolve ok fuel p sp (tick_local sp p inp) S cur inp (fst (step_d ok fuel p S inp))
                    (snd (step_d ok fuel p S inp)) = Some r') by (rewrite Hsd; exact Hres).
  pose proof (resolve_correct ok fuel p sp _ S cur inp r' x Hwf HS Hso HsS Hs (fun H => H) Hres' Hx) as ->.
  simpl. f_equal.
  destruct (after_step_inv ok fuel p cur inp Hwf Hdb Hso Hs (Hinp inp (or_introl eq_refl))) as [Hdb' [Hso' Hs']].
  apply IH; auto.
  - intros i Hi. apply Hinp. right. exact Hi.
  - intros c i Hi. apply Hterm. right. exact Hi.
Qed.

(** So everything a batch commits is covered by [Platform.reach_ev_props] and
    [reach_ev_outputs]: each committed tick is a tick, from a reachable state,
    of an event. *)
Corollary sched_outputs : forall ok fuel p sp Sch init S ins,
  wf_prog p = true -> state_only (decls p) S -> db_ok (decls p) S -> StronglySorted flt S ->
  Platform.reach_ev fuel p Sch init S -> from_events p Sch ins ->
  (forall c inp, In inp ins -> exists x, tick fuel p c inp = Some x) ->
  forall st' out, In (Some (st', out)) (sched ok fuel p sp S S (map (fun inp => (inp, step_d ok fuel p S inp)) ins)) ->
  exists s ev, Platform.reach_ev fuel p Sch init s /\ tick fuel p s (Platform.inputs_of (decls p) Sch ev) = Some (st', out).
Proof.
  intros ok fuel p sp Sch init S ins Hwf HS Hdb Hs Hr Hev Hterm st' out Hin.
  assert (Hinp : forall inp, In inp ins -> db_ok (decls p) inp).
  { intros inp Hi. destruct (Hev inp Hi) as [ev ->]. apply Platform.inputs_db_ok. }
  rewrite (sched_serial ok fuel p sp S ins S Hwf HS Hs Hdb HS Hs Hinp Hterm) in Hin.
  eapply (serial_outputs ok fuel p Sch init); [exact Hr | | exact Hin].
  intros i Hi. apply Hev. eapply Platform.in_firstn. exact Hi.
Qed.
