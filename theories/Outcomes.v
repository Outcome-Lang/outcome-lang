(** * Outcomes: properties a program promises, and how they are checked.

    - [key_holds P r ks]: at most one [r] fact per value of the key columns [ks].
    - [answers_holds P Q r kr o ko]: every [r] fact in [P] has an [o] fact in
      [Q] with the same key ("every request gets a response").
    - [never_holds P q]: the query [q] has no solution ("this never happens").

    Each has an executable checker proved to decide it exactly, so it can run
    as a monitor on every tick (or in differential tests). Properties that must
    hold for *all* inputs are proved in Rocq against the declarative semantics;
    see [tests/rocq/ServerProof.v]. *)

From Stdlib Require Import String List Bool.
From OC Require Import Types Expr Rules Safety Semantics.
Import ListNotations.

Definition project (ks : list nat) (vs : list value) : list (option value) :=
  map (fun i => nth_error vs i) ks.

Definition key_holds (P : fset) (r : rel) (ks : list nat) : Prop :=
  forall vs1 vs2, P (r, vs1) -> P (r, vs2) ->
    project ks vs1 = project ks vs2 -> vs1 = vs2.

Definition answers_holds (P Q : fset) (r : rel) (kr : list nat) (o : rel) (ko : list nat)
  : Prop :=
  forall vs, P (r, vs) -> exists ws, Q (o, ws) /\ project kr vs = project ko ws.

Definition never_holds (P : fset) (q : list literal) : Prop :=
  ~ exists s, Forall (holds P s) q.

(** ** Executable checkers *)

Definition ov_eq_dec : forall a b : option value, {a = b} + {a <> b}.
Proof. decide equality. apply value_eq_dec. Defined.

Definition proj_eqb (a b : list (option value)) : bool :=
  if list_eq_dec ov_eq_dec a b then true else false.

Definition rows (d : db) (r : rel) : list (list value) :=
  map snd (filter (fun f => String.eqb (fst f) r) d).

Definition key_check (d : db) (r : rel) (ks : list nat) : bool :=
  forallb (fun a =>
    forallb (fun b => implb (proj_eqb (project ks a) (project ks b)) (vals_eqb a b))
            (rows d r)) (rows d r).

Definition answers_check (d1 d2 : db) (r : rel) (kr : list nat) (o : rel) (ko : list nat)
  : bool :=
  forallb (fun a => existsb (fun b => proj_eqb (project kr a) (project ko b)) (rows d2 o))
          (rows d1 r).

Definition never_check (D : list reldecl) (d : db) (q : list literal) : bool :=
  match check_body D [] q with
  | Some _ => match eval_body d q [] with [] => true | _ :: _ => false end
  | None => false
  end.

Lemma in_rows : forall d r vs, In vs (rows d r) <-> In (r, vs) d.
Proof.
  unfold rows. intros d r vs. rewrite in_map_iff. split.
  - intros [[r' vs'] [Hs Hf]]. simpl in Hs. subst vs'.
    apply filter_In in Hf as [Hf Hr]. simpl in Hr.
    apply String.eqb_eq in Hr. subst. auto.
  - intros Hf. exists (r, vs). split; auto.
    apply filter_In. simpl. rewrite String.eqb_refl. auto.
Qed.

Lemma proj_eqb_iff : forall a b, proj_eqb a b = true <-> a = b.
Proof. unfold proj_eqb. intros a b. destruct (list_eq_dec ov_eq_dec a b); split; congruence. Qed.



Theorem key_check_correct : forall d r ks,
  key_check d r ks = true <-> key_holds (in_db d) r ks.
Proof.
  unfold key_check, key_holds, in_db. intros d r ks.
  rewrite forallb_forall. split.
  - intros H vs1 vs2 H1 H2 Hp.
    apply in_rows in H1, H2.
    specialize (H vs1 H1). rewrite forallb_forall in H. specialize (H vs2 H2).
    apply proj_eqb_iff in Hp. rewrite Hp in H. simpl in H.
    apply vals_eqb_iff. auto.
  - intros H a Ha. apply forallb_forall. intros b Hb.
    apply in_rows in Ha, Hb.
    destruct (proj_eqb (project ks a) (project ks b)) eqn:Hp; simpl; auto.
    apply proj_eqb_iff in Hp. apply vals_eqb_iff. auto.
Qed.

Theorem answers_check_correct : forall d1 d2 r kr o ko,
  answers_check d1 d2 r kr o ko = true <->
  answers_holds (in_db d1) (in_db d2) r kr o ko.
Proof.
  unfold answers_check, answers_holds, in_db. intros d1 d2 r kr o ko.
  rewrite forallb_forall. split.
  - intros H vs Hvs. apply in_rows in Hvs. specialize (H vs Hvs).
    apply existsb_exists in H as [ws [Hws Hp]].
    apply in_rows in Hws. apply proj_eqb_iff in Hp. eauto.
  - intros H a Ha. apply in_rows in Ha. destruct (H a Ha) as [ws [Hws Hp]].
    apply existsb_exists. exists ws. split; [apply in_rows; auto | apply proj_eqb_iff; auto].
Qed.

Theorem never_check_correct : forall D d q G,
  check_body D [] q = Some G ->
  never_check D d q = true <-> never_holds (in_db d) q.
Proof.
  unfold never_check, never_holds. intros D d q G Hc. rewrite Hc. split.
  - intros He [s Hall].
    destruct (eval_body_complete _ _ _ _ _ _ _ Hc dom_eq_nil (agree_nil [] s) Hall)
      as [E [Hin _]].
    destruct (eval_body d q []); [contradiction | discriminate].
  - intros Hn. destruct (eval_body d q []) as [|E Es] eqn:He; auto.
    exfalso. apply Hn. exists E.
    assert (Hin : In E (eval_body d q [])) by (rewrite He; simpl; auto).
    destruct (eval_body_sound _ _ _ _ _ _ _ Hc dom_eq_nil Hin) as [_ [_ Hall]].
    auto.
Qed.

(** ** Reasoning principles for proofs about concrete programs *)

(** Relations a stratum does not define are passed through unchanged. *)
Lemma lm_frame : forall rs B M f,
  least_model rs B M -> ~ In (fst f) (heads rs) -> (M f <-> B f).
Proof.
  intros rs B M f [HB [_ [HF _]]] Hn. split.
  - intros H. destruct (HF f H); [auto | contradiction].
  - apply HB.
Qed.

(** A fact not in the base is in the model exactly when some rule derives it. *)
Lemma lm_derived : forall rs B M f,
  neg_frozen rs -> least_model rs B M -> ~ B f ->
  (M f <-> exists r, In r rs /\ consequence M r f).
Proof.
  intros rs B M f Hfz Hlm HnB. split.
  - intros Hf. destruct (least_model_supported rs B M Hfz Hlm f Hf); [contradiction | auto].
  - intros [r [Hr Hc]]. destruct Hlm as [_ [HC _]]. eapply HC; eauto.
Qed.

(** Runs: states reachable from [init] when every input batch satisfies [Ok]. *)
Inductive reachable (p : prog) (Ok : db -> Prop) (init : db) : db -> Prop :=
| reach_init : reachable p Ok init init
| reach_step : forall st inp st' out,
    reachable p Ok init st -> Ok inp -> tick_spec p st inp st' out ->
    reachable p Ok init st'.

Theorem invariant_principle : forall p Ok init (Inv : db -> Prop),
  Inv init ->
  (forall st inp st' out, Inv st -> Ok inp -> tick_spec p st inp st' out -> Inv st') ->
  forall st, reachable p Ok init st -> Inv st.
Proof. intros p Ok init Inv H0 Hstep st Hr. induction Hr; eauto. Qed.
