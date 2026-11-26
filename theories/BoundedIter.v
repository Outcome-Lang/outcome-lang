(** Small bounded iterations lower to existing lets and lazy conditionals.
    The surface parser instantiates this same template with surface constructors.
    No callback, loop state or resource accounting is added to the runtime. *)
From Stdlib Require Import String List Bool Lia.
From OC Require Import Types Expr.
Import ListNotations.

Fixpoint iter_template {A : Type} (n : nat) (finish : A) (test advance : A -> A) : A :=
  match n with
  | O => finish
  | S k => test (advance (iter_template k finish test advance))
  end.

(** Reference semantics, counting guard evaluations and accepted advances. *)
Fixpoint iter_steps (n : nat) (name : string) (done next : expr) (E : env)
  : option value * (nat * nat) :=
  match n with
  | O => (lookup E name, (0, 0))
  | S k =>
      match eval E done with
      | Some (VBool true) => (lookup E name, (1, 0))
      | Some (VBool false) =>
          match eval E next with
          | None => (None, (1, 0))
          | Some v => let '(answer, (tests, steps)) := iter_steps k name done next ((name,v)::E) in
                      (answer, (S tests, S steps))
          end
      | _ => (None, (1, 0))
      end
  end.

Theorem iter_template_eval : forall n name done next E,
  eval E (iter_template n (EVar name) (fun r => EIf done (EVar name) r)
                (fun r => ELet name next r)) = fst (iter_steps n name done next E).
Proof.
  induction n; intros; [reflexivity |].
  cbn [iter_template eval iter_steps]. destruct (eval E done) as [v|]; [destruct v |]; try reflexivity.
  destruct b; [reflexivity |]. destruct (eval E next); [| reflexivity].
  rewrite IHn. destruct (iter_steps n _ _ _ _) as [? [? ?]]. reflexivity.
Qed.

Theorem iter_steps_bounded : forall n name done next E,
  let '(_, (tests, steps)) := iter_steps n name done next E in steps <= tests /\ tests <= n.
Proof.
  induction n; intros; [cbn; lia |].
  cbn [iter_steps]. destruct (eval E done) as [v|]; [destruct v |]; try (cbn; lia).
  destruct b; [cbn; lia |]. destruct (eval E next) as [v|]; [| cbn; lia].
  specialize (IHn name done next ((name,v)::E)).
  destruct (iter_steps n _ _ _ _) as [? [? ?]]. lia.
Qed.
