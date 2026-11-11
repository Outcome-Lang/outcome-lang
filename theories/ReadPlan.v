(** * Reject unrelated scan rows before allocating variable bindings

    A column matcher normally visits columns in order, allocating a binding
    for each new variable. When a later column is an outer equality, most
    candidates can be rejected before any bindings are made. A guard is only
    a necessary condition: the original matcher still checks every survivor.
    Indexed lookups and rules without a useful guard keep [rexec]. *)
From Stdlib Require Import List String Bool Arith Lia.
From OC Require Import Types Order Expr Rules Plan.
Import ListNotations.
Open Scope list_scope.

Inductive guard_value := GuardConst (v : value) | GuardSlot (i : nat).
Definition scan_guard := option (nat * guard_value).

Definition guard_shift (g : scan_guard) : scan_guard :=
  option_map (fun '(column, v) => (S column, v)) g.

Fixpoint guard_of (bound : nat) (os : list colop) : scan_guard :=
  match os with
  | [] => None
  | OSkip :: rest => guard_shift (guard_of bound rest)
  | OBind :: rest => guard_shift (guard_of (S bound) rest)
  | OConst v :: _ => Some (0, GuardConst v)
  | OSlot i :: rest =>
      if bound <=? i then Some (0, GuardSlot (i - bound))
      else guard_shift (guard_of bound rest)
  end.

(** Read an outer slot once per scan, rather than once per candidate row. *)
Definition guard_prepare (g : scan_guard) (sv : list value) : option (nat * option value) :=
  option_map (fun '(column, v) => (column, match v with
    | GuardConst c => Some c | GuardSlot i => nth_error sv i end)) g.

(** Compare directly without allocating [Some actual] for each scanned row. *)
Fixpoint guard_lookup (column : nat) (expected : value) (vs : list value) : bool :=
  match vs, column with
  | [], _ => false
  | actual :: _, 0 => value_eqb expected actual
  | _ :: rest, S column' => guard_lookup column' expected rest
  end.

Lemma guard_lookup_eq : forall column expected vs,
  guard_lookup column expected vs =
  match nth_error vs column with Some actual => value_eqb expected actual | None => false end.
Proof. induction column; intros expected [|v vs]; cbn; try reflexivity. apply IHcolumn. Qed.

Definition guard_test (g : option (nat * option value)) (vs : list value) : bool :=
  match g with
  | None => true
  | Some (_, None) => false
  | Some (column, Some expected) => guard_lookup column expected vs
  end.

Lemma guard_shift_test : forall g sv v vs,
  guard_test (guard_prepare (guard_shift g) sv) (v :: vs) =
  guard_test (guard_prepare g sv) vs.
Proof. intros [[column [c|i]]|] sv v vs; cbn; [reflexivity | destruct (nth_error sv i); reflexivity | reflexivity]. Qed.

Theorem guard_of_necessary : forall os pre sv vs out,
  exec_cols os (pre ++ sv) vs = Some out ->
  guard_test (guard_prepare (guard_of (List.length pre) os) sv) vs = true.
Proof.
  induction os as [|op os IH]; intros pre sv [|v vs] out E; try discriminate.
  - reflexivity.
  - destruct op as [|c|i|].
    + cbn [exec_cols] in E. cbn [guard_of]. rewrite guard_shift_test. eapply IH; exact E.
    + cbn [exec_cols] in E. destruct (value_eqb c v) eqn:Eq; [| discriminate].
      cbn [guard_of guard_prepare guard_test]. exact Eq.
    + cbn [exec_cols] in E. cbn [guard_of]. destruct (List.length pre <=? i) eqn:B.
      * apply Nat.leb_le in B. rewrite nth_error_app2 in E by exact B.
        change ((match nth_error sv (i - List.length pre) with Some x => value_eqb x v | None => false end) = true).
        destruct (nth_error sv (i - List.length pre)) as [x|] eqn:N; [| discriminate].
        destruct (value_eqb x v) eqn:Eq; [reflexivity | discriminate].
      * rewrite guard_shift_test. destruct (nth_error (pre ++ sv) i) as [x|]; [| discriminate].
        destruct (value_eqb x v); [eapply IH; exact E | discriminate].
    + cbn [exec_cols] in E. cbn [guard_of]. rewrite guard_shift_test.
      apply (IH (v :: pre) sv vs out). exact E.
Qed.

Definition scan_guard_for (k : kref) (os : list colop) : scan_guard :=
  match k with KNone => guard_of 0 os | _ => None end.

Lemma scan_guard_necessary : forall k os sv vs out,
  exec_cols os sv vs = Some out ->
  guard_test (guard_prepare (scan_guard_for k os) sv) vs = true.
Proof.
  intros k os sv vs out E. destruct k; try reflexivity.
  exact (guard_of_necessary os [] sv vs out E).
Qed.

Fixpoint guarded_rexec (p : list rstep) (sv : list value) : list (list value) :=
  match p with
  | [] => [sv]
  | RScan r e k os :: rest =>
      let guard := guard_prepare (scan_guard_for k os) sv in
      flat_map (fun f =>
        if String.eqb (fst f) r && guard_test guard (snd f) then
          match exec_cols os sv (snd f) with
          | Some sv' => guarded_rexec rest sv' | None => [] end
        else []) (ecands e sv r k)
  | RNot r e k os :: rest =>
      if existsb (matches_c r os sv) (ecands e sv r k) then [] else guarded_rexec rest sv
  | RLet e :: rest =>
      match ceval sv e with Some v => guarded_rexec rest (v :: sv) | None => [] end
  | RIf e :: rest =>
      match ceval sv e with Some (VBool true) => guarded_rexec rest sv | _ => [] end
  | RIn e :: rest =>
      match ceval sv e with Some v => flat_map (fun x => guarded_rexec rest (x :: sv)) (elems v) | None => [] end
  end.

Theorem guarded_rexec_eq : forall p sv, guarded_rexec p sv = rexec p sv.
Proof.
  induction p as [|st p IH]; intros sv; [reflexivity |].
  destruct st as [r e k os|r e k os|e|e|e]; cbn [guarded_rexec rexec].
  - apply flat_map_ext. intros [rr vs]. cbn [fst snd].
    destruct (String.eqb rr r); cbn; [| reflexivity].
    destruct (exec_cols os sv vs) as [sv'|] eqn:E.
    + rewrite (scan_guard_necessary k os sv vs sv' E). apply IH.
    + destruct (guard_test _ _); reflexivity.
  - destruct (existsb _ _); [reflexivity | apply IH].
  - destruct (ceval sv e); [apply IH | reflexivity].
  - destruct (ceval sv e) as [[]|]; try reflexivity. destruct b; [apply IH | reflexivity].
  - destruct (ceval sv e); [| reflexivity]. apply flat_map_ext. intros w. apply IH.
Qed.

Definition read_wanted (p : list rstep) : bool :=
  existsb (fun st => match st with
    | RScan _ _ k os => match scan_guard_for k os with Some _ => true | None => false end
    | _ => false end) p.

Definition read_rexec (p : list rstep) (sv : list value) : list (list value) :=
  if read_wanted p then guarded_rexec p sv else rexec p sv.

Theorem read_rexec_eq : forall p sv, read_rexec p sv = rexec p sv.
Proof. intros p sv. unfold read_rexec. destruct (read_wanted p); [apply guarded_rexec_eq | reflexivity]. Qed.

Print Assumptions guard_of_necessary.
Print Assumptions read_rexec_eq.
