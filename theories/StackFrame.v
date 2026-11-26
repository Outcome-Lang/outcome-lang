(** Scalar replacement of a fixed integer scratch array. Both templates are
    extracted and instantiated with the parser's expression constructors.
    Literal subscripts select a slot during compilation. Dynamic accesses
    compare an already evaluated index; the write's value is bound once. *)
From Stdlib Require Import String List Bool ZArith Lia.
From OC Require Import Types Expr.
Import ListNotations.
Local Open Scope Z_scope.

Section Templates.
  Context {A : Type}.
  Variable var : string -> A.
  Variable branch : Z -> A -> A -> A.

  Fixpoint frame_get (known : option Z) (k : Z) (slots : list string) (zero : A) : A :=
    match slots with
    | [] => zero
    | s :: ss =>
        match known with
        | Some i => if i =? k then var s else frame_get known (k+1) ss zero
        | None => branch k (var s) (frame_get known (k+1) ss zero)
        end
    end.

  Variable bind : string -> A -> A -> A.
  Fixpoint frame_put (known : option Z) (k : Z) (slots : list string) (v rest : A) : A :=
    match slots with
    | [] => rest
    | s :: ss =>
        let tail := frame_put known (k+1) ss v rest in
        match known with
        | Some i => if i =? k then bind s v tail else tail
        | None => bind s (branch k v (var s)) tail
        end
    end.
End Templates.

Definition icon (i : Z) := EConst (VInt i) TInt.
(** An unrolled loop supplies a known integer counter. Writes to the
    counter or to the counter plus a literal can select their slot directly. *)
Definition counter_index (i offset : Z) := i + offset.
Theorem counter_index_eval : forall E x i offset, lookup E x = Some (VInt i) ->
  eval E (EBin OAdd (EVar x) (icon offset)) = Some (VInt (counter_index i offset)).
Proof. intros. cbn [eval icon]. now rewrite H. Qed.

Definition test_slot idx k := EIf (EBin OEq (EVar idx) (icon k)).
Definition index_ok (known : option Z) (idx : string) E i :=
  match known with Some j => j = i | None => lookup E idx = Some (VInt i) end.

Lemma eval_test_slot : forall E idx i k a b, lookup E idx = Some (VInt i) ->
  eval E (test_slot idx k a b) = if i =? k then eval E a else eval E b.
Proof.
  intros. unfold test_slot, icon. cbn [eval]. rewrite H. cbn [eval_binop].
  unfold value_eqb. destruct (value_eq_dec (VInt i) (VInt k)); destruct (Z.eqb_spec i k); congruence.
Qed.

Theorem frame_get_eval : forall slots known idx E k i,
  index_ok known idx E i ->
  eval E (frame_get EVar (test_slot idx) known k slots (icon 0)) =
  match (if i <? k then None else nth_error slots (Z.to_nat (i-k))) with
  | Some s => lookup E s | None => Some (VInt 0) end.
Proof.
  induction slots as [|s ss IH]; intros known idx E k i H.
  - cbn [frame_get eval icon]. destruct (i <? k); [reflexivity|].
    now destruct (Z.to_nat (i-k)).
  - cbn [frame_get]. destruct known as [j|]; cbn [index_ok] in H.
    + subst j. destruct (Z.eqb_spec i k) as [->|D].
      * rewrite Z.ltb_irrefl, Z.sub_diag. reflexivity.
      * rewrite (IH (Some i) idx E (k+1) i eq_refl).
        destruct (Z.ltb_spec i k).
        -- replace (i <? k+1) with true by (symmetry; apply Z.ltb_lt; lia). reflexivity.
        -- replace (i <? k+1) with false by (symmetry; apply Z.ltb_ge; lia).
           replace (Z.to_nat (i-k)) with (S (Z.to_nat (i-(k+1)))) by lia. reflexivity.
    + rewrite eval_test_slot with (i:=i) by exact H.
      destruct (Z.eqb_spec i k) as [->|D].
      * rewrite Z.ltb_irrefl, Z.sub_diag. reflexivity.
      * rewrite (IH None idx E (k+1) i H). destruct (Z.ltb_spec i k).
        -- replace (i <? k+1) with true by (symmetry; apply Z.ltb_lt; lia). reflexivity.
        -- replace (i <? k+1) with false by (symmetry; apply Z.ltb_ge; lia).
           replace (Z.to_nat (i-k)) with (S (Z.to_nat (i-(k+1)))) by lia. reflexivity.
Qed.

(** The reference write visits the frame, changes the one matching slot,
    and keeps the previous value of each other slot. A literal store can
    omit the identity bindings entirely. *)
Fixpoint written_env (literal : bool) k slots i (v : value) (E : env) : option env :=
  match slots with
  | [] => Some E
  | s :: ss =>
    let continue := written_env literal (k+1) ss i v in
    if i =? k then continue ((s,v)::E)
    else if literal then continue E else
      match lookup E s with Some old => continue ((s,old)::E) | None => None end
  end.

Theorem frame_put_eval : forall slots known idx value_name E k i v body,
  ~ In idx slots -> ~ In value_name slots ->
  index_ok known idx E i -> lookup E value_name = Some v ->
  eval E (frame_put EVar (test_slot idx) ELet known k slots (EVar value_name) body) =
    match written_env (if known then true else false) k slots i v E with
    | Some E' => eval E' body | None => None end.
Proof.
  induction slots as [|s ss IH]; intros known idx vn E k i v b Di Dv Hi Hv; [reflexivity|].
  assert (Ei : String.eqb idx s = false) by (apply String.eqb_neq; intro Q; apply Di; left; now symmetry).
  assert (Ev : String.eqb vn s = false) by (apply String.eqb_neq; intro Q; apply Dv; left; now symmetry).
  cbn [frame_put written_env]. destruct known as [j|]; cbn [index_ok] in Hi.
  - subst j. destruct (i =? k); cbn [eval]; rewrite ?Hv; apply IH; cbn [index_ok lookup];
      rewrite ?Ev; intuition auto with *.
  - cbn [eval]. rewrite (eval_test_slot _ _ _ _ _ _ Hi).
    destruct (i =? k); cbn [eval]; rewrite ?Hv.
    + apply IH; cbn [index_ok lookup]; rewrite ?Ei, ?Ev; intuition auto with *.
    + destruct (lookup E s); [|reflexivity]. apply IH; cbn [index_ok lookup]; rewrite ?Ei, ?Ev; intuition auto with *.
Qed.

Fixpoint frame_hit k slots i x :=
  match slots with
  | [] => false
  | s :: ss => ((i =? k) && String.eqb x s) || frame_hit (k+1) ss i x
  end.

(** Every name outside the selected slot retains its original value. *)
Theorem written_env_lookup : forall slots literal k i v E E' x,
  written_env literal k slots i v E = Some E' ->
  lookup E' x = if frame_hit k slots i x then Some v else lookup E x.
Proof.
  induction slots as [|s ss IH]; intros literal k i v E E' x W.
  - inversion W. reflexivity.
  - cbn [written_env] in W. cbn [frame_hit]. destruct (i =? k).
    + rewrite (IH _ _ _ _ _ _ x W). cbn [lookup andb].
      destruct (String.eqb x s), (frame_hit (k+1) ss i x); reflexivity.
    + cbn [andb orb]. destruct literal.
      * exact (IH _ _ _ _ _ _ x W).
      * destruct (lookup E s) as [old|] eqn:S; [|discriminate].
        rewrite (IH _ _ _ _ _ _ x W). cbn [lookup].
        destruct (frame_hit (k+1) ss i x); [reflexivity|].
        destruct (String.eqb_spec x s); [subst; symmetry; exact S|reflexivity].
Qed.

(** A sparse frame keeps previously evaluated writes in lexical locals. A
    read walks them newest first. Checking the read index once also excludes
    all out-of-range writes, even when their indices equal the read index. *)
Section History.
  Context {A : Type}.
  Variable hit : string -> A -> A -> A.
  Variable var : string -> A.
  Fixpoint recent_get (entries : list (string * string)) (zero : A) : A :=
    match entries with
    | [] => zero
    | (key, val) :: older => hit key (var val) (recent_get older zero)
    end.
End History.

Definition in_frame (n i : Z) := (0 <=? i) && (i <? n).
Definition cell_after (n : Z) (w : Z * Z) (older : Z -> Z) (i : Z) :=
  if in_frame n (fst w) && (i =? fst w) then snd w else older i.

Definition history_ok (E : env) := Forall2 (fun names w : _ * _ =>
  lookup E (fst names) = Some (VInt (fst w)) /\ lookup E (snd names) = Some (VInt (snd w))).

(** Binding two fresh locals records exactly one write and preserves the
    values captured by all earlier entries, including writes to the same cell. *)
Lemma history_extend : forall E entries writes name v, history_ok E entries writes ->
  Forall (fun e => fst e <> name /\ snd e <> name) entries ->
  history_ok ((name,v)::E) entries writes.
Proof.
  intros E entries writes name v W. induction W as [|[k x] [j z] entries writes A W IH]; intro F.
  - constructor.
  - inversion F as [|? ? [K X] T]; subst. constructor.
    + destruct A as [A B]. cbn in *. apply String.eqb_neq in K, X. now rewrite K, X.
    + apply IH. exact T.
Qed.

Theorem history_push : forall E entries writes key val i z,
  history_ok E entries writes -> key <> val ->
  Forall (fun e => fst e <> key /\ snd e <> key) entries ->
  Forall (fun e => fst e <> val /\ snd e <> val) entries ->
  history_ok ((val,VInt z)::(key,VInt i)::E) ((key,val)::entries) ((i,z)::writes).
Proof.
  intros. constructor.
  - cbn. apply String.eqb_neq in H0. now rewrite H0, !String.eqb_refl.
  - apply history_extend; auto using history_extend.
Qed.

Definition hit_local (idx key : string) := EIf (EBin OEq (EVar idx) (EVar key)).
Definition guard_index idx n body :=
  EIf (EBin OAnd (EBin OLe (icon 0) (EVar idx)) (EBin OLt (EVar idx) (icon n))) body (icon 0).

Lemma recent_get_eval : forall E idx i names writes, lookup E idx = Some (VInt i) ->
  history_ok E names writes ->
  eval E (recent_get (hit_local idx) EVar names (icon 0)) =
  Some (VInt (fold_right (fun w old => if i =? fst w then snd w else old) 0 writes)).
Proof.
  intros E idx i names writes H W. induction W as [|[k v] [j z] names writes K W IH].
  - reflexivity.
  - destruct K as [K V]. cbn in K, V. cbn [recent_get hit_local eval fold_right fst snd].
    rewrite H, K. cbn [eval_binop]. unfold value_eqb.
    destruct (value_eq_dec (VInt i) (VInt j)), (Z.eqb_spec i j); try congruence; assumption.
Qed.

Theorem history_frame_eval : forall E idx i n names writes, lookup E idx = Some (VInt i) ->
  history_ok E names writes ->
  eval E (guard_index idx n (recent_get (hit_local idx) EVar names (icon 0))) =
  Some (VInt (fold_right (cell_after n) (fun _ => 0) writes i)).
Proof.
  intros E idx i n names writes H W. unfold guard_index. cbn [eval icon]. rewrite H.
  cbn [eval_binop]. fold (in_frame n i). rewrite (recent_get_eval _ _ _ _ _ H W).
  clear W names H E idx. induction writes as [|[j z] ws IH]; [now destruct (in_frame n i)|].
  cbn [fold_right fst snd]. unfold cell_after at 1. cbn [fst snd].
  destruct (Z.eqb_spec i j) as [->|N].
  - destruct (in_frame n j); cbn in *; congruence.
  - destruct (in_frame n j), (in_frame n i); cbn in *; congruence.
Qed.

(** A dense read checks the bounds once, then chooses one half at each
    internal node. The singleton can return its local without an equality
    test. Fuel only bounds construction; the fallback is the linear lookup. *)
Fixpoint split_get {A : Type} (var : string -> A) (lt eq : Z -> A -> A -> A)
    (fuel : nat) (k : Z) (slots : list string) (zero : A) : A :=
  match fuel with
  | O => frame_get var eq None k slots zero
  | S f =>
      match slots with
      | [] => zero
      | [s] => var s
      | _ =>
          let half := Nat.div2 (List.length slots) in
          let left := firstn half slots in
          let pivot := k + Z.of_nat (List.length left) in
          lt pivot (split_get var lt eq f k left zero)
                   (split_get var lt eq f pivot (skipn half slots) zero)
      end
  end.

Definition below_slot idx k := EIf (EBin OLt (EVar idx) (icon k)).
Lemma split_get_hit : forall fuel E idx k slots j s,
  lookup E idx = Some (VInt (k + Z.of_nat j)) -> nth_error slots j = Some s ->
  eval E (split_get EVar (below_slot idx) (test_slot idx) fuel k slots (icon 0)) = lookup E s.
Proof.
  induction fuel; intros E idx k slots j s H N.
  - cbn [split_get]. rewrite (frame_get_eval slots None idx E k (k+Z.of_nat j) H).
    replace (k+Z.of_nat j <? k) with false by (symmetry; apply Z.ltb_ge; lia).
    replace (Z.to_nat (k+Z.of_nat j-k)) with j by lia. now rewrite N.
  - destruct slots as [|a [|b ss]].
    + now destruct j.
    + destruct j as [|[|j]]; inversion N; reflexivity.
    + set (slots := a::b::ss). set (half := Nat.div2 (List.length slots)).
      set (l := firstn half slots). set (r := skipn half slots).
      set (pivot := k + Z.of_nat (List.length l)).
      change (eval E (below_slot idx pivot
        (split_get EVar (below_slot idx) (test_slot idx) fuel k l (icon 0))
        (split_get EVar (below_slot idx) (test_slot idx) fuel pivot r (icon 0))) = lookup E s).
      unfold below_slot at 1. cbn [eval icon]. rewrite H. cbn [eval_binop].
      change (nth_error slots j = Some s) in N.
      assert (A : slots = (l ++ r)%list) by (symmetry; apply firstn_skipn). rewrite A in N.
      destruct (Z.ltb_spec (k + Z.of_nat j) pivot).
      * rewrite nth_error_app1 in N by (unfold pivot in *; lia). eapply IHfuel; eassumption.
      * rewrite nth_error_app2 in N by (unfold pivot in *; lia).
        eapply IHfuel; [|exact N]. rewrite H. f_equal. f_equal. unfold pivot in *. lia.
Qed.

Theorem split_frame_eval : forall E idx i slots fuel, lookup E idx = Some (VInt i) ->
  eval E (guard_index idx (Z.of_nat (List.length slots))
     (split_get EVar (below_slot idx) (test_slot idx) fuel 0 slots (icon 0))) =
  if in_frame (Z.of_nat (List.length slots)) i then
    match nth_error slots (Z.to_nat i) with Some s => lookup E s | None => Some (VInt 0) end
  else Some (VInt 0).
Proof.
  intros. unfold guard_index. cbn [eval icon]. rewrite H. cbn [eval_binop].
  fold (in_frame (Z.of_nat (List.length slots)) i). destruct (in_frame _ _) eqn:B; [|reflexivity].
  unfold in_frame in B. apply andb_true_iff in B as [Lo Hi]. apply Z.leb_le in Lo. apply Z.ltb_lt in Hi.
  destruct (nth_error slots (Z.to_nat i)) as [s|] eqn:S.
  - apply (split_get_hit fuel E idx 0 slots (Z.to_nat i) s); [now rewrite Z2Nat.id by lia|exact S].
  - apply nth_error_None in S. lia.
Qed.

(** Loop statements compose a single continuation for each counter in order.
    If a step returns early it can discard that continuation altogether. *)
Fixpoint frame_for {A : Type} (n : nat) (step : nat -> A -> A) (tail : A) : A :=
  match n with
  | O => tail
  | S k => frame_for k step (step k tail)
  end.

Theorem frame_for_order : forall (A : Type) n step (tail : A),
  frame_for n step tail = fold_right step tail (seq 0 n).
Proof.
  induction n; intros; [reflexivity|].
  cbn [frame_for]. rewrite IHn, seq_S, fold_right_app. reflexivity.
Qed.
