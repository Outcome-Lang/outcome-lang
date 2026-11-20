(** * Rules that read this tick's inputs first (gend, step 4 of the
    compiled incremental maintenance design, docs/archive/research/wasm_backend.md)

    [GirGen.cg_plan] runs a rule body in the order it is written. sales'
    [next purchase(o, c, s, a) :- purchase(o, c, s, _), revised(o, a)]
    scans all purchases before it probes [revised], which has a row only
    on a tick whose inputs revise a price. [NextOrder.sord_rule] (and so
    [GirOrder.ord_prog]) scores both atoms alike, neither an input nor
    with a bound column, and keeps the order.

    [iord_rule] is [sord_rule]'s greedy order with one more kind of cheap
    scan: a relation each of whose rules reads, positively, an input or
    such a relation ([inp_rels]: it has facts only on a tick with inputs,
    few of them). It keeps a new order only when it reads fewer relations
    slowly and both orders type ([check_rule]), so it is a [perm_rw]
    ([iord_perm_rw]: the body permuted, the same facts by
    [Semantics.apply_rule_iff] and [NextOrder.consequence_body]).
    [iord_prog] applies it to genwo's program ([GirOrder.ord_prog]);
    [tick_iord_prog] is [GirOrder.tick_map_rules] then [tick_ord_prog].
    [gendo] is [GirDelta.gendx] on the reordered program; [gendo_load_spec]
    and [gendo_tick_spec] restate gendx's theorems against the program as
    written. *)

From Stdlib Require Import String List Bool Sorting.Sorted Sorting.Permutation.
From OC Require Import Types Order Expr Rules Safety Semantics Gir GirGen GirProof GirCarried GirSkipW GirIndex NextOrder GirOrder GirDeltaSub GirDelta.
Import ListNotations.

(** ** Relations that have facts only on a tick with inputs *)

(** The relations a body reads positively. *)
Definition body_pos (ls : list literal) : list rel :=
  flat_map (fun l => match l with LPos y _ => [y] | _ => [] end) ls.

(** One stratum: its heads each of whose rules reads, positively, an input
    or such a relation of an earlier stratum. *)
Definition inp_step (D : list reldecl) (acc : list rel) (rs : list rule) : list rel :=
  acc ++ filter (fun h => forallb (fun r => negb (String.eqb (head r) h) ||
                                         existsb (fun y => ord_input D y || mem y acc) (body_pos (body r))) rs)
                (dedup_rels (map head rs)).

Definition inp_rels (p : prog) : list rel := fold_left (inp_step (decls p)) (strata p) [].

(** ** The order: [NextOrder.sord_rule]'s, with those relations read as inputs are *)

Definition iord_score (D : list reldecl) (inr ixr : list rel) (B : list string) (l : literal) : option nat :=
  match l with
  | LPos r ps => Some (if first_bound B ps && mem r ixr then 1
                       else if ord_input D r || mem r inr then 2 else 4)
  | _ => ord_score D ixr B l
  end.

(** The positive literals a body reads slowly: neither through a first-key
    lookup nor a relation that has facts only with inputs. *)
Fixpoint iord_slow (D : list reldecl) (inr ixr : list rel) (B : list string) (ls : list literal) : nat :=
  match ls with
  | [] => 0
  | l :: ls' =>
      match l with
      | LPos r ps => if (first_bound B ps && mem r ixr) || ord_input D r || mem r inr then 0 else 1
      | _ => 0
      end + iord_slow D inr ixr (ord_binds B l) ls'
  end.

Definition iord_rule (D : list reldecl) (inr ixr : list rel) (r : rule) : rule :=
  let bs := sgo (iord_score D inr ixr) (length (body r)) [] (body r) in
  if Nat.ltb (iord_slow D inr ixr [] bs) (iord_slow D inr ixr [] (body r))
     && check_rule D r && check_rule D (ord_with r bs)
  then ord_with r bs else r.

Lemma iord_rule_out : forall D inr ixr r d f, In f (apply_rule d (iord_rule D inr ixr r)) <-> In f (apply_rule d r).
Proof.
  intros D inr ixr r d f. unfold iord_rule. cbv zeta.
  match goal with |- context [if ?c then _ else _] => destruct c eqn:E end; [| reflexivity].
  apply andb_true_iff in E as [E C2]. apply andb_true_iff in E as [_ C1].
  rewrite (apply_rule_iff D _ _ f C2), (apply_rule_iff D _ _ f C1). symmetry. apply consequence_body, sgo_perm.
Qed.

Lemma iord_perm_rw : forall D inr ixr, perm_rw (iord_rule D inr ixr).
Proof.
  intros D inr ixr r. unfold iord_rule. cbv zeta.
  match goal with |- context [if ?c then _ else _] => destruct c eqn:E end;
    [| split; [reflexivity | split; [reflexivity | intros; reflexivity]]].
  split; [reflexivity |]. split; [apply sgo_perm |]. intros d x.
  apply andb_true_iff in E as [E C2]. apply andb_true_iff in E as [_ C1].
  rewrite (apply_rule_iff D _ _ x C2), (apply_rule_iff D _ _ x C1). symmetry. apply consequence_body, sgo_perm.
Qed.

(** ** gend on the reordered program *)

(** genwo's program ([GirOrder.ord_prog]) with every rule in that order. *)
Definition iord_prog (p : prog) : prog :=
  let q := ord_prog p in map_rules (iord_rule (decls q) (inp_rels q) (map rname (decls q))) q.

Theorem tick_iord_prog : forall fuel p s i, StronglySorted flt s -> tick fuel (iord_prog p) s i = tick fuel p s i.
Proof.
  intros fuel p s i Ss. unfold iord_prog. cbv zeta.
  rewrite (tick_map_rules _ fuel (ord_prog p) s i (iord_perm_rw _ _ _) Ss). exact (tick_ord_prog fuel p s i Ss).
Qed.

Lemma states_iord : forall p, states_of (iord_prog p) = states_of p.
Proof. reflexivity. Qed.

Definition gendo (fuel : nat) (p : prog) : option gcodec := gendx fuel (iord_prog p).
Definition gendo_sts (p : prog) : option (list (list ty)) := gendx_sts (iord_prog p).
(** The program whose carried tables [gendo]'s code keeps. *)
Definition gendo_prog (p : prog) : prog := ix_prog (iord_prog p).

Theorem gendo_load_spec : forall fuel p g s t,
  gendo fuel p = Some g -> StronglySorted flt s -> (forall f, In f s -> In (fst f) (states_of p)) ->
  genc_load g s = Some t -> crepd fuel (gendo_prog p) t s.
Proof. intros fuel p g s t Hg Ss Hsr Hl. exact (gendx_load_spec fuel (iord_prog p) g s t Hg Ss Hsr Hl). Qed.

Theorem gendo_tick_spec : forall fuel p g t s inputs t' adds dels outs,
  gendo fuel p = Some g -> crepd fuel (gendo_prog p) t s ->
  genc_tick g t (ix_strip inputs) = Some (t', adds, dels, outs) ->
  exists s', tick fuel p s inputs = Some (s', outs) /\ crepd fuel (gendo_prog p) t' s' /\ adds = fresh s' s /\ dels = fresh s s'.
Proof.
  intros fuel p g t s inputs t' adds dels outs Hg Hc Hr.
  destruct (gendx_tick_spec fuel (iord_prog p) g t s inputs t' adds dels outs Hg Hc Hr) as [s' [Ht Rest]].
  exists s'. split; [| exact Rest]. rewrite <- (tick_iord_prog fuel p s inputs (crepd_sorted _ _ _ _ Hc)). exact Ht.
Qed.

Print Assumptions tick_iord_prog.
Print Assumptions gendo_load_spec.
Print Assumptions gendo_tick_spec.
