(** * Static body order for the Wasm step, as a program rewrite

    The generated code ([GirGen.cg_plan]) runs a rule body in the order it
    is written: each positive literal is a binary search on its first
    column when that column is known, else a scan. Written big relation
    first, [bought(r, o, n) :- purchase(o, c, p), product(p, n),
    customer(c, _), lookup(r, c)] (join-bad) scans every purchase on every
    read.

    [ord_prog] puts every rule body in [NextOrder.sord_rule]'s static order
    before [GirIndex.ix_prog] picks its equality indexes. Every relation
    counts as indexed ([ixr]: the generated code looks any table up by
    binary search on its first column), and the relations a bound column
    in any position can serve ([nh]) are those [ix_prog] can index
    ([ord_ixable]: flat state relations the program never changes; a
    relation that changes has no index on this path, so a read of it by a
    later column is counted as the scan it is). A rule is reordered only
    when the new order reads fewer relations slowly and both orders type
    ([sord_rule]); join-bad becomes join-good, and [ix_prog] then gives
    [purchase] its customer index. (The unproved prototype, feb1dfa, took
    the next-rule heads as [nh]; for the bench profiles both choose the
    same orders.)

    The order is a performance choice only. Any rewrite that keeps each
    rule's head, permutes its body and keeps the facts it derives from any
    database ([perm_rw]; [NextOrder.sord_rule_parts]) keeps [tick]
    ([tick_map_rules]), so [tick_ord_prog]: the reordered program's tick is
    the program's. [genwo] is [GirIndex.genwx] on the reordered program;
    [genwo_load_spec] and [genwo_tick_spec] restate [genwx]'s theorems for
    it, against the program as written. [genwx] and its theorems are
    unchanged: a user of [genwx] moves to [genwo] by naming it. *)

From Stdlib Require Import String List Bool Sorting.Sorted Sorting.Permutation.
From OC Require Import Types Order Expr Rules Safety Semantics Gir GirGen GirCarried GirSkipW GirIndex NextOrder.
Import ListNotations.

(** ** Rewriting every rule *)

(** The program with [f] applied to each of its rules. *)
Definition map_rules (f : rule -> rule) (p : prog) : prog :=
  mkProg (decls p) (map (map f) (strata p)) (map f (next_rules p)).

(** What [tick] needs of a rule rewrite: the same head, a permutation of
    the body, and the same facts from any database. *)
Definition perm_rw (f : rule -> rule) : Prop :=
  forall r, head (f r) = head r /\ Permutation (body r) (body (f r)) /\
            forall d x, In x (apply_rule d (f r)) <-> In x (apply_rule d r).

Lemma go_existsb_perm : forall {A} (g : A -> bool) l l', Permutation l l' -> existsb g l = existsb g l'.
Proof.
  intros A g l l' P. induction P as [| x l l' _ IH | x y l | l l' l'' _ IH1 _ IH2]; cbn [existsb].
  - reflexivity.
  - rewrite IH. reflexivity.
  - destruct (g x), (g y); reflexivity.
  - rewrite IH1. exact IH2.
Qed.

Lemma perm_rw_reads_own : forall f rs, perm_rw f -> reads_own (map f rs) = reads_own rs.
Proof.
  intros f rs Hf. unfold reads_own. cbv zeta.
  assert (Hh : heads (map f rs) = heads rs).
  { unfold heads. rewrite map_map. apply map_ext. intros r. apply (Hf r). }
  rewrite Hh. clear Hh. generalize (heads rs) as hs. intros hs.
  induction rs as [|r rs IH]; [reflexivity |]. cbn [map existsb]. rewrite IH. f_equal.
  symmetry. apply go_existsb_perm. exact (proj1 (proj2 (Hf r))).
Qed.

Lemma perm_rw_outs : forall f rs d x, perm_rw f ->
  In x (flat_map (apply_rule d) (map f rs)) <-> In x (flat_map (apply_rule d) rs).
Proof.
  intros f rs d x Hf. rewrite !in_flat_map. split.
  - intros [r' [Hr' Hx]]. apply in_map_iff in Hr' as [r [<- Hr]]. exists r. split; [exact Hr |].
    exact (proj1 (proj2 (proj2 (Hf r)) d x) Hx).
  - intros [r [Hr Hx]]. exists (f r). split; [apply in_map, Hr |].
    exact (proj2 (proj2 (proj2 (Hf r)) d x) Hx).
Qed.

(** One round of a stratum depends only on the facts its rules derive. *)
Lemma apply_all_ext : forall src rs rs' acc, StronglySorted flt acc ->
  (forall x, In x (flat_map (apply_rule src) rs') <-> In x (flat_map (apply_rule src) rs)) ->
  apply_all src rs' acc = apply_all src rs acc.
Proof.
  intros src rs rs' acc Sa O.
  destruct (apply_all_spec src rs' acc) as [I' [_ [So' _]]].
  destruct (apply_all_spec src rs acc) as [I [_ [So _]]].
  pose proof (ix_apply_all_ch src rs' acc Sa) as C'.
  pose proof (ix_apply_all_ch src rs acc Sa) as C.
  destruct (apply_all src rs' acc) as [l' c']. destruct (apply_all src rs acc) as [l c].
  cbn [fst snd] in I', I, So', So, C', C. f_equal.
  - apply fsorted_unique; [exact (So' Sa) | exact (So Sa) |]. intros x. rewrite I', I, (O x). reflexivity.
  - apply ix_bool_iff. rewrite C', C. split; intros [x [Hx Hn]]; exists x; (split; [| exact Hn]).
    + exact (proj1 (O x) Hx).
    + exact (proj2 (O x) Hx).
Qed.

Lemma perm_rw_saturate : forall f fuel rs d, perm_rw f -> StronglySorted flt d ->
  saturate_ref fuel (map f rs) d = saturate_ref fuel rs d.
Proof.
  intros f fuel. induction fuel as [|n IH]; intros rs d Hf Sd; [reflexivity |].
  cbn [saturate_ref]. rewrite (perm_rw_reads_own f rs Hf).
  rewrite (apply_all_ext d rs (map f rs) d Sd (fun x => perm_rw_outs f rs d x Hf)).
  pose proof (proj1 (proj2 (proj2 (apply_all_spec d rs d))) Sd) as So.
  destruct (apply_all d rs d) as [d' ch]. cbn [fst] in So.
  destruct (negb (reads_own rs)); [reflexivity |]. destruct ch; [exact (IH rs d' Hf So) | reflexivity].
Qed.

Lemma perm_rw_run_strata : forall f fuel ss d, perm_rw f -> StronglySorted flt d ->
  run_strata fuel (map (map f) ss) d = run_strata fuel ss d.
Proof.
  intros f fuel ss. induction ss as [|rs ss IH]; intros d Hf Sd; [reflexivity |].
  cbn [map run_strata]. rewrite !saturate_eq, (perm_rw_saturate f fuel rs d Hf Sd).
  destruct (saturate_ref fuel rs d) as [d'|] eqn:E; [| reflexivity].
  exact (IH d' Hf (Safety.saturate_ref_sorted fuel rs d d' Sd E)).
Qed.

(** Such a rewrite keeps the tick. *)
Theorem tick_map_rules : forall f fuel p s i, perm_rw f -> StronglySorted flt s ->
  tick fuel (map_rules f p) s i = tick fuel p s i.
Proof.
  intros f fuel p s i Hf Ss. rewrite !tick_eq. unfold map_rules. cbn [strata decls next_rules].
  rewrite (perm_rw_run_strata f fuel (strata p) (add_facts i s) Hf (add_facts_sorted i s Ss)).
  destruct (run_strata fuel (strata p) (add_facts i s)) as [d|]; [| reflexivity].
  rewrite (apply_all_ext d (next_rules p) (map f (next_rules p)) [] ltac:(constructor)
             (fun x => perm_rw_outs f (next_rules p) d x Hf)).
  reflexivity.
Qed.

(** ** The order *)

(** The relations [ix_prog] can give an equality index: state relations
    with flat columns that the program never changes ([GirIndex.ix_cand]). *)
Definition ord_ixable (p : prog) : list rel :=
  filter (fun r => match ix_cand (decls p) (ix_static p) r with Some _ => true | None => false end)
         (map rname (decls p)).

(** [sord_rule] with every relation indexed (the generated code looks any
    table up by binary search on its first column) and the relations
    [ix_prog] can index as those a bound column of any position serves. *)
Definition ord_rr (p : prog) : rule -> rule :=
  sord_rule (decls p) (ord_ixable p) (map rname (decls p)).

Definition ord_prog (p : prog) : prog := map_rules (ord_rr p) p.

Lemma sord_perm_rw : forall D nh ixr, perm_rw (sord_rule D nh ixr).
Proof.
  intros D nh ixr r. destruct (sord_rule_parts D nh ixr r) as [Hh [_ Ho]].
  split; [exact Hh |]. split; [| exact Ho].
  destruct (sord_rule_cases D nh ixr r) as [E | [bs [E [P _]]]]; rewrite E; [reflexivity | exact P].
Qed.

(** The headline: the reordered program's tick is the program's. *)
Theorem tick_ord_prog : forall fuel p s i, StronglySorted flt s ->
  tick fuel (ord_prog p) s i = tick fuel p s i.
Proof. intros fuel p s i Ss. unfold ord_prog, ord_rr. apply tick_map_rules; [apply sord_perm_rw | exact Ss]. Qed.

Lemma states_ord : forall p, states_of (ord_prog p) = states_of p.
Proof. reflexivity. Qed.

(** ** The skipping code of the reordered program *)

(** [genwx_by all] on the reordered program. *)
Definition genwo_by (all : bool) (fuel : nat) (p : prog) : option gcodec := genwx_by all fuel (ord_prog p).

Definition genwo_sts_by (all : bool) (p : prog) : option (list (list ty)) := genwx_sts_by all (ord_prog p).

Theorem genwo_by_load_spec : forall all fuel p g s t,
  genwo_by all fuel p = Some g -> StronglySorted flt s -> (forall f, In f s -> In (fst f) (states_of p)) ->
  genc_load g s = Some t -> crepw fuel (ix_prog_by all (ord_prog p)) t s.
Proof.
  intros all fuel p g s t Hg Ss Hsr Hl. apply (genwx_by_load_spec all fuel (ord_prog p) g s t Hg Ss); [| exact Hl].
  rewrite states_ord. exact Hsr.
Qed.

(** A tick of [genwo]'s code on the inputs without index facts: the
    program's tick on the inputs. *)
Theorem genwo_by_tick_spec : forall all fuel p g t s inputs t' adds dels outs,
  genwo_by all fuel p = Some g -> crepw fuel (ix_prog_by all (ord_prog p)) t s ->
  genc_tick g t (ix_strip inputs) = Some (t', adds, dels, outs) ->
  exists s', tick fuel p s inputs = Some (s', outs) /\ crepw fuel (ix_prog_by all (ord_prog p)) t' s' /\
             adds = fresh s' s /\ dels = fresh s s'.
Proof.
  intros all fuel p g t s inputs t' adds dels outs Hg Hc Hr.
  destruct (genwx_by_tick_spec all fuel (ord_prog p) g t s inputs t' adds dels outs Hg Hc Hr) as [s' [Ht Rest]].
  exists s'. split; [| exact Rest].
  rewrite <- (tick_ord_prog fuel p s inputs (crepw_sorted _ _ _ _ Hc)). exact Ht.
Qed.

(** The default: indexes on relations the program never changes, as
    [genwx]. *)
Definition genwo (fuel : nat) (p : prog) : option gcodec := genwo_by false fuel p.
Definition genwo_sts (p : prog) : option (list (list ty)) := genwo_sts_by false p.

Theorem genwo_load_spec : forall fuel p g s t,
  genwo fuel p = Some g -> StronglySorted flt s -> (forall f, In f s -> In (fst f) (states_of p)) ->
  genc_load g s = Some t -> crepw fuel (ix_prog (ord_prog p)) t s.
Proof. intros fuel p. exact (genwo_by_load_spec false fuel p). Qed.

Theorem genwo_tick_spec : forall fuel p g t s inputs t' adds dels outs,
  genwo fuel p = Some g -> crepw fuel (ix_prog (ord_prog p)) t s ->
  genc_tick g t (ix_strip inputs) = Some (t', adds, dels, outs) ->
  exists s', tick fuel p s inputs = Some (s', outs) /\ crepw fuel (ix_prog (ord_prog p)) t' s' /\
             adds = fresh s' s /\ dels = fresh s s'.
Proof. intros fuel p. exact (genwo_by_tick_spec false fuel p). Qed.
