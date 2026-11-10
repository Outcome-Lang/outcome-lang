(** * ClosureCore: [PClosure]'s rounds as sets (the value level of the
    instance's proof)

    [cl_go] (Gir.v) is the semi-naive rounds on sorted lists. For rows of
    two integers (what [WasmClosure.f_closure] handles) and a strictly
    sorted table, one round is a step on sets: the new rows are the join's
    rows the table lacks, the next table is the union, both strictly
    sorted ([cl_round_set]); the join is the edges' successors of the
    delta's nodes, key by key ([cl_join_in]). The instance's breadth-first
    search (one level a round, a key at a time, the seen bytes the table)
    is to be proved against these. *)

From Stdlib Require Import ZArith List Bool Lia Sorting.Sorted.
From OC Require Import Types Order Expr Rules Gir GirFacts GirProof.
Import ListNotations.

(** A row of two integers. *)
Definition ipair (r : gv) : Prop := exists k n, r = GT [GI k; GI n].

Lemma ipair_good : forall r, ipair r -> good_row r.
Proof. intros r [k [n ->]]. exists [GI k; GI n], [VInt k; VInt n]. split; reflexivity. Qed.

Lemma ipairs_good : forall l, Forall ipair l -> Forall good_row l.
Proof. intros l F. rewrite Forall_forall in *. intros x Hx. apply ipair_good, F, Hx. Qed.

(** The join's rows: [(k, z)] for a delta row [(k, y)] and an edge [(y, z)]. *)
Lemma cl_adj_in : forall E y z, Forall ipair E ->
  In z (cl_adj E (GI y)) <-> In (GT [GI y; z]) E.
Proof.
  intros E y z F. unfold cl_adj. rewrite in_flat_map. split.
  - intros [e [He Hz]]. rewrite Forall_forall in F. destruct (F e He) as [a [b ->]].
    cbn [dec] in Hz. destruct (value_eqb (VInt a) (VInt y)) eqn:Eq; [| destruct Hz].
    apply value_eqb_eq in Eq. injection Eq as ->. destruct Hz as [<- | []]. exact He.
  - intros H. exists (GT [GI y; z]). split; [exact H |]. cbn [dec].
    unfold value_eqb. destruct (value_eq_dec (VInt y) (VInt y)) as [_ | N]; [left; reflexivity | congruence].
Qed.

Lemma cl_join_in : forall E del x, Forall ipair E -> Forall ipair del ->
  In x (cl_join E del) <-> exists k y z, In (GT [GI k; GI y]) del /\ In (GT [GI y; GI z]) E /\ x = GT [GI k; GI z].
Proof.
  intros E del x FE FD. unfold cl_join. rewrite in_flat_map. split.
  - intros [d [Hd Hx]]. rewrite Forall_forall in FD. destruct (FD d Hd) as [k [y ->]].
    apply in_map_iff in Hx as [z [<- Hz]]. apply (cl_adj_in E y z FE) in Hz.
    rewrite Forall_forall in FE. destruct (FE _ Hz) as [y' [z' Ez]]. injection Ez as <- ->.
    exists k, y, z'. auto.
  - intros [k [y [z [Hd [He ->]]]]]. exists (GT [GI k; GI y]). split; [exact Hd |].
    apply in_map_iff. exists (GI z). split; [reflexivity |]. apply cl_adj_in; assumption.
Qed.

Lemma cl_join_ipair : forall E del, Forall ipair E -> Forall ipair del -> Forall ipair (cl_join E del).
Proof.
  intros E del FE FD. apply Forall_forall. intros x Hx.
  apply (cl_join_in E del x FE FD) in Hx as [k [y [z [_ [_ ->]]]]]. exists k, z. reflexivity.
Qed.

Ltac rowh := first [exact row_cmp_heq | exact row_cmp_hrefl | exact row_cmp_hanti | exact row_cmp_htrans].

(** One round, on sets. *)
Lemma cl_round_set : forall E tab del, Forall ipair E -> Forall ipair tab -> Forall ipair del ->
  StronglySorted nlt tab ->
  let news := gminus row_cmp (sort_dedup row_cmp (cl_join E del)) tab in
  Forall ipair news /\ StronglySorted nlt news /\ (forall x, In x news <-> In x (cl_join E del) /\ ~ In x tab) /\
  Forall ipair (gmerge row_cmp tab news) /\ StronglySorted nlt (gmerge row_cmp tab news) /\
  (forall x, In x (gmerge row_cmp tab news) <-> In x tab \/ In x news).
Proof.
  intros E tab del FE FT FD ST news.
  pose proof (cl_join_ipair E del FE FD) as FJ.
  destruct (sort_rows_ok (cl_join E del) (ipairs_good _ FJ)) as [SS IS].
  assert (FS : Forall ipair (sort_dedup row_cmp (cl_join E del))).
  { rewrite Forall_forall in *. intros x Hx. apply FJ, IS, Hx. }
  assert (IN : forall x, In x news <-> In x (cl_join E del) /\ ~ In x tab).
  { intros x. unfold news.
    rewrite (gminus_in row_cmp good_row) by (first [rowh | apply ipairs_good; assumption | assumption]).
    rewrite IS. tauto. }
  assert (FN : Forall ipair news).
  { rewrite Forall_forall in *. intros x Hx. apply IN in Hx as [Hx _]. apply FJ, Hx. }
  assert (SN : StronglySorted nlt news) by (unfold news; apply gminus_sorted, SS).
  assert (IM : forall x, In x (gmerge row_cmp tab news) <-> In x tab \/ In x news).
  { intros x. apply (gmerge_in row_cmp good_row); first [rowh | apply ipairs_good; assumption]. }
  split; [exact FN |]. split; [exact SN |]. split; [exact IN |]. split.
  - rewrite Forall_forall in *. intros x Hx. apply IM in Hx as [Hx | Hx]; [apply FT | apply FN]; exact Hx.
  - split; [| exact IM].
    apply (gmerge_sorted row_cmp good_row); first [rowh | apply ipairs_good; assumption | assumption].
Qed.

Print Assumptions cl_round_set.

(** A round, key by key: the new rows of key [k] are the edges' targets of
    the delta's nodes of [k] that the table lacks (one level of the
    instance's breadth-first search). *)
Lemma cl_round_key : forall E tab del k z, Forall ipair E -> Forall ipair tab -> Forall ipair del ->
  StronglySorted nlt tab ->
  In (GT [GI k; GI z]) (gminus row_cmp (sort_dedup row_cmp (cl_join E del)) tab) <->
  (exists y, In (GT [GI k; GI y]) del /\ In (GT [GI y; GI z]) E) /\ ~ In (GT [GI k; GI z]) tab.
Proof.
  intros E tab del k z FE FT FD ST.
  destruct (cl_round_set E tab del FE FT FD ST) as [_ [_ [IN _]]].
  split.
  - intros H. apply IN in H as [Hj Nt]. apply (cl_join_in E del _ FE FD) in Hj as [k' [y [z' [Hd [He Eq]]]]].
    injection Eq as E1 E2. subst k' z'. split; [exists y; auto | exact Nt].
  - intros [[y [Hd He]] Nt]. apply IN. split; [| exact Nt].
    apply (cl_join_in E del _ FE FD). exists k, y, z. auto.
Qed.

(** [cl_go]'s result: strictly sorted rows of two integers, holding the
    table it started from. *)
Lemma cl_go_sorted : forall E n tab del res, Forall ipair E -> Forall ipair tab -> Forall ipair del ->
  StronglySorted nlt tab -> cl_go E n tab del = Some res ->
  Forall ipair res /\ StronglySorted nlt res /\ (forall x, In x tab -> In x res).
Proof.
  intros E n. induction n as [|n IH]; intros tab del res FE FT FD ST H; [discriminate |].
  cbn [cl_go] in H. destruct (in_range (Z.of_nat (length del)) && forallb cl_pair del); [| discriminate].
  destruct (cl_round_set E tab del FE FT FD ST) as [FN [SN [IN [FM [SM IM]]]]].
  destruct (gminus row_cmp (sort_dedup row_cmp (cl_join E del)) tab) as [|x r] eqn:G.
  - destruct n as [|n]; [discriminate |]. injection H as <-. auto.
  - destruct (IH _ _ res FE FM FN SM H) as [A [B C]]. split; [exact A |]. split; [exact B |].
    intros y Hy. apply C, IM. left; exact Hy.
Qed.

Print Assumptions cl_round_key.
Print Assumptions cl_go_sorted.

(** A memoized success is valid for a larger fuel budget. The cache never
    uses a success to answer a smaller budget, which could have failed. *)
Lemma cl_go_morefuel : forall E n m tab del res,
  n <= m -> cl_go E n tab del = Some res -> cl_go E m tab del = Some res.
Proof.
  intros E n. induction n as [|n IH]; intros m tab del res Le H; [discriminate |].
  destruct m as [|m]; [lia |]. cbn [cl_go] in H |- *.
  destruct (in_range (Z.of_nat (length del)) && forallb cl_pair del); [| discriminate].
  destruct (gminus row_cmp (sort_dedup row_cmp (cl_join E del)) tab) as [|x r].
  - destruct n as [|n]; [discriminate |]. destruct m as [|m]; [lia |]. exact H.
  - eapply IH; [lia | exact H].
Qed.

Print Assumptions cl_go_morefuel.
