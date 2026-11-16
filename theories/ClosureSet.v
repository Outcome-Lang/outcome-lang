(** * ClosureSet: [PClosure]'s result as a set, and the fuel it needs

    [cl_go] (Gir.v) is defined by semi-naive rounds on sorted lists. An
    implementation that searches the graph in another order (a queue, a
    stack) can be proved against a description that does not mention
    rounds. For rows of two integers and a strictly sorted table:

    - [creach E tab del k z]: node [z] is reached for key [k]: an edge
      [(y, z)] of [E] from a node [y] of [del]'s rows of [k], or from a
      reached node, and [(k, z)] is not in [tab].
    - [cl_go_set]: where [cl_go] has a value, its rows are [tab]'s and the
      reached ones.
    - [cl_go_unique]: so it is the one strictly sorted list of those rows.
    - [cl_go_fuel]: it has a value when the fuel is two more than the
      length of any list that holds every reached row (each round that
      adds rows adds one of them, for the first time).

    - [cdepth E tab del k d z]: [z] is reached by [d] edges; [cl_go_depth]:
      [cl_go] has a value when the fuel is two more than a bound on those
      depths (a node reached by [d] edges is in the table after [d]
      rounds), whatever the order the search met the nodes in.

    Together ([cl_go_is], [cl_go_is_depth]): a strictly sorted list [out]
    of pairs whose members are [tab]'s rows and the reached rows is
    [cl_go]'s value at any fuel of at least [length out + 2], or of at
    least [D + 2] when every reached node is reached by at most [D] edges.
    That is the obligation of a search that marks the table's nodes, then
    follows edges from [del]'s nodes and from every node it newly marks,
    in any order, and lists the marked nodes in order. *)

From Stdlib Require Import ZArith List Bool Lia Sorting.Sorted.
From OC Require Import Types Order Expr Rules Gir GirFacts GirProof ClosureCore.
Import ListNotations.

Definition prow (k z : Z) : gv := GT [GI k; GI z].

Inductive creach (E tab del : list gv) (k : Z) : Z -> Prop :=
| cr_del : forall y z, In (prow k y) del -> In (prow y z) E -> ~ In (prow k z) tab -> creach E tab del k z
| cr_next : forall y z, creach E tab del k y -> In (prow y z) E -> ~ In (prow k z) tab -> creach E tab del k z.

Lemma creach_not_tab : forall E tab del k z, creach E tab del k z -> ~ In (prow k z) tab.
Proof. intros E tab del k z H. destruct H; assumption. Qed.

(** Reached by [d] edges. *)
Inductive cdepth (E tab del : list gv) (k : Z) : nat -> Z -> Prop :=
| cd_del : forall y z, In (prow k y) del -> In (prow y z) E -> ~ In (prow k z) tab -> cdepth E tab del k 1 z
| cd_next : forall d y z, cdepth E tab del k d y -> In (prow y z) E -> ~ In (prow k z) tab ->
    cdepth E tab del k (S d) z.

Lemma cdepth_reach : forall E tab del k d z, cdepth E tab del k d z -> creach E tab del k z.
Proof.
  intros E tab del k d z H. induction H as [y z Hd He Nt | d y z _ IH He Nt].
  - exact (cr_del E tab del k y z Hd He Nt).
  - exact (cr_next E tab del k y z IH He Nt).
Qed.

Lemma cdepth_pos : forall E tab del k d z, cdepth E tab del k d z -> 1 <= d.
Proof. intros E tab del k d z H. destruct H; lia. Qed.

(** Membership of a pair, as a test. *)
Definition is_prow (k z : Z) (r : gv) : bool :=
  match r with GT [GI a; GI b] => Z.eqb a k && Z.eqb b z | _ => false end.

Definition prow_in (k z : Z) (l : list gv) : bool := existsb (is_prow k z) l.

Lemma is_prow_eq : forall k z r, is_prow k z r = true -> r = prow k z.
Proof.
  intros k z r H. unfold is_prow in H.
  destruct r as [| | | | l | | | | | |]; try discriminate.
  destruct l as [|a l]; try discriminate. destruct a; try discriminate.
  destruct l as [|b l]; try discriminate. destruct b; try discriminate.
  destruct l; try discriminate.
  apply andb_true_iff in H as [A B]. apply Z.eqb_eq in A, B. subst. reflexivity.
Qed.

Lemma prow_in_iff : forall k z l, prow_in k z l = true <-> In (prow k z) l.
Proof.
  intros k z l. unfold prow_in. rewrite existsb_exists. split.
  - intros [r [Hr H]]. apply is_prow_eq in H. subst r. exact Hr.
  - intros H. exists (prow k z). split; [exact H |]. cbn. rewrite !Z.eqb_refl. reflexivity.
Qed.

(** ** One round *)

Section Round.
  Variables (E tab del : list gv).
  Hypotheses (FE : Forall ipair E) (FT : Forall ipair tab) (FD : Forall ipair del) (ST : StronglySorted nlt tab).

  Let news := gminus row_cmp (sort_dedup row_cmp (cl_join E del)) tab.
  Let tab' := gmerge row_cmp tab news.

  Lemma news_key : forall k z, In (prow k z) news <->
    (exists y, In (prow k y) del /\ In (prow y z) E) /\ ~ In (prow k z) tab.
  Proof. intros k z. exact (cl_round_key E tab del k z FE FT FD ST). Qed.

  Lemma tab'_in : forall x, In x tab' <-> In x tab \/ In x news.
  Proof. destruct (cl_round_set E tab del FE FT FD ST) as [_ [_ [_ [_ [_ IM]]]]]. exact IM. Qed.

  Lemma news_reach : forall k z, In (prow k z) news -> creach E tab del k z.
  Proof. intros k z H. apply news_key in H as [[y [Hd He]] Nt]. exact (cr_del E tab del k y z Hd He Nt). Qed.

  (** The next round's reached nodes were reached. *)
  Lemma next_sub : forall k z, creach E tab' news k z -> creach E tab del k z.
  Proof.
    intros k z H. induction H as [y z Hd He Nt | y z _ IH He Nt].
    - apply (cr_next E tab del k y z); [apply news_reach, Hd | exact He |].
      intros A. apply Nt, tab'_in. left. exact A.
    - apply (cr_next E tab del k y z); [exact IH | exact He |].
      intros A. apply Nt, tab'_in. left. exact A.
  Qed.

  (** A reached node is in the next table, or reached from it. *)
  Lemma reach_split : forall k z, creach E tab del k z -> In (prow k z) tab' \/ creach E tab' news k z.
  Proof.
    intros k z H. induction H as [y z Hd He Nt | y z Hy IH He Nt].
    - left. apply tab'_in. right. apply news_key. split; [exists y; auto | exact Nt].
    - destruct (prow_in k z tab') eqn:M; [left; apply prow_in_iff, M |].
      assert (N' : ~ In (prow k z) tab') by (intros A; apply prow_in_iff in A; congruence).
      right. destruct IH as [A | A].
      + apply tab'_in in A as [A | A]; [exfalso; exact (creach_not_tab _ _ _ _ _ Hy A) |].
        exact (cr_del E tab' news k y z A He N').
      + exact (cr_next E tab' news k y z A He N').
  Qed.

  (** A round that adds nothing: nothing is reached. *)
  Lemma reach_none : news = [] -> forall k z, ~ creach E tab del k z.
  Proof.
    intros Hn k z H. induction H as [y z Hd He Nt | y z _ IH He Nt]; [| exact IH].
    assert (A : In (prow k z) news) by (apply news_key; split; [exists y; auto | exact Nt]).
    rewrite Hn in A. destruct A.
  Qed.

  (** A node reached by [d] edges that the next table lacks is reached
      from the next round's rows by fewer. *)
  Lemma depth_next : forall k d z, cdepth E tab del k d z -> ~ In (prow k z) tab' ->
    exists d', S d' <= d /\ cdepth E tab' news k d' z.
  Proof.
    intros k d z H. induction H as [y z Hd He Nt | d y z Hy IH He Nt]; intros N'.
    - exfalso. apply N', tab'_in. right. apply news_key. split; [exists y; auto | exact Nt].
    - destruct (prow_in k y tab') eqn:M.
      + apply prow_in_iff in M. apply tab'_in in M as [A | A].
        * exfalso. exact (creach_not_tab _ _ _ _ _ (cdepth_reach _ _ _ _ _ _ Hy) A).
        * exists 1. split; [pose proof (cdepth_pos _ _ _ _ _ _ Hy); lia |].
          exact (cd_del E tab' news k y z A He N').
      + assert (Ny : ~ In (prow k y) tab') by (intros A; apply prow_in_iff in A; congruence).
        destruct (IH Ny) as [d' [Ld Hd']]. exists (S d'). split; [lia |].
        exact (cd_next E tab' news k d' y z Hd' He N').
  Qed.
End Round.

(** ** The result's rows *)

Theorem cl_go_set : forall E n tab del res, Forall ipair E -> Forall ipair tab -> Forall ipair del ->
  StronglySorted nlt tab -> cl_go E n tab del = Some res ->
  forall x, In x res <-> In x tab \/ exists k z, x = prow k z /\ creach E tab del k z.
Proof.
  intros E n. induction n as [|n IH]; intros tab del res FE FT FD ST H x; [discriminate |].
  cbn [cl_go] in H. destruct (in_range (Z.of_nat (length del)) && forallb cl_pair del); [| discriminate].
  destruct (cl_round_set E tab del FE FT FD ST) as [FN [SN [_ [FM [SM _]]]]].
  pose proof (news_key E tab del FE FT FD ST) as NK.
  pose proof (tab'_in E tab del FE FT FD ST) as TI.
  pose proof (news_reach E tab del FE FT FD ST) as NR.
  pose proof (next_sub E tab del FE FT FD ST) as NS.
  pose proof (reach_split E tab del FE FT FD ST) as RS.
  pose proof (reach_none E tab del FE FT FD ST) as RN.
  cbv zeta in FN, SN, FM, SM.
  remember (gminus row_cmp (sort_dedup row_cmp (cl_join E del)) tab) as news eqn:Hn.
  destruct news as [|x0 r].
  - destruct n as [|n]; [discriminate |]. injection H as <-. split; [auto |].
    intros [A | [k [z [_ A]]]]; [exact A | exfalso; exact (RN eq_refl k z A)].
  - rewrite (IH _ _ res FE FM FN SM H x). split.
    + intros [A | [k [z [-> A]]]].
      * apply TI in A as [A | A]; [left; exact A |]. right.
        rewrite Forall_forall in FN. destruct (FN x A) as [k [z ->]]. exists k, z. split; [reflexivity | apply NR, A].
      * right. exists k, z. split; [reflexivity | apply NS, A].
    + intros [A | [k [z [-> A]]]].
      * left. apply TI. left. exact A.
      * destruct (RS k z A) as [B | B]; [left; exact B | right; exists k, z; auto].
Qed.

(** ** Strictly sorted lists with the same rows are equal *)

Lemma nlt_irrefl : forall x, good_row x -> ~ nlt x x.
Proof. intros x G H. unfold nlt in H. rewrite (row_cmp_hrefl x G) in H. discriminate. Qed.

Lemma nlt_asym : forall x y, good_row x -> good_row y -> nlt x y -> ~ nlt y x.
Proof.
  intros x y Gx Gy H1 H2. unfold nlt in *. rewrite (row_cmp_hanti x y Gx Gy), H1 in H2. discriminate.
Qed.

Lemma nlt_unique : forall a b, Forall good_row a -> Forall good_row b ->
  StronglySorted nlt a -> StronglySorted nlt b -> (forall x, In x a <-> In x b) -> a = b.
Proof.
  induction a as [|x a IH]; intros b Ga Gb Sa Sb H.
  - destruct b as [|y b]; [reflexivity |]. exfalso. apply (H y). left. reflexivity.
  - destruct b as [|y b]; [exfalso; apply (H x); left; reflexivity |].
    inversion Ga as [|? ? Gx Ga']; subst. inversion Gb as [|? ? Gy Gb']; subst.
    inversion Sa as [|? ? Sa' Fa]; subst. inversion Sb as [|? ? Sb' Fb]; subst.
    rewrite Forall_forall in Fa, Fb.
    assert (Exy : x = y).
    { destruct (proj1 (H x) (or_introl eq_refl)) as [A | A]; [symmetry; exact A |].
      destruct (proj2 (H y) (or_introl eq_refl)) as [B | B]; [exact B |].
      exfalso. exact (nlt_asym x y Gx Gy (Fa y B) (Fb x A)). }
    subst y. f_equal. apply IH; try assumption. intros z. split; intros Hz.
    + destruct (proj1 (H z) (or_intror Hz)) as [A | A]; [| exact A].
      subst z. exfalso. exact (nlt_irrefl x Gx (Fa x Hz)).
    + destruct (proj2 (H z) (or_intror Hz)) as [A | A]; [| exact A].
      subst z. exfalso. exact (nlt_irrefl x Gx (Fb x Hz)).
Qed.

Theorem cl_go_unique : forall E n tab del res out, Forall ipair E -> Forall ipair tab -> Forall ipair del ->
  StronglySorted nlt tab -> cl_go E n tab del = Some res ->
  Forall ipair out -> StronglySorted nlt out ->
  (forall x, In x out <-> In x tab \/ exists k z, x = prow k z /\ creach E tab del k z) ->
  res = out.
Proof.
  intros E n tab del res out FE FT FD ST H Fo So Io.
  destruct (cl_go_sorted E n tab del res FE FT FD ST H) as [Fr [Sr _]].
  apply nlt_unique; [apply ipairs_good, Fr | apply ipairs_good, Fo | exact Sr | exact So |].
  intros x. rewrite (cl_go_set E n tab del res FE FT FD ST H x), Io. tauto.
Qed.

(** ** Fuel *)

Lemma in_range_le : forall a b, (0 <= a <= b)%Z -> in_range b = true -> in_range a = true.
Proof.
  intros a b Hab H. unfold in_range in *. apply andb_true_iff in H as [_ H2]. apply Z.leb_le in H2.
  apply andb_true_iff. split; apply Z.leb_le; [unfold int_min | ]; lia.
Qed.

Lemma ss_nodup : forall l, Forall good_row l -> StronglySorted nlt l -> NoDup l.
Proof.
  induction l as [|x l IH]; intros G S; [constructor |].
  inversion G as [|? ? Gx G']; subst. inversion S as [|? ? S' F]; subst.
  constructor; [| exact (IH G' S')]. intros Hx. rewrite Forall_forall in F. exact (nlt_irrefl x Gx (F x Hx)).
Qed.

Lemma ipairs_cl_pair : forall l, Forall ipair l -> forallb cl_pair l = true.
Proof.
  intros l F. apply forallb_forall. intros x Hx. rewrite Forall_forall in F. destruct (F x Hx) as [k [z ->]]. reflexivity.
Qed.

Lemma filter_drop : forall {A} (f : A -> bool) l x, In x l -> f x = false -> length (filter f l) < length l.
Proof.
  intros A f. induction l as [|y l IH]; intros x Hx Hf; [destruct Hx |].
  cbn [filter length]. destruct Hx as [-> | Hx].
  - rewrite Hf. pose proof (filter_length_le f l). lia.
  - specialize (IH x Hx Hf). destruct (f y); cbn [length]; lia.
Qed.

(** Rows other than the pairs in [news]. *)
Definition not_news (news : list gv) (u : gv) : bool :=
  match u with GT [GI a; GI b] => negb (prow_in a b news) | _ => true end.

Theorem cl_go_fuel : forall E n tab del L, Forall ipair E -> Forall ipair tab -> Forall ipair del ->
  StronglySorted nlt tab -> in_range (Z.of_nat (length del)) = true -> in_range (Z.of_nat (length L)) = true ->
  (forall k z, creach E tab del k z -> In (prow k z) L) -> length L + 2 <= n ->
  exists res, cl_go E n tab del = Some res.
Proof.
  intros E n. induction n as [|n IH]; intros tab del L FE FT FD ST Rd RL HL Hn; [lia |].
  cbn [cl_go]. rewrite Rd, (ipairs_cl_pair del FD). cbn [andb].
  destruct (cl_round_set E tab del FE FT FD ST) as [FN [SN [_ [FM [SM _]]]]].
  pose proof (tab'_in E tab del FE FT FD ST) as TI.
  pose proof (news_reach E tab del FE FT FD ST) as NR.
  pose proof (next_sub E tab del FE FT FD ST) as NS.
  cbv zeta in FN, SN, FM, SM.
  remember (gminus row_cmp (sort_dedup row_cmp (cl_join E del)) tab) as news eqn:Hnews.
  destruct news as [|x0 r].
  - destruct n as [|n]; [lia |]. exists tab. reflexivity.
  - set (news := x0 :: r) in *.
    assert (Inc : incl news L).
    { intros u Hu. pose proof Hu as Hu'. rewrite Forall_forall in FN. destruct (FN u Hu) as [k [z ->]]. apply HL, NR, Hu'. }
    assert (Ln : length news <= length L).
    { apply NoDup_incl_length; [apply ss_nodup; [apply ipairs_good, FN | exact SN] | exact Inc]. }
    apply (IH _ _ (filter (not_news news) L) FE FM FN SM).
    + apply (in_range_le _ (Z.of_nat (length L))); [lia | exact RL].
    + apply (in_range_le _ (Z.of_nat (length L))); [| exact RL]. pose proof (filter_length_le (not_news news) L). lia.
    + intros k z H. apply filter_In. split; [apply HL, NS, H |].
      cbn [not_news]. apply negb_true_iff. destruct (prow_in k z news) eqn:M; [| reflexivity].
      exfalso. apply prow_in_iff in M. apply (creach_not_tab _ _ _ _ _ H), TI. right. exact M.
    + assert (D : length (filter (not_news news) L) < length L).
      { rewrite Forall_forall in FN. destruct (FN x0 (or_introl eq_refl)) as [k [z Ex]].
        apply (filter_drop _ L x0); [apply Inc; left; reflexivity |].
        rewrite Ex. cbn [not_news]. apply negb_false_iff, prow_in_iff. unfold prow. rewrite <- Ex. left. reflexivity. }
      lia.
Qed.

(** The fuel by depth: [L] holds the reached rows (it bounds the rounds'
    row counts), [D] bounds the edges each is reached by. *)
Theorem cl_go_depth : forall E n tab del L D, Forall ipair E -> Forall ipair tab -> Forall ipair del ->
  StronglySorted nlt tab -> in_range (Z.of_nat (length del)) = true -> in_range (Z.of_nat (length L)) = true ->
  (forall k z, creach E tab del k z -> In (prow k z) L) ->
  (forall k z, creach E tab del k z -> exists d, d <= D /\ cdepth E tab del k d z) -> D + 2 <= n ->
  exists res, cl_go E n tab del = Some res.
Proof.
  intros E n. induction n as [|n IH]; intros tab del L D FE FT FD ST Rd RL HL HD Hn; [lia |].
  cbn [cl_go]. rewrite Rd, (ipairs_cl_pair del FD). cbn [andb].
  destruct (cl_round_set E tab del FE FT FD ST) as [FN [SN [_ [FM [SM _]]]]].
  pose proof (news_reach E tab del FE FT FD ST) as NR.
  pose proof (next_sub E tab del FE FT FD ST) as NS.
  pose proof (depth_next E tab del FE FT FD ST) as DN.
  cbv zeta in FN, SN, FM, SM.
  remember (gminus row_cmp (sort_dedup row_cmp (cl_join E del)) tab) as news eqn:Hnews.
  destruct news as [|x0 r].
  - destruct n as [|n]; [lia |]. exists tab. reflexivity.
  - set (news := x0 :: r) in *.
    assert (Inc : incl news L).
    { intros u Hu. pose proof Hu as Hu'. rewrite Forall_forall in FN. destruct (FN u Hu) as [k [z ->]]. apply HL, NR, Hu'. }
    assert (Ln : length news <= length L).
    { apply NoDup_incl_length; [apply ss_nodup; [apply ipairs_good, FN | exact SN] | exact Inc]. }
    assert (D1 : 1 <= D).
    { pose proof FN as FN'. rewrite Forall_forall in FN'. destruct (FN' x0 (or_introl eq_refl)) as [k [z Ex]].
      assert (A : In (prow k z) news) by (unfold prow; rewrite <- Ex; left; reflexivity).
      destruct (HD k z (NR k z A)) as [d [Ld Hd]]. pose proof (cdepth_pos _ _ _ _ _ _ Hd). lia. }
    apply (IH _ _ L (D - 1) FE FM FN SM).
    + apply (in_range_le _ (Z.of_nat (length L))); [lia | exact RL].
    + exact RL.
    + intros k z H. apply HL, NS, H.
    + intros k z H. destruct (HD k z (NS k z H)) as [d [Ld Hd]].
      destruct (DN k d z Hd (creach_not_tab _ _ _ _ _ H)) as [d' [Ld' Hd']].
      exists d'. split; [lia | exact Hd'].
    + lia.
Qed.

(** ** What a search has to produce *)

Theorem cl_go_is : forall E n tab del out, Forall ipair E -> Forall ipair tab -> Forall ipair del ->
  StronglySorted nlt tab -> in_range (Z.of_nat (length del)) = true ->
  Forall ipair out -> StronglySorted nlt out -> in_range (Z.of_nat (length out)) = true ->
  (forall x, In x out <-> In x tab \/ exists k z, x = prow k z /\ creach E tab del k z) ->
  length out + 2 <= n ->
  cl_go E n tab del = Some out.
Proof.
  intros E n tab del out FE FT FD ST Rd Fo So Ro Io Hn.
  destruct (cl_go_fuel E n tab del out FE FT FD ST Rd Ro) as [res H]; [| exact Hn |].
  - intros k z A. apply Io. right. exists k, z. auto.
  - rewrite H. f_equal. exact (cl_go_unique E n tab del res out FE FT FD ST H Fo So Io).
Qed.

Theorem cl_go_is_depth : forall E n tab del out D, Forall ipair E -> Forall ipair tab -> Forall ipair del ->
  StronglySorted nlt tab -> in_range (Z.of_nat (length del)) = true ->
  Forall ipair out -> StronglySorted nlt out -> in_range (Z.of_nat (length out)) = true ->
  (forall x, In x out <-> In x tab \/ exists k z, x = prow k z /\ creach E tab del k z) ->
  (forall k z, creach E tab del k z -> exists d, d <= D /\ cdepth E tab del k d z) ->
  D + 2 <= n ->
  cl_go E n tab del = Some out.
Proof.
  intros E n tab del out D FE FT FD ST Rd Fo So Ro Io HD Hn.
  destruct (cl_go_depth E n tab del out D FE FT FD ST Rd Ro) as [res H]; [| exact HD | exact Hn |].
  - intros k z A. apply Io. right. exists k, z. auto.
  - rewrite H. f_equal. exact (cl_go_unique E n tab del res out FE FT FD ST H Fo So Io).
Qed.

Print Assumptions cl_go_set.
Print Assumptions cl_go_depth.
Print Assumptions cl_go_is_depth.
Print Assumptions cl_go_fuel.
Print Assumptions cl_go_is.
