(** * WasmTabFoldPV: what [PGroupFoldT] computes on a strictly sorted table

    The value level of the proved dense instance ([WasmTabFoldP]): for a
    table of rows of three integers, strictly increasing lexicographically
    ([rlt]), key field [kc] and value fields [v1 < v2] the other two
    ([tfp_ok]: the three choices of [GirFuseTab.tchoose]), and the fusion
    pass's integer sum from [z], [Gir.prim_sem (PGroupFoldT ...)] is the
    list, over the distinct keys [K] in increasing order, of [(K, s)] with
    [s] the right fold of key [K]'s [v2] fields taken in table order (the
    last row first), [enc]'s range check after each step ([sfold]):
    [GInl] of the sum, or [GInr GU] where a step leaves the range
    ([tfp_sem]).

    Why: the pairs [((k), (a, b))] of the rows are distinct (each holds a
    whole row), so [sort_dedup pair_cmp] only sorts them; with the key
    fixed, table order is [(a, b)] order (by the three cases), so the
    sorted pairs are the rows of each key, in table order, the keys
    increasing ([sort_pairs], by [WasmSortV.sort_dedup_eq]); [ggroup] then
    makes one group per key ([ggroup_blocks]), [sort_dedup row_cmp] keeps
    the groups as they are ([grows_sorted]), and [grefold]'s [cfold] is
    [sfold] ([cfold_sum]). The keys are listed as the values [lo + j],
    [j < cap], that some row has ([keys]): the dense slots' order. *)

From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Sorted.
From OC Require Import Types Order Rules Expr Plan Gir WasmSortV.
Import ListNotations.

Local Open Scope Z_scope.

(** ** Rows *)

Definition r3 : Type := (Z * Z * Z)%type.
Definition f0 (r : r3) : Z := fst (fst r).
Definition f1 (r : r3) : Z := snd (fst r).
Definition f2 (r : r3) : Z := snd r.
Definition fld (r : r3) (j : nat) : Z := match j with O => f0 r | 1%nat => f1 r | _ => f2 r end.

Definition row3 (r : r3) : gv := GT [GI (f0 r); GI (f1 r); GI (f2 r)].

Definition rok (r : r3) : Prop := in_range (f0 r) = true /\ in_range (f1 r) = true /\ in_range (f2 r) = true.

(** Lexicographic order on rows. *)
Definition rlt (r s : r3) : Prop :=
  f0 r < f0 s \/ (f0 r = f0 s /\ (f1 r < f1 s \/ (f1 r = f1 s /\ f2 r < f2 s))).

Lemma rlt_trans : forall a b c, rlt a b -> rlt b c -> rlt a c.
Proof. unfold rlt. intros a b c H1 H2. lia. Qed.

(** The key field and the two value fields, as [GirFuseTab.tchoose] allows them. *)
Definition tfp_ok (kc v1 v2 : nat) : bool :=
  match kc, v1, v2 with 0, 1, 2 | 1, 0, 2 | 2, 0, 1 => true | _, _, _ => false end%nat.

(** Comparison of integer triples, lexicographic. *)
Definition c3 (a b : r3) : comparison :=
  match Z.compare (f0 a) (f0 b) with
  | Eq => match Z.compare (f1 a) (f1 b) with Eq => Z.compare (f2 a) (f2 b) | c => c end
  | c => c
  end.

Lemma c3_eq : forall a b, c3 a b = Eq -> a = b.
Proof.
  intros [[a0 a1] a2] [[b0 b1] b2]. unfold c3, f0, f1, f2. cbn [fst snd].
  destruct (Z.compare_spec a0 b0); try discriminate. destruct (Z.compare_spec a1 b1); try discriminate.
  destruct (Z.compare_spec a2 b2); try discriminate. intros _. subst. reflexivity.
Qed.

Lemma c3_refl : forall a, c3 a a = Eq.
Proof. intros a. unfold c3. rewrite !Z.compare_refl. reflexivity. Qed.

Lemma c3_anti : forall a b, c3 b a = CompOpp (c3 a b).
Proof.
  intros a b. unfold c3. rewrite (Z.compare_antisym (f0 a) (f0 b)), (Z.compare_antisym (f1 a) (f1 b)),
    (Z.compare_antisym (f2 a) (f2 b)).
  destruct (Z.compare (f0 a) (f0 b)), (Z.compare (f1 a) (f1 b)), (Z.compare (f2 a) (f2 b)); reflexivity.
Qed.

Lemma c3_lt : forall a b, c3 a b = Lt <-> rlt a b.
Proof.
  intros a b. unfold c3, rlt.
  destruct (Z.compare_spec (f0 a) (f0 b)); destruct (Z.compare_spec (f1 a) (f1 b));
    destruct (Z.compare_spec (f2 a) (f2 b)); split; intros HH; try discriminate; try reflexivity; lia.
Qed.

Lemma c3_trans : forall a b c, c3 a b = Lt -> c3 b c = Lt -> c3 a c = Lt.
Proof. intros a b c H1 H2. apply c3_lt. apply c3_lt in H1, H2. exact (rlt_trans _ _ _ H1 H2). Qed.

(** The pair of a triple: key, then the two values. *)
Definition pg (t : r3) : gv := GT [GT [GI (f0 t)]; GT [GI (f1 t); GI (f2 t)]].

Lemma pair_cmp_pg : forall a b, pair_cmp (pg a) (pg b) = c3 a b.
Proof.
  intros a b. unfold pg, pair_cmp, row_cmp, gcmp, c3, decs. cbn [map all_some dec vals_cmp value_cmp].
  destruct (Z.compare (f0 a) (f0 b)); reflexivity.
Qed.

Definition is_pg (x : gv) : Prop := exists t, x = pg t.

Lemma pg_heq : forall a b, is_pg a -> is_pg b -> pair_cmp a b = Eq -> a = b.
Proof. intros a b [t ->] [u ->] H. rewrite pair_cmp_pg in H. apply c3_eq in H. subst. reflexivity. Qed.

Lemma pg_refl : forall a, is_pg a -> pair_cmp a a = Eq.
Proof. intros a [t ->]. rewrite pair_cmp_pg. apply c3_refl. Qed.

Lemma pg_anti : forall a b, is_pg a -> is_pg b -> pair_cmp b a = CompOpp (pair_cmp a b).
Proof. intros a b [t ->] [u ->]. rewrite !pair_cmp_pg. apply c3_anti. Qed.

Lemma pg_trans : forall a b c, is_pg a -> is_pg b -> is_pg c -> pair_cmp a b = Lt -> pair_cmp b c = Lt -> pair_cmp a c = Lt.
Proof. intros a b c [t ->] [u ->] [w ->]. rewrite !pair_cmp_pg. apply c3_trans. Qed.

(** ** Lists *)

Lemma SS_map : forall {A} (Rb : gv -> gv -> Prop) (f : A -> gv) l,
  StronglySorted (fun x y => Rb (f x) (f y)) l -> StronglySorted Rb (map f l).
Proof.
  intros A Rb f l H. induction H as [|x l S IH F]; cbn [map]; constructor; [exact IH |].
  apply Forall_forall. intros y Hy. apply in_map_iff in Hy as [w [<- Hw]].
  exact (proj1 (Forall_forall _ _) F w Hw).
Qed.

Lemma SS_app : forall {A} (Rb : A -> A -> Prop) l1 l2, StronglySorted Rb l1 -> StronglySorted Rb l2 ->
  (forall x y, In x l1 -> In y l2 -> Rb x y) -> StronglySorted Rb (l1 ++ l2).
Proof.
  intros A Rb l1 l2 H1. induction H1 as [|x l S IH F]; intros H2 X; [exact H2 |].
  cbn [List.app]. constructor.
  - apply IH; [exact H2 |]. intros a b Ha Hb. apply X; [right; exact Ha | exact Hb].
  - apply Forall_app. split; [exact F |]. apply Forall_forall. intros y Hy. apply X; [left; reflexivity | exact Hy].
Qed.

Lemma SS_filter : forall {A} (Rb : A -> A -> Prop) (f : A -> bool) l, StronglySorted Rb l -> StronglySorted Rb (filter f l).
Proof.
  intros A Rb f l H. induction H as [|x l S IH F]; cbn [filter]; [constructor |].
  destruct (f x); [| exact IH]. constructor; [exact IH |].
  apply Forall_forall. intros y Hy. apply filter_In in Hy as [Hy _]. exact (proj1 (Forall_forall _ _) F y Hy).
Qed.

Lemma SS_impl : forall {A} (R1 R2 : A -> A -> Prop) l, StronglySorted R1 l ->
  (forall x y, In x l -> In y l -> R1 x y -> R2 x y) -> StronglySorted R2 l.
Proof.
  intros A R1 R2 l H. induction H as [|x l S IH F]; intros X; constructor.
  - apply IH. intros a b Ha Hb. apply X; right; assumption.
  - apply Forall_forall. intros y Hy. apply X; [left; reflexivity | right; exact Hy |].
    exact (proj1 (Forall_forall _ _) F y Hy).
Qed.

(** The values [lo + j] for [s <= j < s + cap], increasing. *)
Definition zrange (lo : Z) (s cap : nat) : list Z := map (fun j => lo + Z.of_nat j) (seq s cap).

Lemma zrange_in : forall lo s cap K, In K (zrange lo s cap) <-> lo + Z.of_nat s <= K < lo + Z.of_nat (s + cap).
Proof.
  intros lo s cap K. unfold zrange. rewrite in_map_iff. split.
  - intros [j [<- Hj]]. apply in_seq in Hj. lia.
  - intros H. exists (Z.to_nat (K - lo)). split; [lia |]. apply in_seq. lia.
Qed.

Lemma zrange_sorted : forall lo cap s, StronglySorted Z.lt (zrange lo s cap).
Proof.
  intros lo. induction cap as [|cap IH]; intros s; [constructor |].
  unfold zrange. cbn [seq map]. constructor; [exact (IH (S s)) |].
  apply Forall_forall. intros y Hy. apply (zrange_in lo (S s) cap y) in Hy. lia.
Qed.

Lemma ggroup_app : forall A B, ggroup (A ++ B) = fold_right ggstep (ggroup B) A.
Proof. intros A B. unfold ggroup. apply fold_right_app. Qed.

Lemma map_flat_map' : forall {A B C} (f : B -> C) (g : A -> list B) l,
  map f (flat_map g l) = flat_map (fun x => map f (g x)) l.
Proof. intros A B C f g l. induction l as [|x l IH]; [reflexivity |]. cbn [flat_map]. rewrite map_app, IH. reflexivity. Qed.

Lemma grow_eqb_int : forall a b, grow_eqb (GT [GI a]) (GT [GI b]) = Z.eqb a b.
Proof.
  intros a b. unfold grow_eqb, decs. cbn [map all_some dec]. unfold vals_eqb.
  destruct (list_eq_dec value_eq_dec [VInt a] [VInt b]) as [E|E]; destruct (Z.eqb_spec a b) as [H|H]; try reflexivity.
  - injection E as E. contradiction.
  - subst. contradiction.
Qed.

(** One group: the pairs of one key, in front of groups of other keys. *)
Lemma ggstep_block : forall K ws acc, ws <> [] ->
  (forall K' vs' rest, acc = GT [GT [GI K']; GL vs'] :: rest -> K' <> K) ->
  (acc = [] \/ exists K' vs' rest, acc = GT [GT [GI K']; GL vs'] :: rest) ->
  fold_right ggstep acc (map (fun w => GT [GT [GI K]; w]) ws) = GT [GT [GI K]; GL ws] :: acc.
Proof.
  intros K ws acc Hne Hk Ha. induction ws as [|w ws IH]; [contradiction |].
  cbn [map fold_right]. destruct ws as [|w' ws'].
  - cbn [map fold_right ggstep]. destruct Ha as [-> | [K' [vs' [rest ->]]]]; [reflexivity |].
    rewrite grow_eqb_int. rewrite (proj2 (Z.eqb_neq K' K) (Hk K' vs' rest eq_refl)). reflexivity.
  - change (fold_right ggstep acc (map (fun w0 => GT [GT [GI K]; w0]) (w' :: ws'))) with
      (fold_right ggstep acc (map (fun w0 => GT [GT [GI K]; w0]) (w' :: ws'))).
    rewrite IH by discriminate. cbn [ggstep]. rewrite grow_eqb_int, Z.eqb_refl. reflexivity.
Qed.

(** ** The fold *)

Section Val.
  Variables (kc v1 v2 : nat) (z : Z).

  Definition key (r : r3) : Z := fld r kc.
  Definition va (r : r3) : Z := fld r v1.
  Definition vb (r : r3) : Z := fld r v2.
  Definition proj (r : r3) : r3 := (key r, va r, vb r).
  Definition pv (r : r3) : gv := GT [GI (va r); GI (vb r)].
  Definition pairf (r : r3) : gv := GT [GT [GI (key r)]; pv r].

  Lemma pairf_pg : forall r, pairf r = pg (proj r).
  Proof. reflexivity. Qed.

  (** The right fold of the sum from [z], each step range-checked. *)
  Fixpoint sfold (bs : list Z) : option Z :=
    match bs with
    | [] => if in_range z then Some z else None
    | b :: r => match sfold r with Some a => if in_range (a + b) then Some (a + b) else None | None => None end
    end.

  Definition krows (R : list r3) (K : Z) : list r3 := filter (fun r => Z.eqb (key r) K) R.
  Definition kvals (R : list r3) (K : Z) : list Z := map vb (krows R K).

  Definition sres (R : list r3) (K : Z) : gv :=
    GT [GI K; match sfold (kvals R K) with Some s => GInl (GI s) | None => GInr GU end].

  Definition hask (R : list r3) (K : Z) : bool := existsb (fun r => Z.eqb (key r) K) R.

  (** The keys some row has, among [lo + j] for [j < cap]. *)
  Definition keys (lo : Z) (cap : nat) (R : list r3) : list Z := filter (hask R) (zrange lo 0 cap).

  Lemma hask_in : forall R K, hask R K = true <-> exists r, In r R /\ key r = K.
  Proof.
    intros R K. unfold hask. rewrite existsb_exists. split; intros [r [Hr E]]; exists r; split; try exact Hr.
    - apply Z.eqb_eq. exact E.
    - apply Z.eqb_eq. exact E.
  Qed.

  Lemma keys_in : forall lo cap R K, In K (keys lo cap R) <->
    (lo <= K < lo + Z.of_nat cap /\ exists r, In r R /\ key r = K).
  Proof.
    intros lo cap R K. unfold keys. rewrite filter_In, zrange_in, hask_in.
    split; intros [H1 H2]; split; try exact H2; cbn [Nat.add] in *; lia.
  Qed.

  Lemma keys_sorted : forall lo cap R, StronglySorted Z.lt (keys lo cap R).
  Proof. intros lo cap R. apply SS_filter. apply zrange_sorted. Qed.

  Lemma krows_key : forall R K r, In r (krows R K) -> key r = K /\ In r R.
  Proof. intros R K r H. unfold krows in H. apply filter_In in H as [H E]. apply Z.eqb_eq in E. auto. Qed.

  Hypothesis Hch : tfp_ok kc v1 v2 = true.

  (** With the key fixed, table order is the order of the values. *)
  Lemma same_key_lt : forall r s, key r = key s -> rlt r s -> c3 (proj r) (proj s) = Lt.
  Proof.
    intros r s Ek L. apply c3_lt. unfold proj, rlt, key, va, vb in *. unfold tfp_ok in Hch.
    destruct kc as [|[|[|k]]]; destruct v1 as [|[|[|k1]]]; destruct v2 as [|[|[|k2]]]; try discriminate;
      cbn [fld] in *; unfold f0, f1, f2 in *; cbn [fst snd] in *; lia.
  Qed.

  (** Each key's rows, the keys in the order of [Ks]. *)
  Definition blocks (Ks : list Z) (R : list r3) : list r3 := flat_map (krows R) Ks.

  Lemma blocks_sorted : forall R Ks, StronglySorted rlt R -> StronglySorted Z.lt Ks ->
    StronglySorted (fun a b => c3 (proj a) (proj b) = Lt) (blocks Ks R).
  Proof.
    intros R Ks SR SK. induction SK as [|K Ks SK IH FK]; [constructor |].
    unfold blocks. cbn [flat_map]. fold (blocks Ks R). apply SS_app; [| exact IH |].
    - apply (SS_impl rlt); [apply SS_filter; exact SR |].
      intros x y Hx Hy L. apply krows_key in Hx as [Ex _]. apply krows_key in Hy as [Ey _].
      apply same_key_lt; [congruence | exact L].
    - intros x y Hx Hy. apply krows_key in Hx as [Ex _].
      unfold blocks in Hy. apply in_flat_map in Hy as [K' [HK' Hy]]. apply krows_key in Hy as [Ey _].
      pose proof (proj1 (Forall_forall _ _) FK K' HK') as L.
      assert (C : Z.compare K K' = Lt) by (apply Z.compare_lt_iff; exact L).
      unfold c3, proj, f0. cbn [fst]. rewrite Ex, Ey, C. reflexivity.
  Qed.

  Lemma blocks_in : forall lo cap R r, (forall r, In r R -> lo <= key r < lo + Z.of_nat cap) ->
    In r (blocks (keys lo cap R) R) <-> In r R.
  Proof.
    intros lo cap R r HR. unfold blocks. rewrite in_flat_map. split.
    - intros [K [_ H]]. exact (proj2 (krows_key R K r H)).
    - intros H. exists (key r). split.
      + apply keys_in. split; [exact (HR r H) | exists r; split; [exact H | reflexivity]].
      + unfold krows. apply filter_In. split; [exact H | apply Z.eqb_refl].
  Qed.

  Lemma sort_pairs : forall lo cap R, StronglySorted rlt R -> (forall r, In r R -> lo <= key r < lo + Z.of_nat cap) ->
    sort_dedup pair_cmp (map pairf R) = map pairf (blocks (keys lo cap R) R).
  Proof.
    intros lo cap R SR HR. symmetry.
    apply (sort_dedup_eq pair_cmp is_pg pg_heq pg_refl pg_anti pg_trans).
    - apply Forall_forall. intros x Hx. apply in_map_iff in Hx as [r [<- _]]. exists (proj r). reflexivity.
    - apply Forall_forall. intros x Hx. apply in_map_iff in Hx as [r [<- _]]. exists (proj r). reflexivity.
    - apply SS_map. apply (SS_impl _ _ _ (blocks_sorted R (keys lo cap R) SR (keys_sorted lo cap R))).
      intros x y _ _ H. rewrite !pairf_pg, pair_cmp_pg. exact H.
    - intros x. rewrite !in_map_iff. split; intros [r [<- Hr]]; exists r; (split; [reflexivity |]).
      + exact (proj1 (blocks_in lo cap R r HR) Hr).
      + exact (proj2 (blocks_in lo cap R r HR) Hr).
  Qed.

  (** The groups. *)
  Definition grp (R : list r3) (K : Z) : gv := GT [GT [GI K]; GL (map pv (krows R K))].

  Lemma ggroup_blocks : forall R Ks, StronglySorted Z.lt Ks -> (forall K, In K Ks -> krows R K <> []) ->
    ggroup (flat_map (fun K => map pairf (krows R K)) Ks) = map (grp R) Ks.
  Proof.
    intros R Ks SK HK. induction SK as [|K Ks SK IH FK]; [reflexivity |].
    cbn [flat_map map]. rewrite ggroup_app.
    rewrite IH by (intros K' H; apply HK; right; exact H).
    assert (E : map pairf (krows R K) = map (fun w => GT [GT [GI K]; w]) (map pv (krows R K))).
    { rewrite map_map. apply map_ext_in. intros r Hr. apply krows_key in Hr as [Hr _].
      unfold pairf. rewrite Hr. reflexivity. }
    rewrite E. unfold grp at 1. apply ggstep_block.
    - intros Hn. apply map_eq_nil in Hn. exact (HK K (or_introl eq_refl) Hn).
    - intros K' vs' rest Ea. destruct Ks as [|K0 Ks0]; [discriminate |]. cbn [map] in Ea. unfold grp in Ea.
      injection Ea as E1 _ _. subst K'. inversion FK as [| ? ? L _]; subst. lia.
    - destruct Ks as [|K0 Ks0]; [left; reflexivity | right; do 3 eexists; reflexivity].
  Qed.

  Definition grow (R : list r3) (K : Z) : gv := GT [GI K; GL (map pv (krows R K))].

  Lemma decs_pv : forall rows, exists vs, decs (map pv rows) = Some vs.
  Proof.
    induction rows as [|r rows [vs IH]]; [exists []; reflexivity |].
    unfold decs in *. cbn [map all_some]. unfold pv at 1. cbn [dec]. rewrite IH. eexists. reflexivity.
  Qed.

  Lemma grow_cmp : forall R K K', K < K' -> row_cmp (grow R K) (grow R K') = Lt.
  Proof.
    intros R K K' L. unfold grow, row_cmp.
    destruct (decs_pv (krows R K)) as [u Hu]. destruct (decs_pv (krows R K')) as [w Hw].
    unfold decs at 1 2. cbn [map]. rewrite !dec_gl.
    rewrite Hu, Hw. cbn [all_some dec vals_cmp value_cmp]. rewrite (proj2 (Z.compare_lt_iff K K') L). reflexivity.
  Qed.

  Lemma grows_sorted : forall R Ks, StronglySorted Z.lt Ks -> gsorted row_cmp (map (grow R) Ks) = true.
  Proof.
    intros R Ks SK. induction SK as [|K Ks SK IH FK]; [reflexivity |].
    destruct Ks as [|K' Ks']; [reflexivity |]. cbn [map] in *.
    change (gsorted row_cmp (grow R K :: grow R K' :: map (grow R) Ks'))
      with (match row_cmp (grow R K) (grow R K') with Lt => gsorted row_cmp (grow R K' :: map (grow R) Ks') | _ => false end).
    inversion FK as [| ? ? L _]; subst. rewrite (grow_cmp R K K' L). exact IH.
  Qed.

  Lemma cfold_sum : forall rows,
    cfold (CBin OAdd (CVar 1) (CSnd (CVar 0))) (VInt z) (map pv rows) = option_map GI (sfold (map vb rows)).
  Proof.
    induction rows as [|r rows IH]; cbn [map cfold sfold].
    - cbn [enc]. destruct (in_range z); reflexivity.
    - rewrite IH. destruct (sfold (map vb rows)) as [a|]; [| reflexivity]. cbn [option_map].
      unfold pgf_step, pv, decs. cbn [map all_some dec teval nth_error eval_binop enc].
      destruct (in_range (a + vb r)); reflexivity.
  Qed.

  Lemma tpair_row : forall r, tpair 3 kc v1 v2 (row3 r) = Some (pairf r).
  Proof.
    intros r. unfold tfp_ok in Hch. unfold pairf, pv, key, va, vb, row3.
    destruct kc as [|[|[|k]]]; destruct v1 as [|[|[|k1]]]; destruct v2 as [|[|[|k2]]]; try discriminate; reflexivity.
  Qed.

  Lemma tpairs_rows : forall R, tpairs 3 kc v1 v2 (map row3 R) = Some (map pairf R).
  Proof.
    induction R as [|r R IH]; [reflexivity |]. unfold tpairs in *. cbn [map all_some]. rewrite tpair_row, IH. reflexivity.
  Qed.

  Theorem gfold_tab : forall lo cap R, Sorted rlt R -> (forall r, In r R -> lo <= key r < lo + Z.of_nat cap) ->
    gfold_sem (CBin OAdd (CVar 1) (CSnd (CVar 0))) (VInt z) (map pairf R) = Some (GL (map (sres R) (keys lo cap R))).
  Proof.
    intros lo cap R SR HR.
    assert (SS : StronglySorted rlt R) by (apply Sorted_StronglySorted; [exact rlt_trans | exact SR]).
    unfold gfold_sem. rewrite (sort_pairs lo cap R SS HR).
    replace (forallb kdec1 (map pairf (blocks (keys lo cap R) R))) with true.
    2: { symmetry. apply forallb_forall. intros x Hx. apply in_map_iff in Hx as [r [<- _]]. reflexivity. }
    f_equal. f_equal.
    unfold blocks. rewrite map_flat_map'.
    rewrite ggroup_blocks; [| apply keys_sorted |].
    2: { intros K HK. apply keys_in in HK as [_ [r [Hr Er]]]. intros E.
         assert (In r (krows R K)) by (unfold krows; apply filter_In; split; [exact Hr | apply Z.eqb_eq; exact Er]).
         rewrite E in H. exact H. }
    rewrite map_map.
    replace (map (fun x => growg (grp R x)) (keys lo cap R)) with (map (grow R) (keys lo cap R)) by reflexivity.
    unfold sort_dedup. rewrite (grows_sorted R _ (keys_sorted lo cap R)).
    rewrite map_map. apply map_ext. intros K. unfold grow, grefold, sres, kvals.
    rewrite cfold_sum. destruct (sfold (map vb (krows R K))); reflexivity.
  Qed.

  (** [prim_sem]: the table's rows, fewer than [2^62], strictly sorted, their keys in [[lo, lo + cap)]. *)
  Theorem tfp_sem : forall tg R lo cap, tab_rows tg = Some (map row3 R) -> in_range (Z.of_nat (length R)) = true ->
    Sorted rlt R -> (forall r, In r R -> lo <= key r < lo + Z.of_nat cap) ->
    prim_sem (PGroupFoldT (CBin OAdd (CVar 1) (CSnd (CVar 0))) (VInt z) 3 kc v1 v2) [tg] =
      Some (GL (map (sres R) (keys lo cap R))).
  Proof.
    intros tg R lo cap T Hr SR HR.
    change (prim_sem (PGroupFoldT (CBin OAdd (CVar 1) (CSnd (CVar 0))) (VInt z) 3 kc v1 v2) [tg]) with
      (match tab_rows tg with
       | Some t =>
           if in_range (Z.of_nat (length t)) then
             match tpairs 3 kc v1 v2 t with
             | Some l => gfold_sem (CBin OAdd (CVar 1) (CSnd (CVar 0))) (VInt z) l
             | None => None end
           else None
       | None => None
       end).
    rewrite T, length_map, Hr, tpairs_rows. exact (gfold_tab lo cap R SR HR).
  Qed.
End Val.

Print Assumptions tfp_sem.
