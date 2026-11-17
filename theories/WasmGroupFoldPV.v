(** * WasmGroupFoldPV: what [PGroupFold] of the integer sum computes, as the
    proved instance's backward scan computes it

    The instance ([WasmGroupFoldP]) sorts the pairs [((k), (a, b))]
    ([sort_dedup pair_cmp]: the rows [T] of three integers, strictly
    increasing, [pg]), then scans them from the last row down keeping the
    current key, its fold so far and the cells of the greater keys
    ([gscan]); the result is the current key's cell in front ([gfinal]).
    [gscan_inv] says what the scan holds after a suffix of the rows, and
    [gfold_pairs] that [gfinal] is [Gir.prim_sem] of [PGroupFold]: by
    [WasmTabFoldPV.gfold_tab] (key field 0, values 1 and 2), whose keys
    over a range of key values are the keys [ks] the scan meets. *)

From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Sorted.
From OC Require Import Types Order Rules Expr Plan Gir WasmSortV GirFacts WasmTabFoldPV.
Import ListNotations.

Local Open Scope Z_scope.

(** ** The scan *)

Definition zinit (z : Z) : option Z := if in_range z then Some z else None.
Definition addb (o : option Z) (b : Z) : option Z :=
  match o with Some a => if in_range (a + b) then Some (a + b) else None | None => None end.

Lemma sfold_cons : forall z b bs, sfold z (b :: bs) = addb (sfold z bs) b.
Proof. reflexivity. Qed.

Lemma sfold_nil : forall z, sfold z [] = zinit z.
Proof. reflexivity. Qed.

(** A group's cell: the key, then the sum or the mark of a step out of range. *)
Definition gcell (K : Z) (o : option Z) : gv := GT [GI K; match o with Some s => GInl (GI s) | None => GInr GU end].

(** From the row [r] and the rows [Q] after it: the current key (the
    first row's), its fold, the cells of the greater keys. *)
Fixpoint gscan (z : Z) (r : r3) (Q : list r3) {struct Q} : Z * option Z * list gv :=
  match Q with
  | [] => (f0 r, addb (zinit z) (f2 r), [])
  | s :: Q' =>
      let '(K, o, out) := gscan z s Q' in
      if f0 r =? K then (K, addb o (f2 r), out) else (f0 r, addb (zinit z) (f2 r), gcell K o :: out)
  end.

Definition gfinal (z : Z) (r : r3) (Q : list r3) : list gv :=
  let '(K, o, out) := gscan z r Q in gcell K o :: out.

(** The keys the scan meets, increasing. *)
Fixpoint ks (T : list r3) : list Z :=
  match T with [] => [] | r :: Q => f0 r :: filter (fun K => f0 r <? K) (ks Q) end.

(** ** Lists of keys *)

Lemma filter_idem : forall (f : Z -> bool) l, filter f (filter f l) = filter f l.
Proof.
  intros f l. induction l as [|x l IH]; [reflexivity |]. cbn [filter].
  destruct (f x) eqn:E; [cbn [filter]; rewrite E, IH; reflexivity | exact IH].
Qed.

Lemma filter_all : forall (f : Z -> bool) l, (forall x, In x l -> f x = true) -> filter f l = l.
Proof.
  intros f l. induction l as [|x l IH]; intros H; [reflexivity |]. cbn [filter].
  rewrite (H x (or_introl eq_refl)), IH by (intros y Hy; apply H; right; exact Hy). reflexivity.
Qed.

Lemma ks_sorted : forall T, StronglySorted Z.lt (ks T).
Proof.
  induction T as [|r Q IH]; cbn [ks]; constructor.
  - apply SS_filter. exact IH.
  - apply Forall_forall. intros K HK. apply filter_In in HK as [_ HK]. apply Z.ltb_lt. exact HK.
Qed.

Lemma ks_in1 : forall T K, In K (ks T) -> exists x, In x T /\ f0 x = K.
Proof.
  induction T as [|r Q IH]; intros K H; cbn [ks In] in H; [contradiction |].
  destruct H as [<- | H]; [exists r; split; [left |]; reflexivity |].
  apply filter_In in H as [H _]. destruct (IH K H) as [x [Hx Ex]]. exists x. split; [right |]; assumption.
Qed.

Lemma rlt_f0 : forall a b, rlt a b -> f0 a <= f0 b.
Proof. unfold rlt. intros a b H. lia. Qed.

Lemma ks_in2 : forall T, StronglySorted rlt T -> forall x, In x T -> In (f0 x) (ks T).
Proof.
  induction T as [|r Q IH]; intros SS x Hx; [destruct Hx |].
  inversion SS as [| ? ? SS' F]; subst. cbn [ks].
  destruct Hx as [<- | Hx]; [left; reflexivity |].
  pose proof (rlt_f0 _ _ (proj1 (Forall_forall _ _) F x Hx)) as L.
  destruct (Z.eq_dec (f0 r) (f0 x)) as [E | Ne]; [left; exact E |].
  right. apply filter_In. split; [exact (IH SS' x Hx) | apply Z.ltb_lt; lia].
Qed.

(** Two strictly increasing lists of the same integers are equal. *)
Lemma zss_unique : forall a b, StronglySorted Z.lt a -> StronglySorted Z.lt b -> (forall z, In z a <-> In z b) -> a = b.
Proof.
  induction a as [|x a IH]; intros b Sa Sb I.
  - destruct b as [|y b]; [reflexivity |]. exfalso. apply (proj2 (I y)). left. reflexivity.
  - destruct b as [|y b]; [exfalso; apply (proj1 (I x)); left; reflexivity |].
    inversion Sa as [| ? ? Sa' Fa]; subst. inversion Sb as [| ? ? Sb' Fb]; subst.
    rewrite Forall_forall in Fa, Fb.
    assert (Exy : x = y).
    { destruct (proj1 (I x) (or_introl eq_refl)) as [-> | Hx]; [reflexivity |].
      destruct (proj2 (I y) (or_introl eq_refl)) as [<- | Hy]; [reflexivity |].
      specialize (Fa y Hy). specialize (Fb x Hx). lia. }
    subst y. f_equal. apply IH; try assumption.
    intros w. split; intros Hw.
    + destruct (proj1 (I w) (or_intror Hw)) as [<- | H]; [| exact H]. specialize (Fa x Hw). lia.
    + destruct (proj2 (I w) (or_intror Hw)) as [<- | H]; [| exact H]. specialize (Fb x Hw). lia.
Qed.

(** ** What the scan holds *)

Lemma krows_other : forall r Q K, f0 r <> K -> krows 0 (r :: Q) K = krows 0 Q K.
Proof. intros r Q K H. unfold krows. cbn [filter]. unfold key. cbn [fld]. rewrite (proj2 (Z.eqb_neq _ _) H). reflexivity. Qed.

Lemma sres_other : forall z r Q K, f0 r <> K -> sres 0 2 z (r :: Q) K = sres 0 2 z Q K.
Proof. intros z r Q K H. unfold sres, kvals. rewrite krows_other by exact H. reflexivity. Qed.

Lemma kvals_same : forall r Q, kvals 0 2 (r :: Q) (f0 r) = f2 r :: kvals 0 2 Q (f0 r).
Proof. intros r Q. unfold kvals, krows. cbn [filter]. unfold key. cbn [fld]. rewrite Z.eqb_refl. reflexivity. Qed.

Lemma kvals_none : forall Q K, (forall x, In x Q -> K < f0 x) -> kvals 0 2 Q K = [].
Proof.
  intros Q K H. unfold kvals, krows. induction Q as [|x Q IH]; [reflexivity |]. cbn [filter]. unfold key. cbn [fld].
  rewrite (proj2 (Z.eqb_neq (f0 x) K)) by (pose proof (H x (or_introl eq_refl)); lia).
  apply IH. intros y Hy. apply H. right. exact Hy.
Qed.

Lemma gcell_sres : forall z Q K, sres 0 2 z Q K = gcell K (sfold z (kvals 0 2 Q K)).
Proof. intros z Q K. unfold sres, gcell. reflexivity. Qed.

Lemma map_sres_other : forall z r Q Ks, (forall K, In K Ks -> f0 r < K) ->
  map (sres 0 2 z (r :: Q)) Ks = map (sres 0 2 z Q) Ks.
Proof.
  intros z r Q Ks H. apply map_ext_in. intros K HK. apply sres_other. pose proof (H K HK). lia.
Qed.

Lemma ks_cons : forall r Q, ks (r :: Q) = f0 r :: filter (fun K => f0 r <? K) (ks Q).
Proof. reflexivity. Qed.

Lemma filter_head : forall K l, filter (fun K' => K <? K') (K :: l) = filter (fun K' => K <? K') l.
Proof. intros K l. cbn [filter]. rewrite Z.ltb_irrefl. reflexivity. Qed.

Lemma filter_ks : forall r Q, filter (fun K => f0 r <? K) (ks (r :: Q)) = filter (fun K => f0 r <? K) (ks Q).
Proof. intros r Q. rewrite ks_cons, filter_head, filter_idem. reflexivity. Qed.

Lemma ks_head : forall r Q, ks (r :: Q) = f0 r :: filter (fun K => f0 r <? K) (ks (r :: Q)).
Proof. intros r Q. rewrite filter_ks. reflexivity. Qed.

Theorem gscan_inv : forall z Q r, StronglySorted rlt (r :: Q) ->
  gscan z r Q = (f0 r, sfold z (kvals 0 2 (r :: Q) (f0 r)),
                 map (sres 0 2 z (r :: Q)) (filter (fun K => f0 r <? K) (ks (r :: Q)))).
Proof.
  intros z. induction Q as [|s Q' IH]; intros r SS.
  - cbn [gscan]. rewrite kvals_same, filter_ks. reflexivity.
  - inversion SS as [| ? ? SS1 F]; subst.
    pose proof (proj1 (Forall_forall _ _) F s (or_introl eq_refl)) as Lrs.
    cbn [gscan]. rewrite (IH s SS1).
    destruct (Z.eqb_spec (f0 r) (f0 s)) as [E | Ne].
    + (* the same key: one more value *)
      rewrite <- E. f_equal; [f_equal |].
      * rewrite kvals_same, sfold_cons. rewrite E. reflexivity.
      * rewrite (filter_ks r (s :: Q')), E, (map_sres_other z r (s :: Q')).
        -- reflexivity.
        -- intros K HK. apply filter_In in HK as [_ HK]. apply Z.ltb_lt in HK. lia.
    + (* a smaller key: the cell of the greater one in front *)
      assert (Lt : f0 r < f0 s) by (pose proof (rlt_f0 _ _ Lrs); lia).
      assert (Gt : forall x, In x (s :: Q') -> f0 r < f0 x).
      { intros x [<- | Hx]; [exact Lt |].
        inversion SS1 as [| ? ? _ F1]; subst. pose proof (rlt_f0 _ _ (proj1 (Forall_forall _ _) F1 x Hx)). lia. }
      f_equal; [f_equal |].
      * rewrite kvals_same, sfold_cons, kvals_none by exact Gt. reflexivity.
      * assert (Ek : filter (fun K => f0 r <? K) (ks (r :: s :: Q')) = ks (s :: Q')).
        { rewrite filter_ks. apply filter_all.
          intros K HK. apply ks_in1 in HK as [x [Hx <-]]. apply Z.ltb_lt. exact (Gt x Hx). }
        rewrite Ek, (filter_ks s Q'), (ks_cons s Q'), (map_sres_other z r (s :: Q')).
        -- cbn [map]. rewrite gcell_sres. reflexivity.
        -- intros K [<- | HK]; [exact Lt |]. apply filter_In in HK as [HK _]. apply ks_in1 in HK as [x [Hx <-]].
           exact (Gt x (or_intror Hx)).
Qed.

Theorem gfinal_ks : forall z r Q, StronglySorted rlt (r :: Q) -> gfinal z r Q = map (sres 0 2 z (r :: Q)) (ks (r :: Q)).
Proof.
  intros z r Q SS. unfold gfinal. rewrite (gscan_inv z Q r SS).
  rewrite (ks_head r Q) at 2. cbn [map]. rewrite gcell_sres. reflexivity.
Qed.

(** ** [prim_sem] *)

Lemma gsorted_pg : forall T, StronglySorted rlt T -> gsorted pair_cmp (map pg T) = true.
Proof.
  induction T as [|a T IH]; intros SS; [reflexivity |].
  inversion SS as [| ? ? SS' F]; subst.
  destruct T as [|b T']; [reflexivity |].
  cbn [map]. change (gsorted pair_cmp (pg a :: pg b :: map pg T'))
    with (match pair_cmp (pg a) (pg b) with Lt => gsorted pair_cmp (pg b :: map pg T') | _ => false end).
  rewrite pair_cmp_pg. rewrite (proj2 (c3_lt a b) (proj1 (Forall_forall _ _) F b (or_introl eq_refl))).
  exact (IH SS').
Qed.

Lemma SS_pg : forall T, StronglySorted (fun a b => pair_cmp a b = Lt) (map pg T) -> StronglySorted rlt T.
Proof.
  induction T as [|a T IH]; intros SS; [constructor |].
  inversion SS as [| ? ? SS' F]; subst. constructor; [exact (IH SS') |].
  apply Forall_forall. intros b Hb. apply c3_lt. rewrite <- pair_cmp_pg.
  exact (proj1 (Forall_forall _ _) F (pg b) (in_map pg T b Hb)).
Qed.

Lemma pairf_pg0 : forall T, map (pairf 0 1 2) T = map pg T.
Proof. intros T. apply map_ext. intros r. reflexivity. Qed.

Lemma rok_key : forall r, rok r -> - 2 ^ 62 <= f0 r < - 2 ^ 62 + 2 ^ 63.
Proof.
  intros r [H _]. unfold in_range, int_min, int_max in H. apply andb_true_iff in H as [H1 H2].
  apply Z.leb_le in H1, H2. lia.
Qed.

Definition cadd0 : ctree := CBin OAdd (CVar 1) (CSnd (CVar 0)).

Theorem gfold_pairs : forall ts t z l T, sort_dedup pair_cmp l = map pg T -> Forall rok T -> StronglySorted rlt T ->
  prim_sem (PGroupFold ts t cadd0 (VInt z)) [GL l] =
    Some (GL (match T with [] => [] | r :: Q => gfinal z r Q end)).
Proof.
  intros ts t z l T Hs Hok SS.
  change (prim_sem (PGroupFold ts t cadd0 (VInt z)) [GL l]) with (gfold_sem cadd0 (VInt z) l).
  assert (E : gfold_sem cadd0 (VInt z) l = gfold_sem cadd0 (VInt z) (map pg T)).
  { assert (D : sort_dedup pair_cmp (map pg T) = map pg T) by (unfold sort_dedup; rewrite (gsorted_pg T SS); reflexivity).
    unfold gfold_sem. rewrite Hs, D. reflexivity. }
  rewrite E, <- pairf_pg0.
  set (cap := Z.to_nat (2 ^ 63)).
  assert (Ecap : Z.of_nat cap = 2 ^ 63) by (unfold cap; rewrite Z2Nat.id; lia).
  assert (Hk : forall r, In r T -> - 2 ^ 62 <= key 0 r < - 2 ^ 62 + Z.of_nat cap).
  { intros r Hr. rewrite Ecap. unfold key. cbn [fld]. apply rok_key. exact (proj1 (Forall_forall _ _) Hok r Hr). }
  unfold cadd0. rewrite (gfold_tab 0 1 2 z eq_refl (- 2 ^ 62) cap T (StronglySorted_Sorted SS) Hk).
  assert (EK : keys 0 (- 2 ^ 62) cap T = ks T).
  { apply zss_unique; [apply keys_sorted | apply ks_sorted |].
    intros K. rewrite keys_in. split.
    - intros [_ [r [Hr Er]]]. unfold key in Er. cbn [fld] in Er. subst K. exact (ks_in2 T SS r Hr).
    - intros HK. destruct (ks_in1 T K HK) as [x [Hx <-]]. split; [exact (Hk x Hx) |].
      exists x. split; [exact Hx | reflexivity]. }
  rewrite EK. destruct T as [|r Q]; [reflexivity |]. rewrite gfinal_ks by exact SS. reflexivity.
Qed.

Print Assumptions gfold_pairs.
