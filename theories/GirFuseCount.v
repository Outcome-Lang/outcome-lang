(** * Fusion: a collected column read only for its count and its sum

    After [GirFuseView.view_prog], reach's [response] is [XGLet dp B]:
    [dp] is [found]'s code (the pairs [((rid), n)] of the table [reach],
    sorted ([PSortPairs]) and grouped by GirGen's group code into rows
    [(rid, ns)]); [B] reads each row's [ns] only to fold it twice, a count
    ([foldr(ns; z1; t + 1)]) and a sum ([foldr(ns; z2; t + n)]), for the
    row's text. Per request that builds a pair, a cell and a group tuple
    per reached node, sorts and groups them, and walks the list twice.

    The rewrite here ([crw], at the definition level: [cdefs],
    [count_prog], [fuse_count]) replaces [XGLet dp B] by

      [XIf (PLen g9 = 0) FAST (XGLet dp B)]

    where [FAST] reads the table itself and builds no pair, list or group:
    - a check ([strictx]): from the last row to the first, each row is a
      pair of integers strictly below the row after it. That is what the
      original relies on without checking (the table GirGen makes is
      always in that order); a table that is not bails, as
      [GirFuseFold]'s rewrite does. The accumulator is the row after, a
      row of the table: nothing is allocated;
    - a loop over the groups, from the last to the first ([c2loop]): the
      key of the last row left, where its rows start (the binary search
      [PBsearch]), the count as the number of rows from [z1] ([c2cnt]),
      the sum by a loop over those rows ([c2sum]: the same additions, in
      the same order, as the fold makes), and the group's row in front.

    Correctness ([crw_ok], a refinement: where the rewritten definition
    has a value, the original has the same one):
    - [r1g_inv], [range_seq]: [GirFuseRespProg.r1g]'s loop over a table,
      and [XRange], are right folds;
    - [strict_ok]: where the check returns, the rows are [map mkrow zs] for
      integer pairs [zs] in strictly increasing order;
    - [last_group] ([GirFuseReach.bs_pos], [zgroups_app]): the search finds
      the start of the last group of the rows left; [body_eval],
      [while_ok], [loop_ok]: the loop returns each group's row ([resp]: its
      count and sum are the folds [vcnt], [vsum] of its values; [vcnt_len]:
      the count is the size, as [z1 + 1] is in range, a static check);
    - [dp_eval]: [dp] returns the rows [map grow (zgroups zs)] (the pairs
      are sorted already, the group code by [GirFuseGroup.gc_ok] and
      [mb_ok], the rows are in key order);
    - [out_eq]: [B] over those rows returns the same list.

    Templates ([cpairs], [crow]) are checked by [GirFuseFold.teq2]. The
    rewritten code uses no library primitive beyond the reader's own
    ([PAppend]) and the binary search: integer comparisons and additions,
    [PLen], [PGet]. *)

From Stdlib Require Import ZArith String List Bool Lia Sorting.Sorted.
From OC Require Import Types Order Expr Rules Plan Gir GirFacts GirGen GirFuse GirFuseGroup GirFuseView GirFuseResp GirFuseRespProg GirFuseFold.
From OC Require GirProof GirFuseTab GirFuseLines GirFuseReach.
Import ListNotations.

(** ** Integers *)

Lemma dec_int : forall g z, dec g = Some (VInt z) -> g = GI z.
Proof.
  intros g z H. destruct g as [| | n | | l | a | a | l | | |]; cbn [dec] in H; try discriminate.
  - injection H as <-. reflexivity.
  - destruct l as [|a [|b [|? ?]]]; try discriminate. destruct (dec a); [| discriminate]. destruct (dec b); discriminate.
  - destruct (dec a); discriminate.
  - destruct (dec a); discriminate.
  - change (dec (GL l) = Some (VInt z)) in H. rewrite dec_gl in H. destruct (decs l) as [vs|]; [| discriminate].
    destruct vs; discriminate.
Qed.

Lemma bin_inv : forall o a b r, prim_sem (PBin o) [a; b] = Some r ->
  exists x y w, dec a = Some x /\ dec b = Some y /\ eval_binop o x y = Some w /\ enc w = Some r.
Proof.
  intros o a b r H. cbn [prim_sem] in H. destruct (dec a) as [x|]; [| discriminate]. destruct (dec b) as [y|]; [| discriminate].
  destruct (eval_binop o x y) as [w|] eqn:E; [| discriminate]. exists x, y, w. auto.
Qed.

Lemma lt_int : forall a b, prim_sem (PBin OLt) [a; b] = Some (GB true) -> exists x y, a = GI x /\ b = GI y /\ (x < y)%Z.
Proof.
  intros a b H. destruct (bin_inv _ _ _ _ H) as [x [y [w [Da [Db [E W]]]]]].
  destruct x; try discriminate. destruct y; try discriminate. cbn in E. injection E as <-. cbn in W. injection W as W.
  apply dec_int in Da, Db. subst. do 2 eexists. split; [reflexivity |]. split; [reflexivity |]. apply Z.ltb_lt, W.
Qed.

Lemma le_int : forall a, prim_sem (PBin OLe) [a; a] = Some (GB true) -> exists x, a = GI x.
Proof.
  intros a H. destruct (bin_inv _ _ _ _ H) as [x [y [w [Da [Db [E W]]]]]].
  destruct x; try discriminate. apply dec_int in Da. eauto.
Qed.

Lemma add_int_r : forall z n r, prim_sem (PBin OAdd) [GI z; n] = Some r -> exists y, n = GI y.
Proof.
  intros z n r H. destruct (bin_inv _ _ _ _ H) as [x [y [w [Da [Db [E W]]]]]].
  cbn [dec] in Da. injection Da as <-. destruct y; try discriminate. apply dec_int in Db. eauto.
Qed.

Lemma eq_int_false : forall x y, prim_sem (PBin OEq) [GI x; GI y] = Some (GB false) -> x <> y.
Proof.
  intros x y H -> . cbn in H. unfold value_eqb in H. destruct (value_eq_dec (VInt y) (VInt y)); [discriminate | congruence].
Qed.

(** ** A table's rows, its pairs and its groups, on integers *)

Definition mkrow (p : Z * Z) : gv := GT [GI (fst p); GI (snd p)].
Definition mkpair (p : Z * Z) : gv := GT [GT [GI (fst p)]; GI (snd p)].

Definition zstep (p : Z * Z) (acc : list (Z * list Z)) : list (Z * list Z) :=
  match acc with
  | [] => [(fst p, [snd p])]
  | (k', vs) :: rest => if Z.eqb k' (fst p) then (k', snd p :: vs) :: rest else (fst p, [snd p]) :: acc
  end.

Definition zgroups (zs : list (Z * Z)) : list (Z * list Z) := fold_right zstep [] zs.

(** A group as the group code makes it, and as a row of the view. *)
Definition ggv (g : Z * list Z) : gv := GT [GT [GI (fst g)]; GL (map GI (snd g))].
Definition grow (g : Z * list Z) : gv := GT [GI (fst g); GL (map GI (snd g))].

Definition zlt (a b : Z * Z) : Prop := (fst a < fst b)%Z \/ (fst a = fst b /\ (snd a < snd b)%Z).

Lemma zlt_trans : forall a b c, zlt a b -> zlt b c -> zlt a c.
Proof. unfold zlt. intros a b c H1 H2. lia. Qed.

Lemma row_eqb_int : forall a b, GirProof.row_eqb (GT [GI a]) (GT [GI b]) = Z.eqb a b.
Proof.
  intros a b. unfold GirProof.row_eqb, decs. cbn [map dec all_some]. unfold vals_eqb.
  destruct (list_eq_dec value_eq_dec [VInt a] [VInt b]) as [E | N]; destruct (Z.eqb_spec a b) as [E' | N'];
    try reflexivity; congruence.
Qed.

Lemma gfold_z : forall zs, GirProof.gfold (map mkpair zs) = map ggv (zgroups zs).
Proof.
  induction zs as [|[k n] zs IH]; [reflexivity |].
  cbn [map]. unfold GirProof.gfold. cbn [fold_right]. fold (GirProof.gfold (map mkpair zs)). rewrite IH.
  unfold zgroups. cbn [fold_right]. fold (zgroups zs).
  destruct (zgroups zs) as [|[k' vs] rest]; [reflexivity |].
  cbn [map ggv zstep mkpair fst snd GirProof.gstep]. rewrite row_eqb_int.
  destruct (Z.eqb k' k); reflexivity.
Qed.

Lemma zgroups_cons : forall p zs, zgroups (p :: zs) = zstep p (zgroups zs).
Proof. reflexivity. Qed.

Lemma zgroups_hd : forall p zs, exists vs rest, zgroups (p :: zs) = (fst p, snd p :: vs) :: rest.
Proof.
  intros p zs. unfold zgroups. cbn [fold_right]. fold (zgroups zs).
  destruct (zgroups zs) as [|[k' vs] rest]; cbn [zstep]; [eauto |].
  destruct (Z.eqb_spec k' (fst p)) as [-> | N]; eauto.
Qed.

Lemma zgroups_nil : forall zs, zgroups zs = [] -> zs = [].
Proof. intros [|p zs] H; [reflexivity |]. destruct (zgroups_hd p zs) as [vs [rest E]]. congruence. Qed.

Lemma zgroups_len : forall zs, length (zgroups zs) <= length zs.
Proof.
  induction zs as [|p zs IH]; [reflexivity |]. unfold zgroups. cbn [fold_right]. fold (zgroups zs).
  destruct (zgroups zs) as [|[k' vs] rest]; cbn [zstep length] in *; [lia |].
  destruct (Z.eqb k' (fst p)); cbn [length]; lia.
Qed.

(** The groups' keys strictly increase. *)
Definition klt (a b : Z * list Z) : Prop := (fst a < fst b)%Z.

Lemma zgroups_sorted : forall zs, StronglySorted zlt zs -> StronglySorted klt (zgroups zs).
Proof.
  induction zs as [|p zs IH]; intros S; [constructor |].
  inversion S as [|? ? S' F]; subst. specialize (IH S').
  unfold zgroups. cbn [fold_right]. fold (zgroups zs).
  destruct (zgroups zs) as [|[k' vs] rest] eqn:Eg; cbn [zstep]; [repeat constructor |].
  destruct zs as [|q zs']; [discriminate |].
  destruct (zgroups_hd q zs') as [vs0 [rest0 E0]]. rewrite E0 in Eg. injection Eg as Ek _ _.
  inversion F as [|? ? Hq _]; subst.
  inversion IH as [|? ? IH' Fk]; subst.
  destruct (Z.eqb_spec (fst q) (fst p)) as [E | N].
  - constructor; [exact IH' | exact Fk].
  - assert (L : (fst p < fst q)%Z) by (unfold zlt in Hq; lia).
    constructor; [constructor; [exact IH' | exact Fk] |].
    constructor; [exact L |]. apply (Forall_impl _ (fun a H => Z.lt_trans _ _ _ L H) Fk).
Qed.

(** ** Sorted lists stay as they are *)

Lemma gsorted_map : forall {A} (R : A -> A -> Prop) (f : A -> gv) cmp,
  (forall a b, R a b -> cmp (f a) (f b) = Lt) ->
  forall l, StronglySorted R l -> gsorted cmp (map f l) = true.
Proof.
  intros A R f cmp H. induction l as [|x l IH]; intros S; [reflexivity |].
  inversion S as [|? ? S' F]; subst. destruct l as [|y l]; [reflexivity |].
  cbn [map]. rewrite GirFuseGroup.gsorted_cons2.
  inversion F as [|? ? Hy _]; subst. rewrite (H x y Hy). exact (IH S').
Qed.

Lemma pair_cmp_z : forall a b, zlt a b -> pair_cmp (mkpair a) (mkpair b) = Lt.
Proof.
  intros [k n] [k' n'] H. unfold zlt in H. cbn [fst snd] in H.
  unfold pair_cmp, mkpair, row_cmp, decs, gcmp. cbn [fst snd map dec all_some vals_cmp value_cmp].
  destruct H as [H | [-> H]].
  - apply Z.compare_lt_iff in H. rewrite H. reflexivity.
  - rewrite Z.compare_refl. apply Z.compare_lt_iff. exact H.
Qed.

Lemma decs_ints : forall u, decs (map GI u) = Some (map VInt u).
Proof.
  unfold decs. induction u as [|z u IH]; [reflexivity |]. cbn [map dec all_some] in *. rewrite IH. reflexivity.
Qed.

Lemma row_cmp_g : forall a b, klt a b -> row_cmp (grow a) (grow b) = Lt.
Proof.
  intros [k vs] [k' vs'] H. unfold klt in H. cbn [fst] in H.
  unfold row_cmp, grow, decs. cbn [fst snd map all_some].
  change (dec (GI k)) with (Some (VInt k)). change (dec (GI k')) with (Some (VInt k')).
  rewrite !dec_gl, !decs_ints. cbn [all_some vals_cmp value_cmp].
  apply Z.compare_lt_iff in H. rewrite H. reflexivity.
Qed.

(** ** [r1g]'s loop over a table is a right fold over its rows *)

Definition rowf (G : list gv) (rw : ge) (r acc : gv) : option gv :=
  match r with GT [a; b] => geval G [acc; b; a] rw | _ => None end.

Definition rowstep (G : list gv) (rw : ge) (r : gv) (o : option gv) : option gv :=
  match o with Some acc => rowf G rw r acc | None => None end.

Definition r1b (c : nat) (rw : ge) : ge :=
  XLet (XPrim PGet [XGlob c; XVar 0]) (XLet (XProj 2 0 (XVar 0)) (XLet (XProj 2 1 (XVar 1)) (XWith [XVar 4; XVar 0; XVar 1] rw))).

Lemma r1b_eval : forall G c rw tg t j acc rho0, nth_error G c = Some tg -> tab_rows tg = Some t ->
  geval G (GI (Z.of_nat j) :: acc :: rho0) (r1b c rw) =
  match nth_error t j with Some x => rowf G rw x acc | None => None end.
Proof.
  intros G c rw tg t j acc rho0 Hc Ht. unfold r1b. rewrite GirFuseGroup.geval_let, geval_prim. cbn [gevals geval nth_error]. rewrite Hc.
  assert (Eg : prim_sem PGet [tg; GI (Z.of_nat j)] = nth_error t j).
  { assert (Z0 : Z.leb 0 (Z.of_nat j) = true) by (apply Z.leb_le; lia).
    destruct tg; cbn in Ht; try discriminate; injection Ht as <-; cbn [prim_sem]; rewrite Z0, Nat2Z.id; reflexivity. }
  rewrite Eg. destruct (nth_error t j) as [x|]; [| reflexivity]. unfold rowf.
  repeat (cbn [Nat.eqb length nth_error]; first
      [ match goal with |- context [match ?x with _ => _ end] => is_var x; destruct x end
      | match goal with |- context [length ?l] => is_var l; destruct l end ]);
    reflexivity.
Qed.

Lemma skipn_nth : forall {A} (t : list A) j x, nth_error t j = Some x -> skipn j t = x :: skipn (S j) t.
Proof.
  intros A. induction t as [|y t IH]; intros [|j] x H; cbn in H; try discriminate.
  - injection H as <-. reflexivity.
  - cbn [skipn]. exact (IH j x H).
Qed.

Lemma range_fold : forall G c rw tg t rho0, nth_error G c = Some tg -> tab_rows tg = Some t ->
  forall k, k <= length t ->
  range_go G rho0 (r1b c rw) (Z.of_nat (length t)) (GL []) k =
  fold_right (rowstep G rw) (Some (GL [])) (skipn (length t - k) t).
Proof.
  intros G c rw tg t rho0 Hc Ht. induction k as [|k IH]; intros Hk.
  - rewrite Nat.sub_0_r, skipn_all. reflexivity.
  - cbn [range_go]. fold (range_go G rho0 (r1b c rw) (Z.of_nat (length t)) (GL [])). rewrite (IH ltac:(lia)).
    destruct (nth_error t (length t - S k)) as [x|] eqn:Ex; [| apply nth_error_None in Ex; lia].
    rewrite (skipn_nth t _ x Ex). replace (S (length t - S k)) with (length t - k) by lia.
    cbn [fold_right]. unfold rowstep at 2.
    destruct (fold_right (rowstep G rw) (Some (GL [])) (skipn (length t - k) t)) as [acc|]; [| reflexivity].
    replace (Z.of_nat (length t) - Z.of_nat (S k))%Z with (Z.of_nat (length t - S k)) by lia.
    rewrite (r1b_eval G c rw tg t _ acc rho0 Hc Ht), Ex. reflexivity.
Qed.

Lemma r1g_fold : forall G rho c rw tg t, nth_error G c = Some tg -> tab_rows tg = Some t ->
  geval G rho (r1g c rw) =
  if in_range (Z.of_nat (length t)) then fold_right (rowstep G rw) (Some (GL [])) t else None.
Proof.
  intros G rho c rw tg t Hc Ht. unfold r1g. rewrite geval_with. change (gevals G rho [XNil]) with (Some [GL []]). cbv beta iota.
  rewrite geval_range, geval_const, geval_var, geval_prim. cbn [gevals geval nth_error]. rewrite Hc.
  assert (El : prim_sem PLen [tg] = if in_range (Z.of_nat (length t)) then Some (GI (Z.of_nat (length t))) else None)
    by (destruct tg; cbn in Ht; try discriminate; injection Ht as <-; reflexivity).
  rewrite El. destruct (in_range (Z.of_nat (length t))); [| reflexivity]. cbv beta iota.
  rewrite Z.sub_0_r, Nat2Z.id. change (XLet (XPrim PGet [XGlob c; XVar 0]) _) with (r1b c rw).
  rewrite (range_fold G c rw tg t [GL []] Hc Ht (length t) (le_n _)), Nat.sub_diag. reflexivity.
Qed.

Lemma r1g_inv : forall G rho c rw w, geval G rho (r1g c rw) = Some w ->
  exists tg t, nth_error G c = Some tg /\ tab_rows tg = Some t /\ in_range (Z.of_nat (length t)) = true /\
    fold_right (rowstep G rw) (Some (GL [])) t = Some w.
Proof.
  intros G rho c rw w H.
  destruct (nth_error G c) as [tg|] eqn:Hc.
  - destruct (tab_rows tg) as [t|] eqn:Ht.
    + rewrite (r1g_fold G rho c rw tg t Hc Ht) in H.
      destruct (in_range (Z.of_nat (length t))) eqn:R; [| discriminate]. exists tg, t. auto.
    + exfalso. unfold r1g in H. rewrite geval_with in H. change (gevals G rho [XNil]) with (Some [GL []]) in H. cbv beta iota in H.
      rewrite geval_range, geval_const, geval_prim in H. cbn [gevals geval nth_error] in H. rewrite Hc in H.
      destruct tg; cbn in Ht; try discriminate; cbn [prim_sem] in H; discriminate.
  - exfalso. unfold r1g in H. rewrite geval_with in H. change (gevals G rho [XNil]) with (Some [GL []]) in H. cbv beta iota in H.
    rewrite geval_range, geval_const, geval_prim in H. cbn [gevals geval nth_error] in H. rewrite Hc in H. discriminate.
Qed.

(** ** The templates *)

(** The pairs [((k), n)] of a table of two columns: [itm]'s [pc]
    ([XWith [XNil] (cpairs gT)] is [r1g gT cpair]). *)
Definition cpair : ge := XCons (XTup [XTup [XVar 2]; XVar 1]) (XVar 0).

Definition cpairs (gT : nat) : ge :=
  XRange (XConst (GI 0)) (XPrim PLen [XGlob gT]) (XVar 0) (r1b gT cpair).

(** The reader's two folds over a row's values (locals: the accumulator,
    the values, the key). *)
Definition cnt_step : ge := XPrim (PBin OAdd) [XVar 1; XConst (GI 1)].
Definition sum_step : ge := XPrim (PBin OAdd) [XVar 1; XVar 0].
Definition cntF (z : Z) : ge := XFoldR (XVar 1) (XConst (GI z)) cnt_step.
Definition sumF (z : Z) : ge := XFoldR (XVar 1) (XConst (GI z)) sum_step.

(** The reader's row. *)
Definition crow (a0 a1 a2 : gv) (ps : list rpiece) (z1 z2 : Z) : ge :=
  XCons (XTup [XVar 2; XConst a1; XConst a2; XPrim (PAppend ps) [XConst a0; cntF z1; sumF z2]]) (XVar 0).

(** The table's length, a row, and "is an integer". *)
Definition tlen (gT : nat) : ge := XPrim PLen [XGlob gT].
Definition tget (gT : nat) (i : ge) : ge := XPrim PGet [XGlob gT; i].
Definition cf_isint (e : ge) : ge := XPrim (PBin OLe) [e; e].

(** The check: the rows are pairs of integers, each strictly below the
    next. From the last row to the first, the accumulator the row after
    (a row of the table itself: nothing is allocated). *)
Definition slast (gT : nat) : ge :=
  XLet (tget gT (XPrim (PBin OSub) [tlen gT; XConst (GI 1)]))
    (XIf (cf_isint (XProj 2 0 (XVar 0))) (XIf (cf_isint (XProj 2 1 (XVar 0))) (XVar 0) XBail) XBail).

Definition sstep (gT : nat) : ge :=
  XLet (tget gT (XVar 0))
    (XIf (XPrim (PBin OLt) [XProj 2 0 (XVar 0); XProj 2 0 (XVar 2)])
       (XIf (cf_isint (XProj 2 1 (XVar 0))) (XVar 0) XBail)
       (XIf (XPrim (PBin OEq) [XProj 2 0 (XVar 0); XProj 2 0 (XVar 2)])
          (XIf (XPrim (PBin OLt) [XProj 2 1 (XVar 0); XProj 2 1 (XVar 2)]) (XVar 0) XBail)
          XBail)).

Definition strictx (gT : nat) : ge :=
  XIf (XPrim (PBin OEq) [tlen gT; XConst (GI 0)]) (XConst (GB true))
    (XLet (XRange (XConst (GI 0)) (XPrim (PBin OSub) [tlen gT; XConst (GI 1)]) (slast gT) (sstep gT))
          (XConst (GB true))).

(** The groups, from the last to the first. The state: how many rows are
    left, and the rows written. A step (locals: the group's first row's
    index, its key, the rows left, the state): the key of the last row
    left, where its rows start (a binary search), their number and their
    sum, the group's row in front. *)
Definition c2cond : ge := XPrim (PBin OLt) [XConst (GI 0); XProj 2 0 (XVar 0)].

Definition c2cnt (z1 : Z) : ge := XPrim (PBin OAdd) [XConst (GI z1); XPrim (PBin OSub) [XVar 2; XVar 0]].

Definition c2sumb (gT : nat) : ge := XPrim (PBin OAdd) [XVar 1; XProj 2 1 (tget gT (XVar 0))].

Definition c2sum (gT : nat) (z2 : Z) : ge := XRange (XVar 0) (XVar 2) (XConst (GI z2)) (c2sumb gT).

Definition c2body (gT : nat) (a0 a1 a2 : gv) (ps : list rpiece) (z1 z2 : Z) : ge :=
  XLet (XProj 2 0 (XVar 0))
    (XLet (XProj 2 0 (tget gT (XPrim (PBin OSub) [XVar 0; XConst (GI 1)])))
      (XLet (XPrim (PBsearch 2 false) [XGlob gT; XVar 0])
        (XTup [XVar 0;
               XCons (XTup [XVar 1; XConst a1; XConst a2; XPrim (PAppend ps) [XConst a0; c2cnt z1; c2sum gT z2]])
                     (XProj 2 1 (XVar 3))]))).

Definition c2loop (gT : nat) (a0 a1 a2 : gv) (ps : list rpiece) (z1 z2 : Z) : ge :=
  XProj 2 1 (XWhile (XPrim (PBin OAdd) [tlen gT; XConst (GI 1)]) (XTup [tlen gT; XNil]) c2cond
               (c2body gT a0 a1 a2 ps z1 z2)).

Definition cfast (l1 l2 : list ty) (g12 gT : nat) (a0 a1 a2 : gv) (ps : list rpiece) (z1 z2 : Z) : ge :=
  XLet (strictx gT)
    (XPrim PArr [XPrim (PMergeRows l1) [XPrim PToList [XGlob g12];
       XPrim (PSortRows l2) [c2loop gT a0 a1 a2 ps z1 z2]]]).

(** ** The folds, on values *)

Fixpoint vcnt (z : Z) (vs : list gv) : option gv :=
  match vs with
  | [] => Some (GI z)
  | _ :: r => match vcnt z r with Some a => prim_sem (PBin OAdd) [a; GI 1] | None => None end
  end.

Fixpoint vsum (z : Z) (vs : list gv) : option gv :=
  match vs with
  | [] => Some (GI z)
  | v :: r => match vsum z r with Some a => prim_sem (PBin OAdd) [a; v] | None => None end
  end.

Lemma cnt_fold : forall G rho z vs, foldr_go G rho cnt_step (GI z) vs = vcnt z vs.
Proof.
  intros G rho z vs. induction vs as [|v vs IH]; [reflexivity |].
  cbn [foldr_go vcnt]. fold (foldr_go G rho cnt_step (GI z) vs). rewrite IH.
  destruct (vcnt z vs) as [a|]; reflexivity.
Qed.

Lemma sum_fold : forall G rho z vs, foldr_go G rho sum_step (GI z) vs = vsum z vs.
Proof.
  intros G rho z vs. induction vs as [|v vs IH]; [reflexivity |].
  cbn [foldr_go vsum]. fold (foldr_go G rho sum_step (GI z) vs). rewrite IH.
  destruct (vsum z vs) as [a|]; reflexivity.
Qed.

Lemma add_sem : forall a b, prim_sem (PBin OAdd) [GI a; GI b] = if in_range (a + b) then Some (GI (a + b)) else None.
Proof. reflexivity. Qed.

Lemma sub_sem : forall a b, prim_sem (PBin OSub) [GI a; GI b] = if in_range (a - b) then Some (GI (a - b)) else None.
Proof. reflexivity. Qed.

Lemma lt_sem : forall a b, prim_sem (PBin OLt) [GI a; GI b] = Some (GB (Z.ltb a b)).
Proof. reflexivity. Qed.

Lemma in_range_mid : forall a b c, (a <= b <= c)%Z -> in_range a = true -> in_range c = true -> in_range b = true.
Proof.
  intros a b c H Ha Hc. unfold in_range in *. apply andb_true_iff in Ha as [A1 _]. apply andb_true_iff in Hc as [_ C2].
  apply Z.leb_le in A1, C2. apply andb_true_iff. split; apply Z.leb_le; lia.
Qed.

(** The count is the group's size from [z1], when [z1 + 1] is not below
    the range. *)
Lemma vcnt_len : forall z1 vs, (int_min <= z1 + 1)%Z -> in_range (z1 + Z.of_nat (length vs)) = true ->
  vcnt z1 vs = Some (GI (z1 + Z.of_nat (length vs))).
Proof.
  intros z1 vs Hz. induction vs as [|v vs IH]; intros R.
  - cbn [length vcnt Z.of_nat]. rewrite Z.add_0_r. reflexivity.
  - cbn [vcnt]. cbn [length] in R. rewrite Nat2Z.inj_succ in R.
    assert (Rv : in_range (z1 + Z.of_nat (length vs)) = true \/ vs = []).
    { destruct vs as [|v' vs']; [right; reflexivity | left].
      assert (R1 : in_range (z1 + 1) = true).
      { unfold in_range in *. apply andb_true_iff in R as [_ R2]. apply Z.leb_le in R2.
        apply andb_true_iff. split; apply Z.leb_le; [exact Hz |]. cbn [length] in R2. lia. }
      apply (in_range_mid (z1 + 1) _ (z1 + Z.succ (Z.of_nat (length (v' :: vs'))))); [cbn [length]; lia | exact R1 | exact R]. }
    destruct Rv as [Rv | ->].
    + rewrite (IH Rv), add_sem. replace (z1 + Z.of_nat (length vs) + 1)%Z with (z1 + Z.succ (Z.of_nat (length vs)))%Z by lia.
      rewrite R. cbn [length]. rewrite Nat2Z.inj_succ. reflexivity.
    + cbn [vcnt length Z.of_nat] in *. rewrite add_sem. replace (z1 + Z.succ 0)%Z with (z1 + 1)%Z in R by lia.
      rewrite R. reflexivity.
Qed.

(** ** [XRange] as a right fold over its indices *)

Definition istep (G rho : list gv) (b : ge) (j : nat) (o : option gv) : option gv :=
  match o with Some acc => geval G (GI (Z.of_nat j) :: acc :: rho) b | None => None end.

Lemma range_seq : forall G rho b h init k, k <= h ->
  range_go G rho b (Z.of_nat h) init k = fold_right (istep G rho b) (Some init) (seq (h - k) k).
Proof.
  intros G rho b h init. induction k as [|k IH]; intros Hk; [reflexivity |].
  cbn [range_go]. fold (range_go G rho b (Z.of_nat h) init). rewrite (IH ltac:(lia)).
  replace (seq (h - S k) (S k)) with ((h - S k) :: seq (h - k) k) by (cbn [seq]; f_equal; f_equal; lia).
  cbn [fold_right]. unfold istep at 2.
  replace (Z.of_nat h - Z.of_nat (S k))%Z with (Z.of_nat (h - S k)) by lia. reflexivity.
Qed.

Lemma geval_globx : forall G rho i, geval G rho (XGlob i) = nth_error G i.
Proof. reflexivity. Qed.

Lemma tget_eval : forall G rho gT tg t e j, nth_error G gT = Some tg -> tab_rows tg = Some t ->
  geval G rho e = Some (GI (Z.of_nat j)) -> geval G rho (tget gT e) = nth_error t j.
Proof.
  intros G rho gT tg t e j Hc Ht He. unfold tget. rewrite geval_prim. cbn [gevals geval]. rewrite Hc, He.
  assert (Z0 : Z.leb 0 (Z.of_nat j) = true) by (apply Z.leb_le; lia).
  destruct tg; cbn in Ht; try discriminate; injection Ht as <-; cbn [prim_sem]; rewrite Z0, Nat2Z.id; reflexivity.
Qed.

Lemma tlen_eval : forall G rho gT tg t, nth_error G gT = Some tg -> tab_rows tg = Some t ->
  in_range (Z.of_nat (length t)) = true -> geval G rho (tlen gT) = Some (GI (Z.of_nat (length t))).
Proof.
  intros G rho gT tg t Hc Ht R. unfold tlen. rewrite geval_prim. cbn [gevals geval]. rewrite Hc.
  destruct tg; cbn in Ht; try discriminate; injection Ht as <-; cbn [prim_sem]; rewrite R; reflexivity.
Qed.

(** ** The check *)

Section Table.
  Variables (G : list gv) (gT : nat) (tg : gv) (t : list gv).
  Hypotheses (Hc : nth_error G gT = Some tg) (Ht : tab_rows tg = Some t).
  Hypothesis R : in_range (Z.of_nat (length t)) = true.

  Lemma sstep_inv : forall j p' rho w,
    geval G (GI (Z.of_nat j) :: mkrow p' :: rho) (sstep gT) = Some w ->
    exists p, nth_error t j = Some w /\ w = mkrow p /\ zlt p p'.
  Proof.
    intros j p' rho w H. unfold sstep in H. rewrite GirFuseGroup.geval_let in H.
    rewrite (tget_eval G (GI (Z.of_nat j) :: mkrow p' :: rho) gT tg t (XVar 0) j Hc Ht eq_refl) in H.
    destruct (nth_error t j) as [r|] eqn:Er; [| discriminate].
    destruct r as [| | | | l | | | | | |];
      try (rewrite geval_if, geval_prim in H; cbn [gevals] in H; rewrite GirFuseGroup.geval_proj, geval_var in H;
           cbn [nth_error] in H; discriminate).
    destruct l as [|a [|b [|? ?]]];
      try (rewrite geval_if, geval_prim in H; cbn [gevals] in H; rewrite GirFuseGroup.geval_proj, geval_var in H;
           cbn [nth_error length Nat.eqb] in H; discriminate).
    unfold cf_isint, mkrow in H.
    repeat (progress (rewrite ?geval_if, ?geval_prim, ?GirFuseGroup.geval_proj, ?geval_var, ?geval_bail in H;
                      cbn [gevals nth_error length Nat.eqb] in H)).
    destruct (prim_sem (PBin OLt) [a; GI (fst p')]) as [[| [] | | | | | | | | |]|] eqn:E1; try discriminate.
    - destruct (lt_int _ _ E1) as [x [y [-> [Ey L]]]]. injection Ey as <-.
      repeat (progress (rewrite ?geval_if, ?geval_prim, ?GirFuseGroup.geval_proj, ?geval_var, ?geval_bail in H;
                        cbn [gevals nth_error length Nat.eqb] in H)).
      destruct (prim_sem (PBin OLe) [b; b]) as [[| [] | | | | | | | | |]|] eqn:E2; try discriminate.
      destruct (le_int _ E2) as [n ->]. try (rewrite geval_var in H; cbn [nth_error] in H). injection H as <-.
      exists (x, n). split; [reflexivity |]. split; [reflexivity |]. left. exact L.
    - repeat (progress (rewrite ?geval_if, ?geval_prim, ?GirFuseGroup.geval_proj, ?geval_var, ?geval_bail in H;
                        cbn [gevals nth_error length Nat.eqb] in H)).
      destruct (prim_sem (PBin OEq) [a; GI (fst p')]) as [[| [] | | | | | | | | |]|] eqn:E2; try discriminate.
      apply GirFuseGroup.eq_z in E2. subst a.
      repeat (progress (rewrite ?geval_if, ?geval_prim, ?GirFuseGroup.geval_proj, ?geval_var, ?geval_bail in H;
                        cbn [gevals nth_error length Nat.eqb] in H)).
      destruct (prim_sem (PBin OLt) [b; GI (snd p')]) as [[| [] | | | | | | | | |]|] eqn:E3; try discriminate.
      destruct (lt_int _ _ E3) as [n [y [-> [Ey L]]]]. injection Ey as <-.
      try (rewrite geval_var in H; cbn [nth_error] in H). injection H as <-.
      exists (fst p', n). split; [reflexivity |]. split; [reflexivity |]. right. cbn [fst snd]. auto.
  Qed.

  Lemma slast_inv : forall rho w, geval G rho (slast gT) = Some w ->
    exists p, 1 <= length t /\ nth_error t (length t - 1) = Some w /\ w = mkrow p.
  Proof.
    intros rho w H. unfold slast in H. rewrite GirFuseGroup.geval_let in H.
    destruct t as [|r0 t'] eqn:Et.
    - exfalso. unfold tget in H. rewrite geval_prim in H. cbn [gevals] in H. rewrite geval_prim in H. cbn [gevals] in H.
      rewrite (tlen_eval G rho gT tg [] Hc Ht R) in H. cbn [geval length Z.of_nat] in H. rewrite Hc in H.
      rewrite sub_sem in H. cbn in H. destruct tg; cbn in Ht; try discriminate; injection Ht as ->; cbn in H; discriminate.
    - rewrite <- Et in *. assert (L1 : 1 <= length t) by (rewrite Et; cbn; lia).
      assert (Ei : geval G rho (XPrim (PBin OSub) [tlen gT; XConst (GI 1)]) = Some (GI (Z.of_nat (length t - 1)))).
      { rewrite geval_prim. cbn [gevals]. rewrite (tlen_eval G rho gT tg t Hc Ht R), geval_const, sub_sem.
        replace (Z.of_nat (length t) - 1)%Z with (Z.of_nat (length t - 1)) by lia.
        rewrite (in_range_mid 0 _ (Z.of_nat (length t))); [reflexivity | lia | reflexivity | exact R]. }
      rewrite (tget_eval G rho gT tg t _ _ Hc Ht Ei) in H.
      destruct (nth_error t (length t - 1)) as [r|] eqn:Er; [| discriminate].
      destruct r as [| | | | l | | | | | |];
        try (unfold cf_isint in H; rewrite geval_if, geval_prim in H; cbn [gevals] in H; rewrite GirFuseGroup.geval_proj, geval_var in H;
             cbn [nth_error] in H; discriminate).
      destruct l as [|a [|b [|? ?]]];
        try (unfold cf_isint in H; rewrite geval_if, geval_prim in H; cbn [gevals] in H; rewrite GirFuseGroup.geval_proj, geval_var in H;
             cbn [nth_error length Nat.eqb] in H; discriminate).
      unfold cf_isint in H.
      repeat (progress (rewrite ?geval_if, ?geval_prim, ?GirFuseGroup.geval_proj, ?geval_var, ?geval_bail in H;
                        cbn [gevals nth_error length Nat.eqb] in H)).
      destruct (prim_sem (PBin OLe) [a; a]) as [[| [] | | | | | | | | |]|] eqn:E1; try discriminate.
      destruct (le_int _ E1) as [x ->].
      repeat (progress (rewrite ?geval_if, ?geval_prim, ?GirFuseGroup.geval_proj, ?geval_var, ?geval_bail in H;
                        cbn [gevals nth_error length Nat.eqb] in H)).
      destruct (prim_sem (PBin OLe) [b; b]) as [[| [] | | | | | | | | |]|] eqn:E2; try discriminate.
      destruct (le_int _ E2) as [n ->]. try (rewrite geval_var in H; cbn [nth_error] in H). injection H as <-.
      exists (x, n). auto.
  Qed.

  (** The rows from [length t - 1 - k] on, after [k] steps. *)
  Lemma strict_steps : forall rho p0, nth_error t (length t - 1) = Some (mkrow p0) ->
    forall k acc, k <= length t - 1 ->
    fold_right (istep G rho (sstep gT)) (Some (mkrow p0)) (seq (length t - 1 - k) k) = Some acc ->
    exists p zs, acc = mkrow p /\ skipn (length t - 1 - k) t = map mkrow (p :: zs) /\ StronglySorted zlt (p :: zs).
  Proof.
    intros rho p0 E0. induction k as [|k IH]; intros acc Hk H.
    - cbn in H. injection H as <-. exists p0, []. split; [reflexivity |]. rewrite Nat.sub_0_r.
      rewrite (skipn_nth t _ _ E0). replace (S (length t - 1)) with (length t) by (assert (length t <> 0) by (intros Z; rewrite Z in E0; destruct t; discriminate); lia).
      rewrite skipn_all. split; [reflexivity | repeat constructor].
    - replace (seq (length t - 1 - S k) (S k)) with ((length t - 1 - S k) :: seq (length t - 1 - k) k) in H
        by (cbn [seq]; f_equal; f_equal; lia).
      cbn [fold_right] in H. unfold istep at 1 in H.
      destruct (fold_right (istep G rho (sstep gT)) (Some (mkrow p0)) (seq (length t - 1 - k) k)) as [acc'|] eqn:E; [| discriminate].
      destruct (IH acc' ltac:(lia) eq_refl) as [p' [zs [-> [Es Hs]]]].
      destruct (sstep_inv _ p' rho acc H) as [p [En [-> L]]].
      exists p, (p' :: zs). split; [reflexivity |].
      rewrite (skipn_nth t _ _ En). replace (S (length t - 1 - S k)) with (length t - 1 - k) by lia. rewrite Es.
      split; [reflexivity |]. constructor; [exact Hs |]. constructor; [exact L |].
      inversion Hs as [|? ? _ F]; subst. apply (Forall_impl _ (fun a Ha => zlt_trans p p' a L Ha) F).
  Qed.

  Lemma strict_ok : forall rho w, geval G rho (strictx gT) = Some w ->
    exists zs, t = map mkrow zs /\ StronglySorted zlt zs.
  Proof.
    intros rho w H. unfold strictx in H. rewrite geval_if, geval_prim in H. cbn [gevals] in H.
    rewrite (tlen_eval G rho gT tg t Hc Ht R), geval_const in H.
    destruct t as [|r0 t'] eqn:Et; [exists []; split; [reflexivity | constructor] |].
    rewrite <- Et in *. assert (L1 : 1 <= length t) by (rewrite Et; cbn; lia).
    assert (Ne : prim_sem (PBin OEq) [GI (Z.of_nat (length t)); GI 0] = Some (GB false)).
    { cbn. unfold value_eqb. destruct (value_eq_dec (VInt (Z.of_nat (length t))) (VInt 0)) as [E | N]; [| reflexivity].
      injection E as E. lia. }
    rewrite Ne in H. rewrite GirFuseGroup.geval_let in H.
    destruct (geval G rho (XRange (XConst (GI 0)) (XPrim (PBin OSub) [tlen gT; XConst (GI 1)]) (slast gT) (sstep gT))) as [acc|] eqn:E;
      [| discriminate].
    rewrite geval_range, geval_const in E.
    assert (Ei : geval G rho (XPrim (PBin OSub) [tlen gT; XConst (GI 1)]) = Some (GI (Z.of_nat (length t - 1)))).
    { rewrite geval_prim. cbn [gevals]. rewrite (tlen_eval G rho gT tg t Hc Ht R), geval_const, sub_sem.
      replace (Z.of_nat (length t) - 1)%Z with (Z.of_nat (length t - 1)) by lia.
      rewrite (in_range_mid 0 _ (Z.of_nat (length t))); [reflexivity | lia | reflexivity | exact R]. }
    rewrite Ei in E.
    destruct (geval G rho (slast gT)) as [w0|] eqn:E0; [| discriminate].
    destruct (slast_inv rho w0 E0) as [p0 [_ [En ->]]].
    rewrite Z.sub_0_r, Nat2Z.id, (range_seq G rho (sstep gT) (length t - 1) (mkrow p0) (length t - 1) (le_n _)) in E.
    destruct (strict_steps rho p0 En (length t - 1) acc (le_n _)) as [p [zs [_ [Es S]]]].
    { rewrite Nat.sub_diag. rewrite Nat.sub_diag in E. exact E. }
    rewrite Nat.sub_diag in Es. cbn [skipn] in Es. exists (p :: zs). split; [exact Es | exact S].
  Qed.
End Table.

(** ** Groups of a sorted table *)

Lemma ss_nth_z : forall {A} (Rr : A -> A -> Prop) l, StronglySorted Rr l ->
  forall i j x y, i < j -> nth_error l i = Some x -> nth_error l j = Some y -> Rr x y.
Proof.
  intros A Rr l S. induction S as [| a l S IH F]; intros i j x y Hij Hi Hj; [destruct i; discriminate |].
  destruct i as [|i]; destruct j as [|j]; try lia; cbn in Hi, Hj.
  - injection Hi as <-. rewrite Forall_forall in F. apply F. eapply nth_error_In; eauto.
  - apply (IH i j); auto; lia.
Qed.

Lemma zs_mono : forall zs, StronglySorted zlt zs -> forall i j p q, i <= j ->
  nth_error zs i = Some p -> nth_error zs j = Some q -> (fst p <= fst q)%Z.
Proof.
  intros zs S i j p q Hij Hi Hj. destruct (Nat.eq_dec i j) as [-> | N].
  - rewrite Hi in Hj. injection Hj as <-. lia.
  - pose proof (ss_nth_z zlt zs S i j p q ltac:(lia) Hi Hj) as L. unfold zlt in L. lia.
Qed.

(** A run of rows of one key in front of rows of other keys is a group. *)
Lemma zgroups_app : forall k g rest, g <> [] -> Forall (fun p => fst p = k) g ->
  (forall q rest', rest = q :: rest' -> fst q <> k) ->
  zgroups (g ++ rest) = (k, map snd g) :: zgroups rest.
Proof.
  intros k. induction g as [|p g IH]; intros rest Ng F Hr; [congruence |].
  inversion F as [|? ? Hp F']; subst. cbn [app]. rewrite zgroups_cons.
  destruct g as [|p' g'].
  - cbn [app map]. destruct rest as [|q rest'].
    + reflexivity.
    + destruct (zgroups_hd q rest') as [vs [r E]]. rewrite E. cbn [zstep].
      destruct (Z.eqb_spec (fst q) (fst p)) as [E' | N]; [exfalso; exact (Hr q rest' eq_refl E') | reflexivity].
  - rewrite (IH rest ltac:(discriminate) F' Hr). cbn [zstep map]. rewrite Z.eqb_refl. reflexivity.
Qed.

Lemma row_cmp_z : forall a b, zlt a b -> row_cmp (mkrow a) (mkrow b) = Lt.
Proof.
  intros [k n] [k' n'] H. unfold zlt in H. cbn [fst snd] in H.
  unfold row_cmp, mkrow, decs. cbn [fst snd map dec all_some vals_cmp value_cmp].
  destruct H as [H | [-> H]].
  - apply Z.compare_lt_iff in H. rewrite H. reflexivity.
  - rewrite Z.compare_refl. apply Z.compare_lt_iff in H. rewrite H. reflexivity.
Qed.

Lemma edges_ok_z : forall zs, in_range (Z.of_nat (length zs)) = true -> StronglySorted zlt zs ->
  cl_edges_ok (map mkrow zs) = true.
Proof.
  intros zs R S. unfold cl_edges_ok. rewrite length_map, R. cbn [andb].
  apply andb_true_iff. split; [| exact (gsorted_map zlt mkrow row_cmp row_cmp_z zs S)].
  apply forallb_forall. intros x Hx. apply in_map_iff in Hx as [p [<- _]]. reflexivity.
Qed.

Lemma fb_z : forall k p, first_below false (GI k) (mkrow p) = Z.ltb (fst p) k.
Proof. intros k p. reflexivity. Qed.

(** ** The loop over the groups *)

Fixpoint mapo {A B} (f : A -> option B) (l : list A) : option (list B) :=
  match l with
  | [] => Some []
  | x :: r => match f x, mapo f r with Some y, Some ys => Some (y :: ys) | _, _ => None end
  end.

Section Loop.
  Variables (G : list gv) (gT : nat) (tg : gv) (zs : list (Z * Z)).
  Variables (a0 a1 a2 : gv) (ps : list rpiece) (z1 z2 : Z).
  Hypotheses (Hc : nth_error G gT = Some tg) (Ht : tab_rows tg = Some (map mkrow zs)).
  Hypothesis R : in_range (Z.of_nat (length zs)) = true.
  Hypothesis Sz : StronglySorted zlt zs.
  Hypothesis Hz1 : (int_min <= z1 + 1)%Z.

  (** A group's row. *)
  Definition resp (g : Z * list Z) : option gv :=
    match vcnt z1 (map GI (snd g)), vsum z2 (map GI (snd g)) with
    | Some c, Some s =>
        match prim_sem (PAppend ps) [a0; c; s] with Some str => Some (GT [GI (fst g); a1; a2; str]) | None => None end
    | _, _ => None
    end.

  Let nrange : forall j, j <= length zs -> in_range (Z.of_nat j) = true.
  Proof. intros j Hj. apply (in_range_mid 0 _ (Z.of_nat (length zs))); [lia | reflexivity | exact R]. Qed.

  Lemma tgetz : forall rho e j, geval G rho e = Some (GI (Z.of_nat j)) ->
    geval G rho (tget gT e) = option_map mkrow (nth_error zs j).
  Proof. intros rho e j He. rewrite (tget_eval G rho gT tg _ e j Hc Ht He). apply nth_error_map. Qed.

  (** The sum of rows [lo .. lo + m - 1]. *)
  Lemma sum_eval : forall rho m lo, lo + m <= length zs ->
    fold_right (istep G rho (c2sumb gT)) (Some (GI z2)) (seq lo m) =
    vsum z2 (map GI (map snd (firstn m (skipn lo zs)))).
  Proof.
    intros rho. induction m as [|m IH]; intros lo Hl; [reflexivity |].
    cbn [seq fold_right]. rewrite (IH (S lo) ltac:(lia)).
    destruct (nth_error zs lo) as [p|] eqn:Ep; [| apply nth_error_None in Ep; lia].
    rewrite (skipn_nth zs lo p Ep). cbn [firstn map vsum].
    destruct (vsum z2 (map GI (map snd (firstn m (skipn (S lo) zs))))) as [acc|]; [| reflexivity].
    cbn [istep]. unfold c2sumb. rewrite geval_prim. cbn [gevals]. rewrite geval_var, GirFuseGroup.geval_proj.
    rewrite (tgetz (GI (Z.of_nat lo) :: acc :: rho) (XVar 0) lo eq_refl), Ep. reflexivity.
  Qed.

  (** [j] rows are left, and row [j] (if any) has another key than row [j - 1]. *)
  Definition boundary (j : nat) : Prop :=
    forall p q, 0 < j -> nth_error zs (j - 1) = Some p -> nth_error zs j = Some q -> (fst p < fst q)%Z.

  (** The last group of the first [j] rows. *)
  Lemma last_group : forall j p, 0 < j -> j <= length zs -> boundary j -> nth_error zs (j - 1) = Some p ->
    exists lo, bs_result (gbs bs_fuel (first_below false (GI (fst p))) (map mkrow zs) 0 (length (map mkrow zs)))
                 = Some (GI (Z.of_nat lo)) /\
      lo < j /\ boundary lo /\
      zgroups (skipn lo zs) = (fst p, map snd (firstn (j - lo) (skipn lo zs))) :: zgroups (skipn j zs).
  Proof.
    intros j p Hj Hl Bj Ep.
    destruct (GirFuseReach.bs_pos (map mkrow zs) (GI (fst p)) false (edges_ok_z zs R Sz)) as [lo [Er [Ll W]]].
    rewrite length_map in Ll.
    assert (Wz : forall i q, nth_error zs i = Some q -> (i < lo <-> (fst q < fst p)%Z)).
    { intros i q Eq. rewrite (W i (mkrow q)) by (rewrite nth_error_map, Eq; reflexivity). rewrite fb_z. apply Z.ltb_lt. }
    assert (Lj : lo < j).
    { destruct (Nat.lt_ge_cases lo j) as [L | L]; [exact L |]. exfalso.
      assert (A : j - 1 < lo) by lia. apply (Wz _ _ Ep) in A. lia. }
    exists lo. split; [exact Er |]. split; [exact Lj |]. split.
    - intros a q Hlo Ea Eq. pose proof (proj1 (Wz _ _ Ea) ltac:(lia)) as A1.
      assert (A2 : ~ (fst q < fst p)%Z) by (intros A; apply (Wz _ _ Eq) in A; lia). lia.
    - assert (Eg : skipn lo zs = firstn (j - lo) (skipn lo zs) ++ skipn j zs).
      { rewrite <- (firstn_skipn (j - lo) (skipn lo zs)) at 1. f_equal. rewrite skipn_skipn. f_equal. lia. }
      rewrite Eg at 1. apply zgroups_app.
      + destruct (nth_error zs lo) as [q|] eqn:Eq; [| apply nth_error_None in Eq; lia].
        rewrite (skipn_nth zs lo q Eq). replace (j - lo) with (Datatypes.S (j - lo - 1)) by lia. cbn [firstn]. discriminate.
      + apply Forall_forall. intros q Hq. apply In_nth_error in Hq as [i Ei].
        assert (Li : i < j - lo).
        { destruct (Nat.lt_ge_cases i (j - lo)) as [L | L]; [exact L |]. exfalso.
          assert (N : nth_error (firstn (j - lo) (skipn lo zs)) i = None).
          { apply nth_error_None. rewrite length_firstn. lia. }
          congruence. }
        rewrite nth_error_firstn in Ei. destruct (Nat.ltb_spec i (j - lo)) as [_ | Ln]; [| lia].
        rewrite nth_error_skipn in Ei.
        assert (A : (fst p <= fst q)%Z).
        { destruct (Z.lt_ge_cases (fst q) (fst p)) as [L | L]; [| lia]. apply (Wz _ _ Ei) in L. lia. }
        pose proof (zs_mono zs Sz (lo + i) (j - 1) q p ltac:(lia) Ei Ep). lia.
      + intros q rest' Er'. assert (Eq : nth_error zs j = Some q).
        { rewrite <- (Nat.add_0_r j), <- nth_error_skipn, Er'. reflexivity. }
        pose proof (Bj p q Hj Ep Eq). lia.
  Qed.

  Lemma body_eval : forall rho j out p lo, 0 < j -> j <= length zs -> nth_error zs (j - 1) = Some p -> lo < j ->
    bs_result (gbs bs_fuel (first_below false (GI (fst p))) (map mkrow zs) 0 (length (map mkrow zs))) = Some (GI (Z.of_nat lo)) ->
    geval G (GT [GI (Z.of_nat j); GL out] :: rho) (c2body gT a0 a1 a2 ps z1 z2) =
    match prim_sem (PBin OAdd) [GI z1; GI (Z.of_nat (j - lo))],
          vsum z2 (map GI (map snd (firstn (j - lo) (skipn lo zs)))) with
    | Some c, Some s =>
        match prim_sem (PAppend ps) [a0; c; s] with
        | Some str => Some (GT [GI (Z.of_nat lo); GL (GT [GI (fst p); a1; a2; str] :: out)])
        | None => None
        end
    | _, _ => None
    end.
  Proof.
    intros rho j out p lo Hj Hl Ep Lj Er. unfold c2body.
    rewrite GirFuseGroup.geval_let, GirFuseGroup.geval_proj, geval_var. cbn [nth_error length Nat.eqb].
    rewrite GirFuseGroup.geval_let, GirFuseGroup.geval_proj.
    assert (Ei : geval G (GI (Z.of_nat j) :: GT [GI (Z.of_nat j); GL out] :: rho) (XPrim (PBin OSub) [XVar 0; XConst (GI 1)])
                 = Some (GI (Z.of_nat (j - 1)))).
    { rewrite geval_prim. cbn [gevals]. rewrite geval_var, geval_const. cbn [nth_error]. rewrite sub_sem.
      replace (Z.of_nat j - 1)%Z with (Z.of_nat (j - 1)) by lia. rewrite (nrange (j - 1) ltac:(lia)). reflexivity. }
    rewrite (tgetz _ _ (j - 1) Ei), Ep. cbn [option_map mkrow length Nat.eqb nth_error].
    rewrite GirFuseGroup.geval_let, geval_prim. cbn [gevals]. rewrite geval_globx, geval_var. cbn [nth_error].
    rewrite Hc, prim_bsearch, Ht, Er.
    rewrite geval_tup. cbn [gevals]. rewrite geval_var. cbn [nth_error].
    rewrite GirFuseGroup.geval_cons, geval_tup. cbn [gevals]. rewrite geval_var, !geval_const. cbn [nth_error].
    rewrite geval_prim. cbn [gevals]. rewrite geval_const.
    assert (Ec : geval G (GI (Z.of_nat lo) :: GI (fst p) :: GI (Z.of_nat j) :: GT [GI (Z.of_nat j); GL out] :: rho) (c2cnt z1)
                 = prim_sem (PBin OAdd) [GI z1; GI (Z.of_nat (j - lo))]).
    { unfold c2cnt. rewrite geval_prim. cbn [gevals]. rewrite geval_const, geval_prim. cbn [gevals].
      rewrite !geval_var. cbn [nth_error]. rewrite sub_sem.
      replace (Z.of_nat j - Z.of_nat lo)%Z with (Z.of_nat (j - lo)) by lia. rewrite (nrange (j - lo) ltac:(lia)). reflexivity. }
    rewrite Ec.
    assert (Es : geval G (GI (Z.of_nat lo) :: GI (fst p) :: GI (Z.of_nat j) :: GT [GI (Z.of_nat j); GL out] :: rho) (c2sum gT z2)
                 = vsum z2 (map GI (map snd (firstn (j - lo) (skipn lo zs))))).
    { unfold c2sum. rewrite geval_range, !geval_var, geval_const. cbn [nth_error].
      replace (Z.to_nat (Z.of_nat j - Z.of_nat lo)) with (j - lo) by lia.
      rewrite (range_seq _ _ _ j (GI z2) (j - lo) ltac:(lia)). replace (j - (j - lo)) with lo by lia.
      apply sum_eval. lia. }
    rewrite Es. rewrite GirFuseGroup.geval_proj, geval_var. cbn [nth_error length Nat.eqb].
    destruct (prim_sem (PBin OAdd) [GI z1; GI (Z.of_nat (j - lo))]) as [c|]; [| reflexivity].
    destruct (vsum z2 (map GI (map snd (firstn (j - lo) (skipn lo zs))))) as [s|]; [| reflexivity].
    destruct (prim_sem (PAppend ps) [a0; c; s]); reflexivity.
  Qed.

  Lemma while_ok : forall rho f j out w, j <= length zs -> boundary j ->
    mapo resp (zgroups (skipn j zs)) = Some out ->
    while_go G rho c2cond (c2body gT a0 a1 a2 ps z1 z2) f (GT [GI (Z.of_nat j); GL out]) = Some w ->
    exists L, w = GT [GI 0; GL L] /\ mapo resp (zgroups zs) = Some L.
  Proof.
    intros rho. induction f as [|f IH]; intros j out w Hl Bj Ho H; [discriminate |].
    cbn [while_go] in H. fold (while_go G rho c2cond (c2body gT a0 a1 a2 ps z1 z2)) in H.
    assert (Ec : geval G (GT [GI (Z.of_nat j); GL out] :: rho) c2cond = Some (GB (Z.ltb 0 (Z.of_nat j)))).
    { unfold c2cond. rewrite geval_prim. cbn [gevals]. rewrite geval_const, GirFuseGroup.geval_proj, geval_var.
      cbn [nth_error length Nat.eqb]. apply lt_sem. }
    rewrite Ec in H. destruct (Z.ltb_spec 0 (Z.of_nat j)) as [Hj | Hj].
    - assert (Hj' : 0 < j) by lia.
      destruct (nth_error zs (j - 1)) as [p|] eqn:Ep; [| apply nth_error_None in Ep; lia].
      destruct (last_group j p Hj' Hl Bj Ep) as [lo [Er [Lj [Bl Eg]]]].
      rewrite (body_eval rho j out p lo Hj' Hl Ep Lj Er) in H.
      destruct (prim_sem (PBin OAdd) [GI z1; GI (Z.of_nat (j - lo))]) as [c|] eqn:Ea; [| discriminate].
      destruct (vsum z2 (map GI (map snd (firstn (j - lo) (skipn lo zs))))) as [s|] eqn:Es; [| discriminate].
      destruct (prim_sem (PAppend ps) [a0; c; s]) as [str|] eqn:Ep'; [| discriminate].
      apply (IH lo (GT [GI (fst p); a1; a2; str] :: out) w ltac:(lia) Bl); [| exact H].
      rewrite Eg. cbn [mapo]. rewrite Ho.
      assert (Er' : resp (fst p, map snd (firstn (j - lo) (skipn lo zs))) = Some (GT [GI (fst p); a1; a2; str])).
      { unfold resp. cbn [fst snd]. rewrite Es.
        rewrite add_sem in Ea. destruct (in_range (z1 + Z.of_nat (j - lo))) eqn:Rc; [| discriminate]. injection Ea as <-.
        assert (Ln : length (map GI (map snd (firstn (j - lo) (skipn lo zs)))) = j - lo).
        { rewrite !length_map, length_firstn, length_skipn. lia. }
        rewrite (vcnt_len z1 _ Hz1) by (rewrite Ln; exact Rc). rewrite Ln, Ep'. reflexivity. }
      rewrite Er'. reflexivity.
    - injection H as <-. assert (j = 0) by lia. subst j. exists out. split; [reflexivity | exact Ho].
  Qed.

  Lemma loop_ok : forall rho w, geval G rho (c2loop gT a0 a1 a2 ps z1 z2) = Some w ->
    exists L, w = GL L /\ mapo resp (zgroups zs) = Some L.
  Proof.
    intros rho w H. unfold c2loop in H. rewrite GirFuseGroup.geval_proj, geval_while' in H.
    assert (El : forall r, geval G r (tlen gT) = Some (GI (Z.of_nat (length zs)))).
    { intros r. rewrite (tlen_eval G r gT tg _ Hc Ht) by (rewrite length_map; exact R). rewrite length_map. reflexivity. }
    rewrite geval_prim in H. cbn [gevals] in H. rewrite El, geval_const, add_sem in H.
    destruct (in_range (Z.of_nat (length zs) + 1)); [| discriminate].
    rewrite geval_tup in H. cbn [gevals] in H. rewrite El, geval_nil in H.
    destruct (while_go G rho c2cond (c2body gT a0 a1 a2 ps z1 z2) (Z.to_nat (Z.of_nat (length zs) + 1))
                (GT [GI (Z.of_nat (length zs)); GL []])) as [st|] eqn:E; [| discriminate].
    assert (B0 : boundary (length zs)).
    { intros p q _ _ Eq. exfalso. assert (N : nth_error zs (length zs) = None) by (apply nth_error_None; lia). congruence. }
    assert (M0 : mapo resp (zgroups (skipn (length zs) zs)) = Some []) by (rewrite skipn_all; reflexivity).
    destruct (while_ok rho _ (length zs) [] st (le_n _) B0 M0 E) as [L [-> EL]].
    cbn [length Nat.eqb nth_error] in H. injection H as <-. exists L. auto.
  Qed.

  (** The reader over the view's rows returns the same list. *)
  Lemma out_eq : forall G' gs L, mapo resp gs = Some L ->
    fold_right (rowstep G' (crow a0 a1 a2 ps z1 z2)) (Some (GL [])) (map grow gs) = Some (GL L).
  Proof.
    intros G'. induction gs as [|g gs IH]; intros L H.
    - cbn in H. injection H as <-. reflexivity.
    - cbn [mapo] in H. destruct (resp g) as [r|] eqn:Er; [| discriminate].
      destruct (mapo resp gs) as [rs|] eqn:Em; [| discriminate]. injection H as <-.
      cbn [map fold_right]. rewrite (IH rs eq_refl). cbn [rowstep]. unfold resp in Er.
      destruct (vcnt z1 (map GI (snd g))) as [c|] eqn:Hc'; [| discriminate].
      destruct (vsum z2 (map GI (snd g))) as [s|] eqn:Hs; [| discriminate].
      destruct (prim_sem (PAppend ps) [a0; c; s]) as [str|] eqn:Ep; [| discriminate]. injection Er as <-.
      unfold rowf, grow.
      unfold crow, cntF, sumF.
      rewrite GirFuseGroup.geval_cons, geval_tup. cbn [gevals]. rewrite geval_prim. cbn [gevals].
      rewrite !geval_foldr, !geval_var, !geval_const. cbn [nth_error]. rewrite cnt_fold, sum_fold, Hc', Hs, Ep. reflexivity.
  Qed.
End Loop.

(** ** The view's rows *)

Lemma pairs_fold : forall G zs,
  fold_right (rowstep G cpair) (Some (GL [])) (map mkrow zs) = Some (GL (map mkpair zs)).
Proof.
  intros G. induction zs as [|[k n] zs IH]; [reflexivity |].
  cbn [map fold_right]. rewrite IH. reflexivity.
Qed.

Lemma kok_pairs : forall zs, Forall (kok 1) (map mkpair zs).
Proof.
  intros zs. apply Forall_forall. intros p Hp. apply in_map_iff in Hp as [[k n] [<- _]].
  exists [GI k], (GI n), [VInt k]. auto.
Qed.

Lemma dp_eval : forall G rho m1 m2 g9 ts t gT tg zs,
  geval G rho (chk9 g9) = Some (GB true) -> nth_error G gT = Some tg -> tab_rows tg = Some (map mkrow zs) ->
  in_range (Z.of_nat (length zs)) = true -> StronglySorted zlt zs ->
  geval G rho (itm m1 m2 g9 ts t (cpairs gT)) = Some (GA (map grow (zgroups zs))).
Proof.
  intros G rho m1 m2 g9 ts t gT tg zs C9 Hc Ht R S. unfold itm.
  assert (EP : forall r, geval G r (XWith [XNil] (cpairs gT)) = Some (GL (map mkpair zs))).
  { intros r. change (XWith [XNil] (cpairs gT)) with (r1g gT cpair).
    rewrite (r1g_fold G r gT cpair tg _ Hc Ht), length_map, R. apply pairs_fold. }
  pose proof (kok_pairs zs) as KS. destruct (gfold_ok 1 _ KS) as [GS _].
  assert (ER : map rowg (GirProof.gfold (map mkpair zs)) = map grow (zgroups zs)).
  { rewrite gfold_z, map_map. apply map_ext. intros [k vs]. reflexivity. }
  assert (CP : geval G rho (XWith [XNil] (XFoldR (XFoldR (XFoldR (XPrim (PSortPairs ts t) [XWith [XNil] (cpairs gT)]) XNil gbody)
                 XNil (mbody 1)) (XVar 0) (XCons (XVar 0) (XVar 1)))) = Some (GL (map grow (zgroups zs)))).
  { rewrite geval_with. change (gevals G rho [XNil]) with (Some [GL []]). cbv beta iota.
    rewrite !geval_foldr. rewrite (prim1_eval _ _ _ _ (GL (map mkpair zs)) (EP _)).
    cbn [prim_sem]. unfold sort_dedup. rewrite (gsorted_map zlt mkpair pair_cmp pair_cmp_z zs S).
    rewrite geval_nil. cbv beta iota.
    rewrite (gc_ok G [GL []] 1 _ KS). cbv beta iota.
    rewrite (mb_ok G [GL []] 1 _ GS). cbn [geval nth_error]. rewrite ER. exact (copy_ok G [GL []] _). }
  rewrite (prim1_eval G rho PArr _ (GL (map grow (zgroups zs)))); [reflexivity |].
  rewrite (prim2_eval G rho (PMergeRows m1) _ _ (GL []) (GL (map grow (zgroups zs)))); [reflexivity | apply (g9_empty G rho g9 C9) |].
  rewrite (prim1_eval G rho (PSortRows m2) _ _ CP). cbn [prim_sem]. unfold sort_dedup.
  rewrite (gsorted_map klt grow row_cmp row_cmp_g _ (zgroups_sorted zs S)). reflexivity.
Qed.

(** Where the check and the loop return, the view has rows and the reader
    returns the same list over them. *)
Lemma fast_list : forall G rho rho2 m1 m2 g9 ts t gT a0 a1 a2 ps z1 z2 w L, (int_min <= z1 + 1)%Z ->
  geval G rho (chk9 g9) = Some (GB true) ->
  geval G rho (strictx gT) = Some w ->
  geval G rho2 (c2loop gT a0 a1 a2 ps z1 z2) = Some L ->
  exists R0 L0, L = GL L0 /\ geval G rho (itm m1 m2 g9 ts t (cpairs gT)) = Some (GA R0) /\
    forall rho', geval (G ++ [GA R0]) rho' (r1g (length G) (crow a0 a1 a2 ps z1 z2)) = Some (GL L0).
Proof.
  intros G rho rho2 m1 m2 g9 ts t gT a0 a1 a2 ps z1 z2 w L Hz C9 Hs Hl.
  assert (Tb : exists tg tr, nth_error G gT = Some tg /\ tab_rows tg = Some tr /\ in_range (Z.of_nat (length tr)) = true).
  { unfold strictx in Hs. rewrite geval_if, geval_prim in Hs. cbn [gevals] in Hs.
    unfold tlen in Hs. rewrite geval_prim in Hs. cbn [gevals geval] in Hs.
    destruct (nth_error G gT) as [tg|]; [| discriminate]. exists tg.
    destruct tg; cbn [prim_sem] in Hs; try discriminate;
      match type of Hs with context [in_range ?x] => destruct (in_range x) eqn:Rr; [| discriminate] end;
      (eexists; split; [reflexivity | split; [reflexivity | exact Rr]]). }
  destruct Tb as [tg [tr [Hc [Ht R]]]].
  destruct (strict_ok G gT tg tr Hc Ht R rho w Hs) as [zs [-> S]]. rewrite length_map in R.
  destruct (loop_ok G gT tg zs a0 a1 a2 ps z1 z2 Hc Ht R S Hz rho2 L Hl) as [L0 [-> EL]].
  exists (map grow (zgroups zs)), L0. split; [reflexivity |].
  split; [exact (dp_eval G rho m1 m2 g9 ts t gT tg zs C9 Hc Ht R S) |].
  intros rho'. rewrite (r1g_fold (G ++ [GA (map grow (zgroups zs))]) rho' (length G) _ (GA (map grow (zgroups zs))) _
                          (glob_last _ _) eq_refl).
  assert (R' : in_range (Z.of_nat (length (map grow (zgroups zs)))) = true).
  { rewrite length_map. pose proof (zgroups_len zs) as Lz.
    apply (in_range_mid 0 _ (Z.of_nat (length zs))); [lia | reflexivity | exact R]. }
  rewrite R'. exact (out_eq a0 a1 a2 ps z1 z2 _ _ L0 EL).
Qed.

(** ** The definition rewritten *)

(** The reader's parameters (untrusted: [teq2] checks the template). *)
Definition cpar (b : ge) : option (list ty * list ty * nat * gv * gv * gv * list rpiece * Z * Z) :=
  match b with
  | XPrim PArr [XPrim (PMergeRows l1) [XPrim PToList [XGlob g12]; XPrim (PSortRows l2) [XWith _ (XRange _ _ _
      (XLet _ (XLet _ (XLet _ (XWith _ (XCons (XTup [_; XConst a1; XConst a2;
         XPrim (PAppend ps) [XConst a0; XFoldR _ (XConst (GI z1)) _; XFoldR _ (XConst (GI z2)) _]]) _))))))]]] =>
      Some (l1, l2, g12, a0, a1, a2, ps, z1, z2)
  | _ => None
  end.

(** The table the pairs are read from (untrusted likewise). *)
Definition ctab (pc : ge) : option nat :=
  match pc with XRange _ (XPrim PLen [XGlob gT]) _ _ => Some gT | _ => None end.

Definition crw (c : nat) (e : ge) : option ge :=
  match e with
  | XGLet dp b =>
      match ip2 dp, cpar b with
      | Some (m1, m2, g9, ts, t, pc, gb, mb), Some (l1, l2, g12, a0, a1, a2, ps, z1, z2) =>
          match ctab pc with
          | Some gT =>
              if peq gb gbody && peq mb (mbody 1) && teq2 pc (cpairs gT) && Nat.ltb g12 c && Z.leb int_min (z1 + 1) &&
                 teq2 b (linet l1 l2 g12 c (crow a0 a1 a2 ps z1 z2)) then
                Some (XIf (chk9 g9) (cfast l1 l2 g12 gT a0 a1 a2 ps z1 z2) e)
              else None
          | None => None
          end
      | _, _ => None
      end
  | _ => None
  end.

Theorem crw_ok : forall c e e', crw c e = Some e' -> forall G rho v, length G = c -> geval G rho e' = Some v -> geval G rho e = Some v.
Proof.
  intros c e e' B G rho v Lc H. unfold crw in B.
  destruct e as [ i | i | c0 | a0 b0 | es b0 | c0 a0 b0 | es | n i a0 | a0 | a0 | a0 l r | | h t | l i b0 | lo hi i b0
                | n s c0 b0 | dp b | l n c0 | p es | ]; try discriminate.
  destruct (ip2 dp) as [[[[[[[[m1 m2] g9] ts] t] pc] gb] mb]|] eqn:Ip; [| discriminate].
  destruct (cpar b) as [[[[[[[[[l1 l2] g12] a0] a1] a2] ps] z1] z2]|]; [| discriminate].
  destruct (ctab pc) as [gT|]; [| discriminate].
  destruct (peq gb gbody && peq mb (mbody 1) && teq2 pc (cpairs gT) && Nat.ltb g12 c && Z.leb int_min (z1 + 1) &&
            teq2 b (linet l1 l2 g12 c (crow a0 a1 a2 ps z1 z2))) eqn:C; [| discriminate].
  injection B as <-.
  repeat rewrite andb_true_iff in C. destruct C as [[[[[Cg Cm] Cp] L12] Hz] T].
  apply peq_ok in Cg, Cm. subst gb mb. apply ip2_ok in Ip. apply teq2_ok in Cp, T. subst pc.
  apply Nat.ltb_lt in L12. apply Z.leb_le in Hz. subst c.
  rewrite geval_if in H.
  destruct (geval G rho (chk9 g9)) as [[| [] | | | | | | | | |]|] eqn:C9; try discriminate; [| exact H].
  rewrite Ip, T. unfold cfast in H. rewrite GirFuseGroup.geval_let in H.
  destruct (geval G rho (strictx gT)) as [w|] eqn:Es; [| discriminate].
  rewrite geval_prim in H. cbn [gevals] in H. rewrite geval_prim in H. cbn [gevals] in H.
  destruct (geval G (w :: rho) (XPrim PToList [XGlob g12])) as [a|] eqn:E12; [| discriminate].
  rewrite geval_prim in H. cbn [gevals] in H.
  destruct (geval G (w :: rho) (c2loop gT a0 a1 a2 ps z1 z2)) as [L|] eqn:EF; [| discriminate].
  destruct (fast_list G rho (w :: rho) m1 m2 g9 ts t gT a0 a1 a2 ps z1 z2 w L Hz C9 Es EF) as [R0 [L0 [-> [ED ER]]]].
  unfold itm in ED. rewrite geval_glet, ED. unfold linet.
  rewrite geval_prim. cbn [gevals]. rewrite geval_prim. cbn [gevals].
  assert (E12' : geval (G ++ [GA R0]) rho (XPrim PToList [XGlob g12]) = Some a).
  { rewrite geval_prim in E12 |- *. cbn [gevals geval] in E12 |- *. rewrite nth_error_app1 by exact L12. exact E12. }
  rewrite E12'. rewrite geval_prim. cbn [gevals]. rewrite (ER rho). exact H.
Qed.

Print Assumptions crw_ok.

(** ** The pass *)

Fixpoint cdefs (c : nat) (ds : list ge) : list ge :=
  match ds with
  | [] => []
  | d :: r => match crw c d with Some d' => d' | None => d end :: cdefs (S c) r
  end.

Lemma cdefs_ok : forall ds c G G', length G = c -> run_defs G (cdefs c ds) = Some G' -> run_defs G ds = Some G'.
Proof.
  induction ds as [|d ds IH]; intros c G G' L H; [exact H |]. cbn [cdefs run_defs] in H |- *.
  destruct (crw c d) as [d'|] eqn:R.
  - destruct (geval G [] d') as [v|] eqn:E; [| discriminate]. rewrite (crw_ok c d d' R G [] v L E).
    apply (IH (S c) (G ++ [v])); [rewrite length_app, L; cbn; lia | exact H].
  - destruct (geval G [] d) as [v|] eqn:E; [| discriminate].
    apply (IH (S c) (G ++ [v])); [rewrite length_app, L; cbn; lia | exact H].
Qed.

Definition count_prog (ni : nat) (p : gprog) : gprog := mk_gprog (cdefs ni (gp_defs p)) (gp_main p).

Theorem count_prog_ok : forall p inputs v, run_prog (count_prog (length inputs) p) inputs = Some v -> run_prog p inputs = Some v.
Proof.
  intros [ds m] inputs v H. unfold run_prog, count_prog in *. cbn [gp_defs gp_main] in *.
  destruct (run_defs inputs (cdefs (length inputs) ds)) as [G|] eqn:E; [| discriminate].
  rewrite (cdefs_ok ds (length inputs) inputs G eq_refl E). exact H.
Qed.

(** The whole pass for a step program of [ni] inputs: the stages of
    [GirFuseLines.fuse_lines] with this rewrite before the group points
    (which would otherwise rewrite the view's group code): [fuse_lines_count]
    ([OL_WASM_FUSE=ct]); then the reach pass ([GirFuseReach.reach_prog]):
    [fuse_count], what [OL_WASM_FUSE=rc] compiles. *)
Definition fuse_lines_count (ni : nat) (p : gprog) : gprog :=
  GirFuseTab.tab_prog (gz_prog (GirFuseLines.lines_prog true ni
    (count_prog ni (fold_prog ni (resp_prog ni (view_prog ni (fuse_prog p))))))).

Theorem fuse_lines_count_ok : forall p inputs v,
  run_prog (fuse_lines_count (length inputs) p) inputs = Some v -> run_prog p inputs = Some v.
Proof.
  intros p inputs v H.
  apply fuse_prog_ok, view_prog_ok, resp_prog_ok, fold_prog_ok, count_prog_ok, (GirFuseLines.lines_prog_ok true),
    gz_prog_ok, GirFuseTab.tab_prog_ok, H.
Qed.

Definition fuse_count (ni : nat) (p : gprog) : gprog := GirFuseReach.reach_prog ni (fuse_lines_count ni p).

Theorem fuse_count_ok : forall p inputs v, run_prog (fuse_count (length inputs) p) inputs = Some v -> run_prog p inputs = Some v.
Proof. intros p inputs v H. apply fuse_lines_count_ok, GirFuseReach.reach_prog_ok, H. Qed.

Corollary fuse_lines_count_step_ok : forall p ins tabs r,
  GirGen.ir_step_ref (fuse_lines_count (length ins + length tabs) p) ins tabs = Some r -> GirGen.ir_step_ref p ins tabs = Some r.
Proof.
  intros p ins tabs r H. unfold GirGen.ir_step_ref in *.
  assert (L : length ins + length tabs = length (map raw_rows ins ++ tabs)) by (rewrite length_app, length_map; reflexivity).
  rewrite L in H. destruct (run_prog (fuse_lines_count _ p) _) as [v|] eqn:E; [| discriminate].
  rewrite (fuse_lines_count_ok _ _ _ E). exact H.
Qed.

Corollary fuse_count_step_ok : forall p ins tabs r,
  GirGen.ir_step_ref (fuse_count (length ins + length tabs) p) ins tabs = Some r -> GirGen.ir_step_ref p ins tabs = Some r.
Proof.
  intros p ins tabs r H. unfold GirGen.ir_step_ref in *.
  assert (L : length ins + length tabs = length (map raw_rows ins ++ tabs)) by (rewrite length_app, length_map; reflexivity).
  rewrite L in H. destruct (run_prog (fuse_count _ p) _) as [v|] eqn:E; [| discriminate].
  rewrite (fuse_count_ok _ _ _ E). exact H.
Qed.

Print Assumptions count_prog_ok.
Print Assumptions fuse_lines_count_step_ok.
Print Assumptions fuse_count_ok.
Print Assumptions fuse_count_step_ok.
