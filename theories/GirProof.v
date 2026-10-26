(** * Correctness of the code generator

    The generated code computes the reference: compiled rule bodies compute
    [Plan.gexec] over a table source ([cg_plan_ok]), rules their outputs,
    strata the databases [run_strata] reaches, and a generated program the
    next state and outputs of [tick] ([gen_run_spec]). *)

From Stdlib Require Import ZArith String List Bool Lia Sorting.Sorted Permutation.
From OC Require Import Types Order Expr Rules Safety Plan Gir GirFacts GirGen.
Import ListNotations.

Definition decR (g : gv) (v : value) : Prop := dec g = Some v.

(** The arguments a native row stands for. *)
Definition row_args (g : gv) : option (list value) := match g with GT l => decs l | _ => None end.

(** The facts of one relation, in the database's order. *)
Definition slice (d : db) (r : rel) : db := filter (fun f => String.eqb (fst f) r) d.

(** A table stands for a relation's facts: its rows, in order, are their
    arguments. *)
Definition trep (d : db) (r : rel) (g : gv) : Prop :=
  exists gs, g = GA gs /\ all_some (map row_args gs) = Some (map snd (slice d r)).

Definition tabs_ok (G : list gv) (C : cctx) (d : db) : Prop :=
  forall r T, tabof C r = Some T -> exists g, nth_error G T = Some g /\ trep d r g.

(** The candidate source the generated loops implement: a relation's facts,
    or those with a given first column. *)
Definition first_is (v : value) (f : fact) : bool :=
  match snd f with w :: _ => value_eqb w v | [] => false end.

Definition tsrc (d : db) : source := fun r kvs =>
  match kvs with
  | [(O, v)] => filter (fun f => String.eqb (fst f) r && first_is v f) d
  | _ => slice d r
  end.

Lemma value_eqb_true : forall a b, value_eqb a b = true <-> a = b.
Proof.
  intros a b. unfold value_eqb. destruct (value_eq_dec a b); split; congruence.
Qed.

Lemma value_eqb_sym : forall a b, value_eqb a b = value_eqb b a.
Proof.
  intros a b. destruct (value_eqb a b) eqn:E; symmetry.
  - apply value_eqb_true in E. subst. apply value_eqb_true. reflexivity.
  - destruct (value_eqb b a) eqn:E2; [| reflexivity]. apply value_eqb_true in E2. subst.
    rewrite (proj2 (value_eqb_true a a) eq_refl) in E. discriminate.
Qed.

Lemma tsrc_ok : forall d, source_ok (tsrc d) d.
Proof.
  intros d r kvs f. unfold tsrc, slice.
  destruct kvs as [| [[|n] v] [|kv kvs]];
    try (rewrite filter_In; split; [intros [H E]; apply String.eqb_eq in E; auto |
                                    intros H E _; split; [exact H | apply String.eqb_eq, E]]).
  rewrite filter_In. split.
  - intros [H E]. apply andb_true_iff in E as [E _]. apply String.eqb_eq in E. auto.
  - intros H E F. split; [exact H |]. apply andb_true_iff. split; [apply String.eqb_eq, E |].
    inversion F as [| ? ? Hc _]; subst. unfold col_ok in Hc. cbn in Hc. unfold first_is.
    destruct (snd f) as [|w ws]; [discriminate |]. injection Hc as ->. apply value_eqb_true. reflexivity.
Qed.

Lemma sel0_incl : forall r ks, incl (sel0 r ks) ks.
Proof.
  intros r ks x Hx. unfold sel0 in Hx. destruct (find (fun k => Nat.eqb (fst k) 0) ks) as [k|] eqn:E; [| destruct Hx].
  destruct Hx as [<- | []]. apply find_some in E. tauto.
Qed.

(** ** Loops over an index range of a table *)

Fixpoint rows_fold (G rho : list gv) (b : ge) (vi : gv) (xs : list (Z * gv)) : option gv :=
  match xs with
  | [] => Some vi
  | (i, x) :: r => match rows_fold G rho b vi r with Some acc => geval G (x :: GI i :: acc :: rho) b | None => None end
  end.

Definition irows (gs : list gv) (lo k : nat) : list (Z * gv) :=
  combine (map Z.of_nat (seq lo k)) (firstn k (skipn lo gs)).

Lemma skipn_nth : forall (gs : list gv) m, m < length gs ->
  skipn m gs = nth m gs GU :: skipn (S m) gs.
Proof.
  induction gs as [|g gs IH]; intros m Hm; [cbn in Hm; lia |].
  destruct m as [|m]; [reflexivity |]. cbn [skipn nth]. apply IH. cbn in Hm. lia.
Qed.

Lemma nth_error_nth : forall (gs : list gv) m, m < length gs -> nth_error gs m = Some (nth m gs GU).
Proof.
  induction gs as [|g gs IH]; intros m Hm; [cbn in Hm; lia |].
  destruct m as [|m]; [reflexivity |]. cbn. apply IH. cbn in Hm. lia.
Qed.

Lemma range_go_get : forall G rho T gs b vi n k, nth_error G T = Some (GA gs) -> n <= length gs -> k <= n ->
  range_go G rho (XLet (XPrim PGet [XGlob T; XVar 0]) b) (Z.of_nat n) vi k =
  rows_fold G rho b vi (irows gs (n - k) k).
Proof.
  intros G rho T gs b vi n k HT Hn. induction k as [|k IH]; intros Hk; [reflexivity |].
  cbn [range_go]. rewrite IH by lia.
  unfold irows.
  replace (seq (n - S k) (S k)) with ((n - S k) :: seq (n - k) k)
    by (cbn; f_equal; f_equal; lia).
  rewrite (skipn_nth gs (n - S k)) by lia. replace (S (n - S k)) with (n - k) by lia.
  cbn [map firstn combine rows_fold].
  destruct (rows_fold G rho b vi (combine (map Z.of_nat (seq (n - k) k)) (firstn k (skipn (n - k) gs)))) as [acc|];
    [| reflexivity].
  cbn - [prim_sem Z.of_nat Z.sub]. rewrite HT.
  replace (Z.of_nat n - Z.of_nat (S k))%Z with (Z.of_nat (n - S k)) by lia.
  cbn [prim_sem]. rewrite (proj2 (Z.leb_le 0 (Z.of_nat (n - S k)))) by lia.
  rewrite Nat2Z.id, nth_error_nth by lia. reflexivity.
Qed.

(** A loop over rows whose body adds a list of rows to the accumulator,
    for each row, adds them all, in order. *)
Lemma rows_fold_concat : forall G rho b (P : gv -> list gv -> Prop) xs acc res,
  (forall i x acc' res', In (i, x) xs -> geval G (x :: GI i :: GL acc' :: rho) b = Some res' ->
                         exists out, res' = GL (out ++ acc') /\ P x out) ->
  rows_fold G rho b (GL acc) xs = Some res ->
  exists outs, res = GL (concat outs ++ acc) /\ Forall2 P (map snd xs) outs.
Proof.
  intros G rho b P xs acc. induction xs as [|[i x] xs IH]; intros res Hb Hf; cbn in Hf.
  - injection Hf as <-. exists []. split; [reflexivity | constructor].
  - destruct (rows_fold G rho b (GL acc) xs) as [a|] eqn:Ea; [| discriminate].
    destruct (IH a (fun i' x' acc' res' Hin => Hb i' x' acc' res' (or_intror Hin)) eq_refl) as [outs [-> F]].
    destruct (Hb i x (concat outs ++ acc) res (or_introl eq_refl) Hf) as [out [-> Hp]].
    exists (out :: outs). split; [rewrite app_assoc; reflexivity | constructor; assumption].
Qed.

Lemma map_snd_combine' : forall {A B} (a : list A) (b : list B), length a = length b -> map snd (combine a b) = b.
Proof.
  intros A B a. induction a as [|x a IH]; intros [|y b] H; cbn in *; try discriminate; [reflexivity |].
  f_equal. apply IH. lia.
Qed.

Lemma irows_snd : forall gs lo k, lo + k <= length gs -> map snd (irows gs lo k) = firstn k (skipn lo gs).
Proof.
  intros gs lo k H. unfold irows. apply map_snd_combine'.
  rewrite length_map, length_seq, length_firstn, length_skipn. lia.
Qed.

(** ** Column actions *)

Lemma skipn_cons_nth : forall (l : list gv) i g r, skipn i l = g :: r -> nth_error l i = Some g /\ skipn (S i) l = r.
Proof.
  induction l as [|x l IH]; intros i g r H; [destruct i; discriminate |].
  destruct i as [|i]; cbn in H |- *; [injection H as -> ->; auto | apply IH, H].
Qed.

Lemma decs_cons : forall g r vs, decs (g :: r) = Some vs ->
  exists v vs', vs = v :: vs' /\ dec g = Some v /\ decs r = Some vs'.
Proof.
  intros g r vs H. unfold decs in H. cbn in H. destruct (dec g) as [v|]; [| discriminate].
  fold (decs r) in H. destruct (decs r) as [vs'|]; [| discriminate]. injection H as <-. eauto.
Qed.

Lemma decs_nil : forall vs, decs [] = Some vs -> vs = [].
Proof. intros vs H. injection H as <-. reflexivity. Qed.

Lemma decs_skip_cons : forall (l : list gv) i v vs, decs (skipn i l) = Some (v :: vs) ->
  exists g, nth_error l i = Some g /\ dec g = Some v /\ decs (skipn (S i) l) = Some vs.
Proof.
  intros l i v vs H. destruct (skipn i l) as [|g r] eqn:E; [discriminate |].
  destruct (skipn_cons_nth l i g r E) as [N S]. apply decs_cons in H as [v' [vs' [Hq [Dg Dr]]]].
  injection Hq as <- <-. exists g. rewrite S. auto.
Qed.

Lemma geval_if : forall G rho c a b, geval G rho (XIf c a b) =
  match geval G rho c with Some (GB true) => geval G rho a | Some (GB false) => geval G rho b | _ => None end.
Proof. reflexivity. Qed.

Lemma geval_proj : forall G rho n i a, geval G rho (XProj n i a) =
  match geval G rho a with Some (GT l) => if Nat.eqb (length l) n then nth_error l i else None | _ => None end.
Proof. reflexivity. Qed.

Lemma geval_let : forall G rho a b, geval G rho (XLet a b) =
  match geval G rho a with Some v => geval G (v :: rho) b | None => None end.
Proof. reflexivity. Qed.

(** The equality test the code makes. *)
Lemma eq_test : forall G rho a b ga gb va vb,
  geval G rho a = Some ga -> geval G rho b = Some gb -> dec ga = Some va -> dec gb = Some vb ->
  geval G rho (XPrim (PBin OEq) [a; b]) = Some (GB (value_eqb va vb)).
Proof.
  intros G rho a b ga gb va vb Ha Hb Da Db. rewrite geval_prim. cbn [gevals]. rewrite Ha, Hb.
  cbn [prim_sem]. rewrite Da, Db. reflexivity.
Qed.

Lemma nth_error_app_lt : forall {A} (l1 l2 : list A) j, j < length l1 -> nth_error (l1 ++ l2) j = nth_error l1 j.
Proof. intros. apply nth_error_app1. exact H. Qed.

Lemma nth_error_app_ge : forall {A} (l1 l2 : list A) j, length l1 <= j -> nth_error (l1 ++ l2) j = nth_error l2 (j - length l1).
Proof. intros. apply nth_error_app2. exact H. Qed.

Theorem cg_cols_ok : forall os n i nb ns off fl sc code,
  cg_cols n i nb ns off os fl sc = Some code ->
  forall G rho row bv sv0 vs res,
  nth_error rho nb = Some (GT row) -> length row = n ->
  decs (skipn i row) = Some vs -> length os = length vs ->
  length bv = nb -> (forall j, j < nb -> exists g, nth_error rho j = Some g /\ dec g = nth_error bv j) ->
  length sv0 = ns -> (forall m, m < ns -> exists g, nth_error rho (nb + off + m) = Some g /\ dec g = nth_error sv0 m) ->
  geval G rho code = Some res ->
  (exec_cols os (bv ++ sv0) vs = None /\ exists ext, geval G (ext ++ rho) (fl (nb + length ext)) = Some res) \/
  (exists ext bv', exec_cols os (bv ++ sv0) vs = Some (bv' ++ bv ++ sv0) /\ length ext = length bv' /\
     Forall2 decR ext bv' /\ geval G (ext ++ rho) (sc (nb + length ext)) = Some res).
Proof.
  induction os as [|o os IH]; intros n i nb ns off fl sc code Hc G rho row bv sv0 vs res Hrow Hn Hvs Hlen Hbl Hb Hsl Hs Hg;
    cbn [cg_cols] in Hc.
  - injection Hc as <-. destruct vs; [| discriminate]. right. exists [], [].
    rewrite PeanoNat.Nat.add_0_r. cbn. auto.
  - destruct vs as [|v vs]; [discriminate |]. cbn in Hlen. injection Hlen as Hlen.
    destruct (decs_skip_cons row i v vs Hvs) as [gc [Nc [Dc Hvs']]].
    assert (Gcol : geval G rho (XProj n i (XVar nb)) = Some gc).
    { cbn [geval]. rewrite Hrow. rewrite (proj2 (PeanoNat.Nat.eqb_eq _ _) Hn). exact Nc. }
    destruct o as [| c | j |]; cbn [exec_cols].
    + (* OSkip *) exact (IH n (S i) nb ns off fl sc code Hc G rho row bv sv0 vs res Hrow Hn Hvs' Hlen Hbl Hb Hsl Hs Hg).
    + (* OConst *)
      destruct (enc c) as [gk|] eqn:Ek; [| discriminate].
      destruct (cg_cols n (S i) nb ns off os fl sc) as [r|] eqn:Er; [| discriminate]. cbn [obind] in Hc.
      injection Hc as <-. rewrite geval_if in Hg.
      rewrite (eq_test G rho _ (XConst gk) gc gk v c Gcol eq_refl Dc (enc_dec _ _ Ek)) in Hg.
      rewrite value_eqb_sym. destruct (value_eqb v c).
      * exact (IH n (S i) nb ns off fl sc r Er G rho row bv sv0 vs res Hrow Hn Hvs' Hlen Hbl Hb Hsl Hs Hg).
      * left. split; [reflexivity |]. exists []. rewrite PeanoNat.Nat.add_0_r. exact Hg.
    + (* OSlot *)
      destruct (cg_cols n (S i) nb ns off os fl sc) as [r|] eqn:Er; [| discriminate]. cbn [obind] in Hc.
      injection Hc as <-.
      destruct (Nat.ltb j (nb + ns)) eqn:Hj.
      * apply PeanoNat.Nat.ltb_lt in Hj.
        assert (Hslot : exists g w, geval G rho (XVar (if Nat.ltb j nb then j else j + off)) = Some g /\
                                   dec g = Some w /\ nth_error (bv ++ sv0) j = Some w).
        { destruct (Nat.ltb j nb) eqn:Hjb.
          - apply PeanoNat.Nat.ltb_lt in Hjb. destruct (Hb j Hjb) as [g [Ng Dg]].
            rewrite nth_error_app_lt by lia.
            destruct (nth_error bv j) as [w|] eqn:Ew; [| apply nth_error_None in Ew; lia].
            exists g, w. auto.
          - apply PeanoNat.Nat.ltb_ge in Hjb. destruct (Hs (j - nb)) as [g [Ng Dg]]; [lia |].
            replace (nb + off + (j - nb)) with (j + off) in Ng by lia.
            rewrite nth_error_app_ge by lia. rewrite Hbl.
            destruct (nth_error sv0 (j - nb)) as [w|] eqn:Ew; [| apply nth_error_None in Ew; lia].
            exists g, w. auto. }
        destruct Hslot as [gs [w [Gs [Ds Ns]]]]. rewrite Ns.
        rewrite geval_if in Hg. rewrite (eq_test G rho _ _ gc gs v w Gcol Gs Dc Ds) in Hg.
        rewrite value_eqb_sym. destruct (value_eqb v w).
        -- exact (IH n (S i) nb ns off fl sc r Er G rho row bv sv0 vs res Hrow Hn Hvs' Hlen Hbl Hb Hsl Hs Hg).
        -- left. split; [reflexivity |]. exists []. rewrite PeanoNat.Nat.add_0_r. exact Hg.
      * apply PeanoNat.Nat.ltb_ge in Hj. left.
        rewrite (proj2 (nth_error_None (bv ++ sv0) j)) by (rewrite length_app; lia).
        split; [reflexivity |]. exists []. rewrite PeanoNat.Nat.add_0_r. exact Hg.
    + (* OBind *)
      destruct (cg_cols n (S i) (S nb) ns off os fl sc) as [r|] eqn:Er; [| discriminate]. cbn [obind] in Hc.
      injection Hc as <-. rewrite geval_let in Hg. rewrite Gcol in Hg.
      assert (Hb' : forall j, j < S nb -> exists g, nth_error (gc :: rho) j = Some g /\ dec g = nth_error (v :: bv) j).
      { intros [|j] Hj; [exists gc; auto | apply Hb; lia]. }
      assert (Hs' : forall m, m < ns -> exists g, nth_error (gc :: rho) (S nb + off + m) = Some g /\ dec g = nth_error sv0 m).
      { intros m Hm. apply Hs, Hm. }
      destruct (IH n (S i) (S nb) ns off fl sc r Er G (gc :: rho) row (v :: bv) sv0 vs res Hrow Hn Hvs' Hlen
                  (f_equal S Hbl) Hb' Hsl Hs' Hg)
        as [[Hn' [ext Hf]] | [ext [bv' [He [Hl [F Hsc]]]]]].
      * left. cbn [app] in Hn'. split; [exact Hn' |]. exists (ext ++ [gc]).
        rewrite <- app_assoc. rewrite length_app. cbn [length]. replace (nb + (length ext + 1)) with (S nb + length ext) by lia.
        exact Hf.
      * right. exists (ext ++ [gc]), (bv' ++ [v]). cbn [app] in He. split; [rewrite <- app_assoc; exact He |].
        split; [rewrite !length_app; cbn; lia |].
        split; [apply Forall2_app; [exact F | constructor; [exact Dc | constructor]] |].
        rewrite <- app_assoc. rewrite length_app. cbn [length]. replace (nb + (length ext + 1)) with (S nb + length ext) by lia.
        exact Hsc.
Qed.

(** ** Bounded loops *)

Definition while_go (G rho : list gv) (c b : ge) : nat -> gv -> option gv :=
  fix go (k : nat) (st : gv) : option gv :=
    match k with
    | O => None
    | S k' =>
        match geval G (st :: rho) c with
        | Some (GB true) => match geval G (st :: rho) b with Some st' => go k' st' | None => None end
        | Some (GB false) => Some st
        | _ => None
        end
    end.

Lemma geval_while : forall G rho n s c b, geval G rho (XWhile n s c b) =
  match geval G rho n, geval G rho s with
  | Some (GI k), Some s0 => while_go G rho c b (Z.to_nat k) s0
  | _, _ => None
  end.
Proof. reflexivity. Qed.

Lemma while_inv : forall G rho c b (Inv : gv -> Prop) k s0 sf,
  Inv s0 ->
  (forall st st', Inv st -> geval G (st :: rho) c = Some (GB true) -> geval G (st :: rho) b = Some st' -> Inv st') ->
  while_go G rho c b k s0 = Some sf ->
  Inv sf /\ geval G (sf :: rho) c = Some (GB false).
Proof.
  intros G rho c b Inv k. induction k as [|k IH]; intros s0 sf H0 Hstep Hw; cbn in Hw; [discriminate |].
  destruct (geval G (s0 :: rho) c) as [[| [|] | | | | | | | |]|] eqn:Ec; try discriminate.
  - destruct (geval G (s0 :: rho) b) as [s1|] eqn:Eb; [| discriminate].
    exact (IH s1 sf (Hstep s0 s1 H0 Ec Eb) Hstep Hw).
  - injection Hw as <-. auto.
Qed.

(** ** Binary search *)

(** Whether the search moves right past a row: its first column is below
    the key (or not above it, for the upper bound). A row with no columns
    sorts first, and counts as below. *)
Definition below (upper : bool) (kv : value) (vs : list value) : bool :=
  match vs with
  | w :: _ => match value_cmp w kv with Lt => true | Eq => upper | Gt => false end
  | [] => true
  end.

Definition vlt (a b : list value) : Prop := vals_cmp a b = Lt.

Lemma vals_cmp_trans_le : forall a b c, vals_cmp a b <> Gt -> vals_cmp b c = Lt -> vals_cmp a c = Lt.
Proof.
  intros a b c H1 H2. rewrite vals_cmp_enc in *. destruct (value_cmp (list_to_value a) (list_to_value b)) eqn:E.
  - apply value_cmp_eq in E. rewrite E. exact H2.
  - eapply value_cmp_trans; eauto.
  - congruence.
Qed.

Lemma value_cmp_le_trans : forall a b c, value_cmp a b <> Gt -> value_cmp b c <> Gt -> value_cmp a c <> Gt.
Proof.
  intros a b c H1 H2. destruct (value_cmp a b) eqn:E1.
  - apply value_cmp_eq in E1. subst. exact H2.
  - destruct (value_cmp b c) eqn:E2.
    + apply value_cmp_eq in E2. subst. rewrite E1. discriminate.
    + rewrite (value_cmp_trans _ _ _ E1 E2). discriminate.
    + congruence.
  - congruence.
Qed.

Lemma value_cmp_le_lt : forall a b c, value_cmp a b <> Gt -> value_cmp b c = Lt -> value_cmp a c = Lt.
Proof.
  intros a b c H1 H2. destruct (value_cmp a b) eqn:E1.
  - apply value_cmp_eq in E1. subst. exact H2.
  - exact (value_cmp_trans _ _ _ E1 H2).
  - congruence.
Qed.

(** In a sorted list of rows, [below] holds on a prefix. *)
Lemma below_prefix : forall upper kv (vss : list (list value)) i j vi vj,
  StronglySorted vlt vss -> i < j -> nth_error vss i = Some vi -> nth_error vss j = Some vj ->
  below upper kv vj = true -> below upper kv vi = true.
Proof.
  intros upper kv vss i j vi vj S Hij Hi Hj Hb.
  assert (Lt' : vals_cmp vi vj = Lt).
  { clear Hb. revert i j Hij Hi Hj. induction S as [| x l S IH F]; intros i j Hij Hi Hj; [destruct i; discriminate |].
    destruct i as [|i]; destruct j as [|j]; try lia; cbn in Hi, Hj.
    - injection Hi as <-. rewrite Forall_forall in F. apply F. eapply nth_error_In; eauto.
    - apply (IH i j); auto; lia. }
  destruct vi as [|u ui]; [reflexivity |]. destruct vj as [|w wj]; [cbn in Lt'; discriminate |].
  cbn [vals_cmp] in Lt'. unfold below in *.
  assert (Huw : value_cmp u w <> Gt) by (destruct (value_cmp u w); congruence).
  destruct (value_cmp w kv) eqn:Ew; try discriminate.
  - (* w = kv, upper *)
    apply value_cmp_eq in Ew. subst w. destruct (value_cmp u kv); congruence.
  - rewrite (value_cmp_le_lt u w kv Huw Ew). reflexivity.
Qed.

Lemma cmp_int_lt : forall c, Z.ltb (cmp_int c) 0 = match c with Lt => true | _ => false end.
Proof. intros []; reflexivity. Qed.

Lemma cmp_int_le : forall c, Z.leb (cmp_int c) 0 = match c with Gt => false | _ => true end.
Proof. intros []; reflexivity. Qed.

Definition bs_inv (gs : list gv) (vss : list (list value)) (upper : bool) (kv : value) (st : gv) : Prop :=
  exists lo hi, st = GT [GI lo; GI hi] /\ (0 <= lo <= hi)%Z /\ (hi <= Z.of_nat (length gs))%Z /\
    (forall i vs, nth_error vss i = Some vs -> (Z.of_nat i < lo)%Z -> below upper kv vs = true) /\
    (forall i vs, nth_error vss i = Some vs -> (hi <= Z.of_nat i)%Z -> below upper kv vs = false).

Lemma all_some_nth_error : forall {A B} (f : A -> option B) l ys i x,
  all_some (map f l) = Some ys -> nth_error l i = Some x -> exists y, f x = Some y /\ nth_error ys i = Some y.
Proof.
  intros A B f l. induction l as [|a l IH]; intros ys i x H Hi; [destruct i; discriminate |].
  cbn in H. destruct (f a) as [b|] eqn:Ea; [| discriminate].
  destruct (all_some (map f l)) as [bs|] eqn:El; [| discriminate]. injection H as <-.
  destruct i as [|i]; cbn in Hi |- *; [injection Hi as <-; eauto | eapply IH; eauto].
Qed.

Lemma all_some_length' : forall {A B} (f : A -> option B) l ys, all_some (map f l) = Some ys -> length ys = length l.
Proof. intros. rewrite (all_some_length _ _ H), length_map. reflexivity. Qed.

Lemma nth_error_Some_length' : forall {A} (l : list A) i x, nth_error l i = Some x -> i < length l.
Proof. intros A l i x H. apply nth_error_Some. congruence. Qed.

Lemma bs_step : forall G E T gs vss n upper kg kv st st',
  nth_error G T = Some (GA gs) -> all_some (map row_args gs) = Some vss -> StronglySorted vlt vss ->
  dec kg = Some kv -> bs_inv gs vss upper kv st ->
  geval G (st :: kg :: E) (XPrim (PBin OLt) [XProj 2 0 (XVar 0); XProj 2 1 (XVar 0)]) = Some (GB true) ->
  geval G (st :: kg :: E)
    (XLet (XPrim (PBin ODiv) [XPrim (PBin OAdd) [XProj 2 0 (XVar 0); XProj 2 1 (XVar 0)]; XConst (GI 2)])
       (XIf (XPrim (PBin (if upper then OLe else OLt))
               [XPrim PCmp [XProj n 0 (XPrim PGet [XGlob T; XVar 0]); XVar 2]; XConst (GI 0)])
            (XTup [XPrim (PBin OAdd) [XVar 0; XConst (GI 1)]; XProj 2 1 (XVar 1)])
            (XTup [XProj 2 0 (XVar 1); XVar 0]))) = Some st' ->
  bs_inv gs vss upper kv st'.
Proof.
  intros G E T gs vss n upper kg kv st st' HT Hv S Dk [lo [hi [-> [Hlo [Hhi [Hl Hr]]]]]] Hc Hb.
  cbn in Hc. injection Hc as Hc. apply Z.ltb_lt in Hc.
  cbn in Hb.
  destruct (in_range (lo + hi)); [| discriminate]. cbn in Hb.
  destruct (in_range ((lo + hi) / 2)) eqn:Rm; [| discriminate]. cbn in Hb.
  rewrite HT in Hb. cbn in Hb.
  assert (Hm : (lo <= (lo + hi) / 2 < hi)%Z)
    by (split; [apply Z.div_le_lower_bound | apply Z.div_lt_upper_bound]; lia).
  rewrite (proj2 (Z.leb_le 0 ((lo + hi) / 2))) in Hb by lia.
  set (m := ((lo + hi) / 2)%Z) in *.
  destruct (nth_error gs (Z.to_nat m)) as [x|] eqn:Ex; [| discriminate].
  destruct (all_some_nth_error _ _ _ _ _ Hv Ex) as [vsm [Rx Nm]].
  destruct x as [| | | | l | | | | |]; try discriminate. cbn [row_args] in Rx.
  destruct (Nat.eqb (length l) n); [| discriminate]. destruct l as [| g0 l']; [discriminate |].
  apply decs_cons in Rx as [w [ws [-> [Dw Dws]]]].
  cbn in Hb. rewrite Dw, Dk in Hb. cbn in Hb.
  assert (Hbel : forall b, (if upper then Z.leb (cmp_int (value_cmp w kv)) 0 else Z.ltb (cmp_int (value_cmp w kv)) 0) = b ->
                           below upper kv (w :: ws) = b).
  { intros b <-. unfold below. destruct upper; [rewrite cmp_int_le | rewrite cmp_int_lt];
      destruct (value_cmp w kv); reflexivity. }
  destruct upper; cbn in Hb.
  - destruct (Z.leb (cmp_int (value_cmp w kv)) 0) eqn:Et; cbn in Hb.
    + destruct (in_range (m + 1)); [| discriminate]. cbn in Hb. injection Hb as <-.
      pose proof (Hbel true eq_refl) as B.
      exists (m + 1)%Z, hi. split; [reflexivity |]. split; [lia |]. split; [lia |]. split; [| exact Hr].
      intros i vs Hi Hlt. destruct (PeanoNat.Nat.eq_dec i (Z.to_nat m)) as [-> | Hne].
      * rewrite Nm in Hi. injection Hi as <-. exact B.
      * exact (below_prefix _ _ vss i (Z.to_nat m) vs _ S ltac:(lia) Hi Nm B).
    + injection Hb as <-. pose proof (Hbel false eq_refl) as B.
      exists lo, m. split; [reflexivity |]. split; [lia |]. split; [lia |]. split; [exact Hl |].
      intros i vs Hi Hge. destruct (PeanoNat.Nat.eq_dec i (Z.to_nat m)) as [-> | Hne].
      * rewrite Nm in Hi. injection Hi as <-. exact B.
      * destruct (below true kv vs) eqn:Bv; [| reflexivity].
        rewrite (below_prefix _ _ vss (Z.to_nat m) i _ vs S ltac:(lia) Nm Hi Bv) in B. discriminate.
  - destruct (Z.ltb (cmp_int (value_cmp w kv)) 0) eqn:Et; cbn in Hb.
    + destruct (in_range (m + 1)); [| discriminate]. cbn in Hb. injection Hb as <-.
      pose proof (Hbel true eq_refl) as B.
      exists (m + 1)%Z, hi. split; [reflexivity |]. split; [lia |]. split; [lia |]. split; [| exact Hr].
      intros i vs Hi Hlt. destruct (PeanoNat.Nat.eq_dec i (Z.to_nat m)) as [-> | Hne].
      * rewrite Nm in Hi. injection Hi as <-. exact B.
      * exact (below_prefix _ _ vss i (Z.to_nat m) vs _ S ltac:(lia) Hi Nm B).
    + injection Hb as <-. pose proof (Hbel false eq_refl) as B.
      exists lo, m. split; [reflexivity |]. split; [lia |]. split; [lia |]. split; [exact Hl |].
      intros i vs Hi Hge. destruct (PeanoNat.Nat.eq_dec i (Z.to_nat m)) as [-> | Hne].
      * rewrite Nm in Hi. injection Hi as <-. exact B.
      * destruct (below false kv vs) eqn:Bv; [| reflexivity].
        rewrite (below_prefix _ _ vss (Z.to_nat m) i _ vs S ltac:(lia) Nm Hi Bv) in B. discriminate.
Qed.

Theorem bsearch_ok : forall G E T gs vss n upper kg kv lo,
  nth_error G T = Some (GA gs) -> all_some (map row_args gs) = Some vss -> StronglySorted vlt vss ->
  dec kg = Some kv ->
  geval G (kg :: E) (bsearch T n upper) = Some (GI lo) ->
  (0 <= lo <= Z.of_nat (length gs))%Z /\
  forall i vs, nth_error vss i = Some vs -> ((Z.of_nat i < lo)%Z <-> below upper kv vs = true).
Proof.
  intros G E T gs vss n upper kg kv lo HT Hv S Dk Hg. unfold bsearch in Hg.
  rewrite geval_proj in Hg. match type of Hg with context [geval ?a ?b ?w] => destruct (geval a b w) as [sf|] eqn:W; [| discriminate] end.
  rewrite geval_while in W. cbn [geval] in W.
  rewrite HT in W. cbn [prim_sem] in W.
  destruct (in_range (Z.of_nat (length gs))) eqn:Rl; [| discriminate].
  apply (while_inv G (kg :: E) _ _ (bs_inv gs vss upper kv)) in W.
  - destruct W as [[lo' [hi' [-> [Hlo [Hhi [Hl Hr]]]]]] Hc].
    cbn in Hg. injection Hg as <-. cbn in Hc. injection Hc as Hc. apply Z.ltb_ge in Hc.
    split; [lia |]. intros i vs Hi. split; [apply Hl, Hi |].
    intros Hb. destruct (Z_lt_le_dec (Z.of_nat i) lo') as [L | L]; [exact L |].
    rewrite (Hr i vs Hi ltac:(lia)) in Hb. discriminate.
  - exists 0%Z, (Z.of_nat (length gs)). split; [reflexivity |]. split; [lia |]. split; [lia |].
    split; [intros i vs _ H; lia |].
    intros i vs Hi H. exfalso. apply nth_error_Some_length' in Hi. rewrite (all_some_length' _ _ _ Hv) in Hi. lia.
  - intros st st' Hinv Hc Hb. apply (bs_step G E T gs vss n upper kg kv st st' HT Hv S Dk Hinv Hc Hb).
Qed.

(** ** The candidates of an atom *)

Definition first_eq (kv : value) (vs : list value) : bool :=
  match vs with w :: _ => value_eqb w kv | [] => false end.

Lemma window : forall (vss : list (list value)) L H kv,
  (forall i vs, nth_error vss i = Some vs -> (i < L <-> below false kv vs = true)) ->
  (forall i vs, nth_error vss i = Some vs -> (i < H <-> below true kv vs = true)) ->
  filter (first_eq kv) vss = firstn (H - L) (skipn L vss).
Proof.
  induction vss as [|x vss IH]; intros L H kv HL HH; [rewrite skipn_nil, firstn_nil; reflexivity |].
  assert (HL' : forall i vs, nth_error vss i = Some vs -> (i < pred L <-> below false kv vs = true)).
  { intros i vs Hi. rewrite <- (HL (S i) vs Hi). lia. }
  assert (HH' : forall i vs, nth_error vss i = Some vs -> (i < pred H <-> below true kv vs = true)).
  { intros i vs Hi. rewrite <- (HH (S i) vs Hi). lia. }
  specialize (IH (pred L) (pred H) kv HL' HH').
  pose proof (HL 0 x eq_refl) as P0. pose proof (HH 0 x eq_refl) as Q0.
  assert (Hx : first_eq kv x = negb (below false kv x) && below true kv x).
  { unfold first_eq, below. destruct x as [|w ws]; [reflexivity |].
    destruct (value_cmp w kv) eqn:E; cbn.
    - apply value_cmp_eq in E. subst. apply value_eqb_true. reflexivity.
    - destruct (value_eqb w kv) eqn:Q; [| reflexivity]. apply value_eqb_true in Q. subst.
      rewrite value_cmp_refl in E. discriminate.
    - destruct (value_eqb w kv) eqn:Q; [| reflexivity]. apply value_eqb_true in Q. subst.
      rewrite value_cmp_refl in E. discriminate. }
  cbn [filter]. rewrite Hx.
  destruct L as [|L]; destruct H as [|H].
  - assert (E1 : below false kv x = false) by (destruct (below false kv x) eqn:B; [pose proof (proj2 P0 eq_refl); lia | reflexivity]).
    assert (E2 : below true kv x = false) by (destruct (below true kv x) eqn:B; [pose proof (proj2 Q0 eq_refl); lia | reflexivity]).
    rewrite E1, E2. cbn. rewrite IH. reflexivity.
  - assert (E1 : below false kv x = false) by (destruct (below false kv x) eqn:B; [pose proof (proj2 P0 eq_refl); lia | reflexivity]).
    assert (E2 : below true kv x = true) by (apply Q0; lia).
    rewrite E1, E2. cbn. rewrite IH. cbn. replace (H - 0) with H by lia. reflexivity.
  - assert (E1 : below false kv x = true) by (apply P0; lia). rewrite E1. cbn. rewrite IH. reflexivity.
  - assert (E1 : below false kv x = true) by (apply P0; lia). rewrite E1. cbn. rewrite IH. reflexivity.
Qed.

Lemma filter_map_snd : forall (p : list value -> bool) (q : fact -> bool) (l : db),
  (forall f, In f l -> q f = p (snd f)) -> map snd (filter q l) = filter p (map snd l).
Proof.
  intros p q l H. induction l as [|f l IH]; [reflexivity |].
  assert (IH' : map snd (filter q l) = filter p (map snd l)) by (apply IH; intros g Hg; apply H; right; exact Hg).
  cbn [filter map]. rewrite (H f (or_introl eq_refl)).
  destruct (p (snd f)); cbn [map]; rewrite IH'; reflexivity.
Qed.

Lemma slice_fst : forall d r f, In f (slice d r) -> fst f = r.
Proof. intros d r f H. unfold slice in H. apply filter_In in H as [_ E]. apply String.eqb_eq, E. Qed.

Lemma map_pair_snd : forall (r : rel) (l : db), (forall f, In f l -> fst f = r) -> map (fun vs => (r, vs)) (map snd l) = l.
Proof.
  intros r l H. induction l as [|[x vs] l IH]; [reflexivity |]. cbn.
  pose proof (H (x, vs) (or_introl eq_refl)) as E. cbn in E. subst x.
  f_equal. apply IH. intros f Hf. apply H. right. exact Hf.
Qed.

(** Facts sorted strictly have strictly sorted argument lists within one relation. *)
Lemma slice_sorted : forall d r, StronglySorted flt d -> StronglySorted vlt (map snd (slice d r)).
Proof.
  intros d r S. assert (S' : StronglySorted flt (slice d r)) by (apply sorted_filter, S).
  assert (F : forall f, In f (slice d r) -> fst f = r) by apply slice_fst.
  induction S' as [| f l S' IH Fl]; [constructor |]. cbn. constructor.
  - apply IH. intros g Hg. apply F. right. exact Hg.
  - rewrite Forall_forall in *. intros vs Hvs. apply in_map_iff in Hvs as [g [<- Hg]].
    specialize (Fl g Hg). unfold flt, fact_cmp in Fl. rewrite (F f (or_introl eq_refl)), (F g (or_intror Hg)) in Fl.
    rewrite str_cmp_refl in Fl. exact Fl.
Qed.

(** The arguments, in order, of the candidates the source gives an atom. *)
Definition cands_of (d : db) (sv : list value) (r : rel) (ks : keys) : list (list value) :=
  map snd (gcands (tsrc d) sv r ks).

Lemma gcands_fst : forall d sv r ks f, In f (gcands (tsrc d) sv r ks) -> fst f = r.
Proof. intros d sv r ks f H. exact (proj2 (gcands_sound (tsrc d) d sv r ks f (tsrc_ok d) H)). Qed.

Lemma all_some_firstn : forall {A B} (f : A -> option B) l ys k,
  all_some (map f l) = Some ys -> all_some (map f (firstn k l)) = Some (firstn k ys).
Proof.
  intros A B f l. induction l as [|a l IH]; intros ys k H; cbn in H.
  - injection H as <-. destruct k; reflexivity.
  - destruct (f a) as [b|] eqn:Ea; [| discriminate]. destruct (all_some (map f l)) as [bs|] eqn:El; [| discriminate].
    injection H as <-. destruct k as [|k]; [reflexivity |]. cbn. rewrite Ea, (IH bs k eq_refl). reflexivity.
Qed.

Lemma all_some_skipn : forall {A B} (f : A -> option B) l ys k,
  all_some (map f l) = Some ys -> all_some (map f (skipn k l)) = Some (skipn k ys).
Proof.
  intros A B f l. induction l as [|a l IH]; intros ys k H; cbn in H.
  - injection H as <-. destruct k; reflexivity.
  - destruct (f a) as [b|] eqn:Ea; [| discriminate]. destruct (all_some (map f l)) as [bs|] eqn:El; [| discriminate].
    injection H as <-. destruct k as [|k]; [cbn; rewrite Ea, El; reflexivity |]. cbn. apply IH. reflexivity.
Qed.

Lemma below_mono : forall kv vs, below false kv vs = true -> below true kv vs = true.
Proof. intros kv [|w ws] H; [reflexivity |]. cbn in *. destruct (value_cmp w kv); congruence. Qed.

Lemma filter_and : forall {A} (p q : A -> bool) l, filter (fun x => p x && q x) l = filter q (filter p l).
Proof.
  intros A p q l. induction l as [|x l IH]; [reflexivity |]. cbn. rewrite IH.
  destruct (p x); cbn; [destruct (q x) |]; reflexivity.
Qed.

Lemma Forall2_nth_error' : forall {A B} (R : A -> B -> Prop) l1 l2 i x,
  Forall2 R l1 l2 -> nth_error l1 i = Some x -> exists y, nth_error l2 i = Some y /\ R x y.
Proof.
  intros A B R l1 l2 i x F. revert i. induction F as [| a b l1 l2 Hab F IH]; intros i Hi; [destruct i; discriminate |].
  destruct i as [|i]; cbn in Hi |- *; [injection Hi as <-; eauto | apply IH, Hi].
Qed.

(** A search on key [kv]: the window of rows whose first column is [kv]. *)
Lemma key_window : forall G E T gs d r n kg kv l h,
  nth_error G T = Some (GA gs) -> all_some (map row_args gs) = Some (map snd (slice d r)) ->
  StronglySorted flt d -> dec kg = Some kv ->
  geval G (kg :: E) (bsearch T n false) = Some (GI l) ->
  geval G (kg :: E) (bsearch T n true) = Some (GI h) ->
  (0 <= l)%Z /\ (l <= h)%Z /\ (h <= Z.of_nat (length gs))%Z /\
  all_some (map row_args (firstn (Z.to_nat h - Z.to_nat l) (skipn (Z.to_nat l) gs))) =
    Some (filter (first_eq kv) (map snd (slice d r))).
Proof.
  intros G E T gs d r n kg kv l h HT Hv S Dk Hl Hh.
  pose proof (slice_sorted d r S) as SS.
  destruct (bsearch_ok G E T gs _ n false kg kv l HT Hv SS Dk Hl) as [Bl Cl].
  destruct (bsearch_ok G E T gs _ n true kg kv h HT Hv SS Dk Hh) as [Bh Ch].
  assert (Llh : (l <= h)%Z).
  { destruct (Z_le_gt_dec l h) as [L | L]; [exact L |]. exfalso.
    assert (Hn : Z.to_nat h < length (map snd (slice d r))).
    { rewrite (all_some_length' _ _ _ Hv). lia. }
    destruct (nth_error (map snd (slice d r)) (Z.to_nat h)) as [vs|] eqn:E1; [| apply nth_error_None in E1; lia].
    pose proof (proj1 (Cl _ _ E1) ltac:(lia)) as B. apply below_mono in B.
    apply (Ch _ _ E1) in B. lia. }
  split; [lia |]. split; [exact Llh |]. split; [lia |].
  rewrite (all_some_firstn _ _ _ _ (all_some_skipn _ _ _ (Z.to_nat l) Hv)).
  f_equal. symmetry. apply window.
  - intros i vs Hi. rewrite <- (Cl i vs Hi). lia.
  - intros i vs Hi. rewrite <- (Ch i vs Hi). lia.
Qed.

Theorem cand_ok : forall G T gs d r ns ks kx n svn sv acc l h,
  nth_error G T = Some (GA gs) -> all_some (map row_args gs) = Some (map snd (slice d r)) ->
  StronglySorted flt d -> key_code ns ks = Some kx ->
  length svn = ns -> Forall2 decR svn sv ->
  geval G (GL acc :: svn) (fst (cand_range T n kx)) = Some (GI l) ->
  geval G (GL acc :: svn) (snd (cand_range T n kx)) = Some (GI h) ->
  (0 <= l)%Z /\ (l <= h)%Z /\ (h <= Z.of_nat (length gs))%Z /\
  all_some (map row_args (firstn (Z.to_nat h - Z.to_nat l) (skipn (Z.to_nat l) gs))) = Some (cands_of d sv r ks).
Proof.
  intros G T gs d r ns ks kx n svn sv acc l h HT Hv S Hk Hl F Glo Ghi.
  unfold cands_of, gcands.
  destruct ks as [| [[|i] [| c | j]] [|kk ks]]; cbn [key_code] in Hk; try discriminate.
  - injection Hk as <-. cbn [cand_range fst snd] in Glo, Ghi. cbn in Glo. injection Glo as <-.
    cbn in Ghi. rewrite HT in Ghi. cbn in Ghi.
    destruct (in_range (Z.of_nat (length gs))); [| discriminate]. injection Ghi as <-.
    split; [lia |]. split; [lia |]. split; [lia |].
    rewrite Nat2Z.id. cbn [skipn]. rewrite PeanoNat.Nat.sub_0_r, firstn_all. cbn [kvals tsrc]. exact Hv.
  - destruct (enc c) as [g|] eqn:Ec; [| discriminate]. injection Hk as <-.
    cbn [cand_range fst snd] in Glo, Ghi. rewrite geval_let in Glo, Ghi. cbn [geval] in Glo, Ghi.
    destruct (key_window G (GL acc :: svn) T gs d r n g c l h HT Hv S (enc_dec _ _ Ec) Glo Ghi) as [A [B [C D]]].
    split; [exact A |]. split; [exact B |]. split; [exact C |]. rewrite D. f_equal.
    cbn [kvals kval tsrc]. rewrite filter_and. symmetry. apply filter_map_snd.
    intros f Hf. reflexivity.
  - destruct (Nat.ltb j ns) eqn:Hj; injection Hk as <-;
      cbn [cand_range fst snd] in Glo, Ghi; rewrite geval_let in Glo, Ghi; cbn [geval] in Glo, Ghi;
      [| discriminate].
    apply PeanoNat.Nat.ltb_lt in Hj.
    destruct (nth_error svn j) as [g|] eqn:Eg; [| apply nth_error_None in Eg; lia].
    destruct (Forall2_nth_error' decR svn sv j g F Eg) as [v [Ev Dv]].
    cbn [nth_error] in Glo, Ghi. rewrite Eg in Glo, Ghi.
    destruct (key_window G (GL acc :: svn) T gs d r n g v l h HT Hv S Dv Glo Ghi) as [A [B [C D]]].
    split; [exact A |]. split; [exact B |]. split; [exact C |]. rewrite D. f_equal.
    cbn [kvals kval]. rewrite Ev. cbn [tsrc]. rewrite filter_and. symmetry. apply filter_map_snd.
    intros f Hf. reflexivity.
Qed.
