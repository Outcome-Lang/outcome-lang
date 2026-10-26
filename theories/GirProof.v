(** * Correctness of the code generator

    The generated code computes the reference: compiled rule bodies compute
    [Plan.gexec] over a table source ([cg_plan_ok]), rules their outputs,
    strata the databases [run_strata] reaches, and a generated program the
    next state and outputs of [tick] ([gen_run_spec]). *)

From Stdlib Require Import ZArith String List Bool Lia Sorting.Sorted Permutation.
From OC Require Import Types Order Expr Rules Safety Plan Gir GirFacts GirGen.
Import ListNotations.

Local Notation "'do' x <- a ; b" := (obind a (fun x => b))
  (at level 200, x name, a at level 100, b at level 200).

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

Lemma geval_cons : forall G rho h t, geval G rho (XCons h t) =
  match geval G rho h, geval G rho t with Some x, Some (GL l) => Some (GL (x :: l)) | _, _ => None end.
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

Definition rlt (a b : list value) : Prop := vals_cmp a b = Lt.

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
  StronglySorted rlt vss -> i < j -> nth_error vss i = Some vi -> nth_error vss j = Some vj ->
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
  nth_error G T = Some (GA gs) -> all_some (map row_args gs) = Some vss -> StronglySorted rlt vss ->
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
  nth_error G T = Some (GA gs) -> all_some (map row_args gs) = Some vss -> StronglySorted rlt vss ->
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
Lemma slice_sorted : forall d r, StronglySorted flt d -> StronglySorted rlt (map snd (slice d r)).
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

(** ** Plans *)

(** Every fact of a relation has the arity of its declared columns. *)
Definition arity_ok (C : cctx) (d : db) : Prop :=
  forall r ts f, tyof C r = Some ts -> In f (slice d r) -> length (snd f) = length ts.

Lemma exec_cols_length : forall os sv vs sv', exec_cols os sv vs = Some sv' -> length sv' = length sv + nbinds os.
Proof.
  unfold nbinds. induction os as [|o os IH]; intros sv vs sv' H; destruct vs as [|v vs]; cbn in H; try discriminate.
  - injection H as <-. cbn. lia.
  - destruct o as [| c | j |]; cbn [filter length].
    + apply IH in H. exact H.
    + destruct (value_eqb c v); [apply IH in H; exact H | discriminate].
    + destruct (nth_error sv j); [destruct (value_eqb v0 v); [apply IH in H; exact H | discriminate] | discriminate].
    + apply IH in H. cbn in H. lia.
Qed.

Lemma gevals_app : forall G rho a b, gevals G rho (a ++ b) =
  match gevals G rho a, gevals G rho b with Some x, Some y => Some (x ++ y) | _, _ => None end.
Proof.
  intros G rho a b. induction a as [|e a IH]; cbn.
  - destruct (gevals G rho b); reflexivity.
  - rewrite IH. destruct (geval G rho e), (gevals G rho a), (gevals G rho b); reflexivity.
Qed.

Lemma gevals_vars : forall G rho b k, b + k <= length rho ->
  gevals G rho (map (fun j => XVar (b + j)) (seq 0 k)) = Some (firstn k (skipn b rho)).
Proof.
  intros G rho b k. revert b. induction k as [|k IH]; intros b H; [reflexivity |].
  cbn [seq map gevals]. rewrite PeanoNat.Nat.add_0_r.
  cbn [geval]. rewrite (nth_error_nth rho b) by lia.
  rewrite <- seq_shift, map_map.
  replace (map (fun x => XVar (b + S x)) (seq 0 k)) with (map (fun j => XVar (S b + j)) (seq 0 k))
    by (apply map_ext; intros; f_equal; lia).
  rewrite IH by lia. f_equal.
  rewrite (skipn_nth rho b) by lia. reflexivity.
Qed.

Lemma Forall2_flat_map : forall {A B C} (R : B -> C -> Prop) (g : A -> list B) (xs : list A) outss,
  Forall2 (fun x outs => Forall2 R (g x) outs) xs outss -> Forall2 R (flat_map g xs) (concat outss).
Proof.
  intros A B C R g xs outss F. induction F as [| x outs xs outss H F IH]; [constructor |].
  cbn. apply Forall2_app; assumption.
Qed.

Lemma Forall2_all_some : forall {A B C} (f : A -> option B) (Q : B -> C -> Prop) xs ys zs,
  all_some (map f xs) = Some ys -> Forall2 (fun x z => exists y, f x = Some y /\ Q y z) xs zs -> Forall2 Q ys zs.
Proof.
  intros A B C f Q xs ys zs H F. revert ys H. induction F as [| x z xs zs Hx F IH]; intros ys H; cbn in H.
  - injection H as <-. constructor.
  - destruct Hx as [y [Ey Qy]]. rewrite Ey in H. destruct (all_some (map f xs)) as [ys'|] eqn:E; [| discriminate].
    injection H as <-. constructor; [exact Qy | apply IH; reflexivity].
Qed.

Lemma Forall2_decR_length : forall svn sv, Forall2 decR svn sv -> length svn = length sv.
Proof. intros svn sv F. induction F; cbn; auto. Qed.

Lemma elems_list : forall vs, elems (list_to_value vs) = vs.
Proof. induction vs as [|v vs IH]; cbn; [reflexivity | rewrite IH; reflexivity]. Qed.

Lemma Forall2_decs : forall l vs, decs l = Some vs -> Forall2 decR l vs.
Proof.
  induction l as [|g l IH]; intros vs H.
  - apply decs_nil in H. subst. constructor.
  - apply decs_cons in H as [v [vs' [-> [Dg Dl]]]]. constructor; [exact Dg | apply IH, Dl].
Qed.

Lemma decs_Forall2 : forall l vs, Forall2 decR l vs -> decs l = Some vs.
Proof.
  intros l vs F. induction F as [| g v l vs Hg F IH]; [reflexivity |].
  unfold decs in *. cbn. rewrite Hg, IH. reflexivity.
Qed.

(** The scan of the rows of a table, in order, with the column actions of an
    atom: what each row adds. *)
Definition scan_out (os : list colop) (sv : list value) (rest : list value -> list (list value)) (vs : list value)
  : list (list value) :=
  match exec_cols os sv vs with Some sv' => rest sv' | None => [] end.

Lemma Forall2_concat_split : forall {A B} (R : A -> list B -> Prop) (g : list value -> list A) (xs : list (list value)) (outs : list (list B)),
  Forall2 (fun vs out => exists outs', out = concat outs' /\ Forall2 R (g vs) outs') xs outs ->
  exists outss, outs = map (@concat B) outss /\ Forall2 (fun vs outs' => Forall2 R (g vs) outs') xs outss.
Proof.
  intros A B R g xs outs F. induction F as [| x out xs outs [outs' [-> H]] F [outss [-> IH]]].
  - exists []. split; [reflexivity | constructor].
  - exists (outs' :: outss). split; [reflexivity | constructor; assumption].
Qed.

Lemma concat_map_concat : forall {A} (l : list (list (list A))), concat (map (@concat A) l) = concat (concat l).
Proof. intros A l. induction l as [|x l IH]; [reflexivity |]. cbn. rewrite concat_app, IH. reflexivity. Qed.

Lemma rows_fold_bool : forall G rho b (m : gv -> bool) xs bf g,
  (forall i x b0 res', In (i, x) xs -> geval G (x :: GI i :: GB b0 :: rho) b = Some res' -> res' = GB (m x || b0)) ->
  rows_fold G rho b (GB bf) xs = Some g -> g = GB (existsb m (map snd xs) || bf).
Proof.
  intros G rho b m xs bf. induction xs as [|[i x] xs IH]; intros g Hb Hf; cbn in Hf.
  - injection Hf as <-. reflexivity.
  - destruct (rows_fold G rho b (GB bf) xs) as [a|] eqn:Ea; [| discriminate].
    rewrite (IH a (fun i' x' b0 r' Hin => Hb i' x' b0 r' (or_intror Hin)) eq_refl) in Hf.
    rewrite (Hb i x _ g (or_introl eq_refl) Hf). cbn. rewrite orb_assoc. reflexivity.
Qed.

Lemma in_irows : forall gs lo k i x, In (i, x) (irows gs lo k) -> In x gs.
Proof.
  intros gs lo k i x H. unfold irows in H. apply in_combine_r in H.
  assert (F : forall (l : list gv) n, In x (firstn n l) -> In x l).
  { induction l as [|y l IHl]; intros [|n] Hn; cbn in Hn; try contradiction.
    destruct Hn as [Hn | Hn]; [left; exact Hn | right; apply (IHl n Hn)]. }
  assert (Sk : forall (l : list gv) n, In x (skipn n l) -> In x l).
  { induction l as [|y l IHl]; intros [|n] Hn; cbn in Hn; try contradiction; [exact Hn | right; apply (IHl n Hn)]. }
  apply (Sk gs lo), (F _ k), H.
Qed.

Lemma decs_length : forall l vs, decs l = Some vs -> length l = length vs.
Proof. intros l vs H. unfold decs in H. rewrite (all_some_length _ _ H), length_map. reflexivity. Qed.

Lemma cands_gcands : forall d sv r ks, gcands (tsrc d) sv r ks = map (fun vs => (r, vs)) (cands_of d sv r ks).
Proof. intros. unfold cands_of. symmetry. apply map_pair_snd. apply gcands_fst. Qed.

Lemma all_some_in : forall {A B} (f : A -> option B) l ys x, all_some (map f l) = Some ys -> In x l ->
  exists y, f x = Some y /\ In y ys.
Proof.
  intros A B f l. induction l as [|a l IH]; intros ys x H Hx; [destruct Hx |]. cbn in H.
  destruct (f a) as [b|] eqn:Ea; [| discriminate]. destruct (all_some (map f l)) as [bs|] eqn:El; [| discriminate].
  injection H as <-. destruct Hx as [<- | Hx]; [exists b; split; [exact Ea | left; reflexivity] |].
  destruct (IH bs x eq_refl Hx) as [y [Ey Iy]]. exists y. split; [exact Ey | right; exact Iy].
Qed.

Lemma existsb_all_some : forall {A B} (f : A -> option B) (p : B -> bool) l ys, all_some (map f l) = Some ys ->
  existsb (fun x => match f x with Some y => p y | None => false end) l = existsb p ys.
Proof.
  intros A B f p l. induction l as [|a l IH]; intros ys H; cbn in H; [injection H as <-; reflexivity |].
  destruct (f a) as [b|] eqn:Ea; [| discriminate]. destruct (all_some (map f l)) as [bs|] eqn:El; [| discriminate].
  injection H as <-. cbn. rewrite Ea, (IH bs eq_refl). reflexivity.
Qed.

Lemma gevals_vars' : forall G rho b k, b + k <= length rho ->
  gevals G rho (map (fun j => XVar (j + b)) (seq 0 k)) = Some (firstn k (skipn b rho)).
Proof.
  intros G rho b k H. rewrite <- (gevals_vars G rho b k H). f_equal. apply map_ext. intros j. f_equal. lia.
Qed.

Lemma gevals_with_scan : forall G ext x i acc' acc svn ns, length svn = ns ->
  gevals G (ext ++ x :: GI i :: GL acc' :: GL acc :: svn)
    (XVar (length ext + 2) :: map XVar (seq 0 (length ext)) ++ map (fun j => XVar (length ext + 4 + j)) (seq 0 ns)) =
  Some (GL acc' :: ext ++ svn).
Proof.
  intros G ext x i acc' acc svn ns Hl. cbn [gevals geval].
  rewrite nth_error_app2 by lia. replace (length ext + 2 - length ext) with 2 by lia. cbn [nth_error].
  rewrite gevals_app.
  change (map XVar (seq 0 (length ext))) with (map (fun j => XVar (0 + j)) (seq 0 (length ext))).
  rewrite gevals_vars by (rewrite length_app; lia).
  rewrite gevals_vars by (rewrite length_app; cbn; lia).
  cbn [skipn]. rewrite firstn_app, PeanoNat.Nat.sub_diag, firstn_all. cbn [firstn]. rewrite app_nil_r.
  rewrite skipn_app, skipn_all2 by lia. replace (length ext + 4 - length ext) with 4 by lia.
  cbn [app skipn]. rewrite <- Hl, firstn_all. reflexivity.
Qed.

Lemma existsb_map : forall {A B} (f : B -> bool) (g : A -> B) l, existsb f (map g l) = existsb (fun x => f (g x)) l.
Proof. intros A B f g l. induction l as [|x l IH]; [reflexivity |]. cbn. rewrite IH. reflexivity. Qed.

Lemma matches_c_pair : forall r os sv vs,
  matches_c r os sv (r, vs) = match exec_cols os sv vs with Some _ => true | None => false end.
Proof. intros. unfold matches_c. cbn [fst snd]. rewrite String.eqb_refl. reflexivity. Qed.

(** The slots of a scan or a negated atom's loop body: past the row, the
    index, the loop's accumulator and the plan's accumulator. *)
Lemma slots_at4 : forall svn sv ns (a b c e : gv), length svn = ns -> Forall2 decR svn sv ->
  forall m, m < ns -> exists g, nth_error (a :: b :: c :: e :: svn) (0 + 4 + m) = Some g /\ dec g = nth_error sv m.
Proof.
  intros svn sv ns a b c e Hl F m Hm. cbn [nth_error Nat.add].
  destruct (nth_error svn m) as [g|] eqn:Em; [| apply nth_error_None in Em; lia].
  exists g. split; [reflexivity |]. destruct (Forall2_nth_error' decR svn sv m g F Em) as [v [Ev Dv]].
  rewrite Ev. exact Dv.
Qed.

(** The rows of a table window and what the loop over them sees. *)
Lemma window_rows : forall G C d r T ts gs l h,
  tabof C r = Some T -> tyof C r = Some ts -> arity_ok C d -> nth_error G T = Some (GA gs) ->
  all_some (map row_args gs) = Some (map snd (slice d r)) ->
  forall i x, In (i, x) (irows gs l h) ->
  exists row vs, x = GT row /\ decs row = Some vs /\ length row = length ts /\ length vs = length ts.
Proof.
  intros G C d r T ts gs l h ET Ets Ha Hgt Hv i x Hin.
  assert (Hx : In x gs) by (eapply in_irows; eauto).
  destruct (all_some_in row_args gs _ x Hv Hx) as [vs [Rx Inv]].
  destruct x as [| | | | row | | | | |]; try discriminate. cbn [row_args] in Rx.
  assert (Hvl : length vs = length ts).
  { apply in_map_iff in Inv as [f [<- Hf]]. exact (Ha r ts f Ets Hf). }
  exists row, vs. split; [reflexivity |]. split; [exact Rx |]. split; [rewrite (decs_length _ _ Rx); exact Hvl | exact Hvl].
Qed.

Theorem cg_plan_ok : forall p C ns hd code,
  cg_plan C ns p hd = Some code ->
  forall G d (HR : list value -> list gv -> Prop),
  tabs_ok G C d -> arity_ok C d -> StronglySorted flt d ->
  (forall sv svn acc res hc, Forall2 decR svn sv -> hd (length sv) = Some hc ->
     geval G (GL acc :: svn) hc = Some res -> exists out, res = GL (out ++ acc) /\ HR sv out) ->
  forall svn sv acc res, length svn = ns -> Forall2 decR svn sv ->
  geval G (GL acc :: svn) code = Some res ->
  exists outs, res = GL (concat outs ++ acc) /\ Forall2 HR (gexec (tsrc d) p sv) outs.
Proof.
  induction p as [|st p IH]; intros C ns hd code Hc G d HR Ht Ha Sd Hhd svn sv acc res Hl F Hg.
  - cbn [cg_plan] in Hc. rewrite <- Hl, (Forall2_decR_length _ _ F) in Hc.
    destruct (Hhd sv svn acc res code F Hc Hg) as [out [-> Ho]].
    exists [out]. cbn. rewrite app_nil_r. split; [reflexivity | constructor; [exact Ho | constructor]].
  - assert (Hsl : length sv = ns) by (rewrite <- Hl; symmetry; apply Forall2_decR_length, F).
    destruct st as [r ks os | r ks os | e | e | e]; cbn [cg_plan] in Hc.
    + (* scan *)
      destruct (tabof C r) as [T|] eqn:ET; [| discriminate]. cbn [obind] in Hc.
      destruct (tyof C r) as [ts|] eqn:Ets; [| discriminate]. cbn [obind] in Hc.
      destruct (Nat.eqb (length os) (length ts)) eqn:Elen; [| discriminate]. cbn [negb] in Hc.
      apply PeanoNat.Nat.eqb_eq in Elen.
      destruct (cg_plan C (ns + nbinds os) p hd) as [rest|] eqn:Er; [| discriminate]. cbn [obind] in Hc.
      destruct (cg_cols (length ts) 0 0 ns 4 os _ _) as [body|] eqn:Eb; [| discriminate]. cbn [obind] in Hc.
      destruct (key_code ns ks) as [kx|] eqn:Ek; [| discriminate]. cbn [obind] in Hc.
      injection Hc as <-.
      destruct (Ht r T ET) as [g [Hgt [gs [-> Hv]]]].
      rewrite geval_range in Hg.
      destruct (geval G (GL acc :: svn) (fst (cand_range T (length ts) kx))) as [[| | l | | | | | | |]|] eqn:Glo;
        try discriminate.
      destruct (geval G (GL acc :: svn) (snd (cand_range T (length ts) kx))) as [[| | h | | | | | | |]|] eqn:Ghi;
        try discriminate.
      cbn [geval nth_error] in Hg.
      destruct (cand_ok G T gs d r ns ks kx (length ts) svn sv acc l h Hgt Hv Sd Ek Hl F Glo Ghi) as [L0 [Llh [Lh Hc']]].
      assert (Ek' : Z.to_nat (h - l) = Z.to_nat h - Z.to_nat l) by lia.
      rewrite Ek' in Hg. rewrite <- (Z2Nat.id h) in Hg at 1 by lia.
      rewrite (range_go_get G (GL acc :: svn) T gs body (GL acc) (Z.to_nat h) (Z.to_nat h - Z.to_nat l) Hgt) in Hg by lia.
      replace (Z.to_nat h - (Z.to_nat h - Z.to_nat l)) with (Z.to_nat l) in Hg by lia.
      set (Q := fun vs out => exists outs', out = concat outs' /\ Forall2 HR (scan_out os sv (gexec (tsrc d) p) vs) outs').
      destruct (rows_fold_concat G (GL acc :: svn) body (fun x out => exists vs, row_args x = Some vs /\ Q vs out)
                (irows gs (Z.to_nat l) (Z.to_nat h - Z.to_nat l)) acc res)
        as [outs [-> Fo]]; [| exact Hg |].
      * intros i x acc' res' Hin Hb.
        destruct (window_rows G C d r T ts gs _ _ ET Ets Ha Hgt Hv i x Hin) as [row [vs [-> [Rx [Hrl Hvl]]]]].
        destruct (cg_cols_ok os (length ts) 0 0 ns 4 _ _ body Eb G (GT row :: GI i :: GL acc' :: GL acc :: svn)
                    row [] sv vs res' eq_refl Hrl Rx
                    ltac:(lia) eq_refl ltac:(intros; lia) Hsl (slots_at4 svn sv ns _ _ _ _ Hl F) Hb)
          as [[Hn [ext Hf]] | [ext [bv' [He [Hel [Fe Hs]]]]]].
        -- cbv beta in Hf. rewrite PeanoNat.Nat.add_0_l in Hf. cbn [geval] in Hf.
           rewrite nth_error_app2 in Hf by lia. replace (length ext + 2 - length ext) with 2 in Hf by lia.
           cbn in Hf. injection Hf as <-. exists []. split; [reflexivity |]. exists vs. split; [exact Rx |].
           exists []. split; [reflexivity |]. unfold scan_out. cbn [app] in Hn. rewrite Hn. constructor.
        -- cbv beta in Hs. rewrite PeanoNat.Nat.add_0_l in Hs.
           rewrite geval_with, (gevals_with_scan G ext (GT row) i acc' acc svn ns Hl) in Hs.
           cbn [app] in He.
           assert (Hbl : length bv' = nbinds os).
           { apply exec_cols_length in He. rewrite length_app in He. lia. }
           destruct (IH C (ns + nbinds os) hd rest Er G d HR Ht Ha Sd Hhd (ext ++ svn) (bv' ++ sv) acc' res'
                       ltac:(rewrite length_app; lia) (Forall2_app Fe F) Hs) as [outs' [-> Fo']].
           exists (concat outs'). split; [reflexivity |]. exists vs. split; [exact Rx |].
           exists outs'. split; [reflexivity |]. unfold scan_out. rewrite He. exact Fo'.
      * rewrite irows_snd in Fo by lia.
        pose proof (Forall2_all_some row_args Q _ _ _ Hc' Fo) as FQ.
        destruct (Forall2_concat_split HR (scan_out os sv (gexec (tsrc d) p)) _ _ FQ) as [outss [-> Fs]].
        exists (concat outss). rewrite concat_map_concat. split; [reflexivity |].
        cbn [gexec]. rewrite cands_gcands, flat_map_map.
        rewrite (flat_map_ext _ (scan_out os sv (gexec (tsrc d) p)))
          by (intros vs; cbn [fst snd]; rewrite String.eqb_refl; reflexivity).
        apply Forall2_flat_map. exact Fs.
    + (* negated atom *)
      destruct (tabof C r) as [T|] eqn:ET; [| discriminate]. cbn [obind] in Hc.
      destruct (tyof C r) as [ts|] eqn:Ets; [| discriminate]. cbn [obind] in Hc.
      destruct (Nat.eqb (length os) (length ts)) eqn:Elen; [| discriminate]. cbn [negb] in Hc.
      apply PeanoNat.Nat.eqb_eq in Elen.
      destruct (cg_plan C ns p hd) as [rest|] eqn:Er; [| discriminate]. cbn [obind] in Hc.
      destruct (cg_cols (length ts) 0 0 ns 4 os _ _) as [test|] eqn:Eb; [| discriminate]. cbn [obind] in Hc.
      destruct (key_code ns ks) as [kx|] eqn:Ek; [| discriminate]. cbn [obind] in Hc.
      injection Hc as <-.
      destruct (Ht r T ET) as [g [Hgt [gs [-> Hv]]]].
      rewrite geval_if in Hg.
      destruct (geval G (GL acc :: svn) (XRange _ _ _ _)) as [gb|] eqn:Gr; [| discriminate].
      rewrite geval_range in Gr.
      destruct (geval G (GL acc :: svn) (fst (cand_range T (length ts) kx))) as [[| | l | | | | | | |]|] eqn:Glo;
        try discriminate.
      destruct (geval G (GL acc :: svn) (snd (cand_range T (length ts) kx))) as [[| | h | | | | | | |]|] eqn:Ghi;
        try discriminate.
      cbn [geval] in Gr.
      destruct (cand_ok G T gs d r ns ks kx (length ts) svn sv acc l h Hgt Hv Sd Ek Hl F Glo Ghi) as [L0 [Llh [Lh Hc']]].
      assert (Ek' : Z.to_nat (h - l) = Z.to_nat h - Z.to_nat l) by lia.
      rewrite Ek' in Gr. rewrite <- (Z2Nat.id h) in Gr at 1 by lia.
      rewrite (range_go_get G (GL acc :: svn) T gs test (GB false) (Z.to_nat h) (Z.to_nat h - Z.to_nat l) Hgt) in Gr by lia.
      replace (Z.to_nat h - (Z.to_nat h - Z.to_nat l)) with (Z.to_nat l) in Gr by lia.
      set (m := fun x => match row_args x with
                         | Some vs => match exec_cols os sv vs with Some _ => true | None => false end
                         | None => false end).
      assert (Hm : forall i x b0 res', In (i, x) (irows gs (Z.to_nat l) (Z.to_nat h - Z.to_nat l)) ->
                     geval G (x :: GI i :: GB b0 :: GL acc :: svn) test = Some res' -> res' = GB (m x || b0)).
      { intros i x b0 res' Hin Hb.
        destruct (window_rows G C d r T ts gs _ _ ET Ets Ha Hgt Hv i x Hin) as [row [vs [-> [Rx [Hrl Hvl]]]]].
        destruct (cg_cols_ok os (length ts) 0 0 ns 4 _ _ test Eb G (GT row :: GI i :: GB b0 :: GL acc :: svn)
                    row [] sv vs res' eq_refl Hrl Rx
                    ltac:(lia) eq_refl ltac:(intros; lia) Hsl (slots_at4 svn sv ns _ _ _ _ Hl F) Hb)
          as [[Hn [ext Hf]] | [ext [bv' [He [Hel [Fe Hs]]]]]].
        - cbv beta in Hf. rewrite PeanoNat.Nat.add_0_l in Hf. cbn [geval] in Hf.
          rewrite nth_error_app2 in Hf by lia. replace (length ext + 2 - length ext) with 2 in Hf by lia.
          cbn in Hf. injection Hf as <-. unfold m. cbn [row_args]. rewrite Rx. cbn [app] in Hn. rewrite Hn. reflexivity.
        - cbv beta in Hs. cbn in Hs. injection Hs as <-. unfold m. cbn [row_args]. rewrite Rx. cbn [app] in He.
          rewrite He. reflexivity. }
      rewrite (rows_fold_bool G (GL acc :: svn) test m _ false gb Hm Gr) in Hg.
      rewrite irows_snd in Hg by lia. rewrite orb_false_r in Hg. unfold m in Hg.
      rewrite (existsb_all_some row_args (fun vs => match exec_cols os sv vs with Some _ => true | None => false end) _ _ Hc') in Hg.
      cbn [gexec]. rewrite cands_gcands, existsb_map.
      rewrite (existsb_ext _ (fun vs => match exec_cols os sv vs with Some _ => true | None => false end))
        by (intros vs; apply matches_c_pair).
      destruct (existsb _ (cands_of d sv r ks)).
      * cbn in Hg. injection Hg as <-. exists []. split; [reflexivity | constructor].
      * exact (IH C ns hd rest Er G d HR Ht Ha Sd Hhd svn sv acc res Hl F Hg).
    + (* x = e *)
      destruct (cg_expr ns S e) as [e'|] eqn:Ee; [| discriminate]. cbn [obind] in Hc.
      destruct (cg_plan C (S ns) p hd) as [rest|] eqn:Er; [| discriminate]. cbn [obind] in Hc.
      injection Hc as <-.
      rewrite geval_with in Hg. cbn [gevals] in Hg. cbn [geval nth_error] in Hg.
      destruct (geval G (GL acc :: svn) e') as [ge'|] eqn:Ge; [| discriminate].
      assert (Hr : envr ns S (GL acc :: svn) sv).
      { split; [exact Hsl |]. intros i Hi. cbn [nth_error].
        destruct (nth_error svn i) as [g|] eqn:Ei; [| apply nth_error_None in Ei; lia].
        exists g. split; [reflexivity |]. destruct (Forall2_nth_error' decR svn sv i g F Ei) as [v [Ev Dv]].
        rewrite Ev. exact Dv. }
      destruct (cg_expr_ok e ns S e' G (GL acc :: svn) sv ge' Ee Hr Ge) as [v [Dv Cv]].
      change (map (fun j => XVar (S j)) (seq 0 ns)) with (map (fun j => XVar (1 + j)) (seq 0 ns)) in Hg.
      rewrite gevals_vars in Hg by (cbn; lia). cbn [skipn] in Hg. rewrite <- Hl, firstn_all in Hg.
      cbn [gexec]. rewrite Cv.
      exact (IH C (S ns) hd rest Er G d HR Ht Ha Sd Hhd (ge' :: svn) (v :: sv) acc res
               ltac:(cbn; lia) (Forall2_cons _ _ Dv F) Hg).
    + (* guard e *)
      destruct (cg_expr ns S e) as [e'|] eqn:Ee; [| discriminate]. cbn [obind] in Hc.
      destruct (cg_plan C ns p hd) as [rest|] eqn:Er; [| discriminate]. cbn [obind] in Hc.
      injection Hc as <-.
      rewrite geval_if in Hg.
      destruct (geval G (GL acc :: svn) e') as [ge'|] eqn:Ge; [| discriminate].
      assert (Hr : envr ns S (GL acc :: svn) sv).
      { split; [exact Hsl |]. intros i Hi. cbn [nth_error].
        destruct (nth_error svn i) as [g|] eqn:Ei; [| apply nth_error_None in Ei; lia].
        exists g. split; [reflexivity |]. destruct (Forall2_nth_error' decR svn sv i g F Ei) as [v [Ev Dv]].
        rewrite Ev. exact Dv. }
      destruct (cg_expr_ok e ns S e' G (GL acc :: svn) sv ge' Ee Hr Ge) as [v [Dv Cv]].
      cbn [gexec]. rewrite Cv.
      destruct ge' as [| [|] | | | | | | | |]; try discriminate; cbn in Dv; injection Dv as <-.
      * exact (IH C ns hd rest Er G d HR Ht Ha Sd Hhd svn sv acc res Hl F Hg).
      * cbn in Hg. injection Hg as <-. exists []. split; [reflexivity | constructor].
    + (* x in e *)
      destruct (cg_expr ns S e) as [e'|] eqn:Ee; [| discriminate]. cbn [obind] in Hc.
      destruct (cg_plan C (S ns) p hd) as [rest|] eqn:Er; [| discriminate]. cbn [obind] in Hc.
      injection Hc as <-.
      rewrite geval_foldr in Hg.
      destruct (geval G (GL acc :: svn) e') as [[| | | | | | | xs | |]|] eqn:Ge; try discriminate.
      cbn [geval nth_error] in Hg.
      assert (Hr : envr ns S (GL acc :: svn) sv).
      { split; [exact Hsl |]. intros i Hi. cbn [nth_error].
        destruct (nth_error svn i) as [g|] eqn:Ei; [| apply nth_error_None in Ei; lia].
        exists g. split; [reflexivity |]. destruct (Forall2_nth_error' decR svn sv i g F Ei) as [v [Ev Dv]].
        rewrite Ev. exact Dv. }
      destruct (cg_expr_ok e ns S e' G (GL acc :: svn) sv _ Ee Hr Ge) as [v [Dv Cv]].
      destruct (dec_list_inv xs v Dv) as [vs [Dxs ->]].
      cbn [gexec]. rewrite Cv, elems_list.
      clear Ge Dv Cv. revert res Hg vs Dxs. induction xs as [|x xs IHx]; intros res Hg vs Dxs.
      * cbn in Hg. injection Hg as <-. apply decs_nil in Dxs. subst vs. exists []. split; [reflexivity | constructor].
      * cbn [foldr_go] in Hg. destruct (foldr_go G (GL acc :: svn) _ (GL acc) xs) as [a|] eqn:Ea; [| discriminate].
        apply decs_cons in Dxs as [vx [vs' [-> [Dx Dxs']]]].
        destruct (IHx a eq_refl vs' Dxs') as [outs1 [-> F1]].
        rewrite geval_with in Hg. cbn [gevals geval nth_error] in Hg.
        rewrite gevals_vars' in Hg by (cbn; lia). cbn [skipn] in Hg. rewrite <- Hl, firstn_all in Hg.
        destruct (IH C (S ns) hd rest Er G d HR Ht Ha Sd Hhd (x :: svn) (vx :: sv) (concat outs1 ++ acc) res
                    ltac:(cbn; lia) (Forall2_cons _ _ Dx F) Hg) as [outs2 [-> F2]].
        exists (outs2 ++ outs1). rewrite concat_app, <- app_assoc. split; [reflexivity |].
        cbn [flat_map]. apply Forall2_app; assumption.
Qed.

(** ** Rules *)

Lemma cg_exprs_ok : forall es ns pos xs G rho sv gs,
  all_some (map (cg_expr ns pos) es) = Some xs -> envr ns pos rho sv -> gevals G rho xs = Some gs ->
  exists vs, decs gs = Some vs /\ ceval_list sv es = Some vs.
Proof.
  induction es as [|e es IH]; intros ns pos xs G rho sv gs Hx Hr Hg; cbn in Hx.
  - injection Hx as <-. cbn in Hg. injection Hg as <-. exists []. auto.
  - destruct (cg_expr ns pos e) as [x|] eqn:Ex; [| discriminate].
    destruct (all_some (map (cg_expr ns pos) es)) as [xs'|] eqn:Exs; [| discriminate]. injection Hx as <-.
    cbn [gevals] in Hg. destruct (geval G rho x) as [g|] eqn:Gx; [| discriminate].
    destruct (gevals G rho xs') as [gs'|] eqn:Gxs; [| discriminate]. injection Hg as <-.
    destruct (cg_expr_ok e ns pos x G rho sv g Ex Hr Gx) as [v [Dv Cv]].
    destruct (IH ns pos xs' G rho sv gs' Exs Hr Gxs) as [vs [Dvs Cvs]].
    exists (v :: vs). split; [unfold decs; cbn; rewrite Dv; fold (decs gs'); rewrite Dvs; reflexivity |].
    cbn. rewrite Cv, Cvs. reflexivity.
Qed.

Lemma envr_slots : forall svn sv acc, Forall2 decR svn sv -> envr (length sv) S (GL acc :: svn) sv.
Proof.
  intros svn sv acc F. split; [reflexivity |]. intros i Hi. cbn [nth_error].
  destruct (nth_error svn i) as [g|] eqn:Ei; [| apply nth_error_None in Ei; rewrite (Forall2_decR_length _ _ F) in Ei; lia].
  exists g. split; [reflexivity |]. destruct (Forall2_nth_error' decR svn sv i g F Ei) as [v [Ev Dv]].
  rewrite Ev. exact Dv.
Qed.

Lemma ceval_list_length : forall sv es vs, ceval_list sv es = Some vs -> length vs = length es.
Proof.
  intros sv es. induction es as [|e es IH]; intros vs H; cbn in H; [injection H as <-; reflexivity |].
  destruct (ceval sv e); [| discriminate]. destruct (ceval_list sv es) as [vs'|] eqn:E; [| discriminate].
  injection H as <-. cbn. f_equal. apply IH. reflexivity.
Qed.

(** The rows a rule adds, as the arguments of its facts. *)
Lemma plain_rows : forall (cargs : list cexpr) sols outs,
  Forall2 (fun sv out => exists g vs, out = [g] /\ row_args g = Some vs /\ ceval_list sv cargs = Some vs) sols outs ->
  all_some (map row_args (concat outs)) =
    Some (flat_map (fun sv => match ceval_list sv cargs with Some vs => [vs] | None => [] end) sols).
Proof.
  intros cargs sols outs F. induction F as [| sv out sols outs [g [vs [-> [Rg Cg]]]] F IH]; [reflexivity |].
  cbn. rewrite Rg, IH, Cg. reflexivity.
Qed.

Lemma rows_in_plain : forall (h : rel) (cargs : list cexpr) (sols : list (list value)) vs,
  In vs (flat_map (fun sv => match ceval_list sv cargs with Some vs => [vs] | None => [] end) sols) <->
  In (h, vs) (flat_map (fun sv => match ceval_list sv cargs with Some vs => [(h, vs)] | None => [] end) sols).
Proof.
  intros h cargs sols vs. rewrite !in_flat_map. split; intros [sv [Hs Hv]]; exists sv; split; auto;
    destruct (ceval_list sv cargs); try contradiction; destruct Hv as [Hv | []]; [left; congruence | injection Hv as <-; left; reflexivity].
Qed.

(** The rows added by a plain rule: exactly its facts' arguments. *)
Lemma cg_rule_plain : forall C r p cx ts code G d acc res,
  gbody sel0 [] (body r) = (p, cx) -> ragg r = None -> tyof C (head r) = Some ts -> length (head_args r) = length ts ->
  cg_plan C 0 p (fun ns =>
    do args <- all_some (map (cg_expr ns S) (map (cexp cx) (head_args r)));
    Some (XCons (XTup args) (XVar 0))) = Some code ->
  tabs_ok G C d -> arity_ok C d -> StronglySorted flt d ->
  geval G [GL acc] code = Some res ->
  exists out vss, res = GL (out ++ acc) /\ all_some (map row_args out) = Some vss /\
    Forall (fun vs => length vs = length ts) vss /\
    (forall vs, In vs vss <-> In (head r, vs) (rule_out d r)).
Proof.
  intros C r p cx ts code G d acc res Hb Hag Hts Hlen Hc Ht Ha Sd Hg.
  set (cargs := map (cexp cx) (head_args r)).
  assert (HHD : forall sv svn acc' res' hc, Forall2 decR svn sv ->
            (fun ns => do args <- all_some (map (cg_expr ns S) cargs); Some (XCons (XTup args) (XVar 0))) (length sv) = Some hc ->
            geval G (GL acc' :: svn) hc = Some res' ->
            exists out, res' = GL (out ++ acc') /\
              (exists g vs, out = [g] /\ row_args g = Some vs /\ ceval_list sv cargs = Some vs)).
  2: destruct (cg_plan_ok p C 0 _ code Hc G d
              (fun sv out => exists g vs, out = [g] /\ row_args g = Some vs /\ ceval_list sv cargs = Some vs)
              Ht Ha Sd HHD [] [] acc res eq_refl (Forall2_nil _) Hg) as [outs [-> Fo]].
  - intros sv svn acc' res' hc F Hhc Hg'.
    cbv beta in Hhc. destruct (all_some (map (cg_expr (length sv) S) cargs)) as [args|] eqn:Ea; [| cbn in Hhc; discriminate].
    cbn [obind] in Hhc. injection Hhc as <-.
    rewrite geval_cons, geval_tup in Hg'.
    destruct (gevals G (GL acc' :: svn) args) as [gs|] eqn:Gs; [| cbn in Hg'; discriminate]. cbn in Hg'. injection Hg' as <-.
    destruct (cg_exprs_ok cargs (length sv) S args G _ sv gs Ea (envr_slots svn sv acc' F) Gs) as [vs [Dvs Cvs]].
    exists [GT gs]. split; [reflexivity |]. exists (GT gs), vs. auto.
  - exists (concat outs), (flat_map (fun sv => match ceval_list sv cargs with Some vs => [vs] | None => [] end)
                                     (gexec (tsrc d) p [])).
    split; [reflexivity |]. split; [apply plain_rows, Fo |]. split.
    + apply Forall_forall. intros vs Hvs. apply in_flat_map in Hvs as [sv [_ Hv]].
      destruct (ceval_list sv cargs) as [vs'|] eqn:Ec; [| contradiction]. destruct Hv as [<- | []].
      rewrite (ceval_list_length _ _ _ Ec). unfold cargs. rewrite length_map. exact Hlen.
    + intros vs. rewrite (rows_in_plain (head r)).
      rewrite <- (gplan_out_iff sel0 (tsrc d) d r (head r, vs) (tsrc_ok d) sel0_incl).
      unfold gcompile. rewrite Hb. unfold gplan_out. cbn [gr_plan gr_args gr_agg gr_head].
      rewrite Hag. reflexivity.
Qed.

(** ** Aggregates: grouping sorted (key row, value) pairs *)

Definition pdec (nk : nat) (p : gv) : option (list value * value) :=
  match p with
  | GT [GT gk; g] =>
      if Nat.eqb (length gk) nk then
        match decs gk, dec g with Some k, Some v => Some (k, v) | _, _ => None end
      else None
  | _ => None
  end.

Definition gdec (nk : nat) (g : gv) : option (list value * list value) :=
  match g with
  | GT [GT gk; GL gvs] =>
      if Nat.eqb (length gk) nk then
        match decs gk, decs gvs with Some k, Some vs => Some (k, vs) | _, _ => None end
      else None
  | _ => None
  end.

Definition row_eqb (a b : gv) : bool :=
  match a, b with
  | GT x, GT y => match decs x, decs y with Some u, Some w => vals_eqb u w | _, _ => false end
  | _, _ => false
  end.

(** The fold [group_code] makes, on native values. *)
Definition gstep (p : gv) (acc : list gv) : list gv :=
  match p with
  | GT [k; v] =>
      match acc with
      | [] => [GT [k; GL [v]]]
      | GT [k'; GL vs'] :: rest => if row_eqb k' k then GT [k'; GL (v :: vs')] :: rest else GT [k; GL [v]] :: acc
      | _ => []
      end
  | _ => []
  end.

Definition gfold (L : list gv) : list gv := fold_right gstep [] L.

Lemma geval_matchl : forall G rho l n c, geval G rho (XMatchL l n c) =
  match geval G rho l with
  | Some (GL []) => geval G rho n
  | Some (GL (h :: t)) => geval G (h :: GL t :: rho) c
  | _ => None
  end.
Proof. reflexivity. Qed.

Lemma gfold_good : forall nk L, Forall (fun p => pdec nk p <> None) L -> Forall (fun g => gdec nk g <> None) (gfold L).
Proof.
  intros nk L F. induction F as [| p L Hp F IH]; [constructor |]. cbn [gfold fold_right]. fold (gfold L).
  destruct p as [| | | | [| gk0 [| g [| ? ?]]] | | | | |]; cbn in Hp; try congruence; destruct gk0 as [| | | | gk | | | | |]; cbn in Hp; try congruence.
  destruct (Nat.eqb (length gk) nk) eqn:Ek; [| congruence].
  destruct (decs gk) as [k|] eqn:Dk; [| congruence]. destruct (dec g) as [v|] eqn:Dv; [| congruence].
  assert (Gnew : gdec nk (GT [GT gk; GL [g]]) <> None).
  { cbn. rewrite Ek, Dk. unfold decs. cbn. rewrite Dv. discriminate. }
  cbn [gstep]. destruct (gfold L) as [| g1 rest] eqn:Eg; [constructor; [exact Gnew | constructor] |].
  inversion IH as [| ? ? Hg1 Hrest]; subst.
  destruct g1 as [| | | | [| k' [| gl [| ? ?]]] | | | | |]; cbn in Hg1; try congruence;
    destruct k' as [| | | | gk' | | | | |]; cbn in Hg1; try congruence;
    destruct gl as [| | | | | | | vs' | |]; cbn in Hg1; try congruence.
  destruct (Nat.eqb (length gk') nk) eqn:Ek1; [| congruence].
  destruct (decs gk') as [k1|] eqn:Dk1; [| congruence]. destruct (decs vs') as [vs1|] eqn:Dvs; [| congruence].
  cbn [gstep row_eqb]. rewrite Dk1, Dk.
  destruct (vals_eqb k1 k).
  - constructor; [| exact Hrest]. cbn. rewrite Ek1, Dk1. unfold decs. cbn. rewrite Dv. fold (decs vs'). rewrite Dvs. discriminate.
  - constructor; [exact Gnew | constructor; [cbn; rewrite Ek1, Dk1, Dvs; discriminate | exact Hrest]].
Qed.

Lemma group_code_sim : forall G rho e nk L,
  Forall (fun p => pdec nk p <> None) L -> geval G rho e = Some (GL L) ->
  geval G rho (group_code e) = Some (GL (gfold L)).
Proof.
  intros G rho e nk L F He. unfold group_code. rewrite geval_foldr, He. clear He. cbn [geval].
  induction F as [| p L Hp F IH]; [reflexivity |].
  cbn [foldr_go]. rewrite IH. cbn [gfold fold_right]. fold (gfold L).
  pose proof (gfold_good nk L F) as FG.
  destruct p as [| | | | [| gk0 [| g [| ? ?]]] | | | | |]; cbn in Hp; try congruence; destruct gk0 as [| | | | gk | | | | |]; cbn in Hp; try congruence.
  destruct (Nat.eqb (length gk) nk) eqn:Ek; [| congruence].
  destruct (decs gk) as [k|] eqn:Dk; [| congruence]. destruct (dec g) as [v|] eqn:Dv; [| congruence].
  rewrite geval_matchl. simpl (geval _ _ (XVar 1)).
  destruct (gfold L) as [| g1 rest] eqn:Eg.
  - cbn. reflexivity.
  - inversion FG as [| ? ? Hg1 Hrest]; subst.
    destruct g1 as [| | | | [| k' [| gl [| ? ?]]] | | | | |]; cbn in Hg1; try congruence;
      destruct k' as [| | | | gk' | | | | |]; cbn in Hg1; try congruence;
      destruct gl as [| | | | | | | vs' | |]; cbn in Hg1; try congruence.
    destruct (Nat.eqb (length gk') nk) eqn:Ek1; [| congruence].
    destruct (decs gk') as [k1|] eqn:Dk1; [| congruence].
    rewrite geval_if, geval_prim. simpl (gevals _ _ _). cbn [prim_sem]. rewrite Dk1, Dk.
    cbn [gstep row_eqb]. rewrite ?Dk1, ?Dk. destruct (vals_eqb k1 k); cbn; reflexivity.
Qed.

(** What grouping computes, on the values the natives stand for. *)
Definition plt (a b : list value * value) : Prop :=
  match vals_cmp (fst a) (fst b) with Eq => value_cmp (snd a) (snd b) = Lt | Lt => True | Gt => False end.

Definition klt (a b : list value * list value) : Prop := vals_cmp (fst a) (fst b) = Lt.

Definition vals_of (k : list value) (Ld : list (list value * value)) : list value :=
  map snd (filter (fun kv => vals_eqb (fst kv) k) Ld).

Lemma vals_of_cons : forall k2 kx vx L,
  vals_of k2 ((kx, vx) :: L) = if vals_eqb kx k2 then vx :: vals_of k2 L else vals_of k2 L.
Proof. intros. unfold vals_of. cbn. destruct (vals_eqb kx k2); reflexivity. Qed.

Lemma vals_eqb_true : forall a b, vals_eqb a b = true <-> a = b.
Proof. intros a b. unfold vals_eqb. destruct (list_eq_dec value_eq_dec a b); split; congruence. Qed.

Lemma vals_cmp_refl : forall a, vals_cmp a a = Eq.
Proof. intros a. rewrite vals_cmp_enc. apply value_cmp_refl. Qed.

Lemma vals_cmp_antisym : forall a b, vals_cmp b a = CompOpp (vals_cmp a b).
Proof. intros a b. rewrite !vals_cmp_enc. apply value_cmp_antisym. Qed.

Lemma vals_cmp_trans : forall a b c, vals_cmp a b = Lt -> vals_cmp b c = Lt -> vals_cmp a c = Lt.
Proof. intros a b c. rewrite !vals_cmp_enc. apply value_cmp_trans. Qed.

Lemma vals_cmp_le_lt : forall a b c, vals_cmp a b <> Gt -> vals_cmp b c = Lt -> vals_cmp a c = Lt.
Proof.
  intros a b c H1 H2. destruct (vals_cmp a b) eqn:E.
  - apply vals_cmp_eq in E. subst. exact H2.
  - exact (vals_cmp_trans _ _ _ E H2).
  - congruence.
Qed.

(** In a sorted list of pairs, every key is at least the first one. *)
Lemma plt_keys_ge : forall k1 v1 Ld kx vx, StronglySorted plt ((k1, v1) :: Ld) -> In (kx, vx) Ld -> vals_cmp k1 kx <> Gt.
Proof.
  intros k1 v1 Ld kx vx S Hin. inversion S as [| ? ? S' F]; subst. rewrite Forall_forall in F.
  specialize (F _ Hin). unfold plt in F. cbn in F. destruct (vals_cmp k1 kx); congruence.
Qed.

Theorem gfold_spec : forall nk L Ld, all_some (map (pdec nk) L) = Some Ld -> StronglySorted plt Ld ->
  exists Gd, all_some (map (gdec nk) (gfold L)) = Some Gd /\ StronglySorted klt Gd /\
    (forall k vs, In (k, vs) Gd <-> In k (map fst Ld) /\ vs = vals_of k Ld) /\
    match Ld with [] => Gd = [] | (k0, _) :: _ => exists vs0 rest, Gd = (k0, vs0) :: rest end.
Proof.
  intros nk L. induction L as [|p L IH]; intros Ld H S; cbn in H.
  - injection H as <-. exists []. split; [reflexivity |]. split; [constructor |]. split; [| reflexivity].
    intros k vs. cbn. tauto.
  - destruct (pdec nk p) as [[k v]|] eqn:Ep; [| discriminate].
    destruct (all_some (map (pdec nk) L)) as [Ld'|] eqn:EL; [| discriminate]. injection H as <-.
    inversion S as [| ? ? S' Fk]; subst.
    destruct (IH Ld' eq_refl S') as [Gd' [Hg' [SG' [Sp' Hd']]]].
    destruct p as [| | | | [| gk0 [| g [| ? ?]]] | | | | |]; cbn in Ep; try discriminate; destruct gk0 as [| | | | gk | | | | |]; cbn in Ep; try discriminate.
    destruct (Nat.eqb (length gk) nk) eqn:Ek; [| discriminate].
    destruct (decs gk) as [k'|] eqn:Dk; [| discriminate]. destruct (dec g) as [v'|] eqn:Dv; [| discriminate].
    injection Ep as -> ->.
    cbn [gfold fold_right]. fold (gfold L).
    assert (Gnew : gdec nk (GT [GT gk; GL [g]]) = Some (k, [v])).
    { cbn. rewrite Ek, Dk. unfold decs. cbn. rewrite Dv. reflexivity. }
    destruct Ld' as [| [k1 v1] Ld''].
    + subst Gd'. destruct (gfold L) as [| g1 rest] eqn:Eg;
        [| exfalso; revert Hg'; cbn; destruct (gdec nk g1); [destruct (all_some (map (gdec nk) rest)) |]; discriminate].
      cbn [gstep]. exists [(k, [v])]. cbn [map all_some]. rewrite Gnew. split; [reflexivity |].
      split; [repeat constructor |]. split; [| eexists; eexists; reflexivity].
      intros k2 vs. unfold vals_of. cbn [map filter fst snd In]. split.
      * intros [Hq | []]. injection Hq as <- <-. rewrite (proj2 (vals_eqb_true k k) eq_refl). cbn. tauto.
      * intros [[<- | []] ->]. rewrite (proj2 (vals_eqb_true k k) eq_refl). cbn. left. reflexivity.
    + destruct Hd' as [vs1 [rest ->]].
      destruct (gfold L) as [| g1 grest] eqn:Eg; [cbn in Hg'; discriminate |].
      cbn [map all_some] in Hg'. destruct (gdec nk g1) as [[k1' vs1']|] eqn:Eg1; [| discriminate].
      destruct (all_some (map (gdec nk) grest)) as [rest0|] eqn:Egr; [| discriminate]. injection Hg' as -> -> ->.
      destruct g1 as [| | | | [| gk1 [| gl [| ? ?]]] | | | | |]; cbn in Eg1; try discriminate;
        destruct gk1 as [| | | | gk1 | | | | |]; cbn in Eg1; try discriminate;
        destruct gl as [| | | | | | | gvs1 | |]; cbn in Eg1; try discriminate.
      destruct (Nat.eqb (length gk1) nk) eqn:Ek1; [| discriminate].
      destruct (decs gk1) as [kk|] eqn:Dk1; [| discriminate]. destruct (decs gvs1) as [vv|] eqn:Dvs1; [| discriminate].
      injection Eg1 as -> ->.
      rewrite Forall_forall in Fk. pose proof (Fk (k1, v1) (or_introl eq_refl)) as P1. unfold plt in P1. cbn in P1.
      assert (Kge : forall kx vx, In (kx, vx) ((k1, v1) :: Ld'') -> vals_cmp k1 kx <> Gt).
      { intros kx vx [Hq | Hin]; [injection Hq as <- <-; rewrite vals_cmp_refl; discriminate | exact (plt_keys_ge k1 v1 Ld'' kx vx S' Hin)]. }
      cbn [gstep row_eqb]. rewrite Dk1, Dk.
      destruct (vals_eqb k1 k) eqn:Eq.
      * (* same key: merged *)
        apply vals_eqb_true in Eq. subst k1.
        exists ((k, v :: vs1) :: rest). cbn [map all_some gdec]. rewrite Ek1, Dk1. unfold decs at 1. cbn [map all_some].
        rewrite Dv. fold (decs gvs1). rewrite Dvs1, Egr. split; [reflexivity |].
        inversion SG' as [| ? ? SG'' FG]; subst. split; [constructor; [exact SG'' | exact FG] |].
        split; [| exists (v :: vs1), rest; reflexivity].
        intros k2 vs. rewrite vals_of_cons. cbn [map fst].
        destruct (vals_eqb k k2) eqn:E2.
        -- apply vals_eqb_true in E2. subst k2.
           assert (Hvs1 : vs1 = vals_of k ((k, v1) :: Ld'')) by exact (proj2 (proj1 (Sp' k vs1) (or_introl eq_refl))).
           split.
           ++ intros [Hq | Hin].
              ** injection Hq as <-. split; [left; reflexivity | rewrite Hvs1; reflexivity].
              ** exfalso. rewrite Forall_forall in FG. specialize (FG (k, vs) Hin). unfold klt in FG. cbn in FG.
                 rewrite vals_cmp_refl in FG. discriminate.
           ++ intros [_ ->]. left. rewrite Hvs1. reflexivity.
        -- assert (Hne : k <> k2) by (intros ->; rewrite (proj2 (vals_eqb_true k2 k2) eq_refl) in E2; discriminate).
           pose proof (Sp' k2 vs) as Spk. cbn [map fst] in Spk.
           split.
           ++ intros [Hq | Hin]; [injection Hq as Hq _; contradiction |].
              destruct (proj1 Spk (or_intror Hin)) as [Hk Hv]. split; [right; exact Hk | exact Hv].
           ++ intros [[Hk | Hk] Hv]; [contradiction |].
              destruct (proj2 Spk (conj Hk Hv)) as [Hq | Hin]; [injection Hq as Hq _; contradiction | right; exact Hin].
      * (* a new key, before every other *)
        assert (Klt : vals_cmp k k1 = Lt).
        { destruct (vals_cmp k k1) eqn:Ec; try contradiction; [| reflexivity].
          apply vals_cmp_eq in Ec. rewrite Ec, (proj2 (vals_eqb_true k1 k1) eq_refl) in Eq. discriminate. }
        exists ((k, [v]) :: (k1, vs1) :: rest).
        cbn [map all_some]. rewrite Gnew. cbn [gdec]. rewrite Ek1, Dk1, Dvs1, Egr. split; [reflexivity |].
        split.
        { constructor; [exact SG' |]. constructor; [unfold klt; exact Klt |].
          inversion SG' as [| ? ? _ FG]; subst. rewrite Forall_forall in FG |- *. intros [kx vsx] Hin.
          unfold klt. cbn. apply (vals_cmp_trans k k1 kx Klt). exact (FG _ Hin). }
        split; [| exists [v], ((k1, vs1) :: rest); reflexivity].
        assert (Hnone : forall kx vx, In (kx, vx) ((k1, v1) :: Ld'') -> vals_eqb kx k = false).
        { intros kx vx Hin. destruct (vals_eqb kx k) eqn:E; [| reflexivity]. apply vals_eqb_true in E. subst kx.
          specialize (Kge k vx Hin). rewrite (vals_cmp_antisym k k1), Klt in Kge. cbn in Kge. congruence. }
        intros k2 vs. rewrite vals_of_cons. cbn [map fst].
        destruct (vals_eqb k k2) eqn:E2.
        -- apply vals_eqb_true in E2. subst k2.
           assert (Hv0 : vals_of k ((k1, v1) :: Ld'') = []).
           { unfold vals_of. rewrite (filter_ext_in _ (fun _ => false)) by (intros [kx vx] Hin; exact (Hnone kx vx Hin)).
             rewrite filter_false. reflexivity. }
           rewrite Hv0. split.
           ++ intros [Hq | Hin]; [injection Hq as <-; split; [left; reflexivity | reflexivity] |].
              exfalso. destruct (proj1 (Sp' k vs) Hin) as [Hk _]. apply in_map_iff in Hk as [[kx vx] [Hkx Hin']].
              cbn in Hkx. subst kx. specialize (Hnone k vx Hin'). rewrite (proj2 (vals_eqb_true k k) eq_refl) in Hnone. discriminate.
           ++ intros [_ ->]. left. reflexivity.
        -- assert (Hne : k <> k2) by (intros ->; rewrite (proj2 (vals_eqb_true k2 k2) eq_refl) in E2; discriminate).
           split.
           ++ intros [Hq | Hin]; [injection Hq as Hq _; contradiction |].
              destruct (proj1 (Sp' k2 vs) Hin) as [Hk Hv]. split; [right; exact Hk | exact Hv].
           ++ intros [[Hk | Hk] Hv]; [contradiction |]. right. apply (proj2 (Sp' k2 vs)). split; [exact Hk | exact Hv].
Qed.

(** *** Sorting pairs *)

Definition good_pair (nk : nat) (p : gv) : Prop := pdec nk p <> None.

Lemma pdec_inv : forall nk p kv, pdec nk p = Some kv ->
  exists gk g, p = GT [GT gk; g] /\ length gk = nk /\ decs gk = Some (fst kv) /\ dec g = Some (snd kv).
Proof.
  intros nk p [k v] H.
  destruct p as [| | | | [| gk0 [| g [| ? ?]]] | | | | |]; cbn in H; try discriminate;
    destruct gk0 as [| | | | gk | | | | |]; cbn in H; try discriminate.
  destruct (Nat.eqb (length gk) nk) eqn:E; [| discriminate]. apply PeanoNat.Nat.eqb_eq in E.
  destruct (decs gk) as [k'|] eqn:Dk; [| discriminate]. destruct (dec g) as [v'|] eqn:Dv; [| discriminate].
  injection H as <- <-. exists gk, g. auto.
Qed.

Lemma pair_cmp_dec : forall nk a b ka va kb vb, pdec nk a = Some (ka, va) -> pdec nk b = Some (kb, vb) ->
  pair_cmp a b = match vals_cmp ka kb with Eq => value_cmp va vb | c => c end.
Proof.
  intros nk a b ka va kb vb Ha Hb.
  destruct (pdec_inv nk a _ Ha) as [gka [ga [-> [_ [Dka Dva]]]]]. destruct (pdec_inv nk b _ Hb) as [gkb [gb [-> [_ [Dkb Dvb]]]]].
  cbn in Dka, Dva, Dkb, Dvb. unfold pair_cmp, row_cmp, gcmp. rewrite Dka, Dkb, Dva, Dvb. reflexivity.
Qed.

Lemma lex_cases : forall c d, match c with Eq => d | Lt => Lt | Gt => Gt end = Lt <-> c = Lt \/ (c = Eq /\ d = Lt).
Proof. intros [] []; cbn; intuition congruence. Qed.

Lemma sort_pairs_ok : forall nk l, Forall (good_pair nk) l ->
  StronglySorted (fun a b => pair_cmp a b = Lt) (sort_dedup pair_cmp l) /\
  (forall y, In y (sort_dedup pair_cmp l) <-> In y l).
Proof.
  intros nk. apply (sort_dedup_ok pair_cmp (good_pair nk)).
  - intros a b Ha Hb E. unfold good_pair in *.
    destruct (pdec nk a) as [[ka va]|] eqn:Pa; [| congruence]. destruct (pdec nk b) as [[kb vb]|] eqn:Pb; [| congruence].
    rewrite (pair_cmp_dec nk a b ka va kb vb Pa Pb) in E.
    destruct (vals_cmp ka kb) eqn:Ek; try discriminate. apply vals_cmp_eq in Ek. apply value_cmp_eq in E. subst.
    destruct (pdec_inv nk a _ Pa) as [gka [ga [-> [_ [Dka Dva]]]]]. destruct (pdec_inv nk b _ Pb) as [gkb [gb [-> [_ [Dkb Dvb]]]]].
    cbn in *. rewrite (decs_inj _ _ _ Dka Dkb), (dec_inj _ _ _ Dva Dvb). reflexivity.
  - intros a Ha. unfold good_pair in Ha. destruct (pdec nk a) as [[ka va]|] eqn:Pa; [| congruence].
    rewrite (pair_cmp_dec nk a a ka va ka va Pa Pa), vals_cmp_refl. apply value_cmp_refl.
  - intros a b Ha Hb. unfold good_pair in *.
    destruct (pdec nk a) as [[ka va]|] eqn:Pa; [| congruence]. destruct (pdec nk b) as [[kb vb]|] eqn:Pb; [| congruence].
    rewrite (pair_cmp_dec nk a b ka va kb vb Pa Pb), (pair_cmp_dec nk b a kb vb ka va Pb Pa).
    rewrite (vals_cmp_antisym ka kb), (value_cmp_antisym va vb). destruct (vals_cmp ka kb); reflexivity.
  - intros a b c Ha Hb Hc Hab Hbc. unfold good_pair in *.
    destruct (pdec nk a) as [[ka va]|] eqn:Pa; [| congruence]. destruct (pdec nk b) as [[kb vb]|] eqn:Pb; [| congruence].
    destruct (pdec nk c) as [[kc vc]|] eqn:Pc; [| congruence].
    rewrite (pair_cmp_dec nk a b ka va kb vb Pa Pb) in Hab. rewrite (pair_cmp_dec nk b c kb vb kc vc Pb Pc) in Hbc.
    rewrite (pair_cmp_dec nk a c ka va kc vc Pa Pc). apply lex_cases in Hab, Hbc. apply lex_cases.
    destruct Hab as [Hab | [Hab Vab]]; destruct Hbc as [Hbc | [Hbc Vbc]].
    + left. exact (vals_cmp_trans _ _ _ Hab Hbc).
    + left. apply vals_cmp_eq in Hbc. subst. exact Hab.
    + left. apply vals_cmp_eq in Hab. subst. exact Hbc.
    + right. apply vals_cmp_eq in Hab. apply vals_cmp_eq in Hbc. subst. split; [apply vals_cmp_refl |].
      exact (value_cmp_trans _ _ _ Vab Vbc).
Qed.

Lemma all_some_in_iff : forall {A B} (f : A -> option B) l ys y, all_some (map f l) = Some ys ->
  In y ys <-> exists x, In x l /\ f x = Some y.
Proof.
  intros A B f l. induction l as [|a l IH]; intros ys y H; cbn in H.
  - injection H as <-. cbn. split; [intros [] | intros [x [[] _]]].
  - destruct (f a) as [b|] eqn:Fa; [| discriminate]. destruct (all_some (map f l)) as [bs|] eqn:Fl; [| discriminate].
    injection H as <-. cbn. rewrite (IH bs y eq_refl). split.
    + intros [<- | [x [Hx Fx]]]; [exists a; auto | exists x; auto].
    + intros [x [[<- | Hx] Fx]]; [left; congruence | right; exists x; auto].
Qed.

Lemma ss_map : forall {A B} (R : A -> A -> Prop) (R' : B -> B -> Prop) (f : A -> option B) l ys,
  StronglySorted R l -> all_some (map f l) = Some ys ->
  (forall a b x y, In a l -> In b l -> R a b -> f a = Some x -> f b = Some y -> R' x y) ->
  StronglySorted R' ys.
Proof.
  intros A B R R' f l. induction l as [|a l IH]; intros ys S H HR; cbn in H.
  - injection H as <-. constructor.
  - destruct (f a) as [x|] eqn:Fa; [| discriminate]. destruct (all_some (map f l)) as [ys'|] eqn:Fl; [| discriminate].
    injection H as <-. inversion S as [| ? ? S' F]; subst. constructor.
    + apply (IH ys' S' eq_refl). intros a' b' x' y' Ha Hb. apply HR; right; assumption.
    + rewrite Forall_forall in *. intros y Hy.
      destruct (proj1 (all_some_in_iff f l ys' y Fl) Hy) as [b [Hb Fb]].
      exact (HR a b x y (or_introl eq_refl) (or_intror Hb) (F b Hb) Fa Fb).
Qed.

(** *** Rows of groups *)

Lemma gevals_projs : forall G rho e gk n, length gk = n -> geval G rho e = Some (GT gk) ->
  gevals G rho (map (fun i => XProj n i e) (seq 0 n)) = Some gk.
Proof.
  intros G rho e gk n Hn He.
  assert (H : forall k, k <= n -> gevals G rho (map (fun i => XProj n i e) (seq (n - k) k)) = Some (skipn (n - k) gk)).
  { induction k as [|k IH]; intros Hk.
    - cbn. rewrite PeanoNat.Nat.sub_0_r, skipn_all2 by lia. reflexivity.
    - replace (seq (n - S k) (S k)) with ((n - S k) :: seq (n - k) k) by (cbn; f_equal; f_equal; lia).
      cbn [map gevals]. rewrite geval_proj, He, (proj2 (PeanoNat.Nat.eqb_eq _ _) Hn).
      rewrite (nth_error_nth gk (n - S k)) by lia. rewrite IH by lia.
      rewrite (skipn_nth gk (n - S k)) by lia. replace (S (n - S k)) with (n - k) by lia. reflexivity. }
  specialize (H n (le_n n)). rewrite PeanoNat.Nat.sub_diag in H. exact H.
Qed.

Lemma rows_of_groups_ok : forall G rho e nk gs Gd,
  geval G rho e = Some (GL gs) -> all_some (map (gdec nk) gs) = Some Gd ->
  exists rows, geval G rho (rows_of_groups nk e) = Some (GL rows) /\
    all_some (map row_args rows) = Some (map (fun kv => fst kv ++ [list_to_value (snd kv)]) Gd).
Proof.
  intros G rho e nk gs Gd He Hd. unfold rows_of_groups. rewrite geval_foldr, He. cbn [geval]. clear He.
  revert Gd Hd. induction gs as [|g gs IH]; intros Gd Hd; cbn in Hd.
  - injection Hd as <-. exists []. auto.
  - destruct (gdec nk g) as [[k vs]|] eqn:Eg; [| discriminate].
    destruct (all_some (map (gdec nk) gs)) as [Gd'|] eqn:Egs; [| discriminate]. injection Hd as <-.
    destruct (IH Gd' eq_refl) as [rows [Hr Hrd]].
    cbn [foldr_go]. rewrite Hr.
    destruct g as [| | | | [| gk0 [| gl [| ? ?]]] | | | | |]; cbn in Eg; try discriminate;
      destruct gk0 as [| | | | gk | | | | |]; cbn in Eg; try discriminate;
      destruct gl as [| | | | | | | gvs | |]; cbn in Eg; try discriminate.
    destruct (Nat.eqb (length gk) nk) eqn:En; [| discriminate]. apply PeanoNat.Nat.eqb_eq in En.
    destruct (decs gk) as [k'|] eqn:Dk; [| discriminate]. destruct (decs gvs) as [vs'|] eqn:Dvs; [| discriminate].
    injection Eg as <- <-.
    rewrite geval_cons, geval_tup, gevals_app.
    rewrite (gevals_projs G _ (XProj 2 0 (XVar 0)) gk nk En) by reflexivity.
    cbn [gevals geval nth_error length Nat.eqb]. cbn [Nat.eqb nth_error].
    eexists. split; [reflexivity |].
    cbn [map all_some row_args]. unfold decs at 1. rewrite map_app, all_some_app. fold (decs gk). rewrite Dk.
    cbn [map all_some]. rewrite dec_gl, Dvs, Hrd. reflexivity.
Qed.

(** *** Aggregate rules *)

Lemma foldr_cons_app : forall G rho rows acc,
  foldr_go G rho (XCons (XVar 0) (XVar 1)) (GL acc) rows = Some (GL (rows ++ acc)).
Proof. intros G rho rows acc. induction rows as [|x rows IH]; [reflexivity |]. cbn. rewrite IH. reflexivity. Qed.

Lemma ss_filter : forall {A} (R : A -> A -> Prop) (p : A -> bool) l, StronglySorted R l -> StronglySorted R (filter p l).
Proof.
  intros A R p l S. induction S as [| x l S IH F]; [constructor |]. cbn. destruct (p x); [| exact IH].
  constructor; [exact IH |]. rewrite Forall_forall in *. intros y Hy. apply filter_In in Hy as [Hy _]. apply F, Hy.
Qed.

Lemma vals_of_sorted : forall Ld k, StronglySorted plt Ld -> StronglySorted vlt (vals_of k Ld).
Proof.
  intros Ld k S. unfold vals_of. apply (ss_map plt vlt (fun kv => Some (snd kv)) (filter (fun kv => vals_eqb (fst kv) k) Ld)).
  - apply ss_filter, S.
  - clear S. induction (filter (fun kv => vals_eqb (fst kv) k) Ld) as [|x l IH]; [reflexivity |]. cbn. rewrite IH. reflexivity.
  - intros a b x y Ha Hb Hab Fa Fb. injection Fa as <-. injection Fb as <-.
    apply filter_In in Ha as [_ Ea]. apply filter_In in Hb as [_ Eb]. apply vals_eqb_true in Ea, Eb.
    unfold plt in Hab. rewrite Ea, Eb, vals_cmp_refl in Hab. exact Hab.
Qed.

Lemma vals_of_group : forall Ld ps k, StronglySorted plt Ld -> (forall x, In x Ld <-> In x ps) ->
  vals_of k Ld = group ps k.
Proof.
  intros Ld ps k S H. apply sorted_unique; [apply vals_of_sorted, S | apply canon_sorted |].
  intros v. unfold vals_of, group. rewrite canon_in, in_flat_map, in_map_iff. split.
  - intros [[k' v'] [<- Hin]]. apply filter_In in Hin as [Hin E]. exists (k', v'). split; [apply H, Hin |].
    cbn in *. rewrite E. left. reflexivity.
  - intros [[k' v'] [Hin Hv]]. cbn in Hv. destruct (vals_eqb k' k) eqn:E; [| destruct Hv].
    destruct Hv as [<- | []]. exists (k', v'). split; [reflexivity |]. apply filter_In. split; [apply H, Hin | exact E].
Qed.

Lemma pairs_rows : forall nk (cks : list cexpr) (ce : cexpr) sols outs,
  Forall2 (fun sv out => exists g k v, out = [g] /\ pdec nk g = Some (k, v) /\ ceval_list sv cks = Some k /\ ceval sv ce = Some v)
    sols outs ->
  Forall (good_pair nk) (concat outs) /\
  all_some (map (pdec nk) (concat outs)) =
    Some (flat_map (fun sv => match ceval_list sv cks, ceval sv ce with Some k, Some v => [(k, v)] | _, _ => [] end) sols).
Proof.
  intros nk cks ce sols outs F. induction F as [| sv out sols outs [g [k [v [-> [Pg [Ck Cv]]]]]] F [IHg IHd]].
  - split; [constructor | reflexivity].
  - cbn. split; [constructor; [unfold good_pair; congruence | exact IHg] |]. rewrite Pg, IHd, Ck, Cv. reflexivity.
Qed.

Lemma cg_rule_agg : forall C r p cx ts e pc G d acc res,
  gbody sel0 [] (body r) = (p, cx) -> ragg r = Some e -> tyof C (head r) = Some ts ->
  S (length (head_args r)) = length ts ->
  cg_plan C 0 p (fun ns =>
    do ks <- all_some (map (cg_expr ns S) (map (cexp cx) (head_args r)));
    do v <- cg_expr ns S (cexp cx e);
    Some (XCons (XTup [XTup ks; v]) (XVar 0))) = Some pc ->
  tabs_ok G C d -> arity_ok C d -> StronglySorted flt d ->
  geval G [GL acc]
    (XFoldR (rows_of_groups (length (head_args r))
               (group_code (XPrim (PSortPairs (firstn (length (head_args r)) ts) (elem_ty (last ts TUnit)))
                              [XWith [XNil] pc])))
            (XVar 0) (XCons (XVar 0) (XVar 1))) = Some res ->
  exists out vss, res = GL (out ++ acc) /\ all_some (map row_args out) = Some vss /\
    Forall (fun vs => length vs = length ts) vss /\
    (forall vs, In vs vss <-> In (head r, vs) (rule_out d r)).
Proof.
  intros C r p cx ts e pc G d acc res Hb Hag Hts Hlen Hpc Ht Ha Sd Hg.
  set (nk := length (head_args r)) in *.
  set (cks := map (cexp cx) (head_args r)). set (ce := cexp cx e).
  set (E3 := XPrim (PSortPairs (firstn nk ts) (elem_ty (last ts TUnit))) [XWith [XNil] pc]) in *.
  (* the pairs the body adds *)
  assert (HHD : forall sv svn acc' res' hc, Forall2 decR svn sv ->
            (fun ns => do ks <- all_some (map (cg_expr ns S) cks); do v <- cg_expr ns S ce;
                       Some (XCons (XTup [XTup ks; v]) (XVar 0))) (length sv) = Some hc ->
            geval G (GL acc' :: svn) hc = Some res' ->
            exists out, res' = GL (out ++ acc') /\
              (exists g k v, out = [g] /\ pdec nk g = Some (k, v) /\ ceval_list sv cks = Some k /\ ceval sv ce = Some v)).
  { intros sv svn acc' res' hc F Hhc Hg'.
    cbv beta in Hhc. destruct (all_some (map (cg_expr (length sv) S) cks)) as [ks|] eqn:Eks; [| cbn in Hhc; discriminate].
    cbn [obind] in Hhc. destruct (cg_expr (length sv) S ce) as [vx|] eqn:Ev; [| cbn in Hhc; discriminate].
    cbn [obind] in Hhc. injection Hhc as <-.
    rewrite geval_cons, geval_tup in Hg'. cbn [gevals] in Hg'. rewrite geval_tup in Hg'.
    destruct (gevals G (GL acc' :: svn) ks) as [gks|] eqn:Gks; [| cbn in Hg'; discriminate].
    destruct (geval G (GL acc' :: svn) vx) as [gv'|] eqn:Gv; [| cbn in Hg'; discriminate].
    cbn in Hg'. injection Hg' as <-.
    destruct (cg_exprs_ok cks (length sv) S ks G _ sv gks Eks (envr_slots svn sv acc' F) Gks) as [k [Dk Ck]].
    destruct (cg_expr_ok ce (length sv) S vx G _ sv gv' Ev (envr_slots svn sv acc' F) Gv) as [v [Dv Cv]].
    exists [GT [GT gks; gv']]. split; [reflexivity |]. exists (GT [GT gks; gv']), k, v. split; [reflexivity |].
    split; [| split; assumption].
    cbn. assert (Lk : length gks = nk).
    { rewrite (decs_length _ _ Dk), (ceval_list_length _ _ _ Ck). unfold cks, nk. apply length_map. }
    rewrite (proj2 (PeanoNat.Nat.eqb_eq _ _) Lk), Dk, Dv. reflexivity. }
  (* take the evaluation apart *)
  rewrite geval_foldr in Hg.
  destruct (geval G [GL acc] (rows_of_groups nk (group_code E3))) as [[| | | | | | | rows | |]|] eqn:Hrg; try discriminate.
  cbn [geval nth_error] in Hg. rewrite foldr_cons_app in Hg. injection Hg as <-.
  pose proof Hrg as Hrg0. unfold rows_of_groups in Hrg. rewrite geval_foldr in Hrg.
  destruct (geval G [GL acc] (group_code E3)) as [[| | | | | | | gs | |]|] eqn:Hgc; try discriminate.
  pose proof Hgc as Hgc0. unfold group_code in Hgc. rewrite geval_foldr in Hgc.
  destruct (geval G [GL acc] E3) as [[| | | | | | | S' | |]|] eqn:HE3; try discriminate.
  pose proof HE3 as HE30. unfold E3 in HE3. rewrite geval_prim in HE3. cbn [gevals] in HE3. rewrite geval_with in HE3.
  cbn [gevals geval nth_error] in HE3.
  destruct (geval G [GL []] pc) as [[| | | | | | | P | |]|] eqn:Hp; try discriminate.
  cbn [prim_sem] in HE3. injection HE3 as HS'. symmetry in HS'.
  destruct (cg_plan_ok p C 0 _ pc Hpc G d _ Ht Ha Sd HHD [] [] [] _ eq_refl (Forall2_nil _) Hp) as [outs [HP Fo]].
  rewrite app_nil_r in HP. injection HP as HP.
  destruct (pairs_rows nk cks ce _ outs Fo) as [Good Hpd]. rewrite <- HP in Good, Hpd.
  set (ps := flat_map (fun sv => match ceval_list sv cks, ceval sv ce with Some k, Some v => [(k, v)] | _, _ => [] end)
                      (gexec (tsrc d) p [])) in *.
  destruct (sort_pairs_ok nk P Good) as [SS SI]. rewrite <- HS' in SS, SI.
  assert (GoodS : Forall (good_pair nk) S') by (rewrite Forall_forall in *; intros y Hy; apply Good, SI, Hy).
  (* the sorted pairs, decoded *)
  assert (HLd : exists Ld, all_some (map (pdec nk) S') = Some Ld).
  { clear -GoodS. induction GoodS as [| x l Hx F [Ld IH]]; [exists []; reflexivity |].
    unfold good_pair in Hx. destruct (pdec nk x) as [kv|] eqn:Ex; [| congruence].
    exists (kv :: Ld). cbn. rewrite Ex, IH. reflexivity. }
  destruct HLd as [Ld HLd].
  assert (SLd : StronglySorted plt Ld).
  { apply (ss_map _ plt (pdec nk) S' Ld SS HLd). intros a b [ka va] [kb vb] _ _ Hab Pa Pb.
    rewrite (pair_cmp_dec nk a b ka va kb vb Pa Pb) in Hab. unfold plt. cbn.
    apply lex_cases in Hab. destruct Hab as [H1 | [H1 H2]]; rewrite H1; auto. }
  assert (ILd : forall x, In x Ld <-> In x ps).
  { intros x. rewrite (all_some_in_iff _ _ _ x HLd), (all_some_in_iff _ _ _ x Hpd). split.
    - intros [y [Hy Py]]. exists y. split; [apply SI, Hy | exact Py].
    - intros [y [Hy Py]]. exists y. split; [apply SI, Hy | exact Py]. }
  destruct (gfold_spec nk S' Ld HLd SLd) as [Gd [HGd [SGd [SpG _]]]].
  rewrite (group_code_sim G [GL acc] E3 nk S' GoodS HE30) in Hgc0. injection Hgc0 as <-.
  destruct (rows_of_groups_ok G [GL acc] (group_code E3) nk (gfold S') Gd
              (group_code_sim G [GL acc] E3 nk S' GoodS HE30) HGd) as [rows' [Hr' Hrd]].
  rewrite Hr' in Hrg0. injection Hrg0 as ->.
  exists rows, (map (fun kv => fst kv ++ [list_to_value (snd kv)]) Gd). split; [reflexivity |]. split; [exact Hrd |].
  split.
  - apply Forall_forall. intros vs Hvs. apply in_map_iff in Hvs as [[k vsk] [<- Hin]].
    apply SpG in Hin as [Hk _]. apply in_map_iff in Hk as [[k' v'] [Hk' Hin]]. cbn in Hk'. subst k'.
    apply ILd in Hin. unfold ps in Hin. apply in_flat_map in Hin as [sv [_ Hin]].
    destruct (ceval_list sv cks) as [k'|] eqn:Ck; [| contradiction]. destruct (ceval sv ce); [| contradiction].
    destruct Hin as [Hq | []]. injection Hq as Hkk _. subst. cbn [fst snd].
    rewrite length_app, (ceval_list_length _ _ _ Ck). cbn. unfold cks. rewrite length_map. lia.
  - intros vs. rewrite <- (gplan_out_iff sel0 (tsrc d) d r (head r, vs) (tsrc_ok d) sel0_incl).
    unfold gcompile. rewrite Hb. unfold gplan_out. cbn [gr_plan gr_args gr_agg gr_head]. rewrite Hag. cbn [option_map].
    fold cks ce. fold ps. rewrite in_apply_agg_ps, in_map_iff. split.
    + intros [[k vsk] [<- Hin]]. apply SpG in Hin as [Hk ->]. exists k. split.
      * apply in_map_iff in Hk as [[k' v'] [Hk' Hin]]. cbn in Hk'. subst k'. apply in_map_iff.
        exists (k, v'). split; [reflexivity | apply ILd, Hin].
      * cbn [fst snd]. rewrite (vals_of_group Ld ps k SLd ILd). reflexivity.
    + intros [k [Hk Hq]]. injection Hq as ->. exists (k, vals_of k Ld). split.
      * cbn [fst snd]. rewrite (vals_of_group Ld ps k SLd ILd). reflexivity.
      * apply SpG. split; [| reflexivity]. apply in_map_iff in Hk as [[k' v'] [Hk' Hin]]. cbn in Hk'. subst k'.
        apply in_map_iff. exists (k, v'). split; [reflexivity | apply ILd, Hin].
Qed.

(** A rule's code adds exactly its facts' arguments, as rows. *)
Theorem cg_rule_ok : forall C r code G d acc res ts,
  cg_rule C r = Some code -> tyof C (head r) = Some ts ->
  tabs_ok G C d -> arity_ok C d -> StronglySorted flt d ->
  geval G [GL acc] code = Some res ->
  exists out vss, res = GL (out ++ acc) /\ all_some (map row_args out) = Some vss /\
    Forall (fun vs => length vs = length ts) vss /\
    (forall vs, In vs vss <-> In (head r, vs) (rule_out d r)).
Proof.
  intros C r code G d acc res ts Hc Hts Ht Ha Sd Hg. unfold cg_rule in Hc.
  destruct (gbody sel0 [] (body r)) as [p cx] eqn:Hb. rewrite Hts in Hc. cbn [obind] in Hc.
  destruct (ragg r) as [e|] eqn:Hag.
  - destruct (Nat.eqb (S (length (head_args r))) (length ts)) eqn:Hl; [| discriminate]. cbn [negb] in Hc.
    apply PeanoNat.Nat.eqb_eq in Hl.
    match type of Hc with obind ?o _ = _ => destruct o as [pc|] eqn:Hpc; [| discriminate] end.
    cbn [obind] in Hc. injection Hc as <-.
    exact (cg_rule_agg C r p cx ts e pc G d acc res Hb Hag Hts Hl Hpc Ht Ha Sd Hg).
  - destruct (Nat.eqb (length (head_args r)) (length ts)) eqn:Hl; [| discriminate]. cbn [negb] in Hc.
    apply PeanoNat.Nat.eqb_eq in Hl.
    exact (cg_rule_plain C r p cx ts code G d acc res Hb Hag Hts Hl Hc Ht Ha Sd Hg).
Qed.

(** ** Head tables: rules' rows merged in *)

Lemma row_cmp_heq : forall a b, good_row a -> good_row b -> row_cmp a b = Eq -> a = b.
Proof.
  intros a b [l1 [u [-> H1]]] [l2 [w [-> H2]]] E. rewrite (row_cmp_dec _ _ _ _ H1 H2) in E.
  apply vals_cmp_eq in E. subst w. rewrite (decs_inj _ _ _ H1 H2). reflexivity.
Qed.

Lemma row_cmp_hrefl : forall a, good_row a -> row_cmp a a = Eq.
Proof. intros a [l1 [u [-> H1]]]. rewrite (row_cmp_dec _ _ _ _ H1 H1), vals_cmp_enc. apply value_cmp_refl. Qed.

Lemma row_cmp_hanti : forall a b, good_row a -> good_row b -> row_cmp b a = CompOpp (row_cmp a b).
Proof.
  intros a b [l1 [u [-> H1]]] [l2 [w [-> H2]]]. rewrite (row_cmp_dec _ _ _ _ H1 H2), (row_cmp_dec _ _ _ _ H2 H1).
  rewrite !vals_cmp_enc. apply value_cmp_antisym.
Qed.

Lemma row_cmp_htrans : forall a b c, good_row a -> good_row b -> good_row c -> row_cmp a b = Lt -> row_cmp b c = Lt -> row_cmp a c = Lt.
Proof.
  intros a b c [l1 [u [-> H1]]] [l2 [w [-> H2]]] [l3 [x [-> H3]]].
  rewrite (row_cmp_dec _ _ _ _ H1 H2), (row_cmp_dec _ _ _ _ H2 H3), (row_cmp_dec _ _ _ _ H1 H3).
  rewrite !vals_cmp_enc. apply value_cmp_trans.
Qed.

Definition nlt (a b : gv) : Prop := row_cmp a b = Lt.

Lemma good_rows : forall gs vss, all_some (map row_args gs) = Some vss -> Forall good_row gs.
Proof.
  intros gs. induction gs as [|g gs IH]; intros vss H; [constructor |]. cbn in H.
  destruct (row_args g) as [vs|] eqn:Eg; [| discriminate].
  destruct (all_some (map row_args gs)) as [vss'|] eqn:E; [| discriminate].
  constructor; [| apply (IH vss' eq_refl)].
  destruct g as [| | | | l | | | | |]; try discriminate. exists l, vs. auto.
Qed.

Lemma rows_native_sorted : forall gs vss, all_some (map row_args gs) = Some vss ->
  StronglySorted rlt vss -> StronglySorted nlt gs.
Proof.
  intros gs. induction gs as [|g gs IH]; intros vss H S; [constructor |]. cbn in H.
  destruct (row_args g) as [vs|] eqn:Eg; [| discriminate].
  destruct (all_some (map row_args gs)) as [vss'|] eqn:E; [| discriminate]. injection H as <-.
  inversion S as [| ? ? S' F]; subst. constructor; [apply (IH vss' eq_refl S') |].
  rewrite Forall_forall in *. intros h Hh. destruct (all_some_in row_args gs vss' h E Hh) as [w [Ew Iw]].
  destruct g as [| | | | l1 | | | | |]; try discriminate. destruct h as [| | | | l2 | | | | |]; try discriminate.
  unfold nlt. rewrite (row_cmp_dec _ _ _ _ Eg Ew). apply F, Iw.
Qed.

Lemma rows_decoded_sorted : forall gs vss, all_some (map row_args gs) = Some vss ->
  StronglySorted nlt gs -> StronglySorted rlt vss.
Proof.
  intros gs vss H S. apply (ss_map nlt rlt row_args gs vss S H). intros a b x y _ _ Hab Ha Hb.
  destruct a as [| | | | l1 | | | | |]; try discriminate. destruct b as [| | | | l2 | | | | |]; try discriminate.
  unfold nlt in Hab. rewrite (row_cmp_dec _ _ _ _ Ha Hb) in Hab. exact Hab.
Qed.

Lemma decoded_exists : forall gs, Forall good_row gs -> exists vss, all_some (map row_args gs) = Some vss.
Proof.
  intros gs F. induction F as [| g gs [l [vs [-> Hl]]] F [vss IH]]; [exists []; reflexivity |].
  exists (vs :: vss). cbn. rewrite Hl, IH. reflexivity.
Qed.

Lemma decoded_in : forall gs vss vs, all_some (map row_args gs) = Some vss ->
  In vs vss <-> exists g, In g gs /\ row_args g = Some vs.
Proof. intros. apply all_some_in_iff. exact H. Qed.

(** If merging the rules' rows into [base] evaluates, so does [base]. *)
Lemma cg_merge_base : forall ctx ts rs base code G rho res,
  cg_merge ctx ts rs base = Some code -> geval G rho code = Some res -> exists b, geval G rho base = Some b.
Proof.
  intros ctx ts rs. induction rs as [|r rs IH]; intros base code G rho res Hc Hg; cbn [cg_merge] in Hc.
  - injection Hc as <-. eauto.
  - destruct (cg_rule (ctx r) r) as [c|] eqn:Ec; [| discriminate]. cbn [obind] in Hc.
    destruct (IH _ code G rho res Hc Hg) as [b Hb]. rewrite geval_prim in Hb. cbn [gevals] in Hb.
    destruct (geval G rho base) as [b0|]; [eauto | discriminate].
Qed.

Theorem cg_merge_ok : forall ctx (dbof : rule -> db) ts rs base code G rho bl bvs,
  cg_merge ctx ts rs base = Some code ->
  (forall r, In r rs -> tabs_ok G (ctx r) (dbof r) /\ arity_ok (ctx r) (dbof r) /\ StronglySorted flt (dbof r) /\
                        tyof (ctx r) (head r) = Some ts) ->
  geval G rho base = Some (GL bl) -> all_some (map row_args bl) = Some bvs -> StronglySorted rlt bvs ->
  Forall (fun vs => length vs = length ts) bvs ->
  forall res, geval G rho code = Some res ->
  exists ol ovs, res = GL ol /\ all_some (map row_args ol) = Some ovs /\ StronglySorted rlt ovs /\
    Forall (fun vs => length vs = length ts) ovs /\
    (forall vs, In vs ovs <-> In vs bvs \/ exists r, In r rs /\ In (head r, vs) (rule_out (dbof r) r)).
Proof.
  intros ctx dbof ts rs. induction rs as [|r rs IH]; intros base code G rho bl bvs Hc Hr Hb Hbd Sb Lb res Hg;
    cbn [cg_merge] in Hc.
  - injection Hc as <-. rewrite Hb in Hg. injection Hg as <-. exists bl, bvs. repeat split; auto.
    + intros [H | [r [[] _]]]. exact H.
  - destruct (cg_rule (ctx r) r) as [c|] eqn:Ec; [| discriminate]. cbn [obind] in Hc.
    destruct (Hr r (or_introl eq_refl)) as [Ht [Ha [Sd Hts]]].
    destruct (cg_merge_base ctx ts rs _ code G rho res Hc Hg) as [b' Hb'].
    pose proof Hb' as Hb'0. rewrite geval_prim in Hb'. cbn [gevals] in Hb'. rewrite Hb in Hb'.
    rewrite geval_prim in Hb'. cbn [gevals] in Hb'. rewrite geval_with in Hb'. cbn [gevals geval nth_error] in Hb'.
    destruct (geval G [GL []] c) as [cr|] eqn:Hcr; [| discriminate].
    destruct (cg_rule_ok (ctx r) r c G (dbof r) [] cr ts Ec Hts Ht Ha Sd Hcr) as [out [vsr [-> [Hod [Lo Io]]]]].
    rewrite app_nil_r in Hb'. cbn [prim_sem] in Hb'. injection Hb' as <-.
    set (so := sort_dedup row_cmp out) in *.
    destruct (sort_rows_ok out (good_rows out vsr Hod)) as [Sso Iso].
    assert (Gso : Forall good_row so) by (apply Forall_forall; intros y Hy; apply Iso in Hy; exact (proj1 (Forall_forall _ _) (good_rows out vsr Hod) y Hy)).
    assert (Gbl : Forall good_row bl) by exact (good_rows bl bvs Hbd).
    set (m := gmerge row_cmp bl so) in *.
    assert (Gm : Forall good_row m).
    { apply Forall_forall. intros y Hy. apply (gmerge_in row_cmp good_row row_cmp_heq bl so Gbl Gso y) in Hy as [Hy | Hy];
        [exact (proj1 (Forall_forall _ _) Gbl y Hy) | exact (proj1 (Forall_forall _ _) Gso y Hy)]. }
    destruct (decoded_exists m Gm) as [mvs Hmd].
    assert (Sm : StronglySorted nlt m).
    { apply (gmerge_sorted row_cmp good_row row_cmp_heq row_cmp_hanti row_cmp_htrans bl so Gbl Gso);
        [apply (rows_native_sorted bl bvs Hbd Sb) | exact Sso]. }
    assert (Im : forall vs, In vs mvs <-> In vs bvs \/ In (head r, vs) (rule_out (dbof r) r)).
    { intros vs. rewrite (decoded_in m mvs vs Hmd), (decoded_in bl bvs vs Hbd), <- Io, (decoded_in out vsr vs Hod).
      split.
      - intros [g [Hg' Rg]]. apply (gmerge_in row_cmp good_row row_cmp_heq bl so Gbl Gso g) in Hg' as [Hg' | Hg'];
          [left | right; apply Iso in Hg']; exists g; auto.
      - intros [[g [Hg' Rg]] | [g [Hg' Rg]]]; exists g; split; auto;
          apply (gmerge_in row_cmp good_row row_cmp_heq bl so Gbl Gso g); [left | right; apply Iso]; exact Hg'. }
    assert (Lm : Forall (fun vs => length vs = length ts) mvs).
    { apply Forall_forall. intros vs Hvs. apply Im in Hvs as [Hvs | Hvs].
      - exact (proj1 (Forall_forall _ _) Lb vs Hvs).
      - apply Io in Hvs. exact (proj1 (Forall_forall _ _) Lo vs Hvs). }
    destruct (IH _ code G rho m mvs Hc (fun r' Hr' => Hr r' (or_intror Hr')) Hb'0 Hmd
                (rows_decoded_sorted m mvs Hmd Sm) Lm res Hg) as [ol [ovs [-> [Hod' [So [Lov Iov]]]]]].
    exists ol, ovs. split; [reflexivity |]. split; [exact Hod' |]. split; [exact So |]. split; [exact Lov |].
    intros vs. rewrite Iov, Im. split.
    + intros [[H | H] | [r' [Hr' H]]]; [left; exact H | right; exists r; split; [left; reflexivity | exact H] |
                                         right; exists r'; split; [right; exact Hr' | exact H]].
    + intros [H | [r' [[<- | Hr'] H]]]; [left; left; exact H | left; right; exact H | right; exists r'; auto].
Qed.

(** ** Strata that read none of their heads *)

Lemma rlt_unique : forall a b, StronglySorted rlt a -> StronglySorted rlt b -> (forall x, In x a <-> In x b) -> a = b.
Proof.
  intros a b Sa Sb H.
  assert (Ha : StronglySorted vlt (map list_to_value a)).
  { apply (ss_map rlt vlt (fun x => Some (list_to_value x)) a); [exact Sa | | ].
    - clear. induction a as [|x a IH]; [reflexivity | cbn; rewrite IH; reflexivity].
    - intros x y u w _ _ Hxy Hu Hw. injection Hu as <-. injection Hw as <-. unfold vlt. rewrite <- vals_cmp_enc. exact Hxy. }
  assert (Hb : StronglySorted vlt (map list_to_value b)).
  { apply (ss_map rlt vlt (fun x => Some (list_to_value x)) b); [exact Sb | | ].
    - clear. induction b as [|x b IH]; [reflexivity | cbn; rewrite IH; reflexivity].
    - intros x y u w _ _ Hxy Hu Hw. injection Hu as <-. injection Hw as <-. unfold vlt. rewrite <- vals_cmp_enc. exact Hxy. }
  assert (E : map list_to_value a = map list_to_value b).
  { apply sorted_unique; [exact Ha | exact Hb |]. intros v. rewrite !in_map_iff. split.
    - intros [x [<- Hx]]. exists x. split; [reflexivity | apply H, Hx].
    - intros [x [<- Hx]]. exists x. split; [reflexivity | apply H, Hx]. }
  clear -E. revert b E. induction a as [|x a IH]; intros [|y b] E; cbn in E; try discriminate; [reflexivity |].
  injection E as Exy Eab. apply list_to_value_inj in Exy. subst. f_equal. apply IH, Eab.
Qed.

Lemma in_slice : forall d r vs, In vs (map snd (slice d r)) <-> In (r, vs) d.
Proof.
  intros d r vs. unfold slice. rewrite in_map_iff. split.
  - intros [[x ws] [<- Hin]]. apply filter_In in Hin as [Hin E]. apply String.eqb_eq in E. cbn in E. subst. exact Hin.
  - intros Hin. exists (r, vs). split; [reflexivity |]. apply filter_In. split; [exact Hin | apply String.eqb_refl].
Qed.

Lemma slice_rows_unique : forall d r ovs, StronglySorted flt d -> StronglySorted rlt ovs ->
  (forall vs, In vs ovs <-> In (r, vs) d) -> ovs = map snd (slice d r).
Proof.
  intros d r ovs Sd So H. apply rlt_unique; [exact So | apply slice_sorted, Sd |].
  intros vs. rewrite H, in_slice. tauto.
Qed.

(** One relation's table, by the context. *)
Definition trep_at (G : list gv) (C : cctx) (r : rel) (d : db) : Prop :=
  exists T g, tabof C r = Some T /\ nth_error G T = Some g /\ trep d r g.

Lemma tabs_ok_at : forall G C d, tabs_ok G C d <-> forall r, tabof C r <> None -> trep_at G C r d.
Proof.
  intros G C d. split.
  - intros H r Hr. destruct (tabof C r) as [T|] eqn:ET; [| congruence]. destruct (H r T ET) as [g [Hg Hrep]].
    exists T, g. auto.
  - intros H r T ET. destruct (H r ltac:(congruence)) as [T' [g [ET' [Hg Hrep]]]]. rewrite ET in ET'.
    injection ET' as <-. exists g. auto.
Qed.

Lemma nth_error_app_l : forall {A} (G G' : list A) T x, nth_error G T = Some x -> nth_error (G ++ G') T = Some x.
Proof. intros A G G' T x H. rewrite nth_error_app1; [exact H |]. apply nth_error_Some. congruence. Qed.

Lemma tabs_ok_app : forall G G' C d, tabs_ok G C d -> tabs_ok (G ++ G') C d.
Proof.
  intros G G' C d H r T ET. destruct (H r T ET) as [g [Hg Hr]]. exists g. split; [apply nth_error_app_l, Hg | exact Hr].
Qed.

(** A head's new table. *)
Theorem cg_head_ok : forall C rs h base def G rho d ts bl bvs res,
  cg_head C rs h base = Some def -> tyof C h = Some ts ->
  tabs_ok G C d -> arity_ok C d -> StronglySorted flt d ->
  geval G rho base = Some (GL bl) -> all_some (map row_args bl) = Some bvs -> StronglySorted rlt bvs ->
  Forall (fun vs => length vs = length ts) bvs ->
  geval G rho def = Some res ->
  exists ol ovs, res = GA ol /\ all_some (map row_args ol) = Some ovs /\ StronglySorted rlt ovs /\
    Forall (fun vs => length vs = length ts) ovs /\
    (forall vs, In vs ovs <-> In vs bvs \/ exists r, In r (rules_of rs h) /\ In (h, vs) (rule_out d r)).
Proof.
  intros C rs h base def G rho d ts bl bvs res Hc Hts Ht Ha Sd Hb Hbd Sb Lb Hg.
  unfold cg_head in Hc. rewrite Hts in Hc. cbn [obind] in Hc.
  destruct (cg_merge (fun _ => C) ts (rules_of rs h) base) as [m|] eqn:Hm; [| discriminate].
  cbn [obind] in Hc. injection Hc as <-. rewrite geval_prim in Hg. cbn [gevals] in Hg.
  destruct (geval G rho m) as [mv|] eqn:Gm; [| discriminate].
  assert (Hr : forall r, In r (rules_of rs h) -> tabs_ok G C d /\ arity_ok C d /\ StronglySorted flt d /\ tyof C (head r) = Some ts).
  { intros r Hr. unfold rules_of in Hr. apply filter_In in Hr as [_ E]. apply String.eqb_eq in E. rewrite E. auto. }
  destruct (cg_merge_ok (fun _ => C) (fun _ => d) ts (rules_of rs h) base m G rho bl bvs Hm Hr Hb Hbd Sb Lb mv Gm)
    as [ol [ovs [-> [Hod [So [Lo Io]]]]]].
  cbn [prim_sem] in Hg. injection Hg as <-. exists ol, ovs.
  split; [reflexivity |]. split; [exact Hod |]. split; [exact So |]. split; [exact Lo |].
  intros vs. rewrite Io. split; intros [H | [r [Hr0 H]]]; auto; right; exists r; split; auto;
    pose proof Hr0 as Hr'; unfold rules_of in Hr'; apply filter_In in Hr' as [_ E]; apply String.eqb_eq in E;
    [rewrite <- E | rewrite E]; exact H.
Qed.

Lemma dedup_rels_in : forall l x, In x (dedup_rels l) <-> In x l.
Proof.
  induction l as [|y l IH]; intros x; [reflexivity |]. cbn. destruct (mem y l) eqn:E.
  - rewrite IH. split; [right; exact H |]. intros [<- | H]; [apply mem_iff, E | exact H].
  - cbn. rewrite IH. reflexivity.
Qed.

Lemma dedup_rels_nodup : forall l, NoDup (dedup_rels l).
Proof.
  induction l as [|y l IH]; [constructor |]. cbn. destruct (mem y l) eqn:E; [exact IH |].
  constructor; [| exact IH]. rewrite dedup_rels_in. intros H. apply mem_iff in H. congruence.
Qed.

Lemma tabof_set_tab : forall C r i x, tabof (set_tab C r i) x = if String.eqb x r then Some i else tabof C x.
Proof. intros. unfold tabof, set_tab. cbn. reflexivity. Qed.

Lemma tyof_set_tab : forall C r i x, tyof (set_tab C r i) x = tyof C x.
Proof. reflexivity. Qed.


Lemma run_defs_cons : forall G d ds, run_defs G (d :: ds) =
  match geval G [] d with Some v => run_defs (G ++ [v]) ds | None => None end.
Proof. reflexivity. Qed.

Lemma run_defs_app : forall ds1 ds2 G, run_defs G (ds1 ++ ds2) =
  match run_defs G ds1 with Some G1 => run_defs G1 ds2 | None => None end.
Proof.
  induction ds1 as [|d ds1 IH]; intros ds2 G; [reflexivity |]. cbn [app]. rewrite !run_defs_cons.
  destruct (geval G [] d); [apply IH | reflexivity].
Qed.

Lemma run_defs_length : forall ds G G', run_defs G ds = Some G' -> length G' = length G + length ds.
Proof.
  induction ds as [|d ds IH]; intros G G' H; cbn in H.
  - injection H as <-. cbn. lia.
  - destruct (geval G [] d) as [v|]; [| discriminate]. apply IH in H. rewrite length_app in H. cbn in *. lia.
Qed.

Lemma run_defs_prefix : forall ds G G', run_defs G ds = Some G' -> exists G1, G' = G ++ G1.
Proof.
  induction ds as [|d ds IH]; intros G G' H; cbn in H.
  - injection H as <-. exists []. rewrite app_nil_r. reflexivity.
  - destruct (geval G [] d) as [v|]; [| discriminate]. destruct (IH _ _ H) as [G1 ->]. exists (v :: G1).
    rewrite <- app_assoc. reflexivity.
Qed.

(** The heads of a stratum, one table each, as [d'] has them. *)
Lemma cg_heads_ok : forall C0 rs hs s s',
  cg_heads C0 rs hs s = Some s' ->
  exists ds, gs_defs s' = gs_defs s ++ ds /\ gs_ng s' = gs_ng s + length ds /\ cc_ty (gs_ctx s') = cc_ty (gs_ctx s) /\
    (forall x, tabof (gs_ctx s) x <> None -> tabof (gs_ctx s') x <> None) /\
    forall G0 d d', NoDup hs -> tabs_ok G0 C0 d -> arity_ok C0 d -> StronglySorted flt d -> StronglySorted flt d' ->
    (forall h vs, In h hs -> In (h, vs) d' <-> In (h, vs) d \/ exists r, In r (rules_of rs h) /\ In (h, vs) (rule_out d r)) ->
    forall G, length G = gs_ng s ->
    (forall r, tabof (gs_ctx s) r <> None -> (In r hs -> trep_at G (gs_ctx s) r d) /\ (~ In r hs -> trep_at G (gs_ctx s) r d')) ->
    (exists G1, G = G0 ++ G1) ->
    forall G', run_defs G ds = Some G' ->
      length G' = gs_ng s' /\ (forall r, tabof (gs_ctx s') r <> None -> trep_at G' (gs_ctx s') r d') /\
      (forall h ts vs, In h hs -> tyof C0 h = Some ts -> In (h, vs) d' -> length vs = length ts).
Proof.
  intros C0 rs hs. induction hs as [|h hs IH]; intros s s' Hc; cbn [cg_heads] in Hc.
  - injection Hc as <-. exists []. rewrite app_nil_r, PeanoNat.Nat.add_0_r. split; [reflexivity |].
    split; [reflexivity |]. split; [reflexivity |]. split; [auto |].
    intros G0 d d' Nd Ht Ha Sd Sd' Hd' G HG Inv HG0 G' HG'. cbn in HG'. injection HG' as <-. split; [exact HG |].
    split; [| intros h ts vs []].
    intros r Hr. apply (proj2 (Inv r Hr)). intros [].
  - destruct (tabof C0 h) as [T|] eqn:ET; [| discriminate]. cbn [obind] in Hc.
    destruct (cg_head C0 rs h (XPrim PToList [XGlob T])) as [def|] eqn:Hdef; [| discriminate]. cbn [obind] in Hc.
    set (s1 := mk_gstate (gs_defs s ++ [def]) (S (gs_ng s)) (set_tab (gs_ctx s) h (gs_ng s))) in Hc.
    destruct (IH s1 s' Hc) as [ds2 [Hds [Hng [Hty [Hdom Hsem]]]]].
    exists (def :: ds2). cbn [gs_defs gs_ng gs_ctx s1] in Hds, Hng, Hty, Hdom.
    split; [rewrite Hds, <- app_assoc; reflexivity |]. split; [rewrite Hng; cbn; lia |].
    split; [rewrite Hty; reflexivity |].
    split.
    { intros x Hx. apply Hdom. rewrite tabof_set_tab. destruct (String.eqb x h); congruence. }
    intros G0 d d' Nd Ht Ha Sd Sd' Hd' G HG Inv HG0 G' HG'.
    inversion Nd as [| ? ? Hnh Nd']; subst.
    rewrite run_defs_cons in HG'. destruct (geval G [] def) as [g|] eqn:Hg; [| discriminate].
    (* the new table *)
    assert (Step : trep d' h g /\ forall ts vs, tyof C0 h = Some ts -> In (h, vs) d' -> length vs = length ts).
    { destruct HG0 as [G1 ->].
      destruct (Ht h T ET) as [gT [HT [gs [-> Hgs]]]].
      destruct (tyof C0 h) as [ts|] eqn:Hts; [| unfold cg_head in Hdef; rewrite Hts in Hdef; discriminate].
      assert (Hb : geval (G0 ++ G1) [] (XPrim PToList [XGlob T]) = Some (GL gs)).
      { rewrite geval_prim. cbn [gevals geval]. rewrite (nth_error_app_l _ _ _ _ HT). reflexivity. }
      assert (Lb : Forall (fun vs => length vs = length ts) (map snd (slice d h))).
      { apply Forall_forall. intros vs Hvs. apply in_map_iff in Hvs as [f [<- Hf]]. exact (Ha h ts f Hts Hf). }
      destruct (cg_head_ok C0 rs h _ def (G0 ++ G1) [] d ts gs _ g Hdef Hts (tabs_ok_app _ _ _ _ Ht) Ha Sd Hb Hgs
                  (slice_sorted d h Sd) Lb Hg) as [ol [ovs [-> [Hod [So [Lo Io]]]]]].
      assert (Eo : ovs = map snd (slice d' h)).
      { apply slice_rows_unique; [exact Sd' | exact So |].
        intros vs. rewrite Io, in_slice, (Hd' h vs (or_introl eq_refl)). reflexivity. }
      split.
      - exists ol. split; [reflexivity |]. rewrite Hod, Eo. reflexivity.
      - intros ts' vs E Hvs. injection E as <-. rewrite <- in_slice, <- Eo in Hvs.
        exact (proj1 (Forall_forall _ _) Lo vs Hvs). }
    destruct (Hsem G0 d d' Nd' Ht Ha Sd Sd' (fun h' vs Hh' => Hd' h' vs (or_intror Hh')) (G ++ [g])) with (G' := G')
      as [L1 [T1 A1]]; [| | | exact HG' |].
    + rewrite length_app, HG. cbn. lia.
    + intros r Hr. cbn [gs_ctx s1] in Hr |- *. unfold trep_at. rewrite !tabof_set_tab. rewrite tabof_set_tab in Hr.
      destruct (String.eqb r h) eqn:Erh.
      * apply String.eqb_eq in Erh. subst r. split; [intros Hin; contradiction |].
        intros _. exists (gs_ng s), g. split; [reflexivity |].
        split; [rewrite nth_error_app2, <- HG, PeanoNat.Nat.sub_diag by lia; reflexivity |]. exact (proj1 Step).
      * assert (Hne : r <> h) by (intros ->; rewrite String.eqb_refl in Erh; discriminate).
        destruct (Inv r Hr) as [I1 I2]. split.
        -- intros Hin. destruct (I1 (or_intror Hin)) as [T' [g' [ET' [Hg' Hrep]]]].
           exists T', g'. split; [exact ET' |]. split; [apply nth_error_app_l, Hg' | exact Hrep].
        -- intros Hnin. destruct (I2 ltac:(intros [E | E]; [congruence | contradiction])) as [T' [g' [ET' [Hg' Hrep]]]].
           exists T', g'. split; [exact ET' |]. split; [apply nth_error_app_l, Hg' | exact Hrep].
    + destruct HG0 as [G1 ->]. exists (G1 ++ [g]). rewrite app_assoc. reflexivity.
    + split; [exact L1 |]. split; [exact T1 |].
      intros h' ts vs [<- | Hh'] Hts Hvs; [exact (proj2 Step ts vs Hts Hvs) | exact (A1 h' ts vs Hh' Hts Hvs)].
Qed.

(** What a stratum's code does to the tables: they come to stand for the
    database the stratum reaches. *)
Definition stratum_spec (fuel : nat) (rs : list rule) (s s' : gstate) : Prop :=
  exists ds, gs_defs s' = gs_defs s ++ ds /\ gs_ng s' = gs_ng s + length ds /\ cc_ty (gs_ctx s') = cc_ty (gs_ctx s) /\
    (forall x, tabof (gs_ctx s) x <> None -> tabof (gs_ctx s') x <> None) /\
    forall G d, length G = gs_ng s -> tabs_ok G (gs_ctx s) d -> arity_ok (gs_ctx s) d -> StronglySorted flt d ->
    forall G', run_defs G ds = Some G' ->
    exists d', saturate fuel rs d = Some d' /\ StronglySorted flt d' /\ length G' = gs_ng s' /\
      tabs_ok G' (gs_ctx s') d' /\ arity_ok (gs_ctx s') d'.

Lemma cg_stratum_flat_ok : forall fuel s rs s', 0 < fuel -> reads_own rs = false ->
  cg_heads (gs_ctx s) rs (dedup_rels (map head rs)) s = Some s' -> stratum_spec fuel rs s s'.
Proof.
  intros fuel s rs s' Hf Hro Hc.
  destruct (cg_heads_ok (gs_ctx s) rs _ s s' Hc) as [ds [Hds [Hng [Hty [Hdom Hsem]]]]].
  exists ds. split; [exact Hds |]. split; [exact Hng |]. split; [exact Hty |]. split; [exact Hdom |].
  intros G d HG Ht Ha Sd G' HG'.
  set (hs := dedup_rels (map head rs)) in *.
  destruct (apply_all_spec d rs d) as [Hall [_ [Hsrt _]]].
  set (d' := fst (apply_all d rs d)) in *.
  assert (Sd' : StronglySorted flt d') by (apply Hsrt, Sd).
  assert (Hnew : forall f, In f d' <-> In f d \/ exists r, In r rs /\ In f (rule_out d r)).
  { intros f. rewrite Hall, in_flat_map. split; intros [H | [r [Hr H]]]; auto; right; exists r; split; auto;
      [apply rule_out_iff | apply rule_out_iff in H]; exact H. }
  assert (Hhead : forall r f, In f (rule_out d r) -> fst f = head r)
    by (intros r f H; apply rule_out_iff in H; exact (apply_rule_head _ _ _ H)).
  assert (Hd' : forall h vs, In h hs -> In (h, vs) d' <-> In (h, vs) d \/ exists r, In r (rules_of rs h) /\ In (h, vs) (rule_out d r)).
  { intros h vs _. rewrite Hnew. split; intros [H | [r [Hr H]]]; auto; right; exists r.
    - split; [| exact H]. unfold rules_of. apply filter_In. split; [exact Hr |].
      apply String.eqb_eq. symmetry. exact (Hhead r _ H).
    - unfold rules_of in Hr. apply filter_In in Hr as [Hr _]. auto. }
  assert (Hsame : forall x vs, ~ In x hs -> In (x, vs) d' <-> In (x, vs) d).
  { intros x vs Hx. rewrite Hnew. split; [| auto]. intros [H | [r [Hr H]]]; [exact H |].
    exfalso. apply Hx. unfold hs. rewrite dedup_rels_in, in_map_iff. exists r. split; [| exact Hr].
    symmetry. exact (Hhead r _ H). }
  assert (Inv : forall r, tabof (gs_ctx s) r <> None ->
             (In r hs -> trep_at G (gs_ctx s) r d) /\ (~ In r hs -> trep_at G (gs_ctx s) r d')).
  { intros r Hr. pose proof (proj1 (tabs_ok_at G (gs_ctx s) d) Ht r Hr) as [T [g [ET [Hg [gs [-> Hgs]]]]]].
    split; [intros _; exists T, (GA gs); split; [exact ET |]; split; [exact Hg |]; exists gs; auto |].
    intros Hn. exists T, (GA gs). split; [exact ET |]. split; [exact Hg |]. exists gs. split; [reflexivity |].
    rewrite Hgs. f_equal. apply slice_rows_unique; [exact Sd' | apply slice_sorted, Sd |].
    intros vs. rewrite in_slice, (Hsame r vs Hn). reflexivity. }
  destruct (Hsem G d d' (dedup_rels_nodup _) Ht Ha Sd Sd' Hd' G HG Inv (ex_intro _ [] (eq_sym (app_nil_r G))) G' HG')
    as [L1 [T1 A1]].
  exists d'. split.
  - rewrite saturate_eq. destruct fuel as [|n]; [lia |]. cbn [saturate_ref].
    destruct (apply_all d rs d) as [d1 ch] eqn:E. rewrite Hro. reflexivity.
  - split; [exact Sd' |]. split; [exact L1 |]. split; [apply tabs_ok_at, T1 |].
    intros x ts f Hts Hfx. unfold tyof in Hts. rewrite Hty in Hts. fold (tyof (gs_ctx s) x) in Hts. destruct f as [x' vs].
    pose proof (slice_fst d' x (x', vs) Hfx) as Ex. cbn in Ex. subst x'.
    unfold slice in Hfx. apply filter_In in Hfx as [Hfx _].
    destruct (in_dec string_dec x hs) as [Hin | Hn].
    + exact (A1 x ts vs Hin Hts Hfx).
    + apply (Hsame x vs Hn) in Hfx. apply (Ha x ts (x, vs) Hts). unfold slice. apply filter_In.
      split; [exact Hfx | apply String.eqb_refl].
Qed.

(** ** The program's inputs and results *)

Definition slt (a b : rel) : Prop := str_cmp a b = Lt.
Lemma str_cmp_ge_gt : forall a b c, str_cmp b a <> Gt -> str_cmp b c = Gt -> str_cmp a c = Gt.
Proof.
  intros a b c H1 H2. destruct (str_cmp b a) eqn:E.
  - apply str_cmp_eq in E. subst. exact H2.
  - assert (Ecb : str_cmp c b = Lt) by (rewrite str_cmp_antisym, H2; reflexivity).
    rewrite str_cmp_antisym, (str_cmp_trans c b a Ecb E). reflexivity.
  - congruence.
Qed.

Lemma fact_cmp_lt_rel : forall f g, fact_cmp f g = Lt -> str_cmp (fst f) (fst g) <> Gt.
Proof. intros f g H. unfold fact_cmp in H. destruct (str_cmp (fst f) (fst g)); congruence. Qed.

Definition after (r : rel) (f : fact) : bool := match str_cmp (fst f) r with Gt => true | _ => false end.

Lemma take_rel_spec : forall r d, StronglySorted flt d -> take_rel r d = (rel_args r d, filter (after r) d).
Proof.
  intros r d S. induction S as [| [x vs] d S IH F]; [reflexivity |].
  cbn [take_rel fst snd]. unfold rel_args. cbn [filter map fst snd]. unfold after at 1. cbn [fst].
  destruct (str_cmp x r) eqn:E.
  - apply str_cmp_eq in E. subst x. rewrite String.eqb_refl. rewrite IH. reflexivity.
  - assert (Ne : String.eqb x r = false).
    { destruct (String.eqb x r) eqn:Q; [| reflexivity]. apply String.eqb_eq in Q. subst. rewrite str_cmp_refl in E. discriminate. }
    rewrite Ne, IH. reflexivity.
  - assert (Ne : String.eqb x r = false).
    { destruct (String.eqb x r) eqn:Q; [| reflexivity]. apply String.eqb_eq in Q. subst. rewrite str_cmp_refl in E. discriminate. }
    rewrite Ne. rewrite Forall_forall in F.
    assert (Ag : forall g, In g d -> str_cmp (fst g) r = Gt).
    { intros g Hg. apply (str_cmp_ge_gt (fst g) x r); [| exact E].
      specialize (F g Hg). unfold flt in F. exact (fact_cmp_lt_rel _ _ F). }
    f_equal.
    + symmetry. rewrite (filter_ext_in _ (fun _ => false)); [rewrite filter_false; reflexivity |].
      intros [y ws] Hg. cbn [fst]. destruct (String.eqb y r) eqn:Q; [| reflexivity]. apply String.eqb_eq in Q. subst y.
      specialize (Ag _ Hg). cbn [fst] in Ag. rewrite str_cmp_refl in Ag. discriminate.
    + f_equal. symmetry. rewrite (filter_ext_in _ (fun _ => true)); [apply filter_true |].
      intros [y ws] Hg. unfold after. specialize (Ag _ Hg). cbn [fst] in Ag |- *. rewrite Ag. reflexivity.
Qed.

Lemma rel_args_after : forall r r' d, str_cmp r' r = Gt -> rel_args r' (filter (after r) d) = rel_args r' d.
Proof.
  intros r r' d H. unfold rel_args. f_equal. induction d as [|[x vs] d IH]; [reflexivity |].
  cbn [filter]. unfold after at 1. cbn [fst].
  destruct (str_cmp x r) eqn:A; cbn [filter fst]; rewrite IH; try reflexivity;
    (destruct (String.eqb x r') eqn:Q; [apply String.eqb_eq in Q; subst x; rewrite H in A; discriminate | reflexivity]).
Qed.

Theorem split_rels_spec : forall Rs d, StronglySorted flt d -> StronglySorted slt Rs ->
  split_rels Rs d = map (fun r => rel_args r d) Rs.
Proof.
  intros Rs. induction Rs as [|r Rs IH]; intros d Sd SR; [reflexivity |].
  inversion SR as [| ? ? SR' FR]; subst. cbn [split_rels map]. rewrite (take_rel_spec r d Sd). f_equal.
  rewrite (IH _ (sorted_filter _ _ Sd) SR'). apply map_ext_in. intros r' Hr'. apply rel_args_after.
  rewrite Forall_forall in FR. specialize (FR r' Hr'). unfold slt in FR. rewrite str_cmp_antisym, FR. reflexivity.
Qed.

(** Relation names in order. *)
Lemma rins_in : forall x l y, In y (rins x l) <-> y = x \/ In y l.
Proof.
  intros x l. induction l as [|z l IH]; intros y; cbn; [split; intros H; intuition congruence |].
  destruct (str_cmp x z); cbn; [| | rewrite IH]; split; intros H; intuition congruence.
Qed.

Lemma rsort_in : forall l y, In y (rsort l) <-> In y l.
Proof. induction l as [|x l IH]; intros y; cbn; [tauto |]. rewrite rins_in, IH. split; intros H; intuition congruence. Qed.

Lemma rstrict_sorted : forall l, rstrict l = true -> StronglySorted slt l.
Proof.
  induction l as [|x l IH]; intros H; [constructor |].
  destruct l as [|y l]; [repeat constructor |].
  cbn in H. destruct (str_cmp x y) eqn:E; try discriminate.
  pose proof (IH H) as S. constructor; [exact S |].
  inversion S as [| ? ? S' F]; subst. constructor; [exact E |]. rewrite Forall_forall in *.
  intros z Hz. exact (str_cmp_trans x y z E (F z Hz)).
Qed.

Lemma slt_nodup : forall l, StronglySorted slt l -> NoDup l.
Proof.
  intros l S. induction S as [| x l S IH F]; constructor; [| exact IH].
  intros Hx. rewrite Forall_forall in F. specialize (F x Hx). unfold slt in F. rewrite str_cmp_refl in F. discriminate.
Qed.

Lemma lookup_combine_seq : forall (Rs : list rel) a r, NoDup Rs -> forall T,
  lookup (combine Rs (seq a (length Rs))) r = Some T <-> exists i, nth_error Rs i = Some r /\ T = a + i.
Proof.
  intros Rs. induction Rs as [|x Rs IH]; intros a r Nd T; cbn.
  - split; [discriminate | intros [i [Hi _]]; destruct i; discriminate].
  - inversion Nd as [| ? ? Hx Nd']; subst. destruct (String.eqb r x) eqn:E.
    + apply String.eqb_eq in E. subst x. split.
      * intros H. injection H as <-. exists 0. split; [reflexivity | lia].
      * intros [[|i] [Hi ->]]; [f_equal; lia |]. exfalso. apply Hx. eapply nth_error_In; eauto.
    + rewrite (IH (S a) r Nd' T). split.
      * intros [i [Hi ->]]. exists (S i). split; [exact Hi | lia].
      * intros [[|i] [Hi ->]]; [injection Hi as ->; rewrite String.eqb_refl in E; discriminate |].
        exists i. split; [exact Hi | lia].
Qed.

Lemma lookup_tys : forall D Rs tys, all_some (map (fun r => option_map (fun ts => (r, ts)) (cols D r)) Rs) = Some tys ->
  forall r, In r Rs -> lookup tys r = cols D r.
Proof.
  intros D Rs. induction Rs as [|x Rs IH]; intros tys H r Hr; [destruct Hr |]. cbn in H.
  destruct (cols D x) as [ts|] eqn:Ex; [| discriminate]. cbn in H.
  destruct (all_some (map (fun r => option_map (fun ts => (r, ts)) (cols D r)) Rs)) as [tys'|] eqn:E; [| discriminate].
  injection H as <-. cbn. destruct (String.eqb r x) eqn:Q.
  - apply String.eqb_eq in Q. subst. exact (eq_sym Ex).
  - destruct Hr as [-> | Hr]; [rewrite String.eqb_refl in Q; discriminate | exact (IH tys' eq_refl r Hr)].
Qed.

(** Blocks of facts, one relation each, in relation order, are sorted. *)
Lemma ss_app : forall {A} (R : A -> A -> Prop) l1 l2, StronglySorted R l1 -> StronglySorted R l2 ->
  (forall x y, In x l1 -> In y l2 -> R x y) -> StronglySorted R (l1 ++ l2).
Proof.
  intros A R l1 l2 S1 S2 H. induction S1 as [| x l1 S1 IH F]; [exact S2 |]. cbn. constructor.
  - apply IH. intros a b Ha Hb. apply H; [right; exact Ha | exact Hb].
  - apply Forall_app. split; [exact F |]. apply Forall_forall. intros y Hy. apply H; [left; reflexivity | exact Hy].
Qed.

Lemma blocks_sorted : forall (B : rel -> db) Ls, StronglySorted slt Ls ->
  (forall h, In h Ls -> StronglySorted flt (B h) /\ forall f, In f (B h) -> fst f = h) ->
  StronglySorted flt (concat (map B Ls)).
Proof.
  intros B Ls S H. induction S as [| h Ls S IH F]; [constructor |]. cbn [map concat].
  destruct (H h (or_introl eq_refl)) as [Sh Fh].
  apply ss_app; [exact Sh | apply IH; intros h' Hh'; apply H; right; exact Hh' |].
  intros f g Hf Hg. apply in_concat in Hg as [bl [Hbl Hg]]. apply in_map_iff in Hbl as [h' [<- Hh']].
  destruct (H h' (or_intror Hh')) as [_ Fh']. rewrite Forall_forall in F.
  unfold flt, fact_cmp. rewrite (Fh f Hf), (Fh' g Hg), (F h' Hh'). reflexivity.
Qed.

Lemma blocks_in : forall (B : rel -> db) Ls f, (forall h g, In h Ls -> In g (B h) -> fst g = h) ->
  In f (concat (map B Ls)) <-> In (fst f) Ls /\ In f (B (fst f)).
Proof.
  intros B Ls f H. rewrite in_concat. split.
  - intros [bl [Hbl Hf]]. apply in_map_iff in Hbl as [h [<- Hh]]. rewrite (H h f Hh Hf). auto.
  - intros [Hh Hf]. exists (B (fst f)). split; [apply in_map; exact Hh | exact Hf].
Qed.

(** *** Encoding the inputs *)

Definition raw_rows (rows : list (list value)) : gv := GL (map (fun vs => GL (map GRaw vs)) rows).

Lemma raws_map : forall vs, raws (map GRaw vs) = Some vs.
Proof. induction vs as [|v vs IH]; [reflexivity |]. unfold raws in *. cbn. rewrite IH. reflexivity. Qed.

Lemma row_enc_length : forall ts vs gs, row_enc ts vs = Some gs -> length gs = length ts /\ length vs = length ts.
Proof.
  induction ts as [|t ts IH]; intros [|v vs] gs H; cbn in H; try discriminate.
  - injection H as <-. auto.
  - destruct (enc_ty t v); [| discriminate]. destruct (row_enc ts vs) as [gs'|] eqn:E; [| discriminate].
    injection H as <-. destruct (IH vs gs' E). cbn. lia.
Qed.

Definition enc_def (ts : list ty) (i : nat) : ge :=
  XPrim PArr [XFoldR (XGlob i) XNil (XCons (XPrim (PRowEnc ts) [XVar 0]) (XVar 1))].

Lemma enc_def_ok : forall G i ts rows res, nth_error G i = Some (raw_rows rows) ->
  geval G [] (enc_def ts i) = Some res ->
  exists gs, res = GA gs /\ all_some (map row_args gs) = Some rows /\ Forall (fun vs => length vs = length ts) rows.
Proof.
  intros G i ts rows res Hi Hg. unfold enc_def in Hg. rewrite geval_prim in Hg. cbn [gevals] in Hg.
  rewrite geval_foldr in Hg. cbn [geval] in Hg. rewrite Hi in Hg. unfold raw_rows in Hg. cbn [geval] in Hg.
  assert (H : forall rows res, foldr_go G [] (XCons (XPrim (PRowEnc ts) [XVar 0]) (XVar 1)) (GL [])
                                 (map (fun vs => GL (map GRaw vs)) rows) = Some res ->
              exists gs, res = GL gs /\ all_some (map row_args gs) = Some rows /\ Forall (fun vs => length vs = length ts) rows).
  { clear. induction rows as [|vs rows IH]; intros res Hf; cbn in Hf.
    - injection Hf as <-. exists []. split; [reflexivity |]. split; [reflexivity | constructor].
    - destruct (foldr_go G [] _ (GL []) (map (fun vs => GL (map GRaw vs)) rows)) as [a|] eqn:Ea; [| discriminate].
      destruct (IH a eq_refl) as [gs [-> [Hr Hl]]].
      rewrite raws_map in Hf.
      destruct (row_enc ts vs) as [g|] eqn:Er; [| discriminate]. cbn in Hf. injection Hf as <-.
      exists (GT g :: gs). split; [reflexivity |]. cbn. rewrite (row_enc_decs _ _ _ Er), Hr. split; [reflexivity |].
      constructor; [exact (proj2 (row_enc_length _ _ _ Er)) | exact Hl]. }
  destruct (foldr_go G [] _ (GL []) _) as [r0|] eqn:Ef in Hg; [| discriminate].
  destruct (H rows r0 Ef) as [gs [-> [Hr Hl]]]. cbn [prim_sem] in Hg. injection Hg as <-. exists gs. auto.
Qed.

(** The encoding definitions of relations [ps] (relation, input index), run in order. *)
Lemma encs_ok : forall (Gin : list gv) tys d (ps : list (rel * nat)) G G',
  (forall r i, In (r, i) ps -> nth_error Gin i = Some (raw_rows (rel_args r d))) ->
  (forall r i, In (r, i) ps -> exists ts, lookup tys r = Some ts) ->
  (exists acc, G = Gin ++ acc) ->
  run_defs G (map (fun ir => match lookup tys (fst ir) with Some ts => enc_def ts (snd ir) | None => XBail end) ps) = Some G' ->
  exists tbls, G' = G ++ tbls /\ length tbls = length ps /\
    forall j r i, nth_error ps j = Some (r, i) -> exists gs ts, nth_error tbls j = Some (GA gs) /\ lookup tys r = Some ts /\
      all_some (map row_args gs) = Some (rel_args r d) /\ Forall (fun vs => length vs = length ts) (rel_args r d).
Proof.
  intros Gin tys d ps. induction ps as [|[r i] ps IH]; intros G G' Hin Hty [acc HG] Hr; cbn in Hr.
  - injection Hr as <-. exists []. rewrite app_nil_r. split; [reflexivity |]. split; [reflexivity |].
    intros j r i Hj. destruct j; discriminate.
  - destruct (Hty r i (or_introl eq_refl)) as [ts Hts]. cbn [fst snd] in Hr. rewrite Hts in Hr.
    destruct (geval G [] (enc_def ts i)) as [g|] eqn:Hg; [| discriminate].
    assert (HGi : nth_error G i = Some (raw_rows (rel_args r d))).
    { subst G. apply nth_error_app_l, Hin. left. reflexivity. }
    destruct (enc_def_ok G i ts _ g HGi Hg) as [gs [-> [Hgs Hl]]].
    assert (HGx : G ++ [GA gs] = Gin ++ (acc ++ [GA gs])) by (rewrite HG, <- app_assoc; reflexivity).
    destruct (IH (G ++ [GA gs]) G' (fun r' i' H => Hin r' i' (or_intror H)) (fun r' i' H => Hty r' i' (or_intror H))
                (ex_intro _ (acc ++ [GA gs]) HGx) Hr) as [tbls [-> [Hlen Ht]]].
    exists (GA gs :: tbls). split; [rewrite <- app_assoc; reflexivity |]. split; [cbn; lia |].
    intros [|j] r' i' Hj; cbn in Hj.
    + injection Hj as <- <-. exists gs, ts. auto.
    + exact (Ht j r' i' Hj).
Qed.

(** *** The next state's tables *)

Lemma cg_next_ok : forall C rs hs s acc s' nexts,
  cg_next C rs hs s acc = Some (s', nexts) ->
  exists ds tl, gs_defs s' = gs_defs s ++ ds /\ gs_ng s' = gs_ng s + length ds /\ gs_ctx s' = gs_ctx s /\
    nexts = acc ++ tl /\ length tl = length hs /\ length ds = length hs /\
    forall G d, length G = gs_ng s -> tabs_ok G C d -> arity_ok C d -> StronglySorted flt d ->
    forall G', run_defs G ds = Some G' ->
    forall j h, nth_error hs j = Some h -> exists T ts ol ovs, nth_error tl j = Some (T, ts) /\ tyof C h = Some ts /\
      nth_error G' T = Some (GA ol) /\ all_some (map row_args ol) = Some ovs /\ StronglySorted rlt ovs /\
      (forall vs, In vs ovs <-> exists r, In r (rules_of rs h) /\ In (h, vs) (rule_out d r)).
Proof.
  intros C rs hs. induction hs as [|h hs IH]; intros s acc s' nexts Hc; cbn [cg_next] in Hc.
  - injection Hc as <- <-. exists [], []. rewrite !app_nil_r, PeanoNat.Nat.add_0_r. repeat split; auto.
    intros G d _ _ _ _ G' _ j h Hj. destruct j; discriminate.
  - destruct (tyof C h) as [ts|] eqn:Hts; [| discriminate]. cbn [obind] in Hc.
    destruct (cg_head C rs h XNil) as [def|] eqn:Hdef; [| discriminate]. cbn [obind] in Hc.
    destruct (IH (add_def s def) (acc ++ [(gs_ng s, ts)]) s' nexts Hc) as [ds [tl [Hds [Hng [Hctx [Hn [Ltl [Lds Hsem]]]]]]]].
    exists (def :: ds), ((gs_ng s, ts) :: tl). cbn [add_def gs_defs gs_ng gs_ctx] in Hds, Hng, Hctx.
    split; [rewrite Hds, <- app_assoc; reflexivity |]. split; [rewrite Hng; cbn; lia |]. split; [exact Hctx |].
    split; [rewrite Hn, <- app_assoc; reflexivity |]. split; [cbn; lia |]. split; [cbn; lia |].
    intros G d HG Ht Ha Sd G' HG' j h' Hj.
    rewrite run_defs_cons in HG'. destruct (geval G [] def) as [g|] eqn:Hg; [| discriminate].
    destruct j as [|j]; cbn in Hj.
    + injection Hj as <-.
      destruct (cg_head_ok C rs h XNil def G [] d ts [] [] g Hdef Hts Ht Ha Sd eq_refl eq_refl
                  (SSorted_nil _) (Forall_nil _) Hg) as [ol [ovs [-> [Hod [So [_ Io]]]]]].
      exists (gs_ng s), ts, ol, ovs. split; [reflexivity |]. split; [exact Hts |].
      split.
      { destruct (run_defs_prefix ds _ _ HG') as [G1 ->]. apply nth_error_app_l.
        rewrite nth_error_app2, <- HG, PeanoNat.Nat.sub_diag by lia. reflexivity. }
      split; [exact Hod |]. split; [exact So |]. intros vs. rewrite Io. cbn. tauto.
    + exact (Hsem (G ++ [g]) d ltac:(rewrite length_app, HG; cbn; lia) (tabs_ok_app _ _ _ _ Ht) Ha Sd G' HG' j h' Hj).
Qed.

(** *** The results *)

Lemma dec_table_ok : forall G T ts gs v, nth_error G T = Some (GA gs) -> geval G [] (dec_table T ts) = Some v ->
  exists vss, v = raw_rows vss /\ all_some (map row_args gs) = Some vss.
Proof.
  intros G T ts gs v HT Hg. unfold dec_table in Hg. rewrite geval_range in Hg. cbn [geval] in Hg.
  rewrite HT in Hg. cbn [prim_sem] in Hg.
  destruct (in_range (Z.of_nat (length gs))); [| discriminate].
  replace (Z.to_nat (Z.of_nat (length gs) - 0)) with (length gs) in Hg by lia.
  set (n := length gs) in *.
  assert (H : forall k v, k <= n ->
            range_go G [] (XCons (XPrim (PRowDec ts) [XPrim PGet [XGlob T; XVar 0]]) (XVar 1)) (Z.of_nat n) (GL []) k = Some v ->
            exists vss, v = raw_rows vss /\ all_some (map row_args (skipn (n - k) gs)) = Some vss).
  { induction k as [|k IH]; intros v' Hk Hgo; cbn [range_go] in Hgo.
    - injection Hgo as <-. exists []. split; [reflexivity |]. rewrite PeanoNat.Nat.sub_0_r, skipn_all2 by lia. reflexivity.
    - destruct (range_go G [] _ (Z.of_nat n) (GL []) k) as [a|] eqn:Ea; [| discriminate].
      destruct (IH a ltac:(lia) eq_refl) as [vss [-> Hv]].
      rewrite geval_cons, geval_prim in Hgo. cbn [gevals] in Hgo. rewrite geval_prim in Hgo.
      cbn [gevals geval nth_error] in Hgo. rewrite HT in Hgo. cbn [prim_sem] in Hgo.
      replace (Z.of_nat n - Z.of_nat (S k))%Z with (Z.of_nat (n - S k)) in Hgo by lia.
      rewrite (proj2 (Z.leb_le 0 (Z.of_nat (n - S k)))) in Hgo by lia. rewrite Nat2Z.id in Hgo.
      rewrite (nth_error_nth gs (n - S k)) in Hgo by lia.
      destruct (nth (n - S k) gs GU) as [| | | | gr | | | | |] eqn:Er; try (cbn in Hgo; discriminate).
      cbn [prim_sem] in Hgo. destruct (row_dec ts gr) as [vs|] eqn:Ed; [| discriminate].
      cbn in Hgo. injection Hgo as <-.
      exists (vs :: vss). split; [reflexivity |].
      rewrite (skipn_nth gs (n - S k)) by lia. rewrite Er. replace (S (n - S k)) with (n - k) by lia.
      cbn [map all_some row_args]. rewrite (row_dec_decs _ _ _ Ed), Hv. reflexivity. }
  destruct (H n v (le_n n) Hg) as [vss [-> Hv]]. exists vss. split; [reflexivity |].
  rewrite PeanoNat.Nat.sub_diag in Hv. exact Hv.
Qed.

Lemma unrows_raw : forall vss, unrows (raw_rows vss) = Some vss.
Proof.
  intros vss. unfold unrows, raw_rows. rewrite map_map.
  induction vss as [|vs vss IH]; [reflexivity |]. cbn. rewrite raws_map, IH. reflexivity.
Qed.

Lemma gevals_nth : forall G rho es vs i e, gevals G rho es = Some vs -> nth_error es i = Some e ->
  exists v, nth_error vs i = Some v /\ geval G rho e = Some v.
Proof.
  intros G rho es. induction es as [|e' es IH]; intros vs i e H Hi; [destruct i; discriminate |].
  cbn in H. destruct (geval G rho e') as [v|] eqn:Ev; [| discriminate].
  destruct (gevals G rho es) as [vs'|] eqn:Evs; [| discriminate]. injection H as <-.
  destruct i as [|i]; cbn in Hi |- *; [injection Hi as <-; eauto | exact (IH vs' i e eq_refl Hi)].
Qed.

Lemma all_some_nth : forall {A B} (f : A -> option B) l ys i x, all_some (map f l) = Some ys -> nth_error l i = Some x ->
  exists y, f x = Some y /\ nth_error ys i = Some y.
Proof.
  intros A B f l. induction l as [|a l IH]; intros ys i x H Hi; [destruct i; discriminate |]. cbn in H.
  destruct (f a) as [b|] eqn:Ea; [| discriminate]. destruct (all_some (map f l)) as [bs|] eqn:El; [| discriminate].
  injection H as <-. destruct i as [|i]; cbn in Hi |- *; [injection Hi as <-; eauto | exact (IH bs i x eq_refl Hi)].
Qed.

Lemma main_ok : forall Gf tts outsv res,
  gevals Gf [] (map (fun tt => dec_table (fst tt) (snd tt)) tts) = Some outsv ->
  all_some (map unrows outsv) = Some res ->
  forall i T ts gs, nth_error tts i = Some (T, ts) -> nth_error Gf T = Some (GA gs) ->
  exists vss, all_some (map row_args gs) = Some vss /\ nth_error res i = Some vss.
Proof.
  intros Gf tts outsv res He Hu i T ts gs Hi HT.
  destruct (gevals_nth Gf [] _ outsv i (dec_table T ts) He) as [v [Hv Gv]]; [rewrite nth_error_map, Hi; reflexivity |].
  destruct (dec_table_ok Gf T ts gs v HT Gv) as [vss [-> Hvss]].
  destruct (all_some_nth unrows outsv res i _ Hu Hv) as [y [Hy Ny]]. rewrite unrows_raw in Hy. injection Hy as <-.
  exists vss. auto.
Qed.

Lemma Forall2_nth_iff : forall {A B} (P : A -> B -> Prop) l1 l2,
  length l1 = length l2 -> (forall i x y, nth_error l1 i = Some x -> nth_error l2 i = Some y -> P x y) -> Forall2 P l1 l2.
Proof.
  intros A B P l1. induction l1 as [|x l1 IH]; intros [|y l2] Hl H; cbn in Hl; try discriminate; [constructor |].
  constructor; [apply (H 0); reflexivity |]. apply IH; [lia |]. intros i a b Ha Hb. apply (H (S i)); assumption.
Qed.

Theorem facts_of_spec : forall (Q : rel -> list value -> Prop) rs rows,
  StronglySorted slt rs ->
  Forall2 (fun r vss => StronglySorted rlt vss /\ forall vs, In vs vss <-> Q r vs) rs rows ->
  StronglySorted flt (facts_of rs rows) /\ (forall f, In f (facts_of rs rows) <-> In (fst f) rs /\ Q (fst f) (snd f)).
Proof.
  intros Q rs rows S F. induction F as [| r vss rs rows [Sv Iv] F IH]; [split; [constructor | cbn; tauto] |].
  inversion S as [| ? ? S' Fr]; subst. destruct (IH S') as [Sr Ir]. cbn [facts_of].
  assert (Sm : StronglySorted flt (map (fun a => (r, a)) vss)).
  { apply (ss_map rlt flt (fun a => Some (r, a)) vss); [exact Sv | | ].
    - clear. induction vss as [|v vss IH]; [reflexivity | cbn; rewrite IH; reflexivity].
    - intros a b x y _ _ Hab Ha Hb. injection Ha as <-. injection Hb as <-. unfold flt, fact_cmp. cbn [fst snd].
      rewrite str_cmp_refl. exact Hab. }
  split.
  - apply ss_app; [exact Sm | exact Sr |]. intros f g Hf Hg. apply in_map_iff in Hf as [a [<- _]].
    apply Ir in Hg as [Hg _]. rewrite Forall_forall in Fr. unfold flt, fact_cmp. cbn [fst snd]. unfold slt in Fr. rewrite (Fr _ Hg). reflexivity.
  - intros f. rewrite in_app_iff, in_map_iff, Ir. split.
    + intros [[a [<- Ha]] | [Hf Hq]]; [split; [left; reflexivity | apply Iv, Ha] | split; [right; exact Hf | exact Hq]].
    + intros [[Hf | Hf] Hq].
      * left. exists (snd f). destruct f as [x vs]. cbn in *. subst x. split; [reflexivity | apply Iv, Hq].
      * right. split; assumption.
Qed.

(** *** Roles *)

Lemma find_decl_names : forall D x, find_decl D x <> None <-> In x (map rname D).
Proof.
  induction D as [|dl D IH]; intros x; cbn; [split; [congruence | intros []] |].
  destruct (String.eqb (rname dl) x) eqn:E.
  - apply String.eqb_eq in E. split; [intros _; left; exact E | discriminate].
  - rewrite IH. split; [intros H; right; exact H |]. intros [H | H]; [| exact H].
    rewrite H, String.eqb_refl in E. discriminate.
Qed.

Lemma has_role_out : forall D x vs, has_role D Output (x, vs) = true <->
  In x (map rname D) /\ grole_of D x = Some Output.
Proof.
  intros D x vs. unfold has_role, grole_of. cbn [fst]. rewrite <- find_decl_names.
  destruct (find_decl D x) as [dl|]; cbn.
  - destruct (rrole dl); cbn; split; try discriminate; try (intros [_ H]; discriminate); auto; intros; split; congruence.
  - split; [discriminate | intros [H _]; congruence].
Qed.

Lemma next_head_state : forall p r, wf_prog p = true -> In r (next_rules p) ->
  In (head r) (map rname (decls p)) /\ grole_of (decls p) (head r) = Some State.
Proof.
  intros p r Hwf Hr. unfold wf_prog in Hwf. repeat rewrite andb_true_iff in Hwf.
  destruct Hwf as [[[[_ _] Hc] Hw] _]. rewrite forallb_forall in Hc, Hw.
  specialize (Hc r Hr). specialize (Hw r Hr). unfold check_rule in Hc.
  destruct (find_decl (decls p) (head r)) as [dl|] eqn:Ed; [| discriminate].
  destruct (check_body (decls p) [] (body r)); [| discriminate].
  apply andb_true_iff in Hc as [Hro _]. destruct (rwhen r); [discriminate |].
  split; [apply find_decl_names; congruence |]. unfold grole_of. rewrite Ed. cbn.
  destruct (rrole dl); try discriminate. reflexivity.
Qed.

(** ** The theorem *)

Lemma lookup_some_in : forall (tys : list (rel * list ty)) r ts, lookup tys r = Some ts -> In r (map fst tys).
Proof.
  induction tys as [|[x t] tys IH]; intros r ts H; cbn in H; [discriminate |].
  destruct (String.eqb r x) eqn:E; [apply String.eqb_eq in E; subst; left; reflexivity | right; eapply IH; eauto].
Qed.

Lemma lookup_in_some : forall (tys : list (rel * list ty)) r, In r (map fst tys) -> exists ts, lookup tys r = Some ts.
Proof.
  induction tys as [|[x t] tys IH]; intros r H; [destruct H |]. cbn in *.
  destruct (String.eqb r x) eqn:E; [exists t; reflexivity |].
  destruct H as [-> | H]; [rewrite String.eqb_refl in E; discriminate | exact (IH r H)].
Qed.

Lemma tys_keys : forall D Rs tys, all_some (map (fun r => option_map (fun ts => (r, ts)) (cols D r)) Rs) = Some tys ->
  map fst tys = Rs.
Proof.
  intros D Rs. induction Rs as [|x Rs IH]; intros tys H; cbn in H; [injection H as <-; reflexivity |].
  destruct (cols D x) as [ts|]; [| discriminate]. cbn in H.
  destruct (all_some (map (fun r => option_map (fun ts => (r, ts)) (cols D r)) Rs)) as [tys'|] eqn:E; [| discriminate].
  injection H as <-. cbn. rewrite (IH tys' eq_refl). reflexivity.
Qed.

Lemma in_combine_seq : forall {A} (l : list A) a x i, In (x, i) (combine l (seq a (length l))) ->
  a <= i /\ nth_error l (i - a) = Some x.
Proof.
  intros A l. induction l as [|y l IH]; intros a x i H; [destruct H |]. cbn in H. destruct H as [H | H].
  - injection H as <- <-. split; [lia |]. rewrite PeanoNat.Nat.sub_diag. reflexivity.
  - destruct (IH (S a) x i H) as [Ha Hn]. split; [lia |]. replace (i - a) with (S (i - S a)) by lia. exact Hn.
Qed.

Lemma nth_combine_seq : forall {A} (l : list A) a j x, nth_error l j = Some x ->
  nth_error (combine l (seq a (length l))) j = Some (x, a + j).
Proof.
  intros A l. induction l as [|y l IH]; intros a j x H; [destruct j; discriminate |].
  destruct j as [|j]; cbn in H |- *; [injection H as <-; rewrite PeanoNat.Nat.add_0_r; reflexivity |].
  rewrite (IH (S a) j x H). f_equal. f_equal. lia.
Qed.

Lemma rel_args_slice : forall r d, rel_args r d = map snd (slice d r).
Proof. reflexivity. Qed.

Lemma filter_sorted_sub : forall (p : rel -> bool) l, StronglySorted slt l -> StronglySorted slt (filter p l).
Proof. intros. apply ss_filter. exact H. Qed.

Lemma gevals_length : forall G rho es vs, gevals G rho es = Some vs -> length vs = length es.
Proof.
  intros G rho es. induction es as [|e es IH]; intros vs H; cbn in H; [injection H as <-; reflexivity |].
  destruct (geval G rho e); [| discriminate]. destruct (gevals G rho es) as [vs'|] eqn:E; [| discriminate].
  injection H as <-. cbn. f_equal. apply IH. reflexivity.
Qed.

(** ** Recursive strata *)

(** One semi-naive round, as sets: the facts the rules contribute are
    added; the round grew iff one of them is new; the new ones feed the
    next round. *)
Definition contributed (c : rule -> option db) (rs : list rule) (f : fact) : Prop :=
  exists r x, In r rs /\ c r = Some x /\ In f x.

Theorem sn_fold_spec : forall c rs acc ch0 nd0, StronglySorted flt acc ->
  let res := fold_left (sn_step c) rs (acc, ch0, nd0) in
  StronglySorted flt (fst (fst res)) /\
  (forall f, In f (fst (fst res)) <-> In f acc \/ contributed c rs f) /\
  (snd (fst res) = true <-> ch0 = true \/ exists f, contributed c rs f /\ ~ In f acc) /\
  (forall f, In f (snd res) <-> In f nd0 \/ (contributed c rs f /\ ~ In f acc)).
Proof.
  intros c rs. induction rs as [|r rs IH]; intros acc ch0 nd0 Sacc; cbn [fold_left].
  - cbn. split; [exact Sacc |]. split; [intros f; unfold contributed; split; [tauto | intros [H | [r [x [[] _]]]]; exact H] |].
    split; [split; [tauto | intros [H | [f [[r [x [[] _]]] _]]]; exact H] |].
    intros f. unfold contributed. split; [tauto | intros [H | [[r [x [[] _]]] _]]; exact H].
  - destruct (c r) as [x|] eqn:Ecr.
    + destruct (merge (norm x) acc) as [l' ch1] eqn:Em.
      assert (Estep : sn_step c (acc, ch0, nd0) r = (l', ch0 || ch1, fresh (norm x) acc ++ nd0))
        by (unfold sn_step; rewrite Ecr, Em; reflexivity).
      rewrite Estep.
      destruct (norm_spec x) as [Nx Sx].
      pose proof (merge_sorted (norm x) acc Sx Sacc) as Sl. rewrite Em in Sl. cbn in Sl.
      destruct (merge_spec (norm x) acc) as [Ml _]. rewrite Em in Ml. cbn in Ml.
      pose proof (merge_flag (norm x) acc Sx Sacc) as Mf. rewrite Em in Mf. cbn in Mf.
      destruct (IH l' (ch0 || ch1) (fresh (norm x) acc ++ nd0) Sl) as [S1 [I1 [C1 D1]]]. cbv zeta in *.
      assert (Hc : forall f, contributed c (r :: rs) f <-> In f x \/ contributed c rs f).
      { intros f. unfold contributed. split.
        - intros [r' [x' [[<- | Hr'] [Ec Hf]]]]; [rewrite Ecr in Ec; injection Ec as <-; left; exact Hf |].
          right. exists r', x'. auto.
        - intros [Hf | [r' [x' [Hr' [Ec Hf]]]]]; [exists r, x; split; [left; reflexivity | auto] | exists r', x'; split; [right; exact Hr' | auto]]. }
      split; [exact S1 |]. split.
      * intros f. rewrite I1, Ml, Nx, Hc. tauto.
      * split.
        -- rewrite C1, orb_true_iff, Mf. split.
           ++ intros [[H | [f [Hf Hn]]] | [f [Hf Hn]]]; [left; exact H | right; exists f; split; [apply Hc; left; apply Nx, Hf | exact Hn] |].
              right. exists f. split; [apply Hc; right; exact Hf |]. intros Ha. apply Hn, Ml. right. exact Ha.
           ++ intros [H | [f [Hf Hn]]]; [left; left; exact H |]. apply Hc in Hf as [Hf | Hf].
              ** left. right. exists f. split; [apply Nx, Hf | exact Hn].
              ** destruct (in_dec fact_eq_dec f x) as [Hx | Hx].
                 --- left. right. exists f. split; [apply Nx, Hx | exact Hn].
                 --- right. exists f. split; [exact Hf |]. rewrite Ml, Nx. tauto.
        -- intros f. rewrite D1, in_app_iff, (fresh_iff _ _ _ Sx Sacc), Ml, Nx, Hc.
           destruct (in_dec fact_eq_dec f x); destruct (in_dec fact_eq_dec f acc); tauto.
    + assert (Estep : sn_step c (acc, ch0, nd0) r = (acc, ch0, nd0)) by (unfold sn_step; rewrite Ecr; reflexivity).
      rewrite Estep. destruct (IH acc ch0 nd0 Sacc) as [S1 [I1 [C1 D1]]]. cbv zeta in *.
      assert (Hc : forall f, contributed c (r :: rs) f <-> contributed c rs f).
      { intros f. unfold contributed. split.
        - intros [r' [x' [[<- | Hr'] [Ec Hf]]]]; [rewrite Ecr in Ec; discriminate |]. exists r', x'. auto.
        - intros [r' [x' [Hr' [Ec Hf]]]]. exists r', x'. split; [right; exact Hr' | auto]. }
      split; [exact S1 |]. split; [intros f; rewrite I1, Hc; tauto |].
      split; [rewrite C1; split; intros [H | [f [Hf Hn]]]; auto; right; exists f; split; auto; apply Hc; exact Hf |].
      intros f. rewrite D1, Hc. tauto.
Qed.

(** Rule outputs depend only on the facts of the relations the body reads. *)
Lemma rule_out_ext : forall d1 d2 r, (forall f, In f d1 <-> In f d2) ->
  forall f, In f (rule_out d1 r) <-> In f (rule_out d2 r).
Proof.
  intros d1 d2 r H f. rewrite !rule_out_iff, !apply_rule_of. apply rule_of_ext.
  intros E. rewrite !sols_iff. apply eval_body_ext. intros x ps vs _. apply H.
Qed.

(** The contributions of a [sat_split] round: the rules' outputs over the
    round's database ([own] and the frozen facts), or for linear rules after
    the first round over the previous round's new facts and the frozen ones. *)
Lemma contrib_spec : forall rs d frz own delta r,
  (forall x vs, frozen_rel rs x = true -> (In (x, vs) (own ++ frz) <-> In (x, vs) d)) ->
  (forall dl x vs, delta = Some dl -> frozen_rel rs x = true -> (In (x, vs) (dl ++ frz) <-> In (x, vs) d)) ->
  match contrib (stratum_ix_rels rs) (build_index (stratum_ix_rels rs) (stratum_rd_rels rs) d) rs frz delta (own ++ frz) r with
  | None => exists dl, delta = Some dl /\ body_frozen rs r = true
  | Some x => forall f, In f x <-> In f (rule_out (match delta with
                                                    | Some dl => if linear rs r then dl ++ frz else own ++ frz
                                                    | None => own ++ frz end) r)
  end.
Proof.
  intros rs d frz own delta r Hown Hdl.
  set (rels := stratum_ix_rels rs). set (ix := build_index rels (stratum_rd_rels rs) d).
  assert (Hix : ix_ok2 rels (stratum_rd_rels rs) ix d).
  { apply build_index_ok. intros x Hx. unfold rels, stratum_ix_rels, stratum_rd_rels in *.
    apply mem_In in Hx. apply mem_In. apply filter_In in Hx as [Hx Hf]. apply filter_In. split; [| exact Hf].
    apply in_flat_map in Hx as [r' [Hr' Hx]]. apply in_flat_map. exists r'. split; [exact Hr' |].
    eapply ix_rels_body. exact Hx. }
  assert (Hfz : forall x, mem x rels = true \/ mem x (stratum_rd_rels rs) = true -> frozen_rel rs x = true).
  { intros x [Hx | Hx]; apply mem_In in Hx; unfold rels, stratum_ix_rels, stratum_rd_rels in Hx;
      apply filter_In in Hx as [_ Hx]; exact Hx. }
  unfold contrib. destruct delta as [dl|].
  - destruct (body_frozen rs r) eqn:Hbf; [exists dl; auto |].
    intros f. apply fast_out_iff. unfold ix_ok. cbn [ix_srels].
    destruct (linear rs r).
    + apply (ix_ok2_same rels (stratum_rd_rels rs) ix d); [| exact Hix].
      intros x vs Hx. symmetry. apply (Hdl dl x vs eq_refl (Hfz x Hx)).
    + apply (ix_ok2_same rels (stratum_rd_rels rs) ix d); [| exact Hix].
      intros x vs Hx. symmetry. apply (Hown x vs (Hfz x Hx)).
  - intros f. apply fast_out_iff. unfold ix_ok. cbn [ix_srels].
    apply (ix_ok2_same rels (stratum_rd_rels rs) ix d); [| exact Hix].
    intros x vs Hx. symmetry. apply (Hown x vs (Hfz x Hx)).
Qed.

(** *** One round of the generated loop *)

Definition rctx (Cl Cn : cctx) (rs : list rule) (first : bool) (r : rule) : cctx :=
  if first then Cn else if linear rs r then Cl else Cn.

Definition rrules (rs : list rule) (first : bool) (h : rel) : list rule :=
  filter (fun r => first || negb (body_frozen rs r)) (rules_of rs h).

(** A row new this round: some contributing rule derives it, and the
    head's table did not have it. *)
Definition rnew (rs : list rule) (first : bool) (dbof : rule -> db) (O : db) (h : rel) (vs : list value) : Prop :=
  (exists r, In r (rrules rs first h) /\ In (h, vs) (rule_out (dbof r) r)) /\ ~ In (h, vs) O.

Lemma row_args_inj : forall a b vs, row_args a = Some vs -> row_args b = Some vs -> a = b.
Proof.
  intros [| | | | l1 | | | | |] [| | | | l2 | | | | |] vs Ha Hb; try discriminate. cbn in *.
  rewrite (decs_inj _ _ _ Ha Hb). reflexivity.
Qed.

Lemma rrules_head : forall rs first h r, In r (rrules rs first h) -> head r = h /\ In r rs.
Proof.
  intros rs first h r H. unfold rrules, rules_of in H. apply filter_In in H as [H _]. apply filter_In in H as [H E].
  apply String.eqb_eq in E. auto.
Qed.

Lemma news_ok : forall G rho Cl Cn rs first h T ts outs dbof O gsT v,
  cc_ty Cl = cc_ty Cn -> tyof Cn h = Some ts ->
  cg_merge (rctx Cl Cn rs first) ts (rrules rs first h) XNil = Some outs ->
  (forall r, In r rs -> tabs_ok G (rctx Cl Cn rs first r) (dbof r) /\ arity_ok (rctx Cl Cn rs first r) (dbof r) /\
                        StronglySorted flt (dbof r)) ->
  nth_error G T = Some (GA gsT) -> all_some (map row_args gsT) = Some (map snd (slice O h)) -> StronglySorted flt O ->
  geval G rho (XPrim (PMinusRows ts) [outs; XPrim PToList [XGlob T]]) = Some v ->
  exists nw nvs, v = GL nw /\ all_some (map row_args nw) = Some nvs /\ StronglySorted rlt nvs /\
    Forall (fun vs => length vs = length ts) nvs /\ (forall vs, In vs nvs <-> rnew rs first dbof O h vs).
Proof.
  intros G rho Cl Cn rs first h T ts outs dbof O gsT v Hty Hts Hm Hr HT Hgs SO Hg.
  rewrite geval_prim in Hg. cbn [gevals] in Hg.
  destruct (geval G rho outs) as [ov|] eqn:Ho; [| discriminate].
  rewrite geval_prim in Hg. cbn [gevals geval] in Hg. rewrite HT in Hg. cbn [prim_sem] in Hg.
  assert (Hr' : forall r, In r (rrules rs first h) ->
            tabs_ok G (rctx Cl Cn rs first r) (dbof r) /\ arity_ok (rctx Cl Cn rs first r) (dbof r) /\
            StronglySorted flt (dbof r) /\ tyof (rctx Cl Cn rs first r) (head r) = Some ts).
  { intros r Hin. destruct (rrules_head rs first h r Hin) as [Hh Hrs]. destruct (Hr r Hrs) as [A [B Cc]].
    split; [exact A |]. split; [exact B |]. split; [exact Cc |]. rewrite Hh.
    unfold rctx. destruct first; [exact Hts |]. destruct (linear rs r); [| exact Hts].
    unfold tyof in *. rewrite Hty. exact Hts. }
  destruct (cg_merge_ok (rctx Cl Cn rs first) dbof ts (rrules rs first h) XNil outs G rho [] [] Hm Hr' eq_refl eq_refl
              (SSorted_nil _) (Forall_nil _) ov Ho) as [ol [ovs [-> [Hod [So [Lo Io]]]]]].
  cbn [prim_sem] in Hg. injection Hg as <-.
  set (nw := gminus row_cmp ol gsT).
  assert (Gol : Forall good_row ol) by exact (good_rows ol ovs Hod).
  assert (GT0 : Forall good_row gsT) by exact (good_rows gsT _ Hgs).
  assert (Snw : StronglySorted nlt nw)
    by (apply (gminus_sorted row_cmp), (rows_native_sorted ol ovs Hod So)).
  assert (Inw : forall g, In g nw <-> In g ol /\ ~ In g gsT).
  { apply (gminus_in row_cmp good_row row_cmp_heq row_cmp_hrefl row_cmp_htrans ol gsT Gol GT0);
      [apply (rows_native_sorted ol ovs Hod So) | apply (rows_native_sorted gsT _ Hgs (slice_sorted O h SO))]. }
  assert (Gnw : Forall good_row nw).
  { apply Forall_forall. intros g Hg. apply Inw in Hg as [Hg _]. exact (proj1 (Forall_forall _ _) Gol g Hg). }
  destruct (decoded_exists nw Gnw) as [nvs Hnd].
  exists nw, nvs. split; [reflexivity |]. split; [exact Hnd |]. split; [exact (rows_decoded_sorted nw nvs Hnd Snw) |].
  assert (Inv : forall vs, In vs nvs <-> In vs ovs /\ ~ In vs (map snd (slice O h))).
  { intros vs. rewrite (decoded_in nw nvs vs Hnd), (decoded_in ol ovs vs Hod), (decoded_in gsT _ vs Hgs). split.
    - intros [g [Hg Rg]]. apply Inw in Hg as [Hg Hn]. split; [exists g; auto |].
      intros [g' [Hg' Rg']]. apply Hn. rewrite (row_args_inj g g' vs Rg Rg'). exact Hg'.
    - intros [[g [Hg Rg]] Hn]. exists g. split; [| exact Rg]. apply Inw. split; [exact Hg |].
      intros Hg'. apply Hn. exists g. auto. }
  split.
  - apply Forall_forall. intros vs Hvs. apply Inv in Hvs as [Hvs _]. exact (proj1 (Forall_forall _ _) Lo vs Hvs).
  - intros vs. rewrite Inv, Io, in_slice. unfold rnew. split.
    + intros [[[] | [r [Hin Hf]]] Hn]. split; [| exact Hn]. exists r. split; [exact Hin |].
      rewrite <- (proj1 (rrules_head rs first h r Hin)). exact Hf.
    + intros [[r [Hin Hf]] Hn]. split; [| exact Hn]. right. exists r. split; [exact Hin |].
      rewrite (proj1 (rrules_head rs first h r Hin)). exact Hf.
Qed.

Lemma sn_news_shape : forall Cl Cn rs hs tots first news,
  sn_news Cl Cn rs hs tots first = Some news ->
  length news = length hs /\ length tots = length hs /\
  forall i h T, nth_error hs i = Some h -> nth_error tots i = Some T ->
    exists ts outs, tyof Cn h = Some ts /\ cg_merge (rctx Cl Cn rs first) ts (rrules rs first h) XNil = Some outs /\
      nth_error news i = Some (XPrim (PMinusRows ts) [outs; XPrim PToList [XGlob T]]).
Proof.
  intros Cl Cn rs hs. induction hs as [|h hs IH]; intros [|T tots] first news Hs; cbn [sn_news] in Hs; try discriminate.
  - injection Hs as <-. split; [reflexivity |]. split; [reflexivity |]. intros i h T Hi. destruct i; discriminate.
  - destruct (tyof Cn h) as [ts|] eqn:Hts; [| discriminate]. cbn [obind] in Hs.
    destruct (cg_merge _ ts _ XNil) as [outs|] eqn:Ho; [| discriminate]. cbn [obind] in Hs.
    destruct (sn_news Cl Cn rs hs tots first) as [rest|] eqn:Hr; [| discriminate]. cbn [obind] in Hs.
    injection Hs as <-. destruct (IH tots first rest Hr) as [L1 [L2 H]].
    split; [cbn; lia |]. split; [cbn; lia |].
    intros [|i] h' T' Hi HT; cbn in Hi, HT.
    + injection Hi as <-. injection HT as <-. exists ts, outs. auto.
    + exact (H i h' T' Hi HT).
Qed.

Lemma lets_eval : forall G ds b rho v, geval G rho (lets ds b) = Some v ->
  exists vs, length vs = length ds /\
    (forall i d, nth_error ds i = Some d -> exists rho' w, nth_error vs i = Some w /\ geval G rho' d = Some w) /\
    geval G (rev vs ++ rho) b = Some v.
Proof.
  intros G ds. induction ds as [|d ds IH]; intros b rho v H; cbn [lets] in H.
  - exists []. split; [reflexivity |]. split; [intros i d Hi; destruct i; discriminate | exact H].
  - rewrite geval_let in H. destruct (geval G rho d) as [w|] eqn:Hw; [| discriminate].
    destruct (IH b (w :: rho) v H) as [vs [L [Hd Hb]]].
    exists (w :: vs). split; [cbn; lia |]. split.
    + intros [|i] d' Hi; cbn in Hi; [injection Hi as <-; exists rho, w; auto | exact (Hd i d' Hi)].
    + cbn [rev]. rewrite <- app_assoc. exact Hb.
Qed.

Lemma any_new_ok : forall G E k j a, j <= k ->
  (forall m, m < k -> exists l, nth_error E (k - S m) = Some (GL l)) ->
  geval G E (any_new k j) = Some a ->
  exists b, a = GB b /\ (b = true <-> exists m l, m < j /\ nth_error E (k - S m) = Some (GL l) /\ l <> []).
Proof.
  intros G E k j. induction j as [|j IH]; intros a Hj HE Hg; cbn [any_new] in Hg.
  - injection Hg as <-. exists false. split; [reflexivity |]. split; [discriminate | intros [m [l [Hm _]]]; lia].
  - rewrite geval_matchl in Hg. cbn [geval] in Hg.
    destruct (HE j ltac:(lia)) as [l Hl]. rewrite Hl in Hg. destruct l as [|x l].
    + destruct (IH a ltac:(lia) HE Hg) as [b [-> Hb]]. exists b. split; [reflexivity |]. rewrite Hb. split.
      * intros [m [l' [Hm [Hl' Hn]]]]. exists m, l'. split; [lia | auto].
      * intros [m [l' [Hm [Hl' Hn]]]]. exists m, l'. split; [| auto].
        destruct (PeanoNat.Nat.eq_dec m j) as [-> | Hne]; [rewrite Hl in Hl'; injection Hl' as <-; congruence | lia].
    + cbn in Hg. injection Hg as <-. exists true. split; [reflexivity |]. split; [intros _ | reflexivity].
      exists j, (x :: l). split; [lia |]. split; [exact Hl | discriminate].
Qed.

Lemma nth_error_combine' : forall {A B} (l1 : list A) (l2 : list B) i x y,
  nth_error l1 i = Some x -> nth_error l2 i = Some y -> nth_error (combine l1 l2) i = Some (x, y).
Proof.
  intros A B l1. induction l1 as [|a l1 IH]; intros [|b l2] i x y H1 H2; destruct i; cbn in *; try discriminate.
  - congruence.
  - apply IH; assumption.
Qed.

Lemma nth_error_seq' : forall a k i, i < k -> nth_error (seq a k) i = Some (a + i).
Proof.
  intros a k. revert a. induction k as [|k IH]; intros a i H; [lia |].
  destruct i as [|i]; cbn; [f_equal; lia | rewrite IH by lia; f_equal; lia].
Qed.

Lemma nth_rev_app : forall {A} (vs : list A) rho m, m < length vs ->
  nth_error (rev vs ++ rho) (length vs - S m) = nth_error vs m.
Proof.
  intros A vs rho m Hm. rewrite nth_error_app1 by (rewrite length_rev; lia).
  rewrite nth_error_rev. rewrite (proj2 (PeanoNat.Nat.ltb_lt _ _)) by lia. f_equal. lia.
Qed.

Theorem round_ok : forall G rho Cl Cn rs hs tots tss first news dbof O,
  sn_news Cl Cn rs hs tots first = Some news -> cc_ty Cl = cc_ty Cn ->
  length tss = length hs -> (forall i h ts, nth_error hs i = Some h -> nth_error tss i = Some ts -> tyof Cn h = Some ts) ->
  (forall r, In r rs -> tabs_ok G (rctx Cl Cn rs first r) (dbof r) /\ arity_ok (rctx Cl Cn rs first r) (dbof r) /\
                        StronglySorted flt (dbof r)) ->
  (forall i h T, nth_error hs i = Some h -> nth_error tots i = Some T ->
     exists gs, nth_error G T = Some (GA gs) /\ all_some (map row_args gs) = Some (map snd (slice O h))) ->
  StronglySorted flt O ->
  forall st, geval G rho (lets news (round_tup (length hs) tss tots)) = Some st ->
  exists ch tl dl, st = GT (GB ch :: tl ++ dl) /\ length tl = length hs /\ length dl = length hs /\
    (ch = true <-> exists h vs, In h hs /\ rnew rs first dbof O h vs) /\
    forall i h ts, nth_error hs i = Some h -> nth_error tss i = Some ts ->
      (exists gs vss, nth_error tl i = Some (GA gs) /\ all_some (map row_args gs) = Some vss /\ StronglySorted rlt vss /\
         (forall vs, In vs vss <-> In (h, vs) O \/ rnew rs first dbof O h vs)) /\
      (exists gs vss, nth_error dl i = Some (GA gs) /\ all_some (map row_args gs) = Some vss /\ StronglySorted rlt vss /\
         Forall (fun vs => length vs = length ts) vss /\ (forall vs, In vs vss <-> rnew rs first dbof O h vs)).
Proof.
  intros G rho Cl Cn rs hs tots tss first news dbof O Hn Hty Ltss Htss Hr Htot SO st Hg.
  destruct (sn_news_shape Cl Cn rs hs tots first news Hn) as [Lnews [Ltots Hsh]].
  destruct (lets_eval G news _ rho st Hg) as [nv [Lnv [Hnv Hb]]].
  set (k := length hs) in *.
  (* what each new value is *)
  assert (Hnew : forall i h, nth_error hs i = Some h -> exists ts nw nvs, nth_error tss i = Some ts /\
                   nth_error nv i = Some (GL nw) /\ all_some (map row_args nw) = Some nvs /\ StronglySorted rlt nvs /\
                   Forall (fun vs => length vs = length ts) nvs /\ (forall vs, In vs nvs <-> rnew rs first dbof O h vs)).
  { intros i h Hi.
    destruct (nth_error tots i) as [T|] eqn:HT; [| apply nth_error_None in HT; apply nth_error_Some_length' in Hi; lia].
    destruct (Hsh i h T Hi HT) as [ts [outs [Hts [Ho Hni]]]].
    destruct (nth_error tss i) as [ts'|] eqn:Hts'; [| apply nth_error_None in Hts'; apply nth_error_Some_length' in Hi; lia].
    rewrite (Htss i h ts' Hi Hts') in Hts. injection Hts as <-.
    destruct (Hnv i _ Hni) as [rho' [w [Hw Gw]]].
    destruct (Htot i h T Hi HT) as [gsT [HgT Hgs]].
    destruct (news_ok G rho' Cl Cn rs first h T ts' outs dbof O gsT w Hty (Htss i h ts' Hi Hts') Ho Hr HgT Hgs SO Gw)
      as [nw [nvs [-> [Hd [Sv [Lv Iv]]]]]].
    exists ts', nw, nvs. split; [reflexivity |]. split; [exact Hw |]. split; [exact Hd |]. split; [exact Sv |]. split; [exact Lv | exact Iv]. }
  unfold round_tup in Hb. rewrite geval_tup in Hb. cbn [gevals] in Hb.
  destruct (geval G (rev nv ++ rho) (any_new k k)) as [a|] eqn:Ha; [| discriminate].
  destruct (gevals G (rev nv ++ rho) _) as [rest|] eqn:Hrest; [| discriminate]. injection Hb as <-.
  rewrite gevals_app in Hrest.
  destruct (gevals G (rev nv ++ rho) (map _ (combine (seq 0 k) (combine tots tss)))) as [tl|] eqn:Htl; [| discriminate].
  destruct (gevals G (rev nv ++ rho) (map _ (seq 0 k))) as [dl|] eqn:Hdl; [| discriminate].
  injection Hrest as <-.
  assert (HE : forall m, m < k -> exists l, nth_error (rev nv ++ rho) (k - S m) = Some (GL l)).
  { intros m Hm. destruct (nth_error hs m) as [h|] eqn:Hh; [| apply nth_error_None in Hh; lia].
    destruct (Hnew m h Hh) as [_ [nw [_ [_ [Hnvm _]]]]]. exists nw. rewrite <- Lnews, <- Lnv.
    rewrite nth_rev_app by lia. exact Hnvm. }
  (* the flag *)
  destruct (any_new_ok G (rev nv ++ rho) k k a (le_n k) HE Ha) as [ch [-> Hch]].
  assert (Ltl : length tl = k).
  { rewrite (gevals_length _ _ _ _ Htl), length_map, length_combine, length_seq, length_combine. lia. }
  assert (Ldl : length dl = k) by (rewrite (gevals_length _ _ _ _ Hdl), length_map, length_seq; reflexivity).
  exists ch, tl, dl. split; [reflexivity |]. split; [exact Ltl |]. split; [exact Ldl |].
  split.
  - rewrite Hch. split.
    + intros [m [l [Hm [Hl Hne]]]].
      destruct (nth_error hs m) as [h|] eqn:Hh; [| apply nth_error_None in Hh; lia].
      destruct (Hnew m h Hh) as [ts [nw [nvs [_ [Hnvm [Hd [_ [_ Iv]]]]]]]].
      rewrite <- Lnews, <- Lnv, nth_rev_app in Hl by lia. rewrite Hnvm in Hl. injection Hl as <-.
      destruct nw as [|g nw]; [congruence |]. cbn in Hd. destruct (row_args g) as [vs|] eqn:Rg; [| discriminate].
      destruct (all_some (map row_args nw)); [| discriminate]. injection Hd as <-.
      exists h, vs. split; [exact (nth_error_In _ _ Hh) | apply Iv; left; reflexivity].
    + intros [h [vs [Hh Hrn]]]. destruct (In_nth_error hs h Hh) as [m Hm].
      destruct (Hnew m h Hm) as [ts [nw [nvs [_ [Hnvm [Hd [_ [_ Iv]]]]]]]].
      assert (Hmk : m < k) by (apply nth_error_Some_length' in Hm; exact Hm).
      exists m, nw. split; [exact Hmk |].
      split; [rewrite <- Lnews, <- Lnv, nth_rev_app by lia; exact Hnvm |].
      intros ->. cbn in Hd. injection Hd as <-. apply Iv in Hrn. destruct Hrn.
  - intros i h ts Hi Hts.
    destruct (Hnew i h Hi) as [ts' [nw [nvs [Hts' [Hnvi [Hd [Sv [Lv Iv]]]]]]]]. rewrite Hts in Hts'. injection Hts' as <-.
    assert (Hik : i < k) by (apply nth_error_Some_length' in Hi; exact Hi).
    assert (EnvI : nth_error (rev nv ++ rho) (k - S i) = Some (GL nw)).
    { rewrite <- Lnews, <- Lnv, nth_rev_app by lia. exact Hnvi. }
    destruct (nth_error tots i) as [T|] eqn:HT; [| apply nth_error_None in HT; lia].
    destruct (Htot i h T Hi HT) as [gsT [HgT Hgs]].
    split.
    + destruct (gevals_nth G _ _ tl i (XPrim PArr [XPrim (PMergeRows ts) [XPrim PToList [XGlob T]; XVar (k - S i)]]) Htl) as [w [Hw Gw]].
      { rewrite nth_error_map, (nth_error_combine' _ _ i i (T, ts) (nth_error_seq' 0 k i Hik)
                                    (nth_error_combine' _ _ i T ts HT Hts)). reflexivity. }
      cbn [fst snd] in Gw. rewrite geval_prim in Gw. cbn [gevals] in Gw. rewrite geval_prim in Gw.
      cbn [gevals] in Gw. rewrite geval_prim in Gw. cbn [gevals geval] in Gw. rewrite HgT in Gw.
      cbn [prim_sem geval] in Gw. rewrite EnvI in Gw. cbn [prim_sem] in Gw. injection Gw as <-.
      set (m := gmerge row_cmp gsT nw).
      assert (GgT : Forall good_row gsT) by exact (good_rows gsT _ Hgs).
      assert (Gnw : Forall good_row nw) by exact (good_rows nw nvs Hd).
      assert (Gm : Forall good_row m).
      { apply Forall_forall. intros y Hy. apply (gmerge_in row_cmp good_row row_cmp_heq gsT nw GgT Gnw y) in Hy as [Hy | Hy];
          [exact (proj1 (Forall_forall _ _) GgT y Hy) | exact (proj1 (Forall_forall _ _) Gnw y Hy)]. }
      destruct (decoded_exists m Gm) as [mvs Hmd].
      exists m, mvs. split; [exact Hw |]. split; [exact Hmd |].
      split.
      * apply (rows_decoded_sorted m mvs Hmd).
        apply (gmerge_sorted row_cmp good_row row_cmp_heq row_cmp_hanti row_cmp_htrans gsT nw GgT Gnw);
          [apply (rows_native_sorted gsT _ Hgs (slice_sorted O h SO)) | apply (rows_native_sorted nw nvs Hd Sv)].
      * intros vs. rewrite (decoded_in m mvs vs Hmd), <- Iv, (decoded_in nw nvs vs Hd), <- in_slice, (decoded_in gsT _ vs Hgs).
        split.
        -- intros [g [Hg' Rg]]. apply (gmerge_in row_cmp good_row row_cmp_heq gsT nw GgT Gnw g) in Hg' as [Hg' | Hg'];
             [left | right]; exists g; auto.
        -- intros [[g [Hg' Rg]] | [g [Hg' Rg]]]; exists g; split; auto;
             apply (gmerge_in row_cmp good_row row_cmp_heq gsT nw GgT Gnw g); auto.
    + destruct (gevals_nth G _ _ dl i (XPrim PArr [XVar (k - S i)]) Hdl) as [w [Hw Gw]].
      { rewrite nth_error_map, (nth_error_seq' 0 k i Hik). reflexivity. }
      cbn [Nat.add] in Gw. rewrite geval_prim in Gw. cbn [gevals geval] in Gw. rewrite EnvI in Gw.
      cbn [prim_sem] in Gw. injection Gw as <-.
      exists nw, nvs. auto.
Qed.

(** *** Contexts and databases of the rounds *)

Lemma sorted_b_true : forall d, StronglySorted flt d -> sorted_b d = true.
Proof.
  intros d S. induction S as [| x l S IH F]; [reflexivity |]. destruct l as [|y l]; [reflexivity |].
  cbn. inversion F as [| ? ? Fy _]; subst. unfold flt in Fy. rewrite Fy. exact IH.
Qed.

Lemma lookup_app : forall {A} (l1 l2 : list (string * A)) x,
  lookup (l1 ++ l2) x = match lookup l1 x with Some v => Some v | None => lookup l2 x end.
Proof.
  intros A l1 l2 x. induction l1 as [|[y v] l1 IH]; [reflexivity |]. cbn. destruct (String.eqb x y); [reflexivity | exact IH].
Qed.

Lemma lookup_combine_nodup : forall (hs : list rel) (Ts : list nat) x, NoDup hs -> length Ts = length hs ->
  (forall T, lookup (combine hs Ts) x = Some T <-> exists i, nth_error hs i = Some x /\ nth_error Ts i = Some T) /\
  (lookup (combine hs Ts) x = None <-> ~ In x hs).
Proof.
  intros hs. induction hs as [|h hs IH]; intros [|T Ts] x Nd L; cbn in L; try discriminate.
  - cbn. split; [intros T; split; [discriminate | intros [i [Hi _]]; destruct i; discriminate] | tauto].
  - inversion Nd as [| ? ? Hh Nd']; subst. injection L as L. destruct (IH Ts x Nd' L) as [I1 I2]. cbn.
    destruct (String.eqb x h) eqn:E.
    + apply String.eqb_eq in E. subst h. split.
      * intros T'. split; [intros H; injection H as <-; exists 0; auto |].
        intros [[|i] [Hi HT]]; cbn in Hi, HT; [congruence |]. exfalso. apply Hh. eapply nth_error_In; eauto.
      * split; [discriminate | intros Hn; exfalso; apply Hn; left; reflexivity].
    + assert (Hne : x <> h) by (intros ->; rewrite String.eqb_refl in E; discriminate).
      split.
      * intros T'. rewrite I1. split; [intros [i [Hi HT]]; exists (S i); auto |].
        intros [[|i] [Hi HT]]; cbn in Hi, HT; [congruence | exists i; auto].
      * rewrite I2. split; [intros Hn [H | H]; [congruence | auto] | intros Hn H; apply Hn; right; exact H].
Qed.

Lemma tabof_own_ctx : forall C hs Ts x, NoDup hs -> length Ts = length hs ->
  (forall T, In x hs -> (tabof (own_ctx C hs Ts) x = Some T <-> exists i, nth_error hs i = Some x /\ nth_error Ts i = Some T)) /\
  (~ In x hs -> tabof (own_ctx C hs Ts) x = tabof C x).
Proof.
  intros C hs Ts x Nd L. destruct (lookup_combine_nodup hs Ts x Nd L) as [I1 I2].
  unfold tabof, own_ctx. cbn [cc_tab]. rewrite lookup_app. split.
  - intros T Hx. destruct (lookup (combine hs Ts) x) as [T'|] eqn:E.
    + rewrite <- I1. split; [intros H; injection H as <-; reflexivity | intros H; rewrite H; reflexivity].
    + exfalso. apply (proj1 I2 eq_refl), Hx.
  - intros Hx. destruct (lookup (combine hs Ts) x) as [T'|] eqn:E; [| reflexivity].
    exfalso. destruct (proj1 (I1 T') eq_refl) as [i [Hi _]]. apply Hx. eapply nth_error_In; eauto.
Qed.

(** The tables of a round's context stand for a database whose own
    relations' slices the given tables have, the rest being [d]'s. *)
Lemma own_ctx_tabs : forall G C d hs Ts db,
  tabs_ok G C d -> NoDup hs -> length Ts = length hs -> StronglySorted flt d -> StronglySorted flt db ->
  (forall i h T, nth_error hs i = Some h -> nth_error Ts i = Some T ->
     exists gs, nth_error G T = Some (GA gs) /\ all_some (map row_args gs) = Some (map snd (slice db h))) ->
  (forall x vs, ~ In x hs -> (In (x, vs) db <-> In (x, vs) d)) ->
  tabs_ok G (own_ctx C hs Ts) db.
Proof.
  intros G C d hs Ts db Ht Nd L Sd Sdb HTs Hsame x T ET.
  destruct (tabof_own_ctx C hs Ts x Nd L) as [O1 O2].
  destruct (in_dec string_dec x hs) as [Hx | Hx].
  - apply (O1 T Hx) in ET as [i [Hi HT]]. destruct (HTs i x T Hi HT) as [gs [Hg Hgs]].
    exists (GA gs). split; [exact Hg |]. exists gs. auto.
  - rewrite (O2 Hx) in ET. destruct (Ht x T ET) as [g [Hg [gs [-> Hgs]]]].
    exists (GA gs). split; [exact Hg |]. exists gs. split; [reflexivity |]. rewrite Hgs. f_equal.
    apply slice_rows_unique; [exact Sdb | apply slice_sorted, Sd |]. intros vs. rewrite in_slice. symmetry. apply Hsame, Hx.
Qed.

Lemma xglets_eval : forall G rho st x fs b n, length fs = n -> st = GT (x :: fs) ->
  forall i, i <= n -> geval G (st :: rho) (xglets n i b) = geval (G ++ firstn i (skipn (n - i) fs)) (st :: rho) b.
Proof.
  intros G rho st x fs b n Ln -> i. revert G. induction i as [|i IH]; intros G Hi.
  - cbn. rewrite app_nil_r. reflexivity.
  - cbn [xglets]. cbn [geval nth_error length]. rewrite Ln, PeanoNat.Nat.eqb_refl.
    replace (n - i) with (S (n - S i)) by lia. cbn [nth_error].
    rewrite (nth_error_nth fs (n - S i)) by lia. rewrite IH by lia. rewrite <- app_assoc. f_equal. f_equal.
    rewrite (skipn_nth fs (n - S i)) by lia. replace (S (n - S i)) with (n - i) by lia. reflexivity.
Qed.

(** *** A generated round is a [sat_split] round *)

(** The state of the loop: whether the last round grew, each head's table
    (standing for [O]'s facts), each head's new rows (the facts of [nd]). *)
Definition rstate (hs : list rel) (tss : list (list ty)) (st : gv) (ch : bool) (O nd : db) : Prop :=
  exists tl dl, st = GT (GB ch :: tl ++ dl) /\ length tl = length hs /\ length dl = length hs /\
    forall i h ts, nth_error hs i = Some h -> nth_error tss i = Some ts ->
      (exists gs, nth_error tl i = Some (GA gs) /\ all_some (map row_args gs) = Some (map snd (slice O h))) /\
      (exists gs vss, nth_error dl i = Some (GA gs) /\ all_some (map row_args gs) = Some vss /\ StronglySorted rlt vss /\
         Forall (fun vs => length vs = length ts) vss /\ forall vs, In vs vss <-> In (h, vs) nd).

Definition own_inv (hs : list rel) (tss : list (list ty)) (O : db) : Prop :=
  StronglySorted flt O /\ (forall f, In f O -> In (fst f) hs) /\
  (forall i h ts vs, nth_error hs i = Some h -> nth_error tss i = Some ts -> In (h, vs) O -> length vs = length ts).

Lemma heads_hs : forall rs x, In x (dedup_rels (map head rs)) <-> frozen_rel rs x = false.
Proof.
  intros rs x. rewrite dedup_rels_in. unfold frozen_rel, heads. rewrite negb_false_iff, mem_iff. reflexivity.
Qed.

Lemma frz_in : forall rs d f, In f (filter_rel (frozen_rel rs) (fun _ => true) d) <-> In f d /\ frozen_rel rs (fst f) = true.
Proof. intros rs d f. rewrite filter_rel_eq1, filter_In. reflexivity. Qed.

Lemma own0_in : forall rs d f, In f (filter_rel (fun x => negb (frozen_rel rs x)) (fun _ => true) d) <->
  In f d /\ frozen_rel rs (fst f) = false.
Proof. intros rs d f. rewrite filter_rel_eq1, filter_In, negb_true_iff. reflexivity. Qed.

(** A round's contributions, matched with the generated round's new rows. *)
Lemma round_match : forall rs d O delta (dbof : rule -> db) first,
  let frz := filter_rel (frozen_rel rs) (fun _ => true) d in
  let c := contrib (stratum_ix_rels rs) (build_index (stratum_ix_rels rs) (stratum_rd_rels rs) d) rs frz delta (O ++ frz) in
  first = match delta with None => true | Some _ => false end ->
  (forall f, In f O -> frozen_rel rs (fst f) = false) ->
  (forall dl f, delta = Some dl -> In f dl -> frozen_rel rs (fst f) = false) ->
  (forall r, In r rs -> (first = true \/ body_frozen rs r = false) ->
     forall f, In f (rule_out (dbof r) r) <->
               In f (rule_out (match delta with Some dl => if linear rs r then dl ++ frz else O ++ frz | None => O ++ frz end) r)) ->
  forall h vs, contributed c rs (h, vs) <-> exists r, In r (rrules rs first h) /\ In (h, vs) (rule_out (dbof r) r).
Proof.
  intros rs d O delta dbof first frz c Hfirst HO Hdl Hdb h vs.
  assert (Hown : forall x vs, frozen_rel rs x = true -> (In (x, vs) (O ++ frz) <-> In (x, vs) d)).
  { intros x vs' Hx. rewrite in_app_iff. unfold frz. rewrite frz_in. split.
    - intros [H | [H _]]; [specialize (HO _ H); cbn in HO; congruence | exact H].
    - intros H. right. split; [exact H | exact Hx]. }
  assert (Hd : forall dl x vs, delta = Some dl -> frozen_rel rs x = true -> (In (x, vs) (dl ++ frz) <-> In (x, vs) d)).
  { intros dl x vs' E Hx. rewrite in_app_iff. unfold frz. rewrite frz_in. split.
    - intros [H | [H _]]; [specialize (Hdl dl _ E H); cbn in Hdl; congruence | exact H].
    - intros H. right. split; [exact H | exact Hx]. }
  assert (Hcs : forall r, match c r with
                          | None => exists dl, delta = Some dl /\ body_frozen rs r = true
                          | Some x => forall f, In f x <-> In f (rule_out (match delta with
                                                                           | Some dl => if linear rs r then dl ++ frz else O ++ frz
                                                                           | None => O ++ frz end) r)
                          end) by (intros r; exact (contrib_spec rs d frz O delta r Hown Hd)).
  unfold contributed. split.
  - intros [r [x [Hr [Ec Hf]]]]. pose proof (Hcs r) as Cs. rewrite Ec in Cs.
    assert (Hcon : first = true \/ body_frozen rs r = false).
    { destruct delta as [dl|]; [| left; exact Hfirst]. right. unfold c, contrib in Ec.
      destruct (body_frozen rs r); [discriminate | reflexivity]. }
    apply Cs in Hf. apply (Hdb r Hr Hcon) in Hf.
    pose proof (proj1 (rule_out_iff _ _ _) Hf) as Ha. pose proof (apply_rule_head _ _ _ Ha) as Hh. cbn in Hh.
    exists r. split; [| exact Hf]. unfold rrules, rules_of. apply filter_In. split.
    + apply filter_In. split; [exact Hr | rewrite Hh; apply String.eqb_refl].
    + destruct Hcon as [-> | ->]; [reflexivity | destruct first; reflexivity].
  - intros [r [Hr Hf]]. unfold rrules, rules_of in Hr. apply filter_In in Hr as [Hr Hc]. apply filter_In in Hr as [Hr _].
    assert (Hcon : first = true \/ body_frozen rs r = false).
    { destruct first; [left; reflexivity | right; destruct (body_frozen rs r); [discriminate | reflexivity]]. }
    pose proof (Hcs r) as Cs.
    destruct (c r) as [x|] eqn:Ec.
    + exists r, x. split; [exact Hr |]. split; [exact Ec |]. apply Cs, (Hdb r Hr Hcon), Hf.
    + destruct Cs as [dl [E Hbf]]. subst delta. cbn in Hfirst. subst first. destruct Hcon as [H | H]; congruence.
Qed.

(** The round transition, both sides. *)
Lemma round_step : forall rs d hs tss O nd0 delta first dbof st ch1,
  let frz := filter_rel (frozen_rel rs) (fun _ => true) d in
  let c := contrib (stratum_ix_rels rs) (build_index (stratum_ix_rels rs) (stratum_rd_rels rs) d) rs frz delta (O ++ frz) in
  hs = dedup_rels (map head rs) -> first = match delta with None => true | Some _ => false end ->
  own_inv hs tss O -> (forall dl f, delta = Some dl -> In f dl -> In (fst f) hs) ->
  (forall r, In r rs -> (first = true \/ body_frozen rs r = false) ->
     forall f, In f (rule_out (dbof r) r) <->
               In f (rule_out (match delta with Some dl => if linear rs r then dl ++ frz else O ++ frz | None => O ++ frz end) r)) ->
  (exists tl dl, st = GT (GB ch1 :: tl ++ dl) /\ length tl = length hs /\ length dl = length hs /\
    (ch1 = true <-> exists h vs, In h hs /\ rnew rs first dbof O h vs) /\
    forall i h ts, nth_error hs i = Some h -> nth_error tss i = Some ts ->
      (exists gs vss, nth_error tl i = Some (GA gs) /\ all_some (map row_args gs) = Some vss /\ StronglySorted rlt vss /\
         (forall vs, In vs vss <-> In (h, vs) O \/ rnew rs first dbof O h vs)) /\
      (exists gs vss, nth_error dl i = Some (GA gs) /\ all_some (map row_args gs) = Some vss /\ StronglySorted rlt vss /\
         Forall (fun vs => length vs = length ts) vss /\ (forall vs, In vs vss <-> rnew rs first dbof O h vs))) ->
  let res := fold_left (sn_step c) rs (O, false, nd0) in
  nd0 = [] ->
  rstate hs tss st (snd (fst res)) (fst (fst res)) (snd res) /\ own_inv hs tss (fst (fst res)) /\
  (forall f, In f (snd res) -> In (fst f) hs) /\
  (forall f, In f (fst (fst res)) <-> In f O \/ exists r x, In r rs /\ c r = Some x /\ In f x).
Proof.
  intros rs d hs tss O nd0 delta first dbof st ch1 frz c Hhs Hfirst [SO [HOr HOa]] Hdl Hdb Hround res Hnd0. subst nd0.
  destruct (sn_fold_spec c rs O false [] SO) as [S1 [I1 [C1 D1]]]. fold res in S1, I1, C1, D1.
  assert (HOfz : forall f, In f O -> frozen_rel rs (fst f) = false) by (intros f Hf; apply heads_hs; rewrite <- Hhs; apply HOr, Hf).
  assert (Hdlfz : forall dl f, delta = Some dl -> In f dl -> frozen_rel rs (fst f) = false)
    by (intros dl f E Hf; apply heads_hs; rewrite <- Hhs; exact (Hdl dl f E Hf)).
  pose proof (round_match rs d O delta dbof first Hfirst HOfz Hdlfz Hdb) as Hm. fold frz c in Hm.
  assert (Hcf : forall f, contributed c rs f -> In (fst f) hs).
  { intros [x vs] Hc. apply Hm in Hc as [r [Hr _]]. rewrite Hhs. apply rrules_head in Hr as [Hh Hr].
    apply dedup_rels_in, in_map_iff. exists r. auto. }
  assert (Hrn : forall h vs, rnew rs first dbof O h vs <-> contributed c rs (h, vs) /\ ~ In (h, vs) O).
  { intros h vs. unfold rnew. rewrite Hm. reflexivity. }
  destruct Hround as [tl [dl [-> [Ltl [Ldl [Hch Hrows]]]]]].
  assert (Ech : ch1 = snd (fst res)).
  { apply eq_true_iff_eq. rewrite Hch, C1. split.
    - intros [h [vs [_ Hr]]]. right. exists (h, vs). apply Hrn. exact Hr.
    - intros [H | [f [Hf Hn]]]; [discriminate |]. exists (fst f), (snd f). split; [apply Hcf, Hf |].
      apply Hrn. destruct f. auto. }
  split; [| split; [| split]].
  - exists tl, dl. split; [rewrite Ech; reflexivity |]. split; [exact Ltl |]. split; [exact Ldl |].
    intros i h ts Hi Hts. destruct (Hrows i h ts Hi Hts) as [[gs [vss [Ht [Hgs [Sv Iv]]]]] [gd [vsd [Hd [Hgd [Sd' [Ld Id]]]]]]].
    split.
    + exists gs. split; [exact Ht |]. rewrite Hgs. f_equal. apply slice_rows_unique; [exact S1 | exact Sv |].
      intros vs. rewrite Iv, I1, Hrn. destruct (in_dec fact_eq_dec (h, vs) O); tauto.
    + exists gd, vsd. split; [exact Hd |]. split; [exact Hgd |]. split; [exact Sd' |]. split; [exact Ld |].
      intros vs. rewrite Id, D1, Hrn. cbn. tauto.
  - split; [exact S1 |]. split.
    + intros f Hf. apply I1 in Hf as [Hf | Hf]; [apply HOr, Hf | apply Hcf, Hf].
    + intros i h ts vs Hi Hts Hf. apply I1 in Hf as [Hf | Hf]; [exact (HOa i h ts vs Hi Hts Hf) |].
      destruct (in_dec fact_eq_dec (h, vs) O) as [Ho | Ho]; [exact (HOa i h ts vs Hi Hts Ho) |].
      destruct (Hrows i h ts Hi Hts) as [_ [gd [vsd [_ [_ [_ [Ld Id]]]]]]].
      apply (proj1 (Forall_forall _ _) Ld). apply Id, Hrn. auto.
  - intros f Hf. apply D1 in Hf as [[] | [Hf _]]. apply Hcf, Hf.
  - intros f. rewrite I1. reflexivity.
Qed.

(** *** The projections of the loop's final state *)

Definition projstep (k ng : nat) (st : gstate) (hi : rel * nat) : gstate :=
  mk_gstate (gs_defs st ++ [XProj (S (k + k)) (S (snd hi)) (XGlob (S ng))]) (S (gs_ng st))
            (set_tab (gs_ctx st) (fst hi) (gs_ng st)).

Lemma projs_ok : forall k ng hs' j st, NoDup hs' ->
  let st' := fold_left (projstep k ng) (combine hs' (seq j (length hs'))) st in
  gs_defs st' = gs_defs st ++ map (fun i => XProj (S (k + k)) (S i) (XGlob (S ng))) (seq j (length hs')) /\
  gs_ng st' = gs_ng st + length hs' /\ cc_ty (gs_ctx st') = cc_ty (gs_ctx st) /\
  (forall i x, nth_error hs' i = Some x -> tabof (gs_ctx st') x = Some (gs_ng st + i)) /\
  (forall x, ~ In x hs' -> tabof (gs_ctx st') x = tabof (gs_ctx st) x).
Proof.
  intros k ng hs'. induction hs' as [|h hs IH]; intros j st Nd st'.
  - subst st'. cbn. rewrite app_nil_r. split; [reflexivity |]. split; [lia |]. split; [reflexivity |].
    split; [intros i x Hi; destruct i; discriminate | auto].
  - inversion Nd as [| ? ? Hh Nd']; subst. subst st'. cbn [length seq combine fold_left].
    destruct (IH (S j) (projstep k ng st (h, j)) Nd') as [D [N [T [I1 I2]]]]. cbn [projstep gs_defs gs_ng gs_ctx fst snd] in *.
    split; [rewrite D, <- app_assoc; reflexivity |]. split; [rewrite N; lia |]. split; [exact T |].
    split.
    + intros [|i] x Hi; cbn in Hi.
      * injection Hi as <-. rewrite (I2 h Hh), tabof_set_tab, String.eqb_refl. f_equal. lia.
      * rewrite (I1 i x Hi). f_equal. lia.
    + intros x Hx. rewrite (I2 x ltac:(intros H; apply Hx; right; exact H)), tabof_set_tab.
      destruct (String.eqb x h) eqn:E; [apply String.eqb_eq in E; subst; exfalso; apply Hx; left; reflexivity | reflexivity].
Qed.

Lemma projs_run : forall G T x fs n j m G', nth_error G T = Some (GT (x :: fs)) -> S (length fs) = n -> j + m <= length fs ->
  run_defs G (map (fun i => XProj n (S i) (XGlob T)) (seq j m)) = Some G' -> G' = G ++ firstn m (skipn j fs).
Proof.
  intros G T x fs n j m. revert G j. induction m as [|m IH]; intros G j G' HT Hn Hjm Hr.
  - cbn in Hr. injection Hr as <-. rewrite app_nil_r. reflexivity.
  - cbn [seq map] in Hr. rewrite run_defs_cons, geval_proj in Hr. cbn [geval] in Hr. rewrite HT in Hr. cbn [length] in Hr.
    rewrite Hn, PeanoNat.Nat.eqb_refl in Hr. cbn [nth_error] in Hr. rewrite (nth_error_nth fs j) in Hr by lia.
    rewrite (IH (G ++ [nth j fs GU]) (S j) G' (nth_error_app_l _ _ _ _ HT) Hn ltac:(lia) Hr).
    rewrite <- app_assoc. f_equal. rewrite (skipn_nth fs j) by lia. reflexivity.
Qed.

(** *** Slices of the round databases *)

Lemma slice_frz_own : forall rs d h, frozen_rel rs h = false ->
  slice (filter_rel (fun x => negb (frozen_rel rs x)) (fun _ => true) d) h = slice d h.
Proof.
  intros rs d h Hh. unfold slice. rewrite filter_rel_eq1, <- filter_and. apply filter_ext.
  intros [x vs]. cbn. destruct (String.eqb x h) eqn:E; [apply String.eqb_eq in E; subst; rewrite Hh; reflexivity |].
  rewrite andb_false_r. reflexivity.
Qed.

Lemma merge_in : forall a b f, In f (fst (merge a b)) <-> In f a \/ In f b.
Proof. intros. apply (proj1 (merge_spec a b)). Qed.

(** *** The databases a round reads *)

(** A head's facts [ownx] beside the frozen facts. *)
Lemma own_db_facts : forall C d rs hs tss ownx,
  hs = dedup_rels (map head rs) -> arity_ok C d -> StronglySorted flt d -> length tss = length hs ->
  (forall i h ts, nth_error hs i = Some h -> nth_error tss i = Some ts -> tyof C h = Some ts) ->
  own_inv hs tss ownx ->
  let db := fst (merge ownx (filter_rel (frozen_rel rs) (fun _ => true) d)) in
  StronglySorted flt db /\ (forall h vs, In h hs -> (In (h, vs) db <-> In (h, vs) ownx)) /\
  (forall x vs, ~ In x hs -> (In (x, vs) db <-> In (x, vs) d)) /\
  (forall x ts vs, tyof C x = Some ts -> In (x, vs) db -> length vs = length ts).
Proof.
  intros C d rs hs tss ownx Hhs Ha Sd Ltss Htss [So [Hoh Hoa]] db.
  assert (Sf : StronglySorted flt (filter_rel (frozen_rel rs) (fun _ => true) d))
    by (rewrite filter_rel_eq1; apply sorted_filter, Sd).
  assert (Hown : forall h vs, In h hs -> (In (h, vs) db <-> In (h, vs) ownx)).
  { intros h vs Hh. unfold db. rewrite merge_in, frz_in. cbn [fst].
    rewrite Hhs, heads_hs in Hh. rewrite Hh. intuition discriminate. }
  assert (Hfrz : forall x vs, ~ In x hs -> (In (x, vs) db <-> In (x, vs) d)).
  { intros x vs Hx. unfold db. rewrite merge_in, frz_in. cbn [fst].
    assert (Fx : frozen_rel rs x = true).
    { destruct (frozen_rel rs x) eqn:E; [reflexivity |]. exfalso. apply Hx. rewrite Hhs. apply heads_hs, E. }
    rewrite Fx. split; [intros [H | [H _]]; [exfalso; apply Hx, (Hoh _ H) | exact H] | intros H; right; auto]. }
  split; [apply merge_sorted; assumption |]. split; [exact Hown |]. split; [exact Hfrz |].
  intros x ts vs Hts Hin. destruct (in_dec string_dec x hs) as [Hx | Hx].
  - destruct (In_nth_error hs x Hx) as [i Hi].
    destruct (nth_error tss i) as [ts'|] eqn:Ht'.
    2: { apply nth_error_None in Ht'. apply nth_error_Some_length' in Hi. lia. }
    rewrite (Htss i x ts' Hi Ht') in Hts. injection Hts as <-.
    exact (Hoa i x ts' vs Hi Ht' (proj1 (Hown x vs Hx) Hin)).
  - apply (Ha x ts (x, vs) Hts). unfold slice. apply filter_In. split; [apply (Hfrz x vs Hx), Hin | apply String.eqb_refl].
Qed.

Lemma own_db_ok : forall G C d rs hs tss Ts ownx,
  hs = dedup_rels (map head rs) -> tabs_ok G C d -> arity_ok C d -> StronglySorted flt d -> length tss = length hs ->
  (forall i h ts, nth_error hs i = Some h -> nth_error tss i = Some ts -> tyof C h = Some ts) ->
  own_inv hs tss ownx -> length Ts = length hs ->
  (forall i h T, nth_error hs i = Some h -> nth_error Ts i = Some T ->
     exists gs, nth_error G T = Some (GA gs) /\ all_some (map row_args gs) = Some (map snd (slice ownx h))) ->
  let db := fst (merge ownx (filter_rel (frozen_rel rs) (fun _ => true) d)) in
  tabs_ok G (own_ctx C hs Ts) db /\ arity_ok (own_ctx C hs Ts) db /\ StronglySorted flt db.
Proof.
  intros G C d rs hs tss Ts ownx Hhs Ht Ha Sd Ltss Htss Hown LTs HTs db.
  pose proof (own_db_facts C d rs hs tss ownx Hhs Ha Sd Ltss Htss Hown) as F. cbv zeta in F.
  fold db in F. destruct F as [Sdb [Ho [Hf Har]]].
  split; [| split; [| exact Sdb]].
  - apply (own_ctx_tabs G C d hs Ts db Ht ltac:(rewrite Hhs; apply dedup_rels_nodup) LTs Sd Sdb); [| exact Hf].
    intros i h T Hi HT. destruct (HTs i h T Hi HT) as [gs [Hg Hgs]]. exists gs. split; [exact Hg |]. rewrite Hgs. f_equal.
    apply slice_rows_unique; [exact Sdb | apply slice_sorted, (proj1 Hown) |].
    intros vs. rewrite in_slice. symmetry. apply Ho. eapply nth_error_In. exact Hi.
  - intros x ts f Hts Hfx. destruct f as [x' vs]. pose proof (slice_fst db x (x', vs) Hfx) as Ex. cbn in Ex. subst x'.
    unfold slice in Hfx. apply filter_In in Hfx as [Hfx _]. exact (Har x ts vs Hts Hfx).
Qed.

Lemma while_go_S : forall G rho c b k st, while_go G rho c b (S k) st =
  match geval G (st :: rho) c with
  | Some (GB true) => match geval G (st :: rho) b with Some st' => while_go G rho c b k st' | None => None end
  | Some (GB false) => Some st
  | _ => None
  end.
Proof. reflexivity. Qed.

(** *** The generated loop runs [sat_split]'s later rounds *)

Lemma loop_ok : forall G1 C d rs hs tss ng news k frz,
  k = length hs -> frz = filter_rel (frozen_rel rs) (fun _ => true) d ->
  hs = dedup_rels (map head rs) -> length G1 = S ng -> tabs_ok G1 C d -> arity_ok C d -> StronglySorted flt d ->
  length tss = length hs -> (forall i h ts, nth_error hs i = Some h -> nth_error tss i = Some ts -> tyof C h = Some ts) ->
  sn_news (own_ctx C hs (seq (S ng + k) k)) (own_ctx C hs (seq (S ng) k)) rs hs (seq (S ng) k) false = Some news ->
  forall n st ch own nd stf, rstate hs tss st ch own nd -> own_inv hs tss own -> (forall f, In f nd -> In (fst f) hs) ->
  while_go G1 [] (XProj (S (k + k)) 0 (XVar 0)) (xglets (k + k) (k + k) (lets news (round_tup k tss (seq (S ng) k)))) n st
    = Some stf ->
  exists ownf ndf, rstate hs tss stf false ownf ndf /\ own_inv hs tss ownf /\
    (ch = true -> sat_split n (stratum_ix_rels rs) (build_index (stratum_ix_rels rs) (stratum_rd_rels rs) d) rs frz (Some nd) own
                  = Some (fst (merge ownf frz))) /\
    (ch = false -> ownf = own).
Proof.
  intros G1 C d rs hs tss ng news k frz Hk Hfrz Hhs HG1 Ht Ha Sd Ltss Htss Hn. subst k.
  set (Cl := own_ctx C hs (seq (S ng + length hs) (length hs))) in Hn.
  set (Cn := own_ctx C hs (seq (S ng) (length hs))) in Hn.
  intros n. induction n as [|n IH]; intros st ch own nd stf Hst Hown Hnd W; [discriminate |].
  destruct Hst as [tl [dl [Est [Ltl [Ldl Hrows]]]]].
  assert (Hc : geval G1 [st] (XProj (S (length hs + length hs)) 0 (XVar 0)) = Some (GB ch)).
  { rewrite geval_proj, Est. cbn [geval nth_error length]. rewrite length_app, Ltl, Ldl.
    rewrite PeanoNat.Nat.eqb_refl. reflexivity. }
  rewrite while_go_S, Hc in W.
  destruct ch.
  2: { injection W as <-. exists own, nd. split; [exists tl, dl; auto |]. split; [exact Hown |].
       split; [discriminate | reflexivity]. }
  set (body := xglets (length hs + length hs) (length hs + length hs) (lets news (round_tup (length hs) tss (seq (S ng) (length hs))))) in W.
  destruct (geval G1 [st] body) as [st'|] eqn:Eb; [| discriminate].
  unfold body in Eb.
  rewrite (xglets_eval G1 [] st (GB true) (tl ++ dl) _ (length hs + length hs) ltac:(rewrite length_app; lia) Est
             (length hs + length hs) (le_n _)) in Eb.
  rewrite PeanoNat.Nat.sub_diag in Eb. cbn [skipn] in Eb.
  rewrite firstn_all2 in Eb by (rewrite length_app; lia).
  set (G2 := G1 ++ tl ++ dl) in Eb.
  assert (Ht2 : tabs_ok G2 C d) by (apply tabs_ok_app, Ht).
  assert (LG2 : forall i, i < length hs -> nth_error G2 (S (ng + i)) = nth_error tl i).
  { intros i Hi. unfold G2. rewrite nth_error_app2 by lia. replace (S (ng + i) - length G1) with i by lia.
    apply nth_error_app1. lia. }
  assert (LG2' : forall i, nth_error G2 (S (ng + length hs + i)) = nth_error dl i).
  { intros i. unfold G2. rewrite nth_error_app2 by lia. rewrite nth_error_app2 by lia. f_equal. lia. }
  assert (Hnorm : own_inv hs tss (norm nd)).
  { destruct (norm_spec nd) as [Nn Sn]. split; [exact Sn |]. split.
    - intros f Hf. apply Hnd, Nn, Hf.
    - intros i h ts vs Hi Hts Hf. apply Nn in Hf.
      destruct (Hrows i h ts Hi Hts) as [_ [gs [vss [_ [_ [_ [Lv Iv]]]]]]].
      apply (proj1 (Forall_forall _ _) Lv), Iv, Hf. }
  assert (TL : forall i h T, nth_error hs i = Some h -> nth_error (seq (S ng + length hs) (length hs)) i = Some T ->
             exists gs, nth_error G2 T = Some (GA gs) /\ all_some (map row_args gs) = Some (map snd (slice (norm nd) h))).
  { intros i h T Hi HT. assert (Hik : i < length hs) by (apply nth_error_Some_length' in Hi; exact Hi).
    rewrite nth_error_seq' in HT by exact Hik. injection HT as <-.
    destruct (nth_error tss i) as [ts|] eqn:Hts; [| apply nth_error_None in Hts; lia].
    destruct (Hrows i h ts Hi Hts) as [_ [gs [vss [Hd [Hgs [Sv [_ Iv]]]]]]].
    exists gs. rewrite LG2'. split; [exact Hd |]. rewrite Hgs. f_equal.
    apply slice_rows_unique; [apply (proj2 (norm_spec nd)) | exact Sv |].
    intros vs. rewrite Iv. symmetry. apply (proj1 (norm_spec nd)). }
  assert (TT : forall i h T, nth_error hs i = Some h -> nth_error (seq (S ng) (length hs)) i = Some T ->
             exists gs, nth_error G2 T = Some (GA gs) /\ all_some (map row_args gs) = Some (map snd (slice own h))).
  { intros i h T Hi HT. assert (Hik : i < length hs) by (apply nth_error_Some_length' in Hi; exact Hi).
    rewrite nth_error_seq' in HT by exact Hik. injection HT as <-.
    destruct (nth_error tss i) as [ts|] eqn:Hts; [| apply nth_error_None in Hts; lia].
    destruct (Hrows i h ts Hi Hts) as [[gs [Hg Hgs]] _].
    exists gs. rewrite LG2 by exact Hik. auto. }
  pose proof (own_db_ok G2 C d rs hs tss _ (norm nd) Hhs Ht2 Ha Sd Ltss Htss Hnorm ltac:(rewrite length_seq; reflexivity) TL)
    as OL. cbv zeta in OL. rewrite <- Hfrz in OL. destruct OL as [TLo [ALo SLo]].
  pose proof (own_db_ok G2 C d rs hs tss _ own Hhs Ht2 Ha Sd Ltss Htss Hown ltac:(rewrite length_seq; reflexivity) TT)
    as OT. cbv zeta in OT. rewrite <- Hfrz in OT. destruct OT as [TTo [ATo STo]].
  set (dbof := fun r => if linear rs r then fst (merge (norm nd) frz) else fst (merge own frz)).
  assert (HR : forall r, In r rs -> tabs_ok G2 (rctx Cl Cn rs false r) (dbof r) /\ arity_ok (rctx Cl Cn rs false r) (dbof r) /\
                                    StronglySorted flt (dbof r)).
  { intros r _. unfold rctx, dbof. destruct (linear rs r); split; [exact TLo | split; [exact ALo | exact SLo] |
      exact TTo | split; [exact ATo | exact STo]]. }
  destruct (round_ok G2 [st] Cl Cn rs hs (seq (S ng) (length hs)) tss false news dbof own Hn eq_refl Ltss Htss HR TT
              (proj1 Hown) st' Eb) as [ch1 R1].
  assert (HDB : forall r, In r rs -> (false = true \/ body_frozen rs r = false) ->
     forall f, In f (rule_out (dbof r) r) <-> In f (rule_out (if linear rs r then nd ++ frz else own ++ frz) r)).
  { intros r _ _ f. apply rule_out_ext. intros g. unfold dbof. destruct (linear rs r);
      rewrite merge_in, in_app_iff; [rewrite (proj1 (norm_spec nd)) |]; reflexivity. }
  pose proof (round_step rs d hs tss own [] (Some nd) false dbof st' ch1) as RS. cbv zeta in RS. rewrite <- Hfrz in RS.
  destruct (RS Hhs eq_refl Hown ltac:(intros dl0 f E Hf; injection E as <-; exact (Hnd f Hf)) HDB R1 eq_refl)
    as [Rst [Rown [Rnd _]]].
  clear RS.
  set (c := contrib (stratum_ix_rels rs) (build_index (stratum_ix_rels rs) (stratum_rd_rels rs) d) rs frz (Some nd) (own ++ frz))
    in *.
  pose proof (sn_fold_spec c rs own false [] (proj1 Hown)) as SF. cbv zeta in SF.
  revert Rst Rown Rnd SF.
  match goal with |- context [fold_left ?f ?l ?a] => destruct (fold_left f l a) as [[o1 c1] n1] eqn:Ef end.
  cbn [fst snd]. intros Rst Rown Rnd [_ [I1 [C1 _]]].
  destruct (IH st' c1 o1 n1 stf Rst Rown Rnd W) as [ownf [ndf [Rf [Of [Ft Ff]]]]].
  exists ownf, ndf. split; [exact Rf |]. split; [exact Of |]. split; [| discriminate].
  intros _. cbn [sat_split].
  match goal with |- context [fold_left ?f ?l ?a] =>
    replace (fold_left f l a) with (o1, c1, n1) by (first [exact Ef | exact (eq_sym Ef)]) end.
  cbv beta iota.
  destruct c1; [exact (Ft eq_refl) |].
  rewrite (Ff eq_refl).
  assert (Eo : o1 = own).
  { apply fsorted_unique; [exact (proj1 Rown) | exact (proj1 Hown) |]. intros f. rewrite I1. split; [| auto].
    intros [H | H]; [exact H |]. destruct (in_dec fact_eq_dec f own) as [Hi | Hi]; [exact Hi |].
    exfalso. assert (Hx : false = true) by (apply C1; right; exists f; auto). discriminate. }
  rewrite Eo. reflexivity.
Qed.

(** *** A recursive stratum *)

Lemma cg_rec_ok : forall fuel s rs s', 0 < fuel -> reads_own rs = true ->
  cg_rec fuel rs (dedup_rels (map head rs)) s = Some s' -> stratum_spec fuel rs s s'.
Proof.
  intros fuel s rs s' Hfu Hro Hc.
  remember (dedup_rels (map head rs)) as hs eqn:Hhs.
  unfold cg_rec in Hc. cbv zeta in Hc.
  destruct (all_some (map (tabof (gs_ctx s)) hs)) as [tabs|] eqn:Htabs; [| discriminate]. cbn [obind] in Hc.
  destruct (all_some (map (tyof (gs_ctx s)) hs)) as [tss|] eqn:Htss0; [| discriminate]. cbn [obind] in Hc.
  destruct (sn_news (gs_ctx s) (gs_ctx s) rs hs tabs true) as [news1|] eqn:Hn1; [| discriminate]. cbn [obind] in Hc.
  destruct (sn_news (own_ctx (gs_ctx s) hs (seq (S (gs_ng s) + length hs) (length hs)))
              (own_ctx (gs_ctx s) hs (seq (S (gs_ng s)) (length hs))) rs hs (seq (S (gs_ng s)) (length hs)) false)
    as [news|] eqn:Hn; [| discriminate]. cbn [obind] in Hc.
  injection Hc as <-.
  set (round1 := lets news1 (round_tup (length hs) tss tabs)).
  set (cond := XProj (S (length hs + length hs)) 0 (XVar 0)).
  set (body := xglets (length hs + length hs) (length hs + length hs)
                 (lets news (round_tup (length hs) tss (seq (S (gs_ng s)) (length hs))))).
  set (loop := XWhile (XConst (GI (Z.of_nat (fuel - 1)))) (XGlob (gs_ng s)) cond body).
  set (s2 := add_def (add_def s round1) loop).
  change (stratum_spec fuel rs s (fold_left (projstep (length hs) (gs_ng s)) (combine hs (seq 0 (length hs))) s2)).
  assert (Nd : NoDup hs) by (rewrite Hhs; apply dedup_rels_nodup).
  pose proof (projs_ok (length hs) (gs_ng s) hs 0 s2 Nd) as P. cbv zeta in P.
  set (sf := fold_left (projstep (length hs) (gs_ng s)) (combine hs (seq 0 (length hs))) s2) in *.
  destruct P as [PD [PN [PT [PI PO]]]].
  assert (D2 : gs_defs s2 = gs_defs s ++ [round1; loop]) by (unfold s2, add_def; cbn [gs_defs]; rewrite <- app_assoc; reflexivity).
  assert (N2 : gs_ng s2 = S (S (gs_ng s))) by reflexivity.
  assert (C2 : gs_ctx s2 = gs_ctx s) by reflexivity.
  exists ([round1; loop] ++ map (fun i => XProj (S (length hs + length hs)) (S i) (XGlob (S (gs_ng s)))) (seq 0 (length hs))).
  split; [rewrite PD, D2, <- app_assoc; reflexivity |].
  split; [rewrite PN, N2, length_app, length_map, length_seq; cbn [length]; lia |].
  split; [rewrite PT, C2; reflexivity |].
  split.
  { intros x Hx. destruct (in_dec string_dec x hs) as [Hin | Hin].
    - destruct (In_nth_error hs x Hin) as [i Hi]. rewrite (PI i x Hi). discriminate.
    - rewrite (PO x Hin), C2. exact Hx. }
  intros G d HG Ht Ha Sd G' HG'.
  rewrite run_defs_app in HG'. cbn [run_defs] in HG'.
  destruct (geval G [] round1) as [st1|] eqn:E1; [| discriminate].
  destruct (geval (G ++ [st1]) [] loop) as [stf|] eqn:E2; [| discriminate].
  set (frz := filter_rel (frozen_rel rs) (fun _ => true) d).
  set (own0 := filter_rel (fun x => negb (frozen_rel rs x)) (fun _ => true) d).
  assert (Ltss : length tss = length hs) by exact (all_some_length' _ _ _ Htss0).
  assert (Htss : forall i h ts, nth_error hs i = Some h -> nth_error tss i = Some ts -> tyof (gs_ctx s) h = Some ts).
  { intros i h ts Hi Hts. destruct (all_some_nth _ _ _ i h Htss0 Hi) as [y [Hy Hy']]. congruence. }
  assert (Sown0 : StronglySorted flt own0) by (unfold own0; rewrite filter_rel_eq1; apply sorted_filter, Sd).
  assert (Sfrz : StronglySorted flt frz) by (unfold frz; rewrite filter_rel_eq1; apply sorted_filter, Sd).
  assert (Hown0 : own_inv hs tss own0).
  { split; [exact Sown0 |]. split.
    - intros f Hf. apply own0_in in Hf as [_ Hf]. rewrite Hhs. apply heads_hs, Hf.
    - intros i h ts vs Hi Hts Hf. apply own0_in in Hf as [Hf _]. apply (Ha h ts (h, vs) (Htss i h ts Hi Hts)).
      unfold slice. apply filter_In. split; [exact Hf | apply String.eqb_refl]. }
  assert (HR1 : forall r, In r rs -> tabs_ok G (rctx (gs_ctx s) (gs_ctx s) rs true r) d /\
                                     arity_ok (rctx (gs_ctx s) (gs_ctx s) rs true r) d /\ StronglySorted flt d)
    by (intros r _; unfold rctx; auto).
  assert (HT1 : forall i h T, nth_error hs i = Some h -> nth_error tabs i = Some T ->
             exists gs, nth_error G T = Some (GA gs) /\ all_some (map row_args gs) = Some (map snd (slice own0 h))).
  { intros i h T Hi HT. destruct (all_some_nth _ _ _ i h Htabs Hi) as [T' [ET HT']]. rewrite HT in HT'. injection HT' as <-.
    destruct (Ht h T ET) as [g [Hg [gs [-> Hgs]]]]. exists gs. split; [exact Hg |]. unfold own0.
    rewrite slice_frz_own; [exact Hgs |]. apply heads_hs. rewrite <- Hhs. eapply nth_error_In. exact Hi. }
  destruct (round_ok G [] (gs_ctx s) (gs_ctx s) rs hs tabs tss true news1 (fun _ => d) own0 Hn1 eq_refl Ltss Htss HR1 HT1
              Sown0 st1 E1) as [ch1 R1].
  assert (HDB1 : forall r, In r rs -> (true = true \/ body_frozen rs r = false) ->
                   forall f, In f (rule_out d r) <-> In f (rule_out (own0 ++ frz) r)).
  { intros r _ _ f. apply rule_out_ext. intros g. rewrite in_app_iff. unfold own0, frz. rewrite own0_in, frz_in.
    destruct (frozen_rel rs (fst g)); intuition discriminate. }
  pose proof (round_step rs d hs tss own0 [] None true (fun _ => d) st1 ch1) as RS. cbv zeta in RS. fold frz in RS.
  destruct (RS Hhs eq_refl Hown0 ltac:(intros dl f E; discriminate E) HDB1 R1 eq_refl) as [Rst1 [Rown1 [Rnd1 _]]].
  clear RS.
  set (c0 := contrib (stratum_ix_rels rs) (build_index (stratum_ix_rels rs) (stratum_rd_rels rs) d) rs frz None (own0 ++ frz))
    in *.
  pose proof (sn_fold_spec c0 rs own0 false [] Sown0) as SF. cbv zeta in SF.
  revert Rst1 Rown1 Rnd1 SF.
  match goal with |- context [fold_left ?f ?l ?a] => destruct (fold_left f l a) as [[o1 c1] n1] eqn:Ef1 end.
  cbn [fst snd]. intros Rst1 Rown1 Rnd1 [_ [I1 [C1 _]]].
  (* the loop *)
  assert (HG1 : length (G ++ [st1]) = S (gs_ng s)) by (rewrite length_app, HG; cbn [length]; lia).
  unfold loop in E2. rewrite geval_while in E2. cbn [geval] in E2.
  rewrite nth_error_app2 in E2 by lia. rewrite HG, PeanoNat.Nat.sub_diag in E2. cbn [nth_error] in E2.
  rewrite Nat2Z.id in E2.
  destruct (loop_ok (G ++ [st1]) (gs_ctx s) d rs hs tss (gs_ng s) news (length hs) frz eq_refl eq_refl Hhs HG1
              (tabs_ok_app _ _ _ _ Ht) Ha Sd Ltss Htss Hn (fuel - 1) st1 c1 o1 n1 stf Rst1 Rown1 Rnd1 E2)
    as [ownf [ndf [Rf [Of [Ft Ff]]]]].
  (* the projections *)
  destruct Rf as [tlf [dlf [Estf [Ltlf [Ldlf Hrf]]]]].
  assert (EG' : G' = ((G ++ [st1]) ++ [stf]) ++ tlf).
  { rewrite (projs_run ((G ++ [st1]) ++ [stf]) (S (gs_ng s)) (GB false) (tlf ++ dlf) (S (length hs + length hs)) 0 (length hs) G'
               ltac:(rewrite nth_error_app2 by lia; rewrite HG1, PeanoNat.Nat.sub_diag; cbn; rewrite Estf; reflexivity)
               ltac:(rewrite length_app; lia) ltac:(rewrite length_app; lia) HG').
    cbn [skipn]. rewrite firstn_app, Ltlf, PeanoNat.Nat.sub_diag, firstn_all2 by lia. cbn [firstn]. rewrite app_nil_r.
    reflexivity. }
  pose proof (own_db_facts (gs_ctx s) d rs hs tss ownf Hhs Ha Sd Ltss Htss Of) as OF. cbv zeta in OF. fold frz in OF.
  destruct OF as [Sd' [Ho' [Hf' Har']]].
  exists (fst (merge ownf frz)).
  split.
  { unfold saturate. rewrite Hro, (sorted_b_true d Sd). destruct fuel as [|n']; [lia |].
    cbn [sat_split].
    match goal with |- context [fold_left ?f ?l ?a] =>
      replace (fold_left f l a) with (o1, c1, n1) by (first [exact Ef1 | exact (eq_sym Ef1)]) end.
    cbv beta iota.
    assert (En : S n' - 1 = n') by lia. rewrite En in Ft.
    destruct c1; [exact (Ft eq_refl) |].
    rewrite (Ff eq_refl).
    assert (Eo : o1 = own0).
    { apply fsorted_unique; [exact (proj1 Rown1) | exact Sown0 |]. intros f. rewrite I1. split; [| auto].
      intros [H | H]; [exact H |]. destruct (in_dec fact_eq_dec f own0) as [Hi | Hi]; [exact Hi |].
      exfalso. assert (Hx : false = true) by (apply C1; right; exists f; auto). discriminate. }
    rewrite Eo. reflexivity. }
  split; [exact Sd' |].
  split; [rewrite EG', PN, N2, !length_app, HG, Ltlf; cbn [length]; lia |].
  split.
  { intros x T ET. destruct (in_dec string_dec x hs) as [Hin | Hin].
    - destruct (In_nth_error hs x Hin) as [i Hi]. rewrite (PI i x Hi), N2 in ET. injection ET as <-.
      destruct (nth_error tss i) as [ts|] eqn:Hts; [| apply nth_error_None in Hts; apply nth_error_Some_length' in Hi; lia].
      destruct (Hrf i x ts Hi Hts) as [[gs [Hg Hgs]] _].
      exists (GA gs). split.
      + rewrite EG', nth_error_app2 by (rewrite !length_app, HG; cbn [length]; lia).
        match goal with |- nth_error tlf ?e = _ => replace e with i by (rewrite !length_app, HG; cbn [length]; lia) end.
        exact Hg.
      + exists gs. split; [reflexivity |]. rewrite Hgs. f_equal.
        apply slice_rows_unique; [exact Sd' | apply slice_sorted, (proj1 Of) |].
        intros vs. rewrite in_slice. symmetry. apply Ho', Hin.
    - rewrite (PO x Hin), C2 in ET. destruct (Ht x T ET) as [g [Hg [gs [-> Hgs]]]].
      exists (GA gs). split; [rewrite EG', <- !app_assoc; apply nth_error_app_l, Hg |].
      exists gs. split; [reflexivity |]. rewrite Hgs. f_equal.
      apply slice_rows_unique; [exact Sd' | apply slice_sorted, Sd |].
      intros vs. rewrite in_slice. symmetry. apply Hf', Hin. }
  intros x ts f Hts Hfx. unfold tyof in Hts. rewrite PT, C2 in Hts. fold (tyof (gs_ctx s) x) in Hts.
  destruct f as [x' vs]. pose proof (slice_fst _ x (x', vs) Hfx) as Ex. cbn in Ex. subst x'.
  unfold slice in Hfx. apply filter_In in Hfx as [Hfx _]. exact (Har' x ts vs Hts Hfx).
Qed.

(** ** The whole program *)

Lemma cg_stratum_ok : forall fuel s rs s', 0 < fuel -> cg_stratum fuel s rs = Some s' -> stratum_spec fuel rs s s'.
Proof.
  intros fuel s rs s' Hf Hc. unfold cg_stratum in Hc. destruct (reads_own rs) eqn:Hro.
  - exact (cg_rec_ok fuel s rs s' Hf Hro Hc).
  - exact (cg_stratum_flat_ok fuel s rs s' Hf Hro Hc).
Qed.

Theorem cg_strata_ok : forall fuel ss s s', 0 < fuel -> cg_strata fuel s ss = Some s' ->
  exists ds, gs_defs s' = gs_defs s ++ ds /\ gs_ng s' = gs_ng s + length ds /\ cc_ty (gs_ctx s') = cc_ty (gs_ctx s) /\
    (forall x, tabof (gs_ctx s) x <> None -> tabof (gs_ctx s') x <> None) /\
    forall G d, length G = gs_ng s -> tabs_ok G (gs_ctx s) d -> arity_ok (gs_ctx s) d -> StronglySorted flt d ->
    forall G', run_defs G ds = Some G' ->
    exists d', run_strata fuel ss d = Some d' /\ StronglySorted flt d' /\ length G' = gs_ng s' /\
      tabs_ok G' (gs_ctx s') d' /\ arity_ok (gs_ctx s') d'.
Proof.
  intros fuel ss. induction ss as [|rs ss IH]; intros s s' Hf Hc; cbn [cg_strata] in Hc.
  - injection Hc as <-. exists []. rewrite app_nil_r, PeanoNat.Nat.add_0_r. repeat split; auto.
    intros G d HG Ht Ha Sd G' HG'. cbn in HG'. injection HG' as <-. exists d. auto.
  - destruct (cg_stratum fuel s rs) as [s1|] eqn:Hs1; [| discriminate]. cbn [obind] in Hc.
    destruct (cg_stratum_ok fuel s rs s1 Hf Hs1) as [ds1 [Hds1 [Hng1 [Hty1 [Hdom1 Hsem1]]]]].
    destruct (IH s1 s' Hf Hc) as [ds2 [Hds2 [Hng2 [Hty2 [Hdom2 Hsem2]]]]].
    exists (ds1 ++ ds2). split; [rewrite Hds2, Hds1, app_assoc; reflexivity |].
    split; [rewrite Hng2, Hng1, length_app; lia |]. split; [rewrite Hty2, Hty1; reflexivity |].
    split; [auto |].
    intros G d HG Ht Ha Sd G' HG'. rewrite run_defs_app in HG'.
    destruct (run_defs G ds1) as [G1|] eqn:HG1; [| discriminate].
    destruct (Hsem1 G d HG Ht Ha Sd G1 HG1) as [d1 [Hsat [Sd1 [L1 [T1 A1]]]]].
    destruct (Hsem2 G1 d1 L1 T1 A1 Sd1 G' HG') as [d2 [Hrun [Sd2 [L2 [T2 A2]]]]].
    exists d2. cbn [run_strata]. rewrite Hsat. auto.
Qed.

Theorem gen_run_spec : forall fuel p g state inputs s' outs,
  gen fuel p = Some g -> StronglySorted flt state ->
  gen_run g state inputs = Some (s', outs) -> tick fuel p state inputs = Some (s', outs).
Proof.
  intros fuel p g state inputs s' outs Hg Sst Hr.
  unfold gen in Hg.
  destruct (wf_prog p && rstrict (rsort (map rname (decls p))) && Nat.ltb 0 fuel) eqn:Hok; [| discriminate].
  cbn [negb] in Hg.
  apply andb_true_iff in Hok as [Hok Hfuel]. apply andb_true_iff in Hok as [Hwf Hrs]. apply PeanoNat.Nat.ltb_lt in Hfuel.
  set (D := decls p) in *. set (R := rsort (map rname D)) in *.
  pose proof (rstrict_sorted R Hrs) as SR. pose proof (slt_nodup R SR) as NdR.
  destruct (all_some (map (fun r => option_map (fun ts => (r, ts)) (cols D r)) R)) as [tys|] eqn:Htys; [| discriminate].
  cbn [obind] in Hg.
  set (n := length R) in *.
  set (C0 := mk_cctx (combine R (seq n n)) tys) in *.
  set (encs := map (fun ir => match lookup tys (fst ir) with
                              | Some ts => XPrim PArr [XFoldR (XGlob (snd ir)) XNil (XCons (XPrim (PRowEnc ts) [XVar 0]) (XVar 1))]
                              | None => XBail end) (combine R (seq 0 n))) in *.
  set (s0 := mk_gstate encs (n + n) C0) in *.
  destruct (cg_strata fuel s0 (strata p)) as [s1|] eqn:Hs1; [| discriminate]. cbn [obind] in Hg.
  set (outs0 := filter (fun r => match grole_of D r with Some Output => true | _ => false end) R) in *.
  set (states := filter (fun r => match grole_of D r with Some State => true | _ => false end) R) in *.
  destruct (cg_next (gs_ctx s1) (next_rules p) states s1 []) as [[s2 nexts]|] eqn:Hs2; [| discriminate].
  cbn [obind] in Hg.
  destruct (all_some (map (fun r => match tabof (gs_ctx s2) r, lookup tys r with
                                    | Some T, Some ts => Some (T, ts) | _, _ => None end) outs0)) as [outt|] eqn:Hout;
    [| discriminate].
  cbn [obind] in Hg. injection Hg as <-.
  unfold gen_run in Hr. cbn [gc_prog gc_rels gc_outs gc_states gp_defs gp_main] in Hr.
  set (d0 := add_facts inputs state) in *.
  assert (Sd0 : StronglySorted flt d0) by (apply add_facts_sorted, Sst).
  rewrite (split_rels_spec R d0 Sd0 SR) in Hr.
  unfold ir_exec, ir_exec_ref, run_prog in Hr. cbn [gp_defs gp_main] in Hr.
  set (Gin := map (fun rows => GL (map (fun vs => GL (map GRaw vs)) rows)) (map (fun r => rel_args r d0) R)) in *.
  destruct (cg_strata_ok fuel (strata p) s0 s1 Hfuel Hs1) as [ds1 [Hds1 [Hng1 [Hty1 [Hdom1 Hsem1]]]]].
  destruct (cg_next_ok (gs_ctx s1) (next_rules p) states s1 [] s2 nexts Hs2) as [ds2 [tl [Hds2 [Hng2 [Hctx2 [Hn [Ltl [Lds2 Hsem2]]]]]]]].
  cbn [app] in Hn. subst nexts.
  rewrite Hds2, Hds1 in Hr. cbn [gs_defs s0] in Hr. rewrite !run_defs_app in Hr.
  destruct (run_defs Gin encs) as [G1|] eqn:HG1; [| discriminate].
  destruct (run_defs G1 ds1) as [G2|] eqn:HG2; [| discriminate].
  destruct (run_defs G2 ds2) as [Gf|] eqn:HGf; [| discriminate].
  (* the encoded inputs *)
  assert (LGin : length Gin = n) by (unfold Gin; rewrite !length_map; reflexivity).
  destruct (encs_ok Gin tys d0 (combine R (seq 0 n)) Gin G1) as [tbls [-> [Lt Ht0]]].
  { intros r i Hin. apply in_combine_seq in Hin as [_ Hi]. rewrite PeanoNat.Nat.sub_0_r in Hi.
    unfold Gin. rewrite !nth_error_map, Hi. reflexivity. }
  { intros r i Hin. apply in_combine_seq in Hin as [_ Hi]. rewrite PeanoNat.Nat.sub_0_r in Hi.
    apply lookup_in_some. rewrite (tys_keys D R tys Htys). exact (nth_error_In _ _ Hi). }
  { exists []. rewrite app_nil_r. reflexivity. }
  { exact HG1. }
  (* the tables of the inputs *)
  assert (HT0 : tabs_ok (Gin ++ tbls) C0 d0).
  { intros r T ET. unfold tabof, C0 in ET. cbn [cc_tab] in ET.
    apply (lookup_combine_seq R n r NdR T) in ET as [i [Hi ->]].
    destruct (Ht0 i r i ltac:(exact (nth_combine_seq R 0 i r Hi))) as [gs [ts [Hgs [_ [Hrows _]]]]].
    exists (GA gs). split; [rewrite nth_error_app2, LGin by lia; replace (n + i - n) with i by lia; exact Hgs |].
    exists gs. split; [reflexivity | exact Hrows]. }
  assert (HA0 : arity_ok C0 d0).
  { intros r ts f Hts Hf. unfold tyof, C0 in Hts. cbn [cc_ty] in Hts.
    pose proof (lookup_some_in tys r ts Hts) as Hr0. rewrite (tys_keys D R tys Htys) in Hr0.
    destruct (In_nth_error R r Hr0) as [i Hi].
    destruct (Ht0 i r i ltac:(exact (nth_combine_seq R 0 i r Hi))) as [gs [ts' [_ [Hts' [_ Hl]]]]].
    rewrite Hts in Hts'. injection Hts' as <-. apply (proj1 (Forall_forall _ _) Hl).
    rewrite rel_args_slice. apply in_map, Hf. }
  destruct (Hsem1 (Gin ++ tbls) d0 ltac:(cbn [gs_ng s0]; rewrite length_app, LGin, Lt, length_combine, length_seq; lia)
              HT0 HA0 Sd0 G2 HG2) as [df [Hrun [Sdf [LG2 [Htf Haf]]]]].
  destruct (run_defs_prefix ds2 G2 Gf HGf) as [G3 HG3].
  (* the result *)
  rewrite geval_tup in Hr.
  destruct (gevals Gf [] (map (fun tt => dec_table (fst tt) (snd tt)) (outt ++ tl))) as [outsv|] eqn:Hev; [| discriminate].
  destruct (all_some (map unrows outsv)) as [res|] eqn:Hres; [| discriminate].
  injection Hr as Hs' Houts.
  assert (Lout : length outt = length outs0) by apply (all_some_length' _ _ _ Hout).
  assert (Lres : length res = length outt + length tl).
  { rewrite (all_some_length' _ _ _ Hres). rewrite (gevals_length _ _ _ _ Hev), length_map, length_app. reflexivity. }
  (* the outputs *)
  assert (Fo : Forall2 (fun r vss => StronglySorted rlt vss /\ forall vs, In vs vss <-> In (r, vs) df)
                 outs0 (firstn (length outs0) res)).
  { apply Forall2_nth_iff; [rewrite length_firstn; lia |].
    intros i r vss Hr Hv. rewrite nth_error_firstn in Hv.
    destruct (Nat.ltb i (length outs0)) eqn:Li; [| discriminate]. apply PeanoNat.Nat.ltb_lt in Li.
    destruct (all_some_nth _ outs0 outt i r Hout Hr) as [[T ts] [ETt Nt]].
    destruct (tabof (gs_ctx s2) r) as [T'|] eqn:ET; [| discriminate].
    destruct (lookup tys r) as [ts'|]; [| discriminate]. injection ETt as -> ->.
    rewrite Hctx2 in ET. destruct (Htf r T ET) as [gT [HgT [gs [-> Hgs]]]].
    destruct (main_ok Gf (outt ++ tl) outsv res Hev Hres i T ts gs ltac:(rewrite nth_error_app1 by lia; exact Nt)
                ltac:(rewrite HG3; apply nth_error_app_l, HgT)) as [vss' [Hv' Hn']].
    rewrite Hv in Hn'. injection Hn' as <-. rewrite Hgs in Hv'. injection Hv' as <-.
    split; [apply slice_sorted, Sdf |]. intros vs. apply in_slice. }
  (* the next state *)
  assert (Fn : Forall2 (fun h vss => StronglySorted rlt vss /\
                          forall vs, In vs vss <-> exists r, In r (rules_of (next_rules p) h) /\ In (h, vs) (rule_out df r))
                 states (skipn (length outs0) res)).
  { apply Forall2_nth_iff; [rewrite length_skipn; lia |].
    intros j h vss Hh Hv. rewrite nth_error_skipn in Hv.
    destruct (Hsem2 G2 df LG2 Htf Haf Sdf Gf HGf j h Hh) as [T [ts [ol [ovs [Ntl [_ [HgT [Hod [So Io]]]]]]]]].
    destruct (main_ok Gf (outt ++ tl) outsv res Hev Hres (length outs0 + j) T ts ol
                ltac:(rewrite nth_error_app2 by lia; replace (length outs0 + j - length outt) with j by lia; exact Ntl)
                HgT) as [vss' [Hv' Hn']].
    rewrite Hv in Hn'. injection Hn' as <-. rewrite Hod in Hv'. injection Hv' as <-. auto. }
  destruct (facts_of_spec _ outs0 _ (filter_sorted_sub _ R SR) Fo) as [So' Io'].
  destruct (facts_of_spec _ states _ (filter_sorted_sub _ R SR) Fn) as [Sn' In'].
  rewrite tick_eq. fold d0. fold D. rewrite Hrun. cbv zeta. rewrite <- Hs', <- Houts. f_equal. f_equal.
  - destruct (apply_all_spec df (next_rules p) []) as [Hall [_ [Hsrt _]]].
    apply fsorted_unique; [apply Hsrt; constructor | exact Sn' |].
    intros f. rewrite Hall, In'. split.
    + intros [[] | Hf]. apply in_flat_map in Hf as [r [Hr Hf]].
      pose proof (apply_rule_head _ _ _ Hf) as Hhd.
      destruct (next_head_state p r Hwf Hr) as [Hn1 Hn2].
      split.
      * rewrite Hhd. unfold states. apply filter_In. split; [unfold R; rewrite rsort_in; exact Hn1 |].
        fold D in Hn2. rewrite Hn2. reflexivity.
      * exists r. split; [unfold rules_of; apply filter_In; split; [exact Hr | rewrite Hhd; apply String.eqb_refl] |].
        destruct f as [x vs]. cbn in *. apply rule_out_iff. exact Hf.
    + intros [_ [r [Hr Hf]]]. right. apply in_flat_map. exists r.
      unfold rules_of in Hr. apply filter_In in Hr as [Hr _]. split; [exact Hr |].
      destruct f as [x vs]. cbn in *. apply rule_out_iff. exact Hf.
  - rewrite outputs_eq. apply fsorted_unique; [apply sorted_filter, Sdf | exact So' |].
    intros [x vs]. rewrite filter_In, Io'. cbn [fst snd]. unfold outs0. rewrite filter_In.
    rewrite has_role_out. unfold R. rewrite rsort_in. fold D.
    destruct (grole_of D x) as [[]|]; split; intros H; intuition congruence.
Qed.
