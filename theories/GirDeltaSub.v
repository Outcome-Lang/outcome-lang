(** * Reads of a table kept as a base and two overlays (gend, step 3)

    A delta state's rows are carried as three flat sorted tables: the base
    [B] (unchanged between compactions), the rows added since [P] and the
    base rows removed since [M]. The table they stand for is
    [F = gmerge (gminus B M) P] ([oview]); [ovl_inv]: all three strictly
    sorted good rows, [M] within [B], [P] apart from [B], and [|B| + |P|]
    a native integer.

    The code generator ([GirGen]) reads a relation's table as one global.
    [dsub D] rewrites code written against the tables [F] (one global per
    entry of [D]) into code that reads [B], [P] and [M] instead:
    - a scan of the table's rows (all of them, or the rows a first-column
      search finds: the two loops [GirGen.cg_plan] writes for an atom and a
      negated atom), whose body does not read the row's index, becomes a
      scan over [B]'s rows in index ranges between the overlays' rows
      ([ocore]): the rows of [P] and [M] in the same window, merged, are
      the events; each event's place in [B] is a binary search; a removed
      row is skipped and an added row runs the body once. The rows reach
      the body in [F]'s order, so the scan computes what the plain scan
      computes;
    - any other read of the global gets [F] itself ([mat]: a merge, O(rows)).

    [dsub_ok]: in globals where each entry's [B], [P], [M] stand where the
    plain code has [F] ([orel]), when the rewritten code returns, the
    plain code returns the same value. *)

From Stdlib Require Import ZArith String List Bool Lia Sorting.Sorted.
From OC Require Import Types Order Expr Rules Plan Gir GirFacts GirGen GirProof.
From OC Require GirFuse GirFuseResp.
Import ListNotations.

(** ** The overlays of a table *)

(** An entry: where the plain code reads the table ([ov_b], which holds [B]
    in the rewritten code's globals), where [P] and [M] are, and the
    columns. *)
Record ovl : Type := mk_ovl { ov_b : nat; ov_p : nat; ov_m : nat; ov_ts : list ty }.

Definition ovl_of (D : list ovl) (i : nat) : option ovl := find (fun o => Nat.eqb (ov_b o) i) D.

(** The table's rows, as a list. *)
Definition flist (o : ovl) : ge :=
  XPrim (PMergeRows (ov_ts o))
    [XPrim (PMinusRows (ov_ts o)) [XPrim PToList [XGlob (ov_b o)]; XPrim PToList [XGlob (ov_m o)]];
     XPrim PToList [XGlob (ov_p o)]].

(** The table itself. *)
Definition mat (o : ovl) : ge := XPrim PArr [flist o].

(** [i] renamed past [s] new locals at [c]. *)
Definition shf (c s i : nat) : nat := if Nat.ltb i c then i else i + s.

(** A window bound of table [T] in the scan's environment shifted by [sh]
    locals: the keys are locals [sh + 2] (low) and [sh + 1] (high);
    without keys, the whole table. *)
Definition obnd (kd : option nat) (T : nat) (upper : bool) (sh : nat) : ge :=
  match kd with
  | Some n => XPrim (PBsearch n upper) [XGlob T; XVar (if upper then S sh else S (S sh))]
  | None => if upper then XPrim PLen [XGlob T] else XConst (GI 0)
  end.

(** The rows of table [T] in an index range, as a list. *)
Definition rlist (T : nat) (lo hi : ge) : ge := XRange lo hi XNil (XCons (XPrim PGet [XGlob T; XVar 0]) (XVar 1)).

(** The events: the overlays' rows in the window, merged. *)
Definition oevents (o : ovl) (kd : option nat) : ge :=
  XPrim (PMergeRows (ov_ts o))
    [rlist (ov_p o) (obnd kd (ov_p o) false 0) (obnd kd (ov_p o) true 0);
     rlist (ov_m o) (obnd kd (ov_m o) false 0) (obnd kd (ov_m o) true 0)].

(** The body over [B]'s rows [lo, hi) from accumulator [acc]. *)
Definition seg (b : nat) (lo hi acc bd : ge) : ge := XRange lo hi acc (XLet (XPrim PGet [XGlob b; XVar 0]) bd).

(** Whether the row at local 1 is [B]'s row at index local 0. *)
Definition at_b (b : nat) (ts : list ty) : ge :=
  XIf (XPrim (PBin OLt) [XVar 0; XPrim PLen [XGlob b]])
      (XPrim (PBin OEq) [XPrim (PRowCmp ts) [XPrim PGet [XGlob b; XVar 0]; XVar 1]; XConst (GI 0)])
      (XConst (GB false)).

(** One event (local 0), the state (local 1: the accumulator and the
    lowest index of [B] done so far): [B]'s rows from the event's place to
    that index, then the event's row if it is an added row; the event's
    place is the new lowest index. The scan's environment is past the
    state ([E0 = vi :: vh :: vl :: rho]). *)
Definition oev (o : ovl) (body : ge) : ge :=
  let b := ov_b o in
  XLet (XPrim (PRBsearch (ov_ts o)) [XGlob b; XVar 0])
    (XIf (at_b b (ov_ts o))
         (XTup [seg b (XPrim (PBin OAdd) [XVar 0; XConst (GI 1)]) (XProj 2 1 (XVar 2)) (XProj 2 0 (XVar 2))
                    (GirFuse.ren (shf 3 6) body); XVar 0])
         (XTup [XLet (seg b (XVar 0) (XProj 2 1 (XVar 2)) (XProj 2 0 (XVar 2)) (GirFuse.ren (shf 3 6) body))
                     (GirFuse.ren (fun i => match i with 0 => 2 | 1 => 1 | 2 => 0 | S (S (S j)) => j + 7 end) body);
                XVar 0])).

(** The scan between the events, in the environment [vi :: vh :: vl :: rho]
    (the initial accumulator, the high key, the low key). *)
Definition ocore_ev (o : ovl) (kd : option nat) (body : ge) : ge :=
  XLet (XFoldR (oevents o kd) (XTup [XVar 0; obnd kd (ov_b o) true 0]) (oev o body))
       (seg (ov_b o) (obnd kd (ov_b o) false 1) (XProj 2 1 (XVar 0)) (XProj 2 0 (XVar 0)) (GirFuse.ren (shf 3 4) body)).

(** Whether both overlays' windows are empty. *)
Definition owin_empty (o : ovl) (kd : option nat) : ge :=
  XIf (XPrim (PBin OEq) [obnd kd (ov_p o) false 0; obnd kd (ov_p o) true 0])
      (XPrim (PBin OEq) [obnd kd (ov_m o) false 0; obnd kd (ov_m o) true 0])
      (XConst (GB false)).

(** The scan: when no overlay row is in the window (a keyed probe of a key
    no write touched since the last compaction), the base's window as the
    plain code scans it; else between the events. *)
Definition ocore (o : ovl) (kd : option nat) (body : ge) : ge :=
  XIf (owin_empty o kd)
      (seg (ov_b o) (obnd kd (ov_b o) false 0) (obnd kd (ov_b o) true 0) (XVar 0) (GirFuse.ren (shf 3 3) body))
      (ocore_ev o kd body).

(** The scan with its keys and initial accumulator evaluated. *)
Definition oscan (o : ovl) (kd : option nat) (kl kh i body : ge) : ge :=
  XLet kl (XLet (GirFuse.ren S kh) (XLet (GirFuse.ren (shf 0 2) i) (ocore o kd body))).

(** ** The rewrite *)

(** Expression size: for the induction, and the scans' size guard. *)
Fixpoint gsize (e : ge) : nat :=
  match e with
  | XVar _ | XGlob _ | XConst _ | XNil | XBail => 1
  | XLet a b | XCons a b | XGLet a b => S (gsize a + gsize b)
  | XWith es b => S (list_sum (map gsize es) + gsize b)
  | XIf a b c | XCase a b c | XFoldR a b c | XMatchL a b c => S (gsize a + gsize b + gsize c)
  | XTup es | XPrim _ es => S (list_sum (map gsize es))
  | XProj _ _ a | XInl a | XInr a => S (gsize a)
  | XRange a b c d | XWhile a b c d => S (gsize a + gsize b + gsize c + gsize d)
  end.

(** A scan's body longer than this is read over the merged table ([mat])
    instead: [oscan] repeats its body, so nested scans would grow the
    code exponentially. *)
Definition ocap : nat := 300.

Fixpoint dsub (D : list ovl) (e : ge) {struct e} : ge :=
  match e with
  | XGlob i => match ovl_of D i with Some o => mat o | None => e end
  | XVar _ | XConst _ | XNil | XBail => e
  | XLet a b => XLet (dsub D a) (dsub D b)
  | XWith es b => XWith (map (dsub D) es) (dsub D b)
  | XIf a b c => XIf (dsub D a) (dsub D b) (dsub D c)
  | XTup es => XTup (map (dsub D) es)
  | XProj n i a => XProj n i (dsub D a)
  | XInl a => XInl (dsub D a)
  | XInr a => XInr (dsub D a)
  | XCase a l r => XCase (dsub D a) (dsub D l) (dsub D r)
  | XCons a b => XCons (dsub D a) (dsub D b)
  | XFoldR l i b => XFoldR (dsub D l) (dsub D i) (dsub D b)
  | XRange lo hi i b =>
      match b with
      | XLet (XPrim PGet [XGlob t; XVar O]) body =>
          (* the body rewritten once: the extracted code would otherwise
             rewrite it again for each use, exponentially in the nesting *)
          let db := dsub D body in
          match ovl_of D t with
          | Some o =>
              let dflt := XRange (dsub D lo) (dsub D hi) (dsub D i) (XLet (XPrim PGet [mat o; XVar O]) db) in
              if GirFuse.uses 1 body || GirFuse.uses 1 db || Nat.ltb ocap (gsize db) then dflt else
              match lo, hi with
              | XConst (GI Z0), XPrim PLen [XGlob t'] =>
                  if Nat.eqb t t' then oscan o None (XConst GU) (XConst GU) (dsub D i) db else dflt
              | XLet kl (XPrim (PBsearch n false) [XGlob t1; XVar O]), XLet kh (XPrim (PBsearch _ true) [XGlob t2; XVar O]) =>
                  if Nat.eqb t t1 && Nat.eqb t t2 then oscan o (Some n) (dsub D kl) (dsub D kh) (dsub D i) db
                  else dflt
              | _, _ => dflt
              end
          | None => XRange (dsub D lo) (dsub D hi) (dsub D i) (XLet (XPrim PGet [XGlob t; XVar O]) db)
          end
      | _ => XRange (dsub D lo) (dsub D hi) (dsub D i) (dsub D b)
      end
  | XWhile n s c b => XWhile (dsub D n) (dsub D s) (dsub D c) (dsub D b)
  | XGLet a b => XGLet (dsub D a) (dsub D b)
  | XMatchL l n c => XMatchL (dsub D l) (dsub D n) (dsub D c)
  | XPrim p es => XPrim p (map (dsub D) es)
  end.

(** Whether the row at local 0 is in the table: in [B] and not in [M], or
    in [P]. *)
Definition omem (o : ovl) : ge :=
  XIf (mem_row (ov_p o) (ov_ts o)) (XConst (GB true))
      (XIf (mem_row (ov_b o) (ov_ts o)) (XIf (mem_row (ov_m o) (ov_ts o)) (XConst (GB false)) (XConst (GB true)))
           (XConst (GB false))).

(** The rows of list [l] that the table does not have ([GirGen.not_in]). *)
Definition onot_in (o : ovl) (l : ge) : ge :=
  XFoldR l XNil (XIf (omem o) (XVar 1) (XCons (XVar 0) (XVar 1))).

(** * Proofs *)

(** ** The table the overlays stand for *)

Definition oview (B P M : list gv) : list gv := gmerge row_cmp (gminus row_cmp B M) P.

Definition oinv (B P M : list gv) : Prop :=
  Forall good_row B /\ Forall good_row P /\ Forall good_row M /\
  StronglySorted nlt B /\ StronglySorted nlt P /\ StronglySorted nlt M /\
  (forall x, In x M -> In x B) /\ (forall x, In x P -> ~ In x B) /\
  in_range (Z.of_nat (length B + length P)) = true.

Lemma good_cmp_cases : forall a b, good_row a -> good_row b -> nlt a b \/ a = b \/ nlt b a.
Proof.
  intros a b Ga Gb. unfold nlt. destruct (row_cmp a b) eqn:E.
  - right; left. exact (row_cmp_heq a b Ga Gb E).
  - left; reflexivity.
  - right; right. rewrite (row_cmp_hanti a b Ga Gb), E. reflexivity.
Qed.

Lemma nlt_irrefl : forall a, good_row a -> ~ nlt a a.
Proof. intros a Ga H. unfold nlt in H. rewrite row_cmp_hrefl in H by exact Ga. discriminate. Qed.

Lemma nlt_trans : forall a b c, good_row a -> good_row b -> good_row c -> nlt a b -> nlt b c -> nlt a c.
Proof. intros a b c Ga Gb Gc H1 H2. unfold nlt in *. exact (row_cmp_htrans a b c Ga Gb Gc H1 H2). Qed.

Lemma nlt_asym : forall a b, good_row a -> good_row b -> nlt a b -> ~ nlt b a.
Proof. intros a b Ga Gb H1 H2. apply (nlt_irrefl a Ga). exact (nlt_trans a b a Ga Gb Ga H1 H2). Qed.

Lemma forall_in : forall {A} (P : A -> Prop) l x, Forall P l -> In x l -> P x.
Proof. intros A P l x F H. exact (proj1 (Forall_forall P l) F x H). Qed.

Lemma minus_good : forall B M, Forall good_row B -> Forall good_row (gminus row_cmp B M).
Proof. intros B M GB. apply Forall_forall. intros z Hz. exact (forall_in _ _ _ GB (gminus_incl row_cmp B M z Hz)). Qed.

Lemma oview_in : forall B P M, oinv B P M -> forall y, In y (oview B P M) <-> (In y B /\ ~ In y M) \/ In y P.
Proof.
  intros B P M [GB [GP [GM [SB [SP [SM _]]]]]] y. unfold oview.
  rewrite (gmerge_in row_cmp good_row row_cmp_heq _ P (minus_good B M GB) GP y).
  rewrite (gminus_in row_cmp good_row row_cmp_heq row_cmp_hrefl row_cmp_htrans B M GB GM SB SM y). reflexivity.
Qed.

Lemma oview_good : forall B P M, oinv B P M -> Forall good_row (oview B P M) /\ StronglySorted nlt (oview B P M).
Proof.
  intros B P M H. pose proof H as [GB [GP [GM [SB [SP [SM _]]]]]]. split.
  - apply Forall_forall. intros z Hz. apply (oview_in B P M H) in Hz as [[Hz _] | Hz];
      [exact (forall_in _ _ _ GB Hz) | exact (forall_in _ _ _ GP Hz)].
  - unfold oview. apply (gmerge_sorted row_cmp good_row row_cmp_heq row_cmp_hanti row_cmp_htrans);
      [exact (minus_good B M GB) | exact GP | apply (gminus_sorted row_cmp), SB | exact SP].
Qed.

(** Strictly sorted lists of rows with the same rows are equal. *)
Lemma rows_eq_of_args : forall a b vs, all_some (map row_args a) = Some vs -> all_some (map row_args b) = Some vs -> a = b.
Proof.
  induction a as [|x a IH]; intros [|y b] vs Ha Hb; cbn in Ha, Hb.
  - reflexivity.
  - injection Ha as <-. destruct (row_args y); [| discriminate]. destruct (all_some (map row_args b)); discriminate.
  - injection Hb as <-. destruct (row_args x); [| discriminate]. destruct (all_some (map row_args a)); discriminate.
  - destruct (row_args x) as [vx|] eqn:Ex; [| discriminate].
    destruct (all_some (map row_args a)) as [va|] eqn:Ea; [| discriminate].
    destruct (row_args y) as [vy|] eqn:Ey; [| discriminate].
    destruct (all_some (map row_args b)) as [vb|] eqn:Eb; [| discriminate].
    rewrite <- Hb in Ha. injection Ha as E1 E2. subst vy vb.
    rewrite (row_args_inj x y vx Ex Ey). f_equal. exact (IH b va eq_refl Eb).
Qed.

Lemma nlt_unique : forall a b, Forall good_row a -> Forall good_row b -> StronglySorted nlt a -> StronglySorted nlt b ->
  (forall x, In x a <-> In x b) -> a = b.
Proof.
  intros a b Ga Gb Sa Sb H.
  destruct (decoded_exists a Ga) as [va Ha]. destruct (decoded_exists b Gb) as [vb Hb].
  assert (E : va = vb).
  { apply rlt_unique; [exact (rows_decoded_sorted a va Ha Sa) | exact (rows_decoded_sorted b vb Hb Sb) |].
    intros vs. rewrite (decoded_in a va vs Ha), (decoded_in b vb vs Hb).
    split; intros [g [Hg Rg]]; exists g; (split; [apply H; exact Hg | exact Rg]). }
  subst vb. exact (rows_eq_of_args a b va Ha Hb).
Qed.

(** ** Windows of a table *)

(** The rows at indices [l, h) are those [bl] fails on and [bh] holds on. *)
Definition win (X : list gv) (bl bh : gv -> bool) (l h : nat) : Prop :=
  forall i x, nth_error X i = Some x -> (i < l <-> bl x = true) /\ (i < h <-> bh x = true).

Definition slc (L : list gv) (lo hi : nat) : list gv := firstn (hi - lo) (skipn lo L).

Definition inw (bl bh : gv -> bool) (x : gv) : bool := negb (bl x) && bh x.

Lemma slc_filter : forall X bl bh l h, win X bl bh l h -> slc X l h = filter (inw bl bh) X.
Proof.
  induction X as [|x X IH]; intros bl bh l h W; unfold slc.
  - rewrite skipn_nil, firstn_nil. reflexivity.
  - assert (W' : win X bl bh (pred l) (pred h)).
    { intros i y Hi. destruct (W (S i) y Hi) as [W1 W2]. split; [rewrite <- W1 | rewrite <- W2]; lia. }
    specialize (IH bl bh (pred l) (pred h) W'). unfold slc in IH.
    destruct (W 0 x eq_refl) as [W1 W2]. cbn [filter]. unfold inw at 1.
    destruct l as [|l]; destruct h as [|h]; cbn [pred] in IH.
    + assert (E1 : bh x = false) by (apply not_true_iff_false; intros E; apply W2 in E; lia).
      rewrite E1, andb_false_r. rewrite <- IH. reflexivity.
    + assert (E1 : bl x = false) by (apply not_true_iff_false; intros E; apply W1 in E; lia).
      assert (E2 : bh x = true) by (apply W2; lia).
      rewrite E1, E2. cbn. rewrite <- IH. rewrite PeanoNat.Nat.sub_0_r. reflexivity.
    + assert (E1 : bl x = true) by (apply W1; lia). rewrite E1. cbn. rewrite <- IH. reflexivity.
    + assert (E1 : bl x = true) by (apply W1; lia). rewrite E1. cbn. rewrite <- IH. reflexivity.
Qed.

Lemma in_slc : forall L lo hi y, In y (slc L lo hi) <-> exists i, lo <= i < hi /\ nth_error L i = Some y.
Proof.
  intros L lo hi y. unfold slc. split.
  - intros H. apply In_nth_error in H as [j Hj]. rewrite nth_error_firstn in Hj.
    destruct (Nat.ltb j (hi - lo)) eqn:E; [| discriminate]. apply PeanoNat.Nat.ltb_lt in E.
    rewrite nth_error_skipn in Hj. exists (lo + j). split; [lia | exact Hj].
  - intros [i [Hi Hy]]. apply (nth_error_In _ (i - lo)). rewrite nth_error_firstn.
    rewrite (proj2 (PeanoNat.Nat.ltb_lt (i - lo) (hi - lo))) by lia.
    rewrite nth_error_skipn. replace (lo + (i - lo)) with i by lia. exact Hy.
Qed.


Lemma ss_sub : forall {A} (R : A -> A -> Prop) l, StronglySorted R l ->
  forall n, StronglySorted R (firstn n l) /\ StronglySorted R (skipn n l).
Proof.
  intros A R l S. induction S as [| x l S IH F]; intros [|n].
  - split; constructor.
  - split; constructor.
  - split; [constructor | constructor; assumption].
  - cbn [firstn skipn]. destruct (IH n) as [H1 H2]. split; [| exact H2]. constructor; [exact H1 |].
    rewrite Forall_forall in *. intros y Hy. apply F. rewrite <- (firstn_skipn n l). apply in_or_app. left. exact Hy.
Qed.

Lemma slc_sorted : forall L lo hi, StronglySorted nlt L -> StronglySorted nlt (slc L lo hi).
Proof. intros L lo hi S. unfold slc. apply ss_sub, (proj2 (ss_sub nlt L S lo)). Qed.

(** ** The scan over the base between the overlays' rows *)

Fixpoint segs (B : list gv) (pos : gv -> nat) (isd : gv -> bool) (lo hi : nat) (E : list gv) : list gv :=
  match E with
  | [] => slc B lo hi
  | x :: E' => slc B lo (pos x) ++ (if isd x then [] else [x]) ++ segs B pos isd (if isd x then S (pos x) else pos x) hi E'
  end.

(** An event's place in [B]: the number of rows below it; and whether it
    is one of [B]'s rows. *)
Definition pos_ok (B : list gv) (pos : gv -> nat) (x : gv) : Prop :=
  pos x <= length B /\ forall i y, nth_error B i = Some y -> (i < pos x <-> nlt y x).

Section Segs.
  Variables (B : list gv) (pos : gv -> nat) (isd : gv -> bool).
  Hypotheses (GB : Forall good_row B) (SB : StronglySorted nlt B).


  Lemma snth : forall l, StronglySorted nlt l -> forall i j a b, i < j -> nth_error l i = Some a -> nth_error l j = Some b -> nlt a b.
  Proof.
    intros l S. induction S as [| x l S IH F]; intros i j a b Hij Hi Hj; [destruct i; discriminate |].
    destruct i as [|i]; destruct j as [|j]; try lia; cbn in Hi, Hj.
    - injection Hi as <-. exact (forall_in _ _ _ F (nth_error_In _ _ Hj)).
    - apply (IH i j); auto; lia.
  Qed.

  (** An event in [B] is [B]'s row at its place. *)
  Lemma pos_at : forall x, good_row x -> pos_ok B pos x -> In x B -> nth_error B (pos x) = Some x.
  Proof.
    intros x Gx [Lp Hp] Hx. destruct (In_nth_error _ _ Hx) as [j Hj].
    assert (Hnj : ~ j < pos x) by (intros H; apply (nlt_irrefl x Gx), (proj1 (Hp j x Hj)), H).
    destruct (PeanoNat.Nat.eq_dec j (pos x)) as [<- | Hne]; [exact Hj |].
    assert (Hlt : pos x < j) by lia.
    destruct (nth_error B (pos x)) as [y|] eqn:Ey; [| apply nth_error_None in Ey; apply nth_error_Some_length' in Hj; lia].
    pose proof (snth B SB (pos x) j y x Hlt Ey Hj) as N. apply (proj2 (Hp (pos x) y Ey)) in N. lia.
  Qed.

  Definition ev_ok (x : gv) : Prop := good_row x /\ pos_ok B pos x /\ (isd x = true <-> In x B).

  Lemma segs_facts : forall E lo hi, Forall ev_ok E -> StronglySorted nlt E ->
    (forall x, In x E -> lo <= pos x <= hi) ->
    StronglySorted nlt (segs B pos isd lo hi E) /\
    forall y, In y (segs B pos isd lo hi E) <->
      ((exists i, lo <= i < hi /\ nth_error B i = Some y) /\ ~ In y E) \/ (In y E /\ ~ In y B).
  Proof.
    induction E as [|x E IH]; intros lo hi FE SE Hb.
    - cbn [segs]. split; [apply slc_sorted, SB |]. intros y. rewrite in_slc. cbn. tauto.
    - inversion FE as [| ? ? [Gx [Px Dx]] FE']; subst. inversion SE as [| ? ? SE' FxE]; subst.
      assert (GE : forall z, In z E -> good_row z) by (intros z Hz; exact (proj1 (forall_in _ _ _ FE' Hz))).
      pose proof Px as [Lp Hp].
      set (nx := if isd x then S (pos x) else pos x).
      (* rows of B at or past the event's next index are above it *)
      assert (Above : forall i y, nx <= i -> nth_error B i = Some y -> nlt x y).
      { intros i y Hi Hy. unfold nx in Hi. destruct (isd x) eqn:Ed.
        - pose proof (pos_at x Gx Px (proj1 Dx eq_refl)) as Ex. exact (snth B SB (pos x) i x y ltac:(lia) Ex Hy).
        - assert (Gy : good_row y) by exact (forall_in _ _ _ GB (nth_error_In _ _ Hy)).
          destruct (good_cmp_cases x y Gx Gy) as [H | [<- | H]]; [exact H | |].
          + exfalso. assert (In x B) by exact (nth_error_In _ _ Hy). apply Dx in H. congruence.
          + exfalso. apply (proj2 (Hp i y Hy)) in H. lia. }
      assert (Below : forall i y, i < pos x -> nth_error B i = Some y -> nlt y x).
      { intros i y Hi Hy. exact (proj1 (Hp i y Hy) Hi). }
      assert (Hb' : forall z, In z E -> nx <= pos z <= hi).
      { intros z Hz. split; [| exact (proj2 (Hb z (or_intror Hz)))].
        pose proof (forall_in _ _ _ FxE Hz) as Lxz. destruct (proj1 (proj2 (forall_in _ _ _ FE' Hz))) as [Lpz Hpz].
        unfold nx. destruct (isd x) eqn:Ed.
        - pose proof (pos_at x Gx Px (proj1 Dx eq_refl)) as Ex. apply (proj2 (Hpz (pos x) x Ex)) in Lxz. lia.
        - destruct (pos x) as [|q] eqn:Eq; [lia |].
          assert (Hq : q < length B) by lia.
          destruct (nth_error B q) as [y|] eqn:Ey; [| apply nth_error_None in Ey; lia].
          assert (Gy : good_row y) by exact (forall_in _ _ _ GB (nth_error_In _ _ Ey)).
          pose proof (Below q y ltac:(lia) Ey) as Lyx.
          pose proof (nlt_trans y x z Gy Gx (GE z Hz) Lyx Lxz) as Lyz. apply (proj2 (Hpz q y Ey)) in Lyz. lia. }
      destruct (IH nx hi FE' SE' Hb') as [S' I'].
      assert (Hxp : lo <= pos x <= hi) by exact (Hb x (or_introl eq_refl)).
      cbn [segs]. fold nx. split.
      + apply ss_app; [apply slc_sorted, SB | apply ss_app |].
        * destruct (isd x); [constructor | repeat constructor].
        * exact S'.
        * intros a b Ha Hb0. destruct (isd x); [destruct Ha |]. destruct Ha as [<- | []].
          apply I' in Hb0 as [[[i [Hi Hy]] _] | [Hz _]]; [exact (Above i b ltac:(lia) Hy) | exact (forall_in _ _ _ FxE Hz)].
        * intros a b Ha Hb0. apply in_slc in Ha as [i [Hi Ha]].
          assert (Ga : good_row a) by exact (forall_in _ _ _ GB (nth_error_In _ _ Ha)).
          assert (Lax : nlt a x) by exact (Below i a ltac:(lia) Ha).
          apply in_app_iff in Hb0 as [Hb0 | Hb0].
          -- destruct (isd x); [destruct Hb0 |]. destruct Hb0 as [<- | []]. exact Lax.
          -- apply I' in Hb0 as [[[j [Hj Hy]] _] | [Hz _]].
             ++ exact (nlt_trans a x b Ga Gx (forall_in _ _ _ GB (nth_error_In _ _ Hy)) Lax (Above j b ltac:(lia) Hy)).
             ++ exact (nlt_trans a x b Ga Gx (GE b Hz) Lax (forall_in _ _ _ FxE Hz)).
      + intros y. rewrite !in_app_iff, in_slc, I'. cbn [In]. split.
        * intros [[i [Hi Hy]] | [Hm | [[[i [Hi Hy]] Hn] | [Hz Hn]]]].
          -- left. split; [exists i; split; [lia | exact Hy] |].
             assert (Lyx : nlt y x) by exact (Below i y ltac:(lia) Hy).
             assert (Gy : good_row y) by exact (forall_in _ _ _ GB (nth_error_In _ _ Hy)).
             intros [Exy | Hz]; [subst y; exact (nlt_irrefl x Gx Lyx) | exact (nlt_asym y x Gy Gx Lyx (forall_in _ _ _ FxE Hz))].
          -- destruct (isd x) eqn:Ed; [destruct Hm |]. destruct Hm as [<- | []].
             right. split; [left; reflexivity |]. intros Hy. apply Dx in Hy. congruence.
          -- left. split; [exists i; split; [unfold nx in Hi; destruct (isd x); lia | exact Hy] |].
             intros [Exy | Hz]; [subst y | exact (Hn Hz)].
             exact (nlt_irrefl x Gx (Above i x ltac:(lia) Hy)).
          -- right. split; [right; exact Hz | exact Hn].
        * intros [[[i [Hi Hy]] Hn] | [[Exy | Hz] Hn]].
          -- destruct (Compare_dec.lt_dec i (pos x)) as [L | L]; [left; exists i; split; [lia | exact Hy] |].
             right; right; left. split; [| intros Hz; apply Hn; right; exact Hz].
             exists i. split; [| exact Hy]. split; [| lia]. unfold nx. destruct (isd x) eqn:Ed; [| lia].
             destruct (PeanoNat.Nat.eq_dec i (pos x)) as [-> | Ne]; [| lia].
             exfalso. apply Hn. left. rewrite (pos_at x Gx Px (proj1 Dx eq_refl)) in Hy. injection Hy as ->. reflexivity.
          -- subst y. right; left. destruct (isd x) eqn:Ed; [exfalso; exact (Hn (proj1 Dx eq_refl)) |]. left; reflexivity.
          -- right; right; right. split; [exact Hz | exact Hn].
  Qed.
End Segs.

(** The scan's rows: the window of the table the overlays stand for. *)
Lemma segs_window : forall B P M bl bh lB hB lP hP lM hM lF hF pos isd,
  oinv B P M ->
  (forall a b, good_row a -> good_row b -> nlt a b -> bl b = true -> bl a = true) ->
  (forall a b, good_row a -> good_row b -> nlt a b -> bh b = true -> bh a = true) ->
  lB <= length B -> hB <= length B ->
  win B bl bh lB hB -> win P bl bh lP hP -> win M bl bh lM hM -> win (oview B P M) bl bh lF hF ->
  (forall x, In x P \/ In x M -> pos_ok B pos x /\ (isd x = true <-> In x B)) ->
  segs B pos isd lB hB (gmerge row_cmp (slc P lP hP) (slc M lM hM)) = slc (oview B P M) lF hF.
Proof.
  intros B P M bl bh lB hB lP hP lM hM lF hF pos isd H Ml Mh LlB LhB WB WP WM WF Hev.
  pose proof H as [GB [GP [GM [SB [SP [SM [MB [PB _]]]]]]]].
  rewrite (slc_filter P bl bh lP hP WP), (slc_filter M bl bh lM hM WM), (slc_filter (oview B P M) bl bh lF hF WF).
  set (q := inw bl bh) in *.
  assert (GPq : Forall good_row (filter q P)) by (apply Forall_forall; intros z Hz; apply filter_In in Hz as [Hz _]; exact (forall_in _ _ _ GP Hz)).
  assert (GMq : Forall good_row (filter q M)) by (apply Forall_forall; intros z Hz; apply filter_In in Hz as [Hz _]; exact (forall_in _ _ _ GM Hz)).
  set (E := gmerge row_cmp (filter q P) (filter q M)).
  assert (IE : forall z, In z E <-> (In z P \/ In z M) /\ q z = true).
  { intros z. unfold E. rewrite (gmerge_in row_cmp good_row row_cmp_heq _ _ GPq GMq z), !filter_In. tauto. }
  assert (GE : Forall good_row E).
  { apply Forall_forall. intros z Hz. apply IE in Hz as [[Hz | Hz] _]; [exact (forall_in _ _ _ GP Hz) | exact (forall_in _ _ _ GM Hz)]. }
  assert (SE : StronglySorted nlt E).
  { unfold E. apply (gmerge_sorted row_cmp good_row row_cmp_heq row_cmp_hanti row_cmp_htrans); auto; apply ss_filter; assumption. }
  assert (FE : Forall (ev_ok B pos isd) E).
  { apply Forall_forall. intros z Hz. split; [exact (forall_in _ _ _ GE Hz) |]. apply Hev. apply IE in Hz. tauto. }
  (* the events' places lie in the window *)
  assert (Hb : forall x, In x E -> lB <= pos x <= hB).
  { intros x Hx. pose proof (forall_in _ _ _ GE Hx) as Gx. pose proof (forall_in _ _ _ FE Hx) as [_ [[Lp Hp] _]].
    apply IE in Hx as [_ Qx]. unfold q, inw in Qx. apply andb_true_iff in Qx as [Qx1 Qx2]. apply negb_true_iff in Qx1.
    split.
    - destruct lB as [|l]; [lia |].
      destruct (nth_error B l) as [y|] eqn:Ey; [| apply nth_error_None in Ey; lia].
      assert (Gy : good_row y) by exact (forall_in _ _ _ GB (nth_error_In _ _ Ey)).
      assert (By : bl y = true) by (apply (proj1 (WB l y Ey)); lia).
      assert (Lyx : nlt y x).
      { destruct (good_cmp_cases y x Gy Gx) as [L | [<- | L]]; [exact L | congruence |].
        rewrite (Ml x y Gx Gy L By) in Qx1. discriminate. }
      apply (proj2 (Hp l y Ey)) in Lyx. lia.
    - destruct (Compare_dec.le_lt_dec (pos x) hB) as [L | L]; [exact L | exfalso].
      destruct (nth_error B hB) as [y|] eqn:Ey; [| apply nth_error_None in Ey; lia].
      assert (Gy : good_row y) by exact (forall_in _ _ _ GB (nth_error_In _ _ Ey)).
      assert (Lyx : nlt y x) by exact (proj1 (Hp hB y Ey) L).
      pose proof (Mh y x Gy Gx Lyx Qx2) as Hy. apply (proj2 (WB hB y Ey)) in Hy. lia. }
  destruct (segs_facts B pos isd GB SB E lB hB FE SE Hb) as [SS IS].
  destruct (oview_good B P M H) as [GF SF].
  apply nlt_unique.
  - apply Forall_forall. intros y Hy. apply IS in Hy as [[[i [_ Hy]] _] | [Hy _]];
      [exact (forall_in _ _ _ GB (nth_error_In _ _ Hy)) | exact (forall_in _ _ _ GE Hy)].
  - apply Forall_forall. intros y Hy. apply filter_In in Hy as [Hy _]. exact (forall_in _ _ _ GF Hy).
  - exact SS.
  - apply ss_filter, SF.
  - intros y.
    assert (WBi : (exists i, lB <= i < hB /\ nth_error B i = Some y) <-> In y B /\ q y = true).
    { split.
      - intros [i [Hi Hy]]. split; [exact (nth_error_In _ _ Hy) |]. unfold q, inw.
        destruct (WB i y Hy) as [W1 W2]. assert (E1 : bl y = false) by (apply not_true_iff_false; intros Ebl; apply W1 in Ebl; lia). rewrite E1.
        assert (Hh : bh y = true) by (apply W2; lia). rewrite Hh. reflexivity.
      - intros [Hy Qy]. destruct (In_nth_error _ _ Hy) as [i Hi]. exists i. split; [| exact Hi].
        unfold q, inw in Qy. apply andb_true_iff in Qy as [Q1 Q2]. apply negb_true_iff in Q1.
        destruct (WB i y Hi) as [W1 W2]. split.
        + destruct (Compare_dec.le_lt_dec lB i) as [L | L]; [exact L |]. apply W1 in L. congruence.
        + apply W2. exact Q2. }
    rewrite IS, filter_In, (oview_in B P M H), IE, WBi.
    split.
    + intros [[[HyB Qy] Hn] | [[HPM Qy] HnB]].
      * split; [| exact Qy]. left. split; [exact HyB |]. intros HyM. apply Hn. split; [right; exact HyM | exact Qy].
      * split; [| exact Qy]. destruct HPM as [HP | HM]; [right; exact HP | exfalso; exact (HnB (MB y HM))].
    + intros [[[HyB HnM] | HP] Qy].
      * left. split; [split; assumption |]. intros [[HP | HM] _]; [exact (PB y HP HyB) | exact (HnM HM)].
      * right. split; [split; [left; exact HP | exact Qy] |]. exact (PB y HP).
Qed.

(** ** Folds over rows *)

Fixpoint foldo (f : gv -> gv -> option gv) (a : gv) (l : list gv) : option gv :=
  match l with [] => Some a | x :: r => match foldo f a r with Some a' => f x a' | None => None end end.

Lemma foldo_app : forall f a l1 l2,
  foldo f a (l1 ++ l2) = match foldo f a l2 with Some a' => foldo f a' l1 | None => None end.
Proof.
  intros f a l1 l2. induction l1 as [|x l1 IH]; cbn [app foldo]; [destruct (foldo f a l2); reflexivity |].
  rewrite IH. destruct (foldo f a l2); reflexivity.
Qed.

Lemma foldo_mono : forall (f g : gv -> gv -> option gv) a l v, (forall x acc w, f x acc = Some w -> g x acc = Some w) ->
  foldo f a l = Some v -> foldo g a l = Some v.
Proof.
  intros f g a l. induction l as [|x l IH]; intros v Hfg H; cbn in *; [exact H |].
  destruct (foldo f a l) as [a'|] eqn:E; [| discriminate]. rewrite (IH a' Hfg eq_refl). apply Hfg, H.
Qed.

Lemma foldo_ext : forall (f g : gv -> gv -> option gv) a l, (forall x acc, f x acc = g x acc) -> foldo f a l = foldo g a l.
Proof. intros f g a l H. induction l as [|x l IH]; cbn; [reflexivity |]. rewrite IH. destruct (foldo g a l); [apply H | reflexivity]. Qed.

(** A loop body over a row and the accumulator ([GirGen.cg_plan]'s scan
    bodies: row local 0, its index local 1 (not read), accumulator local 2). *)
Definition bfun (G rho : list gv) (bd : ge) (row acc : gv) : option gv := geval G (row :: GI 0 :: acc :: rho) bd.

Lemma pget_ok : forall G T L i acc rest, nth_error G T = Some (GA L) ->
  geval G (GI i :: acc :: rest) (XPrim PGet [XGlob T; XVar 0]) = if Z.leb 0 i then nth_error L (Z.to_nat i) else None.
Proof. intros G T L i acc rest HT. rewrite geval_prim. cbn [gevals geval nth_error]. rewrite HT. reflexivity. Qed.

Lemma skipn_nth_cons : forall (L : list gv) n x, nth_error L n = Some x -> skipn n L = x :: skipn (S n) L.
Proof.
  intros L n. revert L. induction n as [|n IHn]; intros [|y L] x E; cbn in *; try discriminate.
  - injection E as ->. reflexivity.
  - apply IHn, E.
Qed.

Lemma seg_go : forall G rho T L bd a l k,
  nth_error G T = Some (GA L) -> GirFuse.uses 1 bd = false -> (0 <= l)%Z -> Z.to_nat l + k <= length L ->
  range_go G rho (XLet (XPrim PGet [XGlob T; XVar 0]) bd) (l + Z.of_nat k) a k =
  foldo (bfun G rho bd) a (firstn k (skipn (Z.to_nat l) L)).
Proof.
  intros G rho T L bd a l k HT Hu. revert l. induction k as [|k IH]; intros l Hl Hk; [reflexivity |].
  cbn [range_go]. replace (l + Z.of_nat (S k))%Z with ((l + 1) + Z.of_nat k)%Z by lia.
  rewrite (IH (l + 1)%Z ltac:(lia) ltac:(lia)).
  replace (l + 1 + Z.of_nat k - Z.of_nat (S k))%Z with l by lia.
  destruct (nth_error L (Z.to_nat l)) as [x|] eqn:Ex; [| apply nth_error_None in Ex; lia].
  rewrite (skipn_nth_cons L _ x Ex). replace (S (Z.to_nat l)) with (Z.to_nat (l + 1)) by lia. cbn [firstn foldo].
  destruct (foldo (bfun G rho bd) a (firstn k (skipn (Z.to_nat (l + 1)) L))) as [acc|]; [| reflexivity].
  rewrite geval_let, (pget_ok G T L l acc rho HT), (proj2 (Z.leb_le 0 l) Hl), Ex. unfold bfun.
  apply GirFuse.uses_any, Hu.
Qed.

Definition slcz (L : list gv) (l h : Z) : list gv := slc L (Z.to_nat l) (Z.to_nat h).

Lemma seg_eq : forall G rho T L lo hi acc bd l h a,
  nth_error G T = Some (GA L) -> GirFuse.uses 1 bd = false ->
  geval G rho lo = Some (GI l) -> geval G rho hi = Some (GI h) -> geval G rho acc = Some a ->
  (0 <= l)%Z -> (h <= Z.of_nat (length L))%Z ->
  geval G rho (seg T lo hi acc bd) = foldo (bfun G rho bd) a (slcz L l h).
Proof.
  intros G rho T L lo hi acc bd l h a HT Hu Hlo Hhi Hacc Hl Hh. unfold seg, slcz, slc. rewrite geval_range, Hlo, Hhi, Hacc.
  destruct (Z_lt_le_dec h l) as [Hlt | Hle].
  - replace (Z.to_nat (h - l)) with 0 by lia. replace (Z.to_nat h - Z.to_nat l) with 0 by lia. reflexivity.
  - set (k := Z.to_nat (h - l)). replace h with (l + Z.of_nat k)%Z at 1 by lia.
    rewrite (seg_go G rho T L bd a l k HT Hu Hl ltac:(lia)). f_equal. f_equal. lia.
Qed.

Lemma rlist_go : forall G rho T L l k, nth_error G T = Some (GA L) -> (0 <= l)%Z -> Z.to_nat l + k <= length L ->
  range_go G rho (XCons (XPrim PGet [XGlob T; XVar 0]) (XVar 1)) (l + Z.of_nat k) (GL []) k =
  Some (GL (firstn k (skipn (Z.to_nat l) L))).
Proof.
  intros G rho T L l k HT. revert l. induction k as [|k IH]; intros l Hl Hk; [reflexivity |].
  cbn [range_go]. replace (l + Z.of_nat (S k))%Z with ((l + 1) + Z.of_nat k)%Z by lia.
  rewrite (IH (l + 1)%Z ltac:(lia) ltac:(lia)).
  replace (l + 1 + Z.of_nat k - Z.of_nat (S k))%Z with l by lia.
  destruct (nth_error L (Z.to_nat l)) as [x|] eqn:Ex; [| apply nth_error_None in Ex; lia].
  rewrite (skipn_nth_cons L _ x Ex). replace (S (Z.to_nat l)) with (Z.to_nat (l + 1)) by lia. cbn [firstn].
  rewrite geval_cons, (pget_ok G T L l (GL (firstn k (skipn (Z.to_nat (l + 1)) L))) rho HT).
  rewrite (proj2 (Z.leb_le 0 l) Hl), Ex. cbn [geval nth_error]. reflexivity.
Qed.

Lemma rlist_eq : forall G rho T L lo hi l h,
  nth_error G T = Some (GA L) -> geval G rho lo = Some (GI l) -> geval G rho hi = Some (GI h) ->
  (0 <= l)%Z -> (h <= Z.of_nat (length L))%Z ->
  geval G rho (rlist T lo hi) = Some (GL (slcz L l h)).
Proof.
  intros G rho T L lo hi l h HT Hlo Hhi Hl Hh. unfold rlist, slcz, slc. rewrite geval_range, Hlo, Hhi. cbn [geval].
  destruct (Z_lt_le_dec h l) as [Hlt | Hle].
  - replace (Z.to_nat (h - l)) with 0 by lia. replace (Z.to_nat h - Z.to_nat l) with 0 by lia. reflexivity.
  - set (k := Z.to_nat (h - l)). replace h with (l + Z.of_nat k)%Z at 1 by lia.
    rewrite (rlist_go G rho T L l k HT Hl ltac:(lia)). do 3 f_equal. lia.
Qed.

(** ** The globals of the two programs *)

Definition orel (D : list ovl) (Gd Gm : list gv) : Prop :=
  length Gd = length Gm /\
  (forall i, ovl_of D i = None -> nth_error Gd i = nth_error Gm i) /\
  (forall i o, ovl_of D i = Some o -> exists B P M, nth_error Gd i = Some (GA B) /\ nth_error Gd (ov_p o) = Some (GA P) /\
     nth_error Gd (ov_m o) = Some (GA M) /\ nth_error Gm i = Some (GA (oview B P M)) /\ oinv B P M).

Lemma ovl_of_b : forall D i o, ovl_of D i = Some o -> ov_b o = i.
Proof. intros D i o H. unfold ovl_of in H. apply find_some in H as [_ E]. apply PeanoNat.Nat.eqb_eq, E. Qed.

Lemma orel_app : forall D Gd Gm v, orel D Gd Gm -> orel D (Gd ++ [v]) (Gm ++ [v]).
Proof.
  intros D Gd Gm v [L [N S]]. split; [rewrite !length_app, L; reflexivity |]. split.
  - intros i Hi. destruct (Compare_dec.lt_dec i (length Gd)) as [Lt | Ge].
    + rewrite !nth_error_app1 by lia. apply N, Hi.
    + rewrite !nth_error_app2 by lia. rewrite L. reflexivity.
  - intros i o Hi. destruct (S i o Hi) as [B [P [M [H1 [H2 [H3 [H4 H5]]]]]]].
    exists B, P, M. exact (conj (nth_error_app_l _ _ _ _ H1) (conj (nth_error_app_l _ _ _ _ H2) (conj (nth_error_app_l _ _ _ _ H3) (conj (nth_error_app_l _ _ _ _ H4) H5)))).
Qed.

(** ** Searches *)

Lemma div2_bounds' : forall n, 2 * Nat.div2 n <= n <= 2 * Nat.div2 n + 1.
Proof. intros n. pose proof (Nat.div2_odd n) as E. destruct (Nat.odd n); cbn [Nat.b2n] in E; lia. Qed.

Lemma gbs_some' : forall below t f lo hi, lo <= hi <= length t -> (Z.of_nat (hi - lo) < 2 ^ Z.of_nat f)%Z ->
  exists r, gbs (S f) below t lo hi = Some r.
Proof.
  intros below t. induction f as [|f IH]; intros lo hi Hlh Hf.
  - cbn [Z.of_nat Z.pow] in Hf. change (2 ^ 0)%Z with 1%Z in Hf.
    cbn [gbs]. destruct (Nat.ltb_spec lo hi); [lia |]. exists lo. reflexivity.
  - rewrite Nat2Z.inj_succ, Z.pow_succ_r in Hf by lia.
    cbn [gbs]. fold (gbs (S f) below t).
    destruct (Nat.ltb_spec lo hi) as [L|L]; [| exists lo; reflexivity].
    pose proof (div2_bounds' (lo + hi)) as D.
    destruct (nth_error t (Nat.div2 (lo + hi))) as [x|] eqn:Ex; [| apply nth_error_None in Ex; lia].
    destruct (below x); [apply IH; lia | apply IH; lia].
Qed.

Lemma gbs_fuel_ok : forall below t, in_range (Z.of_nat (length t)) = true -> exists r, gbs bs_fuel below t 0 (length t) = Some r.
Proof.
  intros below t H. unfold in_range, int_min, int_max in H. apply andb_true_iff in H as [_ H]. apply Z.leb_le in H.
  rewrite bs_fuel_eq. apply (gbs_some' below t 63 0 (length t)); [lia |].
  assert (P : (2 ^ 62 <= 2 ^ Z.of_nat 63)%Z) by (apply Z.pow_le_mono_r; lia). rewrite PeanoNat.Nat.sub_0_r. lia.
Qed.

Lemma first_below_mono : forall u k a b, good_row a -> good_row b -> nlt a b -> first_below u k b = true -> first_below u k a = true.
Proof.
  intros u k a b [la [va [-> Ha]]] [lb [vb [-> Hb]]] Hab Hfb.
  unfold nlt in Hab. rewrite (row_cmp_dec _ _ _ _ Ha Hb) in Hab.
  destruct la as [|a0 la]; [reflexivity |].
  destruct lb as [|b0 lb].
  - apply decs_nil in Hb. subst vb. apply decs_cons in Ha as [w [ws [-> _]]]. discriminate.
  - apply decs_cons in Ha as [w [ws [-> [Dw _]]]]. apply decs_cons in Hb as [y [ys [-> [Dy _]]]].
    cbn [first_below] in *. rewrite Dw. rewrite Dy in Hfb.
    destruct (dec k) as [kv|]; [| discriminate].
    cbn [vals_cmp] in Hab. assert (Le : value_cmp w y <> Gt) by (destruct (value_cmp w y); congruence).
    destruct (value_cmp y kv) eqn:Eyk.
    + apply value_cmp_eq in Eyk. subst kv. destruct (value_cmp w y) eqn:E; [exact Hfb | reflexivity | congruence].
    + rewrite (value_cmp_le_lt w y kv Le Eyk). reflexivity.
    + discriminate.
Qed.

Definition blk (kd : option nat) (vl : gv) : gv -> bool := match kd with Some _ => first_below false vl | None => fun _ => false end.
Definition bhk (kd : option nat) (vh : gv) : gv -> bool := match kd with Some _ => first_below true vh | None => fun _ => true end.

Lemma blk_mono : forall kd vl a b, good_row a -> good_row b -> nlt a b -> blk kd vl b = true -> blk kd vl a = true.
Proof. intros [n|] vl a b Ga Gb L H; cbn in *; [exact (first_below_mono false vl a b Ga Gb L H) | discriminate]. Qed.

Lemma bhk_mono : forall kd vh a b, good_row a -> good_row b -> nlt a b -> bhk kd vh b = true -> bhk kd vh a = true.
Proof. intros [n|] vh a b Ga Gb L H; cbn in *; [exact (first_below_mono true vh a b Ga Gb L H) | reflexivity]. Qed.

Lemma snth' : forall l, StronglySorted nlt l -> forall i j a b, i < j -> nth_error l i = Some a -> nth_error l j = Some b -> nlt a b.
Proof.
  intros l S. induction S as [| x l S IH F]; intros i j a b Hij Hi Hj; [destruct i; discriminate |].
  destruct i as [|i]; destruct j as [|j]; try lia; cbn in Hi, Hj.
  - injection Hi as <-. exact (forall_in _ _ _ F (nth_error_In _ _ Hj)).
  - apply (IH i j); auto; lia.
Qed.

(** A bound of a window, evaluated: its index, and which rows lie below it. *)
Lemma obnd_ok : forall G env kd T upper sh X z vh vl,
  nth_error G T = Some (GA X) -> Forall good_row X -> StronglySorted nlt X ->
  nth_error env (S sh) = Some vh -> nth_error env (S (S sh)) = Some vl ->
  geval G env (obnd kd T upper sh) = Some (GI z) ->
  (0 <= z)%Z /\ Z.to_nat z <= length X /\
  forall i x, nth_error X i = Some x -> (i < Z.to_nat z <-> (if upper then bhk kd vh else blk kd vl) x = true).
Proof.
  intros G env kd T upper sh X z vh vl HT GX SX Eh El Hg. destruct kd as [n|].
  - cbn [obnd] in Hg. rewrite geval_prim in Hg. cbn [gevals geval] in Hg. rewrite HT in Hg.
    set (key := if upper then vh else vl).
    assert (Ek : nth_error env (if upper then S sh else S (S sh)) = Some key) by (unfold key; destruct upper; assumption).
    rewrite Ek, prim_bsearch_GA in Hg. destruct (bs_prim _ _ Hg) as [r [Gr ->]].
    destruct (gbs_spec bs_fuel (first_below upper key) X 0 (length X) r) as [Lr Hr]; try lia; auto.
    + intros i j xi xj Hij Hi Hj B. exact (first_below_mono upper key xi xj (forall_in _ _ _ GX (nth_error_In _ _ Hi))
                                             (forall_in _ _ _ GX (nth_error_In _ _ Hj)) (snth' X SX i j xi xj Hij Hi Hj) B).
    + intros i x Hi Hge. apply nth_error_Some_length' in Hi. lia.
    + split; [lia |]. split; [lia |]. intros i x Hi. rewrite Nat2Z.id, (Hr i x Hi). unfold key. destruct upper; reflexivity.
  - destruct upper; cbn [obnd] in Hg.
    + rewrite geval_prim in Hg. cbn [gevals geval] in Hg. rewrite HT in Hg. cbn [prim_sem] in Hg.
      destruct (in_range (Z.of_nat (length X))); [| discriminate]. injection Hg as <-.
      split; [lia |]. split; [lia |]. intros i x Hi. cbn. apply nth_error_Some_length' in Hi. split; [reflexivity | lia].
    + cbn in Hg. injection Hg as <-. split; [lia |]. split; [lia |]. intros i x Hi. cbn. split; [lia | discriminate].
Qed.

(** ** An event's place in the base *)

Definition posf (B : list gv) (x : gv) : nat := match gbs bs_fuel (row_below x) B 0 (length B) with Some n => n | None => 0 end.

Definition isdf (B : list gv) (x : gv) : bool :=
  match nth_error B (posf B x) with Some y => match row_cmp y x with Eq => true | _ => false end | None => false end.

Lemma posf_ok : forall B x r, Forall good_row B -> StronglySorted nlt B -> good_row x ->
  gbs bs_fuel (row_below x) B 0 (length B) = Some r -> posf B x = r /\ pos_ok B (posf B) x.
Proof.
  intros B x r GB SB Gx Hr. unfold pos_ok. unfold posf at 1 2 3. rewrite Hr. split; [reflexivity |].
  destruct (gbs_spec bs_fuel (row_below x) B 0 (length B) r) as [Lr Hi]; try lia; auto.
  - intros i j xi xj Hij Ei Ej Bj. unfold row_below in *. destruct (row_cmp xj x) eqn:E; try discriminate.
    rewrite (row_cmp_htrans xi xj x (forall_in _ _ _ GB (nth_error_In _ _ Ei)) (forall_in _ _ _ GB (nth_error_In _ _ Ej)) Gx
               (snth' B SB i j xi xj Hij Ei Ej) E). reflexivity.
  - intros i y Hi Hge. apply nth_error_Some_length' in Hi. lia.
  - split; [exact Lr |]. intros i y Hy. rewrite (Hi i y Hy). unfold row_below, nlt. destruct (row_cmp y x); split; congruence.
Qed.

Lemma in_range_le : forall n m, in_range (Z.of_nat n) = true -> m <= n -> in_range (Z.of_nat m) = true.
Proof.
  intros n m H L. unfold in_range, int_min, int_max in *. apply andb_true_iff in H as [_ H]. apply Z.leb_le in H.
  apply andb_true_iff. split; apply Z.leb_le; lia.
Qed.

Lemma posf_all : forall B x, Forall good_row B -> StronglySorted nlt B -> in_range (Z.of_nat (length B)) = true -> good_row x ->
  pos_ok B (posf B) x.
Proof.
  intros B x GB SB R Gx. destruct (gbs_fuel_ok (row_below x) B R) as [r Hr]. exact (proj2 (posf_ok B x r GB SB Gx Hr)).
Qed.

Lemma isdf_in : forall B x, Forall good_row B -> StronglySorted nlt B -> good_row x -> pos_ok B (posf B) x ->
  (isdf B x = true <-> In x B).
Proof.
  intros B x GB SB Gx Hp. unfold isdf. split.
  - destruct (nth_error B (posf B x)) as [y|] eqn:Ey; [| discriminate].
    destruct (row_cmp y x) eqn:E; try discriminate. intros _.
    rewrite <- (row_cmp_heq y x (forall_in _ _ _ GB (nth_error_In _ _ Ey)) Gx E). exact (nth_error_In _ _ Ey).
  - intros Hx. rewrite (pos_at B (posf B) SB x Gx Hp Hx). rewrite row_cmp_hrefl by exact Gx. reflexivity.
Qed.

Lemma at_b_ok : forall G rest b ts B x n w, nth_error G b = Some (GA B) -> good_row x -> Forall good_row B ->
  geval G (GI (Z.of_nat n) :: x :: rest) (at_b b ts) = Some w ->
  w = GB (match nth_error B n with Some y => match row_cmp y x with Eq => true | _ => false end | None => false end).
Proof.
  intros G rest b ts B x n w HB [lx [vx [-> Hx]]] GB Hg. unfold at_b in Hg. rewrite geval_if in Hg.
  cbn [geval nth_error] in Hg. rewrite HB in Hg. cbn [prim_sem] in Hg.
  destruct (in_range (Z.of_nat (length B))); [| discriminate]. cbn in Hg.
  destruct (Z.ltb (Z.of_nat n) (Z.of_nat (length B))) eqn:Llt; cbn in Hg.
  - apply Z.ltb_lt in Llt. rewrite (proj2 (Z.leb_le 0 (Z.of_nat n))) in Hg by lia. rewrite Nat2Z.id in Hg.
    destruct (nth_error B n) as [y|] eqn:Ey; [| discriminate].
    destruct (forall_in _ _ _ GB (nth_error_In _ _ Ey)) as [ly [vy [-> Hy]]].
    cbn in Hg. rewrite Hy, Hx in Hg. cbn in Hg.
    rewrite (row_cmp_dec _ _ _ _ Hy Hx). destruct (vals_cmp vy vx); cbn in Hg; injection Hg as <-; reflexivity.
  - injection Hg as <-. apply Z.ltb_ge in Llt. replace (nth_error B n) with (@None gv) by (symmetry; apply nth_error_None; lia).
    reflexivity.
Qed.

Lemma slcz_nat : forall L a b, slcz L (Z.of_nat a) (Z.of_nat b) = slc L a b.
Proof. intros L a b. unfold slcz. rewrite !Nat2Z.id. reflexivity. Qed.

Lemma slc_nil : forall L n, slc L n n = [].
Proof. intros L n. unfold slc. rewrite PeanoNat.Nat.sub_diag. reflexivity. Qed.

Definition hdpos (pos : gv -> nat) (hi : nat) (E : list gv) : nat := match E with [] => hi | x :: _ => pos x end.

Lemma segs_shift : forall B pos isd lo hi E,
  segs B pos isd lo hi E = slc B lo (hdpos pos hi E) ++ segs B pos isd (hdpos pos hi E) hi E.
Proof.
  intros B pos isd lo hi [|x E]; cbn [segs hdpos]; rewrite slc_nil; [rewrite app_nil_r; reflexivity | reflexivity].
Qed.

Lemma range_inv : forall G rho lo hi i b w, geval G rho (XRange lo hi i b) = Some w ->
  exists l h vi, geval G rho lo = Some (GI l) /\ geval G rho hi = Some (GI h) /\ geval G rho i = Some vi.
Proof.
  intros G rho lo hi i b w H. rewrite geval_range in H.
  destruct (geval G rho lo) as [[| | l | | | | | | | |]|]; try discriminate.
  destruct (geval G rho hi) as [[| | h | | | | | | | |]|]; try discriminate.
  destruct (geval G rho i) as [vi|]; [| discriminate]. exists l, h, vi. auto.
Qed.

(** The body renamed into a segment's environment computes what it computes over the row. *)
Lemma bfun_seg : forall G rho body s extra, length extra = s ->
  forall row acc, bfun G (extra ++ rho) (GirFuse.ren (shf 3 s) body) row acc = bfun G rho body row acc.
Proof.
  intros G rho body s extra Ls row acc. unfold bfun. apply GirFuse.geval_ren. intros i _. unfold shf.
  destruct (Nat.ltb_spec i 3) as [L | L].
  - destruct i as [|[|[|i]]]; [reflexivity | reflexivity | reflexivity | lia].
  - destruct i as [|[|[|i]]]; try lia. replace (S (S (S i)) + s) with (S (S (S (s + i)))) by lia.
    cbn [nth_error]. rewrite nth_error_app2 by lia. f_equal. lia.
Qed.

Lemma uses_shf : forall body s, GirFuse.uses 1 body = false -> GirFuse.uses 1 (GirFuse.ren (shf 3 s) body) = false.
Proof.
  intros body s Hu. apply GirFuseResp.ren_uses. intros j Hj. unfold shf in Hj.
  destruct (Nat.ltb_spec j 3); [subst j; exact Hu | lia].
Qed.

Lemma oev_fold : forall Gd rho o body B vi vh vl hB E st,
  nth_error Gd (ov_b o) = Some (GA B) -> Forall good_row B -> StronglySorted nlt B ->
  GirFuse.uses 1 body = false -> hB <= length B -> Forall good_row E ->
  foldr_go Gd (vi :: vh :: vl :: rho) (oev o body) (GT [vi; GI (Z.of_nat hB)]) E = Some st ->
  exists a p, st = GT [a; GI (Z.of_nat p)] /\ p <= length B /\ p = hdpos (posf B) hB E /\
    foldo (bfun Gd rho body) vi (segs B (posf B) (isdf B) p hB E) = Some a.
Proof.
  intros Gd rho o body B vi vh vl hB E st HB GB SB Hu LhB GE. revert st.
  induction E as [|x E IH]; intros st Hf; cbn [foldr_go] in Hf.
  - injection Hf as <-. exists vi, hB. split; [reflexivity |]. split; [exact LhB |]. split; [reflexivity |].
    cbn [segs]. rewrite slc_nil. reflexivity.
  - inversion GE as [| ? ? Gx GE']; subst.
    destruct (foldr_go Gd (vi :: vh :: vl :: rho) (oev o body) (GT [vi; GI (Z.of_nat hB)]) E) as [acc|] eqn:Ea; [| discriminate].
    destruct (IH GE' acc eq_refl) as [a' [p' [-> [Lp' [Ep' Fa']]]]].
    unfold oev in Hf. rewrite geval_let in Hf.
    match type of Hf with context [geval Gd ?env (XPrim (PRBsearch ?ts) [XGlob (ov_b o); XVar 0])] =>
      replace (geval Gd env (XPrim (PRBsearch ts) [XGlob (ov_b o); XVar 0])) with (bs_result (gbs bs_fuel (row_below x) B 0 (length B))) in Hf
        by (rewrite geval_prim; cbn [gevals geval nth_error]; rewrite HB; reflexivity) end.
    destruct (gbs bs_fuel (row_below x) B 0 (length B)) as [r|] eqn:Gr; [| discriminate].
    unfold bs_result in Hf. destruct (in_range (Z.of_nat r)); [| discriminate].
    destruct (posf_ok B x r GB SB Gx Gr) as [Epos Hpos].
    assert (Lr : r <= length B) by (rewrite <- Epos; exact (proj1 Hpos)).
    set (accst := GT [a'; GI (Z.of_nat p')]) in *.
    set (ex := [GI (Z.of_nat r); x; accst; vi; vh; vl]).
    set (env2 := ex ++ rho).
    change (GI (Z.of_nat r) :: x :: accst :: vi :: vh :: vl :: rho) with env2 in Hf.
    rewrite geval_if in Hf.
    destruct (geval Gd env2 (at_b (ov_b o) (ov_ts o))) as [w|] eqn:Hw; [| discriminate].
    rewrite (at_b_ok Gd (accst :: vi :: vh :: vl :: rho) (ov_b o) (ov_ts o) B x r w HB Gx GB Hw) in Hf.
    assert (Eisd : (match nth_error B r with Some y => match row_cmp y x with Eq => true | _ => false end | None => false end) = isdf B x)
      by (unfold isdf; rewrite Epos; reflexivity).
    rewrite Eisd in Hf.
    assert (Ehi : geval Gd env2 (XProj 2 1 (XVar 2)) = Some (GI (Z.of_nat p'))) by reflexivity.
    assert (Eacc : geval Gd env2 (XProj 2 0 (XVar 2)) = Some a') by reflexivity.
    assert (Hsegs : forall lo, segs B (posf B) (isdf B) lo hB E = slc B lo p' ++ segs B (posf B) (isdf B) p' hB E).
    { intros lo. rewrite (segs_shift B (posf B) (isdf B) lo hB E). rewrite <- Ep'. reflexivity. }
    assert (Bseg : forall row acc0, bfun Gd env2 (GirFuse.ren (shf 3 6) body) row acc0 = bfun Gd rho body row acc0)
      by (apply bfun_seg; reflexivity).
    assert (Hu6 : GirFuse.uses 1 (GirFuse.ren (shf 3 6) body) = false) by exact (uses_shf body 6 Hu).
    exists (match st with GT (a :: _) => a | _ => GU end), r.
    destruct (isdf B x) eqn:Ed.
    + set (sg := seg (ov_b o) (XPrim (PBin OAdd) [XVar 0; XConst (GI 1)]) (XProj 2 1 (XVar 2)) (XProj 2 0 (XVar 2))
                     (GirFuse.ren (shf 3 6) body)) in Hf.
      rewrite geval_tup in Hf. cbn [gevals] in Hf.
      destruct (geval Gd env2 sg) as [a|] eqn:Hs; [| discriminate].
      cbn [geval nth_error] in Hf. injection Hf as <-.
      destruct (range_inv _ _ _ _ _ _ _ Hs) as [l0 [h0 [vi0 [Hl0 [Hh0 Hv0]]]]].
      rewrite Ehi in Hh0. injection Hh0 as <-. rewrite Eacc in Hv0. injection Hv0 as <-.
      assert (El0 : l0 = (Z.of_nat r + 1)%Z).
      { rewrite geval_prim in Hl0. cbn in Hl0. match type of Hl0 with context [if ?c then _ else _] => destruct c end; try discriminate.
        injection Hl0 as E0. lia. }
      subst l0.
      unfold sg in Hs. rewrite (seg_eq Gd env2 (ov_b o) B _ _ _ _ (Z.of_nat r + 1) (Z.of_nat p') a' HB Hu6 Hl0 Ehi Eacc) in Hs by lia.
      rewrite (foldo_ext _ _ a' _ Bseg) in Hs.
      split; [reflexivity |]. split; [exact Lr |]. split; [cbn [hdpos]; symmetry; exact Epos |].
      cbn [segs]. rewrite Epos, Ed, slc_nil, Hsegs. cbn [app]. rewrite foldo_app, Fa'.
      unfold slcz in Hs. replace (Z.to_nat (Z.of_nat r + 1)) with (S r) in Hs by lia. rewrite Nat2Z.id in Hs. exact Hs.
    + set (sg := seg (ov_b o) (XVar 0) (XProj 2 1 (XVar 2)) (XProj 2 0 (XVar 2)) (GirFuse.ren (shf 3 6) body)) in Hf.
      set (fX := fun i => match i with 0 => 2 | 1 => 1 | 2 => 0 | S (S (S j)) => j + 7 end) in Hf.
      rewrite geval_tup in Hf. cbn [gevals] in Hf. rewrite geval_let in Hf.
      destruct (geval Gd env2 sg) as [a1|] eqn:Hs; [| discriminate].
      destruct (geval Gd (a1 :: env2) (GirFuse.ren fX body)) as [a|] eqn:Hx; [| discriminate].
      cbn [geval nth_error] in Hf. injection Hf as <-.
      unfold sg in Hs. rewrite (seg_eq Gd env2 (ov_b o) B _ _ _ _ (Z.of_nat r) (Z.of_nat p') a' HB Hu6) in Hs
        by first [reflexivity | lia].
      rewrite (foldo_ext _ _ a' _ Bseg) in Hs. rewrite slcz_nat in Hs.
      assert (Hx' : bfun Gd rho body x a1 = Some a).
      { unfold bfun. rewrite <- Hx. symmetry. apply GirFuse.geval_ren. intros i Hi.
        destruct i as [|[|[|i]]]; [reflexivity | rewrite Hu in Hi; discriminate | reflexivity |].
        unfold fX. cbn [nth_error]. replace (i + 7) with (S (S (S (S (S (S (S i))))))) by lia. reflexivity. }
      split; [reflexivity |]. split; [exact Lr |]. split; [cbn [hdpos]; symmetry; exact Epos |].
      cbn [segs]. rewrite Epos, Ed, slc_nil, Hsegs. cbn [app foldo]. rewrite foldo_app, Fa', Hs. exact Hx'.
Qed.

Lemma obnd_gi : forall G env kd T upper sh X w, nth_error G T = Some (GA X) ->
  geval G env (obnd kd T upper sh) = Some w -> exists z, w = GI z.
Proof.
  intros G env kd T upper sh X w HT Hg. destruct kd as [n|]; [| destruct upper]; cbn [obnd] in Hg.
  - rewrite geval_prim in Hg. cbn [gevals geval] in Hg. rewrite HT in Hg.
    destruct (nth_error env _) as [k|]; [| discriminate]. rewrite prim_bsearch_GA in Hg. unfold bs_result in Hg.
    destruct (gbs _ _ _ _ _); [| discriminate]. destruct (in_range _); [| discriminate]. injection Hg as <-. eauto.
  - rewrite geval_prim in Hg. cbn [gevals geval] in Hg. rewrite HT in Hg. cbn [prim_sem] in Hg.
    destruct (in_range _); [| discriminate]. injection Hg as <-. eauto.
  - cbn in Hg. injection Hg as <-. eauto.
Qed.

Lemma slc_good : forall L a b, Forall good_row L -> Forall good_row (slc L a b).
Proof. intros L a b G. apply Forall_forall. intros x Hx. apply in_slc in Hx as [i [_ Hx]]. exact (forall_in _ _ _ G (nth_error_In _ _ Hx)). Qed.

Lemma len_gminus : forall cmp a b, length (gminus cmp a b) <= length a.
Proof.
  intros cmp a. induction a as [|x a IHa]; intros b; [cbn; lia |]. induction b as [|y b IHb]; [rewrite gminus_nil_r; lia |].
  rewrite gminus_cons_cons. destruct (cmp x y); cbn [length].
  - specialize (IHa b). lia.
  - specialize (IHa (y :: b)). lia.
  - exact IHb.
Qed.

Lemma len_gmerge : forall cmp a b, length (gmerge cmp a b) <= length a + length b.
Proof.
  intros cmp a. induction a as [|x a IHa]; intros b; [cbn; lia |]. induction b as [|y b IHb]; [rewrite gmerge_nil_r; cbn; lia |].
  rewrite gmerge_cons_cons. destruct (cmp x y); cbn [length].
  - specialize (IHa b). lia.
  - specialize (IHa (y :: b)). cbn [length] in IHa. lia.
  - cbn [length] in IHb. lia.
Qed.

Lemma oview_range : forall B P M, oinv B P M -> in_range (Z.of_nat (length (oview B P M))) = true /\ in_range (Z.of_nat (length B)) = true.
Proof.
  intros B P M H. pose proof H as [_ [_ [_ [_ [_ [_ [_ [_ R]]]]]]]]. split.
  - apply (in_range_le _ _ R). unfold oview. pose proof (len_gmerge row_cmp (gminus row_cmp B M) P).
    pose proof (len_gminus row_cmp B M). lia.
  - apply (in_range_le _ _ R). lia.
Qed.

(** The scan between the events computes the body over the window's rows of the table. *)
Lemma ocore_ev_ok : forall Gd rho o kd body vi vh vl v B P M,
  nth_error Gd (ov_b o) = Some (GA B) -> nth_error Gd (ov_p o) = Some (GA P) -> nth_error Gd (ov_m o) = Some (GA M) ->
  oinv B P M -> GirFuse.uses 1 body = false ->
  geval Gd (vi :: vh :: vl :: rho) (ocore_ev o kd body) = Some v ->
  exists lB hB lP hP lM hM,
    lB <= length B /\ hB <= length B /\
    win B (blk kd vl) (bhk kd vh) lB hB /\ win P (blk kd vl) (bhk kd vh) lP hP /\ win M (blk kd vl) (bhk kd vh) lM hM /\
    foldo (bfun Gd rho body) vi (segs B (posf B) (isdf B) lB hB (gmerge row_cmp (slc P lP hP) (slc M lM hM))) = Some v.
Proof.
  intros Gd rho o kd body vi vh vl v B P M HB HP HM H Hu Hg.
  pose proof H as [GB [GP [GM [SB [SP [SM [MB [PB R]]]]]]]].
  set (E0 := vi :: vh :: vl :: rho) in *.
  assert (E1 : nth_error E0 1 = Some vh) by reflexivity. assert (E2 : nth_error E0 2 = Some vl) by reflexivity.
  (* each table's window, from its two bounds *)
  assert (Win : forall T X lo hi l h, nth_error Gd T = Some (GA X) -> Forall good_row X -> StronglySorted nlt X ->
             forall env sh sh', nth_error env (S sh) = Some vh -> nth_error env (S (S sh)) = Some vl ->
             nth_error env (S sh') = Some vh -> nth_error env (S (S sh')) = Some vl ->
             lo = obnd kd T false sh -> hi = obnd kd T true sh' ->
             geval Gd env lo = Some (GI l) -> geval Gd env hi = Some (GI h) ->
             (0 <= l)%Z /\ Z.to_nat l <= length X /\ (0 <= h)%Z /\ Z.to_nat h <= length X /\
             win X (blk kd vl) (bhk kd vh) (Z.to_nat l) (Z.to_nat h)).
  { intros T X lo hi l h HT GX SX env sh sh' A1 A2 A3 A4 -> -> Hl Hh.
    destruct (obnd_ok Gd env kd T false sh X l vh vl HT GX SX A1 A2 Hl) as [L1 [L2 L3]].
    destruct (obnd_ok Gd env kd T true sh' X h vh vl HT GX SX A3 A4 Hh) as [H1 [H2 H3]].
    split; [exact L1 |]. split; [exact L2 |]. split; [exact H1 |]. split; [exact H2 |].
    intros i x Hi. split; [exact (L3 i x Hi) | exact (H3 i x Hi)]. }
  unfold ocore_ev in Hg. rewrite geval_let in Hg.
  destruct (geval Gd E0 (XFoldR (oevents o kd) (XTup [XVar 0; obnd kd (ov_b o) true 0]) (oev o body))) as [st|] eqn:Hst;
    [| discriminate].
  rewrite geval_foldr in Hst.
  (* the events *)
  destruct (geval Gd E0 (oevents o kd)) as [[| | | | | | | ev | | |]|] eqn:Hev; try discriminate.
  unfold oevents in Hev. rewrite geval_prim in Hev. cbn [gevals] in Hev.
  destruct (geval Gd E0 (rlist (ov_p o) (obnd kd (ov_p o) false 0) (obnd kd (ov_p o) true 0))) as [wp|] eqn:Hwp; [| discriminate].
  destruct (geval Gd E0 (rlist (ov_m o) (obnd kd (ov_m o) false 0) (obnd kd (ov_m o) true 0))) as [wm|] eqn:Hwm; [| discriminate].
  destruct (range_inv _ _ _ _ _ _ _ Hwp) as [lp [hp [_ [Hlp [Hhp _]]]]].
  destruct (range_inv _ _ _ _ _ _ _ Hwm) as [lm [hm [_ [Hlm [Hhm _]]]]].
  destruct (Win _ P _ _ lp hp HP GP SP E0 0 0 E1 E2 E1 E2 eq_refl eq_refl Hlp Hhp) as [Pl0 [Pl1 [Ph0 [Ph1 WP]]]].
  destruct (Win _ M _ _ lm hm HM GM SM E0 0 0 E1 E2 E1 E2 eq_refl eq_refl Hlm Hhm) as [Ml0 [Ml1 [Mh0 [Mh1 WM]]]].
  rewrite (rlist_eq Gd E0 (ov_p o) P _ _ lp hp HP Hlp Hhp Pl0 ltac:(lia)) in Hwp. injection Hwp as <-.
  rewrite (rlist_eq Gd E0 (ov_m o) M _ _ lm hm HM Hlm Hhm Ml0 ltac:(lia)) in Hwm. injection Hwm as <-.
  cbn [prim_sem] in Hev. injection Hev as <-.
  (* the initial state *)
  destruct (geval Gd E0 (XTup [XVar 0; obnd kd (ov_b o) true 0])) as [init|] eqn:Hin; [| discriminate].
  rewrite geval_tup in Hin. cbn [gevals] in Hin.
  destruct (geval Gd E0 (obnd kd (ov_b o) true 0)) as [wh|] eqn:Hzh; [| cbn in Hin; discriminate].
  destruct (obnd_gi _ _ _ _ _ _ _ _ HB Hzh) as [zh ->].
  destruct (obnd_ok Gd E0 kd (ov_b o) true 0 B zh vh vl HB GB SB E1 E2 Hzh) as [Zh0 [Zh1 Zh2]].
  cbn [geval nth_error] in Hin. injection Hin as <-.
  replace zh with (Z.of_nat (Z.to_nat zh)) in Hst by lia.
  set (hB := Z.to_nat zh) in *.
  assert (GE : Forall good_row (gmerge row_cmp (slcz P lp hp) (slcz M lm hm))).
  { apply Forall_forall. intros z Hz.
    apply (gmerge_in row_cmp good_row row_cmp_heq _ _ (slc_good P _ _ GP) (slc_good M _ _ GM) z) in Hz as [Hz | Hz];
      [exact (forall_in _ _ _ (slc_good P _ _ GP) Hz) | exact (forall_in _ _ _ (slc_good M _ _ GM) Hz)]. }
  destruct (oev_fold Gd rho o body B vi vh vl hB _ st HB GB SB Hu Zh1 GE Hst) as [a [p [-> [Lp [Ep Fa]]]]].
  (* the last segment *)
  set (fin := seg (ov_b o) (obnd kd (ov_b o) false 1) (XProj 2 1 (XVar 0)) (XProj 2 0 (XVar 0)) (GirFuse.ren (shf 3 4) body)) in Hg.
  destruct (range_inv _ _ _ _ _ _ _ Hg) as [zl [h0 [a0 [Hzl [Hh0 Ha0]]]]].
  cbn [geval nth_error] in Hh0, Ha0. injection Hh0 as <-. injection Ha0 as <-.
  set (env3 := GT [a; GI (Z.of_nat p)] :: E0) in *.
  destruct (obnd_ok Gd env3 kd (ov_b o) false 1 B zl vh vl HB GB SB eq_refl eq_refl Hzl) as [Zl0 [Zl1 Zl2]].
  unfold fin in Hg. rewrite (seg_eq Gd env3 (ov_b o) B (obnd kd (ov_b o) false 1) (XProj 2 1 (XVar 0)) (XProj 2 0 (XVar 0)) (GirFuse.ren (shf 3 4) body) zl (Z.of_nat p) a HB (uses_shf body 4 Hu) Hzl
                               eq_refl eq_refl Zl0 ltac:(lia)) in Hg.
  change env3 with ([GT [a; GI (Z.of_nat p)]; vi; vh; vl] ++ rho) in Hg.
  rewrite (foldo_ext _ _ a _ (bfun_seg Gd rho body 4 [GT [a; GI (Z.of_nat p)]; vi; vh; vl] eq_refl)) in Hg.
  exists (Z.to_nat zl), hB, (Z.to_nat lp), (Z.to_nat hp), (Z.to_nat lm), (Z.to_nat hm).
  split; [exact Zl1 |]. split; [exact Zh1 |].
  split; [intros i x Hi; split; [exact (Zl2 i x Hi) | exact (Zh2 i x Hi)] |].
  split; [exact WP |]. split; [exact WM |].
  change (gmerge row_cmp (slc P (Z.to_nat lp) (Z.to_nat hp)) (slc M (Z.to_nat lm) (Z.to_nat hm))) with (gmerge row_cmp (slcz P lp hp) (slcz M lm hm)).
  rewrite segs_shift, <- Ep, foldo_app, Fa. unfold slcz in Hg. rewrite Nat2Z.id in Hg. exact Hg.
Qed.

Lemma oeq_gi : forall G rho a b x y w, geval G rho a = Some (GI x) -> geval G rho b = Some (GI y) ->
  geval G rho (XPrim (PBin OEq) [a; b]) = Some w -> w = GB (Z.eqb x y).
Proof.
  intros G rho a b x y w Ha Hb H. rewrite (eq_test G rho a b (GI x) (GI y) (VInt x) (VInt y) Ha Hb eq_refl eq_refl) in H.
  injection H as <-. f_equal. unfold value_eqb. destruct (value_eq_dec (VInt x) (VInt y)) as [E | E].
  - injection E as ->. symmetry. apply Z.eqb_refl.
  - destruct (Z.eqb_spec x y) as [-> | _]; [contradiction | reflexivity].
Qed.

(** Both bounds of a window, evaluated. *)
Lemma obnd_pair : forall G env kd T X w,
  nth_error G T = Some (GA X) -> geval G env (XPrim (PBin OEq) [obnd kd T false 0; obnd kd T true 0]) = Some w ->
  exists l h, geval G env (obnd kd T false 0) = Some (GI l) /\ geval G env (obnd kd T true 0) = Some (GI h) /\ w = GB (Z.eqb l h).
Proof.
  intros G env kd T X w HT Hw. pose proof Hw as Hw'. rewrite geval_prim in Hw'. cbn [gevals] in Hw'.
  destruct (geval G env (obnd kd T false 0)) as [a|] eqn:Ha; [| discriminate].
  destruct (geval G env (obnd kd T true 0)) as [b|] eqn:Hb; [| discriminate].
  destruct (obnd_gi _ _ _ _ _ _ _ _ HT Ha) as [l ->]. destruct (obnd_gi _ _ _ _ _ _ _ _ HT Hb) as [h ->].
  exists l, h. split; [reflexivity |]. split; [reflexivity |]. exact (oeq_gi G env _ _ l h w Ha Hb Hw).
Qed.

(** The overlay scan computes the body over the window's rows of the table. *)
Lemma ocore_ok : forall Gd rho o kd body vi vh vl v B P M,
  nth_error Gd (ov_b o) = Some (GA B) -> nth_error Gd (ov_p o) = Some (GA P) -> nth_error Gd (ov_m o) = Some (GA M) ->
  oinv B P M -> GirFuse.uses 1 body = false ->
  geval Gd (vi :: vh :: vl :: rho) (ocore o kd body) = Some v ->
  exists lB hB lP hP lM hM,
    lB <= length B /\ hB <= length B /\
    win B (blk kd vl) (bhk kd vh) lB hB /\ win P (blk kd vl) (bhk kd vh) lP hP /\ win M (blk kd vl) (bhk kd vh) lM hM /\
    foldo (bfun Gd rho body) vi (segs B (posf B) (isdf B) lB hB (gmerge row_cmp (slc P lP hP) (slc M lM hM))) = Some v.
Proof.
  intros Gd rho o kd body vi vh vl v B P M HB HP HM H Hu Hg.
  pose proof H as [GB [GP [GM [SB [SP [SM [MB [PB R]]]]]]]].
  set (E0 := vi :: vh :: vl :: rho) in *.
  assert (E1 : nth_error E0 1 = Some vh) by reflexivity. assert (E2 : nth_error E0 2 = Some vl) by reflexivity.
  unfold ocore in Hg. rewrite geval_if in Hg.
  destruct (geval Gd E0 (owin_empty o kd)) as [w|] eqn:Hw; [| discriminate].
  destruct w as [| [|] | | | | | | | | |]; try discriminate;
    [| exact (ocore_ev_ok Gd rho o kd body vi vh vl v B P M HB HP HM H Hu Hg)].
  (* no overlay row in the window: the base's window alone *)
  unfold owin_empty in Hw. rewrite geval_if in Hw.
  destruct (geval Gd E0 (XPrim (PBin OEq) [obnd kd (ov_p o) false 0; obnd kd (ov_p o) true 0])) as [wp|] eqn:Hwp; [| discriminate].
  destruct (obnd_pair Gd E0 kd (ov_p o) P wp HP Hwp) as [lp [hp [Hlp [Hhp ->]]]].
  destruct (Z.eqb lp hp) eqn:Elp; [| discriminate]. apply Z.eqb_eq in Elp. subst hp.
  destruct (obnd_pair Gd E0 kd (ov_m o) M _ HM Hw) as [lm [hm [Hlm [Hhm Em]]]].
  rewrite Em in Hw. destruct (Z.eqb lm hm) eqn:Elm; [| discriminate]. apply Z.eqb_eq in Elm. subst hm.
  destruct (obnd_ok Gd E0 kd (ov_p o) false 0 P lp vh vl HP GP SP E1 E2 Hlp) as [Pl0 [Pl1 Pl2]].
  destruct (obnd_ok Gd E0 kd (ov_p o) true 0 P lp vh vl HP GP SP E1 E2 Hhp) as [_ [_ Ph2]].
  destruct (obnd_ok Gd E0 kd (ov_m o) false 0 M lm vh vl HM GM SM E1 E2 Hlm) as [Ml0 [Ml1 Ml2]].
  destruct (obnd_ok Gd E0 kd (ov_m o) true 0 M lm vh vl HM GM SM E1 E2 Hhm) as [_ [_ Mh2]].
  destruct (range_inv _ _ _ _ _ _ _ Hg) as [zl [zh [a0 [Hzl [Hzh Ha0]]]]].
  cbn [geval nth_error] in Ha0. injection Ha0 as <-.
  destruct (obnd_ok Gd E0 kd (ov_b o) false 0 B zl vh vl HB GB SB E1 E2 Hzl) as [Zl0 [Zl1 Zl2]].
  destruct (obnd_ok Gd E0 kd (ov_b o) true 0 B zh vh vl HB GB SB E1 E2 Hzh) as [Zh0 [Zh1 Zh2]].
  rewrite (seg_eq Gd E0 (ov_b o) B (obnd kd (ov_b o) false 0) (obnd kd (ov_b o) true 0) (XVar 0) (GirFuse.ren (shf 3 3) body)
             zl zh vi HB (uses_shf body 3 Hu) Hzl Hzh eq_refl Zl0 ltac:(lia)) in Hg.
  change E0 with ([vi; vh; vl] ++ rho) in Hg.
  rewrite (foldo_ext _ _ vi _ (bfun_seg Gd rho body 3 [vi; vh; vl] eq_refl)) in Hg.
  exists (Z.to_nat zl), (Z.to_nat zh), (Z.to_nat lp), (Z.to_nat lp), (Z.to_nat lm), (Z.to_nat lm).
  split; [exact Zl1 |]. split; [exact Zh1 |].
  split; [intros i x Hi; split; [exact (Zl2 i x Hi) | exact (Zh2 i x Hi)] |].
  split; [intros i x Hi; split; [exact (Pl2 i x Hi) | exact (Ph2 i x Hi)] |].
  split; [intros i x Hi; split; [exact (Ml2 i x Hi) | exact (Mh2 i x Hi)] |].
  rewrite !slc_nil. cbn [gmerge segs]. unfold slcz in Hg. exact Hg.
Qed.

(** A first-column search over the plain table, as the plain code does it. *)
Lemma plain_bsearch : forall G env t F n upper k, nth_error G t = Some (GA F) -> Forall good_row F -> StronglySorted nlt F ->
  in_range (Z.of_nat (length F)) = true ->
  exists r, geval G (k :: env) (XPrim (PBsearch n upper) [XGlob t; XVar 0]) = Some (GI (Z.of_nat r)) /\ r <= length F /\
    forall i x, nth_error F i = Some x -> (i < r <-> first_below upper k x = true).
Proof.
  intros G env t F n upper k HT GF SF R. destruct (gbs_fuel_ok (first_below upper k) F R) as [r Hr].
  destruct (gbs_spec bs_fuel (first_below upper k) F 0 (length F) r) as [Lr Hi]; try lia; auto.
  - intros i j xi xj Hij Ei Ej Bj. exact (first_below_mono upper k xi xj (forall_in _ _ _ GF (nth_error_In _ _ Ei))
                                            (forall_in _ _ _ GF (nth_error_In _ _ Ej)) (snth' F SF i j xi xj Hij Ei Ej) Bj).
  - intros i x Hi Hge. apply nth_error_Some_length' in Hi. lia.
  - exists r. split; [| split; [exact Lr | exact Hi]].
    rewrite geval_prim. cbn [gevals geval nth_error]. rewrite HT, prim_bsearch_GA, Hr. cbn [bs_result].
    rewrite (in_range_le _ _ R Lr). reflexivity.
Qed.

Lemma gsize_in : forall es e, In e es -> gsize e <= list_sum (map gsize es).
Proof.
  induction es as [|x es IH]; intros e H; [destruct H |].
  change (list_sum (map gsize (x :: es))) with (gsize x + list_sum (map gsize es)). destruct H as [-> | H]; [lia |].
  specialize (IH e H). lia.
Qed.

(** The scan pattern of [dsub]. *)
Lemma dsub_range : forall D lo hi i b,
  dsub D (XRange lo hi i b) = XRange (dsub D lo) (dsub D hi) (dsub D i) (dsub D b) \/
  exists t o body, b = XLet (XPrim PGet [XGlob t; XVar 0]) body /\ ovl_of D t = Some o /\
    GirFuse.uses 1 body = false /\ GirFuse.uses 1 (dsub D body) = false /\
    ((lo = XConst (GI 0) /\ hi = XPrim PLen [XGlob t] /\
      dsub D (XRange lo hi i b) = oscan o None (XConst GU) (XConst GU) (dsub D i) (dsub D body)) \/
     (exists n n' kl kh, lo = XLet kl (XPrim (PBsearch n false) [XGlob t; XVar 0]) /\
        hi = XLet kh (XPrim (PBsearch n' true) [XGlob t; XVar 0]) /\
        dsub D (XRange lo hi i b) = oscan o (Some n) (dsub D kl) (dsub D kh) (dsub D i) (dsub D body))).
Proof.
  intros D lo hi i b.
  destruct b as [ | | | b0 body | | | | | | | | | | | | | | | | ]; try (left; reflexivity).
  destruct b0 as [ | | | | | | | | | | | | | | | | | | p es | ]; try (left; reflexivity).
  destruct p; try (left; reflexivity).
  destruct es as [|e1 es]; [left; reflexivity |].
  destruct e1 as [ | t | | | | | | | | | | | | | | | | | | ]; try (left; reflexivity).
  destruct es as [|e2 es]; [left; reflexivity |].
  destruct e2 as [z | | | | | | | | | | | | | | | | | | | ]; try (left; reflexivity).
  destruct z; [| left; reflexivity].
  destruct es; [| left; reflexivity].
  cbn [dsub]. cbn [map dsub].
  destruct (ovl_of D t) as [o|] eqn:Eo; [| left; reflexivity].
  destruct (GirFuse.uses 1 body) eqn:Eu1; [left; reflexivity |].
  destruct (GirFuse.uses 1 (dsub D body)) eqn:Eu2; [left; reflexivity |]. cbn [orb].
  destruct (Nat.ltb ocap (gsize (dsub D body))); [left; reflexivity |].
  destruct lo as [ | | c | kl lo2 | | | | | | | | | | | | | | | | ]; try (left; reflexivity).
  - (* the whole table *)
    destruct c as [ | | z | | | | | | | | ]; try (left; reflexivity). destruct z as [|zp|zn]; try (left; reflexivity).
    destruct hi as [ | | | | | | | | | | | | | | | | | | p2 es2 | ]; try (left; reflexivity).
    destruct p2; try (left; reflexivity).
    destruct es2 as [|e3 es2]; [left; reflexivity |].
    destruct e3 as [ | t' | | | | | | | | | | | | | | | | | | ]; try (left; reflexivity).
    destruct es2; [| left; reflexivity].
    destruct (Nat.eqb t t') eqn:Et; [| left; reflexivity]. apply PeanoNat.Nat.eqb_eq in Et. subst t'.
    right. exists t, o, body. split; [reflexivity |]. split; [exact Eo |]. split; [exact Eu1 |]. split; [exact Eu2 |].
    left. split; [reflexivity |]. split; reflexivity.
  - (* a first-column search *)
    destruct lo2 as [ | | | | | | | | | | | | | | | | | | p2 es2 | ]; try (left; reflexivity).
    destruct p2; try (left; reflexivity). destruct upper; [left; reflexivity |].
    destruct es2 as [|e3 es2]; [left; reflexivity |].
    destruct e3 as [ | t1 | | | | | | | | | | | | | | | | | | ]; try (left; reflexivity).
    destruct es2 as [|e4 es2]; [left; reflexivity |].
    destruct e4 as [z | | | | | | | | | | | | | | | | | | | ]; try (left; reflexivity). destruct z; [| left; reflexivity].
    destruct es2; [| left; reflexivity].
    destruct hi as [ | | | kh hi2 | | | | | | | | | | | | | | | | ]; try (left; reflexivity).
    destruct hi2 as [ | | | | | | | | | | | | | | | | | | p3 es3 | ]; try (left; reflexivity).
    destruct p3; try (left; reflexivity). destruct upper; [| left; reflexivity].
    destruct es3 as [|e5 es3]; [left; reflexivity |].
    destruct e5 as [ | t2 | | | | | | | | | | | | | | | | | | ]; try (left; reflexivity).
    destruct es3 as [|e6 es3]; [left; reflexivity |].
    destruct e6 as [z | | | | | | | | | | | | | | | | | | | ]; try (left; reflexivity). destruct z; [| left; reflexivity].
    destruct es3; [| left; reflexivity].
    destruct (Nat.eqb t t1) eqn:E1; [| left; reflexivity]. destruct (Nat.eqb t t2) eqn:E2; [| left; reflexivity].
    apply PeanoNat.Nat.eqb_eq in E1. apply PeanoNat.Nat.eqb_eq in E2. subst t1 t2. cbn [andb].
    right. exists t, o, body. split; [reflexivity |]. split; [exact Eo |]. split; [exact Eu1 |]. split; [exact Eu2 |].
    right. eexists _, _, kl, kh. split; [reflexivity |]. split; reflexivity.
Qed.

(** ** The rewrite computes what the plain code computes *)

Definition dsub_P (n : nat) : Prop :=
  forall e, gsize e < n -> forall D Gd Gm rho v, orel D Gd Gm -> geval Gd rho (dsub D e) = Some v -> geval Gm rho e = Some v.

Lemma gevals_dsub : forall n D Gd Gm rho es vs, dsub_P n -> orel D Gd Gm -> (forall e, In e es -> gsize e < n) ->
  gevals Gd rho (map (dsub D) es) = Some vs -> gevals Gm rho es = Some vs.
Proof.
  intros n D Gd Gm rho es. induction es as [|e es IH]; intros vs IHn Hr Hs Hg; cbn in Hg |- *; [exact Hg |].
  destruct (geval Gd rho (dsub D e)) as [x|] eqn:Ex; [| discriminate].
  destruct (gevals Gd rho (map (dsub D) es)) as [xs|] eqn:Exs; [| discriminate].
  rewrite (IHn e (Hs e (or_introl eq_refl)) D Gd Gm rho x Hr Ex).
  rewrite (IH xs IHn Hr (fun e' H => Hs e' (or_intror H)) eq_refl). exact Hg.
Qed.

Lemma mat_ok : forall D Gd Gm rho i o, orel D Gd Gm -> ovl_of D i = Some o -> forall v,
  geval Gd rho (mat o) = Some v -> nth_error Gm i = Some v.
Proof.
  intros D Gd Gm rho i o [_ [_ Hs]] Ho v Hg. destruct (Hs i o Ho) as [B [P [M [HB [HP [HM [HF _]]]]]]].
  rewrite <- (ovl_of_b D i o Ho) in HB.
  unfold mat, flist in Hg. repeat (rewrite geval_prim in Hg; cbn [gevals] in Hg). cbn [geval] in Hg.
  rewrite HB, HP, HM in Hg. cbn [prim_sem] in Hg. injection Hg as <-. exact HF.
Qed.

(** The scan pattern: [oscan] over the overlays computes the plain scan. *)
Lemma oscan_ok : forall D Gd Gm rho t o body lo hi i kd kl kh v,
  orel D Gd Gm -> ovl_of D t = Some o -> GirFuse.uses 1 body = false -> GirFuse.uses 1 (dsub D body) = false ->
  (forall rho' w, geval Gd rho' (dsub D i) = Some w -> geval Gm rho' i = Some w) ->
  (forall rho' w, geval Gd rho' (dsub D body) = Some w -> geval Gm rho' body = Some w) ->
  ((kd = None /\ kl = XConst GU /\ kh = XConst GU /\ lo = XConst (GI 0) /\ hi = XPrim PLen [XGlob t]) \/
   (exists n n' kl0 kh0, kd = Some n /\ lo = XLet kl0 (XPrim (PBsearch n false) [XGlob t; XVar 0]) /\
      hi = XLet kh0 (XPrim (PBsearch n' true) [XGlob t; XVar 0]) /\
      (forall rho' w, geval Gd rho' kl = Some w -> geval Gm rho' kl0 = Some w) /\
      (forall rho' w, geval Gd rho' kh = Some w -> geval Gm rho' kh0 = Some w))) ->
  geval Gd rho (oscan o kd kl kh (dsub D i) (dsub D body)) = Some v ->
  geval Gm rho (XRange lo hi i (XLet (XPrim PGet [XGlob t; XVar 0]) body)) = Some v.
Proof.
  intros D Gd Gm rho t o body lo hi i kd kl kh v Hr Ho Hu1 Hu2 IHi IHb Hpat Hg.
  pose proof Hr as [_ [_ Hs]]. destruct (Hs t o Ho) as [B [P [M [HB [HP [HM [HF H]]]]]]].
  pose proof (ovl_of_b D t o Ho) as Ebt. rewrite <- Ebt in HB.
  pose proof H as [GB [GP [GM [SB [SP [SM [MB [PB R]]]]]]]].
  destruct (oview_good B P M H) as [GF SF]. destruct (oview_range B P M H) as [RF RB].
  set (F := oview B P M) in *.
  unfold oscan in Hg. rewrite geval_let in Hg.
  destruct (geval Gd rho kl) as [vl|] eqn:Hkl; [| discriminate]. rewrite geval_let in Hg.
  destruct (geval Gd (vl :: rho) (GirFuse.ren S kh)) as [vh|] eqn:Hkh; [| discriminate]. rewrite geval_let in Hg.
  destruct (geval Gd (vh :: vl :: rho) (GirFuse.ren (shf 0 2) (dsub D i))) as [vi|] eqn:Hvi; [| discriminate].
  rewrite (GirFuse.geval_ren kh S Gd rho (vl :: rho)) in Hkh by (intros j _; reflexivity).
  rewrite (GirFuse.geval_ren (dsub D i) (shf 0 2) Gd rho (vh :: vl :: rho)) in Hvi
    by (intros j _; unfold shf; destruct (Nat.ltb_spec j 0); [lia |]; replace (j + 2) with (S (S j)) by lia; reflexivity).
  pose proof (IHi rho vi Hvi) as Hvi'.
  destruct (ocore_ok Gd rho o kd (dsub D body) vi vh vl v B P M HB HP HM H Hu2 Hg)
    as [lB [hB [lP [hP [lM [hM [LlB [LhB [WB [WP [WM Hf]]]]]]]]]]].
  apply (foldo_mono _ (bfun Gm rho body)) in Hf; [| intros x acc w Hx; exact (IHb _ w Hx)].
  assert (Hev : forall x, In x P \/ In x M -> pos_ok B (posf B) x /\ (isdf B x = true <-> In x B)).
  { intros x Hx. assert (Gx : good_row x) by (destruct Hx as [Hx | Hx]; [exact (forall_in _ _ _ GP Hx) | exact (forall_in _ _ _ GM Hx)]).
    pose proof (posf_all B x GB SB RB Gx) as Px. split; [exact Px | exact (isdf_in B x GB SB Gx Px)]. }
  (* the plain scan's window, and the plain scan *)
  assert (Plain : forall lF hF, lF <= length F -> hF <= length F -> win F (blk kd vl) (bhk kd vh) lF hF ->
            geval Gm rho lo = Some (GI (Z.of_nat lF)) -> geval Gm rho hi = Some (GI (Z.of_nat hF)) ->
            geval Gm rho (XRange lo hi i (XLet (XPrim PGet [XGlob t; XVar 0]) body)) = Some v).
  { intros lF hF LlF LhF WF Hlo Hhi.
    change (XRange lo hi i (XLet (XPrim PGet [XGlob t; XVar 0]) body)) with (seg t lo hi i body).
    rewrite (seg_eq Gm rho t F lo hi i body (Z.of_nat lF) (Z.of_nat hF) vi HF Hu1 Hlo Hhi Hvi') by lia.
    rewrite slcz_nat. unfold F.
    rewrite <- (segs_window B P M (blk kd vl) (bhk kd vh) lB hB lP hP lM hM lF hF (posf B) (isdf B) H
                 (blk_mono kd vl) (bhk_mono kd vh) LlB LhB WB WP WM WF Hev). exact Hf. }
  destruct Hpat as [[-> [-> [-> [-> ->]]]] | [n [n' [kl0 [kh0 [-> [-> [-> [IHkl IHkh]]]]]]]]].
  - (* the whole table *)
    apply (Plain 0 (length F)); [lia | lia | | reflexivity |].
    + intros j x Hj. cbn [blk bhk]. apply nth_error_Some_length' in Hj. split; [split; [lia | discriminate] | split; [reflexivity | lia]].
    + rewrite geval_prim. cbn [gevals geval]. rewrite HF. cbn [prim_sem]. rewrite RF. reflexivity.
  - (* a first-column search *)
    pose proof (IHkl rho vl Hkl) as Hkl'. pose proof (IHkh rho vh Hkh) as Hkh'.
    destruct (plain_bsearch Gm rho t F n false vl HF GF SF RF) as [lF [El [LlF Wl]]].
    destruct (plain_bsearch Gm rho t F n' true vh HF GF SF RF) as [hF [Eh [LhF Wh]]].
    apply (Plain lF hF LlF LhF).
    + intros j x Hj. split; [exact (Wl j x Hj) | exact (Wh j x Hj)].
    + rewrite geval_let, Hkl'. exact El.
    + rewrite geval_let, Hkh'. exact Eh.
Qed.

Theorem dsub_sim : forall n, dsub_P n.
Proof.
  induction n as [|n IH]; intros e Hn; [lia |].
  assert (Sub : forall e', gsize e' < gsize e -> forall D Gd Gm rho v, orel D Gd Gm ->
                  geval Gd rho (dsub D e') = Some v -> geval Gm rho e' = Some v) by (intros e' L; apply IH; lia).
  clear IH. intros D Gd Gm rho v Hr Hg.
  destruct e as [ j | j | c | a b | es b | c a b | es | k j a | a | a | a l r | | a b | l z b | lo hi z b | k s c b | a b | l k c | p es | ];
    cbn [gsize] in Sub.
  - exact Hg.
  - cbn [dsub] in Hg. destruct (ovl_of D j) as [o|] eqn:Eo.
    + exact (mat_ok D Gd Gm rho j o Hr Eo v Hg).
    + cbn [geval] in Hg |- *. destruct Hr as [_ [N _]]. rewrite <- (N j Eo). exact Hg.
  - exact Hg.
  - cbn [dsub] in Hg. rewrite geval_let in Hg |- *.
    destruct (geval Gd rho (dsub D a)) as [va|] eqn:Ea; [| discriminate].
    rewrite (Sub a ltac:(lia) D Gd Gm rho va Hr Ea). exact (Sub b ltac:(lia) D Gd Gm _ v Hr Hg).
  - cbn [dsub] in Hg. rewrite geval_with in Hg |- *.
    destruct (gevals Gd rho (map (dsub D) es)) as [vs|] eqn:Es; [| discriminate].
    rewrite (gevals_dsub (gsize (XWith es b)) D Gd Gm rho es vs (fun e' L => Sub e' L) Hr
               (fun e' H => ltac:(pose proof (gsize_in es e' H); cbn [gsize]; lia)) Es).
    exact (Sub b ltac:(lia) D Gd Gm vs v Hr Hg).
  - cbn [dsub] in Hg. rewrite geval_if in Hg |- *.
    destruct (geval Gd rho (dsub D c)) as [vc|] eqn:Ec; [| discriminate].
    rewrite (Sub c ltac:(lia) D Gd Gm rho vc Hr Ec).
    destruct vc as [| [|] | | | | | | | | |]; try discriminate.
    + exact (Sub a ltac:(lia) D Gd Gm rho v Hr Hg).
    + exact (Sub b ltac:(lia) D Gd Gm rho v Hr Hg).
  - cbn [dsub] in Hg. rewrite geval_tup in Hg |- *.
    destruct (gevals Gd rho (map (dsub D) es)) as [vs|] eqn:Es; [| discriminate].
    rewrite (gevals_dsub (gsize (XTup es)) D Gd Gm rho es vs (fun e' L => Sub e' L) Hr
               (fun e' H => ltac:(pose proof (gsize_in es e' H); cbn [gsize]; lia)) Es). exact Hg.
  - cbn [dsub geval] in Hg |- *.
    destruct (geval Gd rho (dsub D a)) as [va|] eqn:Ea; [| discriminate].
    rewrite (Sub a ltac:(lia) D Gd Gm rho va Hr Ea). exact Hg.
  - cbn [dsub geval] in Hg |- *.
    destruct (geval Gd rho (dsub D a)) as [va|] eqn:Ea; [| discriminate].
    rewrite (Sub a ltac:(lia) D Gd Gm rho va Hr Ea). exact Hg.
  - cbn [dsub geval] in Hg |- *.
    destruct (geval Gd rho (dsub D a)) as [va|] eqn:Ea; [| discriminate].
    rewrite (Sub a ltac:(lia) D Gd Gm rho va Hr Ea). exact Hg.
  - cbn [dsub geval] in Hg |- *.
    destruct (geval Gd rho (dsub D a)) as [va|] eqn:Ea; [| discriminate].
    rewrite (Sub a ltac:(lia) D Gd Gm rho va Hr Ea).
    destruct va; try discriminate; [exact (Sub l ltac:(lia) D Gd Gm _ v Hr Hg) | exact (Sub r ltac:(lia) D Gd Gm _ v Hr Hg)].
  - exact Hg.
  - cbn [dsub geval] in Hg |- *.
    destruct (geval Gd rho (dsub D a)) as [va|] eqn:Ea; [| discriminate].
    destruct (geval Gd rho (dsub D b)) as [vb|] eqn:Eb; [| discriminate].
    rewrite (Sub a ltac:(lia) D Gd Gm rho va Hr Ea), (Sub b ltac:(lia) D Gd Gm rho vb Hr Eb). exact Hg.
  - cbn [dsub] in Hg. rewrite geval_foldr in Hg |- *.
    destruct (geval Gd rho (dsub D l)) as [[| | | | | | | xs | | |]|] eqn:El; try discriminate.
    destruct (geval Gd rho (dsub D z)) as [vz|] eqn:Ez; [| discriminate].
    rewrite (Sub l ltac:(lia) D Gd Gm rho _ Hr El), (Sub z ltac:(lia) D Gd Gm rho vz Hr Ez).
    clear El. revert v Hg.
    induction xs as [|x xs IHx]; intros v Hg; cbn [foldr_go] in Hg |- *; [exact Hg |].
    destruct (foldr_go Gd rho (dsub D b) vz xs) as [acc|] eqn:Eacc; [| discriminate].
    rewrite (IHx acc eq_refl). exact (Sub b ltac:(lia) D Gd Gm _ v Hr Hg).
  - destruct (dsub_range D lo hi z b) as [E | [t [o [body [-> [Eo [Hu1 [Hu2 Hcase]]]]]]]].
    + rewrite E in Hg. rewrite geval_range in Hg |- *.
      destruct (geval Gd rho (dsub D lo)) as [[| | ll | | | | | | | |]|] eqn:Elo; try discriminate.
      destruct (geval Gd rho (dsub D hi)) as [[| | hh | | | | | | | |]|] eqn:Ehi; try discriminate.
      destruct (geval Gd rho (dsub D z)) as [vz|] eqn:Ez; [| discriminate].
      rewrite (Sub lo ltac:(lia) D Gd Gm rho _ Hr Elo), (Sub hi ltac:(lia) D Gd Gm rho _ Hr Ehi), (Sub z ltac:(lia) D Gd Gm rho _ Hr Ez).
      revert v Hg. induction (Z.to_nat (hh - ll)) as [|k IHk]; intros v Hg; cbn [range_go] in Hg |- *; [exact Hg |].
      destruct (range_go Gd rho (dsub D b) hh vz k) as [acc|] eqn:Eacc; [| discriminate].
      rewrite (IHk acc eq_refl). exact (Sub b ltac:(lia) D Gd Gm _ v Hr Hg).
    + cbn [gsize] in Sub.
      assert (IHz : forall rho' w, geval Gd rho' (dsub D z) = Some w -> geval Gm rho' z = Some w)
        by (intros rho' w Hw; exact (Sub z ltac:(lia) D Gd Gm rho' w Hr Hw)).
      assert (IHb : forall rho' w, geval Gd rho' (dsub D body) = Some w -> geval Gm rho' body = Some w)
        by (intros rho' w Hw; exact (Sub body ltac:(lia) D Gd Gm rho' w Hr Hw)).
      destruct Hcase as [[-> [-> E]] | [n0 [n' [kl [kh [-> [-> E]]]]]]]; rewrite E in Hg.
      * exact (oscan_ok D Gd Gm rho t o body _ _ z None (XConst GU) (XConst GU) v Hr Eo Hu1 Hu2 IHz IHb
                 (or_introl (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl eq_refl))))) Hg).
      * cbn [gsize] in Sub.
        refine (oscan_ok D Gd Gm rho t o body _ _ z (Some n0) (dsub D kl) (dsub D kh) v Hr Eo Hu1 Hu2 IHz IHb
                  (or_intror (ex_intro _ n0 (ex_intro _ n' (ex_intro _ kl (ex_intro _ kh
                    (conj eq_refl (conj eq_refl (conj eq_refl (conj _ _))))))))) Hg).
        -- intros rho' w Hw. exact (Sub kl ltac:(lia) D Gd Gm rho' w Hr Hw).
        -- intros rho' w Hw. exact (Sub kh ltac:(lia) D Gd Gm rho' w Hr Hw).
  - cbn [dsub] in Hg. rewrite geval_while in Hg |- *.
    destruct (geval Gd rho (dsub D k)) as [[| | kk | | | | | | | |]|] eqn:Ek; try discriminate.
    destruct (geval Gd rho (dsub D s)) as [vs|] eqn:Es; [| discriminate].
    rewrite (Sub k ltac:(lia) D Gd Gm rho _ Hr Ek), (Sub s ltac:(lia) D Gd Gm rho _ Hr Es).
    clear Es. revert vs v Hg. induction (Z.to_nat kk) as [|q IHq]; intros st v Hg; cbn [while_go] in Hg |- *; [discriminate |].
    destruct (geval Gd (st :: rho) (dsub D c)) as [vc|] eqn:Ec; [| discriminate].
    rewrite (Sub c ltac:(lia) D Gd Gm _ vc Hr Ec).
    destruct vc as [| [|] | | | | | | | | |]; try discriminate; [| exact Hg].
    destruct (geval Gd (st :: rho) (dsub D b)) as [st'|] eqn:Eb; [| discriminate].
    rewrite (Sub b ltac:(lia) D Gd Gm _ st' Hr Eb). exact (IHq st' v Hg).
  - cbn [dsub geval] in Hg |- *.
    destruct (geval Gd rho (dsub D a)) as [va|] eqn:Ea; [| discriminate].
    rewrite (Sub a ltac:(lia) D Gd Gm rho va Hr Ea).
    exact (Sub b ltac:(lia) D (Gd ++ [va]) (Gm ++ [va]) rho v (orel_app D Gd Gm va Hr) Hg).
  - cbn [dsub] in Hg. rewrite geval_matchl in Hg |- *.
    destruct (geval Gd rho (dsub D l)) as [vl|] eqn:El; [| discriminate].
    rewrite (Sub l ltac:(lia) D Gd Gm rho vl Hr El).
    destruct vl as [| | | | | | | [|h tl] | | |]; try discriminate.
    + exact (Sub k ltac:(lia) D Gd Gm rho v Hr Hg).
    + exact (Sub c ltac:(lia) D Gd Gm _ v Hr Hg).
  - cbn [dsub] in Hg. rewrite geval_prim in Hg |- *.
    destruct (gevals Gd rho (map (dsub D) es)) as [vs|] eqn:Es; [| discriminate].
    rewrite (gevals_dsub (gsize (XPrim p es)) D Gd Gm rho es vs (fun e' L => Sub e' L) Hr
               (fun e' H => ltac:(pose proof (gsize_in es e' H); cbn [gsize]; lia)) Es). exact Hg.
  - discriminate.
Qed.

Theorem dsub_ok : forall D Gd Gm rho e v, orel D Gd Gm -> geval Gd rho (dsub D e) = Some v -> geval Gm rho e = Some v.
Proof. intros D Gd Gm rho e v Hr Hg. exact (dsub_sim (S (gsize e)) e ltac:(lia) D Gd Gm rho v Hr Hg). Qed.

(** Definitions: run in order, each through [dsub]. *)
Theorem dsub_defs : forall D ds Gd Gm Gd', orel D Gd Gm -> run_defs Gd (map (dsub D) ds) = Some Gd' ->
  exists Gm', run_defs Gm ds = Some Gm' /\ orel D Gd' Gm' /\
    exists vs, Gd' = Gd ++ vs /\ Gm' = Gm ++ vs.
Proof.
  intros D ds. induction ds as [|d ds IH]; intros Gd Gm Gd' Hr Hg; cbn [map run_defs] in Hg |- *.
  - injection Hg as <-. exists Gm. split; [reflexivity |]. split; [exact Hr |]. exists []. rewrite !app_nil_r. auto.
  - destruct (geval Gd [] (dsub D d)) as [v|] eqn:Ev; [| discriminate].
    rewrite (dsub_ok D Gd Gm [] d v Hr Ev).
    destruct (IH (Gd ++ [v]) (Gm ++ [v]) Gd' (orel_app D Gd Gm v Hr) Hg) as [Gm' [Hm [Hr' [vs [E1 E2]]]]].
    exists Gm'. split; [exact Hm |]. split; [exact Hr' |]. exists (v :: vs). rewrite E1, E2, <- !app_assoc. auto.
Qed.

Print Assumptions dsub_ok.
