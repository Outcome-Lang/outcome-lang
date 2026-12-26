(** * Carried tables updated in place: the frame (M5)

    A carried table is a [GRef loc rows]: the table [loc] that lives between
    ticks, holding [rows]. Everything reads it like a [GA], and [PInsRows]
    on it gives the same location with the rows inserted: the printed code
    inserts them into the table itself. Where a carried table's value flows
    is then visible in the values: a value holds table [loc] (physically, in
    the printed code) exactly where it has a [GRef loc _].

    - [geval_erase]: forgetting the locations ([erase]: each [GRef _ l] a
      [GA l]) commutes with evaluation, so a run on carried tables computes
      what the run on plain tables computes, whose correctness is
      [GirInPlace.genh_tick_spec].
    - [genh_frame]: in [genh]'s step run on carried tables, no output, added
      or removed row holds a carried table, and each next table is a new
      table or the carried table of its own relation. So inserting rows into
      carried table [j] in place changes no other result: the frame. *)

From Stdlib Require Import ZArith String List Bool Lia Sorting.Sorted.
From OC Require Import Types Order Expr Rules Safety Plan Gir GirFacts GirGen GirProof GirCarried GirInPlace.
Import ListNotations.

(** ** Forgetting locations *)

Fixpoint erase (g : gv) : gv :=
  let fix es (l : list gv) : list gv := match l with [] => [] | x :: r => erase x :: es r end in
  match g with
  | GT l => GT (es l)
  | GInl a => GInl (erase a)
  | GInr a => GInr (erase a)
  | GL l => GL (es l)
  | GA l => GA (es l)
  | GRef _ l => GA (es l)
  | g => g
  end.

Lemma erase_es : forall l, (fix es (l : list gv) : list gv := match l with [] => [] | x :: r => erase x :: es r end) l = map erase l.
Proof. induction l as [|x l IH]; [reflexivity |]. cbn. rewrite IH. reflexivity. Qed.

Lemma erase_GT : forall l, erase (GT l) = GT (map erase l).
Proof. intros. cbn [erase]. rewrite erase_es. reflexivity. Qed.
Lemma erase_GL : forall l, erase (GL l) = GL (map erase l).
Proof. intros. cbn [erase]. rewrite erase_es. reflexivity. Qed.
Lemma erase_GA : forall l, erase (GA l) = GA (map erase l).
Proof. intros. cbn [erase]. rewrite erase_es. reflexivity. Qed.
Lemma erase_GRef : forall n l, erase (GRef n l) = GA (map erase l).
Proof. intros. cbn [erase]. rewrite erase_es. reflexivity. Qed.

Lemma refree_es : forall l, (fix es (l : list gv) : bool := match l with [] => true | x :: r => refree x && es r end) l = forallb refree l.
Proof. induction l as [|x l IH]; [reflexivity |]. cbn. rewrite IH. reflexivity. Qed.

Lemma erase_refree : forall g, refree g = true -> erase g = g.
Proof.
  intros g. induction g as [| b | n | s | l IH | a IH | a IH | l IH | l IH | w | rn rl IHr] using gv_ind'; intros H;
    cbn [refree] in H; try rewrite refree_es in H; try reflexivity; try discriminate.
  - rewrite erase_GT. f_equal. induction IH as [| x l Hx F IHF]; [reflexivity |]. cbn in H |- *.
    apply andb_true_iff in H as [H1 H2]. rewrite (Hx H1), (IHF H2). reflexivity.
  - cbn. rewrite (IH H). reflexivity.
  - cbn. rewrite (IH H). reflexivity.
  - rewrite erase_GL. f_equal. induction IH as [| x l Hx F IHF]; [reflexivity |]. cbn in H |- *.
    apply andb_true_iff in H as [H1 H2]. rewrite (Hx H1), (IHF H2). reflexivity.
  - rewrite erase_GA. f_equal. induction IH as [| x l Hx F IHF]; [reflexivity |]. cbn in H |- *.
    apply andb_true_iff in H as [H1 H2]. rewrite (Hx H1), (IHF H2). reflexivity.
Qed.

Lemma map_erase_refree : forall l, forallb refree l = true -> map erase l = l.
Proof.
  induction l as [|x l IH]; intros H; [reflexivity |]. cbn in H. apply andb_true_iff in H as [H1 H2].
  cbn. rewrite (erase_refree x H1), (IH H2). reflexivity.
Qed.

(** ** Locations change no decoding, comparison or order *)

Lemma dec_erase : forall g, dec (erase g) = dec g.
Proof.
  intros g. induction g as [| b | n | s | l IH | a IH | a IH | l IH | l IH | w | rn rl IHr] using gv_ind'; try reflexivity.
  - rewrite erase_GT. destruct IH as [| a l Ha F]; [reflexivity |].
    destruct F as [| b l Hb F]; [reflexivity |].
    destruct F as [| c l Hc F]; [cbn [map dec]; rewrite Ha, Hb; reflexivity | reflexivity].
  - cbn. rewrite IH. reflexivity.
  - cbn. rewrite IH. reflexivity.
  - rewrite erase_GL. cbn [dec]. induction IH as [| x l Hx F IHF]; [reflexivity |]. cbn [map]. rewrite Hx, IHF. reflexivity.
Qed.

Lemma decs_erase : forall l, decs (map erase l) = decs l.
Proof.
  unfold decs. induction l as [|x l IH]; [reflexivity |]. cbn [map all_some]. rewrite dec_erase.
  destruct (dec x); [| reflexivity]. rewrite IH. reflexivity.
Qed.

Lemma dec_ty_erase : forall g t, dec_ty t (erase g) = dec_ty t g.
Proof.
  intros g. induction g as [| b | n | s | l IH | a IH | a IH | l IH | l IH | w | rn rl IHr] using gv_ind'; intros t;
    try (destruct t; reflexivity).
  - rewrite erase_GT. destruct t; try reflexivity.
    destruct IH as [| a l Ha F]; [reflexivity |].
    destruct F as [| b l Hb F]; [reflexivity |].
    destruct F as [| c l Hc F]; [cbn [map dec_ty]; rewrite Ha, Hb; reflexivity | reflexivity].
  - destruct t; try reflexivity. cbn. rewrite IH. reflexivity.
  - destruct t; try reflexivity. cbn. rewrite IH. reflexivity.
  - rewrite erase_GL. destruct t; try reflexivity. cbn [dec_ty].
    induction IH as [| x l Hx F IHF]; [reflexivity |]. cbn [map]. rewrite Hx, IHF. reflexivity.
Qed.

Lemma row_dec_erase : forall ts l, row_dec ts (map erase l) = row_dec ts l.
Proof.
  induction ts as [|t ts IH]; intros [|g l]; try reflexivity. cbn [map row_dec]. rewrite dec_ty_erase, IH. reflexivity.
Qed.

Lemma gcmp_erase : forall a b, gcmp (erase a) (erase b) = gcmp a b.
Proof. intros. unfold gcmp. rewrite !dec_erase. reflexivity. Qed.

Lemma row_cmp_erase : forall a b, row_cmp (erase a) (erase b) = row_cmp a b.
Proof.
  intros [| | | | la | | | | | | na la] [| | | | lb | | | | | | nb lb]; try reflexivity;
    try (rewrite erase_GT; reflexivity); try (rewrite erase_GL; reflexivity); try (rewrite erase_GA; reflexivity);
    try (rewrite erase_GRef; reflexivity); try (rewrite !erase_GT; reflexivity).
  all: rewrite !erase_GT; cbn [row_cmp]; rewrite !decs_erase; reflexivity.
Qed.

Lemma pair_cmp_erase : forall a b, pair_cmp (erase a) (erase b) = pair_cmp a b.
Proof.
  intros [| | | | la | | | | | | na la] [| | | | lb | | | | | | nb lb];
    rewrite ?erase_GT, ?erase_GL, ?erase_GA, ?erase_GRef; try reflexivity;
    try (destruct la as [|ka [|va [|? ?]]]); try (destruct lb as [|kb [|vb [|? ?]]]);
    unfold pair_cmp; cbn [map]; try reflexivity; rewrite row_cmp_erase, gcmp_erase; reflexivity.
Qed.

Section Cmp.
  Variable cmp : gv -> gv -> comparison.
  Hypothesis Hc : forall a b, cmp (erase a) (erase b) = cmp a b.

  Lemma gins_erase : forall x l, gins cmp (erase x) (map erase l) = map erase (gins cmp x l).
  Proof.
    intros x l. induction l as [|y l IH]; [reflexivity |]. cbn [map gins]. rewrite Hc.
    destruct (cmp x y); cbn [map]; try rewrite IH; reflexivity.
  Qed.

  Lemma gsorted_erase : forall l, gsorted cmp (map erase l) = gsorted cmp l.
  Proof.
    induction l as [|x l IH]; [reflexivity |]. destruct l as [|y l]; [reflexivity |].
    cbn [map gsorted] in *. rewrite Hc. destruct (cmp x y); try reflexivity. exact IH.
  Qed.

  Lemma sort_dedup_erase : forall l, sort_dedup cmp (map erase l) = map erase (sort_dedup cmp l).
  Proof.
    intros l. unfold sort_dedup. rewrite gsorted_erase. destruct (gsorted cmp l); [reflexivity |].
    induction l as [|x l IH]; [reflexivity |]. cbn [map fold_right]. rewrite IH, gins_erase. reflexivity.
  Qed.

  Lemma gmerge_erase : forall a b, gmerge cmp (map erase a) (map erase b) = map erase (gmerge cmp a b).
  Proof.
    induction a as [|x a IHa]; intros b; [reflexivity |].
    induction b as [|y b IHb]; [reflexivity |].
    cbn [map]. rewrite !gmerge_cons_cons. rewrite Hc.
    destruct (cmp x y); cbn [map].
    - rewrite <- IHa. reflexivity.
    - rewrite <- IHa. reflexivity.
    - rewrite <- IHb. reflexivity.
  Qed.

  Lemma gminus_erase : forall a b, gminus cmp (map erase a) (map erase b) = map erase (gminus cmp a b).
  Proof.
    induction a as [|x a IHa]; intros b; [reflexivity |].
    induction b as [|y b IHb]; [reflexivity |].
    cbn [map]. rewrite !gminus_cons_cons. rewrite Hc.
    destruct (cmp x y); cbn [map].
    - rewrite <- IHa. reflexivity.
    - rewrite <- IHa. reflexivity.
    - rewrite <- IHb. reflexivity.
  Qed.

  Lemma gmem_erase : forall x l, gmem cmp (erase x) (map erase l) = gmem cmp x l.
  Proof.
    intros x l. unfold gmem. induction l as [|y l IH]; [reflexivity |]. cbn [map existsb]. rewrite Hc, IH. reflexivity.
  Qed.
End Cmp.

(** Native forms of ol values hold no location. *)
Lemma enc_refree : forall v g, enc v = Some g -> refree g = true.
Proof.
  induction v; intros g H; cbn in H.
  - injection H as <-. reflexivity.
  - injection H as <-. reflexivity.
  - match type of H with context [in_range ?z] => destruct (in_range z) end; [injection H as <-; reflexivity | discriminate].
  - injection H as <-. reflexivity.
  - destruct (enc v1) as [x|] eqn:E1; [| discriminate]. destruct (enc v2) as [y|] eqn:E2; [| discriminate].
    injection H as <-. cbn. rewrite (IHv1 x eq_refl), (IHv2 y eq_refl). reflexivity.
  - destruct (enc v) as [x|] eqn:E; [| discriminate]. injection H as <-. exact (IHv x eq_refl).
  - destruct (enc v) as [x|] eqn:E; [| discriminate]. injection H as <-. exact (IHv x eq_refl).
  - injection H as <-. reflexivity.
  - destruct (enc v1) as [x|] eqn:E1; [| discriminate].
    destruct (enc v2) as [[| | | | | | | l | | |]|] eqn:E2; try discriminate.
    injection H as <-. cbn. rewrite (IHv1 x eq_refl). specialize (IHv2 _ eq_refl). cbn in IHv2. exact IHv2.
Qed.

Lemma enc_ty_refree : forall t v g, enc_ty t v = Some g -> refree g = true.
Proof.
  induction t; intros v g H; destruct v; cbn in H; try discriminate.
  - injection H as <-. reflexivity.
  - injection H as <-. reflexivity.
  - match type of H with context [in_range ?z] => destruct (in_range z) end; [injection H as <-; reflexivity | discriminate].
  - injection H as <-. reflexivity.
  - destruct (enc_ty t1 v1) as [x|] eqn:E1; [| discriminate]. destruct (enc_ty t2 v2) as [y|] eqn:E2; [| discriminate].
    injection H as <-. cbn. rewrite (IHt1 _ x E1), (IHt2 _ y E2). reflexivity.
  - destruct (enc_ty t1 v) as [x|] eqn:E; [| discriminate]. injection H as <-. exact (IHt1 _ x E).
  - destruct (enc_ty t2 v) as [x|] eqn:E; [| discriminate]. injection H as <-. exact (IHt2 _ x E).
  - injection H as <-. reflexivity.
  - destruct (enc_ty t v1) as [x|] eqn:E1; [| discriminate].
    destruct (enc_ty (TList t) v2) as [[| | | | | | | l | | |]|] eqn:E2; try discriminate.
    injection H as <-. cbn. rewrite (IHt _ x E1).
    assert (Hl : refree (GL l) = true).
    { clear -E2 IHt. revert l E2. induction v2; intros l E2; cbn in E2; try discriminate.
      - injection E2 as <-. reflexivity.
      - destruct (enc_ty t v2_1) as [y|] eqn:Ey; [| discriminate].
        destruct (enc_ty (TList t) v2_2) as [[| | | | | | | m | | |]|] eqn:Em; try discriminate.
        injection E2 as <-. cbn. rewrite (IHt _ y Ey). specialize (IHv2_2 m eq_refl). cbn in IHv2_2. exact IHv2_2. }
    cbn in Hl. exact Hl.
Qed.

Lemma row_enc_refree : forall ts vs gs, row_enc ts vs = Some gs -> forallb refree gs = true.
Proof.
  induction ts as [|t ts IH]; intros [|v vs] gs H; cbn in H; try discriminate.
  - injection H as <-. reflexivity.
  - destruct (enc_ty t v) as [g|] eqn:E; [| discriminate]. destruct (row_enc ts vs) as [gs'|] eqn:E'; [| discriminate].
    injection H as <-. cbn. rewrite (enc_ty_refree t v g E), (IH vs gs' E'). reflexivity.
Qed.

Lemma raws_erase : forall l, raws (map erase l) = raws l.
Proof.
  unfold raws. induction l as [|x l IH]; [reflexivity |]. cbn [map all_some].
  destruct x as [| | | | l' | | | | | | n l']; cbn [erase]; try reflexivity; rewrite IH; reflexivity.
Qed.

Lemma refree_GRaw_list : forall vs, forallb refree (map GRaw vs) = true.
Proof. induction vs; [reflexivity | exact IHvs]. Qed.

Lemma forallb_map_erase : forall (f : gv -> bool) l, forallb f (map erase l) = forallb (fun x => f (erase x)) l.
Proof. induction l as [|x l IH]; [reflexivity |]. cbn. rewrite IH. reflexivity. Qed.

Lemma ins_cond_erase : forall t ins,
  gsorted row_cmp (map erase ins) && forallb (fun x => negb (gmem row_cmp x (map erase t))) (map erase ins) =
  gsorted row_cmp ins && forallb (fun x => negb (gmem row_cmp x t)) ins.
Proof.
  intros t ins. rewrite (gsorted_erase row_cmp row_cmp_erase), forallb_map_erase. f_equal.
  clear. induction ins as [|x ins IH]; [reflexivity |]. cbn. rewrite (gmem_erase row_cmp row_cmp_erase), IH. reflexivity.
Qed.

Ltac ers := cbn [map option_map erase]; rewrite ?erase_es.

Lemma gbs_erase : forall f bel bel' t lo hi, (forall x, bel' (erase x) = bel x) ->
  gbs f bel' (map erase t) lo hi = gbs f bel t lo hi.
Proof.
  induction f as [|f IH]; intros bel bel' t lo hi H; cbn [gbs]; [reflexivity |].
  destruct (Nat.ltb lo hi); [| reflexivity]. rewrite nth_error_map.
  destruct (nth_error t (Nat.div2 (lo + hi))) as [x|]; cbn [option_map]; [| reflexivity].
  rewrite H. destruct (bel x); apply IH; exact H.
Qed.

Lemma first_below_erase : forall u k x, first_below u (erase k) (erase x) = first_below u k x.
Proof.
  intros u k x. destruct x as [| | | | l | | | | | |]; try reflexivity. rewrite erase_GT.
  destruct l as [|x0 l]; [reflexivity |]. cbn [map first_below]. rewrite !dec_erase. reflexivity.
Qed.

Lemma row_below_erase : forall k x, row_below (erase k) (erase x) = row_below k x.
Proof. intros. unfold row_below. rewrite row_cmp_erase. reflexivity. Qed.

Lemma tabs_eqb_erase : forall x y, tabs_eqb (map erase x) (map erase y) = tabs_eqb x y.
Proof.
  induction x as [|a x IH]; intros [|b y]; try reflexivity. cbn [map tabs_eqb]. rewrite row_cmp_erase.
  destruct (row_cmp a b); [apply IH | reflexivity | reflexivity].
Qed.

Lemma key_is_erase : forall k x, key_is (erase k) (erase x) = key_is k x.
Proof. intros k x. unfold key_is. rewrite !first_below_erase. reflexivity. Qed.

Lemma row_sat_erase : forall (p q : gv -> bool), (forall x, p (erase x) = q x) ->
  forall t i, row_sat p (map erase t) i = row_sat q t i.
Proof. intros p q H t i. unfold row_sat. rewrite nth_error_map. destruct (nth_error t i); [apply H | reflexivity]. Qed.

Section LkExt.
  Variables f g : nat -> bool.
  Hypothesis E : forall i, f i = g i.
  Lemma lk_halve_ext : forall d lo n, lk_halve d f lo n = lk_halve d g lo n.
  Proof. induction d as [|d IH]; intros lo n; [reflexivity |]. cbn [lk_halve]. rewrite E, IH. reflexivity. Qed.
  Lemma lk_search_ext : forall d lo hi, lk_search d f lo hi = lk_search d g lo hi.
  Proof. induction d as [|d IH]; intros lo hi; [reflexivity |]. cbn [lk_search]. rewrite E, !IH. reflexivity. Qed.
  Lemma lk_first_ext : forall len, lk_first f len = lk_first g len.
  Proof. intros len. unfold lk_first. rewrite lk_halve_ext, E. reflexivity. Qed.
  Lemma lk_run_ext : forall d len a c, lk_run d f len a c = lk_run d g len a c.
  Proof.
    induction d as [|d IH]; intros len a c; cbn [lk_run]; rewrite E; [rewrite lk_halve_ext | rewrite IH]; reflexivity.
  Qed.
End LkExt.

Lemma lookup_first_erase : forall k t, lookup_first (erase k) (map erase t) = lookup_first k t.
Proof.
  intros k t. pose proof (row_sat_erase _ _ (first_below_erase false k) t) as E. unfold lookup_first. cbn zeta. rewrite length_map.
  rewrite <- (lk_search_ext _ _ E), <- (lk_first_ext _ _ E). destruct k; reflexivity.
Qed.

Lemma lookup_erase : forall k t, lookup_rows (erase k) (map erase t) = map erase (lookup_rows k t).
Proof.
  intros k t. unfold lookup_rows, lookup_count. cbn zeta.
  pose proof (row_sat_erase _ _ (key_is_erase k) t) as E.
  rewrite lookup_first_erase, E, (lk_run_ext _ _ E), length_map, skipn_map, firstn_map. reflexivity.
Qed.

Lemma tab_rows_erase : forall g, tab_rows (erase g) = option_map (map erase) (tab_rows g).
Proof. intros g. destruct g; try (rewrite erase_GA || rewrite erase_GRef); reflexivity. Qed.

Lemma render_erase : forall args ps, render (map erase args) ps = render args ps.
Proof.
  intros args ps. induction ps as [|p ps IH]; [reflexivity |]. cbn [render]. rewrite IH.
  assert (E : piece (map erase args) p = piece args p).
  { destruct p; cbn [piece]; try reflexivity; rewrite nth_error_map;
      destruct (nth_error args a) as [g|]; try reflexivity; destruct g; reflexivity. }
  rewrite E. reflexivity.
Qed.

(** [PGroupFold]'s parts see no location. *)
Lemma grow_eqb_erase : forall a b, grow_eqb (erase a) (erase b) = grow_eqb a b.
Proof.
  intros a b. destruct a; ers; try reflexivity; destruct b; ers; try reflexivity.
  cbn [grow_eqb]. rewrite !decs_erase. reflexivity.
Qed.

Lemma ggstep_erase : forall p acc, ggstep (erase p) (map erase acc) = map erase (ggstep p acc).
Proof.
  intros p acc. destruct p as [| | | | l | | | | | | n l]; ers; try reflexivity.
  destruct l as [|k [|v [|w l]]]; ers; try reflexivity.
  destruct acc as [|g rest]; ers; [reflexivity |].
  destruct g as [| | | | l | | | | | | n l]; ers; try reflexivity.
  destruct l as [|k' [|x [|y l]]]; ers; try reflexivity;
    destruct x as [| | | | l0 | | | | | | n l0]; ers; try reflexivity.
  unfold ggstep. rewrite grow_eqb_erase. destruct (grow_eqb k' k); ers; reflexivity.
Qed.

Lemma ggroup_erase : forall L, ggroup (map erase L) = map erase (ggroup L).
Proof.
  unfold ggroup. induction L as [|x L IH]; [reflexivity |]. cbn [map fold_right]. rewrite IH. apply ggstep_erase.
Qed.

Lemma growg_erase : forall g, growg (erase g) = erase (growg g).
Proof.
  intros g. destruct g as [| | | | l | | | | | | n l]; ers; try reflexivity.
  destruct l as [|k [|v [|w l]]]; ers; try reflexivity;
    destruct k as [| | | | K | | | | | | n K]; ers; try reflexivity.
  cbn [growg]. rewrite erase_GT, map_app. reflexivity.
Qed.

Lemma kdec1_erase : forall l, forallb kdec1 (map erase l) = forallb kdec1 l.
Proof.
  induction l as [|p l IH]; [reflexivity |]. cbn [map forallb]. rewrite IH. f_equal.
  destruct p as [| | | | l' | | | | | | n l']; ers; try reflexivity.
  destruct l' as [|k [|v [|w l']]]; ers; try reflexivity;
    destruct k as [| | | | K | | | | | | n K]; ers; try reflexivity;
    destruct K as [|x [|y K]]; ers; try reflexivity. cbn [kdec1]. rewrite dec_erase. reflexivity.
Qed.

Lemma cfold_erase : forall c z vs, cfold c z (map erase vs) = cfold c z vs.
Proof.
  intros c z. induction vs as [|v vs IH]; [reflexivity |]. cbn [map cfold]. rewrite IH.
  destruct (cfold c z vs) as [a|]; [| reflexivity]. unfold pgf_step, decs. cbn [map]. rewrite dec_erase. reflexivity.
Qed.

Lemma cfold_refree : forall c z vs a, cfold c z vs = Some a -> refree a = true.
Proof.
  intros c z. induction vs as [|v vs IH]; intros a H; cbn [cfold] in H; [exact (enc_refree _ _ H) |].
  destruct (cfold c z vs) as [b|]; [| discriminate]. unfold pgf_step in H.
  destruct (decs [v; b]) as [ws|]; [| discriminate]. destruct (teval ws c) as [r|]; [| discriminate].
  exact (enc_refree _ _ H).
Qed.

Lemma grefold_erase : forall c z r, grefold c z (erase r) = erase (grefold c z r).
Proof.
  intros c z r. destruct r as [| | | | l | | | | | | n l]; ers; try reflexivity.
  destruct l as [|k [|x [|y l]]]; ers; try reflexivity;
    destruct x as [| | | | | | | l0 | | |]; ers; try reflexivity.
  cbn [grefold]. rewrite cfold_erase. destruct (cfold c z l0) as [a|] eqn:E; ers; [| reflexivity].
  rewrite (erase_refree a (cfold_refree _ _ _ _ E)). reflexivity.
Qed.

(** [PGroupFoldT]'s parts see no location either. *)
Lemma gfold_sem_erase : forall c z l, gfold_sem c z (map erase l) = option_map erase (gfold_sem c z l).
Proof.
  intros c z l. unfold gfold_sem. cbv zeta.
  rewrite (sort_dedup_erase pair_cmp pair_cmp_erase), kdec1_erase.
  destruct (forallb kdec1 (sort_dedup pair_cmp l)); [| reflexivity].
  rewrite ggroup_erase, map_map.
  replace (map (fun x => growg (erase x)) (ggroup (sort_dedup pair_cmp l)))
    with (map erase (map growg (ggroup (sort_dedup pair_cmp l))))
    by (rewrite map_map; apply map_ext; intros x; symmetry; apply growg_erase).
  rewrite (sort_dedup_erase row_cmp row_cmp_erase), map_map. ers. rewrite map_map. f_equal. f_equal.
  apply map_ext. intros x. apply grefold_erase.
Qed.

Lemma tpair_erase : forall n kc v1 v2 r, tpair n kc v1 v2 (erase r) = option_map erase (tpair n kc v1 v2 r).
Proof.
  intros n kc v1 v2 r. destruct r as [| | | | l | | | | | | m l]; ers; try reflexivity.
  cbn [tpair]. rewrite length_map, !nth_error_map.
  destruct (Nat.eqb (length l) n); [| reflexivity].
  destruct (nth_error l kc); [| reflexivity]. destruct (nth_error l v1); [| reflexivity].
  destruct (nth_error l v2); [| reflexivity]. cbn [option_map]. ers. reflexivity.
Qed.

Lemma tpairs_erase : forall n kc v1 v2 t, tpairs n kc v1 v2 (map erase t) = option_map (map erase) (tpairs n kc v1 v2 t).
Proof.
  intros n kc v1 v2 t. unfold tpairs. induction t as [|r t IH]; [reflexivity |].
  cbn [map all_some]. rewrite tpair_erase, IH.
  destruct (tpair n kc v1 v2 r) as [p|]; cbn [option_map]; [| reflexivity].
  destruct (all_some (map (tpair n kc v1 v2) t)); cbn [option_map map]; reflexivity.
Qed.


(** [PClosure]'s parts see no location. *)
Lemma cl_adj_erase : forall E y, cl_adj (map erase E) (erase y) = map erase (cl_adj E y).
Proof.
  intros E y. unfold cl_adj. induction E as [|e E IH]; [reflexivity |].
  cbn [map flat_map]. rewrite IH, map_app. f_equal.
  destruct e as [| | | | l | | | | | | n l]; ers; try reflexivity.
  destruct l as [|a [|b [|c l]]]; ers; try reflexivity.
  rewrite !dec_erase. destruct (dec a), (dec y); try reflexivity. destruct (value_eqb _ _); reflexivity.
Qed.

Lemma cl_join_erase : forall E del, cl_join (map erase E) (map erase del) = map erase (cl_join E del).
Proof.
  intros E del. unfold cl_join. induction del as [|d del IH]; [reflexivity |].
  cbn [map flat_map]. rewrite IH, map_app. f_equal.
  destruct d as [| | | | l | | | | | | n l]; ers; try reflexivity.
  destruct l as [|k [|y [|c l]]]; ers; try reflexivity.
  fold (cl_adj (map erase E) (erase y)). fold (cl_adj E y).
  rewrite cl_adj_erase, !map_map. apply map_ext. intros z. rewrite erase_GT. reflexivity.
Qed.

Lemma cl_pair_erase : forall l, forallb cl_pair (map erase l) = forallb cl_pair l.
Proof.
  induction l as [|x l IH]; [reflexivity |]. cbn [map forallb]. rewrite IH. f_equal.
  destruct x as [| | | | l' | | | | | | n l']; ers; try reflexivity. destruct l' as [|a [|b [|c l']]]; reflexivity.
Qed.

Lemma cl_edges_ok_erase : forall E, cl_edges_ok (map erase E) = cl_edges_ok E.
Proof.
  intros E. unfold cl_edges_ok. rewrite length_map, (gsorted_erase row_cmp row_cmp_erase). f_equal. f_equal.
  induction E as [|x l IH]; [reflexivity |]. cbn [map forallb]. rewrite IH. f_equal.
  destruct x as [| | | | l' | | | | | | n l']; ers; try reflexivity.
  destruct l' as [|a [|b [|c l']]]; ers; try reflexivity. cbn [cl_dpair]. rewrite !dec_erase. reflexivity.
Qed.

Lemma cl_go_erase : forall E n tab del,
  cl_go (map erase E) n (map erase tab) (map erase del) = option_map (map erase) (cl_go E n tab del).
Proof.
  intros E n. induction n as [|n IH]; intros tab del; [reflexivity |]. cbn [cl_go].
  rewrite length_map, cl_pair_erase. destruct (_ && _); [| reflexivity].
  rewrite cl_join_erase, (sort_dedup_erase row_cmp row_cmp_erase), (gminus_erase row_cmp row_cmp_erase).
  destruct (gminus row_cmp (sort_dedup row_cmp (cl_join E del)) tab) as [|x r]; cbn [map].
  - destruct n; reflexivity.
  - change (erase x :: map erase r) with (map erase (x :: r)).
    rewrite (gmerge_erase row_cmp row_cmp_erase). apply IH.
Qed.

Lemma prim_sem_erase : forall p vs, prim_sem p (map erase vs) = option_map erase (prim_sem p vs).
Proof.
  intros p vs. destruct p.
  - (* PUn *) destruct vs as [|a [|b vs]]; try reflexivity. cbn [map prim_sem]. rewrite dec_erase.
    destruct (dec a) as [x|]; [| reflexivity]. destruct (eval_unop o x) as [r|]; [| reflexivity].
    destruct (enc r) as [g|] eqn:E; [| reflexivity]. cbn. rewrite (erase_refree g (enc_refree _ _ E)). reflexivity.
  - (* PBin *) destruct vs as [|a [|b [|c vs]]]; try reflexivity. cbn [map prim_sem]. rewrite !dec_erase.
    destruct (dec a) as [x|]; [| reflexivity]. destruct (dec b) as [y|]; [| reflexivity].
    destruct (eval_binop o x y) as [r|]; [| reflexivity].
    destruct (enc r) as [g|] eqn:E; [| reflexivity]. cbn. rewrite (erase_refree g (enc_refree _ _ E)). reflexivity.
  - (* PCmp *) destruct vs as [|a [|b [|c vs]]]; try reflexivity. cbn [map prim_sem]. rewrite !dec_erase.
    destruct (dec a); [| reflexivity]. destruct (dec b); reflexivity.
  - (* PSortRows *) destruct vs as [|a [|b vs]]; try reflexivity; destruct a; try reflexivity.
    ers. cbn [map prim_sem option_map]. rewrite (sort_dedup_erase row_cmp row_cmp_erase). ers. reflexivity.
  - (* PSortPairs *) destruct vs as [|a [|b vs]]; try reflexivity; destruct a; try reflexivity.
    ers. cbn [map prim_sem option_map]. rewrite (sort_dedup_erase pair_cmp pair_cmp_erase). ers. reflexivity.
  - (* PMergeRows *) destruct vs as [|a [|b [|c vs]]]; try reflexivity; destruct a; try reflexivity; destruct b; try reflexivity.
    ers. cbn [map prim_sem option_map]. rewrite (gmerge_erase row_cmp row_cmp_erase). ers. reflexivity.
  - (* PMinusRows *) destruct vs as [|a [|b [|c vs]]]; try reflexivity; destruct a; try reflexivity; destruct b; try reflexivity.
    ers. cbn [map prim_sem option_map]. rewrite (gminus_erase row_cmp row_cmp_erase). ers. reflexivity.
  - (* PRowEq *) destruct vs as [|a [|b [|c vs]]]; try reflexivity; destruct a; try reflexivity; destruct b; try reflexivity.
    ers. cbn [map prim_sem]. rewrite !decs_erase. destruct (decs l); [| reflexivity]. destruct (decs l0); reflexivity.
  - (* PArr *) destruct vs as [|a [|b vs]]; try reflexivity; destruct a; try reflexivity; ers; reflexivity.
  - (* PToList *) destruct vs as [|a [|b vs]]; try reflexivity; destruct a; try reflexivity; ers; reflexivity.
  - (* PLen *) destruct vs as [|a [|b vs]]; try reflexivity; destruct a; try reflexivity; ers; cbn [map prim_sem];
      rewrite length_map; destruct (in_range (Z.of_nat (length l))); reflexivity.
  - (* PGet *) destruct vs as [|a [|b [|c vs]]]; try reflexivity; destruct a; try reflexivity; destruct b; try reflexivity;
      ers; cbn [map prim_sem]; match goal with |- context [Z.leb 0 ?i] => destruct (Z.leb 0 i) end; try rewrite nth_error_map; reflexivity.
  - (* PRowEnc *) destruct vs as [|a [|b vs]]; try reflexivity; destruct a; try reflexivity.
    ers. cbn [map prim_sem]. rewrite raws_erase. destruct (raws l) as [vs'|]; [| reflexivity].
    destruct (row_enc ts vs') as [gs|] eqn:E; [| reflexivity]. cbn [option_map]. rewrite erase_GT, (map_erase_refree gs (row_enc_refree _ _ _ E)).
    reflexivity.
  - (* PRowDec *) destruct vs as [|a [|b vs]]; try reflexivity; destruct a; try reflexivity.
    ers. cbn [map prim_sem]. rewrite row_dec_erase. destruct (row_dec ts l) as [vs'|]; [| reflexivity].
    cbn [option_map]. rewrite erase_GL, (map_erase_refree _ (refree_GRaw_list vs')). reflexivity.
  - (* PInsRows *) destruct vs as [|a [|b [|c vs]]]; try reflexivity; destruct a; try reflexivity; destruct b; try reflexivity;
      ers; cbn [map prim_sem]; rewrite ins_cond_erase;
      (destruct (gsorted row_cmp l0 && forallb (fun x => negb (gmem row_cmp x l)) l0); [| reflexivity]);
      cbn [option_map]; rewrite (gmerge_erase row_cmp row_cmp_erase); ers; reflexivity.
  - (* PRowCmp *) destruct vs as [|a [|b [|c vs]]]; try reflexivity; destruct a; try reflexivity; destruct b; try reflexivity.
    ers. cbn [map prim_sem]. rewrite !decs_erase. destruct (decs l); [| reflexivity]. destruct (decs l0); reflexivity.
  - (* PBsearch *) destruct vs as [|a [|b [|c vs]]]; [reflexivity | reflexivity | | reflexivity].
    cbn [map]. rewrite !prim_bsearch, tab_rows_erase.
    destruct (tab_rows a) as [t|]; [| reflexivity]. cbn [option_map].
    rewrite length_map, (gbs_erase _ _ _ _ _ _ (first_below_erase _ b)). unfold bs_result. destruct (gbs _ _ _ _ _); [destruct (in_range _) |]; reflexivity.
  - (* PRBsearch *) destruct vs as [|a [|b [|c vs]]]; [reflexivity | reflexivity | | reflexivity].
    cbn [map]. rewrite !prim_rbsearch, tab_rows_erase.
    destruct (tab_rows a) as [t|]; [| reflexivity]. cbn [option_map].
    rewrite length_map, (gbs_erase _ _ _ _ _ _ (row_below_erase b)). unfold bs_result. destruct (gbs _ _ _ _ _); [destruct (in_range _) |]; reflexivity.
  - (* PTabEq *) destruct vs as [|a [|b [|c vs]]]; [reflexivity | reflexivity | | reflexivity].
    cbn [map prim_sem]. rewrite !tab_rows_erase.
    destruct (tab_rows a) as [x|]; [| reflexivity]. destruct (tab_rows b) as [y|]; [| reflexivity].
    cbn [option_map]. rewrite tabs_eqb_erase. reflexivity.
  - (* PLookup *) destruct vs as [|a [|b [|c vs]]]; [reflexivity | reflexivity | | reflexivity].
    cbn [map]. rewrite !prim_lookup, tab_rows_erase.
    destruct (tab_rows a) as [t|]; [| reflexivity]. cbn [option_map]. rewrite length_map.
    destruct (in_range _); [| reflexivity]. cbn [option_map]. rewrite erase_GA, lookup_erase. reflexivity.
  - (* PArith *) cbn [prim_sem]. rewrite decs_erase. destruct (decs vs) as [ws|]; [| reflexivity].
    destruct (teval ws t) as [r|]; [| reflexivity]. destruct (enc r) as [g|] eqn:E; [| reflexivity].
    cbn [option_map]. rewrite (erase_refree g (enc_refree _ _ E)). reflexivity.
  - (* PAppend *) destruct vs as [|a args]; [reflexivity |]. destruct a; try reflexivity.
    cbn [map erase prim_sem]. rewrite render_erase. destruct (render args ps); reflexivity.
  - (* PGroupFold *) destruct vs as [|a [|b vs]]; try reflexivity; destruct a; try reflexivity.
    ers. cbn [prim_sem]. rewrite (sort_dedup_erase pair_cmp pair_cmp_erase), kdec1_erase.
    destruct (forallb kdec1 (sort_dedup pair_cmp l)); [| reflexivity].
    rewrite ggroup_erase, map_map.
    replace (map (fun x => growg (erase x)) (ggroup (sort_dedup pair_cmp l)))
      with (map erase (map growg (ggroup (sort_dedup pair_cmp l))))
      by (rewrite map_map; apply map_ext; intros x; symmetry; apply growg_erase).
    rewrite (sort_dedup_erase row_cmp row_cmp_erase), map_map. ers. rewrite map_map. f_equal. f_equal.
    apply map_ext. intros x. apply grefold_erase.
  - (* PGroupFoldT *) destruct vs as [|a [|b vs]]; try reflexivity.
    cbn [map prim_sem]. rewrite tab_rows_erase. destruct (tab_rows a) as [t|]; [| reflexivity]. cbn [option_map].
    rewrite length_map. destruct (in_range _); [| reflexivity].
    rewrite tpairs_erase. destruct (tpairs _ _ _ _ t) as [l|]; [| reflexivity]. cbn [option_map].
    apply gfold_sem_erase.
  - (* PClosure *) destruct vs as [|a [|b [|c [|d [|e vs]]]]]; try reflexivity.
    2: { cbn [map]. destruct d; reflexivity. }
    destruct d as [| | n | | | | | | | | ]; ers; try reflexivity.
    cbn [prim_sem]. rewrite !tab_rows_erase.
    destruct (tab_rows a) as [tab|]; [| reflexivity]. destruct (tab_rows b) as [del|]; [| reflexivity].
    destruct (tab_rows c) as [E|]; [| reflexivity]. cbn [option_map].
    rewrite cl_edges_ok_erase. destruct (cl_edges_ok E); [| reflexivity].
    rewrite cl_go_erase. destruct (cl_go E (Z.to_nat n) tab del); cbn [option_map]; [rewrite erase_GA |]; reflexivity.
Qed.

(** ** Evaluation does not see locations *)

Section GeInd.
  Variable P : ge -> Prop.
  Hypotheses (HVar : forall i, P (XVar i)) (HGlob : forall i, P (XGlob i)) (HConst : forall c, P (XConst c))
    (HLet : forall a b, P a -> P b -> P (XLet a b)) (HWith : forall es b, Forall P es -> P b -> P (XWith es b))
    (HIf : forall c a b, P c -> P a -> P b -> P (XIf c a b)) (HTup : forall es, Forall P es -> P (XTup es))
    (HProj : forall n i a, P a -> P (XProj n i a)) (HInl : forall a, P a -> P (XInl a)) (HInr : forall a, P a -> P (XInr a))
    (HCase : forall a l r, P a -> P l -> P r -> P (XCase a l r)) (HNil : P XNil)
    (HCons : forall h t, P h -> P t -> P (XCons h t))
    (HFold : forall l i b, P l -> P i -> P b -> P (XFoldR l i b))
    (HRange : forall lo hi i b, P lo -> P hi -> P i -> P b -> P (XRange lo hi i b))
    (HWhile : forall n s c b, P n -> P s -> P c -> P b -> P (XWhile n s c b))
    (HGLet : forall a b, P a -> P b -> P (XGLet a b)) (HMatch : forall l n c, P l -> P n -> P c -> P (XMatchL l n c))
    (HPrim : forall p es, Forall P es -> P (XPrim p es)) (HBail : P XBail).

  Fixpoint ge_ind' (e : ge) : P e :=
    let fix go (l : list ge) : Forall P l :=
      match l with [] => Forall_nil P | x :: r => Forall_cons x (ge_ind' x) (go r) end in
    match e with
    | XVar i => HVar i | XGlob i => HGlob i | XConst c => HConst c
    | XLet a b => HLet a b (ge_ind' a) (ge_ind' b)
    | XWith es b => HWith es b (go es) (ge_ind' b)
    | XIf c a b => HIf c a b (ge_ind' c) (ge_ind' a) (ge_ind' b)
    | XTup es => HTup es (go es)
    | XProj n i a => HProj n i a (ge_ind' a)
    | XInl a => HInl a (ge_ind' a) | XInr a => HInr a (ge_ind' a)
    | XCase a l r => HCase a l r (ge_ind' a) (ge_ind' l) (ge_ind' r)
    | XNil => HNil
    | XCons h t => HCons h t (ge_ind' h) (ge_ind' t)
    | XFoldR l i b => HFold l i b (ge_ind' l) (ge_ind' i) (ge_ind' b)
    | XRange lo hi i b => HRange lo hi i b (ge_ind' lo) (ge_ind' hi) (ge_ind' i) (ge_ind' b)
    | XWhile n s c b => HWhile n s c b (ge_ind' n) (ge_ind' s) (ge_ind' c) (ge_ind' b)
    | XGLet a b => HGLet a b (ge_ind' a) (ge_ind' b)
    | XMatchL l n c => HMatch l n c (ge_ind' l) (ge_ind' n) (ge_ind' c)
    | XPrim p es => HPrim p es (go es)
    | XBail => HBail
    end.
End GeInd.

Lemma refree_ge_es : forall l,
  (fix es (l : list ge) : bool := match l with [] => true | x :: r => refree_ge x && es r end) l = forallb refree_ge l.
Proof. induction l as [|x l IH]; [reflexivity |]. cbn. rewrite IH. reflexivity. Qed.

Definition sim (e : ge) : Prop :=
  forall G rho, refree_ge e = true -> geval (map erase G) (map erase rho) e = option_map erase (geval G rho e).

Lemma gevals_erase : forall es, Forall sim es -> forallb refree_ge es = true ->
  forall G rho, gevals (map erase G) (map erase rho) es = option_map (map erase) (gevals G rho es).
Proof.
  intros es F. induction F as [| e es He F IH]; intros Hr G rho; [reflexivity |].
  cbn in Hr. apply andb_true_iff in Hr as [H1 H2]. cbn [gevals]. rewrite (He G rho H1), (IH H2 G rho).
  destruct (geval G rho e); [| reflexivity]. destruct (gevals G rho es); reflexivity.
Qed.

Lemma erase_GB : forall v b, erase v = GB b <-> v = GB b.
Proof. intros v b0; destruct v; cbn; split; intros H; try discriminate; auto. Qed.

Lemma erase_GI : forall v n, erase v = GI n <-> v = GI n.
Proof. intros v n0; destruct v; cbn; split; intros H; try discriminate; auto. Qed.

Lemma geval_erase : forall e, sim e.
Proof.
  intros e. induction e using ge_ind'; intros G rho Hr; cbn [refree_ge] in Hr;
    rewrite ?refree_ge_es in Hr; repeat rewrite andb_true_iff in Hr.
  - cbn [geval]. apply nth_error_map.
  - cbn [geval]. apply nth_error_map.
  - cbn [geval option_map]. rewrite (erase_refree c Hr). reflexivity.
  - rewrite !geval_let, (IHe1 G rho (proj1 Hr)). destruct (geval G rho e1) as [v|]; [| reflexivity].
    cbn [option_map]. exact (IHe2 G (v :: rho) (proj2 Hr)).
  - destruct Hr as [Hes Hb]. rewrite !geval_with, (gevals_erase es H Hes G rho).
    destruct (gevals G rho es) as [vs|]; [| reflexivity]. cbn [option_map]. exact (IHe G vs Hb).
  - destruct Hr as [[Hc Ha] Hb]. rewrite !geval_if, (IHe1 G rho Hc).
    destruct (geval G rho e1) as [v|]; [| reflexivity]. cbn [option_map].
    destruct v as [| [|] | | | | | | | | | ]; cbn [erase]; try reflexivity.
    + exact (IHe2 G rho Ha).
    + exact (IHe3 G rho Hb).
  - rewrite !geval_tup, (gevals_erase es H Hr G rho). destruct (gevals G rho es); [| reflexivity].
    cbn [option_map]. rewrite erase_GT. reflexivity.
  - rewrite !geval_proj, (IHe G rho Hr). destruct (geval G rho e) as [v|]; [| reflexivity]. cbn [option_map].
    destruct v as [| | | | l | | | | | | ]; cbn [erase]; try reflexivity.
    rewrite ?erase_es, length_map. destruct (Nat.eqb (length l) n); [apply nth_error_map | reflexivity].
  - cbn [geval]. rewrite (IHe G rho Hr). destruct (geval G rho e); reflexivity.
  - cbn [geval]. rewrite (IHe G rho Hr). destruct (geval G rho e); reflexivity.
  - destruct Hr as [[Ha Hl] Hrr]. cbn [geval]. rewrite (IHe1 G rho Ha).
    destruct (geval G rho e1) as [v|]; [| reflexivity]. cbn [option_map].
    destruct v as [| | | | | a | a | | | | ]; cbn [erase]; try reflexivity.
    + exact (IHe2 G (a :: rho) Hl).
    + exact (IHe3 G (a :: rho) Hrr).
  - reflexivity.
  - destruct Hr as [Hh Ht]. rewrite !geval_cons, (IHe1 G rho Hh), (IHe2 G rho Ht).
    destruct (geval G rho e1) as [x|]; [| reflexivity]. destruct (geval G rho e2) as [v|]; [| reflexivity].
    cbn [option_map]. destruct v as [| | | | | | | l | | | ]; cbn [erase]; try reflexivity.
    all: rewrite ?erase_es; cbn; rewrite ?erase_es; reflexivity.
  - destruct Hr as [[Hl Hi] Hb]. rewrite !geval_foldr, (IHe1 G rho Hl), (IHe2 G rho Hi).
    destruct (geval G rho e1) as [v|]; [| reflexivity]. destruct (geval G rho e2) as [vi|];
      [| destruct v as [| | | | | | | l | | | ]; reflexivity].
    cbn [option_map]. destruct v as [| | | | | | | xs | | | ]; cbn [erase]; try reflexivity.
    rewrite ?erase_es. induction xs as [|x xs IHx]; [reflexivity |].
    cbn [map]. rewrite !foldr_go_cons, IHx. destruct (foldr_go G rho e3 vi xs) as [acc|]; [| reflexivity].
    cbn [option_map]. exact (IHe3 G (x :: acc :: rho) Hb).
  - destruct Hr as [[[Hlo Hhi] Hi] Hb]. rewrite !geval_range, (IHe1 G rho Hlo), (IHe2 G rho Hhi), (IHe3 G rho Hi).
    destruct (geval G rho e1) as [vl|]; [| reflexivity].
    destruct (geval G rho e2) as [vh|]; [| destruct vl; reflexivity].
    destruct (geval G rho e3) as [vi|]; [| destruct vl; destruct vh; reflexivity].
    cbn [option_map]. destruct vl; cbn [erase]; try reflexivity. destruct vh; cbn [erase]; try reflexivity.
    induction (Z.to_nat (n0 - n)) as [|k IHk]; [reflexivity |].
    cbn [range_go]. fold (range_go (map erase G) (map erase rho) e4 n0 (erase vi) k).
    fold (range_go G rho e4 n0 vi k). rewrite IHk.
    destruct (range_go G rho e4 n0 vi k) as [acc|]; [| reflexivity]. cbn [option_map].
    exact (IHe4 G (GI (n0 - Z.of_nat (S k)) :: acc :: rho) Hb).
  - destruct Hr as [[[Hn Hs] Hc] Hb]. rewrite !geval_while, (IHe1 G rho Hn), (IHe2 G rho Hs).
    destruct (geval G rho e1) as [vn|]; [| reflexivity].
    destruct (geval G rho e2) as [s0|]; [| destruct vn; reflexivity].
    cbn [option_map]. destruct vn; cbn [erase]; try reflexivity.
    generalize (Z.to_nat n). intros k. revert s0. induction k as [|k IHk]; intros s0; [reflexivity |].
    cbn [while_go]. fold (while_go (map erase G) (map erase rho) e3 e4 k). fold (while_go G rho e3 e4 k).
    change (erase s0 :: map erase rho) with (map erase (s0 :: rho)).
    rewrite (IHe3 G (s0 :: rho) Hc). destruct (geval G (s0 :: rho) e3) as [c|]; [| reflexivity]. cbn [option_map].
    destruct c as [| [|] | | | | | | | | | ]; cbn [erase]; try reflexivity.
    rewrite (IHe4 G (s0 :: rho) Hb). destruct (geval G (s0 :: rho) e4) as [s1|]; [| reflexivity]. cbn [option_map].
    exact (IHk s1).
  - destruct Hr as [Ha Hb]. cbn [geval]. rewrite (IHe1 G rho Ha). destruct (geval G rho e1) as [v|]; [| reflexivity].
    cbn [option_map]. rewrite <- (IHe2 (G ++ [v]) rho Hb), map_app. reflexivity.
  - destruct Hr as [[Hl Hn] Hc]. rewrite !geval_matchl, (IHe1 G rho Hl).
    destruct (geval G rho e1) as [v|]; [| reflexivity]. cbn [option_map].
    destruct v as [| | | | | | | l | | | ]; cbn [erase]; try reflexivity. rewrite ?erase_es.
    destruct l as [|h t]; cbn [map].
    + exact (IHe2 G rho Hn).
    + rewrite <- (IHe3 G (h :: GL t :: rho) Hc). cbn [map erase]. rewrite ?erase_es. reflexivity.
  - rewrite !geval_prim, (gevals_erase es H Hr G rho). destruct (gevals G rho es) as [vs|]; [| reflexivity].
    cbn [option_map]. apply prim_sem_erase.
  - reflexivity.
Qed.

Lemma run_defs_erase : forall ds G G', forallb refree_ge ds = true -> run_defs G ds = Some G' ->
  run_defs (map erase G) ds = Some (map erase G').
Proof.
  induction ds as [|d ds IH]; intros G G' Hr H; cbn in H |- *; [injection H as <-; reflexivity |].
  cbn in Hr. apply andb_true_iff in Hr as [H1 H2].
  destruct (geval G [] d) as [v|] eqn:Ev; [| discriminate].
  pose proof (geval_erase d G [] H1) as E. cbn [map] in E. rewrite E, Ev. cbn [option_map]. replace (map erase G ++ [erase v]) with (map erase (G ++ [v])) by (rewrite map_app; reflexivity). exact (IH _ _ H2 H).
Qed.

Lemma run_prog_erase : forall p ins v, refree_prog p = true -> run_prog p ins = Some v ->
  run_prog p (map erase ins) = Some (erase v).
Proof.
  intros p ins v Hr H. unfold refree_prog in Hr. apply andb_true_iff in Hr as [Hd Hm].
  unfold run_prog in *. destruct (run_defs ins (gp_defs p)) as [G|] eqn:HG; [| discriminate].
  rewrite (run_defs_erase _ _ _ Hd HG). pose proof (geval_erase (gp_main p) G [] Hm) as E. cbn [map] in E. rewrite E, H. reflexivity.
Qed.

(** ** The frame *)

(** Carried tables: table [j] holding [rows_j]. *)
Definition tagged (rows : list (list gv)) : list gv :=
  map (fun jl => GRef (fst jl) (snd jl)) (combine (seq 0 (length rows)) rows).

Lemma nth_tagged : forall rows j l, nth_error rows j = Some l -> nth_error (tagged rows) j = Some (GRef j l).
Proof.
  intros rows j l H. unfold tagged. rewrite nth_error_map.
  rewrite (nth_error_combine' (seq 0 (length rows)) rows j j l); [reflexivity | | exact H].
  apply nth_error_seq'. apply nth_error_Some_length' in H. exact H.
Qed.

Lemma length_tagged : forall rows, length (tagged rows) = length rows.
Proof. intros. unfold tagged. rewrite length_map, length_combine, length_seq. lia. Qed.

(** In a run on carried tables of a program whose table results pass
    [frame_ok], result [j] of the last [k] is a new table or carried table
    [j] itself. *)
Theorem frame_spec : forall p nr k rowins rows res,
  frame_ok p nr k = true -> length rowins = nr -> length rows = k ->
  run_prog p (rowins ++ tagged rows) = Some (GT res) ->
  forall j v, nth_error (skipn (length res - k) res) j = Some v -> (exists l, v = GA l) \/ (exists l, v = GRef j l).
Proof.
  intros p nr k rowins rows res Hf Lr Lk Hr j v Hv.
  unfold frame_ok in Hf. unfold run_prog in Hr.
  set (Gin := rowins ++ tagged rows) in *.
  assert (LGin : length Gin = nr + k) by (unfold Gin; rewrite length_app, length_tagged; lia).
  destruct (run_defs Gin (gp_defs p)) as [G|] eqn:HG; [| discriminate].
  destruct (run_defs_nth _ _ _ HG) as [vals [-> [Lvals Hvals]]].
  destruct (gp_main p) eqn:Em; try discriminate.
  apply andb_true_iff in Hf as [Hk Hall]. apply PeanoNat.Nat.leb_le in Hk.
  rewrite geval_tup in Hr. destruct (gevals (Gin ++ vals) [] es) as [vs|] eqn:Hev; [| discriminate]. injection Hr as <-.
  assert (Lvs : length vs = length es) by apply (gevals_length _ _ _ _ Hev).
  rewrite nth_error_skipn in Hv. rewrite Lvs in Hv.
  assert (Hjk : j < k).
  { pose proof (nth_error_Some_length' _ _ _ Hv) as L. rewrite Lvs in L. lia. }
  destruct (nth_error es (length es - k + j)) as [e|] eqn:He.
  2: { apply nth_error_None in He. pose proof (nth_error_Some_length' _ _ _ Hv). lia. }
  destruct (gevals_nth _ [] es vs _ e Hev He) as [v' [Hv' Ge]]. rewrite Hv in Hv'. injection Hv' as <-.
  assert (Ht : tab_ok nr (nr + k) j (gp_defs p) e = true).
  { rewrite forallb_forall in Hall. apply (Hall (j, e)). apply (nth_error_In _ j).
    apply nth_error_combine'; [apply nth_error_seq'; exact Hjk |]. rewrite nth_error_skipn. exact He. }
  assert (Hc : forall c, c = nr + j -> nth_error (Gin ++ vals) c = Some (GRef j (nth j rows []))).
  { intros c ->. rewrite nth_error_app1 by lia. unfold Gin. rewrite nth_error_app2 by lia.
    replace (nr + j - length rowins) with j by lia. apply nth_tagged. apply nth_error_nth'. lia. }
  destruct e; cbn [tab_ok] in Ht; try discriminate.
  - (* a definition that builds a new table *)
    apply andb_true_iff in Ht as [Hle Hd]. apply PeanoNat.Nat.leb_le in Hle.
    destruct (nth_error (gp_defs p) (i - (nr + k))) as [d|] eqn:Hdi; [| discriminate].
    destruct d; cbn in Hd; try discriminate. destruct p0; cbn in Hd; try discriminate.
    destruct es0 as [|d1 [|d2 r]]; cbn in Hd; try discriminate.
    left. cbn [geval] in Ge. rewrite nth_error_app2 in Ge by lia. rewrite LGin in Ge.
    destruct (Hvals _ _ Hdi) as [w [Hw Gw]]. rewrite Hw in Ge. injection Ge as ->.
    rewrite geval_prim in Gw. cbn [gevals] in Gw. destruct (geval _ [] d1) as [x|]; [| discriminate].
    destruct x; try discriminate. cbn [prim_sem] in Gw. injection Gw as <-. eauto.
  - (* PInsRows on the slot's own carried table *)
    destruct p0; cbn in Ht; try discriminate.
    destruct es0 as [|x1 [|x2 [|x3 r]]]; cbn in Ht; try discriminate; destruct x1; cbn in Ht; try discriminate;
      try (destruct x2; cbn in Ht; try discriminate); try (destruct x3; cbn in Ht; discriminate).
    apply PeanoNat.Nat.eqb_eq in Ht. right.
    rewrite geval_prim in Ge. cbn [gevals geval] in Ge. rewrite (Hc i Ht) in Ge.
    destruct (nth_error (Gin ++ vals) i0) as [x|]; [| discriminate]. destruct x; try discriminate. cbn [prim_sem] in Ge.
    destruct (gsorted row_cmp l && forallb (fun x => negb (gmem row_cmp x (nth j rows []))) l); [| discriminate].
    injection Ge as <-. eauto.
Qed.

(** Decodable rows hold no carried table. *)
Lemma dec_refree : forall g v, dec g = Some v -> refree g = true.
Proof.
  intros g. induction g as [| b | n | s | l IH | a IH | a IH | l IH | l IH | w | rn rl IHr] using gv_ind'; intros v H;
    cbn [dec] in H; try discriminate; try reflexivity.
  - destruct IH as [| a l Ha F]; [discriminate |]. destruct F as [| b l Hb F]; [discriminate |].
    destruct F as [| c l Hc F]; [| discriminate].
    destruct (dec a) as [x|] eqn:Ea; [| discriminate]. destruct (dec b) as [y|] eqn:Eb; [| discriminate].
    cbn. rewrite (Ha x eq_refl), (Hb y eq_refl). reflexivity.
  - destruct (dec a) as [x|] eqn:E; [| discriminate]. exact (IH x eq_refl).
  - destruct (dec a) as [x|] eqn:E; [| discriminate]. exact (IH x eq_refl).
  - cbn [refree]. rewrite refree_es. revert v H. induction IH as [| x l Hx F IHF]; intros v H; [reflexivity |].
    cbn in H |- *. destruct (dec x) as [y|] eqn:Ex; [| discriminate].
    destruct ((fix go (l : list gv) : option value :=
                 match l with [] => Some VNil | h :: t => match dec h, go t with Some x, Some y => Some (VCons x y) | _, _ => None end end) l)
      as [w|] eqn:Ew; [| discriminate].
    rewrite (Hx y eq_refl), (IHF w eq_refl). reflexivity.
Qed.

Lemma row_args_refree : forall g vs, row_args g = Some vs -> refree g = true.
Proof.
  intros [| | | | l | | | | | | n l] vs H; try discriminate. cbn in H |- *. rewrite refree_es.
  revert vs H. unfold decs. induction l as [|x l IH]; intros vs H; [reflexivity |]. cbn in H.
  destruct (dec x) as [y|] eqn:Ex; [| discriminate]. destruct (all_some (map dec l)) as [ys|] eqn:Ey; [| discriminate].
  cbn. rewrite (dec_refree x y Ex), (IH ys eq_refl). reflexivity.
Qed.

Lemma rows_refree : forall gs vss, all_some (map row_args gs) = Some vss -> forallb refree gs = true.
Proof.
  induction gs as [|g gs IH]; intros vss H; [reflexivity |]. cbn in H.
  destruct (row_args g) as [vs|] eqn:Eg; [| discriminate]. destruct (all_some (map row_args gs)) as [vss'|] eqn:E; [| discriminate].
  cbn. rewrite (row_args_refree g vs Eg), (IH vss' eq_refl). reflexivity.
Qed.

Lemma unrows_erase : forall g, unrows (erase g) = unrows g.
Proof.
  intros [| | | | | | | l | | | ]; try reflexivity. rewrite erase_GL. unfold unrows. rewrite map_map.
  induction l as [|x l IH]; [reflexivity |]. cbn [map all_some]. rewrite IH.
  destruct x as [| | | | | | | m | | | ]; cbn [erase]; try reflexivity. rewrite erase_es, raws_erase. reflexivity.
Qed.

Lemma raw_rows_refree : forall rows, erase (raw_rows rows) = raw_rows rows.
Proof.
  intros rows. apply erase_refree. unfold raw_rows. cbn [refree]. rewrite refree_es.
  induction rows as [|vs rows IH]; [reflexivity |]. cbn [map forallb]. rewrite IH, andb_true_r.
  cbn [refree]. rewrite refree_es. apply refree_GRaw_list.
Qed.

(** ** The in-place step *)

Lemma genh_b_rels : forall use_ins fuel p g, genh_b use_ins fuel p = Some g ->
  gk_rels g = rsort (map rname (decls p)) /\ rstrict (rsort (map rname (decls p))) = true /\ gk_states g = states_of p.
Proof.
  intros use_ins fuel p g Hg. unfold genh_b in Hg.
  destruct (wf_prog p && rstrict (rsort (map rname (decls p))) && Nat.ltb 0 fuel) eqn:Hok; [| discriminate].
  cbn [negb] in Hg. apply andb_true_iff in Hok as [Hok _]. apply andb_true_iff in Hok as [_ Hrs].
  destruct (all_some (map (fun r => option_map (fun ts => (r, ts)) (cols (decls p) r)) (rsort (map rname (decls p)))))
    as [tys|] eqn:Htys; [| discriminate]. cbn [obind] in Hg.
  match type of Hg with context [all_some (map (lookup tys) ?st)] =>
    destruct (all_some (map (lookup tys) st)) as [stys|]; [| discriminate] end. cbn [obind] in Hg.
  match type of Hg with context [all_some ?l] =>
    match l with map (lookup _) _ => destruct (all_some l) as [sins|]; [| discriminate] end end.
  cbn [obind] in Hg.
  match type of Hg with context [cg_strata ?f ?s0 ?ss] => destruct (cg_strata f s0 ss) as [s1|]; [| discriminate] end.
  cbn [obind] in Hg.
  match type of Hg with context [cgh_next_b ?u ?C ?rs ?hs ?s ?a] => destruct (cgh_next_b u C rs hs s a) as [[s2 nexts]|]; [| discriminate] end.
  cbn [obind] in Hg.
  match type of Hg with context [all_some ?l] => destruct (all_some l) as [outt|]; [| discriminate] end.
  cbn [obind] in Hg. injection Hg as <-. auto.
Qed.

Lemma genh_rels : forall fuel p g, genh fuel p = Some g ->
  gk_rels g = rsort (map rname (decls p)) /\ rstrict (rsort (map rname (decls p))) = true /\ gk_states g = states_of p.
Proof. exact (genh_b_rels true). Qed.

Theorem genh_b_inplace_spec : forall use_ins fuel p g rows s inputs tabs' a dl outs,
  genh_checked_b use_ins fuel p = Some g -> crep p (map GA rows) s ->
  genc_tick g (tagged rows) inputs = Some (tabs', a, dl, outs) ->
  exists s', tick fuel p s inputs = Some (s', outs) /\ crep p (map erase tabs') s' /\ a = fresh s' s /\ dl = fresh s s' /\
    forall j t, nth_error tabs' j = Some t -> (exists l, t = GA l) \/ (exists l, t = GRef j l).
Proof.
  intros use_ins fuel p g rows s inputs tabs' a dl outs Hg Hc Ht.
  unfold genh_checked_b in Hg. destruct (genh_b use_ins fuel p) as [g'|] eqn:Hh; [| discriminate].
  destruct (refree_prog (gk_step g') && frame_ok (gk_step g') (length (gk_rels g')) (length (gk_states g'))) eqn:Hok;
    [| discriminate]. injection Hg as ->. apply andb_true_iff in Hok as [Hrf Hfr].
  (* the carried rows are rows, which hold no carried table *)
  assert (Rrows : forall j l, nth_error rows j = Some l -> map erase l = l).
  { intros j l Hj. destruct Hc as [Lc [_ [_ Hst]]].
    assert (Hjk : j < length (states_of p)) by (rewrite <- Lc, length_map; eapply nth_error_Some_length'; eauto).
    destruct (nth_error (states_of p) j) as [r|] eqn:Hr; [| apply nth_error_None in Hr; lia].
    destruct (Hst j r Hr) as [gs [ts [Hgs [_ [Hrows _]]]]]. rewrite nth_error_map, Hj in Hgs. injection Hgs as <-.
    exact (map_erase_refree l (rows_refree l _ Hrows)). }
  assert (Etag : map erase (tagged rows) = map GA rows).
  { unfold tagged. rewrite map_map. apply nth_error_ext. intros j. rewrite !nth_error_map.
    destruct (nth_error rows j) as [l|] eqn:Hj.
    - rewrite (nth_error_combine' (seq 0 (length rows)) rows j j l); [| | exact Hj].
      + cbn [option_map fst snd]. rewrite erase_GRef, (Rrows j l Hj). reflexivity.
      + apply nth_error_seq'. eapply nth_error_Some_length'; eauto.
    - destruct (nth_error (combine (seq 0 (length rows)) rows) j) eqn:E; [| reflexivity].
      exfalso. apply nth_error_None in Hj. apply nth_error_Some_length' in E.
      rewrite length_combine in E. lia. }
  unfold genc_tick in Ht. unfold ir_step, ir_step_ref in Ht.
  set (ins := split_rels (gk_rels g) (norm inputs)) in *.
  destruct (run_prog (gk_step g) (map raw_rows ins ++ tagged rows)) as [[| | | | res | | | | | | ]|] eqn:Hr;
    try discriminate.
  cbv zeta in Ht. rewrite length_tagged in Ht.
  destruct (all_some (map unrows (firstn (length res - length rows) res))) as [rws|] eqn:Hrw; [| discriminate].
  cbv beta iota zeta in Ht. injection Ht as Htabs Ha Hdl Houts.
  (* the same run on plain tables *)
  pose proof (run_prog_erase _ _ _ Hrf Hr) as Hr'. rewrite map_app, Etag, erase_GT in Hr'.
  rewrite map_map in Hr'.
  replace (map (fun x => erase (raw_rows x)) ins) with (map raw_rows ins) in Hr'
    by (apply map_ext; intros; symmetry; apply raw_rows_refree).
  assert (Hplain : genc_tick g (map GA rows) inputs = Some (map erase tabs', a, dl, outs)).
  { unfold genc_tick, ir_step, ir_step_ref. fold ins. rewrite Hr'. cbv zeta.
    rewrite !length_map, firstn_map, map_map.
    replace (map (fun x => unrows (erase x)) (firstn (length res - length rows) res))
      with (map unrows (firstn (length res - length rows) res)) by (apply map_ext; intros; symmetry; apply unrows_erase).
    rewrite Hrw. cbv beta iota zeta. rewrite <- Htabs, skipn_map, <- Ha, <- Hdl, <- Houts. reflexivity. }
  destruct (genh_b_tick_spec use_ins fuel p g (map GA rows) s inputs (map erase tabs') a dl outs Hh Hc Hplain)
    as [s' [Htick [Hc' [Ea Ed]]]].
  exists s'. split; [exact Htick |]. split; [exact Hc' |]. split; [exact Ea |]. split; [exact Ed |].
  intros j t Hj. rewrite <- Htabs in Hj.
  destruct (genh_b_rels use_ins fuel p g Hh) as [Hrels [Hrs Hst]].
  assert (Lins : length (map raw_rows ins) = length (gk_rels g)).
  { rewrite length_map. unfold ins. rewrite (split_rels_spec _ _ (proj2 (norm_spec inputs))), length_map; [reflexivity |].
    rewrite Hrels. exact (rstrict_sorted _ Hrs). }
  assert (Lrows : length rows = length (gk_states g)).
  { destruct Hc as [Lc _]. rewrite length_map in Lc. rewrite Lc, Hst. reflexivity. }
  apply (frame_spec (gk_step g) (length (gk_rels g)) (length (gk_states g)) (map raw_rows ins) rows res Hfr Lins Lrows Hr j t).
  rewrite <- Lrows. exact Hj.
Qed.

Theorem genh_inplace_spec : forall fuel p g rows s inputs tabs' a dl outs,
  genh_checked fuel p = Some g -> crep p (map GA rows) s ->
  genc_tick g (tagged rows) inputs = Some (tabs', a, dl, outs) ->
  exists s', tick fuel p s inputs = Some (s', outs) /\ crep p (map erase tabs') s' /\ a = fresh s' s /\ dl = fresh s s' /\
    forall j t, nth_error tabs' j = Some t -> (exists l, t = GA l) \/ (exists l, t = GRef j l).
Proof. exact (genh_b_inplace_spec true). Qed.
