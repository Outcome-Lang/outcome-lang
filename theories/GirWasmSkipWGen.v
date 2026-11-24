(** * genw's definitions, as the provenance proof reads them (#257)

    What [GirWasmSkipWDefs] needs of [GirSkipW.genw]'s code, syntax only:
    for each next table (each a global of the step's main tuple,
    [genw_tables_slots]) the definitions it comes from.

    - A state relation's next table ([st_shape]): the first projection of
      [skip_next]'s skip tuple, whose kept side is the view of its carried
      table and whose computed side ends in [cgk_one]'s table: a table
      pipeline over the relation's encoded table, or [cg_head] of its next
      rules from nothing. The encoded table ([enc_st]) reads the carried
      table and the inputs.
    - A cached head's next table ([hd_shape]): a projection of
      [skip_stratum]'s skip tuple, whose kept side is a record of views
      and whose computed side is [cg_heads]'s definitions (each a table
      pipeline over the head's encoded table, [enc_hd]) or [cg_rec]'s
      ([GirWasmSkipWRec.rec_ds]).
    - The flags row ([fl_shape]): the last definition, an array of one row.

    The relations' encoded tables are definitions [0 .. n) ([n] the
    relations), each table's relation a different one ([genw_prov_shape]'s
    [rl]); the skip tuples come after them. The load's head tables are
    empty arrays of the heads' declared rows, which ties those rows to the
    carried schemas. Closed. *)
From Stdlib Require Import List Bool Lia.
From OC Require Import Types Order Expr Rules Incr IncrProof Plan Gir GirGen GirProof GirCarried GirSkip GirSkipW
  GirIndex GirWasmPrimAll GirWasmSimAll GirWasmCarriedStepObl GirWasmPipeT GirWasmSkipWRec GirWasmSkipWTables WasmMergeV.
Import ListNotations.
Set Default Timeout 60.

(** ** The shapes *)

(** A state relation's encoded table, definition [r] (its input is global
    [r]): the carried table [gk], or it merged with the input's rows. *)
Definition enc_st (ds : list ge) (r gk : nat) : Prop :=
  exists ts, nth_error ds r = Some (XMatchL (XGlob r) (XGlob gk)
    (XPrim PArr [XPrim (PMergeRows ts) [XPrim PToList [XGlob gk]; enc_rows r ts]])).

(** Another relation's: its input's rows. *)
Definition enc_hd (ds : list ge) (r : nat) (ts : list ty) : Prop :=
  nth_error ds r = Some (XPrim PArr [enc_rows r ts]).

(** State relation [k]'s next table, global [B + ji]. *)
Definition st_shape (B n : nat) (ds : list ge) (k ji r : nat) : Prop :=
  exists jb jc jn gd dsi dN ad dl,
    nth_error ds ji = Some (XProj 3 0 (XGlob (B + jb))) /\ jb < ji /\
    nth_error ds jb = Some (XIf (XGlob gd) (glets dsi (XTup [XGlob (B + jb + jn); ad; dl]))
                                (XTup [XGlob (B + jc); XNil; XNil])) /\
    jc < jb /\ nth_error ds jc = Some (view (n + k)) /\ nth_error dsi jn = Some dN /\
    r < n /\ n <= jb /\ enc_st ds r (n + k) /\
    ((exists gsT, tsf gsT dN /\ Forall (fun g => g = B + r) gsT) \/ (exists C rs h, cg_head C rs h XNil = Some dN)).

(** The computed side of a cached head's skip tuple: [cg_heads]'s or [cg_rec]'s. *)
Definition hd_kind (B jb idx r : nat) (dsi : list ge) (Ts : list nat) : Prop :=
  (nth_error Ts idx = Some (B + jb + idx) /\ (exists dN, nth_error dsi idx = Some dN /\ tsf [B + r] dN) /\
     Forall (fun d => exists e, d = XPrim PArr [e]) dsi) \/
  (exists kr tss tabs news news1 fuel projs ts_idx,
     dsi = rec_ds kr tss tabs news news1 fuel projs (B + jb) /\
     length tabs = kr /\ length tss = kr /\ idx < kr /\
     nth_error tabs idx = Some (B + r) /\ nth_error tss idx = Some ts_idx /\
     nth_error projs idx = Some (XProj (S (kr + kr)) (S idx) (XGlob (S (B + jb)))) /\
     nth_error Ts idx = Some (B + jb + S (S idx))).

(** Cached head [k]'s next table (carried table [k]), global [B + ji]. *)
Definition hd_shape (B n : nat) (ds : list ge) (k ji r : nat) (ts : list ty) : Prop :=
  exists jb nh idx gd dsi Ts Cs,
    nth_error ds ji = Some (XProj nh idx (XGlob (B + jb))) /\ jb < ji /\
    nth_error ds jb = Some (XIf (XGlob gd) (glets dsi (XTup (map XGlob Ts))) (XTup (map XGlob Cs))) /\
    nth_error Cs idx = Some (B + (n + k)) /\ n + k < jb /\ nth_error ds (n + k) = Some (view (n + k)) /\
    (forall g, In g Cs -> exists k', g = B + (n + k') /\ n + k' < jb /\ nth_error ds (n + k') = Some (view (n + k'))) /\
    r < n /\ n <= jb /\ enc_hd ds r ts /\ hd_kind B jb idx r dsi Ts /\ length Ts = nh.

(** The flags row: the last definition. *)
Definition fl_shape (ds : list ge) (jf : nat) : Prop :=
  S jf = length ds /\ exists fs, nth_error ds jf = Some (XPrim PArr [XCons (XTup fs) XNil]).

(** ** Definitions only get appended *)

Lemma nth_app_some : forall {A} (l more : list A) j x, nth_error l j = Some x -> nth_error (l ++ more) j = Some x.
Proof. intros A l more j x H. rewrite nth_error_app1; [exact H | apply nth_error_Some; congruence]. Qed.

Lemma enc_st_app : forall ds more r gk, enc_st ds r gk -> enc_st (ds ++ more) r gk.
Proof. intros ds more r gk [ts E]. exists ts. exact (nth_app_some _ _ _ _ E). Qed.

Lemma enc_hd_app : forall ds more r ts, enc_hd ds r ts -> enc_hd (ds ++ more) r ts.
Proof. intros ds more r ts E. exact (nth_app_some _ _ _ _ E). Qed.

Lemma st_shape_app : forall B n ds more k ji r, st_shape B n ds k ji r -> st_shape B n (ds ++ more) k ji r.
Proof.
  intros B n ds more k ji r (jb & jc & jn & gd & dsi & dN & ad & dl & E1 & L1 & E2 & L2 & E3 & E4 & Lr & Ln & Enc & K).
  exists jb, jc, jn, gd, dsi, dN, ad, dl.
  split; [apply nth_app_some; exact E1 |]. split; [exact L1 |]. split; [apply nth_app_some; exact E2 |].
  split; [exact L2 |]. split; [apply nth_app_some; exact E3 |]. split; [exact E4 |].
  split; [exact Lr |]. split; [exact Ln |]. split; [exact (enc_st_app _ _ _ _ Enc) | exact K].
Qed.

Lemma hd_shape_app : forall B n ds more k ji r ts, hd_shape B n ds k ji r ts -> hd_shape B n (ds ++ more) k ji r ts.
Proof.
  intros B n ds more k ji r ts (jb & nh & idx & gd & dsi & Ts & Cs & E1 & L1 & E2 & E3 & L3 & E4 & HCs & Lr & Ln & Enc & K & LTs).
  exists jb, nh, idx, gd, dsi, Ts, Cs.
  split; [apply nth_app_some; exact E1 |]. split; [exact L1 |]. split; [apply nth_app_some; exact E2 |].
  split; [exact E3 |]. split; [exact L3 |]. split; [apply nth_app_some; exact E4 |].
  split.
  { intros g Hg. destruct (HCs g Hg) as (k' & Eg & Lk & Ek). exists k'.
    split; [exact Eg |]. split; [exact Lk | apply nth_app_some; exact Ek]. }
  split; [exact Lr |]. split; [exact Ln |]. split; [exact (enc_hd_app _ _ _ _ Enc) |]. split; [exact K | exact LTs].
Qed.

(** ** Table pipelines in genw's code *)

Lemma cg_merge_vsf : forall ctx ts rs base e gs, vsf gs base ->
  cg_merge ctx ts rs base = Some e -> vsf gs e.
Proof.
  intros ctx ts rs. induction rs as [|r rs IH]; intros base e gs P H; cbn [cg_merge] in H.
  - injection H as <-. exact P.
  - destruct (cg_rule (ctx r) r) as [c|] eqn:Ec; [| discriminate]. cbn [obind] in H.
    apply (IH _ _ _ (vsf_merge gs false ts base (XPrim (PSortRows ts) [XWith [XNil] c]) P ltac:(cbn [okA prim_okA2 prim_okA forallb]; rewrite (cg_rule_okA _ _ _ Ec); reflexivity)) H).
Qed.

Lemma cg_head_tsf : forall C rs h T dN, cg_head C rs h (XPrim PToList [XGlob T]) = Some dN -> tsf [T] dN.
Proof.
  intros C rs h T dN H. unfold cg_head in H.
  destruct (tyof C h) as [ts|]; [| discriminate]. cbn [obind] in H.
  destruct (cg_merge (fun _ => C) ts (rules_of rs h) (XPrim PToList [XGlob T])) as [m|] eqn:Em; [| discriminate].
  cbn [obind] in H. injection H as <-.
  pose proof (cg_merge_vsf _ _ _ _ _ _ (vsf_tolist T) Em) as P.
  assert (Ne : m <> XNil) by (intros ->; inversion P).
  replace (typed_empty_rows ts m) with m by (destruct m; try reflexivity; contradiction).
  exact (tsf_arr _ _ P).
Qed.

Lemma cg_head_parr : forall C rs h base dN, cg_head C rs h base = Some dN -> exists e, dN = XPrim PArr [e].
Proof.
  intros C rs h base dN H. unfold cg_head in H.
  destruct (tyof C h); [| discriminate]. cbn [obind] in H.
  destruct (cg_merge _ _ _ _); [| discriminate]. cbn [obind] in H. injection H as <-. eauto.
Qed.

(** ** Injectivity, for two tables of one skip tuple *)

Lemma map_XGlob_inj : forall l l', map XGlob l = map XGlob l' -> l = l'.
Proof.
  induction l as [|x l IH]; intros [|y l'] E; cbn in E; try discriminate; [reflexivity |].
  injection E as -> E. f_equal. exact (IH _ E).
Qed.

Lemma glets_tup_inj : forall ds ds' es es', glets ds (XTup es) = glets ds' (XTup es') -> ds = ds' /\ es = es'.
Proof.
  induction ds as [|d ds IH]; intros [|d' ds'] es es' E; cbn [glets] in E; try discriminate.
  - injection E as ->. auto.
  - injection E as -> E. destruct (IH _ _ _ E) as [-> ->]. auto.
Qed.

Lemma lets_tup_inj : forall ds ds' es es', lets ds (XTup es) = lets ds' (XTup es') -> ds = ds' /\ es = es'.
Proof.
  induction ds as [|d ds IH]; intros [|d' ds'] es es' E; cbn [lets] in E; try discriminate.
  - injection E as ->. auto.
  - injection E as -> E. destruct (IH _ _ _ E) as [-> ->]. auto.
Qed.

Lemma xglets_inj : forall n i b b', xglets n i b = xglets n i b' -> b = b'.
Proof.
  intros n i. induction i as [|i IH]; intros b b' E; cbn [xglets] in E; [exact E |].
  injection E as E. exact (IH _ _ E).
Qed.

Lemma round_tup_tup : forall k tss tabs, exists es, round_tup k tss tabs = XTup es.
Proof. intros. unfold round_tup. eauto. Qed.

Lemma map_combine_inj : forall {A B C : Type} (f : nat -> A -> B -> C) n (xs xs' : list A) (ys ys' : list B) a,
  (forall j j' x x' y y', f j x y = f j' x' y' -> x = x' /\ y = y') ->
  length xs = n -> length ys = n -> length xs' = n -> length ys' = n ->
  map (fun jt => f (fst jt) (fst (snd jt)) (snd (snd jt))) (combine (seq a n) (combine xs ys)) =
  map (fun jt => f (fst jt) (fst (snd jt)) (snd (snd jt))) (combine (seq a n) (combine xs' ys')) ->
  xs = xs' /\ ys = ys'.
Proof.
  intros A B C f n. induction n as [|n IH]; intros xs xs' ys ys' a Hf L1 L2 L3 L4 E.
  - destruct xs; [| discriminate]. destruct ys; [| discriminate].
    destruct xs'; [| discriminate]. destruct ys'; [| discriminate]. auto.
  - destruct xs as [|x xs]; [discriminate |]. destruct ys as [|y ys]; [discriminate |].
    destruct xs' as [|x' xs']; [discriminate |]. destruct ys' as [|y' ys']; [discriminate |].
    cbn [seq combine map fst snd] in E. injection E as E1 E2.
    destruct (Hf _ _ _ _ _ _ E1) as [-> ->].
    cbn [length] in L1, L2, L3, L4.
    destruct (IH xs xs' ys ys' (S a) Hf ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) E2) as [-> ->]. auto.
Qed.

Lemma round_tup_inj : forall k tss tabs tss' tabs', length tabs = k -> length tss = k -> length tabs' = k -> length tss' = k ->
  round_tup k tss tabs = round_tup k tss' tabs' -> tss = tss' /\ tabs = tabs'.
Proof.
  intros k tss tabs tss' tabs' L1 L2 L3 L4 E. unfold round_tup in E. injection E as E.
  apply app_inv_tail in E.
  assert (Hf : forall (j j' : nat) (x x' : nat) (y y' : list ty),
    XPrim PArr [XPrim (PMergeRows y) [XPrim PToList [XGlob x]; XVar (k - S j)]] =
    XPrim PArr [XPrim (PMergeRows y') [XPrim PToList [XGlob x']; XVar (k - S j')]] -> x = x' /\ y = y').
  { intros j j' x x' y y' Ex. injection Ex as -> -> _. auto. }
  destruct (map_combine_inj (fun j x y => XPrim PArr [XPrim (PMergeRows y) [XPrim PToList [XGlob x]; XVar (k - S j)]])
    k tabs tabs' tss tss' 0 Hf L1 L2 L3 L4 E) as [-> ->]. auto.
Qed.

Lemma rec_ds_inj : forall kr tss tabs news news1 fuel projs n kr' tss' tabs' news' news1' fuel' projs',
  length tabs = kr -> length tss = kr -> length tabs' = kr' -> length tss' = kr' ->
  rec_ds kr tss tabs news news1 fuel projs n = rec_ds kr' tss' tabs' news' news1' fuel' projs' n ->
  kr = kr' /\ tss = tss' /\ tabs = tabs' /\ projs = projs'.
Proof.
  intros kr tss tabs news news1 fuel projs n kr' tss' tabs' news' news1' fuel' projs' L1 L2 L3 L4 E.
  unfold rec_ds in E.
  assert (Ep : projs = projs') by (injection E; auto).
  assert (E1 : lets news1 (round_tup kr tss tabs) = lets news1' (round_tup kr' tss' tabs')) by (injection E; auto).
  assert (Ek : kr = kr').
  { assert (S (kr + kr) = S (kr' + kr')) as Ek by (injection E; auto). lia. }
  rewrite <- Ek in E1, L3, L4.
  destruct (round_tup_tup kr tss tabs) as [es Ees]. destruct (round_tup_tup kr tss' tabs') as [es' Ees'].
  rewrite Ees, Ees' in E1. destruct (lets_tup_inj _ _ _ _ E1) as [_ Es]. subst es'.
  rewrite <- Ees' in Ees.
  destruct (round_tup_inj _ _ _ _ _ L1 L2 L3 L4 Ees) as [-> ->]. auto.
Qed.

Timeout 300 Print Assumptions rec_ds_inj.

(** ** Tables in a context *)

Lemma lookup_combine_seq_inv : forall (l : list rel) b len x v, lookup (combine l (seq b len)) x = Some v ->
  exists j, nth_error l j = Some x /\ v = b + j.
Proof.
  intros l b len x v H. apply lookup_In in H. exact (in_combine_seq _ _ _ _ _ H).
Qed.

Lemma lookup_combine_seq_nth : forall (l : list rel) b len j x, NoDup l -> j < len -> nth_error l j = Some x ->
  lookup (combine l (seq b len)) x = Some (b + j).
Proof.
  induction l as [|y l IH]; intros b len j x Nd Lj E; [destruct j; discriminate |].
  destruct len as [|len]; [lia |]. cbn [seq combine lookup].
  inversion Nd as [| ? ? Ny Nd']; subst.
  destruct j as [|j]; cbn [nth_error] in E.
  - injection E as ->. rewrite String.eqb_refl. f_equal. lia.
  - destruct (String.eqb x y) eqn:Exy.
    + apply String.eqb_eq in Exy. subst. exfalso. apply Ny. exact (nth_error_In _ _ E).
    + rewrite (IH (S b) len j x Nd' ltac:(lia) E). f_equal. lia.
Qed.

Lemma nodup_nth_inj : forall {A} (l : list A) i j x, NoDup l -> nth_error l i = Some x -> nth_error l j = Some x -> i = j.
Proof.
  intros A l i j x Nd Ei Ej. apply (proj1 (NoDup_nth_error l) Nd i j); [apply nth_error_Some; congruence | congruence].
Qed.

Lemma fold_set_tab_nth : forall hs b C j h, NoDup hs -> nth_error hs j = Some h ->
  tabof (fold_left (fun C hj => set_tab C (fst hj) (snd hj)) (combine hs (seq b (length hs))) C) h = Some (b + j).
Proof.
  intros hs b C j h Nd E.
  assert (Hin : In h (map fst (combine hs (seq b (length hs))))).
  { rewrite map_fst_combine_seq. exact (nth_error_In _ _ E). }
  destruct (fold_set_tab_in _ C h Hin) as [i [Hi Ei]]. rewrite Ei.
  destruct (in_combine_seq _ _ _ _ _ Hi) as [j' [Ej' ->]].
  rewrite (nodup_nth_inj hs j' j h Nd Ej' E). reflexivity.
Qed.

Lemma fold_set_tab_notin : forall hs b C x, ~ In x hs ->
  tabof (fold_left (fun C hj => set_tab C (fst hj) (snd hj)) (combine hs (seq b (length hs))) C) x = tabof C x.
Proof.
  intros hs b C x Hx. apply fold_set_tab_out. rewrite map_fst_combine_seq. exact Hx.
Qed.

(** ** A plain stratum's code ([GirGen.cg_heads]) *)

Lemma cg_heads_shape : forall C0 rs hs s s', NoDup hs -> cg_heads C0 rs hs s = Some s' ->
  exists dsi, gs_defs s' = gs_defs s ++ dsi /\ length dsi = length hs /\ gs_ng s' = gs_ng s + length hs /\
    (forall x, ~ In x hs -> tabof (gs_ctx s') x = tabof (gs_ctx s) x) /\
    Forall (fun d => exists e, d = XPrim PArr [e]) dsi /\
    forall j h, nth_error hs j = Some h -> tabof (gs_ctx s') h = Some (gs_ng s + j) /\
      exists T dN, tabof C0 h = Some T /\ nth_error dsi j = Some dN /\ cg_head C0 rs h (XPrim PToList [XGlob T]) = Some dN.
Proof.
  intros C0 rs hs. induction hs as [|h hs IH]; intros s s' Nd H; cbn [cg_heads] in H.
  - injection H as <-. exists []. rewrite app_nil_r. split; [reflexivity |]. split; [reflexivity |].
    split; [cbn; lia |]. split; [reflexivity |]. split; [constructor |]. intros j h Ej. destruct j; discriminate.
  - destruct (tabof C0 h) as [T|] eqn:ET; [| discriminate]. cbn [obind] in H.
    destruct (cg_head C0 rs h (XPrim PToList [XGlob T])) as [d|] eqn:Ed; [| discriminate]. cbn [obind] in H.
    inversion Nd as [| ? ? Nh Nd']; subst.
    destruct (IH _ _ Nd' H) as (dsi & Edf & Ld & Eng & Fr & Arr & Per).
    cbn [gs_defs gs_ng gs_ctx] in Edf, Eng, Fr, Per.
    exists (d :: dsi). rewrite Edf, <- app_assoc. split; [reflexivity |].
    split; [cbn [length]; lia |]. split; [rewrite Eng; cbn [length]; lia |].
    split.
    { intros x Hx. rewrite Fr by (intros I; apply Hx; right; exact I). rewrite tabof_set_tab.
      destruct (String.eqb x h) eqn:E; [apply String.eqb_eq in E; subst; exfalso; apply Hx; left; reflexivity | reflexivity]. }
    split; [constructor; [exact (cg_head_parr _ _ _ _ _ Ed) | exact Arr] |].
    intros j h' Ej. destruct j as [|j]; cbn [nth_error] in Ej |- *.
    + injection Ej as <-. split.
      * rewrite Fr by exact Nh. rewrite tabof_set_tab, String.eqb_refl. f_equal. lia.
      * exists T, d. auto.
    + destruct (Per j h' Ej) as [Et Rest]. split; [rewrite Et; f_equal; lia | exact Rest].
Qed.

(** ** A recursive stratum's code ([GirGen.cg_rec]) *)

Lemma fold_projs : forall K g hs a st,
  fold_left (fun st (hi : rel * nat) => mk_gstate (gs_defs st ++ [XProj K (S (snd hi)) (XGlob g)]) (S (gs_ng st))
                                          (set_tab (gs_ctx st) (fst hi) (gs_ng st)))
    (combine hs (seq a (length hs))) st =
  mk_gstate (gs_defs st ++ map (fun j => XProj K (S j) (XGlob g)) (seq a (length hs))) (gs_ng st + length hs)
    (fold_left (fun C hj => set_tab C (fst hj) (snd hj)) (combine hs (seq (gs_ng st) (length hs))) (gs_ctx st)).
Proof.
  intros K g hs. induction hs as [|h hs IH]; intros a st; cbn [length seq combine fold_left map].
  - rewrite app_nil_r, PeanoNat.Nat.add_0_r. destruct st; reflexivity.
  - rewrite IH. cbn [gs_defs gs_ng gs_ctx fst snd]. rewrite <- app_assoc. cbn [app]. f_equal. lia.
Qed.

Lemma cg_rec_shape : forall fuel rs hs s s', NoDup hs -> cg_rec fuel rs hs s = Some s' ->
  exists tss tabs news news1 projs,
    gs_defs s' = gs_defs s ++ rec_ds (length hs) tss tabs news news1 (BinInt.Z.of_nat (fuel - 1)) projs (gs_ng s) /\
    gs_ng s' = gs_ng s + 2 + length hs /\
    all_some (map (tabof (gs_ctx s)) hs) = Some tabs /\ length tss = length hs /\ length tabs = length hs /\
    (forall x, ~ In x hs -> tabof (gs_ctx s') x = tabof (gs_ctx s) x) /\
    forall j h, nth_error hs j = Some h -> tabof (gs_ctx s') h = Some (gs_ng s + 2 + j) /\
      nth_error projs j = Some (XProj (S (length hs + length hs)) (S j) (XGlob (S (gs_ng s)))).
Proof.
  intros fuel rs hs s s' Nd H. unfold cg_rec in H. cbv zeta in H.
  destruct (all_some (map (tabof (gs_ctx s)) hs)) as [tabs|] eqn:Etabs; [| discriminate]. cbn [obind] in H.
  destruct (all_some (map (tyof (gs_ctx s)) hs)) as [tss|] eqn:Etss; [| discriminate]. cbn [obind] in H.
  match type of H with context [sn_news ?a ?b ?c ?d ?e true] =>
    destruct (sn_news a b c d e true) as [news1|] eqn:En1; [| discriminate] end. cbn [obind] in H.
  match type of H with context [sn_news ?a ?b ?c ?d ?e false] =>
    destruct (sn_news a b c d e false) as [news|] eqn:En; [| discriminate] end. cbn [obind] in H.
  injection H as <-.
  rewrite fold_projs. cbn [gs_defs gs_ng gs_ctx add_def].
  exists tss, tabs, news, news1, (map (fun j => XProj (S (length hs + length hs)) (S j) (XGlob (S (gs_ng s)))) (seq 0 (length hs))).
  split; [unfold rec_ds; rewrite <- !app_assoc; reflexivity |].
  split; [lia |]. split; [reflexivity |].
  split; [exact (all_some_length' _ _ _ Etss) |]. split; [exact (all_some_length' _ _ _ Etabs) |].
  split.
  - intros x Hx. rewrite fold_set_tab_notin by exact Hx. reflexivity.
  - intros j h Ej. split.
    + rewrite (fold_set_tab_nth _ _ _ _ _ Nd Ej). f_equal. lia.
    + rewrite nth_error_map, nth_error_seq'; [reflexivity | apply nth_error_Some; congruence].
Qed.

(** ** A cached stratum ([GirSkip.skip_stratum]) *)

Lemma head_tup_inv : forall C hs run, head_tup C hs = Some run ->
  exists Ts, run = XTup (map XGlob Ts) /\ all_some (map (tabof C) hs) = Some Ts.
Proof.
  intros C hs run H. unfold head_tup in H. destruct (all_some (map (tabof C) hs)) as [Ts|]; [| discriminate].
  injection H as <-. eauto.
Qed.

Lemma skip_stratum_shape : forall (hty : rel -> list ty) fuel ms rs ms' B n kst H,
  skip_stratum fuel ms rs = Some ms' ->
  gs_ng (ms_g ms) = B + length (gs_defs (ms_g ms)) ->
  ms_cache ms = combine H (seq (B + (n + kst)) (length H)) -> NoDup H ->
  (forall h, In h (heads rs) -> In h H) ->
  (forall K, K < kst + length H -> nth_error (gs_defs (ms_g ms)) (n + K) = Some (view (n + K))) ->
  n + (kst + length H) <= length (gs_defs (ms_g ms)) ->
  (forall h T, In h (heads rs) -> tabof (gs_ctx (ms_g ms)) h = Some T ->
     exists r, T = B + r /\ r < n /\ enc_hd (gs_defs (ms_g ms)) r (hty h)) ->
  gs_ng (ms_g ms') = B + length (gs_defs (ms_g ms')) /\
  (exists more, gs_defs (ms_g ms') = gs_defs (ms_g ms) ++ more) /\
  ms_cache ms' = ms_cache ms /\ ms_valid ms' = ms_valid ms /\
  (forall x, ~ In x (heads rs) -> tabof (gs_ctx (ms_g ms')) x = tabof (gs_ctx (ms_g ms)) x) /\
  (forall i h, nth_error H i = Some h -> In h (heads rs) ->
     exists ji r, tabof (gs_ctx (ms_g ms')) h = Some (B + ji) /\ tabof (gs_ctx (ms_g ms)) h = Some (B + r) /\
       hd_shape B n (gs_defs (ms_g ms')) (kst + i) ji r (hty h)).
Proof.
  intros hty fuel [s F Cc gv] rs ms' B n kst H Hs Ng ECc NdH HinH Views LV Encs.
  unfold skip_stratum in Hs. cbn [ms_g ms_flags ms_cache ms_valid] in *.
  set (hs := dedup_rels (map head rs)) in *.
  assert (Ndh : NoDup hs) by apply dedup_rels_nodup.
  assert (Ihs : forall x, In x hs <-> In x (heads rs)) by (intros x; apply hs_heads).
  set (dn := XIf (XGlob gv) (any_flag F (stratum_rels rs)) gtrue) in *.
  set (s1 := add_def s dn) in *.
  destruct (cg_stratum fuel s1 rs) as [s2|] eqn:E2; [| discriminate]. cbn [obind] in Hs.
  destruct (head_tup (gs_ctx s2) hs) as [run|] eqn:Er; [| discriminate]. cbn [obind] in Hs.
  destruct (all_some (map (lookup Cc) hs)) as [Cs|] eqn:ECs; [| discriminate]. cbn [obind] in Hs.
  destruct (all_some (map (tyof (gs_ctx s)) hs)) as [tss|] eqn:Etss; [| discriminate]. cbn [obind] in Hs.
  injection Hs as <-. cbn [ms_g ms_cache ms_valid gs_defs gs_ng gs_ctx add_def].
  destruct (head_tup_inv _ _ _ Er) as (Ts & -> & ETs).
  set (L0 := length (gs_defs s)).
  assert (Ls1 : length (gs_defs s1) = S L0) by (cbn [s1 add_def gs_defs]; rewrite length_app; cbn; unfold L0; lia).
  assert (Ns1 : gs_ng s1 = B + S L0) by (cbn [s1 add_def gs_ng]; rewrite Ng; unfold L0; lia).
  (* the stratum's own definitions *)
  assert (Kind : exists dsi, gs_defs s2 = gs_defs s1 ++ dsi /\
    (forall x, ~ In x hs -> tabof (gs_ctx s2) x = tabof (gs_ctx s1) x) /\
    forall j h, nth_error hs j = Some h -> exists T, tabof (gs_ctx s) h = Some T /\
      (forall r, T = B + r -> hd_kind B (S L0) j r dsi Ts)).
  { unfold cg_stratum in E2. fold hs in E2. destruct (reads_own rs).
    - destruct (cg_rec_shape _ _ _ _ _ Ndh E2) as (tss1 & tabs & news & news1 & projs & Ed & _ & Etabs & Ltss & Ltabs & Fr & Per).
      exists (rec_ds (length hs) tss1 tabs news news1 (BinInt.Z.of_nat (fuel - 1)) projs (gs_ng s1)).
      split; [exact Ed |]. split; [exact Fr |].
      intros j h Ej. destruct (all_some_nth_error _ _ _ _ _ Etabs Ej) as (T & ET & EtT).
      exists T. split; [exact ET |]. intros r ->. right.
      destruct (Per j h Ej) as [Et Ep].
      assert (Lj : j < length hs) by (apply nth_error_Some; congruence).
      destruct (nth_error tss1 j) as [tj|] eqn:Etj; [| apply nth_error_None in Etj; lia].
      exists (length hs), tss1, tabs, news, news1, (BinInt.Z.of_nat (fuel - 1)), projs, tj.
      rewrite Ns1 in *. split; [reflexivity |]. split; [exact Ltabs |]. split; [exact Ltss |].
      split; [exact Lj |]. split; [exact EtT |]. split; [exact Etj |]. split; [exact Ep |].
      destruct (all_some_nth_error _ _ _ _ _ ETs Ej) as (g & Eg & ETg). rewrite Et in Eg. injection Eg as <-.
      rewrite ETg. f_equal. lia.
    - destruct (cg_heads_shape _ _ _ _ _ Ndh E2) as (dsi & Ed & Ld & _ & Fr & Arr & Per).
      exists dsi. split; [exact Ed |]. split; [exact Fr |].
      intros j h Ej. destruct (Per j h Ej) as (Et & T & dN & ET & EdN & Ehd).
      exists T. split; [exact ET |]. intros r ->. left.
      split.
      + destruct (all_some_nth_error _ _ _ _ _ ETs Ej) as (g & Eg & ETg). rewrite Et in Eg. injection Eg as <-.
        rewrite ETg. f_equal. pose proof Ns1. unfold s1 in *. cbn [add_def gs_ng] in *. lia.
      + split; [exists dN; split; [exact EdN | exact (cg_head_tsf _ _ _ _ _ Ehd)] | exact Arr]. }
  destruct Kind as (dsi & Ed2 & Fr2 & Per2).
  change (gs_defs s1) with (gs_defs s ++ [dn]) in Ed2.
  assert (Edsi : skipn (length (gs_defs s ++ [dn])) (gs_defs s2) = dsi)
    by (rewrite Ed2, skipn_app, skipn_all, PeanoNat.Nat.sub_diag; reflexivity).
  rewrite Edsi.
  set (blk := XIf (XGlob (gs_ng s)) (glets dsi (XTup (map XGlob Ts))) (XTup (map XGlob Cs))).
  set (nh := length hs) in *.
  assert (Edefs : (gs_defs s ++ [dn]) ++ [blk] = gs_defs s ++ [dn; blk]) by (rewrite <- app_assoc; reflexivity).
  split.
  { rewrite !length_app, length_map, length_seq. unfold proj_defs. rewrite length_map, length_seq.
    cbn [length]. unfold nh. rewrite Ng. unfold L0. lia. }
  split.
  { rewrite Edefs. eexists. rewrite <- !app_assoc. reflexivity. }
  split; [reflexivity |]. split; [reflexivity |].
  split.
  { intros x Hx. rewrite fold_set_tab_notin; [reflexivity |]. rewrite Ihs. exact Hx. }
  intros i h Ei Hh.
  apply Ihs in Hh. apply In_nth_error in Hh as [j Ej].
  assert (Lj : j < nh) by (apply nth_error_Some; congruence).
  assert (Li : i < length H) by (apply nth_error_Some; congruence).
  destruct (Per2 j h Ej) as (T & ET & HK).
  destruct (Encs h T ltac:(apply Ihs; exact (nth_error_In _ _ Ej)) ET) as (r & -> & Lr & Enc).
  exists (S (S L0) + j), r.
  split.
  { rewrite (fold_set_tab_nth _ _ _ _ _ Ndh Ej). rewrite Ng. unfold L0. f_equal. lia. }
  split; [exact ET |].
  exists (S L0), nh, j, (gs_ng s), dsi, Ts, Cs.
  set (fl := map _ (seq 0 nh)).
  assert (Pre : forall j0 x, nth_error (gs_defs s) j0 = Some x ->
    nth_error ((((gs_defs s ++ [dn]) ++ [blk]) ++ proj_defs nh (S (gs_ng s))) ++ fl) j0 = Some x).
  { intros j0 x E. rewrite Edefs, <- !app_assoc. apply nth_app_some. exact E. }
  split.
  { rewrite Edefs, <- !app_assoc. rewrite nth_error_app2 by (unfold L0; lia).
    replace (S (S L0) + j - length (gs_defs s)) with (S (S j)) by (unfold L0; lia).
    cbn [app nth_error]. rewrite nth_error_app1 by (unfold proj_defs; rewrite length_map, length_seq; exact Lj).
    unfold proj_defs. rewrite nth_error_map, nth_error_seq' by exact Lj. cbn [option_map].
    rewrite Ng. unfold L0. do 3 f_equal. lia. }
  split; [lia |].
  split.
  { rewrite Edefs, <- !app_assoc. rewrite nth_error_app2 by (unfold L0; lia).
    replace (S L0 - length (gs_defs s)) with 1 by (unfold L0; lia). reflexivity. }
  assert (Cj : nth_error Cs j = Some (B + (n + (kst + i)))).
  { destruct (all_some_nth_error _ _ _ _ _ ECs Ej) as (c & Ec & ECj). rewrite ECj, <- Ec, ECc.
    rewrite (lookup_combine_seq_nth _ _ _ _ _ NdH Li Ei). f_equal. lia. }
  split; [exact Cj |].
  split; [unfold L0; lia |].
  split; [apply Pre; apply Views; lia |].
  split.
  { intros g Hg. apply In_nth_error in Hg as [j1 Ej1].
    assert (Lj1 : j1 < nh).
    { apply nth_error_Some_length' in Ej1. rewrite (all_some_length' _ _ _ ECs) in Ej1. exact Ej1. }
    destruct (nth_error hs j1) as [h1|] eqn:Eh1; [| apply nth_error_None in Eh1; lia].
    destruct (all_some_nth_error _ _ _ _ _ ECs Eh1) as (c & Ec & ECj1). rewrite Ej1 in ECj1. injection ECj1 as <-.
    rewrite ECc in Ec. destruct (lookup_combine_seq_inv _ _ _ _ _ Ec) as (i1 & Ei1 & ->).
    assert (Li1 : i1 < length H) by (apply nth_error_Some; congruence).
    exists (kst + i1). split; [lia |]. split; [unfold L0; lia |].
    apply Pre. apply Views. lia. }
  split; [exact Lr |]. split; [unfold L0; lia |].
  split; [exact (Pre _ _ Enc) |].
  split; [exact (HK r eq_refl) | rewrite (all_some_length' _ _ _ ETs); reflexivity].
Qed.

(** ** All the strata ([GirSkipW.wstrata]) *)

Lemma plain_stratum_frame : forall fuel ms rs ms', 0 < fuel -> plain_stratum fuel ms rs = Some ms' ->
  (exists more, gs_defs (ms_g ms') = gs_defs (ms_g ms) ++ more /\ gs_ng (ms_g ms') = gs_ng (ms_g ms) + length more) /\
  ms_cache ms' = ms_cache ms /\
  (forall x, ~ In x (heads rs) -> tabof (gs_ctx (ms_g ms')) x = tabof (gs_ctx (ms_g ms)) x).
Proof.
  intros fuel ms rs ms' Hf H.
  destruct (plain_stratum_ok fuel ms rs ms' Hf H) as (ds & Ed & En & _ & _ & Ec & _).
  split; [exists ds; auto |]. split; [exact Ec |].
  destruct ms as [s F Cc gv].
  unfold plain_stratum in H. cbn [ms_g ms_flags ms_cache ms_valid] in *.
  destruct (cg_stratum fuel (add_def s (XIf (XGlob gv) (any_flag F (stratum_rels rs)) gtrue)) rs) as [s2|] eqn:E2;
    [| discriminate]. cbn [obind] in H. injection H as <-. cbn [ms_g].
  intros x Hx. rewrite (cg_stratum_tab_frame _ _ _ _ E2 x Hx). reflexivity.
Qed.

Lemma wstrata_shape : forall (hty : rel -> list ty) fuel D ss ms ms' B n kst H nh,
  0 < fuel -> wstrata fuel D ms ss = Some ms' -> strata_sep ss nh = true ->
  gs_ng (ms_g ms) = B + length (gs_defs (ms_g ms)) ->
  ms_cache ms = combine H (seq (B + (n + kst)) (length H)) -> NoDup H ->
  (forall rs h, In rs ss -> cacheable D rs = true -> In h (heads rs) -> In h H) ->
  (forall K, K < kst + length H -> nth_error (gs_defs (ms_g ms)) (n + K) = Some (view (n + K))) ->
  n + (kst + length H) <= length (gs_defs (ms_g ms)) ->
  (forall rs h T, In rs ss -> In h (heads rs) -> tabof (gs_ctx (ms_g ms)) h = Some T ->
     exists r, T = B + r /\ r < n /\ enc_hd (gs_defs (ms_g ms)) r (hty h)) ->
  gs_ng (ms_g ms') = B + length (gs_defs (ms_g ms')) /\
  (exists more, gs_defs (ms_g ms') = gs_defs (ms_g ms) ++ more) /\
  ms_cache ms' = ms_cache ms /\
  (forall x, ~ In x (flat_map heads ss) -> tabof (gs_ctx (ms_g ms')) x = tabof (gs_ctx (ms_g ms)) x) /\
  (forall rs i h, In rs ss -> cacheable D rs = true -> nth_error H i = Some h -> In h (heads rs) ->
     exists ji r, tabof (gs_ctx (ms_g ms')) h = Some (B + ji) /\ tabof (gs_ctx (ms_g ms)) h = Some (B + r) /\
       hd_shape B n (gs_defs (ms_g ms')) (kst + i) ji r (hty h)).
Proof.
  intros hty fuel D ss. induction ss as [|rs ss IH];
    intros ms ms' B n kst H nh Hf Hw Sep Ng ECc NdH HinH Views LV Encs; cbn [wstrata] in Hw.
  - injection Hw as <-. split; [exact Ng |]. split; [exists []; rewrite app_nil_r; reflexivity |].
    split; [reflexivity |]. split; [reflexivity |]. intros rs i h [].
  - destruct (wstratum fuel D ms rs) as [ms1|] eqn:E1; [| discriminate]. cbn [obind] in Hw.
    destruct (strata_sep_cons _ _ _ Sep) as [Later [_ Sep']].
    (* the first stratum *)
    assert (One : gs_ng (ms_g ms1) = B + length (gs_defs (ms_g ms1)) /\
      (exists more, gs_defs (ms_g ms1) = gs_defs (ms_g ms) ++ more) /\ ms_cache ms1 = ms_cache ms /\
      (forall x, ~ In x (heads rs) -> tabof (gs_ctx (ms_g ms1)) x = tabof (gs_ctx (ms_g ms)) x) /\
      (cacheable D rs = true -> forall i h, nth_error H i = Some h -> In h (heads rs) ->
         exists ji r, tabof (gs_ctx (ms_g ms1)) h = Some (B + ji) /\ tabof (gs_ctx (ms_g ms)) h = Some (B + r) /\
           hd_shape B n (gs_defs (ms_g ms1)) (kst + i) ji r (hty h))).
    { unfold wstratum in E1. destruct (cacheable D rs) eqn:Ec.
      - destruct (skip_stratum_shape hty fuel ms rs ms1 B n kst H E1 Ng ECc NdH
          (fun h Hh => HinH rs h (or_introl eq_refl) Ec Hh) Views LV
          (fun h T Hh ET => Encs rs h T (or_introl eq_refl) Hh ET))
          as (Ng1 & Ed1 & Ec1 & _ & Fr1 & Hd1).
        split; [exact Ng1 |]. split; [exact Ed1 |]. split; [exact Ec1 |]. split; [exact Fr1 |].
        intros _. exact Hd1.
      - destruct (plain_stratum_frame _ _ _ _ Hf E1) as ((more & Ed1 & En1) & Ec1 & Fr1).
        split; [rewrite En1, Ng, Ed1, length_app; lia |]. split; [exists more; exact Ed1 |].
        split; [exact Ec1 |]. split; [exact Fr1 |]. intros D0; discriminate D0. }
    destruct One as (Ng1 & [m1 Ed1] & Ec1 & Fr1 & Hd1).
    assert (Pre1 : forall j x, nth_error (gs_defs (ms_g ms)) j = Some x -> nth_error (gs_defs (ms_g ms1)) j = Some x)
      by (intros j x E; rewrite Ed1; exact (nth_app_some _ _ _ _ E)).
    assert (NotLater : forall h, In h (heads rs) -> ~ In h (flat_map heads ss)) by (intros h Hh; exact (proj1 (Later h Hh))).
    assert (NotFirst : forall rs' h, In rs' ss -> In h (heads rs') -> ~ In h (heads rs)).
    { intros rs' h Hrs' Hh Hh'. apply (NotLater h Hh'). apply in_flat_map. eauto. }
    destruct (IH ms1 ms' B n kst H nh Hf Hw Sep' Ng1 ltac:(rewrite Ec1; exact ECc) NdH
      (fun rs' h Hrs' => HinH rs' h (or_intror Hrs'))
      ltac:(intros K LK; apply Pre1; apply Views; exact LK)
      ltac:(rewrite Ed1, length_app; lia)
      ltac:(intros rs' h T Hrs' Hh ET; rewrite (Fr1 h (NotFirst rs' h Hrs' Hh)) in ET;
            destruct (Encs rs' h T (or_intror Hrs') Hh ET) as (r & ET' & Lr & Enc);
            exists r; split; [exact ET' |]; split; [exact Lr |]; exact (Pre1 _ _ Enc)))
      as (Ng2 & [m2 Ed2] & Ec2 & Fr2 & Hd2).
    split; [exact Ng2 |]. split; [exists (m1 ++ m2); rewrite Ed2, Ed1, app_assoc; reflexivity |].
    split; [rewrite Ec2; exact Ec1 |].
    split.
    + intros x Hx. cbn [flat_map] in Hx. rewrite in_app_iff in Hx.
      rewrite (Fr2 x ltac:(tauto)). exact (Fr1 x ltac:(tauto)).
    + intros rs' i h [<- | Hrs'] Ec Ei Hh.
      * destruct (Hd1 Ec i h Ei Hh) as (ji & r & E1h & E0h & Sh).
        exists ji, r. split; [rewrite (Fr2 h (NotLater h Hh)); exact E1h |]. split; [exact E0h |].
        rewrite Ed2. exact (hd_shape_app _ _ _ _ _ _ _ _ Sh).
      * destruct (Hd2 rs' i h Hrs' Ec Ei Hh) as (ji & r & E1h & E0h & Sh).
        exists ji, r. split; [exact E1h |]. split; [rewrite <- (Fr1 h (NotFirst rs' h Hrs' Hh)); exact E0h |].
        exact Sh.
Qed.

(** ** The state relations' next tables ([GirSkip.skip_next]) *)

Lemma cgc_next_one : forall C rs h c i s s' xs, cgc_next C rs [(h, (c, i))] s [] = Some (s', xs) ->
  exists dsi gN ad dl jn dN T, xs = [(gN, (ad, dl))] /\ gs_defs s' = gs_defs s ++ dsi /\ gN = gs_ng s + jn /\
    nth_error dsi jn = Some dN /\ tabof C h = Some T /\
    ((exists gsT, tsf gsT dN /\ Forall (fun g => g = T) gsT) \/ (exists C' rs' h', cg_head C' rs' h' XNil = Some dN)).
Proof.
  intros C rs h c i s s' xs H. cbn [cgc_next] in H.
  destruct (tyof C h) as [ts|]; [| discriminate]. cbn [obind] in H.
  destruct (tabof C h) as [T|] eqn:ET; [| discriminate]. cbn [obind] in H.
  destruct (existsb (copy_n (length ts)) (rules_of rs h)).
  - destruct (cg_merge _ _ _ _) as [da|]; [| discriminate]. cbn [obind cgc_next] in H. injection H as <- <-.
    set (full := XPrim PArr [XPrim (PMergeRows ts) [XPrim PToList [XGlob T]; XGlob (gs_ng s)]]).
    eexists [da; XMatchL (XGlob (gs_ng s)) (XGlob T) full], (S (gs_ng s)), _, _, 1, (XMatchL (XGlob (gs_ng s)) (XGlob T) full), T.
    split; [reflexivity |]. split; [cbn [add_def gs_defs]; rewrite <- app_assoc; reflexivity |].
    split; [cbn [add_def gs_ng]; lia |]. split; [reflexivity |]. split; [first [exact ET | reflexivity] |].
    left. exists ([T] ++ [T]). split.
    + apply tsf_matchl; [reflexivity | apply tsf_glob |]. apply tsf_arr.
      exact (vsf_merge [T] false ts _ (XGlob (gs_ng s)) (vsf_tolist T) eq_refl).
    + repeat constructor.
  - destruct (cg_head C rs h XNil) as [d|] eqn:Ed; [| discriminate]. cbn [obind cgc_next] in H. injection H as <- <-.
    eexists [d], (gs_ng s), _, _, 0, d, T.
    split; [reflexivity |]. split; [reflexivity |]. split; [lia |]. split; [reflexivity |]. split; [first [exact ET | reflexivity] |].
    right. eauto.
Qed.

Lemma cgk_one_shape : forall C rs h c i s s' xs, cgk_one C rs h c i s = Some (s', xs) ->
  exists dsi gN ad dl jn dN T, xs = [(gN, (ad, dl))] /\ gs_defs s' = gs_defs s ++ dsi /\ gN = gs_ng s + jn /\
    nth_error dsi jn = Some dN /\ tabof C h = Some T /\
    ((exists gsT, tsf gsT dN /\ Forall (fun g => g = T) gsT) \/ (exists C' rs' h', cg_head C' rs' h' XNil = Some dN)).
Proof.
  intros C rs h c i s s' xs H. unfold cgk_one in H. cbv zeta in H.
  destruct (np_mode (nplan_of rs h)) as [| cs |]; [exact (cgc_next_one _ _ _ _ _ _ _ _ H) | | exact (cgc_next_one _ _ _ _ _ _ _ _ H)].
  destruct (tyof C h) as [ts|]; [| exact (cgc_next_one _ _ _ _ _ _ _ _ H)].
  destruct (anti_ok h (length ts) (np_keeps (nplan_of rs h))); [| exact (cgc_next_one _ _ _ _ _ _ _ _ H)].
  destruct (tabof C h) as [T|] eqn:ET; [| discriminate]. cbn [obind] in H.
  destruct (cg_merge _ ts (np_gens (nplan_of rs h)) XNil) as [eG|]; [| discriminate]. cbn [obind] in H.
  destruct (cg_merge _ ts cs XNil) as [eC|]; [| discriminate]. cbn [obind] in H.
  destruct (cg_merge _ ts (keep_rules rs h) XNil) as [eK|]; [| discriminate]. cbn [obind] in H.
  injection H as <- <-.
  set (gG := gs_ng s). set (gR := S (S (S (S gG)))). set (gA := S gR).
  set (full := XPrim PArr [XPrim (PMergeRows ts) [XPrim (PMinusRows ts) [XPrim PToList [XGlob T]; XGlob gR]; XGlob gG]]).
  eexists _, (S gA), _, _, 6, (XMatchL (XGlob gR) (XMatchL (XGlob gA) (XGlob T) full) full), T.
  split; [reflexivity |]. split; [reflexivity |]. split; [unfold gA, gR, gG; lia |]. split; [reflexivity |].
  split; [first [exact ET | reflexivity] |].
  left. exists (([T] ++ [T]) ++ [T]). split.
  - assert (Pf : tsf [T] full).
    { apply tsf_arr. apply (vsf_merge [T] false ts _ (XGlob gG)); [| reflexivity].
      exact (vsf_merge [T] true ts _ (XGlob gR) (vsf_tolist T) eq_refl). }
    apply tsf_matchl; [reflexivity | | exact Pf].
    apply tsf_matchl; [reflexivity | apply tsf_glob | exact Pf].
  - repeat constructor.
Qed.

Lemma skipn_cons_nth : forall {A} (l : list A) j x l', skipn j l = x :: l' -> nth_error l j = Some x /\ skipn (S j) l = l'.
Proof.
  intros A l. induction l as [|y l IH]; intros j x l' E; [destruct j; discriminate |].
  destruct j as [|j]; cbn [skipn nth_error] in E |- *.
  - injection E as -> ->. auto.
  - exact (IH _ _ _ E).
Qed.

Lemma skip_next_shape : forall C gvalid F rs hsF B n ds0 hs j0 s acc s' nexts,
  skip_next C gvalid F rs hs s acc = Some (s', nexts) -> hs = skipn j0 hsF ->
  gs_ng s = B + length (gs_defs s) -> (exists more, gs_defs s = ds0 ++ more) -> n <= length ds0 ->
  length acc = j0 ->
  (forall j h c i, nth_error hsF j = Some (h, (c, i)) ->
     c = B + (n + j) /\ n + j < length ds0 /\ nth_error ds0 (n + j) = Some (view (n + j)) /\
     exists r, tabof C h = Some (B + r) /\ r < n /\ enc_st ds0 r (n + j)) ->
  (forall j x, nth_error acc j = Some x -> exists ji r, fst (fst x) = B + ji /\ st_shape B n (gs_defs s) j ji r /\
      forall h c i, nth_error hsF j = Some (h, (c, i)) -> tabof C h = Some (B + r)) ->
  (exists more, gs_defs s' = gs_defs s ++ more) /\ gs_ng s' = B + length (gs_defs s') /\
  (forall j x, nth_error nexts j = Some x -> exists ji r, fst (fst x) = B + ji /\ st_shape B n (gs_defs s') j ji r /\
      forall h c i, nth_error hsF j = Some (h, (c, i)) -> tabof C h = Some (B + r)).
Proof.
  intros C gvalid F rs hsF B n ds0 hs. induction hs as [|[h [c i]] hs IH];
    intros j0 s acc s' nexts Hs Ehs Ng [m0 Ed0] Ln Lacc Ent Acc; cbn [skip_next] in Hs.
  - injection Hs as <- <-. split; [exists []; rewrite app_nil_r; reflexivity |]. split; [exact Ng | exact Acc].
  - symmetry in Ehs. destruct (skipn_cons_nth _ _ _ _ Ehs) as [Ej0 Ehs'].
    set (dn := XIf (XGlob gvalid) (any_flag F (next_reads rs h)) gtrue) in *.
    destruct (cgk_one C rs h c i (add_def s dn)) as [[s2 xs]|] eqn:E2; [| discriminate]. cbn [obind] in Hs.
    destruct (cgk_one_shape _ _ _ _ _ _ _ _ E2) as (dsi & gN & ad & dl & jn & dN & T & -> & Ed2 & EgN & EdN & ET & Alt).
    set (L0 := length (gs_defs s)).
    destruct (Ent j0 h c i Ej0) as (-> & Lc & Ev & r & ETr & Lr & Enc).
    rewrite ETr in ET. injection ET as <-.
    set (blk := XIf (XGlob (gs_ng s)) (glets (skipn (length (gs_defs (add_def s dn))) (gs_defs s2)) (XTup [XGlob gN; ad; dl]))
                    (XTup [XGlob (B + (n + j0)); XNil; XNil])) in Hs.
    assert (Edsi : skipn (length (gs_defs (add_def s dn))) (gs_defs s2) = dsi)
      by (rewrite Ed2, skipn_app, skipn_all, PeanoNat.Nat.sub_diag; reflexivity).
    set (s4 := mk_gstate (gs_defs (add_def (add_def s dn) blk) ++ proj_defs 3 (gs_ng (add_def s dn)))
                 (gs_ng (add_def (add_def s dn) blk) + 3) (gs_ctx (add_def (add_def s dn) blk))) in Hs.
    assert (Ed4 : gs_defs s4 = gs_defs s ++ [dn; blk] ++ proj_defs 3 (S (gs_ng s))).
    { cbn [s4 add_def gs_defs gs_ng]. rewrite <- !app_assoc. reflexivity. }
    assert (Pre4 : forall j x, nth_error (gs_defs s) j = Some x -> nth_error (gs_defs s4) j = Some x)
      by (intros j x E; rewrite Ed4; exact (nth_app_some _ _ _ _ E)).
    assert (L0b : length ds0 <= L0) by (unfold L0; rewrite Ed0, length_app; lia).
    assert (Ng4 : gs_ng s4 = B + length (gs_defs s4)).
    { cbn [s4 add_def gs_ng gs_defs]. rewrite !length_app. unfold proj_defs. rewrite length_map, length_seq.
      cbn [length]. rewrite Ng. lia. }
    assert (Ed4' : exists more, gs_defs s4 = ds0 ++ more).
    { exists (m0 ++ [dn; blk] ++ proj_defs 3 (S (gs_ng s))). rewrite Ed4, Ed0, <- app_assoc. reflexivity. }
    assert (Lacc4 : length (acc ++ [(gs_ng (add_def (add_def s dn) blk), S (gs_ng (add_def (add_def s dn) blk)),
                                     S (S (gs_ng (add_def (add_def s dn) blk))))]) = S j0)
      by (rewrite length_app, Lacc; cbn [length]; lia).
    assert (Acc4 : forall j x, nth_error (acc ++ [(gs_ng (add_def (add_def s dn) blk), S (gs_ng (add_def (add_def s dn) blk)),
                                     S (S (gs_ng (add_def (add_def s dn) blk))))]) j = Some x ->
      exists ji r, fst (fst x) = B + ji /\ st_shape B n (gs_defs s4) j ji r /\
        forall h c i, nth_error hsF j = Some (h, (c, i)) -> tabof C h = Some (B + r)).
    { intros j x Ex. destruct (PeanoNat.Nat.lt_ge_cases j (length acc)) as [Lj | Lj].
      * rewrite nth_error_app1 in Ex by exact Lj.
        destruct (Acc j x Ex) as (ji & r' & Ex' & Sh & Tr). exists ji, r'. split; [exact Ex' |].
        split; [rewrite Ed4; exact (st_shape_app _ _ _ _ _ _ _ Sh) | exact Tr].
      * rewrite nth_error_app2 in Ex by exact Lj.
        destruct (j - length acc) as [|d] eqn:Ejd; [| destruct d; discriminate].
        cbn [nth_error] in Ex. injection Ex as <-.
        assert (Ej : j = j0) by lia. subst j.
        exists (S (S L0)), r. split; [cbn [fst add_def gs_ng]; rewrite Ng; unfold L0; lia |].
        split.
        -- exists (S L0), (n + j0), jn, (gs_ng s), dsi, dN, ad, dl.
           rewrite Ed4.
           split; [rewrite nth_error_app2 by (unfold L0; lia);
                   replace (S (S L0) - length (gs_defs s)) with 2 by (unfold L0; lia);
                   cbn [app nth_error proj_defs seq map]; rewrite Ng; unfold L0; do 4 f_equal; lia |].
           split; [lia |].
           split; [rewrite nth_error_app2 by (unfold L0; lia);
                   replace (S L0 - length (gs_defs s)) with 1 by (unfold L0; lia);
                   cbn [app nth_error]; unfold blk; rewrite Edsi, EgN; cbn [add_def gs_ng];
                   rewrite Ng; unfold L0; do 6 f_equal; lia |].
           split; [lia |].
           split; [apply nth_app_some; rewrite Ed0; exact (nth_app_some _ _ _ _ Ev) |].
           split; [exact EdN |]. split; [exact Lr |]. split; [lia |].
           split; [| exact Alt].
           destruct Enc as [ts Ets]. exists ts. apply nth_app_some. rewrite Ed0. exact (nth_app_some _ _ _ _ Ets).
        -- intros h' c' i' Eh'. rewrite Ej0 in Eh'. injection Eh' as <- _ _. exact ETr. }
    destruct (IH (S j0) s4 _ s' nexts Hs (eq_sym Ehs') Ng4 Ed4' Ln Lacc4 Ent Acc4) as ([m4 Ed'] & Ng' & Nx).
    split; [exists ([dn; blk] ++ proj_defs 3 (S (gs_ng s)) ++ m4); rewrite Ed', Ed4, <- !app_assoc; reflexivity |].
    split; [exact Ng' | exact Nx].
Qed.

(** ** genw's next tables *)

Lemma enc_c_head : forall tys cidx h r ts, lookup tys h = Some ts -> ~ In h (map fst cidx) ->
  enc_c tys cidx (h, r) = XPrim PArr [enc_rows r ts].
Proof.
  intros tys cidx h r ts Et Hc. unfold enc_c. cbn [fst snd]. rewrite Et.
  destruct (lookup cidx h) as [c|] eqn:Ec; [| reflexivity].
  exfalso. apply Hc. apply lookup_In in Ec. apply in_map_iff. exists (h, c). auto.
Qed.

Lemma enc_c_state : forall tys cidx h r ts c, lookup tys h = Some ts -> lookup cidx h = Some c ->
  enc_c tys cidx (h, r) = XMatchL (XGlob r) (XGlob c)
    (XPrim PArr [XPrim (PMergeRows ts) [XPrim PToList [XGlob c]; enc_rows r ts]]).
Proof. intros tys cidx h r ts c Et Ec. unfold enc_c. cbn [fst snd]. rewrite Et, Ec. reflexivity. Qed.

Lemma map_fst_combine_le : forall {A B} (l : list A) (l' : list B) x, In x (map fst (combine l l')) -> In x l.
Proof.
  intros A B l l' x H. apply in_map_iff in H as [[a b] [<- Hab]]. exact (in_combine_l _ _ _ _ Hab).
Qed.

Theorem genw_prov_shape : forall fuel p g, genw fuel p = Some g ->
  exists es gl kst hts (rf : nat -> nat),
    gp_main (gk_step g) = XTup (es ++ map XGlob gl) /\
    length gl = length (gk_states g) /\
    length (gk_states g) = kst + length hts + 1 /\
    (forall k, k < kst -> exists ji,
       nth_error gl k = Some (length (gk_rels g) + length (gk_states g) + ji) /\
       st_shape (length (gk_rels g) + length (gk_states g)) (length (gk_rels g)) (gp_defs (gk_step g)) k ji (rf k)) /\
    (forall i ts, nth_error hts i = Some ts -> exists ji,
       nth_error gl (kst + i) = Some (length (gk_rels g) + length (gk_states g) + ji) /\
       hd_shape (length (gk_rels g) + length (gk_states g)) (length (gk_rels g)) (gp_defs (gk_step g))
         (kst + i) ji (rf (kst + i)) ts /\
       nth_error (gp_defs (gk_load g)) (kst + i) = Some (XPrim PArr [XPrim (PSortRows ts) [XNil]])) /\
    (exists jf, nth_error gl (kst + length hts) = Some (length (gk_rels g) + length (gk_states g) + jf) /\
       fl_shape (gp_defs (gk_step g)) jf) /\
    (forall k k', k < kst + length hts -> k' < kst + length hts -> rf k = rf k' -> k = k') /\
    gp_main (gk_load g) = XTup (map XGlob (seq (length (gk_states g)) (length (gk_states g)))).
Proof.
  intros fuel p g Hg.
  pose proof (genw_fuel_pos _ _ _ Hg) as Hf.
  destruct (genw_shape fuel p g Hg) as (tys0 & stys0 & htys0 & Htys0 & Hstys0 & Hhtys0 & _ & _ & _ & Hload).
  unfold genw in Hg.
  destruct (wf_prog p && rstrict (rsort (map rname (decls p))) && Nat.ltb 0 fuel && strata_sep (strata p) []) eqn:Hok;
    [| discriminate]. cbn [negb] in Hg.
  apply andb_true_iff in Hok as [Hok Hsep]. apply andb_true_iff in Hok as [Hok _].
  apply andb_true_iff in Hok as [Hwf Hrs].
  destruct (all_some _) as [tys|] eqn:Htys; [| discriminate]. cbn [obind] in Hg.
  try rewrite Htys in Htys0. injection Htys0 as <-.
  match type of Hg with context [rstrict ?K] =>
    match K with _ ++ _ => destruct (rstrict K); [| discriminate] end end.
  cbn [negb] in Hg.
  match type of Hg with context [all_some (map (lookup tys) ?st)] =>
    destruct (all_some (map (lookup tys) st)) as [stys|] eqn:Estys; [| discriminate] end. cbn [obind] in Hg.
  assert (stys0 = stys) as -> by (first [injection Hstys0; auto | pose proof (eq_trans (eq_sym Hstys0) Estys) as X; injection X; auto]). clear Hstys0.
  match type of Hg with context [all_some (map (lookup tys) ?st)] =>
    destruct (all_some (map (lookup tys) st)) as [htys|] eqn:Ehtys; [| discriminate] end. cbn [obind] in Hg.
  assert (htys0 = htys) as -> by (first [injection Hhtys0; auto | pose proof (eq_trans (eq_sym Hhtys0) Ehtys) as X; injection X; auto]). clear Hhtys0.
  match type of Hg with context [all_some ?l] =>
    match l with map (lookup _) _ => destruct (all_some l) as [sins|] eqn:Esins; [| discriminate] end end.
  cbn [obind] in Hg.
  match type of Hg with context [wstrata ?f ?D ?m0 ?ss] =>
    destruct (wstrata f D m0 ss) as [ms1|] eqn:E1; [| discriminate]; set (ms0 := m0) in E1 end.
  cbn [obind] in Hg.
  match type of Hg with context [skip_next ?C ?gv ?F ?rs ?hs ?s ?a] =>
    destruct (skip_next C gv F rs hs s a) as [[s2 nexts]|] eqn:E2; [| discriminate] end.
  cbn [obind] in Hg.
  match type of Hg with obind (all_some ?l) _ = _ => destruct (all_some l) as [outt|]; [| discriminate] end.
  cbn [obind] in Hg.
  match type of Hg with obind (all_some ?l) _ = _ => destruct (all_some l) as [hT|] eqn:EhT; [| discriminate] end.
  cbn [obind] in Hg.
  injection Hg as <-. cbn [gk_step gk_states gk_rels gk_load gp_main gp_defs] in *.
  set (R := rsort (map rname (decls p))) in *.
  set (n := length R) in *.
  set (states := filter (fun r => match grole_of (decls p) r with Some State => true | _ => false end) R) in *.
  set (k := length states) in *. set (H := wheads p) in *. set (m := length H) in *.
  assert (Lnc : length (states ++ wnames (S m)) = k + m + 1) by (rewrite length_app, wnames_length; lia).
  rewrite Lnc. set (nc := k + m + 1) in *. assert (Enc : nc = k + m + 1) by reflexivity.
  set (B := n + nc).
  assert (NdR : NoDup R) by exact (slt_nodup R (rstrict_sorted R Hrs)).
  assert (NdS : NoDup states) by exact (NoDup_filter _ NdR).
  assert (NdH : NoDup H) by exact (wheads_nodup p Hsep).
  assert (SnotH : forall h, In h H -> ~ In h states).
  { intros h Hh Hs. destruct (wheads_in p h Hh) as (rs & Hrs' & _ & Hh').
    unfold heads in Hh'. apply in_map_iff in Hh' as [r [<- Hr]].
    apply (strata_head_not_state p r Hwf ltac:(apply in_concat; eauto)).
    unfold states in Hs. apply filter_In in Hs as [_ Hs].
    destruct (grole_of (decls p) (head r)) as [[]|]; congruence. }
  assert (Lsins : length sins = k) by (rewrite (all_some_length' _ _ _ Esins); reflexivity).
  assert (Lhtys : length htys = m) by (rewrite (all_some_length' _ _ _ Ehtys); reflexivity).
  assert (Lstys : length stys = k) by (rewrite (all_some_length' _ _ _ Estys); reflexivity).
  assert (Tys : forall h, In h R -> exists ts, lookup tys h = Some ts).
  { intros h Hh. rewrite (lookup_tys _ _ tys Htys h Hh).
    apply In_nth_error in Hh as [r Er].
    destruct (all_some_nth_error _ _ _ _ _ Htys Er) as (y & Ey & _).
    destruct (cols (decls p) h) as [ts|]; [eauto | discriminate]. }
  (* the initial definitions *)
  set (cidx := combine states (seq n k)).
  set (encs := map (enc_c tys cidx) (combine R (seq 0 n))).
  set (C0 := mk_cctx (combine R (seq (n + nc) n)) tys).
  assert (Lencs : length encs = n) by (unfold encs; rewrite length_map, length_combine, length_seq, PeanoNat.Nat.min_id; reflexivity).
  set (ds0 := gs_defs (ms_g ms0)).
  assert (Ed0 : exists rest, ds0 = encs ++ map (fun j => view (n + j)) (seq 0 (k + m)) ++ rest).
  { unfold ds0, ms0. cbn [ms_g gs_defs]. eexists. reflexivity. }
  destruct Ed0 as [rest0 Ed0].
  assert (Enc0 : forall r h, nth_error R r = Some h -> nth_error ds0 r = Some (enc_c tys cidx (h, r))).
  { intros r h Er. rewrite Ed0. apply nth_app_some. unfold encs. rewrite nth_error_map.
    assert (Lr : r < n) by (apply nth_error_Some; congruence).
    rewrite (nth_error_combine' _ _ _ _ _ Er (nth_error_seq' 0 n r Lr)). reflexivity. }
  assert (View0 : forall K, K < k + m -> nth_error ds0 (n + K) = Some (view (n + K))).
  { intros K LK. rewrite Ed0, nth_error_app2 by lia. replace (n + K - length encs) with K by lia.
    apply nth_app_some. rewrite nth_error_map, nth_error_seq' by exact LK. reflexivity. }
  assert (LV0 : n + (k + m) <= length ds0) by (rewrite Ed0, !length_app, length_map, length_seq; lia).
  assert (Ng0 : gs_ng (ms_g ms0) = B + length ds0).
  { unfold ds0, ms0, B. cbn [ms_g gs_ng gs_defs]. rewrite !length_app, !length_map, !length_seq, length_combine, length_seq.
    cbn [length]. rewrite PeanoNat.Nat.min_id. fold n. fold nc. lia. }
  assert (Ctx0 : gs_ctx (ms_g ms0) = C0) by reflexivity.
  assert (T0 : forall h T, tabof C0 h = Some T -> exists r, T = B + r /\ nth_error R r = Some h /\ r < n).
  { intros h T ET. unfold tabof, C0 in ET. cbn [cc_tab] in ET.
    destruct (lookup_combine_seq_inv _ _ _ _ _ ET) as (r & Er & ->). exists r.
    split; [unfold B; lia |]. split; [exact Er | apply nth_error_Some; congruence]. }
  set (hty := fun h => match lookup tys h with Some ts => ts | None => [] end).
  (* the strata *)
  destruct (wstrata_shape hty fuel (decls p) (strata p) ms0 ms1 B n k H [] Hf E1 Hsep Ng0
    ltac:(unfold ms0; cbn [ms_cache]; f_equal; unfold B; f_equal; lia) NdH
    ltac:(intros rs h Hrs' Hc Hh; unfold H, wheads; apply in_flat_map; exists rs; split; [exact Hrs' |];
          rewrite Hc; apply hs_heads; exact Hh)
    View0 LV0
    ltac:(intros rs h T Hrs' Hh ET; rewrite Ctx0 in ET; destruct (T0 h T ET) as (r & -> & Er & Lr);
          exists r; split; [reflexivity |]; split; [exact Lr |];
          assert (HR : In h R) by exact (nth_error_In _ _ Er);
          destruct (Tys h HR) as [ts Ets]; unfold enc_hd; fold ds0; rewrite (Enc0 r h Er);
          unfold hty; rewrite Ets; apply f_equal, enc_c_head; [exact Ets |];
          intros Hc; apply map_fst_combine_le in Hc;
          unfold heads in Hh; apply in_map_iff in Hh as [ru [<- Hru]];
          apply (strata_head_not_state p ru Hwf ltac:(apply in_concat; eauto));
          unfold states in Hc; apply filter_In in Hc as [_ Hc];
          destruct (grole_of (decls p) (head ru)) as [[]|]; congruence))
    as (Ng1 & [m1 Ed1] & Ec1 & Fr1 & Hd1).
  (* the next state *)
  set (hsF := combine states (combine (seq (n + nc + n) k) sins)) in E2.
  assert (StNotHead : forall h, In h states -> ~ In h (flat_map heads (strata p))).
  { intros h Hs Hh. apply in_flat_map in Hh as [rs [Hrs' Hh]].
    unfold heads in Hh. apply in_map_iff in Hh as [ru [<- Hru]].
    apply (strata_head_not_state p ru Hwf ltac:(apply in_concat; eauto)).
    unfold states in Hs. apply filter_In in Hs as [_ Hs].
    destruct (grole_of (decls p) (head ru)) as [[]|]; congruence. }
  destruct (skip_next_shape (gs_ctx (ms_g ms1)) _ _ _ hsF B n ds0 hsF 0 (ms_g ms1) [] s2 nexts E2 eq_refl Ng1
    ltac:(exists m1; exact Ed1) ltac:(lia) eq_refl)
    as ([m2 Ed2] & Ng2 & Nx).
  { intros j h c i Ej. unfold hsF in Ej.
    destruct (nth_error_combine_inv _ _ _ _ _ Ej) as [Eh Eci].
    destruct (nth_error_combine_inv _ _ _ _ _ Eci) as [Ec Ei].
    assert (Lj : j < k) by (apply nth_error_Some; congruence).
    rewrite nth_error_seq' in Ec by exact Lj. injection Ec as <-.
    split; [unfold B; lia |]. split; [lia |]. split; [apply View0; lia |].
    assert (HS : In h states) by exact (nth_error_In _ _ Eh).
    assert (HR : In h R) by (unfold states in HS; apply filter_In in HS as [HS _]; exact HS).
    destruct (Tys h HR) as [ts Ets].
    assert (ETc : tabof (gs_ctx (ms_g ms1)) h = tabof C0 h) by (rewrite (Fr1 h (StNotHead h HS)); reflexivity).
    apply In_nth_error in HR as [r Er].
    assert (Lr : r < n) by (apply nth_error_Some; congruence).
    exists r. split; [rewrite ETc; unfold tabof, C0; cbn [cc_tab]; rewrite (lookup_combine_seq_nth _ _ _ _ _ NdR Lr Er); reflexivity |].
    split; [exact Lr |]. exists ts. rewrite (Enc0 r h Er).
    rewrite (enc_c_state _ _ _ _ _ (n + j) Ets); [reflexivity |].
    unfold cidx. rewrite (lookup_combine_seq_nth _ _ _ _ _ NdS Lj Eh). reflexivity. }
  { intros j x Ex. destruct j; discriminate. }
  (* the next tables *)
  destruct (skip_next_ok _ _ _ _ _ _ _ _ _ E2) as [ds2' [tl [_ [_ [Ectx2 [Hn [Ltl _]]]]]]].
  cbn [app] in Hn. subst nexts.
  assert (Ltl' : length tl = k) by (rewrite Ltl; unfold hsF; rewrite !length_combine, length_seq, Lsins; lia).
  set (rels := states ++ H).
  set (rf := fun K => match tabof C0 (nth K rels String.EmptyString) with Some T => T - B | None => 0 end).
  assert (Rf : forall K r, K < k + m -> tabof C0 (nth K rels String.EmptyString) = Some (B + r) -> rf K = r).
  { intros K r LK E. unfold rf. rewrite E. lia. }
  set (ds := gs_defs s2 ++ [one_row (map (fun ir => match lookup (combine states tl) (fst ir) with
                               | Some (_, ga, gl) => gor (nonempty_in (snd ir))
                                                       (gor (XMatchL (XGlob ga) gfalse gtrue) (XMatchL (XGlob gl) gfalse gtrue))
                               | None => nonempty_in (snd ir)
                               end) (combine R (seq 0 n)) ++ [gtrue])]).
  exists (map (fun tt => dec_table (fst tt) (snd tt)) outt
            ++ (map (fun x => XGlob (snd (fst x))) tl ++ nils (S m))
            ++ (map (fun x => XGlob (snd x)) tl ++ nils (S m))).
  exists (map (fun x => fst (fst x)) tl ++ hT ++ [gs_ng s2]), k, htys, rf.
  assert (LhT : length hT = m) by (rewrite (all_some_length' _ _ _ EhT); reflexivity).
  split; [rewrite !map_app, map_map, <- !app_assoc; reflexivity |].
  split; [rewrite !length_app, length_map, Ltl', LhT; cbn [length]; fold nc; lia |].
  split; [fold nc; lia |].
  fold nc. fold B.
  assert (DsP : forall j x, nth_error (gs_defs s2) j = Some x -> nth_error ds j = Some x)
    by (intros j x E; exact (nth_app_some _ _ _ _ E)).
  split.
  { intros K LK. assert (LK' : K < length tl) by lia.
    destruct (nth_error tl K) as [x|] eqn:Ex; [| apply nth_error_None in Ex; lia].
    destruct (Nx K x Ex) as (ji & r & Exj & Sh & Tr).
    exists ji. split; [rewrite nth_error_app1 by (rewrite length_map; exact LK'); rewrite nth_error_map, Ex; cbn [option_map]; rewrite Exj; reflexivity |].
    replace (rf K) with r.
    - unfold ds in Sh |- *. exact (st_shape_app _ _ _ _ _ _ _ Sh).
    - destruct (nth_error states K) as [h|] eqn:Eh; [| apply nth_error_None in Eh; lia].
      destruct (nth_error (combine (seq (n + nc + n) k) sins) K) as [ci|] eqn:Eci.
      2: { apply nth_error_None in Eci. rewrite length_combine, length_seq, Lsins in Eci. lia. }
      destruct ci as [c i].
      pose proof (Tr h c i ltac:(unfold hsF; exact (nth_error_combine' _ _ _ _ _ Eh Eci))) as ETr.
      symmetry. apply Rf; [lia |]. unfold rels. rewrite app_nth1 by lia. rewrite (List.nth_error_nth _ _ _ Eh).
      rewrite <- ETr. rewrite (Fr1 h (StNotHead h (nth_error_In _ _ Eh))). reflexivity. }
  split.
  { intros i ts Ets.
    assert (Li : i < m) by (rewrite <- Lhtys; apply nth_error_Some; congruence).
    destruct (nth_error H i) as [h|] eqn:Eh; [| apply nth_error_None in Eh; lia].
    destruct (wheads_in p h (nth_error_In _ _ Eh)) as (rs & Hrs' & Hc & Hh).
    destruct (Hd1 rs i h Hrs' Hc Eh Hh) as (ji & r & E1h & E0h & Sh).
    exists ji. split.
    - rewrite nth_error_app2 by (rewrite length_map; lia). rewrite length_map.
      replace (k + i - length tl) with i by lia. rewrite nth_error_app1 by lia.
      destruct (all_some_nth_error _ _ _ _ _ EhT Eh) as (g & Eg & EhTi). rewrite EhTi. rewrite Ectx2 in Eg.
      rewrite E1h in Eg. injection Eg as <-. reflexivity.
    - split.
      + assert (Ehty : hty h = ts).
        { unfold hty. destruct (all_some_nth_error _ _ _ _ _ Ehtys Eh) as (ts' & Ets' & Ei'). rewrite Ets in Ei'.
          injection Ei' as <-. rewrite Ets'. reflexivity. }
        rewrite <- Ehty. replace (rf (k + i)) with r.
        * unfold ds. rewrite Ed2. rewrite <- app_assoc. exact (hd_shape_app _ _ _ _ _ _ _ _ Sh).
        * symmetry. apply Rf; [lia |]. unfold rels. rewrite app_nth2 by lia. replace (k + i - length states) with i by lia.
          rewrite (List.nth_error_nth _ _ _ Eh). rewrite <- Ctx0. exact E0h.
      + rewrite nth_error_app2 by (rewrite length_map, length_combine, length_seq; lia).
        rewrite length_map, length_combine, length_seq, Lstys.
        rewrite PeanoNat.Nat.min_id. replace (k + i - k) with i by lia.

        rewrite nth_error_app1 by (rewrite length_map; lia). rewrite nth_error_map.
        rewrite Ets. reflexivity. }
  split.
  { exists (length (gs_defs s2)). split.
    - rewrite nth_error_app2 by (rewrite length_map; lia). rewrite length_map.
      replace (k + length htys - length tl) with (length hT + 0) by lia.
      rewrite nth_error_app2 by lia. replace (length hT + 0 - length hT) with 0 by lia.
      cbn [nth_error]. rewrite Ng2. reflexivity.
    - split; [unfold ds; rewrite length_app; cbn [length]; lia |].
      eexists. unfold ds. rewrite nth_error_app2 by lia. rewrite PeanoNat.Nat.sub_diag. reflexivity. }
  split.
  { assert (NdRels : NoDup rels).
    { unfold rels. apply NoDup_app; [exact NdS | exact NdH |]. intros x Hs Hh. exact (SnotH x Hh Hs). }
    assert (Mem : forall K, K < k + m -> exists r, tabof C0 (nth K rels String.EmptyString) = Some (B + r)).
    { intros K LK. destruct (PeanoNat.Nat.lt_ge_cases K k) as [Lk | Lk].
      - unfold rels. rewrite app_nth1 by lia.
        assert (HS : In (nth K states String.EmptyString) states) by (apply nth_In; lia).
        assert (HR : In (nth K states String.EmptyString) R) by (unfold states in HS; apply filter_In in HS as [HS _]; exact HS).
        apply In_nth_error in HR as [r Er].
        exists r. unfold tabof, C0. cbn [cc_tab].
        assert (Lr : r < n) by (unfold n; apply nth_error_Some; congruence).
        rewrite (lookup_combine_seq_nth R (n + nc) n r _ NdR Lr Er). reflexivity.
      - unfold rels. rewrite app_nth2 by lia.
        destruct (nth_error H (K - length states)) as [h|] eqn:Eh; [| apply nth_error_None in Eh; lia].
        rewrite (List.nth_error_nth _ _ _ Eh).
        destruct (wheads_in p h (nth_error_In _ _ Eh)) as (rs & Hrs' & Hc & Hh).
        destruct (Hd1 rs _ h Hrs' Hc Eh Hh) as (ji & r & _ & E0h & _).
        exists r. rewrite <- Ctx0. exact E0h. }
    intros K K' LK LK' E.
    destruct (Mem K ltac:(lia)) as [r Er]. destruct (Mem K' ltac:(lia)) as [r' Er'].
    rewrite (Rf K r ltac:(lia) Er), (Rf K' r' ltac:(lia) Er') in E. subst r'.
    destruct (T0 _ _ Er) as (r1 & E1r & Rr1 & _). destruct (T0 _ _ Er') as (r2 & E2r & Rr2 & _).
    assert (Er12 : r1 = r2) by lia. subst r2. rewrite Rr1 in Rr2. injection Rr2 as Eq.
    assert (Lrels : length rels = k + m) by (unfold rels; rewrite length_app; reflexivity).
    apply (nodup_nth_inj rels K K' (nth K rels String.EmptyString) NdRels).
    - apply List.nth_error_nth'. lia.
    - rewrite Eq. apply List.nth_error_nth'. lia. }
  reflexivity.
Qed.

Timeout 300 Print Assumptions genw_prov_shape.
