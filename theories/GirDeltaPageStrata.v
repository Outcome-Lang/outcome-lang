(** * Kept ordered lists for pages: the strata

    [kstrata]'s strata each satisfy [kspec]: [GirSkipW.wspec] with a
    predicate on the globals and the database before ([Q]) and after
    ([Q']), and without the promise that the context keeps every table (the
    collect's head leaves it). [flag_wrap] is [GirSkipW.plain_stratum_ok]'s
    argument for any code after the stratum's dirty flag. *)

From Stdlib Require Import ZArith String List Bool Lia Sorting.Sorted.
From OC Require Import Types Order Expr Rules Safety Semantics Plan Incr IncrProof Gir GirFacts GirGen GirProof GirCarried GirSkip GirSkipW GirDeltaSub GirDelta GirDeltaPage GirDeltaPageSem GirDeltaPageCode GirDeltaPageWin.
Import ListNotations.

(** ** Specs *)

(** A stratum's code after its flag. *)
Definition kcode (fuel : nat) (rs : list rule) (Q Q' : list gv -> db -> Prop) (s s' : gstate) : Prop :=
  exists ds, gs_defs s' = gs_defs s ++ ds /\ gs_ng s' = gs_ng s + length ds /\ cc_ty (gs_ctx s') = cc_ty (gs_ctx s) /\
    forall G d, length G = gs_ng s -> tabs_ok G (gs_ctx s) d -> arity_ok (gs_ctx s) d -> StronglySorted flt d -> Q G d ->
    forall G', run_defs G ds = Some G' ->
    exists d', saturate fuel rs d = Some d' /\ StronglySorted flt d' /\ length G' = gs_ng s' /\
      tabs_ok G' (gs_ctx s') d' /\ arity_ok (gs_ctx s') d' /\ Q' G' d'.

(** A stratum. *)
Definition kspec (fuel : nat) (ms : mstate) (rs : list rule) (ms' : mstate) (Q Q' : list gv -> db -> Prop) : Prop :=
  exists ds, gs_defs (ms_g ms') = gs_defs (ms_g ms) ++ ds /\ gs_ng (ms_g ms') = gs_ng (ms_g ms) + length ds /\
    cc_ty (gs_ctx (ms_g ms')) = cc_ty (gs_ctx (ms_g ms)) /\
    ms_cache ms' = ms_cache ms /\ ms_valid ms' = ms_valid ms /\
    forall G d vb, length G = gs_ng (ms_g ms) -> tabs_ok G (gs_ctx (ms_g ms)) d -> arity_ok (gs_ctx (ms_g ms)) d ->
      StronglySorted flt d -> flags_ok G (ms_flags ms) -> nth_error G (ms_valid ms) = Some (GB vb) -> Q G d ->
      (vb = true -> exists ss dfp dp, cached G (ms_cache ms) dfp /\ arity_ok (gs_ctx (ms_g ms)) dfp /\
         StronglySorted flt dp /\ run_strata fuel (rs :: ss) dp = Some dfp /\ synced G (ms_flags ms) d dp /\
         (forall h, In h (heads rs) -> ~ In h (flat_map heads ss))) ->
      forall G', run_defs G ds = Some G' ->
      exists d', saturate fuel rs d = Some d' /\ StronglySorted flt d' /\ length G' = gs_ng (ms_g ms') /\
        tabs_ok G' (gs_ctx (ms_g ms')) d' /\ arity_ok (gs_ctx (ms_g ms')) d' /\ flags_ok G' (ms_flags ms') /\ Q' G' d' /\
        (vb = true -> forall ss dfp dp, cached G (ms_cache ms) dfp -> StronglySorted flt dp ->
           run_strata fuel (rs :: ss) dp = Some dfp -> synced G (ms_flags ms) d dp ->
           (forall h, In h (heads rs) -> ~ In h (flat_map heads ss)) ->
           exists dp', saturate fuel rs dp = Some dp' /\ run_strata fuel ss dp' = Some dfp /\
             StronglySorted flt dp' /\ synced G' (ms_flags ms') d' dp').

Definition stable (Q : list gv -> db -> Prop) : Prop := forall G x d, Q G d -> Q (G ++ [x]) d.

(** The flag, then code that computes the stratum: [plain_stratum]'s argument. *)
Theorem flag_wrap : forall fuel ms rs s2 Q Q', 0 < fuel -> stable Q ->
  let anyf := XIf (XGlob (ms_valid ms)) (any_flag (ms_flags ms) (stratum_rels rs)) gtrue in
  kcode fuel rs Q Q' (add_def (ms_g ms) anyf) s2 ->
  kspec fuel ms rs (mk_mstate s2 (map (fun h => (h, gs_ng (ms_g ms))) (dedup_rels (map head rs)) ++ ms_flags ms) (ms_cache ms) (ms_valid ms)) Q Q'.
Proof.
  intros fuel [s F Cc gv] rs s2 Q Q' Hfu HQ anyf Hc. cbn [ms_g ms_flags ms_cache ms_valid] in *.
  set (s1 := add_def s anyf) in *.
  destruct Hc as [ds' [Hds' [Hng' [Hty' Hsem']]]].
  set (hs := dedup_rels (map head rs)) in *.
  exists (anyf :: ds'). unfold kspec. cbn [ms_g ms_flags ms_cache ms_valid].
  split; [rewrite Hds'; unfold s1, add_def; cbn [gs_defs]; rewrite <- app_assoc; reflexivity |].
  split; [rewrite Hng'; unfold s1, add_def; cbn [gs_ng length]; lia |].
  split; [rewrite Hty'; reflexivity |].
  split; [reflexivity |]. split; [reflexivity |].
  intros G d vb HG Ht Ha Sd Hfl Hvb Hq Hpre G' HG'.
  destruct (any_flag_ok G [] F (stratum_rels rs) Hfl) as [b0 [Eb0 [Fb0 _]]].
  set (bd := if vb then b0 else true).
  assert (Ea : geval G [] anyf = Some (GB bd)).
  { unfold anyf. rewrite geval_if. cbn [geval]. rewrite Hvb. unfold bd. destruct vb; [exact Eb0 | reflexivity]. }
  rewrite run_defs_cons, Ea in HG'.
  set (G1 := G ++ [GB bd]) in *.
  assert (LG1 : length G1 = gs_ng s1) by (unfold G1, s1, add_def; rewrite length_app, HG; cbn; lia).
  assert (HG1 : nth_error G1 (gs_ng s) = Some (GB bd)) by (unfold G1; rewrite nth_error_app2, HG, PeanoNat.Nat.sub_diag by lia; reflexivity).
  destruct (Hsem' G1 d LG1 (tabs_ok_app G _ (gs_ctx s) d Ht) Ha Sd (HQ G (GB bd) d Hq) G' HG') as [d' [Hsat [Sd' [LG' [Ht' [Ha' Hq']]]]]].
  destruct (run_defs_prefix ds' G1 G' HG') as [G2 EG'].
  assert (Hpref : forall x g, nth_error G x = Some g -> nth_error G' x = Some g).
  { intros x g Hx. rewrite EG'. unfold G1. rewrite <- app_assoc. apply nth_error_app_l, Hx. }
  assert (Hgd : nth_error G' (gs_ng s) = Some (GB bd)) by (rewrite EG'; apply nth_error_app_l, HG1).
  assert (Hlk : forall x f, lookup (map (fun h => (h, gs_ng s)) hs ++ F) x = Some f ->
            (In x hs /\ f = gs_ng s) \/ (~ In x hs /\ lookup F x = Some f)).
  { intros x f Hf. rewrite lookup_app, lookup_const in Hf.
    destruct (existsb (String.eqb x) hs) eqn:E.
    - left. injection Hf as <-. split; [apply existsb_eqb_in, E | reflexivity].
    - right. split; [intros Hx; apply existsb_eqb_in in Hx; congruence | exact Hf]. }
  assert (Hnh : forall x, ~ In x hs -> ~ In x (heads rs)) by (intros x Hx H; apply Hx, hs_heads, H).
  exists d'. split; [exact Hsat |]. split; [exact Sd' |]. split; [exact LG' |].
  split; [exact Ht' |]. split; [exact Ha' |].
  split.
  { intros x f Hf. destruct (Hlk x f Hf) as [[_ ->] | [_ Hf']]; [eauto |].
    destruct (Hfl x f Hf') as [b Hb]. exists b. exact (Hpref f _ Hb). }
  split; [exact Hq' |].
  intros Evb ss dfp dp Hca Sdp Hrs2 Hsy Hsep. cbn [run_strata] in Hrs2.
  destruct (saturate fuel rs dp) as [dp'|] eqn:Hsat'; [| discriminate].
  assert (Sdp' : StronglySorted flt dp') by exact (saturate_sorted' _ _ _ _ Sdp Hsat').
  exists dp'. split; [reflexivity |]. split; [exact Hrs2 |]. split; [exact Sdp' |].
  intros x f Hf Hff. destruct (Hlk x f Hf) as [[Hin ->] | [Hin Hf']].
  - rewrite Hgd in Hff. injection Hff as Hbd. unfold bd in Hbd. rewrite Evb in Hbd.
    assert (Hsame : same_on (rs_rels rs) d dp).
    { intros y vs Hy. rewrite <- stratum_rels_in in Hy.
      destruct (Fb0 Hbd y Hy) as [f' [Hf'' Gf']]. exact (Hsy y f' Hf'' Gf' y vs eq_refl). }
    pose proof (saturate_ref_frame fuel rs d dp Sd Sdp Hsame) as Hfr.
    rewrite <- !saturate_eq, Hsat, Hsat' in Hfr.
    intros y vs ->. apply Hfr. unfold rs_rels. apply in_app_iff. right. apply hs_heads. exact Hin.
  - assert (Hff' : nth_error G f = Some (GB false)).
    { destruct (Hfl x f Hf') as [b Hb]. rewrite (Hpref f _ Hb) in Hff. injection Hff as ->. exact Hb. }
    apply (same_trans _ d' d dp'); [apply same_sym, (saturate_other fuel rs d d' Hsat x (Hnh x Hin)) |].
    apply (same_trans _ d dp dp'); [exact (Hsy x f Hf' Hff') | exact (saturate_other fuel rs dp dp' Hsat' x (Hnh x Hin))].
Qed.

(** [wstratum]'s strata, for any predicates that the stratum keeps. *)
Lemma wstratum_kspec : forall fuel D ms rs ms' (Q Q' : list gv -> db -> Prop), 0 < fuel -> wstratum fuel D ms rs = Some ms' ->
  (forall G G' d d', Q G d -> (forall x g, nth_error G x = Some g -> nth_error G' x = Some g) ->
     saturate fuel rs d = Some d' -> Q' G' d') ->
  kspec fuel ms rs ms' Q Q'.
Proof.
  intros fuel D ms rs ms' Q Q' Hfu H HQ. destruct (wstratum_ok fuel D ms rs ms' Hfu H) as [ds [Hds [Hng [Hty [_ [Hca [Hva Hsem]]]]]]].
  exists ds. split; [exact Hds |]. split; [exact Hng |]. split; [exact Hty |]. split; [exact Hca |]. split; [exact Hva |].
  intros G d vb HG Ht Ha Sd Hfl Hvb Hq Hpre G' HG'.
  destruct (Hsem G d vb HG Ht Ha Sd Hfl Hvb Hpre G' HG') as [d' [Hsat [Sd' [LG' [Ht' [Ha' [Hfl' Hsy]]]]]]].
  exists d'. split; [exact Hsat |]. split; [exact Sd' |]. split; [exact LG' |]. split; [exact Ht' |]. split; [exact Ha' |].
  split; [exact Hfl' |]. split; [| exact Hsy].
  apply (HQ G G' d d' Hq); [| exact Hsat].
  intros x g Hx. destruct (run_defs_prefix ds G G' HG') as [G2 ->]. apply nth_error_app_l, Hx.
Qed.

(** ** One non-recursive rule *)

Lemma reads_own_one : forall r, ~ In (head r) (body_rels (body r)) -> reads_own [r] = false.
Proof.
  intros r H. unfold reads_own. cbn [heads map existsb]. rewrite orb_false_r.
  apply not_true_iff_false. intros E. apply existsb_exists in E as [l [Hl E]].
  destruct l as [x ps|x ps| | |]; try discriminate; cbn in E; rewrite orb_false_r in E; apply String.eqb_eq in E; subst x;
    apply H; apply (body_rels_lit _ _ ps); auto.
Qed.

Lemma saturate_one : forall D fuel r d, 0 < fuel -> check_rule D r = true -> reads_own [r] = false ->
  exists d', saturate fuel [r] d = Some d' /\ forall f, In f d' <-> In f d \/ consequence (in_db d) r f.
Proof.
  intros D fuel r d Hf Hc Ho. rewrite saturate_eq. destruct fuel as [|n]; [lia |]. cbn [saturate_ref].
  destruct (apply_all_spec d [r] d) as [Hall _]. destruct (apply_all d [r] d) as [d' ch] eqn:E. cbn in Hall.
  rewrite Ho. cbn. exists d'. split; [reflexivity |]. intros f. rewrite Hall. cbn [flat_map]. rewrite app_nil_r.
  rewrite (apply_rule_iff D r d f Hc). reflexivity.
Qed.

(** ** What the kept lists and the collect's facts stand for *)

(** A kept list's rows: the leaves of the source rows [vss], sorted. *)
Definition krep (ls : list leaf) (vss : list (list value)) (F : list gv) : Prop :=
  exists wss, all_some (map row_args F) = Some wss /\ StronglySorted rlt wss /\
    Forall (fun ws => length ws = length ls) wss /\
    (forall ws, In ws wss <-> exists vs, In vs vss /\ kvals ls vs = Some ws).

(** The collect's facts, once its stratum ran. *)
Definition newest_ok (ps : pspec) (d : db) : Prop :=
  forall vs, In (ps_hc ps, vs) d <-> exists rv, key_rows (ps_in ps) (ps_ka ps) (ps_np ps) d rv /\
    cvals (ps_lv ps) (ps_src ps) d <> [] /\ vs = [rv; list_to_value (canon (cvals (ps_lv ps) (ps_src ps) d))].

(** Each page's kept list at its globals, standing for its source's rows
    when the tick's inputs have none of them. *)
Definition KF (PK : list (pspec * kglob)) (G : list gv) (d : db) : Prop :=
  forall ps kg, In (ps, kg) PK -> exists KB KP KM ivs,
    nth_error G (kg_b kg) = Some (GA KB) /\ nth_error G (kg_p kg) = Some (GA KP) /\ nth_error G (kg_m kg) = Some (GA KM) /\
    oinv KB KP KM /\ nth_error G (kg_in kg) = Some (raw_rows ivs) /\
    (ivs = [] -> krep (ps_lv ps) (rel_args (ps_src ps) d) (oview KB KP KM)).

(** Each page's collect facts, once no stratum left defines them. *)
Definition KN (PK : list (pspec * kglob)) (ss : list (list rule)) (d : db) : Prop :=
  forall ps kg, In (ps, kg) PK -> ~ In (ps_hc ps) (heads (concat ss)) -> newest_ok ps d.

Definition KQ (PK : list (pspec * kglob)) (ss : list (list rule)) (G : list gv) (d : db) : Prop := KF PK G d /\ KN PK ss d.

(** What the strata say of each page: no stratum defines its request or
    source relation; its collect and window are singleton strata of the
    shapes it was found in. *)
Definition pk_ok (D : list reldecl) (PK : list (pspec * kglob)) (ss : list (list rule)) : Prop :=
  forall ps kg, In (ps, kg) PK ->
    (forall rs r, In rs ss -> In r rs -> head r <> ps_src ps /\ head r <> ps_in ps) /\
    (forall rs r, In rs ss -> In r rs -> head r = ps_hc ps ->
       rs = [r] /\ check_rule D r = true /\
       coll_parts r = Some (ps_hc ps, ps_in ps, ps_ka ps, ps_np ps, ps_src ps, ps_ns ps, ps_lv ps) /\
       (exists th, cols D (ps_hc ps) = Some th /\ length th = 2)) /\
    (forall rs r, In rs ss -> In r rs -> head r = ps_hw ps ->
       rs = [r] /\ check_rule D r = true /\
       win_parts (ps_hc ps) (ps_in ps) (ps_ka ps) (length (ps_lv ps)) r = Some (ps_hw ps, ps_np ps, ps_lo ps, ps_hi ps, ps_hs ps) /\
       hs_ok (ps_np ps) (length (ps_lv ps)) (ps_hs ps) /\ cols D (ps_hw ps) = Some (ps_hts ps) /\
       length (ps_hs ps) = length (ps_hts ps)) /\
    cols D (ps_src ps) = Some (ps_ts ps) /\ ps_ns ps = length (ps_ts ps) /\ ps_lv ps <> [].

Lemma pk_ok_tail : forall D PK rs ss, pk_ok D PK (rs :: ss) -> pk_ok D PK ss.
Proof.
  intros D PK rs ss H ps kg Hp. destruct (H ps kg Hp) as [H1 [H2 [H3 H4]]].
  split; [intros rs' r Hr; apply H1; right; exact Hr |].
  split; [intros rs' r Hr; apply H2; right; exact Hr |].
  split; [intros rs' r Hr; apply H3; right; exact Hr | exact H4].
Qed.

(** The collect's facts depend on its head, request and source relations only. *)
Lemma newest_frame : forall ps d d', same_on (fun y => y = ps_hc ps \/ y = ps_in ps \/ y = ps_src ps) d d' ->
  newest_ok ps d -> newest_ok ps d'.
Proof.
  intros ps d d' Hs H vs.
  assert (Ek : forall rv, key_rows (ps_in ps) (ps_ka ps) (ps_np ps) d rv <-> key_rows (ps_in ps) (ps_ka ps) (ps_np ps) d' rv).
  { intros rv. unfold key_rows. split; intros [ivs [Hi R]]; exists ivs; (split; [apply Hs; auto | exact R]); apply Hs; auto. }
  assert (Ei : forall v, In v (cvals (ps_lv ps) (ps_src ps) d) <-> In v (cvals (ps_lv ps) (ps_src ps) d')).
  { intros v. rewrite !in_cvals. split; intros [w [Hw E]]; exists w; (split; [apply Hs; auto | exact E]); apply Hs; auto. }
  assert (Ec : canon (cvals (ps_lv ps) (ps_src ps) d) = canon (cvals (ps_lv ps) (ps_src ps) d')).
  { apply sorted_unique; [apply canon_sorted | apply canon_sorted |]. intros v. rewrite !canon_in. apply Ei. }
  assert (En : cvals (ps_lv ps) (ps_src ps) d <> [] <-> cvals (ps_lv ps) (ps_src ps) d' <> []).
  { assert (Ne : forall (l : list value), l <> [] <-> exists v, In v l)
      by (intros [|v l]; split; [intros N; contradiction | intros [v []] | intros _; exists v; left; reflexivity | discriminate]).
    rewrite !Ne. split; intros [v Hv]; exists v; apply Ei; exact Hv. }
  rewrite <- (Hs (ps_hc ps) vs) by auto. rewrite (H vs), Ec. split; intros [rv [Hk [N R]]]; exists rv;
    (split; [apply Ek; exact Hk | split; [apply En; exact N | exact R]]).
Qed.

(** The same, from the collect's facts described over an earlier database. *)
Lemma newest_from : forall ps d d', same_on (fun y => y = ps_in ps \/ y = ps_src ps) d d' ->
  (forall vs, In (ps_hc ps, vs) d' <-> exists rv, key_rows (ps_in ps) (ps_ka ps) (ps_np ps) d rv /\
     cvals (ps_lv ps) (ps_src ps) d <> [] /\ vs = [rv; list_to_value (canon (cvals (ps_lv ps) (ps_src ps) d))]) ->
  newest_ok ps d'.
Proof.
  intros ps d d' Hs H vs.
  assert (Ek : forall rv, key_rows (ps_in ps) (ps_ka ps) (ps_np ps) d rv <-> key_rows (ps_in ps) (ps_ka ps) (ps_np ps) d' rv).
  { intros rv. unfold key_rows. split; intros [ivs [Hi R]]; exists ivs; (split; [apply Hs; auto | exact R]); apply Hs; auto. }
  assert (Ei : forall v, In v (cvals (ps_lv ps) (ps_src ps) d) <-> In v (cvals (ps_lv ps) (ps_src ps) d')).
  { intros v. rewrite !in_cvals. split; intros [w [Hw E]]; exists w; (split; [apply Hs; auto | exact E]); apply Hs; auto. }
  assert (Ec : canon (cvals (ps_lv ps) (ps_src ps) d) = canon (cvals (ps_lv ps) (ps_src ps) d')).
  { apply sorted_unique; [apply canon_sorted | apply canon_sorted |]. intros v. rewrite !canon_in. apply Ei. }
  assert (En : cvals (ps_lv ps) (ps_src ps) d <> [] <-> cvals (ps_lv ps) (ps_src ps) d' <> []).
  { assert (Ne : forall (l : list value), l <> [] <-> exists v, In v l)
      by (intros [|v l]; split; [intros N; contradiction | intros [v []] | intros _; exists v; left; reflexivity | discriminate]).
    rewrite !Ne. split; intros [v Hv]; exists v; apply Ei; exact Hv. }
  rewrite (H vs), Ec. split; intros [rv [Hk [N R]]]; exists rv;
    (split; [apply Ek; exact Hk | split; [apply En; exact N | exact R]]).
Qed.

Lemma tabof_drop : forall x C y, tabof (cc_drop x C) y = if String.eqb y x then None else tabof C y.
Proof.
  intros x [tb ty] y. unfold tabof, cc_drop. cbn [cc_tab].
  induction tb as [|[z i] tb IH]; [cbn; destruct (String.eqb y x); reflexivity |].
  cbn [filter fst]. destruct (String.eqb z x) eqn:Ez; cbn [negb].
  - rewrite IH. apply String.eqb_eq in Ez. subst z. destruct (String.eqb y x) eqn:E; [reflexivity |].
    cbn [lookup]. rewrite E. reflexivity.
  - cbn [lookup]. destruct (String.eqb y z) eqn:Eyz; [| exact IH].
    apply String.eqb_eq in Eyz. subst z. rewrite Ez. reflexivity.
Qed.

Lemma coll_parts_body : forall r hc Ir ka npc Sr ns ls, coll_parts r = Some (hc, Ir, ka, npc, Sr, ns, ls) ->
  head r = hc /\ body_rels (body r) = [Ir; Sr] /\ hc <> Ir /\ hc <> Sr.
Proof.
  intros r hc Ir ka npc Sr ns ls H. unfold coll_parts in H. destruct (ragg r) as [T|]; [| discriminate].
  destruct (head_args r) as [|[rv| | | | | | | | | | | | | |] [|]]; try discriminate.
  destruct (body r) as [|[Ir' psI| | | |] [|[Sr' psS| | | |] [|]]]; try discriminate.
  destruct (pvars psS); cbn [obind] in H; [| discriminate]. destruct (key_at rv 0 psI); cbn [obind] in H; [| discriminate].
  destruct (leaves_of l T); cbn [obind] in H; [| discriminate].
  destruct (distinct l && negb (existsb (String.eqb rv) l) && covers (length l) l0 && negb (String.eqb Ir' Sr')
            && negb (String.eqb (head r) Ir') && negb (String.eqb (head r) Sr')) eqn:E; [| discriminate].
  injection H as <- <- _ _ <- _ _. apply andb_true_iff in E as [E H2]. apply andb_true_iff in E as [_ H1].
  apply negb_true_iff in H1, H2. split; [reflexivity |]. split; [reflexivity |].
  split; intros X; [rewrite X, String.eqb_refl in H1 | rewrite X, String.eqb_refl in H2]; discriminate.
Qed.

(** ** The collect's stratum *)

Lemma kcoll_kcode : forall fuel D PK ss ms r ps kg T th,
  0 < fuel -> In (ps, kg) PK -> pk_ok D PK ([r] :: ss) -> head r = ps_hc ps ->
  tabof (gs_ctx (ms_g ms)) (ps_hc ps) = Some T ->
  tyof (gs_ctx (ms_g ms)) (ps_src ps) = Some (ps_ts ps) -> tyof (gs_ctx (ms_g ms)) (ps_hc ps) = Some th -> length th = 2 ->
  ~ In (ps_hc ps) (heads (concat ss)) ->
  let anyf := XIf (XGlob (ms_valid ms)) (any_flag (ms_flags ms) (stratum_rels [r])) gtrue in
  let s1 := add_def (ms_g ms) anyf in
  kcode fuel [r] (KQ PK ([r] :: ss)) (KQ PK ss) s1
    (mk_gstate (gs_defs s1 ++ [XIf (XPrim (PBin OEq) [XPrim PLen [XGlob T]; XConst (GI 0)]) gtrue XBail]) (S (gs_ng s1))
               (cc_drop (ps_hc ps) (gs_ctx (ms_g ms)))).
Proof.
  intros fuel D PK ss ms r ps kg T th Hfu Hin Hpk Hh HT HtS Hth Lth Hlate anyf s1.
  destruct (Hpk ps kg Hin) as [P1 [P2 [_ [_ [Ens _]]]]].
  destruct (P2 [r] r (or_introl eq_refl) (or_introl eq_refl) Hh) as [_ [Hck [Hcp _]]].
  destruct (coll_parts_body _ _ _ _ _ _ _ _ Hcp) as [_ [Hbr [Nhi Nhs]]].
  set (chk := XIf (XPrim (PBin OEq) [XPrim PLen [XGlob T]; XConst (GI 0)]) gtrue XBail).
  exists [chk]. split; [reflexivity |]. split; [cbn; lia |]. split; [reflexivity |].
  intros G d HG Ht Ha Sd [HF HN] G' HG'.
  change (gs_ctx s1) with (gs_ctx (ms_g ms)) in Ht, Ha.
  (* the check: the collect's head has no facts yet *)
  destruct (Ht (ps_hc ps) T HT) as [g [Hg [gs [-> Hgs]]]].
  cbn [run_defs] in HG'. destruct (geval G [] chk) as [v|] eqn:Ec; [| discriminate]. injection HG' as <-.
  assert (Hgs0 : gs = []).
  { unfold chk in Ec. rewrite geval_if, geval_prim in Ec. cbn [gevals] in Ec. rewrite geval_prim in Ec. cbn [gevals geval] in Ec.
    rewrite Hg in Ec. cbn [prim_sem] in Ec. destruct (in_range (Z.of_nat (length gs))); [| discriminate].
    cbn in Ec. destruct gs as [|x gs]; [reflexivity |]. cbn in Ec. discriminate. }
  subst gs. cbn in Hgs. injection Hgs as Hgs.
  assert (Hno : forall vs, ~ In (ps_hc ps, vs) d).
  { intros vs Hvs. assert (Hm : In vs (map snd (slice d (ps_hc ps)))) by (apply in_slice; exact Hvs). rewrite <- Hgs in Hm. destruct Hm. }
  (* the stratum *)
  assert (Hro : reads_own [r] = false) by (apply reads_own_one; rewrite Hbr, Hh; intros [E | [E | []]]; congruence).
  destruct (saturate_one D fuel r d Hfu Hck Hro) as [d' [Hsat Hd']].
  assert (Har : forall vs, In (ps_src ps, vs) d -> length vs = ps_ns ps).
  { intros vs Hvs. rewrite Ens. apply (Ha (ps_src ps) (ps_ts ps) (ps_src ps, vs) HtS). unfold slice. apply filter_In.
    split; [exact Hvs | apply String.eqb_refl]. }
  pose proof (fun f => coll_cons r _ _ _ _ _ _ _ d f Hcp Har) as Hcc.
  assert (Hsame : forall x vs, x <> ps_hc ps -> (In (x, vs) d' <-> In (x, vs) d)).
  { intros x vs Hx. rewrite Hd'. split; [intros [H0 | H0]; [exact H0 |] | intros H0; left; exact H0].
    apply Hcc in H0 as [rv [_ [_ E]]]. injection E as E _. contradiction. }
  pose proof (saturate_sorted' _ _ _ _ Sd Hsat) as Sd'.
  exists d'. split; [exact Hsat |]. split; [exact Sd' |]. split; [rewrite length_app, HG; cbn; lia |].
  split.
  { intros x T' HT'. cbn [gs_ctx] in HT'. rewrite tabof_drop in HT'. destruct (String.eqb x (ps_hc ps)) eqn:Ex; [discriminate |].
    apply String.eqb_neq in Ex. destruct (Ht x T' HT') as [g' [Hg' Hr']]. exists g'.
    split; [apply nth_error_app_l, Hg' |]. apply (trep_same x d d' g'); [| exact Sd | exact Sd' | exact Hr'].
    intros y vs ->. symmetry. apply Hsame, Ex. }
  split.
  { intros x ts f Hts Hf. assert (Hts2 : tyof (gs_ctx (ms_g ms)) x = Some ts) by exact Hts. clear Hts. rename Hts2 into Hts.
    unfold slice in Hf. apply filter_In in Hf as [Hf Ey]. destruct f as [y vs]. cbn in Ey. apply String.eqb_eq in Ey. subst y.
    apply Hd' in Hf as [Hf | Hf].
    - apply (Ha x ts (x, vs) Hts). unfold slice. apply filter_In. split; [exact Hf | apply String.eqb_refl].
    - apply Hcc in Hf as [rv [_ [_ E]]]. injection E as E1 E2. subst x vs. rewrite Hth in Hts. injection Hts as <-. cbn. lia. }
  split.
  - intros ps' kg' Hin'. destruct (HF ps' kg' Hin') as [KB [KP [KM [ivs [HB [HP [HM [Hinv [Hi Hk]]]]]]]]].
    exists KB, KP, KM, ivs. split; [apply nth_error_app_l, HB |]. split; [apply nth_error_app_l, HP |].
    split; [apply nth_error_app_l, HM |]. split; [exact Hinv |]. split; [apply nth_error_app_l, Hi |].
    intros E. replace (rel_args (ps_src ps') d') with (rel_args (ps_src ps') d); [exact (Hk E) |].
    rewrite !rel_args_slice. apply same_rows; [| exact Sd | exact Sd']. intros y vs ->. symmetry. apply Hsame.
    destruct (Hpk ps' kg' Hin') as [P1' _]. destruct (P1' [r] r (or_introl eq_refl) (or_introl eq_refl)) as [N1 _]. congruence.
  - intros ps' kg' Hin' Hl'. destruct (Hpk ps' kg' Hin') as [P1' [P2' _]].
    destruct (P1' [r] r (or_introl eq_refl) (or_introl eq_refl)) as [N1 N2].
    destruct (String.eqb_spec (ps_hc ps') (ps_hc ps)) as [E | E].
    + destruct (P2' [r] r (or_introl eq_refl) (or_introl eq_refl) ltac:(rewrite Hh; symmetry; exact E)) as [_ [_ [Hcp' _]]].
      rewrite Hcp in Hcp'. injection Hcp' as Q1 Q2 Q3 Q4 Q5 Q6 Q7.
      apply (newest_from ps' d d').
      * intros y vs Hy. symmetry. apply Hsame. destruct Hy as [-> | ->]; congruence.
      * intros vs. rewrite <- Q1, <- Q2, <- Q3, <- Q4, <- Q5, <- Q7, Hd'. split.
        -- intros [Hf | Hf]; [exfalso; exact (Hno vs Hf) |]. apply Hcc in Hf as [rv [Hk [Hn Ef]]]. injection Ef as Ef.
           exists rv. auto.
        -- intros [rv [Hk [Hn Ev]]]. right. apply Hcc. exists rv. split; [exact Hk |]. split; [exact Hn |]. rewrite Ev. reflexivity.
    + apply (newest_frame ps' d d').
      * intros y vs Hy. symmetry. apply Hsame. destruct Hy as [-> | [-> | ->]]; congruence.
      * apply (HN ps' kg' Hin'). cbn [concat heads map]. rewrite map_app. intros [X | X]; [apply E; rewrite <- X; exact Hh |].
        apply Hl'. exact X.
Qed.

(** ** The kept list is the collected list *)

Lemma nest_cmp : forall a b, length a = length b -> a <> [] -> value_cmp (nest a) (nest b) = vals_cmp a b.
Proof.
  induction a as [|x a IH]; intros b L N; [contradiction |]. destruct b as [|y b]; [discriminate |].
  cbn in L. injection L as L. destruct a as [|x' a'].
  - destruct b; [| discriminate]. cbn. destruct (value_cmp x y); reflexivity.
  - destruct b as [|y' b']; [discriminate |]. change (nest (x :: x' :: a')) with (VPair x (nest (x' :: a'))).
    change (nest (y :: y' :: b')) with (VPair y (nest (y' :: b'))). cbn [value_cmp vals_cmp].
    rewrite (IH (y' :: b') L ltac:(discriminate)). reflexivity.
Qed.

Lemma nest_inj : forall a b, length a = length b -> a <> [] -> nest a = nest b -> a = b.
Proof.
  intros a b L N E. apply vals_cmp_eq. rewrite <- (nest_cmp a b L N), E. apply value_cmp_refl.
Qed.

Lemma ss_nest : forall n wss, n <> 0 -> Forall (fun ws => length ws = n) wss -> StronglySorted rlt wss ->
  StronglySorted vlt (map nest wss).
Proof.
  intros n wss Hn F S. induction S as [|ws wss S IH Fa]; [constructor |].
  pose proof (Forall_inv F) as L. pose proof (Forall_inv_tail F) as F'. cbn beta in L.
  cbn [map]. constructor; [exact (IH F') |]. apply Forall_forall. intros x Hx. apply in_map_iff in Hx as [ws' [<- Hw]].
  assert (Lw' : length ws' = n) by exact (forall_in _ _ _ F' Hw).
  unfold vlt. rewrite (nest_cmp ws ws' ltac:(lia) ltac:(intros E; rewrite E in L; cbn in L; lia)).
  exact (forall_in _ _ _ Fa Hw).
Qed.

Lemma kvals_length : forall ls vs ws, kvals ls vs = Some ws -> length ws = length ls.
Proof. intros ls vs ws H. unfold kvals in H. rewrite (all_some_length _ _ H), length_map. reflexivity. Qed.

(** The collected list of a database whose source rows a kept list stands for. *)
Lemma krep_canon : forall ls Sr d F, ls <> [] -> krep ls (rel_args Sr d) F ->
  exists wss, all_some (map row_args F) = Some wss /\ Forall (fun ws => length ws = length ls) wss /\
    canon (cvals ls Sr d) = map nest wss.
Proof.
  intros ls Sr d F Hne [wss [Hw [Sw [Lw Iw]]]]. exists wss. split; [exact Hw |]. split; [exact Lw |].
  apply sorted_unique; [apply canon_sorted | apply (ss_nest (length ls)); [destruct ls; [contradiction | discriminate] | exact Lw | exact Sw] |].
  intros x. rewrite canon_in, in_cvals, in_map_iff. split.
  - intros [vs [Hvs Hx]]. unfold cval in Hx. destruct (kvals ls vs) as [ws|] eqn:Ek; [| discriminate].
    injection Hx as <-. exists ws. split; [reflexivity |]. apply Iw. exists vs. split; [apply in_rel_args, Hvs | exact Ek].
  - intros [ws [<- Hws]]. apply Iw in Hws as [vs [Hvs Ek]]. exists vs. split; [apply in_rel_args, Hvs |].
    unfold cval. rewrite Ek. reflexivity.
Qed.

(** ** The window's stratum *)

(** Every request row's window rows. *)
Lemma kwin_rows_ok : forall G ps kg nF elo ehi Tin Irows ivss KB KP KM res,
  cg_expr (ps_np ps) S (ps_lo ps) = Some elo -> cg_expr (ps_np ps) (fun i => S (S i)) (ps_hi ps) = Some ehi ->
  nth_error G (kg_b kg) = Some (GA KB) -> nth_error G (kg_p kg) = Some (GA KP) -> nth_error G (kg_m kg) = Some (GA KM) ->
  oinv KB KP KM -> Forall (fun g => exists gl, g = GT gl /\ length gl = length (ps_lv ps)) (oview KB KP KM) ->
  hs_ok (ps_np ps) (length (ps_lv ps)) (ps_hs ps) ->
  nth_error G nF = Some (GI (Z.of_nat (length (oview KB KP KM)))) ->
  nth_error G Tin = Some (GA Irows) -> all_some (map row_args Irows) = Some ivss ->
  Forall (fun vs => length vs = ps_np ps) ivss ->
  geval G [] (XFoldR (XPrim PToList [XGlob Tin]) XNil (kwin_row ps kg nF elo ehi)) = Some res ->
  exists rl, res = GL rl /\
    (forall l, In (GT l) Irows -> exists ivs lv hv, decs l = Some ivs /\
       teval ivs (ps_lo ps) = Some (VInt lv) /\ teval ivs (ps_hi ps) = Some (VInt hv)) /\
    (forall x, In x rl <-> exists l ivs lv hv k g, In (GT l) Irows /\ decs l = Some ivs /\
        teval ivs (ps_lo ps) = Some (VInt lv) /\ teval ivs (ps_hi ps) = Some (VInt hv) /\
        (lv <= Z.of_nat k < hv)%Z /\ nth_error (oview KB KP KM) k = Some g /\
        x = GT (map (hsrc_gv l (Z.of_nat k) g) (ps_hs ps))).
Proof.
  intros G ps kg nF elo ehi Tin Irows ivss KB KP KM res Clo Chi HB HP HM Hinv HF Hhs HnF HT Hiv Liv H.
  rewrite geval_foldr, (tolist_ga G [] Tin Irows HT) in H. cbn [geval] in H. clear HT.
  revert ivss res Hiv Liv H. induction Irows as [|row rows IH]; intros ivss res Hiv Liv H.
  - cbn in H. injection H as <-. exists []. split; [reflexivity |]. split; [intros l [] |]. intros x. split; [intros [] |].
    intros [l [_ [_ [_ [_ [_ [[] _]]]]]]].
  - cbn [map all_some] in Hiv. destruct (row_args row) as [ivs|] eqn:Er; [| discriminate].
    destruct (all_some (map row_args rows)) as [ivss'|] eqn:Ers; [| discriminate]. injection Hiv as <-.
    inversion Liv as [| ? ? Li Liv']; subst.
    cbn [foldr_go] in H. destruct (foldr_go G [] (kwin_row ps kg nF elo ehi) (GL []) rows) as [acc|] eqn:Ea; [| discriminate].
    destruct (IH ivss' acc eq_refl Liv' eq_refl) as [rl' [-> [Hb' Hm']]].
    destruct row as [| | | | l | | | | | |]; try discriminate. cbn in Er.
    destruct (kwin_row_ok G ps kg nF elo ehi l rl' res KB KP KM ivs Clo Chi HB HP HM Hinv HF Hhs HnF Er
                ltac:(rewrite (decs_length _ _ Er); exact Li) H) as [lv [hv [rl [Tl [Th [-> Hm]]]]]].
    exists rl. split; [reflexivity |]. split.
    + intros l' [E | Hl']; [injection E as <-; exists ivs, lv, hv; split; [exact Er |]; split; [exact Tl | exact Th] | exact (Hb' l' Hl')].
    + intros x. rewrite Hm, Hm'. split.
      * intros [[l' [ivs' [lv' [hv' [k [g [Hl' R]]]]]]] | [k [g [Hk [Hg ->]]]]].
        -- exists l', ivs', lv', hv', k, g. split; [right; exact Hl' | exact R].
        -- exists l, ivs, lv, hv, k, g. split; [left; reflexivity |]. split; [exact Er |]. split; [exact Tl |]. split; [exact Th |]. split; [exact Hk |]. split; [exact Hg | reflexivity].
      * intros [l' [ivs' [lv' [hv' [k [g [[E | Hl'] [Dl [Tl' [Th' R]]]]]]]]]].
        -- injection E as <-. rewrite Er in Dl. injection Dl as <-. rewrite Tl in Tl'. injection Tl' as <-.
           rewrite Th in Th'. injection Th' as <-. right. exists k, g. exact R.
        -- left. exists l', ivs', lv', hv', k, g. auto.
Qed.

Lemma decs_nth : forall l vs j g, decs l = Some vs -> nth_error l j = Some g -> dec g = nth_error vs j.
Proof.
  induction l as [|x l IH]; intros vs j g H Hj; [destruct j; discriminate |].
  unfold decs in H. cbn [map all_some] in H. destruct (dec x) as [v|] eqn:Ev; [| discriminate].
  destruct (all_some (map dec l)) as [vs'|] eqn:Evs; [| discriminate]. injection H as <-.
  destruct j as [|j]; cbn in Hj |- *; [injection Hj as <-; exact Ev | exact (IH vs' j g Evs Hj)].
Qed.

(** A window row's arguments. *)
Lemma hsrc_dec : forall l ivs gl ws k hs, decs l = Some ivs -> decs gl = Some ws -> hs_ok (length l) (length gl) hs ->
  decs (map (hsrc_gv l (Z.of_nat k) (GT gl)) hs) = Some (map (hval ivs k ws) hs).
Proof.
  intros l ivs gl ws k hs Hl Hg H. induction hs as [|h hs IH]; [reflexivity |].
  pose proof (Forall_inv H) as Hh. pose proof (Forall_inv_tail H) as Hr. cbn beta in Hh.
  unfold decs in IH |- *. cbn [map all_some]. rewrite (IH Hr).
  destruct h as [j| |i]; cbn [hsrc_gv hval].
  - destruct (nth_error l j) as [g|] eqn:Eg; [| apply nth_error_None in Eg; lia].
    rewrite (List.nth_error_nth l j GU Eg). rewrite (decs_nth l ivs j g Hl Eg).
    destruct (nth_error ivs j) as [v|] eqn:Ev; [| apply nth_error_None in Ev; rewrite <- (decs_length _ _ Hl) in Ev; lia].
    rewrite (List.nth_error_nth ivs j VUnit Ev). reflexivity.
  - reflexivity.
  - destruct (nth_error gl i) as [g|] eqn:Eg; [| apply nth_error_None in Eg; lia].
    rewrite (List.nth_error_nth gl i GU Eg). rewrite (decs_nth gl ws i g Hg Eg).
    destruct (nth_error ws i) as [v|] eqn:Ev; [| apply nth_error_None in Ev; rewrite <- (decs_length _ _ Hg) in Ev; lia].
    rewrite (List.nth_error_nth ws i VUnit Ev). reflexivity.
Qed.

Lemma win_reads_hc : forall hc Ir ka n r hw np lo hi hs, win_parts hc Ir ka n r = Some (hw, np, lo, hi, hs) ->
  In hc (body_rels (body r)).
Proof.
  intros hc Ir ka n r hw np lo hi hs H.
  destruct (win_shape hc Ir ka n r hw np lo hi hs H) as [wsn [rv' [xl [el [en [bs [es [loe [hie [kv [_ [_ [_ [_ [Eb _]]]]]]]]]]]]]]].
  rewrite Eb. cbn. right. left. reflexivity.
Qed.

Lemma kwin_kcode : forall fuel D PK ss ms r ps kg Tin Thw elo ehi tsI,
  0 < fuel -> In (ps, kg) PK -> pk_ok D PK ([r] :: ss) -> head r = ps_hw ps -> strata_sep ([r] :: ss) [] = true ->
  tabof (gs_ctx (ms_g ms)) (ps_in ps) = Some Tin -> tabof (gs_ctx (ms_g ms)) (ps_hw ps) = Some Thw ->
  tyof (gs_ctx (ms_g ms)) (ps_hw ps) = Some (ps_hts ps) -> tyof (gs_ctx (ms_g ms)) (ps_in ps) = Some tsI -> length tsI = ps_np ps ->
  cg_expr (ps_np ps) S (ps_lo ps) = Some elo -> cg_expr (ps_np ps) (fun i => S (S i)) (ps_hi ps) = Some ehi ->
  let anyf := XIf (XGlob (ms_valid ms)) (any_flag (ms_flags ms) (stratum_rels [r])) gtrue in
  let s1 := add_def (ms_g ms) anyf in
  let gd := gs_ng (ms_g ms) in
  let chk := XIf (XPrim (PBin OEq) [XPrim PLen [XGlob Thw]; XConst (GI 0)]) (XMatchL (XGlob (kg_in kg)) gtrue XBail) XBail in
  let nF := XPrim (PBin OAdd) [XPrim (PBin OSub) [XPrim PLen [XGlob (kg_b kg)]; XPrim PLen [XGlob (kg_m kg)]];
                               XPrim PLen [XGlob (kg_p kg)]] in
  let rows := XFoldR (XPrim PToList [XGlob Tin]) XNil (kwin_row ps kg (S (S gd)) elo ehi) in
  let tab := XPrim PArr [XPrim (PSortRows (ps_hts ps)) [XGlob (S (S (S gd)))]] in
  kcode fuel [r] (KQ PK ([r] :: ss)) (KQ PK ss) s1
    (mk_gstate (gs_defs s1 ++ [chk; nF; rows; tab]) (gd + 5) (set_tab (gs_ctx (ms_g ms)) (ps_hw ps) (S (S (S (S gd)))))).
Proof.
  intros fuel D PK ss ms r ps kg Tin Thw elo ehi tsI Hfu Hin Hpk Hh Hsep HTin HThw Hthw HtI LtI Clo Chi anyf s1 gd chk nF rows tab.
  destruct (Hpk ps kg Hin) as [P1 [_ [P3 [_ [_ Hlv]]]]].
  destruct (P3 [r] r (or_introl eq_refl) (or_introl eq_refl) Hh) as [_ [Hck [Hwp [Hhs [Hcw Lhs]]]]].
  destruct (win_shape _ _ _ _ _ _ _ _ _ _ Hwp)
    as [wsn [rv' [xl [el [en [bs [es [loe [hie [kv [Ea [_ [Nhi [Nhc [Eb _]]]]]]]]]]]]]]].
  exists [chk; nF; rows; tab]. split; [reflexivity |]. split; [cbn; lia |]. split; [reflexivity |].
  intros G d HG Ht Ha Sd [HF HN] G' HG'.
  change (gs_ctx s1) with (gs_ctx (ms_g ms)) in Ht, Ha.
  (* the collect's facts *)
  assert (Hnw : newest_ok ps d).
  { apply (HN ps kg Hin). cbn [concat heads map]. rewrite map_app. intros [X | X]; [apply Nhc; rewrite <- Hh; exact X |].
    cbn in Hsep. apply andb_true_iff in Hsep as [Hsep _]. apply andb_true_iff in Hsep as [_ Hsep].
    rewrite app_nil_r, forallb_forall in Hsep. specialize (Hsep (ps_hc ps) (win_reads_hc _ _ _ _ _ _ _ _ _ _ Hwp)).
    apply negb_true_iff in Hsep. apply (proj2 (not_true_iff_false _) Hsep). unfold mem. apply existsb_exists.
    exists (ps_hc ps). split; [| apply String.eqb_refl]. apply in_map_iff in X as [r0 [Er0 Hr0]]. apply in_concat in Hr0 as [rs0 [Hrs0 Hr0]].
    apply in_flat_map. exists rs0. split; [exact Hrs0 |]. rewrite <- Er0. apply in_map, Hr0. }
  destruct (HF ps kg Hin) as [KB [KP [KM [ivs0 [HB [HP [HM [Hinv [Hi0 Hk0]]]]]]]]].
  set (F := oview KB KP KM) in *.
  (* the definitions *)
  rewrite run_defs_cons in HG'. destruct (geval G [] chk) as [v1|] eqn:E1; [| discriminate].
  rewrite run_defs_cons in HG'. destruct (geval (G ++ [v1]) [] nF) as [v2|] eqn:E2; [| discriminate].
  rewrite run_defs_cons in HG'. destruct (geval ((G ++ [v1]) ++ [v2]) [] rows) as [v3|] eqn:E3; [| discriminate].
  rewrite run_defs_cons in HG'. destruct (geval (((G ++ [v1]) ++ [v2]) ++ [v3]) [] tab) as [v4|] eqn:E4; [| discriminate].
  cbn [run_defs] in HG'. injection HG' as <-.
  set (G3 := (G ++ [v1]) ++ [v2]) in *.
  assert (Pre : forall x g, nth_error G x = Some g -> nth_error ((G3 ++ [v3]) ++ [v4]) x = Some g).
  { intros x g Hx. unfold G3. rewrite <- !app_assoc. apply nth_error_app_l, Hx. }
  assert (Pre3 : forall x g, nth_error G x = Some g -> nth_error G3 x = Some g).
  { intros x g Hx. unfold G3. rewrite <- !app_assoc. apply nth_error_app_l, Hx. }
  (* the check *)
  destruct (Ht (ps_hw ps) Thw HThw) as [gw [Hgw [gws [-> Hgws]]]].
  unfold chk in E1. rewrite geval_if, geval_prim in E1. cbn [gevals] in E1. rewrite geval_prim in E1. cbn [gevals geval] in E1.
  rewrite Hgw in E1. cbn [prim_sem] in E1. destruct (in_range (Z.of_nat (length gws))); [| discriminate].
  destruct gws as [|x0 gws]; [| cbn in E1; discriminate]. cbn in E1. rewrite Hi0 in E1. unfold raw_rows in E1.
  destruct ivs0 as [|iv0 ivs0]; [| cbn in E1; discriminate]. cbn in Hgws. injection Hgws as Hgws.
  assert (Hno : forall vs, ~ In (ps_hw ps, vs) d).
  { intros vs Hvs. assert (Hm : In vs (map snd (slice d (ps_hw ps)))) by (apply in_slice; exact Hvs). rewrite <- Hgws in Hm. destruct Hm. }
  specialize (Hk0 eq_refl).
  destruct (krep_canon (ps_lv ps) (ps_src ps) d F Hlv Hk0) as [wss [Hwss [Lwss Ecan]]].
  set (L := canon (cvals (ps_lv ps) (ps_src ps) d)) in *.
  (* the kept list's length *)
  assert (LMB : length KM <= length KB).
  { destruct Hinv as [GB [_ [GM [SB [_ [SM [MB _]]]]]]]. apply NoDup_incl_length; [exact (ss_nodup _ GM SM) |]. intros z Hz. exact (MB z Hz). }
  assert (Hv2 : v2 = GI (Z.of_nat (length F))).
  { unfold nF in E2. destruct (geval_add_inv _ _ _ _ _ E2) as [a [b [Ea1 [Eb1 ->]]]].
    rewrite geval_prim, gevals2 in Ea1.
    destruct (geval (G ++ [v1]) [] (XPrim PLen [XGlob (kg_b kg)])) as [lb|] eqn:Elb; [| discriminate].
    destruct (geval (G ++ [v1]) [] (XPrim PLen [XGlob (kg_m kg)])) as [lm|] eqn:Elm; [| discriminate]. cbv beta iota in Ea1.
    apply pbin_sub in Ea1 as [xb [xm [-> [-> Ea1]]]]. injection Ea1 as ->.
    destruct (geval_len _ _ _ KB _ ltac:(apply nth_error_app_l, HB) Elb) as [Eb2 _]. injection Eb2 as ->.
    destruct (geval_len _ _ _ KM _ ltac:(apply nth_error_app_l, HM) Elm) as [Em2 _]. injection Em2 as ->.
    destruct (geval_len _ _ _ KP _ ltac:(apply nth_error_app_l, HP) Eb1) as [Ep2 _]. injection Ep2 as ->.
    unfold F. rewrite (oview_length KB KP KM Hinv). f_equal. lia. }
  (* the request rows *)
  destruct (Ht (ps_in ps) Tin HTin) as [gi [Hgi [Irows [-> HIrows]]]].
  assert (LIr : Forall (fun vs => length vs = ps_np ps) (map snd (slice d (ps_in ps)))).
  { apply Forall_forall. intros vs Hvs. rewrite <- LtI. apply in_map_iff in Hvs as [f [<- Hf]]. exact (Ha _ _ f HtI Hf). }
  assert (HFr : Forall (fun g => exists gl, g = GT gl /\ length gl = length (ps_lv ps)) F).
  { apply Forall_forall. intros g Hg.
    destruct (In_nth_error F g Hg) as [k Hk].
    destruct (all_some_nth_error row_args F wss k g Hwss Hk) as [ws [Rg Hws]].
    destruct g as [| | | | gl | | | | | |]; try discriminate. exists gl. split; [reflexivity |].
    cbn in Rg. rewrite (decs_length _ _ Rg). exact (forall_in _ _ _ Lwss (nth_error_In _ _ Hws)). }
  rewrite Hv2 in *. assert (HG2 : length G = S gd) by (rewrite HG; reflexivity).
  assert (HnF3 : nth_error G3 (S (S gd)) = Some (GI (Z.of_nat (length F)))).
  { unfold G3. rewrite nth_error_app2 by (rewrite length_app, HG2; change (length [v1]) with 1; lia). rewrite length_app, HG2.
    change (length [v1]) with 1. replace (S (S gd) - (S gd + 1)) with 0 by lia. cbn [nth_error]. rewrite Hv2. reflexivity. }
  destruct (kwin_rows_ok G3 ps kg (S (S gd)) elo ehi Tin Irows (map snd (slice d (ps_in ps))) KB KP KM v3 Clo Chi
              (Pre3 _ _ HB) (Pre3 _ _ HP) (Pre3 _ _ HM) Hinv HFr Hhs
              HnF3
              (Pre3 _ _ Hgi) HIrows LIr E3) as [rl [-> [Hbnd Hrl]]].
  (* the table *)
  assert (Hv4 : v4 = GA (sort_dedup row_cmp rl)).
  { unfold tab in E4. rewrite geval_prim, gevals1, geval_prim, gevals1 in E4.
    assert (Hx : geval (G3 ++ [GL rl]) [] (XGlob (S (S (S gd)))) = Some (GL rl)).
    { change (geval (G3 ++ [GL rl]) [] (XGlob (S (S (S gd))))) with (nth_error (G3 ++ [GL rl]) (S (S (S gd)))).
      unfold G3. rewrite nth_error_app2 by (rewrite !length_app, HG2; change (length [v1]) with 1; change (length [v2]) with 1; lia).
      rewrite !length_app, HG2. change (length [v1]) with 1. change (length [v2]) with 1.
      replace (S (S (S gd)) - (S gd + 1 + 1)) with 0 by lia. reflexivity. }
    rewrite Hx in E4. cbn in E4. injection E4 as <-. reflexivity. }
  subst v4.
  (* the stratum *)
  assert (Hbr : forall l g, body_rels (map (fun xe => LBind (fst xe) (snd xe)) l ++ g) = body_rels g).
  { induction l as [|xe l IH]; intros g; [reflexivity |]. exact (IH g). }
  assert (Hro : reads_own [r] = false).
  { apply reads_own_one. rewrite Eb, Hh. cbn [body_rels]. rewrite Hbr. cbn. intros [X | [X | []]]; [apply Nhi | apply Nhc]; auto. }
  destruct (saturate_one D fuel r d Hfu Hck Hro) as [d' [Hsat Hd']].
  pose proof (saturate_sorted' _ _ _ _ Sd Hsat) as Sd'.
  (* the window's facts *)
  assert (H1 : forall a b, In (ps_hc ps, [a; b]) d -> b = list_to_value L).
  { intros a b Hab. apply Hnw in Hab as [rv [_ [_ E]]]. injection E as _ ->. reflexivity. }
  assert (H2 : forall ivs, In (ps_in ps, ivs) d -> length ivs = ps_np ps -> L <> [] ->
             forall a, nth_error ivs (ps_ka ps) = Some a -> In (ps_hc ps, [a; list_to_value L]) d).
  { intros ivs Hi Li Ne a Ha'. apply Hnw. exists a. split; [exists ivs; auto |]. split; [| reflexivity].
    intros E. apply Ne. unfold L. rewrite E. reflexivity. }
  assert (H3 : forall x, In x L -> exists ws, length ws = length (ps_lv ps) /\ x = nest ws).
  { intros x Hx. rewrite Ecan in Hx. apply in_map_iff in Hx as [ws [<- Hw]]. exists ws. split; [| reflexivity].
    exact (forall_in _ _ _ Lwss Hw). }
  assert (Hrowof : forall ivs, In (ps_in ps, ivs) d -> exists l, In (GT l) Irows /\ decs l = Some ivs).
  { intros ivs Hi. apply in_slice in Hi. apply (decoded_in Irows _ ivs HIrows) in Hi as [g [Hg Rg]].
    destruct g as [| | | | l | | | | | |]; try discriminate. exists l. split; [exact Hg | exact Rg]. }
  assert (H4 : forall ivs, In (ps_in ps, ivs) d -> length ivs = ps_np ps ->
             exists lv hv, teval ivs (ps_lo ps) = Some (VInt lv) /\ teval ivs (ps_hi ps) = Some (VInt hv)).
  { intros ivs Hi _. destruct (Hrowof ivs Hi) as [l [Hl Dl]]. destruct (Hbnd l Hl) as [ivs' [lv [hv [Dl' R]]]].
    rewrite Dl in Dl'. injection Dl' as <-. eauto. }
  pose proof (fun f => win_cons _ _ _ _ _ _ _ _ _ _ d L f Hwp H1 H2 H3 H4) as Hwc.
  (* the code's rows are the window's facts *)
  assert (Hmem : forall vs, (exists x, In x rl /\ row_args x = Some vs) <-> consequence (in_db d) r (ps_hw ps, vs)).
  { intros vs. rewrite Hwc. split.
    - intros [x [Hx Rx]]. apply Hrl in Hx as [l [ivs [lv [hv [k [g [Hl [Dl [Tl [Th [Hk [Hg ->]]]]]]]]]]]].
      destruct (all_some_nth_error row_args F wss k g Hwss Hg) as [ws [Rg Hws]].
      destruct (forall_in _ _ _ HFr (nth_error_In _ _ Hg)) as [gl [-> Lgl]]. cbn in Rg.
      assert (Ll : length l = ps_np ps).
      { rewrite (decs_length _ _ Dl). apply (forall_in _ _ _ LIr).
        exact (proj2 (decoded_in Irows _ ivs HIrows) (ex_intro _ (GT l) (conj Hl Dl))). }
      cbn in Rx. rewrite (hsrc_dec l ivs gl ws k (ps_hs ps) Dl Rg ltac:(rewrite Ll, Lgl; exact Hhs)) in Rx. injection Rx as <-.
      exists ivs, k, ws, lv, hv. split; [apply in_slice; exact (proj2 (decoded_in Irows _ ivs HIrows) (ex_intro _ (GT l) (conj Hl Dl))) |].
      split; [rewrite <- (decs_length _ _ Dl); exact Ll |]. split; [exact Tl |]. split; [exact Th |].
      split; [rewrite Ecan, nth_error_map, Hws; reflexivity |]. split; [exact (forall_in _ _ _ Lwss (nth_error_In _ _ Hws)) |].
      split; [exact Hk | reflexivity].
    - intros [ivs [k [ws [lv [hv [Hi [Li [Tl [Th [Hk [Lws [Hb Ef]]]]]]]]]]]]. injection Ef as Ef'. subst vs.
      destruct (Hrowof ivs Hi) as [l [Hl Dl]].
      rewrite Ecan, nth_error_map in Hk. destruct (nth_error wss k) as [ws'|] eqn:Hws'; [| discriminate]. injection Hk as Hk.
      assert (Lws' : length ws' = length (ps_lv ps)) by exact (forall_in _ _ _ Lwss (nth_error_In _ _ Hws')).
      pose proof (nest_inj ws' ws ltac:(lia) ltac:(intros E; subst ws'; cbn in Lws'; destruct (ps_lv ps); [contradiction | discriminate]) Hk) as ->.
      destruct (nth_error F k) as [g|] eqn:Hg.
      2: { exfalso. apply nth_error_None in Hg. apply nth_error_Some_length' in Hws'.
           rewrite (all_some_length' _ _ _ Hwss) in Hws'. lia. }
      destruct (all_some_nth_error row_args F wss k g Hwss Hg) as [ws2 [Rg Hws2]]. rewrite Hws' in Hws2. injection Hws2 as <-.
      destruct (forall_in _ _ _ HFr (nth_error_In _ _ Hg)) as [gl [-> Lgl]]. cbn in Rg.
      exists (GT (map (hsrc_gv l (Z.of_nat k) (GT gl)) (ps_hs ps))). split.
      + apply Hrl. exists l, ivs, lv, hv, k, (GT gl). split; [exact Hl |]. split; [exact Dl |]. split; [exact Tl |].
        split; [exact Th |]. split; [exact Hb |]. split; [exact Hg | reflexivity].
      + cbn. apply hsrc_dec; [exact Dl | exact Rg |]. rewrite (decs_length _ _ Dl), Li, Lgl. exact Hhs. }
  assert (Hsame : forall x vs, x <> ps_hw ps -> (In (x, vs) d' <-> In (x, vs) d)).
  { intros x vs Hx. rewrite Hd'. split; [intros [H0 | H0]; [exact H0 |] | intros H0; left; exact H0].
    exfalso. apply Hx. apply consequence_head in H0. cbn in H0. rewrite H0, Hh. reflexivity. }
  assert (Grl : Forall good_row rl).
  { apply Forall_forall. intros x Hx. apply Hrl in Hx as [l [ivs [lv [hv [k [g [Hl [Dl [_ [_ [_ [Hg ->]]]]]]]]]]]].
    destruct (all_some_nth_error row_args F wss k g Hwss Hg) as [ws [Rg _]].
    destruct (forall_in _ _ _ HFr (nth_error_In _ _ Hg)) as [gl [-> Lgl]]. cbn in Rg.
    assert (Ll : length l = ps_np ps).
    { rewrite (decs_length _ _ Dl). apply (forall_in _ _ _ LIr). exact (proj2 (decoded_in Irows _ ivs HIrows) (ex_intro _ (GT l) (conj Hl Dl))). }
    eexists. eexists. split; [reflexivity |]. apply hsrc_dec; [exact Dl | exact Rg |]. rewrite Ll, Lgl. exact Hhs. }
  exists d'. split; [exact Hsat |]. split; [exact Sd' |].
  split; [unfold G3; rewrite !length_app, HG2; cbn; lia |].
  split.
  { intros x T' HT'. cbn [gs_ctx tabof set_tab cc_tab lookup] in HT'.
    destruct (String.eqb x (ps_hw ps)) eqn:Ex.
    - apply String.eqb_eq in Ex. subst x. injection HT' as <-.
      exists (GA (sort_dedup row_cmp rl)). split.
      { unfold G3. rewrite nth_error_app2 by (rewrite !length_app, HG2; cbn; lia). rewrite !length_app, HG2.
        change (length [v1]) with 1. change (length [v2]) with 1. change (length [GL rl]) with 1.
        replace (S (S (S (S gd))) - (S gd + 1 + 1 + 1)) with 0 by lia. reflexivity. }
      destruct (sort_rows_ok rl Grl) as [Ss Is].
      assert (Gs : Forall good_row (sort_dedup row_cmp rl)) by (apply Forall_forall; intros z Hz; apply Is in Hz; exact (forall_in _ _ _ Grl Hz)).
      destruct (decoded_exists _ Gs) as [vss Hvss]. exists (sort_dedup row_cmp rl). split; [reflexivity |]. rewrite Hvss. f_equal.
      apply rlt_unique; [exact (rows_decoded_sorted _ _ Hvss Ss) | apply slice_sorted, Sd' |].
      intros vs. rewrite (decoded_in _ vss vs Hvss), in_slice, Hd'. split.
      + intros [x [Hx Rx]]. right. apply Hmem. exists x. split; [apply Is; exact Hx | exact Rx].
      + intros [Hx | Hx]; [exfalso; exact (Hno vs Hx) |]. apply Hmem in Hx as [x [Hx Rx]]. exists x. split; [apply Is; exact Hx | exact Rx].
    - apply String.eqb_neq in Ex. destruct (Ht x T' HT') as [g' [Hg' Hr']]. exists g'.
      split; [apply Pre, Hg' |]. apply (trep_same x d d' g'); [| exact Sd | exact Sd' | exact Hr'].
      intros y vs ->. symmetry. apply Hsame, Ex. }
  split.
  { intros x ts f Hts Hf. assert (Hts2 : tyof (gs_ctx (ms_g ms)) x = Some ts) by exact Hts. clear Hts.
    unfold slice in Hf. apply filter_In in Hf as [Hf Ey]. destruct f as [y vs]. cbn in Ey. apply String.eqb_eq in Ey. subst y.
    apply Hd' in Hf as [Hf | Hf].
    - apply (Ha x ts (x, vs) Hts2). unfold slice. apply filter_In. split; [exact Hf | apply String.eqb_refl].
    - pose proof (consequence_head _ _ _ Hf) as Ex. cbn in Ex. rewrite Hh in Ex. subst x. rewrite Hthw in Hts2. injection Hts2 as <-.
      apply Hwc in Hf as [ivs [k [ws [lv [hv [_ [_ [_ [_ [_ [_ [_ Ef]]]]]]]]]]]]. injection Ef as ->. cbn. rewrite length_map. exact Lhs. }
  split.
  - intros ps' kg' Hin'. destruct (HF ps' kg' Hin') as [KB' [KP' [KM' [ivs' [HB' [HP' [HM' [Hinv' [Hi' Hk']]]]]]]]].
    exists KB', KP', KM', ivs'. split; [apply Pre, HB' |]. split; [apply Pre, HP' |]. split; [apply Pre, HM' |].
    split; [exact Hinv' |]. split; [apply Pre, Hi' |].
    intros E. replace (rel_args (ps_src ps') d') with (rel_args (ps_src ps') d); [exact (Hk' E) |].
    rewrite !rel_args_slice. apply same_rows; [| exact Sd | exact Sd']. intros y vs ->. symmetry. apply Hsame.
    destruct (Hpk ps' kg' Hin') as [P1' _]. destruct (P1' [r] r (or_introl eq_refl) (or_introl eq_refl)) as [N1 _]. congruence.
  - intros ps' kg' Hin' Hl'. destruct (Hpk ps' kg' Hin') as [P1' [P2' _]].
    destruct (P1' [r] r (or_introl eq_refl) (or_introl eq_refl)) as [N1 N2].
    assert (Nc : ps_hc ps' <> ps_hw ps).
    { intros E. destruct (P2' [r] r (or_introl eq_refl) (or_introl eq_refl) ltac:(rewrite Hh; symmetry; exact E)) as [_ [_ [Hcp' _]]].
      unfold coll_parts in Hcp'. rewrite Ea in Hcp'. discriminate. }
    apply (newest_frame ps' d d').
    + intros y vs Hy. symmetry. apply Hsame. destruct Hy as [-> | [-> | ->]]; [exact Nc | rewrite <- Hh; congruence | rewrite <- Hh; congruence].
    + apply (HN ps' kg' Hin'). cbn [concat heads map]. rewrite map_app. intros [X | X]; [apply Nc; rewrite <- X; exact Hh |].
      apply Hl'. exact X.
Qed.

(** ** Every stratum *)

(** The column types the two strata need, in the context. *)
Definition kty (PK : list (pspec * kglob)) (C : cctx) : Prop :=
  forall ps kg, In (ps, kg) PK ->
    tyof C (ps_src ps) = Some (ps_ts ps) /\ (exists th, tyof C (ps_hc ps) = Some th /\ length th = 2) /\
    tyof C (ps_hw ps) = Some (ps_hts ps) /\ (exists tsI, tyof C (ps_in ps) = Some tsI /\ length tsI = ps_np ps).

Lemma kty_same : forall PK C C', cc_ty C' = cc_ty C -> kty PK C -> kty PK C'.
Proof. intros PK C C' E H ps kg Hin. unfold tyof. rewrite E. exact (H ps kg Hin). Qed.

Lemma kq_stable : forall PK ss, stable (KQ PK ss).
Proof.
  intros PK ss G x d [HF HN]. split; [| exact HN]. intros ps kg Hin.
  destruct (HF ps kg Hin) as [KB [KP [KM [ivs [HB [HP [HM [Hinv [Hi Hk]]]]]]]]].
  exists KB, KP, KM, ivs. split; [apply nth_error_app_l, HB |]. split; [apply nth_error_app_l, HP |].
  split; [apply nth_error_app_l, HM |]. split; [exact Hinv |]. split; [apply nth_error_app_l, Hi | exact Hk].
Qed.

Lemma heads_concat : forall rs ss x, In x (heads (concat (rs :: ss))) <-> In x (heads rs) \/ In x (heads (concat ss)).
Proof. intros rs ss x. cbn [concat]. unfold heads. rewrite map_app, in_app_iff. reflexivity. Qed.

Lemma sep_later : forall rs ss x, strata_sep (rs :: ss) [] = true -> In x (heads rs) -> ~ In x (heads (concat ss)).
Proof.
  intros rs ss x H Hx Hl. destruct (strata_sep_cons rs ss [] H) as [H1 _]. apply (proj1 (H1 x Hx)).
  unfold heads in Hl. apply in_map_iff in Hl as [r [<- Hr]]. apply in_concat in Hr as [rs' [Hrs Hr]].
  apply in_flat_map. exists rs'. split; [exact Hrs | apply in_map, Hr].
Qed.

Theorem kstratum_ok : forall fuel D PK ss ms rs ms', 0 < fuel -> kstratum fuel D PK ms rs = Some ms' ->
  pk_ok D PK (rs :: ss) -> strata_sep (rs :: ss) [] = true -> kty PK (gs_ctx (ms_g ms)) ->
  kspec fuel ms rs ms' (KQ PK (rs :: ss)) (KQ PK ss).
Proof.
  intros fuel D PK ss ms rs ms' Hfu H Hpk Hsep Hty.
  (* the strata [wstratum] runs keep the pages' facts *)
  assert (Hw : (forall ps kg, In (ps, kg) PK -> ~ In (ps_hc ps) (heads rs)) -> wstratum fuel D ms rs = Some ms' ->
               kspec fuel ms rs ms' (KQ PK (rs :: ss)) (KQ PK ss)).
  { intros Hnc Hws. apply (wstratum_kspec fuel D ms rs ms' _ _ Hfu Hws).
    intros G G' d d' [HF HN] Hpre Hsat.
    assert (Hsame : forall ps kg, In (ps, kg) PK -> same_on (fun y => y = ps_hc ps \/ y = ps_in ps \/ y = ps_src ps) d d').
    { intros ps kg Hin. destruct (Hpk ps kg Hin) as [P1 _]. intros y vs Hy.
      apply (saturate_other fuel rs d d' Hsat y); [| reflexivity].
      intros Hh. unfold heads in Hh. apply in_map_iff in Hh as [r [Er Hr]].
      destruct (P1 rs r (or_introl eq_refl) Hr) as [N1 N2].
      destruct Hy as [-> | [-> | ->]]; [apply (Hnc ps kg Hin); unfold heads; apply in_map_iff; exists r; auto | congruence | congruence]. }
    pose proof (saturate_sorted' fuel rs d d') as _.
    split.
    - intros ps kg Hin. destruct (HF ps kg Hin) as [KB [KP [KM [ivs [HB [HP [HM [Hinv [Hi Hk]]]]]]]]].
      exists KB, KP, KM, ivs. split; [apply Hpre, HB |]. split; [apply Hpre, HP |]. split; [apply Hpre, HM |].
      split; [exact Hinv |]. split; [apply Hpre, Hi |]. intros E. destruct (Hk E) as [wss [Hw [Sw [Lw Iw]]]].
      exists wss. split; [exact Hw |]. split; [exact Sw |]. split; [exact Lw |]. intros ws. rewrite Iw.
      split; intros [vs [Hvs Ek]]; exists vs; (split; [| exact Ek]); apply in_rel_args; apply in_rel_args in Hvs;
        apply (Hsame ps kg Hin); auto.
    - intros ps kg Hin Hl. apply (newest_frame ps d d' (Hsame ps kg Hin)). apply (HN ps kg Hin).
      rewrite heads_concat. intros [X | X]; [exact (Hnc ps kg Hin X) | exact (Hl X)]. }
  destruct rs as [|r [|r2 rs']].
  - apply Hw; [intros ps kg _ [] | exact H].
  - cbn [kstratum] in H.
    destruct (find (fun pk => String.eqb (head r) (ps_hc (fst pk))) PK) as [[ps kg]|] eqn:Ef.
    + apply find_some in Ef as [Hin Eh]. cbn in Eh. apply String.eqb_eq in Eh.
      destruct (tabof (gs_ctx (ms_g ms)) (ps_hc ps)) as [T|] eqn:ET; [| discriminate]. injection H as <-.
      destruct (Hty ps kg Hin) as [HtS [[th [Hth Lth]] _]].
      pose proof (kcoll_kcode fuel D PK ss ms r ps kg T th Hfu Hin Hpk Eh ET HtS Hth Lth
                    (sep_later [r] ss (ps_hc ps) Hsep ltac:(cbn; left; exact Eh))) as Hk.
      pose proof (flag_wrap fuel ms [r] _ _ _ Hfu (kq_stable PK ([r] :: ss)) Hk) as Hfw.
      match type of Hfw with kspec _ _ _ ?m _ _ => replace (kcoll ms [r] (ps_hc ps) T) with m; [exact Hfw |] end.
      unfold kcoll, add_def. destruct ms as [s F Cc gv]. cbn [ms_g ms_flags ms_cache ms_valid gs_defs gs_ng gs_ctx]. f_equal; [f_equal; rewrite <- app_assoc; reflexivity | cbn; rewrite Eh; reflexivity].
    + destruct (find (fun pk => String.eqb (head r) (ps_hw (fst pk))) PK) as [[ps kg]|] eqn:Ef2.
      * apply find_some in Ef2 as [Hin Eh]. cbn in Eh. apply String.eqb_eq in Eh.
        destruct (tabof (gs_ctx (ms_g ms)) (ps_hc ps)) as [?|] eqn:Ehc;
          [apply Hw; [| exact H]; intros ps' kg' Hin' [X | []]; pose proof (find_none _ _ Ef (ps', kg') Hin') as N;
           cbn in N; rewrite X, String.eqb_refl in N; discriminate |].
        destruct (tabof (gs_ctx (ms_g ms)) (ps_in ps)) as [Tin|] eqn:ETin;
          [| apply Hw; [| exact H]; intros ps' kg' Hin' [X | []]; pose proof (find_none _ _ Ef (ps', kg') Hin') as N;
             cbn in N; rewrite X, String.eqb_refl in N; discriminate].
        destruct (tabof (gs_ctx (ms_g ms)) (ps_hw ps)) as [Thw|] eqn:EThw;
          [| apply Hw; [| exact H]; intros ps' kg' Hin' [X | []]; pose proof (find_none _ _ Ef (ps', kg') Hin') as N;
             cbn in N; rewrite X, String.eqb_refl in N; discriminate].
        unfold kwin in H.
        destruct (cg_expr (ps_np ps) S (ps_lo ps)) as [elo|] eqn:Clo; cbn [obind] in H; [| discriminate].
        destruct (cg_expr (ps_np ps) (fun i => S (S i)) (ps_hi ps)) as [ehi|] eqn:Chi; cbn [obind] in H; [| discriminate].
        injection H as <-.
        destruct (Hty ps kg Hin) as [_ [_ [Hthw [tsI [HtI LtI]]]]].
        pose proof (kwin_kcode fuel D PK ss ms r ps kg Tin Thw elo ehi tsI Hfu Hin Hpk Eh Hsep ETin EThw Hthw HtI LtI Clo Chi) as Hk.
        pose proof (flag_wrap fuel ms [r] _ _ _ Hfu (kq_stable PK ([r] :: ss)) Hk) as Hfw.
        match type of Hfw with kspec _ _ _ ?m _ _ => match goal with |- kspec _ _ _ ?m2 _ _ => replace m2 with m; [exact Hfw |] end end.
        unfold add_def. destruct ms as [s F Cc gv]. cbn [ms_g ms_flags ms_cache ms_valid gs_defs gs_ng gs_ctx].
        f_equal; [f_equal; rewrite <- app_assoc; reflexivity | cbn; rewrite Eh; reflexivity].
      * apply Hw; [| exact H]. intros ps' kg' Hin' [X | []]. pose proof (find_none _ _ Ef (ps', kg') Hin') as N.
        cbn in N. rewrite X, String.eqb_refl in N. discriminate.
  - apply Hw; [| exact H]. intros ps kg Hin Hh. destruct (Hpk ps kg Hin) as [_ [P2 _]].
    unfold heads in Hh. apply in_map_iff in Hh as [r0 [Er0 Hr0]].
    destruct (P2 (r :: r2 :: rs') r0 (or_introl eq_refl) Hr0 Er0) as [E _]. discriminate.
Qed.

Theorem kstrata_ok : forall fuel D PK ss ms ms', 0 < fuel -> kstrata fuel D PK ms ss = Some ms' ->
  pk_ok D PK ss -> strata_sep ss [] = true -> kty PK (gs_ctx (ms_g ms)) ->
  exists ds, gs_defs (ms_g ms') = gs_defs (ms_g ms) ++ ds /\ gs_ng (ms_g ms') = gs_ng (ms_g ms) + length ds /\
    cc_ty (gs_ctx (ms_g ms')) = cc_ty (gs_ctx (ms_g ms)) /\ ms_cache ms' = ms_cache ms /\ ms_valid ms' = ms_valid ms /\
    forall G d vb, length G = gs_ng (ms_g ms) -> tabs_ok G (gs_ctx (ms_g ms)) d -> arity_ok (gs_ctx (ms_g ms)) d ->
      StronglySorted flt d -> flags_ok G (ms_flags ms) -> nth_error G (ms_valid ms) = Some (GB vb) -> KQ PK ss G d ->
      (vb = true -> exists dfp dp, cached G (ms_cache ms) dfp /\ arity_ok (gs_ctx (ms_g ms)) dfp /\
         StronglySorted flt dp /\ run_strata fuel ss dp = Some dfp /\ synced G (ms_flags ms) d dp /\
         strata_sep ss [] = true) ->
      forall G', run_defs G ds = Some G' ->
      exists d', run_strata fuel ss d = Some d' /\ StronglySorted flt d' /\ length G' = gs_ng (ms_g ms') /\
        tabs_ok G' (gs_ctx (ms_g ms')) d' /\ arity_ok (gs_ctx (ms_g ms')) d' /\ flags_ok G' (ms_flags ms') /\
        (vb = true -> forall dfp dp, cached G (ms_cache ms) dfp -> arity_ok (gs_ctx (ms_g ms)) dfp ->
           StronglySorted flt dp -> run_strata fuel ss dp = Some dfp -> synced G (ms_flags ms) d dp ->
           strata_sep ss [] = true -> synced G' (ms_flags ms') d' dfp).
Proof.
  intros fuel D PK ss. induction ss as [|rs ss IH]; intros ms ms' Hfu Hc Hpk Hsep Hty; cbn [kstrata] in Hc.
  - injection Hc as <-. exists []. rewrite app_nil_r, PeanoNat.Nat.add_0_r. repeat split; auto.
    intros G d vb HG Ht Ha Sd Hfl Hvb _ Hpre G' HG'. cbn in HG'. injection HG' as <-. exists d. cbn [run_strata].
    split; [reflexivity |]. split; [exact Sd |]. split; [exact HG |]. split; [exact Ht |]. split; [exact Ha |].
    split; [exact Hfl |]. intros _ dfp0 dp0 _ _ _ Hr Hsy _. cbn in Hr. injection Hr as <-. exact Hsy.
  - destruct (kstratum fuel D PK ms rs) as [ms1|] eqn:Hs1; [| discriminate]. cbn [obind] in Hc.
    destruct (kstratum_ok fuel D PK ss ms rs ms1 Hfu Hs1 Hpk Hsep Hty) as [ds1 [Hds1 [Hng1 [Hty1 [Hca1 [Hva1 Hsem1]]]]]].
    pose proof (strata_sep_cons rs ss [] Hsep) as [_ [_ Hsep']].
    destruct (IH ms1 ms' Hfu Hc (pk_ok_tail D PK rs ss Hpk) Hsep' (kty_same PK _ _ Hty1 Hty)) as [ds2 [Hds2 [Hng2 [Hty2 [Hca2 [Hva2 Hsem2]]]]]].
    exists (ds1 ++ ds2). split; [rewrite Hds2, Hds1, app_assoc; reflexivity |].
    split; [rewrite Hng2, Hng1, length_app; lia |]. split; [rewrite Hty2, Hty1; reflexivity |].
    split; [rewrite Hca2, Hca1; reflexivity |]. split; [rewrite Hva2, Hva1; reflexivity |].
    intros G d vb HG Ht Ha Sd Hfl Hvb Hq Hpre G' HG'. rewrite run_defs_app in HG'.
    destruct (run_defs G ds1) as [G1|] eqn:HG1; [| discriminate].
    assert (Hpre1 : vb = true -> exists ss' dfp dp, cached G (ms_cache ms) dfp /\ arity_ok (gs_ctx (ms_g ms)) dfp /\
              StronglySorted flt dp /\ run_strata fuel (rs :: ss') dp = Some dfp /\ synced G (ms_flags ms) d dp /\
              (forall h, In h (heads rs) -> ~ In h (flat_map heads ss'))).
    { intros Evb. destruct (Hpre Evb) as [dfp [dp [Hca [Had [Sdp [Hr [Hsy Hsep2]]]]]]].
      exists ss, dfp, dp. split; [exact Hca |]. split; [exact Had |]. split; [exact Sdp |]. split; [exact Hr |].
      split; [exact Hsy |]. intros h Hh. exact (proj1 (proj1 (strata_sep_cons _ _ _ Hsep2) h Hh)). }
    destruct (Hsem1 G d vb HG Ht Ha Sd Hfl Hvb Hq Hpre1 G1 HG1) as [d1 [Hsat [Sd1 [LG1 [Ht1 [Ha1 [Hfl1 [Hq1 Hsy1]]]]]]]].
    destruct (run_defs_prefix ds1 G G1 HG1) as [G0 EG1].
    assert (Hvb1 : nth_error G1 (ms_valid ms1) = Some (GB vb)) by (rewrite Hva1, EG1; apply nth_error_app_l, Hvb).
    assert (Hpre2 : vb = true -> exists dfp dp, cached G1 (ms_cache ms1) dfp /\ arity_ok (gs_ctx (ms_g ms1)) dfp /\
              StronglySorted flt dp /\ run_strata fuel ss dp = Some dfp /\ synced G1 (ms_flags ms1) d1 dp /\
              strata_sep ss [] = true).
    { intros Evb. destruct (Hpre Evb) as [dfp [dp [Hca [Had [Sdp [Hr [Hsy Hsep2]]]]]]].
      destruct (Hsy1 Evb ss dfp dp Hca Sdp Hr Hsy (fun h Hh => proj1 (proj1 (strata_sep_cons _ _ _ Hsep2) h Hh)))
        as [dp' [_ [Hr' [Sdp' Hsy']]]].
      exists dfp, dp'. split; [rewrite Hca1, EG1; apply cached_app, Hca |].
      split; [apply (arity_ty (gs_ctx (ms_g ms))); [rewrite Hty1; reflexivity | exact Had] |].
      split; [exact Sdp' |]. split; [exact Hr' |]. split; [exact Hsy' |]. exact (proj2 (proj2 (strata_sep_cons _ _ _ Hsep2))). }
    destruct (Hsem2 G1 d1 vb LG1 Ht1 Ha1 Sd1 Hfl1 Hvb1 Hq1 Hpre2 G' HG') as [d2 [Hr2 [Sd2 [LG' [Ht2 [Ha2 [Hfl2 Hsy2]]]]]]].
    exists d2. cbn [run_strata]. rewrite Hsat. split; [exact Hr2 |]. split; [exact Sd2 |]. split; [exact LG' |].
    split; [exact Ht2 |]. split; [exact Ha2 |]. split; [exact Hfl2 |].
    intros Evb dfp dp Hca Had Sdp Hr Hsy Hsep2. cbn [run_strata] in Hr.
    destruct (Hsy1 Evb ss dfp dp Hca Sdp Hr Hsy (fun h Hh => proj1 (proj1 (strata_sep_cons _ _ _ Hsep2) h Hh)))
      as [dp' [Hsat' [Hr' [Sdp' Hsy']]]].
    apply (Hsy2 Evb dfp dp'); [rewrite Hca1, EG1; apply cached_app, Hca | apply (arity_ty (gs_ctx (ms_g ms))); [rewrite Hty1; reflexivity | exact Had] |
                              exact Sdp' | exact Hr' | exact Hsy' | exact (proj2 (proj2 (strata_sep_cons _ _ _ Hsep2)))].
Qed.

Lemma kstrata_fresh : forall fuel D PK ss ms ms' N C0, kstrata fuel D PK ms ss = Some ms' -> N <= gs_ng (ms_g ms) ->
  tfresh N C0 (gs_ctx (ms_g ms)) -> tfresh N C0 (gs_ctx (ms_g ms')).
Proof.
  intros fuel D PK ss. induction ss as [|rs ss IH]; intros ms ms' N C0 H Hn Hf; cbn [kstrata] in H.
  - injection H as <-. exact Hf.
  - destruct (kstratum fuel D PK ms rs) as [ms1|] eqn:E1; [| discriminate]. cbn [obind] in H.
    assert (Step : tfresh N C0 (gs_ctx (ms_g ms1)) /\ gs_ng (ms_g ms) <= gs_ng (ms_g ms1)).
    { unfold kstratum in E1.
      destruct rs as [|r [|r2 rs']]; [exact (wstratum_fresh _ _ _ _ _ N C0 E1 Hn Hf) | | exact (wstratum_fresh _ _ _ _ _ N C0 E1 Hn Hf)].
      destruct (find (fun pk => String.eqb (head r) (ps_hc (fst pk))) PK) as [[ps kg]|].
      - destruct (tabof (gs_ctx (ms_g ms)) (ps_hc ps)) as [T|]; [| discriminate]. injection E1 as <-.
        unfold kcoll. cbn [ms_g gs_ctx gs_ng]. split; [| lia]. intros x T' HT'. rewrite tabof_drop in HT'.
        destruct (String.eqb x (ps_hc ps)); [discriminate | exact (Hf x T' HT')].
      - destruct (find (fun pk => String.eqb (head r) (ps_hw (fst pk))) PK) as [[ps kg]|];
          [| exact (wstratum_fresh _ _ _ _ _ N C0 E1 Hn Hf)].
        destruct (tabof (gs_ctx (ms_g ms)) (ps_hc ps)); [exact (wstratum_fresh _ _ _ _ _ N C0 E1 Hn Hf) |].
        destruct (tabof (gs_ctx (ms_g ms)) (ps_in ps)); [| exact (wstratum_fresh _ _ _ _ _ N C0 E1 Hn Hf)].
        destruct (tabof (gs_ctx (ms_g ms)) (ps_hw ps)); [| exact (wstratum_fresh _ _ _ _ _ N C0 E1 Hn Hf)].
        unfold kwin in E1. destruct (cg_expr _ _ (ps_lo ps)); cbn [obind] in E1; [| discriminate].
        destruct (cg_expr _ _ (ps_hi ps)); cbn [obind] in E1; [| discriminate]. injection E1 as <-.
        cbn [ms_g gs_ctx gs_ng]. split; [| lia]. apply tfresh_set; [exact Hf | lia]. }
    destruct Step as [F1 L1]. exact (IH _ _ N C0 H ltac:(lia) F1).
Qed.