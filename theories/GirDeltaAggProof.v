(** * Aggregate stores for gend: [genda]'s code refines [tick]

    [sgen_ok]: one aggregate's suffix takes stores that stand for the
    state to stores that stand for the next state ([sinv]), given the
    state's tables at the tick's start and end and its delta. [lgen_ok]
    (the load), [genda_tick_spec] and [genda_load_spec] (the whole code,
    with [crepa] what its carried tables stand for) are in GirDeltaAggTick.v. *)

From Stdlib Require Import ZArith String List Bool Lia Sorting.Sorted Permutation.
From OC Require Import Types Order Expr Rules Safety Plan Incr IncrProof AggMaint Gir GirFacts GirGen GirProof GirCarried
  GirSkip GirSkipW GirIndex GirFuse GirFuseView GirDeltaSub GirDelta GirDeltaOrder GirDeltaAggSem GirDeltaAggCode GirDeltaAgg.
Import ListNotations.

(** ** What a store stands for *)

Definition summ (a : sagg) (s : db) (k : list value) : Z * Z :=
  (Z.of_nat (cnt k (PR a s)), smz (zv_of (sa_fk a)) k (PR a s)).

(** A table's rows, encoded at columns [ts]. *)
Definition enc_tab (ts : list ty) (rows : list (list value)) : option (list gv) :=
  all_some (map (fun vs => option_map GT (row_enc ts vs)) rows).

Definition sinv (a : sagg) (hts : list ty) (s : db) (Sv Hv : gv) : Prop :=
  exists Sl Hl, Sv = GA Sl /\ Hv = GA Hl /\ srep (sa_nk a) (summ a s) Sl /\
    enc_tab hts (rel_args (sa_h a) (hfacts a s)) = Some Hl /\ in_range (Z.of_nat (length Hl)) = true /\ gok a s.

(** ** Encoding *)

Lemma enc_rows_val : forall G rho i ts rows, nth_error G i = Some (raw_rows rows) ->
  geval G rho (enc_rows i ts) = option_map GL (enc_tab ts rows).
Proof.
  intros G rho i ts rows Hi. unfold enc_rows, enc_tab. rewrite geval_foldr, gv_glob, Hi, gv_nil. unfold raw_rows. clear Hi.
  induction rows as [|vs rows IH]; [reflexivity |]. cbn [map foldr_go]. rewrite IH.
  destruct (all_some (map (fun vs0 => option_map GT (row_enc ts vs0)) rows)) as [l|] eqn:E; cbn [option_map].
  - rewrite geval_cons, geval_prim. cbn [gevals]. rewrite !gv_var. cbn [nth_error]. cbn [prim_sem].
    rewrite raws_map. destruct (row_enc ts vs) as [g|]; cbn [option_map all_some]; [rewrite E; reflexivity | reflexivity].
  - cbn [map all_some]. destruct (option_map GT (row_enc ts vs)); [rewrite E |]; reflexivity.
Qed.

Lemma enc_tab_args : forall ts rows gs, enc_tab ts rows = Some gs -> all_some (map row_args gs) = Some rows.
Proof.
  intros ts rows. induction rows as [|vs rows IH]; intros gs H; cbn in H.
  - injection H as <-. reflexivity.
  - destruct (row_enc ts vs) as [g|] eqn:Eg; cbn in H; [| discriminate].
    destruct (enc_tab ts rows) as [gs'|] eqn:E; unfold enc_tab in E; rewrite E in H; [| discriminate].
    injection H as <-. cbn. rewrite (row_enc_decs _ _ _ Eg), (IH gs' eq_refl). reflexivity.
Qed.

Lemma enc_tab_len : forall ts rows gs, enc_tab ts rows = Some gs -> length gs = length rows.
Proof. intros ts rows gs H. pose proof (enc_tab_args _ _ _ H) as A. symmetry. exact (all_some_length' _ _ _ A). Qed.

Lemma unrows_inv : forall v rows, unrows v = Some rows -> v = raw_rows rows.
Proof.
  intros v rows H. destruct v as [| | | | | | | l | | |]; try discriminate. cbn in H. unfold raw_rows.
  f_equal. revert rows H. induction l as [|g l IH]; intros rows H; cbn in H.
  - injection H as <-. reflexivity.
  - destruct g as [| | | | | | | l' | | |]; try discriminate.
    destruct (raws l') as [vs|] eqn:Er; [| discriminate].
    destruct (all_some (map (fun row => match row with GL l => raws l | _ => None end) l)) as [r|] eqn:E; [| discriminate].
    injection H as <-. cbn [map]. rewrite <- (IH r eq_refl). f_equal. f_equal.
    unfold raws in Er. clear -Er. revert vs Er. induction l' as [|x l' IH]; intros vs Er; cbn in Er.
    + injection Er as <-. reflexivity.
    + destruct x; try discriminate. destruct (all_some _) as [w|] eqn:E; [| discriminate]. injection Er as <-.
      cbn. f_equal. apply IH. reflexivity.
Qed.

(** One row decoded at [ts] and encoded again. *)
Lemma reenc_val : forall G rho ts l rows res, geval G rho l = Some (GL rows) ->
  geval G rho (reenc ts l) = Some res ->
  exists vss gs, all_some (map row_args rows) = Some vss /\ enc_tab ts vss = Some gs /\ res = GL gs.
Proof.
  intros G rho ts l rows res Hl Hr. unfold reenc in Hr. rewrite geval_foldr, Hl, gv_nil in Hr. clear Hl.
  revert res Hr. induction rows as [|r rows IH]; intros res Hr; cbn [foldr_go] in Hr.
  - injection Hr as <-. exists [], []. auto.
  - destruct (foldr_go G rho _ (GL []) rows) as [acc|] eqn:Ha; [| discriminate].
    destruct (IH acc eq_refl) as [vss [gs [Hv [He ->]]]].
    rewrite geval_cons, geval_prim in Hr. cbn [gevals] in Hr. rewrite geval_prim in Hr. cbn [gevals] in Hr. gsimp Hr.
    destruct r as [| | | | cs | | | | | |]; cbn [prim_sem] in Hr; try discriminate.
    destruct (row_dec ts cs) as [vs|] eqn:Ed; [| discriminate]. cbn [prim_sem] in Hr. rewrite raws_map in Hr.
    destruct (row_enc ts vs) as [ge'|] eqn:Ee; [| discriminate]. injection Hr as <-.
    exists (vs :: vss), (GT ge' :: gs). split; [cbn; rewrite (row_dec_decs _ _ _ Ed), Hv; reflexivity |].
    split; [cbn; rewrite Ee; unfold enc_tab in He; rewrite He; reflexivity | reflexivity].
Qed.

(** ** The input check *)

Lemma ne_any_ok : forall G qs v, geval G [] (XIf (ne_any qs) XBail (XConst GU)) = Some v ->
  forall q l, In q qs -> nth_error G q = Some (GL l) -> l = [].
Proof.
  intros G qs v H. rewrite geval_if in H.
  destruct (geval G [] (ne_any qs)) as [[| [] | | | | | | | | |]|] eqn:E; try discriminate.
  clear H. induction qs as [|q0 qs IH]; intros q l Hq Hl; [destruct Hq |].
  cbn [ne_any fold_right] in E. unfold gor in E. rewrite geval_if in E. unfold nonempty_in in E.
  rewrite gv_matchl, gv_glob in E.
  destruct Hq as [<- | Hq].
  - rewrite Hl in E. destruct l; [reflexivity |]. cbn in E. discriminate.
  - destruct (nth_error G q0) as [[| | | | | | | [|x xs] | | |]|]; try discriminate.
    exact (IH E q l Hq Hl).
Qed.

Lemma is_enc_spec : forall q ts d, is_enc q ts d = true -> d = XPrim PArr [enc_rows q ts].
Proof.
  intros q ts d H. unfold is_enc in H.
  repeat match type of H with context [match ?x with _ => _ end] => destruct x; try discriminate end.
  all: try (rewrite andb_false_r in H; discriminate). all: apply andb_true_iff in H as [H1 _]; apply PeanoNat.Nat.eqb_eq in H1; subst; reflexivity.
Qed.

(** ** Lists of rows, decoded *)

(** [gs] are rows standing for the strictly sorted [vss]. *)
Definition dl (gs : list gv) (vss : list (list value)) : Prop :=
  all_some (map row_args gs) = Some vss /\ StronglySorted rlt vss.

Lemma dl_good : forall gs vss, dl gs vss -> Forall good_row gs /\ StronglySorted nlt gs.
Proof. intros gs vss [H S]. split; [exact (good_rows gs vss H) | exact (rows_native_sorted gs vss H S)]. Qed.

Lemma dl_of : forall gs, Forall good_row gs -> StronglySorted nlt gs -> exists vss, dl gs vss.
Proof.
  intros gs G S. destruct (decoded_exists gs G) as [vss H]. exists vss. split; [exact H | exact (rows_decoded_sorted gs vss H S)].
Qed.

Lemma dl_in : forall gs vss vs, dl gs vss -> (In vs vss <-> exists g, In g gs /\ row_args g = Some vs).
Proof. intros gs vss vs [H _]. exact (decoded_in gs vss vs H). Qed.

Lemma dl_merge : forall a b va vb, dl a va -> dl b vb ->
  exists vm, dl (gmerge row_cmp a b) vm /\ forall x, In x vm <-> In x va \/ In x vb.
Proof.
  intros a b va vb Ha Hb. destruct (dl_good a va Ha) as [Ga Sa]. destruct (dl_good b vb Hb) as [Gb Sb].
  destruct (dl_of _ (good_merge a b Ga Gb) (sorted_merge a b Ga Gb Sa Sb)) as [vm Hm]. exists vm. split; [exact Hm |].
  intros x. rewrite (dl_in _ _ x Hm), (dl_in _ _ x Ha), (dl_in _ _ x Hb). split.
  - intros [g [Hg Rg]]. apply (in_merge a b g Ga Gb) in Hg as [Hg | Hg]; [left | right]; exists g; auto.
  - intros [[g [Hg Rg]] | [g [Hg Rg]]]; exists g; (split; [apply (in_merge a b g Ga Gb); auto | exact Rg]).
Qed.

Lemma dl_minus : forall a b va vb, dl a va -> dl b vb ->
  exists vm, dl (gminus row_cmp a b) vm /\ forall x, In x vm <-> In x va /\ ~ In x vb.
Proof.
  intros a b va vb Ha Hb. destruct (dl_good a va Ha) as [Ga Sa]. destruct (dl_good b vb Hb) as [Gb Sb].
  destruct (dl_of _ (minus_good a b Ga) (sorted_minus a b Sa)) as [vm Hm]. exists vm. split; [exact Hm |].
  intros x. rewrite (dl_in _ _ x Hm), (dl_in _ _ x Ha), (dl_in _ _ x Hb). split.
  - intros [g [Hg Rg]]. apply (in_minus a b g Ga Gb Sa Sb) in Hg as [Hg Hn]. split; [exists g; auto |].
    intros [g' [Hg' Rg']]. apply Hn. rewrite (row_args_inj g g' x Rg Rg'). exact Hg'.
  - intros [[g [Hg Rg]] Hn]. exists g. split; [| exact Rg]. apply (in_minus a b g Ga Gb Sa Sb). split; [exact Hg |].
    intros Hg'. apply Hn. exists g. auto.
Qed.

Lemma dl_unique : forall a b va vb, dl a va -> dl b vb -> (forall x, In x va <-> In x vb) -> va = vb.
Proof. intros a b va vb [_ Sa] [_ Sb] H. exact (rlt_unique va vb Sa Sb H). Qed.

Lemma rel_args_sorted' : forall r d, StronglySorted flt d -> StronglySorted rlt (rel_args r d).
Proof. intros r d S. rewrite rel_args_slice. apply slice_sorted, S. Qed.

Lemma in_rel_args : forall r d vs, In vs (rel_args r d) <-> In (r, vs) d.
Proof. intros r d vs. rewrite rel_args_slice. apply in_slice. Qed.

(** Raw input rows, encoded. *)
Lemma enc_rows_dl : forall G rho i ts rows v, nth_error G i = Some (raw_rows rows) -> StronglySorted rlt rows ->
  geval G rho (enc_rows i ts) = Some v -> exists gs, v = GL gs /\ dl gs rows.
Proof.
  intros G rho i ts rows v Hi S Hv. rewrite (enc_rows_val G rho i ts rows Hi) in Hv.
  destruct (enc_tab ts rows) as [gs|] eqn:E; [| discriminate]. injection Hv as <-. exists gs.
  split; [reflexivity |]. split; [exact (enc_tab_args _ _ _ E) | exact S].
Qed.

(** ** Databases of a few relations' rows *)

Definition facts (r : rel) (rows : list (list value)) : db := map (fun vs => (r, vs)) rows.
Definition mkdb (l : list (rel * list (list value))) : db := norm (flat_map (fun rr => facts (fst rr) (snd rr)) l).

Lemma in_mkdb : forall l f, In f (mkdb l) <-> exists rr, In rr l /\ fst f = fst rr /\ In (snd f) (snd rr).
Proof.
  intros l [x vs]. unfold mkdb. rewrite (proj1 (norm_spec _)), in_flat_map. cbn [fst snd]. split.
  - intros [rr [Hrr Hf]]. unfold facts in Hf. apply in_map_iff in Hf as [vs' [E Hv]]. injection E as <- <-.
    exists rr. auto.
  - intros [rr [Hrr [-> Hv]]]. exists rr. split; [exact Hrr |]. unfold facts. apply in_map_iff. exists vs. auto.
Qed.

Lemma mkdb_sorted : forall l, StronglySorted flt (mkdb l).
Proof. intros l. apply norm_spec. Qed.

Lemma rel_args_mkdb : forall l r rows, In (r, rows) l -> (forall rows', In (r, rows') l -> rows' = rows) ->
  StronglySorted rlt rows -> rel_args r (mkdb l) = rows.
Proof.
  intros l r rows Hin Hu S. apply rlt_unique; [apply rel_args_sorted', mkdb_sorted | exact S |].
  intros vs. rewrite in_rel_args, in_mkdb. split.
  - intros [[r' rows'] [H [E Hv]]]. cbn in E, Hv. subst r'. rewrite <- (Hu rows' H). exact Hv.
  - intros Hv. exists (r, rows). auto.
Qed.

(** Two databases with the same facts of relation [r]: the same answer to a
    negated atom on [r]. *)
Lemma oracle_same : forall d1 d2 E r ps, (forall f, fst f = r -> (In f d1 <-> In f d2)) ->
  db_oracle d1 E r ps = db_oracle d2 E r ps.
Proof.
  intros d1 d2 E r ps H. unfold db_oracle. apply Bool.eq_iff_eq_true. rewrite !existsb_exists. split.
  - intros [f [Hf Hm]]. exists f. split; [| exact Hm]. unfold matches in Hm. apply andb_true_iff in Hm as [Hr _].
    apply String.eqb_eq in Hr. apply (H f Hr), Hf.
  - intros [f [Hf Hm]]. exists f. split; [| exact Hm]. unfold matches in Hm. apply andb_true_iff in Hm as [Hr _].
    apply String.eqb_eq in Hr. apply (H f Hr), Hf.
Qed.

(** The pairs the collect rule finds in a database whose [P] facts are
    [C] and whose negated relations' facts are [s]'s: those of [C] in [s]. *)
Lemma pairs_of_db : forall a d s C kv, shape_of (sa_rA a) = Some (sa_sh a) ->
  (forall f, fst f = sh_rel (sa_sh a) -> (In f d <-> In f C)) -> (forall f, In f C -> fst f = sh_rel (sa_sh a)) ->
  (forall r ps, In (r, ps) (negs (sh_rest (sa_sh a))) -> forall f, fst f = r -> (In f d <-> In f s)) ->
  In kv (agg_pairs d (sa_rA a) (sh_val (sa_sh a))) <-> In kv (prs (db_oracle s) (sa_sh a) C).
Proof.
  intros a d s C [k v] Hs HP HC HN. rewrite (agg_pairs_shape d (sa_rA a) (sa_sh a) k v Hs), in_prs.
  assert (Ho : forall f, pair_at (db_oracle d) (sa_sh a) f = pair_at (db_oracle s) (sa_sh a) f).
  { intros f. apply pair_at_oracle. intros E r ps Hr. apply oracle_same. intros g Hg. exact (HN r ps Hr g Hg). }
  split.
  - intros [f [Hf Hp]]. exists f. rewrite <- Ho. split; [| exact Hp]. apply (HP f (pair_at_rel _ _ _ _ _ Hp)), Hf.
  - intros [f [Hf Hp]]. exists f. rewrite Ho. split; [| exact Hp]. apply (HP f (HC f Hf)), Hf.
Qed.

Lemma plt_nodup : forall l, StronglySorted plt l -> NoDup l.
Proof.
  induction l as [|x l IH]; intros S; constructor; inversion S as [|y l0 S0 F]; subst; [| exact (IH S0)].
  intros Hx. rewrite Forall_forall in F. specialize (F x Hx). unfold plt in F.
  rewrite vals_cmp_refl, value_cmp_refl in F. discriminate F.
Qed.

Lemma prs_nodup : forall o sh L, inj_ok sh = true -> NoDup L -> NoDup (prs o sh L).
Proof. intros o sh L Hi N. apply (NoDup_map_inv snd). apply prs_vals_nodup; assumption. Qed.

(** A sorted pair list with the members of a candidate list's pairs counts
    as they do. *)
Lemma pairs_count : forall Ld o sh L, StronglySorted plt Ld -> inj_ok sh = true -> NoDup L ->
  (forall kv, In kv Ld <-> In kv (prs o sh L)) -> forall zv k, cnt k Ld = cnt k (prs o sh L) /\ smz zv k Ld = smz zv k (prs o sh L).
Proof.
  intros Ld o sh L S Hi N H zv k. assert (P : Permutation Ld (prs o sh L)).
  { apply NoDup_Permutation; [exact (plt_nodup Ld S) | exact (prs_nodup o sh L Hi N) | exact H]. }
  split; [exact (cnt_perm k _ _ P) | exact (smz_perm zv k _ _ P)].
Qed.

(** ** Where the suffix reads *)

(** A state relation's table: plain, or a base and its overlays. *)
Definition tab_at (G : list gv) (g : nat) (o : option (nat * nat)) (rows : list (list value)) : Prop :=
  match o with
  | None => exists gs, nth_error G g = Some (GA gs) /\ all_some (map row_args gs) = Some rows
  | Some (pp, mm) => exists B Pv M, nth_error G g = Some (GA B) /\ nth_error G pp = Some (GA Pv) /\ nth_error G mm = Some (GA M) /\
                     oinv B Pv M /\ all_some (map row_args (oview B Pv M)) = Some rows
  end.

Lemma tab_at_app : forall G G' g o rows, tab_at G g o rows -> tab_at (G ++ G') g o rows.
Proof.
  intros G G' g [[pp mm]|] rows H; cbn [tab_at] in *.
  - destruct H as [B [Pv [M [H1 [H2 [H3 H4]]]]]]. exists B, Pv, M.
    split; [apply nth_error_app_l, H1 |]. split; [apply nth_error_app_l, H2 |]. split; [apply nth_error_app_l, H3 | exact H4].
  - destruct H as [gs [H1 H2]]. exists gs. split; [apply nth_error_app_l, H1 | exact H2].
Qed.

Lemma tab_at_lt : forall G g o rows, tab_at G g o rows -> g < length G.
Proof.
  intros G g [[pp mm]|] rows H; cbn [tab_at] in H.
  - destruct H as [B [_ [_ [H1 _]]]]. apply nth_error_Some_length' in H1. exact H1.
  - destruct H as [gs [H1 _]]. apply nth_error_Some_length' in H1. exact H1.
Qed.

Definition nglob_ok (D : list reldecl) (G : list gv) (s s' adds dels : db) (x : nglob) : Prop :=
  cols D (ng_N x) = Some (ng_ts x) /\
  nth_error G (ng_add x) = Some (raw_rows (rel_args (ng_N x) adds)) /\
  nth_error G (ng_del x) = Some (raw_rows (rel_args (ng_N x) dels)) /\
  tab_at G (ng_old x) (ng_oldo x) (rel_args (ng_N x) s) /\
  tab_at G (ng_new x) (ng_newo x) (rel_args (ng_N x) s').

(** The suffix's tables of a negated relation, by the order of the negated atoms. *)
Definition negs_match (a : sagg) (ngs : list nglob) : Prop :=
  Forall2 (fun nps x => ng_N x = fst nps /\ ng_len x = length (snd nps) /\
                        exists x0, first_var (sa_sh a) = Some x0 /\ link x0 (snd nps) = Some (ng_c x))
          (negs (sh_rest (sa_sh a))) ngs.

(** Tables at the same place are the same relation's. *)
Definition negs_apart (ngs : list nglob) : Prop :=
  forall x y, In x ngs -> In y ngs ->
    (ng_old x = ng_old y -> ng_N x = ng_N y /\ ng_oldo x = ng_oldo y) /\
    (ng_new x = ng_new y -> ng_N x = ng_N y /\ ng_newo x = ng_newo y) /\
    (ng_N x = ng_N y -> ng_old x = ng_old y /\ ng_new x = ng_new y /\ ng_ts x = ng_ts y).

(** ** The changed rows of each negated relation *)

Definition chdef (x : nglob) : ge :=
  XPrim PArr [XPrim (PMergeRows (ng_ts x)) [enc_rows (ng_add x) (ng_ts x); enc_rows (ng_del x) (ng_ts x)]].


Definition chrows (r : rel) (adds dels : db) (vss : list (list value)) : Prop :=
  StronglySorted rlt vss /\ forall vs, In vs vss <-> In (r, vs) adds \/ In (r, vs) dels.

Lemma chdef_ok : forall G rho x adds dels v, StronglySorted flt adds -> StronglySorted flt dels ->
  nth_error G (ng_add x) = Some (raw_rows (rel_args (ng_N x) adds)) ->
  nth_error G (ng_del x) = Some (raw_rows (rel_args (ng_N x) dels)) ->
  geval G rho (chdef x) = Some v -> exists gs vss, v = GA gs /\ dl gs vss /\ chrows (ng_N x) adds dels vss.
Proof.
  intros G rho x adds dels v Sa Sd Ha Hd Hv. unfold chdef in Hv. rewrite geval_prim in Hv. cbn [gevals] in Hv.
  rewrite geval_prim in Hv. cbn [gevals] in Hv.
  destruct (geval G rho (enc_rows (ng_add x) (ng_ts x))) as [va|] eqn:Ea; [| discriminate].
  destruct (geval G rho (enc_rows (ng_del x) (ng_ts x))) as [vd|] eqn:Ed; [| discriminate].
  destruct (enc_rows_dl G rho _ _ _ va Ha (rel_args_sorted' _ _ Sa) Ea) as [ga [-> Da]].
  destruct (enc_rows_dl G rho _ _ _ vd Hd (rel_args_sorted' _ _ Sd) Ed) as [gd [-> Dd]].
  cbn [prim_sem] in Hv. injection Hv as <-.
  destruct (dl_merge ga gd _ _ Da Dd) as [vm [Dm Im]]. exists (gmerge row_cmp ga gd), vm.
  split; [reflexivity |]. split; [exact Dm |]. split; [exact (proj2 Dm) |]. intros vs. rewrite Im, !in_rel_args. reflexivity.
Qed.

Lemma run_chdefs : forall negs G adds dels G1, StronglySorted flt adds -> StronglySorted flt dels ->
  (forall x, In x negs -> nth_error G (ng_add x) = Some (raw_rows (rel_args (ng_N x) adds)) /\
                          nth_error G (ng_del x) = Some (raw_rows (rel_args (ng_N x) dels))) ->
  run_defs G (map chdef negs) = Some G1 ->
  exists vs, G1 = G ++ vs /\ length vs = length negs /\
    forall j x, nth_error negs j = Some x -> exists gs vss, nth_error vs j = Some (GA gs) /\ dl gs vss /\ chrows (ng_N x) adds dels vss.
Proof.
  intros negs. induction negs as [|x negs IH] using rev_ind; intros G adds dels G1 Sa Sd Hx Hr.
  - cbn in Hr. injection Hr as <-. exists []. rewrite app_nil_r. split; [reflexivity |]. split; [reflexivity |].
    intros j x H. destruct j; discriminate.
  - rewrite map_app, run_defs_app in Hr. destruct (run_defs G (map chdef negs)) as [G0|] eqn:H0; [| discriminate].
    destruct (IH G adds dels G0 Sa Sd (fun y Hy => Hx y (in_or_app _ _ _ (or_introl Hy))) H0) as [vs [-> [Lv Hv]]].
    cbn [map run_defs] in Hr. destruct (geval (G ++ vs) [] (chdef x)) as [w|] eqn:Hw; [| discriminate]. injection Hr as <-.
    assert (Hxin : In x (negs ++ [x])) by (apply in_or_app; right; left; reflexivity).
    destruct (Hx x Hxin) as [Ha Hd].
    destruct (chdef_ok (G ++ vs) [] x adds dels w Sa Sd (nth_error_app_l _ _ _ _ Ha) (nth_error_app_l _ _ _ _ Hd) Hw) as [gs [vss [-> [D C]]]].
    exists (vs ++ [GA gs]). rewrite <- app_assoc. split; [reflexivity |]. split; [rewrite !length_app, Lv; reflexivity |].
    intros j y Hj. destruct (Compare_dec.lt_dec j (length negs)) as [L | L].
    + rewrite nth_error_app1 in Hj by exact L. destruct (Hv j y Hj) as [gs' [vss' [E [D' C']]]].
      exists gs', vss'. rewrite nth_error_app1 by lia. auto.
    + rewrite nth_error_app2 in Hj by lia. destruct (j - length negs) as [|k] eqn:Ej; cbn in Hj; [| destruct k; discriminate].
      injection Hj as <-. exists gs, vss. rewrite nth_error_app2 by lia. replace (j - length vs) with 0 by lia. auto.
Qed.

(** ** The ghost globals: each overlaid table as the table it stands for *)

Definition dsel (sel : nglob -> nat) (selo : nglob -> option (nat * nat)) (negs : list nglob) : list ovl :=
  flat_map (fun x => match selo x with Some (pp, mm) => [mk_ovl (sel x) pp mm (ng_ts x)] | None => [] end) negs.

Lemma dsel_old : forall negs, flat_map ovl_old negs = dsel ng_old ng_oldo negs.
Proof. reflexivity. Qed.
Lemma dsel_new : forall negs, flat_map ovl_new negs = dsel ng_new ng_newo negs.
Proof. reflexivity. Qed.

Lemma in_dsel : forall sel selo negs o, In o (dsel sel selo negs) <->
  exists x pp mm, In x negs /\ selo x = Some (pp, mm) /\ o = mk_ovl (sel x) pp mm (ng_ts x).
Proof.
  intros sel selo negs o. unfold dsel. rewrite in_flat_map. split.
  - intros [x [Hx Ho]]. destruct (selo x) as [[pp mm]|] eqn:E; [| destruct Ho].
    destruct Ho as [<- | []]. exists x, pp, mm. auto.
  - intros [x [pp [mm [Hx [E ->]]]]]. exists x. split; [exact Hx |]. rewrite E. left. reflexivity.
Qed.

Lemma ghost_ok : forall sel selo negs G (rows : nglob -> list (list value)),
  (forall x, In x negs -> tab_at G (sel x) (selo x) (rows x)) ->
  (forall x y, In x negs -> In y negs -> sel x = sel y -> selo x = selo y /\ rows x = rows y) ->
  orel (dsel sel selo negs) G (gupd (dsel sel selo negs) G) /\
  (forall x, In x negs -> exists gs, nth_error (gupd (dsel sel selo negs) G) (sel x) = Some (GA gs) /\
                                 all_some (map row_args gs) = Some (rows x)) /\
  (forall i, (forall x, In x negs -> sel x <> i) -> nth_error (gupd (dsel sel selo negs) G) i = nth_error G i).
Proof.
  intros sel selo negs G rows Ht Hu. set (D := dsel sel selo negs).
  assert (Hov : forall i o, ovl_of D i = Some o -> exists x pp mm, In x negs /\ selo x = Some (pp, mm) /\ o = mk_ovl (sel x) pp mm (ng_ts x) /\ sel x = i).
  { intros i o Ho. destruct (ovl_of_in D i o Ho) as [Hin Eb]. apply in_dsel in Hin as [x [pp [mm [Hx [E ->]]]]].
    exists x, pp, mm. cbn in Eb. auto. }
  split.
  { apply gupd_orel. intros i o Ho. destruct (Hov i o Ho) as [x [pp [mm [Hx [E [-> <-]]]]]].
    pose proof (Ht x Hx) as T. rewrite E in T. cbn [tab_at] in T. destruct T as [B [Pv [M [H1 [H2 [H3 [H4 _]]]]]]].
    exists B, Pv, M. cbn [ov_p ov_m]. auto. }
  split.
  - intros x Hx. pose proof (Ht x Hx) as T. destruct (selo x) as [[pp mm]|] eqn:E; cbn [tab_at] in T.
    + destruct T as [B [Pv [M [H1 [H2 [H3 [H4 H5]]]]]]].
      assert (Hof : exists o, ovl_of D (sel x) = Some o).
      { unfold ovl_of. destruct (find (fun o => Nat.eqb (ov_b o) (sel x)) D) as [o|] eqn:F; [exists o; reflexivity |].
        exfalso. assert (Hin : In (mk_ovl (sel x) pp mm (ng_ts x)) D) by (apply in_dsel; exists x, pp, mm; auto).
        pose proof (find_none _ D F _ Hin) as N. cbn in N. rewrite PeanoNat.Nat.eqb_refl in N. discriminate. }
      destruct Hof as [o Ho]. destruct (Hov _ o Ho) as [y [pp' [mm' [Hy [Ey [-> Es]]]]]].
      destruct (Hu x y Hx Hy (eq_sym Es)) as [Eo Er]. rewrite E, Ey in Eo. injection Eo as <- <-.
      exists (oview B Pv M). split; [| exact H5]. rewrite Es in Ho. exact (gupd_some D G _ _ B Pv M Ho H1 H2 H3).
    + destruct T as [gs [H1 H2]]. exists gs. split; [| exact H2].
      rewrite gupd_none; [exact H1 |]. destruct (ovl_of D (sel x)) as [o|] eqn:Ho; [| reflexivity].
      destruct (Hov _ o Ho) as [y [pp [mm [Hy [Ey [_ Es]]]]]]. destruct (Hu x y Hx Hy (eq_sym Es)) as [Eo _].
      rewrite E, Ey in Eo. discriminate.
  - intros i Hi. apply gupd_none. destruct (ovl_of D i) as [o|] eqn:Ho; [| reflexivity].
    destruct (Hov i o Ho) as [x [pp [mm [Hx [_ [_ Es]]]]]]. exfalso. exact (Hi x Hx Es).
Qed.

(** ** The keys the changed facts of the negated relations give ([K]) *)

Definition kfact (adds dels : db) (negs : list nglob) (w : list value) : Prop :=
  exists x g c, In x negs /\ (In g adds \/ In g dels) /\ fst g = ng_N x /\ nth_error (snd g) (ng_c x) = Some c /\ w = [c].

Lemma enc_tab_rows : forall ts rows gs g, enc_tab ts rows = Some gs -> In g gs ->
  exists vs cs, In vs rows /\ g = GT cs /\ row_enc ts vs = Some cs.
Proof.
  intros ts rows. induction rows as [|vs rows IH]; intros gs g H Hg; cbn in H.
  - injection H as <-. destruct Hg.
  - destruct (row_enc ts vs) as [cs|] eqn:Ec; cbn in H; [| discriminate].
    destruct (enc_tab ts rows) as [gs'|] eqn:E; unfold enc_tab in E; rewrite E in H; [| discriminate]. injection H as <-.
    destruct Hg as [<- | Hg]; [exists vs, cs; split; [left; reflexivity | auto] |]. destruct (IH gs' g eq_refl Hg) as [vs' [cs' [H1 H2]]].
    exists vs', cs'. split; [right; exact H1 | exact H2].
Qed.

Lemma enc_tab_rows' : forall ts rows gs vs, enc_tab ts rows = Some gs -> In vs rows ->
  exists cs, In (GT cs) gs /\ row_enc ts vs = Some cs.
Proof.
  intros ts rows. induction rows as [|vs0 rows IH]; intros gs vs H Hv; [destruct Hv |]. cbn in H.
  destruct (row_enc ts vs0) as [cs|] eqn:Ec; cbn in H; [| discriminate].
  destruct (enc_tab ts rows) as [gs'|] eqn:E; unfold enc_tab in E; rewrite E in H; [| discriminate]. injection H as <-.
  destruct Hv as [<- | Hv]; [exists cs; split; [left; reflexivity | exact Ec] |].
  destruct (IH gs' vs eq_refl Hv) as [cs' [H1 H2]]. exists cs'. split; [right; exact H1 | exact H2].
Qed.

Lemma kbody_fold : forall G x gs acc res, (forall g, In g gs -> exists cs, g = GT cs /\ length cs = length (ng_ts x)) ->
  foldr_go G [] (kbody x) (GL acc) gs = Some res ->
  exists out, res = GL (out ++ acc) /\ forall y, In y out <-> exists cs c, In (GT cs) gs /\ nth_error cs (ng_c x) = Some c /\ y = GT [c].
Proof.
  intros G x gs. induction gs as [|g gs IH]; intros acc res Hg Hr; cbn [foldr_go] in Hr.
  - injection Hr as <-. exists []. split; [reflexivity |]. intros y. split; [intros [] | intros [cs [c [[] _]]]].
  - destruct (foldr_go G [] (kbody x) (GL acc) gs) as [r|] eqn:Ha; [| discriminate].
    destruct (IH acc r (fun g' Hg' => Hg g' (or_intror Hg')) Ha) as [out [-> Ho]].
    destruct (Hg g (or_introl eq_refl)) as [cs [-> Lc]].
    unfold kbody in Hr. rewrite geval_cons, geval_tup in Hr. cbn [gevals] in Hr. rewrite geval_proj in Hr. gsimp Hr.
    rewrite Lc, PeanoNat.Nat.eqb_refl in Hr.
    destruct (nth_error cs (ng_c x)) as [c|] eqn:Ec; [| discriminate]. injection Hr as <-.
    exists (GT [c] :: out). split; [reflexivity |]. intros y. split.
    + intros [<- | Hy]; [exists cs, c; split; [left; reflexivity | auto] |].
      apply Ho in Hy as [cs' [c' [H1 H2]]]. exists cs', c'. split; [right; exact H1 | exact H2].
    + intros [cs' [c' [[E | H1] [H2 ->]]]].
      * injection E as ->. rewrite Ec in H2. injection H2 as ->. left. reflexivity.
      * right. apply Ho. exists cs', c'. auto.
Qed.

Lemma enc_rows_cells : forall G i ts rows v, nth_error G i = Some (raw_rows rows) -> geval G [] (enc_rows i ts) = Some v ->
  exists gs, v = GL gs /\ enc_tab ts rows = Some gs.
Proof.
  intros G i ts rows v Hi Hv. rewrite (enc_rows_val G [] i ts rows Hi) in Hv.
  destruct (enc_tab ts rows) as [gs|]; [injection Hv as <-; exists gs; auto | discriminate].
Qed.


Lemma key_fwd : forall ts rows gs cs c cell, enc_tab ts rows = Some gs -> In (GT cs) gs -> nth_error cs c = Some cell ->
  exists vs v, In vs rows /\ nth_error vs c = Some v /\ dec cell = Some v.
Proof.
  intros ts rows gs cs c cell E Hc Ec. destruct (enc_tab_rows _ _ _ _ E Hc) as [vs [cs1 [Hv [Ecs Er]]]]. injection Ecs as <-.
  pose proof (row_enc_decs _ _ _ Er) as Dc. destruct (all_some_nth_error dec cs vs c cell Dc Ec) as [v [Dv Ev]].
  exists vs, v. auto.
Qed.

Lemma key_bwd : forall ts rows gs vs c v, enc_tab ts rows = Some gs -> In vs rows -> nth_error vs c = Some v ->
  exists cs cell, In (GT cs) gs /\ nth_error cs c = Some cell /\ dec cell = Some v.
Proof.
  intros ts rows gs vs c v E Hv Ev. destruct (enc_tab_rows' _ _ _ _ E Hv) as [cs [Hcs Er]].
  pose proof (row_enc_decs _ _ _ Er) as Dcs. destruct (nth_error cs c) as [cell|] eqn:Ec.
  - exists cs, cell. split; [exact Hcs |]. split; [exact Ec |].
    destruct (all_some_nth_error dec cs vs c cell Dcs Ec) as [v1 [Dv1 Ev1]]. rewrite Ev in Ev1. injection Ev1 as <-. exact Dv1.
  - exfalso. apply nth_error_None in Ec. pose proof (decs_length _ _ Dcs) as L1. apply nth_error_Some_length' in Ev. lia.
Qed.

Definition kgood (y : gv) : Prop := exists c v, y = GT [c] /\ dec c = Some v.

Lemma kgood_args : forall c v, dec c = Some v -> row_args (GT [c]) = Some [v].
Proof. intros c v H. cbn. unfold decs. cbn. rewrite H. reflexivity. Qed.

(** The keys of one negated relation's encoded rows ([gs], of [rows]). *)
Lemma keys_of : forall x ts rows gs out, enc_tab ts rows = Some gs ->
  (forall y, In y out <-> exists cs c, In (GT cs) gs /\ nth_error cs (ng_c x) = Some c /\ y = GT [c]) ->
  (forall y, In y out -> kgood y) /\
  (forall w, (exists vs v, In vs rows /\ nth_error vs (ng_c x) = Some v /\ w = [v]) <-> exists y, In y out /\ row_args y = Some w).
Proof.
  intros x ts rows gs out E Ho. split.
  - intros y Hy. apply Ho in Hy as [cs [c [Hc [Ec ->]]]]. destruct (key_fwd _ _ _ _ _ _ E Hc Ec) as [vs [v [_ [_ Dv]]]].
    exists c, v. auto.
  - intros w. split.
    + intros [vs [v [Hv [Ev ->]]]]. destruct (key_bwd _ _ _ _ _ _ E Hv Ev) as [cs [cell [Hcs [Ec Dc]]]].
      exists (GT [cell]). split; [apply Ho; exists cs, cell; auto | exact (kgood_args _ _ Dc)].
    + intros [y [Hy Ry]]. apply Ho in Hy as [cs [c [Hc [Ec ->]]]]. destruct (key_fwd _ _ _ _ _ _ E Hc Ec) as [vs [v [Hv [Ev Dv]]]].
      rewrite (kgood_args _ _ Dv) in Ry. injection Ry as <-. exists vs, v. auto.
Qed.

Lemma kfold_all : forall G negs adds dels res, StronglySorted flt adds -> StronglySorted flt dels ->
  (forall x, In x negs -> nth_error G (ng_add x) = Some (raw_rows (rel_args (ng_N x) adds)) /\
                          nth_error G (ng_del x) = Some (raw_rows (rel_args (ng_N x) dels))) ->
  geval G [] (fold_right (fun x acc => XFoldR (enc_rows (ng_add x) (ng_ts x)) (XFoldR (enc_rows (ng_del x) (ng_ts x)) acc (kbody x)) (kbody x)) XNil negs) = Some res ->
  exists L, res = GL L /\ (forall y, In y L -> kgood y) /\
    (forall w, kfact adds dels negs w <-> exists y, In y L /\ row_args y = Some w).
Proof.
  intros G negs adds dels. induction negs as [|x negs IH]; intros res Sa Sd Hx Hr; cbn [fold_right] in Hr.
  - rewrite gv_nil in Hr. injection Hr as <-. exists []. split; [reflexivity |]. split; [intros y [] |].
    intros w. split; [intros [x [_ [_ [[] _]]]] | intros [y [[] _]]].
  - destruct (Hx x (or_introl eq_refl)) as [Ha Hd].
    rewrite geval_foldr in Hr. rewrite geval_foldr in Hr.
    destruct (geval G [] (enc_rows (ng_add x) (ng_ts x))) as [va|] eqn:Ea; [| discriminate].
    destruct (enc_rows_cells G _ _ _ va Ha Ea) as [ga [-> Ega]].
    destruct (geval G [] (enc_rows (ng_del x) (ng_ts x))) as [vd|] eqn:Ed; [| discriminate].
    destruct (enc_rows_cells G _ _ _ vd Hd Ed) as [gd [-> Egd]].
    destruct (geval G [] (fold_right _ XNil negs)) as [vr|] eqn:Er; [| discriminate].
    destruct (IH vr Sa Sd (fun y Hy => Hx y (or_intror Hy)) eq_refl) as [L [-> [Lg Lm]]].
    assert (Cell : forall rows gs, enc_tab (ng_ts x) rows = Some gs -> forall g, In g gs -> exists cs, g = GT cs /\ length cs = length (ng_ts x)).
    { intros rows gs E g Hg. destruct (enc_tab_rows _ _ _ g E Hg) as [vs [cs [_ [-> Ec]]]]. exists cs. split; [reflexivity |].
      exact (proj1 (row_enc_length _ _ _ Ec)). }
    destruct (foldr_go G [] (kbody x) (GL L) gd) as [r1|] eqn:H1; [| discriminate].
    destruct (kbody_fold G x gd L r1 (Cell _ _ Egd) H1) as [od [-> Od]].
    destruct (kbody_fold G x ga (od ++ L) res (Cell _ _ Ega) Hr) as [oa [-> Oa]].
    destruct (keys_of x _ _ _ oa Ega Oa) as [Ga Ma]. destruct (keys_of x _ _ _ od Egd Od) as [Gd Md].
    exists (oa ++ od ++ L). split; [reflexivity |]. split.
    + intros y Hy. apply in_app_iff in Hy as [Hy | Hy]; [exact (Ga y Hy) |]. apply in_app_iff in Hy as [Hy | Hy]; [exact (Gd y Hy) | exact (Lg y Hy)].
    + intros w. split.
      * intros [x1 [g [c [Hx1 [Hg [Eg [Ec Ew]]]]]]]. subst w. destruct Hx1 as [Ex1 | Hx1].
        -- subst x1. destruct g as [gr gvs]. cbn [fst snd] in Eg, Ec. subst gr.
           destruct Hg as [Hg | Hg].
           ++ assert (Hw : exists vs v, In vs (rel_args (ng_N x) adds) /\ nth_error vs (ng_c x) = Some v /\ [c] = [v])
                by (exists gvs, c; split; [apply in_rel_args, Hg | auto]).
              destruct (proj1 (Ma [c]) Hw) as [y [Hy Ry]]. exists y. split; [apply in_or_app; left; exact Hy | exact Ry].
           ++ assert (Hw : exists vs v, In vs (rel_args (ng_N x) dels) /\ nth_error vs (ng_c x) = Some v /\ [c] = [v])
                by (exists gvs, c; split; [apply in_rel_args, Hg | auto]).
              destruct (proj1 (Md [c]) Hw) as [y [Hy Ry]]. exists y. split; [apply in_or_app; right; apply in_or_app; left; exact Hy | exact Ry].
        -- assert (Hw : kfact adds dels negs [c]) by (exists x1, g, c; auto).
           destruct (proj1 (Lm [c]) Hw) as [y [Hy Ry]].
           exists y. split; [apply in_or_app; right; apply in_or_app; right; exact Hy | exact Ry].
      * intros [y [Hy Ry]]. apply in_app_iff in Hy as [Hy | Hy]; [| apply in_app_iff in Hy as [Hy | Hy]].
        -- destruct (proj2 (Ma w) (ex_intro _ y (conj Hy Ry))) as [vs [v [Hv [Ev Ew]]]]. subst w.
           exists x, (ng_N x, vs), v. split; [left; reflexivity |]. split; [left; apply in_rel_args, Hv |]. auto.
        -- destruct (proj2 (Md w) (ex_intro _ y (conj Hy Ry))) as [vs [v [Hv [Ev Ew]]]]. subst w.
           exists x, (ng_N x, vs), v. split; [left; reflexivity |]. split; [right; apply in_rel_args, Hv |]. auto.
        -- destruct (proj2 (Lm w) (ex_intro _ y (conj Hy Ry))) as [x1 [g [c [Hx1 H1']]]].
           exists x1, g, c. split; [right; exact Hx1 | exact H1'].
Qed.

Theorem kdef_ok : forall G negs kty adds dels v, StronglySorted flt adds -> StronglySorted flt dels ->
  (forall x, In x negs -> nth_error G (ng_add x) = Some (raw_rows (rel_args (ng_N x) adds)) /\
                          nth_error G (ng_del x) = Some (raw_rows (rel_args (ng_N x) dels))) ->
  geval G [] (kdef negs kty) = Some v ->
  exists ks kv, v = GA ks /\ dl ks kv /\ forall w, In w kv <-> kfact adds dels negs w.
Proof.
  intros G negs kty adds dels v Sa Sd Hx Hv. unfold kdef in Hv. rewrite geval_prim in Hv. cbn [gevals] in Hv.
  rewrite geval_prim in Hv. cbn [gevals] in Hv.
  destruct (geval G [] (fold_right _ XNil negs)) as [r|] eqn:Er; [| discriminate].
  destruct (kfold_all G negs adds dels r Sa Sd Hx Er) as [L [-> [Lg Lm]]].
  cbn [prim_sem] in Hv. injection Hv as <-.
  assert (GL1 : Forall good_row L).
  { apply Forall_forall. intros y Hy. destruct (Lg y Hy) as [c [v [-> Dc]]]. exists [c], [v]. split; [reflexivity |].
    unfold decs. cbn. rewrite Dc. reflexivity. }
  destruct (sort_rows_ok L GL1) as [SS SI].
  assert (Gs : Forall good_row (sort_dedup row_cmp L)) by (apply Forall_forall; intros y Hy; apply SI in Hy; exact (proj1 (Forall_forall _ _) GL1 y Hy)).
  destruct (dl_of _ Gs SS) as [kv Dk]. exists (sort_dedup row_cmp L), kv. split; [reflexivity |]. split; [exact Dk |].
  intros w. rewrite (dl_in _ _ w Dk), Lm. split; intros [y [Hy Ry]]; exists y; (split; [apply SI; exact Hy | exact Ry]).
Qed.

(** ** The facts the negated atoms may reach ([X]) *)

Lemma Forall2_in_l : forall {A B} (R : A -> B -> Prop) l1 l2 a, Forall2 R l1 l2 -> In a l1 -> exists b, In b l2 /\ R a b.
Proof.
  intros A B R l1 l2 a F. induction F as [|x y l1 l2 Hxy F IH]; intros H; [destruct H |].
  destruct H as [<- | H]; [exists y; split; [left; reflexivity | exact Hxy] |].
  destruct (IH H) as [b [Hb Rb]]. exists b. split; [right; exact Hb | exact Rb].
Qed.

Lemma Forall2_in_r : forall {A B} (R : A -> B -> Prop) l1 l2 b, Forall2 R l1 l2 -> In b l2 -> exists a, In a l1 /\ R a b.
Proof.
  intros A B R l1 l2 b F. induction F as [|x y l1 l2 Hxy F IH]; intros H; [destruct H |].
  destruct H as [<- | H]; [exists x; split; [left; reflexivity | exact Hxy] |].
  destruct (IH H) as [a0 [Ha Ra]]. exists a0. split; [right; exact Ha | exact Ra].
Qed.

Lemma rules_of_one : forall r h, head r = h -> rules_of [r] h = [r].
Proof. intros r h E. unfold rules_of. cbn. rewrite E, String.eqb_refl. reflexivity. Qed.

Theorem xdef_ok : forall a tsP ag gK G s adds dels ks kv v,
  sa_ok a = true -> String.eqb (sh_rel (sa_sh a)) krel = false -> StronglySorted flt s ->
  (ag_negs ag <> [] -> tsP <> []) ->
  nth_error G gK = Some (GA ks) -> dl ks kv -> (forall w, In w kv <-> kfact adds dels (ag_negs ag) w) ->
  (ag_negs ag <> [] -> tab_at G (ag_Pold ag) None (rel_args (sh_rel (sa_sh a)) s)) ->
  (forall vs, In vs (rel_args (sh_rel (sa_sh a)) s) -> length vs = length tsP) ->
  negs_match a (ag_negs ag) ->
  geval G [] (xdef a tsP ag gK) = Some v ->
  exists xs xv, v = GA xs /\ dl xs xv /\ (forall vs, In vs xv -> In vs (rel_args (sh_rel (sa_sh a)) s)) /\
    (forall f, In f s -> fst f = sh_rel (sa_sh a) -> crit (sa_sh a) (dels ++ adds) f = true -> In (snd f) xv).
Proof.
  intros a tsP ag gK G s adds dels ks kv v Hok NK Ss Hts HK DK MK HPo Har Hm Hv.
  destruct (sa_ok_spec a Hok) as [Hsh [_ Hinj]].
  set (P := sh_rel (sa_sh a)) in *.
  assert (Empty : geval G [] (empty_tab tsP) = Some v -> (ag_negs ag = []) -> exists xs xv, v = GA xs /\ dl xs xv /\
            (forall vs, In vs xv -> In vs (rel_args P s)) /\ (forall f, In f s -> fst f = P -> crit (sa_sh a) (dels ++ adds) f = true -> In (snd f) xv)).
  { intros Hv' En. rewrite empty_tab_ok in Hv'. injection Hv' as <-. exists [], []. split; [reflexivity |].
    split; [split; [reflexivity | constructor] |]. split; [intros vs [] |]. intros f _ _ C. exfalso.
    unfold crit in C. destruct (match_pats [] (sh_pats (sa_sh a)) (snd f)); [| discriminate].
    unfold negs_match in Hm. rewrite En in Hm. inversion Hm as [E1 E2 | ]. rewrite <- E1 in C. discriminate. }
  unfold xdef in Hv. fold P in Hv.
  destruct (ag_negs ag) as [|x0 negs'] eqn:En; [exact (Empty Hv eq_refl) |].
  destruct tsP as [|kty tsP'] eqn:Et; [exfalso; apply (Hts ltac:(discriminate)); reflexivity |]. rewrite <- Et in *.
  destruct (cg_head _ _ P XNil) as [c|] eqn:Hc; [| discriminate].
  set (d := mkdb [(P, rel_args P s); (krel, kv)]).
  assert (NPK : P <> krel) by (intros E; rewrite E, String.eqb_refl in NK; discriminate).
  assert (DP : rel_args P d = rel_args P s).
  { apply rel_args_mkdb; [left; reflexivity | | apply rel_args_sorted', Ss].
    intros rows [E | [E | []]]; [injection E as E1; congruence | injection E as E1 E2; congruence]. }
  assert (DK' : rel_args krel d = kv).
  { apply rel_args_mkdb; [right; left; reflexivity | | exact (proj2 DK)].
    intros rows [E | [E | []]]; [injection E as E1 E2; congruence | injection E as E1; congruence]. }
  destruct (HPo ltac:(discriminate)) as [gP [HgP DgP]].
  assert (Ht : tabs_ok G (mk_cctx [(P, ag_Pold ag); (krel, gK)] [(P, tsP); (krel, [kty])]) d).
  { intros r T HT. unfold tabof in HT. cbn [cc_tab lookup] in HT.
    destruct (String.eqb r P) eqn:EP.
    - injection HT as <-. apply String.eqb_eq in EP. subst r. exists (GA gP). split; [exact HgP |].
      exists gP. split; [reflexivity |]. rewrite <- rel_args_slice, DP. exact DgP.
    - destruct (String.eqb r krel) eqn:EK; [| discriminate]. injection HT as <-. apply String.eqb_eq in EK. subst r.
      exists (GA ks). split; [exact HK |]. exists ks. split; [reflexivity |]. rewrite <- rel_args_slice, DK'. exact (proj1 DK). }
  assert (Ha : arity_ok (mk_cctx [(P, ag_Pold ag); (krel, gK)] [(P, tsP); (krel, [kty])]) d).
  { intros r ts f Hts' Hf. unfold tyof in Hts'. cbn [cc_ty lookup] in Hts'.
    assert (Hfr : In (snd f) (rel_args r d)) by (rewrite rel_args_slice; apply in_map, Hf).
    assert (Ef : fst f = r) by exact (slice_fst d r f Hf).
    destruct (String.eqb r P) eqn:EP.
    - injection Hts' as <-. apply String.eqb_eq in EP. subst r. rewrite DP in Hfr. exact (Har _ Hfr).
    - destruct (String.eqb r krel) eqn:EK; [| discriminate]. injection Hts' as <-. apply String.eqb_eq in EK. subst r.
      rewrite DK' in Hfr. apply MK in Hfr as [_ [_ [c0 [_ [_ [_ [_ Ew]]]]]]]. rewrite Ew. reflexivity. }
  destruct (cg_head_ok _ _ P XNil c G [] d tsP [] [] v Hc ltac:(unfold tyof; cbn [cc_ty lookup]; rewrite String.eqb_refl; reflexivity) Ht Ha (mkdb_sorted _) eq_refl eq_refl
              ltac:(constructor) ltac:(constructor) Hv) as [ol [ovs [-> [Dol [Sol [_ Iol]]]]]].
  rewrite (rules_of_one (xrule P krel 1 0 (length tsP)) P eq_refl) in Iol.
  exists ol, ovs. split; [reflexivity |]. split; [split; assumption |].
  assert (Hm0 : 0 < length tsP) by (rewrite Et; cbn; lia).
  assert (Hx : forall vs, In vs ovs <-> In (P, vs) d /\ length vs = length tsP /\
                 exists g w, In g d /\ fst g = krel /\ length (snd g) = 1 /\ nth_error (snd g) 0 = Some w /\ nth_error vs 0 = Some w).
  { intros vs. rewrite Iol. split.
    - intros [[] | [r [[<- | []] Hr]]]. rewrite rule_out_iff in Hr. apply (xrule_iff P krel 1 0 (length tsP) d (P, vs) ltac:(lia) Hm0) in Hr.
      cbn [fst snd] in Hr. destruct Hr as [H1 [_ H2]]. exact (conj H1 H2).
    - intros H. right. exists (xrule P krel 1 0 (length tsP)). split; [left; reflexivity |]. rewrite rule_out_iff.
      apply (xrule_iff P krel 1 0 (length tsP) d (P, vs) ltac:(lia) Hm0). cbn [fst snd]. destruct H as [H1 H2]. split; [exact H1 | split; [reflexivity | exact H2]]. }
  split.
  - intros vs Hvs. apply Hx in Hvs as [Hd _]. rewrite <- DP. apply in_rel_args, Hd.
  - intros f Hf Ef C.
    assert (Hn0 : In x0 (x0 :: negs')) by (left; reflexivity).
    destruct (Forall2_in_r _ _ _ _ Hm Hn0) as [nps0 [_ [_ [_ [y0 [Fv _]]]]]].
    assert (Hp : sh_pats (sa_sh a) = PVar y0 :: tl (sh_pats (sa_sh a))).
    { unfold first_var in Fv. destruct (sh_pats (sa_sh a)) as [|[z| |] ps]; try discriminate. injection Fv as ->. reflexivity. }
    destruct (crit_link _ _ _ _ _ Hp C) as [N [psN [Hn Hl]]].
    destruct (Forall2_in_l _ _ _ _ Hm Hn) as [x [Hx' [EN [_ [y1 [Fv1 Lk]]]]]].
    rewrite Fv in Fv1. injection Fv1 as <-. cbn [fst snd] in EN, Lk.
    destruct (Hl _ Lk) as [g [w [Hg [Eg [_ [Ew Ef0]]]]]].
    apply Hx. destruct f as [fr fv]. cbn [fst snd] in Ef, Ef0 |- *. subst fr.
    assert (HfP : In fv (rel_args P s)) by (apply in_rel_args, Hf).
    split; [apply in_rel_args; rewrite DP; exact HfP |]. split; [exact (Har _ HfP) |].
    exists (krel, [w]), w. split.
    + apply in_rel_args. rewrite DK'. apply MK. exists x, g, w. split; [exact Hx' |].
      split; [apply in_app_iff in Hg; tauto |]. split; [congruence |]. auto.
    + cbn [fst snd length nth_error]. auto.
Qed.

(** ** The candidates' pairs *)

Lemma lookup_map_in : forall {A B} (k : A -> string) (f : A -> B) l r T,
  lookup (map (fun x => (k x, f x)) l) r = Some T -> exists x, In x l /\ k x = r /\ f x = T.
Proof.
  intros A B k f l. induction l as [|y l IH]; intros r T H; [discriminate |]. cbn [map lookup] in H.
  destruct (String.eqb r (k y)) eqn:E.
  - injection H as <-. apply String.eqb_eq in E. exists y. split; [left; reflexivity | auto].
  - destruct (IH r T H) as [x [Hx Ex]]. exists x. split; [right; exact Hx | exact Ex].
Qed.

Lemma rlt_nodup : forall l, StronglySorted rlt l -> NoDup l.
Proof.
  induction l as [|x l IH]; intros S; constructor; inversion S as [|y l0 S0 F]; subst; [| exact (IH S0)].
  intros Hx. rewrite Forall_forall in F. specialize (F x Hx). unfold rlt in F. rewrite vals_cmp_refl in F. discriminate F.
Qed.

Lemma in_pmap : forall (P : rel) (l : list (list value)) (f : fact), In f (map (fun vs => (P, vs)) l) <-> fst f = P /\ In (snd f) l.
Proof.
  intros P l [r vs]. rewrite in_map_iff. cbn [fst snd]. split.
  - intros [w [E Hw]]. injection E as <- <-. auto.
  - intros [<- Hw]. exists vs. auto.
Qed.

Lemma pmap_nodup : forall (P : rel) l, StronglySorted rlt l -> NoDup (map (fun vs => (P, vs)) l).
Proof.
  intros P l S. apply FinFun.Injective_map_NoDup; [intros u w E; injection E; auto | exact (rlt_nodup l S)].
Qed.

(** The candidates [cvs] with the negated relations' rows in [t]. *)
Definition cdb (P : rel) (cvs : list (list value)) (negs : list nglob) (t : db) : db :=
  mkdb ((P, cvs) :: map (fun x => (ng_N x, rel_args (ng_N x) t)) negs).

Lemma cdb_P : forall P cvs negs t, ~ In P (map ng_N negs) -> StronglySorted rlt cvs -> rel_args P (cdb P cvs negs t) = cvs.
Proof.
  intros P cvs negs t NP S. apply rel_args_mkdb; [left; reflexivity | | exact S].
  intros rows [E | H]; [injection E as E; symmetry; exact E |].
  apply in_map_iff in H as [x [E Hx]]. injection E as E1 E2. exfalso. apply NP. rewrite <- E1. apply in_map, Hx.
Qed.

Lemma cdb_N : forall P cvs negs t x, In x negs -> ~ In P (map ng_N negs) -> StronglySorted flt t ->
  rel_args (ng_N x) (cdb P cvs negs t) = rel_args (ng_N x) t.
Proof.
  intros P cvs negs t x Hx NP St. apply rel_args_mkdb; [right; apply in_map_iff; exists x; auto | | apply rel_args_sorted', St].
  intros rows [E | H].
  - injection E as E1 E2. exfalso. apply NP. rewrite E1. apply in_map, Hx.
  - apply in_map_iff in H as [y [E Hy]]. injection E as E1 E2. rewrite <- E2, E1. reflexivity.
Qed.

Theorem pside : forall a tsP kts vt ngs sel selo gC G t cg cvs po v,
  sa_ok a = true -> StronglySorted flt t ->
  pairs_code (mk_cctx ((sh_rel (sa_sh a), gC) :: map (fun x => (ng_N x, sel x)) ngs)
                      ((sh_rel (sa_sh a), tsP) :: map (fun x => (ng_N x, ng_ts x)) ngs)) (sa_rA a) (sh_val (sa_sh a)) kts vt = Some po ->
  nth_error G gC = Some (GA cg) -> dl cg cvs -> (forall vs, In vs cvs -> length vs = length tsP) ->
  (forall x, In x ngs -> tab_at G (sel x) (selo x) (rel_args (ng_N x) t)) ->
  (forall x y, In x ngs -> In y ngs -> sel x = sel y -> selo x = selo y /\ ng_N x = ng_N y) ->
  (forall x, In x ngs -> sel x <> gC) ->
  (forall x f, In x ngs -> In f t -> fst f = ng_N x -> length (snd f) = length (ng_ts x)) ->
  ~ In (sh_rel (sa_sh a)) (map ng_N ngs) ->
  (forall r ps, In (r, ps) (negs (sh_rest (sa_sh a))) -> In r (map ng_N ngs)) ->
  geval G [] (dsub (dsel sel selo ngs) po) = Some v ->
  exists Ps Ld, v = GL Ps /\ all_some (map (pdec (sa_nk a)) Ps) = Some Ld /\
    (forall kv, In kv Ld <-> In kv (prs (db_oracle t) (sa_sh a) (map (fun vs => (sh_rel (sa_sh a), vs)) cvs))) /\
    forall zv k, cnt k Ld = cnt k (prs (db_oracle t) (sa_sh a) (map (fun vs => (sh_rel (sa_sh a), vs)) cvs)) /\
                 smz zv k Ld = smz zv k (prs (db_oracle t) (sa_sh a) (map (fun vs => (sh_rel (sa_sh a), vs)) cvs)).
Proof.
  intros a tsP kts vt ngs sel selo gC G t cg cvs po v Hok St Hpc HC DC LC Ht Hu Hne Ar NP Hng Hv.
  destruct (sa_ok_spec a Hok) as [Hsh [_ Hinj]]. destruct (shape_of_spec _ _ Hsh) as [Hrg _].
  set (P := sh_rel (sa_sh a)) in *.
  destruct (ghost_ok sel selo ngs G (fun x => rel_args (ng_N x) t) Ht
             (fun x y Hx Hy E => let (E1, E2) := Hu x y Hx Hy E in conj E1 (f_equal (fun r => rel_args r t) E2))) as [Orel [Hg Hother]].
  set (D := dsel sel selo ngs) in *.
  pose proof (dsub_ok D G (gupd D G) [] po v Orel Hv) as Hv'.
  set (d := cdb P cvs ngs t).
  assert (Scvs : StronglySorted rlt cvs) by exact (proj2 DC).
  assert (Ht' : tabs_ok (gupd D G) (mk_cctx ((P, gC) :: map (fun x => (ng_N x, sel x)) ngs) ((P, tsP) :: map (fun x => (ng_N x, ng_ts x)) ngs)) d).
  { intros r T HT. unfold tabof in HT. cbn [cc_tab lookup] in HT. destruct (String.eqb r P) eqn:EP.
    - injection HT as <-. apply String.eqb_eq in EP. subst r. exists (GA cg). split.
      + rewrite Hother; [exact HC |]. intros x Hx E. exact (Hne x Hx E).
      + exists cg. split; [reflexivity |]. rewrite <- rel_args_slice. unfold d. rewrite cdb_P by assumption. exact (proj1 DC).
    - apply (lookup_map_in ng_N sel) in HT as [x [Hx [Ex <-]]]. destruct (Hg x Hx) as [gs [E1 E2]].
      exists (GA gs). split; [exact E1 |]. exists gs. split; [reflexivity |]. rewrite <- rel_args_slice, <- Ex. unfold d.
      rewrite cdb_N by assumption. exact E2. }
  assert (Ha : arity_ok (mk_cctx ((P, gC) :: map (fun x => (ng_N x, sel x)) ngs) ((P, tsP) :: map (fun x => (ng_N x, ng_ts x)) ngs)) d).
  { intros r ts f Hts Hf. unfold tyof in Hts. cbn [cc_ty lookup] in Hts.
    assert (Hfr : In (snd f) (rel_args r d)) by (rewrite rel_args_slice; apply in_map, Hf).
    destruct (String.eqb r P) eqn:EP.
    - injection Hts as <-. apply String.eqb_eq in EP. subst r. unfold d in Hfr. rewrite cdb_P in Hfr by assumption. exact (LC _ Hfr).
    - apply (lookup_map_in ng_N ng_ts) in Hts as [x [Hx [Ex <-]]]. rewrite <- Ex in Hfr. unfold d in Hfr.
      rewrite cdb_N in Hfr by assumption. apply in_rel_args in Hfr. exact (Ar x _ Hx Hfr eq_refl). }
  destruct (pairs_ok _ _ _ _ _ _ _ _ _ _ Hrg Hpc Ht' Ha (mkdb_sorted _) Hv') as [Ps [Ld [-> [HLd [SLd ILd]]]]].
  assert (Hpr : forall kv, In kv Ld <-> In kv (prs (db_oracle t) (sa_sh a) (map (fun vs => (P, vs)) cvs))).
  { intros kv. rewrite ILd. apply (pairs_of_db a d t _ kv Hsh).
    - intros f Ef. unfold d, cdb. rewrite in_mkdb, in_pmap. split.
      + intros [rr [Hrr [E1 E2]]]. destruct Hrr as [<- | Hrr].
        * cbn [fst snd] in E1, E2. auto.
        * apply in_map_iff in Hrr as [x [<- Hx]]. exfalso. apply NP. cbn [fst snd] in E1. unfold P. rewrite <- Ef, E1. apply in_map, Hx.
      + intros [_ Hf]. exists (P, cvs). split; [left; reflexivity |]. cbn [fst snd]. auto.
    - intros f Hf. apply in_pmap in Hf as [E _]. exact E.
    - intros r ps Hr f Ef. unfold d, cdb. rewrite in_mkdb. pose proof (Hng r ps Hr) as Hrn. split.
      + intros [rr [Hrr [E1 E2]]]. destruct Hrr as [<- | Hrr].
        * exfalso. apply NP. cbn [fst snd] in E1. rewrite <- E1, Ef. exact Hrn.
        * apply in_map_iff in Hrr as [x [<- Hx]]. cbn [fst snd] in E1, E2. apply in_rel_args in E2.
          destruct f as [fr fv]. cbn [fst snd] in *. rewrite E1. exact E2.
      + intros Hf. apply in_map_iff in Hrn as [x [Ex Hx]]. exists (ng_N x, rel_args (ng_N x) t).
        split; [right; apply in_map_iff; exists x; auto |]. cbn [fst snd]. split; [congruence |]. apply in_rel_args.
        destruct f as [fr fv]. cbn [fst snd] in *. rewrite Ex, <- Ef. exact Hf. }
  exists Ps, Ld. split; [reflexivity |]. split; [exact HLd |]. split; [exact Hpr |].
  apply (pairs_count Ld (db_oracle t) (sa_sh a) _ SLd Hinj (pmap_nodup P cvs Scvs) Hpr).
Qed.

(** ** The candidate rows *)

Lemma ev_tolist : forall G rho g l, nth_error G g = Some (GA l) -> geval G rho (XPrim PToList [XGlob g]) = Some (GL l).
Proof. intros G rho g l H. rewrite geval_prim. cbn [gevals]. rewrite gv_glob, H. reflexivity. Qed.

Lemma ev_merge_arr : forall G rho ts e1 e2 a b, geval G rho e1 = Some (GL a) -> geval G rho e2 = Some (GL b) ->
  geval G rho (XPrim PArr [XPrim (PMergeRows ts) [e1; e2]]) = Some (GA (gmerge row_cmp a b)).
Proof. intros G rho ts e1 e2 a b H1 H2. rewrite geval_prim. cbn [gevals]. rewrite geval_prim. cbn [gevals]. rewrite H1, H2. reflexivity. Qed.

Lemma ev_minus : forall G rho ts e1 e2 a b, geval G rho e1 = Some (GL a) -> geval G rho e2 = Some (GL b) ->
  geval G rho (XPrim (PMinusRows ts) [e1; e2]) = Some (GL (gminus row_cmp a b)).
Proof. intros G rho ts e1 e2 a b H1 H2. rewrite geval_prim. cbn [gevals]. rewrite H1, H2. reflexivity. Qed.

Lemma ev_len : forall G rho g l v, nth_error G g = Some (GA l) -> geval G rho (XPrim PLen [XGlob g]) = Some v ->
  in_range (Z.of_nat (length l)) = true.
Proof.
  intros G rho g l v H Hv. rewrite geval_prim in Hv. cbn [gevals] in Hv. rewrite gv_glob, H in Hv. cbn [prim_sem] in Hv.
  destruct (in_range (Z.of_nat (length l))); [reflexivity | discriminate].
Qed.

Lemma run_defs_cons : forall G d ds G', run_defs G (d :: ds) = Some G' ->
  exists v, geval G [] d = Some v /\ run_defs (G ++ [v]) ds = Some G'.
Proof. intros G d ds G' H. cbn [run_defs] in H. destruct (geval G [] d) as [v|]; [exists v; auto | discriminate]. Qed.

(** ** The stores after the patch *)

Definition zrow_ok (a : sagg) (zrow : option gv) : Prop :=
  match sa_zero a, zrow with
  | Some c, Some gc => dec gc = Some c
  | None, None => True
  | _, _ => False
  end.

Lemma nth_suf : forall {A} (G l : list A) n, nth_error (G ++ l) (n + length G) = nth_error l n.
Proof. intros A G l n. rewrite nth_error_app2 by lia. f_equal. lia. Qed.

Lemma srep_nil_iff : forall nk F S, srep nk F S -> (S = [] <-> forall k, length k = nk -> F k = (0%Z, 0%Z)).
Proof.
  intros nk F S [vss [A [_ Iv]]]. split.
  - intros -> k Lk. cbn in A. injection A as <-. destruct (F k) as [n z] eqn:EF.
    assert (Hc : ~ (exists k0, length k0 = nk /\ F k0 <> (0%Z, 0%Z) /\ srow k (F k) = srow k0 (F k0))).
    { intros Hx. exact (proj2 (Iv (srow k (F k))) Hx). }
    destruct (Z.eq_dec n 0) as [-> | Hn]; [destruct (Z.eq_dec z 0) as [-> | Hz]; [reflexivity |] |];
      exfalso; apply Hc; exists k; (split; [exact Lk |]); (split; [rewrite EF; intros E; injection E; lia | reflexivity]).
  - intros H. destruct S as [|g S']; [reflexivity |]. exfalso. cbn [map all_some] in A.
    destruct (row_args g) as [v|]; [| discriminate]. destruct (all_some (map row_args S')); [| discriminate]. injection A as <-.
    destruct (proj1 (Iv v) (or_introl eq_refl)) as [k [Lk [Nk _]]]. exact (Nk (H k Lk)).
Qed.

Lemma summ_nz : forall a s k, summ a s k <> (0%Z, 0%Z) <-> 0 < cnt k (PR a s).
Proof.
  intros a s k. unfold summ. split.
  - intros H. destruct (cnt k (PR a s)) eqn:E; [| lia]. exfalso. apply H. rewrite (smz_zero _ _ _ E), ?E. reflexivity.
  - intros H E. injection E as E1 _. lia.
Qed.

Lemma PR_zero_iff : forall a s, shape_of (sa_rA a) = Some (sa_sh a) ->
  PR a s = [] <-> forall k, length k = sa_nk a -> summ a s k = (0%Z, 0%Z).
Proof.
  intros a s Hsh. split.
  - intros E k _. unfold summ. rewrite E. reflexivity.
  - intros H. apply PR_nil. intros [k v] Hkv. pose proof (PR_key_length a s k v Hsh Hkv) as Lk.
    exact (proj2 (summ_nz a s k) (proj2 (cnt_pos k (PR a s)) (ex_intro _ v Hkv)) (H k Lk)).
Qed.

Lemma hfacts_summ : forall a s vs, sa_ok a = true -> sum_kind (sa_fk a) = true -> StronglySorted flt s -> gok a s ->
  In vs (rel_args (sa_h a) (hfacts a s)) <->
  (exists k, length k = sa_nk a /\ summ a s k <> (0%Z, 0%Z) /\
     vs = k ++ [VInt (res_of (sa_fk a) (fst (summ a s k)) (snd (summ a s k)))]) \/
  (exists c, sa_zero a = Some c /\ (forall k, length k = sa_nk a -> summ a s k = (0%Z, 0%Z)) /\ vs = [c]).
Proof.
  intros a s vs Hok Hsk Ss Hg. destruct (sa_ok_spec a Hok) as [Hsh _].
  rewrite in_rel_args, (hfacts_cnt a s (sa_h a, vs) Hok Hsk Ss Hg). split.
  - intros [[k [Lk [Ck E]]] | [c [Zc [E1 E2]]]].
    + left. exists k. split; [exact Lk |]. split; [apply summ_nz; exact Ck |]. injection E as E. exact E.
    + right. exists c. split; [exact Zc |]. split; [exact (proj1 (PR_zero_iff a s Hsh) E1) |]. injection E2 as E2. exact E2.
  - intros [[k [Lk [Nz ->]]] | [c [Zc [E1 ->]]]].
    + left. exists k. split; [exact Lk |]. split; [apply summ_nz; exact Nz | reflexivity].
    + right. exists c. split; [exact Zc |]. split; [exact (proj2 (PR_zero_iff a s Hsh) E1) | reflexivity].
Qed.

Lemma hfacts_sorted : forall a s, StronglySorted rlt (rel_args (sa_h a) (hfacts a s)).
Proof. intros a s. apply rel_args_sorted'. unfold hfacts. apply (proj2 (norm_spec _)). Qed.

Lemma hrows_same : forall a s s', sa_ok a = true -> sum_kind (sa_fk a) = true -> StronglySorted flt s -> StronglySorted flt s' ->
  gok a s -> gok a s' -> (forall k, summ a s k = summ a s' k) ->
  rel_args (sa_h a) (hfacts a s) = rel_args (sa_h a) (hfacts a s').
Proof.
  intros a s s' Hok Hsk Ss Ss' G1 G2 E. apply rlt_unique; [apply hfacts_sorted | apply hfacts_sorted |].
  intros vs. rewrite (hfacts_summ a s vs Hok Hsk Ss G1), (hfacts_summ a s' vs Hok Hsk Ss' G2). split.
  - intros [[k [Lk [Nz Ev]]] | [c [Zc [Z0 Ev]]]].
    + left. exists k. rewrite <- (E k). auto.
    + right. exists c. split; [exact Zc |]. split; [intros k Lk; rewrite <- (E k); exact (Z0 k Lk) | exact Ev].
  - intros [[k [Lk [Nz Ev]]] | [c [Zc [Z0 Ev]]]].
    + left. exists k. rewrite (E k). auto.
    + right. exists c. split; [exact Zc |]. split; [intros k Lk; rewrite (E k); exact (Z0 k Lk) | exact Ev].
Qed.

Lemma fsh_nil : forall F sgn zv k, fsh F sgn zv [] k = F k.
Proof.
  intros F sgn zv k. unfold fsh. replace (cnt k []) with 0 by reflexivity. replace (smz zv k []) with 0%Z by reflexivity.
  destruct (F k) as [n z]. cbn [fst snd]. f_equal; lia.
Qed.

(** [S]'s rebuild: the old pairs out, the new ones in. *)
Lemma rb_ok : forall G rho nk sts fk gPo gPn gS Pso Psn Ldo Ldn Sl F v,
  nth_error G gPo = Some (GL Pso) -> nth_error G gPn = Some (GL Psn) -> nth_error G gS = Some (GA Sl) ->
  srep nk F Sl -> all_some (map (pdec nk) Pso) = Some Ldo -> all_some (map (pdec nk) Psn) = Some Ldn ->
  geval G rho (XPrim PArr [XFoldR (XGlob gPn) (XFoldR (XGlob gPo) (XPrim PToList [XGlob gS]) (supd nk sts fk (-1))) (supd nk sts fk 1)]) = Some v ->
  exists S2, v = GA S2 /\ srep nk (fsh (fsh F (-1) (zv_of fk) Ldo) 1 (zv_of fk) Ldn) S2 /\ (forall kv, In kv Ldn -> good_fk fk (snd kv)).
Proof.
  intros G rho nk sts fk gPo gPn gS Pso Psn Ldo Ldn Sl F v Ho Hn HS SR Ao An Hv.
  rewrite geval_prim in Hv. cbn [gevals] in Hv. rewrite geval_foldr, gv_glob, Hn, geval_foldr, gv_glob, Ho, (ev_tolist _ _ _ _ HS) in Hv.
  cbv beta iota in Hv.
  destruct (foldr_go G rho (supd nk sts fk (-1)) (GL Sl) Pso) as [r1|] eqn:H1; [| discriminate].
  destruct (sfold_ok G rho nk sts fk (-1) F Pso Ldo Sl r1 ltac:(lia) SR Ao H1) as [S1 [-> [SR1 _]]].
  destruct (foldr_go G rho (supd nk sts fk 1) (GL S1) Psn) as [r2|] eqn:H2; [| discriminate].
  destruct (sfold_ok G rho nk sts fk 1 _ Psn Ldn S1 r2 ltac:(lia) SR1 An H2) as [S2 [-> [SR2 Gd]]].
  cbn [prim_sem] in Hv. injection Hv as <-. exists S2. auto.
Qed.

(** [H]'s rebuild from the new [S]. *)
Lemma hb_ok : forall a s' G rho hts zrow gS S2 v, sa_ok a = true -> sum_kind (sa_fk a) = true ->
  StronglySorted flt s' -> gok a s' -> zrow_ok a zrow ->
  nth_error G gS = Some (GA S2) -> srep (sa_nk a) (summ a s') S2 ->
  geval G rho (XPrim PArr [reenc hts (XPrim PToList [hbuild (sa_nk a) (sa_fk a) zrow (XPrim PToList [XGlob gS])])]) = Some v ->
  exists Hl, v = GA Hl /\ enc_tab hts (rel_args (sa_h a) (hfacts a s')) = Some Hl.
Proof.
  intros a s' G rho hts zrow gS S2 v Hok Hsk Ss' Gk Hz HS SR Hv.
  rewrite geval_prim in Hv. cbn [gevals] in Hv.
  destruct (geval G rho (reenc hts _)) as [r|] eqn:Er; [| discriminate].
  destruct (geval G rho (hbuild (sa_nk a) (sa_fk a) zrow (XPrim PToList [XGlob gS]))) as [hv|] eqn:Eh.
  2: { exfalso. unfold reenc in Er. rewrite geval_foldr, geval_prim in Er. cbn [gevals] in Er. rewrite Eh in Er. discriminate. }
  assert (Hsl : forall rho', geval G rho' (XPrim PToList [XGlob gS]) = Some (GL S2)) by (intros rho'; exact (ev_tolist _ _ _ _ HS)).
  assert (Hz' : forall gc, zrow = Some gc -> exists c, dec gc = Some c).
  { intros gc E. unfold zrow_ok in Hz. rewrite E in Hz. destruct (sa_zero a) as [c|]; [exists c; exact Hz | destruct Hz]. }
  destruct (hbuild_ok G rho (sa_nk a) (sa_fk a) zrow _ S2 (summ a s') hv Hsk SR Hsl Hz' Eh) as [hs [vss [-> [Ahs [Svss Ivss]]]]].
  assert (El : geval G rho (XPrim PToList [hbuild (sa_nk a) (sa_fk a) zrow (XPrim PToList [XGlob gS])]) = Some (GL hs))
    by (rewrite geval_prim; cbn [gevals]; rewrite Eh; reflexivity).
  destruct (reenc_val G rho hts _ hs r El Er) as [vss' [gs [A' [Eg ->]]]].
  rewrite Ahs in A'. injection A' as <-.
  cbn [prim_sem] in Hv. injection Hv as <-. exists gs. split; [reflexivity |].
  replace (rel_args (sa_h a) (hfacts a s')) with vss; [exact Eg |].
  apply rlt_unique; [exact Svss | apply hfacts_sorted |].
  intros vs. rewrite Ivss, (hfacts_summ a s' vs Hok Hsk Ss' Gk), (srep_nil_iff _ _ _ SR). split.
  - intros [H | [HS0 [gc [c [Ez [Dc ->]]]]]]; [left; exact H | right].
    exists c. unfold zrow_ok in Hz. rewrite Ez in Hz. destruct (sa_zero a) as [c'|]; [| destruct Hz].
    rewrite Dc in Hz. injection Hz as ->. split; [reflexivity |]. split; [exact HS0 | reflexivity].
  - intros [H | [c [Ez [HS0 ->]]]]; [left; exact H | right].
    split; [exact HS0 |]. unfold zrow_ok in Hz. rewrite Ez in Hz. destruct zrow as [gc|]; [| destruct Hz].
    exists gc, c. auto.
Qed.

(** ** One aggregate's suffix *)

Lemma nth_after : forall {A} (G l : list A) b i, length G = b -> nth_error (G ++ l) (b + i) = nth_error l i.
Proof. intros A G l b i L. rewrite nth_error_app2 by lia. f_equal. lia. Qed.

Lemma nth_at : forall {A} (G l : list A) b i j w, length G = b -> j = b + i -> nth_error l i = Some w -> nth_error (G ++ l) j = Some w.
Proof. intros A G l b i j w L -> H. rewrite nth_after by exact L. exact H. Qed.

Ltac at_ LG k := eapply nth_at; [exact LG | instantiate (1 := k); lia | reflexivity].

Lemma summ_fsh : forall a F Ldo Ldn s s', (forall k, F k = summ a s k) ->
  (forall k, (Z.of_nat (cnt k (PR a s')) = Z.of_nat (cnt k (PR a s)) - Z.of_nat (cnt k Ldo) + Z.of_nat (cnt k Ldn))%Z /\
             smz (zv_of (sa_fk a)) k (PR a s') = (smz (zv_of (sa_fk a)) k (PR a s) - smz (zv_of (sa_fk a)) k Ldo + smz (zv_of (sa_fk a)) k Ldn)%Z) ->
  forall k, fsh (fsh F (-1) (zv_of (sa_fk a)) Ldo) 1 (zv_of (sa_fk a)) Ldn k = summ a s' k.
Proof.
  intros a F Ldo Ldn s s' EF H k. unfold fsh. cbn [fst snd]. rewrite EF. unfold summ. cbn [fst snd].
  destruct (H k) as [H1 H2]. f_equal; lia.
Qed.

Theorem sgen_ok : forall D a tsP kts hts vt zrow ag b code G G' s s' adds dels Sv Hv,
  sgen a tsP kts hts vt zrow ag b = Some code ->
  sa_ok a = true -> sum_kind (sa_fk a) = true -> String.eqb (sh_rel (sa_sh a)) krel = false -> tsP <> [] ->
  zrow_ok a zrow -> length G = b ->
  StronglySorted flt s -> StronglySorted flt s' -> adds = fresh s' s -> dels = fresh s s' ->
  nth_error G (ag_S ag) = Some Sv -> nth_error G (ag_H ag) = Some Hv -> sinv a hts s Sv Hv ->
  nth_error G (ag_dP ag) = Some (raw_rows (rel_args (sh_rel (sa_sh a)) dels)) ->
  nth_error G (ag_aP ag) = Some (raw_rows (rel_args (sh_rel (sa_sh a)) adds)) ->
  (ag_negs ag <> [] -> tab_at G (ag_Pold ag) None (rel_args (sh_rel (sa_sh a)) s)) ->
  (forall x, In x (ag_negs ag) -> nglob_ok D G s s' adds dels x) ->
  negs_match a (ag_negs ag) -> negs_apart (ag_negs ag) -> ~ In (sh_rel (sa_sh a)) (map ng_N (ag_negs ag)) ->
  (forall vs, In vs (rel_args (sh_rel (sa_sh a)) s) -> length vs = length tsP) ->
  (forall vs, In vs (rel_args (sh_rel (sa_sh a)) s') -> length vs = length tsP) ->
  (forall x f, In x (ag_negs ag) -> In f s -> fst f = ng_N x -> length (snd f) = length (ng_ts x)) ->
  (forall x f, In x (ag_negs ag) -> In f s' -> fst f = ng_N x -> length (snd f) = length (ng_ts x)) ->
  run_defs G code = Some G' ->
  exists vs S' H', G' = G ++ vs /\ length vs = sgen_len /\
    nth_error vs 8 = Some S' /\ nth_error vs 9 = Some H' /\ sinv a hts s' S' H'.
Proof.
  intros D a tsP kts hts vt zrow ag b code G G' s s' adds dels Sv Hv Hc Hok Hsk HNK HtsP Hz LG Ss Ss' Ea Ed
    HS HH Hsinv HdP HaP HPo Hng Hm Hap HnP ArP ArP' ArN ArN' Hr.
  destruct (sa_ok_spec a Hok) as [Hsh [_ Hinj]].
  assert (Hlf : lets_fresh (sh_pats (sa_sh a)) (sh_rest (sa_sh a)) = true).
  { unfold inj_ok in Hinj. apply andb_true_iff in Hinj as [_ H]. exact H. }
  assert (Sa : StronglySorted flt adds) by (rewrite Ea; apply fresh_sorted, Ss').
  assert (Sd : StronglySorted flt dels) by (rewrite Ed; apply fresh_sorted, Ss).
  assert (Ia : forall f, In f adds <-> In f s' /\ ~ In f s) by (intros f; rewrite Ea; apply fresh_iff; assumption).
  assert (Id : forall f, In f dels <-> In f s /\ ~ In f s') by (intros f; rewrite Ed; apply fresh_iff; assumption).
  destruct Hsinv as [Sl [Hl [-> [-> [SR [EH [RH Gk]]]]]]].
  unfold sgen in Hc. cbv zeta in Hc.
  match type of Hc with context [pairs_code (mk_cctx ((_, S (S (S (S b)))) :: ?l) ?tys) (sa_rA a) ?e kts vt] =>
    destruct (pairs_code (mk_cctx ((sh_rel (sa_sh a), S (S (S (S b)))) :: l) tys) (sa_rA a) e kts vt) as [po|] eqn:Hpo; [| discriminate] end.
  cbn [obind] in Hc.
  match type of Hc with context [pairs_code (mk_cctx ((_, S (S (S (S (S b))))) :: ?l) ?tys) (sa_rA a) ?e kts vt] =>
    destruct (pairs_code (mk_cctx ((sh_rel (sa_sh a), S (S (S (S (S b))))) :: l) tys) (sa_rA a) e kts vt) as [pn|] eqn:Hpn; [| discriminate] end.
  cbn [obind] in Hc. injection Hc as <-.
  set (P := sh_rel (sa_sh a)) in *. set (negs := ag_negs ag) in *.
  (* the eleven definitions *)
  destruct (run_defs_cons _ _ _ _ Hr) as [v0 [E0 Hr0]].
  destruct (run_defs_cons _ _ _ _ Hr0) as [v1 [E1 Hr1]].
  destruct (run_defs_cons _ _ _ _ Hr1) as [v2 [E2 Hr2]].
  destruct (run_defs_cons _ _ _ _ Hr2) as [v3 [E3 Hr3]].
  destruct (run_defs_cons _ _ _ _ Hr3) as [v4 [E4 Hr4]].
  destruct (run_defs_cons _ _ _ _ Hr4) as [v5 [E5 Hr5]].
  destruct (run_defs_cons _ _ _ _ Hr5) as [v6 [E6 Hr6]].
  destruct (run_defs_cons _ _ _ _ Hr6) as [v7 [E7 Hr7]].
  destruct (run_defs_cons _ _ _ _ Hr7) as [v8 [E8 Hr8]].
  destruct (run_defs_cons _ _ _ _ Hr8) as [v9 [E9 Hr9]].
  destruct (run_defs_cons _ _ _ _ Hr9) as [v10 [E10 Hr10]].
  cbn [run_defs] in Hr10. injection Hr10 as <-.
  rewrite <- !app_assoc in E2. rewrite <- !app_assoc in E3. rewrite <- !app_assoc in E4. rewrite <- !app_assoc in E5.
  rewrite <- !app_assoc in E6. rewrite <- !app_assoc in E7. rewrite <- !app_assoc in E8. rewrite <- !app_assoc in E9.
  rewrite <- !app_assoc in E10. cbn [app] in E2, E3, E4, E5, E6, E7, E8, E9, E10.
  exists [v0; v1; v2; v3; v4; v5; v6; v7; v8; v9; v10].
  (* the facts of the negated relations *)
  assert (Hngab : forall x, In x negs -> nth_error G (ng_add x) = Some (raw_rows (rel_args (ng_N x) adds)) /\
                                         nth_error G (ng_del x) = Some (raw_rows (rel_args (ng_N x) dels))).
  { intros x Hx. destruct (Hng x Hx) as [_ [A1 [A2 _]]]. split; assumption. }
  (* K *)
  destruct (kdef_ok G negs (hd TUnit tsP) adds dels v0 Sa Sd Hngab E0) as [ks [kv [-> [DK MK]]]].
  (* X *)
  assert (HK : nth_error (G ++ [GA ks]) b = Some (GA ks)) by at_ LG 0.
  destruct (xdef_ok a tsP ag b (G ++ [GA ks]) s adds dels ks kv v1 Hok HNK Ss ltac:(intros _; exact HtsP) HK DK MK
              ltac:(intros N; apply tab_at_app, HPo, N) ArP Hm E1) as [xs [xv [-> [DX [Xs Xc]]]]].
  (* P's removed and added rows *)
  assert (HdP2 : nth_error (G ++ [GA ks; GA xs]) (ag_dP ag) = Some (raw_rows (rel_args P dels))) by (apply nth_error_app_l, HdP).
  destruct (enc_rows_dl _ [] _ tsP _ v2 HdP2 (rel_args_sorted' _ _ Sd) E2) as [gd [-> Dd]].
  assert (HaP3 : nth_error (G ++ [GA ks; GA xs; GL gd]) (ag_aP ag) = Some (raw_rows (rel_args P adds))) by (apply nth_error_app_l, HaP).
  destruct (enc_rows_dl _ [] _ tsP _ v3 HaP3 (rel_args_sorted' _ _ Sa) E3) as [ga [-> Da]].
  (* the candidates *)
  rewrite (ev_merge_arr _ _ tsP _ _ gd xs) in E4; [| rewrite gv_glob; at_ LG 2 | apply ev_tolist; at_ LG 1].
  injection E4 as <-.
  rewrite (ev_merge_arr _ _ tsP _ _ ga (gminus row_cmp xs gd)) in E5;
    [| rewrite gv_glob; at_ LG 3 | apply ev_minus; [apply ev_tolist; at_ LG 1 | rewrite gv_glob; at_ LG 2]].
  injection E5 as <-.
  destruct (dl_merge gd xs _ _ Dd DX) as [co [Dco Ico]].
  destruct (dl_minus xs gd _ _ DX Dd) as [xm [Dxm Ixm]].
  destruct (dl_merge ga _ _ _ Da Dxm) as [cn [Dcn Icn]].
  assert (XinS : forall vs, In vs xv -> In (P, vs) s) by (intros vs Hv; apply in_rel_args, Xs, Hv).
  assert (Lco : forall vs, In vs co -> length vs = length tsP).
  { intros vs Hv. apply Ico in Hv as [Hv | Hv]; apply ArP; [| apply Xs, Hv]. apply in_rel_args. apply in_rel_args, Id in Hv. apply Hv. }
  assert (Lcn : forall vs, In vs cn -> length vs = length tsP).
  { intros vs Hv. apply Icn in Hv as [Hv | Hv]; apply ArP'.
    - apply in_rel_args. apply in_rel_args, Ia in Hv. apply Hv.
    - apply Ixm in Hv as [Hx Hnd]. apply in_rel_args. pose proof (XinS vs Hx) as Hs.
      destruct (in_dec fact_eq_dec (P, vs) s') as [H | H]; [exact H |]. exfalso. apply Hnd, in_rel_args, Id. auto. }
  (* the pairs before and after *)
  assert (Hlt : forall x, In x negs -> ng_old x < b /\ ng_new x < b).
  { intros x Hx. destruct (Hng x Hx) as [_ [_ [_ [T1 T2]]]]. rewrite <- LG. split; eapply tab_at_lt; eassumption. }
  assert (Hnegs : forall r ps, In (r, ps) (AggMaint.negs (sh_rest (sa_sh a))) -> In r (map ng_N negs)).
  { intros r ps Hrp. destruct (Forall2_in_l _ _ _ _ Hm Hrp) as [x [Hx [Ex _]]]. cbn [fst] in Ex. rewrite <- Ex. apply in_map, Hx. }
  match type of E6 with geval ?G6 _ _ = _ => assert (HC6 : nth_error G6 (S (S (S (S b)))) = Some (GA (gmerge row_cmp gd xs))) by at_ LG 4 end.
  match type of E7 with geval ?G7 _ _ = _ => assert (HC7 : nth_error G7 (S (S (S (S (S b))))) = Some (GA (gmerge row_cmp ga (gminus row_cmp xs gd)))) by at_ LG 5 end.
  destruct (pside a tsP kts vt negs ng_old ng_oldo (S (S (S (S b)))) _ s _ co po v6 Hok Ss Hpo
              HC6 Dco Lco
              ltac:(intros x Hx; apply tab_at_app; apply (Hng x Hx))
              ltac:(intros x y Hx Hy E; destruct (Hap x y Hx Hy) as [A1 _]; destruct (A1 E) as [B1 B2]; split; [exact B2 | exact B1])
              ltac:(intros x Hx E; pose proof (Hlt x Hx); lia)
              ArN HnP Hnegs E6) as [Pso [Ldo [-> [Ao [Io Co]]]]].
  destruct (pside a tsP kts vt negs ng_new ng_newo (S (S (S (S (S b))))) _ s' _ cn pn v7 Hok Ss' Hpn
              HC7 Dcn Lcn
              ltac:(intros x Hx; apply tab_at_app; apply (Hng x Hx))
              ltac:(intros x y Hx Hy E; destruct (Hap x y Hx Hy) as [_ [A1 _]]; destruct (A1 E) as [B1 B2]; split; [exact B2 | exact B1])
              ltac:(intros x Hx E; pose proof (Hlt x Hx); lia)
              ArN' HnP Hnegs E7) as [Psn [Ldn [-> [An [In' Cn]]]]].
  (* the counts *)
  set (Xf := map (fun vs => (P, vs)) xv).
  set (Cof := map (fun vs => (P, vs)) co).
  set (Cnf := map (fun vs => (P, vs)) cn).
  assert (HXs : forall f, In f Xf -> In f s /\ fst f = P).
  { intros f Hf. apply in_pmap in Hf as [Ef Hf]. destruct f as [fr fv]. cbn [fst snd] in *. subst fr. split; [apply XinS, Hf | reflexivity]. }
  assert (HXc : forall f, In f s -> fst f = P -> crit (sa_sh a) (dels ++ adds) f = true -> In f Xf).
  { intros f Hf Ef C. apply in_pmap. split; [exact Ef | exact (Xc f Hf Ef C)]. }
  assert (ICo : forall f, In f Cof <-> fst f = P /\ (In f dels \/ In f Xf)).
  { intros [fr fv]. unfold Cof, Xf. rewrite !in_pmap. cbn [fst snd]. rewrite Ico, in_rel_args. split.
    - intros [Ef [H | H]]; subst fr; auto.
    - intros [Ef [H | [_ H]]]; subst fr; auto. }
  assert (ICn : forall f, In f Cnf <-> fst f = P /\ (In f adds \/ (In f Xf /\ ~ In f dels))).
  { intros [fr fv]. unfold Cnf, Xf. rewrite !in_pmap. cbn [fst snd]. rewrite Icn, Ixm, !in_rel_args. split.
    - intros [Ef [H | [H1 H2]]]; subst fr; [auto |]. split; [reflexivity |]. right. split; [auto |]. exact H2.
    - intros [Ef [H | [[_ H1] H2]]]; subst fr; [auto |]. split; [reflexivity |]. right. split; [exact H1 | exact H2]. }
  pose proof (prs_patch (sa_sh a) s s' adds dels Xf Cof Cnf Ss Ss' Ea Ed Hlf (pmap_nodup P co (proj2 Dco)) (pmap_nodup P cn (proj2 Dcn))
                HXs HXc ICo ICn) as [U [P1 P2]].
  pose proof (cnt_patch (sa_sh a) s s' adds dels Xf Cof Cnf Ss Ss' Ea Ed Hlf (pmap_nodup P co (proj2 Dco)) (pmap_nodup P cn (proj2 Dcn))
                HXs HXc ICo ICn) as Cp.
  assert (Ecnt : forall k, (Z.of_nat (cnt k (PR a s')) = Z.of_nat (cnt k (PR a s)) - Z.of_nat (cnt k Ldo) + Z.of_nat (cnt k Ldn))%Z /\
             smz (zv_of (sa_fk a)) k (PR a s') = (smz (zv_of (sa_fk a)) k (PR a s) - smz (zv_of (sa_fk a)) k Ldo + smz (zv_of (sa_fk a)) k Ldn)%Z).
  { intros k. destruct (Co (zv_of (sa_fk a)) k) as [C1 C2]. destruct (Cn (zv_of (sa_fk a)) k) as [C3 C4].
    destruct (Cp (zv_of (sa_fk a)) k) as [C5 C6]. unfold PR. rewrite C1, C2, C3, C4. split; [exact C5 | exact C6]. }
  assert (Gk' : forall Gn : (forall kv, In kv Ldn -> good_fk (sa_fk a) (snd kv)), gok a s').
  { intros Gn kv1 Hkv. unfold PR in Hkv. apply (Permutation_in _ P2), in_app_iff in Hkv as [Hkv | Hkv].
    - apply In', Gn in Hkv. exact Hkv.
    - apply (Gk kv1). unfold PR. apply (Permutation_in _ (Permutation_sym P1)), in_app_iff. right. exact Hkv. }
  (* the stores *)
  match type of E8 with geval ?G8 _ _ = _ =>
    assert (H6 : nth_error G8 (S (S (S (S (S (S b)))))) = Some (GL Pso)) by at_ LG 6;
    assert (H7 : nth_error G8 (S (S (S (S (S (S (S b))))))) = Some (GL Psn)) by at_ LG 7;
    assert (HS8 : nth_error G8 (ag_S ag) = Some (GA Sl)) by (apply nth_error_app_l, HS);
    assert (HH8 : nth_error G8 (ag_H ag) = Some (GA Hl)) by (apply nth_error_app_l, HH) end.
  destruct (match Pso, Psn with [], [] => true | _, _ => false end) eqn:Same.
  - (* nothing changed: the stores as they were *)
    destruct Pso as [|? ?]; [| cbn in Same; discriminate]. destruct Psn as [|? ?]; [| cbn in Same; discriminate].
    cbn [map all_some] in Ao, An. injection Ao as <-. injection An as <-.
    rewrite gv_matchl, gv_glob, H6, gv_matchl, gv_glob, H7, gv_glob, HS8 in E8. injection E8 as <-.
    match type of E9 with geval ?G9 _ _ = _ =>
      assert (H6' : nth_error G9 (S (S (S (S (S (S b)))))) = Some (GL [])) by at_ LG 6;
      assert (H7' : nth_error G9 (S (S (S (S (S (S (S b))))))) = Some (GL [])) by at_ LG 7;
      assert (HH9 : nth_error G9 (ag_H ag) = Some (GA Hl)) by (apply nth_error_app_l, HH) end.
    rewrite gv_matchl, gv_glob, H6', gv_matchl, gv_glob, H7', gv_glob, HH9 in E9. injection E9 as <-.
    assert (Esm : forall k, summ a s k = summ a s' k).
    { intros k. destruct (Ecnt k) as [C1 C2]. unfold summ.
      assert (E0c : cnt k [] = 0) by reflexivity. assert (E0s : smz (zv_of (sa_fk a)) k [] = 0%Z) by reflexivity.
      rewrite E0c in C1. rewrite E0s in C2. f_equal; lia. }
    assert (Gk2 : gok a s') by (apply Gk'; intros kv1 []).
    exists (GA Sl), (GA Hl). split; [rewrite <- !app_assoc; reflexivity |]. split; [reflexivity |]. split; [reflexivity |]. split; [reflexivity |].
    exists Sl, Hl. split; [reflexivity |]. split; [reflexivity |].
    split; [exact (srep_ext _ _ _ Sl Esm SR) |].
    split; [rewrite <- (hrows_same a s s' Hok Hsk Ss Ss' Gk Gk2 Esm); exact EH |].
    split; [exact RH | exact Gk2].
  - (* the stores rebuilt *)
    match type of E8 with geval ?G8 _ _ = _ =>
      assert (E8' : exists rho, geval G8 rho (XPrim PArr [XFoldR (XGlob (S (S (S (S (S (S (S b))))))))
                     (XFoldR (XGlob (S (S (S (S (S (S b))))))) (XPrim PToList [XGlob (ag_S ag)]) (supd (sa_nk a) (kts ++ [TInt; TInt]) (sa_fk a) (-1)))
                     (supd (sa_nk a) (kts ++ [TInt; TInt]) (sa_fk a) 1)]) = Some v8) end.
    { rewrite gv_matchl, gv_glob, H6, gv_matchl, gv_glob, H7 in E8.
      destruct Pso as [|g1 l1]; [destruct Psn as [|g2 l2]; [cbn in Same; discriminate |] |]; eexists; exact E8. }
    destruct E8' as [rho8 E8'].
    destruct (rb_ok _ rho8 (sa_nk a) _ (sa_fk a) _ _ _ Pso Psn Ldo Ldn Sl (summ a s) v8 H6 H7 HS8 SR Ao An E8') as [S2 [-> [SR2 Gn]]].
    assert (SR2' : srep (sa_nk a) (summ a s') S2) by (exact (srep_ext _ _ _ S2 (summ_fsh a (summ a s) Ldo Ldn s s' (fun _ => eq_refl) Ecnt) SR2)).
    assert (Gk2 : gok a s') by exact (Gk' Gn).
    match type of E9 with geval ?G9 _ _ = _ =>
      assert (H6' : nth_error G9 (S (S (S (S (S (S b)))))) = Some (GL Pso)) by at_ LG 6;
      assert (H7' : nth_error G9 (S (S (S (S (S (S (S b))))))) = Some (GL Psn)) by at_ LG 7;
      assert (HS9 : nth_error G9 (S (S (S (S (S (S (S (S b)))))))) = Some (GA S2)) by at_ LG 8;
      assert (E9' : exists rho, geval G9 rho (XPrim PArr [reenc hts (XPrim PToList [hbuild (sa_nk a) (sa_fk a) zrow (XPrim PToList [XGlob (S (S (S (S (S (S (S (S b))))))))])])]) = Some v9) end.
    { rewrite gv_matchl, gv_glob, H6', gv_matchl, gv_glob, H7' in E9.
      destruct Pso as [|g1 l1]; [destruct Psn as [|g2 l2]; [cbn in Same; discriminate |] |]; eexists; exact E9. }
    destruct E9' as [rho9 E9'].
    destruct (hb_ok a s' _ rho9 hts zrow _ S2 v9 Hok Hsk Ss' Gk2 Hz HS9 SR2' E9') as [Hl2 [-> EH2]].
    assert (RH2 : in_range (Z.of_nat (length Hl2)) = true).
    { refine (ev_len _ [] _ Hl2 v10 _ E10). at_ LG 9. }
    exists (GA S2), (GA Hl2). split; [rewrite <- !app_assoc; reflexivity |]. split; [reflexivity |]. split; [reflexivity |]. split; [reflexivity |].
    exists S2, Hl2. split; [reflexivity |]. split; [reflexivity |]. split; [exact SR2' |]. split; [exact EH2 |]. split; [exact RH2 | exact Gk2].
Qed.

