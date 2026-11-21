(** * Aggregate stores for gend: [genda]'s code refines [tick]

    [sgen_ok]: one aggregate's suffix takes stores that stand for the
    state to stores that stand for the next state ([sinv]), given the
    state's tables at the tick's start and end and its delta.
    [lgen_ok]: the load builds them. [genda_tick_spec],
    [genda_load_spec]: the whole code, with [crepa] what its carried tables
    stand for. *)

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
Lemma reenc_val : forall G rho ts l rows res, (forall rho', geval G rho' l = Some (GL rows)) ->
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

Lemma is_enc_spec : forall q d, is_enc q d = true -> exists ts, d = XPrim PArr [enc_rows q ts].
Proof.
  intros q d H. unfold is_enc in H.
  repeat match type of H with context [match ?x with _ => _ end] => destruct x; try discriminate end.
  apply PeanoNat.Nat.eqb_eq in H. subst. eexists. reflexivity.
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
