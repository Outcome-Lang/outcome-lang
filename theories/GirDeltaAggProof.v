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
