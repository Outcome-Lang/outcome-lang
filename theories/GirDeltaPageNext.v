(** * Kept ordered lists for pages: a kept list from its source's rows, and after a tick

    [smap] maps rows to their kept rows and sorts them ([smap_rows], and
    [smap_raw_rows] from a step's boxed delta); the kept rows determine
    their source rows ([kvals_inj], since the leaves cover every column);
    [knext_ok]: the kept list's next base and overlays stand for its
    source's rows in the next state. *)

From Stdlib Require Import ZArith String List Bool Lia Sorting.Sorted.
From OC Require Import Types Order Expr Rules Safety Plan Gir GirFacts GirGen GirProof GirCarried GirSkip GirDeltaSub GirDelta GirDeltaPage GirDeltaPageSem GirDeltaPageCode GirDeltaPageWin GirDeltaPageStrata.
Import ListNotations.

(** ** A row's kept row *)

Lemma leaf_ge_ok : forall G rho n l vs lf w, decs l = Some vs ->
  geval G (GT l :: rho) (leaf_ge n (XVar 0) lf) = Some w -> exists v, dec w = Some v /\ lval lf vs = Some v.
Proof.
  intros G rho n l vs lf w Hd H. destruct lf as [i|c i]; cbn [leaf_ge lval] in *.
  - rewrite geval_proj in H. cbn [geval nth_error] in H. destruct (Nat.eqb (length l) n); [| discriminate].
    rewrite (decs_nth l vs i w Hd H). destruct (nth_error vs i) as [v|] eqn:Ev.
    + exists v. auto.
    + exfalso. apply nth_error_None in Ev. apply nth_error_Some_length' in H. rewrite (decs_length _ _ Hd) in H. lia.
  - rewrite geval_prim, gevals2 in H. change (geval G (GT l :: rho) (XConst (GI c))) with (Some (GI c)) in H.
    destruct (geval G (GT l :: rho) (XProj n i (XVar 0))) as [g|] eqn:Eg; [| discriminate]. cbv beta iota in H.
    apply pbin_sub in H as [x [y [Ex [-> ->]]]]. injection Ex as <-.
    rewrite geval_proj in Eg. cbn [geval nth_error] in Eg. destruct (Nat.eqb (length l) n); [| discriminate].
    pose proof (decs_nth l vs i _ Hd Eg) as Dg. cbn in Dg. rewrite <- Dg. exists (VInt (c - y)). auto.
Qed.

Lemma fmap_ok : forall G rho n ls l vs w, decs l = Some vs -> geval G (GT l :: rho) (fmap n ls) = Some w ->
  exists gl ws, w = GT gl /\ decs gl = Some ws /\ kvals ls vs = Some ws.
Proof.
  intros G rho n ls l vs w Hd H. unfold fmap in H. rewrite geval_tup in H.
  destruct (gevals G (GT l :: rho) (map (leaf_ge n (XVar 0)) ls)) as [gl|] eqn:E; [| discriminate]. injection H as <-.
  exists gl. revert gl E. induction ls as [|lf ls IH]; intros gl E.
  - injection E as <-. exists []. auto.
  - rewrite map_cons, gevals_cons in E. destruct (geval G (GT l :: rho) (leaf_ge n (XVar 0) lf)) as [g|] eqn:Eg; [| discriminate].
    destruct (gevals G (GT l :: rho) (map (leaf_ge n (XVar 0)) ls)) as [gl'|] eqn:Er; [| discriminate]. injection E as <-.
    destruct (IH gl' eq_refl) as [ws [_ [Dr Kr]]]. destruct (leaf_ge_ok G rho n l vs lf g Hd Eg) as [v [Dv Lv]].
    exists (v :: ws). split; [reflexivity |]. split.
    + unfold decs in Dr |- *. cbn [map all_some]. rewrite Dv, Dr. reflexivity.
    + unfold kvals in Kr |- *. cbn [map all_some]. rewrite Lv, Kr. reflexivity.
Qed.

(** ** Injectivity: the leaves cover every column *)

Lemma covers_in : forall n ls i, covers n ls = true -> i < n -> exists lf, In lf ls /\ leaf_col lf = i.
Proof.
  intros n ls i H Hi. unfold covers in H. rewrite forallb_forall in H. specialize (H i ltac:(apply in_seq; lia)).
  apply existsb_exists in H as [lf [Hl E]]. apply PeanoNat.Nat.eqb_eq in E. eauto.
Qed.

Lemma kvals_nth : forall ls vs ws lf, kvals ls vs = Some ws -> In lf ls -> exists v, lval lf vs = Some v /\ In v ws.
Proof.
  induction ls as [|l ls IH]; intros vs ws lf H Hl; [destruct Hl |]. unfold kvals in H. cbn [map all_some] in H.
  destruct (lval l vs) as [v|] eqn:Ev; [| discriminate].
  destruct (all_some (map (fun l0 => lval l0 vs) ls)) as [ws'|] eqn:Er; [| discriminate]. injection H as <-.
  destruct Hl as [<- | Hl]; [exists v; split; [exact Ev | left; reflexivity] |].
  destruct (IH vs ws' lf Er Hl) as [v' [E1 E2]]. exists v'. split; [exact E1 | right; exact E2].
Qed.

(** Two rows with the same kept row: the same leaves at the same places. *)
Lemma kvals_same : forall ls vs vs' ws lf, kvals ls vs = Some ws -> kvals ls vs' = Some ws -> In lf ls ->
  lval lf vs = lval lf vs'.
Proof.
  induction ls as [|l ls IH]; intros vs vs' ws lf H H' Hl; [destruct Hl |]. unfold kvals in H, H'. cbn [map all_some] in H, H'.
  destruct (lval l vs) as [v|] eqn:Ev; [| discriminate]. destruct (lval l vs') as [v'|] eqn:Ev'; [| discriminate].
  destruct (all_some (map (fun l0 => lval l0 vs) ls)) as [w1|] eqn:E1; [| discriminate].
  destruct (all_some (map (fun l0 => lval l0 vs') ls)) as [w2|] eqn:E2; [| discriminate].
  injection H as <-. injection H' as E3 E4. subst v' w2.
  destruct Hl as [<- | Hl]; [rewrite Ev, Ev'; reflexivity | exact (IH vs vs' w1 lf E1 E2 Hl)].
Qed.

Lemma kvals_inj : forall n ls vs vs' ws, covers n ls = true -> length vs = n -> length vs' = n ->
  kvals ls vs = Some ws -> kvals ls vs' = Some ws -> vs = vs'.
Proof.
  intros n ls vs vs' ws Hc L L' H H'. apply nth_error_ext. intros i.
  destruct (Compare_dec.lt_dec i n) as [Hi | Hi];
    [| rewrite (proj2 (nth_error_None vs i)) by lia; rewrite (proj2 (nth_error_None vs' i)) by lia; reflexivity].
  destruct (covers_in n ls i Hc Hi) as [lf [Hl Ec]].
  pose proof (kvals_same ls vs vs' ws lf H H' Hl) as Es.
  destruct (kvals_nth ls vs ws lf H Hl) as [v [Ev _]].
  destruct lf as [j|c j]; cbn [leaf_col lval] in Ec, Es, Ev; subst j; [exact Es |].
  destruct (nth_error vs i) as [[| | t | | | | | |]|] eqn:E1; try discriminate.
  destruct (nth_error vs' i) as [[| | t' | | | | | |]|] eqn:E2; try discriminate.
  injection Es as Es. f_equal. f_equal. lia.
Qed.

(** ** Mapping a list *)

Lemma fold_cons : forall G rho body (P : gv -> gv -> Prop) L res,
  (forall x acc w, In x L -> geval G (x :: acc :: rho) body = Some w -> P x w) ->
  foldr_go G rho (XCons body (XVar 1)) (GL []) L = Some res ->
  exists W, res = GL W /\ (forall w, In w W -> exists x, In x L /\ P x w) /\ (forall x, In x L -> exists w, In w W /\ P x w).
Proof.
  intros G rho body P L. induction L as [|x L IH]; intros res HP H; cbn [foldr_go] in H.
  - injection H as <-. exists []. split; [reflexivity |]. split; [intros w [] | intros x []].
  - destruct (foldr_go G rho (XCons body (XVar 1)) (GL []) L) as [acc|] eqn:Ea; [| discriminate].
    destruct (IH acc (fun x0 a w H0 => HP x0 a w (or_intror H0)) eq_refl) as [W [-> [H1 H2]]].
    rewrite geval_cons in H. destruct (geval G (x :: GL W :: rho) body) as [w|] eqn:Ew; [| discriminate].
    change (geval G (x :: GL W :: rho) (XVar 1)) with (Some (GL W)) in H. injection H as <-.
    pose proof (HP x (GL W) w (or_introl eq_refl) Ew) as Pw.
    exists (w :: W). split; [reflexivity |]. split.
    + intros w' [<- | Hw]; [exists x; split; [left; reflexivity | exact Pw] |].
      destruct (H1 w' Hw) as [x' [Hx Px]]. exists x'. split; [right; exact Hx | exact Px].
    + intros x' [<- | Hx]; [exists w; split; [left; reflexivity | exact Pw] |].
      destruct (H2 x' Hx) as [w' [Hw Pw']]. exists w'. split; [right; exact Hw | exact Pw'].
Qed.

(** The kept rows of source rows (each with its arguments [src x]), sorted. *)
Lemma sort_kept : forall (L W : list gv) ls (src : gv -> list value -> Prop),
  (forall x vs vs', src x vs -> src x vs' -> vs = vs') ->
  (forall w, In w W -> exists x vs gl ws, In x L /\ src x vs /\ w = GT gl /\ decs gl = Some ws /\ kvals ls vs = Some ws) ->
  (forall x, In x L -> exists w vs gl ws, In w W /\ src x vs /\ w = GT gl /\ decs gl = Some ws /\ kvals ls vs = Some ws) ->
  exists wss, all_some (map row_args (sort_dedup row_cmp W)) = Some wss /\ StronglySorted rlt wss /\
    Forall good_row (sort_dedup row_cmp W) /\ StronglySorted nlt (sort_dedup row_cmp W) /\
    Forall (fun ws => length ws = length ls) wss /\
    (forall ws, In ws wss <-> exists x vs, In x L /\ src x vs /\ kvals ls vs = Some ws).
Proof.
  intros L W ls src Hf H1 H2.
  assert (GW : Forall good_row W).
  { apply Forall_forall. intros w Hw. destruct (H1 w Hw) as [x [vs [gl [ws [_ [_ [-> [D _]]]]]]]]. exists gl, ws. auto. }
  destruct (sort_rows_ok W GW) as [Ss Is].
  assert (GS : Forall good_row (sort_dedup row_cmp W)) by (apply Forall_forall; intros z Hz; apply Is in Hz; exact (forall_in _ _ _ GW Hz)).
  destruct (decoded_exists _ GS) as [wss Hw]. exists wss. split; [exact Hw |].
  split; [exact (rows_decoded_sorted _ _ Hw Ss) |]. split; [exact GS |]. split; [exact Ss |].
  split.
  - apply Forall_forall. intros ws Hws. apply (decoded_in _ wss ws Hw) in Hws as [g [Hg Rg]]. apply Is in Hg.
    destruct (H1 g Hg) as [x [vs [gl [ws' [_ [_ [-> [D K]]]]]]]]. cbn in Rg. rewrite D in Rg. injection Rg as <-.
    exact (kvals_length _ _ _ K).
  - intros ws. rewrite (decoded_in _ wss ws Hw). split.
    + intros [g [Hg Rg]]. apply Is in Hg. destruct (H1 g Hg) as [x [vs [gl [ws' [Hx [Sx [-> [D K]]]]]]]].
      cbn in Rg. rewrite D in Rg. injection Rg as <-. exists x, vs. auto.
    + intros [x [vs [Hx [Sx K]]]]. destruct (H2 x Hx) as [w [vs' [gl [ws' [Hw' [Sx' [-> [D K']]]]]]]].
      exists (GT gl). split; [apply Is; exact Hw' |]. cbn. rewrite D. f_equal.
      rewrite (Hf x vs' vs Sx' Sx) in K'. rewrite K in K'. injection K' as <-. reflexivity.
Qed.

(** The kept list of a kept rows' description. *)
Definition kset (ls : list leaf) (K : list gv) (vss : list (list value)) : Prop :=
  exists wss, all_some (map row_args K) = Some wss /\ StronglySorted rlt wss /\
    Forall good_row K /\ StronglySorted nlt K /\ Forall (fun ws => length ws = length ls) wss /\
    (forall ws, In ws wss <-> exists vs, In vs vss /\ kvals ls vs = Some ws).

Lemma kset_krep : forall ls K vss, kset ls K vss -> krep ls vss K.
Proof. intros ls K vss [wss [H1 [H2 [_ [_ [H3 H4]]]]]]. exists wss. auto. Qed.

(** [smap] of a table's rows. *)
Lemma smap_ok : forall G rho n ls kts e L vss w,
  geval G rho e = Some (GL L) -> all_some (map row_args L) = Some vss ->
  geval G rho (smap n ls kts e) = Some w -> exists K, w = GL K /\ kset ls K vss.
Proof.
  intros G rho n ls kts e L vss w He Hv H. unfold smap in H. rewrite geval_prim, gevals1, geval_foldr, He in H.
  change (geval G rho XNil) with (Some (GL [])) in H. cbv beta iota in H.
  destruct (foldr_go G rho (XCons (XLet (XVar 0) (fmap n ls)) (XVar 1)) (GL []) L) as [r|] eqn:Ef; [| discriminate].
  destruct (fold_cons G rho (XLet (XVar 0) (fmap n ls))
              (fun x w => exists vs gl ws, row_args x = Some vs /\ w = GT gl /\ decs gl = Some ws /\ kvals ls vs = Some ws)
              L r) as [W [-> [H1 H2]]]; [| exact Ef |].
  { intros x acc w0 Hx Hw. rewrite geval_let in Hw. change (geval G (x :: acc :: rho) (XVar 0)) with (Some x) in Hw.
    cbv beta iota in Hw.
    assert (Gx : good_row x) by exact (forall_in _ _ _ (good_rows _ _ Hv) Hx).
    destruct Gx as [l [vs [-> Dl]]]. destruct (fmap_ok G (GT l :: acc :: rho) n ls l vs w0 Dl Hw) as [gl [ws [-> [Dg K]]]].
    exists vs, gl, ws. auto. }
  cbn [prim_sem] in H. injection H as <-. exists (sort_dedup row_cmp W). split; [reflexivity |].
  destruct (sort_kept L W ls (fun x vs => row_args x = Some vs)) as [wss [A1 [A2 [A3 [A4 [A5 A6]]]]]].
  - intros x vs vs' E1 E2. rewrite E1 in E2. injection E2 as ->. reflexivity.
  - intros w Hw. destruct (H1 w Hw) as [x [Hx [vs [gl [ws [Rx [-> [Dg K]]]]]]]]. exists x, vs, gl, ws. auto.
  - intros x Hx. destruct (H2 x Hx) as [w [Hw [vs [gl [ws [Rx [-> [Dg K]]]]]]]]. exists (GT gl), vs, gl, ws. auto.
  - exists wss. split; [exact A1 |]. split; [exact A2 |]. split; [exact A3 |]. split; [exact A4 |]. split; [exact A5 |].
    intros ws. rewrite A6. split.
    + intros [x [vs [Hx [Rx K]]]]. exists vs. split; [| exact K]. apply (decoded_in _ vss vs Hv). eauto.
    + intros [vs [Hvs K]]. apply (decoded_in _ vss vs Hv) in Hvs as [x [Hx Rx]]. eauto.
Qed.

(** [smap_raw] of a step's boxed rows. *)
Lemma smap_raw_ok : forall G rho n ls ts kts e vss w,
  geval G rho e = Some (raw_rows vss) ->
  geval G rho (smap_raw n ls ts kts e) = Some w -> exists K, w = GL K /\ kset ls K vss.
Proof.
  intros G rho n ls ts kts e vss w He H. unfold smap_raw in H. rewrite geval_prim, gevals1, geval_foldr, He in H.
  change (geval G rho XNil) with (Some (GL [])) in H. unfold raw_rows in H. cbv beta iota in H.
  set (L := map (fun vs => GL (map GRaw vs)) vss) in *.
  destruct (foldr_go G rho (XCons (XLet (XPrim (PRowEnc ts) [XVar 0]) (fmap n ls)) (XVar 1)) (GL []) L) as [r|] eqn:Ef; [| discriminate].
  set (src := fun (x : gv) (vs : list value) => x = GL (map GRaw vs) /\ In vs vss).
  destruct (fold_cons G rho (XLet (XPrim (PRowEnc ts) [XVar 0]) (fmap n ls))
              (fun x w0 => exists vs gl ws, src x vs /\ w0 = GT gl /\ decs gl = Some ws /\ kvals ls vs = Some ws)
              L r) as [W [-> [H1 H2]]]; [| exact Ef |].
  { intros x acc w0 Hx Hw. unfold L in Hx. apply in_map_iff in Hx as [vs [<- Hvs]].
    rewrite geval_let, geval_prim, gevals1 in Hw. change (geval G (GL (map GRaw vs) :: acc :: rho) (XVar 0)) with (Some (GL (map GRaw vs))) in Hw.
    cbv beta iota in Hw. cbn [prim_sem] in Hw. rewrite raws_map in Hw.
    destruct (row_enc ts vs) as [gs|] eqn:Er; [| discriminate]. cbv beta iota in Hw.
    destruct (fmap_ok G _ n ls gs vs w0 (row_enc_decs ts vs gs Er) Hw) as [gl [ws [-> [Dg K]]]].
    exists vs, gl, ws. split; [split; [reflexivity | exact Hvs] |]. auto. }
  cbn [prim_sem] in H. injection H as <-. exists (sort_dedup row_cmp W). split; [reflexivity |].
  destruct (sort_kept L W ls src) as [wss [A1 [A2 [A3 [A4 [A5 A6]]]]]].
  - intros x vs vs' [E1 _] [E2 _]. rewrite E1 in E2. injection E2 as E2. clear -E2. revert vs' E2. induction vs as [|a vs IH]; intros [|b vs'] E; try discriminate; [reflexivity |]. injection E as -> E. f_equal. exact (IH _ E).
  - intros w0 Hw. destruct (H1 w0 Hw) as [x [Hx [vs [gl [ws [Sx [-> [Dg K]]]]]]]]. exists x, vs, gl, ws. auto.
  - intros x Hx. destruct (H2 x Hx) as [w0 [Hw [vs [gl [ws [Sx [-> [Dg K]]]]]]]]. exists (GT gl), vs, gl, ws. auto.
  - exists wss. split; [exact A1 |]. split; [exact A2 |]. split; [exact A3 |]. split; [exact A4 |]. split; [exact A5 |].
    intros ws. rewrite A6. split.
    + intros [x [vs [_ [[_ Hvs] K]]]]. exists vs. auto.
    + intros [vs [Hvs K]]. exists (GL (map GRaw vs)), vs. split; [unfold L; apply in_map_iff; exists vs; auto |].
      split; [split; [reflexivity | exact Hvs] | exact K].
Qed.

(** ** The kept list after a tick *)

(** A row of a kept list, and the row of a source row. *)
Lemma krep_row : forall ls vss K x, krep ls vss K -> In x K -> exists ws vs, row_args x = Some ws /\ In vs vss /\ kvals ls vs = Some ws.
Proof.
  intros ls vss K x [wss [Hw [_ [_ Iw]]]] Hx. destruct (In_nth_error K x Hx) as [k Hk].
  destruct (all_some_nth_error row_args K wss k x Hw Hk) as [ws [Rx Hws]]. apply nth_error_In in Hws as Iws.
  apply Iw in Iws as [vs [Hvs K']]. exists ws, vs. auto.
Qed.

Lemma krep_has : forall ls vss K vs ws, krep ls vss K -> In vs vss -> kvals ls vs = Some ws ->
  exists x, In x K /\ row_args x = Some ws.
Proof.
  intros ls vss K vs ws [wss [Hw [_ [_ Iw]]]] Hvs Hk. apply (decoded_in K wss ws Hw). apply Iw. eauto.
Qed.

(** Any pair of expressions producing the exact sorted additions and
    removals can use the same GIR update, including its compaction branch. *)
Lemma ordered_patch_ok : forall G ts kb kp km added removed KB KP KM KA KR ol G',
  nth_error G kb = Some (GA KB) -> nth_error G kp = Some (GA KP) -> nth_error G km = Some (GA KM) ->
  oinv KB KP KM ->
  geval G [] added = Some (GL KA) -> geval (G ++ [GL KA]) [] removed = Some (GL KR) ->
  Forall good_row KA -> StronglySorted nlt KA -> Forall good_row KR -> StronglySorted nlt KR ->
  Forall good_row ol -> StronglySorted nlt ol ->
  (forall x, In x KA <-> In x ol /\ ~ In x (oview KB KP KM)) ->
  (forall x, In x KR <-> In x (oview KB KP KM) /\ ~ In x ol) ->
  run_defs G (ordered_patch ts kb kp km (length G) added removed) = Some G' ->
  exists B P M, nth_error G' (length G + 7) = Some (GA B) /\ nth_error G' (length G + 8) = Some (GA P) /\
    nth_error G' (length G + 9) = Some (GA M) /\ oinv B P M /\ oview B P M = ol.
Proof.
  intros G ts kb kp km added removed KB KP KM KA KR ol G' HB HP HM Hinv EA ER GAk SAk GRk SRk GOl SOl CA CR Hu.
  pose proof Hinv as [GoB [GP [GM [SB [SP [SM [MB [PB _]]]]]]]].
  assert (QL : forall l k, nth_error (G ++ l) (length G + k) = nth_error l k) by (intros; apply nth_len).
  assert (QL0 : forall l, nth_error (G ++ l) (length G) = nth_error l 0) by (intros l; rewrite <- (QL l 0); f_equal; lia).
  assert (Q : forall l x v, nth_error G x = Some v -> nth_error (G ++ l) x = Some v) by (intros l x v Hx; apply nth_error_app_l, Hx).
  unfold ordered_patch in Hu. cbv zeta in Hu.
  step_def Hu v0 E0. step_def Hu v1 E1. rewrite <- !app_assoc in Hu. cbn [app] in Hu.
  step_def Hu v2 E2. rewrite <- !app_assoc in Hu. cbn [app] in Hu.
  step_def Hu v3 E3. rewrite <- !app_assoc in Hu. cbn [app] in Hu.
  step_def Hu v4 E4. rewrite <- !app_assoc in Hu. cbn [app] in Hu.
  step_def Hu v5 E5. rewrite <- !app_assoc in Hu. cbn [app] in Hu.
  step_def Hu v6 E6. rewrite <- !app_assoc in Hu. cbn [app] in Hu.
  step_def Hu v7 E7. rewrite <- !app_assoc in Hu. cbn [app] in Hu.
  step_def Hu v8 E8. rewrite <- !app_assoc in Hu. cbn [app] in Hu.
  step_def Hu v9 E9. rewrite <- !app_assoc in Hu. cbn [app] in Hu.
  step_def Hu v10 E10. rewrite <- !app_assoc in Hu. cbn [app run_defs] in Hu. injection Hu as <-.
  assert (v0 = GL KA) by congruence. subst v0.
  assert (v1 = GL KR) by congruence. subst v1. clear EA ER.
  (* the next overlays as lists *)
  set (lPl := gmerge row_cmp (gminus row_cmp KP KR) (gminus row_cmp KA KM)) in *.
  set (lMl := gminus row_cmp (gmerge row_cmp KM (gminus row_cmp KR KP)) KA) in *.
  assert (Ev2 : v2 = GL lPl).
  { destruct (merge_gl _ _ _ _ _ _ E2) as [x1 [x2 [F1 [F2 ->]]]].
    destruct (minus_gl _ _ _ _ _ _ F1) as [y1 [y2 [K1 [K2 Ey]]]]. injection Ey as ->.
    destruct (minus_gl _ _ _ _ _ _ F2) as [z1 [z2 [J1 [J2 Ez]]]]. injection Ez as ->.
    rewrite (tolist_ga _ _ _ KP (Q _ _ _ HP)) in K1. injection K1 as <-.
    cbn [geval] in K2. rewrite QL in K2. injection K2 as <-.
    cbn [geval] in J1. rewrite QL0 in J1. injection J1 as <-.
    rewrite (tolist_ga _ _ _ KM (Q _ _ _ HM)) in J2. injection J2 as <-. reflexivity. }
  subst v2.
  assert (Ev3 : v3 = GL lMl).
  { destruct (minus_gl _ _ _ _ _ _ E3) as [x1 [x2 [F1 [F2 ->]]]].
    destruct (merge_gl _ _ _ _ _ _ F1) as [y1 [y2 [K1 [K2 Ey]]]]. injection Ey as ->.
    destruct (minus_gl _ _ _ _ _ _ K2) as [z1 [z2 [J1 [J2 Ez]]]]. injection Ez as ->.
    rewrite (tolist_ga _ _ _ KM (Q _ _ _ HM)) in K1. injection K1 as <-.
    cbn [geval] in J1. rewrite QL in J1. injection J1 as <-.
    rewrite (tolist_ga _ _ _ KP (Q _ _ _ HP)) in J2. injection J2 as <-.
    cbn [geval] in F2. rewrite QL0 in F2. injection F2 as <-. reflexivity. }
  subst v3.
  assert (Arr : forall l k x rho, nth_error l k = Some (GL x) -> geval (G ++ l) rho (XPrim PArr [XGlob (length G + k)]) = Some (GA x)).
  { intros l k x rho Hx. rewrite geval_prim. cbn [gevals geval]. rewrite QL, Hx. reflexivity. }
  assert (Ev4 : v4 = GA lPl).
  { assert (NR : nth_error (G ++ [GL KA; GL KR; GL lPl; GL lMl]) (length G + 1) = Some (GL KR)) by (rewrite QL; reflexivity).
    assert (NA : nth_error (G ++ [GL KA; GL KR; GL lPl; GL lMl]) (length G) = Some (GL KA)) by (rewrite QL0; reflexivity).
    destruct (matchl_glob _ _ _ _ _ _ _ NR E4) as [[ER E'] | [h0 [t0 [_ E']]]].
    - destruct (matchl_glob _ _ _ _ _ _ _ NA E') as [[EA0 E''] | [h1 [t1 [_ E'']]]].
      + cbn [geval] in E''. rewrite (Q _ _ _ HP) in E''. injection E'' as <-. unfold lPl. rewrite ER, EA0, gminus_nil_r.
        cbn [gminus]. rewrite gmerge_nil_r. reflexivity.
      + rewrite (Arr [GL KA; GL KR; GL lPl; GL lMl] 2 lPl _ eq_refl) in E''. injection E'' as <-. reflexivity.
    - rewrite (Arr [GL KA; GL KR; GL lPl; GL lMl] 2 lPl _ eq_refl) in E'. injection E' as <-. reflexivity. }
  subst v4.
  assert (Ev5 : v5 = GA lMl).
  { assert (NR : nth_error (G ++ [GL KA; GL KR; GL lPl; GL lMl; GA lPl]) (length G + 1) = Some (GL KR)) by (rewrite QL; reflexivity).
    assert (NA : nth_error (G ++ [GL KA; GL KR; GL lPl; GL lMl; GA lPl]) (length G) = Some (GL KA)) by (rewrite QL0; reflexivity).
    destruct (matchl_glob _ _ _ _ _ _ _ NR E5) as [[ER E'] | [h0 [t0 [_ E']]]].
    - destruct (matchl_glob _ _ _ _ _ _ _ NA E') as [[EA0 E''] | [h1 [t1 [_ E'']]]].
      + cbn [geval] in E''. rewrite (Q _ _ _ HM) in E''. injection E'' as <-. unfold lMl. rewrite ER, EA0.
        cbn [gminus]. rewrite gmerge_nil_r, gminus_nil_r. reflexivity.
      + rewrite (Arr [GL KA; GL KR; GL lPl; GL lMl; GA lPl] 3 lMl _ eq_refl) in E''. injection E'' as <-. reflexivity.
    - rewrite (Arr [GL KA; GL KR; GL lPl; GL lMl; GA lPl] 3 lMl _ eq_refl) in E'. injection E' as <-. reflexivity. }
  subst v5.
  destruct (compact_gb _ _ _ _ _ _ E6) as [bb ->].
  destruct (ovl_update KB KP KM KR KA ol GoB GP GM SB SP SM MB PB GRk GAk GOl SRk SAk SOl CA CR)
    as [GPl [GMl [SPl [SMl [MBl [PBl Eov]]]]]].
  fold lPl lMl in GPl, GMl, SPl, SMl, MBl, PBl, Eov.
  (* the next base and overlays *)
  assert (Gg : forall G0 rho k, geval G0 rho (XGlob k) = nth_error G0 k) by reflexivity.
  rewrite geval_if, Gg, QL in E7, E8, E9. cbn [nth_error] in E7, E8, E9.
  assert (Rng : forall a b, nth_error (G ++ [GL KA; GL KR; GL lPl; GL lMl; GA lPl; GA lMl; GB bb; v7; v8; v9]) (length G + 7) = Some (GA a) ->
                  nth_error (G ++ [GL KA; GL KR; GL lPl; GL lMl; GA lPl; GA lMl; GB bb; v7; v8; v9]) (length G + 8) = Some (GA b) ->
                  in_range (Z.of_nat (length a + length b)) = true).
  { intros a b Ha' Hb'. rewrite geval_prim, gevals2 in E10.
    destruct (geval _ [] (XPrim PLen [XGlob (length G + 7)])) as [la|] eqn:Ela; [| discriminate].
    destruct (geval _ [] (XPrim PLen [XGlob (length G + 8)])) as [lb|] eqn:Elb; [| discriminate]. cbv beta iota in E10.
    destruct (geval_len _ _ _ a _ Ha' Ela) as [-> _]. destruct (geval_len _ _ _ b _ Hb' Elb) as [-> _].
    cbn [prim_sem dec eval_binop enc] in E10. rewrite Nat2Z.inj_add.
    destruct (in_range (Z.of_nat (length a) + Z.of_nat (length b))); [reflexivity | discriminate]. }
  destruct bb; cbv beta iota in E7, E8, E9.
  - (* compacted: the base is the table *)
    rewrite geval_prim, gevals1 in E7.
    match type of E7 with context [geval ?G0 [] (XPrim (PMergeRows ?t) ?a)] => destruct (geval G0 [] (XPrim (PMergeRows t) a)) as [vm|] eqn:Em end;
      [| discriminate]. cbn [prim_sem] in E7. destruct vm as [| | | | | | | lm | | |]; try discriminate. injection E7 as <-.
    destruct (merge_gl _ _ _ _ _ _ Em) as [x1 [x2 [F1 [F2 Ex]]]]. injection Ex as ->.
    destruct (minus_gl _ _ _ _ _ _ F1) as [y1 [y2 [K1 [K2 Ey]]]]. injection Ey as ->.
    rewrite (tolist_ga _ _ _ KB (Q _ _ _ HB)) in K1. injection K1 as <-.
    rewrite Gg, QL in K2. injection K2 as <-. rewrite Gg, QL in F2. injection F2 as <-.
    injection E8 as <-. injection E9 as <-.
    exists (gmerge row_cmp (gminus row_cmp KB lMl) lPl), [], []. split; [rewrite QL; reflexivity |].
    split; [rewrite QL; reflexivity |]. split; [rewrite QL; reflexivity |].
    fold (oview KB lPl lMl). rewrite Eov.
    pose proof (Rng ol [] ltac:(rewrite QL; cbn; fold (oview KB lPl lMl); rewrite Eov; reflexivity) ltac:(rewrite QL; reflexivity)) as R1.
    split.
    + split; [exact GOl |]. split; [constructor |]. split; [constructor |]. split; [exact SOl |].
      split; [constructor |]. split; [constructor |]. split; [intros x [] |]. split; [intros x [] |]. exact R1.
    + apply oview_nil.
  - (* the base as it is, the overlays updated *)
    rewrite Gg, (Q _ _ _ HB) in E7. injection E7 as <-. rewrite Gg, QL in E8, E9. cbn [nth_error] in E8, E9.
    injection E8 as <-. injection E9 as <-.
    exists KB, lPl, lMl. split; [rewrite QL; reflexivity |]. split; [rewrite QL; reflexivity |]. split; [rewrite QL; reflexivity |].
    split; [| exact Eov].
    pose proof (Rng KB lPl ltac:(rewrite QL; reflexivity) ltac:(rewrite QL; reflexivity)) as R1.
    split; [exact GoB |]. split; [exact GPl |]. split; [exact GMl |]. split; [exact SB |]. split; [exact SPl |].
    split; [exact SMl |]. split; [exact MBl |]. split; [exact PBl | exact R1].
Qed.

Lemma knext_ok : forall G ps kb kp km ga gl KB KP KM vss vss' va vd G',
  nth_error G kb = Some (GA KB) -> nth_error G kp = Some (GA KP) -> nth_error G km = Some (GA KM) ->
  oinv KB KP KM -> krep (ps_lv ps) vss (oview KB KP KM) ->
  nth_error G ga = Some (raw_rows va) -> nth_error G gl = Some (raw_rows vd) ->
  (forall vs, In vs va <-> In vs vss' /\ ~ In vs vss) -> (forall vs, In vs vd <-> In vs vss /\ ~ In vs vss') ->
  covers (ps_ns ps) (ps_lv ps) = true ->
  Forall (fun vs => length vs = ps_ns ps) vss -> Forall (fun vs => length vs = ps_ns ps) vss' ->
  run_defs G (knext ps kb kp km ga gl (length G)) = Some G' ->
  exists KB' KP' KM', nth_error G' (length G + 7) = Some (GA KB') /\ nth_error G' (length G + 8) = Some (GA KP') /\
    nth_error G' (length G + 9) = Some (GA KM') /\ oinv KB' KP' KM' /\ krep (ps_lv ps) vss' (oview KB' KP' KM').
Proof.
  intros G ps kb kp km ga gl KB KP KM vss vss' va vd G' HB HP HM Hinv Hk Ha Hd Ia Id Hc Lv Lv' Hu.
  pose proof Hinv as [GoB [GP [GM [SB [SP [SM [MB [PB _]]]]]]]].
  destruct (oview_good KB KP KM Hinv) as [GF SF].
  set (F := oview KB KP KM) in *. set (ls := ps_lv ps) in *.
  assert (Q : forall l x v, nth_error G x = Some v -> nth_error (G ++ l) x = Some v) by (intros l x v Hx; apply nth_error_app_l, Hx).
  pose proof Hu as Run. unfold knext, ordered_next, ordered_patch in Hu. cbv zeta in Hu.
  step_def Hu v0 E0. step_def Hu v1 E1. clear Hu.
  pose proof E0 as EA. pose proof E1 as ER.
  (* the gained and lost rows, kept *)
  destruct (smap_raw_ok _ [] _ _ _ _ (XGlob ga) va v0 ltac:(cbn; exact Ha) E0) as [KA [-> SA]].
  destruct (smap_raw_ok _ [] _ _ _ _ (XGlob gl) vd v1 ltac:(cbn; apply Q; exact Hd) E1) as [KR [-> SR]].
  pose proof SA as [wsA [HwA [SwA [GAk [SAk [LA IA]]]]]]. pose proof SR as [wsR [HwR [SwR [GRk [SRk [LR IR]]]]]].
  (* the membership facts the overlay update needs *)
  set (ol := gmerge row_cmp (gminus row_cmp F KR) KA).
  destruct Hk as [wss [Hwss [Swss [Lwss Iwss]]]].
  assert (InF : forall x ws, row_args x = Some ws -> (In x F <-> exists vs, In vs vss /\ kvals ls vs = Some ws)).
  { intros x ws Rx. rewrite <- (row_in_decoded F wss x ws Hwss Rx). apply Iwss. }
  assert (InA : forall x ws, row_args x = Some ws -> (In x KA <-> exists vs, In vs va /\ kvals ls vs = Some ws)).
  { intros x ws Rx. rewrite <- (row_in_decoded KA wsA x ws HwA Rx). apply IA. }
  assert (InR : forall x ws, row_args x = Some ws -> (In x KR <-> exists vs, In vs vd /\ kvals ls vs = Some ws)).
  { intros x ws Rx. rewrite <- (row_in_decoded KR wsR x ws HwR Rx). apply IR. }
  assert (Len : forall vs, In vs vss \/ In vs vss' -> length vs = ps_ns ps).
  { intros vs [H | H]; [exact (forall_in _ _ _ Lv H) | exact (forall_in _ _ _ Lv' H)]. }
  assert (Inj : forall vs vs' ws, (In vs vss \/ In vs vss') -> (In vs' vss \/ In vs' vss') ->
             kvals ls vs = Some ws -> kvals ls vs' = Some ws -> vs = vs').
  { intros vs vs' ws H1 H2 K1 K2. exact (kvals_inj (ps_ns ps) ls vs vs' ws Hc (Len vs H1) (Len vs' H2) K1 K2). }
  assert (Gx : forall x, In x F \/ In x KA \/ In x KR -> exists ws, row_args x = Some ws).
  { intros x [H | [H | H]]; [destruct (decoded_exists F GF) as [? Hd']; destruct (all_some_in row_args F _ x Hd' H) as [ws [Rw _]]
                            | destruct (all_some_in row_args KA _ x HwA H) as [ws [Rw _]]
                            | destruct (all_some_in row_args KR _ x HwR H) as [ws [Rw _]]]; eauto. }
  assert (GOl : Forall good_row ol) by (apply good_merge; [apply minus_good, GF | exact GAk]).
  assert (SOl : StronglySorted nlt ol) by (apply sorted_merge; [apply minus_good, GF | exact GAk | apply sorted_minus, SF | exact SAk]).
  assert (IOl : forall x, In x ol <-> (In x F /\ ~ In x KR) \/ In x KA).
  { intros x. unfold ol. rewrite (in_merge _ _ x (minus_good F KR GF) GAk), (in_minus F KR x GF GRk SF SRk). reflexivity. }
  assert (CA : forall x, In x KA <-> In x ol /\ ~ In x F).
  { intros x. split.
    - intros Hx. split; [apply IOl; right; exact Hx |]. intros Hf.
      destruct (Gx x (or_intror (or_introl Hx))) as [ws Rw].
      destruct (proj1 (InA x ws Rw) Hx) as [vs [Hvs K1]]. destruct (proj1 (InF x ws Rw) Hf) as [vs' [Hvs' K2]].
      apply Ia in Hvs as [Hv1 Hv2]. pose proof (Inj vs vs' ws (or_intror Hv1) (or_introl Hvs') K1 K2) as ->. exact (Hv2 Hvs').
    - intros [Ho Hf]. apply IOl in Ho as [[Hf' _] | Ha']; [contradiction | exact Ha']. }
  assert (CR : forall x, In x KR <-> In x F /\ ~ In x ol).
  { intros x. split.
    - intros Hx. destruct (Gx x (or_intror (or_intror Hx))) as [ws Rw].
      destruct (proj1 (InR x ws Rw) Hx) as [vs [Hvs K1]]. pose proof Hvs as Hvs0. apply Id in Hvs as [Hv1 Hv2].
      assert (Hf : In x F) by (apply (InF x ws Rw); eauto).
      split; [exact Hf |]. intros Ho. apply IOl in Ho as [[_ Hn] | Ha']; [exact (Hn Hx) |].
      destruct (proj1 (InA x ws Rw) Ha') as [vs' [Hvs' K2]]. apply Ia in Hvs' as [Hv3 Hv4].
      pose proof (Inj vs vs' ws (or_introl Hv1) (or_intror Hv3) K1 K2) as ->. exact (Hv4 Hv1).
    - intros [Hf Hn]. destruct (in_good_dec KR x GRk (forall_in _ _ _ GF Hf)) as [Hr | Hr]; [exact Hr |].
      exfalso. apply Hn. apply IOl. left. auto. }
  (* the kept rows of the next state *)
  assert (Kol : krep ls vss' ol).
  { destruct (decoded_exists ol GOl) as [wso Hwso]. exists wso. split; [exact Hwso |].
    split; [exact (rows_decoded_sorted ol wso Hwso SOl) |].
    split.
    - apply Forall_forall. intros ws Hws. apply (decoded_in ol wso ws Hwso) in Hws as [x [Hx Rx]]. apply IOl in Hx as [[Hx _] | Hx].
      + apply (row_in_decoded F wss x ws Hwss Rx) in Hx. exact (forall_in _ _ _ Lwss Hx).
      + apply (row_in_decoded KA wsA x ws HwA Rx) in Hx. exact (forall_in _ _ _ LA Hx).
    - intros ws. rewrite (decoded_in ol wso ws Hwso). split.
      + intros [x [Hx Rx]]. apply IOl in Hx as [[Hf Hn] | Ha'].
        * destruct (proj1 (InF x ws Rx) Hf) as [vs [Hvs K1]]. exists vs. split; [| exact K1].
          destruct (in_dec (list_eq_dec value_eq_dec) vs vss') as [Hi | Hi]; [exact Hi |].
          exfalso. apply Hn. apply (InR x ws Rx). exists vs. split; [apply Id; auto | exact K1].
        * destruct (proj1 (InA x ws Rx) Ha') as [vs [Hvs K1]]. exists vs. split; [apply Ia in Hvs as [H1 _]; exact H1 | exact K1].
      + intros [vs [Hvs K1]].
        destruct (in_dec (list_eq_dec value_eq_dec) vs vss) as [Hi | Hi].
        * destruct (krep_has ls vss F vs ws (ex_intro _ wss (conj Hwss (conj Swss (conj Lwss Iwss)))) Hi K1) as [x [Hx Rx]].
          exists x. split; [| exact Rx]. apply IOl. left. split; [exact Hx |]. intros Hr.
          destruct (proj1 (InR x ws Rx) Hr) as [vs' [Hvs' K2]]. apply Id in Hvs' as [H1 H2].
          pose proof (Inj vs vs' ws (or_introl Hi) (or_introl H1) K1 K2) as ->. exact (H2 Hvs).
        * assert (Hva : In vs va) by (apply Ia; auto).
          destruct (proj1 (decoded_in KA wsA ws HwA) (proj2 (IA ws) (ex_intro _ vs (conj Hva K1)))) as [x [Hx Rx]].
          exists x. split; [apply IOl; right; exact Hx | exact Rx]. }
  destruct (ordered_patch_ok G (ps_kts ps) kb kp km _ _ KB KP KM KA KR ol G'
              HB HP HM Hinv EA ER GAk SAk GRk SRk GOl SOl CA CR Run)
    as [B [P [M [Hb [Hp [Hm [Inv View]]]]]]].
  exists B, P, M. split; [exact Hb |]. split; [exact Hp |]. split; [exact Hm |]. split; [exact Inv |]. rewrite View. exact Kol.
Qed.
