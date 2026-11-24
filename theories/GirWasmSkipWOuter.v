(** * The definitions' run, one definition at a time (#257, H2)

    For the step's definitions, run from [s0] to [sd]: each definition's
    own run, with what it starts from and what it leaves in the final
    state ([dev], [dev_exists], [dev_final]); a birth during one of them
    gives the footprint against the born rows at the end ([dev_birth]),
    and a footprint at the start lasts to the end ([defs_fpreR_after]). *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Order Expr Plan Gir GirProof GirGen GirSkip GirSkipW
  WasmSub GirWasm GirWasmProof GirWasmFrag GirWasmMem GirWasmSim GirWasmSimAll GirWasmCons GirWasmFoot GirWasmWrites
  WasmPrims WasmBridge WasmRows WasmMerge WasmMergeV WasmSortCall WasmRowOrigin WasmOrigin WasmRowFoot WasmArrList
  WasmPrimToList WasmPrimNil WasmPrimMergeL WasmPrimMergeLL WasmPrimSortL WasmPrimArrPtr WasmRowsList
  GirWasmCarried GirWasmCarriedStateOrigin GirWasmCarriedStateAlloc GirWasmPrimAll
  WasmLib WasmLibStFoot GirWasmFootSim GirWasmRFoot GirWasmRFootSim GirWasmRFootAll GirWasmRFootCons
  GirWasmRLibFoot GirWasmSkipWProv GirWasmBirth GirWasmCarriedStateShape GirWasmCarriedLoadX WasmLibStRAll GirWasmDefinitionTrace GirWasmBorn GirWasmCarriedLoadClose
  GirWasmPipe GirWasmPipeT GirWasmPipeV GirWasmCarriedSuffixTab GirWasmCarriedLoadObl GirWasmSkipWTables
  GirWasmTickOut GirWasmCarriedLoad.
Import GirWasm GirWasmProof.
Import ListNotations.
Local Open Scope N_scope.
Set Default Timeout 60.

Lemma cdefs_len : forall L db ds Gs c Gs' code c', cdefs L db Gs ds c = Some (Gs', code, c') ->
  List.length Gs' = (List.length Gs + List.length ds)%nat.
Proof.
  intros L db ds. induction ds as [|d ds IH]; intros Gs c Gs' code c' H.
  - cbn [cdefs] in H. injection H as <- <- <-. cbn. lia.
  - cbn [cdefs] in H. destruct (cexp L db Gs [] d c) as [[[t cd] c1]|]; [| discriminate].
    destruct (fresh t c1) as [k c2].
    destruct (cdefs L db (Gs ++ [(t, k)]) ds c2) as [[[G2 codes] c3]|] eqn:E2; [| discriminate].
    injection H as <- <- <-. rewrite (IH _ _ _ _ _ E2), length_app. cbn. lia.
Qed.

Lemma frame_trans : forall n n' l1 l2 l3, (n <= n')%nat -> frame n l1 l2 -> frame n' l2 l3 -> frame n l1 l3.
Proof. intros n n' l1 l2 l3 L F1 F2 i Hi. rewrite F2 by lia. apply F1. lia. Qed.


(** [glets_birth] with the body's run and where the definition's words are then. *)
Theorem glets_split : forall L, lib_ok alloc L -> lib_okR alloc L ->
  forall ds1 d ds2 body db Gs c t code c' M F cE G s hp sf ws,
  forallb okA (ds1 ++ d :: ds2) = true -> okA body = true ->
  cexp L db Gs [] (glets (ds1 ++ d :: ds2) body) c = Some (t, code, c') -> ext c' cE ->
  minv L db M cE Gs [] G [] (length (c_locals c)) hp s ->
  seq (step M (exec F M)) code s [] = ONormal sf (rev ws) ->
  exists Gs1 code1 c1 G1 s1 h1 td cd c2 s2 h2 wsd vd Gs' c1' cb G' sb hb,
    cdefs L db Gs ds1 c = Some (Gs1, code1, c1) /\
    run_defs G ds1 = Some G1 /\
    minv L db M cE Gs1 [] G1 [] (length (c_locals c1)) h1 s1 /\
    grown (length (c_locals c)) hp s h1 s1 /\
    cexp L db Gs1 [] d c1 = Some (td, cd, c2) /\ ext c2 cE /\
    seq (step M (exec F M)) cd s1 [] = ONormal s2 (rev wsd) /\
    grown (length (c_locals c1)) h1 s1 h2 s2 /\
    geval G1 [] d = Some vd /\ rflat (mem_bytes (s_mem s2)) h2 td wsd vd /\
    cexp L db Gs' [] body c1' = Some (t, cb, c') /\
    seq (step M (exec F M)) cb sb [] = ONormal sf (rev ws) /\
    run_defs G (ds1 ++ d :: ds2) = Some G' /\
    minv L db M cE Gs' [] G' [] (length (c_locals c1')) hb sb /\
    grown (length (c_locals c)) hp s hb sb /\
    List.length Gs1 = (List.length Gs + List.length ds1)%nat /\
    (exists more, Gs1 = Gs ++ more) /\ (exists more, Gs' = Gs1 ++ more) /\
    nth_error Gs' (List.length Gs1) = Some (td, length (c_locals c2)) /\
    lslice (s_locals sb) (length (c_locals c2)) (nflat td) = wsd /\
    mono (mem_bytes (s_mem s2)) (mem_bytes (s_mem sb)) h2 hb /\
    frame (length (c_locals c1)) (s_locals s1) (s_locals sb) /\
    forall a b, outs a b db (N.of_nat (length (c_data cE))) -> born_in a b h1 h2 (mem_bytes (s_mem s2)) td wsd vd ->
      forall hpf v, arena (s_globals sf) (s_mem sf) hpf -> geval G [] (glets (ds1 ++ d :: ds2) body) = Some v ->
        rflat (mem_bytes (s_mem sf)) hpf t ws v -> b <= hpf /\ fsR a b (mem_bytes (s_mem sf)) hpf t ws v.
Proof.
  intros L Lib LibR ds1 d ds2 body db Gs c t code c' M F cE G s hp sf ws Gd Gb Comp Ext Inv Run.
  destruct (glets_birth L Lib LibR ds1 d ds2 body db Gs c t code c' M F cE G s hp sf ws Gd Gb Comp Ext Inv Run)
    as (Gs1 & code1 & c1 & G1 & s1 & h1 & td & cd & c2 & s2 & h2 & wsd & vd &
        E1 & R1 & RD1 & Inv1 & Gr1 & Edd & X2 & R2 & Gr2 & Evd & Rvd & Birth).
  destruct (glets_run L Lib _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Gd Gb Comp Ext Inv Run)
    as (Gs' & cdc & c1' & cb & G' & s1' & h1' & Ed & Eb & Rd & RD & Inv1' & Gr1' & Rb).
  destruct (sim_all_ok L Lib db body Gb _ _ _ _ _ _ Eb) as [Xb Wb].
  assert (Ext1' : ext c1' cE) by (eapply ext_trans; eassumption).
  destruct (cdefs_split_run L Lib ds1 d ds2 db Gs c Gs' cdc c1' M F cE G s hp s1' Gd Ed Ext1' Inv Rd)
    as (Gs1x & code1x & c1x & G1x & s1x & h1x & tdx & cdx & c2x & s2x & h2x & wsdx & vdx & ls3 & code2 &
        E1x & R1x & RD1x & Inv1x & Gr1x & Eddx & X2x & R2x & Ty2 & Gr2x & Evdx & Rvdx & T3 & F3 & S3 & E2 & R3).
  rewrite E1 in E1x. injection E1x as <- <- <-.
  rewrite R1 in R1x. injection R1x as <-.
  rewrite RD1 in RD1x. injection RD1x as <-.
  rewrite Edd in Eddx. injection Eddx as <- <- <-.
  rewrite R2 in R2x. injection R2x as <- Ew. apply (f_equal (@rev val)) in Ew. rewrite !rev_involutive in Ew. subst wsdx.
  assert (Eh1 : h1x = h1) by (eapply GirWasmFootSim.arena_top; [exact (minv_arena _ _ _ _ _ _ _ _ _ _ _ Inv1x) |
     exact (minv_arena _ _ _ _ _ _ _ _ _ _ _ Inv1)]).
  subst h1x.
  assert (Eh2 : h2x = h2) by (eapply GirWasmFootSim.arena_top; [exact (proj1 (proj2 (proj2 Gr2x))) | exact (proj1 (proj2 (proj2 Gr2)))]).
  subst h2x.
  rewrite Evd in Evdx. injection Evdx as <-.
  rewrite forallb_app in Gd. apply andb_true_iff in Gd as [Good1 Gd2]. cbn [forallb] in Gd2.
  apply andb_true_iff in Gd2 as [Goodd Good2].
  destruct (sim_all_ok L Lib db d Goodd _ _ _ _ _ _ Edd) as [X12 _].
  pose proof (ext_length _ _ X12) as L12.
  assert (BG1 : mbound (length (c_locals c1)) Gs1) by exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Inv1))))))).
  assert (BG2 : mbound (length (c_locals (mk_cst (c_locals c2 ++ flat td) (c_data c2) (c_insts c2))))
                       (Gs1 ++ [(td, length (c_locals c2))])).
  { cbn. rewrite length_app. apply mbound_app; [eapply mbound_mono; [| exact BG1]; lia |
      constructor; [cbn; unfold nflat; lia | constructor]]. }
  destruct (cdefs_sim L okA (fun e db H => sim_all_ok L Lib db e H) _ _ _ _ _ _ _ Good2 BG2 E2) as [_ [X3 W3]].
  assert (Inv2 : minv L db M cE Gs1 [] G1 [] (length (c_locals c2)) h2 s2)
    by (eapply minv_after; [exact Inv1 | exact L12 | exact Ty2 | exact Gr2]).
  assert (Inv3 : minv L db M cE (Gs1 ++ [(td, length (c_locals c2))]) [] (G1 ++ [vd]) []
     (length (c_locals (mk_cst (c_locals c2 ++ flat td) (c_data c2) (c_insts c2)))) h2 (with_locals s2 ls3)).
  { replace (length (c_locals (mk_cst (c_locals c2 ++ flat td) (c_data c2) (c_insts c2))))
      with (length (c_locals c2) + nflat td)%nat by (cbn; rewrite length_app; reflexivity).
    eapply minv_bindg'; [exact Inv2 | lia | exact T3 | exact F3 |]. unfold gloc. rewrite S3. exact Rvd. }
  destruct (cl_wp_run _ _ _ _ _ _ _ _ (W3 M F (G1 ++ [vd]) (with_locals s2 ls3) [] h2 cE Ext1' Inv3) R3)
    as (_ & hpf & Gr3 & Gf' & _ & InvF').
  assert (Eh : hpf = h1') by (eapply GirWasmFootSim.arena_top; [exact (minv_arena _ _ _ _ _ _ _ _ _ _ _ InvF') |
     exact (minv_arena _ _ _ _ _ _ _ _ _ _ _ Inv1')]).
  subst hpf.
  destruct Gr3 as (Fr3 & _ & _ & Mo3). cbn [with_locals s_locals s_mem] in Fr3, Mo3.
  destruct Gr2 as (Fr2 & T2' & A2' & Mo2).
  destruct (cdefs_prefix _ _ _ _ _ _ _ _ E1) as [m1 Em1].
  destruct (cdefs_prefix _ _ _ _ _ _ _ _ E2) as [m2 Em2].
  assert (LGs1 : List.length Gs1 = (List.length Gs + List.length ds1)%nat).
  { rewrite (cdefs_len _ _ _ _ _ _ _ _ E1). reflexivity. }
  exists Gs1, code1, c1, G1, s1, h1, td, cd, c2, s2, h2, wsd, vd, Gs', c1', cb, G', s1', h1'.
  do 10 (split; [assumption |]).
  split; [exact Eb |]. split; [exact Rb |]. split; [exact RD |]. split; [exact Inv1' |]. split; [exact Gr1' |].
  split; [exact LGs1 |]. split; [exists m1; exact Em1 |].
  split; [exists ((td, length (c_locals c2)) :: m2); rewrite Em2, <- app_assoc; reflexivity |].
  split; [rewrite Em2, <- app_assoc, nth_error_app2, Nat.sub_diag by lia; reflexivity |].
  split.
  { rewrite <- S3. apply (lslice_frame (length (c_locals (mk_cst (c_locals c2 ++ flat td) (c_data c2) (c_insts c2))))).
    - exact Fr3.
    - cbn [c_locals]. rewrite length_app. unfold nflat. lia. }
  split; [exact Mo3 |].
  split.
  { eapply frame_trans; [exact L12 | exact Fr2 |].
    eapply frame_trans; [| exact F3 | exact Fr3]. cbn. rewrite length_app. lia. }
  exact Birth.
Qed.

Timeout 300 Print Assumptions glets_split.

(** ** Small facts for the next tables' chains *)

Lemma proj_glob_inv : forall L db Gs Rs n i g c t code c', t <> YBot ->
  cexp L db Gs Rs (XProj n i (XGlob g)) c = Some (t, code, c') ->
  exists ts k, nth_error Gs g = Some (YT ts, k) /\ nth_error ts i = Some t.
Proof.
  intros L db Gs Rs n i g c t code c' NB H. cbn [cexp] in H.
  destruct (nth_error Gs g) as [[tg k]|] eqn:Eg; [| discriminate]. cbn [obind] in H.
  destruct tg as [| | | | |l| | | | | |]; try discriminate.
  - injection H as <- _ _. contradiction.
  - destruct (Nat.eqb (length l) n); [| discriminate].
    destruct (nth_error l i) as [ti|] eqn:Ei; [| discriminate]. cbn [obind] in H.
    destruct (nth_error (offsets 0 l) i); [| discriminate]. cbn [obind] in H.
    unfold fresh_vt in H. injection H as <- _ _. exists l, k. auto.
Qed.

Lemma join_list_nth_some : forall xs ys zs i x y, join_list join xs ys = Some zs ->
  nth_error xs i = Some x -> nth_error ys i = Some y -> exists z, join x y = Some z.
Proof.
  induction xs as [|x0 xs IH]; intros [|y0 ys] zs i x y J Ex Ey; cbn [join_list] in J; try discriminate;
    [destruct i; discriminate |].
  destruct (join x0 y0) as [z0|] eqn:J0; [| discriminate].
  destruct (join_list join xs ys) as [zs'|] eqn:J'; [| discriminate].
  destruct i as [|i]; cbn [nth_error] in Ex, Ey.
  - injection Ex as <-. injection Ey as <-. eauto.
  - exact (IH _ _ _ _ _ J' Ex Ey).
Qed.

Lemma join_list_length : forall xs ys zs, join_list join xs ys = Some zs -> length xs = length ys.
Proof.
  induction xs as [|x xs IH]; intros [|y ys] zs J; cbn [join_list] in J; try discriminate; [reflexivity |].
  destruct (join x y); [| discriminate]. destruct (join_list join xs ys) as [zs'|] eqn:J'; [| discriminate].
  cbn. f_equal. exact (IH _ _ J').
Qed.

Lemma join_nil_list : forall x z, join x (YL YBot) = Some z -> fb_indep x = true.
Proof. intros x z J. destruct x; cbn [join] in J; try discriminate; reflexivity. Qed.

(** A tuple's fields joined with [x; nil; nil]: none is a record. *)
Lemma jc_tup3_fb : forall ts x t, jc (YT ts) (YT [x; YL YBot; YL YBot]) = Some t ->
  (forall y, nth_error ts 0 = Some y -> fb_indep y = true) ->
  Forall (fun t => fb_indep t = true) ts.
Proof.
  intros ts x t J H0. cbn [jc join] in J.
  destruct (join_list join ts [x; YL YBot; YL YBot]) as [zs|] eqn:Jl; [| discriminate].
  pose proof (join_list_length _ _ _ Jl) as Len. cbn in Len.
  destruct ts as [|t0 [|t1 [|t2 [|]]]]; try discriminate.
  constructor; [exact (H0 t0 eq_refl) |].
  destruct (join_list_nth_some _ _ _ 1 t1 (YL YBot) Jl eq_refl eq_refl) as [z1 J1].
  destruct (join_list_nth_some _ _ _ 2 t2 (YL YBot) Jl eq_refl eq_refl) as [z2 J2].
  constructor; [exact (join_nil_list _ _ J1) |]. constructor; [exact (join_nil_list _ _ J2) | constructor].
Qed.

(** A table pipeline over arrays only is an array (or nothing). *)
Definition gtypedA (Gs : list (gty * nat)) (a : list gty) (gs : list nat) : Prop :=
  forall g, In g gs -> exists k, nth_error Gs g = Some (YA (YT a), k).

Lemma gtypedA_gtyped : forall Gs a gs, gtypedA Gs a gs -> gtyped Gs a gs.
Proof. intros Gs a gs H g Hg. destruct (H g Hg) as [k E]. exists (YA (YT a)), k. auto. Qed.

Lemma tsf_ty_A : forall db gs e, tsf gs e -> forall Gs Rs c a t code c', forallb WasmRows.flat_col a = true -> gtypedA Gs a gs ->
  cexp proved_lib_st db Gs Rs e c = Some (t, code, c') -> t = YBot \/ t = YA (YT a).
Proof.
  intros db gs e P. induction P as [g | gs e Pv | gs1 gs2 l n cc Gl Pn IHn Pc IHc]; intros Gs Rs c a t code c' Fl Ty Comp.
  - destruct (Ty g (or_introl eq_refl)) as (kg & Eg).
    cbn [cexp] in Comp. rewrite Eg in Comp. injection Comp as <- _ _. right; reflexivity.
  - destruct (tsf_ty _ _ _ (tsf_arr _ _ Pv) _ _ _ _ _ _ _ Fl (gtypedA_gtyped _ _ _ Ty) Comp) as [H | [H | H]]; auto.
    exfalso. subst t.
    rewrite cexp_prim_gen in Comp by (intros x y [E _]; discriminate E).
    cbn [cexps] in Comp.
    destruct (cexp proved_lib_st db Gs Rs e c) as [[[te ce] ci]|] eqn:Ee; [| discriminate].
    cbn beta iota in Comp.
    destruct (vsf_ty _ _ _ Pv _ _ _ _ _ _ _ (gtypedA_gtyped _ _ _ Ty) Ee) as [-> | ->].
    + unfold cprim, cprim0 in Comp. cbn [reads_tables andb existsb gty_eqb orb] in Comp. discriminate Comp.
    + unfold cprim, cprim0 in Comp. cbn [reads_tables andb existsb gty_eqb orb] in Comp. unfold lib_call in Comp.
      change (pl_inst proved_lib_st PArr [YV (YT a)]) with (proved_inst_st PArr [YV (YT a)]) in Comp.
      unfold proved_inst_st, proved_inst in Comp. discriminate Comp.
  - assert (TyA : gtypedA Gs a gs1 /\ gtypedA Gs a gs2).
    { split; intros g Hg; apply Ty; apply in_or_app; auto. }
    destruct TyA as [Ty1 Ty2].
    cbn [cexp] in Comp.
    destruct (cexp proved_lib_st db Gs Rs l c) as [[[tl cl] c1]|] eqn:E1; [| discriminate].
    destruct tl as [| | | | |xs|a1 a2|te|x|te|x|xs]; try discriminate.
    + injection Comp as <- _ _. left; reflexivity.
    + destruct (fresh_vt I32 c1) as [kp c2]. destruct (fresh te c2) as [kh c3]. destruct (fresh_vt I32 c3) as [kt c4].
      destruct (cexp proved_lib_st db Gs Rs n c4) as [[[t1 cn] c5]|] eqn:En; [| discriminate].
      destruct (cexp proved_lib_st db Gs ((te, kh) :: (YL te, kt) :: Rs) cc c5) as [[[t2 ccd] c6]|] eqn:Ec; [| discriminate].
      destruct (jc t1 t2) as [t0|] eqn:J; [| discriminate].
      destruct (fresh t0 c6) as [k c7]. injection Comp as <- _ _.
      destruct (IHn _ _ _ _ _ _ _ Fl Ty1 En) as [-> | ->]; destruct (IHc _ _ _ _ _ _ _ Fl Ty2 Ec) as [-> | ->];
        cbn [jc] in J; first [rewrite (load_join_self (YA (YT a))) in J | cbn [join] in J]; injection J as <-; auto.
    + destruct (fresh_vt I32 c1) as [kp c2]. destruct (fresh_vt I32 c2) as [kn c3].
      destruct (fresh te c3) as [kh c4]. destruct (fresh (YV te) c4) as [kt c5].
      destruct (cexp proved_lib_st db Gs Rs n c5) as [[[t1 cn] c6]|] eqn:En; [| discriminate].
      destruct (cexp proved_lib_st db Gs ((te, kh) :: (YV te, kt) :: Rs) cc c6) as [[[t2 ccd] c7]|] eqn:Ec; [| discriminate].
      destruct (jc t1 t2) as [t0|] eqn:J; [| discriminate].
      destruct (fresh t0 c7) as [k c8]. injection Comp as <- _ _.
      destruct (IHn _ _ _ _ _ _ _ Fl Ty1 En) as [-> | ->]; destruct (IHc _ _ _ _ _ _ _ Fl Ty2 Ec) as [-> | ->];
        cbn [jc] in J; first [rewrite (load_join_self (YA (YT a))) in J | cbn [join] in J]; injection J as <-; auto.
Qed.

Timeout 300 Print Assumptions tsf_ty_A.
Timeout 300 Print Assumptions jc_tup3_fb.


(** The words of the array field at [off] of the record [ws]. *)
Definition fwords (m : N -> byte) (ws : list val) (off : N) : list val :=
  match ws with
  | [V32 r] => [V32 (ld m (Z.to_N r + off) 4); V32 (ld m (Z.to_N r + off + 4) 4)]
  | _ => []
  end.

Definition rlo (w : list val) : N := match w with [V32 p; V32 _] => Z.to_N p | _ => 0 end.
Definition rhi (sz : N) (w : list val) : N := match w with [V32 p; V32 c] => Z.to_N p + sz * Z.to_N c | _ => 0 end.

(** ** The rows' types of a head's table: never a nothing column *)

Definition nobot (a : list gty) : bool := forallb (fun t => negb (is_bot t)) a.

Lemma ty_gty_nobot : forall ts, nobot (map ty_gty ts) = true.
Proof. intros ts. unfold nobot. rewrite forallb_forall. intros t Ht. apply in_map_iff in Ht as [u [<- _]]. destruct u; reflexivity. Qed.

Lemma sort_inst_nobot : forall ts t rt f,
  pl_inst proved_lib_st (PSortRows ts) [t] = Some (rt, f) -> exists a, rt = YV (YT a) /\ nobot a = true.
Proof.
  intros ts t rt f H. change (proved_inst_st (PSortRows ts) [t] = Some (rt, f)) in H.
  unfold proved_inst_st in H.
  destruct (proved_inst (PSortRows ts) [t]) as [[rt0 fn]|] eqn:E.
  - injection H as <- <-. unfold proved_inst in E.
    destruct t; try discriminate. destruct t as [| | | | |a|a b|te|te|te|te|tys]; try discriminate.
    destruct (forallb WasmRows.flat_col a && (0 <? msize (YT a)) && (msize (YT a) <? 2 ^ 31)) eqn:Ready;
      [| discriminate]. injection E as <- <-.
    apply andb_true_iff in Ready as [R _]. apply andb_true_iff in R as [Flat _].
    exists a. split; [reflexivity |]. unfold nobot. rewrite forallb_forall in Flat |- *. intros x Hx.
    specialize (Flat x Hx). destruct x; try discriminate; reflexivity.
  - unfold st_inst in H. destruct t; try discriminate.
    destruct t as [| | | | |a|a b|te|te|te|te|tys]; try discriminate.
    + injection H as <- <-. exists (map ty_gty ts). split; [reflexivity | apply ty_gty_nobot].
    + cbv beta iota in H.
      destruct (sortl_ready a) eqn:Ready.
      * injection H as <- <-.
        exists a. split; [reflexivity |].
        apply sortl_ready_spec in Ready as (Cmp & _ & _).
        unfold nobot. rewrite forallb_forall in Cmp |- *. intros x Hx.
        specialize (Cmp x Hx). destruct x; try discriminate; reflexivity.
      * (* rows below the head's schema, sorted at the schema *)
        destruct (WasmPrimSortW.sortw_ready ts a); [| discriminate]. injection H as <- <-.
        exists (map ty_gty ts). split; [reflexivity | apply ty_gty_nobot].
Qed.

Lemma pipeline_nobot : forall ts e, replacement_pipeline ts e ->
  forall db Gs Rs c a code c', cexp proved_lib_st db Gs Rs e c = Some (YV (YT a), code, c') -> nobot a = true.
Proof.
  intros ts e P. induction P as [| |base e Base IH Good]; intros db Gs Rs c a code c' Comp.
  - cbn [cexp] in Comp. discriminate.
  - rewrite cexp_prim_gen in Comp by (intros a0 b0 [E _]; discriminate E).
    cbn [cexps cexp] in Comp. cbn beta iota in Comp. unfold cprim, cprim0 in Comp.
    cbn [reads_tables andb existsb gty_eqb orb] in Comp. unfold lib_call in Comp.
    destruct (pl_inst proved_lib_st (PSortRows ts) [YL YBot]) as [[rt f]|] eqn:I; [| discriminate].
    injection Comp as Er _ _. subst rt. destruct (sort_inst_nobot _ _ _ _ I) as (a0 & E & N). injection E as <-. exact N.
  - destruct (merge_compile_inv _ _ _ _ false _ _ _ _ _ _ _ Comp ltac:(discriminate))
      as (ta & tb & ca & cb & c1 & c2 & f & Ea & Eb & Ta & Tb & Inst & _ & _).
    destruct (sortrows_compile_inv _ _ _ _ _ _ _ _ _ Eb Tb) as (a1 & ti & fn & ce & ci & Ee & Ebt & _). subst tb.
    destruct (proved_st_merge_vector_inst _ _ _ _ _ (replacement_pipeline_type _ _ Base _ _ _ _ _ _ _ Ea Ta) Inst)
      as [Ert _]. injection Ert as <-.
    rewrite cexp_prim_gen in Eb by (intros a0 b0 [E _]; discriminate E).
    cbn [cexps] in Eb. rewrite Ee in Eb. cbn beta iota in Eb. unfold cprim, cprim0 in Eb.
    cbn [reads_tables andb] in Eb.
    destruct (existsb (gty_eqb YBot) [ti]); [discriminate |].
    unfold lib_call in Eb.
    destruct (pl_inst proved_lib_st (PSortRows ts) [ti]) as [[rt f']|] eqn:I; [| discriminate].
    injection Eb as Ert _ _. destruct (sort_inst_nobot _ _ _ _ I) as (a0 & E & N). rewrite Ert in E.
    injection E as <-. exact N.
Qed.

(** A row type with no nothing column below a flat one is that one. *)
Lemma join_nobot_eq : forall a b, nobot a = true -> forallb WasmRows.flat_col b = true ->
  join (YT a) (YT b) = Some (YT b) -> a = b.
Proof.
  intros a b Na Fb J. cbn [join] in J.
  destruct (join_list join a b) as [zs|] eqn:Jl; [| discriminate]. injection J as Ez.
  revert b zs Fb Jl Ez. induction a as [|x a IH]; intros [|y b] zs Fb Jl Ez; cbn [join_list] in Jl; try discriminate;
    [reflexivity |].
  destruct (join x y) as [z|] eqn:Jxy; [| discriminate].
  destruct (join_list join a b) as [zs'|] eqn:Jl'; [| discriminate]. injection Jl as <-.
  injection Ez as Ezy Ezs. subst z.
  unfold nobot in Na. cbn [forallb] in Na, Fb. apply andb_true_iff in Na as [Nx Na]. apply andb_true_iff in Fb as [Fy Fb].
  f_equal; [| exact (IH Na b zs' Fb Jl' Ezs)].
  destruct x; destruct y; cbn [join is_bot negb] in Jxy, Nx; try discriminate; try reflexivity;
    try (injection Jxy as E; discriminate E).
Qed.

Lemma join_list_nth3 : forall xs ys zs i x y z, join_list join xs ys = Some zs ->
  nth_error xs i = Some x -> nth_error ys i = Some y -> nth_error zs i = Some z -> join x y = Some z.
Proof.
  induction xs as [|x0 xs IH]; intros [|y0 ys] zs i x y z J Ex Ey Ez; cbn [join_list] in J; try discriminate;
    [destruct i; discriminate |].
  destruct (join x0 y0) as [z0|] eqn:J0; [| discriminate].
  destruct (join_list join xs ys) as [zs'|] eqn:J'; [| discriminate]. injection J as <-.
  destruct i as [|i]; cbn [nth_error] in Ex, Ey, Ez.
  - injection Ex as <-. injection Ey as <-. injection Ez as <-. exact J0.
  - exact (IH _ _ _ _ _ _ J' Ex Ey Ez).
Qed.

Timeout 300 Print Assumptions pipeline_nobot.
Timeout 300 Print Assumptions join_nobot_eq.

(** A pipeline that is not the empty list compiles to a vector (or nothing). *)
Lemma pipeline_ne_nil_type : forall ts e, replacement_pipeline ts e -> e <> XNil ->
  forall db Gs Rs c t code c', cexp proved_lib_st db Gs Rs e c = Some (t, code, c') -> t <> YBot ->
  exists a, t = YV (YT a).
Proof.
  intros ts e P. destruct P as [| |base e Base Good]; intros NN db Gs Rs c t code c' Comp NB; [contradiction | |].
  - destruct (sortrows_compile_inv _ _ _ _ _ _ _ _ _ Comp NB) as (a & ti & f & ce & ci & _ & -> & _). eauto.
  - destruct (merge_compile_inv _ _ _ _ false _ _ _ _ _ _ _ Comp NB)
      as (ta & tb & ca & cb & c1 & c2 & f & Ea & Eb & Ta & Tb & Inst & _ & _).
    destruct (sortrows_compile_inv _ _ _ _ _ _ _ _ _ Eb Tb) as (a1 & ti & fn & ce & ci & _ & Ebt & _). subst tb.
    destruct (proved_st_merge_vector_inst _ _ _ _ _ (replacement_pipeline_type _ _ Base _ _ _ _ _ _ _ Ea Ta) Inst)
      as [Ert _]. eauto.
Qed.

(** A head of rules' table: an array of rows with no nothing column. *)
Lemma head_array_type : forall C rs h e db Gs Rs c x code c',
  cg_head C rs h XNil = Some e ->
  cexp proved_lib_st db Gs Rs e c = Some (YA x, code, c') ->
  exists a, x = YT a /\ nobot a = true.
Proof.
  intros C rs h e db Gs Rs c x code c' Head Comp.
  unfold cg_head in Head. destruct (tyof C h) as [ts|]; [| discriminate].
  cbn [obind] in Head. destruct (cg_merge (fun _ => C) ts (rules_of rs h) XNil) as [body|] eqn:Merge; [| discriminate].
  cbn [obind] in Head. injection Head as <-.
  assert (Pipeline0 : replacement_pipeline ts body) by (eapply cg_merge_pipeline; [constructor | exact Merge]).
  assert (Pipeline : replacement_pipeline ts (typed_empty_rows ts body)).
  { destruct body; try exact Pipeline0. constructor. }
  assert (NN : typed_empty_rows ts body <> XNil) by (destruct body; discriminate).
  rewrite cexp_prim_gen in Comp by (intros a b [E _]; discriminate E).
  cbn [cexps] in Comp.
  destruct (cexp proved_lib_st db Gs Rs (typed_empty_rows ts body) c) as [[[t ce] ci]|] eqn:E; [| discriminate].
  cbn beta iota in Comp. unfold cprim, cprim0 in Comp. cbn [reads_tables andb] in Comp.
  destruct (existsb (gty_eqb YBot) [t]) eqn:Bot; [discriminate |].
  assert (T : t <> YBot) by (intros ->; discriminate Bot).
  destruct (pipeline_ne_nil_type _ _ Pipeline NN _ _ _ _ _ _ _ E T) as [a ->].
  unfold lib_call in Comp.
  change (Some (YA (YT a), (ce ++ []) ++ [ICall (inst_base proved_lib_st + List.length (c_insts ci))],
    add_inst f_arr_id ci) = Some (YA x, code, c')) in Comp.
  injection Comp as <- _ _. exists a. split; [reflexivity |].
  exact (pipeline_nobot _ _ Pipeline _ _ _ _ _ _ _ E).
Qed.

Timeout 300 Print Assumptions head_array_type.

Lemma geval_xif_true : forall G rho c a b, geval G rho c = Some (GB true) -> geval G rho (XIf c a b) = geval G rho a.
Proof. intros G rho c a b H. cbn [geval]. rewrite H. reflexivity. Qed.

Lemma parr_list_inst : forall x rt f, pl_inst proved_lib_st PArr [YL x] = Some (rt, f) -> rt = YA x.
Proof.
  intros x rt f H. change (proved_inst_st PArr [YL x] = Some (rt, f)) in H.
  unfold proved_inst_st in H. destruct (proved_inst PArr [YL x]) as [[r0 f0]|] eqn:E.
  - injection H as <- _. cbn [proved_inst] in E. destruct (arr_list_ready x); [| discriminate].
    injection E as <- _. reflexivity.
  - unfold st_inst in H. destruct x; try (destruct (arr_ptr_ready _); [injection H as <- _; reflexivity | discriminate]).
    injection H as <- _. reflexivity.
Qed.

Lemma tup_globs_run : forall Lb db Gs gl c ts cm c2 M F cE s st sf stf hp
    (kl : nat -> nat) (ptr cnt : nat -> Z) (rws : nat -> gv),
  cexp Lb db Gs [] (XTup (map XGlob gl)) c = Some (YT ts, cm, c2) ->
  ext c2 cE -> nth_error (wm_funcs M) 0 = Some alloc ->
  map typeof (s_locals s) = c_locals cE -> arena (s_globals s) (s_mem s) hp ->
  (forall d g, nth_error gl d = Some g -> exists te, nth_error Gs g = Some (YA te, kl d) /\
     lslice (s_locals s) (kl d) 2 = [V32 (ptr d); V32 (cnt d)] /\
     rflat (mem_bytes (s_mem s)) hp (YA te) [V32 (ptr d); V32 (cnt d)] (rws d)) ->
  seq (step M (exec F M)) cm s st = ONormal sf stf ->
  stf = V32 (Z.of_N hp) :: st /\ map typeof (s_locals sf) = c_locals cE /\
  grown (List.length (c_locals c)) hp s (hp + msize (YT ts)) sf /\
  List.length ts = List.length gl /\
  forall d g te, nth_error gl d = Some g -> nth_error Gs g = Some (YA te, kl d) ->
    exists off, nth_error ts d = Some (YA te) /\ nth_error (offsets 0 ts) d = Some off /\
      ld (mem_bytes (s_mem sf)) (hp + off) 4 = ptr d /\
      ld (mem_bytes (s_mem sf)) (hp + off + 4) 4 = cnt d.
Proof.
  intros Lb db Gs gl c ts cm c2 M F cE s st sf stf hp kl ptr cnt rws Comp Ext Alloc Types Arena Glob Run.
  rewrite cexp_tup in Comp.
  destruct (cexps Lb db Gs [] (map XGlob gl) c) as [[[ts1 codes] c1]|] eqn:Es;
    [| discriminate].
  cbn beta iota in Comp.
  destruct (mk_record ts1 c1) as [mk c2'] eqn:Em. injection Comp as -> <- <-.
  destruct (cexps_globs _ _ _ _ _ _ _ _ _ Es) as (-> & Lts & kks & Lk & Fk & ->).
  (* each field: its type, its locals and its value *)
  assert (At : forall d t kk, nth_error ts d = Some t -> nth_error kks d = Some kk ->
    exists g te, nth_error gl d = Some g /\ t = YA te /\ kk = kl d /\
      nth_error Gs g = Some (YA te, kl d) /\
      lslice (s_locals s) (kl d) 2 = [V32 (ptr d); V32 (cnt d)] /\
      rflat (mem_bytes (s_mem s)) hp (YA te) [V32 (ptr d); V32 (cnt d)] (rws d)).
  { intros d t kk Et Ek.
    destruct (nth_error gl d) as [g|] eqn:Eg; [| apply nth_error_None in Eg; apply nth_error_Some_length' in Et; lia].
    pose proof (cl_Forall2_nth _ _ _ _ _ _ Fk Eg (nth_error_combine' ts kks d t kk Et Ek)) as Gg.
    destruct (Glob d g Eg) as (te & Gg' & Ids & Val).
    rewrite Gg in Gg'. injection Gg' as -> ->.
    exists g, te. auto 7. }
  set (tks := combine ts kks).
  set (wss := map (fun tk => lslice (s_locals s) (snd tk) (nflat (fst tk))) tks).
  assert (Ltks : List.length tks = List.length ts) by (unfold tks; rewrite length_combine; lia).
  assert (Wd : forall d t kk, nth_error ts d = Some t -> nth_error kks d = Some kk ->
    exists te, t = YA te /\ nth_error wss d = Some [V32 (ptr d); V32 (cnt d)]).
  { intros d t kk Et Ek. destruct (At d t kk Et Ek) as (g & te & _ & -> & -> & _ & Ids & _).
    exists te. split; [reflexivity |].
    unfold wss, tks. rewrite nth_error_map, (nth_error_combine' ts kks d (YA te) (kl d) Et Ek).
    cbn [fst snd]. rewrite <- Ids. reflexivity. }
  assert (Lkt : forall d t, nth_error ts d = Some t -> exists kk, nth_error kks d = Some kk).
  { intros d t Et. destruct (nth_error kks d) as [kk|] eqn:Ek; [eauto |].
    apply nth_error_None in Ek. apply nth_error_Some_length' in Et. lia. }
  (* the globals onto the stack *)
  destruct (cl_run_app _ _ _ _ _ _ _ _ Run) as (s1 & st1 & Run1 & Run2).
  assert (W1 : wp M (exec F M) (concat (map (fun tk => get_vars (snd tk) (nflat (fst tk))) tks) ++ [])
    s st (fun s' st' => s' = s /\ st' = rev (concat wss) ++ st)).
  { apply globs_wp; [| apply wp_nil; split; reflexivity].
    apply Forall_forall. intros [t kk] Hin. apply In_nth_error in Hin as [d Ed].
    unfold tks in Ed.
    destruct (nth_error ts d) as [t'|] eqn:Et;
      [| apply nth_error_None in Et; apply nth_error_Some_length' in Ed; rewrite length_combine in Ed; lia].
    destruct (Lkt d t' Et) as [kk' Ek].
    rewrite (nth_error_combine' ts kks d t' kk' Et Ek) in Ed. injection Ed as <- <-.
    destruct (At d t' kk' Et Ek) as (g & te & _ & -> & -> & _ & Ids & _).
    cbn [fst snd]. assert (L2 : List.length (lslice (s_locals s) (kl d) 2) = 2%nat) by (rewrite Ids; reflexivity).
    unfold lslice in L2. rewrite length_firstn, length_skipn in L2. cbn. lia. }
  rewrite app_nil_r in W1.
  destruct (cl_wp_run _ _ _ _ _ _ _ _ W1 Run1) as [-> ->].
  (* the record *)
  set (vs := map (fun d => rws d) (List.seq 0 (List.length ts))).
  assert (Ya : Forall (fun t => exists te, t = YA te) ts).
  { apply Forall_forall. intros t Hin. apply In_nth_error in Hin as [d Et].
    destruct (Lkt d t Et) as [kk Ek]. destruct (Wd d t kk Et Ek) as (te & -> & _). eauto. }
  assert (Tys : Forall2 (fun t ws => map typeof ws = flat t) ts wss).
  { apply Forall2_nth_intro; [unfold wss; rewrite length_map; lia |].
    intros d t ws Et Ews. destruct (Lkt d t Et) as [kk Ek].
    destruct (Wd d t kk Et Ek) as (te & -> & Ews'). rewrite Ews in Ews'. injection Ews' as ->.
    reflexivity. }
  destruct (mk_record_ok ts c mk c2' Em) as [Xm _].
  pose proof (mk_record_words ts c mk c2' Em M F s st hp cE wss vs Ext Alloc Types Arena Ya Tys
    ltac:(unfold vs; rewrite length_map, length_seq; reflexivity)) as Wm.
  assert (Vals : forall d t ws v, nth_error ts d = Some t -> nth_error wss d = Some ws ->
    nth_error vs d = Some v -> rflat (mem_bytes (s_mem s)) hp t ws v).
  { intros d t ws v Et Ews Ev. destruct (Lkt d t Et) as [kk Ek].
    destruct (At d t kk Et Ek) as (g & te & _ & -> & -> & _ & _ & Val).
    destruct (Wd d (YA te) (kl d) Et Ek) as (te' & _ & Ews'). rewrite Ews in Ews'. injection Ews' as ->.
    unfold vs in Ev. rewrite nth_error_map, (nth_error_seq' 0 _ d (nth_error_Some_length' _ _ _ Et)) in Ev.
    injection Ev as <-. exact Val. }
  destruct (cl_wp_run _ _ _ _ _ _ _ _ (Wm Vals) Run2) as (T2 & G2 & -> & Fields).
  split; [reflexivity |]. split; [exact T2 |]. split; [exact G2 |]. split; [exact Lts |].
  intros d g te Eg Gg.
  destruct (nth_error ts d) as [t|] eqn:Et; [| apply nth_error_None in Et; apply nth_error_Some_length' in Eg; lia].
  destruct (Lkt d t Et) as [kk Ek].
  destruct (At d t kk Et Ek) as (g' & te' & Eg' & -> & -> & Gg' & _ & Val).
  rewrite Eg in Eg'. injection Eg' as <-. rewrite Gg in Gg'. injection Gg' as <-.
  destruct (nth_error (offsets 0 ts) d) as [off|] eqn:Eo;
    [| apply nth_error_None in Eo; rewrite offsets_len in Eo; apply nth_error_Some_length' in Et; lia].
  destruct (Wd d (YA te) (kl d) Et Ek) as (_ & _ & Ews).
  pose proof (wfields_nth _ _ _ _ _ _ _ _ _ Fields Et Ews Eo) as Rd.
  destruct (rflat_YA _ _ _ _ _ Val) as (p' & c' & l & Ew & _ & Pr & (Cc & C32) & _).
  injection Ew as <- <-.
  assert (Cr : (0 <= cnt d < 2 ^ 32)%Z) by lia.
  destruct (words_ld _ _ _ _ Pr Cr Rd) as [E0 E4].
  exists off. auto.
Qed.


(** A record of array globals: what [tup_globs_run] asks of them. *)
Lemma glob_record_ready : forall L db M cE Gs G n hp s gl, minv L db M cE Gs [] G [] n hp s ->
  (forall g, In g gl -> exists te k, nth_error Gs g = Some (YA te, k)) ->
  exists (kl : nat -> nat) (ptr cnt : nat -> Z) (vals : nat -> gv),
    forall d g, nth_error gl d = Some g -> exists te, nth_error Gs g = Some (YA te, kl d) /\
      lslice (s_locals s) (kl d) 2 = [V32 (ptr d); V32 (cnt d)] /\
      rflat (mem_bytes (s_mem s)) hp (YA te) [V32 (ptr d); V32 (cnt d)] (vals d) /\
      nth_error G g = Some (vals d).
Proof.
  intros L db M cE Gs G n hp s gl Inv Ty.
  pose proof Inv as (_ & _ & _ & _ & Env & _).
  set (kl := fun d => match nth_error gl d with
                      | Some g => match nth_error Gs g with Some (_, k) => k | None => O end | None => O end).
  set (ptr := fun d => match lslice (s_locals s) (kl d) 2 with [V32 p; V32 _] => p | _ => 0%Z end).
  set (cnt := fun d => match lslice (s_locals s) (kl d) 2 with [V32 _; V32 c] => c | _ => 0%Z end).
  set (vals := fun d => match nth_error gl d with
                        | Some g => match nth_error G g with Some v => v | None => GU end | None => GU end).
  exists kl, ptr, cnt, vals. intros d g Ed.
  destruct (Ty g (nth_error_In _ _ Ed)) as (te & k & Eg). exists te.
  assert (Kl : kl d = k) by (unfold kl; rewrite Ed, Eg; reflexivity).
  destruct (menv_nth _ _ _ _ _ _ _ Env Eg) as (v & Ev & R). unfold gloc in R. cbn [fst snd] in R.
  change (nflat (YA te)) with 2%nat in R.
  destruct (rflat_YA _ _ _ _ _ R) as (p & c & l & Ew & _).
  assert (Vd : vals d = v) by (unfold vals; rewrite Ed, Ev; reflexivity).
  assert (Pd : ptr d = p) by (unfold ptr; rewrite Kl, Ew; reflexivity).
  assert (Cd : cnt d = c) by (unfold cnt; rewrite Kl, Ew; reflexivity).
  rewrite Kl, Pd, Cd, Vd. rewrite Ew in R. auto.
Qed.

Lemma rec_field_bound : forall m lim ts p v i te off, rflat m lim (YT ts) [V32 p] v ->
  nth_error ts i = Some (YA te) -> nth_error (offsets 0 ts) i = Some off -> Z.to_N p + off + 8 <= lim.
Proof.
  intros m lim ts p v i te off R Ei Eo. destruct (rflat_rec _ _ _ _ _ R) as (p' & l & Ew & _ & _ & Fl).
  injection Ew as <-. destruct (flds_nth _ _ _ _ _ _ _ _ Fl Ei Eo) as (x & _ & Rx).
  destruct x; cbn [rmem] in Rx; try contradiction; destruct Rx as [Ib _]; unfold inb in Ib; lia.
Qed.

Lemma offsets_ya : forall xs zs off, Forall (fun t => exists te, t = YA te) xs -> Forall (fun t => exists te, t = YA te) zs ->
  List.length xs = List.length zs -> offsets off xs = offsets off zs.
Proof.
  induction xs as [|x xs IH]; intros [|z zs] off Hx Hz L; cbn in L; try discriminate; [reflexivity |].
  inversion Hx as [| ? ? [tx ->] Hx']; subst. inversion Hz as [| ? ? [tz ->] Hz']; subst.
  cbn [offsets]. replace (galign (YA tx)) with (galign (YA tz)) by reflexivity.
  replace (msize (YA tx)) with (msize (YA tz)) by reflexivity. f_equal. apply IH; auto.
Qed.

Lemma join_list_nth_r : forall xs ys zs d z, join_list join xs ys = Some zs -> nth_error zs d = Some z ->
  exists x y, nth_error xs d = Some x /\ nth_error ys d = Some y /\ join x y = Some z.
Proof.
  induction xs as [|x0 xs IH]; intros [|y0 ys] zs d z J Ez; cbn [join_list] in J; try discriminate;
    [injection J as <-; destruct d; discriminate |].
  destruct (join x0 y0) as [z0|] eqn:J0; [| discriminate].
  destruct (join_list join xs ys) as [zs'|] eqn:J'; [| discriminate]. injection J as <-.
  destruct d as [|d]; cbn [nth_error] in Ez |- *.
  - injection Ez as <-. eauto.
  - exact (IH _ _ _ _ J' Ez).
Qed.

Lemma join_ya_l : forall x y z, join x (YA y) = Some z -> x = YBot \/ exists w, x = YA w.
Proof. intros x y z J. destruct x; cbn [join] in J; try discriminate; eauto. Qed.

Lemma join_list_nth3' : forall xs ys zs i x y, join_list join xs ys = Some zs ->
  nth_error xs i = Some x -> nth_error ys i = Some y -> exists z, join x y = Some z.
Proof. intros xs ys zs i x y J Ex Ey. exact (join_list_nth_some _ _ _ _ _ _ J Ex Ey). Qed.

Lemma join_list_length_z : forall xs ys zs, join_list join xs ys = Some zs -> length zs = length xs.
Proof.
  induction xs as [|x xs IH]; intros [|y ys] zs J; cbn [join_list] in J; try discriminate; [injection J as <-; reflexivity |].
  destruct (join x y); [| discriminate]. destruct (join_list join xs ys) as [zs'|] eqn:J'; [| discriminate].
  injection J as <-. cbn. f_equal. exact (IH _ _ J').
Qed.


Lemma rflat_nobot_fields : forall m lim ts ws v, rflat m lim (YT ts) ws v -> Forall (fun t => t <> YBot) ts.
Proof.
  intros m lim ts ws v R. destruct (rflat_rec _ _ _ _ _ R) as (p & l & _ & _ & _ & Fl).
  clear R. revert l Fl. generalize (Z.to_N p) as q. generalize 0 as off.
  induction ts as [|t ts IH]; intros off q l Fl; [constructor |].
  destruct l as [|x l]; cbn [flds] in Fl; [contradiction |]. destruct Fl as [Rx Fl].
  constructor; [intros ->; destruct x; cbn [rmem] in Rx; contradiction | exact (IH _ _ _ Fl)].
Qed.
Section Outer.
Variables (db : N) (M : wmodule) (F : nat) (cE : cst) (ds : list ge) (Gs0 : list (gty * nat)) (G0 : list gv)
  (c0 : cst) (Gsf : list (gty * nat)) (code : list instr) (cf : cst) (s0 sd : state) (h0 hd : N) (Gf : list gv).
Hypothesis Good : forallb okA ds = true.
Hypothesis Comp : cdefs proved_lib_st db Gs0 ds c0 = Some (Gsf, code, cf).
Hypothesis Ext : ext cf cE.
Hypothesis Inv0 : minv proved_lib_st db M cE Gs0 [] G0 [] (List.length (c_locals c0)) h0 s0.
Hypothesis Run : seq (step M (exec F M)) code s0 [] = ONormal sd [].
Hypothesis RD : run_defs G0 ds = Some Gf.
Hypothesis InvF : minv proved_lib_st db M cE Gsf [] Gf [] (List.length (c_locals cf)) hd sd.

(** Definition [j] ([d]): it starts in [s1] (top [h1]) with globals [Gs1]
    / [G1] and leaves [ws] (value [v], type [t]) in [s2] (top [h2]). *)
Definition dev (j : nat) (d : ge) (Gs1 : list (gty * nat)) (c1 : cst) (G1 : list gv) (s1 : state) (h1 : N)
    (t : gty) (cd : list instr) (c2 : cst) (s2 : state) (h2 : N) (ws : list val) (v : gv) : Prop :=
  exists ds1 ds2 code1 ls3 code2,
    ds = ds1 ++ d :: ds2 /\ List.length ds1 = j /\
    cdefs proved_lib_st db Gs0 ds1 c0 = Some (Gs1, code1, c1) /\
    seq (step M (exec F M)) code1 s0 [] = ONormal s1 [] /\
    run_defs G0 ds1 = Some G1 /\
    minv proved_lib_st db M cE Gs1 [] G1 [] (List.length (c_locals c1)) h1 s1 /\
    grown (List.length (c_locals c0)) h0 s0 h1 s1 /\
    cexp proved_lib_st db Gs1 [] d c1 = Some (t, cd, c2) /\ ext c2 cE /\
    seq (step M (exec F M)) cd s1 [] = ONormal s2 (rev ws) /\
    map typeof (s_locals s2) = c_locals cE /\
    grown (List.length (c_locals c1)) h1 s1 h2 s2 /\
    geval G1 [] d = Some v /\ rflat (mem_bytes (s_mem s2)) h2 t ws v /\
    map typeof ls3 = map typeof (s_locals s2) /\ frame (List.length (c_locals c2)) (s_locals s2) ls3 /\
    lslice ls3 (List.length (c_locals c2)) (nflat t) = ws /\
    cdefs proved_lib_st db (Gs1 ++ [(t, List.length (c_locals c2))]) ds2
      (mk_cst (c_locals c2 ++ flat t) (c_data c2) (c_insts c2)) = Some (Gsf, code2, cf) /\
    seq (step M (exec F M)) code2 (with_locals s2 ls3) [] = ONormal sd [].

Lemma dev_exists : forall j d, nth_error ds j = Some d ->
  exists Gs1 c1 G1 s1 h1 t cd c2 s2 h2 ws v, dev j d Gs1 c1 G1 s1 h1 t cd c2 s2 h2 ws v.
Proof.
  intros j d Ej.
  destruct (nth_error_split ds j Ej) as (ds1 & ds2 & Eds & Lds1).
  pose proof Good as Good'. pose proof Comp as Comp'. rewrite Eds in Good', Comp'.
  destruct (cdefs_split_run proved_lib_st proved_lib_st_ok ds1 d ds2 db Gs0 c0 Gsf code cf M F cE G0 s0 h0 sd
    Good' Comp' Ext Inv0 Run)
    as (Gs1 & code1 & c1 & G1 & s1 & h1 & t & cd & c2 & s2 & h2 & ws & v & ls3 & code2 & P).
  exists Gs1, c1, G1, s1, h1, t, cd, c2, s2, h2, ws, v, ds1, ds2, code1, ls3, code2. auto.
Qed.

Lemma dev_final : forall j d Gs1 c1 G1 s1 h1 t cd c2 s2 h2 ws v,
  dev j d Gs1 c1 G1 s1 h1 t cd c2 s2 h2 ws v ->
  List.length Gs1 = (List.length Gs0 + j)%nat /\ List.length G1 = (List.length G0 + j)%nat /\
  nth_error Gsf (List.length Gs0 + j) = Some (t, List.length (c_locals c2)) /\
  nth_error Gf (List.length G0 + j) = Some v /\
  (exists more, Gsf = Gs1 ++ more) /\ (exists more, Gf = G1 ++ more) /\
  lslice (s_locals sd) (List.length (c_locals c2)) (nflat t) = ws /\
  mono (mem_bytes (s_mem s2)) (mem_bytes (s_mem sd)) h2 hd /\
  mono (mem_bytes (s_mem s1)) (mem_bytes (s_mem sd)) h1 hd /\
  frame (List.length (c_locals c1)) (s_locals s1) (s_locals sd) /\
  frame (List.length (c_locals c2)) (s_locals s2) (s_locals sd) /\ h0 <= h1 /\ h1 <= h2 /\
  (List.length (c_locals c1) <= List.length (c_locals c2))%nat.
Proof.
  intros j d Gs1 c1 G1 s1 h1 t cd c2 s2 h2 ws v
    (ds1 & ds2 & code1 & ls3 & code2 & Eds & Lj & E1 & R1 & RD1 & Inv1 & Gr1 & Ed & X2 & R2 & Ty2 & Gr2 &
     Ev & Rv & T3 & F3 & S3 & E2 & R3).
  pose proof Good as Good'. rewrite Eds, forallb_app in Good'. apply andb_true_iff in Good' as [_ Good2].
  cbn [forallb] in Good2. apply andb_true_iff in Good2 as [Gd Good2].
  destruct (sim_all_ok proved_lib_st proved_lib_st_ok db d Gd _ _ _ _ _ _ Ed) as [X12 _].
  pose proof (ext_length _ _ X12) as L12.
  assert (LGs1 : List.length Gs1 = (List.length Gs0 + j)%nat) by (rewrite (cdefs_len _ _ _ _ _ _ _ _ E1); lia).
  assert (LG1 : List.length G1 = (List.length G0 + j)%nat) by (rewrite (run_defs_length _ _ _ RD1); lia).
  assert (LG0 : List.length Gs0 = List.length G0) by exact (minv_globals_length _ _ _ _ _ _ _ _ _ _ _ Inv0).
  destruct (cdefs_prefix _ _ _ _ _ _ _ _ E2) as [more Emore].
  assert (RD2 : run_defs (G1 ++ [v]) ds2 = Some Gf).
  { rewrite Eds in RD. exact (run_defs_split _ _ _ _ _ _ _ RD RD1 Ev). }
  destruct (run_defs_prefix _ _ _ RD2) as [moreG EmoreG].
  (* the rest of the definitions *)
  assert (BG1 : mbound (List.length (c_locals c1)) Gs1) by exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Inv1))))))).
  assert (BG2 : mbound (List.length (c_locals (mk_cst (c_locals c2 ++ flat t) (c_data c2) (c_insts c2))))
                       (Gs1 ++ [(t, List.length (c_locals c2))])).
  { cbn. rewrite length_app. apply mbound_app; [eapply mbound_mono; [| exact BG1]; lia |
      constructor; [cbn; unfold nflat; lia | constructor]]. }
  destruct (cdefs_sim proved_lib_st okA (fun e db H => sim_all_ok proved_lib_st proved_lib_st_ok db e H)
    _ _ _ _ _ _ _ Good2 BG2 E2) as [_ [X3 W3]].
  assert (Inv2 : minv proved_lib_st db M cE Gs1 [] G1 [] (List.length (c_locals c2)) h2 s2)
    by (eapply minv_after; [exact Inv1 | exact L12 | exact Ty2 | exact Gr2]).
  assert (Inv3 : minv proved_lib_st db M cE (Gs1 ++ [(t, List.length (c_locals c2))]) [] (G1 ++ [v]) []
     (List.length (c_locals (mk_cst (c_locals c2 ++ flat t) (c_data c2) (c_insts c2)))) h2 (with_locals s2 ls3)).
  { replace (List.length (c_locals (mk_cst (c_locals c2 ++ flat t) (c_data c2) (c_insts c2))))
      with (List.length (c_locals c2) + nflat t)%nat by (cbn; rewrite length_app; reflexivity).
    eapply minv_bindg'; [exact Inv2 | lia | exact T3 | exact F3 |]. unfold gloc. rewrite S3. exact Rv. }
  destruct (cl_wp_run _ _ _ _ _ _ _ _ (W3 M F (G1 ++ [v]) (with_locals s2 ls3) [] h2 cE Ext Inv3) R3)
    as (_ & hpf & Gr3 & Gf' & _ & InvF').
  assert (Eh : hpf = hd) by (eapply GirWasmFootSim.arena_top; [exact (minv_arena _ _ _ _ _ _ _ _ _ _ _ InvF') | exact (minv_arena _ _ _ _ _ _ _ _ _ _ _ InvF)]).
  subst hpf.
  destruct Gr3 as (Fr3 & _ & _ & Mo3). cbn [with_locals s_locals s_mem] in Fr3, Mo3.
  destruct Gr2 as (Fr2 & _ & _ & Mo2). destruct Gr1 as (_ & _ & _ & [_ Le1]).
  assert (Fr23 : frame (List.length (c_locals c2)) (s_locals s2) (s_locals sd)).
  { eapply frame_trans; [| exact F3 | exact Fr3]. cbn. rewrite length_app. lia. }
  split; [exact LGs1 |]. split; [exact LG1 |].
  split; [rewrite Emore, <- app_assoc, nth_error_app2, LGs1, Nat.sub_diag by lia; reflexivity |].
  split; [rewrite EmoreG, <- app_assoc, nth_error_app2, LG1, Nat.sub_diag by lia; reflexivity |].
  split; [exists ((t, List.length (c_locals c2)) :: more); rewrite Emore, <- app_assoc; reflexivity |].
  split; [exists (v :: moreG); rewrite EmoreG, <- app_assoc; reflexivity |].
  split.
  { rewrite <- S3. apply (lslice_frame (List.length (c_locals (mk_cst (c_locals c2 ++ flat t) (c_data c2) (c_insts c2))))).
    - exact Fr3.
    - cbn [c_locals]. rewrite length_app. unfold nflat. lia. }
  split; [exact Mo3 |].
  split; [eapply mono_trans; [exact Mo2 | exact Mo3] |].
  split; [eapply frame_trans; [exact L12 | exact Fr2 | exact Fr23] |].
  split; [exact Fr23 |]. split; [exact Le1 |]. split; [destruct Mo2 as [_ Le2]; exact Le2 | exact L12].
Qed.

(** A birth during definition [j]: the footprint against it at the end. *)
Theorem dev_birth : forall j d Gs1 c1 G1 s1 h1 t cd c2 s2 h2 ws v a b,
  dev j d Gs1 c1 G1 s1 h1 t cd c2 s2 h2 ws v ->
  outs a b db (N.of_nat (List.length (c_data cE))) ->
  born_in a b h1 h2 (mem_bytes (s_mem s2)) t ws v ->
  fpreR a b proved_lib_st db M cE Gsf [] Gf [] (List.length (c_locals cf)) hd sd.
Proof.
  intros j d Gs1 c1 G1 s1 h1 t cd c2 s2 h2 ws v a b
    (ds1 & ds2 & code1 & ls3 & code2 & Eds & Lj & E1 & R1 & RD1 & Inv1 & Gr1 & Ed & X2 & R2 & Ty2 & Gr2 &
     Ev & Rv & T3 & F3 & S3 & E2 & R3) Data Born.
  pose proof Good as Good'. rewrite Eds, forallb_app in Good'. apply andb_true_iff in Good' as [_ Good2].
  cbn [forallb] in Good2. apply andb_true_iff in Good2 as [Gd Good2].
  destruct (sim_all_ok proved_lib_st proved_lib_st_ok db d Gd _ _ _ _ _ _ Ed) as [X12 _].
  destruct (cdefs_birth_after proved_lib_st proved_lib_st_ok proved_lib_st_okR ds2 db Gs1 c1 G1 s1 h1 t c2 s2 h2 ws v
    ls3 Gsf code2 cf M F cE sd a b Good2 Inv1 X12 Ext Ty2 Gr2 Rv T3 F3 S3 E2 R3 Data Born) as (hpf & Gf' & RDf & PreF).
  assert (EG : Gf' = Gf).
  { rewrite Eds in RD. pose proof (run_defs_split _ _ _ _ _ _ _ RD RD1 Ev) as RD'. congruence. }
  subst Gf'.
  assert (Eh : hpf = hd).
  { eapply GirWasmFootSim.arena_top; [exact (fpreR_arena _ _ _ _ _ _ _ _ _ _ _ _ _ PreF) |
      exact (minv_arena _ _ _ _ _ _ _ _ _ _ _ InvF)]. }
  subst hpf. exact PreF.
Qed.

(** A footprint at the definitions' start lasts to their end. *)
Theorem defs_fpreR_after : forall a b,
  fpreR a b proved_lib_st db M cE Gs0 [] G0 [] (List.length (c_locals c0)) h0 s0 ->
  fpreR a b proved_lib_st db M cE Gsf [] Gf [] (List.length (c_locals cf)) hd sd.
Proof.
  intros a b Pre.
  assert (Sims : Forall (sime_r proved_lib_st db) ds).
  { apply Forall_forall. intros e He. apply sime_r_all; [exact proved_lib_st_ok | exact proved_lib_st_okR |].
    exact (proj1 (forallb_forall _ _) Good e He). }
  assert (BG : mbound (List.length (c_locals c0)) Gs0) by exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Inv0))))))).
  destruct (cdefs_simR proved_lib_st _ _ _ _ _ _ _ Sims BG Comp) as [_ [_ W]].
  destruct (cl_wp_run _ _ _ _ _ _ _ _ (W M F G0 s0 [] h0 cE a b Ext Pre) Run) as (_ & hpf & _ & Gf' & RD' & PreF).
  assert (EG : Gf' = Gf) by congruence. subst Gf'.
  assert (Eh : hpf = hd).
  { eapply GirWasmFootSim.arena_top; [exact (fpreR_arena _ _ _ _ _ _ _ _ _ _ _ _ _ PreF) |
      exact (minv_arena _ _ _ _ _ _ _ _ _ _ _ InvF)]. }
  subst hpf. exact PreF.
Qed.

(** The globals before definition [j], in the final state: below its start top. *)
Theorem dev_below : forall j d Gs1 c1 G1 s1 h1 t cd c2 s2 h2 ws v,
  dev j d Gs1 c1 G1 s1 h1 t cd c2 s2 h2 ws v ->
  forall g tg kg vg, (g < List.length Gs0 + j)%nat -> nth_error Gsf g = Some (tg, kg) -> nth_error Gf g = Some vg ->
  rflat (mem_bytes (s_mem sd)) h1 tg (lslice (s_locals sd) kg (nflat tg)) vg.
Proof.
  intros j d Gs1 c1 G1 s1 h1 t cd c2 s2 h2 ws v Dev g tg kg vg Lg Eg Evg.
  pose proof Dev as Dev'.
  destruct (dev_final _ _ _ _ _ _ _ _ _ _ _ _ _ _ Dev')
    as (LGs1 & LG1 & _ & _ & [more Emore] & [moreG EmoreG] & _ & _ & Mo1 & Fr1 & _).
  destruct Dev as (ds1 & ds2 & code1 & ls3 & code2 & _ & _ & _ & _ & _ & Inv1 & _).
  assert (LG0 : List.length Gs0 = List.length G0) by exact (minv_globals_length _ _ _ _ _ _ _ _ _ _ _ Inv0).
  rewrite Emore, nth_error_app1 in Eg by lia. rewrite EmoreG, nth_error_app1 in Evg by lia.
  pose proof Inv1 as (_ & _ & _ & _ & Env & _ & BG & _).
  destruct (menv_nth _ _ _ _ _ _ _ Env Eg) as (vg' & Evg' & Rg). rewrite Evg in Evg'. injection Evg' as <-.
  unfold gloc in Rg. cbn [fst snd] in Rg.
  unfold mbound in BG. rewrite Forall_forall in BG. pose proof (BG _ (nth_error_In _ _ Eg)) as B0. cbn [fst snd] in B0.
  rewrite (lslice_frame _ _ _ _ _ Fr1 B0).
  eapply rflat_mono; [| exact Rg]. destruct Mo1 as [Sb _]. split; [exact Sb | lia].
Qed.

(** ** Where a next table's array comes from *)

(** Table [k]'s array at the end ([pt], [ct]): its carried rows (the
    header's at the end), or born during some definition's run. *)
Definition tout (J : nat -> Prop) (k : nat) (tk : list ty) (pt ct : Z) : Prop :=
  (Z.to_N pt = ldN (mem_bytes (s_mem sd)) (tab_hdr k) /\ ct = ld (mem_bytes (s_mem sd)) (tab_hdr k + 4) 4)
  \/ exists j d Gs1 c1 G1 s1 h1 t cd c2 s2 h2 ws v, J j /\
       dev j d Gs1 c1 G1 s1 h1 t cd c2 s2 h2 ws v /\
       born_in (Z.to_N pt) (cap_hi tk pt ct) h1 h2 (mem_bytes (s_mem s2)) t ws v.

Lemma tout_weaken : forall (J J' : nat -> Prop) k tk pt ct, (forall j, J j -> J' j) -> tout J k tk pt ct -> tout J' k tk pt ct.
Proof.
  intros J J' k tk pt ct H [C | (j & d & Gs1 & c1 & G1 & s1 & h1 & t & cd & c2 & s2 & h2 & ws & v & Jj & R)];
    [left; exact C | right].
  exists j, d, Gs1, c1, G1, s1, h1, t, cd, c2, s2, h2, ws, v. exact (conj (H j Jj) R).
Qed.

Lemma dev_parts : forall j d Gs1 c1 G1 s1 h1 t cd c2 s2 h2 ws v,
  dev j d Gs1 c1 G1 s1 h1 t cd c2 s2 h2 ws v ->
  cexp proved_lib_st db Gs1 [] d c1 = Some (t, cd, c2) /\ ext c2 cE /\
  minv proved_lib_st db M cE Gs1 [] G1 [] (List.length (c_locals c1)) h1 s1 /\
  seq (step M (exec F M)) cd s1 [] = ONormal s2 (rev ws) /\
  grown (List.length (c_locals c1)) h1 s1 h2 s2 /\ geval G1 [] d = Some v /\
  rflat (mem_bytes (s_mem s2)) h2 t ws v /\ grown (List.length (c_locals c0)) h0 s0 h1 s1.
Proof.
  intros j d Gs1 c1 G1 s1 h1 t cd c2 s2 h2 ws v
    (ds1 & ds2 & code1 & ls3 & code2 & Eds & Lj & E1 & R1 & RD1 & Inv1 & Gr1 & Ed & X2 & R2 & Ty2 & Gr2 &
     Ev & Rv & T3 & F3 & S3 & E2 & R3).
  auto 10.
Qed.

(** A global before definition [j]: its slot at [j]'s start is its slot at the end. *)
Lemma dev_slot : forall j d Gs1 c1 G1 s1 h1 t cd c2 s2 h2 ws v,
  dev j d Gs1 c1 G1 s1 h1 t cd c2 s2 h2 ws v ->
  forall g tg kg, nth_error Gs1 g = Some (tg, kg) ->
  lslice (s_locals s1) kg (nflat tg) = lslice (s_locals sd) kg (nflat tg).
Proof.
  intros j d Gs1 c1 G1 s1 h1 t cd c2 s2 h2 ws v Dev g tg kg Eg.
  destruct (dev_final _ _ _ _ _ _ _ _ _ _ _ _ _ _ Dev) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Fr1 & _).
  destruct (dev_parts _ _ _ _ _ _ _ _ _ _ _ _ _ _ Dev) as (_ & _ & Inv1 & _).
  pose proof Inv1 as (_ & _ & _ & _ & _ & _ & BG & _).
  unfold mbound in BG. rewrite Forall_forall in BG. pose proof (BG _ (nth_error_In _ _ Eg)) as B0. cbn [fst snd] in B0.
  symmetry. exact (lslice_frame _ _ _ _ _ Fr1 B0).
Qed.

Lemma dev_mem1 : forall j d Gs1 c1 G1 s1 h1 t cd c2 s2 h2 ws v,
  dev j d Gs1 c1 G1 s1 h1 t cd c2 s2 h2 ws v ->
  forall x, x < h1 -> mem_bytes (s_mem s1) x = mem_bytes (s_mem sd) x.
Proof.
  intros j d Gs1 c1 G1 s1 h1 t cd c2 s2 h2 ws v Dev x Hx.
  destruct (dev_final _ _ _ _ _ _ _ _ _ _ _ _ _ _ Dev) as (_ & _ & _ & _ & _ & _ & _ & _ & [Sb _] & _).
  symmetry. exact (Sb x Hx).
Qed.

Lemma dev_mem2 : forall j d Gs1 c1 G1 s1 h1 t cd c2 s2 h2 ws v,
  dev j d Gs1 c1 G1 s1 h1 t cd c2 s2 h2 ws v ->
  forall x, x < h2 -> mem_bytes (s_mem s2) x = mem_bytes (s_mem sd) x.
Proof.
  intros j d Gs1 c1 G1 s1 h1 t cd c2 s2 h2 ws v Dev x Hx.
  destruct (dev_final _ _ _ _ _ _ _ _ _ _ _ _ _ _ Dev) as (_ & _ & _ & _ & _ & _ & _ & [Sb _] & _).
  symmetry. exact (Sb x Hx).
Qed.

(** Global [g] of [Gs0]: its type in any definition's globals. *)
Lemma dev_gs0 : forall j d Gs1 c1 G1 s1 h1 t cd c2 s2 h2 ws v,
  dev j d Gs1 c1 G1 s1 h1 t cd c2 s2 h2 ws v ->
  forall g, (g < List.length Gs0)%nat -> nth_error Gs1 g = nth_error Gs0 g.
Proof.
  intros j d Gs1 c1 G1 s1 h1 t cd c2 s2 h2 ws v
    (ds1 & ds2 & code1 & ls3 & code2 & Eds & Lj & E1 & _) g Hg.
  destruct (cdefs_prefix _ _ _ _ _ _ _ _ E1) as [more ->]. rewrite nth_error_app1 by lia. reflexivity.
Qed.

(** Global [g] before definition [j]: its type there is its type at the end. *)
Lemma dev_gsf : forall j d Gs1 c1 G1 s1 h1 t cd c2 s2 h2 ws v,
  dev j d Gs1 c1 G1 s1 h1 t cd c2 s2 h2 ws v ->
  forall g, (g < List.length Gs0 + j)%nat -> nth_error Gs1 g = nth_error Gsf g.
Proof.
  intros j d Gs1 c1 G1 s1 h1 t cd c2 s2 h2 ws v Dev g Hg.
  destruct (dev_final _ _ _ _ _ _ _ _ _ _ _ _ _ _ Dev) as (LGs1 & _ & _ & _ & [more ->] & _).
  rewrite nth_error_app1 by lia. reflexivity.
Qed.

(** A table pipeline's words over a carried table: born, or its header's. *)
Theorem enc_tout : forall T tk kT dT gk gsk kk k pt ct,
  (List.length Gs0 <= T)%nat -> nth_error ds (T - List.length Gs0) = Some dT -> tsf gsk dT -> Forall (fun g => g = gk) gsk ->
  (gk < List.length Gs0)%nat -> nth_error Gs0 gk = Some (YRef (tab_ty tk), kk) ->
  nth_error (s_locals s0) kk = Some (V32 (Z.of_N (tab_hdr k))) -> tab_hdr k + 16 <= h0 ->
  forallb flat_col tk = true ->
  nth_error Gsf T = Some (YA (tab_ty tk), kT) -> lslice (s_locals sd) kT 2 = [V32 pt; V32 ct] ->
  tout (fun j => (List.length Gs0 + j)%nat = T) k tk pt ct.
Proof.
  intros T tk kT dT gk gsk kk k pt ct LT EdT Pt AllK Lgk Egk Slot Hdr Fl ET WT.
  set (jT := (T - List.length Gs0)%nat) in *.
  destruct (dev_exists jT dT EdT) as (Gs1 & c1 & G1 & s1 & h1 & t & cd & c2 & s2 & h2 & ws & v & Dev).
  pose proof (dev_final _ _ _ _ _ _ _ _ _ _ _ _ _ _ Dev) as (LGs1 & _ & EGs & _ & _ & _ & Ws & _ & _ & _ & _ & L01 & _).
  replace (List.length Gs0 + jT)%nat with T in EGs by (unfold jT; lia).
  rewrite ET in EGs. injection EGs as <- EkT. subst kT.
  change (nflat (YA (tab_ty tk))) with 2%nat in Ws. rewrite WT in Ws. subst ws.
  destruct (dev_parts _ _ _ _ _ _ _ _ _ _ _ _ _ _ Dev) as (Comp1 & X2 & Inv1 & Run1 & Gr1 & Ev & Rv & Gr01).
  rewrite Forall_forall in AllK.
  assert (Ty : gtyped Gs1 (map ty_gty tk) gsk).
  { intros g Hg. rewrite (AllK g Hg). exists (YRef (tab_ty tk)), kk. rewrite (dev_gs0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ Dev gk Lgk).
    split; [exact Egk | right; reflexivity]. }
  destruct (tsf_prov db gsk dT Pt Gs1 [] c1 (map ty_gty tk) (YA (tab_ty tk)) cd c2 M F cE G1 [] s1 [] h1 s2
    (rev [V32 pt; V32 ct]) (tab_ty_flat_cols' _ Fl) Ty Comp1 X2 Inv1 Run1)
    as (hp' & v' & ws' & Gr' & St' & Ev' & Rv' & TP).
  rewrite app_nil_r in St'. apply (f_equal (@rev val)) in St'. rewrite !rev_involutive in St'. subst ws'.
  rewrite Ev in Ev'. injection Ev' as <-.
  assert (Eh : hp' = h2) by (eapply GirWasmFootSim.arena_top; [exact (proj1 (proj2 (proj2 Gr'))) | exact (proj1 (proj2 (proj2 Gr1)))]).
  subst hp'.
  cbn [tprov tab_ty] in TP.
  destruct TP as [Born | (g & Hg & [(t' & k' & Eg & Ew) | (te & k' & p & Eg & Ep & Ew)])];
    [| rewrite (AllK g Hg) in Eg; clear Hg g | rewrite (AllK g Hg) in Eg; clear Hg g].
  - right. exists jT, dT, Gs1, c1, G1, s1, h1, (YA (tab_ty tk)), cd, c2, s2, h2, [V32 pt; V32 ct], v.
    split; [unfold jT; lia |]. split; [exact Dev |].
    exact (born_in_vector _ _ _ _ _ _ _ (tab_ty_flat_cols' _ Fl) Born Rv).
  - rewrite (dev_gs0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ Dev gk Lgk), Egk in Eg. injection Eg as <- <-.
    change (nflat (YRef (tab_ty tk))) with 1%nat in Ew.
    assert (L : List.length [V32 pt; V32 ct] = List.length (lslice (s_locals s1) kk 1)) by (rewrite Ew; reflexivity).
    unfold lslice in L. rewrite length_firstn in L. cbn [List.length] in L.
    pose proof (Nat.le_min_l 1 (List.length (skipn kk (s_locals s1)))). lia.
  - rewrite (dev_gs0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ Dev gk Lgk), Egk in Eg. injection Eg as _ <-.
    (* the carried global's slot: its header *)
    pose proof Inv0 as (_ & _ & _ & _ & _ & _ & BG0 & _).
    unfold mbound in BG0. rewrite Forall_forall in BG0. pose proof (BG0 _ (nth_error_In _ _ Egk)) as B0. cbn [fst snd] in B0.
    change (nflat (YRef (tab_ty tk))) with 1%nat in B0.
    destruct Gr01 as (Fr01 & _ & _ & [_ Le01]).
    rewrite (lslice_frame _ _ _ _ _ Fr01 B0), (lslice_one _ _ _ Slot) in Ep. injection Ep as <-.
    rewrite N2Z.id in Ew. injection Ew as Ept Ect.
    left. split.
    + rewrite Ept. unfold ldN. f_equal. apply ld_ext. intros x Hx.
      apply (dev_mem1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ Dev). lia.
    + rewrite Ect. apply ld_ext. intros x Hx. apply (dev_mem1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ Dev). lia.
Qed.

Lemma rec_field0_bound : forall m lim te ts p v, rflat m lim (YT (YA te :: ts)) [V32 p] v -> Z.to_N p + 8 <= lim.
Proof.
  intros m lim te ts p v R. destruct (rflat_rec _ _ _ _ _ R) as (p' & l & Ew & _ & _ & Fl).
  injection Ew as <-. destruct l as [|x l]; cbn [flds] in Fl; [contradiction |].
  destruct Fl as [Rx _]. replace (up (galign (YA te)) 0) with 0 in Rx by reflexivity.
  rewrite N.add_0_r in Rx. destruct x; cbn [rmem] in Rx; try contradiction; destruct Rx as [Ib _]; unfold inb in Ib; lia.
Qed.

(** XNil compiles to the empty list. *)
Lemma cexp_nil : forall L db Gs Rs c, cexp L db Gs Rs XNil c = Some (YL YBot, [IConst I32 0], c).
Proof. reflexivity. Qed.

(** A state relation's next table (genw's [skip_next]): the projection of
    a skip tuple, whose kept side is the view of the carried table and
    whose computed side is [cgk_one]'s, a table pipeline over the encoded
    table (the carried one, merged with the inputs) or a head of rules. *)
Theorem state_tout : forall ji jb jc jn n3 gd dsi dN ad dl gk kk k tk li pt ct T kT dT gsT gsk,
  nth_error ds ji = Some (XProj n3 0 (XGlob (List.length Gs0 + jb))) -> (jb < ji)%nat ->
  nth_error ds jb = Some (XIf (XGlob gd) (glets dsi (XTup [XGlob (List.length Gs0 + jb + jn); ad; dl]))
                                 (XTup [XGlob (List.length Gs0 + jc); XNil; XNil])) ->
  (jc < jb)%nat -> nth_error ds jc = Some (view gk) ->
  nth_error dsi jn = Some dN ->
  ((tsf gsT dN /\ Forall (fun g => g = T) gsT /\ (List.length Gs0 <= T < List.length Gs0 + jb)%nat /\
      nth_error Gsf T = Some (YA (tab_ty tk), kT) /\ nth_error ds (T - List.length Gs0) = Some dT /\ tsf gsk dT /\ Forall (fun g => g = gk) gsk) \/
   (exists C rs h, cg_head C rs h XNil = Some dN)) ->
  (gk < List.length Gs0)%nat -> nth_error Gs0 gk = Some (YRef (tab_ty tk), kk) ->
  nth_error (s_locals s0) kk = Some (V32 (Z.of_N (tab_hdr k))) -> tab_hdr k + 16 <= h0 ->
  forallb flat_col tk = true ->
  nth_error Gsf (List.length Gs0 + ji) = Some (YA (tab_ty tk), li) -> lslice (s_locals sd) li 2 = [V32 pt; V32 ct] ->
  tout (fun j => j = jb \/ (List.length Gs0 + j)%nat = T) k tk pt ct.
Proof.
  intros ji jb jc jn n3 gd dsi dN ad dl gk kk k tk li pt ct T kT dT gsT gsk Ei Lbi Eb Lcb Ec EdN HdN Lgk Egk Slot Hdr Fl Eti Wi.
  assert (LG0 : List.length Gs0 = List.length G0) by exact (minv_globals_length _ _ _ _ _ _ _ _ _ _ _ Inv0).
  (* the projection *)
  destruct (dev_exists ji _ Ei) as (Gs1i & c1i & G1i & s1i & h1i & ti & cdi & c2i & s2i & h2i & wsi & vi & Devi).
  pose proof (dev_final _ _ _ _ _ _ _ _ _ _ _ _ _ _ Devi) as (LGsi & _ & EGsi & _ & _ & _ & Wsi & _).
  rewrite Eti in EGsi. injection EGsi as <- Eli. subst li.
  change (nflat (YA (tab_ty tk))) with 2%nat in Wsi. rewrite Wi in Wsi. subst wsi.
  destruct (dev_parts _ _ _ _ _ _ _ _ _ _ _ _ _ _ Devi) as (Compi & X2i & Inv1i & Runi & Gr1i & Evi & Rvi & _).
  destruct (proj_glob_inv _ _ _ _ _ _ _ _ (YA (tab_ty tk)) _ _ ltac:(discriminate) Compi) as (tsb & kb & Ebi & Etsb).
  destruct (proj_glob_run _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ebi Compi X2i Inv1i Runi)
    as (prec & off & Sprec & _ & Eoff & _ & Wd).
  destruct tsb as [|t0 tsb']; [discriminate |]. cbn [nth_error] in Etsb. injection Etsb as ->.
  cbn [offsets] in Eoff. injection Eoff as <-. replace (up (galign (YA (tab_ty tk))) 0) with 0 in Wd by reflexivity.
  rewrite app_nil_r in Wd. apply (f_equal (@rev val)) in Wd. rewrite !rev_involutive in Wd.
  injection Wd as Ept Ect. rewrite ?N.add_0_r in Ept. rewrite ?N.add_0_l in Ect.
  (* the skip tuple *)
  destruct (dev_exists jb _ Eb) as (Gs1b & c1b & G1b & s1b & h1b & tb0 & cdb & c2b & s2b & h2b & wsb & vb & Devb).
  pose proof (dev_final _ _ _ _ _ _ _ _ _ _ _ _ _ _ Devb) as (LGsb & _ & EGsb & _ & _ & _ & Wsb & _).
  rewrite (dev_gsf _ _ _ _ _ _ _ _ _ _ _ _ _ _ Devi (List.length Gs0 + jb) ltac:(lia)), EGsb in Ebi. injection Ebi as Etb0 Ekb.
  subst tb0.
  rewrite <- (dev_slot _ _ _ _ _ _ _ _ _ _ _ _ _ _ Devi _ _ _
    ltac:(rewrite (dev_gsf _ _ _ _ _ _ _ _ _ _ _ _ _ _ Devi (List.length Gs0 + jb) ltac:(lia)); exact EGsb)) in Wsb.
  change (nflat (YT (YA (tab_ty tk) :: tsb'))) with 1%nat in Wsb. rewrite Ekb, Sprec in Wsb. subst wsb.
  destruct (dev_parts _ _ _ _ _ _ _ _ _ _ _ _ _ _ Devb) as (Compb & X2b & Inv1b & Runb & Gr1b & Evb & Rvb & Gr0b).
  (* the record's first field, in the final memory *)
  assert (Bnd2 : Z.to_N prec + 8 <= h2b) by exact (rec_field0_bound _ _ _ _ _ _ Rvb).
  assert (Bnd1 : Z.to_N prec + 8 <= h1i).
  { pose proof (dev_below _ _ _ _ _ _ _ _ _ _ _ _ _ _ Devi (List.length Gs0 + jb) _ _ _ ltac:(lia) EGsb
      ltac:(destruct (dev_final _ _ _ _ _ _ _ _ _ _ _ _ _ _ Devb) as (_ & _ & _ & Evf & _); rewrite LG0; exact Evf)) as R.
    rewrite <- (dev_slot _ _ _ _ _ _ _ _ _ _ _ _ _ _ Devi _ _ _
      ltac:(rewrite (dev_gsf _ _ _ _ _ _ _ _ _ _ _ _ _ _ Devi (List.length Gs0 + jb) ltac:(lia)); exact EGsb)) in R.
    change (nflat (YT (YA (tab_ty tk) :: tsb'))) with 1%nat in R. rewrite Ekb, Sprec in R.
    exact (rec_field0_bound _ _ _ _ _ _ R). }
  assert (Mi : forall x, Z.to_N prec <= x < Z.to_N prec + 8 ->
    mem_bytes (s_mem s1i) x = mem_bytes (s_mem s2b) x).
  { intros x Hx. rewrite (dev_mem1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ Devi x ltac:(lia)).
    rewrite (dev_mem2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ Devb x ltac:(lia)). reflexivity. }
  assert (Ept' : pt = ld (mem_bytes (s_mem s2b)) (Z.to_N prec) 4).
  { rewrite Ept. apply ld_ext. intros x Hx. apply Mi. lia. }
  assert (Ect' : ct = ld (mem_bytes (s_mem s2b)) (Z.to_N prec + 4) 4).
  { rewrite Ect. apply ld_ext. intros x Hx. apply Mi. lia. }
  clear Ept Ect Mi.
  (* the flag *)
  assert (GoodB : okA (XIf (XGlob gd) (glets dsi (XTup [XGlob (List.length Gs0 + jb + jn); ad; dl]))
                                 (XTup [XGlob (List.length Gs0 + jc); XNil; XNil])) = true).
  { rewrite forallb_forall in Good. exact (Good _ (nth_error_In _ _ Eb)). }
  cbn [okA] in GoodB. apply andb_true_iff in GoodB as [GoodB GoodE]. apply andb_true_iff in GoodB as [_ GoodT].
  change (okA (XTup [XGlob (List.length Gs0 + jc); XNil; XNil]) = true) in GoodE.
  destruct (if_glob_run proved_lib_st proved_lib_st_ok db Gs1b gd _ _ c1b _ cdb c2b GoodT GoodE Compb
    M F G1b s1b h1b cE s2b [V32 prec] X2b Inv1b Runb)
    as (ta & ca & c2' & tb & cb & c3 & bc & Ea & Ee & J & Egd & X3 & Br).
  destruct (sim_all_ok proved_lib_st proved_lib_st_ok db _ GoodT _ _ _ _ _ _ Ea) as [Xa Wa].
  destruct (sim_all_ok proved_lib_st proved_lib_st_ok db _ GoodE _ _ _ _ _ _ Ee) as [Xe We].
  assert (Ext3 : ext c3 cE) by (eapply ext_trans; eassumption).
  assert (Ext2' : ext c2' cE) by (eapply ext_trans; eassumption).
  (* the kept side's type *)
  destruct (dev_exists jc _ Ec) as (Gs1c & c1c & G1c & s1c & h1c & tc & cdc & c2c & s2c & h2c & wsc & vc & Devc).
  pose proof (dev_final _ _ _ _ _ _ _ _ _ _ _ _ _ _ Devc) as (_ & _ & EGsc & EGvc & _ & _ & Wsc & _ & _ & _ & _ & L0c & _).
  destruct (dev_parts _ _ _ _ _ _ _ _ _ _ _ _ _ _ Devc) as (Compc & X2c & Inv1c & Runc & Gr1c & Evc & Rvc & Gr0c).
  destruct (view_run db Gs1c gk (tab_ty tk) kk c1c tc cdc c2c M F cE G1c s1c h1c s2c wsc
    ltac:(rewrite (dev_gs0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ Devc gk Lgk); exact Egk) Compc X2c Inv1c Runc)
    as (-> & _ & pc & Spc & Ewsc).
  assert (Epc : pc = Z.of_N (tab_hdr k)).
  { pose proof Inv0 as (_ & _ & _ & _ & _ & _ & BG0 & _).
    unfold mbound in BG0. rewrite Forall_forall in BG0. pose proof (BG0 _ (nth_error_In _ _ Egk)) as B0. cbn [fst snd] in B0.
    change (nflat (YRef (tab_ty tk))) with 1%nat in B0.
    destruct Gr0c as (Fr0c & _ & _ & _).
    rewrite (lslice_frame _ _ _ _ _ Fr0c B0), (lslice_one _ _ _ Slot) in Spc. injection Spc as <-. reflexivity. }
  subst pc. rewrite N2Z.id in Ewsc.
  destruct Gr0c as (_ & _ & _ & [_ Le0c]).
  assert (Hdrsd : forall x, tab_hdr k <= x < tab_hdr k + 8 -> mem_bytes (s_mem s1c) x = mem_bytes (s_mem sd) x)
    by (intros x Hx; apply (dev_mem1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ Devc); lia).
  assert (Ecg : nth_error Gs1b (List.length Gs0 + jc) = Some (YA (tab_ty tk), List.length (c_locals c2c))).
  { rewrite (dev_gsf _ _ _ _ _ _ _ _ _ _ _ _ _ _ Devb (List.length Gs0 + jc) ltac:(lia)). exact EGsc. }
  assert (L1b2 : (List.length (c_locals c1b) <= List.length (c_locals c2'))%nat) by exact (ext_length _ _ Xa).
  assert (Inv1b' : minv proved_lib_st db M cE Gs1b [] G1b [] (List.length (c_locals c2')) h1b s1b).
  { eapply minv_after; [exact Inv1b | exact L1b2 | exact (minv_types _ _ _ _ _ _ _ _ _ _ _ Inv1b) |].
    apply grown_refl. exact (minv_arena _ _ _ _ _ _ _ _ _ _ _ Inv1b). }
  (* the kept side's compile *)
  pose proof Ee as Ee0.
  rewrite cexp_tup in Ee0. cbn [cexps] in Ee0. rewrite cl_cexp_glob, Ecg in Ee0. cbn beta iota in Ee0.
  cbn [cexp] in Ee0.
  destruct (mk_record [YA (tab_ty tk); YL YBot; YL YBot] c2') as [mk c4] eqn:Emk.
  injection Ee0 as Etb Ecb Ec3. subst tb.
  assert (Ee' : cexp proved_lib_st db Gs1b [] (XTup (XGlob (List.length Gs0 + jc) :: [XNil; XNil])) c2' =
    Some (YT [YA (tab_ty tk); YL YBot; YL YBot], cb, c3)).
  { rewrite cexp_tup. cbn [cexps]. rewrite cl_cexp_glob, Ecg. cbn beta iota. cbn [cexp].
    rewrite Emk. rewrite <- Ecb, <- Ec3. reflexivity. }
  destruct bc.
  - (* computed: cgk_one's definitions, then the tuple *)
    destruct (nth_error_split dsi jn EdN) as (ds1 & ds2 & Edsi & Lds1).
    rewrite Edsi in Ea, GoodT, Evb.
    destruct (glets_okA _ _ GoodT) as [Gdsi Gbody].
    rewrite cexp_glets in Ea.
    destruct (cdefs proved_lib_st db Gs1b (ds1 ++ dN :: ds2) c1b) as [[[Gsx cdx] c1x]|] eqn:Edx; [| discriminate].
    destruct (cexp proved_lib_st db Gsx [] (XTup [XGlob (List.length Gs0 + jb + jn); ad; dl]) c1x)
      as [[[tx cx] cx']|] eqn:Ebx; [| discriminate].
    injection Ea as <- <- <-.
    destruct (cexp_tup_types _ _ _ _ _ _ _ _ _ Ebx) as (tst & codes & c1s & _ & ->).
    assert (Ea2 : cexp proved_lib_st db Gs1b [] (glets (ds1 ++ dN :: ds2) (XTup [XGlob (List.length Gs0 + jb + jn); ad; dl])) c1b
      = Some (YT tst, cdx ++ cx, cx')) by (rewrite cexp_glets, Edx, Ebx; reflexivity).
    assert (NR : forall x, (if true then YT tst else YT [YA (tab_ty tk); YL YBot; YL YBot]) <> YRef x)
      by (intros x E; discriminate E).
    destruct (Br NR) as (s3 & R3 & M3 & G3 & F3 & T3). cbn in R3.
    destruct (glets_split proved_lib_st proved_lib_st_ok proved_lib_st_okR ds1 dN ds2 _ db Gs1b c1b (YT tst) _ _
      M F cE G1b s1b h1b s3 [V32 prec] Gdsi Gbody Ea2 Ext2' Inv1b R3)
      as (Gs1n & code1n & c1n & G1n & s1n & h1n & td & cdn & c2n & s2n & h2n & wsd & vd & Gs' & c1' & cbody & G' & sb & hb &
          E1n & RD1n & Inv1n & Gr1n & Edn & X2n & R2n & Gr2n & Evdn & Rvdn & Ebody & Rbody & RDall & InvB & GrB &
          LGs1n & [m1 Em1] & [m2 Em2] & EGs' & SlotN & MoN & FrN & Birth).
    assert (LGs1b : List.length Gs1b = (List.length Gs0 + jb)%nat).
    { destruct (dev_final _ _ _ _ _ _ _ _ _ _ _ _ _ _ Devb) as (L & _). exact L. }
    assert (EgN : (List.length Gs0 + jb + jn)%nat = List.length Gs1n) by lia.
    rewrite EgN in Ebody, Gbody.
    (* the types: the computed table joins the view's *)
    cbn [GirWasm.jc GirWasm.join] in J.
    destruct (join_list join tst [YA (tab_ty tk); YL YBot; YL YBot]) as [zs|] eqn:Jl; [| discriminate].
    injection J as Ezs.
    assert (Ftst : exists tad tdl, tst = [td; tad; tdl]).
    { rewrite cexp_tup in Ebody. cbn [cexps] in Ebody. rewrite cl_cexp_glob, EGs' in Ebody. cbn beta iota in Ebody.
      destruct (cexp proved_lib_st db Gs' [] ad c1') as [[[tad cad] ca1]|]; [| discriminate].
      destruct (cexp proved_lib_st db Gs' [] dl ca1) as [[[tdl cdl] ca2]|]; [| discriminate].
      cbn [cexps] in Ebody.
      destruct (mk_record [td; tad; tdl] ca2) as [mk2 c5]. injection Ebody as Et _ _.
      exists tad, tdl. symmetry. exact Et. }
    destruct Ftst as (tad & tdl & ->).
    assert (Jtd : join td (YA (tab_ty tk)) = Some (YA (tab_ty tk))).
    { rewrite <- Ezs in *. apply (join_list_nth3 _ _ _ 0 _ _ _ Jl eq_refl eq_refl). rewrite Ezs. reflexivity. }
    assert (NBtd : td <> YBot) by (intros ->; exact (rflat_bot _ _ _ _ Rvdn)).
    destruct td as [| | | | | | |x0|x| | |]; cbn [join] in Jtd; try discriminate; [contradiction |].
    destruct (join x (tab_ty tk)) as [x'|] eqn:Jx; cbn [option_map] in Jtd; [| discriminate].
    injection Jtd as Ex'. subst x'.
    destruct (rflat_YA _ _ _ _ _ Rvdn) as (pN & cN & rowsN & Ewsd & _ & PpN & _). rewrite Ewsd in *. clear Ewsd.
    (* the record's first field: the definition's words *)
    assert (Fb : Forall (fun t => fb_indep t = true) [YA x; tad; tdl]).
    { apply (jc_tup3_fb _ (YA (tab_ty tk)) (YT (YA (tab_ty tk) :: tsb'))).
      - cbn [GirWasm.jc GirWasm.join]. rewrite Jl. rewrite Ezs. reflexivity.
      - intros y Ey. injection Ey as <-. reflexivity. }
    pose proof InvB as (_ & _ & _ & _ & EnvB & _).
    destruct (menv_nth _ _ _ _ _ _ _ EnvB EGs') as (vN & _ & RN). unfold gloc in RN. cbn [fst snd] in RN.
    change (nflat (YA x)) with 2%nat in RN, SlotN. rewrite SlotN in RN.
    assert (Gad : forallb okA [ad; dl] = true).
    { cbn [okA forallb] in Gbody. cbn [forallb]. destruct (okA ad), (okA dl); cbn in Gbody |- *; congruence. }
    destruct (tup_first_run proved_lib_st proved_lib_st_ok db Gs' (List.length Gs1n) x (List.length (c_locals c2n))
      [ad; dl] c1' [YA x; tad; tdl] cbody cx' M F cE G' sb [] s3 (rev [V32 prec]) hb pN cN vN
      Gad EGs' Ebody Fb Ext2' InvB SlotN RN Rbody) as (hp1 & Out & _ & L0 & L4).
    cbn in Out. injection Out as Eprec. subst prec. rewrite N2Z.id in Ept', Ect', Bnd2.
    rewrite M3, L0 in Ept'. rewrite M3, L4 in Ect'. subst pt ct.
    (* the definition's words: born there, or the encoded table's *)
    assert (Fl' : forallb WasmRows.flat_col (map ty_gty tk) = true) by exact (tab_ty_flat_cols' _ Fl).
    assert (BornT : born_in (Z.to_N pN) (cap_hi tk pN cN) h1n h2n (mem_bytes (s_mem s2n)) (YA x) [V32 pN; V32 cN] vd
       \/ ((List.length Gs0 <= T < List.length Gs0 + jb)%nat /\ nth_error Gsf T = Some (YA (tab_ty tk), kT) /\
             nth_error ds (T - List.length Gs0) = Some dT /\ tsf gsk dT /\ Forall (fun g => g = gk) gsk /\
             lslice (s_locals sd) kT 2 = [V32 pN; V32 cN])).
    { destruct HdN as [(PT & AllT & LT & ET & EdT & PdT & AllK) | (C & rs & h & Head)].
      - (* a table pipeline over the encoded table *)
        assert (ETb : nth_error Gs1b T = Some (YA (tab_ty tk), kT))
          by (rewrite (dev_gsf _ _ _ _ _ _ _ _ _ _ _ _ _ _ Devb T ltac:(lia)); exact ET).
        assert (ETn : nth_error Gs1n T = Some (YA (tab_ty tk), kT)) by (rewrite Em1, nth_error_app1 by lia; exact ETb).
        rewrite Forall_forall in AllT.
        assert (TyA : gtypedA Gs1n (map ty_gty tk) gsT) by (intros g Hg; rewrite (AllT g Hg); exists kT; exact ETn).
        destruct (tsf_ty_A _ _ _ PT _ _ _ _ _ _ _ Fl' TyA Edn) as [E | E]; [discriminate E |].
        injection E as Ex. subst x.
        destruct (tsf_prov db gsT dN PT Gs1n [] c1n (map ty_gty tk) (YA (tab_ty tk)) cdn c2n M F cE G1n [] s1n [] h1n s2n
          (rev [V32 pN; V32 cN]) Fl' (gtypedA_gtyped _ _ _ TyA) Edn X2n Inv1n R2n)
          as (hp' & v' & ws' & Gr' & St' & Ev' & Rv' & TP).
        rewrite app_nil_r in St'. apply (f_equal (@rev val)) in St'. rewrite !rev_involutive in St'. subst ws'.
        rewrite Evdn in Ev'. injection Ev' as <-.
        assert (Eh : hp' = h2n) by (eapply GirWasmFootSim.arena_top; [exact (proj1 (proj2 (proj2 Gr'))) | exact (proj1 (proj2 (proj2 Gr2n)))]).
        subst hp'.
        cbn [tprov tab_ty] in TP.
        destruct TP as [Bv | (g & Hg & [(t' & k' & Eg & Ew) | (te & k' & p & Eg & Ep & Ew)])];
          [| rewrite (AllT g Hg) in Eg; clear Hg g | rewrite (AllT g Hg) in Eg; clear Hg g].
        + left. exact (born_in_vector _ _ _ _ _ _ _ Fl' Bv Rvdn).
        + right. rewrite ETn in Eg. injection Eg as <- <-.
          split; [lia |]. split; [exact ET |]. split; [exact EdT |]. split; [exact PdT |]. split; [exact AllK |].
          pose proof Inv1b as (_ & _ & _ & _ & _ & _ & BGb & _).
          unfold mbound in BGb. rewrite Forall_forall in BGb. pose proof (BGb _ (nth_error_In _ _ ETb)) as B0. cbn [fst snd] in B0.
          change (nflat (YA (tab_ty tk))) with 2%nat in B0, Ew.
          destruct Gr1n as (Fr1n & _).
          pose proof (dev_slot _ _ _ _ _ _ _ _ _ _ _ _ _ _ Devb _ _ _ ETb) as Sd. change (nflat (YA (tab_ty tk))) with 2%nat in Sd.
          rewrite <- Sd, <- (lslice_frame _ _ _ _ _ Fr1n B0). exact (eq_sym Ew).
        + rewrite ETn in Eg. discriminate Eg.
      - (* a head of rules *)
        destruct (head_array_type _ _ _ _ _ _ _ _ _ _ _ Head Edn) as (a' & -> & Nb).
        assert (Ea' : a' = map ty_gty tk) by exact (join_nobot_eq _ _ Nb Fl' Jx).
        subst a'.
        destruct (compiled_head_born C rs h dN db Gs1n [] c1n (tab_ty tk) cdn c2n M F cE G1n [] s1n [] h1n s2n
          (rev [V32 pN; V32 cN]) Head ltac:(discriminate) ltac:(intros a0 E0; injection E0 as <-; exact Fl')
          Edn X2n Inv1n R2n) as (_ & hp' & Gr' & rows & p & cnt & Ev' & Stack & Rv' & Bv).
        rewrite app_nil_r in Stack. apply (f_equal (@rev val)) in Stack. rewrite !rev_involutive in Stack.
        injection Stack as <- <-.
        rewrite Evdn in Ev'. injection Ev' as Evd. subst vd.
        assert (Eh : hp' = h2n) by (eapply GirWasmFootSim.arena_top; [exact (proj1 (proj2 (proj2 Gr'))) | exact (proj1 (proj2 (proj2 Gr2n)))]).
        subst hp'.
        left. exact (born_in_vector _ _ _ _ _ _ (GA rows) Fl' Bv Rv'). }
    destruct BornT as [Bn | (LT & ET & EdT & PdT & AllK & WT)];
      [| exact (tout_weaken _ _ _ _ _ _ (fun j E => or_intror E)
                 (enc_tout T tk kT dT gk gsk kk k pN cN ltac:(lia) EdT PdT AllK Lgk Egk Slot Hdr Fl ET WT))].
    (* born during the computed side: the skip tuple's value is fsR against it *)
    right. exists jb, (XIf (XGlob gd) (glets dsi (XTup [XGlob (List.length Gs0 + jb + jn); ad; dl]))
                                 (XTup [XGlob (List.length Gs0 + jc); XNil; XNil])), Gs1b, c1b, G1b, s1b, h1b,
      (YT (YA (tab_ty tk) :: tsb')), cdb, c2b, s2b, h2b, [V32 (Z.of_N hp1)], vb.
    split; [left; reflexivity |].
    split; [exact Devb |].
    assert (Data : outs (Z.to_N pN) (cap_hi tk pN cN) db (N.of_nat (List.length (c_data cE)))).
    { pose proof Inv1n as (_ & _ & _ & [DB _] & _). destruct Bn as (Lo & _).
      intros y Hy1 Hy2. left. lia. }
    assert (Evt : geval G1b [] (glets (ds1 ++ dN :: ds2) (XTup [XGlob (List.length Gs0 + jb + jn); ad; dl])) = Some vb)
      by (rewrite <- (geval_xif_true G1b [] (XGlob gd) _ (XTup [XGlob (List.length Gs0 + jc); XNil; XNil]) Egd); exact Evb).
    destruct (cl_wp_run _ _ _ _ _ _ _ _ (Wa M F G1b [] s1b [] h1b cE Ext2' Inv1b) R3)
      as (_ & hpv & Grv & vv & wsv & Evv & Stv & Rvv).
    rewrite Edsi, Evt in Evv. injection Evv as <-.
    rewrite app_nil_r in Stv. apply (f_equal (@rev val)) in Stv. rewrite !rev_involutive in Stv. subst wsv.
    assert (Ar3 : arena (s_globals s3) (s_mem s3) h2b).
    { rewrite <- G3, <- M3. exact (proj1 (proj2 (proj2 Gr1b))). }
    assert (Eh : hpv = h2b) by (eapply GirWasmFootSim.arena_top; [exact (proj1 (proj2 (proj2 Grv))) | exact Ar3]).
    subst hpv.
    destruct (Birth _ _ Data Bn h2b vb Ar3 Evt Rvv) as [Bb FsR].
    assert (J' : join (YT [YA x; tad; tdl]) (YT [YA (tab_ty tk); YL YBot; YL YBot]) = Some (YT (YA (tab_ty tk) :: tsb'))).
    { cbn [GirWasm.join]. rewrite Jl, Ezs. reflexivity. }
    pose proof (fsR_join _ _ _ _ _ _ _ _ _ J' FsR) as FsR'. rewrite <- M3 in FsR'.
    destruct Gr1n as (_ & _ & _ & [_ Le1n]). destruct Bn as (Lo & _).
    split; [lia |]. split; [exact Bb | exact FsR'].
  - (* kept: the view of the carried table *)
    assert (NR : forall x, (if false then ta else YT [YA (tab_ty tk); YL YBot; YL YBot]) <> YRef x)
      by (intros x E; discriminate E).
    destruct (Br NR) as (s3 & R3 & M3 & G3 & F3 & T3). cbn in R3.
    assert (Sl : lslice (s_locals s1b) (List.length (c_locals c2c)) 2 =
      [V32 (ld (mem_bytes (s_mem s1c)) (tab_hdr k) 4); V32 (ld (mem_bytes (s_mem s1c)) (tab_hdr k + 4) 4)]).
    { change 2%nat with (nflat (YA (tab_ty tk))).
      rewrite (dev_slot _ _ _ _ _ _ _ _ _ _ _ _ _ _ Devb _ _ _ Ecg). change (nflat (YA (tab_ty tk))) with 2%nat.
      rewrite <- Ewsc. exact Wsc. }
    pose proof Inv1b as (_ & _ & _ & _ & Envb & _).
    destruct (menv_nth _ _ _ _ _ _ _ Envb Ecg) as (vc' & _ & Rc). unfold gloc in Rc. cbn [fst snd] in Rc.
    change (nflat (YA (tab_ty tk))) with 2%nat in Rc. rewrite Sl in Rc.
    destruct (tup_first_run proved_lib_st proved_lib_st_ok db Gs1b (List.length Gs0 + jc) (tab_ty tk)
      (List.length (c_locals c2c)) [XNil; XNil] c2' _ cb c3 M F cE G1b s1b [] s3 (rev [V32 prec]) h1b _ _ vc'
      eq_refl Ecg Ee' ltac:(repeat constructor) Ext3 Inv1b' Sl Rc R3) as (hp1 & Out & _ & L0 & L4).
    cbn in Out. injection Out as Eprec. subst prec. rewrite N2Z.id in Ept', Ect'.
    rewrite M3 in Ept', Ect'. rewrite L0 in Ept'. rewrite L4 in Ect'.
    left. split.
    + rewrite Ept'. unfold ldN. f_equal. apply ld_ext. intros x Hx. apply Hdrsd. lia.
    + rewrite Ect'. apply ld_ext. intros x Hx. apply Hdrsd. lia.
Qed.



(** A table made by [PArr] of a list (genw's flags row, an encoded
    relation that is not carried): born during its definition. *)
Theorem parr_list_tout : forall jf e tk lf pt ct k,
  nth_error ds jf = Some (XPrim PArr [e]) ->
  (forall Gs1 c1 t ce ci, (forall g, (g < List.length Gs0 + jf)%nat -> nth_error Gs1 g = nth_error Gsf g) ->
     cexp proved_lib_st db Gs1 [] e c1 = Some (t, ce, ci) -> t = YBot \/ exists u, t = YL u) ->
  forallb flat_col tk = true ->
  nth_error Gsf (List.length Gs0 + jf) = Some (YA (tab_ty tk), lf) -> lslice (s_locals sd) lf 2 = [V32 pt; V32 ct] ->
  tout (fun j => j = jf) k tk pt ct.
Proof.
  intros jf e tk lf pt ct k Ef Te Fl Etf Wf.
  destruct (dev_exists jf _ Ef) as (Gs1 & c1 & G1 & s1 & h1 & t & cd & c2 & s2 & h2 & ws & v & Dev).
  pose proof (dev_final _ _ _ _ _ _ _ _ _ _ _ _ _ _ Dev) as (_ & _ & EGs & _ & _ & _ & Ws & _).
  rewrite Etf in EGs. injection EGs as <- Elf. subst lf.
  change (nflat (YA (tab_ty tk))) with 2%nat in Ws. rewrite Wf in Ws. subst ws.
  destruct (dev_parts _ _ _ _ _ _ _ _ _ _ _ _ _ _ Dev) as (Comp1 & X2 & Inv1 & Run1 & Gr1 & Ev & Rv & _).
  assert (Ge : okA e = true).
  { rewrite forallb_forall in Good. pose proof (Good _ (nth_error_In _ _ Ef)) as G'.
    cbn [okA forallb] in G'. apply andb_true_iff in G' as [_ G']. rewrite andb_true_r in G'. exact G'. }
  pose proof Comp1 as Comp0.
  rewrite cexp_prim_gen in Comp0 by (intros a0 b0 [E _]; discriminate E).
  cbn [cexps] in Comp0.
  destruct (cexp proved_lib_st db Gs1 [] e c1) as [[[te ce] ci]|] eqn:Ee; [| discriminate].
  cbn beta iota in Comp0. unfold cprim, cprim0 in Comp0. cbn [reads_tables andb] in Comp0.
  destruct (Te Gs1 c1 te ce ci (dev_gsf _ _ _ _ _ _ _ _ _ _ _ _ _ _ Dev) Ee) as [-> | [u ->]].
  { cbn [existsb gty_eqb orb] in Comp0. discriminate Comp0. }
  cbn [existsb gty_eqb orb] in Comp0. unfold lib_call in Comp0.
  destruct (pl_inst proved_lib_st PArr [YL u]) as [[rt f]|] eqn:Inst; [| discriminate].
  rewrite (parr_list_inst _ _ _ Inst) in Comp0. injection Comp0 as Eu _ _. subst u.
  assert (Fl' : forallb WasmRows.flat_col (map ty_gty tk) = true) by exact (tab_ty_flat_cols' _ Fl).
  destruct (arrl_born db e Gs1 [] c1 (map ty_gty tk) ce ci cd c2 M F cE G1 [] s1 [] h1 s2 (rev [V32 pt; V32 ct])
    Ge Fl' Ee Comp1 X2 Inv1 Run1) as (hp' & v' & ws' & Gr' & St' & Ev' & Rv' & Bv).
  rewrite app_nil_r in St'. apply (f_equal (@rev val)) in St'. rewrite !rev_involutive in St'. subst ws'.
  rewrite Ev in Ev'. injection Ev' as <-.
  assert (Eh : hp' = h2) by (eapply GirWasmFootSim.arena_top; [exact (proj1 (proj2 (proj2 Gr'))) | exact (proj1 (proj2 (proj2 Gr1)))]).
  subst hp'.
  right. exists jf, (XPrim PArr [e]), Gs1, c1, G1, s1, h1, (YA (tab_ty tk)), cd, c2, s2, h2, [V32 pt; V32 ct], v.
  split; [reflexivity |]. split; [exact Dev |]. exact (born_in_vector _ _ _ _ _ _ _ Fl' Bv Rv).
Qed.

(** From where table [k]'s array comes from to its footprint at the end. *)
Theorem tout_fpreR : forall J k tk pt ct, tout J k tk pt ct ->
  ((Z.to_N pt = ldN (mem_bytes (s_mem sd)) (tab_hdr k) /\ ct = ld (mem_bytes (s_mem sd)) (tab_hdr k + 4) 4) ->
     fpreR (Z.to_N pt) (cap_hi tk pt ct) proved_lib_st db M cE Gs0 [] G0 [] (List.length (c_locals c0)) h0 s0) ->
  ((Z.to_N pt = ldN (mem_bytes (s_mem sd)) (tab_hdr k) /\ ct = ld (mem_bytes (s_mem sd)) (tab_hdr k + 4) 4) \/
   h0 <= Z.to_N pt) /\
  fpreR (Z.to_N pt) (cap_hi tk pt ct) proved_lib_st db M cE Gsf [] Gf [] (List.length (c_locals cf)) hd sd.
Proof.
  intros J k tk pt ct [Car | (j & d & Gs1 & c1 & G1 & s1 & h1 & t & cd & c2 & s2 & h2 & ws & v & _ & Dev & Born)] Start.
  - split; [left; exact Car |]. exact (defs_fpreR_after _ _ (Start Car)).
  - destruct (dev_parts _ _ _ _ _ _ _ _ _ _ _ _ _ _ Dev) as (_ & _ & Inv1 & _ & _ & _ & _ & Gr01).
    pose proof Inv1 as (_ & _ & _ & [DB _] & _).
    destruct Gr01 as (_ & _ & _ & [_ L01]). destruct Born as (Lo & Hi & Fs).
    split; [right; lia |].
    apply (dev_birth _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Dev).
    + intros y Hy1 Hy2. left. lia.
    + split; [exact Lo |]. split; [exact Hi | exact Fs].
Qed.

(** A cached head's next table (genw's [skip_stratum] over [cg_heads]):
    a projection of the skip tuple, whose kept side is a record of views
    of the carried tables and whose computed side a record of the heads'
    definitions, each a table pipeline over the head's table before. *)
Theorem heads_tout : forall (Jt : nat -> Prop) ji jb jc jn nh idx gd dsi dN Ts Cs gk kk k tk li pt ct T kT,
  nth_error ds ji = Some (XProj nh idx (XGlob (List.length Gs0 + jb))) -> (jb < ji)%nat ->
  nth_error ds jb = Some (XIf (XGlob gd) (glets dsi (XTup (map XGlob Ts))) (XTup (map XGlob Cs))) ->
  nth_error Ts idx = Some (List.length Gs0 + jb + jn)%nat -> nth_error Cs idx = Some (List.length Gs0 + jc)%nat ->
  (forall g, In g Cs -> (g < List.length Gs0 + jb)%nat /\ exists te kg, nth_error Gsf g = Some (YA te, kg)) ->
  (jc < jb)%nat -> nth_error ds jc = Some (view gk) ->
  nth_error dsi jn = Some dN ->
  tsf [T] dN -> (List.length Gs0 <= T < List.length Gs0 + jb)%nat -> nth_error Gsf T = Some (YA (tab_ty tk), kT) ->
  (forall p c, lslice (s_locals sd) kT 2 = [V32 p; V32 c] -> tout Jt k tk p c) ->
  (gk < List.length Gs0)%nat -> nth_error Gs0 gk = Some (YRef (tab_ty tk), kk) ->
  nth_error (s_locals s0) kk = Some (V32 (Z.of_N (tab_hdr k))) -> tab_hdr k + 16 <= h0 ->
  forallb flat_col tk = true ->
  nth_error Gsf (List.length Gs0 + ji) = Some (YA (tab_ty tk), li) -> lslice (s_locals sd) li 2 = [V32 pt; V32 ct] ->
  tout (fun j => Jt j \/ j = jb) k tk pt ct.
Proof.
  intros Jt ji jb jc jn nh idx gd dsi dN Ts Cs gk kk k tk li pt ct T kT Ei Lbi Eb ETs ECs HCs Lcb Ec EdN PT LT ET HT
    Lgk Egk Slot Hdr Fl Eti Wi.
  assert (LG0 : List.length Gs0 = List.length G0) by exact (minv_globals_length _ _ _ _ _ _ _ _ _ _ _ Inv0).
  (* the projection *)
  destruct (dev_exists ji _ Ei) as (Gs1i & c1i & G1i & s1i & h1i & ti & cdi & c2i & s2i & h2i & wsi & vi & Devi).
  pose proof (dev_final _ _ _ _ _ _ _ _ _ _ _ _ _ _ Devi) as (LGsi & _ & EGsi & _ & _ & _ & Wsi & _).
  rewrite Eti in EGsi. injection EGsi as <- Eli. subst li.
  change (nflat (YA (tab_ty tk))) with 2%nat in Wsi. rewrite Wi in Wsi. subst wsi.
  destruct (dev_parts _ _ _ _ _ _ _ _ _ _ _ _ _ _ Devi) as (Compi & X2i & Inv1i & Runi & Gr1i & Evi & Rvi & _).
  destruct (proj_glob_inv _ _ _ _ _ _ _ _ (YA (tab_ty tk)) _ _ ltac:(discriminate) Compi) as (tsb & kb & Ebi & Etsb).
  destruct (proj_glob_run _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ebi Compi X2i Inv1i Runi)
    as (prec & off & Sprec & _ & Eoff & _ & Wd).
  rewrite app_nil_r in Wd. apply (f_equal (@rev val)) in Wd. rewrite !rev_involutive in Wd.
  injection Wd as Ept Ect.
  (* the skip tuple *)
  destruct (dev_exists jb _ Eb) as (Gs1b & c1b & G1b & s1b & h1b & tb0 & cdb & c2b & s2b & h2b & wsb & vb & Devb).
  pose proof (dev_final _ _ _ _ _ _ _ _ _ _ _ _ _ _ Devb) as (LGsb & _ & EGsb & EGvb & _ & _ & Wsb & _).
  rewrite (dev_gsf _ _ _ _ _ _ _ _ _ _ _ _ _ _ Devi (List.length Gs0 + jb) ltac:(lia)), EGsb in Ebi.
  injection Ebi as Etb0 Ekb. subst tb0.
  assert (EGsbi : nth_error Gs1i (List.length Gs0 + jb) = Some (YT tsb, List.length (c_locals c2b)))
    by (rewrite (dev_gsf _ _ _ _ _ _ _ _ _ _ _ _ _ _ Devi (List.length Gs0 + jb) ltac:(lia)); exact EGsb).
  rewrite <- (dev_slot _ _ _ _ _ _ _ _ _ _ _ _ _ _ Devi _ _ _ EGsbi) in Wsb.
  change (nflat (YT tsb)) with 1%nat in Wsb. rewrite Ekb, Sprec in Wsb. subst wsb.
  destruct (dev_parts _ _ _ _ _ _ _ _ _ _ _ _ _ _ Devb) as (Compb & X2b & Inv1b & Runb & Gr1b & Evb & Rvb & Gr0b).
  (* the record's field, in the final memory *)
  assert (Bnd2 : Z.to_N prec + off + 8 <= h2b) by exact (rec_field_bound _ _ _ _ _ _ _ _ Rvb Etsb Eoff).
  assert (Bnd1 : Z.to_N prec + off + 8 <= h1i).
  { pose proof (dev_below _ _ _ _ _ _ _ _ _ _ _ _ _ _ Devi (List.length Gs0 + jb) _ _ _ ltac:(lia) EGsb
      ltac:(rewrite LG0; exact EGvb)) as R.
    rewrite <- (dev_slot _ _ _ _ _ _ _ _ _ _ _ _ _ _ Devi _ _ _ EGsbi) in R.
    change (nflat (YT tsb)) with 1%nat in R. rewrite Ekb, Sprec in R.
    exact (rec_field_bound _ _ _ _ _ _ _ _ R Etsb Eoff). }
  assert (Mi : forall x, Z.to_N prec + off <= x < Z.to_N prec + off + 8 ->
    mem_bytes (s_mem s1i) x = mem_bytes (s_mem s2b) x).
  { intros x Hx. rewrite (dev_mem1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ Devi x ltac:(lia)).
    rewrite (dev_mem2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ Devb x ltac:(lia)). reflexivity. }
  assert (Ept' : pt = ld (mem_bytes (s_mem s2b)) (Z.to_N prec + off) 4).
  { rewrite Ept. apply ld_ext. intros x Hx. apply Mi. lia. }
  assert (Ect' : ct = ld (mem_bytes (s_mem s2b)) (Z.to_N prec + off + 4) 4).
  { rewrite Ect, N.add_assoc. apply ld_ext. intros x Hx. apply Mi. lia. }
  clear Ept Ect Mi.
  (* the flag *)
  assert (GoodB : okA (XIf (XGlob gd) (glets dsi (XTup (map XGlob Ts))) (XTup (map XGlob Cs))) = true).
  { rewrite forallb_forall in Good. exact (Good _ (nth_error_In _ _ Eb)). }
  cbn [okA] in GoodB. apply andb_true_iff in GoodB as [GoodB GoodE]. apply andb_true_iff in GoodB as [_ GoodT].
  change (okA (XTup (map XGlob Cs)) = true) in GoodE.
  destruct (if_glob_run proved_lib_st proved_lib_st_ok db Gs1b gd _ _ c1b _ cdb c2b GoodT GoodE Compb
    M F G1b s1b h1b cE s2b [V32 prec] X2b Inv1b Runb)
    as (ta & ca & c2' & tb & cb & c3 & bc & Ea & Ee & J & Egd & X3 & Br).
  destruct (sim_all_ok proved_lib_st proved_lib_st_ok db _ GoodT _ _ _ _ _ _ Ea) as [Xa Wa].
  destruct (sim_all_ok proved_lib_st proved_lib_st_ok db _ GoodE _ _ _ _ _ _ Ee) as [Xe We].
  assert (Ext3 : ext c3 cE) by (eapply ext_trans; eassumption).
  assert (Ext2' : ext c2' cE) by (eapply ext_trans; eassumption).
  (* the kept side: views, arrays *)
  destruct (cexp_tup_types _ _ _ _ _ _ _ _ _ Ee) as (tse & codese & c1e & Etse & ->).
  destruct (cexps_globs _ _ _ _ _ _ _ _ _ Etse) as (_ & Ltse & kkse & Lkkse & Fkse & _).
  assert (TseA : forall d t, nth_error tse d = Some t -> exists te, t = YA te).
  { intros d t Et. destruct (nth_error Cs d) as [g|] eqn:Eg;
      [| apply nth_error_None in Eg; apply nth_error_Some_length' in Et; lia].
    destruct (nth_error kkse d) as [kd|] eqn:Ekd; [| apply nth_error_None in Ekd; apply nth_error_Some_length' in Et; lia].
    pose proof (cl_Forall2_nth _ _ _ _ _ _ Fkse Eg (nth_error_combine' tse kkse d t kd Et Ekd)) as Gg. cbv beta in Gg.
    destruct (HCs g (nth_error_In _ _ Eg)) as (Lg & te & kg & Eg').
    rewrite (dev_gsf _ _ _ _ _ _ _ _ _ _ _ _ _ _ Devb g Lg), Eg' in Gg. injection Gg as <- _. eauto. }
  (* the computed side's type: a record *)
  pose proof Ea as Ea0. rewrite cexp_glets in Ea0.
  destruct (cdefs proved_lib_st db Gs1b dsi c1b) as [[[Gsx cdx] c1x]|] eqn:Edx; [| discriminate].
  destruct (cexp proved_lib_st db Gsx [] (XTup (map XGlob Ts)) c1x) as [[[tx cx] cx']|] eqn:Ebx; [| discriminate].
  injection Ea0 as Etx _ _. subst tx.
  destruct (cexp_tup_types _ _ _ _ _ _ _ _ _ Ebx) as (tst & codest & c1t & Etst & ->).
  (* the joined record: arrays, at each side's offsets *)
  cbn [GirWasm.jc GirWasm.join] in J.
  destruct (join_list join tst tse) as [zs|] eqn:Jl; [| discriminate].
  injection J as Ezs. subst zs.
  pose proof (join_list_length _ _ _ Jl) as Lst. pose proof (join_list_length_z _ _ _ Jl) as Lsb.
  assert (TsbA : Forall (fun t => exists te, t = YA te) tsb).
  { apply Forall_forall. intros t Ht. apply In_nth_error in Ht as [d Ed].
    destruct (join_list_nth_r _ _ _ _ _ Jl Ed) as (x & y & _ & Ey & Jxy).
    destruct (TseA _ _ Ey) as [te ->]. exact (join_ya_r _ _ _ Jxy). }
  assert (TseA' : Forall (fun t => exists te, t = YA te) tse).
  { apply Forall_forall. intros t Ht. apply In_nth_error in Ht as [d Ed]. exact (TseA _ _ Ed). }
  assert (TstA : forall d x, nth_error tst d = Some x -> x = YBot \/ exists w, x = YA w).
  { intros d x Ex. destruct (nth_error tse d) as [y|] eqn:Ey; [| apply nth_error_None in Ey; apply nth_error_Some_length' in Ex; lia].
    destruct (TseA _ _ Ey) as [te ->].
    destruct (join_list_nth3' _ _ _ _ _ _ Jl Ex Ey) as [z Jz]. exact (join_ya_l _ _ _ Jz). }
  (* the kept side's view: the carried table's header *)
  destruct (dev_exists jc _ Ec) as (Gs1c & c1c & G1c & s1c & h1c & tc & cdc & c2c & s2c & h2c & wsc & vc & Devc).
  pose proof (dev_final _ _ _ _ _ _ _ _ _ _ _ _ _ _ Devc) as (_ & _ & EGsc & _ & _ & _ & Wsc & _).
  destruct (dev_parts _ _ _ _ _ _ _ _ _ _ _ _ _ _ Devc) as (Compc & X2c & Inv1c & Runc & Gr1c & Evc & Rvc & Gr0c).
  destruct (view_run db Gs1c gk (tab_ty tk) kk c1c tc cdc c2c M F cE G1c s1c h1c s2c wsc
    ltac:(rewrite (dev_gs0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ Devc gk Lgk); exact Egk) Compc X2c Inv1c Runc)
    as (-> & _ & pc & Spc & Ewsc).
  assert (Epc : pc = Z.of_N (tab_hdr k)).
  { pose proof Inv0 as (_ & _ & _ & _ & _ & _ & BG0 & _).
    unfold mbound in BG0. rewrite Forall_forall in BG0. pose proof (BG0 _ (nth_error_In _ _ Egk)) as B0. cbn [fst snd] in B0.
    change (nflat (YRef (tab_ty tk))) with 1%nat in B0.
    destruct Gr0c as (Fr0c & _ & _ & _).
    rewrite (lslice_frame _ _ _ _ _ Fr0c B0), (lslice_one _ _ _ Slot) in Spc. injection Spc as <-. reflexivity. }
  subst pc. rewrite N2Z.id in Ewsc.
  destruct Gr0c as (_ & _ & _ & [_ Le0c]).
  assert (Hdrsd : forall x, tab_hdr k <= x < tab_hdr k + 8 -> mem_bytes (s_mem s1c) x = mem_bytes (s_mem sd) x)
    by (intros x Hx; apply (dev_mem1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ Devc); lia).
  assert (Ecg : nth_error Gs1b (List.length Gs0 + jc) = Some (YA (tab_ty tk), List.length (c_locals c2c))).
  { rewrite (dev_gsf _ _ _ _ _ _ _ _ _ _ _ _ _ _ Devb (List.length Gs0 + jc) ltac:(lia)). exact EGsc. }
  assert (L1b2 : (List.length (c_locals c1b) <= List.length (c_locals c2'))%nat) by exact (ext_length _ _ Xa).
  pose proof (minv_mod _ _ _ _ _ _ _ _ _ _ _ Inv1b) as Mod.
  assert (OffT : forall ts1, Forall (fun t => exists te, t = YA te) ts1 -> List.length ts1 = List.length tsb ->
    nth_error (offsets 0 ts1) idx = Some off).
  { intros ts1 A1 L1. rewrite (offsets_ya ts1 tsb 0 A1 TsbA L1). exact Eoff. }
  destruct bc.
  - (* computed: the heads' definitions, then the record of their tables *)
    destruct (nth_error_split dsi jn EdN) as (ds1 & ds2 & Edsi & Lds1).
    assert (Gdsi : forallb okA (ds1 ++ dN :: ds2) = true) by (rewrite <- Edsi; exact (proj1 (glets_okA _ _ GoodT))).
    assert (Gbody : okA (XTup (map XGlob Ts)) = true) by exact (proj2 (glets_okA _ _ GoodT)).
    assert (Ea2 : cexp proved_lib_st db Gs1b [] (glets (ds1 ++ dN :: ds2) (XTup (map XGlob Ts))) c1b = Some (YT tst, ca, c2'))
      by (rewrite <- Edsi; exact Ea).
    assert (NR : forall x, (if true then YT tst else YT tse) <> YRef x) by (intros x E; discriminate E).
    destruct (Br NR) as (s3 & R3 & M3 & G3 & F3 & T3). cbn in R3.
    destruct (glets_split proved_lib_st proved_lib_st_ok proved_lib_st_okR ds1 dN ds2 _ db Gs1b c1b (YT tst) _ _
      M F cE G1b s1b h1b s3 [V32 prec] Gdsi Gbody Ea2 Ext2' Inv1b R3)
      as (Gs1n & code1n & c1n & G1n & s1n & h1n & td & cdn & c2n & s2n & h2n & wsd & vd & Gs' & c1' & cbody & G' & sb & hb &
          E1n & RD1n & Inv1n & Gr1n & Edn & X2n & R2n & Gr2n & Evdn & Rvdn & Ebody & Rbody & RDall & InvB & GrB &
          LGs1n & [m1 Em1] & [m2 Em2] & EGs' & SlotN & MoN & FrN & Birth).
    assert (LGs1b : List.length Gs1b = (List.length Gs0 + jb)%nat).
    { destruct (dev_final _ _ _ _ _ _ _ _ _ _ _ _ _ _ Devb) as (L & _). exact L. }
    assert (EgN : (List.length Gs0 + jb + jn)%nat = List.length Gs1n) by lia.
    rewrite EgN in ETs.
    (* the heads' tables: arrays *)
    destruct (cexp_tup_types _ _ _ _ _ _ _ _ _ Ebody) as (tst2 & codesb & c1b2 & Etst2 & Ett).
    injection Ett as <-.
    destruct (cexps_globs _ _ _ _ _ _ _ _ _ Etst2) as (_ & Ltst & kkst & Lkkst & Fkst & _).
    pose proof InvB as (_ & _ & _ & _ & EnvB & _).
    assert (TsA : forall g, In g Ts -> exists te kg, nth_error Gs' g = Some (YA te, kg)).
    { intros g Hg. apply In_nth_error in Hg as [d Ed].
      destruct (nth_error tst d) as [x|] eqn:Ex; [| apply nth_error_None in Ex; apply nth_error_Some_length' in Ed; lia].
      destruct (nth_error kkst d) as [kd|] eqn:Ekd; [| apply nth_error_None in Ekd; apply nth_error_Some_length' in Ed; lia].
      pose proof (cl_Forall2_nth _ _ _ _ _ _ Fkst Ed (nth_error_combine' tst kkst d x kd Ex Ekd)) as Gg. cbv beta in Gg.
      destruct (TstA d x Ex) as [Exb | [w Exw]]; subst x.
      - exfalso. destruct (menv_nth _ _ _ _ _ _ _ EnvB Gg) as (vg & _ & Rg). unfold gloc in Rg. exact (rflat_bot _ _ _ _ Rg).
      - eauto. }
    assert (TstA' : Forall (fun t => exists te, t = YA te) tst).
    { apply Forall_forall. intros t Ht. apply In_nth_error in Ht as [d Ed].
      destruct (nth_error Ts d) as [g|] eqn:Eg; [| apply nth_error_None in Eg; apply nth_error_Some_length' in Ed; lia].
      destruct (nth_error kkst d) as [kd|] eqn:Ekd; [| apply nth_error_None in Ekd; apply nth_error_Some_length' in Ed; lia].
      pose proof (cl_Forall2_nth _ _ _ _ _ _ Fkst Eg (nth_error_combine' tst kkst d t kd Ed Ekd)) as Gg. cbv beta in Gg.
      destruct (TsA g (nth_error_In _ _ Eg)) as (te & kg & Eg'). rewrite Gg in Eg'. injection Eg' as -> _. eauto. }
    destruct (glob_record_ready _ _ _ _ _ _ _ _ _ Ts InvB TsA) as (kl & ptr & cnt & vals & Glob).
    destruct (tup_globs_run proved_lib_st db Gs' Ts c1' tst cbody c2' M F cE sb [] s3 (rev [V32 prec]) hb
      kl ptr cnt vals Ebody Ext2' (mod_ok_alloc _ _ _ Mod) (minv_types _ _ _ _ _ _ _ _ _ _ _ InvB)
      (minv_arena _ _ _ _ _ _ _ _ _ _ _ InvB)
      ltac:(intros d g Ed; destruct (Glob d g Ed) as (te & E1 & E2 & E3 & _); exists te; auto) Rbody)
      as (Out & _ & _ & _ & Fld).
    cbn in Out. injection Out as Eprec. subst prec. rewrite N2Z.id in Ept', Ect', Bnd2.
    destruct (Glob idx _ ETs) as (te & Ete & Sl & Rl & _).
    rewrite EGs' in Ete. injection Ete as -> Ekl.
    destruct (Fld idx _ te ETs ltac:(rewrite EGs', Ekl; reflexivity)) as (off' & _ & Eoff' & L0 & L4).
    rewrite (OffT tst TstA' ltac:(lia)) in Eoff'. injection Eoff' as <-.
    rewrite M3, L0 in Ept'. rewrite M3, L4 in Ect'. subst pt ct.
    rewrite <- Ekl in Sl. change (nflat (YA te)) with 2%nat in SlotN. rewrite SlotN in Sl. clear SlotN. subst wsd.
    set (pN := ptr idx) in *. set (cN := cnt idx) in *.
    (* the head's definition: born there, or the table before *)
    assert (Fl' : forallb WasmRows.flat_col (map ty_gty tk) = true) by exact (tab_ty_flat_cols' _ Fl).
    assert (ETb : nth_error Gs1b T = Some (YA (tab_ty tk), kT))
      by (rewrite (dev_gsf _ _ _ _ _ _ _ _ _ _ _ _ _ _ Devb T ltac:(lia)); exact ET).
    assert (ETn : nth_error Gs1n T = Some (YA (tab_ty tk), kT)) by (rewrite Em1, nth_error_app1 by lia; exact ETb).
    assert (TyA : gtypedA Gs1n (map ty_gty tk) [T]) by (intros g [<- | []]; exists kT; exact ETn).
    destruct (tsf_ty_A _ _ _ PT _ _ _ _ _ _ _ Fl' TyA Edn) as [E | E].
    { discriminate E. }
    injection E as Ete. subst te.
    destruct (tsf_prov db [T] dN PT Gs1n [] c1n (map ty_gty tk) (YA (tab_ty tk)) cdn c2n M F cE G1n [] s1n [] h1n s2n
      (rev [V32 pN; V32 cN]) Fl' (gtypedA_gtyped _ _ _ TyA) Edn X2n Inv1n R2n)
      as (hp' & v' & ws' & Gr' & St' & Ev' & Rv' & TP).
    rewrite app_nil_r in St'. apply (f_equal (@rev val)) in St'. rewrite !rev_involutive in St'. subst ws'.
    rewrite Evdn in Ev'. injection Ev' as <-.
    assert (Eh : hp' = h2n) by (eapply GirWasmFootSim.arena_top; [exact (proj1 (proj2 (proj2 Gr'))) | exact (proj1 (proj2 (proj2 Gr2n)))]).
    subst hp'.
    cbn [tprov tab_ty] in TP.
    destruct TP as [Bv | (g & [<- | []] & [(t' & k' & Eg & Ew) | (te' & k' & p & Eg & Ep & Ew)])].
    + (* born: the skip tuple's value is fsR against it *)
      pose proof (born_in_vector _ _ _ _ _ _ _ Fl' Bv Rvdn) as Bn.
      right. exists jb, (XIf (XGlob gd) (glets dsi (XTup (map XGlob Ts))) (XTup (map XGlob Cs))), Gs1b, c1b, G1b, s1b, h1b,
        (YT tsb), cdb, c2b, s2b, h2b, [V32 (Z.of_N hb)], vb.
      split; [right; reflexivity |]. split; [exact Devb |].
      assert (Data : outs (Z.to_N pN) (cap_hi tk pN cN) db (N.of_nat (List.length (c_data cE)))).
      { pose proof Inv1n as (_ & _ & _ & [DB _] & _). destruct Bn as (Lo & _).
        intros y Hy1 Hy2. left. lia. }
      assert (Evt : geval G1b [] (glets (ds1 ++ dN :: ds2) (XTup (map XGlob Ts))) = Some vb)
        by (rewrite <- Edsi, <- (geval_xif_true G1b [] (XGlob gd) _ (XTup (map XGlob Cs)) Egd); exact Evb).
      destruct (cl_wp_run _ _ _ _ _ _ _ _ (Wa M F G1b [] s1b [] h1b cE Ext2' Inv1b) R3)
        as (_ & hpv & Grv & vv & wsv & Evv & Stv & Rvv).
      rewrite Edsi, Evt in Evv. injection Evv as <-.
      rewrite app_nil_r in Stv. apply (f_equal (@rev val)) in Stv. rewrite !rev_involutive in Stv. subst wsv.
      assert (Ar3 : arena (s_globals s3) (s_mem s3) h2b).
      { rewrite <- G3, <- M3. exact (proj1 (proj2 (proj2 Gr1b))). }
      assert (Eh : hpv = h2b) by (eapply GirWasmFootSim.arena_top; [exact (proj1 (proj2 (proj2 Grv))) | exact Ar3]).
      subst hpv.
      destruct (Birth _ _ Data Bn h2b vb Ar3 Evt Rvv) as [Bb FsR].
      assert (J' : join (YT tst) (YT tse) = Some (YT tsb)) by (cbn [GirWasm.join]; rewrite Jl; reflexivity).
      pose proof (fsR_join _ _ _ _ _ _ _ _ _ J' FsR) as FsR'. rewrite <- M3 in FsR'.
      destruct Gr1n as (_ & _ & _ & [_ Le1n]). destruct Bn as (Lo & _).
      split; [lia |]. split; [exact Bb | exact FsR'].
    + (* the head's table before *)
      rewrite ETn in Eg. injection Eg as <- <-.
      apply (tout_weaken Jt); [intros j0 E0; left; exact E0 |]. apply HT.
      pose proof Inv1b as (_ & _ & _ & _ & _ & _ & BGb & _).
      unfold mbound in BGb. rewrite Forall_forall in BGb. pose proof (BGb _ (nth_error_In _ _ ETb)) as B0. cbn [fst snd] in B0.
      change (nflat (YA (tab_ty tk))) with 2%nat in B0, Ew.
      destruct Gr1n as (Fr1n & _).
      pose proof (dev_slot _ _ _ _ _ _ _ _ _ _ _ _ _ _ Devb _ _ _ ETb) as Sd. change (nflat (YA (tab_ty tk))) with 2%nat in Sd.
      rewrite <- Sd, <- (lslice_frame _ _ _ _ _ Fr1n B0). exact (eq_sym Ew).
    + rewrite ETn in Eg. discriminate Eg.
  - (* kept: the views *)
    assert (NR : forall x, (if false then YT tst else YT tse) <> YRef x) by (intros x E; discriminate E).
    destruct (Br NR) as (s3 & R3 & M3 & G3 & F3 & T3). cbn in R3.
    assert (Inv1b' : minv proved_lib_st db M cE Gs1b [] G1b [] (List.length (c_locals c2')) h1b s1b).
    { eapply minv_after; [exact Inv1b | exact L1b2 | exact (minv_types _ _ _ _ _ _ _ _ _ _ _ Inv1b) |].
      apply grown_refl. exact (minv_arena _ _ _ _ _ _ _ _ _ _ _ Inv1b). }
    destruct (glob_record_ready _ _ _ _ _ _ _ _ _ Cs Inv1b'
      ltac:(intros g Hg; destruct (HCs g Hg) as (Lg & te & kg & Eg);
            exists te, kg; rewrite (dev_gsf _ _ _ _ _ _ _ _ _ _ _ _ _ _ Devb g Lg); exact Eg))
      as (kl & ptr & cnt & vals & Glob).
    destruct (tup_globs_run proved_lib_st db Gs1b Cs c2' tse cb c3 M F cE s1b [] s3 (rev [V32 prec]) h1b
      kl ptr cnt vals Ee Ext3 (mod_ok_alloc _ _ _ Mod) (minv_types _ _ _ _ _ _ _ _ _ _ _ Inv1b)
      (minv_arena _ _ _ _ _ _ _ _ _ _ _ Inv1b)
      ltac:(intros d g Ed; destruct (Glob d g Ed) as (te & E1 & E2 & E3 & _); exists te; auto) R3)
      as (Out & _ & _ & _ & Fld).
    cbn in Out. injection Out as Eprec. subst prec. rewrite N2Z.id in Ept', Ect', Bnd2.
    destruct (Glob idx _ ECs) as (te & Ete & Sl & Rl & _).
    rewrite Ecg in Ete. injection Ete as <- Ekl.
    destruct (Fld idx _ (tab_ty tk) ECs ltac:(rewrite Ecg, Ekl; reflexivity)) as (off' & _ & Eoff' & L0 & L4).
    rewrite (OffT tse TseA' ltac:(lia)) in Eoff'. injection Eoff' as <-.
    rewrite M3, L0 in Ept'. rewrite M3, L4 in Ect'. subst pt ct.
    (* the view's words: the header's *)
    assert (Sl' : lslice (s_locals s1b) (List.length (c_locals c2c)) 2 = wsc).
    { change 2%nat with (nflat (YA (tab_ty tk))).
      rewrite (dev_slot _ _ _ _ _ _ _ _ _ _ _ _ _ _ Devb _ _ _ Ecg). exact Wsc. }
    rewrite <- Ekl, Sl', Ewsc in Sl. injection Sl as Ep Ec'.
    left. split.
    + rewrite <- Ep. unfold ldN. f_equal. apply ld_ext. intros x Hx. apply Hdrsd. lia.
    + rewrite <- Ec'. apply ld_ext. intros x Hx. apply Hdrsd. lia.
Qed.

Theorem skip_proj_tout : forall (Jt : nat -> Prop) ji jb jc nh idx gd dsi Ts Cs gk kk k tk li pt ct T kT,
  nth_error ds ji = Some (XProj nh idx (XGlob (List.length Gs0 + jb))) -> (jb < ji)%nat ->
  nth_error ds jb = Some (XIf (XGlob gd) (glets dsi (XTup (map XGlob Ts))) (XTup (map XGlob Cs))) ->
  nth_error Cs idx = Some (List.length Gs0 + jc)%nat ->
  (forall g, In g Cs -> (g < List.length Gs0 + jb)%nat /\ exists te kg, nth_error Gsf g = Some (YA te, kg)) ->
  (jc < jb)%nat -> nth_error ds jc = Some (view gk) ->
  (List.length Gs0 <= T < List.length Gs0 + jb)%nat -> nth_error Gsf T = Some (YA (tab_ty tk), kT) ->
  (forall p c, lslice (s_locals sd) kT 2 = [V32 p; V32 c] -> tout Jt k tk p c) ->
  (forall c tst ca c2 Gs1 G1 s1 h1 s3 hp3 ws v off,
     List.length Gs1 = (List.length Gs0 + jb)%nat -> (forall g, (g < List.length Gs1)%nat -> nth_error Gs1 g = nth_error Gsf g) ->
     cexp proved_lib_st db Gs1 [] (glets dsi (XTup (map XGlob Ts))) c = Some (YT tst, ca, c2) -> ext c2 cE ->
     minv proved_lib_st db M cE Gs1 [] G1 [] (List.length (c_locals c)) h1 s1 ->
     seq (step M (exec F M)) ca s1 [] = ONormal s3 (rev ws) ->
     arena (s_globals s3) (s_mem s3) hp3 -> geval G1 [] (glets dsi (XTup (map XGlob Ts))) = Some v ->
     rflat (mem_bytes (s_mem s3)) hp3 (YT tst) ws v ->
     nth_error (offsets 0 tst) idx = Some off ->
     Forall (fun t => exists te, t = YA te) tst ->
     (forall tx, nth_error tst idx = Some tx -> join tx (YA (tab_ty tk)) = Some (YA (tab_ty tk))) ->
     fwords (mem_bytes (s_mem s3)) ws off = lslice (s_locals s1) kT 2 \/
     born_in (rlo (fwords (mem_bytes (s_mem s3)) ws off)) (rhi (msize (tab_ty tk)) (fwords (mem_bytes (s_mem s3)) ws off))
       h1 hp3 (mem_bytes (s_mem s3)) (YT tst) ws v) ->
  (gk < List.length Gs0)%nat -> nth_error Gs0 gk = Some (YRef (tab_ty tk), kk) ->
  nth_error (s_locals s0) kk = Some (V32 (Z.of_N (tab_hdr k))) -> tab_hdr k + 16 <= h0 ->
  forallb flat_col tk = true ->
  nth_error Gsf (List.length Gs0 + ji) = Some (YA (tab_ty tk), li) -> lslice (s_locals sd) li 2 = [V32 pt; V32 ct] ->
  tout (fun j => Jt j \/ j = jb) k tk pt ct.
Proof.
  intros Jt ji jb jc nh idx gd dsi Ts Cs gk kk k tk li pt ct T kT Ei Lbi Eb ECs HCs Lcb Ec LT ET HT HThen
    Lgk Egk Slot Hdr Fl Eti Wi.
  assert (LG0 : List.length Gs0 = List.length G0) by exact (minv_globals_length _ _ _ _ _ _ _ _ _ _ _ Inv0).
  (* the projection *)
  destruct (dev_exists ji _ Ei) as (Gs1i & c1i & G1i & s1i & h1i & ti & cdi & c2i & s2i & h2i & wsi & vi & Devi).
  pose proof (dev_final _ _ _ _ _ _ _ _ _ _ _ _ _ _ Devi) as (LGsi & _ & EGsi & _ & _ & _ & Wsi & _).
  rewrite Eti in EGsi. injection EGsi as <- Eli. subst li.
  change (nflat (YA (tab_ty tk))) with 2%nat in Wsi. rewrite Wi in Wsi. subst wsi.
  destruct (dev_parts _ _ _ _ _ _ _ _ _ _ _ _ _ _ Devi) as (Compi & X2i & Inv1i & Runi & Gr1i & Evi & Rvi & _).
  destruct (proj_glob_inv _ _ _ _ _ _ _ _ (YA (tab_ty tk)) _ _ ltac:(discriminate) Compi) as (tsb & kb & Ebi & Etsb).
  destruct (proj_glob_run _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ebi Compi X2i Inv1i Runi)
    as (prec & off & Sprec & _ & Eoff & _ & Wd).
  rewrite app_nil_r in Wd. apply (f_equal (@rev val)) in Wd. rewrite !rev_involutive in Wd.
  injection Wd as Ept Ect.
  (* the skip tuple *)
  destruct (dev_exists jb _ Eb) as (Gs1b & c1b & G1b & s1b & h1b & tb0 & cdb & c2b & s2b & h2b & wsb & vb & Devb).
  pose proof (dev_final _ _ _ _ _ _ _ _ _ _ _ _ _ _ Devb) as (LGsb & _ & EGsb & EGvb & _ & _ & Wsb & _).
  rewrite (dev_gsf _ _ _ _ _ _ _ _ _ _ _ _ _ _ Devi (List.length Gs0 + jb) ltac:(lia)), EGsb in Ebi.
  injection Ebi as Etb0 Ekb. subst tb0.
  assert (EGsbi : nth_error Gs1i (List.length Gs0 + jb) = Some (YT tsb, List.length (c_locals c2b)))
    by (rewrite (dev_gsf _ _ _ _ _ _ _ _ _ _ _ _ _ _ Devi (List.length Gs0 + jb) ltac:(lia)); exact EGsb).
  rewrite <- (dev_slot _ _ _ _ _ _ _ _ _ _ _ _ _ _ Devi _ _ _ EGsbi) in Wsb.
  change (nflat (YT tsb)) with 1%nat in Wsb. rewrite Ekb, Sprec in Wsb. subst wsb.
  destruct (dev_parts _ _ _ _ _ _ _ _ _ _ _ _ _ _ Devb) as (Compb & X2b & Inv1b & Runb & Gr1b & Evb & Rvb & Gr0b).
  (* the record's field, in the final memory *)
  assert (Bnd2 : Z.to_N prec + off + 8 <= h2b) by exact (rec_field_bound _ _ _ _ _ _ _ _ Rvb Etsb Eoff).
  assert (Bnd1 : Z.to_N prec + off + 8 <= h1i).
  { pose proof (dev_below _ _ _ _ _ _ _ _ _ _ _ _ _ _ Devi (List.length Gs0 + jb) _ _ _ ltac:(lia) EGsb
      ltac:(rewrite LG0; exact EGvb)) as R.
    rewrite <- (dev_slot _ _ _ _ _ _ _ _ _ _ _ _ _ _ Devi _ _ _ EGsbi) in R.
    change (nflat (YT tsb)) with 1%nat in R. rewrite Ekb, Sprec in R.
    exact (rec_field_bound _ _ _ _ _ _ _ _ R Etsb Eoff). }
  assert (Mi : forall x, Z.to_N prec + off <= x < Z.to_N prec + off + 8 ->
    mem_bytes (s_mem s1i) x = mem_bytes (s_mem s2b) x).
  { intros x Hx. rewrite (dev_mem1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ Devi x ltac:(lia)).
    rewrite (dev_mem2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ Devb x ltac:(lia)). reflexivity. }
  assert (Ept' : pt = ld (mem_bytes (s_mem s2b)) (Z.to_N prec + off) 4).
  { rewrite Ept. apply ld_ext. intros x Hx. apply Mi. lia. }
  assert (Ect' : ct = ld (mem_bytes (s_mem s2b)) (Z.to_N prec + off + 4) 4).
  { rewrite Ect, N.add_assoc. apply ld_ext. intros x Hx. apply Mi. lia. }
  clear Ept Ect Mi.
  (* the flag *)
  assert (GoodB : okA (XIf (XGlob gd) (glets dsi (XTup (map XGlob Ts))) (XTup (map XGlob Cs))) = true).
  { rewrite forallb_forall in Good. exact (Good _ (nth_error_In _ _ Eb)). }
  cbn [okA] in GoodB. apply andb_true_iff in GoodB as [GoodB GoodE]. apply andb_true_iff in GoodB as [_ GoodT].
  change (okA (XTup (map XGlob Cs)) = true) in GoodE.
  destruct (if_glob_run proved_lib_st proved_lib_st_ok db Gs1b gd _ _ c1b _ cdb c2b GoodT GoodE Compb
    M F G1b s1b h1b cE s2b [V32 prec] X2b Inv1b Runb)
    as (ta & ca & c2' & tb & cb & c3 & bc & Ea & Ee & J & Egd & X3 & Br).
  destruct (sim_all_ok proved_lib_st proved_lib_st_ok db _ GoodT _ _ _ _ _ _ Ea) as [Xa Wa].
  destruct (sim_all_ok proved_lib_st proved_lib_st_ok db _ GoodE _ _ _ _ _ _ Ee) as [Xe We].
  assert (Ext3 : ext c3 cE) by (eapply ext_trans; eassumption).
  assert (Ext2' : ext c2' cE) by (eapply ext_trans; eassumption).
  (* the kept side: views, arrays *)
  destruct (cexp_tup_types _ _ _ _ _ _ _ _ _ Ee) as (tse & codese & c1e & Etse & ->).
  destruct (cexps_globs _ _ _ _ _ _ _ _ _ Etse) as (_ & Ltse & kkse & Lkkse & Fkse & _).
  assert (TseA : forall d t, nth_error tse d = Some t -> exists te, t = YA te).
  { intros d t Et. destruct (nth_error Cs d) as [g|] eqn:Eg;
      [| apply nth_error_None in Eg; apply nth_error_Some_length' in Et; lia].
    destruct (nth_error kkse d) as [kd|] eqn:Ekd; [| apply nth_error_None in Ekd; apply nth_error_Some_length' in Et; lia].
    pose proof (cl_Forall2_nth _ _ _ _ _ _ Fkse Eg (nth_error_combine' tse kkse d t kd Et Ekd)) as Gg. cbv beta in Gg.
    destruct (HCs g (nth_error_In _ _ Eg)) as (Lg & te & kg & Eg').
    rewrite (dev_gsf _ _ _ _ _ _ _ _ _ _ _ _ _ _ Devb g Lg), Eg' in Gg. injection Gg as <- _. eauto. }
  (* the computed side's type: a record *)
  pose proof Ea as Ea0. rewrite cexp_glets in Ea0.
  destruct (cdefs proved_lib_st db Gs1b dsi c1b) as [[[Gsx cdx] c1x]|] eqn:Edx; [| discriminate].
  destruct (cexp proved_lib_st db Gsx [] (XTup (map XGlob Ts)) c1x) as [[[tx cx] cx']|] eqn:Ebx; [| discriminate].
  injection Ea0 as Etx _ _. subst tx.
  destruct (cexp_tup_types _ _ _ _ _ _ _ _ _ Ebx) as (tst & codest & c1t & Etst & ->).
  (* the joined record: arrays, at each side's offsets *)
  cbn [GirWasm.jc GirWasm.join] in J.
  destruct (join_list join tst tse) as [zs|] eqn:Jl; [| discriminate].
  injection J as Ezs. subst zs.
  pose proof (join_list_length _ _ _ Jl) as Lst. pose proof (join_list_length_z _ _ _ Jl) as Lsb.
  assert (TsbA : Forall (fun t => exists te, t = YA te) tsb).
  { apply Forall_forall. intros t Ht. apply In_nth_error in Ht as [d Ed].
    destruct (join_list_nth_r _ _ _ _ _ Jl Ed) as (x & y & _ & Ey & Jxy).
    destruct (TseA _ _ Ey) as [te ->]. exact (join_ya_r _ _ _ Jxy). }
  assert (TseA' : Forall (fun t => exists te, t = YA te) tse).
  { apply Forall_forall. intros t Ht. apply In_nth_error in Ht as [d Ed]. exact (TseA _ _ Ed). }
  assert (TstA : forall d x, nth_error tst d = Some x -> x = YBot \/ exists w, x = YA w).
  { intros d x Ex. destruct (nth_error tse d) as [y|] eqn:Ey; [| apply nth_error_None in Ey; apply nth_error_Some_length' in Ex; lia].
    destruct (TseA _ _ Ey) as [te ->].
    destruct (join_list_nth3' _ _ _ _ _ _ Jl Ex Ey) as [z Jz]. exact (join_ya_l _ _ _ Jz). }
  (* the kept side's view: the carried table's header *)
  destruct (dev_exists jc _ Ec) as (Gs1c & c1c & G1c & s1c & h1c & tc & cdc & c2c & s2c & h2c & wsc & vc & Devc).
  pose proof (dev_final _ _ _ _ _ _ _ _ _ _ _ _ _ _ Devc) as (_ & _ & EGsc & _ & _ & _ & Wsc & _).
  destruct (dev_parts _ _ _ _ _ _ _ _ _ _ _ _ _ _ Devc) as (Compc & X2c & Inv1c & Runc & Gr1c & Evc & Rvc & Gr0c).
  destruct (view_run db Gs1c gk (tab_ty tk) kk c1c tc cdc c2c M F cE G1c s1c h1c s2c wsc
    ltac:(rewrite (dev_gs0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ Devc gk Lgk); exact Egk) Compc X2c Inv1c Runc)
    as (-> & _ & pc & Spc & Ewsc).
  assert (Epc : pc = Z.of_N (tab_hdr k)).
  { pose proof Inv0 as (_ & _ & _ & _ & _ & _ & BG0 & _).
    unfold mbound in BG0. rewrite Forall_forall in BG0. pose proof (BG0 _ (nth_error_In _ _ Egk)) as B0. cbn [fst snd] in B0.
    change (nflat (YRef (tab_ty tk))) with 1%nat in B0.
    destruct Gr0c as (Fr0c & _ & _ & _).
    rewrite (lslice_frame _ _ _ _ _ Fr0c B0), (lslice_one _ _ _ Slot) in Spc. injection Spc as <-. reflexivity. }
  subst pc. rewrite N2Z.id in Ewsc.
  destruct Gr0c as (_ & _ & _ & [_ Le0c]).
  assert (Hdrsd : forall x, tab_hdr k <= x < tab_hdr k + 8 -> mem_bytes (s_mem s1c) x = mem_bytes (s_mem sd) x)
    by (intros x Hx; apply (dev_mem1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ Devc); lia).
  assert (Ecg : nth_error Gs1b (List.length Gs0 + jc) = Some (YA (tab_ty tk), List.length (c_locals c2c))).
  { rewrite (dev_gsf _ _ _ _ _ _ _ _ _ _ _ _ _ _ Devb (List.length Gs0 + jc) ltac:(lia)). exact EGsc. }
  assert (L1b2 : (List.length (c_locals c1b) <= List.length (c_locals c2'))%nat) by exact (ext_length _ _ Xa).
  pose proof (minv_mod _ _ _ _ _ _ _ _ _ _ _ Inv1b) as Mod.
  assert (OffT : forall ts1, Forall (fun t => exists te, t = YA te) ts1 -> List.length ts1 = List.length tsb ->
    nth_error (offsets 0 ts1) idx = Some off).
  { intros ts1 A1 L1. rewrite (offsets_ya ts1 tsb 0 A1 TsbA L1). exact Eoff. }
  destruct bc.
  - (* computed: what the definitions make of the record's field *)
    assert (NR : forall x, (if true then YT tst else YT tse) <> YRef x) by (intros x E; discriminate E).
    destruct (Br NR) as (s3 & R3 & M3 & G3 & F3 & T3). cbn in R3.
    assert (Ar3 : arena (s_globals s3) (s_mem s3) h2b).
    { rewrite <- G3, <- M3. exact (proj1 (proj2 (proj2 Gr1b))). }
    assert (Evt : geval G1b [] (glets dsi (XTup (map XGlob Ts))) = Some vb)
      by (rewrite <- (geval_xif_true G1b [] (XGlob gd) _ (XTup (map XGlob Cs)) Egd); exact Evb).
    destruct (cl_wp_run _ _ _ _ _ _ _ _ (Wa M F G1b [] s1b [] h1b cE Ext2' Inv1b) R3)
      as (_ & hpv & Grv & vv & wsv & Evv & Stv & Rvv).
    rewrite Evt in Evv. injection Evv as <-.
    rewrite app_nil_r in Stv. apply (f_equal (@rev val)) in Stv. rewrite !rev_involutive in Stv. subst wsv.
    assert (Eh : hpv = h2b) by (eapply GirWasmFootSim.arena_top; [exact (proj1 (proj2 (proj2 Grv))) | exact Ar3]).
    subst hpv.
    (* the computed record: arrays, at the joined record's offsets *)
    pose proof (rflat_nobot_fields _ _ _ _ _ Rvv) as NbT.
    assert (TstA' : Forall (fun t => exists te, t = YA te) tst).
    { apply Forall_forall. intros t Ht. apply In_nth_error in Ht as [d Ed].
      rewrite Forall_forall in NbT. pose proof (NbT t (nth_error_In _ _ Ed)) as Nt.
      destruct (TstA d t Ed) as [-> | Hw]; [contradiction | exact Hw]. }
    assert (LGs1b : List.length Gs1b = (List.length Gs0 + jb)%nat).
    { destruct (dev_final _ _ _ _ _ _ _ _ _ _ _ _ _ _ Devb) as (L & _). exact L. }
    assert (ETb : nth_error Gs1b T = Some (YA (tab_ty tk), kT))
      by (rewrite (dev_gsf _ _ _ _ _ _ _ _ _ _ _ _ _ _ Devb T ltac:(lia)); exact ET).
    assert (JxT : forall tx, nth_error tst idx = Some tx -> join tx (YA (tab_ty tk)) = Some (YA (tab_ty tk))).
    { intros tx Etx. assert (Ets : nth_error tse idx = Some (YA (tab_ty tk))).
      { destruct (nth_error kkse idx) as [kd|] eqn:Ekd;
          [| apply nth_error_None in Ekd; apply nth_error_Some_length' in ECs; lia].
        destruct (nth_error tse idx) as [y|] eqn:Ey; [| apply nth_error_None in Ey; apply nth_error_Some_length' in ECs; lia].
        pose proof (cl_Forall2_nth _ _ _ _ _ _ Fkse ECs (nth_error_combine' tse kkse idx y kd Ey Ekd)) as Gg. cbv beta in Gg.
        rewrite Ecg in Gg. injection Gg as <- _. reflexivity. }
      exact (join_list_nth3 _ _ _ idx _ _ _ Jl Etx Ets Etsb). }
    destruct (HThen c1b tst ca c2' Gs1b G1b s1b h1b s3 h2b [V32 prec] vb off LGs1b
      (fun g Hg => dev_gsf _ _ _ _ _ _ _ _ _ _ _ _ _ _ Devb g ltac:(lia)) Ea Ext2' Inv1b R3 Ar3 Evt Rvv
      (OffT tst TstA' ltac:(lia)) TstA' JxT) as [Keep | Born].
    + (* the table before *)
      apply (tout_weaken Jt); [intros j0 E0; left; exact E0 |]. apply HT. rewrite M3 in Ept', Ect'.
      cbn [fwords] in Keep. rewrite <- Ept', <- Ect' in Keep.
      change (lslice (s_locals sd) kT 2) with (lslice (s_locals sd) kT (nflat (YA (tab_ty tk)))).
      rewrite <- (dev_slot _ _ _ _ _ _ _ _ _ _ _ _ _ _ Devb _ _ _ ETb). change (nflat (YA (tab_ty tk))) with 2%nat.
      symmetry. exact Keep.
    + (* born in the definitions *)
      right. exists jb, (XIf (XGlob gd) (glets dsi (XTup (map XGlob Ts))) (XTup (map XGlob Cs))), Gs1b, c1b, G1b, s1b, h1b,
        (YT tsb), cdb, c2b, s2b, h2b, [V32 prec], vb.
      split; [right; reflexivity |]. split; [exact Devb |].
      rewrite M3 in Ept', Ect'. cbn [fwords rlo rhi] in Born. rewrite <- Ept', <- Ect' in Born.
      destruct Born as (Lo & Hi & Fs).
      assert (J' : join (YT tst) (YT tse) = Some (YT tsb)) by (cbn [GirWasm.join]; rewrite Jl; reflexivity).
      pose proof (fsR_join _ _ _ _ _ _ _ _ _ J' Fs) as FsR'. rewrite <- M3 in FsR'.
      unfold cap_hi, tab_ty. split; [exact Lo |]. split; [exact Hi | exact FsR'].
  - (* kept: the views *)
    assert (NR : forall x, (if false then YT tst else YT tse) <> YRef x) by (intros x E; discriminate E).
    destruct (Br NR) as (s3 & R3 & M3 & G3 & F3 & T3). cbn in R3.
    assert (Inv1b' : minv proved_lib_st db M cE Gs1b [] G1b [] (List.length (c_locals c2')) h1b s1b).
    { eapply minv_after; [exact Inv1b | exact L1b2 | exact (minv_types _ _ _ _ _ _ _ _ _ _ _ Inv1b) |].
      apply grown_refl. exact (minv_arena _ _ _ _ _ _ _ _ _ _ _ Inv1b). }
    destruct (glob_record_ready _ _ _ _ _ _ _ _ _ Cs Inv1b'
      ltac:(intros g Hg; destruct (HCs g Hg) as (Lg & te & kg & Eg);
            exists te, kg; rewrite (dev_gsf _ _ _ _ _ _ _ _ _ _ _ _ _ _ Devb g Lg); exact Eg))
      as (kl & ptr & cnt & vals & Glob).
    destruct (tup_globs_run proved_lib_st db Gs1b Cs c2' tse cb c3 M F cE s1b [] s3 (rev [V32 prec]) h1b
      kl ptr cnt vals Ee Ext3 (mod_ok_alloc _ _ _ Mod) (minv_types _ _ _ _ _ _ _ _ _ _ _ Inv1b)
      (minv_arena _ _ _ _ _ _ _ _ _ _ _ Inv1b)
      ltac:(intros d g Ed; destruct (Glob d g Ed) as (te & E1 & E2 & E3 & _); exists te; auto) R3)
      as (Out & _ & _ & _ & Fld).
    cbn in Out. injection Out as Eprec. subst prec. rewrite N2Z.id in Ept', Ect', Bnd2.
    destruct (Glob idx _ ECs) as (te & Ete & Sl & Rl & _).
    rewrite Ecg in Ete. injection Ete as <- Ekl.
    destruct (Fld idx _ (tab_ty tk) ECs ltac:(rewrite Ecg, Ekl; reflexivity)) as (off' & _ & Eoff' & L0 & L4).
    rewrite (OffT tse TseA' ltac:(lia)) in Eoff'. injection Eoff' as <-.
    rewrite M3, L0 in Ept'. rewrite M3, L4 in Ect'. subst pt ct.
    (* the view's words: the header's *)
    assert (Sl' : lslice (s_locals s1b) (List.length (c_locals c2c)) 2 = wsc).
    { change 2%nat with (nflat (YA (tab_ty tk))).
      rewrite (dev_slot _ _ _ _ _ _ _ _ _ _ _ _ _ _ Devb _ _ _ Ecg). exact Wsc. }
    rewrite <- Ekl, Sl', Ewsc in Sl. injection Sl as Ep Ec'.
    left. split.
    + rewrite <- Ep. unfold ldN. f_equal. apply ld_ext. intros x Hx. apply Hdrsd. lia.
    + rewrite <- Ec'. apply ld_ext. intros x Hx. apply Hdrsd. lia.
Qed.

End Outer.
Timeout 300 Print Assumptions dev_birth.
Timeout 300 Print Assumptions defs_fpreR_after.
Timeout 300 Print Assumptions dev_below.
Timeout 300 Print Assumptions enc_tout.
Timeout 300 Print Assumptions state_tout.
Timeout 300 Print Assumptions parr_list_tout.
Timeout 300 Print Assumptions tout_fpreR.
Timeout 300 Print Assumptions heads_tout.
Timeout 300 Print Assumptions skip_proj_tout.
