(** * Births: the footprint of an environment against a table born in it (#257, H2)

    A next table's array is born (allocated) inside one definition. Against
    its capacity [[a, b)], every value of the definitions before it lies
    below ([fsR_below]: the top was at most [a]), every value after it is
    [fsR] by the region simulation ([cdefs_simR]: the top is then at least
    [b]), and the definition itself must be shown [fsR] by its own code
    ([born_in]). Here the generic part, for any list of definitions split at
    the birth: [cdefs_split_run] decomposes the run, [cdefs_birth_after]
    gives [fpreR] against the region at the end. *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Order Expr Plan Gir GirGen
  WasmSub GirWasm GirWasmProof GirWasmFrag GirWasmMem GirWasmSim GirWasmSimAll GirWasmCons GirWasmFoot
  GirWasmRFoot GirWasmRFootSim GirWasmRFootCons GirWasmRFootAll GirWasmRLibFoot
  GirWasmCarriedLoadClose GirWasmCarriedLoadX GirWasmSkipWProv GirSkip GirWasmCarriedStep.
Import ListNotations.
Local Open Scope N_scope.
Set Default Timeout 60.

(** The definition's value against a region born during it: the region at
    or above the top where the definition began, below its end top, and
    the value [fsR] against it. *)
Definition born_in (a b h1 h2 : N) (m : N -> byte) (t : gty) (ws : list val) (v : gv) : Prop :=
  h1 <= a /\ b <= h2 /\ fsR a b m h2 t ws v.

(** ** The run, split at a definition *)

Theorem cdefs_split_run : forall L, lib_ok alloc L ->
  forall ds1 d ds2 db Gs c Gsf code cf M F cE G s hp sf,
  forallb okA (ds1 ++ d :: ds2) = true ->
  cdefs L db Gs (ds1 ++ d :: ds2) c = Some (Gsf, code, cf) -> ext cf cE ->
  minv L db M cE Gs [] G [] (length (c_locals c)) hp s ->
  seq (step M (exec F M)) code s [] = ONormal sf [] ->
  exists Gs1 code1 c1 G1 s1 h1 t cd c2 s2 h2 ws v ls3 code2,
    cdefs L db Gs ds1 c = Some (Gs1, code1, c1) /\
    seq (step M (exec F M)) code1 s [] = ONormal s1 [] /\
    run_defs G ds1 = Some G1 /\
    minv L db M cE Gs1 [] G1 [] (length (c_locals c1)) h1 s1 /\
    grown (length (c_locals c)) hp s h1 s1 /\
    cexp L db Gs1 [] d c1 = Some (t, cd, c2) /\ ext c2 cE /\
    seq (step M (exec F M)) cd s1 [] = ONormal s2 (rev ws) /\
    map typeof (s_locals s2) = c_locals cE /\
    grown (length (c_locals c1)) h1 s1 h2 s2 /\
    geval G1 [] d = Some v /\ rflat (mem_bytes (s_mem s2)) h2 t ws v /\
    map typeof ls3 = map typeof (s_locals s2) /\ frame (length (c_locals c2)) (s_locals s2) ls3 /\
    lslice ls3 (length (c_locals c2)) (nflat t) = ws /\
    cdefs L db (Gs1 ++ [(t, length (c_locals c2))]) ds2
      (mk_cst (c_locals c2 ++ flat t) (c_data c2) (c_insts c2)) = Some (Gsf, code2, cf) /\
    seq (step M (exec F M)) code2 (with_locals s2 ls3) [] = ONormal sf [].
Proof.
  intros L Lib ds1 d ds2 db Gs c Gsf code cf M F cE G s hp sf Good Comp Ext Inv Run.
  rewrite forallb_app in Good. apply andb_true_iff in Good as [Good1 Good2].
  cbn [forallb] in Good2. apply andb_true_iff in Good2 as [Goodd Good2].
  destruct (cdefs_app _ _ _ _ _ _ _ _ _ Comp) as (Gs1 & code1 & c1 & code' & C1 & C2 & ->).
  cbn [cdefs] in C2.
  destruct (cexp L db Gs1 [] d c1) as [[[t cd] c2]|] eqn:Ed; [| discriminate].
  unfold fresh in C2. cbn [fst snd] in C2.
  destruct (cdefs L db (Gs1 ++ [(t, length (c_locals c2))]) ds2
              (mk_cst (c_locals c2 ++ flat t) (c_data c2) (c_insts c2))) as [[[G2 code2] c3]|] eqn:E2;
    [| discriminate].
  injection C2 as <- <- <-.
  assert (BG : mbound (length (c_locals c)) Gs) by exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Inv))))))).
  destruct (cdefs_sim L okA (fun e db H => sim_all_ok L Lib db e H) _ _ _ _ _ _ _ Good1 BG C1) as [BG1 [X1 W1]].
  destruct (sim_all_ok L Lib db d Goodd _ _ _ _ _ _ Ed) as [Xd Wd].
  assert (BG2 : mbound (length (c_locals (mk_cst (c_locals c2 ++ flat t) (c_data c2) (c_insts c2))))
                       (Gs1 ++ [(t, length (c_locals c2))])).
  { cbn. rewrite length_app. apply mbound_app; [eapply mbound_mono; [| exact BG1]; pose proof (ext_length _ _ Xd); lia |
      constructor; [cbn; unfold nflat; lia | constructor]]. }
  destruct (cdefs_sim L okA (fun e db H => sim_all_ok L Lib db e H) _ _ _ _ _ _ _ Good2 BG2 E2) as [_ [X3 _]].
  assert (X2f : ext c2 (mk_cst (c_locals c2 ++ flat t) (c_data c2) (c_insts c2))) by apply ext_fresh.
  assert (Ext2 : ext (mk_cst (c_locals c2 ++ flat t) (c_data c2) (c_insts c2)) cE) by (eapply ext_trans; eassumption).
  assert (Extd : ext c2 cE) by (eapply ext_trans; eassumption).
  assert (Ext1 : ext c1 cE) by (eapply ext_trans; [exact Xd | exact Extd]).
  destruct (cl_run_app _ _ _ _ _ _ _ _ Run) as (s1 & st1 & R1 & R').
  destruct (cl_wp_run _ _ _ _ _ _ _ _ (W1 M F G s [] hp cE Ext1 Inv) R1) as (-> & h1 & Gr1 & G1 & RD1 & Inv1).
  destruct (cl_run_app _ _ _ _ _ _ _ _ R') as (s2 & st2 & Rd & R'').
  destruct (cl_wp_run _ _ _ _ _ _ _ _ (Wd M F G1 [] s1 [] h1 cE Extd Inv1) Rd)
    as (Ty2 & h2 & Gr2 & v & ws & Ev & Stack & Rv).
  rewrite app_nil_r in Stack. subst st2.
  destruct (cl_run_app _ _ _ _ _ _ _ _ R'') as (s3 & st3 & Rset & Rrest).
  destruct (fresh_at (s_locals s2) c2 (flat t) cE Ty2 Ext2) as [Lk Tk].
  assert (Wset : wp M (exec F M) (set_vars (length (c_locals c2)) (nflat t)) s2 (rev ws ++ [])
    (fun s' st' => st' = [] /\ exists ls', s' = with_locals s2 ls' /\ map typeof ls' = map typeof (s_locals s2) /\
       frame (length (c_locals c2)) (s_locals s2) ls' /\ lslice ls' (length (c_locals c2)) (nflat t) = ws)).
  { apply (wp_bind M (exec F M) (nflat t) (length (c_locals c2)) ws s2 []);
      [exact (rflat_length _ _ _ _ _ Rv) | exact Lk | unfold nflat; rewrite Tk; symmetry; exact (rflat_shape _ _ _ _ _ Rv) |].
    intros ls' T' O' S'. split; [reflexivity |]. exists ls'. split; [reflexivity |]. split; [exact T' |].
    split; [intros i Hi; apply O'; lia | exact S']. }
  rewrite app_nil_r in Wset.
  destruct (cl_wp_run _ _ _ _ _ _ _ _ Wset Rset) as (-> & ls3 & -> & T3 & F3 & S3).
  exists Gs1, code1, c1, G1, s1, h1, t, cd, c2, s2, h2, ws, v, ls3, code2.
  do 16 (split; [assumption |]). assumption.
Qed.

(** ** After the birth *)

Theorem cdefs_birth_after : forall L, lib_ok alloc L -> lib_okR alloc L ->
  forall ds2 db Gs1 c1 G1 s1 h1 t c2 s2 h2 ws v ls3 Gsf code2 cf M F cE sf a b,
  forallb okA ds2 = true ->
  minv L db M cE Gs1 [] G1 [] (length (c_locals c1)) h1 s1 ->
  ext c1 c2 -> ext cf cE ->
  map typeof (s_locals s2) = c_locals cE ->
  grown (length (c_locals c1)) h1 s1 h2 s2 ->
  rflat (mem_bytes (s_mem s2)) h2 t ws v ->
  map typeof ls3 = map typeof (s_locals s2) -> frame (length (c_locals c2)) (s_locals s2) ls3 ->
  lslice ls3 (length (c_locals c2)) (nflat t) = ws ->
  cdefs L db (Gs1 ++ [(t, length (c_locals c2))]) ds2
    (mk_cst (c_locals c2 ++ flat t) (c_data c2) (c_insts c2)) = Some (Gsf, code2, cf) ->
  seq (step M (exec F M)) code2 (with_locals s2 ls3) [] = ONormal sf [] ->
  outs a b db (N.of_nat (length (c_data cE))) ->
  born_in a b h1 h2 (mem_bytes (s_mem s2)) t ws v ->
  exists hpf Gf, run_defs (G1 ++ [v]) ds2 = Some Gf /\
    fpreR a b L db M cE Gsf [] Gf [] (length (c_locals cf)) hpf sf.
Proof.
  intros L Lib LibR ds2 db Gs1 c1 G1 s1 h1 t c2 s2 h2 ws v ls3 Gsf code2 cf M F cE sf a b
    Good Inv1 X12 Ext Ty2 Gr2 Rv T3 F3 S3 E2 Rrest Data (Lo & Hi & Fv).
  assert (Sims : Forall (sime_r L db) ds2).
  { apply Forall_forall. intros e He. apply sime_r_all; [exact Lib | exact LibR |].
    exact (proj1 (forallb_forall _ _) Good e He). }
  assert (BG1 : mbound (length (c_locals c1)) Gs1)
    by exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Inv1))))))).
  assert (L12 : (length (c_locals c1) <= length (c_locals c2))%nat) by exact (ext_length _ _ X12).
  assert (BG2 : mbound (length (c_locals (mk_cst (c_locals c2 ++ flat t) (c_data c2) (c_insts c2))))
                       (Gs1 ++ [(t, length (c_locals c2))])).
  { cbn. rewrite length_app. apply mbound_app; [eapply mbound_mono; [| exact BG1]; lia |
      constructor; [cbn; unfold nflat; lia | constructor]]. }
  destruct (cdefs_simR L _ _ _ _ _ _ _ Sims BG2 E2) as [_ [X3 W3]].
  (* the environment before the birth lies below [a] *)
  assert (Inv2 : minv L db M cE Gs1 [] G1 [] (length (c_locals c2)) h2 s2)
    by (eapply minv_after; [exact Inv1 | exact L12 | exact Ty2 | exact Gr2]).
  assert (Below : fenvR a b (mem_bytes (s_mem s1)) h1 (s_locals s1) Gs1 G1).
  { pose proof Inv1 as (_ & _ & _ & _ & Env & _).
    eapply Forall2_impl; [| exact Env]. intros e x He. apply fsR_below; [exact Lo | exact He]. }
  assert (Pre2 : fpreR a b L db M cE Gs1 [] G1 [] (length (c_locals c2)) h2 s2).
  { split; [exact Inv2 |]. split; [exact Hi |]. split; [exact Data |].
    split; [| constructor].
    eapply fenvR_after; [exact Below | exact BG1 | exact (proj1 Gr2) | exact (proj2 (proj2 (proj2 Gr2)))]. }
  assert (Pre3 : fpreR a b L db M cE (Gs1 ++ [(t, length (c_locals c2))]) [] (G1 ++ [v]) []
                  (length (c_locals (mk_cst (c_locals c2 ++ flat t) (c_data c2) (c_insts c2)))) h2 (with_locals s2 ls3)).
  { replace (length (c_locals (mk_cst (c_locals c2 ++ flat t) (c_data c2) (c_insts c2))))
      with (length (c_locals c2) + nflat t)%nat by (cbn; rewrite length_app; reflexivity).
    apply fpreR_bindg' with (n := length (c_locals c2)); [exact Pre2 | lia | exact T3 | exact F3 |].
    rewrite S3. exact Fv. }
  destruct (cl_wp_run _ _ _ _ _ _ _ _ (W3 M F (G1 ++ [v]) (with_locals s2 ls3) [] h2 cE a b Ext Pre3) Rrest)
    as (_ & hpf & _ & Gf & RD & PreF).
  exists hpf, Gf. split; [exact RD | exact PreF].
Qed.


(** ** [glets]: definitions, then a body *)

Lemma cexp_glets : forall L db ds Gs c b,
  cexp L db Gs [] (glets ds b) c =
  match cdefs L db Gs ds c with
  | Some (Gs', cd, c1) =>
      match cexp L db Gs' [] b c1 with Some (t, cb, c2) => Some (t, cd ++ cb, c2) | None => None end
  | None => None
  end.
Proof.
  intros L db ds. induction ds as [|d ds IH]; intros Gs c b.
  - cbn [glets cdefs]. destruct (cexp L db Gs [] b c) as [[[t cb] c2]|]; reflexivity.
  - cbn [glets cexp cdefs]. destruct (cexp L db Gs [] d c) as [[[t cd] c1]|]; [| reflexivity].
    cbn [obind]. unfold fresh. cbn [fst snd]. rewrite IH.
    destruct (cdefs L db (Gs ++ [(t, length (c_locals c1))]) ds
                (mk_cst (c_locals c1 ++ flat t) (c_data c1) (c_insts c1))) as [[[Gs' codes] c3]|]; [| reflexivity].
    destruct (cexp L db Gs' [] b c3) as [[[tb cb] c4]|]; [| reflexivity].
    rewrite <- !app_assoc. reflexivity.
Qed.

(** ** [XIf] on a global flag, its branches not carried tables *)

(** A join of a type that is not a carried table keeps its words. *)
Lemma jc_flat : forall tx ty t, jc tx ty = Some t -> tx <> YBot -> (forall x, tx <> YRef x) -> flat tx = flat t.
Proof.
  intros tx ty t J Nb Nr.
  destruct tx; try contradiction; try (exfalso; exact (Nr _ eq_refl));
    destruct ty; cbn [jc join] in J; try discriminate;
    repeat match type of J with
    | option_map _ ?x = Some _ => destruct x; cbn [option_map] in J; try discriminate
    | (match ?x with _ => _ end) = Some _ => destruct x; try discriminate
    | (if ?x then _ else _) = Some _ => destruct x; try discriminate
    end;
    injection J as <-; reflexivity.
Qed.

Lemma jc_flat_r : forall tx ty t, jc ty tx = Some t -> tx <> YBot -> (forall x, tx <> YRef x) -> flat tx = flat t.
Proof.
  intros tx ty t J Nb Nr.
  destruct tx; try contradiction; try (exfalso; exact (Nr _ eq_refl));
    destruct ty; cbn [jc join] in J; try discriminate;
    repeat match type of J with
    | option_map _ ?x = Some _ => destruct x; cbn [option_map] in J; try discriminate
    | (match ?x with _ => _ end) = Some _ => destruct x; try discriminate
    | (if ?x then _ else _) = Some _ => destruct x; try discriminate
    end;
    injection J as <-; reflexivity.
Qed.

Lemma coerce_nil : forall tx t k, (forall x, tx <> YRef x) -> coerce tx t k = [].
Proof. intros tx t k H. destruct tx; try reflexivity. exfalso. exact (H _ eq_refl). Qed.

Theorem if_glob_run : forall L, lib_ok alloc L -> forall db Gs gd ea eb c t code c',
  okA ea = true -> okA eb = true ->
  cexp L db Gs [] (XIf (XGlob gd) ea eb) c = Some (t, code, c') ->
  forall M F G s hp cE sf ws, ext c' cE -> minv L db M cE Gs [] G [] (length (c_locals c)) hp s ->
  seq (step M (exec F M)) code s [] = ONormal sf (rev ws) ->
  exists ta ca c2 tb cb c3 bc,
    cexp L db Gs [] ea c = Some (ta, ca, c2) /\ cexp L db Gs [] eb c2 = Some (tb, cb, c3) /\
    jc ta tb = Some t /\ geval G [] (XGlob gd) = Some (GB bc) /\ ext c3 c' /\
    ((forall x, (if bc then ta else tb) <> YRef x) ->
     exists s2, seq (step M (exec F M)) (if bc then ca else cb) s [] = ONormal s2 (rev ws) /\
       s_mem sf = s_mem s2 /\ s_globals sf = s_globals s2 /\
       frame (length (c_locals c3)) (s_locals s2) (s_locals sf) /\
       map typeof (s_locals sf) = map typeof (s_locals s2)).
Proof.
  intros L Lib db Gs gd ea eb c t code c' Ga Gb Comp M F G s hp cE sf ws Ext Inv Run.
  cbn [cexp] in Comp.
  destruct (nth_error Gs gd) as [[tc kd]|] eqn:Egd; [| discriminate]. cbn [obind] in Comp.
  pose proof Inv as (Mod & Ty & Ar & Dat & Env & _ & BG & _).
  destruct (menv_nth _ _ _ _ _ _ _ Env Egd) as (vd & Evd & Rd).
  destruct (gty_eqb tc YBot) eqn:Bot.
  { apply GirWasmProof.gty_eqb_eq in Bot. subst tc. exfalso. unfold gloc in Rd. exact (rflat_bot _ _ _ _ Rd). }
  destruct (cexp L db Gs [] ea c) as [[[ta ca] c2]|] eqn:Ea; [| discriminate].
  destruct (cexp L db Gs [] eb c2) as [[[tb cb] c3]|] eqn:Eb; [| discriminate].
  destruct (jc ta tb) as [t0|] eqn:J; [| discriminate].
  unfold fresh in Comp. cbn [fst snd] in Comp.
  destruct (sub tc YB) eqn:Sc; [| discriminate]. injection Comp as <- <- <-.
  assert (Htc : tc = YB) by (destruct tc; cbn in Sc, Bot; congruence). subst tc.
  unfold gloc in Rd. apply rflat_YB in Rd as [bc [Ew ->]].
  destruct (sim_all_ok L Lib db ea Ga _ _ _ _ _ _ Ea) as [Xa Wa].
  destruct (sim_all_ok L Lib db eb Gb _ _ _ _ _ _ Eb) as [Xb Wb].
  assert (X34 : ext c3 (mk_cst (c_locals c3 ++ flat t0) (c_data c3) (c_insts c3))) by apply ext_fresh.
  assert (He3 : ext c3 cE) by (eapply ext_trans; [exact X34 | exact Ext]).
  assert (He2 : ext c2 cE) by (eapply ext_trans; [exact Xb | exact He3]).
  assert (L2 : (length (c_locals c) <= length (c_locals c2))%nat) by exact (ext_length _ _ Xa).
  assert (Inv2 : minv L db M cE Gs [] G [] (length (c_locals c2)) hp s)
    by (eapply minv_after; [exact Inv | exact L2 | exact Ty | apply grown_refl; exact Ar]).
  exists ta, ca, c2, tb, cb, c3, bc.
  split; [first [reflexivity | exact Ea] |]. split; [first [reflexivity | exact Eb] |]. split; [exact J |]. split; [exact Evd |].
  split; [exact X34 |].
  intros NR.
  set (k := length (c_locals c3)).
  set (bcode := if bc then ca else cb). set (tx := if bc then ta else tb).
  set (Info := fun (sx : state) (stx : list val) =>
    exists s2, seq (step M (exec F M)) bcode s [] = ONormal s2 stx /\
      s_mem sx = s_mem s2 /\ s_globals sx = s_globals s2 /\
      frame k (s_locals s2) (s_locals sx) /\ map typeof (s_locals sx) = map typeof (s_locals s2)).
  assert (Wbr : wp M (exec F M) bcode s [] (fun s2 st2 => seq (step M (exec F M)) bcode s [] = ONormal s2 st2 /\
      map typeof (s_locals s2) = c_locals cE /\
      exists h2 vx wsx, st2 = rev wsx /\ arena (s_globals s2) (s_mem s2) h2 /\ rflat (mem_bytes (s_mem s2)) h2 tx wsx vx)).
  { apply wp_record_run. unfold bcode, tx. destruct bc.
    - eapply wp_mono; [| exact (Wa M F G [] s [] hp cE He2 Inv)].
      intros s2 st2 (T2 & h2 & Gr2 & vx & wsx & _ & Est & Rx). rewrite app_nil_r in Est.
      split; [exact T2 |]. exists h2, vx, wsx. split; [exact Est |]. split; [exact (proj1 (proj2 (proj2 Gr2))) | exact Rx].
    - eapply wp_mono; [| exact (Wb M F G [] s [] hp cE He3 Inv2)].
      intros s2 st2 (T2 & h2 & Gr2 & vx & wsx & _ & Est & Rx). rewrite app_nil_r in Est.
      split; [exact T2 |]. exists h2, vx, wsx. split; [exact Est |]. split; [exact (proj1 (proj2 (proj2 Gr2))) | exact Rx]. }
  assert (Ft0 : tx <> YBot -> flat tx = flat t0).
  { intros NBot. unfold tx in *. destruct bc; [exact (jc_flat _ _ _ J NBot NR) | exact (jc_flat_r _ _ _ J NBot NR)]. }
  assert (Branch : wp M (exec F M) (bcode ++ coerce tx t0 k ++ set_vars k (nflat t0)) s []
    (fun s1 st1 => st1 = [] /\ wp M (exec F M) (get_vars k (nflat t0)) s1 [] Info)).
  { apply wp_app. eapply wp_mono; [| exact Wbr].
    intros s2 st2 (Rn & T2 & h2 & vx & wsx & -> & Ar2 & Rx).
    rewrite (coerce_nil _ _ _ NR). cbn [app].
    assert (NBot : tx <> YBot) by (intros E; rewrite E in Rx; exact (rflat_bot _ _ _ _ Rx)).
    pose proof (Ft0 NBot) as Ft.
    destruct (fresh_at (s_locals s2) c3 (flat t0) cE T2 Ext) as [Lk Tk].
    rewrite <- (app_nil_r (rev wsx)).
    apply (wp_bind M (exec F M) (nflat t0) k wsx s2 []).
    - unfold nflat. rewrite <- Ft. exact (rflat_length _ _ _ _ _ Rx).
    - exact Lk.
    - unfold nflat. fold k in Tk. rewrite Tk, (rflat_shape _ _ _ _ _ Rx). exact (eq_sym Ft).
    - intros ls' T' O' S'. split; [reflexivity |].
      rewrite <- (app_nil_r (get_vars k (nflat t0))). apply wp_get_vars.
      { cbn [with_locals s_locals]. rewrite <- (length_map typeof ls'), T', length_map. exact Lk. }
      apply wp_nil. exists s2. cbn [with_locals s_locals s_mem s_globals].
      rewrite S', app_nil_r. split; [exact Rn |]. split; [reflexivity |]. split; [reflexivity |].
      split; [intros i Hi; apply O'; lia | exact T']. }
  assert (Whole : wp M (exec F M)
    (get_vars kd (nflat YB) ++ [IIf None (ca ++ coerce ta t0 k ++ set_vars k (nflat t0))
                                         (cb ++ coerce tb t0 k ++ set_vars k (nflat t0))] ++ get_vars k (nflat t0))
    s [] Info).
  { assert (Kd : (kd + nflat YB <= length (s_locals s))%nat).
    { unfold mbound in BG. rewrite Forall_forall in BG. pose proof (BG _ (nth_error_In _ _ Egd)) as B0. cbn [fst snd] in B0.
      pose proof (ext_length _ _ (ext_trans _ _ _ Xa He2)) as Lc. rewrite <- (length_map typeof (s_locals s)), Ty. lia. }
    apply wp_get_vars; [exact Kd |]. cbn [fst snd] in Ew. rewrite Ew. cbn [rev app].
    apply wp_if. rewrite wrap32_b01.
    unfold bcode, tx in Branch. destruct bc; cbn [Z.eqb Pos.eqb]; exact Branch. }
  destruct (cl_wp_run _ _ _ _ _ _ _ _ Whole Run) as (s2 & R2 & M2 & G2 & F2 & T2).
  exists s2. auto.
Qed.

Timeout 300 Print Assumptions cdefs_split_run.
Timeout 300 Print Assumptions cdefs_birth_after.
Timeout 300 Print Assumptions cexp_glets.
Timeout 300 Print Assumptions if_glob_run.
