(** * Table pipelines: where an array's descriptor comes from (#257, H2)

    [GirWasmPipe.vpipe_prov] for vectors; here for the arrays genw's next
    tables are: a global, [PArr] of a vector pipeline or of a list of rows
    (a fresh copy), or an [XMatchL] of two such (a carried table joined
    with an array is read through its header: [cwords]). [tpipe_prov]. *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Order Expr Plan Gir GirGen
  WasmSub GirWasm GirWasmProof GirWasmFrag GirWasmMem GirWasmSim GirWasmSimAll GirWasmCons GirWasmFoot GirWasmWrites
  WasmPrims WasmBridge WasmRows WasmMerge WasmMergeV WasmSortCall WasmRowOrigin WasmOrigin WasmRowFoot WasmArrList
  WasmPrimToList WasmPrimNil WasmPrimMergeL WasmPrimMergeLL WasmPrimSortL WasmPrimArrPtr WasmRowsList WasmLib WasmLibStFoot
  GirWasmCarried GirWasmCarriedLoadClose GirWasmCarriedLoadX GirWasmCarriedStateOrigin GirWasmCarriedStateAlloc
  GirWasmPrimAll GirWasmFootSim GirWasmBirth GirWasmPipe.
From OC Require GirWasmCarriedStep.
From OC Require Import GirWasmAlloc GirWasmCarriedLoadObl GirWasmCarriedSuffixTab.
Import GirWasm GirWasmProof.
Import ListNotations.
Local Open Scope N_scope.
Set Default Timeout 60.

(** ** A branch's words, joined *)

(** The words a branch of type [tx] leaves as the join [t]: a carried table
    read as an array through its header, else its own. *)
Definition cwords (tx t : gty) (m : N -> byte) (ws : list val) : list val :=
  match tx, t with
  | YRef _, YA _ =>
      match ws with
      | [V32 p] => [V32 (ld m (Z.to_N p) 4); V32 (ld m (Z.to_N p + 4) 4)]
      | _ => ws
      end
  | _, _ => ws
  end.

Lemma branch_words : forall M F cE tx ty t0 c6 s2 hp2 ws vx st (Q : state -> list val -> Prop),
  jc tx ty = Some t0 ->
  ext (mk_cst (c_locals c6 ++ flat t0) (c_data c6) (c_insts c6)) cE ->
  map typeof (s_locals s2) = c_locals cE -> arena (s_globals s2) (s_mem s2) hp2 ->
  rflat (mem_bytes (s_mem s2)) hp2 tx ws vx ->
  (forall ls', map typeof ls' = map typeof (s_locals s2) -> frame (length (c_locals c6)) (s_locals s2) ls' ->
     Q (with_locals s2 ls') (rev (cwords tx t0 (mem_bytes (s_mem s2)) ws) ++ st)) ->
  wp M (exec F M) (coerce tx t0 (length (c_locals c6)) ++ set_vars (length (c_locals c6)) (nflat t0)) s2 (rev ws ++ [])
    (fun s3 st3 => st3 = [] /\ wp M (exec F M) (get_vars (length (c_locals c6)) (nflat t0)) s3 st Q).
Proof.
  intros M F cE tx ty t0 c6 s2 hp2 ws vx st Q J Ext Ty Ar Rx HQ.
  destruct (fresh_at (s_locals s2) c6 (flat t0) cE Ty Ext) as [Lk Tk].
  set (k := length (c_locals c6)) in *.
  assert (NBot : tx <> YBot) by (intros E; rewrite E in Rx; exact (rflat_bot _ _ _ _ Rx)).
  (* the get after the set returns the words set *)
  assert (Done : forall ws', length ws' = nflat t0 -> map typeof ws' = flat t0 ->
    (forall ls', map typeof ls' = map typeof (s_locals s2) -> frame k (s_locals s2) ls' ->
       Q (with_locals s2 ls') (rev ws' ++ st)) ->
    wp M (exec F M) (set_vars k (nflat t0)) s2 (rev ws' ++ [])
      (fun s3 st3 => st3 = [] /\ wp M (exec F M) (get_vars k (nflat t0)) s3 st Q)).
  { intros ws' Lw Tw HQ'.
    apply (wp_bind M (exec F M) (nflat t0) k ws' s2 []); [exact Lw | exact Lk | unfold nflat; rewrite Tk; exact (eq_sym Tw) |].
    intros ls' T' O' S'. split; [reflexivity |].
    rewrite <- (app_nil_r (get_vars k (nflat t0))). apply wp_get_vars.
    { cbn [with_locals s_locals]. rewrite <- (length_map typeof ls'), T', length_map. exact Lk. }
    apply wp_nil. cbn [with_locals s_locals]. rewrite S'.
    apply HQ'; [exact T' | intros i Hi; apply O'; lia]. }
  destruct (match tx with YRef _ => true | _ => false end) eqn:IsRef.
  - destruct tx; try discriminate IsRef.
    assert (Same : t0 = YRef tx -> wp M (exec F M) (coerce (YRef tx) t0 k ++ set_vars k (nflat t0)) s2 (rev ws ++ [])
      (fun s3 st3 => st3 = [] /\ wp M (exec F M) (get_vars k (nflat t0)) s3 st Q)).
    { intros ->. cbn [coerce cwords app] in *. apply Done; [exact (rflat_length _ _ _ _ _ Rx) | exact (rflat_shape _ _ _ _ _ Rx) |].
      intros ls' T' O'. exact (HQ ls' T' O'). }
    unfold jc in J. destruct ty as [| | | | | | | |y| |y|]; cbn [join] in J; try discriminate J.
    { injection J as <-. exact (Same eq_refl). }
    2: { destruct (gty_eqb tx y); [injection J as <-; exact (Same eq_refl) | discriminate J]. }
    destruct (join tx y) as [z|] eqn:Jz; cbn [option_map] in J; [| discriminate J]. injection J as <-.
    (* a carried table read as an array *)
    cbn [coerce cwords app].
    destruct ws as [|[p|p] [|]]; destruct vx; cbn [rflat] in Rx; try contradiction.
    destruct Rx as [Pp Hd]. unfold hdr in Hd. destruct Hd as (_ & Ib & _). unfold inb in Ib.
    pose proof (arena_facts _ _ _ Ar) as (Hm & _ & _).
    assert (Tk0 : nth_error (map typeof (s_locals s2)) k = Some I32).
    { rewrite Ty. destruct Ext as [[extra Ex] _]. cbn [c_locals] in Ex. rewrite Ex. unfold k.
      rewrite <- app_assoc, nth_error_app2 by lia. rewrite Nat.sub_diag. reflexivity. }
    rewrite nth_error_map in Tk0. destruct (nth_error (s_locals s2) k) as [w0|] eqn:E0; [| discriminate].
    injection Tk0 as T0.
    assert (Kl : (k < length (s_locals s2))%nat) by (apply nth_error_Some; congruence).
    cbn [rev app].
    apply wp_lset with (w := w0); [exact E0 | rewrite T0; reflexivity |].
    apply wp_lget with (w := V32 p); [cbn [with_locals s_locals]; apply nth_error_lset1_same; exact Kl |].
    apply wp_load32; [exact Pp | cbn [with_locals s_mem]; lia |].
    apply wp_lget with (w := V32 p); [cbn [with_locals s_locals]; apply nth_error_lset1_same; exact Kl |].
    apply wp_load32; [exact Pp | cbn [with_locals s_mem]; lia |].
    rewrite N.add_0_r. cbn [with_locals s_mem].
    set (s2' := with_locals s2 (lset (s_locals s2) k [V32 p])).
    assert (Ty' : map typeof (s_locals s2') = map typeof (s_locals s2))
      by (unfold s2'; cbn [with_locals s_locals]; apply (typeof_lset _ _ _ w0); [exact E0 | rewrite T0; reflexivity]).
    assert (Lk' : (k + nflat (YA z) <= length (s_locals s2'))%nat).
    { rewrite <- (length_map typeof (s_locals s2')), Ty', length_map. exact Lk. }
    assert (Tk' : map typeof (lslice (s_locals s2') k (length (flat (YA z)))) = flat (YA z)).
    { unfold s2'. cbn [with_locals s_locals flat length].
      rewrite (lslice_two _ _ (V32 p) (match nth_error (s_locals s2) (S k) with Some w => w | None => V32 0%Z end)).
      - cbn [map typeof]. f_equal. cbn [flat length] in Tk.
        destruct (nth_error (s_locals s2) (S k)) as [w1|] eqn:E1.
        + rewrite (lslice_two _ _ w0 w1 E0 E1) in Tk. cbn [map] in Tk. injection Tk as _ T1. rewrite T1. reflexivity.
        + apply nth_error_None in E1. cbn [flat] in Lk. unfold nflat in Lk. cbn [length] in Lk. lia.
      - apply nth_error_lset1_same. exact Kl.
      - rewrite nth_error_lset1_other by (exact Kl || lia).
        destruct (nth_error (s_locals s2) (S k)) as [w1|] eqn:E1; [reflexivity |].
        apply nth_error_None in E1. cbn [flat] in Lk. unfold nflat in Lk. cbn [length] in Lk. lia. }
    apply (wp_bind M (exec F M) (nflat (YA z)) k [V32 (ld (mem_bytes (s_mem s2)) (Z.to_N p) 4);
                                                V32 (ld (mem_bytes (s_mem s2)) (Z.to_N p + 4) 4)] s2' []).
    + reflexivity.
    + exact Lk'.
    + unfold nflat. rewrite Tk'. reflexivity.
    + intros ls' T' O' S'. split; [reflexivity |].
      rewrite <- (app_nil_r (get_vars k (nflat (YA z)))). apply wp_get_vars.
      { cbn [with_locals s_locals]. rewrite <- (length_map typeof ls'), T', length_map. exact Lk'. }
      apply wp_nil. unfold s2' in *. cbn [with_locals s_locals s_mem] in *. rewrite S'.
      apply HQ.
      * rewrite T', Ty'. reflexivity.
      * intros i Hi. rewrite O' by lia. apply nth_error_lset1_other; [exact Kl | lia].
  - (* not a carried table: the words are kept *)
    assert (NR : forall x, tx <> YRef x) by (intros x E; rewrite E in IsRef; discriminate IsRef).
    assert (Ft : flat tx = flat t0) by exact (GirWasmBirth.jc_flat _ _ _ J NBot NR).
    assert (Cw : cwords tx t0 (mem_bytes (s_mem s2)) ws = ws) by (destruct tx; try reflexivity; exfalso; exact (NR _ eq_refl)).
    rewrite (GirWasmBirth.coerce_nil _ _ _ NR). cbn [app].
    apply Done.
    + unfold nflat. rewrite <- Ft. exact (rflat_length _ _ _ _ _ Rx).
    + rewrite (rflat_shape _ _ _ _ _ Rx). exact Ft.
    + intros ls' T' O'. rewrite <- Cw. exact (HQ ls' T' O').
Qed.

Timeout 300 Print Assumptions branch_words.

(** ** [XMatchL]: the branch that ran *)

(** The run of branch [e] (type [t1], joined into [t]) inside a run that
    began in [s0] (top [hp0], [n0] locals kept), ending in [sf] with [stf]. *)
Definition brun (L : prim_lib) db M F cE Gs Rs G rho (e : ge) (t1 t : gty) (n0 : nat) (hp0 : N) (s0 : state)
    (st : list val) (sf : state) (stf : list val) : Prop :=
  exists ci cb co s1 hp1 s3 ws3,
    cexp L db Gs Rs e ci = Some (t1, cb, co) /\ ext co cE /\
    minv L db M cE Gs Rs G rho (length (c_locals ci)) hp1 s1 /\
    grown n0 hp0 s0 hp1 s1 /\
    seq (step M (exec F M)) cb s1 [] = ONormal s3 (rev ws3) /\
    s_mem sf = s_mem s3 /\ s_globals sf = s_globals s3 /\ stf = rev (cwords t1 t (mem_bytes (s_mem s3)) ws3) ++ st.

Local Open Scope Z_scope.
Theorem matchl_branch_run : forall L, lib_ok alloc L ->
  forall db el en ec Gs Rs c t code c' M F cE G rho s st hp sf stf,
  okA el = true -> okA en = true -> okA ec = true ->
  cexp L db Gs Rs (XMatchL el en ec) c = Some (t, code, c') -> ext c' cE ->
  minv L db M cE Gs Rs G rho (length (c_locals c)) hp s ->
  seq (step M (exec F M)) code s st = ONormal sf stf ->
  exists vl t1 t2, geval G rho el = Some vl /\ jc t1 t2 = Some t /\
    ((vl = GL [] /\ brun L db M F cE Gs Rs G rho en t1 t (length (c_locals c)) hp s st sf stf) \/
     (exists x r te tl kh kt, vl = GL (x :: r) /\ (tl = YL te \/ tl = YV te) /\
        brun L db M F cE Gs ((te, kh) :: (tl, kt) :: Rs) G (x :: GL r :: rho) ec t2 t (length (c_locals c)) hp s st sf stf)).
Proof.
  intros L Lib db el en ec Gs Rs c t code c' M F cE G rho s st hp sf stf Gl Gn Gc Hc He Hi Run.
  pose proof (sim_all_ok L Lib db el Gl) as IHl. pose proof (sim_all_ok L Lib db en Gn) as IHn.
  pose proof (sim_all_ok L Lib db ec Gc) as IHc.
  cbn [cexp] in Hc.
  destruct (cexp L db Gs Rs el c) as [[[tl cl] c1]|] eqn:E1; [| discriminate].
  destruct (IHl _ _ _ _ _ _ E1) as [X1 W1].
  destruct tl as [| | | | |xs|a1 a2|te|x|te|x|xs]; try discriminate.
  { injection Hc as <- <- <-. exfalso.
    destruct (cl_run_app _ _ _ _ _ _ _ _ Run) as (s1 & st1 & R1 & _).
    destruct (cl_wp_run _ _ _ _ _ _ _ _ (W1 M F G rho s st hp cE He Hi) R1)
      as (_ & hp1 & _ & v & ws & _ & _ & Rv). exact (rflat_bot _ _ _ _ Rv). }
  - (* cells *)
    destruct (fresh_vt I32 c1) as [kp c2] eqn:F2.
    destruct (fresh te c2) as [kh c3] eqn:F3.
    destruct (fresh_vt I32 c3) as [kt c4] eqn:F4.
    destruct (cexp L db Gs Rs en c4) as [[[t1 cn] c5]|] eqn:En; [| discriminate].
    destruct (cexp L db Gs ((te, kh) :: (YL te, kt) :: Rs) ec c5) as [[[t2 ccd] c6]|] eqn:Ec; [| discriminate].
    destruct (jc t1 t2) as [t0|] eqn:J; [| discriminate].
    destruct (fresh t0 c6) as [k c7] eqn:F7.
    injection Hc as <- <- <-.
    unfold fresh_vt in F2, F4. unfold fresh in F3, F7.
    injection F2 as <- E2. injection F3 as <- E3. injection F4 as <- E4. injection F7 as <- E7.
    assert (X2 : ext c1 c2) by (rewrite <- E2; apply ext_fresh).
    assert (X3 : ext c2 c3) by (rewrite <- E3; apply ext_fresh).
    assert (X4 : ext c3 c4) by (rewrite <- E4; apply ext_fresh).
    assert (X7 : ext c6 c7) by (rewrite <- E7; apply ext_fresh).
    destruct (IHn _ _ _ _ _ _ En) as [Xn Wn]. destruct (IHc _ _ _ _ _ _ Ec) as [Xc Wc].
    assert (L2 : length (c_locals c2) = S (length (c_locals c1))) by (rewrite <- E2; cbn; rewrite length_app; cbn; lia).
    assert (L3 : length (c_locals c3) = (length (c_locals c2) + nflat te)%nat) by (rewrite <- E3; cbn; rewrite length_app; reflexivity).
    assert (L4 : length (c_locals c4) = S (length (c_locals c3))) by (rewrite <- E4; cbn; rewrite length_app; cbn; lia).
    pose proof (ext_length _ _ X1) as L01. pose proof (ext_length _ _ Xn) as L45. pose proof (ext_length _ _ Xc) as L56.
    assert (He6 : ext c6 cE) by (eapply ext_trans; eauto).
    assert (He5 : ext c5 cE) by (eapply ext_trans; eauto).
    assert (He4 : ext c4 cE) by (eapply ext_trans; eauto).
    assert (He3 : ext c3 cE) by (eapply ext_trans; eauto).
    assert (He2 : ext c2 cE) by (eapply ext_trans; eauto).
    assert (He1 : ext c1 cE) by (eapply ext_trans; eauto).
    set (Info := fun (sx : state) (stx : list val) =>
      exists vl t1' t2', geval G rho el = Some vl /\ jc t1' t2' = Some t0 /\
        ((vl = GL [] /\ brun L db M F cE Gs Rs G rho en t1' t0 (length (c_locals c)) hp s st sx stx) \/
         (exists x r te' tl kh kt, vl = GL (x :: r) /\ (tl = YL te' \/ tl = YV te') /\
            brun L db M F cE Gs ((te', kh) :: (tl, kt) :: Rs) G (x :: GL r :: rho) ec t2' t0 (length (c_locals c)) hp s st sx stx))).
    enough (Whole : wp M (exec F M) (cl ++ [ILocalSet (length (c_locals c1)); ILocalGet (length (c_locals c1)); IEqz I32;
                     IIf None (cn ++ coerce t1 t0 (length (c_locals c6)) ++ set_vars (length (c_locals c6)) (nflat t0))
                       (load_at (length (c_locals c1)) payload te ++ set_vars (length (c_locals c2)) (nflat te) ++
                        [ILocalGet (length (c_locals c1)); ILoad I32 None 0; ILocalSet (length (c_locals c3))] ++
                        ccd ++ coerce t2 t0 (length (c_locals c6)) ++ set_vars (length (c_locals c6)) (nflat t0))] ++
                     get_vars (length (c_locals c6)) (nflat t0)) s st Info).
    { exact (cl_wp_run _ _ _ _ _ _ _ _ Whole Run). }
    apply wp_app. eapply wp_mono; [| apply (W1 M F G rho s st hp cE He1 Hi)].
    intros s1 st1 [Ht1 [hp1 [Gr1 [va [wsa [Eva [-> Ra]]]]]]].
    pose proof (minv_after _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hi L01 Ht1 Gr1) as Hi1.
    pose proof Gr1 as [_ [_ [A1 _]]]. pose proof A1 as [g1 [_ [Hm1 [H81 [H321 _]]]]].
    destruct (rflat_list _ _ _ _ _ Ra) as [p [l0 [-> [-> [Hp Hcl]]]]].
    destruct (fresh_vt_at (s_locals s1) c1 I32 cE Ht1 ltac:(rewrite E2; exact He2)) as [w0 [Ew0 Tw0]].
    assert (Hk0 : (length (c_locals c1) < length (s_locals s1))%nat) by (apply nth_error_Some; congruence).
    cbn [rev app]. apply wp_lset with (w := w0); [exact Ew0 | exact Tw0 |].
    set (s1' := with_locals s1 (lset (s_locals s1) (length (c_locals c1)) [V32 p])).
    assert (Hi1' : minv L db M cE Gs Rs G rho (length (c_locals c1)) hp1 s1')
      by (eapply minv_setl; [exact Hi1 | lia | exact Ew0 | exact Tw0]).
    assert (Ekp : nth_error (s_locals s1') (length (c_locals c1)) = Some (V32 p)) by apply nth_error_lset1_same, Hk0.
    assert (Ekp' : nth_error (s_locals s1') (length (c_locals c1)) = Some (V32 (Z.of_N (Z.to_N p))))
      by (rewrite Z2N.id by lia; exact Ekp).
    assert (Gl1 : grown (length (c_locals c1)) hp1 s1 hp1 s1')
      by (apply grown_locals; [exact A1 | apply frame_lset; [lia | exact Hk0]]).
    pose proof (minv_types _ _ _ _ _ _ _ _ _ _ _ Hi1') as Ht1'.
    apply wp_eqz_local with (a := p); [exact Ekp | exact Hp |].
    apply wp_if. rewrite wrap32_b01.
    destruct (Z.eqb_spec p 0) as [Hp0 | Hp0]; destruct l0 as [|x r]; cbn [cells] in Hcl;
      [| destruct Hcl as [Hne _]; subst p; exfalso; apply Hne; reflexivity
       | exfalso; apply Hp0; apply (f_equal Z.of_N) in Hcl; rewrite Z2N.id in Hcl by lia; exact Hcl |];
      cbn [Z.eqb Pos.eqb].
    + (* [] *)
      set (Hi5 := minv_raise _ _ _ _ _ _ _ _ _ (length (c_locals c4)) _ _ Hi1' ltac:(lia)).
      apply wp_app. eapply wp_mono; [| apply GirWasmCarriedStep.wp_record_run; apply (Wn M F G rho s1' [] hp1 cE He5 Hi5)].
      intros s3 st3 [Rn3 [Ht3 [hp3 [Gr3 [v3 [ws3 [Ev3 [-> R3]]]]]]]].
      rewrite app_nil_r in Rn3.
      eapply branch_words; [exact J | rewrite E7; exact He | exact Ht3 | exact (proj1 (proj2 (proj2 Gr3))) | exact R3 |].
      intros ls' T' O'.
      exists (GL []), t1, t2. split; [exact Eva |]. split; [exact J |]. left. split; [reflexivity |].
      exists c4, cn, c5, s1', hp1, s3, ws3.
      split; [exact En |]. split; [exact He5 |]. split; [exact Hi5 |].
      split; [eapply grown_trans; [exact L01 | exact Gr1 | exact Gl1] |].
      split; [exact Rn3 |]. split; [reflexivity |]. split; [reflexivity | reflexivity].
    + (* x :: r *)
      destruct Hcl as [_ [Hin [Hx Hr]]]. unfold inb, payload in Hin.
      apply wp_app. eapply load_at_wp; [exact Ekp' | lia | exact Hx | exact Hm1 | exact H321 |].
      intros wsx Rx.
      destruct (fresh_at (s_locals s1') c2 (flat te) cE Ht1' ltac:(rewrite E3; exact He3)) as [Lk Tk].
      apply wp_app.
      apply (wp_bind M (exec F M) (nflat te) (length (c_locals c2)) wsx s1' []);
        [exact (rflat_length _ _ _ _ _ Rx) | exact Lk | unfold nflat; rewrite Tk; symmetry; exact (rflat_shape _ _ _ _ _ Rx) |].
      intros ls2 T2 O2 S2. cbn [app].
      assert (Ekp2 : nth_error ls2 (length (c_locals c1)) = Some (V32 p)) by (rewrite O2 by lia; exact Ekp).
      apply wp_lget with (w := V32 p); [exact Ekp2 |].
      apply wp_load32; [exact Hp | change (s_mem (with_locals s1' ls2)) with (s_mem s1); lia |].
      rewrite N.add_0_r. change (s_mem (with_locals s1' ls2)) with (s_mem s1).
      set (q := ld (mem_bytes (s_mem s1)) (Z.to_N p) 4).
      destruct (fresh_vt_at ls2 c3 I32 cE ltac:(rewrite T2; exact Ht1') ltac:(rewrite E4; exact He4)) as [w1 [Ew1 Tw1]].
      assert (Hk3 : (length (c_locals c3) < length ls2)%nat) by (apply nth_error_Some; congruence).
      apply wp_lset with (w := w1); [exact Ew1 | exact Tw1 |].
      set (ls3 := lset ls2 (length (c_locals c3)) [V32 q]).
      assert (Hic : minv L db M cE Gs ((te, length (c_locals c2)) :: (YL te, length (c_locals c3)) :: Rs) G
                      (x :: GL r :: rho) (length (c_locals c5)) hp1 (with_locals s1' ls3)).
      { eapply minv_bind2 with (n := length (c_locals c1)); [exact Hi1' | lia | lia | cbn [nflat flat length]; lia | | | |].
        - unfold ls3. rewrite (typeof_lset _ _ _ w1 Ew1) by (rewrite Tw1; reflexivity). exact T2.
        - intros i Hi'. unfold ls3. rewrite nth_error_lset1_other by (exact Hk3 || lia). apply O2. lia.
        - unfold gloc. rewrite (lslice_frame (length (c_locals c3)) ls2 ls3); [rewrite S2; exact Rx | apply frame_lset; [lia | exact Hk3] | lia].
        - unfold gloc. cbn [nflat flat length]. rewrite (lslice_one _ _ (V32 q)) by (apply nth_error_lset1_same, Hk3).
          cbn [rflat]. split; [apply ld4_range | exact Hr]. }
      apply wp_app. eapply wp_mono; [| apply GirWasmCarriedStep.wp_record_run; apply (Wc M F G (x :: GL r :: rho) (with_locals s1' ls3) [] hp1 cE He6 Hic)].
      intros s3 st3 [Rc3 [Ht3 [hp3 [Gr3 [v3 [ws3 [Ev3 [-> R3]]]]]]]].
      rewrite app_nil_r in Rc3.
      eapply branch_words; [rewrite jc_comm; exact J | rewrite E7; exact He | exact Ht3 | exact (proj1 (proj2 (proj2 Gr3))) | exact R3 |].
      intros ls' T' O'.
      exists (GL (x :: r)), t1, t2. split; [exact Eva |]. split; [exact J |]. right.
      exists x, r, te, (YL te), (length (c_locals c2)), (length (c_locals c3)).
      split; [reflexivity |]. split; [left; reflexivity |].
      exists c5, ccd, c6, (with_locals s1' ls3), hp1, s3, ws3.
      split; [exact Ec |]. split; [exact He6 |]. split; [exact Hic |].
      split.
      { eapply grown_trans; [exact L01 | exact Gr1 |]. eapply grown_trans; [apply le_n | exact Gl1 |].
        apply grown_locals; [exact A1 |]. intros i Hi'. unfold ls3. rewrite nth_error_lset1_other by (exact Hk3 || lia).
        apply O2. lia. }
      split; [exact Rc3 |]. split; [reflexivity |]. split; [reflexivity | reflexivity].
  - (* an array *)
    destruct (fresh_vt I32 c1) as [kp c2] eqn:F2.
    destruct (fresh_vt I32 c2) as [kn c3] eqn:F3.
    destruct (fresh te c3) as [kh c4] eqn:F4.
    destruct (fresh (YV te) c4) as [kt c5] eqn:F5.
    destruct (cexp L db Gs Rs en c5) as [[[t1 cn] c6]|] eqn:En; [| discriminate].
    destruct (cexp L db Gs ((te, kh) :: (YV te, kt) :: Rs) ec c6) as [[[t2 ccd] c7]|] eqn:Ec; [| discriminate].
    destruct (jc t1 t2) as [t0|] eqn:J; [| discriminate].
    destruct (fresh t0 c7) as [k c8] eqn:F8.
    injection Hc as <- <- <-.
    unfold fresh_vt in F2, F3. unfold fresh in F4, F5, F8.
    injection F2 as <- E2. injection F3 as <- E3. injection F4 as <- E4. injection F5 as <- E5. injection F8 as <- E8.
    assert (X2 : ext c1 c2) by (rewrite <- E2; apply ext_fresh).
    assert (X3 : ext c2 c3) by (rewrite <- E3; apply ext_fresh).
    assert (X4 : ext c3 c4) by (rewrite <- E4; apply ext_fresh).
    assert (X5 : ext c4 c5) by (rewrite <- E5; apply ext_fresh).
    assert (X8 : ext c7 c8) by (rewrite <- E8; apply ext_fresh).
    destruct (IHn _ _ _ _ _ _ En) as [Xn Wn]. destruct (IHc _ _ _ _ _ _ Ec) as [Xc Wc].
    assert (L2 : length (c_locals c2) = S (length (c_locals c1))) by (rewrite <- E2; cbn; rewrite length_app; cbn; lia).
    assert (L3 : length (c_locals c3) = S (length (c_locals c2))) by (rewrite <- E3; cbn; rewrite length_app; cbn; lia).
    assert (L4 : length (c_locals c4) = (length (c_locals c3) + nflat te)%nat) by (rewrite <- E4; cbn; rewrite length_app; reflexivity).
    assert (L5 : length (c_locals c5) = (length (c_locals c4) + 2)%nat) by (rewrite <- E5; cbn; rewrite length_app; reflexivity).
    pose proof (ext_length _ _ X1) as L01. pose proof (ext_length _ _ Xn) as L56. pose proof (ext_length _ _ Xc) as L67.
    assert (He7 : ext c7 cE) by (eapply ext_trans; eauto).
    assert (He6 : ext c6 cE) by (eapply ext_trans; eauto).
    assert (He5 : ext c5 cE) by (eapply ext_trans; eauto).
    assert (He4 : ext c4 cE) by (eapply ext_trans; eauto).
    assert (He3 : ext c3 cE) by (eapply ext_trans; eauto).
    assert (He2 : ext c2 cE) by (eapply ext_trans; eauto).
    assert (He1 : ext c1 cE) by (eapply ext_trans; eauto).
    set (Info := fun (sx : state) (stx : list val) =>
      exists vl t1' t2', geval G rho el = Some vl /\ jc t1' t2' = Some t0 /\
        ((vl = GL [] /\ brun L db M F cE Gs Rs G rho en t1' t0 (length (c_locals c)) hp s st sx stx) \/
         (exists x r te' tl kh kt, vl = GL (x :: r) /\ (tl = YL te' \/ tl = YV te') /\
            brun L db M F cE Gs ((te', kh) :: (tl, kt) :: Rs) G (x :: GL r :: rho) ec t2' t0 (length (c_locals c)) hp s st sx stx))).
    enough (Whole : wp M (exec F M) (cl ++ [ILocalSet (length (c_locals c2)); ILocalSet (length (c_locals c1));
                     ILocalGet (length (c_locals c2)); IEqz I32;
                     IIf None (cn ++ coerce t1 t0 (length (c_locals c7)) ++ set_vars (length (c_locals c7)) (nflat t0))
                       (load_at (length (c_locals c1)) 0 te ++ set_vars (length (c_locals c3)) (nflat te) ++
                        [ILocalGet (length (c_locals c1)); IConst I32 (Z.of_N (msize te)); IBin I32 BAdd; ILocalSet (length (c_locals c4));
                         ILocalGet (length (c_locals c2)); IConst I32 1; IBin I32 BSub; ILocalSet (S (length (c_locals c4)))] ++
                        ccd ++ coerce t2 t0 (length (c_locals c7)) ++ set_vars (length (c_locals c7)) (nflat t0))] ++
                     get_vars (length (c_locals c7)) (nflat t0)) s st Info).
    { exact (cl_wp_run _ _ _ _ _ _ _ _ Whole Run). }
    apply wp_app. eapply wp_mono; [| apply (W1 M F G rho s st hp cE He1 Hi)].
    intros s1 st1 [Ht1 [hp1 [Gr1 [va [wsa [Eva [-> Ra]]]]]]].
    pose proof (minv_after _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hi L01 Ht1 Gr1) as Hi1.
    pose proof Gr1 as [_ [_ [A1 _]]]. pose proof A1 as [g1 [_ [Hm1 [H81 [H321 _]]]]].
    destruct (rflat_vec _ _ _ _ _ Ra) as [p [cnt [l0 [-> [-> [Hp [Hcnt Har]]]]]]].
    destruct Har as [[Ecnt _] [Hin Hel]]. unfold inb in Hin.
    destruct (fresh_vt_at (s_locals s1) c2 I32 cE Ht1 ltac:(rewrite E3; exact He3)) as [w0 [Ew0 Tw0]].
    assert (Hk0 : (length (c_locals c2) < length (s_locals s1))%nat) by (apply nth_error_Some; congruence).
    cbn [rev app]. apply wp_lset with (w := w0); [exact Ew0 | exact Tw0 |].
    set (sa := with_locals s1 (lset (s_locals s1) (length (c_locals c2)) [V32 cnt])).
    assert (Hia : minv L db M cE Gs Rs G rho (length (c_locals c1)) hp1 sa)
      by (eapply minv_setl; [exact Hi1 | lia | exact Ew0 | exact Tw0]).
    destruct (fresh_vt_at (s_locals sa) c1 I32 cE (minv_types _ _ _ _ _ _ _ _ _ _ _ Hia) ltac:(rewrite E2; exact He2)) as [w1 [Ew1 Tw1]].
    assert (Hk1 : (length (c_locals c1) < length (s_locals sa))%nat) by (apply nth_error_Some; congruence).
    apply wp_lset with (w := w1); [exact Ew1 | exact Tw1 |].
    set (s1' := with_locals sa (lset (s_locals sa) (length (c_locals c1)) [V32 p])).
    assert (Hi1' : minv L db M cE Gs Rs G rho (length (c_locals c1)) hp1 s1')
      by (eapply minv_setl; [exact Hia | lia | exact Ew1 | exact Tw1]).
    assert (Ekp : nth_error (s_locals s1') (length (c_locals c1)) = Some (V32 p)) by apply nth_error_lset1_same, Hk1.
    assert (Ekp' : nth_error (s_locals s1') (length (c_locals c1)) = Some (V32 (Z.of_N (Z.to_N p))))
      by (rewrite Z2N.id by lia; exact Ekp).
    assert (Ekn : nth_error (s_locals s1') (length (c_locals c2)) = Some (V32 cnt)).
    { unfold s1'. cbn [s_locals with_locals]. rewrite nth_error_lset1_other by (exact Hk1 || lia).
      unfold sa. cbn [s_locals with_locals]. apply nth_error_lset1_same, Hk0. }
    assert (Gl1 : grown (length (c_locals c1)) hp1 s1 hp1 s1').
    { change s1' with (with_locals s1 (s_locals s1')). apply grown_locals; [exact A1 |]. intros i Hi'. unfold s1', sa. cbn [s_locals with_locals].
      rewrite nth_error_lset1_other by (exact Hk1 || lia). apply nth_error_lset1_other; [exact Hk0 | lia]. }
    pose proof (minv_types _ _ _ _ _ _ _ _ _ _ _ Hi1') as Ht1'.
    apply wp_eqz_local with (a := cnt); [exact Ekn | exact Hcnt |].
    apply wp_if. rewrite wrap32_b01.
    destruct l0 as [|x r]; cbn [length] in Ecnt; subst cnt; cbn [elems] in Hel.
    + (* [] *)
      cbn [Z.eqb Pos.eqb Z.of_nat].
      set (Hi6 := minv_raise _ _ _ _ _ _ _ _ _ (length (c_locals c5)) _ _ Hi1' ltac:(lia)).
      apply wp_app. eapply wp_mono; [| apply GirWasmCarriedStep.wp_record_run; apply (Wn M F G rho s1' [] hp1 cE He6 Hi6)].
      intros s3 st3 [Rn3 [Ht3 [hp3 [Gr3 [v3 [ws3 [Ev3 [-> R3]]]]]]]].
      rewrite app_nil_r in Rn3.
      eapply branch_words; [exact J | rewrite E8; exact He | exact Ht3 | exact (proj1 (proj2 (proj2 Gr3))) | exact R3 |].
      intros ls' T' O'.
      exists (GL []), t1, t2. split; [exact Eva |]. split; [exact J |]. left. split; [reflexivity |].
      exists c5, cn, c6, s1', hp1, s3, ws3.
      split; [exact En |]. split; [exact He6 |]. split; [exact Hi6 |].
      split; [eapply grown_trans; [exact L01 | exact Gr1 | exact Gl1] |].
      split; [exact Rn3 |]. split; [reflexivity |]. split; [reflexivity | reflexivity].
    + (* x :: r *)
      replace (Z.of_nat (S (length r)) =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
      cbn [Z.eqb Pos.eqb].
      destruct Hel as [Hx Hr].
      set (sz := msize te) in *.
      assert (Hsz : (sz <= sz * N.of_nat (length (x :: r)))%N) by (cbn [length]; nia).
      apply wp_app. eapply load_at_wp with (off := 0%N); [exact Ekp' | lia | rewrite N.add_0_r; exact Hx | exact Hm1 | exact H321 |].
      intros wsx Rx.
      destruct (fresh_at (s_locals s1') c3 (flat te) cE Ht1' ltac:(rewrite E4; exact He4)) as [Lk Tk].
      apply wp_app.
      apply (wp_bind M (exec F M) (nflat te) (length (c_locals c3)) wsx s1' []);
        [exact (rflat_length _ _ _ _ _ Rx) | exact Lk | unfold nflat; rewrite Tk; symmetry; exact (rflat_shape _ _ _ _ _ Rx) |].
      intros ls2 T2 O2 S2. cbn [app].
      assert (Ekp2 : nth_error ls2 (length (c_locals c1)) = Some (V32 p)) by (rewrite O2 by lia; exact Ekp).
      assert (Ekn2 : nth_error ls2 (length (c_locals c2)) = Some (V32 (Z.of_nat (S (length r))))) by (rewrite O2 by lia; exact Ekn).
      destruct (fresh_at ls2 c4 (flat (YV te)) cE ltac:(rewrite T2; exact Ht1') ltac:(rewrite <- E5 in He5; exact He5)) as [Lk5 Tk5].
      cbn [flat length] in Lk5, Tk5.
      destruct (nth_error ls2 (length (c_locals c4))) as [wa|] eqn:Ewa; [| apply nth_error_None in Ewa; lia].
      destruct (nth_error ls2 (S (length (c_locals c4)))) as [wb|] eqn:Ewb; [| apply nth_error_None in Ewb; lia].
      rewrite (lslice_two _ _ wa wb Ewa Ewb) in Tk5. cbn [map] in Tk5. injection Tk5 as Twa Twb.
      assert (Hl4 : (S (length (c_locals c4)) < length ls2)%nat) by (apply nth_error_Some; congruence).
      apply wp_add32 with (a := p); [exact Ekp2 | exact Hp | lia |].
      apply wp_lset with (w := wa); [exact Ewa | exact Twa |].
      set (q := wrap I32 (p + Z.of_N sz)).
      assert (Eq : q = p + Z.of_N sz) by (apply wrap_small; rewrite modulus32; cbn [length] in Hin; lia).
      apply wp_sub32 with (a := Z.of_nat (S (length r)));
        [cbn [s_locals with_locals]; rewrite nth_error_lset1_other by lia; exact Ekn2 | lia | lia |].
      apply wp_lset with (w := wb); [cbn [s_locals with_locals]; rewrite nth_error_lset1_other by lia; exact Ewb | exact Twb |].
      set (n1 := wrap I32 (Z.of_nat (S (length r)) - 1)).
      assert (En1 : n1 = Z.of_nat (length r)) by (unfold n1; rewrite wrap_small by (rewrite modulus32; lia); lia).
      set (ls3 := lset (lset ls2 (length (c_locals c4)) [V32 q]) (S (length (c_locals c4))) [V32 n1]).
      assert (O3 : forall i, (i < length (c_locals c4))%nat -> nth_error ls3 i = nth_error ls2 i).
      { intros i Hi'. unfold ls3. rewrite nth_error_lset1_other by (rewrite ?lset1_length; lia).
        apply nth_error_lset1_other; lia. }
      assert (Hic : minv L db M cE Gs ((te, length (c_locals c3)) :: (YV te, length (c_locals c4)) :: Rs) G
                      (x :: GL r :: rho) (length (c_locals c6)) hp1 (with_locals s1' ls3)).
      { eapply minv_bind2 with (n := length (c_locals c1)); [exact Hi1' | lia | lia | cbn [nflat flat length]; lia | | | |].
        - unfold ls3. rewrite (typeof_lset _ _ _ wb) by (rewrite ?nth_error_lset1_other by lia; first [exact Ewb | exact Twb]).
          rewrite (typeof_lset _ _ _ wa Ewa) by exact Twa. exact T2.
        - intros i Hi'. rewrite O3 by lia. apply O2. lia.
        - unfold gloc. rewrite (lslice_ext ls3 ls2); [rewrite S2; exact Rx |]. intros i Hi'. apply O3. lia.
        - unfold gloc. cbn [nflat flat length].
          rewrite (lslice_two _ _ (V32 q) (V32 n1)).
          + cbn [rflat]. rewrite Eq, En1. split; [lia |]. split; [lia |].
            replace (Z.to_N (p + Z.of_N sz)) with (Z.to_N p + sz)%N by lia.
            split; [split; [reflexivity | lia] |]. split; [unfold inb; cbn [length] in Hin; lia | exact Hr].
          + unfold ls3. rewrite nth_error_lset1_other by (rewrite ?lset1_length; lia). apply nth_error_lset1_same. lia.
          + unfold ls3. apply nth_error_lset1_same. rewrite lset1_length; lia. }
      apply wp_app. eapply wp_mono; [| apply GirWasmCarriedStep.wp_record_run; apply (Wc M F G (x :: GL r :: rho) (with_locals s1' ls3) [] hp1 cE He7 Hic)].
      intros s3 st3 [Rc3 [Ht3 [hp3 [Gr3 [v3 [ws3 [Ev3 [-> R3]]]]]]]].
      rewrite app_nil_r in Rc3.
      eapply branch_words; [rewrite jc_comm; exact J | rewrite E8; exact He | exact Ht3 | exact (proj1 (proj2 (proj2 Gr3))) | exact R3 |].
      intros ls' T' O'.
      exists (GL (x :: r)), t1, t2. split; [exact Eva |]. split; [exact J |]. right.
      exists x, r, te, (YV te), (length (c_locals c3)), (length (c_locals c4)).
      split; [reflexivity |]. split; [right; reflexivity |].
      exists c6, ccd, c7, (with_locals s1' ls3), hp1, s3, ws3.
      split; [exact Ec |]. split; [exact He7 |]. split; [exact Hic |].
      split.
      { eapply grown_trans; [exact L01 | exact Gr1 |]. eapply grown_trans; [apply le_n | exact Gl1 |].
        apply grown_locals; [exact A1 |]. intros i Hi'. rewrite O3 by lia. apply O2. lia. }
      split; [exact Rc3 |]. split; [reflexivity |]. split; [reflexivity | reflexivity].
Qed.

Timeout 300 Print Assumptions matchl_branch_run.
Local Open Scope N_scope.

(** ** Sort-free table pipelines and their types *)

(** A vector whose rows come from named tables (no sort decides its type). *)
Inductive vsf : list nat -> ge -> Prop :=
| vsf_tolist : forall g, vsf [g] (XPrim PToList [XGlob g])
| vsf_merge : forall gs minus ts a b, vsf gs a -> okA b = true -> vsf gs (XPrim (mv_prim minus ts) [a; b]).

Inductive tsf : list nat -> ge -> Prop :=
| tsf_glob : forall g, tsf [g] (XGlob g)
| tsf_arr : forall gs e, vsf gs e -> tsf gs (XPrim PArr [e])
| tsf_matchl : forall gs1 gs2 l n c, okA l = true -> tsf gs1 n -> tsf gs2 c -> tsf (gs1 ++ gs2) (XMatchL l n c).

Lemma vsf_vpipe : forall gs e, vsf gs e -> vpipe gs e.
Proof. intros gs e P. induction P; constructor; assumption. Qed.

Lemma tsf_okA : forall gs e, tsf gs e -> okA e = true.
Proof.
  intros gs e P. induction P.
  - reflexivity.
  - cbn [okA prim_okA2 prim_okA forallb]. rewrite (vpipe_okA _ _ (vsf_vpipe _ _ H)). reflexivity.
  - cbn [okA]. rewrite H, IHP1, IHP2. reflexivity.
Qed.

(** The globals named are tables of rows [YT a]. *)
Definition gtyped (Gs : list (gty * nat)) (a : list gty) (gs : list nat) : Prop :=
  forall g, In g gs -> exists t k, nth_error Gs g = Some (t, k) /\ (t = YA (YT a) \/ t = YRef (YT a)).

Lemma gtyped_app : forall Gs a gs1 gs2, gtyped Gs a (gs1 ++ gs2) -> gtyped Gs a gs1 /\ gtyped Gs a gs2.
Proof. intros Gs a gs1 gs2 H. split; intros g Hg; apply H; apply in_or_app; auto. Qed.

Lemma vsf_ty : forall db gs e, vsf gs e -> forall Gs Rs c a t code c', gtyped Gs a gs ->
  cexp proved_lib_st db Gs Rs e c = Some (t, code, c') -> t = YBot \/ t = YV (YT a).
Proof.
  intros db gs e P. induction P as [g | gs minus ts ea eb Pa IH Gb]; intros Gs Rs c a t code c' Ty Comp.
  - destruct (Ty g (or_introl eq_refl)) as (tg & kg & Eg & Etg).
    rewrite cexp_prim_gen in Comp by (intros x y [E _]; discriminate E).
    cbn [cexps cexp] in Comp. rewrite Eg in Comp. cbn [obind] in Comp.
    unfold cprim in Comp. cbn [reads_tables andb existsb orb] in Comp.
    destruct Etg as [-> | ->]; cbn [is_ref] in Comp.
    + unfold cprim0 in Comp. cbn [existsb gty_eqb orb] in Comp. unfold lib_call in Comp.
      destruct (pl_inst proved_lib_st PToList [YA (YT a)]) as [[rt f]|] eqn:I; [| discriminate].
      destruct (tolist_inst _ _ _ I) as (x & Ex & -> & _). injection Ex as <-. injection Comp as <- _ _. right; reflexivity.
    + destruct (view_args [YRef (YT a)] c) as [vc c1]. unfold cprim0 in Comp. cbn [map as_arr existsb gty_eqb orb] in Comp.
      unfold lib_call in Comp.
      destruct (pl_inst proved_lib_st PToList [YA (YT a)]) as [[rt f]|] eqn:I; [| discriminate].
      destruct (tolist_inst _ _ _ I) as (x & Ex & -> & _). injection Ex as <-. injection Comp as <- _ _. right; reflexivity.
  - destruct (gty_eqb t YBot) eqn:Bt; [left; exact (GirWasmProof.gty_eqb_eq _ _ Bt) |].
    assert (NB : t <> YBot) by (intros ->; discriminate Bt).
    destruct (merge_compile_inv _ _ _ _ _ _ _ _ _ _ _ _ Comp NB)
      as (ta & tb & ca & cb & c1 & c2 & f & Ea & Eb & Ta & Tb & Inst & _ & _).
    destruct (IH _ _ _ _ _ _ _ Ty Ea) as [-> | ->]; [contradiction |].
    right. exact (merge_vec_rt _ _ _ _ _ _ Inst).
Qed.

Lemma jc_tab : forall a t1 t2 t, forallb WasmRows.flat_col a = true ->
  (t1 = YBot \/ t1 = YA (YT a) \/ t1 = YRef (YT a)) -> (t2 = YBot \/ t2 = YA (YT a) \/ t2 = YRef (YT a)) ->
  jc t1 t2 = Some t -> t = YBot \/ t = YA (YT a) \/ t = YRef (YT a).
Proof.
  intros a t1 t2 t Fl H1 H2 J.
  pose proof (load_join_self (YT a)) as Jaa.
  destruct H1 as [-> | [-> | ->]]; destruct H2 as [-> | [-> | ->]]; cbn [jc join] in J;
    try (injection J as <-; auto; fail).
  - cbn [join] in Jaa. rewrite Jaa in J. injection J as <-. auto.
  - cbn [join] in Jaa. rewrite Jaa in J. injection J as <-. auto.
  - cbn [join] in Jaa. rewrite Jaa in J. injection J as <-. auto.
  - rewrite GirWasmProof.gty_eqb_refl in J. injection J as <-. auto.
Qed.

Lemma tsf_ty : forall db gs e, tsf gs e -> forall Gs Rs c a t code c', forallb WasmRows.flat_col a = true -> gtyped Gs a gs ->
  cexp proved_lib_st db Gs Rs e c = Some (t, code, c') -> t = YBot \/ t = YA (YT a) \/ t = YRef (YT a).
Proof.
  intros db gs e P. induction P as [g | gs e Pv | gs1 gs2 l n cc Gl Pn IHn Pc IHc]; intros Gs Rs c a t code c' Fl Ty Comp.
  - destruct (Ty g (or_introl eq_refl)) as (tg & kg & Eg & Etg).
    cbn [cexp] in Comp. rewrite Eg in Comp. injection Comp as <- _ _. destruct Etg as [-> | ->]; auto.
  - rewrite cexp_prim_gen in Comp by (intros x y [E _]; discriminate E).
    cbn [cexps] in Comp.
    destruct (cexp proved_lib_st db Gs Rs e c) as [[[te ce] ci]|] eqn:Ee; [| discriminate].
    cbn beta iota in Comp.
    destruct (vsf_ty _ _ _ Pv _ _ _ _ _ _ _ Ty Ee) as [-> | ->].
    + unfold cprim, cprim0 in Comp. cbn [reads_tables andb existsb gty_eqb orb] in Comp.
      injection Comp as <- _ _. left; reflexivity.
    + unfold cprim, cprim0 in Comp. cbn [reads_tables andb existsb gty_eqb orb] in Comp. unfold lib_call in Comp.
      change (pl_inst proved_lib_st PArr [YV (YT a)]) with (proved_inst_st PArr [YV (YT a)]) in Comp.
      unfold proved_inst_st, proved_inst in Comp. injection Comp as <- _ _. right; left; reflexivity.
  - apply gtyped_app in Ty as [Ty1 Ty2].
    cbn [cexp] in Comp.
    destruct (cexp proved_lib_st db Gs Rs l c) as [[[tl cl] c1]|] eqn:E1; [| discriminate].
    destruct tl as [| | | | |xs|a1 a2|te|x|te|x|xs]; try discriminate.
    + injection Comp as <- _ _. left; reflexivity.
    + destruct (fresh_vt I32 c1) as [kp c2]. destruct (fresh te c2) as [kh c3]. destruct (fresh_vt I32 c3) as [kt c4].
      destruct (cexp proved_lib_st db Gs Rs n c4) as [[[t1 cn] c5]|] eqn:En; [| discriminate].
      destruct (cexp proved_lib_st db Gs ((te, kh) :: (YL te, kt) :: Rs) cc c5) as [[[t2 ccd] c6]|] eqn:Ec; [| discriminate].
      destruct (jc t1 t2) as [t0|] eqn:J; [| discriminate].
      destruct (fresh t0 c6) as [k c7]. injection Comp as <- _ _.
      exact (jc_tab _ _ _ _ Fl (IHn _ _ _ _ _ _ _ Fl Ty1 En) (IHc _ _ _ _ _ _ _ Fl Ty2 Ec) J).
    + destruct (fresh_vt I32 c1) as [kp c2]. destruct (fresh_vt I32 c2) as [kn c3].
      destruct (fresh te c3) as [kh c4]. destruct (fresh (YV te) c4) as [kt c5].
      destruct (cexp proved_lib_st db Gs Rs n c5) as [[[t1 cn] c6]|] eqn:En; [| discriminate].
      destruct (cexp proved_lib_st db Gs ((te, kh) :: (YV te, kt) :: Rs) cc c6) as [[[t2 ccd] c7]|] eqn:Ec; [| discriminate].
      destruct (jc t1 t2) as [t0|] eqn:J; [| discriminate].
      destruct (fresh t0 c7) as [k c8]. injection Comp as <- _ _.
      exact (jc_tab _ _ _ _ Fl (IHn _ _ _ _ _ _ _ Fl Ty1 En) (IHc _ _ _ _ _ _ _ Fl Ty2 Ec) J).
Qed.

Timeout 300 Print Assumptions tsf_ty.

(** ** Provenance of a table pipeline's result *)

Definition tprov (lo : N) (m0 : N -> byte) (ls0 : list val) (Gs : list (gty * nat)) (gs : list nat)
    (m : N -> byte) (hp : N) (t : gty) (ws : list val) (v : gv) : Prop :=
  match t with
  | YA te => dprov lo m0 ls0 Gs gs m hp te ws v
  | YRef te => exists g k, In g gs /\ nth_error Gs g = Some (YRef te, k) /\ ws = lslice ls0 k 1
  | _ => True
  end.

(** From a later start (a branch's) back to the pipeline's start. *)
Lemma tprov_back : forall lo lo1 m0 m1 ls0 ls1 Gs G gs m hp t ws v n,
  lo <= lo1 -> frame n ls0 ls1 -> mbound n Gs -> same_below lo m0 m1 ->
  menv m0 lo ls0 Gs G ->
  tprov lo1 m1 ls1 Gs gs m hp t ws v -> tprov lo m0 ls0 Gs gs m hp t ws v.
Proof.
  intros lo lo1 m0 m1 ls0 ls1 Gs G gs m hp t ws v n Le Fr B Sb Env H.
  assert (Sl : forall g t' k, nth_error Gs g = Some (t', k) -> lslice ls1 k (nflat t') = lslice ls0 k (nflat t')).
  { intros g t' k E. apply (lslice_frame n). exact Fr.
    unfold mbound in B. rewrite Forall_forall in B. exact (B _ (nth_error_In _ _ E)). }
  destruct t; cbn [tprov] in H |- *; try exact I.
  - destruct H as [Bv | (g & Hg & [(t' & k & E & Ew) | (te & k & p & E & Ep & Ew)])].
    + left. exact (born_vector_lower _ _ _ _ _ _ _ Le Bv).
    + right. exists g. split; [exact Hg |]. left. exists t', k. split; [exact E |]. rewrite Ew. exact (Sl _ _ _ E).
    + right. exists g. split; [exact Hg |]. right. exists te, k, p. split; [exact E |].
      pose proof (Sl _ _ _ E) as Sk. change (nflat (YRef te)) with 1%nat in Sk. rewrite Sk in Ep.
      split; [exact Ep |]. rewrite Ew.
      destruct (menv_nth _ _ _ _ _ _ _ Env E) as (vg & _ & Rg). unfold gloc in Rg. cbn [fst snd] in Rg.
      change (nflat (YRef te)) with 1%nat in Rg. rewrite Ep in Rg.
      destruct vg; cbn [rflat] in Rg; try contradiction.
      destruct Rg as [Pp Hd]. unfold hdr in Hd. destruct Hd as (_ & Ib & _). unfold inb in Ib.
      f_equal; [| f_equal]; f_equal; apply ld_shift; intros i Hi; apply Sb; lia.
  - destruct H as (g & k & Hg & E & Ew). exists g, k. split; [exact Hg |]. split; [exact E |].
    rewrite Ew. exact (Sl _ _ _ E).
Qed.

Lemma dprov_vrows : forall lo m0 ls0 Gs gs m hp te ws v v', vrows v = vrows v' ->
  dprov lo m0 ls0 Gs gs m hp te ws v -> dprov lo m0 ls0 Gs gs m hp te ws v'.
Proof. intros lo m0 ls0 Gs gs m hp te ws v v' E H. unfold dprov in *. rewrite <- E. exact H. Qed.

Lemma glob_words : forall M F Gs g t k s st sf stf, nth_error Gs g = Some (t, k) ->
  (k + nflat t <= length (s_locals s))%nat ->
  seq (step M (exec F M)) (get_vars k (nflat t)) s st = ONormal sf stf ->
  sf = s /\ stf = rev (lslice (s_locals s) k (nflat t)) ++ st.
Proof.
  intros M F Gs g t k s st sf stf E Kl Run.
  assert (W : wp M (exec F M) (get_vars k (nflat t)) s st
    (fun s0 st0 => s0 = s /\ st0 = rev (lslice (s_locals s) k (nflat t)) ++ st))
    by (rewrite <- (app_nil_r (get_vars _ _)); apply wp_get_vars; [exact Kl | apply wp_nil; auto]).
  exact (cl_wp_run _ _ _ _ _ _ _ _ W Run).
Qed.

Theorem tsf_prov : forall db gs e, tsf gs e ->
  forall Gs Rs c a t code c' M F cE G rho s st hp sf stf,
  forallb WasmRows.flat_col a = true -> gtyped Gs a gs ->
  cexp proved_lib_st db Gs Rs e c = Some (t, code, c') -> ext c' cE ->
  minv proved_lib_st db M cE Gs Rs G rho (length (c_locals c)) hp s ->
  seq (step M (exec F M)) code s st = ONormal sf stf ->
  exists hp' v ws, grown (length (c_locals c)) hp s hp' sf /\ stf = rev ws ++ st /\ geval G rho e = Some v /\
    rflat (mem_bytes (s_mem sf)) hp' t ws v /\
    tprov hp (mem_bytes (s_mem s)) (s_locals s) Gs gs (mem_bytes (s_mem sf)) hp' t ws v.
Proof.
  intros db gs e P. induction P as [g | gs e Pv | gs1 gs2 l n cc Gl Pn IHn Pc IHc];
    intros Gs Rs c a t code c' M F cE G rho s st hp sf stf Fl Ty Comp Ext Inv Run.
  - (* a global *)
    destruct (sim_run proved_lib_st proved_lib_st_ok db (XGlob g) Gs Rs c t code c' M F cE G rho s st hp sf stf
      eq_refl Comp Ext Inv Run) as (_ & hp' & v & ws & Gr & Stack & Ev & Rv).
    exists hp', v, ws. do 4 (split; [assumption |]).
    destruct (Ty g (or_introl eq_refl)) as (tg & kg & Eg & Etg).
    cbn [cexp] in Comp. rewrite Eg in Comp. injection Comp as <- <- <-.
    pose proof Inv as (_ & TyS & _ & _ & _ & _ & BG & _).
    assert (Kg : (kg + nflat tg <= length (s_locals s))%nat).
    { unfold mbound in BG. rewrite Forall_forall in BG. pose proof (BG _ (nth_error_In _ _ Eg)) as B0. cbn [fst snd] in B0.
      pose proof (ext_length _ _ Ext) as Lc. rewrite <- (length_map typeof (s_locals s)), TyS. lia. }
    destruct (glob_words _ _ _ _ _ _ _ _ _ _ Eg Kg Run) as [-> Out].
    rewrite Stack in Out. apply rev_words in Out.
    destruct Etg as [-> | ->]; cbn [tprov].
    + right. exists g. split; [left; reflexivity |]. left. exists (YA (YT a)), kg. split; [exact Eg | exact Out].
    + exists g, kg. split; [left; reflexivity |]. split; [exact Eg | exact Out].
  - (* an array of a vector pipeline *)
    pose proof (tsf_okA _ _ (tsf_arr _ _ Pv)) as Good.
    destruct (sim_run proved_lib_st proved_lib_st_ok db _ _ _ _ _ _ _ M F cE G rho s st hp sf stf
      Good Comp Ext Inv Run) as (_ & hp' & v & ws & Gr & Stack & Ev & Rv).
    exists hp', v, ws. do 4 (split; [assumption |]).
    pose proof Comp as Comp0.
    rewrite cexp_prim_gen in Comp by (intros x y [E _]; discriminate E).
    cbn [cexps] in Comp.
    destruct (cexp proved_lib_st db Gs Rs e c) as [[[te ce] ci]|] eqn:Ee; [| discriminate].
    cbn beta iota in Comp.
    destruct (vsf_ty _ _ _ Pv _ _ _ _ _ _ _ Ty Ee) as [-> | ->].
    { unfold cprim, cprim0 in Comp. cbn [reads_tables andb existsb gty_eqb orb] in Comp.
      injection Comp as <- _ _. exact I. }
    unfold cprim, cprim0 in Comp. cbn [reads_tables andb existsb gty_eqb orb] in Comp. unfold lib_call in Comp.
    change (pl_inst proved_lib_st PArr [YV (YT a)]) with (proved_inst_st PArr [YV (YT a)]) in Comp.
    unfold proved_inst_st, proved_inst in Comp. injection Comp as <- <- <-.
    cbn [tprov].
    pose proof Inv as (Mod & _).
    assert (Exti : ext ci cE) by (eapply ext_trans; [apply ext_inst | exact Ext]).
    rewrite app_nil_r in Run.
    destruct (cl_run_app _ _ _ _ _ _ _ _ Run) as (s1 & st1 & R1 & R2).
    destruct (vpipe_prov _ _ _ (vsf_vpipe _ _ Pv) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (flat_flatish _ Fl) Ee Exti Inv R1)
      as (_ & hp1 & v1 & ws1 & Gr1 & St1 & Ev1 & Rv1 & D1).
    apply seq1_call in R2.
    destruct (rflat_YV_ws _ _ _ _ _ Rv1) as (p & cnt & l & -> & ->).
    rewrite St1 in R2.
    destruct (arr_id_normal _ _ _ _ _ _ _ _ _ (mod_ok_inst _ _ _ _ _ Mod Ext) R2) as [-> Out].
    assert (Eh : hp' = hp1) by (eapply GirWasmFootSim.arena_top; [exact (proj1 (proj2 (proj2 Gr))) | exact (proj1 (proj2 (proj2 Gr1)))]).
    subst hp'. rewrite Stack in Out. apply rev_words in Out. subst ws.
    rewrite geval_prim in Ev. cbn [gevals] in Ev. rewrite Ev1 in Ev. cbn [prim_sem] in Ev. injection Ev as <-.
    eapply dprov_vrows; [| exact D1]. reflexivity.
  - (* a match on a list *)
    pose proof (tsf_ty _ _ _ (tsf_matchl _ _ _ _ _ Gl Pn Pc) _ _ _ _ _ _ _ Fl Ty Comp) as Tt.
    apply gtyped_app in Ty as [Ty1 Ty2].
    pose proof (tsf_okA _ _ Pn) as Gn. pose proof (tsf_okA _ _ Pc) as Gc.
    assert (Good : okA (XMatchL l n cc) = true) by (cbn [okA]; rewrite Gl, Gn, Gc; reflexivity).
    destruct (sim_run proved_lib_st proved_lib_st_ok db _ _ _ _ _ _ _ M F cE G rho s st hp sf stf
      Good Comp Ext Inv Run) as (_ & hp' & v & ws & Gr & Stack & Ev & Rv).
    exists hp', v, ws. do 4 (split; [assumption |]).
    destruct (matchl_branch_run proved_lib_st proved_lib_st_ok db _ _ _ _ _ _ _ _ _ M F cE G rho s st hp sf stf
      Gl Gn Gc Comp Ext Inv Run) as (vl & t1 & t2 & Evl & Jt & Br).
    pose proof Inv as (_ & _ & _ & _ & Env & _ & BG & _).
    (* the branch's provenance, at the match's start *)
    assert (Fin : forall tx ty gsb s1 hp1 s3 hp3 ws3 v3 n1,
      (jc tx ty = Some t \/ jc ty tx = Some t) -> incl gsb (gs1 ++ gs2) ->
      grown (length (c_locals c)) hp s hp1 s1 -> grown n1 hp1 s1 hp3 s3 ->
      rflat (mem_bytes (s_mem s3)) hp3 tx ws3 v3 ->
      tprov hp1 (mem_bytes (s_mem s1)) (s_locals s1) Gs gsb (mem_bytes (s_mem s3)) hp3 tx ws3 v3 ->
      (tx = YBot \/ tx = YA (YT a) \/ tx = YRef (YT a)) ->
      s_mem sf = s_mem s3 -> s_globals sf = s_globals s3 -> ws = cwords tx t (mem_bytes (s_mem s3)) ws3 -> v = v3 ->
      tprov hp (mem_bytes (s_mem s)) (s_locals s) Gs (gs1 ++ gs2) (mem_bytes (s_mem sf)) hp' t ws v).
    { intros tx ty gsb s1 hp1 s3 hp3 ws3 v3 n1 J Inc Gr1 Gr3 Rx TP Etx Ms Gs3 Ew Ev3.
      assert (Eh : hp' = hp3).
      { eapply GirWasmFootSim.arena_top; [exact (proj1 (proj2 (proj2 Gr))) |].
        rewrite Gs3, Ms. exact (proj1 (proj2 (proj2 Gr3))). }
      subst hp' v. rewrite Ms.
      destruct Gr1 as (Fr1 & _ & _ & [Sb1 Le1]). destruct Gr3 as (_ & _ & _ & [Sb3 Le3]).
      assert (Sb : same_below hp (mem_bytes (s_mem s)) (mem_bytes (s_mem s3))).
      { intros x Hx. rewrite Sb3 by lia. exact (Sb1 x Hx). }
      destruct Etx as [-> | [-> | ->]]; [exfalso; exact (rflat_bot _ _ _ _ Rx) | |].
      - assert (Et : t = YA (YT a)).
        { destruct Tt as [-> | [-> | ->]]; [| reflexivity |];
            destruct J as [J | J]; destruct ty; cbn [jc join] in J; try discriminate J;
            repeat match type of J with
            | option_map _ ?x = Some _ => destruct x; cbn [option_map] in J; try discriminate J
            | (if ?x then _ else _) = Some _ => destruct x; try discriminate J
            end. }
        subst t. cbn [cwords] in Ew. subst ws.
        cbn [tprov] in TP |- *.
        apply (dprov_incl _ _ _ _ gsb); [exact Inc |].
        exact (tprov_back hp hp1 _ _ _ _ Gs G gsb _ hp3 (YA (YT a)) ws3 v3 _ Le1 Fr1 BG Sb1 Env TP).
      - destruct Tt as [-> | [-> | ->]].
        + exact I.
        + (* the carried table read through its header *)
          cbn [cwords] in Ew. cbn [tprov] in TP |- *.
          destruct TP as (g & k & Hg & Eg & Ews3).
          destruct (menv_nth _ _ _ _ _ _ _ Env Eg) as (vg & _ & Rg). unfold gloc in Rg. cbn [fst snd] in Rg.
          pose proof (lslice_frame (length (c_locals c)) (s_locals s) (s_locals s1) k (nflat (YRef (YT a))) Fr1) as Sk.
          assert (Kb : (k + nflat (YRef (YT a)) <= length (c_locals c))%nat).
          { unfold mbound in BG. rewrite Forall_forall in BG. exact (BG _ (nth_error_In _ _ Eg)). }
          specialize (Sk Kb). change (nflat (YRef (YT a))) with 1%nat in Sk, Rg.
          destruct (lslice (s_locals s) k 1) as [|[p|p] [|]] eqn:Sl; destruct vg; cbn [rflat] in Rg; try contradiction.
          destruct Rg as [Pp Hd]. unfold hdr in Hd. destruct Hd as (_ & Ib & _). unfold inb in Ib.
          right. exists g. split; [exact (Inc g Hg) |]. right. exists (YT a), k, p.
          split; [exact Eg |]. split; [exact Sl |].
          rewrite Ew, Ews3, Sk. cbn [cwords].
          f_equal; [| f_equal]; f_equal; apply ld_shift; intros i Hi; apply Sb; lia.
        + cbn [cwords] in Ew. subst ws. cbn [tprov] in TP |- *.
          destruct TP as (g & k & Hg & Eg & Ews3). exists g, k. split; [exact (Inc g Hg) |]. split; [exact Eg |].
          rewrite Ews3. apply (lslice_frame (length (c_locals c))); [exact Fr1 |].
          unfold mbound in BG. rewrite Forall_forall in BG. exact (BG _ (nth_error_In _ _ Eg)). }
    destruct Br as [[-> (ci & cb & co & s1 & hp1 & s3 & ws3 & Ecn & Xco & Inv1 & Gr1 & Rn & Ms & Gs3 & Stk)]
                  | (x & r & te & tl & kh & kt & -> & Htl & (ci & cb & co & s1 & hp1 & s3 & ws3 & Ecn & Xco & Inv1 & Gr1 & Rn & Ms & Gs3 & Stk))].
    + destruct (IHn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fl Ty1 Ecn Xco Inv1 Rn)
        as (hp3 & v3 & ws3' & Gr3 & St3 & Ev3 & Rv3 & TP3).
      rewrite app_nil_r in St3. apply (f_equal (@rev val)) in St3. rewrite !rev_involutive in St3. subst ws3'.
      pose proof (tsf_ty _ _ _ Pn _ _ _ _ _ _ _ Fl Ty1 Ecn) as Tt1.
      rewrite Stack in Stk. apply rev_words in Stk.
      assert (Ev' : v = v3).
      { cbn [geval] in Ev. rewrite Evl in Ev. rewrite Ev3 in Ev. injection Ev as <-. reflexivity. }
      exact (Fin t1 t2 gs1 s1 hp1 s3 hp3 ws3 v3 _ (or_introl Jt) (incl_appl _ (incl_refl _)) Gr1 Gr3 Rv3 TP3 Tt1 Ms Gs3 Stk Ev').
    + destruct (IHc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fl Ty2 Ecn Xco Inv1 Rn)
        as (hp3 & v3 & ws3' & Gr3 & St3 & Ev3 & Rv3 & TP3).
      rewrite app_nil_r in St3. apply (f_equal (@rev val)) in St3. rewrite !rev_involutive in St3. subst ws3'.
      pose proof (tsf_ty _ _ _ Pc _ _ _ _ _ _ _ Fl Ty2 Ecn) as Tt2.
      rewrite Stack in Stk. apply rev_words in Stk.
      assert (Ev' : v = v3).
      { cbn [geval] in Ev. rewrite Evl in Ev. rewrite Ev3 in Ev. injection Ev as <-. reflexivity. }
      exact (Fin t2 t1 gs2 s1 hp1 s3 hp3 ws3 v3 _ (or_intror Jt) (incl_appr _ (incl_refl _)) Gr1 Gr3 Rv3 TP3 Tt2 Ms Gs3 Stk Ev').
Qed.

Timeout 300 Print Assumptions tsf_prov.

(** ** [PArr] of a vector pipeline, or of a list of rows *)

Theorem arrv_prov : forall db gs e Gs Rs c a code c' M F cE G rho s st hp sf stf,
  vpipe gs e -> flatish a = true ->
  cexp proved_lib_st db Gs Rs (XPrim PArr [e]) c = Some (YA (YT a), code, c') -> ext c' cE ->
  minv proved_lib_st db M cE Gs Rs G rho (length (c_locals c)) hp s ->
  seq (step M (exec F M)) code s st = ONormal sf stf ->
  exists hp' v ws, grown (length (c_locals c)) hp s hp' sf /\ stf = rev ws ++ st /\ geval G rho (XPrim PArr [e]) = Some v /\
    rflat (mem_bytes (s_mem sf)) hp' (YA (YT a)) ws v /\
    dprov hp (mem_bytes (s_mem s)) (s_locals s) Gs gs (mem_bytes (s_mem sf)) hp' (YT a) ws v.
Proof.
  intros db gs e Gs Rs c a code c' M F cE G rho s st hp sf stf Pv Fi Comp Ext Inv Run.
  assert (Good : okA (XPrim PArr [e]) = true)
    by (cbn [okA prim_okA2 prim_okA forallb]; rewrite (vpipe_okA _ _ Pv); reflexivity).
  destruct (sim_run proved_lib_st proved_lib_st_ok db _ _ _ _ _ _ _ M F cE G rho s st hp sf stf
    Good Comp Ext Inv Run) as (_ & hp' & v & ws & Gr & Stack & Ev & Rv).
  exists hp', v, ws. do 4 (split; [assumption |]).
  rewrite cexp_prim_gen in Comp by (intros x y [E _]; discriminate E).
  cbn [cexps] in Comp.
  destruct (cexp proved_lib_st db Gs Rs e c) as [[[te ce] ci]|] eqn:Ee; [| discriminate].
  cbn beta iota in Comp.
  destruct (vpipe_type _ _ _ Pv _ _ _ _ _ _ Ee) as [-> | [x ->]].
  { unfold cprim, cprim0 in Comp. cbn [reads_tables andb existsb gty_eqb orb] in Comp. injection Comp as Et _ _. discriminate Et. }
  unfold cprim, cprim0 in Comp. cbn [reads_tables andb existsb gty_eqb orb] in Comp. unfold lib_call in Comp.
  change (pl_inst proved_lib_st PArr [YV x]) with (proved_inst_st PArr [YV x]) in Comp.
  unfold proved_inst_st, proved_inst in Comp. injection Comp as Ex <- <-. subst x.
  pose proof Inv as (Mod & _).
  assert (Exti : ext ci cE) by (eapply ext_trans; [apply ext_inst | exact Ext]).
  rewrite app_nil_r in Run.
  destruct (cl_run_app _ _ _ _ _ _ _ _ Run) as (s1 & st1 & R1 & R2).
  destruct (vpipe_prov _ _ _ Pv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fi Ee Exti Inv R1)
    as (_ & hp1 & v1 & ws1 & Gr1 & St1 & Ev1 & Rv1 & D1).
  apply seq1_call in R2.
  destruct (rflat_YV_ws _ _ _ _ _ Rv1) as (p & cnt & l & -> & ->).
  rewrite St1 in R2.
  destruct (arr_id_normal _ _ _ _ _ _ _ _ _ (mod_ok_inst _ _ _ _ _ Mod Ext) R2) as [-> Out].
  assert (Eh : hp' = hp1) by (eapply GirWasmFootSim.arena_top; [exact (proj1 (proj2 (proj2 Gr))) | exact (proj1 (proj2 (proj2 Gr1)))]).
  subst hp'. rewrite Stack in Out. apply rev_words in Out. subst ws.
  rewrite geval_prim in Ev. cbn [gevals] in Ev. rewrite Ev1 in Ev. cbn [prim_sem] in Ev. injection Ev as <-.
  eapply dprov_vrows; [| exact D1]. reflexivity.
Qed.

Lemma flat_inline : forall a, forallb WasmRows.flat_col a = true -> inline_tree (YT a) = true.
Proof.
  intros a H. cbn [inline_tree]. rewrite forallb_forall in H |- *. intros t Ht.
  apply flat_col_inline. exact (H t Ht).
Qed.

(** [PArr] of a list of flat rows: a fresh array, its rows copies of the list's. *)
Theorem arrl_born : forall db e Gs Rs c a ce ci code c' M F cE G rho s st hp sf stf,
  okA e = true -> forallb WasmRows.flat_col a = true ->
  cexp proved_lib_st db Gs Rs e c = Some (YL (YT a), ce, ci) ->
  cexp proved_lib_st db Gs Rs (XPrim PArr [e]) c = Some (YA (YT a), code, c') -> ext c' cE ->
  minv proved_lib_st db M cE Gs Rs G rho (length (c_locals c)) hp s ->
  seq (step M (exec F M)) code s st = ONormal sf stf ->
  exists hp' v ws, grown (length (c_locals c)) hp s hp' sf /\ stf = rev ws ++ st /\ geval G rho (XPrim PArr [e]) = Some v /\
    rflat (mem_bytes (s_mem sf)) hp' (YA (YT a)) ws v /\
    born_vector hp (mem_bytes (s_mem sf)) hp' (YV (YT a)) ws (GL (vrows v)).
Proof.
  intros db e Gs Rs c a ce ci code c' M F cE G rho s st hp sf stf Ge Fl Ee Comp Ext Inv Run.
  assert (Good : okA (XPrim PArr [e]) = true) by (cbn [okA prim_okA2 prim_okA forallb]; rewrite Ge; reflexivity).
  destruct (sim_run proved_lib_st proved_lib_st_ok db _ _ _ _ _ _ _ M F cE G rho s st hp sf stf
    Good Comp Ext Inv Run) as (_ & hp' & v & ws & Gr & Stack & Ev & Rv).
  exists hp', v, ws. do 4 (split; [assumption |]).
  rewrite cexp_prim_gen in Comp by (intros x y [E _]; discriminate E).
  cbn [cexps] in Comp. rewrite Ee in Comp. cbn beta iota in Comp.
  unfold cprim, cprim0 in Comp. cbn [reads_tables andb existsb gty_eqb orb] in Comp. unfold lib_call in Comp.
  destruct (pl_inst proved_lib_st PArr [YL (YT a)]) as [[rt f]|] eqn:Inst; [| discriminate].
  injection Comp as -> <- <-.
  (* the instance: [f_arr_list] at the rows' size *)
  assert (Sizes : f = f_arr_list (YT a) /\ 0 < msize (YT a) /\ msize (YT a) < 2 ^ 31 /\ msize (YT a) mod 8 = 0).
  { change (proved_inst_st PArr [YL (YT a)] = Some (YA (YT a), f)) in Inst.
    unfold proved_inst_st in Inst. destruct (proved_inst PArr [YL (YT a)]) as [[r0 f0]|] eqn:E0.
    - injection Inst; intros; subst. cbn [proved_inst] in E0.
      destruct (arr_list_ready (YT a)) eqn:R; [| discriminate].
      injection E0; intros; subst. apply arr_list_ready_spec in R as (_ & P & B & D). auto.
    - cbn [st_inst] in Inst. destruct (arr_ptr_ready (YT a)) eqn:R; [| discriminate].
      injection Inst; intros; subst. apply arr_ptr_ready_spec in R as (_ & P & B & D). auto. }
  destruct Sizes as (-> & Pos & Sm & M8).
  pose proof Inv as (Mod & _).
  assert (Exti : ext ci cE) by (eapply ext_trans; [apply ext_inst | exact Ext]).
  rewrite app_nil_r in Run.
  destruct (cl_run_app _ _ _ _ _ _ _ _ Run) as (s1 & st1 & R1 & R2).
  destruct (sim_run proved_lib_st proved_lib_st_ok db _ _ _ _ _ _ _ M F cE G rho s st hp s1 st1 Ge Ee Exti Inv R1)
    as (_ & hp1 & v1 & ws1 & Gr1 & St1 & Ev1 & Rv1).
  apply seq1_call in R2.
  destruct (rflat_YL_ws _ _ _ _ _ Rv1) as (pl & l & -> & ->).
  rewrite St1 in R2. cbn [rev app] in R2.
  destruct (arr_list_normal_origin M (YT a) _ s1 st hp1 pl l F sf stf (flat_inline _ Fl) Pos Sm M8
    (mod_ok_alloc _ _ _ Mod) (mod_ok_inst _ _ _ _ _ Mod Ext) (proj1 (proj2 (proj2 Gr1))) Rv1 R2)
    as (hp3 & p & cnt & Loc & Glo & Out & Ar3 & Le3 & Same3 & Res3 & Fresh3 & Cap3 & Copies).
  assert (Eh : hp' = hp3) by (eapply GirWasmFootSim.arena_top; [exact (proj1 (proj2 (proj2 Gr))) | exact Ar3]).
  subst hp3. rewrite Stack in Out. change (V32 cnt :: V32 p :: st) with (rev [V32 p; V32 cnt] ++ st) in Out.
  apply rev_words in Out. subst ws.
  rewrite geval_prim in Ev. cbn [gevals] in Ev. rewrite Ev1 in Ev. cbn [prim_sem] in Ev. injection Ev as <-.
  exists (YT a), p, cnt, l, (mem_bytes (s_mem s1)), hp1. cbn [vrows].
  do 3 (split; [reflexivity |]).
  pose proof (proj2 (proj2 (proj2 (proj2 Gr1)))) as Le1.
  split; [lia |]. split; [exact Cap3 |]. split; [exact Fresh3 |]. split; [exact Same3 | exact Copies].
Qed.

Timeout 300 Print Assumptions arrv_prov.
Timeout 300 Print Assumptions arrl_born.

(** ** Records: a tuple's first field, read back by a projection *)

Lemma rflats_split : forall m lim ts ws vs, rflats m lim ts ws vs ->
  ws = concat (split_ws ts ws) /\ Forall2 (fun t w => map typeof w = flat t) ts (split_ws ts ws) /\
  List.length vs = List.length ts /\
  forall d t w v, nth_error ts d = Some t -> nth_error (split_ws ts ws) d = Some w -> nth_error vs d = Some v ->
    rflat m lim t w v.
Proof.
  intros m lim ts. induction ts as [|t ts IH]; intros ws vs H; destruct vs as [|v vs]; cbn [rflats] in H;
    try contradiction.
  - subst ws. split; [reflexivity |]. split; [constructor |]. split; [reflexivity |]. intros [|d]; discriminate.
  - destruct H as [H0 H]. destruct (IH _ _ H) as (E & Ty & Lv & Hv).
    cbn [split_ws concat]. split; [rewrite <- E; symmetry; apply firstn_skipn |].
    split; [constructor; [apply (rflat_shape _ _ _ _ _ H0) | exact Ty] |].
    split; [cbn; lia |].
    intros [|d] t' w v'; cbn [nth_error]; [intros E1 E2 E3; injection E1 as <-; injection E2 as <-; injection E3 as <-; exact H0 |].
    exact (Hv d t' w v').
Qed.

Lemma fbytes_ya_ld : forall m b te x y,
  read_bytes m b (N.to_nat (msize (YA te))) = fbytes m (YA te) [V32 x; V32 y] ->
  (0 <= x < 2 ^ 32)%Z -> (0 <= y < 2 ^ 32)%Z -> ld m b 4 = x /\ ld m (b + 4) 4 = y.
Proof.
  intros m b te x y H Hx Hy. assert (E8 : N.to_nat (msize (YA te)) = (4 + 4)%nat) by reflexivity.
  rewrite E8 in H. cbn [fbytes] in H.
  rewrite read_bytes_split in H.
  assert (Hl : length (read_bytes m b 4) = length (le_bytes 4 (wrap I32 x))) by (rewrite read_bytes_length, le_bytes_length; reflexivity).
  pose proof (f_equal (firstn 4) H) as H1'. pose proof (f_equal (skipn 4) H) as H2'.
  rewrite firstn_app, firstn_all2, Nat.sub_diag, firstn_O, app_nil_r in H1' by (rewrite read_bytes_length; lia).
  rewrite firstn_app, firstn_all2, Nat.sub_diag, firstn_O, app_nil_r in H1' by (rewrite le_bytes_length; lia).
  rewrite skipn_app, skipn_all2, Nat.sub_diag, skipn_O in H2' by (rewrite read_bytes_length; lia).
  rewrite skipn_app, skipn_all2, Nat.sub_diag, skipn_O in H2' by (rewrite le_bytes_length; lia).
  assert (H0 : read_bytes m b 4 = le_bytes 4 (wrap I32 x) /\ read_bytes m (b + N.of_nat 4) 4 = le_bytes 4 (wrap I32 y))
    by (split; assumption). clear H H1' H2' Hl. rename H0 into H.
  destruct H as [H1 H2]. unfold ld. rewrite H1, le4 by exact Hx.
  replace (b + N.of_nat 4) with (b + 4) in H2 by lia. rewrite H2, le4 by exact Hy. auto.
Qed.

Theorem tup_first_run : forall L, lib_ok alloc L ->
  forall db Gs g te kg es c ts cm c2 M F cE G s st sf stf hp p cnt v,
  forallb okA es = true -> nth_error Gs g = Some (YA te, kg) ->
  cexp L db Gs [] (XTup (XGlob g :: es)) c = Some (YT ts, cm, c2) -> Forall (fun t => fb_indep t = true) ts ->
  ext c2 cE -> minv L db M cE Gs [] G [] (length (c_locals c)) hp s ->
  lslice (s_locals s) kg 2 = [V32 p; V32 cnt] ->
  rflat (mem_bytes (s_mem s)) hp (YA te) [V32 p; V32 cnt] v ->
  seq (step M (exec F M)) cm s st = ONormal sf stf ->
  exists hp1, stf = V32 (Z.of_N hp1) :: st /\ hp <= hp1 /\
    ld (mem_bytes (s_mem sf)) hp1 4 = p /\ ld (mem_bytes (s_mem sf)) (hp1 + 4) 4 = cnt.
Proof.
  intros L Lib db Gs g te kg es c ts cm c2 M F cE G s st sf stf hp p cnt v Ges Eg Comp Fb Ext Inv Sl Rv Run.
  rewrite cexp_tup in Comp. cbn [cexps] in Comp. rewrite cl_cexp_glob, Eg in Comp. cbn beta iota in Comp.
  destruct (cexps L db Gs [] es c) as [[[ts' codes] c1]|] eqn:Es; [| discriminate].
  cbn beta iota in Comp.
  destruct (mk_record (YA te :: ts') c1) as [mk c3] eqn:Em. injection Comp as <- <- <-.
  pose proof Inv as (Mod & Ty & Ar & _ & _ & _ & BG & _).
  assert (Sims : Forall (fun e => forall c t code c', cexp L db Gs [] e c = Some (t, code, c') ->
    sim L db Gs [] e c t code c') es).
  { apply Forall_forall. intros e He. intros c0 t0 code0 c0' E0. apply (sim_all_ok L Lib db e); [| exact E0].
    exact (proj1 (forallb_forall _ _) Ges e He). }
  destruct (cexps_sim _ _ _ _ _ _ _ _ _ Sims Es) as [X1 W1].
  pose proof (proj1 (mk_record_ok _ _ _ _ Em)) as X2.
  assert (Ext1 : ext c1 cE) by (eapply ext_trans; eassumption).
  assert (Kg : (kg + nflat (YA te) <= length (s_locals s))%nat).
  { unfold mbound in BG. rewrite Forall_forall in BG. pose proof (BG _ (nth_error_In _ _ Eg)) as B0. cbn [fst snd] in B0.
    pose proof (ext_length _ _ (ext_trans _ _ _ X1 Ext1)) as Lc. rewrite <- (length_map typeof (s_locals s)), Ty. lia. }
  lazymatch type of Run with seq ?R ?code0 s st = ?o =>
    change (seq R (get_vars kg (nflat (YA te)) ++ (codes ++ mk)) s st = o) in Run end.
  destruct (cl_run_app _ _ _ _ _ _ _ _ Run) as (s1 & st1 & R1 & R').
  destruct (glob_words _ _ _ _ _ _ _ _ _ _ Eg Kg R1) as [-> ->].
  destruct (cl_run_app _ _ _ _ _ _ _ _ R') as (s2 & st2 & R2 & R3).
  change (nflat (YA te)) with 2%nat in R2. rewrite Sl in R2.
  destruct (cl_wp_run _ _ _ _ _ _ _ _ (W1 M F G [] s _ hp cE Ext1 Inv) R2)
    as (Ty2 & hp2 & Gr2 & vs & wss & Evs & St2 & Rs2).
  subst st2.
  destruct (rflats_split _ _ _ _ _ Rs2) as (Ew & Tw & Lv & Hv).
  set (wl := [V32 p; V32 cnt] :: split_ws ts' wss).
  assert (Stk : rev wss ++ rev [V32 p; V32 cnt] ++ st = rev (concat wl) ++ st).
  { unfold wl. cbn [concat]. rewrite rev_app_distr, <- app_assoc, <- Ew. reflexivity. }
  rewrite Stk in R3.
  assert (Rva : rflat (mem_bytes (s_mem s2)) hp2 (YA te) [V32 p; V32 cnt] v)
    by (eapply rflat_mono; [exact (proj2 (proj2 (proj2 Gr2))) | exact Rv]).
  pose proof (mk_record_wf _ _ _ _ Em M F s2 st hp2 cE wl (v :: vs) Ext (mod_ok_alloc _ _ _ Mod) Ty2
    (proj1 (proj2 (proj2 Gr2))) Fb
    ltac:(constructor; [exact (rflat_shape _ _ _ _ _ Rv) | exact Tw])
    ltac:(cbn; lia)
    ltac:(intros [|d] t0 w0 v0 E1 E2 E3; cbn [nth_error] in E1, E2, E3;
          [injection E1 as <-; injection E2 as <-; injection E3 as <-; exact Rva | exact (Hv d t0 w0 v0 E1 E2 E3)])) as W3.
  destruct (cl_wp_run _ _ _ _ _ _ _ _ W3 R3) as (_ & Gr3 & Out & Wf).
  exists hp2. split; [exact Out |]. split; [exact (proj2 (proj2 (proj2 (proj2 Gr2)))) |].
  cbn [wfields] in Wf. destruct Wf as [Wf0 _].
  replace (up (galign (YA te)) 0) with 0 in Wf0 by reflexivity. rewrite N.add_0_r in Wf0.
  destruct (rflat_YA _ _ _ _ _ Rv) as (p' & c' & rows & Ew' & _ & Pp & (Cc & C32) & _).
  injection Ew' as <- <-.
  exact (fbytes_ya_ld _ _ _ _ _ Wf0 Pp ltac:(lia)).
Qed.

Timeout 300 Print Assumptions tup_first_run.

(** A projection of a record global's array field: the field's words. *)
Theorem proj_glob_run : forall L db Gs Rs n i g ts kg c te code c' M F cE G rho s st hp sf stf,
  nth_error Gs g = Some (YT ts, kg) ->
  cexp L db Gs Rs (XProj n i (XGlob g)) c = Some (YA te, code, c') -> ext c' cE ->
  minv L db M cE Gs Rs G rho (length (c_locals c)) hp s ->
  seq (step M (exec F M)) code s st = ONormal sf stf ->
  exists prec off, lslice (s_locals s) kg 1 = [V32 prec] /\ nth_error ts i = Some (YA te) /\
    nth_error (offsets 0 ts) i = Some off /\ s_mem sf = s_mem s /\
    stf = rev [V32 (ld (mem_bytes (s_mem s)) (Z.to_N prec + off) 4);
               V32 (ld (mem_bytes (s_mem s)) (Z.to_N prec + (off + 4)) 4)] ++ st.
Proof.
  intros L db Gs Rs n i g ts kg c te code c' M F cE G rho s st hp sf stf Eg Comp Ext Inv Run.
  cbn [cexp] in Comp. rewrite Eg in Comp. cbn [obind] in Comp.
  destruct (Nat.eqb (length ts) n) eqn:Ln; [| discriminate].
  destruct (nth_error ts i) as [ti|] eqn:Ei; [| discriminate].
  destruct (nth_error (offsets 0 ts) i) as [off|] eqn:Eo; [| discriminate].
  unfold fresh_vt in Comp. cbn [obind] in Comp. injection Comp as -> <- <-.
  pose proof Inv as (_ & Ty & Ar & _ & Env & _ & BG & _).
  destruct (menv_nth _ _ _ _ _ _ _ Env Eg) as (vg & Evg & Rg). unfold gloc in Rg. cbn [fst snd] in Rg.
  change (nflat (YT ts)) with 1%nat in Rg.
  destruct (lslice (s_locals s) kg 1) as [|[prec|prec] [|]] eqn:Sl; destruct vg; cbn [rflat] in Rg; try contradiction.
  destruct Rg as [Pp Fl].
  destruct (flds_nth _ _ _ _ _ _ _ _ Fl Ei Eo) as (x & Ex & Rx).
  assert (Ib : Z.to_N prec + off + 8 <= hp)
    by (destruct x; cbn [rmem] in Rx; try contradiction; destruct Rx as [Ib _]; unfold inb in Ib; exact Ib).
  pose proof (arena_facts _ _ _ Ar) as (Hm & _ & _).
  exists prec, off. split; [reflexivity |]. split; [reflexivity |]. split; [first [reflexivity | exact Eo] |].
  assert (Kg : (kg + 1 <= length (s_locals s))%nat).
  { unfold mbound in BG. rewrite Forall_forall in BG. pose proof (BG _ (nth_error_In _ _ Eg)) as B0. cbn [fst snd] in B0.
    change (nflat (YT ts)) with 1%nat in B0.
    destruct Ext as [[extra Ex'] _]. cbn [c_locals] in Ex'.
    rewrite <- (length_map typeof (s_locals s)), Ty, Ex', !length_app. cbn [List.length]. lia. }
  set (kp := length (c_locals c)).
  assert (Tk : nth_error (map typeof (s_locals s)) kp = Some I32).
  { rewrite Ty. destruct Ext as [[extra Ex'] _]. cbn [c_locals] in Ex'. rewrite Ex'. unfold kp.
    rewrite <- app_assoc, nth_error_app2 by lia. rewrite Nat.sub_diag. reflexivity. }
  rewrite nth_error_map in Tk. destruct (nth_error (s_locals s) kp) as [w0|] eqn:E0; [| discriminate].
  injection Tk as T0.
  assert (Kl : (kp < length (s_locals s))%nat) by (apply nth_error_Some; congruence).
  assert (W : wp M (exec F M) (get_vars kg (nflat (YT ts)) ++ [ILocalSet kp] ++ load_at kp off (YA te)) s st
    (fun s0 st0 => s_mem s0 = s_mem s /\
       st0 = rev [V32 (ld (mem_bytes (s_mem s)) (Z.to_N prec + off) 4);
                  V32 (ld (mem_bytes (s_mem s)) (Z.to_N prec + (off + 4)) 4)] ++ st)).
  { apply wp_get_vars; [exact Kg |]. change (nflat (YT ts)) with 1%nat. rewrite Sl. cbn [rev app load_at].
    apply wp_lset with (w := w0); [exact E0 | rewrite T0; reflexivity |].
    apply wp_lget with (w := V32 prec); [cbn [with_locals s_locals]; apply nth_error_lset1_same; exact Kl |].
    apply wp_load32; [exact Pp | cbn [with_locals s_mem]; lia |].
    apply wp_lget with (w := V32 prec); [cbn [with_locals s_locals]; apply nth_error_lset1_same; exact Kl |].
    apply wp_load32; [exact Pp | cbn [with_locals s_mem]; lia |].
    apply wp_nil. cbn [with_locals s_mem]. split; reflexivity. }
  destruct (cl_wp_run _ _ _ _ _ _ _ _ W Run) as [Ms Out]. split; [exact Ms | exact Out].
Qed.

Timeout 300 Print Assumptions proj_glob_run.
