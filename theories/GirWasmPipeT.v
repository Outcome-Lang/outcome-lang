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
From OC Require Import GirWasmAlloc.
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
    s_mem sf = s_mem s3 /\ stf = rev (cwords t1 t (mem_bytes (s_mem s3)) ws3) ++ st.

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
      split; [exact Rn3 |]. split; [reflexivity | reflexivity].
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
      split; [exact Rc3 |]. split; [reflexivity | reflexivity].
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
      split; [exact Rn3 |]. split; [reflexivity | reflexivity].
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
      split; [exact Rc3 |]. split; [reflexivity | reflexivity].
Qed.

Timeout 300 Print Assumptions matchl_branch_run.
Local Open Scope N_scope.
