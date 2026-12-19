(** * The carried step's suffix with tables, for a general library

    [GirWasmCarriedProvedSuffix] closes [step_suffix_save] for [proved_lib],
    whose steps have no table. Here the suffix of a step WITH tables, for
    any library [L] that has no in-place insertion instance: the next
    tables are the arrays the definitions computed ([XGlob]s of array
    type), so the suffix is the record of the outputs and the arrays, the
    row results' epilogue ([rows_epi]) and the header stores ([tabs_out]).

    Static facts first (the plan's table types, the tables are globals,
    the inputs' base survives the prologue), then the suffix run. *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From Stdlib Require Import Strings.Byte.
From OC Require Import GirWasmKeepViewObl Types Order Expr Rules Plan Gir GirGen GirFrame WasmSub WasmCodec GirWasm GirWasmProof
  GirWasmFrag GirWasmMem GirWasmSim GirWasmSimAll GirWasmLoop GirWasmLoopSim GirWasmTick GirWasmTickOut
  GirWasmFoot GirWasmFootSim GirWasmFootCons GirWasmFootAll GirWasmFootUnion GirWasmFootOut GirWasmLibFoot
  GirWasmCarried GirWasmCarriedImg GirWasmCarriedInput GirWasmCarriedOwn GirWasmCarriedEntry GirWasmCarriedPrefix
  GirWasmCarriedScanValue GirWasmCarriedStepObl GirWasmCarriedKeepMem GirWasmCarriedKeepTrack GirWasmCarriedKeepRun
  GirWasmCarriedStep GirWasmCarriedTail GirWasmFootOutCode GirWasmCarriedProvedSuffix
  GirWasmCarriedLib GirWasmCons GirWasmCarriedIns GirWasmCarriedInsFoot GirWasmWrites GirWasmCarriedCounts
  GirWasmCarriedHdr GirWasmCarriedLoad GirWasmCarriedLoadOwn GirWasmCarriedLayout GirWasmCarriedFoot
  GirProof GirWasmCarriedLoadClose GirWasmFootMem GirWasmCarriedRowPatch GirWasmCarriedScan
  WasmLib WasmLibFoot GirWasmCarriedProvedStep.
Import ListNotations.
Local Open Scope N_scope.
Set Default Timeout 20.

(** ** The plan's table types (the compiler's check) *)

Lemma plan_tables_checked : forall L q p, plan_static L q p ->
  forallb tab_type_ok (combine (cp_tgs p) (si_sts q)) = true /\ forallb row_size_ok (si_sts q) = true.
Proof.
  intros L q p Static.
  pose proof Static as (_ & _ & _ & _ & Main & _ & Tabs & Fresh & _ & _ & _ & _ & Defs & Exps & _ & _ & _ & _ & _ & Code & _).
  destruct Code as (Step & Input & tc & cc & cx & mk & cr & kr & c3 & c4 & epi & c5 & te & c6 & c7 & c8 & c9 & c10 &
    Ec & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Tg & Lts & _ & _).
  assert (Les : List.length (cp_es p) = List.length (si_outs q))
    by (rewrite <- Lts; symmetry; exact (cexps_length _ _ _ _ _ _ _ _ _ Exps)).
  destruct (cstep_var_split_code _ _ _ _ _ _ _ _ _ _ _ Main Les Step)
    as (Gi & ip & c0 & Gt & tp & ct & ks & c & Gs & cd & c1 & ts & ce & c2 & tc' & cc' & cx' &
      mk' & cr' & kr' & c3' & kf' & c4' & epi' & kh' & c5' & te' & kp' & c6' & ke' & c7' & kscan' & c8' &
      kl' & c9' & kd' & c10' & kq' & Ei & Et & Ek & Ed & Ee & Ec' & _ & _ & _ & _ & _ &
      _ & _ & _ & _ & _ & _ & _ & _ & _ & Tty & Rsz & _ & _ & _).
  rewrite Input in Ei. injection Ei as <- <- <-.
  rewrite Tabs in Et. injection Et as <- <- <-.
  rewrite Fresh in Ek. injection Ek as <- <-.
  rewrite Defs in Ed. injection Ed as <- <- <-.
  rewrite Exps in Ee. injection Ee as <- <- <-.
  rewrite Ec in Ec'. injection Ec' as <- <- <-.
  rewrite Tg. split; [exact Tty | exact Rsz].
Qed.

Lemma tab_type_ok_nth : forall tgs sts k t tys,
  forallb tab_type_ok (combine tgs sts) = true -> List.length tgs = List.length sts ->
  nth_error tgs k = Some t -> nth_error sts k = Some tys ->
  t = YA (tab_ty tys) \/ t = YRef (tab_ty tys).
Proof.
  intros tgs sts k t tys H L Et Es.
  assert (Ec : nth_error (combine tgs sts) k = Some (t, tys)).
  { exact (nth_error_combine' tgs sts k t tys Et Es). }
  rewrite forallb_forall in H. specialize (H _ (nth_error_In _ _ Ec)).
  unfold tab_type_ok in H. cbn [fst snd] in H.
  destruct t; try discriminate; apply gty_eqb_eq in H; subst; [left | right]; reflexivity.
Qed.

Lemma row_size_nth : forall sts k tys, forallb row_size_ok sts = true -> nth_error sts k = Some tys ->
  msize (tab_ty tys) < 2 ^ 32.
Proof.
  intros sts k tys H E. rewrite forallb_forall in H. specialize (H _ (nth_error_In _ _ E)).
  unfold row_size_ok in H. apply N.ltb_lt in H. exact H.
Qed.

(** ** Without an insertion instance, every next table is a global *)

Definition no_insertion (L : prim_lib) : Prop := forall ts ats, pl_inst L (PInsRows ts) ats = None.

Lemma ins_frame_none : forall L, no_insertion L -> pinsrows_frame L.
Proof. intros L N tys tl f M k F s st hp j ws old ins s' st' E. rewrite N in E. discriminate. Qed.

Lemma ins_frameF_none : forall L, no_insertion L -> pinsrows_frameF L.
Proof. intros L N tys tl f M k F s st hp j ws old ins s' st' E. rewrite N in E. discriminate. Qed.

Definition is_tab_ty (t : gty) : bool := match t with YA _ | YRef _ => true | _ => false end.

(** Without an instance, an insertion compiles only as [unreachable]. *)
Lemma cexp_ins_bot : forall L db Gs Rs ts es c t code c', no_insertion L ->
  cexp L db Gs Rs (XPrim (PInsRows ts) es) c = Some (t, code, c') -> t = YBot.
Proof.
  intros L db Gs Rs ts es c t code c' N H.
  rewrite cexp_prim_gen in H by (intros a0 b0 [E0 _]; discriminate E0).
  destruct (cexps L db Gs Rs es c) as [[[ats codes] c1]|]; [| discriminate].
  cbn beta iota in H.
  destruct (cprim L (PInsRows ts) ats c1) as [[[rt cp] c2]|] eqn:Ec; [| discriminate].
  injection H as <- _ _.
  unfold cprim in Ec. cbn [reads_tables andb] in Ec.
  unfold cprim0 in Ec. destruct (existsb (gty_eqb YBot) ats).
  - injection Ec as <- _ _. reflexivity.
  - cbn beta iota in Ec. unfold lib_call in Ec. rewrite N in Ec. discriminate.
Qed.

Lemma tables_globs : forall L db Gs tables c tc cc cx, no_insertion L ->
  Forall carried_tail_expr tables -> cexps L db Gs [] tables c = Some (tc, cc, cx) ->
  forallb is_tab_ty tc = true -> exists gl, tables = map XGlob gl.
Proof.
  intros L db Gs tables. induction tables as [|e es IH]; intros c tc cc cx N Ft Ec Ht; [exists []; reflexivity |].
  inversion Ft as [| e0 es0 Te Fes]; subst.
  rewrite cexps_cons in Ec.
  destruct (cexp L db Gs [] e c) as [[[t code] c1]|] eqn:Ee; [| discriminate].
  destruct (cexps L db Gs [] es c1) as [[[ts codes] c2]|] eqn:Es; [| discriminate].
  injection Ec as <- <- <-. cbn [forallb] in Ht. apply andb_true_iff in Ht as [Ht Hts].
  destruct (IH c1 ts codes c2 N Fes Es Hts) as [gl Egl].
  destruct e as [i0 | i | g0 | a0 b0 | l0 b0 | c0 a0 b0 | l0 | n0 i0 a0 | a0 | a0 | a0 l0 r0 | | h0 t0 |
    l0 i0 b0 | lo hi i0 b0 | n0 s0 c0 b0 | a0 b0 | l0 n0 c0 | p0 es0 |];
    try (cbn [carried_tail_expr] in Te; contradiction).
  - exists (i :: gl). rewrite Egl. reflexivity.
  - (* an insertion: the library has no instance *)
    exfalso. destruct p0; cbn [carried_tail_expr] in Te; try contradiction.
    rewrite (cexp_ins_bot _ _ _ _ _ _ _ _ _ _ N Ee) in Ht. discriminate Ht.
Qed.

(** ** The prologue keeps the inputs' base (local 0) *)

Lemma prologue_frame : forall M F sts c0 Gt pro ct ks c cE s st k v,
  tab_globals 0 sts c0 = (Gt, pro, ct) -> fresh_i32s (List.length sts) ct = (ks, c) -> ext c cE ->
  map typeof (s_locals s) = c_locals cE ->
  tab_hdr (List.length sts) <= mem_size (s_mem s) -> tab_hdr (List.length sts) < 2 ^ 32 ->
  (k < List.length (c_locals c0))%nat -> lv s k v ->
  wp M (exec F M) (pro ++ counts_pro 0 ks) s st
    (fun s' st' => st' = st /\ lv s' k v /\ s_globals s' = s_globals s).
Proof.
  intros M F sts c0 Gt pro ct ks c cE s st k v Tabs Fresh X Ty Hm H32 Hk Kv.
  destruct (tab_globals_static _ _ _ _ _ _ Tabs) as [Ect [Lt Et]].
  destruct (fresh_i32s_static _ _ _ _ Fresh) as [Eks Ec].
  assert (Lks : List.length ks = List.length sts) by (rewrite Eks, length_seq; reflexivity).
  assert (Lct : List.length (c_locals ct) = (List.length (c_locals c0) + List.length sts)%nat)
    by (rewrite Ect; cbn; rewrite length_app, repeat_length; reflexivity).
  assert (Lc : List.length (c_locals c) = (List.length (c_locals ct) + List.length sts)%nat)
    by (rewrite Ec; cbn; rewrite length_app, repeat_length; reflexivity).
  assert (Krange : forall k', In k' ks -> (List.length (c_locals ct) <= k' < List.length (c_locals c))%nat).
  { intros k' Hk'. rewrite Eks in Hk'. apply in_seq in Hk'. rewrite Lc. exact Hk'. }
  destruct X as [[extra EX] RestX].
  assert (Ktype : forall k', In k' ks -> nth_error (c_locals cE) k' = Some I32).
  { intros k' Hk'. pose proof (Krange k' Hk') as Kr. rewrite EX.
    rewrite nth_error_app1 by lia. rewrite Ec. cbn [c_locals].
    rewrite nth_error_app2 by lia. apply nth_error_repeat. rewrite Lc in Kr. lia. }
  assert (FreshTy : map typeof (s_locals s) = c_locals c0 ++ repeat I32 (List.length sts) ++
    (repeat I32 (List.length sts) ++ extra)).
  { rewrite Ty, EX, Ec, Ect. cbn [c_locals]. now rewrite <- !app_assoc. }
  destruct (fresh_types _ c0 _ _ FreshTy) as [Room SlotTy]. rewrite repeat_length in Room, SlotTy.
  apply wp_app. apply (tab_globals_wp M (exec F M) sts 0 c0 Gt pro ct s st _ Tabs Room SlotTy).
  - intros i Hi. unfold heap_base, tab_hdr, tab_base in *. lia.
  - intros ls1 T1 Other Local.
    set (s1 := with_locals s ls1).
    assert (Typed : forall k', In k' ks -> exists z, lv s1 k' (V32 z)).
    { intros k' Hk'. destruct (ltyp s1 (c_locals cE) k' I32 ltac:(cbn [s1 with_locals s_locals]; congruence)
        (Ktype k' Hk')) as [w [W Tw]]. destruct w; [eauto | discriminate]. }
    replace (counts_pro 0 ks) with (counts_pro 0 ks ++ []) by apply app_nil_r.
    apply counts_pro_wp.
    + rewrite Lks. cbn [Nat.add]. exact Hm.
    + rewrite Lks. exact H32.
    + exact Typed.
    + apply wp_nil. split; [reflexivity |]. split.
      * unfold lv. rewrite counts_state_local_other
          by (first [exact Typed | intro Hin; pose proof (Krange _ Hin); lia]).
        cbn [s1 with_locals s_locals]. rewrite Other by (left; exact Hk). exact Kv.
      * rewrite counts_state_globals. reflexivity.
Qed.

(** The prefix keeps local 0 and the globals' tail, and raises the top. *)
Lemma prefix_frame_tab {gen rep} : forall L q p F s st, lib_ok alloc L -> lib_okF alloc L ->
  step_pre_by gen rep L q -> plan_static L q p ->
  step_reached q p F (cp_ip p ++ cp_prefix p) s st ->
  lv s 0 (V32 (Z.of_nat (si_base q))) /\ tl (s_globals s) = V32 (Z.of_N (si_top q)) :: si_tail q /\
  exists hpx, nth_error (s_globals s) 0 = Some (V32 (Z.of_N hpx)) /\ si_hp q <= hpx.
Proof.
  intros L q p F s st Lib LibF Pre Static Reach.
  assert (W : wp (si_module q) (exec F (si_module q)) (cp_ip p ++ cp_prefix p)
    (entry_state q p) []
    (fun s' _ => lv s' 0 (V32 (Z.of_nat (si_base q))) /\ tl (s_globals s') = V32 (Z.of_N (si_top q)) :: si_tail q /\
       exists hpx, nth_error (s_globals s') 0 = Some (V32 (Z.of_N hpx)) /\ si_hp q <= hpx)).
  { apply wp_app.
    eapply wp_mono; [| exact (wp_and _ _ _ _ _ _ _ (step_input_wp L q p F Pre Static)
      (input_local0 L q p F Pre Static))].
    intros s0 st0 [Ready L0].
    pose proof Static as (_ & _ & _ & _ & _ & _ & Tabs & Fresh & X & X2 & Hd & He & Defs & Exps & Mod & Start & B & Y & Flat & Code & DataTail).
    pose proof Pre as (_ & _ & _ & _ & FlatS & _ & _ & Bound & Gap & _).
    destruct Ready as (-> & Ty & Globals & Own & Data & FH & FG).
    assert (Gap' : si_top q <= N.of_nat (si_base q) <= si_hp q).
    { split; [exact Gap |]. rewrite Nat2N.inj_add in Bound. lia. }
    pose proof (proj1 Own) as (hp0 & g10 & tl0 & Eg0 & A0 & Bnd0 & _).
    rewrite Globals in Eg0. unfold si_globals in Eg0. injection Eg0 as Eh0 Eg10 Etl0.
    apply N2Z.inj in Eh0, Eg10. subst hp0 g10 tl0.
    pose proof A0 as (gt0 & _ & Hsz0 & _ & H320 & _).
    assert (Lc0 : (0 < List.length (c_locals (cp_c0 p)))%nat).
    { destruct Code as [_ [Input _]].
      destruct (in_globals_static _ _ _ _ _ _ Input) as [Ec0 _]. rewrite Ec0. cbn [c_locals].
      rewrite length_app. cbn [List.length]. lia. }
    pose proof (carried_prologue_wp L (si_module q) F (si_sts q) (si_rows q) (cp_Gi p)
      (map raw_rows (si_facts q)) (cp_c0 p) (cp_Gt p) (cp_tp p) (cp_ct p) (cp_ks p) (cp_c p) (cp_cE p)
      (si_hp q) (si_top q) (N.of_nat (si_base q)) (si_tail q) s0 [] Tabs Fresh X Mod Ty Globals Own FlatS
      Start Data Gap' B Y FH FG) as P0.
    pose proof (prologue_frame (si_module q) F (si_sts q) (cp_c0 p) (cp_Gt p) (cp_tp p) (cp_ct p) (cp_ks p)
      (cp_c p) (cp_cE p) s0 [] 0%nat _ Tabs Fresh X Ty ltac:(unfold heap_base in Bnd0; lia)
      ltac:(unfold heap_base in Bnd0; lia) Lc0 L0) as P1.
    unfold cp_prefix. apply wp_app.
    eapply wp_mono; [| exact (wp_and _ _ _ _ _ _ _ P0 P1)].
    intros s1 st1 [(-> & G1 & C1 & Pa & Pb & _) (_ & L1 & _)].
    assert (BG : mbound (List.length (c_locals (cp_c p))) (cp_Gi p ++ cp_Gt p))
      by exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj1 Pa)))))))).
    assert (Lc : (1 <= List.length (c_locals (cp_c p)))%nat) by exact (cp_c_pos _ _ _ Static).
    eapply wp_mono; [| exact (carried_prefix_sim L (heap_base (List.length (si_sts q)))
      (gp_defs (gk_step (si_gc q))) (cp_es p) (cp_Gi p ++ cp_Gt p) (cp_c p) (cp_Gs p) (cp_cd p) (cp_c1 p)
      (cp_ts p) (cp_ce p) (cp_c2 p) Lib LibF Hd He BG Defs Exps (si_module q) F
      (map raw_rows (si_facts q) ++ tagged (si_rows q)) s1 [] (si_hp q) (cp_cE p) (si_sts q) (si_rows q)
      (si_top q) (N.of_nat (si_base q)) X2 C1 Pa Pb)].
    intros s' st' (hp' & G' & vs & ws & _ & _ & _ & [Fr [Gt [A' [_ Le']]]] & _).
    split; [| split].
    - unfold lv. rewrite (Fr 0%nat Lc). exact L1.
    - rewrite Gt, G1, Globals. reflexivity.
    - pose proof A' as (g' & Eg' & _). exists hp'. rewrite Eg'. split; [reflexivity | exact Le']. }
  unfold step_reached in Reach. unfold wp in W. rewrite Reach in W. exact W.
Qed.

(** ** The result record: each field's words, read back *)

(** Types whose stored words do not depend on memory (all but inline tuples). *)
Definition fb_indep (t : gty) : bool := match t with YT _ | YRaw _ => false | _ => true end.

Lemma fbytes_indep : forall m m' t ws, fb_indep t = true -> fbytes m t ws = fbytes m' t ws.
Proof. intros m m' t ws H. destruct t; try discriminate; reflexivity. Qed.

Lemma store_fields_wf : forall M run kp ts ks wss vs off s st p hp lim (Q : state -> list val -> Prop),
  nth_error (s_locals s) kp = Some (V32 (Z.of_N p)) -> List.length ks = List.length ts ->
  Forall (fun t => fb_indep t = true) ts ->
  Forall2 (fun k ws => lslice (s_locals s) k (List.length ws) = ws) ks wss ->
  Forall2 (fun t ws => map typeof ws = flat t) ts wss ->
  menv (mem_bytes (s_mem s)) hp (s_locals s) (combine ts ks) vs ->
  hp <= p + off -> p + fend ts off <= lim -> lim <= mem_size (s_mem s) -> lim < 2 ^ 32 ->
  (forall m', mem_pages m' = mem_pages (s_mem s) ->
     (forall x, x < p + off -> mem_bytes m' x = mem_bytes (s_mem s) x) ->
     wfields (mem_bytes m') ts wss p off -> Q (with_mem s m') st) ->
  wp M run (store_fields kp off ts ks) s st Q.
Proof.
  intros M run kp ts. induction ts as [|t ts IH];
    intros ks wss vs off s st p hp lim Q Hkp Lks Hya Hids Htys Hm Hh Hl Hms H32 HQ.
  - destruct vs; [| inversion Hm]. cbn [store_fields]. destruct s as [ls g m]. apply wp_nil.
    exact (HQ m eq_refl (fun _ _ => eq_refl) I).
  - destruct ks as [|k ks]; [discriminate |]. injection Lks as Lks.
    destruct vs as [|v vs]; [inversion Hm |]. cbn [combine] in Hm. apply Forall2_cons_inv in Hm as [He Hr].
    inversion Hids as [|k0 ws ks0 wss' Id Hids' Ek Ews]; subst.
    inversion Htys as [|t0 ws0 ts0 wss0 Ty Htys' Et Ews0]; subst.
    inversion Hya as [|t1 ts1 Ya Hya' Et1]; subst.
    unfold gloc in He. cbn [fst snd] in He.
    assert (Lws : List.length ws = nflat t) by (unfold nflat; rewrite <- Ty, length_map; reflexivity).
    rewrite Lws in Id.
    cbn [store_fields]. apply wp_app.
    set (off' := up (galign t) off).
    pose proof (up_ge (galign t) off (galign_pos t)) as Hup.
    change (fend (t :: ts) off) with (fend ts (off' + msize t)) in Hl.
    pose proof (fend_ge ts (off' + msize t)) as Hfe.
    eapply store_at_cont with (p := p) (lim := lim) (hp := hp) (v := v);
      [exact Hkp | reflexivity | exact He | lia | exact Hms | exact H32 |].
    intros m1 Hp1 Ho1 Hrd1.
    apply (IH ks wss' vs (off' + msize t)%N (with_mem s m1) st p hp lim).
    + exact Hkp.
    + exact Lks.
    + exact Hya'.
    + exact Hids'.
    + exact Htys'.
    + eapply menv_mem; [exact Hr |]. split; [| lia]. intros x Hx. apply Ho1. lia.
    + lia.
    + exact Hl.
    + unfold mem_size in *. cbn [s_mem with_mem]. rewrite Hp1. exact Hms.
    + exact H32.
    + intros m' Hp' Ho' Hf'. cbn [s_mem with_mem] in Hp', Ho'.
      change (with_mem (with_mem s m1) m') with (with_mem s m').
      apply HQ.
      * rewrite Hp', Hp1. reflexivity.
      * intros x Hx. rewrite Ho' by lia. apply Ho1. lia.
      * cbn [wfields]. split; [| exact Hf'].
        rewrite <- Id. rewrite (fbytes_indep _ (mem_bytes (s_mem s)) t _ Ya), <- Hrd1.
        apply read_bytes_ext. intros i Hi. apply Ho'. lia.
Qed.

(** [mk_record] of fields whose words do not depend on memory: the record
    at the old top holds, at each field's offset, that field's words. *)
Lemma mk_record_wf : forall ts c mk c', mk_record ts c = (mk, c') ->
  forall M F s st hp cE wss vs, ext c' cE -> nth_error (wm_funcs M) 0 = Some alloc ->
    map typeof (s_locals s) = c_locals cE -> arena (s_globals s) (s_mem s) hp ->
    Forall (fun t => fb_indep t = true) ts ->
    Forall2 (fun t ws => map typeof ws = flat t) ts wss ->
    List.length vs = List.length ts ->
    (forall d t ws v, nth_error ts d = Some t -> nth_error wss d = Some ws -> nth_error vs d = Some v ->
       rflat (mem_bytes (s_mem s)) hp t ws v) ->
    wp M (exec F M) mk s (rev (concat wss) ++ st) (fun s' st' =>
      map typeof (s_locals s') = c_locals cE /\
      grown (List.length (c_locals c)) hp s (hp + msize (YT ts)) s' /\
      st' = V32 (Z.of_N hp) :: st /\
      wfields (mem_bytes (s_mem s')) ts wss hp 0).
Proof.
  intros ts c mk c' H. unfold mk_record in H. destruct (fresh_many ts c) as [ks c1] eqn:Ef.
  unfold fresh_vt in H. injection H as <- <-.
  intros M F s st hp cE wss vs He Hf Ht A Hya Htys Lvs Hv.
  destruct (fresh_many_ext _ _ _ _ Ef) as [X1 [Lks Fb]].
  assert (X2 : ext c1 (mk_cst (c_locals c1 ++ [I32]) (c_data c1) (c_insts c1))) by apply ext_fresh.
  pose proof (ext_length _ _ X1) as L01.
  assert (Lwss : List.length wss = List.length ts) by (symmetry; exact (Forall2_length Htys)).
  apply wp_app. apply (set_all_ids M (exec F M) ts c ks c1 cE s wss st);
    [exact Ef | exact (ext_trans _ _ _ X2 He) | exact Ht | exact Htys |].
  intros ls1 T1 O1 Id1.
  destruct (fresh_vt_at ls1 c1 I32 cE ltac:(rewrite T1; exact Ht) He) as [w [Ew Tw]].
  assert (Hk1 : (List.length (c_locals c1) < List.length ls1)%nat) by (apply nth_error_Some; congruence).
  assert (Me1 : menv (mem_bytes (s_mem s)) hp ls1 (combine ts ks) vs).
  { apply Forall2_nth_intro; [rewrite length_combine, Lks, Lvs; lia |].
    intros d e v Ee Ev.
    destruct (nth_error ts d) as [t|] eqn:Et;
      [| apply nth_error_None in Et; apply nth_error_Some_length' in Ee; rewrite length_combine in Ee; lia].
    destruct (nth_error ks d) as [k|] eqn:Ek;
      [| apply nth_error_None in Ek; apply nth_error_Some_length' in Ee; rewrite length_combine in Ee; lia].
    rewrite (nth_error_combine' ts ks d t k Et Ek) in Ee. injection Ee as <-.
    destruct (nth_error wss d) as [ws|] eqn:Ews;
      [| apply nth_error_None in Ews; apply nth_error_Some_length' in Et; lia].
    unfold gloc. cbn [fst snd].
    assert (Lw : List.length ws = nflat t).
    { pose proof (cl_Forall2_nth _ _ _ _ _ _ Htys Et Ews) as Tw'. cbv beta in Tw'.
      unfold nflat. rewrite <- Tw', length_map. reflexivity. }
    pose proof (cl_Forall2_nth _ _ _ _ _ _ Id1 Ek Ews) as Idk. cbv beta in Idk.
    rewrite Lw in Idk. rewrite Idk.
    exact (Hv d t ws v Et Ews Ev). }
  apply wp_app. eapply alloc_into_wp; [exact Hf | exact A | exact Ew | exact Tw |].
  intros s2 Hl2 A2 T2 Sb2.
  pose proof A as [g0 [_ [_ [H8 [H32 _]]]]]. pose proof A2 as [g2 [_ [Hm2 [_ [H322 _]]]]].
  assert (Hfe : fend ts 0 <= msize (YT ts)) by (change (msize (YT ts)) with (up 8 (fend ts 0)); apply up_ge; lia).
  apply wp_app. eapply store_fields_wf with (p := hp) (hp := hp) (lim := (hp + msize (YT ts))%N) (wss := wss).
  - rewrite Hl2. apply nth_error_lset1_same; exact Hk1.
  - exact Lks.
  - exact Hya.
  - rewrite Hl2. apply Forall2_nth_intro; [rewrite Lks, Lwss; reflexivity |].
    intros d k ws Ek Ews.
    destruct (nth_error ts d) as [t|] eqn:Et;
      [| apply nth_error_None in Et; apply nth_error_Some_length' in Ek; lia].
    pose proof (cl_Forall2_nth _ _ _ _ _ _ Id1 Ek Ews) as Idk. cbv beta in Idk.
    assert (Bk : (k + nflat t <= List.length (c_locals c1))%nat).
    { rewrite Forall_forall in Fb.
      exact (proj2 (Fb (t, k) (nth_error_In _ d (nth_error_combine' ts ks d t k Et Ek)))). }
    assert (Lw : List.length ws = nflat t).
    { pose proof (cl_Forall2_nth _ _ _ _ _ _ Htys Et Ews) as Tw'. cbv beta in Tw'.
      unfold nflat. rewrite <- Tw', length_map. reflexivity. }
    etransitivity; [| exact Idk]. apply lslice_ext. intros i Hi.
    apply nth_error_lset1_other; [exact Hk1 | unfold nflat in *; lia].
  - exact Htys.
  - rewrite Hl2. eapply menv_after with (n := List.length (c_locals c1));
      [exact Me1 | | apply frame_lset; [lia | exact Hk1] | split; [exact Sb2 | lia]].
    eapply Forall_impl; [| exact Fb]. intros e [_ H2]. exact H2.
  - lia.
  - lia.
  - exact Hm2.
  - exact H322.
  - intros m' Hp' Ho' Hfl.
    apply wp_lget with (w := V32 (Z.of_N hp));
      [cbn [s_locals with_mem]; rewrite Hl2; apply nth_error_lset1_same; exact Hk1 |].
    apply wp_nil. cbn [s_locals s_globals s_mem with_mem].
    split; [rewrite Hl2, (typeof_lset ls1 _ _ w Ew) by (rewrite Tw; reflexivity); rewrite T1; exact Ht |].
    split; [| split; [reflexivity | exact Hfl]].
    split; [| split; [| split]].
    + intros i Hi. cbn [s_locals with_mem]. rewrite Hl2, nth_error_lset1_other by (exact Hk1 || lia).
      apply O1. lia.
    + cbn [s_globals with_mem]. rewrite T2. reflexivity.
    + eapply arena_pages; [exact A2 | exact Hp'].
    + split; [intros x Hx; cbn [s_mem with_mem]; rewrite Ho' by lia; apply Sb2, Hx | lia].
Qed.

Lemma wfields_app : forall m ts1 ts2 wss1 wss2 b off, List.length wss1 = List.length ts1 ->
  wfields m (ts1 ++ ts2) (wss1 ++ wss2) b off ->
  wfields m ts1 wss1 b off /\ wfields m ts2 wss2 b (fend ts1 off).
Proof.
  intros m ts1. induction ts1 as [|t ts1 IH]; intros ts2 wss1 wss2 b off L H.
  - destruct wss1; [| discriminate]. split; [exact I | exact H].
  - destruct wss1 as [|ws wss1]; [discriminate |]. injection L as L.
    cbn [app wfields] in H. destruct H as [H0 H]. destruct (IH _ _ _ _ _ L H) as [A B].
    split; [cbn [wfields]; split; [exact H0 | exact A] | exact B].
Qed.

Lemma offsets_app : forall ts1 ts2 off, offsets off (ts1 ++ ts2) = offsets off ts1 ++ offsets (fend ts1 off) ts2.
Proof.
  induction ts1 as [|t ts1 IH]; intros ts2 off; [reflexivity |].
  cbn [app offsets]. rewrite IH. reflexivity.
Qed.

(** The fields' representation, from their words and the values' footprints. *)
Lemma wfields_rY : forall a c mf mc hp lim ts wss vs b off,
  wfields mf ts wss b off -> Forall (fun t => fb_indep t = true) ts ->
  List.length wss = List.length ts -> List.length vs = List.length ts ->
  (forall d t w v, nth_error ts d = Some t -> nth_error wss d = Some w -> nth_error vs d = Some v ->
     fsY a c mc hp t w v) ->
  (forall x, x < hp -> mf x = mc x) -> hp <= lim -> lim < 2 ^ 32 -> b + fend ts off <= lim ->
  outs a c (b + off) (fend ts off - off) ->
  flds (rY a c mf lim) ts b off vs.
Proof.
  intros a c mf mc hp lim ts. induction ts as [|t ts IH]; intros wss vs b off W Fi Lw Lv Hv Hs Hl H32 Hb O.
  - destruct vs; [exact I | discriminate].
  - destruct wss as [|w wss]; [discriminate |]. destruct vs as [|v vs]; [discriminate |].
    injection Lw as Lw. injection Lv as Lv. inversion Fi as [| t0 ts0 Fit Fis]; subst.
    cbn [wfields] in W. destruct W as [W0 W].
    pose proof (up_ge (galign t) off (galign_pos t)) as Hup.
    change (fend (t :: ts) off) with (fend ts (up (galign t) off + msize t)) in Hb, O.
    pose proof (fend_ge ts (up (galign t) off + msize t)) as Hfe.
    cbn [flds]. split.
    + apply (rY_bytes t a c mc mf hp lim _ w v (Hv 0%nat t w v eq_refl eq_refl eq_refl) Hs Hl H32); [lia | |].
      * rewrite W0. apply fbytes_indep. exact Fit.
      * eapply outs_sub; [| | exact O]; lia.
    + apply (IH wss vs b _ W Fis Lw Lv); [| exact Hs | exact Hl | exact H32 | exact Hb |].
      * intros d t' w' v' E1 E2 E3. exact (Hv (S d) t' w' v' E1 E2 E3).
      * eapply outs_sub; [| | exact O]; lia.
Qed.

Lemma wfields_rmem : forall mf mc hp lim ts wss vs b off,
  wfields mf ts wss b off -> Forall (fun t => fb_indep t = true) ts ->
  List.length wss = List.length ts -> List.length vs = List.length ts ->
  (forall d t w v, nth_error ts d = Some t -> nth_error wss d = Some w -> nth_error vs d = Some v ->
     rflat mc hp t w v) ->
  (forall x, x < hp -> mf x = mc x) -> hp <= lim -> lim < 2 ^ 32 -> b + fend ts off <= lim ->
  flds (rmem mf lim) ts b off vs.
Proof.
  intros mf mc hp lim ts. induction ts as [|t ts IH]; intros wss vs b off W Fi Lw Lv Hv Hs Hl H32 Hb.
  - destruct vs; [exact I | discriminate].
  - destruct wss as [|w wss]; [discriminate |]. destruct vs as [|v vs]; [discriminate |].
    injection Lw as Lw. injection Lv as Lv. inversion Fi as [| t0 ts0 Fit Fis]; subst.
    cbn [wfields] in W. destruct W as [W0 W].
    pose proof (up_ge (galign t) off (galign_pos t)) as Hup.
    change (fend (t :: ts) off) with (fend ts (up (galign t) off + msize t)) in Hb.
    pose proof (fend_ge ts (up (galign t) off + msize t)) as Hfe.
    cbn [flds]. split.
    + apply (rmem_bytes t mc mf hp lim _ w v (Hv 0%nat t w v eq_refl eq_refl eq_refl) Hs Hl H32); [lia |].
      rewrite W0. apply fbytes_indep. exact Fit.
    + apply (IH wss vs b _ W Fis Lw Lv); [| exact Hs | exact Hl | exact H32 | exact Hb].
      intros d t' w' v' E1 E2 E3. exact (Hv (S d) t' w' v' E1 E2 E3).
Qed.

(** The flat words of [fsYs], component by component. *)
Fixpoint split_ws (ts : list gty) (ws : list val) : list (list val) :=
  match ts with
  | [] => []
  | t :: ts' => firstn (List.length (flat t)) ws :: split_ws ts' (skipn (List.length (flat t)) ws)
  end.

Lemma fsYs_split : forall a b m lim ts ws vs, fsYs a b m lim ts ws vs ->
  ws = concat (split_ws ts ws) /\ Forall2 (fun t w => map typeof w = flat t) ts (split_ws ts ws) /\
  List.length vs = List.length ts /\ List.length (split_ws ts ws) = List.length ts /\
  forall d t w v, nth_error ts d = Some t -> nth_error (split_ws ts ws) d = Some w -> nth_error vs d = Some v ->
    fsY a b m lim t w v.
Proof.
  intros a b m lim ts. induction ts as [|t ts IH]; intros ws vs H; destruct vs as [|v vs]; cbn [fsYs] in H;
    try contradiction.
  - subst ws. split; [reflexivity |]. split; [constructor |]. split; [reflexivity |]. split; [reflexivity |].
    intros [|d]; discriminate.
  - destruct H as [H0 H]. destruct (IH _ _ H) as (E & Ty & Lv & Ls & Hv).
    cbn [split_ws concat]. split; [rewrite <- E; symmetry; apply firstn_skipn |].
    split; [constructor; [apply (rflat_shape _ _ _ _ _ (fsY_rflat _ _ _ _ _ _ _ H0)) | exact Ty] |].
    split; [cbn; lia |]. split; [cbn; lia |].
    intros [|d] t' w v'; cbn [nth_error]; [intros E1 E2 E3; injection E1 as <-; injection E2 as <-; injection E3 as <-; exact H0 |].
    exact (Hv d t' w v').
Qed.

(** ** Small facts for the boundary *)

(** Two runs of one piece of code are one run: any family of postconditions conjoins. *)
Lemma wp_forall_and : forall (A : Type) M run code s st (Q : state -> list val -> Prop)
    (P : A -> state -> list val -> Prop),
  wp M run code s st Q -> (forall a, wp M run code s st (P a)) ->
  wp M run code s st (fun s' st' => Q s' st' /\ forall a, P a s' st').
Proof.
  intros A M run code s st Q P HQ HP. unfold wp in *.
  destruct (seq (step M run) code s st); auto.
Qed.

Lemma all_some_map_inj : forall {A B : Type} (f : A -> option B),
  (forall x y v, f x = Some v -> f y = Some v -> x = y) ->
  forall l1 l2 r, all_some (map f l1) = Some r -> all_some (map f l2) = Some r -> l1 = l2.
Proof.
  intros A B f Hf. induction l1 as [|x l1 IH]; intros [|y l2] r H1 H2; cbn [map all_some] in H1, H2.
  - reflexivity.
  - injection H1 as <-. destruct (f y); [| discriminate]. destruct (all_some (map f l2)); discriminate.
  - injection H2 as <-. destruct (f x); [| discriminate]. destruct (all_some (map f l1)); discriminate.
  - destruct (f x) as [vx|] eqn:Ex; [| discriminate].
    destruct (all_some (map f l1)) as [r1|] eqn:R1; [| discriminate].
    destruct (f y) as [vy|] eqn:Ey; [| discriminate].
    destruct (all_some (map f l2)) as [r2|] eqn:R2; [| discriminate].
    injection H1 as <-. injection H2 as E1 E2. subst vy r2.
    rewrite (Hf x y vx Ex Ey). f_equal. exact (IH l2 r1 eq_refl R2).
Qed.

Lemma raws_inv : forall l vs, raws l = Some vs -> l = map GRaw vs.
Proof.
  unfold raws. induction l as [|g l IH]; intros vs H; cbn [map all_some] in H.
  - injection H as <-. reflexivity.
  - destruct g; try discriminate. destruct (all_some _) as [r|] eqn:E; [| discriminate].
    injection H as <-. cbn [map]. f_equal. exact (IH r eq_refl).
Qed.

Lemma unrows_inj : forall l1 l2 rs, all_some (map unrow l1) = Some rs -> all_some (map unrow l2) = Some rs -> l1 = l2.
Proof.
  apply all_some_map_inj. intros x y v Hx Hy.
  destruct x; try discriminate. destruct y; try discriminate. cbn [unrow] in Hx, Hy.
  rewrite (raws_inv _ _ Hx), (raws_inv _ _ Hy). reflexivity.
Qed.

Lemma outs_code_offs : forall kr kh kq kc kd ki kn kb ts offs more outs j,
  List.length offs = List.length ts ->
  outs_code kr kh kq kc kd ki kn kb j ts (offs ++ more) outs = outs_code kr kh kq kc kd ki kn kb j ts offs outs.
Proof.
  intros kr kh kq kc kd ki kn kb ts. induction ts as [|t ts IH]; intros offs more outs j L;
    [destruct offs; [| discriminate]; reflexivity |].
  destruct offs as [|o offs]; [discriminate |]. injection L as L.
  destruct outs as [|tys outs]; [reflexivity |]. cbn [app outs_code]. rewrite IH by exact L. reflexivity.
Qed.

Lemma offsets_length : forall ts off, List.length (offsets off ts) = List.length ts.
Proof. induction ts as [|t ts IH]; intros off; cbn; [reflexivity | rewrite IH; reflexivity]. Qed.

(** An output's type is a list or a vector: its words do not depend on memory. *)
Lemma out_ok_fb : forall t tys, out_ok (t, tys) = true -> fb_indep t = true.
Proof.
  intros t tys H. destruct t; try reflexivity; unfold out_ok, sub in H; cbn [fst snd join gty_eqb] in H;
    discriminate H.
Qed.

Lemma outs_fb : forall ts outs, List.length ts = List.length outs -> forallb out_ok (combine ts outs) = true ->
  Forall (fun t => fb_indep t = true) ts.
Proof.
  induction ts as [|t ts IH]; intros [|o outs] L H; try discriminate; [constructor |].
  cbn [combine forallb] in H. apply andb_true_iff in H as [H1 H2]. injection L as L.
  constructor; [exact (out_ok_fb t o H1) | exact (IH outs L H2)].
Qed.

Lemma fsY_ya_rows : forall a b m lim te ws v, fsY a b m lim (YA te) ws v ->
  fsY a b m lim (YA te) ws (GA (rows_of v)).
Proof. intros a b m lim te ws v H. destruct ws as [|[p|p] [|[c|c] [|]]]; destruct v; cbn [fsY rows_of] in H |- *; try contradiction; exact H. Qed.

(** Flat rows are their own erasure. *)
Lemma flat_row_erase : forall a b m lim tys p x, forallb flat_col tys = true ->
  rY a b m lim (tab_ty tys) p x -> erase x = x.
Proof.
  intros a b m lim tys p x Fl H.
  assert (Ft : Forall (fun t => t = YI \/ t = YS \/ t = YB \/ t = YU) (map ty_gty tys)).
  { apply Forall_forall. intros t Ht. apply in_map_iff in Ht as [u [<- Hu]].
    rewrite forallb_forall in Fl. specialize (Fl u Hu). destruct u; try discriminate; cbn [ty_gty]; repeat (first [left; reflexivity | right]); try reflexivity. }
  unfold tab_ty in H. destruct x as [| | | | l | | | | | | ]; cbn [rY] in H; try contradiction.
  rewrite erase_GT. f_equal.
  revert l H. generalize 0 as off. revert Ft. generalize (map ty_gty tys) as ts. intros ts Ft.
  induction Ft as [|t ts Ht Fts IH]; intros off l H;
    destruct l as [|y l]; cbn [flds] in H; try contradiction; [reflexivity |].
  destruct H as [Hy H]. cbn [map]. f_equal.
  - destruct Ht as [-> | [-> | [-> | ->]]]; destruct y; cbn [rY] in Hy; try contradiction; reflexivity.
  - exact (IH _ l H).
Qed.

Lemma arr_erase : forall a b m lim tys ws v, forallb flat_col tys = true ->
  fsY a b m lim (YA (tab_ty tys)) ws v -> erase v = GA (rows_of v).
Proof.
  intros a b m lim tys ws v Fl H.
  destruct ws as [|[pt|pt] [|[ct|ct] [|]]]; cbn [fsY] in H; try contradiction.
  destruct v as [| | | | | | | | l | | j l]; cbn [fsY] in H; try contradiction; cbn [erase rows_of];
    rewrite erase_es; f_equal;
    destruct H as [_ [_ [_ [_ El]]]];
    (revert El; generalize (Z.to_N pt) as q; induction l as [|y l IH]; intros q El; [reflexivity |];
     destruct El as [Hy El]; cbn [map]; f_equal; [exact (flat_row_erase _ _ _ _ _ _ _ Fl Hy) | exact (IH _ El)]).
Qed.

(** A payload that avoids a nonempty gap [g1, b) and starts below [g1] ends there. *)
Lemma lwf1_of_gap : forall g1 b m lim k tk rk, g1 < b ->
  ctabF g1 b m lim k tk rk -> lwf1 g1 m k tk (List.length rk).
Proof.
  intros g1 b m lim k tk rk Lt H i o Hi Ho Hs.
  destruct (ctabF_payload_outs _ _ _ _ _ _ _ i o H Hi Ho) as [O _]. cbv zeta in O.
  unfold pstart, pend, fld, cbuf in *.
  destruct (N.le_gt_cases (ldN m (ldN m (tab_hdr k) + N.of_nat i * msize (tab_ty tk) + o) +
    Z.to_N (ld m (ldN m (tab_hdr k) + N.of_nat i * msize (tab_ty tk) + o + 4) 4)) g1) as [Le | Gt];
    [exact Le |].
  exfalso. destruct (O g1 ltac:(lia) ltac:(lia)); lia.
Qed.

(** ** What the prefix leaves for the tables *)

Definition cap_hi (tk : list ty) (pt ct : Z) : N := Z.to_N pt + msize (tab_ty tk) * Z.to_N ct.

(** Table [k]'s array at the prefix's end: the [k]-th table expression is
    global [i], of type [YA (tab_ty tk)] in locals [lk], [lk + 1], which
    hold its descriptor (pt, ct); its value is [v]. *)
Definition tab_arr (q : step_input) (p : carried_step_plan) (G : list gv) (s : state)
    (k : nat) (tk : list ty) (pt ct : Z) (v : gv) : Prop :=
  nth_error (si_sts q) k = Some tk /\
  exists i lk, nth_error (cp_tables p) k = Some (XGlob i) /\
    nth_error (cp_Gs p) i = Some (YA (tab_ty tk), lk) /\
    lslice (s_locals s) lk 2 = [V32 pt; V32 ct] /\ nth_error G i = Some v.

(** Its rows' string payloads lie outside its own rows. *)
Definition arr_payloads_out (m : N -> byte) (tk : list ty) (pt ct : Z) (n : nat) : Prop :=
  forall i o x, (i < n)%nat -> In o (str_offs tk) ->
    let a := Z.to_N pt + msize (tab_ty tk) * N.of_nat i + o in
    ldN m a <= x < ldN m a + Z.to_N (ld m (a + 4) 4) -> x < Z.to_N pt \/ cap_hi tk pt ct <= x.

(** The prefix's provenance at its end (memory of [s], top [hp], globals
    [G], the outputs' words [ws] and values [vs]): every table's array was
    allocated during the step (at or above the entry's top), below the top;
    the arrays are pairwise apart; every other table's value and every
    output avoids it (its rows' strings are never inside an array's rows:
    the payload-only footprint); its own rows' strings lie outside it. *)
Definition prefix_tables (q : step_input) (p : carried_step_plan) (G vs : list gv) (ws : list val)
    (s : state) (hp : N) : Prop :=
  forall k tk pt ct v, tab_arr q p G s k tk pt ct v ->
    si_hp q <= Z.to_N pt /\ cap_hi tk pt ct <= hp /\
    (forall k' tk' pt' ct' v', k' <> k -> tab_arr q p G s k' tk' pt' ct' v' ->
       outs (Z.to_N pt) (cap_hi tk pt ct) (Z.to_N pt') (cap_hi tk' pt' ct' - Z.to_N pt') /\
       fsY (Z.to_N pt) (cap_hi tk pt ct) (mem_bytes (s_mem s)) hp (YA (tab_ty tk')) [V32 pt'; V32 ct'] v') /\
    arr_payloads_out (mem_bytes (s_mem s)) tk pt ct (List.length (rows_of v)) /\
    fsYs (Z.to_N pt) (cap_hi tk pt ct) (mem_bytes (s_mem s)) hp (cp_ts p) ws vs.

(** A table's array installed in its header: its footprints, read in the
    final memory (only the headers written since [me]). *)
Lemma tab_final : forall nt k tk pt ct v m me mf hp hpf a c,
  forallb flat_col tk = true -> (k < nt)%nat -> heap_base nt <= Z.to_N pt -> cap_hi tk pt ct <= hp ->
  hp <= hpf -> hpf < 2 ^ 32 ->
  same_below hp m me -> agree_out tab_base (heap_base nt) hpf me mf ->
  ldN mf (tab_hdr k) = Z.to_N pt -> ld mf (tab_hdr k + 4) 4 = ct -> ld mf (tab_hdr k + 8) 4 = ct ->
  fsY tab_base (heap_base nt) m hp (YA (tab_ty tk)) [V32 pt; V32 ct] v ->
  fsY a c m hp (YA (tab_ty tk)) [V32 pt; V32 ct] v ->
  ctabF a c mf hpf k tk (rows_of v).
Proof.
  intros nt k tk pt ct v m me mf hp hpf a c Fl Kn Hpt Hhi Le H32 Sb Ag E0 E4 E8 FH FX.
  assert (Mo : mono m me hp hpf) by (split; [exact Sb | exact Le]).
  apply (load_array_headerF a c me mf hpf nt k tk pt ct (rows_of v) Fl); try assumption.
  - unfold cap_hi in Hhi. unfold heap_base, tab_hdr, tab_base in *. lia.
  - apply fsY_ya_rows. exact (fsY_mono _ _ _ _ _ _ _ _ _ Mo FH).
  - apply fsY_ya_rows. exact (fsY_mono _ _ _ _ _ _ _ _ _ Mo FX).
Qed.

Lemma tab_final_payloads : forall nt k tk pt ct v m me mf hp hpf,
  (k < nt)%nat -> heap_base nt <= Z.to_N pt -> cap_hi tk pt ct <= hp -> hp <= hpf ->
  same_below hp m me -> agree_out tab_base (heap_base nt) hpf me mf ->
  ldN mf (tab_hdr k) = Z.to_N pt -> ld mf (tab_hdr k + 8) 4 = ct ->
  ctabF tab_base (heap_base nt) mf hpf k tk (rows_of v) ->
  arr_payloads_out m tk pt ct (List.length (rows_of v)) ->
  ins_payloads_out mf k tk (List.length (rows_of v)).
Proof.
  intros nt k tk pt ct v m me mf hp hpf Kn Hpt Hhi Le Sb Ag E0 E8 CH Pay i o x Hi Ho. cbv zeta. intros Hx Hw.
  unfold ins_write in Hw.
  pose proof (ctabF_fld_bound _ _ _ _ _ _ _ i o CH Hi Ho) as [_ Fb]. unfold fld, cend, cbuf in Fb.
  rewrite E0, E8 in Fb.
  destruct (ctabF_payload_outs _ _ _ _ _ _ _ i o CH Hi Ho) as [Oh _]. cbv zeta in Oh.
  rewrite E0 in Hx, Hw, Oh.
  replace (Z.to_N pt + msize (tab_ty tk) * N.of_nat i + o) with (Z.to_N pt + N.of_nat i * msize (tab_ty tk) + o)
    in Hx by lia.
  set (a := Z.to_N pt + N.of_nat i * msize (tab_ty tk) + o) in *.
  assert (Same : forall y, a <= y < a + 8 -> mf y = m y).
  { intros y Hy. rewrite (Ag y ltac:(unfold cap_hi in Hhi; lia) ltac:(right; lia)). apply Sb. unfold cap_hi in Hhi. lia. }
  assert (E1 : ldN mf a = ldN m a) by (unfold ldN; f_equal; apply ld_ext; intros y Hy; apply Same; lia).
  assert (E2 : ld mf (a + 4) 4 = ld m (a + 4) 4) by (apply ld_ext; intros y Hy; apply Same; lia).
  rewrite E1, E2 in Hx. rewrite E1, E2 in Oh.
  assert (Ea : a = Z.to_N pt + msize (tab_ty tk) * N.of_nat i + o) by (unfold a; lia).
  pose proof (Pay i o x Hi Ho) as P. cbv zeta in P. rewrite <- Ea in P. specialize (P Hx).
  destruct Hw as [Hh | Hc].
  - destruct (Oh x ltac:(lia) ltac:(lia)); unfold heap_base, tab_hdr, tab_base in *; lia.
  - rewrite E8 in Hc. unfold cap_hi in P. lia.
Qed.

Timeout 300 Print Assumptions plan_tables_checked.
Timeout 300 Print Assumptions tables_globs.
Timeout 300 Print Assumptions mk_record_wf.
Timeout 300 Print Assumptions wfields_rY.
Timeout 300 Print Assumptions fsYs_split.
Timeout 300 Print Assumptions prologue_frame.
Timeout 300 Print Assumptions prefix_frame_tab.

(** ** [step_suffix_save] with tables, for a library without insertion *)

Lemma combine_app_l : forall {A B : Type} (l1 l3 : list A) (l2 : list B),
  List.length l1 = List.length l2 -> combine (l1 ++ l3) l2 = combine l1 l2.
Proof.
  intros A B l1. induction l1 as [|x l1 IH]; intros l3 [|y l2] L; try discriminate.
  - destruct l3; reflexivity.
  - cbn [app combine]. injection L as L. rewrite IH by exact L. reflexivity.
Qed.

Lemma skipn_offsets : forall ts tc, skipn (List.length ts) (offsets 0 (ts ++ tc)) = offsets (fend ts 0) tc.
Proof.
  intros ts tc. rewrite offsets_app, skipn_app, offsets_length, Nat.sub_diag, skipn_O.
  rewrite skipn_all2 by (rewrite offsets_length; lia). reflexivity.
Qed.

Lemma fend_app : forall ts tc off, fend (ts ++ tc) off = fend tc (fend ts off).
Proof. intros ts tc off. unfold fend. rewrite fold_left_app. reflexivity. Qed.

Lemma wp_forall_cond : forall (A : Type) (C : A -> Prop) M run code s st (Q : state -> list val -> Prop)
    (P : A -> state -> list val -> Prop),
  wp M run code s st Q -> (forall a, C a -> wp M run code s st (P a)) ->
  wp M run code s st (fun s' st' => Q s' st' /\ forall a, C a -> P a s' st').
Proof.
  intros A C M run code s st Q P HQ HP. unfold wp in *.
  destruct (seq (step M run) code s st); auto.

Qed.

Definition reg_lo (a : nat * list ty * Z * Z * gv) : N := let '(_, _, pt, _, _) := a in Z.to_N pt.
Definition reg_hi (a : nat * list ty * Z * Z * gv) : N := let '(_, tk, pt, ct, _) := a in cap_hi tk pt ct.

Lemma nth_some_eq : forall {A : Type} (l : list A) n x d, nth_error l n = Some x -> nth n l d = x.
Proof.
  intros A l. induction l as [|y l IH]; intros [|n] x d H; cbn in H |- *; try discriminate;
    [injection H as <-; reflexivity | exact (IH n x d H)].
Qed.

Lemma gevals_globs : forall G rho gl, (forall k g, nth_error gl k = Some g -> exists v, nth_error G g = Some v) ->
  gevals G rho (map XGlob gl) = Some (map (fun g => nth g G GU) gl).
Proof.
  intros G rho gl. induction gl as [|g gl IH]; intros H; [reflexivity |].
  destruct (H 0%nat g eq_refl) as [v Ev].
  cbn [map gevals geval]. rewrite Ev. rewrite IH by (intros k g' E; exact (H (S k) g' E)).
  rewrite (nth_some_eq G g v GU Ev). reflexivity.
Qed.

(** ** The suffix's frame *)

(** Below the arena's top at the entry, outside the headers, no byte
    changes, nor any header's fourth word. *)
Definition suffix_frame (q : step_input) (s s' : state) : Prop :=
  (forall x, x < si_hp q -> (x < tab_base \/ heap_base (List.length (si_sts q)) <= x) ->
     mem_bytes (s_mem s') x = mem_bytes (s_mem s) x) /\
  (forall j, (j < List.length (si_sts q))%nat ->
     ld (mem_bytes (s_mem s')) (tab_hdr j + 12) 4 = ld (mem_bytes (s_mem s)) (tab_hdr j + 12) 4).

(** [tabs_out]'s code writes only the first three words of the headers
    it names: every other byte, their fourth words included, is kept. *)
Lemma tabs_out_w12_wp : forall M run kr kf ts offs j s st pz zf g1 code,
  tabs_out kr kf j ts offs = Some code ->
  lv s kr (V32 pz) -> lv s kf (V32 zf) -> kr <> kf -> (0 <= pz < 2 ^ 32)%Z ->
  tab_hdr (j + List.length ts) <= mem_size (s_mem s) -> (Z.of_N (tab_hdr (j + List.length ts)) < 2 ^ 32)%Z ->
  nth_error (s_globals s) 1 = Some (V32 g1) ->
  (forall i t off, nth_error ts i = Some t -> nth_error offs i = Some off ->
     Z.to_N pz + off + slot_size t <= mem_size (s_mem s) /\
     (Z.to_N pz + off + slot_size t <= tab_hdr j \/ tab_hdr (j + List.length ts) <= Z.to_N pz + off)) ->
  wp M run code s st (fun s' _ => forall x,
    (forall i, (j <= i < j + List.length ts)%nat -> ~ (tab_hdr i <= x < tab_hdr i + 12)) ->
    mem_bytes (s_mem s') x = mem_bytes (s_mem s) x).
Proof.
  intros M run kr kf. induction ts as [|t ts IH]; intros offs j s st pz zf g1 code Ec Kr Kf Dk Rp Bm Bh G1 Hs.
  - cbn in Ec. injection Ec as <-. apply wp_nil. intros x _. reflexivity.
  - destruct offs as [|off offs]; [cbn in Ec; discriminate |].
    cbn [tabs_out] in Ec.
    destruct (tab_out kr kf j t off) as [a|] eqn:Ea; [| discriminate].
    destruct (tabs_out kr kf (S j) ts offs) as [b|] eqn:Eb; [| discriminate].
    injection Ec as <-.
    cbn [List.length] in Bm, Bh, Hs |- *.
    assert (Hj : tab_hdr j + 16 <= tab_hdr (j + S (List.length ts))) by (unfold tab_hdr, tab_base; lia).
    destruct (Hs 0%nat t off eq_refl eq_refl) as [S0 D0].
    assert (Hs' : forall i t' off', nth_error ts i = Some t' -> nth_error offs i = Some off' ->
              Z.to_N pz + off' + slot_size t' <= mem_size (s_mem s) /\
              (Z.to_N pz + off' + slot_size t' <= tab_hdr (S j) \/ tab_hdr (S j + List.length ts) <= Z.to_N pz + off')).
    { intros i t' off' E1 E2. destruct (Hs (S i) t' off' E1 E2) as [B D]. split; [exact B |].
      replace (S j + List.length ts)%nat with (j + S (List.length ts))%nat by lia. rewrite tab_hdr_S. lia. }
    destruct t as [| | | | | ts0 | a0 b0 | t0 | te | t1 | te | tys0]; cbn in Ea; try discriminate.
    + (* an array *)
      cbn [slot_size] in S0, D0.
      apply (tab_out_arr_wp M run kr kf j te off _ s st _ pz zf Kr Kf Rp ltac:(lia) ltac:(lia)
               ltac:(unfold tab_hdr, tab_base in *; lia) ltac:(lia)); [| exact Ea].
      intros m' z Agr L0 L4 L8.
      set (s1 := setl (with_mem s (mk_mem m' (mem_pages (s_mem s)))) kf (V32 z)).
      assert (Kf' : lv (with_mem s (mk_mem m' (mem_pages (s_mem s)))) kf (V32 zf)) by exact Kf.
      assert (Mem1 : mem_bytes (s_mem s1) = m') by reflexivity.
      eapply wp_mono; [| apply (IH offs (S j) s1 st pz z g1 b Eb)].
      * intros s' st' H x Hx. rewrite (H x).
        { rewrite Mem1. apply Agr.
          destruct (N.lt_ge_cases x (tab_hdr j)) as [Lx | Gx]; [left; exact Lx |]. right.
          destruct (N.lt_ge_cases x (tab_hdr j + 12)) as [Lx | Gx2]; [| exact Gx2].
          exfalso. apply (Hx j); [lia | lia]. }
        { intros i Hi. apply Hx. lia. }
      * unfold s1, lv. rewrite setl_ne with (w := V32 zf) by (try exact Kf'; auto). exact Kr.
      * eapply lv_setl_same. exact Kf'.
      * exact Dk.
      * exact Rp.
      * replace (S j + List.length ts)%nat with (j + S (List.length ts))%nat by lia. unfold s1. rewrite setl_mem. exact Bm.
      * replace (S j + List.length ts)%nat with (j + S (List.length ts))%nat by lia. exact Bh.
      * unfold s1. rewrite setl_globals. exact G1.
      * intros i t' off' E1 E2. destruct (Hs' i t' off' E1 E2) as [B D].
        split; [unfold s1; rewrite setl_mem; exact B | exact D].
    + (* the carried table *)
      cbn [slot_size] in S0, D0.
      apply (tab_out_ref_wp M run kr kf j te off _ s st _ pz zf g1 Kr Kf Rp ltac:(lia) ltac:(lia)
               ltac:(unfold tab_hdr, tab_base in *; lia) G1); [| exact Ea].
      intros E z.
      set (s1 := setl s kf (V32 z)).
      eapply wp_mono; [| apply (IH offs (S j) s1 st pz z g1 b Eb)].
      * intros s' st' H x Hx. rewrite (H x) by (intros i Hi; apply Hx; lia). unfold s1. rewrite setl_mem. reflexivity.
      * unfold s1, lv. rewrite setl_ne with (w := V32 zf) by (try exact Kf; auto). exact Kr.
      * eapply lv_setl_same. exact Kf.
      * exact Dk.
      * exact Rp.
      * unfold s1. rewrite setl_mem. replace (S j + List.length ts)%nat with (j + S (List.length ts))%nat by lia. exact Bm.
      * replace (S j + List.length ts)%nat with (j + S (List.length ts))%nat by lia. exact Bh.
      * unfold s1. rewrite setl_globals. exact G1.
      * intros i t' off' E1 E2. destruct (Hs' i t' off' E1 E2) as [B D].
        split; [unfold s1; rewrite setl_mem; exact B | exact D].
Qed.

Timeout 300 Print Assumptions tabs_out_w12_wp.

Section TabSuffix.
Variable L : prim_lib.
Hypothesis library_values : lib_ok alloc L.
Hypothesis library_footprints : lib_okF alloc L.
(** Instance contract: no in-place insertion instance. Supplied by
    [proved_lib] and [proved_lib_st] (their [pl_inst] refuses [PInsRows]). *)
Hypothesis insertion_none : no_insertion L.
Section TabSuffixMode.
Variable use_ins : bool.
(** Generated step: every next table is an array. Supplied by genh's
    structure (a next table is [XGlob] of a [PArr] definition) and the
    library's [PArr] instances returning [YA]. *)
Hypothesis step_tables_arrays : forall q p, step_pre_b use_ins L q -> plan_static L q p -> forallb isYA (cp_tgs p) = true.
(** The prefix's provenance at its end ([prefix_tables]): the arrays were
    allocated during the step, apart, and no other value's or output's
    representation (cells or string payloads) lies in them. Supplied by
    allocation-order freshness of the [PArr]/merge results and the
    payload-only footprint simulation of the prefix. *)
Hypothesis step_prefix_tables : forall q p F s st hp G vs ws, step_pre_b use_ins L q -> plan_static L q p ->
  step_reached q p F (cp_ip p ++ cp_prefix p) s st ->
  run_defs (map raw_rows (si_facts q) ++ tagged (si_rows q)) (gp_defs (gk_step (si_gc q))) = Some G ->
  gevals G [] (cp_es p) = Some vs -> st = rev ws ->
  minv L (heap_base (List.length (si_sts q))) (si_module q) (cp_cE p) (cp_Gs p) [] G []
    (List.length (c_locals (cp_c1 p))) hp s ->
  prefix_tables q p G vs ws s hp.

(** The suffix's boundary, and its frame ([suffix_frame]: the
    keep-view variant's step reads its tables' step-start rows below
    the arena's top through it). *)
Theorem step_suffix_save_tab_fr_b :
  forall q p F s st, step_pre_b use_ins L q -> plan_static L q p -> prefix_ready L q p s st ->
  step_reached q p F (cp_ip p ++ cp_prefix p) s st ->
  wp (si_module q) (exec F (si_module q)) (cp_suffix p) s st (fun s' st' =>
    (st' = [] /\ exists rd tabs rows h hp, suffix_ready q p rd tabs rows h hp s' /\
      suffix_bound q p rd rows h hp s') /\ suffix_frame q s s').
Proof.
  intros q p F s st Pre Static Prefix Reach.
  change (wp (si_module q) (exec F (si_module q)) (cp_suffix p) s st
    (fun s' st' => suffix_post q p s' st' /\ suffix_frame q s s')).
  destruct (prefix_frame_tab L q p F s st library_values library_footprints Pre Static Reach)
    as (L0 & Gtl & hpx & Ehpx & Lhpx).
  pose proof (cp_c_pos _ _ _ Static) as Lc.
  destruct Prefix as (hp & G & vs & ws & Rd & Re & Hst & Inv & FH & FG & RH & RG & Own).
  pose proof (step_prefix_tables q p F s st hp G vs ws Pre Static Reach Rd Re Hst Inv) as PT.
  destruct (plan_tables_checked _ _ _ Static) as [Tty Rsz].
  pose proof (step_tables_arrays q p Pre Static) as Arr.
  pose proof Static as (Fn & Params & Results & Body & Main & Tail & Tabs & Fresh & X & X2 & Hd & He & Defs & Exps &
    Mod & Start & B & Y & FlatO & Code & DataTail).
  destruct Code as (Step & Input & tc & cc & cx & mk & cr & kr & c3 & c4 & epi & c5 & te & c6 & c7 & c8 & c9 & c10 &
    Ec & Em & E3 & E4 & E5 & Ete & E6 & E7 & E8 & E9 & E10 & E11 & Tg & Lts & Ltc & Esuf).
  (* the next tables: arrays of the schemas, read from globals *)
  assert (Ttc : forall k t tk, nth_error tc k = Some t -> nth_error (si_sts q) k = Some tk -> t = YA (tab_ty tk)).
  { intros k t tk Et Ek. rewrite <- Tg in Et.
    destruct (tab_type_ok_nth _ _ _ _ _ Tty ltac:(rewrite Tg; exact Ltc) Et Ek) as [-> | ->]; [reflexivity |].
    exfalso. rewrite forallb_forall in Arr. specialize (Arr _ (nth_error_In _ _ Et)). discriminate Arr. }
  assert (IsT : forallb is_tab_ty tc = true).
  { apply forallb_forall. intros t Ht. apply In_nth_error in Ht as [k Ek].
    assert (Kn : (k < List.length (si_sts q))%nat) by (rewrite <- Ltc; apply nth_error_Some; congruence).
    destruct (nth_error (si_sts q) k) as [tk|] eqn:Es; [| apply nth_error_None in Es; lia].
    rewrite (Ttc k t tk Ek Es). reflexivity. }
  destruct (tables_globs L _ (cp_Gs p) (cp_tables p) (cp_c2 p) tc cc cx insertion_none Tail Ec IsT) as [gl Egl].
  pose proof Ec as Ec'. rewrite Egl in Ec'.
  destruct (cexps_globs _ _ _ _ _ _ _ _ _ Ec') as (Ecx & Lgl & kks & Lkk & Fk & Ecc).
  subst cx cc.
  (* the scratch locals: all after the record's *)
  pose proof (mk_record_ext _ _ _ _ Em) as Xcr.
  assert (Xc1 : ext (cp_c p) (cp_c1 p)) by exact (cdefs_ext_okA L library_values _ _ _ _ _ _ _ Hd Defs).
  assert (X12 : ext (cp_c1 p) (cp_c2 p)) by exact (cexps_ext_okA L library_values _ _ _ _ _ _ _ _ He Exps).
  assert (Xc2 : ext (cp_c p) (cp_c2 p)) by exact (ext_trans _ _ _ Xc1 X12).
  set (n := List.length (c_locals cr)).
  assert (Ln : (1 <= n)%nat) by (pose proof (ext_length _ _ Xc2); pose proof (ext_length _ _ Xcr); unfold n; lia).
  destruct (fresh_vt_eq _ _ _ _ E3) as [Ekr L3]. destruct (fresh_vt_eq _ _ _ _ E4) as [Ekf L4].
  destruct (rows_epi_inv _ _ _ _ _ _ _ E5) as (OkO & Ekh & L5 & Eepi).
  destruct (fresh_vt_eq _ _ _ _ E6) as [Ekp L6]. destruct (fresh_vt_eq _ _ _ _ E7) as [Eke L7].
  destruct (fresh_vt_eq _ _ _ _ E8) as [Eks L8]. destruct (fresh_vt_eq _ _ _ _ E9) as [Ekl L9].
  destruct (fresh_vt_eq _ _ _ _ E10) as [Ekd L10]. destruct (fresh_kq_eq _ _ _ _ _ E11) as [Ekq L11]. apply (f_equal c_locals) in L11. cbn [c_locals] in L11.
  assert (LcE : c_locals (cp_cE p) = c_locals cr ++
    [I32; I32; I32; I32; I32; I32; I32; I64; I64; I32; I32; I32; I32; I32; I32] ++ (if si_v q then repeat I32 (List.length (si_sts q)) else [])).
  { rewrite L11, L10, L9, L8, L7, L6, L5, L4, L3. rewrite <- !app_assoc. reflexivity. }
  assert (Len3 : List.length (c_locals c3) = (n + 1)%nat) by (rewrite L3, length_app; reflexivity).
  assert (Len4 : List.length (c_locals c4) = (n + 2)%nat) by (rewrite L4, length_app, Len3; cbn; lia).
  assert (Len5 : List.length (c_locals c5) = (n + 9)%nat) by (rewrite L5, length_app, Len4; cbn; lia).
  assert (Len6 : List.length (c_locals c6) = (n + 10)%nat) by (rewrite L6, length_app, Len5; cbn; lia).
  assert (Len7 : List.length (c_locals c7) = (n + 11)%nat) by (rewrite L7, length_app, Len6; cbn; lia).
  assert (Len8 : List.length (c_locals c8) = (n + 12)%nat) by (rewrite L8, length_app, Len7; cbn; lia).
  assert (Len9 : List.length (c_locals c9) = (n + 13)%nat) by (rewrite L9, length_app, Len8; cbn; lia).
  assert (Len10 : List.length (c_locals c10) = (n + 14)%nat) by (rewrite L10, length_app, Len9; cbn; lia).
  rewrite Len3 in Ekf. rewrite Len4 in Ekh. rewrite Len5 in Ekp. rewrite Len6 in Eke. rewrite Len7 in Eks.
  rewrite Len8 in Ekl. rewrite Len9 in Ekd. rewrite Len10 in Ekq. fold n in Ekr.
  assert (TyE : forall i t, nth_error [I32; I32; I32; I32; I32; I32; I32; I64; I64; I32; I32; I32; I32; I32; I32] i = Some t ->
    nth_error (c_locals (cp_cE p)) (n + i) = Some t).
  { intros i t Ei. rewrite LcE, nth_error_app2 by (unfold n; lia). unfold n. rewrite Nat.add_comm, Nat.add_sub. rewrite nth_error_app1 by (apply nth_error_Some; congruence). exact Ei. }
  assert (Xr : ext cr (cp_cE p)).
  { pose proof (fresh_vt_ext _ _ _ _ E3) as Y3. pose proof (fresh_vt_ext _ _ _ _ E4) as Y4.
    pose proof (rows_epi_ext _ _ _ _ _ _ _ E5) as Y5. pose proof (fresh_vt_ext _ _ _ _ E6) as Y6.
    pose proof (fresh_vt_ext _ _ _ _ E7) as Y7. pose proof (fresh_vt_ext _ _ _ _ E8) as Y8.
    pose proof (fresh_vt_ext _ _ _ _ E9) as Y9. pose proof (fresh_vt_ext _ _ _ _ E10) as Y10.
    pose proof (fresh_kq_ext _ _ _ _ _ E11) as Y11.
    exact (ext_trans _ _ _ Y3 (ext_trans _ _ _ Y4 (ext_trans _ _ _ Y5 (ext_trans _ _ _ Y6
      (ext_trans _ _ _ Y7 (ext_trans _ _ _ Y8 (ext_trans _ _ _ Y9 (ext_trans _ _ _ Y10 Y11)))))))). }
  assert (Tkr : nth_error (c_locals (cp_cE p)) kr = Some I32)
    by (rewrite Ekr, <- (Nat.add_0_r n); exact (TyE 0%nat I32 eq_refl)).
  assert (Tkf : nth_error (c_locals (cp_cE p)) (cp_kf p) = Some I32) by (rewrite Ekf; exact (TyE 1%nat I32 eq_refl)).
  assert (Tkh : nth_error (c_locals (cp_cE p)) (cp_kh p) = Some I32) by (rewrite Ekh; exact (TyE 2%nat I32 eq_refl)).
  assert (Tkp : nth_error (c_locals (cp_cE p)) (cp_kp p) = Some I32) by (rewrite Ekp; exact (TyE 9%nat I32 eq_refl)).
  assert (Tke : nth_error (c_locals (cp_cE p)) (cp_ke p) = Some I32) by (rewrite Eke; exact (TyE 10%nat I32 eq_refl)).
  assert (Tks : nth_error (c_locals (cp_cE p)) (cp_kscan p) = Some I32) by (rewrite Eks; exact (TyE 11%nat I32 eq_refl)).
  assert (Tkl : nth_error (c_locals (cp_cE p)) (cp_kl p) = Some I32) by (rewrite Ekl; exact (TyE 12%nat I32 eq_refl)).
  assert (Tkd : nth_error (c_locals (cp_cE p)) (cp_kd p) = Some I32) by (rewrite Ekd; exact (TyE 13%nat I32 eq_refl)).
  assert (Tkq : nth_error (c_locals (cp_cE p)) (cp_kq p) = Some I32) by (rewrite Ekq; exact (TyE 14%nat I32 eq_refl)).
  (* the prefix's state *)
  destruct Inv as (Mo & T0 & A0 & Dat0 & MG & _ & BGs & _).
  pose proof (mod_ok_alloc _ _ _ Mo) as Hf.
  pose proof Pre as (_ & _ & _ & _ & FlatS & _ & _ & BoundI & GapI & _).
  assert (Ehp : hp = hpx).
  { pose proof A0 as (g0 & Eg0 & _). rewrite Eg0 in Ehpx. cbn [nth_error] in Ehpx.
    injection Ehpx as E. apply N2Z.inj in E. exact E. }
  subst hpx.
  assert (Hbase : N.of_nat (si_base q) <= hp) by (rewrite Nat2N.inj_add in BoundI; lia).
  destruct (proj1 Own) as (hs0 & g1s & ts0 & Egs & _ & Bnds & Dats & _).
  assert (Eg1 : g1s = si_top q).
  { rewrite Egs in Gtl. cbn [tl] in Gtl. injection Gtl as E _. apply N2Z.inj in E. exact E. }
  subst g1s.
  assert (HB0 : heap_base (List.length (si_sts q)) <= hp) by lia.
  pose proof A0 as (gA & EgA & HszA & H8A & H32A & PgA).
  assert (HBpos : tab_base < heap_base (List.length (si_sts q))) by (unfold heap_base, tab_hdr, tab_base; lia).
  (* each table's array at the prefix's end *)
  set (tks := combine tc kks).
  set (twss := map (fun tk => lslice (s_locals s) (snd tk) (nflat (fst tk))) tks).
  set (tvs := map (fun g => nth g G GU) gl).
  assert (Ltw : List.length twss = List.length (si_sts q)) by (unfold twss, tks; rewrite length_map, length_combine; lia).
  assert (Ltv : List.length tvs = List.length (si_sts q)) by (unfold tvs; rewrite length_map; lia).
  assert (TabK : forall k tk, nth_error (si_sts q) k = Some tk -> exists g kk pt ct v,
      nth_error gl k = Some g /\ nth_error tc k = Some (YA (tab_ty tk)) /\ nth_error kks k = Some kk /\
      nth_error (cp_Gs p) g = Some (YA (tab_ty tk), kk) /\
      nth_error twss k = Some [V32 pt; V32 ct] /\ nth_error tvs k = Some v /\
      tab_arr q p G s k tk pt ct v /\
      fsY tab_base (heap_base (List.length (si_sts q))) (mem_bytes (s_mem s)) hp (YA (tab_ty tk)) [V32 pt; V32 ct] v /\
      fsY (si_top q) (N.of_nat (si_base q)) (mem_bytes (s_mem s)) hp (YA (tab_ty tk)) [V32 pt; V32 ct] v).
  { intros k tk Ek.
    assert (Kn : (k < List.length (si_sts q))%nat) by (apply nth_error_Some; congruence).
    destruct (nth_error gl k) as [g|] eqn:Eg; [| apply nth_error_None in Eg; lia].
    destruct (nth_error tc k) as [t|] eqn:Et; [| apply nth_error_None in Et; lia].
    destruct (nth_error kks k) as [kk|] eqn:Ekk; [| apply nth_error_None in Ekk; lia].
    pose proof (Ttc k t tk Et Ek) as ->.
    pose proof (cl_Forall2_nth _ _ _ _ _ _ Fk Eg (nth_error_combine' tc kks k _ kk Et Ekk)) as Gg. cbv beta in Gg.
    destruct (fenv_nth _ _ _ _ _ _ _ g _ FH Gg) as [v [Ev Fv]].
    destruct (fenv_nth _ _ _ _ _ _ _ g _ FG Gg) as [v' [Ev' Fv']].
    rewrite Ev in Ev'. injection Ev' as <-.
    cbn [fst snd] in Fv, Fv'.
    assert (Nf : nflat (YA (tab_ty tk)) = 2%nat) by reflexivity. rewrite Nf in Fv, Fv'.
    assert (Shape : exists pt ct, lslice (s_locals s) kk 2 = [V32 pt; V32 ct]).
    { pose proof (rflat_shape _ _ _ _ _ (fsY_rflat _ _ _ _ _ _ _ Fv)) as Sh.
      destruct (lslice (s_locals s) kk 2) as [|[pt|pt] [|[ct|ct] [|]]]; cbn in Sh; try discriminate. eauto. }
    destruct Shape as (pt & ct & Esl). rewrite Esl in Fv, Fv'.
    exists g, kk, pt, ct, v. split; [first [reflexivity | exact Eg] |]. split; [reflexivity |]. split; [first [reflexivity | exact Ekk] |].
    split; [exact Gg |].
    split; [unfold twss, tks; rewrite nth_error_map, (nth_error_combine' tc kks k _ kk Et Ekk); cbn [option_map fst snd];
            rewrite Nf, Esl; reflexivity |].
    split; [unfold tvs; rewrite nth_error_map, Eg; cbn [option_map]; rewrite (nth_some_eq G g v GU Ev); reflexivity |].
    split; [split; [exact Ek | exists g, kk; split; [rewrite Egl, nth_error_map, Eg; reflexivity |];
            split; [exact Gg |]; split; [exact Esl | exact Ev]] |].
    split; [exact Fv | exact Fv']. }
  (* ---- the run: the tables' words onto the stack ---- *)
  rewrite Esuf. subst st.
  assert (Bk : Forall (fun tk => (snd tk + nflat (fst tk) <= List.length (s_locals s))%nat) tks).
  { assert (Lc1E : (List.length (c_locals (cp_c1 p)) <= List.length (s_locals s))%nat).
    { rewrite <- (length_map typeof (s_locals s)), T0. apply ext_length. exact (ext_trans _ _ _ X12 X2). }
    apply Forall_forall. intros [t kk] Hin. apply In_nth_error in Hin as [k Ek]. unfold tks in Ek.
    assert (Kt : (k < List.length tc)%nat) by (apply nth_error_Some_length' in Ek; rewrite length_combine in Ek; lia).
    destruct (nth_error tc k) as [t'|] eqn:Et; [| apply nth_error_None in Et; lia].
    destruct (nth_error kks k) as [kk'|] eqn:Ekk; [| apply nth_error_None in Ekk; lia].
    rewrite (nth_error_combine' tc kks k t' kk' Et Ekk) in Ek. injection Ek as <- <-.
    destruct (nth_error gl k) as [g|] eqn:Eg; [| apply nth_error_None in Eg; lia].
    pose proof (cl_Forall2_nth _ _ _ _ _ _ Fk Eg (nth_error_combine' tc kks k _ _ Et Ekk)) as Gg. cbv beta in Gg.
    unfold mbound in BGs. rewrite Forall_forall in BGs. pose proof (BGs _ (nth_error_In _ _ Gg)) as Bg.
    cbn [fst snd] in Bg |- *. lia. }
  apply globs_wp; [exact Bk |].
  change (concat (map (fun tk : gty * nat => lslice (s_locals s) (snd tk) (nflat (fst tk))) (combine tc kks)))
    with (concat twss).
  (* ---- the record of the outputs and the arrays ---- *)
  destruct (fsYs_split _ _ _ _ _ _ _ RH) as (Ews & TyO & LvO & LsO & FOH).
  pose proof (fsYs_split _ _ _ _ _ _ _ RG) as (_ & _ & _ & _ & FOG).
  set (wso := split_ws (cp_ts p) ws) in *.
  replace (rev (concat twss) ++ rev ws) with (rev (concat (wso ++ twss)) ++ [])
    by (rewrite app_nil_r, concat_app, <- Ews, rev_app_distr; reflexivity).
  assert (OkO' : forallb out_ok (combine (cp_ts p) (si_outs q)) = true)
    by (rewrite <- (combine_app_l (cp_ts p) tc (si_outs q) Lts); exact OkO).
  assert (FbI : Forall (fun t => fb_indep t = true) (cp_ts p ++ tc)).
  { apply Forall_app. split; [exact (outs_fb _ _ Lts OkO') |].
    apply Forall_forall. intros t Ht. apply In_nth_error in Ht as [k Ek].
    assert (Kn : (k < List.length (si_sts q))%nat) by (rewrite <- Ltc; apply nth_error_Some; congruence).
    destruct (nth_error (si_sts q) k) as [tk|] eqn:Es; [| apply nth_error_None in Es; lia].
    rewrite (Ttc k t tk Ek Es). reflexivity. }
  assert (TyW : Forall2 (fun t w => map typeof w = flat t) (cp_ts p ++ tc) (wso ++ twss)).
  { apply Forall2_app; [exact TyO |]. apply Forall2_nth_intro; [lia |].
    intros k t w Et Ew.
    assert (Kn : (k < List.length (si_sts q))%nat) by (rewrite <- Ltc; apply nth_error_Some; congruence).
    destruct (nth_error (si_sts q) k) as [tk|] eqn:Es; [| apply nth_error_None in Es; lia].
    destruct (TabK k tk Es) as (g & kk & pt & ct & v & _ & Et' & _ & _ & Ew' & _).
    rewrite Et in Et'. injection Et' as ->. rewrite Ew in Ew'. injection Ew' as ->. reflexivity. }
  assert (LvW : List.length (vs ++ tvs) = List.length (cp_ts p ++ tc)) by (rewrite !length_app; lia).
  assert (RfW : forall d t w v, nth_error (cp_ts p ++ tc) d = Some t -> nth_error (wso ++ twss) d = Some w ->
     nth_error (vs ++ tvs) d = Some v -> rflat (mem_bytes (s_mem s)) hp t w v).
  { intros d t w v Et Ew Ev.
    destruct (Nat.lt_ge_cases d (List.length (cp_ts p))) as [Lt | Ge].
    - rewrite nth_error_app1 in Et, Ew, Ev by lia.
      exact (fsY_rflat _ _ _ _ _ _ _ (FOH d t w v Et Ew Ev)).
    - rewrite nth_error_app2 in Et, Ew, Ev by lia.
      rewrite LsO in Ew. rewrite LvO in Ev.
      set (k := (d - List.length (cp_ts p))%nat) in *.
      assert (Kn : (k < List.length (si_sts q))%nat) by (rewrite <- Ltc; apply nth_error_Some; congruence).
      destruct (nth_error (si_sts q) k) as [tk|] eqn:Es; [| apply nth_error_None in Es; lia].
      destruct (TabK k tk Es) as (g & kk & pt & ct & v' & _ & Et' & _ & _ & Ew' & Ev' & _ & FHk & _).
      rewrite Et in Et'. injection Et' as ->. rewrite Ew in Ew'. injection Ew' as ->.
      rewrite Ev in Ev'. injection Ev' as ->. exact (fsY_rflat _ _ _ _ _ _ _ FHk). }
  apply wp_app.
  eapply wp_mono; [| exact (mk_record_wf (cp_ts p ++ tc) (cp_c2 p) mk cr Em (si_module q) F s [] hp (cp_cE p)
    (wso ++ twss) (vs ++ tvs) Xr Hf T0 A0 FbI TyW LvW RfW)].
  intros s1 st1 (T1 & Gr1 & -> & WF1).
  set (hp1 := hp + msize (YT (cp_ts p ++ tc))) in *.
  pose proof Gr1 as (Fr1 & Tg1 & A1 & [Mn1 Le1]).
  pose proof A1 as (gA1 & EgA1 & HszA1 & _ & H32A1 & _).
  destruct (wfields_app _ _ _ _ _ _ _ LsO WF1) as [WFo WFt].
  assert (Fe : hp + fend (cp_ts p) 0 <= hp1 /\ hp + fend (cp_ts p ++ tc) 0 <= hp1).
  { assert (U : fend (cp_ts p ++ tc) 0 <= msize (YT (cp_ts p ++ tc)))
      by (change (msize (YT (cp_ts p ++ tc))) with (up 8 (fend (cp_ts p ++ tc) 0)); apply up_ge; lia).
    rewrite fend_app in U |- *. pose proof (fend_ge tc (fend (cp_ts p) 0)). unfold hp1. lia. }
  (* ---- kr := the record; kf := 0 ---- *)
  cbn [app].
  destruct (ltyp s1 _ kr I32 T1 Tkr) as [w0 [K0 Tw0]].
  apply (wp_lset' _ _ kr _ s1 [] _ (V32 (Z.of_N hp)) w0 K0 Tw0).
  set (s2 := setl s1 kr (V32 (Z.of_N hp))).
  assert (T2 : map typeof (s_locals s2) = c_locals (cp_cE p)) by (eapply typeof_setl'; [exact K0 | exact Tw0 | exact T1]).
  apply wp_cons. cbn [step exec_basic mkval]. change (wrap I32 0) with 0%Z.
  destruct (ltyp s2 _ (cp_kf p) I32 T2 Tkf) as [wf [Kf0 Twf]].
  apply (wp_lset' _ _ (cp_kf p) _ s2 [] _ (V32 0) wf Kf0 Twf).
  set (s3 := setl s2 (cp_kf p) (V32 0)).
  assert (T3 : map typeof (s_locals s3) = c_locals (cp_cE p)) by (eapply typeof_setl'; [exact Kf0 | exact Twf | exact T2]).
  (* ---- the row results' header ---- *)
  rewrite Eepi.
  replace (firstn (List.length (si_outs q)) (cp_ts p ++ tc)) with (cp_ts p)
    by (rewrite <- Lts, firstn_app, firstn_all, Nat.sub_diag, firstn_O, app_nil_r; reflexivity).
  rewrite offsets_app, outs_code_offs by (rewrite offsets_length; reflexivity).
  rewrite <- app_assoc. apply wp_app.
  destruct (ltyp s3 _ (cp_kh p) I32 T3 Tkh) as [w1 [K1 Tw1]].
  assert (A3 : arena (s_globals s3) (s_mem s3) hp1) by (unfold s3, s2; rewrite !setl_globals, !setl_mem; exact A1).
  apply (alloc_into_wp _ F s3 [] (cp_kh p) (8 * N.of_nat (List.length (si_outs q))) hp1 w1 _ Hf A3 K1 Tw1).
  intros s4 Ls4 A4 Tg4 Sb4.
  assert (Hk4 : (cp_kh p < List.length (s_locals s3))%nat) by (eapply lv_length; exact K1).
  assert (T4 : map typeof (s_locals s4) = c_locals (cp_cE p))
    by (rewrite Ls4, (typeof_lset _ _ _ w1 K1) by (rewrite Tw1; reflexivity); exact T3).
  assert (Kr4 : lv s4 kr (V32 (Z.of_N hp))).
  { unfold lv. rewrite Ls4, nth_error_lset1_other by (try exact Hk4; rewrite Ekr, Ekh; lia).
    unfold s3. rewrite (setl_ne s2 (cp_kf p) (V32 0) kr wf Kf0) by (rewrite Ekr, Ekf; lia).
    exact (lv_setl_same _ _ _ _ K0). }
  assert (Kh4 : lv s4 (cp_kh p) (V32 (Z.of_N hp1))) by (unfold lv; rewrite Ls4; apply nth_error_lset1_same; exact Hk4).
  assert (Sb4' : same_below hp1 (mem_bytes (s_mem s1)) (mem_bytes (s_mem s4))).
  { unfold s3, s2 in Sb4. rewrite !setl_mem in Sb4. exact Sb4. }
  (* ---- every output, against any two regions below the old top ---- *)
  assert (OutRun : forall a0 b0 a1 b1, b0 <= hp -> b1 <= hp ->
    fsYs a0 b0 (mem_bytes (s_mem s)) hp (cp_ts p) ws vs -> fsYs a1 b1 (mem_bytes (s_mem s)) hp (cp_ts p) ws vs ->
    outs a0 b0 hp (fend (cp_ts p) 0) -> outs a1 b1 hp (fend (cp_ts p) 0) ->
    wp (si_module q) (exec F (si_module q))
      (outs_code kr (cp_kh p) (cp_kh p + 1) (cp_kh p + 2) (cp_kh p + 3) (cp_kh p + 4) (cp_kh p + 5) (cp_kh p + 6) 0
         (cp_ts p) (offsets 0 (cp_ts p)) (si_outs q)) s4 []
      (fun s' st' => st' = [] /\ exists hp5 rd5,
         oinvF a0 b0 a1 b1 (mem_bytes (s_mem s1)) hp1 hp1 (List.length (si_outs q)) (si_outs q) rd5 s' hp5 /\
         all_some (map unrows_w vs) = Some rd5 /\ lv s' (cp_kh p) (V32 (Z.of_N hp1)) /\
         tl (s_globals s') = tl (s_globals s4) /\ hp1 + 8 * N.of_nat (List.length (si_outs q)) <= hp5 /\
         map typeof (s_locals s') = c_locals (cp_cE p) /\
         (forall x, (x <> cp_kh p + 1)%nat -> (x <> cp_kh p + 5)%nat -> (x <> cp_kh p + 2)%nat -> (x <> cp_kh p + 6)%nat ->
            (x <> cp_kh p + 3)%nat -> (x <> cp_kh p + 4)%nat -> nth_error (s_locals s') x = nth_error (s_locals s4) x))).
  { intros a0 b0 a1 b1 Hb0 Hb1 F0 F1 O0 O1.
    destruct (fsYs_split _ _ _ _ _ _ _ F0) as (_ & _ & _ & _ & FO0).
    destruct (fsYs_split _ _ _ _ _ _ _ F1) as (_ & _ & _ & _ & FO1).
    fold wso in FO0, FO1.
    assert (Fbo : Forall (fun t => fb_indep t = true) (cp_ts p)) by exact (outs_fb _ _ Lts OkO').
    assert (Rm : flds (rmem (mem_bytes (s_mem s1)) hp1) (cp_ts p) hp 0 vs).
    { apply (wfields_rmem _ (mem_bytes (s_mem s)) hp hp1 _ wso vs hp 0 WFo Fbo LsO LvO); try lia.
      - intros d t w v Et Ew Ev. exact (fsY_rflat _ _ _ _ _ _ _ (FOH d t w v Et Ew Ev)).
      - exact Mn1. }
    assert (Ry0 : flds (rY a0 b0 (mem_bytes (s_mem s1)) hp1) (cp_ts p) hp 0 vs).
    { apply (wfields_rY a0 b0 _ (mem_bytes (s_mem s)) hp hp1 _ wso vs hp 0 WFo Fbo LsO LvO FO0 Mn1); try lia.
      rewrite N.add_0_r, N.sub_0_r. exact O0. }
    assert (Ry1 : flds (rY a1 b1 (mem_bytes (s_mem s1)) hp1) (cp_ts p) hp 0 vs).
    { apply (wfields_rY a1 b1 _ (mem_bytes (s_mem s)) hp hp1 _ wso vs hp 0 WFo Fbo LsO LvO FO1 Mn1); try lia.
      rewrite N.add_0_r, N.sub_0_r. exact O1. }
    assert (Hi4 : oinvF a0 b0 a1 b1 (mem_bytes (s_mem s1)) hp1 hp1 (List.length (si_outs q)) [] [] s4 (hp1 + 8 * N.of_nat (List.length (si_outs q))))
      by (apply oinvF_empty; [exact A4 | lia | lia | exact Sb4']).
    rewrite <- (app_nil_r (outs_code _ _ _ _ _ _ _ _ _ _ _ _)).
    apply (outs_codeF_wp (si_module q) F kr (cp_kh p) (cp_kh p + 1) (cp_kh p + 2) (cp_kh p + 3) (cp_kh p + 4)
      (cp_kh p + 5) (cp_kh p + 6) (c_locals (cp_cE p)) a0 b0 a1 b1 (mem_bytes (s_mem s1)) hp1 hp1 (List.length (si_outs q))
      (Z.of_N hp) (cp_ts p) 0 vs (si_outs q) 0 [] [] s4 (hp1 + 8 * N.of_nat (List.length (si_outs q))) [] [] _ Hf).
    - rewrite Ekr, Ekh. repeat constructor; cbn [In]; lia.
    - exact T4.
    - rewrite Ekh. replace (n + 2 + 1)%nat with (n + 3)%nat by lia. exact (TyE 3%nat I32 eq_refl).
    - rewrite Ekh. replace (n + 2 + 2)%nat with (n + 4)%nat by lia. exact (TyE 4%nat I32 eq_refl).
    - rewrite Ekh. replace (n + 2 + 3)%nat with (n + 5)%nat by lia. exact (TyE 5%nat I32 eq_refl).
    - rewrite Ekh. replace (n + 2 + 4)%nat with (n + 6)%nat by lia. exact (TyE 6%nat I32 eq_refl).
    - rewrite Ekh. replace (n + 2 + 5)%nat with (n + 7)%nat by lia. exact (TyE 7%nat I64 eq_refl).
    - rewrite Ekh. replace (n + 2 + 6)%nat with (n + 8)%nat by lia. exact (TyE 8%nat I64 eq_refl).
    - exact Kr4.
    - exact Kh4.
    - lia.
    - rewrite N2Z.id. exact Rm.
    - rewrite N2Z.id. exact Ry0.
    - rewrite N2Z.id. exact Ry1.
    - lia.
    - lia.
    - exact Lts.
    - exact OkO'.
    - rewrite flat_cols_wc. exact FlatO.
    - exact Hi4.
    - reflexivity.
    - lia.
    - lia.
    - intros s5 hp5 rd5 Hi5 Erd Kh5 Tg5 Le5 T5 Fr5.
      apply wp_nil. split; [reflexivity |]. exists hp5, rd5. cbn [app] in Hi5.
      split; [exact Hi5 |]. split; [exact Erd |]. split; [exact Kh5 |]. split; [exact Tg5 |].
      split; [lia |]. split; [exact T5 | exact Fr5]. }
  (* the regions: the headers with the gap, and the headers with each array *)
  assert (OH : outs tab_base (heap_base (List.length (si_sts q))) hp (fend (cp_ts p) 0))
    by (intros x Lx Hx; right; lia).
  assert (OG : outs (si_top q) (N.of_nat (si_base q)) hp (fend (cp_ts p) 0))
    by (intros x Lx Hx; right; lia).
  set (TabC := fun (a : nat * list ty * Z * Z * gv) =>
    let '(k, tk, pt, ct, v) := a in
    nth_error (si_sts q) k = Some tk /\ nth_error twss k = Some [V32 pt; V32 ct] /\ nth_error tvs k = Some v).
  assert (TabR : forall a, TabC a -> exists k tk pt ct v, a = (k, tk, pt, ct, v) /\
      tab_arr q p G s k tk pt ct v /\ nth_error tc k = Some (YA (tab_ty tk)) /\
      fsY tab_base (heap_base (List.length (si_sts q))) (mem_bytes (s_mem s)) hp (YA (tab_ty tk)) [V32 pt; V32 ct] v /\
      fsY (si_top q) (N.of_nat (si_base q)) (mem_bytes (s_mem s)) hp (YA (tab_ty tk)) [V32 pt; V32 ct] v).
  { intros [[[[k tk] pt] ct] v] (Ek & Ew & Ev).
    destruct (TabK k tk Ek) as (g & kk & pt' & ct' & v' & _ & Et & _ & _ & Ew' & Ev' & TA & FHk & FGk).
    rewrite Ew in Ew'. injection Ew' as <- <-. rewrite Ev in Ev'. injection Ev' as <-.
    exists k, tk, pt, ct, v. auto 7. }
  assert (WK : forall a, TabC a -> wp (si_module q) (exec F (si_module q))
      (outs_code kr (cp_kh p) (cp_kh p + 1) (cp_kh p + 2) (cp_kh p + 3) (cp_kh p + 4) (cp_kh p + 5) (cp_kh p + 6) 0
         (cp_ts p) (offsets 0 (cp_ts p)) (si_outs q)) s4 []
      (fun s' st' => st' = [] /\ exists hp5 rd5,
         oinvF tab_base (heap_base (List.length (si_sts q))) (reg_lo a) (reg_hi a)
           (mem_bytes (s_mem s1)) hp1 hp1 (List.length (si_outs q)) (si_outs q) rd5 s' hp5 /\
         all_some (map unrows_w vs) = Some rd5 /\ lv s' (cp_kh p) (V32 (Z.of_N hp1)) /\
         tl (s_globals s') = tl (s_globals s4) /\ hp1 + 8 * N.of_nat (List.length (si_outs q)) <= hp5 /\
         map typeof (s_locals s') = c_locals (cp_cE p) /\
         (forall x, (x <> cp_kh p + 1)%nat -> (x <> cp_kh p + 5)%nat -> (x <> cp_kh p + 2)%nat -> (x <> cp_kh p + 6)%nat ->
            (x <> cp_kh p + 3)%nat -> (x <> cp_kh p + 4)%nat -> nth_error (s_locals s') x = nth_error (s_locals s4) x))).
  { intros a Ca. destruct (TabR a Ca) as (k & tk & pt & ct & v & -> & TA & _).
    destruct (PT k tk pt ct v TA) as (Lo & Hi & _ & _ & OutsK).
    cbn [reg_lo reg_hi].
    apply (OutRun tab_base (heap_base (List.length (si_sts q))) (Z.to_N pt) (cap_hi tk pt ct) HB0 Hi RH OutsK OH).
    intros x Lx Hx. right. lia. }
  cbv beta. apply wp_app.
  eapply wp_mono; [| exact (wp_forall_cond _ TabC _ _ _ _ _ _ _ (OutRun tab_base (heap_base (List.length (si_sts q))) (si_top q) (N.of_nat (si_base q)) HB0 Hbase RH RG OH OG) WK)].
  intros s5 st5 [(-> & hp5 & rd5 & Hi5 & Erd & Kh5 & Tg5 & Le5 & T5 & Fr5) QK].
  pose proof Hi5 as (A5 & _ & _ & Sb5 & Lrd5 & _).
  pose proof A5 as (gA5 & EgA5 & HszA5 & _ & H32A5 & _).
  assert (Kr5 : lv s5 kr (V32 (Z.of_N hp))).
  { unfold lv. rewrite (Fr5 kr) by (rewrite Ekr, Ekh; lia). exact Kr4. }
  destruct (lv_i32 _ _ _ T5 Tkf) as [zf Kf5].
  assert (Gt5 : tl (s_globals s5) = V32 (Z.of_N (si_top q)) :: si_tail q).
  { rewrite Tg5, Tg4. unfold s3, s2. rewrite !setl_globals, Tg1. exact Gtl. }
  assert (Eg5 : s_globals s5 = V32 (Z.of_N hp5) :: V32 (Z.of_N (si_top q)) :: si_tail q).
  { rewrite EgA5 in Gt5 |- *. cbn [tl] in Gt5. rewrite Gt5. reflexivity. }
  (* ---- the tables' headers ---- *)
  rewrite <- Lts, skipn_offsets in Ete.
  rewrite fend_app in Fe.
  assert (Tb1 : kr <> cp_kf p) by (rewrite Ekr, Ekf; lia).
  assert (Tb2 : (0 <= Z.of_N hp < 2 ^ 32)%Z) by lia.
  assert (Tb3 : tab_hdr (0 + List.length tc) <= mem_size (s_mem s5))
    by (cbn [Nat.add]; rewrite Ltc; unfold heap_base in HB0; lia).
  assert (Tb4 : (Z.of_N (tab_hdr (0 + List.length tc)) < 2 ^ 32)%Z)
    by (cbn [Nat.add]; rewrite Ltc; unfold heap_base in HB0; lia).
  assert (Tb5 : nth_error (s_globals s5) 1 = Some (V32 (Z.of_N (si_top q)))) by (rewrite Eg5; reflexivity).
  assert (Tb6 : forall i t off, nth_error tc i = Some t -> nth_error (offsets (fend (cp_ts p) 0) tc) i = Some off ->
     Z.to_N (Z.of_N hp) + off + slot_size t <= mem_size (s_mem s5) /\
     (Z.to_N (Z.of_N hp) + off + slot_size t <= tab_hdr 0 \/ tab_hdr (0 + List.length tc) <= Z.to_N (Z.of_N hp) + off)).
  { intros i t off Et Eo. rewrite N2Z.id.
    pose proof (offsets_field_end _ _ _ _ _ Et Eo) as Fo.
    assert (Kn : (i < List.length (si_sts q))%nat) by (rewrite <- Ltc; apply nth_error_Some; congruence).
    destruct (nth_error (si_sts q) i) as [tk|] eqn:Es; [| apply nth_error_None in Es; lia].
    rewrite (Ttc i t tk Et Es) in Fo |- *. cbn [slot_size msize] in Fo |- *.
    split; [lia | right; cbn [Nat.add]; rewrite Ltc; unfold heap_base in HB0; lia]. }
  (* the frame: [te] writes the headers' first three words only *)
  pose proof (tabs_out_w12_wp (si_module q) (exec F (si_module q)) kr (cp_kf p) tc (offsets (fend (cp_ts p) 0) tc) 0 s5 []
    (Z.of_N hp) zf (Z.of_N (si_top q)) te Ete Kr5 Kf5 Tb1 Tb2 Tb3 Tb4 Tb5 Tb6) as W12.
  assert (SbM5 : same_below hp (mem_bytes (s_mem s)) (mem_bytes (s_mem s5))).
  { intros x Hx. rewrite (Sb5 x ltac:(lia)). apply Mn1. exact Hx. }
  enough (Wm : wp (si_module q) (exec F (si_module q)) te s5 [] (suffix_post q p)).
  { eapply wp_mono; [| exact (wp_and _ _ _ _ _ _ _ W12 Wm)].
    intros s6 st6 [F12 Post]. split; [exact Post |]. split.
    - intros x Lx Dx. rewrite (F12 x).
      + apply SbM5. lia.
      + intros i Hi Hx. rewrite Ltc in Hi. unfold heap_base, tab_hdr, tab_base in *. destruct Dx; lia.
    - intros j Hj. apply ld_ext. intros y Hy. rewrite (F12 y).
      + apply SbM5. unfold heap_base, tab_hdr, tab_base in *. lia.
      + intros i Hi Hx. rewrite Ltc in Hi. unfold tab_hdr, tab_base in *. cbn [N.of_nat] in Hy.
        destruct (Nat.eq_dec i j) as [-> | Ne]; [lia |].
        destruct (Nat.lt_ge_cases i j); lia. }
  rewrite <- (app_nil_r te).
  apply (tabs_out_wp _ _ kr (cp_kf p) tc (offsets (fend (cp_ts p) 0) tc) 0 [] s5 [] (suffix_post q p)
    (Z.of_N hp) zf (Z.of_N (si_top q)) te Ete Kr5 Kf5 Tb1 Tb2 Tb3 Tb4 Tb5 Tb6).
  intros s6 Gl6 Pg6 [z6 Lz6] Ag6 Te6.
    apply wp_nil.
    (* the memories: [s] (the prefix's end), [s1] (the record), [s5] (the outputs), [s6] *)
    assert (SbM : same_below hp (mem_bytes (s_mem s)) (mem_bytes (s_mem s5))).
    { intros x Hx. rewrite (Sb5 x ltac:(lia)). apply Mn1. exact Hx. }
    assert (AgF : agree_out tab_base (heap_base (List.length (si_sts q))) hp5 (mem_bytes (s_mem s5)) (mem_bytes (s_mem s6))).
    { intros x Hx Ho. apply Ag6. destruct Ho as [Ho | Ho]; [left; unfold tab_hdr; lia |].
      right. cbn [Nat.add]. rewrite Ltc. unfold heap_base in Ho. lia. }
    assert (A6 : arena (s_globals s6) (s_mem s6) hp5).
    { rewrite Gl6. destruct A5 as (g5 & E5' & Sz5 & H85 & H325 & P5). exists g5.
      unfold mem_size in *. rewrite Pg6. auto. }
    assert (Eg6 : s_globals s6 = V32 (Z.of_N hp5) :: V32 (Z.of_N (si_top q)) :: si_tail q) by (rewrite Gl6; exact Eg5).
    assert (Hk5 : (cp_kf p < List.length (s_locals s5))%nat) by (eapply lv_length; exact Kf5).
    assert (Loc6 : forall x, x <> cp_kf p -> nth_error (s_locals s6) x = nth_error (s_locals s5) x).
    { intros x Nx. rewrite Lz6. apply nth_error_lset1_other; [exact Hk5 | exact Nx]. }
    assert (T6 : map typeof (s_locals s6) = c_locals (cp_cE p)).
    { rewrite Lz6, (typeof_lset _ _ _ (V32 zf) Kf5) by reflexivity. exact T5. }
    assert (Kh6 : lv s6 (cp_kh p) (V32 (Z.of_N hp1))) by (unfold lv; rewrite Loc6 by (rewrite Ekh, Ekf; lia); exact Kh5).
    assert (L06 : lv s6 0 (V32 (Z.of_nat (si_base q)))).
    { unfold lv. rewrite Loc6 by (rewrite Ekf; lia). rewrite (Fr5 0%nat) by (rewrite Ekh; lia).
      rewrite Ls4, nth_error_lset1_other by (try exact Hk4; rewrite Ekh; lia).
      unfold s3. rewrite (setl_ne s2 (cp_kf p) (V32 0) 0 wf Kf0) by (rewrite Ekf; lia).
      unfold s2. rewrite (setl_ne s1 kr (V32 (Z.of_N hp)) 0 w0 K0) by (rewrite Ekr; lia).
      rewrite (Fr1 0%nat) by (pose proof (ext_length _ _ Xc2); lia). exact L0. }
    assert (Hord : heap_base (List.length (si_sts q)) <= si_top q /\ si_top q <= N.of_nat (si_base q) /\
      N.of_nat (si_base q) <= si_hp q /\ si_hp q <= hp).
    { rewrite Nat2N.inj_add in BoundI. lia. }
    pose proof Pre as (_ & _ & _ & [[Cv _] _] & _).
    destruct Cv as (hpe & g1e & tle & Ege & _ & _ & _ & LenR & _).
    assert (Flk : forall k tk, nth_error (si_sts q) k = Some tk -> forallb flat_col tk = true).
    { intros k tk Ek. rewrite forallb_forall in FlatS. exact (FlatS _ (nth_error_In _ _ Ek)). }
    (* each table at the end: its header, its footprints, its own payloads *)
    assert (TabF : forall k tk, nth_error (si_sts q) k = Some tk -> exists pt ct v,
      nth_error twss k = Some [V32 pt; V32 ct] /\ nth_error tvs k = Some v /\ tab_arr q p G s k tk pt ct v /\
      cbuf (mem_bytes (s_mem s6)) k = Z.to_N pt /\ cend (mem_bytes (s_mem s6)) k tk = cap_hi tk pt ct /\
      ldN (mem_bytes (s_mem s6)) (tab_hdr k) = Z.to_N pt /\
      ld (mem_bytes (s_mem s6)) (tab_hdr k + 4) 4 = ct /\ ld (mem_bytes (s_mem s6)) (tab_hdr k + 8) 4 = ct /\
      ct = Z.of_nat (List.length (rows_of v)) /\
      fsY tab_base (heap_base (List.length (si_sts q))) (mem_bytes (s_mem s)) hp (YA (tab_ty tk)) [V32 pt; V32 ct] v /\
      fsY (si_top q) (N.of_nat (si_base q)) (mem_bytes (s_mem s)) hp (YA (tab_ty tk)) [V32 pt; V32 ct] v).
    { intros k tk Ek.
      destruct (TabK k tk Ek) as (g & kk & pt & ct & v & Eg & Et & Ekk & Gg & Ew & Ev & TA & FHk & FGk).
      assert (Pf : (0 <= pt < 2 ^ 32)%Z /\ (0 <= ct < 2 ^ 32)%Z /\ ct = Z.of_nat (List.length (rows_of v))).
      { clear -FHk. destruct v; cbn [fsY] in FHk; try contradiction;
          destruct FHk as (P1 & P2 & [[Ec _] _]); auto. }
      destruct Pf as (Ppt & Pct & Ecv).
      destruct (nth_error (offsets (fend (cp_ts p) 0) tc) k) as [off|] eqn:Eo;
        [| apply nth_error_None in Eo; rewrite offsets_length in Eo; apply nth_error_Some_length' in Et; lia].
      pose proof (tabs_eff_nth _ _ _ _ _ _ k _ off Te6 Et Eo) as (H0 & H4 & H8'). cbn [Nat.add] in H0, H4, H8'.
      pose proof (wfields_nth _ _ _ _ _ _ _ _ _ WFt Et Ew Eo) as Wk.
      destruct (words_ld _ _ _ _ Ppt Pct Wk) as [W0 W4].
      pose proof (offsets_field_end _ _ _ _ _ Et Eo) as Fo. cbn [msize] in Fo.
      rewrite N2Z.id in H0, H4, H8'.
      rewrite (ld_ext (mem_bytes (s_mem s5)) (mem_bytes (s_mem s1))) in H0, H4, H8'
        by (intros y Hy; apply Sb5; cbn in Hy; lia).
      rewrite W0 in H0. rewrite W4 in H4, H8'.
      assert (E0 : ldN (mem_bytes (s_mem s6)) (tab_hdr k) = Z.to_N pt) by (unfold ldN; rewrite H0; reflexivity).
      exists pt, ct, v. split; [exact Ew |]. split; [exact Ev |]. split; [exact TA |].
      split; [unfold cbuf; exact E0 |]. split; [unfold cend, cap_hi, cbuf; rewrite E0, H8'; reflexivity |].
      split; [exact E0 |]. split; [exact H4 |]. split; [exact H8' |]. split; [exact Ecv |].
      split; [exact FHk | exact FGk]. }
    assert (TabG : forall k tk, nth_error (si_sts q) k = Some tk -> exists v,
      nth_error tvs k = Some v /\
      si_hp q <= cbuf (mem_bytes (s_mem s6)) k /\ cend (mem_bytes (s_mem s6)) k tk <= hp /\
      cbuf (mem_bytes (s_mem s6)) k <= cend (mem_bytes (s_mem s6)) k tk /\
      (List.length (rows_of v) <> 0%nat -> str_offs tk <> [] ->
         cbuf (mem_bytes (s_mem s6)) k < cend (mem_bytes (s_mem s6)) k tk) /\
      ctabF tab_base (heap_base (List.length (si_sts q))) (mem_bytes (s_mem s6)) hp5 k tk (rows_of v) /\
      ctabF (si_top q) (N.of_nat (si_base q)) (mem_bytes (s_mem s6)) hp5 k tk (rows_of v) /\
      (forall k' tk', k' <> k -> nth_error (si_sts q) k' = Some tk' ->
         ctabF (cbuf (mem_bytes (s_mem s6)) k') (cend (mem_bytes (s_mem s6)) k' tk') (mem_bytes (s_mem s6)) hp5 k tk (rows_of v) /\
         outs (cbuf (mem_bytes (s_mem s6)) k) (cend (mem_bytes (s_mem s6)) k tk)
           (cbuf (mem_bytes (s_mem s6)) k') (cend (mem_bytes (s_mem s6)) k' tk' - cbuf (mem_bytes (s_mem s6)) k')) /\
      ins_payloads_out (mem_bytes (s_mem s6)) k tk (List.length (rows_of v))).
    { intros k tk Ek.
      destruct (TabF k tk Ek) as (pt & ct & v & Ew & Ev & TA & Cb & Ce & Hd0 & Hd4 & Hd8 & Ecv & FHk & FGk).
      destruct (PT k tk pt ct v TA) as (Lo & Hi & Oth & Pay & _).
      assert (Kn : (k < List.length (si_sts q))%nat) by (apply nth_error_Some; congruence).
      assert (HBpt : heap_base (List.length (si_sts q)) <= Z.to_N pt) by lia.
      pose proof (tab_final _ k tk pt ct v _ _ _ hp hp5 _ _ (Flk k tk Ek) Kn HBpt Hi ltac:(lia) H32A5 SbM AgF
        Hd0 Hd4 Hd8 FHk FHk) as CH.
      exists v. split; [exact Ev |]. rewrite Cb, Ce.
      split; [exact Lo |]. split; [exact Hi |]. split; [unfold cap_hi; lia |].
      split.
      { intros Nn Ns. unfold cap_hi. destruct (str_offs tk) as [|o0 os] eqn:Eos; [exfalso; apply Ns; reflexivity |].
        pose proof (str_offs_bound tk o0 ltac:(rewrite Eos; left; reflexivity)) as Sbd. fold (tab_ty tk) in Sbd.
        rewrite Ecv, ZN_nat.
        assert (Pn : 1 <= N.of_nat (List.length (rows_of v))) by lia.
        assert (Pm : 8 <= msize (tab_ty tk)) by lia.
        pose proof (N.mul_le_mono 8 (msize (tab_ty tk)) 1 (N.of_nat (List.length (rows_of v))) Pm Pn). lia. }
      split; [exact CH |].
      split; [exact (tab_final _ k tk pt ct v _ _ _ hp hp5 _ _ (Flk k tk Ek) Kn HBpt Hi ltac:(lia) H32A5 SbM AgF
                Hd0 Hd4 Hd8 FHk FGk) |].
      split.
      - intros k' tk' Nk Ek'.
        destruct (TabF k' tk' Ek') as (pt' & ct' & v' & _ & _ & TA' & Cb' & Ce' & _).
        destruct (PT k' tk' pt' ct' v' TA') as (_ & _ & Oth' & _).
        destruct (Oth' k tk pt ct v (not_eq_sym Nk) TA) as [_ Fk'].
        destruct (Oth k' tk' pt' ct' v' Nk TA') as [Ap _].
        rewrite Cb', Ce'. split; [| exact Ap].
        exact (tab_final _ k tk pt ct v _ _ _ hp hp5 _ _ (Flk k tk Ek) Kn HBpt Hi ltac:(lia) H32A5 SbM AgF
          Hd0 Hd4 Hd8 FHk Fk').
      - exact (tab_final_payloads _ k tk pt ct v _ _ _ hp hp5 Kn HBpt Hi ltac:(lia) SbM AgF Hd0 Hd8 CH Pay). }
    (* the outputs: the two footprints of the run against (headers, gap), each array's of its own run *)
    assert (Sv5 : saved_outputs tab_base (heap_base (List.length (si_sts q))) (si_top q) (N.of_nat (si_base q))
      hp5 hp1 (si_outs q) rd5 s5) by exact (oinvF_saved_outputs _ _ _ _ _ _ _ _ _ _ _ _ Hi5).
    assert (AgU : forall c d, agree_union tab_base (heap_base (List.length (si_sts q))) c d hp5
      (mem_bytes (s_mem s5)) (mem_bytes (s_mem s6))).
    { intros c d x Hx Ha _. exact (AgF x Hx Ha). }
    assert (Desc : forall i ts, nth_error (si_outs q) i = Some ts ->
      forall x, hp1 + 8 * N.of_nat i <= x < hp1 + 8 * N.of_nat i + 8 -> mem_bytes (s_mem s6) x = mem_bytes (s_mem s5) x).
    { intros i ts Ei x Hx. assert (Ii : (i < List.length (si_outs q))%nat) by (apply nth_error_Some; congruence).
      apply AgF; [lia | right; lia]. }
    assert (Sv6 : saved_outputs tab_base (heap_base (List.length (si_sts q))) (si_top q) (N.of_nat (si_base q))
      hp5 hp1 (si_outs q) rd5 s6).
    { destruct Sv5 as (Sz5 & Ls5 & O5). split; [unfold mem_size in *; rewrite Pg6; exact Sz5 |].
      split; [exact Ls5 |]. intros i ts rs Ei Er.
      exact (out_atF_union_write _ _ _ _ _ _ _ _ _ _ (AgU _ _) (Desc i ts Ei) (O5 i ts rs Ei Er)). }
    assert (OutK : forall i ts rs k tk, nth_error (si_outs q) i = Some ts -> nth_error rd5 i = Some rs ->
      nth_error (si_sts q) k = Some tk -> exists l',
        fsY (cbuf (mem_bytes (s_mem s6)) k) (cend (mem_bytes (s_mem s6)) k tk) (mem_bytes (s_mem s6)) hp5 (YV (YRaw ts))
          [V32 (ld (mem_bytes (s_mem s6)) (hp1 + 8 * N.of_nat i) 4);
           V32 (ld (mem_bytes (s_mem s6)) (hp1 + 8 * N.of_nat i + 4) 4)] (GL l') /\
        all_some (map unrow l') = Some rs).
    { intros i ts rs k tk Ei Er Ek.
      destruct (TabF k tk Ek) as (pt & ct & v & Ew & Ev & TA & Cb & Ce & _).
      destruct (QK (k, tk, pt, ct, v) (conj Ek (conj Ew Ev))) as (_ & hp5' & rd5' & Hi' & Erd' & _).
      assert (Eh : hp5' = hp5).
      { pose proof Hi' as (A' & _). exact (arena_top_eq _ _ _ _ A' A5). }
      assert (Er' : rd5' = rd5) by (rewrite Erd in Erd'; injection Erd' as E; symmetry; exact E).
      subst hp5' rd5'.
      pose proof (oinvF_output _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hi' Ei Er) as Ok.
      pose proof (out_atF_union_write _ _ _ _ _ _ _ _ _ _ (AgU _ _) (Desc i ts Ei) Ok) as [_ [l' [[_ F3] Er'']]].
      exists l'. cbn [reg_lo reg_hi] in F3. rewrite Cb, Ce. split; [exact F3 | exact Er'']. }
    split; [reflexivity |].
    exists rd5, tvs, (map rows_of tvs), hp1, hp5.
    split.
    + (* suffix_ready *)
      split; [| split; [| split; [| split; [| split; [| split; [| split]]]]]].
      * unfold ir_step, ir_step_ref, run_prog. rewrite Rd, Main, geval_tup, GirProof.gevals_app, Re, Egl.
        rewrite gevals_globs.
        2: { intros k g Eg. assert (Kn : (k < List.length (si_sts q))%nat) by (rewrite <- Ltc, Lgl; apply nth_error_Some; congruence).
             destruct (nth_error (si_sts q) k) as [tk|] eqn:Es; [| apply nth_error_None in Es; lia].
             destruct (TabK k tk Es) as (g' & kk' & pt' & ct' & v' & _ & _ & _ & _ & _ & _ & TA & _).
             destruct TA as (_ & i0 & lk & Et & _ & _ & Ev). rewrite Egl, nth_error_map, Eg in Et. cbn [option_map] in Et.
             injection Et as <-. eexists. exact Ev. }
        change (map (fun g : nat => nth g G GU) gl) with tvs. cbv beta iota zeta.
        rewrite length_app, length_tagged, LenR, Ltv.
        replace (List.length vs + List.length (si_sts q) - List.length (si_sts q))%nat with (List.length vs) by lia.
        rewrite firstn_app, firstn_all, Nat.sub_diag, firstn_O, app_nil_r.
        rewrite skipn_app, skipn_all, Nat.sub_diag, skipn_O, app_nil_l.
        rewrite (map_ext unrows unrows_w unrows_w_eq), Erd. reflexivity.
      * rewrite map_map. apply map_ext_in. intros v Hv. apply In_nth_error in Hv as [k Ek].
        assert (Kn : (k < List.length (si_sts q))%nat) by (rewrite <- Ltv; apply nth_error_Some; congruence).
        destruct (nth_error (si_sts q) k) as [tk|] eqn:Es; [| apply nth_error_None in Es; lia].
        destruct (TabK k tk Es) as (g & kk & pt & ct & v' & _ & _ & _ & _ & _ & Ev & _ & FHk & _).
        rewrite Ek in Ev. injection Ev as <-. exact (arr_erase _ _ _ _ tk _ _ (Flk k tk Es) FHk).
      * rewrite length_map. exact Ltv.
      * exact A6.
      * exact Eg6.
      * exact Kh6.
      * exact Sv6.
      * intros j tys rs Ej Er. rewrite nth_error_map in Er.
        destruct (TabG j tys Ej) as (v & Ev & _ & _ & _ & _ & CH & _). rewrite Ev in Er. cbn [option_map] in Er. injection Er as <-.
        exact (ctabF_ctab _ _ _ _ _ _ _ CH).
    + (* suffix_bound *)
      unfold suffix_bound. cbv zeta.
      split; [rewrite nat_N_Z; exact L06 |].
      split; [cbn [In]; rewrite Ekp, Eke, Eks, Ekl, Ekd, Ekf, Ekq; lia |].
      split.
      { destruct (lv_i32 _ _ _ T6 Tkp) as [zp Kp]. destruct (lv_i32 _ _ _ T6 Tke) as [ze Ke].
        destruct (lv_i32 _ _ _ T6 Tks) as [zs Ks]. destruct (lv_i32 _ _ _ T6 Tkl) as [zl Kl].
        destruct (lv_i32 _ _ _ T6 Tkq) as [zq Kq]. destruct (lv_i32 _ _ _ T6 Tkd) as [zd Kd].
        destruct (lv_i32 _ _ _ T6 Tkf) as [zf' Kf'].
        exists zp, ze, zs, zl, zq, zd, zf'. auto 10. }
      split; [lia |].
      split.
      { intros k tk Ek. destruct (TabG k tk Ek) as (v & _ & Lo & Hi & Le & _).
        split; [exact (row_size_nth _ _ _ Rsz Ek) |]. split; [right; lia |].
        intros x Lx Hx. right. lia. }
      split.
      { intros i j ti tj Ei Ej Nij. destruct (TabG i ti Ei) as (v & _ & _ & _ & _ & _ & _ & _ & Oi & _).
        exact (proj2 (Oi j tj (not_eq_sym Nij) Ej)). }
      split.
      { intros k tk rk Ek Er. rewrite nth_error_map in Er.
        destruct (TabG k tk Ek) as (v & Ev & _ & _ & _ & _ & CH & CG & Oi & Pay). rewrite Ev in Er. cbn [option_map] in Er. injection Er as <-.
        split; [| exact Pay].
        split; [exact CH |]. split; [exact CG |].
        split; [eapply ctabF_impl; [| exact CH]; intros q0 k0 _ x _ _; lia |].
        intros k' tk' Ek' Nk. exact (proj1 (Oi k' tk' Nk Ek')). }
      split.
      { intros k tk rk tg Ek Er Eg. rewrite nth_error_map in Er.
        destruct (TabG k tk Ek) as (v & Ev & Lo & Hi & Le & Pos & CH & CG & Oi & Pay). rewrite Ev in Er. cbn [option_map] in Er. injection Er as <-.
        split.
        - destruct (N.lt_ge_cases (si_top q) (N.of_nat (si_base q))) as [Lt | Ge].
          + left. exact (lwf1_of_gap _ _ _ _ _ _ _ Lt CG).
          + destruct (Nat.eq_dec (List.length (rows_of v)) 0) as [E0 | N0].
            * left. intros i o Hi'. exfalso. lia.
            * destruct (str_offs tk) as [|o0 os] eqn:Eos.
              -- left. intros i o _ Ho. try rewrite Eos in Ho. destruct Ho.
              -- right. split; [lia |]. split; [lia |]. apply Pos; [exact N0 | try rewrite Eos; discriminate].
        - intros RefTy. rewrite Tg in Eg. rewrite (Ttc k tg tk Eg Ek) in RefTy. discriminate RefTy. }
      split.
      { destruct Sv6 as (_ & Lsv & Osv). split; [exact Lsv |].
        intros i ts rs Ei Er. destruct (Osv i ts rs Ei Er) as [Ib [l [[F1 F2] Er']]].
        assert (Ii : (i < List.length (si_outs q))%nat) by (apply nth_error_Some; congruence).
        split; [exact Ib |].
        split; [intros x Lx Hx; right; lia |].
        split; [intros x Lx Hx; right; lia |].
        split; [intros k tk Ek x Lx Hx; destruct (TabG k tk Ek) as (v & _ & _ & Hi & _); right; lia |].
        exists l. split; [exact F1 |]. split; [exact F2 |].
        split; [| exact Er'].
        intros k tk Ek. destruct (OutK i ts rs k tk Ei Er Ek) as [l' [F3 Er3]].
        rewrite (unrows_inj _ _ _ Er' Er3). exact F3. }
      { unfold dataF. apply Forall_forall. intros d Hdin.
        pose proof (proj1 (Forall_forall _ _) Dats d Hdin) as [Dl Dr].
        pose proof (proj1 (Forall_forall _ _) Start d Hdin) as Ds.
        split; [| split; [exact Ds |]].
        - split; [exact Dl |].
          transitivity (read_bytes (mem_bytes (s_mem s)) (d_offset d) (List.length (d_bytes d))); [| exact Dr].
          apply read_bytes_ext. intros x Hx.
          assert (AfterHeaders : heap_base (List.length (si_sts q)) <= x).
          { eapply N.le_trans; [exact Ds | exact (proj1 Hx)]. }
          rewrite (AgF x ltac:(lia) (or_intror AfterHeaders)). apply SbM. lia.
        - intros k tk Ek x Lx Hx. destruct (TabG k tk Ek) as (v & _ & Lo & _). left. lia. }
Qed.

Theorem step_suffix_save_tab_b : pinsrows_frame L -> pinsrows_frameF L ->
  forall q p F s st, step_pre_b use_ins L q -> plan_static L q p -> prefix_ready L q p s st ->
  step_reached q p F (cp_ip p ++ cp_prefix p) s st ->
  wp (si_module q) (exec F (si_module q)) (cp_suffix p) s st (fun s' st' =>
    st' = [] /\ exists rd tabs rows h hp, suffix_ready q p rd tabs rows h hp s' /\
      suffix_bound q p rd rows h hp s').
Proof.
  intros _ _ q p F s st Pre Static Prefix Reach.
  eapply wp_mono; [| exact (step_suffix_save_tab_fr_b q p F s st Pre Static Prefix Reach)].
  intros s' st' [H _]. exact H.
Qed.

Timeout 300 Print Assumptions step_suffix_save_tab_fr_b.
Timeout 300 Print Assumptions step_suffix_save_tab_b.

(** [step_gst_sound_b] for [L], every premise of the assembly supplied: the
    insertion contracts hold vacuously ([insertion_none]). *)
Definition step_gst_sound_L_b :=
  step_gst_sound_b L (GirWasmLibCongr.lib_ok_ni_of _ _ library_values) (GirWasmLibCongr.lib_okF_ni_of _ _ library_footprints) (ins_frame_none L insertion_none)
    (ins_frameF_none L insertion_none) use_ins step_suffix_save_tab_b.

Timeout 300 Print Assumptions step_gst_sound_L_b.
End TabSuffixMode.

Definition step_suffix_save_tab_fr := step_suffix_save_tab_fr_b true.
Definition step_suffix_save_tab := step_suffix_save_tab_b true.
Definition step_gst_sound_L := step_gst_sound_L_b true.

End TabSuffix.

Timeout 300 Print Assumptions step_suffix_save_tab.
Timeout 300 Print Assumptions step_gst_sound_L.

(** ** Sanity: at [proved_lib] (whose steps have no table) the named
    hypotheses hold, so the general theorem closes there too. *)
Lemma proved_lib_no_insertion : no_insertion proved_lib.
Proof. intros ts ats. reflexivity. Qed.

Lemma proved_tables_arrays : forall q p, step_pre proved_lib q -> plan_static proved_lib q p ->
  forallb isYA (cp_tgs p) = true.
Proof.
  intros q p Pre Static. pose proof (proved_step_stateless q p Pre Static) as E0.
  pose proof Static as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Code & _).
  destruct Code as (_ & _ & tc & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ &
    _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Tg & _ & Ltc & _).
  rewrite E0 in Ltc. rewrite Tg. destruct tc; [reflexivity | discriminate].
Qed.

Lemma proved_prefix_tables : forall q p F s st hp G vs ws, step_pre proved_lib q -> plan_static proved_lib q p ->
  step_reached q p F (cp_ip p ++ cp_prefix p) s st ->
  run_defs (map raw_rows (si_facts q) ++ tagged (si_rows q)) (gp_defs (gk_step (si_gc q))) = Some G ->
  gevals G [] (cp_es p) = Some vs -> st = rev ws ->
  minv proved_lib (heap_base (List.length (si_sts q))) (si_module q) (cp_cE p) (cp_Gs p) [] G []
    (List.length (c_locals (cp_c1 p))) hp s ->
  prefix_tables q p G vs ws s hp.
Proof.
  intros q p F s st hp G vs ws Pre Static _ _ _ _ _ k tk pt ct v [Ek _].
  rewrite (proved_step_stateless q p Pre Static) in Ek. destruct k; discriminate.
Qed.

Definition step_gst_sound_proved_tab :=
  step_gst_sound_L proved_lib proved_lib_ok proved_lib_okF proved_lib_no_insertion
    proved_tables_arrays proved_prefix_tables.

Timeout 300 Print Assumptions proved_lib_no_insertion.
Timeout 300 Print Assumptions step_gst_sound_proved_tab.
