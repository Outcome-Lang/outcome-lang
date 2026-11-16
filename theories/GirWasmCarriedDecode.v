(** * The generated delta row decoder after its vector has been copied *)
From Stdlib Require Import List Bool Lia NArith ZArith.
From OC Require Import Types Gir GirGen WasmSub GirWasm GirWasmProof GirWasmSim GirWasmCons
  GirWasmFrag GirWasmMem GirWasmSimAll GirWasmFoot GirWasmFootSim GirWasmFootAll GirWasmLibFoot
  GirWasmLoop GirWasmLoopSim GirWasmFootFoldTail GirWasmGlobalFrame
  GirWasmCarried GirWasmCarriedLoadObl GirWasmCarriedLoadClose.
Import ListNotations.
Local Open Scope N_scope.
Set Default Timeout 30.

Definition decode_body tys := XCons (XPrim (PRowDec tys) [XVar 0]) (XVar 1).
Definition decode_cbody (c : cst) :=
  mk_cst (c_locals c ++ [I32; I32; I32; I32; I32]) (c_data c) (c_insts c).
Definition decode_code tys c :=
  let n := List.length (c_locals c) in
  let '(mk, _) := mk_cell (YRaw tys) (decode_cbody c) in
  get_vars (n + 3) 1 ++ get_vars (n + 4) 1 ++ mk.
Definition decode_tail tys c :=
  let n := List.length (c_locals c) in
  [ILocalSet (S n); ILocalSet n] ++ [IConst I32 0] ++ set_vars (n + 4) 1 ++
  [loop ([ILocalGet (S n); IEqz I32; IBrIf 1;
      ILocalGet (S n); IConst I32 1; IBin I32 BSub; ILocalSet (S n);
      ILocalGet n; ILocalGet (S n); IConst I32 (Z.of_N (msize (tab_ty tys)));
      IBin I32 BMul; IBin I32 BAdd; ILocalSet (n + 2)] ++
    load_at (n + 2) 0 (tab_ty tys) ++ set_vars (n + 3) 1 ++
    decode_code tys c ++ set_vars (n + 4) 1 ++ [IBr 0])] ++ get_vars (n + 4) 1.

Lemma decode_type_eq : forall tys, eqb_list gty_eqb (map ty_gty tys) (map ty_gty tys) = true.
Proof. intros. change (gty_eqb (tab_ty tys) (tab_ty tys) = true). apply gty_eqb_refl. Qed.

Lemma decode_body_compile : forall L db Gs Rs tys c,
  cexp L db Gs ((tab_ty tys, (List.length (c_locals c) + 3)%nat) ::
    (YL (YRaw tys), (List.length (c_locals c) + 4)%nat) :: Rs)
    (decode_body tys) (decode_cbody c) =
  Some (YL (YRaw tys), decode_code tys c, snd (mk_cell (YRaw tys) (decode_cbody c))).
Proof.
  intros L db Gs Rs tys c. unfold decode_body.
  cbn [cexp nth_error]. unfold cprim, cprim0.
  cbn [reads_tables existsb gty_eqb andb tab_ty].
  rewrite decode_type_eq. cbn [orb].
  cbn [elem]. rewrite load_join_self.
  unfold decode_code. destruct (mk_cell (YRaw tys) (decode_cbody c)) as [mk cc].
  cbn [fst snd nflat flat]. rewrite !app_nil_r. reflexivity.
Qed.

Lemma decode_compile : forall L db Gs Rs tys e c cl c1,
  cexp L db Gs Rs e c = Some (YV (tab_ty tys), cl, c1) ->
  cexp L db Gs Rs (dec_rows e tys) c =
    Some (YL (YRaw tys), cl ++ decode_tail tys c1, snd (mk_cell (YRaw tys) (decode_cbody c1))).
Proof.
  intros L db Gs Rs tys e c cl c1 El.
  assert (J0 : join (YRaw tys) YBot = Some (YRaw tys)) by reflexivity.
  assert (J1 : join (YL YBot) (YL (YRaw tys)) = Some (YL (YRaw tys))) by reflexivity.
  assert (Sub0 : sub (YL (YRaw tys)) (YL YBot) = false) by reflexivity.
  assert (Sub1 : sub (YL YBot) (YL (YRaw tys)) = true).
  { unfold sub. rewrite J1, gty_eqb_refl. reflexivity. }
  assert (Sub2 : sub (YL (YRaw tys)) (YL (YRaw tys)) = true).
  { unfold sub. rewrite load_join_self, gty_eqb_refl. reflexivity. }
  cbn [dec_rows cexp]. unfold memo_body. rewrite El.
  cbv beta iota zeta delta [GirWasm.uses Nat.eqb orb nth_error
    GirWasm.fresh_vt GirWasm.fresh GirWasm.flat c_locals c_data c_insts fst snd].
  unfold cprim, cprim0. cbn [reads_tables existsb gty_eqb andb tab_ty].
  rewrite decode_type_eq.
  cbv beta iota zeta delta [orb andb option_map fst4 GirWasm.is_scalar negb
    GirWasm.fresh_vt GirWasm.fresh GirWasm.flat c_locals c_data c_insts fst snd
    nth_error existsb].
  cbn [max_iter acc_fix elem option_map fst4].
  repeat first [rewrite J0 | rewrite J1 | rewrite Sub0 | rewrite Sub1 | rewrite Sub2
    | rewrite load_join_self | rewrite gty_eqb_refl | rewrite decode_type_eq
    | progress cbv beta iota zeta delta [mk_cell GirWasm.fresh_vt GirWasm.fresh
        GirWasm.flat c_locals c_data c_insts fst snd option_map fst4 elem] ].
  unfold decode_tail, decode_code, decode_cbody.
  cbn [mk_cell fresh fresh_vt c_locals c_data c_insts flat nflat tab_ty fst snd loop].
  rewrite !app_nil_r, <- !app_assoc.
  rewrite !length_app. cbn [List.length app].
  destruct c1 as [ls ds insts].
  cbv beta iota zeta delta [nflat flat tab_ty get_vars set_vars c_locals c_data c_insts loop].
  cbn [List.map List.seq List.app Nat.add].
  rewrite ?Nat.add_1_r. reflexivity.
Qed.

Timeout 300 Print Assumptions decode_compile.

Theorem decode_tail_footprint : forall L db tys c M F cE s st hp a b rows ws,
  lib_ok alloc L -> lib_okF alloc L ->
  ext (snd (mk_cell (YRaw tys) (decode_cbody c))) cE ->
  minv L db M cE [] [] [] [] (List.length (c_locals c)) hp s ->
  b <= hp -> outs a b db (N.of_nat (List.length (c_data cE))) ->
  fsY a b (mem_bytes (s_mem s)) hp (YV (tab_ty tys)) ws (GL rows) ->
  wp M (exec F M) (decode_tail tys c) s (rev ws ++ st)
    (fun sf stf => map typeof (s_locals sf) = c_locals cE /\
      exists hpf, grown (List.length (c_locals c)) hp s hpf sf /\
      exists v words, foldr_go [] [] (decode_body tys) (GL []) rows = Some v /\
        stf = rev words ++ st /\ fsY a b (mem_bytes (s_mem sf)) hpf (YL (YRaw tys)) words v).
Proof.
  intros L db tys c M F cE s st hp a b rows ws Lib LibF Ext Inv Bound Data Input.
  assert (Nil : sime_f L db XNil) by (apply sime_f_all; assumption || reflexivity).
  assert (Body : sime_f L db (decode_body tys)).
  { apply sime_f_all; [exact Lib | exact LibF | reflexivity]. }
  assert (CN : cexp L db [] [] XNil c = Some (YL YBot, [IConst I32 0], c)) by reflexivity.
  pose proof (decode_body_compile L db [] [] tys c) as CB.
  assert (XC : ext c (decode_cbody c)).
  { split; [exists [I32; I32; I32; I32; I32]; reflexivity |].
    split; exists []; cbn [decode_cbody c_data c_insts]; rewrite app_nil_r; reflexivity. }
  assert (LC : c_locals (decode_cbody c) = c_locals c ++ [I32; I32; I32] ++ flat (tab_ty tys) ++ flat (YL (YRaw tys))).
  { cbn [decode_cbody c_locals flat tab_ty]. reflexivity. }
  assert (S0 : sub (YL YBot) (YL (YRaw tys)) = true).
  { change (gty_eqb (YL (YRaw tys)) (YL (YRaw tys)) = true). apply gty_eqb_refl. }
  assert (S1 : sub (YL (YRaw tys)) (YL (YRaw tys)) = true).
  { unfold sub. rewrite load_join_self, gty_eqb_refl. reflexivity. }
  pose proof (foldv_tail_simF L db [] [] XNil (decode_body tys) c c (decode_cbody c)
    (snd (mk_cell (YRaw tys) (decode_cbody c))) (tab_ty tys) (YL YBot) (YL (YRaw tys)) (YL (YRaw tys))
    [IConst I32 0] (decode_code tys c) (List.length (c_locals c)) (S (List.length (c_locals c)))
    (List.length (c_locals c) + 2)%nat (List.length (c_locals c) + 3)%nat (List.length (c_locals c) + 4)%nat
    eq_refl eq_refl ltac:(lia) ltac:(lia) ltac:(change (List.length (c_locals c) + 4 = List.length (c_locals c) + 3 + 1)%nat; lia)
    (proj1 Nil _ _ _ _ _ _ CN) (sime_f_full _ _ _ _ _ _ _ _ _ Nil CN)
    eq_refl XC LC (proj1 Body _ _ _ _ _ _ CB) (sime_f_full _ _ _ _ _ _ _ _ _ Body CB) S0 S1
    M F [] [] s st hp cE a b (GL rows) ws Ext ltac:(split; [exact Inv |]; repeat split; assumption || constructor)
    Input) as W.
  match type of W with wp _ _ _ _ _ ?Q =>
    change (wp M (exec F M) (decode_tail tys c) s (rev ws ++ st) Q) in W end.
  eapply wp_mono; [| exact W].
  intros sf stf (Ty & hpf & Gr & v & words & (vi & Evi & Ev) & Stack & Foot).
  cbn [geval] in Evi. injection Evi as <-.
  split; [exact Ty |]. exists hpf. split; [exact Gr |]. exists v, words. auto.
Qed.

Timeout 300 Print Assumptions decode_tail_footprint.

Lemma decode_fold_globals : forall tys rows G rho acc,
  foldr_go G rho (decode_body tys) acc rows = foldr_go [] [] (decode_body tys) acc rows.
Proof.
  intros tys rows. induction rows as [|x rows IH]; intros G rho acc; [reflexivity |].
  cbn [foldr_go]. rewrite IH.
  destruct (foldr_go [] [] (decode_body tys) acc rows); [| reflexivity].
  reflexivity.
Qed.

Lemma minv_without_globals : forall L db M cE Gs G n hp s,
  minv L db M cE Gs [] G [] n hp s -> minv L db M cE [] [] [] [] n hp s.
Proof.
  intros L db M cE Gs G n hp s Inv.
  exact (minv_global_prefix L db M cE [] Gs [] [] G [] n hp s eq_refl Inv).
Qed.

Theorem decode_normal_footprint : forall L db tys c M F cE Gs G e s st hp a b rows ws sf stf,
  lib_ok alloc L -> lib_okF alloc L ->
  ext (snd (mk_cell (YRaw tys) (decode_cbody c))) cE ->
  minv L db M cE Gs [] G [] (List.length (c_locals c)) hp s ->
  b <= hp -> outs a b db (N.of_nat (List.length (c_data cE))) ->
  geval G [] e = Some (GL rows) ->
  fsY a b (mem_bytes (s_mem s)) hp (YV (tab_ty tys)) ws (GL rows) ->
  seq (step M (exec F M)) (decode_tail tys c) s (rev ws ++ st) = ONormal sf stf ->
  map typeof (s_locals sf) = c_locals cE /\
  exists hpf, grown (List.length (c_locals c)) hp s hpf sf /\
    exists v words, geval G [] (dec_rows e tys) = Some v /\
      stf = rev words ++ st /\ fsY a b (mem_bytes (s_mem sf)) hpf (YL (YRaw tys)) words v.
Proof.
  intros L db tys c M F cE Gs G e s st hp a b rows ws sf stf Lib LibF Ext Inv Bound Data Eval Input Run.
  destruct (cl_wp_run _ _ _ _ _ _ _ _ (decode_tail_footprint L db tys c M F cE s st hp a b rows ws
    Lib LibF Ext (minv_without_globals _ _ _ _ _ _ _ _ _ Inv) Bound Data Input) Run)
    as (Ty & hpf & Gr & v & words & Ev & Stack & Foot).
  split; [exact Ty |]. exists hpf. split; [exact Gr |]. exists v, words.
  split; [| auto]. unfold dec_rows. rewrite geval_foldr, Eval. cbn [geval].
  change (foldr_go G [] (decode_body tys) (GL []) rows = Some v).
  rewrite decode_fold_globals. exact Ev.
Qed.

Timeout 300 Print Assumptions decode_normal_footprint.

Lemma decode_input_type : forall L db Gs Rs tys ts e c cl c1 t code c',
  cexp L db Gs Rs e c = Some (YV (YT ts), cl, c1) ->
  cexp L db Gs Rs (dec_rows e tys) c = Some (t, code, c') ->
  ts = map ty_gty tys.
Proof.
  intros L db Gs Rs tys ts e c cl c1 t code c' El Comp.
  cbn [dec_rows cexp] in Comp. unfold memo_body in Comp. rewrite El in Comp.
  cbv beta iota zeta delta [GirWasm.uses Nat.eqb orb nth_error
    GirWasm.fresh_vt GirWasm.fresh GirWasm.flat c_locals c_data c_insts fst snd] in Comp.
  unfold cprim, cprim0 in Comp. cbn [reads_tables existsb gty_eqb andb] in Comp.
  destruct (eqb_list gty_eqb ts (map ty_gty tys)) eqn:Eq; [| discriminate].
  change (gty_eqb (YT ts) (YT (map ty_gty tys)) = true) in Eq.
  apply gty_eqb_eq in Eq. congruence.
Qed.

Timeout 300 Print Assumptions decode_input_type.

Lemma decode_bot : forall L db Gs Rs tys e c cl c1,
  cexp L db Gs Rs e c = Some (YBot, cl, c1) ->
  cexp L db Gs Rs (dec_rows e tys) c = Some (YBot, cl ++ [IUnreachable], c1).
Proof. intros. cbn [dec_rows cexp]. rewrite H. reflexivity. Qed.

Lemma decode_has_input : forall L db Gs Rs tys e c t code c',
  cexp L db Gs Rs (dec_rows e tys) c = Some (t, code, c') ->
  exists te cl c1, cexp L db Gs Rs e c = Some (te, cl, c1).
Proof.
  intros L db Gs Rs tys e c t code c' H. cbn [dec_rows cexp] in H.
  destruct (cexp L db Gs Rs e c) as [[[te cl] c1]|] eqn:E; [eauto | discriminate].
Qed.

Lemma decode_tail_ext : forall tys c, ext c (snd (mk_cell (YRaw tys) (decode_cbody c))).
Proof.
  intros tys c. unfold mk_cell. cbn [fresh_vt fresh fst snd].
  eapply ext_trans; [| apply ext_fresh].
  eapply ext_trans; [| apply ext_fresh].
  eapply ext_trans; [| apply ext_fresh].
  split; [exists [I32; I32; I32; I32; I32]; reflexivity |].
  split; exists []; cbn [decode_cbody c_data c_insts]; rewrite app_nil_r; reflexivity.
Qed.
