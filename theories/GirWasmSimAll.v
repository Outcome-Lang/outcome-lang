(** * The simulation for every construct proved so far

    One induction over GIR expressions combining the cases:
    - [GirWasmSim]: variables, globals, [XLet], [XIf], [XBail], [not] and
      the comparison/boolean operators ([prim_simx]);
    - [GirWasmCons]: constants ([cconst_sim]), sums ([XInl], [XInr],
      [XCase]), lists ([XNil], [XCons], [XMatchL]), records ([XTup],
      [XProj]), [XWith], [XGLet];
    - [GirWasmLoopCases], [GirWasmFoldL] (agent B): [XWhile], [XRange] and
      [XFoldR] (over cells, arrays, and [YBot]);
    - [GirWasmMap]: the map shapes of [XRange] and [XFoldR] over an array
      ([map_code] for scalar elements, the general fold otherwise).

    [okA] is the fragment: every construct and every primitive ([prim_okA]; concatenation as a binary
    [XPrim (PBin OConcat) [a; b]], the only shape [cexp] compiles inline, [GirWasmConcat]). [compile_value_sound_all] is the program-level
    statement for it. *)

From Stdlib Require Import ZArith NArith List Bool Lia.
From OC Require Import Types Order Expr Plan Gir WasmSub GirWasm GirWasmAlloc GirWasmProof GirWasmFrag GirWasmMem
  GirWasmSim GirWasmCons GirWasmPrim GirWasmLoop GirWasmLoopSim GirWasmWrites GirWasmLoopCases GirWasmFoldL GirWasmMap GirWasmTab GirWasmPrimAll GirWasmConcat.
Import ListNotations.

Local Open Scope Z_scope.

(** The primitives admitted: [prim_okA], and concatenation as a binary
    [XPrim (PBin OConcat) [a; b]] (the only shape [cexp] compiles inline). *)
Definition prim_okA2 (p : prim) (es : list ge) : bool :=
  match p, es with
  | PBin OConcat, [_; _] => true
  | _, _ => prim_okA p
  end.

Fixpoint okA (e : ge) : bool :=
  match e with
  | XVar _ | XGlob _ | XConst _ | XNil | XBail => true
  | XLet a b | XGLet a b | XCons a b => okA a && okA b
  | XWith es b => forallb okA es && okA b
  | XIf a b c | XCase a b c | XMatchL a b c => okA a && okA b && okA c
  | XTup es => forallb okA es
  | XProj _ _ a | XInl a | XInr a => okA a
  | XFoldR l i b => okA l && okA i && okA b
  | XRange lo hi i b => okA lo && okA hi && okA i && okA b
  | XWhile n s c b => okA n && okA s && okA c && okA b
  | XPrim p es => prim_okA2 p es && forallb okA es
  end.

Lemma sime_all : forall L db e, sime L db e -> sim_all L db e.
Proof. intros L db e H. exact H. Qed.

Lemma inl_sim : forall L db a, sime L db a -> sime L db (XInl a).
Proof.
  intros L db a IHa Gs Rs c t code c' Hc. cbn [cexp] in Hc.
  destruct (cexp L db Gs Rs a c) as [[[ta ca] c1]|] eqn:E1; [| discriminate].
  destruct (mk_sum 0 ta c1) as [mk c2] eqn:Em. injection Hc as <- <- <-.
  eapply inl_gen; [exact (IHa _ _ _ _ _ _ E1) | exact Em |]. intros G rho x Ex. cbn [geval]. rewrite Ex. reflexivity.
Qed.

Lemma inr_sim : forall L db a, sime L db a -> sime L db (XInr a).
Proof.
  intros L db a IHa Gs Rs c t code c' Hc. cbn [cexp] in Hc.
  destruct (cexp L db Gs Rs a c) as [[[ta ca] c1]|] eqn:E1; [| discriminate].
  destruct (mk_sum 1 ta c1) as [mk c2] eqn:Em. injection Hc as <- <- <-.
  eapply inr_gen; [exact (IHa _ _ _ _ _ _ E1) | exact Em |]. intros G rho x Ex. cbn [geval]. rewrite Ex. reflexivity.
Qed.

(** [XFoldR] by the type of the list: cells, an array, or [YBot]. *)
Lemma fold_sim : forall L db el ei eb, sime L db el -> sime L db ei -> sime L db eb -> hd_sim L db eb ->
  sime L db (XFoldR el ei eb).
Proof.
  intros L db el ei eb IHl IHi IHb Hd Gs Rs c t code c' Hc.
  destruct (cexp L db Gs Rs el c) as [[[tl cl] c1]|] eqn:El;
    [| cbn [cexp] in Hc; rewrite El in Hc; discriminate].
  destruct tl as [| | | | |xs|a1 a2|te|x|te|x|xs];
    try (cbn [cexp] in Hc; rewrite El in Hc; discriminate).
  - eapply foldr_bot_sim; [apply sime_all, IHl | exact El | exact Hc].
  - eapply foldl_sim; [apply sime_all, IHl | apply sime_all, IHi | apply sime_all, IHb | exact El | exact Hc].
  - eapply foldv_sim; [apply sime_all, IHl | apply sime_all, IHi | apply sime_all, IHb | exact Hd | exact El | exact Hc].
Qed.

Lemma all_sime : forall L db es, Forall (fun e => okA e = true -> sime L db e) es -> forallb okA es = true ->
  Forall (sime L db) es.
Proof.
  intros L db es H. induction H as [|x l Hx Hl IH]; intros Ha; constructor; cbn [forallb] in Ha;
    apply andb_true_iff in Ha as [H1 H2]; auto.
Qed.

Ltac andb_split :=
  repeat match goal with H : _ && _ = true |- _ => apply andb_true_iff in H as [? ?] end;
  repeat match goal with H : negb _ = true |- _ => apply negb_true_iff in H end.

(** The induction carries, for [XCons h _], the simulation of [h]: the
    map shapes ([XRange]/[XFoldR] with body [XCons h (XVar 1)]) compile
    [h] on its own. *)
Definition hd_ok (L : prim_lib) (db : N) (e : ge) : Prop :=
  match e with XCons h _ => sime L db h | _ => True end.

Lemma hd_ok_sim : forall L db b, hd_ok L db b -> hd_sim L db b.
Proof. intros L db b H h tl ->. exact H. Qed.

(** The induction carries, besides [sime] and [hd_ok], the chain of a
    concatenation's operands ([chain_ok]): every expression but a binary
    concatenation is a leaf of a chain ([chain_leaf]). *)
Lemma mk3 : forall L db e, is_cat e = false -> sime L db e /\ hd_ok L db e ->
  (sime L db e /\ hd_ok L db e) /\ chain_ok L db e.
Proof. intros L db e Hc [Hs Hh]. split; [split; assumption | apply chain_leaf; assumption]. Qed.

Lemma weak1 : forall L db x, (okA x = true -> (sime L db x /\ hd_ok L db x) /\ chain_ok L db x) ->
  okA x = true -> sime L db x /\ hd_ok L db x.
Proof. intros L db x H Hx. exact (proj1 (H Hx)). Qed.

Lemma weak_forall : forall L db es,
  Forall (fun e => okA e = true -> (sime L db e /\ hd_ok L db e) /\ chain_ok L db e) es ->
  Forall (fun e => okA e = true -> sime L db e /\ hd_ok L db e) es.
Proof. intros L db es H. eapply Forall_impl; [| exact H]. intros e He Ho. exact (proj1 (He Ho)). Qed.

Ltac weak_ih := repeat match goal with
  | IH : context [chain_ok] |- _ =>
      first [ let T := fresh in pose proof (fun Hq => proj1 (IH Hq)) as T; clear IH; rename T into IH
            | let T := fresh in pose proof (weak_forall _ _ _ IH) as T; clear IH; rename T into IH ]
  end.

Lemma okA_prim : forall p es, is_cat (XPrim p es) = false -> prim_okA2 p es = prim_okA p.
Proof.
  intros p es H. destruct p; try reflexivity. destruct o; try reflexivity.
  destruct es as [|a [|b [|z r]]]; try reflexivity. discriminate H.
Qed.

Theorem sim_all_ok3 : forall L, lib_ok alloc L -> forall db e, okA e = true ->
  (sime L db e /\ hd_ok L db e) /\ chain_ok L db e.
Proof.
  intros L Hlib db. apply (ge_ind' (fun e => okA e = true -> (sime L db e /\ hd_ok L db e) /\ chain_ok L db e)).
  - intros i _. weak_ih. apply mk3; [reflexivity |]. split; [apply var_simx | exact I].
  - intros i _. weak_ih. apply mk3; [reflexivity |]. split; [apply glob_simx | exact I].
  - intros g _. weak_ih. apply mk3; [reflexivity |]. split; [intros Gs Rs c t code c' Hc; exact (cconst_sim L db Gs Rs g c t code c' Hc) | exact I].
  - intros a b IHa IHb H. weak_ih. apply mk3; [reflexivity |]. cbn [okA] in H. andb_split. split; [apply let_sim; [apply IHa | apply IHb]; auto | exact I].
  - intros es b IHes IHb H. weak_ih. apply mk3; [reflexivity |]. cbn [okA] in H. andb_split. split; [| exact I]. apply with_sim; [| apply IHb; auto].
    apply all_sime; [| assumption]. eapply Forall_impl; [| exact IHes]. intros x Hx Ho. apply Hx, Ho.
  - intros a b c IHa IHb IHc H. weak_ih. apply mk3; [reflexivity |]. cbn [okA] in H. andb_split. split; [apply if_sim; [apply IHa | apply IHb | apply IHc]; auto | exact I].
  - intros es IHes H. weak_ih. apply mk3; [reflexivity |]. cbn [okA] in H. split; [| exact I]. apply tup_sim, all_sime; [| assumption].
    eapply Forall_impl; [| exact IHes]. intros x Hx Ho. apply Hx, Ho.
  - intros n i a IHa H. weak_ih. apply mk3; [reflexivity |]. cbn [okA] in H. split; [apply proj_sim, IHa; auto | exact I].
  - intros a IHa H. weak_ih. apply mk3; [reflexivity |]. cbn [okA] in H. split; [apply inl_sim, IHa; auto | exact I].
  - intros a IHa H. weak_ih. apply mk3; [reflexivity |]. cbn [okA] in H. split; [apply inr_sim, IHa; auto | exact I].
  - intros a l r IHa IHl IHr H. weak_ih. apply mk3; [reflexivity |]. cbn [okA] in H. andb_split. split; [apply case_sim; [apply IHa | apply IHl | apply IHr]; auto | exact I].
  - intros _. weak_ih. apply mk3; [reflexivity |]. split; [apply nil_sim | exact I].
  - intros h t IHh IHt H. weak_ih. apply mk3; [reflexivity |]. cbn [okA] in H. andb_split. split; [apply cons_sim; [apply IHh | apply IHt]; auto |].
    cbn [hd_ok]. apply IHh; auto.
  - intros l i b IHl IHi IHb H. weak_ih. apply mk3; [reflexivity |]. cbn [okA] in H. andb_split. split; [| exact I].
    apply fold_sim; [apply IHl | apply IHi | apply IHb | apply hd_ok_sim, IHb]; auto.
  - intros lo hi i b IHlo IHhi IHi IHb H. weak_ih. apply mk3; [reflexivity |]. cbn [okA] in H. andb_split. split; [| exact I].
    apply range_sim; try (apply sime_all; first [apply IHlo | apply IHhi | apply IHi | apply IHb]; auto).
    apply hd_ok_sim, IHb; auto.
  - intros n s c b IHn IHs IHc IHb H. weak_ih. apply mk3; [reflexivity |]. cbn [okA] in H. andb_split. split; [| exact I].
    apply while_sim; apply sime_all; first [apply IHn | apply IHs | apply IHc | apply IHb]; auto.
  - intros a b IHa IHb H. weak_ih. apply mk3; [reflexivity |]. cbn [okA] in H. andb_split. split; [apply glet_sim; [apply IHa | apply IHb]; auto | exact I].
  - intros l n c IHl IHn IHc H. weak_ih. apply mk3; [reflexivity |]. cbn [okA] in H. andb_split. split; [apply matchl_sim; [apply IHl | apply IHn | apply IHc]; auto | exact I].
  - intros p es IHes H. destruct (is_cat (XPrim p es)) eqn:Ec.
    { (* a concatenation: the chain of its operands *)
      destruct p; try discriminate Ec. destruct o; try discriminate Ec.
      destruct es as [|a [|b [|z r]]]; try discriminate Ec.
      inversion IHes as [|? ? IHa IHb']; subst. inversion IHb' as [|? ? IHb _]; subst.
      cbn [okA forallb prim_okA2 andb] in H. rewrite andb_true_r in H. apply andb_true_iff in H as [Ha Hb].
      pose proof (proj2 (IHa Ha)) as Ca. pose proof (proj2 (IHb Hb)) as Cb.
      split; [split; [exact (concat_sim L db a b Ca Cb) | exact I] | exact (chain_node L db a b Ca Cb)]. }
    weak_ih. apply mk3; [exact Ec |].
    cbn [okA] in H. apply andb_true_iff in H as [Hp Hes]. rewrite okA_prim in Hp by exact Ec. split; [| exact I].
    apply prim_simA; [exact Hlib | exact Hp | apply all_sime; [| exact Hes]].
    eapply Forall_impl; [| exact IHes]. intros x Hx Ho. apply Hx, Ho.
  - intros _. weak_ih. apply mk3; [reflexivity |]. split; [apply bail_simx | exact I].
Qed.

Theorem sim_all_ok' : forall L, lib_ok alloc L -> forall db e, okA e = true -> sime L db e /\ hd_ok L db e.
Proof. intros L Hlib db e H. exact (proj1 (sim_all_ok3 L Hlib db e H)). Qed.

Theorem sim_all_ok : forall L, lib_ok alloc L -> forall db e, okA e = true -> sime L db e.
Proof. intros L Hlib db e H. exact (proj1 (sim_all_ok' L Hlib db e H)). Qed.

(** A compiled program of the constructs of [okA], called with a memory
    holding the static data below the arena's top, returns normally only
    with [run_prog]'s value, laid out at its type below the new top. *)
Theorem compile_value_sound_all : forall L p M rt F g m hp s st,
  lib_ok alloc L -> forallb okA (gp_defs p) = true -> okA (gp_main p) = true ->
  compile_value L p = Some (M, rt) ->
  arena g m hp -> Forall (fun d => data_ok (d_offset d) (d_bytes d) (mem_bytes m) hp) (wm_data M) ->
  invoke F M (entry_index M) [] g m = ONormal s st ->
  exists v hp', run_prog p [] = Some v /\ arena (s_globals s) (s_mem s) hp' /\ (hp <= hp')%N /\
    rflat (mem_bytes (s_mem s)) hp' rt (rev st) v.
Proof.
  intros L p M rt F g m hp s st Hlib. apply (compile_value_sound L okA).
  intros e db H. exact (sim_all_ok L Hlib db e H).
Qed.

Print Assumptions sim_all_ok.
Print Assumptions compile_value_sound_all.
