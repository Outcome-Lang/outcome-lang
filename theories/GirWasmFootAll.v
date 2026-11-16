(** * Footprint preservation for every accepted GIR expression.
    The induction retains the head of a cons for scalar-map compilation
    and [chain_okF] for the concat compiler, including the footprint
    of each operand string stored in the chain's locals. *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From OC Require Import Types Order Expr Plan Gir WasmSub GirWasm GirWasmAlloc GirWasmProof GirWasmFrag GirWasmMem
  GirWasmSim GirWasmLoopCases GirWasmFoldL GirWasmMap GirWasmConcat GirWasmSimAll
  GirWasmFoot GirWasmFootSim GirWasmFootCons GirWasmFootMatch GirWasmFootCases GirWasmFootChain
  GirWasmLibFoot GirWasmTabFoot GirWasmConcatFoot.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 60.

Definition hd_okF (L : prim_lib) (db : N) (e : ge) : Prop :=
  match e with XCons h _ => sime_f L db h | _ => True end.

Lemma hd_okF_sim : forall L db b, hd_okF L db b -> hd_simF L db b.
Proof. intros L db b H h tl ->. exact H. Qed.

(** The fold's list operand compiles to [YBot], a list or a vector; the
    other cases are refused. A lemma of its own: discharging the refused
    cases inside [fold_simF] made that Qed take 31 s (3.8 s here). *)
Lemma cexp_foldr_tl : forall L db Gs Rs el ei eb c t code c' tl cl c1,
  cexp L db Gs Rs (XFoldR el ei eb) c = Some (t, code, c') ->
  cexp L db Gs Rs el c = Some (tl, cl, c1) ->
  tl = YBot \/ (exists te, tl = YL te) \/ (exists te, tl = YV te).
Proof.
  intros L db Gs Rs el ei eb c t code c' tl cl c1 Hc El.
  cbn [cexp] in Hc. rewrite El in Hc.
  destruct tl; eauto; discriminate.
Qed.

Lemma fold_simF : forall L db el ei eb,
  sime_f L db el -> sime_f L db ei -> sime_f L db eb -> hd_simF L db eb ->
  sime_f L db (XFoldR el ei eb).
Proof.
  intros L db el ei eb IHl IHi IHb Hd.
  split; [apply fold_sim; [exact (proj1 IHl) | exact (proj1 IHi) | exact (proj1 IHb) | exact (hd_simF_sim _ _ _ Hd)] |].
  intros Gs Rs c t code c' Hc. apply full_simF.
  destruct (cexp L db Gs Rs el c) as [[[tl cl] c1]|] eqn:El;
    [| cbn [cexp] in Hc; rewrite El in Hc; discriminate].
  destruct (cexp_foldr_tl _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hc El) as [-> | [[te ->] | [te ->]]].
  - eapply foldr_bot_simF; [exact IHl | exact El | exact Hc].
  - eapply foldl_simF; [exact IHl | exact IHi | exact IHb | exact El | exact Hc].
  - eapply foldv_simF; [exact IHl | exact IHi | exact IHb | exact Hd | exact El | exact Hc].
Qed.

Lemma mk3F : forall L db e, is_cat e = false -> sime_f L db e /\ hd_okF L db e ->
  (sime_f L db e /\ hd_okF L db e) /\ chain_okF L db e.
Proof.
  intros L db e Hc [Hs Hh]. split; [exact (conj Hs Hh) |].
  exact (chain_leafF L db e Hc Hs).
Qed.

Lemma all_sime_f : forall L db es,
  Forall (fun e => okA e = true -> (sime_f L db e /\ hd_okF L db e) /\ chain_okF L db e) es ->
  forallb okA es = true -> Forall (sime_f L db) es.
Proof.
  intros L db es H. induction H as [|x xs Hx Hxs IH]; intros Ha; [constructor |].
  cbn [forallb] in Ha. apply andb_true_iff in Ha as [H1 H2].
  constructor; [exact (proj1 (proj1 (Hx H1))) | exact (IH H2)].
Qed.

Theorem sime_f_all3 : forall L, lib_ok alloc L -> lib_okF alloc L -> forall db e, okA e = true ->
  (sime_f L db e /\ hd_okF L db e) /\ chain_okF L db e.
Proof.
  intros L Hlib HlibF db.
  apply (ge_ind' (fun e => okA e = true -> (sime_f L db e /\ hd_okF L db e) /\ chain_okF L db e)).
  - intros i _. apply mk3F; [reflexivity |]. split; [apply var_simF | exact I].
  - intros i _. apply mk3F; [reflexivity |]. split; [apply glob_simF | exact I].
  - intros g _. apply mk3F; [reflexivity |]. split; [apply const_simF | exact I].
  - intros a b IHa IHb H. apply mk3F; [reflexivity |].
    cbn [okA] in H. apply andb_true_iff in H as [Ha Hb].
    split; [exact (let_simF _ _ _ _ (proj1 (proj1 (IHa Ha))) (proj1 (proj1 (IHb Hb)))) | exact I].
  - intros es b IHes IHb H. apply mk3F; [reflexivity |].
    cbn [okA] in H. apply andb_true_iff in H as [Hes Hb].
    split; [exact (with_simF _ _ _ _ (all_sime_f _ _ _ IHes Hes) (proj1 (proj1 (IHb Hb)))) | exact I].
  - intros a b c IHa IHb IHc H. apply mk3F; [reflexivity |].
    cbn [okA] in H. apply andb_true_iff in H as [Hab Hc]. apply andb_true_iff in Hab as [Ha Hb].
    split; [exact (if_simF _ _ _ _ _ (proj1 (proj1 (IHa Ha))) (proj1 (proj1 (IHb Hb))) (proj1 (proj1 (IHc Hc)))) | exact I].
  - intros es IHes H. apply mk3F; [reflexivity |].
    split; [exact (tup_simF _ _ _ (all_sime_f _ _ _ IHes H)) | exact I].
  - intros n i a IHa H. apply mk3F; [reflexivity |].
    split; [exact (proj_simF _ _ _ _ _ (proj1 (proj1 (IHa H)))) | exact I].
  - intros a IHa H. apply mk3F; [reflexivity |].
    split; [exact (inl_simF _ _ _ (proj1 (proj1 (IHa H)))) | exact I].
  - intros a IHa H. apply mk3F; [reflexivity |].
    split; [exact (inr_simF _ _ _ (proj1 (proj1 (IHa H)))) | exact I].
  - intros a l r IHa IHl IHr H. apply mk3F; [reflexivity |].
    cbn [okA] in H. apply andb_true_iff in H as [Hal Hr]. apply andb_true_iff in Hal as [Ha Hl].
    split; [exact (case_simF _ _ _ _ _ (proj1 (proj1 (IHa Ha))) (proj1 (proj1 (IHl Hl))) (proj1 (proj1 (IHr Hr)))) | exact I].
  - intros _. apply mk3F; [reflexivity |]. split; [apply nil_simF | exact I].
  - intros h t IHh IHt H. apply mk3F; [reflexivity |].
    cbn [okA] in H. apply andb_true_iff in H as [Hh Ht].
    split; [exact (cons_simF _ _ _ _ (proj1 (proj1 (IHh Hh))) (proj1 (proj1 (IHt Ht)))) | exact (proj1 (proj1 (IHh Hh)))].
  - intros l i b IHl IHi IHb H. apply mk3F; [reflexivity |].
    cbn [okA] in H. apply andb_true_iff in H as [Hli Hb]. apply andb_true_iff in Hli as [Hl Hi].
    split; [| exact I]. apply fold_simF.
    + exact (proj1 (proj1 (IHl Hl))).
    + exact (proj1 (proj1 (IHi Hi))).
    + exact (proj1 (proj1 (IHb Hb))).
    + exact (hd_okF_sim _ _ _ (proj2 (proj1 (IHb Hb)))).
  - intros lo hi i b IHlo IHhi IHi IHb H. apply mk3F; [reflexivity |].
    cbn [okA] in H. apply andb_true_iff in H as [Hli Hb]. apply andb_true_iff in Hli as [Hlh Hi].
    apply andb_true_iff in Hlh as [Hlo Hhi]. split; [| exact I]. apply range_simF.
    + exact (proj1 (proj1 (IHlo Hlo))).
    + exact (proj1 (proj1 (IHhi Hhi))).
    + exact (proj1 (proj1 (IHi Hi))).
    + exact (proj1 (proj1 (IHb Hb))).
    + exact (hd_okF_sim _ _ _ (proj2 (proj1 (IHb Hb)))).
  - intros n s c b IHn IHs IHc IHb H. apply mk3F; [reflexivity |].
    cbn [okA] in H. apply andb_true_iff in H as [Hnc Hb]. apply andb_true_iff in Hnc as [Hns Hc].
    apply andb_true_iff in Hns as [Hn Hs]. split; [| exact I]. apply while_simF.
    + exact (proj1 (proj1 (IHn Hn))).
    + exact (proj1 (proj1 (IHs Hs))).
    + exact (proj1 (proj1 (IHc Hc))).
    + exact (proj1 (proj1 (IHb Hb))).
  - intros a b IHa IHb H. apply mk3F; [reflexivity |].
    cbn [okA] in H. apply andb_true_iff in H as [Ha Hb].
    split; [exact (glet_simF _ _ _ _ (proj1 (proj1 (IHa Ha))) (proj1 (proj1 (IHb Hb)))) | exact I].
  - intros l n c IHl IHn IHc H. apply mk3F; [reflexivity |].
    cbn [okA] in H. apply andb_true_iff in H as [Hln Hc]. apply andb_true_iff in Hln as [Hl Hn].
    split; [exact (matchl_simF _ _ _ _ _ (proj1 (proj1 (IHl Hl))) (proj1 (proj1 (IHn Hn))) (proj1 (proj1 (IHc Hc)))) | exact I].
  - intros p es IHes H. destruct (is_cat (XPrim p es)) eqn:Ec.
    { destruct p; try discriminate Ec. destruct o; try discriminate Ec.
      destruct es as [|a [|b [|z r]]]; try discriminate Ec.
      inversion IHes as [|? ? IHa IHb']; subst. inversion IHb' as [|? ? IHb _]; subst.
      cbn [okA forallb prim_okA2 andb] in H. rewrite andb_true_r in H.
      apply andb_true_iff in H as [Ha Hb].
      pose proof (proj2 (IHa Ha)) as Ca. pose proof (proj2 (IHb Hb)) as Cb.
      split; [split; [exact (concat_sime_f L db a b (proj1 Ca) (proj1 Cb)) | exact I] | exact (chain_nodeF L db a b Ca Cb)]. }
    apply mk3F; [exact Ec |]. cbn [okA] in H. apply andb_true_iff in H as [Hp Hes].
    rewrite okA_prim in Hp by exact Ec. split; [| exact I].
    exact (prim_simF L Hlib HlibF db p es Hp (all_sime_f _ _ _ IHes Hes)).
  - intros _. apply mk3F; [reflexivity |]. split; [apply bail_simF | exact I].
Qed.

Theorem sime_f_all : forall L db e,
  lib_ok alloc L -> lib_okF alloc L -> okA e = true -> sime_f L db e.
Proof. intros L db e Hlib HlibF H. exact (proj1 (proj1 (sime_f_all3 L Hlib HlibF db e H))). Qed.

Timeout 300 Print Assumptions hd_okF_sim.
Timeout 300 Print Assumptions fold_simF.
Timeout 300 Print Assumptions mk3F.
Timeout 300 Print Assumptions all_sime_f.
Timeout 300 Print Assumptions sime_f_all3.
Timeout 300 Print Assumptions sime_f_all.
