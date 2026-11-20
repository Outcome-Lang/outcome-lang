(** * Footprint preservation for every accepted GIR expression.
    The induction retains the head of a cons for scalar-map compilation
    and [chain_okR] for the concat compiler, including the footprint
    of each operand string stored in the chain's locals. *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From OC Require Import Types Order Expr Plan Gir WasmSub GirWasm GirWasmAlloc GirWasmProof GirWasmFrag GirWasmMem
  GirWasmSim GirWasmLoopCases GirWasmFoldL GirWasmMap GirWasmConcat GirWasmSimAll
  GirWasmFoot GirWasmRFoot GirWasmRFootSim GirWasmRFootCons GirWasmRFootMatch GirWasmRFootCases GirWasmRFootChain
  GirWasmRLibFoot GirWasmRTabFoot GirWasmRConcatFoot.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 60.

Definition hd_okR (L : prim_lib) (db : N) (e : ge) : Prop :=
  match e with XCons h _ => sime_r L db h | _ => True end.

Lemma hd_okF_sim : forall L db b, hd_okR L db b -> hd_simR L db b.
Proof. intros L db b H h tl ->. exact H. Qed.

(** The fold's list operand compiles to [YBot], a list or a vector; the
    other cases are refused. A lemma of its own: discharging the refused
    cases inside [fold_simR] made that Qed take 31 s (3.8 s here). *)
Lemma cexp_foldr_tl : forall L db Gs Rs el ei eb c t code c' tl cl c1,
  cexp L db Gs Rs (XFoldR el ei eb) c = Some (t, code, c') ->
  cexp L db Gs Rs el c = Some (tl, cl, c1) ->
  tl = YBot \/ (exists te, tl = YL te) \/ (exists te, tl = YV te).
Proof.
  intros L db Gs Rs el ei eb c t code c' tl cl c1 Hc El.
  cbn [cexp] in Hc. rewrite El in Hc.
  destruct tl; eauto; discriminate.
Qed.

Lemma fold_simR : forall L db el ei eb,
  sime_r L db el -> sime_r L db ei -> sime_r L db eb -> hd_simR L db eb ->
  sime_r L db (XFoldR el ei eb).
Proof.
  intros L db el ei eb IHl IHi IHb Hd.
  split; [apply fold_sim; [exact (proj1 IHl) | exact (proj1 IHi) | exact (proj1 IHb) | exact (hd_simF_sim _ _ _ Hd)] |].
  intros Gs Rs c t code c' Hc. apply full_simR.
  destruct (cexp L db Gs Rs el c) as [[[tl cl] c1]|] eqn:El;
    [| cbn [cexp] in Hc; rewrite El in Hc; discriminate].
  destruct (cexp_foldr_tl _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hc El) as [-> | [[te ->] | [te ->]]].
  - eapply foldr_bot_simR; [exact IHl | exact El | exact Hc].
  - eapply foldl_simR; [exact IHl | exact IHi | exact IHb | exact El | exact Hc].
  - eapply foldv_simR; [exact IHl | exact IHi | exact IHb | exact Hd | exact El | exact Hc].
Qed.

Lemma mk3R : forall L db e, is_cat e = false -> sime_r L db e /\ hd_okR L db e ->
  (sime_r L db e /\ hd_okR L db e) /\ chain_okR L db e.
Proof.
  intros L db e Hc [Hs Hh]. split; [exact (conj Hs Hh) |].
  exact (chain_leafR L db e Hc Hs).
Qed.

Lemma all_sime_r : forall L db es,
  Forall (fun e => okA e = true -> (sime_r L db e /\ hd_okR L db e) /\ chain_okR L db e) es ->
  forallb okA es = true -> Forall (sime_r L db) es.
Proof.
  intros L db es H. induction H as [|x xs Hx Hxs IH]; intros Ha; [constructor |].
  cbn [forallb] in Ha. apply andb_true_iff in Ha as [H1 H2].
  constructor; [exact (proj1 (proj1 (Hx H1))) | exact (IH H2)].
Qed.

Theorem sime_r_all3 : forall L, lib_ok alloc L -> lib_okR alloc L -> forall db e, okA e = true ->
  (sime_r L db e /\ hd_okR L db e) /\ chain_okR L db e.
Proof.
  intros L Hlib HlibR db.
  apply (ge_ind' (fun e => okA e = true -> (sime_r L db e /\ hd_okR L db e) /\ chain_okR L db e)).
  - intros i _. apply mk3R; [reflexivity |]. split; [apply var_simR | exact I].
  - intros i _. apply mk3R; [reflexivity |]. split; [apply glob_simR | exact I].
  - intros g _. apply mk3R; [reflexivity |]. split; [apply const_simR | exact I].
  - intros a b IHa IHb H. apply mk3R; [reflexivity |].
    cbn [okA] in H. apply andb_true_iff in H as [Ha Hb].
    split; [exact (let_simR _ _ _ _ (proj1 (proj1 (IHa Ha))) (proj1 (proj1 (IHb Hb)))) | exact I].
  - intros es b IHes IHb H. apply mk3R; [reflexivity |].
    cbn [okA] in H. apply andb_true_iff in H as [Hes Hb].
    split; [exact (with_simR _ _ _ _ (all_sime_r _ _ _ IHes Hes) (proj1 (proj1 (IHb Hb)))) | exact I].
  - intros a b c IHa IHb IHc H. apply mk3R; [reflexivity |].
    cbn [okA] in H. apply andb_true_iff in H as [Hab Hc]. apply andb_true_iff in Hab as [Ha Hb].
    split; [exact (if_simR _ _ _ _ _ (proj1 (proj1 (IHa Ha))) (proj1 (proj1 (IHb Hb))) (proj1 (proj1 (IHc Hc)))) | exact I].
  - intros es IHes H. apply mk3R; [reflexivity |].
    split; [exact (tup_simR _ _ _ (all_sime_r _ _ _ IHes H)) | exact I].
  - intros n i a IHa H. apply mk3R; [reflexivity |].
    split; [exact (proj_simR _ _ _ _ _ (proj1 (proj1 (IHa H)))) | exact I].
  - intros a IHa H. apply mk3R; [reflexivity |].
    split; [exact (inl_simR _ _ _ (proj1 (proj1 (IHa H)))) | exact I].
  - intros a IHa H. apply mk3R; [reflexivity |].
    split; [exact (inr_simR _ _ _ (proj1 (proj1 (IHa H)))) | exact I].
  - intros a l r IHa IHl IHr H. apply mk3R; [reflexivity |].
    cbn [okA] in H. apply andb_true_iff in H as [Hal Hr]. apply andb_true_iff in Hal as [Ha Hl].
    split; [exact (case_simR _ _ _ _ _ (proj1 (proj1 (IHa Ha))) (proj1 (proj1 (IHl Hl))) (proj1 (proj1 (IHr Hr)))) | exact I].
  - intros _. apply mk3R; [reflexivity |]. split; [apply nil_simR | exact I].
  - intros h t IHh IHt H. apply mk3R; [reflexivity |].
    cbn [okA] in H. apply andb_true_iff in H as [Hh Ht].
    split; [exact (cons_simR _ _ _ _ (proj1 (proj1 (IHh Hh))) (proj1 (proj1 (IHt Ht)))) | exact (proj1 (proj1 (IHh Hh)))].
  - intros l i b IHl IHi IHb H. apply mk3R; [reflexivity |].
    cbn [okA] in H. apply andb_true_iff in H as [Hli Hb]. apply andb_true_iff in Hli as [Hl Hi].
    split; [| exact I]. apply fold_simR.
    + exact (proj1 (proj1 (IHl Hl))).
    + exact (proj1 (proj1 (IHi Hi))).
    + exact (proj1 (proj1 (IHb Hb))).
    + exact (hd_okF_sim _ _ _ (proj2 (proj1 (IHb Hb)))).
  - intros lo hi i b IHlo IHhi IHi IHb H. apply mk3R; [reflexivity |].
    cbn [okA] in H. apply andb_true_iff in H as [Hli Hb]. apply andb_true_iff in Hli as [Hlh Hi].
    apply andb_true_iff in Hlh as [Hlo Hhi]. split; [| exact I]. apply range_simR.
    + exact (proj1 (proj1 (IHlo Hlo))).
    + exact (proj1 (proj1 (IHhi Hhi))).
    + exact (proj1 (proj1 (IHi Hi))).
    + exact (proj1 (proj1 (IHb Hb))).
    + exact (hd_okF_sim _ _ _ (proj2 (proj1 (IHb Hb)))).
  - intros n s c b IHn IHs IHc IHb H. apply mk3R; [reflexivity |].
    cbn [okA] in H. apply andb_true_iff in H as [Hnc Hb]. apply andb_true_iff in Hnc as [Hns Hc].
    apply andb_true_iff in Hns as [Hn Hs]. split; [| exact I]. apply while_simR.
    + exact (proj1 (proj1 (IHn Hn))).
    + exact (proj1 (proj1 (IHs Hs))).
    + exact (proj1 (proj1 (IHc Hc))).
    + exact (proj1 (proj1 (IHb Hb))).
  - intros a b IHa IHb H. apply mk3R; [reflexivity |].
    cbn [okA] in H. apply andb_true_iff in H as [Ha Hb].
    split; [exact (glet_simR _ _ _ _ (proj1 (proj1 (IHa Ha))) (proj1 (proj1 (IHb Hb)))) | exact I].
  - intros l n c IHl IHn IHc H. apply mk3R; [reflexivity |].
    cbn [okA] in H. apply andb_true_iff in H as [Hln Hc]. apply andb_true_iff in Hln as [Hl Hn].
    split; [exact (matchl_simR _ _ _ _ _ (proj1 (proj1 (IHl Hl))) (proj1 (proj1 (IHn Hn))) (proj1 (proj1 (IHc Hc)))) | exact I].
  - intros p es IHes H. destruct (is_cat (XPrim p es)) eqn:Ec.
    { destruct p; try discriminate Ec. destruct o; try discriminate Ec.
      destruct es as [|a [|b [|z r]]]; try discriminate Ec.
      inversion IHes as [|? ? IHa IHb']; subst. inversion IHb' as [|? ? IHb _]; subst.
      cbn [okA forallb prim_okA2 andb] in H. rewrite andb_true_r in H.
      apply andb_true_iff in H as [Ha Hb].
      pose proof (proj2 (IHa Ha)) as Ca. pose proof (proj2 (IHb Hb)) as Cb.
      split; [split; [exact (concat_sime_r L db a b (proj1 Ca) (proj1 Cb)) | exact I] | exact (chain_nodeR L db a b Ca Cb)]. }
    apply mk3R; [exact Ec |]. cbn [okA] in H. apply andb_true_iff in H as [Hp Hes].
    rewrite okA_prim in Hp by exact Ec. split; [| exact I].
    exact (prim_simR L Hlib HlibR db p es Hp (all_sime_r _ _ _ IHes Hes)).
  - intros _. apply mk3R; [reflexivity |]. split; [apply bail_simR | exact I].
Qed.

Theorem sime_r_all : forall L db e,
  lib_ok alloc L -> lib_okR alloc L -> okA e = true -> sime_r L db e.
Proof. intros L db e Hlib HlibR H. exact (proj1 (proj1 (sime_r_all3 L Hlib HlibR db e H))). Qed.

Timeout 300 Print Assumptions hd_okF_sim.
Timeout 300 Print Assumptions fold_simR.
Timeout 300 Print Assumptions mk3R.
Timeout 300 Print Assumptions all_sime_r.
Timeout 300 Print Assumptions sime_r_all3.
Timeout 300 Print Assumptions sime_r_all.
