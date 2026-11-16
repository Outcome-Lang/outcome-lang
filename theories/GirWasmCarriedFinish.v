(** * Committing the carried top, including the whole-arena fallback

    [keep_tab] is the string-scanning loop, not the fallback. The final
    conditional in cstep chooses kd or hp and sets global 1. *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From OC Require Import Types Gir WasmSub GirWasm GirWasmProof GirWasmFrag
  GirWasmLoop GirWasmArith GirWasmSim GirWasmCarried.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 20.

Lemma keep_finish_wp : forall M run kf kd flag d hp g1 tail s st rest P,
  lv s kf (V32 flag) -> lv s kd (V32 d) ->
  s_globals s = V32 hp :: V32 g1 :: tail ->
  wp M run rest
    (with_globals s (V32 hp :: V32 (if wrap I32 flag =? 0 then d else hp) :: tail)) st P ->
  wp M run ([ILocalGet kf;
    IIf None [IGlobalGet 0; IGlobalSet 1] [ILocalGet kd; IGlobalSet 1]] ++ rest) s st P.
Proof.
  intros M run kf kd flag d hp g1 tail s st rest P Kf Kd Eg W.
  cbn [app]. apply wp_lget with (w := V32 flag); [exact Kf |]. apply wp_if.
  destruct (Z.eqb (wrap I32 flag) 0) eqn:E.
  - apply wp_lget with (w := V32 d); [exact Kd |].
    apply wp_cons. cbn [step exec_basic]. rewrite Eg. cbn [set_val typeof vt_eqb].
    apply wp_nil. split; [reflexivity | exact W].
  - apply wp_cons. cbn [step exec_basic]. rewrite Eg. cbn [nth_error].
    apply wp_cons. cbn [step exec_basic]. rewrite Eg. cbn [set_val typeof vt_eqb].
    apply wp_nil. split; [reflexivity | exact W].
Qed.

(** All proof obligations on table references and static data are at the
    chosen bound, not merely the arena top. This is the interface the
    string loop must establish before the final conditional. *)
Lemma cinv_keep_top : forall M sts rows hp g1 top tail m,
  arena (V32 (Z.of_N hp) :: V32 g1 :: tail) m hp ->
  (heap_base (List.length sts) <= top <= hp)%N ->
  Forall (fun d => data_ok (d_offset d) (d_bytes d) (mem_bytes m) top) (wm_data M) ->
  List.length rows = List.length sts ->
  (forall j tys l, nth_error sts j = Some tys -> nth_error rows j = Some l -> ctab (mem_bytes m) top j tys l) ->
  cinv M sts rows (V32 (Z.of_N hp) :: V32 (Z.of_N top) :: tail) m.
Proof.
  intros M sts rows hp g1 top tail m (gt & Eg & Hsize & H8 & H32 & Hpg) B D L T.
  exists hp, top, tail. split; [reflexivity |]. split.
  - exists (V32 (Z.of_N top) :: tail). auto.
  - auto.
Qed.

Corollary cinv_keep_all : forall M sts rows hp g1 tail m,
  arena (V32 (Z.of_N hp) :: V32 g1 :: tail) m hp ->
  (heap_base (List.length sts) <= hp)%N ->
  Forall (fun d => data_ok (d_offset d) (d_bytes d) (mem_bytes m) hp) (wm_data M) ->
  List.length rows = List.length sts ->
  (forall j tys l, nth_error sts j = Some tys -> nth_error rows j = Some l -> ctab (mem_bytes m) hp j tys l) ->
  cinv M sts rows (V32 (Z.of_N hp) :: V32 (Z.of_N hp) :: tail) m.
Proof. intros. eapply cinv_keep_top; eauto. lia. Qed.

Timeout 300 Print Assumptions keep_finish_wp.
Timeout 300 Print Assumptions cinv_keep_top.
Timeout 300 Print Assumptions cinv_keep_all.
