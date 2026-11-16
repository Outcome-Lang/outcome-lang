(** * The carried load path needs list-to-array support

    The negative results are now parameterized by the absence of PArr on
    lists. They no longer apply to proved_lib, which supplies the inline
    list-to-array instance. The structural enc_rows_list fact is unchanged. *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From OC Require Import Types Gir GirGen GirProof GirCarried GirInPlace GirWasm
  GirWasmProof GirWasmSim GirWasmTick GirWasmCarried GirWasmCarriedLoad WasmLib.
Import ListNotations.
Set Default Timeout 20.

Lemma acc_fix_list : forall n body t result,
  (forall u v, body (YL u) = Some v -> exists w, v = YL w) ->
  acc_fix n body (YL t) = Some result -> exists u, result = YL u.
Proof.
  induction n as [|n IH]; intros body t result Hb H; [discriminate |].
  cbn [acc_fix] in H. destruct (body (YL t)) as [v|] eqn:E; [| discriminate].
  destruct (Hb _ _ E) as [w ->]. cbn [obind] in H.
  destruct (sub (YL w) (YL t)); [injection H as <-; eauto |].
  cbn [join] in H. destruct (join t w) as [u|] eqn:Ju; [| discriminate].
  cbn [option_map obind] in H. exact (IH _ _ _ Hb H).
Qed.

Lemma enc_rows_list : forall L db Gs Rs i tys its loc c t code c',
  nth_error Gs i = Some (YV (YRaw its), loc) ->
  cexp L db Gs Rs (enc_rows i tys) c = Some (t, code, c') -> exists u, t = YL u.
Proof.
  intros L db Gs Rs i tys its loc c t code c' Gi H.
  assert (Cp : forall c0, cprim L (PRowEnc tys) [YRaw its] c0 =
    if tys_eqb tys its then Some (YT (map ty_gty tys), [], c0) else None).
  { intros c0. unfold cprim, cprim0. cbn [reads_tables existsb gty_eqb andb]. reflexivity. }
  cbn [enc_rows cexp] in H. unfold memo_body in H. rewrite Gi in H.
  repeat progress cbn [obind fst snd uses Nat.eqb orb nth_error fresh_vt fresh] in H.
  rewrite ?Cp in H.
  destruct (tys_eqb tys its) eqn:Types;
    repeat progress cbn [obind fst snd is_scalar negb] in H; [| discriminate].
  lazymatch type of H with context [acc_fix ?n ?body (YL ?te)] =>
    destruct (acc_fix n body (YL te)) as [ta|] eqn:EA; cbn [obind] in H; [| discriminate];
    assert (T : exists u, ta = YL u)
      by (eapply acc_fix_list; [| exact EA]; intros u v Ev;
        repeat first [progress rewrite Cp in Ev | progress rewrite Types in Ev |
          progress cbn [obind fst snd option_map fst4 elem] in Ev | match type of Ev with
          | context [join ?x ?y] => destruct (join x y) eqn:?Eq; try discriminate
          | context [mk_cell ?x ?cs] => destruct (mk_cell x cs) eqn:?Eq
        end]; injection Ev as <-; eauto)
  end.
  destruct T as [u ->].
  repeat first [progress cbn [obind fst snd option_map fst4] in H | match type of H with
    | context [match ?q with _ => _ end] => destruct q eqn:?Eq; try discriminate
    | context [if ?q then _ else _] => destruct q eqn:?Eq; try discriminate
  end].
  injection H as <- _ _. eauto.
Qed.

Theorem enc_array_no_arr_list_none : forall L,
  (forall t, pl_inst L PArr [YL t] = None) -> forall db Gs Rs i tys its loc c,
  nth_error Gs i = Some (YV (YRaw its), loc) ->
  cexp L db Gs Rs (XPrim PArr [enc_rows i tys]) c = None.
Proof.
  intros L NoArr db Gs Rs i tys its loc c Gi. rewrite cexp_prim by discriminate.
  cbn [cexps].
  destruct (cexp L db Gs Rs (enc_rows i tys) c) as [[[t code] c']|] eqn:E;
    cbn [obind]; [| reflexivity].
  destruct (enc_rows_list _ _ _ _ _ _ _ _ _ _ _ _ Gi E) as [u ->].
  unfold cprim, cprim0, lib_call. cbn [reads_tables andb existsb gty_eqb].
  rewrite NoArr. reflexivity.
Qed.

Lemma enc_array_no_input : forall L db Gs Rs i tys c,
  nth_error Gs i = None -> cexp L db Gs Rs (XPrim PArr [enc_rows i tys]) c = None.
Proof.
  intros L db Gs Rs i tys c Gi. cbn [cexp enc_rows]. rewrite Gi. reflexivity.
Qed.

Theorem cload_genh_no_arr_list_no_states : forall L,
  (forall t, pl_inst L PArr [YL t] = None) -> forall fuel pr gc db sts c0 f c1,
  genh fuel pr = Some gc -> cload L db (gk_load gc) sts c0 = Some (f, c1) ->
  gk_states gc = [].
Proof.
  intros L NoArr fuel pr gc db sts c0 f c1 Gen Load.
  destruct (genh_shape fuel pr gc Gen) as (tys & stys & _ & Estys & States & _ & Shape & _).
  rewrite States. destruct (states_of pr) as [|r rs] eqn:State; [reflexivity |].
  assert (Len : List.length stys = S (List.length rs)).
  { exact (all_some_length' _ _ _ Estys). }
  destruct stys as [|ts stys]; [discriminate |].
  destruct (cload_inv L db (gk_load gc) sts c0 f c1 Load)
    as (Gi & pro & ca & Gs & cd & cb & result & cm & cc & te & InG & Defs & Rest).
  destruct (in_globals_static _ _ _ _ _ _ InG) as [Ec [LG NG]].
  rewrite Shape in Defs. cbn [gp_defs List.length seq combine map] in Defs.
  assert (Fail : cexp L db Gi [] (XPrim PArr [enc_rows 0 ts]) ca = None).
  { destruct sts as [|is ss].
    - apply enc_array_no_input. apply nth_error_None. cbn in LG. lia.
    - apply enc_array_no_arr_list_none with (its := is) (loc := 1%nat); [exact NoArr | exact (NG 0%nat is eq_refl)]. }
  cbn [cdefs fst snd] in Defs. rewrite Fail in Defs. discriminate.
Qed.

Corollary compile_carried_genh_no_arr_list_no_states : forall L,
  (forall t, pl_inst L PArr [YL t] = None) -> forall fuel pr gc ins sts outs M,
  genh fuel pr = Some gc ->
  compile_carried L (gk_step gc) (gk_load gc) (gk_dump gc) ins sts outs = Some M ->
  gk_states gc = [].
Proof.
  intros L NoArr fuel pr gc ins sts outs M Gen Comp.
  destruct (compile_carried_inv _ _ _ _ _ _ _ _ Comp)
    as (fs & cs & fl & cl & fd & cd & _ & Load & _).
  exact (cload_genh_no_arr_list_no_states L NoArr fuel pr gc _ sts cs fl cl Gen Load).
Qed.

(** A nonempty row schema now crosses the exact enc_rows/PArr boundary
    that previously prevented every stateful generated load. *)
Example enc_array_proved_int : exists code c',
  cexp proved_lib 0%N [(YV (YRaw [TInt]), 0%nat)] []
    (XPrim PArr [enc_rows 0 [TInt]]) (mk_cst [WasmSub.I32; WasmSub.I32] [] []) =
  Some (YA (YT [YI]), code, c').
Proof. eexists. eexists. vm_compute. reflexivity. Qed.

Timeout 300 Print Assumptions enc_array_proved_int.
Timeout 300 Print Assumptions acc_fix_list.
Timeout 300 Print Assumptions enc_rows_list.
Timeout 300 Print Assumptions enc_array_no_arr_list_none.
Timeout 300 Print Assumptions enc_array_no_input.
Timeout 300 Print Assumptions cload_genh_no_arr_list_no_states.
Timeout 300 Print Assumptions compile_carried_genh_no_arr_list_no_states.
