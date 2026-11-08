(** * WasmLibFoot: the proved library instances meet the footprint obligation

    [GirWasmLibFoot.inst_okF] for the instances of [WasmLib.proved_inst]:
    [concat_instF], [show_instF] (fresh strings at or above the old top),
    [arr_id_instF] (a view of the argument), and every scalar-result
    instance ([inst_okF_scalar]). [foot_lib] is [proved_lib] without the
    four row primitives whose results hold copies of argument rows
    ([PMergeRows], [PMinusRows], [PSortRows], [PSortPairs]): their call
    theorems ([WasmMergeV.mergev_inst], [WasmSortCall.sortv_run],
    [WasmPairs]) say only that the result is [rflat] at the new top, not
    where its rows' strings lie (a row with a string field points at the
    argument row's string), so [fsY] of their result needs a stronger call
    theorem: the result array at or above the old top and each row a byte
    copy of an argument row. [foot_lib_ok] and [foot_lib_okF]: both
    obligations for [foot_lib]. *)

From Stdlib Require Import ZArith NArith List Bool String Lia.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Order Expr Gir WasmSub WasmPrims WasmArena WasmShow WasmArenaAlloc GirWasm WasmBridge.
From OC Require Import GirWasmFoot GirWasmFootCons GirWasmLibFoot WasmLib.
Import ListNotations.

Local Open Scope Z_scope.

(** ** The proved instances *)

Theorem concat_instF : forall L, inst_okF GirWasm.alloc L (PBin OConcat) [YS; YS] YS (f_concat 0).
Proof.
  intros L M k s st hp ws vs a0 b0 Hpre Hk Har Hb Hf.
  pose proof (fsYs_rflats _ _ _ _ _ _ _ Hf) as Hargs.
  pose proof (lib_prefix_alloc L M Hpre) as H0.
  destruct (rflats2 _ _ _ _ _ _ Hargs) as [w1 [w2 [v1 [v2 [-> [-> [A1 A2]]]]]]].
  destruct (rflat_YS _ _ _ _ A1) as [pa [a [-> [-> [Pa Sa]]]]].
  destruct (rflat_YS _ _ _ _ A2) as [pb [b [-> [-> [Pb Sb]]]]].
  pose proof Har as Har0. destruct Har0 as [g' [Eg [Hle [H8 [H32 Hpg]]]]].
  assert (Ha : bytes_at (s_mem s) pa (list_byte_of_string a)).
  { rewrite <- (Z2N.id pa) by lia. apply (str_at_bytes _ hp); assumption. }
  assert (Hb' : bytes_at (s_mem s) pb (list_byte_of_string b)).
  { rewrite <- (Z2N.id pb) by lia. apply (str_at_bytes _ hp); assumption. }
  assert (Hla : pa + Z.of_nat (List.length (list_byte_of_string a)) <= Z.of_N hp).
  { destruct Sa as [I _]. unfold inb in I. rewrite list_byte_of_string_length. lia. }
  assert (Hlb : pb + Z.of_nat (List.length (list_byte_of_string b)) <= Z.of_N hp).
  { destruct Sb as [I _]. unfold inb in I. rewrite list_byte_of_string_length. lia. }
  assert (Har' : arena (s_globals s) (s_mem s) (Z.to_N (Z.of_N hp))) by (rewrite N2Z.id; exact Har).
  pose proof (fun F => concat_call_alloc M k H0 Hk F s st pa pb _ _ (Z.of_N hp) g' Eg Har' ltac:(lia) Ha Hla Hb' Hlb)
    as C.
  cbv zeta in C. rewrite !list_byte_of_string_length in C.
  cbn [rev List.app].
  apply call_specF_fuel with (N := 2%nat). intros F HF. destruct F as [|[|F]]; try lia.
  destruct (C F) as [Et | [q [hp' [m' [Eo [Hbs [Q1 [Q2 [Q3 [Q4 [Pg Ag]]]]]]]]]]];
    [rewrite Et; exact I |].
  rewrite Eo. cbn [call_specF s_globals s_mem]. intros hp2 res v _ Est _ Hr.
  assert (Er : res = [V32 q; V32 (Z.of_nat (String.length a) + Z.of_nat (String.length b))]).
  { apply (res_inj _ _ st). rewrite <- Est. reflexivity. }
  subst res. apply fsY_str_fresh; [lia | exact Hr].
Qed.

Theorem show_instF : forall L, inst_okF GirWasm.alloc L (PUn OShow) [YI] YS (f_show 0).
Proof.
  intros L M k s st hp ws vs a0 b0 Hpre Hk Har Hb Hf.
  pose proof (fsYs_rflats _ _ _ _ _ _ _ Hf) as Hargs.
  pose proof (lib_prefix_alloc L M Hpre) as H0.
  destruct (rflats1 _ _ _ _ _ Hargs) as [v1 [-> A1]].
  destruct (rflat_YI _ _ _ _ A1) as [z0 [-> [-> Rz]]].
  pose proof Har as Har0. destruct Har0 as [g' [Eg [Hle [H8 [H32 Hpg]]]]].
  assert (Har' : arena (s_globals s) (s_mem s) (Z.to_N (Z.of_N hp))) by (rewrite N2Z.id; exact Har).
  pose proof (in_range_62 z0 Rz) as Hz.
  pose proof (fun F HF => show_call_alloc M k H0 Hk F s st z0 (Z.of_N hp) g' Eg Har' ltac:(lia) Hz HF) as C.
  cbv zeta in C. rewrite !list_byte_of_string_length in C.
  cbn [rev List.app].
  apply call_specF_fuel with (N := 21%nat). intros F HF. destruct F as [|F]; try lia.
  destruct (C F ltac:(lia)) as [Et | [q [hp' [m' [Eo [Hbs [Q1 [Q2 [Q3 [Q4 [Pg Ag]]]]]]]]]]];
    [rewrite Et; exact I |].
  rewrite Eo. cbn [call_specF s_globals s_mem]. intros hp2 res v _ Est _ Hr.
  assert (Er : res = [V32 q; V32 (Z.of_nat (String.length (show_int z0)))]).
  { apply (res_inj _ _ st). rewrite <- Est. reflexivity. }
  subst res. apply fsY_str_fresh; [lia | exact Hr].
Qed.

Theorem arr_id_instF : forall L te, inst_okF GirWasm.alloc L PArr [YV te] (YA te) f_arr_id.
Proof.
  intros L te M k s st hp ws vs a b Hpre Hk Har Hb Hf.
  destruct (fsYs1 _ _ _ _ _ _ _ Hf) as [v1 [-> A1]].
  destruct (rflat_YV _ _ _ _ _ (fsY_rflat _ _ _ _ _ _ _ A1)) as [p [c [l [-> [-> _]]]]].
  change (prim_sem PArr [GL l]) with (Some (GA l)).
  assert (E : forall F, (1 <= F)%nat -> step M (exec F M) (ICall k) s (rev [V32 p; V32 c] ++ st) =
    ONormal (mk_state (s_locals s) (s_globals s) (s_mem s)) (rev [V32 p; V32 c] ++ st)).
  { intros F HF. destruct F as [|F]; [lia |]. destruct s as [locs gs m].
    unfold f_arr_id in Hk. enter_call Hk. cbn [seq step exec_basic nth_error s_locals]. call_done. }
  apply call_specF_fuel with (N := 1%nat). intros F HF. rewrite E by exact HF.
  apply (call_specF_same s st hp); [exact Har |]. exact A1.
Qed.

(** ** The library without the row primitives *)

Definition foot_ready (p : prim) : bool :=
  match p with PMergeRows _ | PMinusRows _ | PSortRows _ | PSortPairs _ _ | PUn OEscape | PUn OJoin => false | _ => true end.

Definition foot_inst (p : prim) (ats : list gty) : option (gty * func) :=
  if foot_ready p then proved_inst p ats else None.

Definition foot_lib : prim_lib := mk_prim_lib proved_funcs foot_inst.

Theorem foot_lib_ok : lib_ok GirWasm.alloc foot_lib.
Proof.
  intros p ats rt f H. cbn [pl_inst foot_lib] in H. unfold foot_inst in H.
  destruct (foot_ready p); [| discriminate].
  exact (inst_ok_funcs _ proved_lib foot_lib _ _ _ _ eq_refl (proved_lib_ok p ats rt f H)).
Qed.

Theorem foot_lib_okF : lib_okF GirWasm.alloc foot_lib.
Proof.
  intros p ats rt f H. cbn [pl_inst foot_lib] in H. unfold foot_inst in H.
  destruct (foot_ready p) eqn:Ep; [| discriminate].
  unfold proved_inst in H.
  repeat match type of H with
  | match ?x with _ => _ end = Some _ => let E := fresh "E" in destruct x eqn:E; try discriminate H
  end;
  injection H as <- <-;
  try (cbn [foot_ready] in Ep; discriminate Ep);
  first [ apply inst_okF_scalar; reflexivity | apply concat_instF | apply show_instF | apply arr_id_instF ].
Qed.

Print Assumptions foot_lib_ok.
Print Assumptions foot_lib_okF.
