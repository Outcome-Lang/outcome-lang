(** * Every primitive proved so far, as one [cprim] lemma

    [prim_okA] is the set of primitives whose [cprim] code is a [psim]:
    - [GirWasmPrim.prim_ok]: [not], the fragment's operators, the inline
      [ONeg]/[OAdd]/[OSub]/[OMul], every other library call;
    - [GirWasmTab]: the table reads ([PLen], [PGet], [PToList], the
      searches, [PTabEq]), through [view_args] when an argument is a
      carried table;
    - [GirWasmIntOp]: [ODiv]/[OMod] inline, [PArith] (its template
      checked, or modulo a positive divisor);
    - [GirWasmRow]: the row conversions [PRowEnc]/[PRowDec] (no code).
    Left out: concatenation ([GirWasmConcat]). *)

From Stdlib Require Import ZArith NArith List Bool Lia.
From OC Require Import Types Order Expr Plan Gir WasmSub GirWasm GirWasmAlloc GirWasmProof GirWasmFrag GirWasmMem
  GirWasmSim GirWasmCons GirWasmPrim GirWasmTab GirWasmIntOp GirWasmRow.
Import ListNotations.

Local Open Scope Z_scope.

Definition prim_okA (p : prim) : bool :=
  match p with
  | PBin OConcat => false
  | _ => true
  end.

Lemma cprim_psimA : forall L p ats c rt cp c', prim_okA p = true ->
  cprim L p ats c = Some (rt, cp, c') -> psim L p ats c rt cp c'.
Proof.
  intros L p ats c rt cp c' Hp Hc. destruct (reads_tables p) eqn:Er.
  - unfold cprim in Hc. rewrite Er in Hc. cbn [andb] in Hc. destruct (existsb is_ref ats).
    + destruct (view_args ats c) as [vc c1] eqn:Ev.
      destruct (cprim0 L p (map as_arr ats) c1) as [[[rt0 cp0] c2]|] eqn:E0; [| discriminate].
      injection Hc as <- <- <-. eapply view_psim; [exact Ev |]. apply cprim0_reads_psim; assumption.
    + apply cprim0_reads_psim; assumption.
  - pose proof Hc as Hc1. unfold cprim in Hc. rewrite Er in Hc. cbn [andb] in Hc.
    destruct p; try destruct o; cbn in Er; try discriminate Er; cbn in Hp; try discriminate Hp.
    all: first [ apply row_enc_psim; exact Hc | apply row_dec_psim; exact Hc | apply parith_psim; exact Hc
               | apply cprim_psim; [reflexivity | exact Hc1] | idtac ].
    (* [ODiv], [OMod]: inline on two integers *)
    all: pose proof Hc as Hc0; unfold cprim0 in Hc; destruct (existsb (gty_eqb YBot) ats) eqn:EB;
         [injection Hc as <- <- <-; split; [apply ext_refl |]; intros; apply wp_trap |].
    all: destruct ats as [|a [|b [|x r]]]; try (apply lib_call_psim; exact Hc).
    all: try (destruct a; try (apply lib_call_psim; exact Hc)).
    all: try (destruct b; try (apply lib_call_psim; exact Hc)).
    all: apply int_op_psim; [auto 6 | exact Hc0].
Qed.

Theorem prim_simA : forall L, lib_ok alloc L -> forall db p es, prim_okA p = true ->
  Forall (sime L db) es -> sime L db (XPrim p es).
Proof.
  intros L Hlib db p es Hp IHes. apply prim_gen; [exact Hlib | | | exact IHes].
  - intros ->. discriminate Hp.
  - intros ats c rt cp c'. apply cprim_psimA, Hp.
Qed.

Print Assumptions prim_simA.
