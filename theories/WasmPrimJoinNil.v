(** * WasmPrimJoinNil: [join] of the generator's untyped empty list

    The compiler types [nil<str>] after a fold that may not run, and the
    empty list it can only be, as [YL YBot] ([GirWasm.cexp]); its only
    value is the empty list ([WasmPrimNil.rflat_nil]). [join] of it is the
    empty string: the instance returns the string (0, 0), with no
    allocation ([f_nil_arr]'s code: two zero words), proved for values
    ([joinnil_inst]) and footprints ([joinnil_instF]). The mixed library
    still answers [PUn OJoin] on [YL YBot] with the unproved
    [GirWasmBench.join_fn]: adding this case to [WasmLib.st_inst] is one
    line in [st_inst] and one in each of [st_inst_ok] and [st_inst_okF],
    but it made [GirWasmCarriedStateful]'s [Print Assumptions] of the
    stateful step assembly exceed its file's 20 s timeout (it takes 19.9 s
    already), so it waits until that print is moved or made cheaper
    (docs/archive/research/wasm_backend.md, the 2026-11-16 section).

    This file depends on Stdlib, [WasmSub], [GirWasm], [GirWasmFoot],
    [GirWasmLibFoot], [WasmPrimToList] (its call tactics) and
    [WasmPrimNil]. *)

From Stdlib Require Import ZArith NArith List Bool Lia String.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Expr Gir WasmSub GirWasm WasmBridge GirWasmFoot GirWasmLibFoot
  WasmPrimToList WasmPrimNil.
Import ListNotations.

Local Open Scope Z_scope.

Lemma joinnil_sem : prim_sem (PUn OJoin) [GL []] = Some (GS "").
Proof. reflexivity. Qed.

Lemma rflat_empty_S : forall m lim, rflat m lim YS [V32 0; V32 0] (GS "").
Proof.
  intros m lim. cbn [rflat]. split; [lia |]. split; [reflexivity |].
  unfold str_at. cbn [String.length read_bytes]. split; [unfold inb; lia | reflexivity].
Qed.

Lemma fsY_empty_S : forall a b m lim, fsY a b m lim YS [V32 0; V32 0] (GS "").
Proof.
  intros a b m lim. cbn [fsY]. split.
  - split; [lia |]. split; [reflexivity |].
    unfold str_at. cbn [String.length read_bytes]. split; [unfold inb; lia | reflexivity].
  - unfold outs. cbn [String.length N.of_nat]. intros x Lo Hi. lia.
Qed.

Theorem joinnil_inst : forall L, inst_ok GirWasm.alloc L (PUn OJoin) [YL YBot] YS f_nil_arr.
Proof.
  intros L. split; [reflexivity | split; [reflexivity |]].
  intros M k s st hp ws vs Hpre Hk Har Hargs.
  destruct (rflats1 _ _ _ _ _ Hargs) as [v1 [-> A1]].
  destruct (rflat_nil _ _ _ _ A1) as [-> ->].
  rewrite joinnil_sem. split.
  - apply call_spec_fuel with (N := 1%nat). intros F HF. rewrite (nil_arr_step M k s st F HF Hk).
    exact (tl_spec_same s st hp YS _ [V32 0; V32 0] Har (rflat_empty_S _ _)).
  - intros v _. exists 1%nat. rewrite (nil_arr_step M k s st 1 (le_n _) Hk). discriminate.
Qed.

Theorem joinnil_instF : forall L, inst_okF GirWasm.alloc L (PUn OJoin) [YL YBot] YS f_nil_arr.
Proof.
  intros L M k s st hp ws vs a b Hpre Hk Har Hb Hf.
  destruct (fsYs1 _ _ _ _ _ _ _ Hf) as [v1 [-> A1]].
  destruct (fsY_nil _ _ _ _ _ _ A1) as [-> ->].
  rewrite joinnil_sem.
  apply call_specF_fuel with (N := 1%nat). intros F HF. rewrite (nil_arr_step M k s st F HF Hk).
  apply (call_specF_same s st hp); [exact Har | apply fsY_empty_S].
Qed.

Print Assumptions joinnil_inst.
Print Assumptions joinnil_instF.
