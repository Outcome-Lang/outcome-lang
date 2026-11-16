(** * The proved library with in-place insertion

    [proved_lib_st] plus [mixed_lib]'s in-place insertion instance
    ([PInsRows] on a carried table and a list or vector of rows:
    [WasmInsRowsCode.f_insrows]), for a state relation kept by a copy rule
    ([next R(x) :- R(x).]). Every other instance is [proved_lib_st]'s, so
    it meets [inst_ok]/[inst_okF]; the insertion instance meets its own
    frame contract ([GirWasmCarriedIns.pinsrows_frame] and
    [GirWasmCarriedInsFoot.pinsrows_frameF], proved for [f_insrows] in
    [WasmInsRowsRun]). Definitions only, so that extraction does not depend
    on the proofs ([GirWasmCarriedInsStep]). *)
From Stdlib Require Import List.
From OC Require Import Gir WasmSub GirWasm WasmLib WasmInsRowsCode.
Import ListNotations.

(** The inserted rows' type must be the table's row type exactly (the
    insertion's frame contract is stated for that type only); other
    argument types are refused. *)
Definition proved_inst_ins (p : prim) (ats : list gty) : option (gty * func) :=
  match p, ats with
  | PInsRows _, [YRef (YT ts); YL t'] =>
      if gty_eqb (YT ts) t' then Some (YRef (YT ts), f_insrows (YL (YT ts)) ts) else None
  | PInsRows _, [YRef (YT ts); YV t'] =>
      if gty_eqb (YT ts) t' then Some (YRef (YT ts), f_insrows (YV (YT ts)) ts) else None
  | _, _ => proved_inst_st p ats
  end.

Definition proved_lib_ins : prim_lib := mk_prim_lib proved_funcs proved_inst_ins.
