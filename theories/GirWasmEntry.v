(** * The carried Wasm backend's compiler entry point

    [wasm_compile] is what the runtime does for the proved profile
    (runtime/wasmrt/girwasm.ml with OL_WASM_LIB=proved): [genh_checked]'s
    in-place programs, the declared column types of the relations, and
    [compile_carried] at the proved library [WasmLib.proved_lib_st], with no
    fusion and no other rewrite of the step. Definitions only, so that
    extraction does not depend on the proofs; the theorems about it are in
    GirWasmEndToEnd.v. *)
From Stdlib Require Import List Bool.
From OC Require Import Types Rules Gir GirGen WasmSub GirWasm WasmLib CompilerCertificate.
Import ListNotations.

Record wasm_program : Type := mk_wasm_program {
  wp_fuel : nat;
  wp_prog : prog;
  wp_code : gcodec;               (* genh's step, load and dump programs *)
  wp_ins : list (list ty);        (* the step's row inputs, one per relation *)
  wp_sts : list (list ty);        (* the carried tables, one per state relation *)
  wp_outs : list (list ty);       (* the output relations *)
  wp_module : wmodule
}.

(** The step's row results: the outputs, then each state relation's added
    rows, then its removed rows. *)
Definition wp_rows (W : wasm_program) : list (list ty) := wp_outs W ++ wp_sts W ++ wp_sts W.

Definition wasm_compile_b (use_ins : bool) (fuel : nat) (p : prog) : option wasm_program :=
  match genh_checked_b use_ins fuel p with
  | Some k =>
      match relation_schemas p (gk_rels k), relation_schemas p (gk_states k), relation_schemas p (gk_outs k) with
      | Some ins, Some sts, Some outs =>
          if forallb (forallb GirWasm.flat_col) sts then
            match compile_carried proved_lib_st (gk_step k) (gk_load k) (gk_dump k) ins sts (outs ++ sts ++ sts) with
            | Some M => Some (mk_wasm_program fuel p k ins sts outs M)
            | None => None
            end
          else None
      | _, _, _ => None
      end
  | None => None
  end.

Definition wasm_compile : nat -> prog -> option wasm_program := wasm_compile_b true.
Definition wasm_compile_st : nat -> prog -> option wasm_program := wasm_compile_b false.

Lemma wasm_compile_b_inv : forall use_ins fuel p W, wasm_compile_b use_ins fuel p = Some W ->
  wp_fuel W = fuel /\ wp_prog W = p /\
  genh_checked_b use_ins fuel p = Some (wp_code W) /\
  forallb (forallb GirWasm.flat_col) (wp_sts W) = true /\
  compile_carried proved_lib_st (gk_step (wp_code W)) (gk_load (wp_code W)) (gk_dump (wp_code W))
    (wp_ins W) (wp_sts W) (wp_rows W) = Some (wp_module W).
Proof.
  intros use_ins fuel p W H. unfold wasm_compile_b in H.
  destruct (genh_checked_b use_ins fuel p) as [k|] eqn:Gen; [| discriminate].
  destruct (relation_schemas p (gk_rels k)) as [ins|]; [| discriminate].
  destruct (relation_schemas p (gk_states k)) as [sts|]; [| discriminate].
  destruct (relation_schemas p (gk_outs k)) as [outs|]; [| discriminate].
  destruct (forallb (forallb GirWasm.flat_col) sts) eqn:Flat; [| discriminate].
  destruct (compile_carried proved_lib_st (gk_step k) (gk_load k) (gk_dump k) ins sts (outs ++ sts ++ sts))
    as [M|] eqn:Comp; [| discriminate].
  injection H as <-. cbn. repeat split; assumption || reflexivity.
Qed.

Lemma wasm_compile_inv : forall fuel p W, wasm_compile fuel p = Some W ->
  wp_fuel W = fuel /\ wp_prog W = p /\
  genh_checked fuel p = Some (wp_code W) /\
  forallb (forallb GirWasm.flat_col) (wp_sts W) = true /\
  compile_carried proved_lib_st (gk_step (wp_code W)) (gk_load (wp_code W)) (gk_dump (wp_code W))
    (wp_ins W) (wp_sts W) (wp_rows W) = Some (wp_module W).
Proof. exact (wasm_compile_b_inv true). Qed.

Lemma wasm_compile_st_inv : forall fuel p W, wasm_compile_st fuel p = Some W ->
  wp_fuel W = fuel /\ wp_prog W = p /\
  genh_st_checked fuel p = Some (wp_code W) /\
  forallb (forallb GirWasm.flat_col) (wp_sts W) = true /\
  compile_carried proved_lib_st (gk_step (wp_code W)) (gk_load (wp_code W)) (gk_dump (wp_code W))
    (wp_ins W) (wp_sts W) (wp_rows W) = Some (wp_module W).
Proof. exact (wasm_compile_b_inv false). Qed.

Print Assumptions wasm_compile_inv.
Print Assumptions wasm_compile_st_inv.
