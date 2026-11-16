(** * The carried Wasm compiler entry with in-place insertion

    [wasm_compile_ins] is [GirWasmEntry.wasm_compile] at the library
    [WasmLibIns.proved_lib_ins] ([proved_lib_st] plus the in-place
    insertion instance for copy-rule states). Definitions only, so that
    extraction does not depend on the proofs; the theorems about it are in
    GirWasmEndToEndIns.v. *)
From Stdlib Require Import List Bool.
From OC Require Import Types Rules Gir GirGen WasmSub GirWasm WasmLib WasmLibIns CompilerCertificate
  GirWasmEntry.
Import ListNotations.

Definition wasm_compile_ins (fuel : nat) (p : prog) : option wasm_program :=
  match genh_checked fuel p with
  | Some k =>
      match relation_schemas p (gk_rels k), relation_schemas p (gk_states k), relation_schemas p (gk_outs k) with
      | Some ins, Some sts, Some outs =>
          if forallb (forallb GirWasm.flat_col) sts then
            match compile_carried proved_lib_ins (gk_step k) (gk_load k) (gk_dump k) ins sts (outs ++ sts ++ sts) with
            | Some M => Some (mk_wasm_program fuel p k ins sts outs M)
            | None => None
            end
          else None
      | _, _, _ => None
      end
  | None => None
  end.

Lemma wasm_compile_ins_inv : forall fuel p W, wasm_compile_ins fuel p = Some W ->
  wp_fuel W = fuel /\ wp_prog W = p /\
  genh_checked fuel p = Some (wp_code W) /\
  forallb (forallb GirWasm.flat_col) (wp_sts W) = true /\
  compile_carried proved_lib_ins (gk_step (wp_code W)) (gk_load (wp_code W)) (gk_dump (wp_code W))
    (wp_ins W) (wp_sts W) (wp_rows W) = Some (wp_module W).
Proof.
  intros fuel p W H. unfold wasm_compile_ins in H.
  destruct (genh_checked fuel p) as [k|] eqn:Gen; [| discriminate].
  destruct (relation_schemas p (gk_rels k)) as [ins|]; [| discriminate].
  destruct (relation_schemas p (gk_states k)) as [sts|]; [| discriminate].
  destruct (relation_schemas p (gk_outs k)) as [outs|]; [| discriminate].
  destruct (forallb (forallb GirWasm.flat_col) sts) eqn:Flat; [| discriminate].
  destruct (compile_carried proved_lib_ins (gk_step k) (gk_load k) (gk_dump k) ins sts (outs ++ sts ++ sts))
    as [M|] eqn:Comp; [| discriminate].
  injection H as <-. cbn. repeat split; assumption || reflexivity.
Qed.

Print Assumptions wasm_compile_ins_inv.
