(** The acceptance theorem used by production artifact admission.
    The certificate producer and transport decoder may supply ANY typed data.
    Acceptance still implies the exact fixed compiler/encoder result. *)
From Stdlib Require Import List Bool String.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Rules GirGen GirWasm WasmSub WasmSubEncode
  CompilerCertificate WasmCertificateBytes.

Definition reference_artifact L fuel p : option (list byte) :=
  match gen fuel p with
  | Some g =>
      match relation_schemas p (gc_rels g), relation_schemas p (gc_outs g ++ gc_states g) with
      | Some ins, Some outs =>
          match compile_tick L 0 (gc_prog g) ins outs with
          | Some m => encode m | None => None end
      | _, _ => None end
  | None => None end.

Definition artifact_translation_check L fuel p rows g m bytes :=
  check_compiler L fuel p rows g m && wasm_bytes_match m bytes.

Theorem artifact_translation_sound L fuel p rows g m bytes :
  artifact_translation_check L fuel p rows g m bytes = true ->
  reference_artifact L fuel p = Some bytes.
Proof.
  unfold artifact_translation_check. rewrite andb_true_iff.
  intros [C B]. apply check_compiler_sound in C as [G [ins [outs [I [O M]]]]].
  apply wasm_bytes_match_sound in B.
  unfold reference_artifact. now rewrite G, I, O, M.
Qed.

Definition artifact_translation_string L fuel p rows g m bytes :=
  artifact_translation_check L fuel p rows g m (list_byte_of_string bytes).
Corollary artifact_translation_string_sound L fuel p rows g m bytes :
  artifact_translation_string L fuel p rows g m bytes = true ->
  reference_artifact L fuel p = Some (list_byte_of_string bytes).
Proof. apply artifact_translation_sound. Qed.
