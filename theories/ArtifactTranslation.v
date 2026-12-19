(** The acceptance theorem used by production artifact admission.
    The certificate producer and transport decoder may supply ANY typed data.
    Acceptance still implies the exact fixed carried-state compiler/encoder
    result ([GirWasmEntry.wasm_compile_st] + [add_reclaim] + ["ctop"] +
    [WasmSubEncode.encode]). *)
From Stdlib Require Import List Bool String.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Rules GirGen GirWasm WasmSub WasmSubEncode WasmLib
  GirWasmReclaim GirWasmExport GirWasmEntry CompilerCertificate WasmCertificateBytes.

(** Carried-state multi-tick artifact with in-module reclaim and the host's
    ["ctop"] export (global 1): matches [GirWasmEndToEndReclaim.wasm_compile_st_r]
    composed with [GirWasmExport.add_export] and [WasmSubEncode.encode]. *)
Definition with_carried_host (W : wasm_program) : wasm_program :=
  let m_r := match add_reclaim (wp_module W) (wp_sts W) with
             | Some M' => M'
             | None => wp_module W
             end in
  mk_wasm_program (wp_fuel W) (wp_prog W) (wp_code W) (wp_ins W) (wp_sts W) (wp_outs W)
    (add_export m_r ("ctop"%string, EGlobal 1)).

Definition reference_carried_program fuel p : option wasm_program :=
  option_map with_carried_host (wasm_compile_st fuel p).

Definition reference_carried_artifact fuel p : option (list byte) :=
  match reference_carried_program fuel p with
  | Some W => encode (wp_module W)
  | None => None
  end.

Definition carried_artifact_translation_check fuel p rows k m bytes :=
  check_carried_compiler proved_lib_st fuel p rows k m && wasm_bytes_match m bytes.

Theorem carried_artifact_translation_program fuel p rows k m bytes :
  carried_artifact_translation_check fuel p rows k m bytes = true ->
  exists W, reference_carried_program fuel p = Some W /\
    wp_code W = k /\ wp_module W = m /\ encode m = Some bytes.
Proof.
  unfold carried_artifact_translation_check. rewrite andb_true_iff.
  intros [C B].
  apply check_carried_compiler_sound in C as (G & ins & sts & outs & base_m & I & S & O & Flat & Comp & Em).
  apply wasm_bytes_match_sound in B.
  unfold reference_carried_program, option_map, with_carried_host, wasm_compile_st, wasm_compile_b.
  unfold genh_st_checked in G.
  rewrite G, I, S, O, Flat, Comp.
  eexists. split; [reflexivity|].
  cbn [wp_code wp_module wp_sts].
  subst m. repeat split; assumption || reflexivity.
Qed.

Theorem carried_artifact_translation_sound fuel p rows k m bytes :
  carried_artifact_translation_check fuel p rows k m bytes = true ->
  reference_carried_artifact fuel p = Some bytes.
Proof.
  intros H. destruct (carried_artifact_translation_program _ _ _ _ _ _ H) as (W & P & _ & Hm & Enc).
  unfold reference_carried_artifact. rewrite P, Hm. exact Enc.
Qed.

Definition carried_artifact_translation_string fuel p rows k m bytes :=
  carried_artifact_translation_check fuel p rows k m (list_byte_of_string bytes).

Corollary carried_artifact_translation_string_sound fuel p rows k m bytes :
  carried_artifact_translation_string fuel p rows k m bytes = true ->
  reference_carried_artifact fuel p = Some (list_byte_of_string bytes).
Proof. apply carried_artifact_translation_sound. Qed.
