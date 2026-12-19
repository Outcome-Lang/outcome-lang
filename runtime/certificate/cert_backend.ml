(* A fixed backend profile: no environment-dependent experimental rewrites,
   unproved benchmark primitives, imported host code, native blobs or caches.
   Reference implementation used by differential tests. Admission uses checked
   compiler equations and a streaming binary matcher instead of this backend. *)
module C = Oc_core
let profile = Cert_profile.profile
let fuel = Cert_profile.fuel
let schemas = Cert_profile.schemas

let generate p =
  match C.genh_st_checked fuel p with
  | None -> Error "certified backend: GIR carried generator (genh_st_checked) does not cover this program"
  | Some k ->
      match schemas p k.C.gk_rels, schemas p k.C.gk_states, schemas p k.C.gk_outs with
      | Some ins, Some sts, Some outs ->
          if not (List.for_all (List.for_all C.flat_col) sts) then
            Error "certified backend: carried state relations must have flat columns"
          else
            (match C.compile_carried C.proved_lib_st k.C.gk_step k.C.gk_load k.C.gk_dump ins sts (outs @ sts @ sts) with
             | None -> Error "certified backend: program needs a primitive outside the proved library"
             | Some base_m ->
                 let with_r = match C.add_reclaim base_m sts with Some m' -> m' | None -> base_m in
                 let final_m = { with_r with C.wm_exports = with_r.C.wm_exports @ [("ctop", C.EGlobal 1)] } in
                 match C.encode0 final_m with
                 | None -> Error "certified backend: WASM encoder refused the module"
                 | Some bytes ->
                     let b = Buffer.create (List.length bytes) in
                     List.iter (Buffer.add_char b) bytes;
                     Ok (Buffer.contents b, k))
      | _ -> Error "certified backend: missing relation schema"
