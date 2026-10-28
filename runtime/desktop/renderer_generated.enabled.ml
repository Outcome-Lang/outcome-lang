(* Opt-in desktop backend. Require an exact native registration, so an
   unsupported renderer cannot silently run the GIR interpreter. *)
module C = Oc_core

let () = ignore Olr_nativegen.Gen_olr.registered
let requested = match Sys.getenv_opt "OLR_GEN" with
  | None | Some "0" -> false
  | Some "1" -> true
  | Some _ -> failwith "desktop generated renderer supports OLR_GEN=1 only"
let () = if requested && not Gir_hook.enabled then
  failwith "native renderer requires OL_GEN=1"

type t = { codec : C.gcodec; mutable tabs : C.ctabs }
let last_codec : (C.prog * C.gcodec) option ref = ref None

let create prog init =
  let codec = match !last_codec with
    | Some (old, codec) when old == prog -> codec
    | _ ->
        let codec = match C.genc 100_000 prog with
          | Some codec -> codec
          | None -> failwith "native generator does not cover this renderer" in
        List.iter (fun (kind, program) ->
          if Gir_hook.find kind (Obj.repr program) = None then
            failwith "generated renderer has no matching native registration")
          [Gir_hook.Load, codec.C.gk_load; Gir_hook.Step, codec.C.gk_step;
           Gir_hook.Dump, codec.C.gk_dump];
        last_codec := Some (prog, codec);
        codec in
  match C.genc_load codec init with
  | Some tabs -> { codec; tabs }
  | None -> failwith "native renderer load bailed"

let tick state inputs =
  match C.genc_tick state.codec state.tabs inputs with
  | Some (((tabs, _), _), out) -> state.tabs <- tabs; Some out
  | None -> failwith "native renderer tick bailed"
