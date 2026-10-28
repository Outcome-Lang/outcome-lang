(* Native execution is used only for an exactly registered terminal program.
   Other terminal programs retain the extracted interpreter. *)
module C = Oc_core
let () = ignore Olterm_nativegen.Gen_term.registered
type t = { codec : C.gcodec; tabs : C.ctabs }
let cached : (C.prog * C.gcodec option) option ref = ref None

let create fuel prog init =
  if fuel <> 100_000 || not Gir_hook.enabled || Sys.getenv_opt "OL_TERM_GEN" = Some "0" then None
  else
    let codec = match !cached with
      | Some (old, codec) when old == prog -> codec
      | _ ->
          let codec = Option.bind (C.genc fuel prog) (fun codec ->
            if List.for_all (fun (kind, program) ->
              Option.is_some (Gir_hook.find kind (Obj.repr program)))
              [Gir_hook.Load, codec.C.gk_load; Gir_hook.Step, codec.C.gk_step;
               Gir_hook.Dump, codec.C.gk_dump]
            then Some codec else None) in
          cached := Some (prog, codec);
          codec in
    Option.bind codec (fun codec ->
      Option.map (fun tabs -> { codec; tabs }) (C.genc_load codec init))

let state t = match C.genc_dump t.codec t.tabs with
  | Some db -> db
  | None -> failwith "native terminal state dump failed"

let tick t inputs =
  Option.map (fun (((tabs, adds), dels), out) ->
    ({ t with tabs }, adds <> [] || dels <> [], out))
    (C.genc_tick t.codec t.tabs inputs)
