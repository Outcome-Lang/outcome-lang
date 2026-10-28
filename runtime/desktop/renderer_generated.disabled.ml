(* Ordinary desktop builds do not link the large generated module. *)
let requested = match Sys.getenv_opt "OLR_GEN" with
  | None | Some "0" -> false
  | Some _ -> failwith "generated renderer requires a build with OLR_GEN_BUILD=1"
type t = unit
let create (_ : Oc_core.prog) (_ : Oc_core.db) : t =
  failwith "generated renderer requires a build with OLR_GEN_BUILD=1"
let tick (_ : t) (_ : Oc_core.db) : Oc_core.db option = assert false
