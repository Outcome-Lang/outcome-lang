(* Fixed profile shared by the producer and equation checker. *)
module C = Compiler_check_core
let profile = "ol-tick-proved-v1"
let profile_carried = "ol-carried-proved-v1"
let fuel = 100_000
let schemas p rs =
  let rec loop = function
    | [] -> Some []
    | r :: rs -> (match C.cols p.C.decls r, loop rs with
        | Some ts, Some rest -> Some (ts :: rest) | _ -> None)
  in loop rs
