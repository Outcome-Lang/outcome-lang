(* A fixed backend profile: no environment-dependent experimental rewrites,
   unproved benchmark primitives, imported host code, native blobs or caches.
   Verification reconstructs the complete module, not just its exports. *)
module C = Oc_core
let profile = "ol-tick-proved-v1"
let fuel = 100_000

let schemas p rs =
  let rec loop = function
    | [] -> Some []
    | r :: rs -> (match C.cols p.C.decls r, loop rs with
        | Some ts, Some rest -> Some (ts :: rest) | _ -> None)
  in loop rs

let generate p =
  match C.gen fuel p with
  | None -> Error "certified backend: GIR generator does not cover this program"
  | Some g ->
      match schemas p g.C.gc_rels, schemas p (g.C.gc_outs @ g.C.gc_states) with
      | Some ins, Some outs ->
          (match C.compile_tick C.proved_lib_st 0 g.C.gc_prog ins outs with
           | None -> Error "certified backend: program needs a primitive outside the proved library"
           | Some m -> match C.encode0 m with
               | None -> Error "certified backend: WASM encoder refused the module"
               | Some bytes ->
                   let b = Buffer.create (List.length bytes) in
                   List.iter (Buffer.add_char b) bytes;
                   Ok (Buffer.contents b, g.C.gc_rels, g.C.gc_outs @ g.C.gc_states))
      | _ -> Error "certified backend: missing relation schema"
