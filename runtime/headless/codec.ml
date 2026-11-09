(* Runtime-only form of Girwasm.tick_fn at the pinned OL revision.
   Reuses OL's existing Wasmio codec; preserves reset/write/alloc/tick/read.
   No compiler, diagnostics or benchmark-only execution modes are linked. *)
module C = Oc_core
let ( let* ) = Result.bind
let schemas (p : C.prog) rs =
  let rec go = function
    | [] -> Some []
    | r :: rs -> (match C.cols p.C.decls r, go rs with
        | Some ts, Some tss -> Some (ts :: tss) | _ -> None)
  in go rs
let tick_fn i ins outs =
  let* reset = Wasmrt.func i "reset" ":i" in
  let* alloc = Wasmrt.func i "alloc" "i:i" in
  let* tick = Wasmrt.func i "tick" "i:i" in
  let flat = function C.TInt | C.TBool | C.TStr | C.TUnit -> true | _ -> false in
  let enc_ins = List.map (fun ts -> if List.for_all flat ts then ts else []) ins in
  Ok (fun facts ->
    if List.length facts <> List.length ins ||
       not (List.for_all2 (fun ts rows -> List.for_all flat ts || rows = []) ins facts)
    then failwith "non-flat or misaligned Wasm inputs" else
    match Wasmrt.call reset [||] with None -> None | Some base ->
    match C.encode_rels_n enc_ins facts base with None -> failwith "Wasm input encoder refused facts" | Some data ->
    (* Allocate before copying: a newly selected module may still have only
       its initial page, while a perfectly valid input image is larger. *)
    match Wasmrt.call alloc [| String.length data |] with None -> None | Some address ->
    if address<>base || not(Wasmrt.write i base data)then failwith "Wasm input image does not fit"else
    match Wasmrt.call tick [| base |] with None -> None | Some h ->
    match Wasmio.read_rels i outs (h land 0xffffffff) with
    |Some rows->Some rows|None->failwith "Wasm output decoder refused facts")
