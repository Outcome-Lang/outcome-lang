module C = Oc_core
let read f = In_channel.with_open_bin f In_channel.input_all
let write f s = Out_channel.with_open_bin f (fun o -> output_string o s)
let q s =
  let b = Buffer.create 128 in Buffer.add_char b '"';
  String.iter (function '"' -> Buffer.add_string b "\\\"" | '\\' -> Buffer.add_string b "\\\\"
    | c when Char.code c < 32 -> Buffer.add_string b (Printf.sprintf "\\u%04x" (Char.code c))
    | c -> Buffer.add_char b c) s;
  Buffer.add_char b '"'; Buffer.contents b
let arr f xs = "[" ^ String.concat "," (List.map f xs) ^ "]"
let value = function C.VInt n -> q (Z.to_string n) | C.VStr s -> q s
  | C.VBool b -> string_of_bool b | C.VUnit -> "null" | _ -> failwith "nonflat nonempty row"
let tables rels db = List.map (fun name -> List.filter_map (fun (r, vs) -> if r = name then Some vs else None) db) rels
let rows = arr (arr (arr value))
let ty = function C.TInt -> q "i" | C.TStr -> q "s" | C.TBool -> q "b" | C.TUnit -> q "u" | _ -> q "nonflat"
let () =
  let p = Olart.decode (read Sys.argv.(1)) in
  let k = Option.get (C.genh_checked 100_000 p.Olart.prog) in
  let schema rels = arr (arr ty) (Option.get (Girwasm.schemas p.Olart.prog rels)) in
  let ticks = match Olart.of_string ("(" ^ read Sys.argv.(2) ^ ")") with Olart.L xs -> xs | _ -> failwith "trace" in
  let st = ref (C.ist_new 100_000 p.Olart.prog p.Olart.init) in
  let frames = List.mapi (fun i t ->
    let facts = match t with Olart.L xs -> List.map (function
      | Olart.L (Olart.A r :: vs) -> (r, List.map Olart.sx_value vs)
      | x -> Olart.sx_fact x) xs | _ -> failwith "frame" in
    let inputs = C.add_facts (List.map (fun (r, vs) -> (Olart.intern r, C.VInt (Z.of_int (i+1)) :: vs)) facts) [] in
    let previous = C.norm (!st).C.ist_db in
    let result = if Sys.getenv_opt "OL_TRACE_REFERENCE" = Some "full" then C.ist_full !st inputs else C.ist_tick !st inputs in
    match result with
    | Some (((next, _adds), _dels), out) ->
        (* Incremental evaluation may report harmless redundant additions.
           The carried codec returns minimal state differences. *)
        let adds = C.fresh (C.norm next.C.ist_db) previous in
        let dels = C.fresh previous (C.norm next.C.ist_db) in
        st := next;
        Printf.eprintf "reference frame %d: %d outputs\n%!" i (List.length out);
        "{\"inputs\":" ^ rows (tables k.C.gk_rels inputs) ^
        ",\"expected\":" ^ rows (tables k.C.gk_outs out @ tables k.C.gk_states adds @ tables k.C.gk_states dels) ^
        ",\"state\":" ^ rows (tables k.C.gk_states next.C.ist_db) ^ "}"
    | None -> failwith "reference tick failed") ticks in
  let json = "{\"inputNames\":" ^ arr q k.C.gk_rels ^
    ",\"stateNames\":" ^ arr q k.C.gk_states ^
    ",\"outputNames\":" ^ arr q (k.C.gk_outs @ k.C.gk_states @ k.C.gk_states) ^
    ",\"inputsSchema\":" ^ schema k.C.gk_rels ^
    ",\"statesSchema\":" ^ schema k.C.gk_states ^
    ",\"outputsSchema\":" ^ schema (k.C.gk_outs @ k.C.gk_states @ k.C.gk_states) ^
    ",\"initial\":" ^ rows (tables k.C.gk_states p.Olart.init) ^
    ",\"frames\":[" ^ String.concat "," frames ^ "]}" in
  write Sys.argv.(3) json
