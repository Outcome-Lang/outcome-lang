(* wasmcover FILE.ol ...: which programs the carried Wasm compiler accepts
   under each primitive library, with no fusion and no retain rewrite (the
   module GirWasmEndToEnd's theorem is about):

     proved      WasmLib.proved_lib_st alone (every instance proved);
     proved+ins  the same with mixed_lib's in-place insertion (PInsRows,
                 proved under its own frame contract, no step theorem yet);
     mixed       WasmLib.mixed_lib (the runtime's default: bench fallbacks).

   For a program the proved library refuses, the instances it asked for and
   did not get are listed (the compile is continued with mixed_lib's
   instance, so every missing one shows). Measurement only: nothing here is
   trusted, and nothing is run. One line per program:

     cover FILE: genh yes|no; proved yes|no; proved+ins yes|no; mixed yes|no;
       missing [...] *)

module C = Oc_core

let read f =
  let ic = open_in_bin f in
  let s = really_input_string ic (in_channel_length ic) in
  close_in ic;
  s

let rec gty_str (t : C.gty) : string =
  match t with
  | C.YBot -> "bot" | C.YU -> "unit" | C.YB -> "bool" | C.YI -> "int" | C.YS -> "str"
  | C.YT ts -> "(" ^ String.concat ", " (List.map gty_str ts) ^ ")"
  | C.YSum (a, b) -> "sum(" ^ gty_str a ^ ", " ^ gty_str b ^ ")"
  | C.YL t -> "list<" ^ gty_str t ^ ">" | C.YA t -> "arr<" ^ gty_str t ^ ">" | C.YV t -> "vec<" ^ gty_str t ^ ">"
  | C.YRef t -> "ref<" ^ gty_str t ^ ">" | C.YRaw _ -> "raw"

let with_ins (l : C.prim_lib) : C.prim_lib =
  { l with C.pl_inst = (fun pr ats ->
      match pr, ats with
      | C.PInsRows _, [ C.YRef _; (C.YL _ | C.YV _) ] -> C.mixed_lib.C.pl_inst pr ats
      | _ -> l.C.pl_inst pr ats) }

let schemas (p : C.prog) (rs : C.rel list) : C.ty list list option =
  let rec go = function
    | [] -> Some []
    | r :: rs -> (match C.cols p.C.decls r, go rs with Some ts, Some tss -> Some (ts :: tss) | _ -> None)
  in
  go rs

let yn b = if b then "yes" else "no"

let () =
  Elab.proving := false;
  let names = Girwasm.prim_str in
  for i = 1 to Array.length Sys.argv - 1 do
    let file = Sys.argv.(i) in
    match (try Ok (Elab.compile ~file (read file)) with e -> Error (Printexc.to_string e)) with
    | Error e -> Printf.printf "cover %s: does not elaborate (%s)\n%!" file e
    | Ok pr ->
        let p = pr.Elab.prog in
        (match C.genh_checked 100000 p with
         | None -> Printf.printf "cover %s: genh no\n%!" file
         | Some k ->
             (match schemas p k.C.gk_rels, schemas p k.C.gk_states, schemas p k.C.gk_outs with
              | Some ins, Some sts, Some outs ->
                  let rows = outs @ sts @ sts in
                  let ok l = C.compile_carried l k.C.gk_step k.C.gk_load k.C.gk_dump ins sts rows <> None in
                  let missing = ref [] in
                  let probe = { C.proved_lib_st with C.pl_inst = (fun pr ats ->
                    match C.proved_lib_st.C.pl_inst pr ats with
                    | Some _ as r -> r
                    | None ->
                        let m = names pr ^ " [" ^ String.concat "; " (List.map gty_str ats) ^ "]" in
                        (match C.mixed_lib.C.pl_inst pr ats with
                         | Some _ as r -> if not (List.mem m !missing) then missing := m :: !missing; r
                         | None -> None)) } in
                  let proved = ok C.proved_lib_st in
                  let proved_ins = ok (with_ins C.proved_lib_st) in
                  let mixed = ok C.mixed_lib in
                  if not proved then ignore (ok probe);
                  Printf.printf "cover %s: genh yes; states %d; proved %s; proved+ins %s; mixed %s; missing [%s]\n%!"
                    file (List.length sts) (yn proved) (yn proved_ins) (yn mixed)
                    (String.concat " | " (List.rev !missing))
              | _ -> Printf.printf "cover %s: genh yes; a relation without declared columns\n%!" file))
  done
