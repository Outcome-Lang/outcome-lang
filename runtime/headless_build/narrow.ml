(* Restrict exports, never rewrite the extracted implementation. The OCaml
   compiler can then eliminate private code that is unreachable at runtime. *)
open Parsetree
let roots = ["inputs_of"; "encode"; "tick"; "add_facts"; "db_eqb"; "cols";
             "encode_rels_n"; "decode_rels_n"; "input_contracts_ok"; "input_ok";
             "cd_bytes"; "cd_decode"; "cd_string_reader"; "prog_of_cd"; "db_of_cd";
             "schema_of_cd"; "props_of_cd"]
let rec first = function
  | Longident.Lident s -> s
  | Longident.Ldot (l, _) -> first l
  | Longident.Lapply (l, _) -> first l
let () =
  let channel = open_in Sys.argv.(1) in
  let items = Array.of_list (Parse.interface (Lexing.from_channel channel)) in
  close_in channel;
  let symbols = Hashtbl.create 4096 in
  Array.iteri (fun i item ->
    let put key = Hashtbl.replace symbols key i in
    match item.psig_desc with
    | Psig_value v -> put ("v:" ^ v.pval_name.txt)
    | Psig_type (_, ts) -> List.iter (fun t -> put ("t:" ^ t.ptype_name.txt)) ts
    | Psig_module m -> Option.iter (fun s -> put ("m:" ^ s)) m.pmd_name.txt
    | Psig_modtype m -> put ("mt:" ^ m.pmtd_name.txt)
    | _ -> ()) items;
  let keep = Array.make (Array.length items) false in
  let pending = Queue.create () in
  let add key = match Hashtbl.find_opt symbols key with
    | Some i when not keep.(i) -> keep.(i) <- true; Queue.push i pending
    | _ -> () in
  List.iter (fun s -> add ("v:" ^ s)) roots;
  let dep namespace id = match id with
    | Longident.Lident s -> add (namespace ^ s)
    | id -> add ("m:" ^ first id) in
  let base = Ast_iterator.default_iterator in
  let iterator = { base with
    typ = (fun self t ->
      (match t.ptyp_desc with Ptyp_constr (id, _) -> dep "t:" id.txt | _ -> ());
      base.typ self t);
    module_type = (fun self m ->
      (match m.pmty_desc with Pmty_ident id -> dep "mt:" id.txt | _ -> ());
      base.module_type self m) } in
  while not (Queue.is_empty pending) do
    iterator.signature_item iterator items.(Queue.pop pending)
  done;
  let selected = Array.to_list (Array.mapi (fun i item -> i, item) items)
                 |> List.filter_map (fun (i,item) -> if keep.(i) then Some item else None) in
  let out = open_out Sys.argv.(2) in
  let fmt = Format.formatter_of_out_channel out in
  Pprintast.signature fmt selected;
  Format.pp_print_flush fmt ();
  close_out out;
  Printf.printf "Runtime interface: %d of %d declarations exported\n%!"
    (List.length selected) (Array.length items)
