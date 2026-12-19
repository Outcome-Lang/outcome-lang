(* Derive open-recursion equations from the extracted compiler, using OCaml's
   parser, not text substitution. The three recursive boundaries become explicit
   proof-table queries. Every helper transitively calling a boundary is lifted;
   the original backend entry points are never called by a generated equation.
   This adapter and the typed table validator are part of the verifier TCB. *)
open Parsetree
module Set = Set.Make(String)
let boundaries = ["cg_expr", "_cert_expr"; "cg_rule", "_cert_rule"; "cexp0", "_cert_wasm"]
let roots = ["cg_expr"; "cg_rule"; "gen"; "genh_checked"; "cexp0"; "compile_tick"; "compile_carried"]
let parse_expr s = Parse.expression (Lexing.from_string s)
let () =
  let ic = open_in Sys.argv.(1) in
  let ast = Parse.implementation (Lexing.from_channel ic) in close_in ic;
  let defs = Hashtbl.create 4096 and order = ref [] and mutual = ref Set.empty in
  let add recursive binding = match binding.pvb_pat.ppat_desc with
    | Ppat_var name ->
        if Hashtbl.mem defs name.txt then failwith ("shadowed compiler global " ^ name.txt);
        Hashtbl.add defs name.txt (recursive, binding.pvb_expr);
        order := name.txt :: !order
    | _ -> failwith "non-variable compiler global" in
  List.iter (fun item -> match item.pstr_desc with
    | Pstr_value (recursive, [binding]) -> add recursive binding
    | Pstr_value (recursive, bindings) ->
        List.iter (fun b -> match b.pvb_pat.ppat_desc with
          | Ppat_var n -> mutual := Set.add n.txt !mutual; add recursive b
          | _ -> failwith "non-variable mutual global") bindings
    | _ -> ()) ast;
  let deps = Hashtbl.create 4096 in
  Hashtbl.iter (fun name (_, body) ->
    let found = ref Set.empty in
    let base = Ast_iterator.default_iterator in
    let visitor = { base with expr = (fun self e ->
      (match e.pexp_desc with
       | Pexp_ident {txt = Longident.Lident n; _} when Hashtbl.mem defs n -> found := Set.add n !found
       | _ -> ()); base.expr self e) } in
    visitor.expr visitor body; Hashtbl.add deps name !found) defs;
  let needs = Hashtbl.create 4096 in
  Hashtbl.iter (fun n _ -> Hashtbl.add needs n
    (if List.mem_assoc n boundaries then Set.singleton n else Set.empty)) defs;
  let changed = ref true in
  while !changed do
    changed := false;
    Hashtbl.iter (fun n ds -> if not (List.mem_assoc n boundaries) then (
      let ns = Set.fold (fun d s -> Set.union s (Hashtbl.find needs d)) ds Set.empty in
      if not (Set.equal ns (Hashtbl.find needs n)) then (
        changed := true; Hashtbl.replace needs n ns))) deps
  done;
  let body_needs n = Set.fold (fun d s -> Set.union s (Hashtbl.find needs d))
    (Hashtbl.find deps n) Set.empty in
  let selected = ref Set.empty in
  let rec select n = if not (Set.mem n !selected) then (
    selected := Set.add n !selected;
    Set.iter (fun d -> if not (List.mem_assoc d boundaries) &&
      not (Set.is_empty (Hashtbl.find needs d)) then select d) (Hashtbl.find deps n)) in
  List.iter select roots;
  if not (Set.is_empty (Set.inter !selected !mutual)) then failwith "mutual compiler equation group";
  let params s = Set.elements s |> List.map (fun b -> List.assoc b boundaries) in
  let oc = open_out Sys.argv.(2) in
  Printf.fprintf oc "(* Generated from the extracted compiler by rules_gen.ml. Do not edit. *)\nopen Compiler_check_core\n";
  List.iter (fun n -> if Set.mem n !selected then (
    let recflag, expr = Hashtbl.find defs n in
    let used = body_needs n in
    let base = Ast_iterator.default_iterator in
    let check = { base with pat = (fun self p ->
      (match p.ppat_desc with
       | Ppat_var v when Set.mem v.txt !selected || List.mem_assoc v.txt boundaries ||
                         List.mem v.txt (params used) -> failwith ("compiler binder shadows " ^ v.txt)
       | _ -> ()); base.pat self p) } in
    check.expr check expr;
    let base_map = Ast_mapper.default_mapper in
    let mapper = { base_map with expr = (fun self e -> match e.pexp_desc with
      | Pexp_ident {txt = Longident.Lident d; _} when List.mem_assoc d boundaries ->
          parse_expr (List.assoc d boundaries)
      | Pexp_ident {txt = Longident.Lident d; _} when Set.mem d !selected ->
          parse_expr (String.concat " " (("equation_" ^ d) :: params (Hashtbl.find needs d)))
      | _ -> base_map.expr self e) } in
    let body = mapper.expr mapper expr in
    let audit = { base with expr = (fun self e ->
      (match e.pexp_desc with
       | Pexp_ident {txt = Longident.Lident d; _} when Hashtbl.mem needs d &&
           not (Set.is_empty (Hashtbl.find needs d)) ->
           failwith ("original compiler call retained: " ^ d)
       | _ -> ()); base.expr self e) } in
    audit.expr audit body;
    let recursive = recflag = Asttypes.Recursive && not (List.mem_assoc n boundaries) in
    Printf.fprintf oc "\nlet %sequation_%s %s =\n%s\n"
      (if recursive then "rec " else "") n (String.concat " " (params used))
      (Format.asprintf "%a" Pprintast.expression body)
  )) (List.rev !order);
  close_out oc;
  (* Type-level guard for checker code: original recursive compiler entry points
     and every helper that can reach them, plus whole-module binary emission,
     are unusable through this module. Local leaf/template helpers remain. *)
  let oc = open_out Sys.argv.(3) in
  Printf.fprintf oc "(* Generated verifier view: recursive compilation and whole-binary emission disabled. *)\ninclude Oc_core\n";
  List.iter (fun n -> if not (Set.is_empty (Hashtbl.find needs n)) ||
      List.mem n ["encode0"; "code_b"; "expr_b"] then
    Printf.fprintf oc "let %s = ()\n" n) (List.rev !order);
  close_out oc
