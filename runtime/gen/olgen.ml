(* olgen [--rt RT.ml] FILE.ol OUT.ml [FUEL]: prints the OCaml module of the GIR programs
   the proved generator builds for FILE's program at FUEL (default
   1_000_000): GirGen.gen's tick and GirGen.genc's carried-state step, load
   and dump. Linking OUT.ml registers it with Gir_hook; with
   OL_GEN=1 or OL_GEN=check, GirGen.ir_exec then runs it for that program. *)

open Olc [@@warning "-33"]

let () =
  (* --rt RT.ml: paste the runtime's source into the module (as module Rt),
     so the compiler can inline its small functions even where it cannot see
     across modules (dune's dev profile) *)
  let args = Array.to_list Sys.argv |> List.tl in
  let slots = ref false in
  let memo = ref false in
  let rec split acc rt carried_only = function
    | "--rt" :: f :: r -> split acc (Some f) carried_only r
    | "--carried-only" :: r -> split acc rt true r
    | "--slots" :: r -> slots := true; split acc rt carried_only r
    | "--memo-immutable" :: r -> memo := true; split acc rt carried_only r
    | "--indexed-ranges" :: r -> Girprint.indexed_ranges := true; split acc rt carried_only r
    | x :: r -> split (x :: acc) rt carried_only r
    | [] -> (List.rev acc, rt, carried_only)
  in
  let args, rt_file, carried_only = split [] None false args in
  if !memo && not (!slots && carried_only) then
    failwith "--memo-immutable requires --slots and --carried-only";
  let file = List.nth args 0 and out = List.nth args 1 in
  let fuel = if List.length args > 2 then int_of_string (List.nth args 2) else 1_000_000 in
  let rt =
    Option.map (fun f -> let ic = open_in_bin f in let s = really_input_string ic (in_channel_length ic) in close_in ic; s) rt_file
  in
  let ic = open_in_bin file in
  let src = really_input_string ic (in_channel_length ic) in
  close_in ic;
  let p = Elab.compile ~file src in
  (match Sys.getenv_opt "OLGEN_LABELS" with
   | None -> ()
   | Some path ->
       let module C = Oc_core in
       let oc = open_out path in
       let rels = C.rsort (List.map (fun d -> d.C.rname) p.Elab.prog.C.decls) in
       let index = ref 0 in
       let emit label = Printf.fprintf oc "%d\t%s\n" !index label; incr index in
       List.iter (fun r -> emit ("encode " ^ r)) rels;
       List.iter (fun rules ->
         let heads = C.dedup_rels (List.map (fun r -> r.C.head) rules) in
         if C.reads_own rules then begin
           emit ("first round " ^ String.concat "," heads);
           emit ("recursive loop " ^ String.concat "," heads)
         end;
         List.iter emit heads) p.Elab.prog.C.strata;
       close_out oc);
  match Oc_core.gen fuel p.Elab.prog with
  | None -> prerr_endline ("olgen: the generator does not cover " ^ file); exit 1
  | Some g ->
      let carried =
        List.filter_map
          (fun k ->
            Option.map
              (fun k ->
                (k.Oc_core.gk_step, k.Oc_core.gk_load, k.Oc_core.gk_dump, List.length k.Oc_core.gk_rels,
                 List.length k.Oc_core.gk_states))
              k)
          (if carried_only then [ Oc_core.genc fuel p.Elab.prog ]
           else [ Oc_core.genc fuel p.Elab.prog; Oc_core.genh_checked fuel p.Elab.prog ])
      in
      let text = Girprint.program ~source:(Filename.basename file) ~carried ~main:(not carried_only) ~slots:!slots ~memo:!memo ?rt g.Oc_core.gc_prog (List.length g.Oc_core.gc_rels) in
      let oc = open_out_bin out in
      output_string oc text;
      close_out oc;
      if !slots then begin
        let checked = Girprint.program ~source:(Filename.basename file) ~carried ~main:(not carried_only)
          ~slots:false ?rt g.Oc_core.gc_prog (List.length g.Oc_core.gc_rels) in
        let oc = open_out_bin (Filename.remove_extension out ^ ".mli") in
        output_string oc "[@@@warning \"-a\"]\ninclude module type of struct\nlet _ = let module Typecheck = struct\n";
        (* The witness is type-checked only; inline attributes have no meaning
           there, and OCaml reports them outside warning-attribute scopes. *)
        String.split_on_char '\n' checked |> List.iter (fun line ->
          let prefix = "let[@inline never]" in
          let line = if String.starts_with ~prefix line then
            "let" ^ String.sub line (String.length prefix) (String.length line - String.length prefix)
            else line in
          output_string oc line; output_char oc '\n');
        output_string oc "\nend in ()\nend\nval registered : unit\n";
        close_out oc
      end
