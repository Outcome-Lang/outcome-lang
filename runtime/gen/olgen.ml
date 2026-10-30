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
  let rec split acc rt = function
    | "--rt" :: f :: r -> split acc (Some f) r
    | x :: r -> split (x :: acc) rt r
    | [] -> (List.rev acc, rt)
  in
  let args, rt_file = split [] None args in
  let file = List.nth args 0 and out = List.nth args 1 in
  let fuel = if List.length args > 2 then int_of_string (List.nth args 2) else 1_000_000 in
  let rt =
    Option.map (fun f -> let ic = open_in_bin f in let s = really_input_string ic (in_channel_length ic) in close_in ic; s) rt_file
  in
  let ic = open_in_bin file in
  let src = really_input_string ic (in_channel_length ic) in
  close_in ic;
  let p = Elab.compile ~file src in
  match Oc_core.gen fuel p.Elab.prog with
  | None -> prerr_endline ("olgen: the generator does not cover " ^ file); exit 1
  | Some g ->
      let carried =
        List.filter_map
          (fun k ->
            Option.map
              (fun k ->
                (k.Oc_core.gk_step, k.Oc_core.gk_load, k.Oc_core.gk_dump, List.length k.Oc_core.gk_rels,
                 Girprint.carried_count k.Oc_core.gk_load))
              k)
          [ Oc_core.genc fuel p.Elab.prog; Oc_core.genh_checked fuel p.Elab.prog; Oc_core.genm fuel p.Elab.prog ]
      in
      let text = Girprint.program ~source:(Filename.basename file) ~carried ?rt g.Oc_core.gc_prog (List.length g.Oc_core.gc_rels) in
      let oc = open_out_bin out in
      output_string oc text;
      close_out oc
