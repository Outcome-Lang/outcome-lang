(* olgen FILE.ol OUT.ml [FUEL]: prints the OCaml module of the GIR programs
   the proved generator builds for FILE's program at FUEL (default
   1_000_000): GirGen.gen's tick and GirGen.genc's carried-state step, load
   and dump. Linking OUT.ml registers it with Gir_hook; with
   OL_GEN=1 or OL_GEN=check, GirGen.ir_exec then runs it for that program. *)

open Olc [@@warning "-33"]

let () =
  let file = Sys.argv.(1) and out = Sys.argv.(2) in
  let fuel = if Array.length Sys.argv > 3 then int_of_string Sys.argv.(3) else 1_000_000 in
  let ic = open_in_bin file in
  let src = really_input_string ic (in_channel_length ic) in
  close_in ic;
  let p = Elab.compile ~file src in
  match Oc_core.gen fuel p.Elab.prog with
  | None -> prerr_endline ("olgen: the generator does not cover " ^ file); exit 1
  | Some g ->
      let carried =
        match Oc_core.genc fuel p.Elab.prog with
        | Some k ->
            Some (k.Oc_core.gk_step, k.Oc_core.gk_load, k.Oc_core.gk_dump, List.length k.Oc_core.gk_rels,
                  List.length k.Oc_core.gk_states)
        | None -> None
      in
      let text = Girprint.program ~source:(Filename.basename file) ?carried g.Oc_core.gc_prog (List.length g.Oc_core.gc_rels) in
      let oc = open_out_bin out in
      output_string oc text;
      close_out oc
