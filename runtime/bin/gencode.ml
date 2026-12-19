(* ol gen code FILE OUT.cmxs, and ol run FILE --gen OUT.cmxs.

   [build] prints the GIR programs the proved generator builds for FILE's
   program at the server's fuel (GirGen.gen's tick, GirGen.genc's and
   GirGen.genh_checked's carried-state code: runtime/gen/girprint.ml, with
   runtime/gen/rt.ml pasted in) and compiles them into a plugin with the
   OCaml compiler of the build tree this ol came from (a developer flow: it
   needs that tree and ocamlfind). [load] links a plugin into the running
   server: its top level registers its functions with Gir_hook, each for the
   program it was printed from. With OL_GEN set the server then runs ticks
   through them (Server.gen_mode, GirServer); without, they stay unused. A
   plugin printed from another program is never used for this one
   (Gir_hook compares the programs). *)

let read f = let ic = open_in_bin f in let s = really_input_string ic (in_channel_length ic) in close_in ic; s

(* the build tree's _build/default, from where this ol runs *)
let build_root () =
  match Sys.getenv_opt "OL_BUILD_ROOT" with
  | Some d when d <> "" -> d
  | _ ->
      let exe = try Unix.realpath Sys.executable_name with _ -> Sys.executable_name in
      let base = Filename.dirname (Filename.dirname exe) in
      if Sys.file_exists (Filename.concat (Filename.concat base "gen") "rt.ml") then base
      else
        let rec walk d n =
          let c = Filename.concat d "runtime/_build/default" in
          if Sys.file_exists (Filename.concat (Filename.concat c "gen") "rt.ml") then Some c
          else
            let p = Filename.dirname d in
            if n <= 0 || p = d then None else walk p (n - 1)
        in
        Option.value ~default:base (walk (Filename.dirname exe) 6)

(* every library's compiled interfaces under the build tree *)
let include_dirs root =
  let rec walk acc d =
    match Sys.readdir d with
    | exception Sys_error _ -> acc
    | names ->
        Array.fold_left
          (fun acc n ->
            let p = Filename.concat d n in
            if n = "byte" && Filename.check_suffix d ".objs" then p :: acc
            else if Sys.is_directory p && n <> "_build" then walk acc p
            else acc)
          acc names
  in
  walk [] root

let build ~fuel ~file ~out (p : Elab.program) =
  let prog = p.Elab.prog in
  match Oc_core.gen fuel prog with
  | None -> Printf.eprintf "ol gen code: the generator does not cover %s\n" file; exit 1
  | Some g ->
      let carried =
        List.filter_map
          (Option.map (fun k ->
               (k.Oc_core.gk_step, k.Oc_core.gk_load, k.Oc_core.gk_dump, List.length k.Oc_core.gk_rels,
                Girprint.carried_count k.Oc_core.gk_load)))
          [ Oc_core.genc fuel prog; Oc_core.genh_checked fuel prog; Oc_core.genm fuel prog ]
      in
      let root = build_root () in
      let rt = Filename.concat (Filename.concat root "gen") "rt.ml" in
      if not (Sys.file_exists rt) then begin
        Printf.eprintf "ol gen code: %s not found (set OL_BUILD_ROOT to the runtime's _build/default)\n" rt;
        exit 1
      end;
      let text =
        Girprint.program ~source:(Filename.basename file) ~carried ~rt:(read rt) g.Oc_core.gc_prog
          (List.length g.Oc_core.gc_rels)
      in
      let base = "olgen_" ^ String.map (fun c -> if (c >= 'a' && c <= 'z') || (c >= '0' && c <= '9') then c else '_')
                                 (String.lowercase_ascii (Filename.remove_extension (Filename.basename file))) in
      let make_temp_dir prefix =
        let root = Filename.get_temp_dir_name () in
        let rng = Random.State.make_self_init () in
        let rec loop tries =
          if tries <= 0 then failwith "ol gen code: could not create temporary directory";
          let d = Filename.concat root (Printf.sprintf "%s_%d_%08x" prefix (Unix.getpid ()) (Random.State.bits rng)) in
          try Unix.mkdir d 0o700; d
          with Unix.Unix_error (Unix.EEXIST, _, _) -> loop (tries - 1)
        in
        loop 32
      in
      let rec rm_rf p =
        if Sys.file_exists p then
          if Sys.is_directory p then begin
            Array.iter (fun n -> rm_rf (Filename.concat p n)) (Sys.readdir p);
            try Unix.rmdir p with _ -> ()
          end else
            try Sys.remove p with _ -> ()
      in
      let dir = make_temp_dir base in
      Fun.protect ~finally:(fun () -> rm_rf dir) (fun () ->
        let ml = Filename.concat dir (base ^ ".ml") in
        let oc = open_out_bin ml in
        Fun.protect ~finally:(fun () -> close_out_noerr oc) (fun () -> output_string oc text);
        let incs = String.concat " " (List.map (fun d -> "-I " ^ Filename.quote d) (include_dirs root)) in
        let cmd =
          Printf.sprintf "ocamlfind ocamlopt -package zarith -shared -g -O3 -w -a %s -o %s %s" incs (Filename.quote out)
            (Filename.quote ml)
        in
        if Sys.command cmd <> 0 then begin Printf.eprintf "ol gen code: compiling %s failed\n" ml; exit 1 end);
      Printf.printf "wrote %s (generated code for %s: tick%s); run it with ol run %s --gen %s (and OL_GEN=1)\n" out
        file (if carried = [] then "" else ", carried state") file out

let load path =
  try Dynlink.loadfile path
  with Dynlink.Error e -> Printf.eprintf "--gen %s: %s\n" path (Dynlink.error_message e); exit 2
