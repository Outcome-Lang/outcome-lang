(* Cross-platform runtime asset discovery (web bundles, ports, stdlib).
   Works identically from a Dune build tree, an opam/FHS install prefix
   (bin/ + share/outcome-lang/), a portable release tarball (bin/ + std/ + web/ + ports/),
   or a standalone single binary (using embedded olnet.py as fallback). *)

let exe_dir () =
  let exe =
    try Unix.realpath Sys.executable_name with _ -> Sys.executable_name
  in
  Filename.dirname exe

let walk_up ~max_depth start rel =
  let rec loop d n =
    let candidate = Filename.concat d rel in
    if Sys.file_exists candidate then Some candidate
    else
      let parent = Filename.dirname d in
      if n <= 0 || parent = d then None else loop parent (n - 1)
  in
  loop start max_depth

let first_existing paths =
  List.find_opt Sys.file_exists paths

let find_web_file name =
  let dir = exe_dir () in
  let alt_names = if name = "ol_dom.js" then [ "ol_dom.js"; "ol-dom.js" ] else [ name ] in
  let in_dir d = List.map (Filename.concat d) alt_names in
  let env_candidates =
    match Sys.getenv_opt "OL_WEB_DIR" with
    | Some d when d <> "" -> in_dir d
    | _ -> []
  in
  let fixed =
    env_candidates
    @ in_dir (Filename.concat dir "web")
    @ in_dir (Filename.concat (Filename.dirname dir) (Filename.concat "share" (Filename.concat "outcome-lang" "web")))
    @ in_dir (Filename.concat (Filename.dirname dir) "web")
  in
  match first_existing fixed with
  | Some p -> Some p
  | None -> (
      match walk_up ~max_depth:6 dir (Filename.concat "runtime/_build/default/web" name) with
      | Some p -> Some p
      | None ->
          let src_name = if name = "ol_dom.js" then "ol-dom.js" else name in
          walk_up ~max_depth:6 dir (Filename.concat "runtime/web" src_name))

let find_in_path names =
  let sep = if Sys.win32 then ';' else ':' in
  let dirs =
    match Sys.getenv_opt "PATH" with
    | None -> []
    | Some p -> String.split_on_char sep p
  in
  List.find_map
    (fun name ->
      if
        List.exists
          (fun d -> d <> "" && Sys.file_exists (Filename.concat d name))
          dirs
      then Some name
      else None)
    names

let python_executable () =
  match Sys.getenv_opt "OL_PYTHON" with
  | Some p when p <> "" -> p
  | _ ->
      if Sys.win32 then
        Option.value ~default:"python" (find_in_path [ "python3.exe"; "python.exe"; "py.exe" ])
      else
        Option.value ~default:"python3" (find_in_path [ "python3"; "python" ])

let write_embedded_olnet () =
  let digest = String.sub (Digest.to_hex (Digest.string Olnet_py.text)) 0 12 in
  let tmp_root = Filename.get_temp_dir_name () in
  let dir = Filename.concat tmp_root ("ol-ports-" ^ Olart.version ^ "-" ^ digest) in
  let path = Filename.concat dir "olnet.py" in
  (if not (Sys.file_exists dir) then try Unix.mkdir dir 0o700 with Unix.Unix_error (Unix.EEXIST, _, _) -> ());
  if not (Sys.file_exists path) then begin
    let tmp = path ^ ".tmp." ^ string_of_int (Unix.getpid ()) in
    let oc = open_out_bin tmp in
    Fun.protect ~finally:(fun () -> close_out_noerr oc) (fun () -> output_string oc Olnet_py.text);
    (try Unix.chmod tmp 0o700 with _ -> ());
    (try Unix.rename tmp path with _ ->
       if not (Sys.file_exists path) then (
         let oc2 = open_out_bin path in
         Fun.protect ~finally:(fun () -> close_out_noerr oc2) (fun () -> output_string oc2 Olnet_py.text));
       (try Sys.remove tmp with _ -> ()))
  end;
  path

let olnet_path () =
  let dir = exe_dir () in
  let env_candidates =
    match Sys.getenv_opt "OL_PORTS" with
    | Some d when d <> "" -> [ Filename.concat d "olnet.py" ]
    | _ -> []
  in
  let fixed =
    env_candidates
    @ [
        Filename.concat dir "ports/olnet.py";
        Filename.concat (Filename.dirname dir) "share/outcome-lang/ports/olnet.py";
        Filename.concat (Filename.dirname dir) "ports/olnet.py";
      ]
  in
  match first_existing fixed with
  | Some p -> p
  | None -> (
      match walk_up ~max_depth:6 dir "runtime/ports/olnet.py" with
      | Some p -> p
      | None -> write_embedded_olnet ())
