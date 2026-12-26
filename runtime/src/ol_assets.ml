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

(* The net port's script, for an ol that came as one file. It goes into a
   directory of this process's own, new under a name nobody can know, and is
   removed at exit: under a fixed name in the shared temporary directory, the
   script there might be one another user had put first. *)
let embedded_olnet =
  lazy
    (let rec fresh tries =
       let name = String.concat "" (List.map (fun c -> Printf.sprintf "%02x" (Char.code c)) (List.of_seq (String.to_seq (Ol_platform.random_bytes 16)))) in
       let dir = Filename.concat (Filename.get_temp_dir_name ()) ("ol-ports-" ^ name) in
       match Unix.mkdir dir 0o700 with
       | () -> dir
       | exception Unix.Unix_error (Unix.EEXIST, _, _) when tries > 0 -> fresh (tries - 1)
     in
     let dir = fresh 10 in
     let path = Filename.concat dir "olnet.py" and pid = Unix.getpid () in
     at_exit (fun () ->
         (* not when a process this one forked ends *)
         if Unix.getpid () = pid then begin
           (try Sys.remove path with Sys_error _ -> ());
           try Unix.rmdir dir with Unix.Unix_error _ -> ()
         end);
     let oc =
       Unix.out_channel_of_descr (Unix.openfile path [ Unix.O_WRONLY; Unix.O_CREAT; Unix.O_EXCL; Unix.O_CLOEXEC ] 0o600)
     in
     set_binary_mode_out oc true;
     Fun.protect ~finally:(fun () -> close_out_noerr oc) (fun () -> output_string oc Olnet_py.text; flush oc);
     path)

let write_embedded_olnet () = Lazy.force embedded_olnet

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
