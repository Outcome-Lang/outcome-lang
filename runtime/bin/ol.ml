(* ol: the outcome-lang compiler and web runtime.

     ol check FILE                    compile and run the verified checker
     ol run FILE [--port N] [--db F.sqlite [--import OLD.state]]
                                      serve FILE over HTTP; state persists in SQLite *)

open Olc

let read_file f =
  let ic = open_in_bin f in
  let s = really_input_string ic (in_channel_length ic) in
  close_in ic;
  s

let compile file =
  try Elab.compile (read_file file)
  with Ast.Error (p, msg) ->
    Printf.eprintf "%s:%s: %s\n" file (Ast.show_pos p) msg;
    exit 1

let summary ?(indent = "") (p : Elab.program) =
  let pr fmt = Printf.printf ("%s" ^^ fmt) indent in
  pr "ok: %d relations, %d rules in %d strata (+%d next rules); verified checker accepted\n"
    (List.length p.Elab.rels) p.Elab.nrules
    (List.length p.Elab.prog.Oc_core.strata)
    (List.length p.Elab.prog.Oc_core.next_rules);
  let show_msgs dir l =
    if l <> [] then
      pr "%s: %s\n" dir
        (String.concat ", "
           (List.map
              (fun (n, ts) ->
                n ^ "("
                ^ String.concat ", "
                    (List.map (function Oc_core.TInt -> "int" | Oc_core.TStr -> "str" | _ -> "bool") ts)
                ^ ")")
              l))
  in
  let peer = if p.Elab.side = "client" then "the server" else "clients" in
  show_msgs ("messages from " ^ peer ^ " (decoded by theories/Protocol.v)") p.Elab.msgs_in;
  show_msgs ("messages to " ^ peer) p.Elab.msgs_out;
  show_msgs "state shared with clients (kept exactly in sync, theories/Replica.v)" p.Elab.shares;
  show_msgs "copies of the server's state" p.Elab.shared;
  if p.Elab.platform <> [] then begin
    pr "proved of the platform's inputs (theories/Platform.v):\n";
    List.iter (fun rp -> pr "       %s\n" (Elab.show_prop rp)) p.Elab.platform
  end;
  if p.Elab.inferred <> [] then begin
    pr "inferred of views, and proved:\n";
    List.iter (fun l -> pr "       %s\n" l) p.Elab.inferred
  end;
  if p.Elab.prop_report <> [] then begin
    pr "proved for every run:\n";
    List.iter
      (fun ((d : Ast.prop_decl), n) ->
        pr "  %-4d %s   (%d rule%s)\n" d.ppos.line d.ptext n (if n = 1 then "" else "s"))
      p.Elab.prop_report
  end;
  if p.Elab.keys_report <> [] then begin
    pr "keys and answers:\n";
    List.iter (fun l -> pr "       %s\n" l) p.Elab.keys_report
  end;
  if p.Elab.next_report <> [] then begin
    pr "proved across ticks (each new state, against the tick that made it):\n";
    List.iter
      (fun ((d : Ast.prop_decl), n) ->
        pr "  %-4d %s   (%d rule%s)\n" d.ppos.line d.ptext n (if n = 1 then "" else "s"))
      p.Elab.next_report
  end

(* The client program a server serves, compiled and checked like the server,
   and checked to agree with it on every message. *)
let client_of file (p : Elab.program) =
  match p.Elab.client_file with
  | None -> None
  | Some (f, pos) ->
      let path = Filename.concat (Filename.dirname file) f in
      if not (Sys.file_exists path) then begin
        Printf.eprintf "%s:%s: no client program at %s\n" file (Ast.show_pos pos) path;
        exit 1
      end;
      let c = compile path in
      let errs, report = Elab.check_pair p c in
      if errs <> [] then begin
        Printf.eprintf "%s:%s: the server and its client do not fit together:\n" file (Ast.show_pos pos);
        List.iter (fun e -> Printf.eprintf "  %s\n" e) errs;
        exit 1
      end;
      Printf.printf "client %s (runs in the browser on ol.js; agrees with the server on every message):\n" path;
      summary ~indent:"  " c;
      List.iter (fun l -> Printf.printf "  %s\n" l) report;
      Some (read_file path)

let () =
  match Array.to_list Sys.argv with
  | _ :: "check" :: file :: _ ->
      let p = compile file in
      summary p;
      ignore (client_of file p)
  | _ :: "run" :: file :: rest ->
      let p = compile file in
      summary p;
      let client = client_of file p in
      let rec opts port db import = function
        | "--port" :: n :: r -> opts (int_of_string n) db import r
        | "--db" :: f :: r -> opts port (Some f) import r
        | "--import" :: f :: r -> opts port db (Some f) r
        | [] -> (port, db, import)
        | x :: _ -> Printf.eprintf "unknown option %s\n" x; exit 2
      in
      let port, db_path, import = opts 8080 None None rest in
      (try Server.serve p ~port ~db_path ~import ~client
       with Ast.Error (pos, msg) ->
         Printf.eprintf "%s:%s: %s\n" file (Ast.show_pos pos) msg;
         exit 1)
  | _ ->
      prerr_endline "usage: ol check FILE | ol run FILE [--port N] [--db FILE.sqlite [--import OLD.state]]";
      exit 2
