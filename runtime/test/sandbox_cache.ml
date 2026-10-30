(* A proof file is trusted outside the sandbox. Inside it, even a forged
   success for this build must not make an invalid program pass. *)

let read path =
  let ic = open_in_bin path in
  Fun.protect ~finally:(fun () -> close_in ic) (fun () -> really_input_string ic (in_channel_length ic))

let write path text =
  let oc = open_out_bin path in
  Fun.protect ~finally:(fun () -> close_out oc) (fun () -> output_string oc text)

let contains s sub =
  let rec go i = i + String.length sub <= String.length s &&
    (String.sub s i (String.length sub) = sub || go (i + 1)) in
  go 0

let valid = {|input request(rid: int, method: str, path: str)
output response(rid: int, status: int, ctype: str, body: str)
key response(rid).
answers request(rid) by response(rid).
response(rid, 200, "text/plain", "ok") :- request(rid, _, _).
|}

let invalid checked = {|input request(rid: int, method: str, path: str)
view two(rid: int, n: int)
two(rid, 1) :- request(rid, _, _).
two(rid, 2) :- request(rid, _, _).
|} ^ (if checked then "checked " else "") ^ "key two(rid).\n"

let () =
  let ol = Sys.argv.(1) in
  let dir = Filename.temp_file "ol_sandbox_cache_" "" in
  Sys.remove dir;
  Unix.mkdir dir 0o700;
  let rec cleanup path =
    if Sys.is_directory path then begin
      Array.iter (fun n -> cleanup (Filename.concat path n)) (Sys.readdir path);
      Unix.rmdir path
    end else Sys.remove path
  in
  Fun.protect ~finally:(fun () -> cleanup dir) (fun () ->
    let file n = Filename.concat dir n in
    let cache n = file (".ol-cache/" ^ n ^ ".proofs") in
    (* Exercise the real CLI, with a deadline so a regression starting a
       server or worker fails the test instead of hanging it. *)
    let run args expected =
      let log = file "cli.log" in
      let fd = Unix.openfile log [ Unix.O_WRONLY; Unix.O_CREAT; Unix.O_TRUNC ] 0o600 in
      let env = Array.of_list (List.filter
        (fun s -> not (List.exists (fun prefix -> String.starts_with ~prefix s)
          [ "OL_NO_CACHE="; "OL_CACHE_TRACE="; "OL_PROOF_WORKERS=" ]))
        (Array.to_list (Unix.environment ())) @ [ "OL_PROOF_WORKERS=1" ]) in
      let pid = Unix.create_process_env ol (Array.of_list (ol :: args)) env Unix.stdin fd fd in
      Unix.close fd;
      let deadline = Unix.gettimeofday () +. 20. in
      let rec wait () =
        match Unix.waitpid [ Unix.WNOHANG ] pid with
        | 0, _ ->
            if Unix.gettimeofday () >= deadline then begin
              Unix.kill pid Sys.sigkill;
              ignore (Unix.waitpid [] pid);
              failwith ("sandbox cache: command did not exit: " ^ String.concat " " args)
            end;
            Unix.sleepf 0.01;
            wait ()
        | _, status -> status
      in
      let status = wait () in
      let output = read log in
      if status <> Unix.WEXITED expected then
        failwith (Printf.sprintf "sandbox cache: expected exit %d from %s:\n%s"
          expected (String.concat " " args) output);
      output
    in
    write (file "valid.ol") valid;
    ignore (run [ "check"; file "valid.ol" ] 0);
    let output = run [ "check"; file "valid.ol" ] 0 in
    if not (contains output "proofs reused from earlier compiles") ||
       contains output "; 0 proofs reused" then
      failwith "ordinary compiles should still reuse proof files";
    let saved = read (cache "valid.ol") in
    let output = run [ "check"; file "valid.ol"; "--sandbox" ] 0 in
    if not (contains output "; 0 proofs reused from earlier compiles") then
      failwith "sandbox reused a supplied proof file";
    if read (cache "valid.ol") <> saved then failwith "sandbox rewrote a supplied proof file";
    Sys.remove (cache "valid.ol");
    ignore (run [ "check"; file "valid.ol"; "--sandbox"; "--fresh" ] 0);
    if Sys.file_exists (cache "valid.ol") then failwith "sandbox wrote a proof file";

    (* A checked key saves its failed obligations. Forge them into successes,
       then require the very same key to be proved. *)
    write (file "invalid.ol") (invalid true);
    ignore (run [ "check"; file "invalid.ol" ] 0);
    let lines = String.split_on_char '\n' (read (cache "invalid.ol")) in
    let forged = match lines with
      | header :: entries ->
          if not (List.exists (fun l -> String.contains l ' ') entries) then
            failwith "fixture did not cache a failed proof";
          String.concat "\n" (header :: List.map (fun l -> List.hd (String.split_on_char ' ' l)) entries)
      | [] -> failwith "missing proof cache header"
    in
    write (cache "invalid.ol") forged;
    write (file "invalid.ol") (invalid false);
    ignore (run [ "check"; file "invalid.ol" ] 0);
    let forged = read (cache "invalid.ol") in
    List.iter (fun (command, args) ->
      let output = run (command :: file "invalid.ol" :: "--sandbox" :: args) 1 in
      if not (contains output "cannot prove key two") then
        failwith ("sandbox failed for the wrong reason:\n" ^ output);
      if read (cache "invalid.ol") <> forged then failwith "sandbox changed the forged proof file")
      [ "check", []; "run", [ "--port"; "0"; "--db"; file "state.sqlite" ];
        "worker", [ "--listen"; "0"; "--workers"; "1" ] ];

    (* Entering the sandbox also drops results already loaded from disk by
       an earlier compile in this process. *)
    let obligation = Oc_core.ans_ob [] [] "request" 0 [] [] in
    if Oc_core.ob_ok obligation then failwith "fixture should have no answer";
    write (cache "memory.ol")
      (Proofcache.header () ^ "\n" ^ Digest.to_hex (Proofcache.key obligation) ^ "\n");
    Proofcache.start ~fresh:false (file "memory.ol");
    if not (Proofcache.holds obligation) then failwith "fixture did not load its forged proof";
    Proofcache.start ~sandbox:true ~fresh:false (file "memory.ol");
    if Proofcache.holds obligation then failwith "sandbox reused an earlier compile's forged proof";
    Proofcache.finish ();
    print_endline "sandbox cache: supplied proofs ignored by check, run and worker; ordinary caching preserved")
