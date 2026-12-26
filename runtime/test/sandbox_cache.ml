(* A proof file comes with the source tree, so it is believed only when this user's
   ol signed it: a forged success, unsigned or signed with another key, is proved
   again and refused. Inside the sandbox none is read, signed or not. Nothing is
   written through a link left in .ol-cache, and in a sandbox nothing at all. *)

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
  (* this test's own key, for it and the commands it runs *)
  let test_key = String.make 40 'k' in
  Unix.putenv "OL_CACHE_KEY" test_key;
  let signed body = body ^ "mac " ^ Olcrypto.hmac_hex test_key body ^ "\n" in
  let dir = Filename.temp_file "ol_sandbox_cache_" "" in
  Sys.remove dir;
  Unix.mkdir dir 0o700;
  let rec cleanup path =
    if (Unix.lstat path).Unix.st_kind = Unix.S_DIR then begin
      Array.iter (fun n -> cleanup (Filename.concat path n)) (Sys.readdir path);
      Unix.rmdir path
    end else Sys.remove path
  in
  Fun.protect ~finally:(fun () -> cleanup dir) (fun () ->
    let file n = Filename.concat dir n in
    let cache n = file (".ol-cache/" ^ n ^ ".proofs") in
    (* Exercise the real CLI, with a deadline so a regression starting a
       server or worker fails the test instead of hanging it. *)
    let run ?(vars = []) args expected =
      let log = file "cli.log" in
      let fd = Unix.openfile log [ Unix.O_WRONLY; Unix.O_CREAT; Unix.O_TRUNC ] 0o600 in
      let env = Array.of_list (List.filter
        (fun s -> not (List.exists (fun prefix -> String.starts_with ~prefix s)
          ([ "OL_NO_CACHE="; "OL_CACHE_TRACE="; "OL_PROOF_WORKERS=" ] @ List.map (fun (k, _) -> k ^ "=") vars)))
        (Array.to_list (Unix.environment ()))
        @ ("OL_PROOF_WORKERS=1" :: List.filter_map (fun (k, v) -> if v = "" then None else Some (k ^ "=" ^ v)) vars)) in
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
          let entries = List.filter (fun l -> l <> "" && not (String.starts_with ~prefix:"mac " l)) entries in
          if not (List.exists (fun l -> String.contains l ' ') entries) then
            failwith "fixture did not cache a failed proof";
          String.concat "\n" (header :: List.map (fun l -> List.hd (String.split_on_char ' ' l)) entries) ^ "\n"
      | [] -> failwith "missing proof cache header"
    in
    let last_line = match List.find_opt (String.starts_with ~prefix:"mac ") lines with
      | Some l -> l | None -> failwith "a proof file is not signed" in
    write (file "invalid.ol") (invalid false);
    List.iter
      (fun (what, text) ->
        write (cache "invalid.ol") text;
        let output = run [ "check"; file "invalid.ol" ] 1 in
        if not (contains output "cannot prove key two") then failwith (what ^ " was believed:\n" ^ output))
      [ "an unsigned proof file", forged;
        "a proof file with the signature of another", forged ^ last_line ^ "\n";
        "a proof file signed with another key", forged ^ "mac " ^ Olcrypto.hmac_hex (String.make 40 'x') forged ^ "\n";
        "a proof file with a line after its signature",
          (let body = List.hd (String.split_on_char '\n' forged) ^ "\n" in
           signed body ^ String.sub forged (String.length body) (String.length forged - String.length body)) ];
    (* a file that says nothing it should, or nothing at all, is no error either *)
    write (file "valid.ol") valid;
    List.iter
      (fun text -> write (cache "valid.ol") text; ignore (run [ "check"; file "valid.ol" ] 0))
      [ ""; "\n"; "mac "; "ol proof cache"; signed ""; String.make 5000 '\000' ];
    if contains (run [ "check"; file "valid.ol" ] 0) "; 0 proofs reused" then
      failwith "an ordinary compile did not replace a bad proof file";
    (* signed with this user's key, so even a wrong one is believed by an ordinary
       compile (whoever holds the key can sign), and still not in a sandbox *)
    let forged = signed forged in
    write (cache "invalid.ol") forged;
    List.iter (fun (command, args) ->
      let output = run (command :: file "invalid.ol" :: "--sandbox" :: args) 1 in
      if not (contains output "cannot prove key two") then
        failwith ("sandbox failed for the wrong reason:\n" ^ output);
      if read (cache "invalid.ol") <> forged then failwith "sandbox changed the forged proof file")
      [ "check", []; "run", [ "--port"; "0"; "--db"; file "state.sqlite" ];
        "check", [ "--strict"; "--emit-admitted"; file "admitted" ];
        "worker", [ "--listen"; "0"; "--workers"; "1" ] ];
    if Sys.file_exists (file "admitted") then failwith "a refused program was admitted";
    ignore (run [ "check"; file "invalid.ol" ] 0);

    (* the key of a user who set none: made once, outside the tree, readable by no one else *)
    let home = file "home" in
    Unix.mkdir home 0o700;
    let vars = [ "OL_CACHE_KEY", ""; "OL_CACHE_KEY_FILE", ""; "XDG_CONFIG_HOME", home ] in
    ignore (run ~vars [ "check"; file "valid.ol" ] 0);
    let key = Filename.concat home "ol/proofcache.key" in
    let made = read key in
    if String.length made <> 65 then failwith "the key is not 32 bytes in hex";
    if not Sys.win32 && (Unix.stat key).Unix.st_perm <> 0o600 then failwith "others can read the key";
    if contains (run ~vars [ "check"; file "valid.ol" ] 0) "; 0 proofs reused" || read key <> made then
      failwith "the key was not used again";
    (* no key to be had: every proof is checked, and no proof file is written *)
    let vars = [ "OL_CACHE_KEY", "short" ] in
    Sys.remove (cache "valid.ol");
    ignore (run ~vars [ "check"; file "valid.ol" ] 0);
    if Sys.file_exists (cache "valid.ol") then failwith "a proof file was written without a key";

    (* what a tree has in .ol-cache is not written through *)
    if not Sys.win32 then begin
      let victim = file "victim" and costs = file ".ol-cache/valid.ol.costs" in
      write victim "mine";
      let link p = (try Sys.remove p with Sys_error _ -> ()); Unix.symlink victim p in
      List.iter link [ costs; cache "valid.ol"; cache "valid.ol" ^ ".tmp" ];
      ignore (run [ "check"; file "valid.ol"; "--sandbox" ] 0);
      if (Unix.lstat costs).Unix.st_kind <> Unix.S_LNK then failwith "a sandboxed check wrote beside the source";
      if read victim <> "mine" then failwith "a sandboxed check wrote through a link in .ol-cache";
      ignore (run [ "check"; file "valid.ol" ] 0);
      if read victim <> "mine" then failwith "a check wrote through a link in .ol-cache"
    end;

    (* Entering the sandbox also drops results already loaded from disk by
       an earlier compile in this process. *)
    let obligation = Oc_core.ans_ob [] [] "request" 0 [] [] in
    if Oc_core.ob_ok obligation then failwith "fixture should have no answer";
    write (cache "memory.ol") (signed (Proofcache.header () ^ "\n" ^ Digest.to_hex (Proofcache.key obligation) ^ "\n"));
    Proofcache.start ~fresh:false (file "memory.ol");
    if not (Proofcache.holds obligation) then failwith "fixture did not load its forged proof";
    Proofcache.start ~sandbox:true ~fresh:false (file "memory.ol");
    if Proofcache.holds obligation then failwith "sandbox reused an earlier compile's forged proof";
    Proofcache.finish ();
    print_endline "sandbox cache: proof files not signed by this user are ignored, and all of them in a sandbox; ordinary caching preserved")
