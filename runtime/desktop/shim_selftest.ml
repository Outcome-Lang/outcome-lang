(* The natives' self-test: `ol-desktop --selftest`, and runtime/desktop/
   shim_check.ml (the same, without the windows, in `dune test`). Each
   check runs a native round trip with edge values and compares what comes
   back; no window opens, and nothing touches the clipboard, a dialog or a
   notification (their key's path, the ticket table, is checked through the
   event queue as a native pushes it). Exits 0 when every check passes. The
   commands it runs are this program again (--shim-helper), so they behave
   alike on every OS. *)

open Shim

let windows = Sys.os_type = "Win32"

(* ---------- the helper: what the checks run ---------- *)

let helper () =
  let rec after = function "--shim-helper" :: r -> r | _ :: r -> after r | [] -> [] in
  set_binary_mode_out stdout true;
  set_binary_mode_in stdin true;
  (match after (Array.to_list Sys.argv) with
   | [ "emit"; f ] ->
       test_console_utf8 ();
       let ic = open_in_bin f in
       let s = really_input_string ic (in_channel_length ic) in
       close_in ic;
       print_string s
   | [ "cat" ] ->
       let b = Bytes.create 65536 in
       let rec go () =
         let n = input stdin b 0 65536 in
         if n > 0 then (output stdout b 0 n; go ())
       in
       go ()
   | [ "exit"; n ] -> exit (int_of_string n)
   | [ "env" ] -> Array.iter (fun e -> print_string e; print_char '\n') (Unix.environment ())
   | [ "pwd" ] -> print_string (Sys.getcwd ())
   | [ "sleep"; ms ] -> Unix.sleepf (float_of_string ms /. 1000.)
   | [ "size" ] ->
       test_console_utf8 ();
       ignore (input_line stdin);
       let c, r = test_term_size () in
       Printf.printf "SIZE %d %d\n" c r
   | _ -> prerr_endline "shim helper: unknown command"; exit 2);
  flush stdout;
  exit 0

let me = Filename.quote Sys.executable_name
let run args = String.concat " " (me :: "--shim-helper" :: List.map Filename.quote args)

(* ---------- events, as they come ---------- *)

let out : (int, Buffer.t) Hashtbl.t = Hashtbl.create 16
let evs : (int * int, (int * string) Queue.t) Hashtbl.t = Hashtbl.create 16

let pump () =
  List.iter
    (fun (k, h, c, d) ->
      if k = ev_data then begin
        let b = match Hashtbl.find_opt out h with Some b -> b | None -> let b = Buffer.create 256 in Hashtbl.replace out h b; b in
        Buffer.add_string b d
      end
      else
        let q = match Hashtbl.find_opt evs (k, h) with Some q -> q | None -> let q = Queue.create () in Hashtbl.replace evs (k, h) q; q in
        Queue.add (c, d) q)
    (pty_poll ())

let output h = match Hashtbl.find_opt out h with Some b -> Buffer.contents b | None -> ""
let queued k h = match Hashtbl.find_opt evs (k, h) with Some q -> Queue.length q | None -> 0

let wait ?(secs = 30.) what cond =
  let t0 = Unix.gettimeofday () in
  let rec go () =
    pump ();
    if not (cond ()) then
      if Unix.gettimeofday () -. t0 > secs then failwith (Printf.sprintf "timed out (%.0f s) waiting for %s" secs what)
      else (Unix.sleepf 0.005; go ())
  in
  go ()

let wait_event ?secs what k h =
  wait ?secs what (fun () -> queued k h > 0);
  Queue.pop (Hashtbl.find evs (k, h))

let check what b = if not b then failwith what

let show s =
  let s = if String.length s > 600 then String.sub s 0 300 ^ "..." ^ String.sub s (String.length s - 300) 300 else s in
  String.escaped s

(* a terminal's output as text: escape sequences, line ends and spaces
   dropped (Windows' console host draws the screen again rather than passing
   the bytes on, moving the cursor where it likes) *)
let plain s =
  let b = Buffer.create (String.length s) in
  let n = String.length s in
  let rec go i =
    if i < n then
      match s.[i] with
      | '\027' when i + 1 < n && s.[i + 1] = '[' ->
          let rec csi j = if j < n && (s.[j] < '\x40' || s.[j] > '\x7e') then csi (j + 1) else j + 1 in
          go (csi (i + 2))
      | '\027' when i + 1 < n && s.[i + 1] = ']' ->
          let rec osc j =
            if j >= n then j
            else if s.[j] = '\007' then j + 1
            else if s.[j] = '\027' && j + 1 < n && s.[j + 1] = '\\' then j + 2
            else osc (j + 1)
          in
          go (osc (i + 2))
      | '\027' -> go (i + 2)
      | '\r' | '\n' | ' ' -> go (i + 1)
      | c -> Buffer.add_char b c; go (i + 1)
  in
  go 0;
  Buffer.contents b

let contains s sub =
  let n = String.length sub and m = String.length s in
  let rec go i = i + n <= m && (String.sub s i n = sub || go (i + 1)) in
  go 0

(* A terminal's newlines come back as \r\n; macOS's terminal driver can send
   the \r twice (\r\r\n) when a write is split while its buffer is full,
   which a terminal shows the same: every \r before a \n goes. *)
let crlf_to_lf s =
  let b = Buffer.create (String.length s) in
  let n = String.length s in
  let rec only_cr_then_lf j = j < n && (s.[j] = '\n' || (s.[j] = '\r' && only_cr_then_lf (j + 1))) in
  String.iteri (fun i c -> if not (c = '\r' && only_cr_then_lf (i + 1)) then Buffer.add_char b c) s;
  Buffer.contents b

(* ---------- files the checks use ---------- *)

let dir = Filename.concat (Filename.get_temp_dir_name ()) (Printf.sprintf "ol-shim-%d" (Unix.getpid ()))
let file name s =
  let f = Filename.concat dir name in
  let oc = open_out_bin f in
  output_string oc s;
  close_out oc;
  f

let utf8_line = "h\xc3\xa9llo \xe2\x9c\x93 \xf0\x9d\x84\x9e \xc5\x9dtrange"
let pow2 k = Z.shift_left Z.one k

(* ---------- the checks ---------- *)

let exec_wait ?secs ?(input = "") ?(extra = []) ?(cwd = "") what cmd =
  let h = exec_spawn cmd cwd extra input in
  wait_event ?secs what ev_exec h

let pty_wait_exit ?secs what h = fst (wait_event ?secs what ev_exit h)

(* the command line's listener (one per process), and a request to it: the
   client's socket, the connection's number and the line as it came *)
let cli_port = lazy (cli_start ())

let cli_request req =
  let port = Lazy.force cli_port in
  let s = Unix.socket Unix.PF_INET Unix.SOCK_STREAM 0 in
  Unix.connect s (Unix.ADDR_INET (Unix.inet_addr_loopback, port));
  ignore (Unix.write_substring s req 0 (String.length req));
  let conn = ref (-1) in
  wait "the request"
    (fun () ->
      Hashtbl.iter (fun (k, h) q -> if k = ev_cli && not (Queue.is_empty q) then conn := h) evs;
      !conn >= 0);
  let _, line = Queue.pop (Hashtbl.find evs (ev_cli, !conn)) in
  (s, !conn, line)

let checks () =
  [ ( "event queue: 8 threads x 20000 notices and outputs at once, none lost or reordered",
      fun () ->
        let base = 1_000_000 and threads = 8 and per = 20000 in
        let expect = String.concat "" (List.init per (fun i -> string_of_int i ^ ",")) in
        test_burst base threads per;
        let ts = List.init threads Fun.id in
        wait ~secs:60. "every event"
          (fun () ->
            List.for_all (fun t -> queued ev_notice (base + t) >= per) ts
            && List.for_all (fun t -> String.length (output (base + threads + t)) >= String.length expect) ts);
        List.iter
          (fun t ->
            let q = Hashtbl.find evs (ev_notice, base + t) in
            check "a notice too many" (Queue.length q = per);
            List.iteri (fun i (c, _) -> if c <> i then failwith (Printf.sprintf "thread %d: notice %d came as %d" t i c)) (List.of_seq (Queue.to_seq q));
            check (Printf.sprintf "thread %d: its output, joined, is not what it pushed" t) (output (base + threads + t) = expect))
          ts );
    ( "tickets: keys beyond 2^31, 2^53 and 2^63 come back through a native's C int",
      fun () ->
        let keys =
          [ pow2 31; Z.succ (pow2 31); Z.succ (pow2 53); Z.neg (pow2 63); pow2 100; Z.zero; Z.minus_one; Z.of_string "1792996868395" ]
        in
        let path = "C:\\a folder\\" ^ utf8_line in
        List.iter
          (fun k ->
            let t = ticket k in
            check "a ticket that does not fit 30 bits" (t > 0 && t < 1 lsl 30);
            test_push ev_picked 0 path t;
            let c, d = wait_event "folder_picked" ev_picked 0 in
            check "another ticket came back" (c = t);
            check "the path changed" (d = path);
            (match redeem c with
             | Some k' when Z.equal k k' -> ()
             | _ -> failwith ("key " ^ Z.to_string k ^ " did not come back"));
            check "a folder's ticket is used once" (redeem c = None))
          keys;
        let k = pow2 62 in
        let t = ticket k in
        for _ = 1 to 2 do
          test_push ev_notice 0 "" t;
          let c, _ = wait_event "notice_clicked" ev_notice 0 in
          check "a notification's key, clicked again" (Option.map (Z.equal k) (redeem ~keep:true c) = Some true)
        done;
        (* why there are tickets: a tick id through a C int is not itself *)
        test_push ev_notice 0 "" 1792996868395;
        let c, _ = wait_event "a narrowed key" ev_notice 0 in
        check "a native's int is wider than 32 bits: the ticket table is not needed?" (c <> 1792996868395) );
    ( "exec: output captured exactly (UTF-8, a NUL, bytes that are not UTF-8); exit 0",
      fun () ->
        let s = utf8_line ^ "\n\000\xff\xfe end" in
        let code, d = exec_wait "exec" (run [ "emit"; file "bytes" s ]) in
        check (Printf.sprintf "exit code %d" code) (code = 0);
        check ("captured " ^ show d) (d = s) );
    ( "exec: exit codes 3 and 255",
      fun () ->
        List.iter
          (fun n ->
            let code, _ = exec_wait "exec" (run [ "exit"; string_of_int n ]) in
            check (Printf.sprintf "exit %d came back as %d" n code) (code = n))
          [ 3; 255 ] );
    ( "exec: 40 commands started at once all end, each with its own output (the app starts a git status for each worktree)",
      fun () ->
        let jobs = List.init 40 (fun i -> let input = Printf.sprintf "job %d
" i in (input, exec_spawn (run [ "cat" ]) "" [] input)) in
        check "every job has its own handle" (List.length (List.sort_uniq compare (List.map snd jobs)) = 40);
        List.iter
          (fun (input, h) ->
            let code, d = wait_event ~secs:30. "exec" ev_exec h in
            check (Printf.sprintf "exit code %d" code) (code = 0);
            check (Printf.sprintf "%s came back as %s" (show input) (show d)) (d = input))
          jobs );
    ( "exec: 1 MB of UTF-8 input back through cat",
      fun () ->
        let input = String.concat "" (List.init 40_000 (fun i -> Printf.sprintf "%06d %s\n" i utf8_line)) in
        let input = String.sub input 0 (1 lsl 20) in
        let code, d = exec_wait ~input "cat" (run [ "cat" ]) in
        check (Printf.sprintf "exit code %d" code) (code = 0);
        check (Printf.sprintf "%d bytes back of %d" (String.length d) (String.length input)) (d = input) );
    ( "exec: 8 MB of input to a command that reads none: the host lives on",
      fun () ->
        let code, _ = exec_wait ~input:(String.make (8 lsl 20) 'x') "exec" (run [ "exit"; "0" ]) in
        check (Printf.sprintf "exit code %d" code) (code = 0) );
    ( "exec: the 4 MB cap, cut where a character ends",
      fun () ->
        (* a 4-byte character across the cap: cut before it *)
        let s = String.make (exec_max - 2) 'a' ^ "\xf0\x9d\x84\x9e" ^ "tail" in
        let code, d = exec_wait "exec" (run [ "emit"; file "big" s ]) in
        check (Printf.sprintf "exit code %d" code) (code = 0);
        check (Printf.sprintf "the natives kept %d bytes, not %d" (String.length d) exec_max) (String.length d = exec_max);
        let t = exec_text d in
        check (Printf.sprintf "cut at %d, not %d" (String.length t) (exec_max - 2)) (String.length t = exec_max - 2);
        check "not UTF-8 after the cut" (String.is_valid_utf_8 t);
        (* one that ends where a character does is not cut *)
        let s = String.make (exec_max - 3) 'a' ^ "\xe2\x9c\x93" in
        let _, d = exec_wait "exec" (run [ "emit"; file "big2" s ]) in
        check "a whole 4 MB was cut" (exec_text d = s) );
    ( "exec: a folder with a UTF-8 name",
      fun () ->
        let sub = Filename.concat dir ("caf\xc3\xa9 \xe2\x9c\x93") in
        Sys.mkdir sub 0o755;
        let code, d = exec_wait ~cwd:sub "pwd" (run [ "pwd" ]) in
        let norm s =
          let s = if windows then String.lowercase_ascii s else s in
          if String.length s > 1 && (s.[String.length s - 1] = '/' || s.[String.length s - 1] = '\\') then String.sub s 0 (String.length s - 1) else s
        in
        check (Printf.sprintf "exit code %d" code) (code = 0);
        (* macOS's temporary folder is under a link (/var is /private/var) *)
        let real p = if windows then p else try Unix.realpath p with Unix.Unix_error _ -> p in
        check ("ran in " ^ show d) (norm (real d) = norm (real sub)) );
    ( "exec, pty: a command that cannot start; a NUL byte in a command, folder or variable is refused",
      fun () ->
        (match exec_spawn (if windows then "Z:\\no\\such\\program.exe" else "/no/such/program") "" [] "" with
         | h ->
             let code, _ = wait_event "exec" ev_exec h in
             check (Printf.sprintf "exit code %d (127 on POSIX; on Windows the thread that starts it reports -1)" code) (if windows then code = -1 else code = 127)
         | exception Failure _ -> check "Windows refuses at once" windows);
        let refused f = match f () with _ -> false | exception Failure _ -> true in
        check "exec of a NUL command" (refused (fun () -> exec_spawn (run [ "exit"; "0" ] ^ "\000 x") "" [] ""));
        check "exec in a NUL folder" (refused (fun () -> exec_spawn (run [ "exit"; "0" ]) "a\000b" [] ""));
        check "exec with a NUL variable" (refused (fun () -> exec_spawn (run [ "exit"; "0" ]) "" [ "A=b\000c" ] ""));
        check "pty of a NUL command" (refused (fun () -> pty_spawn (run [ "exit"; "0" ] ^ "\000 x") "" [] 80 24)) );
    ( "exec: a job's input is not held open by a job started after it",
      fun () ->
        let input = String.make (2 lsl 20) 'y' in
        let a = exec_spawn (run [ "cat" ]) "" [] input in
        let b = exec_spawn (run [ "sleep"; "4000" ]) "" [] "" in
        let t0 = Unix.gettimeofday () in
        let code, d = wait_event ~secs:10. "the first job" ev_exec a in
        let took = Unix.gettimeofday () -. t0 in
        check (Printf.sprintf "it ended %.1f s later, with the second job" took) (took < 3.0 && queued ev_exec b = 0);
        check "its output" (code = 0 && d = input);
        ignore (wait_event ~secs:10. "the second job" ev_exec b) );
    ( "env: the agent's variables go only when CLAUDECODE is set; a command's own variables win",
      fun () ->
        unsetenv "CLAUDECODE";
        Unix.putenv "NO_COLOR" "1";
        scrub_agent_env ();
        let _, d = exec_wait "env" (run [ "env" ]) in
        let lines s = String.split_on_char '\n' (crlf_to_lf s) in
        check "NO_COLOR went without CLAUDECODE" (List.mem "NO_COLOR=1" (lines d));
        Unix.putenv "CLAUDECODE" "1";
        Unix.putenv "CLAUDE_CODE_SESSION_ID" "x";
        Unix.putenv "GIT_TERMINAL_PROMPT" "0";
        Unix.putenv "TERM" "dumb";
        scrub_agent_env ();
        check "CLAUDECODE is still set in the host" (Sys.getenv_opt "CLAUDECODE" = None);
        let extra = [ "OL_EXEC=5"; "TERM=xterm-256color"; "OL_SHIM_UTF8=" ^ utf8_line ] in
        let _, d = exec_wait ~extra "env" (run [ "env" ]) in
        let ls = lines d in
        let named n = List.filter (fun l -> String.length l > String.length n && String.sub l 0 (String.length n + 1) = n ^ "=") ls in
        let upper n = List.filter (fun l -> String.length l > String.length n && String.uppercase_ascii (String.sub l 0 (String.length n + 1)) = n ^ "=") ls in
        List.iter (fun v -> check (v ^ " reached the command") (named v = [])) [ "CLAUDECODE"; "CLAUDE_CODE_SESSION_ID"; "NO_COLOR"; "GIT_TERMINAL_PROMPT" ];
        check ("TERM: " ^ String.concat " " (upper "TERM")) (upper "TERM" = [ "TERM=xterm-256color" ]);
        check "OL_EXEC" (named "OL_EXEC" = [ "OL_EXEC=5" ]);
        check ("a UTF-8 value: " ^ show (String.concat " " (named "OL_SHIM_UTF8"))) (named "OL_SHIM_UTF8" = [ "OL_SHIM_UTF8=" ^ utf8_line ]) );
    ( "pty: UTF-8 output, exit 0",
      fun () ->
        let s = String.concat "" (List.init 5 (fun i -> Printf.sprintf "%d %s\n" i utf8_line)) in
        let h = pty_spawn (run [ "emit"; file "small" s ]) "" [ "OL_PTY=1" ] 100 30 in
        let code = pty_wait_exit "its exit" h in
        pty_free h;
        check (Printf.sprintf "exit code %d" code) (code = 0);
        let got = output h in
        if windows then check ("it printed " ^ show got) (contains (plain got) (plain s))
        else check ("it printed " ^ show got) (crlf_to_lf got = s) );
    ( "pty: a 4 MB burst of UTF-8 lines",
      fun () ->
        let line i = Printf.sprintf "%07d %s %s\n" i utf8_line (String.make 20 '.') in
        let b = Buffer.create (4 lsl 20) in
        let i = ref 0 in
        while Buffer.length b < 4 lsl 20 do Buffer.add_string b (line !i); incr i done;
        Buffer.add_string b "END-OF-BURST\n";
        let s = Buffer.contents b in
        let h = pty_spawn (run [ "emit"; file "burst" s ]) "" [] 100 30 in
        let code = pty_wait_exit ~secs:120. "its exit" h in
        pty_free h;
        check (Printf.sprintf "exit code %d" code) (code = 0);
        let got = output h in
        if windows then check (Printf.sprintf "the end, in %d bytes" (String.length got)) (contains (plain got) "END-OF-BURST")
        else begin
          let g = crlf_to_lf got in
          (* where it first differs, and what is around it *)
          let n = min (String.length g) (String.length s) in
          let rec first i = if i < n && g.[i] = s.[i] then first (i + 1) else i in
          let i = first 0 in
          let around x = show (String.sub x (max 0 (i - 40)) (min 120 (String.length x - max 0 (i - 40)))) in
          check
            (Printf.sprintf "%d bytes, not the %d it printed; first difference at %d: got %s, printed %s" (String.length g)
               (String.length s) i (around g) (around s))
            (g = s)
        end );
    ( "pty: exit code 3",
      fun () ->
        let h = pty_spawn (run [ "exit"; "3" ]) "" [] 80 24 in
        let code = pty_wait_exit "its exit" h in
        pty_free h;
        check (Printf.sprintf "exit code %d" code) (code = 3) );
    ( "pty: resize; sizes out of range clamped to 1..9999 (0, -7, 100000 cells)",
      fun () ->
        let size_after ?(spawn = (80, 24)) resize =
          let h = pty_spawn (run [ "size" ]) "" [] (fst spawn) (snd spawn) in
          Unix.sleepf 0.3;
          (match resize with Some (c, r) -> pty_resize h c r | None -> ());
          Unix.sleepf 0.3;
          pty_write h "go\r";
          let code = pty_wait_exit "its exit" h in
          pty_free h;
          let p = plain (output h) in
          check
            (Printf.sprintf "exit code %d, having printed %s (resized to %s)" code (show (output h))
               (match resize with Some (c, r) -> Printf.sprintf "%dx%d" c r | None -> "nothing"))
            (code = 0);
          p
        in
        let p = size_after (Some (123, 45)) in
        check ("after a resize to 123x45: " ^ show p) (contains p "SIZE12345");
        let p = size_after ~spawn:(0, -7) (Some (100, 30)) in
        check ("started at 0x-7, then 100x30: " ^ show p) (contains p "SIZE10030");
        let p = size_after (Some (100000, 40)) in
        check ("after a resize to 100000x40 (clamped to 9999x40): " ^ show p) (contains p "SIZE999940");
        let p = size_after (Some (80, 9999)) in
        check ("after a resize to 80x9999: " ^ show p) (contains p "SIZE809999") );
    ( "pty: kill ends it (its exit, the host's pty_stopped); calls on a freed or unknown handle do nothing",
      fun () ->
        let h = pty_spawn (run [ "sleep"; "60000" ]) "" [] 80 24 in
        Unix.sleepf 0.3;
        let t0 = Unix.gettimeofday () in
        pty_kill h;
        let _ = pty_wait_exit ~secs:15. "its exit after a kill" h in
        let took = Unix.gettimeofday () -. t0 in
        check (Printf.sprintf "it ended %.1f s after the kill" took) (took < 10.);
        pty_free h;
        pty_kill h; pty_write h "x"; pty_resize h 80 24; pty_free h;
        (* a live handle, and numbers that are it modulo 2^32: not it *)
        let live = pty_spawn (run [ "sleep"; "2000" ]) "" [] 80 24 in
        List.iter (fun x -> pty_kill x; pty_write x "x"; pty_resize x 1 1; pty_free x)
          [ 0; -1; -live; 4096; (1 lsl 32) + live; (1 lsl 40) + live; max_int; min_int ];
        let code = pty_wait_exit "the live one's exit" live in
        pty_free live;
        check (Printf.sprintf "the live one was touched (exit %d)" code) (code = 0) );
    ( "cli: a request and its answer; processes started while it waits do not hold the connection",
      fun () ->
        let s, conn, line = cli_request ("token\tread\t" ^ utf8_line ^ "\r\n") in
        check ("the request came as " ^ show line) (line = "token\tread\t" ^ utf8_line);
        let j = exec_spawn (run [ "sleep"; "4000" ]) "" [] "" in
        let p = pty_spawn (run [ "sleep"; "4000" ]) "" [] 80 24 in
        (* numbers that are the connection's modulo 2^32 are not it *)
        List.iter (fun x -> cli_reply x "wrong") [ -1; 64; (1 lsl 32) + conn; (1 lsl 40) + conn; max_int; min_int ];
        cli_reply conn ("answer " ^ utf8_line ^ "\n");
        Unix.setsockopt_float s Unix.SO_RCVTIMEO 8.;
        let t0 = Unix.gettimeofday () in
        let b = Buffer.create 64 and chunk = Bytes.create 4096 in
        let rec loop () =
          match Unix.read s chunk 0 4096 with
          | 0 -> ()
          | n -> Buffer.add_subbytes b chunk 0 n; loop ()
          | exception Unix.Unix_error _ -> ()
        in
        loop ();
        Unix.close s;
        let took = Unix.gettimeofday () -. t0 in
        check ("the answer: " ^ show (Buffer.contents b)) (Buffer.contents b = "answer " ^ utf8_line ^ "\n");
        check (Printf.sprintf "the connection ended %.1f s after the answer" took) (took < 2.);
        cli_reply conn "again";
        ignore (wait_event ~secs:10. "the job" ev_exec j);
        ignore (pty_wait_exit ~secs:10. "the terminal" p);
        pty_free p );
    ( "cli: 8 MB answered to a client that has gone does not end the host; one listener only",
      fun () ->
        let s, conn, _ = cli_request "token\tgone\n" in
        Unix.close s;
        Unix.sleepf 0.2;
        cli_reply conn (String.make (8 lsl 20) 'z');
        (match cli_start () with _ -> failwith "a second listener started" | exception Failure _ -> ()) ) ]

let run ?(extra = []) () =
  (try Unix.mkdir dir 0o755 with Unix.Unix_error (Unix.EEXIST, _, _) -> ());
  Printf.printf "ol-desktop natives self-test (%s, %s)\n%!" Sys.os_type Sys.executable_name;
  let failed = ref 0 and passed = ref 0 in
  List.iter
    (fun (name, f) ->
      let t0 = Unix.gettimeofday () in
      match f () with
      | () ->
          incr passed;
          Printf.printf "ok    %s (%.0f ms)\n%!" name ((Unix.gettimeofday () -. t0) *. 1000.)
      | exception e ->
          incr failed;
          Printf.printf "FAIL  %s: %s\n%!" name (match e with Failure m -> m | e -> Printexc.to_string e))
    (* OL_SHIM_ONLY=TEXT: only the checks whose names have TEXT in them *)
    (List.filter
       (fun (name, _) -> match Sys.getenv_opt "OL_SHIM_ONLY" with Some t when t <> "" -> contains name t | _ -> true)
       (checks () @ extra));
  (try Array.iter (fun f -> try Sys.remove (Filename.concat dir f) with Sys_error _ -> ()) (Sys.readdir dir) with Sys_error _ -> ());
  (try Array.iter (fun f -> try Sys.rmdir (Filename.concat dir f) with Sys_error _ -> ()) (Sys.readdir dir); Sys.rmdir dir with Sys_error _ -> ());
  Printf.printf
    "untested here (they would open windows or dialogs, notify, or touch the clipboard): the windows and their pages \
     (wv_create, wv_close, wv_raise, wv_set_html, wv_eval, wv_bind, wv_return, wv_set_title, wv_navigate, wv_window, \
     wv_set_frameless, wv_set_icon, wv_run, wv_quit), wv_notify, wv_pick_folder and clipboard_text (their key's \
     ticket is checked above), open_url\n";
  Printf.printf "%d passed, %d failed\n%!" !passed !failed;
  if !failed = 0 then 0 else 1
