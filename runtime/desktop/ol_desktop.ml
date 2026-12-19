(* ol-desktop: the native host of desktop apps.

     ol build APP.ol APP.olapp       compile and prove the app (in the ol toolchain)
     ol-desktop APP.olapp [--data DIR] [--fresh] [--debug] [--watch]
     ol-desktop APP.olapp --package OUT.exe     the app as a program of its own: this
                                                host as OUT.exe, with the app's icon (on
                                                Windows), and the app beside it as OUT.olapp
     ol-desktop APP.olapp --package OUT.app     a Mac app (a bundle, with its icon)
     ... --host FILE                            package that host (one built for another OS)

   An app is a page drawn from facts (like a client program), compiled and
   proved by `ol build`. This host runs its ticks on the verified core
   (Oc_core.tick, the same extracted code `ol run` uses), natively, and draws
   its page in a window with the OS's web view, through ol-dom.js. Besides the
   page's inputs, it gives the app processes in pseudo-terminals, OS
   notifications and the window (std/desktop.ol lists the relations).

   - pty(id, cmd, cwd) facts say what runs: a process starts when its fact
     appears and is killed when it goes; one that exits is not restarted
     while its fact stays.
   - --render-json FILE exports the current page facts without a window or
     executing effects, for headless DOM/layout checks.
   - What a process prints goes to the page's widgets (olhost.pty in
     oldesk.js) without a tick; the host only reads it for what the app reacts
     to: its title, bell, notification and progress sequences, and whether it
     printed anything not caused by typing (pty_output, at most once a second).
   - Each of those, a process's exit, a click on a notification and a window
     the user closed is one tick.
   - window(id, title) facts say which windows are open (an app without them
     has one). Each window's page is what a tick with viewer(id) derives on
     the state, its own state and outputs dropped; every window's page is
     updated after each tick (state-only page derivations are cached and
     identical pages are not resent), and an event from a page comes with
     its window's viewer fact.
   - The state is saved in the app's data directory after every tick that
     changes it, and checked against the app's proved properties and keys of
     state when it is loaded (a state the app cannot have made, say by an
     older version, is set aside and the app starts from its initial facts).

   Trusted, like the server's I/O: the host gives each tick at most one event
   (the keys Elab.desktop_keys assumes), and one host fact. *)

module C = Oc_core

(* ---------- natives (host_stubs.cpp; pty_stubs.c and cli_stubs.c are
   Ol_shim.Shim's). Their contracts: docs/language.md, "What is trusted", the
   desktop host. ---------- *)

(* windows are named by the app's ids for them *)
external wv_create : int -> bool -> string -> bool -> unit = "ol_wv_create"
external wv_close : int -> unit = "ol_wv_close"
external wv_raise : int -> unit = "ol_wv_raise"
external wv_set_html : int -> string -> unit = "ol_wv_set_html"
external wv_eval : int -> string -> unit = "ol_wv_eval"
external wv_bind : int -> string -> unit = "ol_wv_bind"
external wv_return : int -> string -> int -> string -> unit = "ol_wv_return"
external wv_set_title : int -> string -> unit = "ol_wv_set_title"
external wv_notify : string -> string -> int -> string -> unit = "ol_wv_notify"
external wv_run : unit -> unit = "ol_wv_run"
external wv_host : unit -> unit = "ol_wv_host"
external wv_pick_folder : int -> int -> string -> unit = "ol_wv_pick_folder"
external wv_set_icon : string -> unit = "ol_wv_set_icon"
external wv_set_frameless : bool -> unit = "ol_wv_set_frameless"
external wv_window : int -> string -> unit = "ol_wv_window"
external open_url : string -> unit = "ol_open_url"
external clipboard_text : unit -> string = "ol_clipboard_text"
external reveal_native : string -> bool -> unit = "ol_reveal"
external wv_navigate : int -> string -> unit = "ol_wv_navigate"
external wv_quit : unit -> unit = "ol_wv_quit"
external stamp_icon : string -> string -> bool = "ol_stamp_icon"
external attach_console : unit -> unit = "ol_attach_console"

(* a GUI program (a packaged app on Windows) run in a console prints there *)
let () = attach_console ()

open Ol_shim.Shim

(* `ol-desktop --selftest`: the natives, round trip, without a window
   (Shim_selftest); --shim-helper is what its checks run *)
let () =
  if Array.mem "--shim-helper" Sys.argv then Ol_shim.Shim_selftest.helper ();
  if Array.mem "--selftest" Sys.argv then
    exit
      (Ol_shim.Shim_selftest.run
         ~extra:
           [ ( "stamp_icon on a copy of this program (Windows; elsewhere it says it did not)",
               fun () ->
                 let copy = Filename.concat (Filename.get_temp_dir_name ()) (Printf.sprintf "ol-shim-icon-%d.exe" (Unix.getpid ())) in
                 let ic = open_in_bin Sys.executable_name in
                 let s = really_input_string ic (in_channel_length ic) in
                 close_in ic;
                 let oc = open_out_bin copy in
                 output_string oc s;
                 close_out oc;
                 let png = "\x89PNG\r\n\x1a\n" ^ String.make 64 '\000' in
                 let ok = stamp_icon copy png in
                 (try Sys.remove copy with Sys_error _ -> ());
                 if ok <> (Sys.os_type = "Win32") then failwith (Printf.sprintf "stamp_icon said %b" ok) ) ]
         ())

(* see Shim.agent_vars *)
let () = scrub_agent_env ()

(* An app's ids and keys are any integers; the host keeps those of windows,
   processes, commands and connections as OCaml ints. One that does not fit
   (beyond 2^62) names nothing the host can have: its fact is left out,
   rather than Z.to_int raising in the middle of a tick's effects. *)
let small z = if Z.fits_int z then Some (Z.to_int z) else None

(* ---------- JSON, as much as the page sends ---------- *)

type json = JNull | JBool of bool | JNum of float | JStr of string | JArr of json list | JObj of (string * json) list

exception Bad_json

let utf8 b c =
  if c < 0x80 then Buffer.add_char b (Char.chr c)
  else if c < 0x800 then (
    Buffer.add_char b (Char.chr (0xC0 lor (c lsr 6)));
    Buffer.add_char b (Char.chr (0x80 lor (c land 0x3F))))
  else if c < 0x10000 then (
    Buffer.add_char b (Char.chr (0xE0 lor (c lsr 12)));
    Buffer.add_char b (Char.chr (0x80 lor ((c lsr 6) land 0x3F)));
    Buffer.add_char b (Char.chr (0x80 lor (c land 0x3F))))
  else (
    Buffer.add_char b (Char.chr (0xF0 lor (c lsr 18)));
    Buffer.add_char b (Char.chr (0x80 lor ((c lsr 12) land 0x3F)));
    Buffer.add_char b (Char.chr (0x80 lor ((c lsr 6) land 0x3F)));
    Buffer.add_char b (Char.chr (0x80 lor (c land 0x3F))))

let parse_json (s : string) : json =
  let n = String.length s in
  let i = ref 0 in
  let rec ws () = if !i < n && (s.[!i] = ' ' || s.[!i] = '\n' || s.[!i] = '\r' || s.[!i] = '\t') then (incr i; ws ()) in
  let lit w v = if !i + String.length w <= n && String.sub s !i (String.length w) = w then (i := !i + String.length w; v) else raise Bad_json in
  let hex4 () =
    if !i + 4 > n then raise Bad_json;
    let v = int_of_string ("0x" ^ String.sub s !i 4) in
    i := !i + 4;
    v
  in
  let str () =
    incr i;
    let b = Buffer.create 16 in
    let rec go () =
      if !i >= n then raise Bad_json;
      match s.[!i] with
      | '"' -> incr i
      | '\\' ->
          if !i + 1 >= n then raise Bad_json;
          let c = s.[!i + 1] in
          i := !i + 2;
          (match c with
           | 'n' -> Buffer.add_char b '\n'
           | 't' -> Buffer.add_char b '\t'
           | 'r' -> Buffer.add_char b '\r'
           | 'b' -> Buffer.add_char b '\b'
           | 'f' -> Buffer.add_char b '\012'
           | 'u' ->
               let c = hex4 () in
               if c >= 0xD800 && c < 0xDC00 && !i + 6 <= n && s.[!i] = '\\' && s.[!i + 1] = 'u' then begin
                 i := !i + 2;
                 let lo = hex4 () in
                 utf8 b (0x10000 + ((c - 0xD800) lsl 10) + (lo - 0xDC00))
               end
               else utf8 b c
           | c -> Buffer.add_char b c);
          go ()
      | c ->
          Buffer.add_char b c;
          incr i;
          go ()
    in
    go ();
    Buffer.contents b
  in
  let rec v () =
    ws ();
    if !i >= n then raise Bad_json;
    match s.[!i] with
    | '{' ->
        incr i;
        ws ();
        if !i < n && s.[!i] = '}' then (incr i; JObj [])
        else
          let rec fields acc =
            ws ();
            if !i >= n || s.[!i] <> '"' then raise Bad_json;
            let k = str () in
            ws ();
            if !i >= n || s.[!i] <> ':' then raise Bad_json;
            incr i;
            let x = v () in
            ws ();
            if !i < n && s.[!i] = ',' then (incr i; fields ((k, x) :: acc))
            else if !i < n && s.[!i] = '}' then (incr i; JObj (List.rev ((k, x) :: acc)))
            else raise Bad_json
          in
          fields []
    | '[' ->
        incr i;
        ws ();
        if !i < n && s.[!i] = ']' then (incr i; JArr [])
        else
          let rec items acc =
            let x = v () in
            ws ();
            if !i < n && s.[!i] = ',' then (incr i; items (x :: acc))
            else if !i < n && s.[!i] = ']' then (incr i; JArr (List.rev (x :: acc)))
            else raise Bad_json
          in
          items []
    | '"' -> JStr (str ())
    | 't' -> lit "true" (JBool true)
    | 'f' -> lit "false" (JBool false)
    | 'n' -> lit "null" JNull
    | _ ->
        let start = !i in
        while !i < n && String.contains "+-0123456789.eE" s.[!i] do incr i done;
        (match float_of_string_opt (String.sub s start (!i - start)) with Some f -> JNum f | None -> raise Bad_json)
  in
  v ()

let json_string (s : string) : string =
  let b = Buffer.create (String.length s + 2) in
  Buffer.add_char b '"';
  String.iter
    (fun c ->
      match c with
      | '"' -> Buffer.add_string b "\\\""
      | '\\' -> Buffer.add_string b "\\\\"
      | '\n' -> Buffer.add_string b "\\n"
      | '\r' -> Buffer.add_string b "\\r"
      | '\t' -> Buffer.add_string b "\\t"
      | '<' -> Buffer.add_string b "\\u003c" (* never "</script>" in a page *)
      | c when Char.code c < 0x20 || Char.code c = 0x7f -> Buffer.add_string b (Printf.sprintf "\\u%04x" (Char.code c))
      | c -> Buffer.add_char b c)
    s;
  Buffer.add_char b '"';
  Buffer.contents b

let base64 (s : string) : string =
  let tbl = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/" in
  let n = String.length s in
  let b = Buffer.create ((n + 2) / 3 * 4) in
  let byte i = if i < n then Char.code s.[i] else 0 in
  let i = ref 0 in
  while !i < n do
    let x = (byte !i lsl 16) lor (byte (!i + 1) lsl 8) lor byte (!i + 2) in
    Buffer.add_char b tbl.[(x lsr 18) land 63];
    Buffer.add_char b tbl.[(x lsr 12) land 63];
    Buffer.add_char b (if !i + 1 < n then tbl.[(x lsr 6) land 63] else '=');
    Buffer.add_char b (if !i + 2 < n then tbl.[x land 63] else '=');
    i := !i + 3
  done;
  Buffer.contents b

(* ---------- the app ---------- *)

let read_file f =
  let ic = open_in_bin f in
  let s = really_input_string ic (in_channel_length ic) in
  close_in ic;
  s

(* A file is written whole or not at all, and survives the machine stopping
   (a crash, a power cut) right after: the text goes to a file beside it, is
   flushed to the disk, and only then takes the file's name. Without the flush
   the new name can reach the disk before the text does, and the file comes
   back after a crash at its full size and all zero bytes (seen on Windows).
   On macOS and Linux the directory is flushed too, so the new name stays. *)
let sync_dir d =
  if not Sys.win32 then
    match Unix.openfile d [ Unix.O_RDONLY ] 0 with
    | fd -> (try Unix.fsync fd with Unix.Unix_error _ -> ()); Unix.close fd
    | exception Unix.Unix_error _ -> ()

(* Write [s] to a new exclusive 0o600 temp file in [dir] and fsync it; returns the temp path. *)
let write_synced_temp ?(perms = 0o600) dir label s =
  let tmp, oc = Filename.open_temp_file ~temp_dir:dir ~perms ~mode:[ Open_binary ] ".ol-" ".tmp" in
  match
    output_string oc s;
    flush oc;
    Unix.fsync (Unix.descr_of_out_channel oc)
  with
  | () ->
      close_out oc;
      tmp
  (* a file system that cannot flush (EINVAL): written as before *)
  | exception Unix.Unix_error (Unix.EINVAL, _, _) ->
      close_out oc;
      tmp
  | exception e ->
      close_out_noerr oc;
      (try Sys.remove tmp with Sys_error _ -> ());
      raise (match e with Unix.Unix_error (e, _, _) -> Sys_error (label ^ ": " ^ Unix.error_message e) | e -> e)

(* f written and flushed to the disk via an exclusive temp file; on error it is removed *)
let write_file ?(perms = 0o600) f s =
  let dir = Filename.dirname f in
  let tmp = write_synced_temp ~perms dir f s in
  try
    Sys.rename tmp f;
    sync_dir dir
  with e ->
    (try Sys.remove tmp with Sys_error _ -> ());
    raise e

(* a file whose text is the same as when this run last wrote it is not
   written again (what each terminal printed is saved every minute, mostly
   unchanged): its length and hash as written *)
let written : (string, int * int) Hashtbl.t = Hashtbl.create 16

let write_file_if_changed f s =
  let mark = (String.length s, Hashtbl.hash s) in
  if Hashtbl.find_opt written f <> Some mark || not (Sys.file_exists f) then begin
    write_file f s;
    Hashtbl.replace written f mark
  end

let args = Array.to_list Sys.argv
let flag f = List.mem f args
let rec opt name = function n :: v :: _ when n = name -> Some v | _ :: r -> opt name r | [] -> None

let desktop_help =
  Printf.sprintf
{|ol-desktop %s — Native desktop host for Outcome Lang (.olapp) apps

Usage:
  ol-desktop APP.olapp [OPTIONS]
  ol-desktop APP.olapp --package OUT [PACKAGE OPTIONS]
  ol-desktop APP.olapp cli WORDS... [--json FIELDS...]
  ol-desktop --selftest
  ol-desktop --version | -V
  ol-desktop --help | -h

Options:
  --data DIR              Directory for saved state and runtime data
  --fresh                 Start with a fresh state (ignore saved state)
  --debug                 Enable web view developer tools
  --watch                 Reload when the .olapp bundle changes on disk
  --load-only             Load and validate state, then exit
  --save                  Persist state and exit
  --show REL              Print rows of state relation REL
  --render-json FILE      Render initial page to JSON and exit
  --selftest              Run native PTY/command/event-queue self-tests (headless)

Packaging options (--package OUT):
  --host PATH             Use another OS's ol-desktop host executable
  --wasm                  Pre-compile and bundle Wasm modules alongside the app
  --wasm-incremental      Pre-compile incremental Wasm modules
  --bundle-id ID          macOS CFBundleIdentifier (default dev.outcome-lang.<name>)
  --app-version VER       macOS CFBundleShortVersionString (default %s)
  --min-macos VER         macOS LSMinimumSystemVersion (default 11.0)
|} Olart.version Olart.version

let () =
  match args with
  | [ _; ("--version" | "-V") ] ->
      Printf.printf "ol-desktop %s\n" Olart.version;
      exit 0
  | [ _; ("--help" | "-h") ] ->
      print_string desktop_help;
      exit 0
  | _ -> ()

(* the app: the first argument, or else APP.olapp beside this executable
   (APP its own name), so a packaged app is the host renamed, and its app *)
(* the arguments that are not options; `cli` and what follows are the
   command line's words *)
let positionals =
  let rec values = function
    | ("--data" | "--package" | "--host" | "--show" | "--render-json" | "--bundle-id" | "--app-version" | "--min-macos") :: _ :: r -> values r
    | a :: r when String.length a > 0 && a.[0] = '-' && a <> "-" -> values r
    | a :: r -> a :: values r
    | [] -> []
  in
  values (List.tl args)

let rec split_cli = function "cli" :: words -> ([], Some words) | a :: r -> let b, w = split_cli r in (a :: b, w) | [] -> ([], None)

(* The command line's words are everything after `cli`, as it is: a word that
   starts with a dash is the app's to read (`cli file TITLE --files a b`), not
   an option of the host (they were dropped with the host's own options).
   --json FIELD... stands for the values those fields have in the JSON object
   on the standard input, each a word, the absent ones left out: an agent's
   hook gets its event so, and gives it on with no script between. Such a
   call says nothing and ends well whatever the answer is (cli_quiet): what a
   hook prints goes to the agent, and one that fails interrupts it. *)
let cli_quiet = ref false
let cli_words =
  match snd (split_cli positionals) with
  | None -> None
  | Some _ ->
      let rec after = function "cli" :: r -> r | _ :: r -> after r | [] -> [] in
      let rec split = function "--json" :: fields -> ([], Some fields) | w :: r -> let a, f = split r in (w :: a, f) | [] -> ([], None) in
      Some
        (match split (after (List.tl args)) with
         | words, None -> words
         | words, Some fields ->
             cli_quiet := true;
             set_binary_mode_in stdin true;
             let event = try parse_json (In_channel.input_all stdin) with Bad_json | Sys_error _ -> JNull in
             let word f =
               match event with
               | JObj o -> (
                   match List.assoc_opt f o with
                   | Some (JStr v) when v <> "" -> Some (String.map (fun c -> if c = '\t' || c = '\n' || c = '\r' then ' ' else c) v)
                   | _ -> None)
               | _ -> None
             in
             words @ List.filter_map word fields)

(* `APP cli WORDS...` is only a client of the running app (see the command
   line, below). From one of the app's own terminals (OL_DATA says where the
   running app's data is), or with --data, nothing of the app is needed for
   it: it is answered here, before the app's program is read and its engine
   set up, which was most of the quarter of a second each call took. An
   agent's hooks call it at every start of a session, and again as it works. *)
let () =
  let env k = match Sys.getenv_opt k with Some v when v <> "" -> Some v | _ -> None in
  match (cli_words, match opt "--data" args with Some d -> Some d | None -> env "OL_DATA") with
  | Some words, Some dir -> (
      let name = Filename.remove_extension (Filename.basename Sys.executable_name) in
      let file = Filename.concat dir "cli.json" in
      let conf = try parse_json (read_file file) with Sys_error _ | Bad_json -> JNull in
      let field k = match conf with JObj fs -> List.assoc_opt k fs | _ -> None in
      match (field "port", field "token") with
      | Some (JNum port), Some (JStr token) -> (
          try
            let sock = Unix.socket Unix.PF_INET Unix.SOCK_STREAM 0 in
            Unix.connect sock (Unix.ADDR_INET (Unix.inet_addr_loopback, int_of_float port));
            (* run in one of the app's own terminals: the request says which (@ID) *)
            let words = match env "OL_PTY" with Some id when int_of_string_opt id <> None -> ("@" ^ id) :: words | _ -> words in
            let req = String.concat "\t" (token :: words) ^ "\n" in
            ignore (Unix.write_substring sock req 0 (String.length req));
            let b = Buffer.create 4096 and chunk = Bytes.create 65536 in
            let rec loop () =
              let n = Unix.read sock chunk 0 65536 in
              if n > 0 then (Buffer.add_subbytes b chunk 0 n; loop ())
            in
            (try loop () with Unix.Unix_error _ -> ());
            Unix.close sock;
            let out = Buffer.contents b in
            if !cli_quiet then exit 0;
            print_string out;
            exit (if String.length out >= 6 && String.sub out 0 6 = "error:" then 1 else 0)
          with Unix.Unix_error (e, _, _) ->
            if !cli_quiet then exit 0;
            Printf.eprintf "%s is not running (%s)\n" name (Unix.error_message e);
            exit 1)
      | _ ->
          if !cli_quiet then exit 0;
          Printf.eprintf "%s is not running (no %s)\n" name file;
          exit 1)
  | _ -> ()

let app_file =
  let beside = Filename.remove_extension Sys.executable_name ^ ".olapp" in
  match fst (split_cli positionals) with
  | f :: _ -> f
  | [] when Sys.file_exists beside -> beside
  | [] ->
      prerr_string desktop_help;
      exit 2

let load_app () =
  try Olart.decode_app (read_file app_file) with
  | Sys_error m -> prerr_endline m; exit 1
  | Olart.Bad m -> Printf.eprintf "%s: %s\n" app_file m; exit 1

let app = ref (load_app ())
let () = if not (Array.mem "--package" Sys.argv) then Desktop_engine.configure app_file
let a () = !app.Olart.client

let os =
  if Sys.os_type = "Win32" then "windows"
  else if Sys.file_exists "/System/Library/CoreServices" then "macos"
  else "linux"

let getenv k = match Sys.getenv_opt k with Some v when v <> "" -> Some v | _ -> None

let home =
  match (if os = "windows" then getenv "USERPROFILE" else getenv "HOME") with Some h -> h | None -> Sys.getcwd ()

let on_path exe =
  match getenv "PATH" with
  | None -> false
  | Some p ->
      List.exists
        (fun d -> d <> "" && Sys.file_exists (Filename.concat d exe))
        (String.split_on_char (if os = "windows" then ';' else ':') p)

let shell =
  if os = "windows" then if on_path "pwsh.exe" then "pwsh.exe" else "powershell.exe"
  else match getenv "SHELL" with Some s -> s | None -> "/bin/sh"

let data_dir =
  match opt "--data" args with
  | Some d -> d
  | None ->
      let safe =
        String.map (fun c -> if String.contains "/\\:*?\"<>|" c then '_' else c) !app.Olart.app_name
      in
      let base =
        match os with
        | "windows" -> (match getenv "APPDATA" with Some d -> d | None -> home)
        | "macos" -> Filename.concat home "Library/Application Support"
        | _ -> (match getenv "XDG_DATA_HOME" with Some d -> d | None -> Filename.concat home ".local/share")
      in
      Filename.concat base safe

let rec mkdir_p d =
  if not (Sys.file_exists d) then begin
    mkdir_p (Filename.dirname d);
    try Sys.mkdir d 0o700 with Sys_error _ -> ()
  end

let state_file () = Filename.concat data_dir "state.olstate"

(* ---------- state: saved, and checked when loaded ---------- *)

let state_ok (st : C.db) =
  C.inv_check !app.Olart.state_props [] st
  && List.for_all (fun (r, ks) -> C.key_check st r ks) !app.Olart.state_keys

(* [transient r.]: a relation whose facts are never written to the saved state
   and never read from one (what the app shows but must not leave on the disk:
   decrypted messages, say). Each start has its initial facts. *)
let transient r = List.mem r !app.Olart.transient

(* the state relations, as saved beside the facts: a relation the saved state
   never had starts from the app's initial facts, and so does a transient one,
   which no saved state has *)
let schema_sx () =
  Olart.L
    (List.filter_map
       (fun (d : C.reldecl) ->
         if d.C.rrole = C.State && not (transient d.C.rname) then Some (Olart.decl_sx d) else None)
       (a ()).Olart.prog.C.decls)

(* the facts a save writes *)
let saved_facts (st : C.db) = List.filter (fun ((r, _) : C.fact) -> not (transient r)) st

(* the copy before the saved state: what the file held when a save replaced
   it, at most once a minute (save_state); a start loads it when the saved
   state is missing or cannot be used *)
let prev_file () = state_file () ^ ".prev"

(* A saved state that cannot be used is never written over, as the next save
   would: it takes a name of its own beside it (why, and when: an earlier one
   stays), and if it cannot, the app does not start. *)
let set_aside f why =
  let t = Unix.localtime (Unix.time ()) in
  let stamp =
    Printf.sprintf "%04d%02d%02d-%02d%02d%02d" (t.Unix.tm_year + 1900) (t.Unix.tm_mon + 1) t.Unix.tm_mday
      t.Unix.tm_hour t.Unix.tm_min t.Unix.tm_sec
  in
  let rec free k =
    let p = Printf.sprintf "%s.%s-%s%s" f why stamp (if k = 0 then "" else "-" ^ string_of_int k) in
    if Sys.file_exists p then free (k + 1) else p
  in
  let aside = free 0 in
  match Sys.rename f aside with
  | () -> Printf.printf "saved state set aside as %s\n%!" aside
  | exception Sys_error m ->
      Printf.printf "%s cannot be used and could not be set aside (%s): not starting, so as not to write over it\n%!" f m;
      exit 2

(* a read that fails while another program holds the file is tried again *)
let rec read_state f tries =
  match read_file f with
  | s -> s
  | exception Sys_error _ when tries > 0 -> Unix.sleepf 0.2; read_state f (tries - 1)

(* the saved facts of file f the app can have: of its state relations, well
   typed, and meeting its properties and keys of state; otherwise why not *)
let load_file f : (C.db, string * string) result =
    let decls = (a ()).Olart.prog.C.decls in
    let saved_had =
      ref (fun (d : C.reldecl) facts -> List.exists (fun ((r, _) : C.fact) -> r = d.C.rname) facts)
    in
    (* the state relations as saved, when the file says *)
    let saved_decls = ref None in
    let parsed =
      match Olart.of_string (read_state f 5) with
      | Olart.L [ Olart.A "ol-state-2"; Olart.L schema; Olart.L facts ] ->
          let had = List.filter_map (fun x -> try Some (Olart.sx_decl x) with Olart.Bad _ -> None) schema in
          saved_had := (fun d _ -> List.exists (fun (h : C.reldecl) -> h = d) had);
          saved_decls := Some had;
          Some (Olart.L [ Olart.A "ol-state-1"; Olart.L facts ])
      | x -> Some x
      | exception (Olart.Bad _ | Sys_error _) -> None
    in
    match parsed with
    | Some (Olart.L [ Olart.A "ol-state-1"; Olart.L facts ]) -> (
        let facts = List.filter_map (fun x -> try Some (Olart.sx_fact x) with Olart.Bad _ -> None) facts in
        (* A state relation saved in another shape, which an input reads
           ([input old_r(...) from stored r]): its saved facts are that input's,
           and one tick makes the new state from them (a migration, as ol run --db
           does: docs/language.md, Migrations) *)
        let migrating =
          match !saved_decls with
          | None -> []
          | Some had ->
              List.filter
                (fun (_, r) ->
                  match
                    ( List.find_opt (fun (d : C.reldecl) -> d.C.rname = r && d.C.rrole = C.State) decls,
                      List.find_opt (fun (h : C.reldecl) -> h.C.rname = r) had )
                  with
                  | Some d, Some h -> d <> h
                  | _ -> false)
                !app.Olart.stored
        in
        let old =
          List.concat_map
            (fun (i, r) ->
              List.filter_map (fun ((r', vs) : C.fact) -> if r' = r then Some (i, vs) else None) facts
              |> List.filter (fun f -> C.db_okb decls [ f ]))
            migrating
        in
        let mine =
          List.filter
            (fun ((r, _) as fact) ->
              List.exists (fun (d : C.reldecl) -> d.C.rname = r && d.C.rrole = C.State) decls
              && C.db_okb decls [ fact ])
            facts
        in
        (* a transient relation's facts are not read, even from a state saved
           before the relation was transient: the next save drops them *)
        let dropped = List.length (List.filter (fun ((r, _) : C.fact) -> transient r) mine) in
        if dropped > 0 then Printf.printf "saved state: %d facts of transient relations left out\n%!" dropped;
        let facts = List.filter (fun ((r, _) : C.fact) -> not (transient r)) facts in
        let mine = List.filter (fun ((r, _) : C.fact) -> not (transient r)) mine in
        (* relations new since the state was saved start from their initial facts *)
        let fresh_rels =
          List.filter
            (fun (d : C.reldecl) ->
              d.C.rrole = C.State
              && (transient d.C.rname || not (!saved_had d mine))
              && not (List.exists (fun (_, r) -> r = d.C.rname) migrating))
            decls
        in
        let seeded =
          List.filter
            (fun ((r, _) : C.fact) -> List.exists (fun (d : C.reldecl) -> d.C.rname = r) fresh_rels)
            (a ()).Olart.init
        in
        let st = C.add_facts (mine @ seeded) [] in
        let st =
          if migrating = [] then Some st
          else
            let oldn = C.add_facts old [] in
            if
              not
                (C.inv_check !app.Olart.stored_props oldn oldn
                && List.for_all (fun (r, ks) -> C.key_check oldn r ks) !app.Olart.stored_keys)
            then begin
              Printf.printf "saved state: the facts of %s break what this version says of them (its inputs from stored)\n%!"
                (String.concat ", " (List.map snd migrating));
              None
            end
            else
              let now = C.VInt (Z.of_int (int_of_float (Unix.gettimeofday () *. 1000.))) in
              let declared r = List.exists (fun (d : C.reldecl) -> d.C.rname = r) decls in
              let inputs =
                old
                @ (if declared "tick" then [ ("tick", [ now ]) ] else [])
                @ if declared "now" then [ ("now", [ now; now ]) ] else []
              in
              match Olart.input_error (a ()).Olart.input_contracts (a ()).Olart.input_keys inputs with
              | Some error -> prerr_endline ("migration refused: " ^ error); None
              | None ->
              match C.tick 100_000 (a ()).Olart.prog st (C.add_facts inputs []) with
              | Some (st', _) ->
                  Printf.printf "saved state: migrated %s (%d saved facts read)\n%!"
                    (String.concat ", " (List.map snd migrating)) (List.length old);
                  Some st'
              | None ->
                  Printf.printf "saved state: migrating %s did not reach a fixpoint\n%!" (String.concat ", " (List.map snd migrating));
                  None
        in
        match st with
        | None -> Error ("rejected", "its facts could not be migrated")
        | Some st ->
        if List.length mine < List.length facts - List.length old then
          Printf.printf "saved state: %d facts of relations this version does not have (or of another type) left out\n%!"
            (List.length facts - List.length mine);
        if state_ok st then Ok st
        else Error ("rejected", "it breaks a property or key of this version"))
    | _ -> Error ("unreadable", "it cannot be read")

(* The saved state, else the copy before it, else the app's initial facts.
   A file that cannot be used is set aside first, so the initial facts are
   never saved over one (a crash once left the file all zero bytes, the app
   started afresh, and its next save wrote over everything). *)
let load_state () : C.db =
  let init () = C.add_facts (a ()).Olart.init [] in
  if flag "--fresh" then init ()
  else
    let use f =
      if not (Sys.file_exists f) then None
      else
        match (try load_file f with e -> Error ("unreadable", Printexc.to_string e)) with
        | Ok st -> Some st
        | Error (why, m) ->
            Printf.printf "saved state %s: %s\n%!" f m;
            set_aside f why;
            None
    in
    match use (state_file ()) with
    | Some st -> st
    | None -> (
        match use (prev_file ()) with
        | Some st -> Printf.printf "saved state: loaded the copy before it, %s\n%!" (prev_file ()); st
        | None -> init ())

(* the saved state, only when the app runs: packaging, the command line and
   the self-test do not read (or set aside) the running app's state *)
let state =
  ref (if Array.mem "--package" Sys.argv || Array.mem "--selftest" Sys.argv || Array.mem "cli" Sys.argv then C.add_facts [] [] else load_state ())

(* --load-only: load the saved state (migrating it, or setting it aside, as a
   start would), say how many facts of each state relation it has (and, with
   --show r, the facts of r), and exit: no window, no process, nothing saved
   (unless --save asks for it) *)
let () =
  if flag "--load-only" then begin
    List.iter
      (fun (d : C.reldecl) ->
        if d.C.rrole = C.State then
          let n = List.length (List.filter (fun ((r, _) : C.fact) -> r = d.C.rname) !state) in
          if n > 0 then Printf.printf "%s %d\n" d.C.rname n)
      (a ()).Olart.prog.C.decls;
    (match opt "--show" args with
     | Some show ->
         List.iter
           (fun ((r, _) as f : C.fact) -> if r = show then Printf.printf "  %s\n" (Olart.to_string (Olart.fact_sx f)))
           !state
     | None -> ());
    (* with --save, the loaded state is then written as a save would write it: a
       saved state can be brought to this version (its transient relations
       dropped, its migrations done) without opening the app *)
    if not (flag "--save") then exit 0
  end

(* when the copy before the saved state last took the file *)
let last_prev = ref neg_infinity

(* The state, written as write_file does, flushed before it takes the file's
   name. At most once a minute the file it replaces becomes the copy before
   it (a rename: nothing more is written), and the first save of a run does
   so, keeping the state the run started from. *)
(* A state file saved before a relation was transient still holds its facts,
   and so may the copy before it. The first save of a run takes them out of
   both files, so that the save does not leave them behind as the copy. A file
   that cannot be read is left as it is (a start sets it aside). *)
let scrub_transient f =
  if Sys.file_exists f then
    match Olart.of_string (read_state f 5) with
    | exception (Olart.Bad _ | Sys_error _) -> ()
    | sx ->
        let named x = match x with Olart.L (Olart.S r :: _) -> transient (Olart.intern r) | _ -> false in
        let keep xs = List.filter (fun x -> not (named x)) xs in
        let scrubbed =
          match sx with
          | Olart.L [ (Olart.A "ol-state-2" as tag); Olart.L schema; Olart.L facts ]
            when List.exists named schema || List.exists named facts ->
              Some (Olart.L [ tag; Olart.L (keep schema); Olart.L (keep facts) ])
          | Olart.L [ (Olart.A "ol-state-1" as tag); Olart.L facts ] when List.exists named facts ->
              Some (Olart.L [ tag; Olart.L (keep facts) ])
          | _ -> None
        in
        Option.iter
          (fun sx ->
            let tmp = write_synced_temp ~perms:0o600 data_dir f (Olart.to_string sx) in
            (try Sys.rename tmp f with e -> (try Sys.remove tmp with Sys_error _ -> ()); raise e);
            Printf.printf "saved state: facts of transient relations taken out of %s\n%!" f)
          scrubbed

let scrubbed = ref false

let save_state () =
  try
    mkdir_p data_dir;
    let f = state_file () in
    if (not !scrubbed) && !app.Olart.transient <> [] then begin
      scrubbed := true;
      scrub_transient f;
      scrub_transient (prev_file ())
    end;
    let tmp =
      write_synced_temp ~perms:0o600 data_dir f
        (Olart.to_string (Olart.L [ Olart.A "ol-state-2"; schema_sx (); Olart.L (List.map Olart.fact_sx (saved_facts !state)) ]))
    in
    let t = Unix.gettimeofday () in
    if Sys.file_exists f && t -. !last_prev >= 60. then
      (* between the two renames the file is missing: a start then loads the copy *)
      (try Sys.rename f (prev_file ()); last_prev := t with Sys_error _ -> ());
    (try Sys.rename tmp f with e -> (try Sys.remove tmp with Sys_error _ -> ()); raise e);
    sync_dir data_dir
  with Sys_error m -> Printf.eprintf "could not save the state: %s\n%!" m

let () = if flag "--load-only" then begin save_state (); exit 0 end

(* ---------- processes ---------- *)

type proc = {
  id : int;
  h : int;
  cmd : string;
  cwd : string;
  mutable alive : bool;
  mutable esc : int; (* the output scanner: 0 text, 1 after ESC, 2 in OSC, 3 ESC in OSC *)
  osc : Buffer.t;
  mutable last_input : float;
  mutable last_report : float;
  mutable last_bell : float;
  mutable title_sent : string;
  mutable title_pending : string option;
  mutable title_at : float;
}

let procs : (int, proc) Hashtbl.t = Hashtbl.create 8 (* by app id *)
let by_handle : (int, proc) Hashtbl.t = Hashtbl.create 8
let dying : (int, unit) Hashtbl.t = Hashtbl.create 8 (* killed: free them when they exit *)

(* events for ticks of their own, oldest first *)
let pending : (string * C.value list) Queue.t = Queue.create ()

let vint n = C.VInt (Z.of_int n)

(* Every string the host hands the program is UTF-8 text, as docs/language.md
   promises programs (Platform.text_ok): what a process printed, a file's
   name, a command's output. Bytes that are not (a Latin-1 file in a diff,
   a program printing binary) become U+FFFD. The check is the verified
   core's own (utf8_valid). *)
let utf8_fix s =
  if C.utf8_valid s then s
  else begin
    let b = Buffer.create (String.length s + 16) in
    let n = String.length s in
    let rec go i =
      if i < n then begin
        let d = String.get_utf_8_uchar s i in
        let k = Uchar.utf_decode_length d in
        if Uchar.utf_decode_is_valid d then Buffer.add_string b (String.sub s i k) else Buffer.add_string b "\xef\xbf\xbd";
        go (i + max 1 k)
      end
    in
    go 0;
    let r = Buffer.contents b in
    if C.utf8_valid r then r else String.map (fun c -> if Char.code c < 128 then c else '?') s
  end

let vstr s = C.VStr (utf8_fix s)
let now () = Unix.gettimeofday ()
let trace = Sys.getenv_opt "OL_DESKTOP_TRACE" <> None

(* when the host started, for the trace's timings *)
let boot_time = now ()
let since t = int_of_float ((now () -. t) *. 1000.)

(* Opened from the Finder or the Dock, a Mac app gets the system's PATH only
   (/usr/bin:/bin:/usr/sbin:/sbin), not the one the user's login shell sets
   up (Homebrew, ~/.local/bin): what its terminals run would not be found.
   The login shell's PATH is kept in the data directory: the one kept last
   time is used at once, and the login shell asked again, in the background,
   for the next start. Only the first start waits for it (at most 3 s). *)
let () =
  if os = "macos" && not (Array.mem "--package" Sys.argv) then
    try
      mkdir_p data_dir;
      let file = Filename.concat data_dir "login_path" in
      let kept = try Some (String.trim (read_file file)) with Sys_error _ -> None in
      let null = Unix.openfile "/dev/null" [ Unix.O_RDWR ] 0 in
      let pid =
        Unix.create_process shell
          [| shell; "-l"; "-c"; "printf '%s' \"$PATH\" > \"$1.new\" && mv \"$1.new\" \"$1\""; "ol"; file |]
          null null null
      in
      Unix.close null;
      match kept with
      | Some p when p <> "" ->
          Unix.putenv "PATH" p;
          if trace then Printf.printf "PATH: kept from the last start (the login shell asked again)\n%!"
      | _ ->
          let t = now () in
          let rec wait () =
            match Unix.waitpid [ Unix.WNOHANG ] pid with
            | 0, _ when now () -. t < 3. -> Unix.sleepf 0.01; wait ()
            | 0, _ -> (try Unix.kill pid Sys.sigkill with Unix.Unix_error _ -> ())
            | _ -> ()
          in
          wait ();
          (match String.trim (read_file file) with p when p <> "" -> Unix.putenv "PATH" p | _ -> () | exception Sys_error _ -> ());
          if trace then Printf.printf "PATH: from the login shell, in %d ms\n%!" (since t)
    with Unix.Unix_error _ | Sys_error _ -> ()


(* A packaged app's own folder goes at the end of PATH for what it starts, so
   that `APP cli ...` is found by the app's name from any shell: an agent's
   hook is one command line, run by whichever shell the agent uses, and those
   do not spell an environment variable (OL_APP) the same way. *)
let () =
  let exe = Sys.executable_name in
  if Sys.file_exists (Filename.remove_extension exe ^ ".olapp") && not (Array.mem "--package" Sys.argv) then begin
    let dir = Filename.dirname exe and sep = if os = "windows" then ';' else ':' in
    let path = match Sys.getenv_opt "PATH" with Some p -> p | None -> "" in
    if not (List.mem dir (String.split_on_char sep path)) then
      try Unix.putenv "PATH" (if path = "" then dir else path ^ String.make 1 sep ^ dir) with Unix.Unix_error _ -> ()
  end

(* each terminal's last size, so a restarted process starts at it *)
let sizes : (int, int * int) Hashtbl.t = Hashtbl.create 8

(* ---------- windows ---------- *)

(* shown: the terminals its page says it shows (None: it has not said yet,
   and none is drawn for it till it does, as soon as it has drawn its first
   page); hidden: the page says the window cannot be seen
   (minimized, say); stale: its page was not drawn while it was hidden.
   Only what a window shows is drawn: see flush_terms and render. *)
type win = {
  wid : int;
  mutable wtitle : string;
  mutable primed : bool; (* its page has what was printed *)
  mutable sent : string;
  mutable last_out : C.db option;
  page_cache : Page_cache.t;
  mutable shown : int list option;
  mutable hidden : bool;
  mutable stale : bool;
}

let windows : (int, win) Hashtbl.t = Hashtbl.create 4
let legacy = ref false (* the app has no window facts: one window, 0, titled by window_title *)
let started = ref false (* the windows' loop runs: a new window opens at the mouse *)

(* what each process printed lately, for the windows that open later (a page
   keeps its own copy, for its terminals) *)
let hist_max = 2 * 1024 * 1024
let hist : (int, string Queue.t * int ref) Hashtbl.t = Hashtbl.create 8

(* the processes that printed since their terminal's last snapshot *)
let printed_since_snap : (int, unit) Hashtbl.t = Hashtbl.create 8

let data_js id bytes = Printf.sprintf "olhost._data(%d,\"%s\")" id (base64 bytes)

(* the processes whose output a window's page asked for (olhost.pty.attach):
   (window, process). Output goes to those pages only: an app whose terminals
   are drawn by a terminal program has no use for the bytes in its pages, and
   every chunk of every process was encoded, sent and kept there. *)
let attached : (int * int, unit) Hashtbl.t = Hashtbl.create 8

let page_data id bytes =
  (* When an OL terminal program draws and persists terminals (.term), skip
     duplicating 2 MiB/tab of raw PTY bytes in hist unless a widget attached. *)
  if !app.Olart.terminal = None || Hashtbl.length attached > 0 then begin
    let q, n =
      match Hashtbl.find_opt hist id with
      | Some h -> h
      | None ->
          let h = (Queue.create (), ref 0) in
          Hashtbl.replace hist id h;
          h
    in
    Queue.add bytes q;
    Hashtbl.replace printed_since_snap id ();
    n := !n + String.length bytes;
    while !n > hist_max && Queue.length q > 1 do n := !n - String.length (Queue.pop q) done;
    if Hashtbl.length attached > 0 then begin
      let js = lazy (data_js id bytes) in
      Hashtbl.iter (fun _ w -> if Hashtbl.mem attached (w.wid, id) then wv_eval w.wid (Lazy.force js)) windows
    end
  end

(* What each terminal printed, kept across runs: saved in the data directory
   when the app quits (and every minute), and shown again, above a line,
   when it starts. Its processes start afresh; only what they printed stays. *)
let scroll_dir () = Filename.concat data_dir "scrollback"
let last_scroll_save = ref (Unix.gettimeofday ())

(* a terminal's text as its widget last drew it (olhost.pty.snapshot): what
   is saved, when there is one; otherwise what the process printed, which a
   program that redraws the screen (ConPTY does) makes a jumble of *)
let snapshots : (int, string) Hashtbl.t = Hashtbl.create 8

let maybe_compact () =
  let s = Gc.quick_stat () in
  if s.Gc.heap_words > 6 * 1024 * 1024 && s.Gc.heap_words > s.Gc.live_words * 2 then Gc.compact ()

let save_scrollback () =
  last_scroll_save := Unix.gettimeofday ();
  try
    let d = scroll_dir () in
    mkdir_p d;
    (* Drop in-memory history/snapshots for tabs that are no longer live so
       closed tabs cannot be resurrected back onto disk every minute. *)
    Hashtbl.filter_map_inplace (fun id v -> if Hashtbl.mem procs id then Some v else None) hist;
    Hashtbl.filter_map_inplace (fun id v -> if Hashtbl.mem procs id then Some v else None) snapshots;
    (* A terminal can be loaded lazily. Never remove its .term snapshot merely
       because it has not printed or been selected in this run. Only discard
       files belonging to processes whose tabs have actually gone. *)
    Array.iter
      (fun f ->
        if List.mem (Filename.extension f) [ ".txt"; ".log"; ".term" ] then
          match int_of_string_opt (Filename.remove_extension f) with
          | Some id when not (Hashtbl.mem procs id) ->
              (try Sys.remove (Filename.concat d f) with Sys_error _ -> ())
          | _ -> ())
      (try Sys.readdir d with Sys_error _ -> [||]);
    Hashtbl.iter
      (fun id (q, _) ->
        let has_term = !app.Olart.terminal <> None && Sys.file_exists (Filename.concat d (string_of_int id ^ ".term")) in
        if has_term then begin
          (try Sys.remove (Filename.concat d (string_of_int id ^ ".log")) with Sys_error _ -> ());
          (try Sys.remove (Filename.concat d (string_of_int id ^ ".txt")) with Sys_error _ -> ())
        end else
        match Hashtbl.find_opt snapshots id with
        | Some t ->
            write_file_if_changed (Filename.concat d (string_of_int id ^ ".txt")) t;
            (try Sys.remove (Filename.concat d (string_of_int id ^ ".log")) with Sys_error _ -> ())
        | None ->
            write_file_if_changed (Filename.concat d (string_of_int id ^ ".log")) (String.concat "" (List.of_seq (Queue.to_seq q)));
            (try Sys.remove (Filename.concat d (string_of_int id ^ ".txt")) with Sys_error _ -> ()))
      hist
  with Sys_error m -> Printf.eprintf "could not save the scrollback: %s\n%!" m

(* a terminal's old output (raw: its modes reset, since a program may have
   left the alternate screen on, or the cursor hidden; a snapshot is plain
   lines), a line under it, and enough new lines to scroll it all into the
   scrollback: the new process's first clear of the screen (ConPTY's, a
   TUI's) then leaves it there *)
let restored ~raw s =
  s ^ (if raw then "\027[?1049l\027[0m\027[?25h" else "")
  ^ "\r\n\027[2m\xe2\x94\x80\xe2\x94\x80 what it printed before terminol restarted \xe2\x94\x80\xe2\x94\x80\027[0m"
  ^ String.concat "" (List.init 120 (fun _ -> "\r\n"))

(* what the last command of each pipe id printed, for the pages (olhost.text) *)
let texts : (int, string) Hashtbl.t = Hashtbl.create 8
let text_js id s = Printf.sprintf "olhost._text(%d,\"%s\")" id (base64 s)

(* the pages the terminal program draws, for a window that starts (set below) *)
let prime_terms : (win -> unit) ref = ref (fun _ -> ())

(* a window's page, once it runs: everything printed so far *)
let prime (w : win) =
  if not w.primed then begin
    w.primed <- true;
    if trace then Printf.printf "[%d ms] window %d's page runs\n%!" (since boot_time) w.wid;
    !prime_terms w;
    Hashtbl.iter (fun id s -> wv_eval w.wid (text_js id s)) texts
  end

let load_scrollback () =
  let d = scroll_dir () in
  Array.iter
    (fun f ->
      let ext = Filename.extension f in
      if List.mem ext [ ".txt"; ".log"; ".term" ] then
        match int_of_string_opt (Filename.remove_extension f) with
        | Some id when not (Hashtbl.mem procs id) ->
            (try Sys.remove (Filename.concat d f) with Sys_error _ -> ())
        | Some id when ext = ".txt" ||
            (ext = ".log" && not (Sys.file_exists (Filename.concat d (string_of_int id ^ ".txt")))) ->
            let has_term = !app.Olart.terminal <> None && Sys.file_exists (Filename.concat d (string_of_int id ^ ".term")) in
            if has_term then
              (try Sys.remove (Filename.concat d f) with Sys_error _ -> ())
            else (
              match read_file (Filename.concat d f) with
              | s when s <> "" ->
                  let s = if String.length s > hist_max then String.sub s (String.length s - hist_max) hist_max else s in
                  (* a snapshot is plain lines *)
                  let snap = ext = ".txt" in
                  let s = if snap then String.concat "\r\n" (String.split_on_char '\n' s) else s in
                  let q = Queue.create () in
                  let r = restored ~raw:(not snap) s in
                  Queue.add r q;
                  Hashtbl.replace hist id (q, ref (String.length r))
              | _ -> ()
              | exception Sys_error _ -> ())
        | _ -> ())
    (try Sys.readdir d with Sys_error _ -> [||])

(* when each terminal's process started (the trace's timings) *)
let born : (int, float) Hashtbl.t = Hashtbl.create 8
let first_out : (int, unit) Hashtbl.t = Hashtbl.create 8
let last_size : (int * int) ref = ref (100, 30)

let spawn id cmd asked =
  (* the proc keeps the folder asked for, which reconcile compares *)
  let cwd = if asked = "" || not (Sys.file_exists asked) then home else asked in
  let env =
    [ "OL_PTY=" ^ string_of_int id; "OL_APP=" ^ Sys.executable_name; "OL_DATA=" ^ data_dir; "TERM=xterm-256color"; "COLORTERM=truecolor";
      "TERM_PROGRAM=" ^ !app.Olart.app_name ]
  in
  let cols, rows = match Hashtbl.find_opt sizes id with Some s -> s | None -> !last_size in
  match pty_spawn cmd cwd env cols rows with
  | h ->
      if trace then Printf.printf "[%d ms] started %d as handle %d: %s (in %s)\n%!" (since boot_time) id h cmd cwd;
      Hashtbl.replace born id (now ());

      let p =
        { id; h; cmd; cwd = asked; alive = true; esc = 0; osc = Buffer.create 64; last_input = now (); last_report = 0.;
          last_bell = 0.; title_sent = ""; title_pending = None; title_at = 0. }
      in
      Hashtbl.replace procs id p;
      Hashtbl.replace by_handle h p
  | exception Failure m ->
      page_data id (Printf.sprintf "\r\n\027[31m%s: %s\027[0m\r\n" cmd m);
      let p =
        { id; h = -1; cmd; cwd = asked; alive = false; esc = 0; osc = Buffer.create 1; last_input = 0.; last_report = 0.;
          last_bell = 0.; title_sent = ""; title_pending = None; title_at = 0. }
      in
      Hashtbl.replace procs id p;
      Queue.add ("pty_exit", [ vint id; vint (-1) ]) pending

(* commands run to completion: job handle -> the app's id for it, and
   whether what it prints goes to the pages (pipe) rather than to a tick *)
let jobs : (int, int * bool) Hashtbl.t = Hashtbl.create 8
(* the jobs (by handle) the app started with exec_batch: their ends are
   exec_batch_done facts, all of them waiting in one tick *)
let batched : (int, unit) Hashtbl.t = Hashtbl.create 8

let exec_cmds : (int, string) Hashtbl.t = Hashtbl.create 64
let exec ?(input = "") ?(to_page = false) ?(batch = false) id cmd cwd =
  if trace then Hashtbl.replace exec_cmds id (Printf.sprintf "%s [%s]" (if String.length cmd > 70 then String.sub cmd 0 70 else cmd) (Filename.basename cwd));
  let cwd = if cwd = "" || not (Sys.file_exists cwd) then home else cwd in
  (* git status takes no index lock beside the agents' own git commands *)
  match exec_spawn cmd cwd [ "GIT_OPTIONAL_LOCKS=0"; "GIT_TERMINAL_PROMPT=0"; "OL_EXEC=" ^ string_of_int id ] input with
  | h -> Hashtbl.replace jobs h (id, to_page); if batch then Hashtbl.replace batched h ()
  | exception Failure m ->
      if to_page then Queue.add ("piped", [ vint id; vint (-1) ]) pending
      else Queue.add ((if batch then "exec_batch_done" else "exec_done"), [ vint id; vint (-1); vstr m ]) pending

let kill (p : proc) =
  Hashtbl.remove procs p.id;
  if p.alive then begin
    Hashtbl.add dying p.h ();
    pty_kill p.h
  end

(* drop a closed tab's terminal emulator and free its Wasm store (set below) *)
let drop_vterm : (int -> unit) ref = ref (fun _ -> ())

(* the processes the app's pty facts ask for *)
let reconcile (want : (int * (string * string)) list) =
  let closed = ref false in
  Hashtbl.iter
    (fun id p ->
      match List.assoc_opt id want with
      | Some (cmd, cwd) when cmd = p.cmd && cwd = p.cwd -> ()
      | Some (cmd, cwd) ->
          if trace then Printf.printf "restarting %d: now %s (in %s)\n%!" id cmd cwd;
          kill p
      | None ->
          if trace then Printf.printf "stopping %d: no pty fact\n%!" id;
          kill p; Hashtbl.remove hist id; Hashtbl.remove snapshots id; !drop_vterm id; closed := true)
    (Hashtbl.copy procs);
  if !closed then maybe_compact ();
  List.iter (fun (id, (cmd, cwd)) -> if not (Hashtbl.mem procs id) then spawn id cmd cwd) want

let int_or d s = match int_of_string_opt (String.trim s) with Some n -> n | None -> d

let osc_done (p : proc) =
  let s = Buffer.contents p.osc in
  Buffer.clear p.osc;
  let code, rest =
    match String.index_opt s ';' with
    | Some i -> (String.sub s 0 i, String.sub s (i + 1) (String.length s - i - 1))
    | None -> (s, "")
  in
  match code with
  | "0" | "2" -> p.title_pending <- Some rest
  | "9" when String.length rest >= 2 && String.sub rest 0 2 = "4;" -> (
      match String.split_on_char ';' rest with
      | _ :: st :: pct :: _ -> Queue.add ("pty_progress", [ vint p.id; vint (int_or 0 st); vint (int_or 0 pct) ]) pending
      | [ _; st ] -> Queue.add ("pty_progress", [ vint p.id; vint (int_or 0 st); vint 0 ]) pending
      | _ -> ())
  | "9" -> Queue.add ("pty_notify", [ vint p.id; vstr ""; vstr rest ]) pending
  | "777" -> (
      match String.split_on_char ';' rest with
      | "notify" :: title :: body -> Queue.add ("pty_notify", [ vint p.id; vstr title; vstr (String.concat ";" body) ]) pending
      | _ -> ())
  | _ -> ()

(* what the app reacts to in what a process printed *)
let scan (p : proc) (bytes : string) =
  (* with a terminal program, titles, bells, progress and notifications are
     its outputs (term_tick); here only when output came *)
  if !app.Olart.terminal = None then
  String.iter
    (fun c ->
      match (p.esc, c) with
      | 0, '\027' -> p.esc <- 1
      | 0, '\007' ->
          let t = now () in
          if t -. p.last_bell >= 1.0 then begin
            p.last_bell <- t;
            Queue.add ("pty_bell", [ vint p.id ]) pending
          end
      | 0, _ -> ()
      | 1, ']' -> p.esc <- 2; Buffer.clear p.osc
      | 1, '\027' -> ()
      | 1, _ -> p.esc <- 0
      | 2, '\007' -> p.esc <- 0; osc_done p
      | 2, '\027' -> p.esc <- 3
      | 2, c -> if Buffer.length p.osc < 8192 then Buffer.add_char p.osc c
      | 3, '\\' -> p.esc <- 0; osc_done p
      | _, _ -> p.esc <- 0)
    bytes;
  let t = now () in
  if t -. p.last_input > 0.35 && t -. p.last_report >= 1.0 then begin
    p.last_report <- t;
    Queue.add ("pty_output", [ vint p.id ]) pending
  end

(* titles change often (spinners): at most one a second per process, the latest *)
let flush_titles () =
  let t = now () in
  Hashtbl.iter
    (fun _ (p : proc) ->
      match p.title_pending with
      | Some title when t -. p.title_at >= 1.0 ->
          p.title_pending <- None;
          if title <> p.title_sent then begin
            p.title_sent <- title;
            p.title_at <- t;
            Queue.add ("pty_title", [ vint p.id; vstr title ]) pending
          end
      | _ -> ())
    procs

(* a web page in the system's browser: only http and https *)
(* reveal(rid, path): an absolute path that exists, without control characters *)
let reveal path =
  let absolute = (String.length path > 0 && path.[0] = '/') || (String.length path > 2 && path.[1] = ':') in
  if absolute && (not (String.exists (fun c -> Char.code c < 32) path)) && Sys.file_exists path then
    (* a background run (tests) opens no window of the file manager's: it says so *)
    if Sys.getenv_opt "OL_DESKTOP_BACKGROUND" <> None then Printf.printf "reveal %s\n%!" path
    else reveal_native path (Sys.is_directory path)

let open_web url =
  let low = String.lowercase_ascii url in
  let starts p = String.length low >= String.length p && String.sub low 0 (String.length p) = p in
  if (starts "https://" || starts "http://") && not (String.exists (fun c -> Char.code c < 32) url) then open_url url

(* ---------- the command line ---------- *)

(* `APP cli WORDS...` talks to the running app: the port and a secret token
   are in cli.json in its data directory; a request is the token and the
   words, tab-separated, on one line. "read ID" is answered by the host
   (what a terminal shows); everything else is the app's input
   cli(rid, conn, words), answered by its cli_reply(rid, conn, text). *)
(* the client, run in one of the app's terminals, talks to that app (its data
   directory is OL_DATA there), unless --data says otherwise *)
let cli_file () =
  let dir = match (opt "--data" args, cli_words, getenv "OL_DATA") with None, Some _, Some d -> d | _ -> data_dir in
  Filename.concat dir "cli.json"
let cli_token = ref ""
let cli_answered = ref false

let random_token () = cli_random_hex ()

let const_time_eq a b =
  let la = String.length a and lb = String.length b in
  if la <> lb then false
  else begin
    let diff = ref 0 in
    for i = 0 to la - 1 do
      diff := !diff lor (Char.code (String.unsafe_get a i) lxor Char.code (String.unsafe_get b i))
    done;
    !diff = 0
  end

let start_cli () =
  match cli_start () with
  | port ->
      cli_token := random_token ();
      (try
         mkdir_p data_dir;
         write_file ~perms:0o600 (cli_file ()) (Printf.sprintf "{\"port\":%d,\"token\":\"%s\"}\n" port !cli_token)
       with Sys_error m -> Printf.eprintf "could not write %s: %s\n%!" (cli_file ()) m)
  | exception Failure m -> Printf.eprintf "the command line is off: %s\n%!" m

(* a terminal's output as plain text, roughly (for one never drawn): its
   escape sequences dropped, a carriage return starting its line again; the
   last n lines *)
let plain_tail raw n =
  let lines = ref [] and line = Buffer.create 256 in
  let len = String.length raw in
  let rec go i =
    if i < len then
      match raw.[i] with
      | '\027' when i + 1 < len && raw.[i + 1] = '[' ->
          let rec csi j = if j < len && (raw.[j] < '\x40' || raw.[j] > '\x7e') then csi (j + 1) else j in
          let e = csi (i + 2) in
          (* a move of the cursor (ConPTY draws lines so) ends the line *)
          if e < len && (raw.[e] = 'H' || raw.[e] = 'f') && Buffer.length line > 0 then begin
            lines := Buffer.contents line :: !lines;
            Buffer.clear line
          end;
          go (e + 1)
      | '\027' when i + 1 < len && raw.[i + 1] = ']' ->
          let rec osc j =
            if j >= len then j
            else if raw.[j] = '\007' then j + 1
            else if raw.[j] = '\027' && j + 1 < len && raw.[j + 1] = '\\' then j + 2
            else osc (j + 1)
          in
          go (osc (i + 2))
      | '\027' -> go (i + 2)
      | '\n' -> lines := Buffer.contents line :: !lines; Buffer.clear line; go (i + 1)
      | '\r' when i + 1 < len && raw.[i + 1] = '\n' -> go (i + 1)
      | '\r' -> Buffer.clear line; go (i + 1)
      | c when c < ' ' && c <> '\t' -> go (i + 1)
      | c -> Buffer.add_char line c; go (i + 1)
  in
  go 0;
  if Buffer.length line > 0 then lines := Buffer.contents line :: !lines;
  let rec take k = function x :: r when k > 0 -> x :: take (k - 1) r | _ -> [] in
  let rec drop_blank = function "" :: r -> drop_blank r | l -> l in
  let rec squash = function a :: (b :: _ as r) when a = b -> squash r | a :: r -> a :: squash r | [] -> [] in
  String.concat "\n" (List.rev (take n (drop_blank (squash (List.map String.trim !lines))))) ^ "\n"

(* a request: the token, then the words *)
(* what a terminal drawn by the terminal program shows, its scrollback first
   (set with the terminals, below) *)
let term_text : (int -> string option) ref = ref (fun _ -> None)

let cli_request conn line =
  match String.split_on_char '\t' line with
  | tok :: words when !cli_token <> "" && const_time_eq tok !cli_token -> (
      let own = match words with w :: r when String.length w > 1 && w.[0] = '@' -> r | _ -> words in
      match own with
      | [ "read"; id ] -> (
          match int_of_string_opt id with
          | Some id -> (
              match !term_text id with
              | Some t -> cli_reply conn t
              | None ->
              match Hashtbl.find_opt snapshots id with
              | Some t when not (Hashtbl.mem printed_since_snap id) -> cli_reply conn (t ^ "\n")
              | _ -> (
                  match Hashtbl.find_opt hist id with
                  | Some (q, _) -> cli_reply conn (plain_tail (String.concat "" (List.of_seq (Queue.to_seq q))) 200)
                  | None -> cli_reply conn "error: no such session\n"))
          | None -> cli_reply conn "error: read takes a session's id (terminol cli ls)\n")
      | _ -> Queue.add ("cli", [ vint conn; vstr (String.concat "\t" words) ]) pending)
  | _ -> cli_reply conn "error: wrong token (is this the app's own command line?)\n"

(* the client: send the words, print the answer *)
let run_cli words =
  let conf = try parse_json (read_file (cli_file ())) with Sys_error _ | Bad_json -> JNull in
  let field k = match conf with JObj fs -> List.assoc_opt k fs | _ -> None in
  match (field "port", field "token") with
  | Some (JNum port), Some (JStr token) -> (
      let port = int_of_float port in
          try
            let s = Unix.socket Unix.PF_INET Unix.SOCK_STREAM 0 in
            Unix.connect s (Unix.ADDR_INET (Unix.inet_addr_loopback, port));
            (* run in one of the app's own terminals: the request says which (@ID) *)
            let words = match getenv "OL_PTY" with Some id when int_of_string_opt id <> None -> ("@" ^ id) :: words | _ -> words in
            let req = String.concat "\t" (token :: words) ^ "\n" in
            ignore (Unix.write_substring s req 0 (String.length req));
            let b = Buffer.create 4096 and chunk = Bytes.create 65536 in
            let rec loop () =
              let n = Unix.read s chunk 0 65536 in
              if n > 0 then (Buffer.add_subbytes b chunk 0 n; loop ())
            in
            (try loop () with Unix.Unix_error _ -> ());
            Unix.close s;
            let out = Buffer.contents b in
            if !cli_quiet then exit 0;
            print_string out;
            exit (if String.length out >= 6 && String.sub out 0 6 = "error:" then 1 else 0)
          with Unix.Unix_error (e, _, _) ->
            if !cli_quiet then exit 0;
            Printf.eprintf "%s is not running (%s)\n" !app.Olart.app_name (Unix.error_message e);
            exit 1)
      | _ ->
          if !cli_quiet then exit 0;
          Printf.eprintf "%s is not running (no %s)\n" !app.Olart.app_name (cli_file ());
          exit 1

(* ---------- the page ---------- *)

let replace_all ~sub ~by s =
  let ls = String.length sub in
  let b = Buffer.create (String.length s) in
  let i = ref 0 in
  while !i < String.length s do
    if !i + ls <= String.length s && String.sub s !i ls = sub then (Buffer.add_string b by; i := !i + ls)
    else (Buffer.add_char b s.[!i]; incr i)
  done;
  Buffer.contents b

let page () =
  let script s = "<script>" ^ replace_all ~sub:"</script" ~by:"<\\/script" s ^ "</script>\n" in
  let inputs = "var OL_INPUTS = [" ^ String.concat "," (List.map (fun (n, _) -> json_string n) (a ()).Olart.inputs) ^ "];" in
  let scripts =
    script inputs ^ script Assets.oldesk ^ String.concat "" (List.map (fun (_, c) -> script c) !app.Olart.widgets)
    ^ script Assets.ol_dom
  in
  let shell = !app.Olart.page in
  let lower = String.lowercase_ascii shell in
  let rec find_body i =
    if i < 0 then None else if i + 7 <= String.length lower && String.sub lower i 7 = "</body>" then Some i else find_body (i - 1)
  in
  match find_body (String.length lower - 7) with
  | Some i -> String.sub shell 0 i ^ scripts ^ String.sub shell i (String.length shell - i)
  | None -> shell ^ scripts

(* Windows made in one go get their pages once all of them are made: making
   a window (WebView2's) runs a message loop of its own, in which a page set
   earlier would start and call the app while the next window is being made;
   pages of windows made at start were left blank. *)
let unpaged : int list ref = ref []

(* when the first window was made (its web view started): see holding *)
let window_made = ref 0.

let open_window wid title =
  wv_create wid (flag "--debug") title !started;
  if !window_made = 0. then window_made := Unix.gettimeofday ();
  List.iter (wv_bind wid)
    [ "__ol_tick"; "__ol_pty_input"; "__ol_pty_resize"; "__ol_pty_snapshot"; "__ol_pty_attach"; "__ol_window"; "__ol_open"; "__ol_term" ];
  Hashtbl.replace windows wid
    { wid; wtitle = title; primed = false; sent = ""; last_out = None; page_cache = Page_cache.create (); shown = None; hidden = false; stale = false };
  unpaged := wid :: !unpaged

(* the state is written at most every 2 s (and when the app quits): a save is
   the whole state, tens to hundreds of ms, and busy ticks come many a second *)
let save_dirty = ref false and last_save = ref 0.
let tm_compute = ref 0. and tm_save = ref 0. and tm_pages = ref 0. and tm_spawn = ref 0. and tm_rec = ref 0.
let page_windows () =
  let ws = List.rev !unpaged in
  unpaged := [];
  if ws <> [] then begin
    let html = page () in
    List.iter (fun wid -> if Hashtbl.mem windows wid then wv_set_html wid html) ws
  end

(* ---------- ticks ---------- *)

let page_rels = Page_cache.relations
let declared name = List.mem_assoc name (a ()).Olart.inputs
let fuel = 100_000
let last_rid = ref 0
let booted = ref false
let last_real = ref 0.

let next_rid () =
  let t = int_of_float (now () *. 1000.) in
  last_rid := max t (!last_rid + 1);
  !last_rid

let fact name vs : C.fact = (Olart.intern name, vs)
let rows_of out name = List.filter_map (fun ((r, vs) : C.fact) -> if r = name then Some vs else None) out

(* how far local time is ahead of UTC, in ms (daylight saving included), cached 60s *)
let tz_cache = ref (0., 0)
let tz_offset () =
  let now_t = Unix.time () in
  let cached_t, cached_off = !tz_cache in
  if now_t -. cached_t < 60. && cached_t > 0. then cached_off
  else begin
    let l = fst (Unix.mktime (Unix.localtime now_t)) and g = fst (Unix.mktime (Unix.gmtime now_t)) in
    let off = int_of_float (l -. g) * 1000 in
    tz_cache := (now_t, off);
    off
  end

(* a tick on the given facts (without their tick id), the host's facts, and
   the window it is for *)
(* Ticks run incrementally (IncrState.ist_tick, proved to be tick on the
   state it carries: ist_tick_spec): the carried state is the one built for
   the current program and state, or a new one (a reload, a restored
   state); a page's tick (render) does not commit what it returns. *)
let carried : (Desktop_engine.t * C.prog * C.db) option ref = ref None
(* OL_DESKTOP_FULL=1: full ticks (C.tick), to compare *)
let full_ticks = Sys.getenv_opt "OL_DESKTOP_FULL" = Some "1"

let ist_now () =
  match !carried with
  | Some (i, p, db) when p == (a ()).Olart.prog && db == !state -> i
  | _ ->
      let i = Desktop_engine.create fuel (a ()).Olart.prog !state in
      carried := Some (i, (a ()).Olart.prog, !state);
      i

let compute ~boot ?viewer (given : (string * C.value list) list) =
  let rid = next_rid () in
  let r = vint rid in
  let inputs =
    (if declared "tick" then [ fact "tick" [ r ] ] else [])
    @ (if declared "now" then [ fact "now" [ r; vint rid ] ] else [])
    @ (if declared "host" then [ fact "host" [ r; vstr os; vstr home; vstr shell ] ] else [])
    @ (if declared "tz" then [ fact "tz" [ r; vint (tz_offset ()) ] ] else [])
    @ (if boot && declared "boot" then [ fact "boot" [ r ] ] else [])
    @ (match viewer with Some w when declared "viewer" -> [ fact "viewer" [ r; vint w ] ] | _ -> [])
    @ List.filter_map (fun (n, vs) -> if declared n then Some (fact n (r :: vs)) else None) given
  in
  match Olart.input_error (a ()).Olart.input_contracts (a ()).Olart.input_keys inputs with
  | Some error -> prerr_endline ("tick refused: " ^ error); None
  | None ->
  if full_ticks then
    match C.tick fuel (a ()).Olart.prog !state inputs with
    | Some (st', out) -> Some (ist_now (), st', out)
    | None -> None
  else
    match Desktop_engine.tick (ist_now ()) inputs with
    | Some (((i, _), _), out) -> Some (i, i.Desktop_engine.ist_db, out)
    | None -> None

(* A window's page: what a tick for it derives, its state and outputs dropped;
   with the set_text a tick asked for (sent to every window: only one with
   the field has it). *)
let add_value_json b = function
  | C.VInt z -> Buffer.add_string b (Z.to_string z)
  | C.VStr s -> Buffer.add_string b (json_string s)
  | C.VBool x -> Buffer.add_string b (if x then "true" else "false")
  | _ -> Buffer.add_string b "null"

let render_json ?(set_text = []) out =
  let b = Buffer.create 4096 in
  let rel name rows =
    Buffer.add_string b (json_string name);
    Buffer.add_string b ":[";
    List.iteri
      (fun j vs ->
        if j > 0 then Buffer.add_char b ',';
        Buffer.add_char b '[';
        List.iteri (fun k v -> if k > 0 then Buffer.add_char b ','; add_value_json b v) vs;
        Buffer.add_char b ']')
      rows;
    Buffer.add_char b ']'
  in
  Buffer.add_string b "{\"out\":{";
  List.iter (fun name -> rel name (rows_of out name); Buffer.add_char b ',') page_rels;
  rel "set_text" (List.map (function _ :: r -> r | [] -> []) set_text);
  Buffer.add_string b "}}";
  Buffer.contents b

(* Inspect exactly what the native renderer sends without opening a window,
   starting commands, committing a tick, or saving state. *)
let () =
  match opt "--render-json" args with
  | None -> ()
  | Some path ->
      (match compute ~boot:false ~viewer:0 [] with
       | None -> prerr_endline "render did not reach a fixpoint"; exit 1
       | Some (_, _, out) -> write_file path (render_json out); exit 0)

let check_page_cache = Sys.getenv_opt "OL_DESKTOP_PAGE_CACHE" = Some "check"

(* A window that cannot be seen is not drawn (a text a tick sets is still
   delivered): it is drawn when it shows again (the page says so, __ol_term
   "shown"). OL_DESKTOP_BACKGROUND keeps its off-screen window drawn. *)
let always_drawn = Sys.getenv_opt "OL_DESKTOP_BACKGROUND" <> None

let render ?(set_text = []) (w : win) =
  if w.primed && w.hidden && set_text = [] && not always_drawn then (w.stale <- true; None)
  else if w.primed then
    let raw_out = ref None in
    match Page_cache.resolve ~check:check_page_cache w.page_cache
      ~prog:(a ()).Olart.prog ~state:!state
      ~compute:(fun () ->
        match compute ~boot:false ~viewer:w.wid [] with
        | Some (_, _, o) -> raw_out := Some o; Some o
        | None -> None) with
    | None -> None
    | Some out ->
        (* Fast path: Page_cache hit returned the exact same output list and
           there are no transient set_text commands — skip JSON serialization. *)
        if set_text = [] && (match w.last_out with Some prev -> prev == out | None -> false) then
          w.stale <- false
        else begin
          let page = render_json out in
          (* The cache is the page, never transient commands. Repeated set_text
             commands must still be delivered, without invalidating the page. *)
          w.last_out <- Some out;
          if page <> w.sent || set_text <> [] then begin
            let js = "olhost._result(" ^ (if set_text = [] then page else render_json ~set_text out) ^ ")" in
            w.sent <- page;
            w.stale <- false;
            wv_eval w.wid js
          end
        end;
        !raw_out
  else None

let render_all ?set_text () =
  Hashtbl.fold
    (fun _ w acc -> match render ?set_text w, acc with Some o, None -> Some o | _, a -> a)
    windows None

(* Browser windows: browser(id, url) facts say which are open, at which page
   (a window of the system's web view, not the app's page; the user can go
   elsewhere in it). Their window ids are apart from the app's windows'. *)
let browser_base = 1_000_000_000_000_000
let browsers : (int, string) Hashtbl.t = Hashtbl.create 4

(* A window's or browser's id, as the host keeps it: below 5 * 10^17 in
   magnitude, so that browser_base + id is a browser's (and a closed window
   with an id of browser_base / 2 or more is taken for one); others are left
   out. *)
let window_id z = match small z with Some w when w > - browser_base / 2 && w < browser_base / 2 -> Some w | _ -> None

let reconcile_browsers out =
  let want =
    List.filter_map
      (function
        | [ C.VInt id; C.VStr u ] ->
            let low = String.lowercase_ascii u in
            let starts p = String.length low >= String.length p && String.sub low 0 (String.length p) = p in
            if starts "http://" || starts "https://" then Option.map (fun id -> (id, u)) (window_id id) else None
        | _ -> None)
      (rows_of out "browser")
  in
  List.iter
    (fun (b, u) ->
      match Hashtbl.find_opt browsers b with
      | Some u0 when u0 = u -> ()
      | Some _ -> Hashtbl.replace browsers b u; wv_navigate (browser_base + b) u
      | None ->
          Hashtbl.replace browsers b u;
          wv_create (browser_base + b) (flag "--debug") u false;
          wv_navigate (browser_base + b) u)
    want;
  Hashtbl.iter
    (fun b _ ->
      if not (List.mem_assoc b want) then begin
        wv_close (browser_base + b);
        Hashtbl.remove browsers b
      end)
    (Hashtbl.copy browsers)

(* the windows the app's window facts ask for: new ones first, so the last
   one open is never closed before its successor opens *)
let reconcile_windows out =
  if !legacy then (
    match rows_of out "window_title" with
    | [ C.VStr t ] :: _ -> (
        match Hashtbl.find_opt windows 0 with
        | Some w when w.wtitle <> t -> w.wtitle <- t; wv_set_title 0 t
        | _ -> ())
    | _ -> ())
  else
    let want =
      List.filter_map
        (function [ C.VInt id; C.VStr t ] -> Option.map (fun id -> (id, t)) (window_id id) | _ -> None)
        (rows_of out "window")
    in
    if want <> [] then begin
      List.iter
        (fun (wid, t) ->
          match Hashtbl.find_opt windows wid with
          | Some w -> if w.wtitle <> t then (w.wtitle <- t; wv_set_title wid t)
          | None -> open_window wid t)
        want;
      page_windows ();
      Hashtbl.iter
        (fun wid _ ->
          if not (List.mem_assoc wid want) then begin
            wv_close wid;
            Hashtbl.remove windows wid
          end)
        (Hashtbl.copy windows)
    end

(* one tick on the given facts; then what it asks for, and every window's page *)
let tick ?viewer (given : (string * C.value list) list) =
  let t0 = Unix.gettimeofday () in
  Fun.protect ~finally:(fun () ->
      if trace then begin
        Printf.printf "tick %s: %.1f ms (with the pages)
%!" (String.concat "," (List.map fst given)) ((Unix.gettimeofday () -. t0) *. 1000.);
        Printf.printf "  parts: compute %.1f save %.1f recon %.1f spawn %.1f render %.1f
%!" !tm_compute !tm_save !tm_rec !tm_spawn !tm_pages;
        List.iter (fun (k, args) -> if k = "exec_done" || k = "exec_batch_done" then match args with
          | C.VInt id :: _ :: C.VStr txt :: _ -> let id = Z.to_int id in Printf.printf "  exec %d %dB: %s
%!" id (String.length txt) (try Hashtbl.find exec_cmds id with Not_found -> "?")
          | _ -> ()) given
      end)
  @@ fun () ->
  let tc0 = Unix.gettimeofday () in
  tm_compute := 0.; tm_save := 0.; tm_pages := 0.; tm_spawn := 0.; tm_rec := 0.;
  match (let r = compute ~boot:(not !booted) ?viewer given in tm_compute := (Unix.gettimeofday () -. tc0) *. 1000.; r) with
  | None -> prerr_endline "a tick did not reach a fixpoint within the fuel bound (rolled back)"
  | Some (i, st', out) ->
      booted := true;
      last_real := now ();
      let changed = st' <> !state in
      state := st';
      carried := Some (i, (a ()).Olart.prog, st');
      if changed then save_dirty := true;
      if !save_dirty && now () -. !last_save >= 2.0 then begin
        let ts = Unix.gettimeofday () in
        save_dirty := false; last_save := ts; save_state ();
        tm_save := (Unix.gettimeofday () -. ts) *. 1000.
      end;
      let out_by_rel : (string, C.value list list) Hashtbl.t = Hashtbl.create 16 in
      List.iter
        (fun ((r, vs) : C.fact) ->
          let prev = Option.value ~default:[] (Hashtbl.find_opt out_by_rel r) in
          Hashtbl.replace out_by_rel r (vs :: prev))
        out;
      let rows name =
        match Hashtbl.find_opt out_by_rel name with Some xs -> List.rev xs | None -> []
      in
      let pty_wants_of o =
        List.filter_map
          (function
            | "pty", [ C.VInt id; C.VStr cmd; C.VStr cwd ] -> Option.map (fun id -> (id, (cmd, cwd))) (small id)
            | _ -> None)
          o
      in
      (* Once the UI is running, render from the committed state (!state) first
         and reuse its post-state outputs to reconcile windows, browsers, and
         PTYs immediately — otherwise a newly added tab/window wouldn't spawn
         its process until the next 1-second clock tick.
         On initial boot (!started = false), keep reconcile before window open
         so restored sessions start while WebView2 initializes. *)
      let post_out =
        if !started then begin
          let tp0 = Unix.gettimeofday () in
          let po =
            match render_all ~set_text:(rows "set_text") () with
            | Some _ as po -> po
            | None -> if changed then Option.map (fun (_, _, o) -> o) (compute ~boot:false []) else None
          in
          let live = Option.value ~default:out po in
          reconcile_windows live;
          reconcile_browsers live;
          List.iter (function [ _; C.VInt w ] -> Option.iter wv_raise (window_id w) | _ -> ()) (rows "raise_window");
          tm_pages := (Unix.gettimeofday () -. tp0) *. 1000.;
          po
        end
        else None
      in
      let tr0 = Unix.gettimeofday () in
      reconcile
        (List.filter_map
           (function
             | [ C.VInt id; C.VStr cmd; C.VStr cwd ] -> Option.map (fun id -> (id, (cmd, cwd))) (small id)
             | _ -> None)
           (rows "pty"));
      List.iter
        (function
          | [ _; C.VInt id; C.VStr text ] -> (
              match Option.bind (small id) (Hashtbl.find_opt procs) with
              | Some p when p.alive -> p.last_input <- now (); pty_write p.h text
              | _ -> ())
          | _ -> ())
        (rows "pty_write");
      (match post_out with
       | Some po when changed -> reconcile (pty_wants_of po)
       | _ -> ());
      List.iter
        (function
          | [ _; C.VInt key; C.VStr t; C.VStr body ] -> wv_notify t body (ticket key) !app.Olart.app_name
          | _ -> ())
        (rows "notify");
      tm_rec := (Unix.gettimeofday () -. tr0) *. 1000.;
      let tx0 = Unix.gettimeofday () in
      List.iter
        (function [ _; C.VInt id; C.VStr cmd; C.VStr cwd ] -> Option.iter (fun id -> exec id cmd cwd) (small id) | _ -> ())
        (rows "exec");
      List.iter
        (function
          | [ _; C.VInt id; C.VStr cmd; C.VStr cwd; C.VStr input ] -> Option.iter (fun id -> exec ~input id cmd cwd) (small id)
          | _ -> ())
        (rows "exec_input");
      List.iter
        (function [ _; C.VInt id; C.VStr cmd; C.VStr cwd ] -> Option.iter (fun id -> exec ~batch:true id cmd cwd) (small id) | _ -> ())
        (rows "exec_batch");
      List.iter
        (function
          | [ _; C.VInt id; C.VStr cmd; C.VStr cwd ] -> Option.iter (fun id -> exec ~to_page:true id cmd cwd) (small id)
          | _ -> ())
        (rows "pipe");
      tm_spawn := (Unix.gettimeofday () -. tx0) *. 1000.;
      (* one dialog at a time: the first a tick asks for, over the window it came from *)
      (match rows "pick_folder" with
       | [ _; C.VInt key; C.VStr t ] :: _ ->
           wv_pick_folder (match viewer with Some w -> w | None -> -1) (ticket key) t
       | _ -> ());
      List.iter (function [ _; C.VStr u ] -> open_web u | _ -> ()) (rows "open_url");
      List.iter (function [ _; C.VStr p ] -> reveal p | _ -> ()) (rows "reveal");
      List.iter
        (function
          | [ _; C.VInt conn; C.VStr t ] -> cli_answered := true; Option.iter (fun conn -> cli_reply conn t) (small conn)
          | _ -> ())
        (rows "cli_reply");
      (* files: read to the pages (like a pipe), written from the app *)
      List.iter
        (function
          | [ _; C.VInt id; C.VStr path ] when small id <> None ->
              let id = Z.to_int id in
              (match read_file path with
               | s when String.length s <= 4 * 1024 * 1024 ->
                   Hashtbl.replace texts id s;
                   let js = text_js id s in
                   Hashtbl.iter (fun _ w -> if w.primed then wv_eval w.wid js) windows;
                   Queue.add ("text_read", [ vint id; vint 0 ]) pending
               | _ -> Queue.add ("text_read", [ vint id; vint 2 ]) pending
               | exception Sys_error _ -> Queue.add ("text_read", [ vint id; vint 1 ]) pending)
          | _ -> ())
        (rows "read_text");
      (* a file read for the program itself: its text, when it is UTF-8 text
         (the verified core's own check) of at most 4 MB *)
      List.iter
        (function
          | [ _; C.VInt id; C.VStr path ] -> (
              match read_file path with
              | s when String.length s > 4 * 1024 * 1024 -> Queue.add ("file_read", [ C.VInt id; vint 2; vstr "" ]) pending
              | s when not (C.utf8_valid s) -> Queue.add ("file_read", [ C.VInt id; vint 3; vstr "" ]) pending
              | s -> Queue.add ("file_read", [ C.VInt id; vint 0; vstr s ]) pending
              | exception Sys_error _ -> Queue.add ("file_read", [ C.VInt id; vint 1; vstr "" ]) pending)
          | _ -> ())
        (rows "read_file");
      List.iter
        (function
          | [ _; C.VInt id; C.VStr path; C.VStr text ] -> (
              match mkdir_p (Filename.dirname path); write_file path text with
              | () -> Queue.add ("text_written", [ C.VInt id; vint 0; vstr "" ]) pending
              | exception Sys_error m -> Queue.add ("text_written", [ C.VInt id; vint 1; vstr m ]) pending)
          | _ -> ())
        (rows "write_text");
      if not !started then begin
        reconcile_windows out;
        reconcile_browsers out;
        List.iter (function [ _; C.VInt w ] -> Option.iter wv_raise (window_id w) | _ -> ()) (rows "raise_window");
        let tp0 = Unix.gettimeofday () in
        ignore (render_all ~set_text:(rows "set_text") ());
        tm_pages := (Unix.gettimeofday () -. tp0) *. 1000.
      end

(* ---------- terminals drawn by an OL program ----------

   With [terminal "std/term.ol".], each terminal runs an instance of that
   program (compiled and proved by `ol build`, like the app): what its process
   prints is its input data(rid, bytes), a tick for all that came since the
   last wake, cut where a character ends (inputs are UTF-8); its outputs
   send(rid, bytes) and reply(rid, bytes) go to the process; and the page it
   draws (node, text, attr) is drawn into the elements of the app's page with
   data-term="ID" (olhost._term). Keys, pastes and focus there, and their
   size in cells, are its inputs key, paste, focus and size. *)
(* dirty: its state changed since it was last drawn (only those are drawn
   again: a draw is a tick of the program, and every wake would otherwise
   draw every terminal) *)
type vterm = {
  mutable ist : Desktop_engine.t;
  mutable trid : int;
  tbuf : Buffer.t;
  mutable tail : string;
  mutable drawn : string;
  mutable dirty : bool;
}

let vterms : (int, vterm) Hashtbl.t = Hashtbl.create 8
let () =
  drop_vterm := fun id ->
    (match Hashtbl.find_opt vterms id with
     | Some t -> Desktop_engine.release t.ist; Hashtbl.remove vterms id
     | None -> ());
    Hashtbl.remove sizes id;
    Hashtbl.remove born id;
    Hashtbl.remove first_out id;
    Hashtbl.remove printed_since_snap id;
    Hashtbl.filter_map_inplace (fun (_, pid) v -> if pid = id then None else Some v) attached
let term_fuel = 100_000
let restoring_term = ref false

(* each terminal's state (its screen, scrollback and modes), kept across
   runs: scroll_dir/ID.term, with the program's declarations, so a state the
   terminal program no longer has the shape of is not loaded *)
let term_file id = Filename.concat (scroll_dir ()) (string_of_int id ^ ".term")

(* the shapes of its state relations: a saved state is loaded only when it has them *)
let term_state_decls (tp : Olart.t) = List.filter (fun (d : C.reldecl) -> d.C.rrole = C.State) tp.Olart.prog.C.decls

let save_terms () =
  match !app.Olart.terminal with
  | None -> ()
  | Some tp ->
      Hashtbl.iter
        (fun id (t : vterm) ->
          if Hashtbl.mem procs id then try
            mkdir_p (scroll_dir ());
            write_file_if_changed (term_file id)
              (Olart.to_string
                 (Olart.L
                    [ Olart.A "ol-term-1"; Olart.L (List.map Olart.decl_sx (term_state_decls tp));
                      Olart.L (List.map Olart.fact_sx t.ist.Desktop_engine.ist_db) ]));
            (try Sys.remove (Filename.concat (scroll_dir ()) (string_of_int id ^ ".log")) with Sys_error _ -> ());
            (try Sys.remove (Filename.concat (scroll_dir ()) (string_of_int id ^ ".txt")) with Sys_error _ -> ())
          with Sys_error m -> Printf.eprintf "could not save a terminal: %s\n%!" m)
        vterms

(* A saved state loads when each of its state relations is one the program
   still has, of the same shape; relations the program has gained since start
   from their initial facts (as the app's own state does). *)
let load_term (tp : Olart.t) id =
  match Olart.of_string (read_file (term_file id)) with
  | Olart.L [ Olart.A "ol-term-1"; Olart.L decls; Olart.L facts ] ->
      let had = List.filter (fun (d : C.reldecl) -> d.C.rrole = C.State) (List.map Olart.sx_decl decls) in
      let now_ = term_state_decls tp in
      if had <> [] && List.for_all (fun d -> List.mem d now_) had then begin
        let gained = List.filter (fun (d : C.reldecl) -> not (List.mem d had)) now_ in
        let seeded = List.filter (fun ((r, _) : C.fact) -> List.exists (fun (d : C.reldecl) -> d.C.rname = r) gained) tp.Olart.init in
        let decoded = List.map Olart.sx_fact facts in
        let is_state_fact (r, _) = List.exists (fun (d : C.reldecl) -> d.C.rname = r) had in
        let valid = List.filter (fun f -> is_state_fact f && C.db_okb tp.Olart.prog.C.decls [ f ]) decoded in
        Some (C.add_facts (valid @ seeded) [])
      end
      else None
  | _ -> None
  | exception (Sys_error _ | Olart.Bad _) -> None

(* its rows as text: sb(n, text, _) then row(y, text, _), in order, without
   the placeholders after wide characters, white space at their ends dropped *)
let () =
  term_text :=
    fun id ->
      match Hashtbl.find_opt vterms id with
      | None -> None
      | Some t ->
          let pad = "\xe2\x80\x8b" in
          let strip s =
            let b = Buffer.create (String.length s) in
            let n = String.length s in
            let i = ref 0 in
            while !i < n do
              if !i + 3 <= n && String.sub s !i 3 = pad then i := !i + 3 else (Buffer.add_char b s.[!i]; incr i)
            done;
            let s = Buffer.contents b in
            let e = ref (String.length s) in
            while !e > 0 && s.[!e - 1] = ' ' do decr e done;
            String.sub s 0 !e
          in
          let lines rel =
            List.sort compare
              (List.filter_map
                 (fun ((r, vs) : C.fact) ->
                   match vs with
                   | [ C.VInt k; C.VStr text; _ ] when r = rel -> Some (Z.to_int k, strip text)
                   | _ -> None)
                 t.ist.Desktop_engine.ist_db)
          in
          let all = List.map snd (lines "sb" @ lines "row") in
          let rec drop_blank = function "" :: r -> drop_blank r | l -> l in
          Some (String.concat "\n" (List.rev (drop_blank (List.rev all))) ^ "\n")

let term_declared name = match !app.Olart.terminal with Some tp -> List.mem_assoc name tp.Olart.inputs | None -> false

(* one tick of a terminal's program; what it sends goes to its process *)
let term_tick id (t : vterm) (given : (string * C.value list) list) =
  t.trid <- t.trid + 1;
  let r = vint t.trid in
  let facts = List.filter_map (fun (n, vs) -> if term_declared n then Some (fact n (r :: vs)) else None) given in
  let tp = Option.get !app.Olart.terminal in
  match Olart.input_error tp.Olart.input_contracts tp.Olart.input_keys facts with
  | Some error -> prerr_endline ("terminal tick refused: " ^ error)
  | None ->
  match Desktop_engine.tick t.ist facts with
  | None -> prerr_endline "a terminal's tick did not reach a fixpoint within the fuel bound (rolled back)"
  | Some (((i, _), _), out) ->
      if i.Desktop_engine.ist_db != t.ist.Desktop_engine.ist_db then t.dirty <- true;
      t.ist <- i;
      (* what the program in it asked for: a title (the latest, at most one a
         second: flush_titles), the bell (at most one a second), progress and
         notifications, as the app's inputs *)
      (match if !restoring_term then None else Hashtbl.find_opt procs id with
       | Some p ->
           List.iter (function [ _; C.VStr title ] -> p.title_pending <- Some title | _ -> ()) (rows_of out "title");
           if rows_of out "bell" <> [] then begin
             let t = now () in
             if t -. p.last_bell >= 1.0 then begin
               p.last_bell <- t;
               Queue.add ("pty_bell", [ vint id ]) pending
             end
           end;
           List.iter
             (function [ _; st; pct ] -> Queue.add ("pty_progress", [ vint id; st; pct ]) pending | _ -> ())
             (rows_of out "progress");
           List.iter
             (function [ _; title; body ] -> Queue.add ("pty_notify", [ vint id; title; body ]) pending | _ -> ())
             (rows_of out "notify");
           List.iter
             (function
               | [ _; C.VStr st; C.VStr kind; C.VStr msg; C.VStr record ] ->
                   Queue.add ("pty_status", [ vint id; vstr st; vstr kind; vstr msg; vstr record ]) pending
               | _ -> ())
             (rows_of out "status")
       | None -> ());
      let bytes = List.filter_map (function [ _; C.VStr b ] -> Some b | _ -> None) (rows_of out "send" @ rows_of out "reply") in
      if bytes <> [] && not !restoring_term then
        match Hashtbl.find_opt procs id with
        | Some p when p.alive -> pty_write p.h (String.concat "" bytes)
        | _ -> ()

let vterm id =
  match Hashtbl.find_opt vterms id with
  | Some t -> Some t
  | None -> (
      match !app.Olart.terminal with
      | None -> None
      | Some tp ->
          let saved = load_term tp id in
          let db = match saved with Some db -> db | None -> C.add_facts tp.Olart.init [] in
          let t =
            { ist = Desktop_engine.create term_fuel tp.Olart.prog db; trid = 0; tbuf = Buffer.create 4096; tail = ""; drawn = ""; dirty = true }
          in
          Hashtbl.replace vterms id t;
          (* what it showed before goes to its scrollback: the new process starts on a clear screen;
             a terminal saved before it had a terminal program (its text only) has that text *)
          let was_restoring = !restoring_term in
          restoring_term := true;
          Fun.protect ~finally:(fun () -> restoring_term := was_restoring) (fun () ->
          if saved <> None then term_tick id t [ ("resume", []) ]
           else begin
             let cols, rows = match Hashtbl.find_opt sizes id with Some s -> s | None -> !last_size in
             term_tick id t [ ("size", [ vint cols; vint rows ]) ];
             match Hashtbl.find_opt hist id with
             | Some (q, _) when not (Queue.is_empty q) ->
                 (* the last 256 kB of it, 16 kB a tick: one tick of a whole
                    scrollback took seconds, and the windows waited *)
                 let s = String.concat "" (List.of_seq (Queue.to_seq q)) in
                 let keep = 256 * 1024 in
                 let s =
                   if String.length s <= keep then s
                   else
                     let i = String.length s - keep in
                     let rec start j = if j < String.length s && Char.code s.[j] land 0xC0 = 0x80 then start (j + 1) else j in
                     let j = start i in
                     String.sub s j (String.length s - j)
                 in
                 let rec feed s =
                   if s <> "" then begin
                     let piece = if String.length s <= 16384 then s else String.sub s 0 (utf8_cut (String.sub s 0 16384)) in
                     let piece = if piece = "" then s else piece in
                     term_tick id t [ ("data", [ vstr piece ]) ];
                     feed (String.sub s (String.length piece) (String.length s - String.length piece))
                   end
                 in
                 feed (String.sub s 0 (utf8_cut s));
                 Hashtbl.remove hist id
             | _ -> ()
           end);
          Some t)

let term_feed id data =
  match vterm id with
  | Some t -> Buffer.add_string t.tbuf data
  | None -> ()

(* a terminal's page, as JSON for olhost._term *)
let term_page (t : vterm) =
  match !app.Olart.terminal with
  | None -> ""
  | Some tp -> (
      (* incrementally, from its carried state (IncrState.ist_tick_spec: the
         same outputs as a full tick); a draw changes nothing, so the carried
         state stays as it was *)
      let facts = if term_declared "draw" then [ fact "draw" [ vint 0 ] ] else [] in
      match Olart.input_error tp.Olart.input_contracts tp.Olart.input_keys facts with
      | Some error -> prerr_endline ("terminal render refused: " ^ error); ""
      | None ->
      match Desktop_engine.tick t.ist facts with
      | None -> ""
      | Some (_, out) ->
          let b = Buffer.create 8192 in
          Buffer.add_char b '{';
          List.iteri
            (fun k name ->
              if k > 0 then Buffer.add_char b ',';
              Buffer.add_string b (json_string name);
              Buffer.add_string b ":[";
              List.iteri
                (fun j vs ->
                  if j > 0 then Buffer.add_char b ',';
                  Buffer.add_char b '[';
                  List.iteri (fun k v -> if k > 0 then Buffer.add_char b ','; add_value_json b v) vs;
                  Buffer.add_char b ']')
                (rows_of out name);
              Buffer.add_char b ']')
            page_rels;
          Buffer.add_char b '}';
          Buffer.contents b)

let term_js id page = Printf.sprintf "olhost._term(%d,%s)" id page

(* a terminal some window shows (a window whose page has not said yet what
   it shows has none: at the app's start every terminal was drawn, and sent,
   before the page had drawn anything) *)
let term_shown id =
  Hashtbl.fold
    (fun _ (w : win) acc ->
      acc || (w.primed && ((not w.hidden) || always_drawn) && match w.shown with None -> false | Some ids -> List.mem id ids))
    windows false

(* what came for each terminal since the last wake, a tick each; then the page
   of each one that changed and that a window shows, to every window. One
   that no window shows stays dirty: it is drawn when it comes to show (a
   draw is a tick of its program and a page sent, and a process that prints
   all the time would cost both all the time, unseen). *)
let flush_terms () =
  let t0 = now () and drew = ref 0 in
  Hashtbl.iter
    (fun id (t : vterm) ->
      if Buffer.length t.tbuf > 0 then begin
        let s = t.tail ^ Buffer.contents t.tbuf in
        Buffer.clear t.tbuf;
        let cut = utf8_cut s in
        t.tail <- String.sub s cut (String.length s - cut);
        if cut > 0 then term_tick id t [ ("data", [ vstr (String.sub s 0 cut) ]) ]
      end;
      let page = if t.dirty && term_shown id then (t.dirty <- false; incr drew; term_page t) else "" in
      if page <> "" && page <> t.drawn then begin
        if trace && t.drawn = "" then
          (match Hashtbl.find_opt born id with
           | Some b -> Printf.printf "[%d ms] %d drawn first, %d ms after it started\n%!" (since boot_time) id (since b)
           | None -> ());
        t.drawn <- page;
        let js = term_js id page in
        Hashtbl.iter
          (fun _ w ->
            if w.primed && ((not w.hidden) || always_drawn)
               && (match w.shown with Some ids -> List.mem id ids | None -> false)
            then wv_eval w.wid js)
          windows
      end)
    vterms;
  if trace && !drew > 0 then
    Printf.printf "drew %d of %d terminals: %.1f ms\n%!" !drew (Hashtbl.length vterms) ((now () -. t0) *. 1000.)

let () = prime_terms := fun w -> Hashtbl.iter (fun id (t : vterm) -> if t.drawn <> "" then wv_eval w.wid (term_js id t.drawn)) vterms

(* an event from a terminal's element *)
let term_event id given =
  match vterm id with
  | Some t ->
      term_tick id t given;
      flush_terms ()
  | None -> ()

let pumping = ref false

(* every event waiting, one tick each; a command line's request the app did
   not answer gets an answer saying so *)
let pump () =
  if not !pumping then begin
    pumping := true;
    Fun.protect ~finally:(fun () -> pumping := false) (fun () ->
        if Unix.gettimeofday () -. !last_scroll_save > 60. then (save_scrollback (); save_terms (); maybe_compact ());
        flush_titles ();
        flush_terms ();
        while not (Queue.is_empty pending) do
          let name, vs = Queue.pop pending in
          cli_answered := false;
          if name = "exec_batch_done" then begin
            (* every batched command that ended since, in this one tick: a
               tick costs the same however little it carries; one fact an id *)
            let id_of = function C.VInt i :: _ -> i | _ -> Z.zero in
            let rec more acc ids =
              match Queue.peek_opt pending with
              | Some ("exec_batch_done", v) when not (List.exists (Z.equal (id_of v)) ids) ->
                  ignore (Queue.pop pending);
                  more ((name, v) :: acc) (id_of v :: ids)
              | _ -> List.rev acc
            in
            tick (more [ (name, vs) ] [ id_of vs ])
          end
          else
          tick [ (name, vs) ];
          match (name, vs) with
          | "cli", C.VInt conn :: _ when not !cli_answered -> cli_reply (Z.to_int conn) "error: unknown command (try: terminol cli help)\n"
          | _ -> ()
        done)
  end

(* the process its tab runs now (not one killed since) *)
let current (p : proc) = match Hashtbl.find_opt procs p.id with Some q -> q == p | None -> false

(* OL_DESKTOP_RECORD=DIR keeps what each terminal printed, as it came (for
   testing terminal emulators): DIR/ID.rec, each chunk its length in decimal,
   a newline, and its bytes *)
let record_dir = getenv "OL_DESKTOP_RECORD"

let record id data =
  match record_dir with
  | None -> ()
  | Some d -> (
      try
        mkdir_p d;
        let oc = open_out_gen [ Open_append; Open_creat; Open_binary ] 0o644 (Filename.concat d (string_of_int id ^ ".rec")) in
        Printf.fprintf oc "%d\n%s" (String.length data) data;
        close_out oc
      with Sys_error m -> Printf.eprintf "could not record: %s\n%!" m)

(* At the app's start every session's process prints at once, and a terminal
   is made when its process first prints: its saved screen and scrollback are
   read back, which takes a while for each, and the windows waited for all of
   them before their pages could run. So until a window's page has drawn and
   said which terminals it shows (or 3 s after the window was made), what the processes
   print is kept as it comes; then the terminals a window shows take theirs
   first and are drawn, and the others take theirs after. *)
let held_data : (int * int * int * string) Queue.t = Queue.create ()
let held_done = ref false

let holding () =
  (not !held_done)
  && !app.Olart.terminal <> None
  && Hashtbl.length windows > 0
  && now () -. !window_made < 3.
  && not (Hashtbl.fold (fun _ (w : win) acc -> acc || w.shown <> None) windows false)

(* what the processes and windows did since the last wake *)

let rec on_wake () = drain (); pump ()

and drain () =
  let evs = pty_poll () in
  if trace && evs <> [] then
    Printf.printf "events: %s\n%!"
      (String.concat ", " (List.map (fun (k, h, c, d) -> Printf.sprintf "%d/%d/%d/%dB" k h c (String.length d)) evs));
  let hold = holding () in
  if (not hold) && not !held_done then begin
    held_done := true;
    let kept = List.of_seq (Queue.to_seq held_data) in
    Queue.clear held_data;
    let shown (_, h, _, _) = match Hashtbl.find_opt by_handle h with Some p -> term_shown p.id | None -> false in
    let first, rest = List.partition shown kept in
    if trace && kept <> [] then
      Printf.printf "[%d ms] what %d processes printed since the start: the terminals shown first (%d pieces of %d)\n%!" (since boot_time)
        (List.length (List.sort_uniq compare (List.map (fun (_, h, _, _) -> h) kept))) (List.length first) (List.length kept);
    List.iter handle_event first;
    if first <> [] then flush_terms ();
    List.iter handle_event rest
  end;
  List.iter
    (fun ((kind, h, _, _) as ev) ->
      if hold && kind = ev_data then Queue.add ev held_data
      else begin
        (* a process that ends while its output is kept: its output first *)
        if kind = ev_exit && not (Queue.is_empty held_data) then begin
          let kept = List.of_seq (Queue.to_seq held_data) in
          let mine, others = List.partition (fun (_, h2, _, _) -> h2 = h) kept in
          Queue.clear held_data;
          List.iter (fun e -> Queue.add e held_data) others;
          List.iter handle_event mine
        end;
        handle_event ev
      end)
    evs

and handle_event (kind, h, code, data) =
      if kind = ev_data then (
        match Hashtbl.find_opt by_handle h with
        | Some p when current p ->
            (* the terminal first: one made now takes what was printed before (hist) *)
            if trace && Hashtbl.mem born p.id && not (Hashtbl.mem first_out p.id) then begin
              Hashtbl.replace first_out p.id ();
              Printf.printf "[%d ms] %d printed first, %d ms after it started\n%!" (since boot_time) p.id (since (Hashtbl.find born p.id))
            end;
            term_feed p.id data;
            page_data p.id data;
            record p.id data;
            scan p data
        | _ -> ())
      else if kind = ev_exit then begin
        pty_free h;
        Hashtbl.remove dying h;
        match Hashtbl.find_opt by_handle h with
        | Some p ->
            Hashtbl.remove by_handle h;
            p.alive <- false;
            if current p then Queue.add ("pty_exit", [ vint p.id; vint code ]) pending
            else Queue.add ("pty_stopped", [ vint p.id ]) pending
        | None -> ()
      end
      else if kind = ev_notice then
        (match redeem ~keep:true code with Some k -> Queue.add ("notice_clicked", [ C.VInt k ]) pending | None -> ())
      else if kind = ev_picked then (
        match redeem code with
        | Some k -> Queue.add ("folder_picked", [ C.VInt k; vstr data ]) pending
        | None -> ())
      else if kind = ev_cli then cli_request h data
      else if kind = ev_closed then begin
        let wid = match int_of_string_opt data with Some w -> w | None -> min_int in
        if wid >= browser_base / 2 then begin
          Hashtbl.remove browsers (wid - browser_base);
          Queue.add ("browser_closed", [ vint (wid - browser_base) ]) pending
        end
        else if wid <> min_int then begin
          Hashtbl.remove windows wid;
          (* the app's last window closed while browsers were open: they go too *)
          if Hashtbl.length windows = 0 then wv_quit ()
          else if not !legacy then Queue.add ("window_closed", [ vint wid ]) pending
        end
      end
      else if kind = ev_exec then
        match Hashtbl.find_opt jobs h with
        | Some (id, false) ->
            Hashtbl.remove jobs h;
            let name = if Hashtbl.mem batched h then (Hashtbl.remove batched h; "exec_batch_done") else "exec_done" in
            Queue.add (name, [ vint id; vint code; vstr (exec_text data) ]) pending
        | Some (id, true) ->
            Hashtbl.remove jobs h;
            let text = exec_text data in
            Hashtbl.replace texts id text;
            let js = text_js id text in
            Hashtbl.iter (fun _ w -> if w.primed then wv_eval w.wid js) windows;
            Queue.add ("piped", [ vint id; vint code ]) pending
        | None -> ()

(* ---------- calls from the pages ---------- *)

let of_json (t : C.ty) (j : json) : C.value =
  match (t, j) with
  | C.TInt, JNum f -> C.VInt (Z.of_float (Float.round f))
  | C.TStr, JStr s -> C.VStr s
  | C.TStr, JNum f -> C.VStr (Printf.sprintf "%g" f)
  | C.TBool, JBool b -> C.VBool b
  | _ -> raise Bad_json

let app_mtime = ref (try (Unix.stat app_file).Unix.st_mtime with Unix.Unix_error _ -> 0.)
let reload = ref (fun () -> ())

(* a call from window wid's page *)
let on_call wid name id req =
  (try
     match (name, parse_json req) with
     | "__ol_tick", JArr [ JObj given ] -> (
         (* --watch: a rebuilt app is loaded at the next tick *)
         (if flag "--watch" then
            let m = try (Unix.stat app_file).Unix.st_mtime with Unix.Unix_error _ -> !app_mtime in
            if m <> !app_mtime then begin
              app_mtime := m;
              !reload ()
            end);
         let facts =
           List.concat_map
             (fun (n, rows) ->
               match (List.assoc_opt n (a ()).Olart.inputs, rows) with
               | Some tys, JArr rows ->
                   List.filter_map
                     (function
                       | JArr vs when List.length vs = List.length tys -> (
                           try Some (n, List.map2 of_json tys vs) with Bad_json -> None)
                       | _ -> None)
                     rows
               | _ -> [])
             given
         in
         match Hashtbl.find_opt windows wid with
         | None -> ()
         | Some w ->
             prime w;
             drain ();
             flush_titles ();
             (* the pages' clock (each window's, every second): one tick a
                second for all of them, and otherwise just this window's page *)
             if facts = [] && Queue.is_empty pending && now () -. !last_real < 0.9 then ignore (render w)
             else tick ~viewer:wid facts;
             pump ())
     | "__ol_window", JArr [ JStr action ] -> wv_window wid action
     (* a link a page (a terminal) was asked to open: only web pages *)
     | "__ol_open", JArr [ JStr url ] -> open_web url
     | "__ol_pty_input", JArr [ JNum id; JStr text ] -> (
         match Hashtbl.find_opt procs (int_of_float id) with
         | Some p when p.alive ->
             p.last_input <- now ();
             pty_write p.h text
         | _ -> ())
     (* a terminal's element: a key, a paste, focus, or its size in cells *)
     | "__ol_term", JArr [ JNum id; JStr "key"; JStr key; JNum mods; JStr text ] ->
         term_event (int_of_float id) [ ("key", [ vstr key; vint (int_of_float mods); vstr text ]) ]
     | "__ol_term", JArr [ JNum id; JStr "paste"; JStr text ] -> term_event (int_of_float id) [ ("paste", [ vstr text ]) ]
     (* a paste key in a terminal: the system's clipboard, read here *)
     | "__ol_term", JArr [ JNum id; JStr "paste_clipboard" ] -> (
         match clipboard_text () with "" -> () | t -> term_event (int_of_float id) [ ("paste", [ vstr t ]) ])
     | "__ol_term", JArr [ JNum id; JStr "wheel"; JNum lines; JNum col; JNum row ] ->
         term_event (int_of_float id) [ ("wheel", [ vint (int_of_float lines); vint (int_of_float col); vint (int_of_float row) ]) ]
     | "__ol_term", JArr [ JNum id; JStr "focus"; JBool on ] -> term_event (int_of_float id) [ ("focus", [ C.VBool on ]) ]
     (* what the window shows now: its terminals that can be seen, and whether
        the window itself can. What came to show is drawn at once. *)
     | "__ol_term", JArr [ JNum _; JStr "shown"; JArr ids; JBool seen ] -> (
         match Hashtbl.find_opt windows wid with
         | Some w ->
             let new_ids = List.filter_map (function JNum i -> Some (int_of_float i) | _ -> None) ids in
             let prev_ids = Option.value ~default:[] w.shown in
             let was_hidden = w.hidden in
             w.shown <- Some new_ids;
             w.hidden <- not seen;
             if trace then
               Printf.printf "[%d ms] window %d shows %d of %d terminals%s\n%!" (since boot_time) wid (List.length ids) (Hashtbl.length vterms)
                 (if seen then "" else ", and cannot be seen itself");
             if seen && w.stale then ignore (render w);
             if seen then
               List.iter
                 (fun id ->
                   if was_hidden || not (List.mem id prev_ids) then
                     match vterm id with
                     | Some t when t.drawn <> "" -> wv_eval w.wid (term_js id t.drawn)
                     | _ -> ())
                 new_ids;
             drain ();
             flush_terms ()
         | None -> ())
     | "__ol_term", JArr [ JNum id; JStr "size"; JNum cols; JNum rows ] ->
         let id = int_of_float id and cols = int_of_float cols and rows = int_of_float rows in
         if cols >= 2 && rows >= 1 then begin
           last_size := (cols, rows);
           Hashtbl.replace sizes id (cols, rows);
           term_event id [ ("size", [ vint cols; vint rows ]) ];
           match Hashtbl.find_opt procs id with
           | Some p when p.alive -> pty_resize p.h cols rows
           | _ -> ()
         end
     (* a page wants a process's output: what it printed so far, then each chunk *)
     | "__ol_pty_attach", JArr [ JNum id ] ->
         let id = int_of_float id in
         if not (Hashtbl.mem attached (wid, id)) then begin
           Hashtbl.replace attached (wid, id) ();
           match Hashtbl.find_opt hist id with
           | Some (q, _) when not (Queue.is_empty q) -> wv_eval wid (data_js id (String.concat "" (List.of_seq (Queue.to_seq q))))
           | _ -> ()
         end
     | "__ol_pty_snapshot", JArr [ JNum id; JStr text ] ->
         if Hashtbl.mem procs (int_of_float id) then begin
           Hashtbl.replace snapshots (int_of_float id) text;
           Hashtbl.remove printed_since_snap (int_of_float id)
         end
     | "__ol_pty_resize", JArr [ JNum id; JNum cols; JNum rows ] -> (
         if cols >= 2. && rows >= 1. then begin
           let c = int_of_float cols and r = int_of_float rows in
           last_size := (c, r);
           Hashtbl.replace sizes (int_of_float id) (c, r)
         end;
         match Hashtbl.find_opt procs (int_of_float id) with
         | Some p when p.alive && cols >= 2. && rows >= 1. ->
             p.last_input <- now ();
             pty_resize p.h (int_of_float cols) (int_of_float rows)
         | _ -> ())
     | _ -> ()
   with Bad_json -> prerr_endline ("ol-desktop: a malformed call from the page: " ^ name));
  wv_return wid id 0 ""

(* OCaml is entered from the windows' loop, and from loops that run inside
   calls OCaml makes (a new window waits for its web view in one): a call or
   wake that comes while OCaml runs waits until it is done *)
let busy = ref false
let deferred : (unit -> unit) Queue.t = Queue.create ()

let guarded f =
  if !busy then Queue.add f deferred
  else begin
    busy := true;
    Fun.protect ~finally:(fun () -> busy := false) (fun () ->
        f ();
        while not (Queue.is_empty deferred) do
          (Queue.pop deferred) ()
        done)
  end

(* the windows the app's state asks for when it starts: those its window
   facts name, or else the one window of an app without them *)
let open_initial_windows () =
  let out = match compute ~boot:false [] with Some (_, _, out) -> out | None -> [] in
  match
    List.filter_map (function [ C.VInt id; C.VStr t ] -> Option.map (fun id -> (id, t)) (window_id id) | _ -> None) (rows_of out "window")
  with
  | [] ->
      legacy := true;
      let t = match rows_of out "window_title" with [ C.VStr t ] :: _ -> t | _ -> !app.Olart.app_name in
      open_window 0 t;
      page_windows ()
  | ws -> List.iter (fun (wid, t) -> open_window wid t) ws; page_windows ()

(* --package OUT: this executable (or the host --host names: one built for
   another OS), renamed, with the app beside it (and the libraries beside
   the host), which runs it when started with no arguments. OUT.app is a Mac
   app: the same, in a bundle (Contents/MacOS), with its Info.plist and its
   icon, so the Finder and the Dock open it as an app of its own. *)

(* the app's icon (a PNG) as a Mac icon file, of the one size it has *)
let icns png =
  let be32 n = String.init 4 (fun i -> Char.chr ((n lsr (8 * (3 - i))) land 0xff)) in
  let size = if String.length png >= 24 then (Char.code png.[18] lsl 8) lor Char.code png.[19] else 0 in
  match List.assoc_opt size [ (16, "icp4"); (32, "icp5"); (64, "icp6"); (128, "ic07"); (256, "ic08"); (512, "ic09"); (1024, "ic10") ] with
  | None -> None
  | Some kind -> Some ("icns" ^ be32 (8 + 8 + String.length png) ^ kind ^ be32 (8 + String.length png) ^ png)

let info_plist name =
  let esc s = String.concat "&amp;" (String.split_on_char '&' s) |> String.split_on_char '<' |> String.concat "&lt;" in
  let default_id = "dev.outcome-lang." ^ String.map (fun c -> match c with 'a' .. 'z' | 'A' .. 'Z' | '0' .. '9' | '.' | '-' -> c | _ -> '-') name in
  let bundle_id = Option.value ~default:default_id (opt "--bundle-id" args) in
  let app_ver = Option.value ~default:Olart.version (opt "--app-version" args) in
  let min_macos = Option.value ~default:"11.0" (opt "--min-macos" args) in
  Printf.sprintf
    {|<?xml version="1.0" encoding="UTF-8"?>
<!DOCTYPE plist PUBLIC "-//Apple//DTD PLIST 1.0//EN" "http://www.apple.com/DTDs/PropertyList-1.0.dtd">
<plist version="1.0">
<dict>
  <key>CFBundleExecutable</key><string>%s</string>
  <key>CFBundleIdentifier</key><string>%s</string>
  <key>CFBundleName</key><string>%s</string>
  <key>CFBundleDisplayName</key><string>%s</string>
  <key>CFBundlePackageType</key><string>APPL</string>
  <key>CFBundleIconFile</key><string>%s</string>
  <key>CFBundleShortVersionString</key><string>%s</string>
  <key>CFBundleVersion</key><string>%s</string>
  <key>LSMinimumSystemVersion</key><string>%s</string>
  <key>NSHighResolutionCapable</key><true/>
  <key>NSSupportsAutomaticGraphicsSwitching</key><true/>
</dict>
</plist>
|}
    (esc name) (esc bundle_id) (esc name) (esc name) (esc name) (esc app_ver) (esc app_ver) (esc min_macos)

let package out =
  let copy src dst = write_file dst (read_file src) in
  let host = match opt "--host" args with Some h -> h | None -> Sys.executable_name in
  let bundle = Filename.check_suffix out ".app" in
  let base =
    if bundle then begin
      let name = Filename.basename (Filename.remove_extension out) in
      let contents = Filename.concat out "Contents" in
      mkdir_p (Filename.concat contents "MacOS");
      mkdir_p (Filename.concat contents "Resources");
      write_file (Filename.concat contents "Info.plist") (info_plist name);
      (match icns !app.Olart.icon with
       | Some i -> write_file (Filename.concat (Filename.concat contents "Resources") (name ^ ".icns")) i
       | None -> if !app.Olart.icon <> "" then prerr_endline "the icon is not 16, 32, 64, 128, 256, 512 or 1024 pixels square: the app has none");
      Filename.concat (Filename.concat contents "MacOS") name
    end
    else Filename.remove_extension out
  in
  let exe = if Filename.check_suffix host ".exe" then base ^ ".exe" else base in
  copy host exe;
  (try Unix.chmod exe 0o755 with Unix.Unix_error _ -> ());
  copy app_file (base ^ ".olapp");
  let incremental = Array.mem "--wasm-incremental" Sys.argv in
  if incremental || Array.mem "--wasm" Sys.argv then begin
    let dir = base ^ ".olapp.wasm" in
    Desktop_engine.export ~incremental dir 100_000 !app.Olart.client.Olart.prog;
    Option.iter (fun term -> Desktop_engine.export ~incremental dir 100_000 term.Olart.prog) !app.Olart.terminal
  end;
  let dir = Filename.dirname host and dest = Filename.dirname exe in
  let same a b = try Unix.realpath a = Unix.realpath b with _ -> false in
  if not (same dir dest) then
    Array.iter
      (fun f ->
        if Filename.check_suffix f ".dll" || Filename.check_suffix f ".dylib" || Filename.check_suffix f ".so" then
          copy (Filename.concat dir f) (Filename.concat dest f))
      (try Sys.readdir dir with Sys_error _ -> [||]);
  let icon = !app.Olart.icon in
  (* a Windows app opens no console window: its executable is marked a GUI
     program (the optional header's Subsystem, 3 -> 2); `APP cli` still
     prints in the console it is run from (attach_console) *)
  if Filename.check_suffix exe ".exe" then begin
    let b = Bytes.of_string (read_file exe) in
    let u16 i = Bytes.get_uint16_le b i and u32 i = Int32.to_int (Bytes.get_int32_le b i) in
    if Bytes.length b > 0x40 && u16 0 = 0x5A4D then begin
      let pe = u32 0x3C in
      let sub = pe + 4 + 20 + 68 in
      if pe > 0 && sub + 2 <= Bytes.length b && u32 pe = 0x4550 && u16 sub = 3 then begin
        Bytes.set_uint16_le b sub 2;
        write_file exe (Bytes.to_string b)
      end
    end
  end;
  if icon <> "" && os = "windows" && Filename.check_suffix exe ".exe" && not (stamp_icon exe icon) then
    prerr_endline "could not set the program's icon";
  Printf.printf "wrote %s
%!" (if bundle then out else exe ^ " and " ^ base ^ ".olapp")

let main () =
  (* Event-driven desktop host: keep major-heap overhead tight instead of the
     default 120% so scrollback/state churn stays compact in RAM. *)
  Gc.set { (Gc.get ()) with Gc.space_overhead = 50 };
  if !app.Olart.icon <> "" then wv_set_icon !app.Olart.icon;
  (* a page shell with <meta name="ol-window" content="frameless"> draws its own title bar *)
  let has sub s =
    let n = String.length sub in
    let rec go i = i + n <= String.length s && (String.sub s i n = sub || go (i + 1)) in
    go 0
  in
  wv_set_frameless (has "content=\"frameless\"" !app.Olart.page && has "name=\"ol-window\"" !app.Olart.page);
  (reload :=
     fun () ->
       Printf.printf "%s changed: reloading\n%!" app_file;
       (* what changed since the last save (at most 2 s ago) is kept: the new
          version loads it as a start would *)
       save_state ();
       (match Olart.decode_app (read_file app_file) with
        | a' -> Desktop_engine.clear_programs (); app := a'
        | exception (Sys_error m | Olart.Bad m) -> Printf.eprintf "not reloaded: %s\n%!" m);
       state := load_state ();
       Hashtbl.reset attached;
       Hashtbl.iter
         (fun _ w ->
           w.primed <- false; w.sent <- ""; w.last_out <- None; w.shown <- None; w.hidden <- false; w.stale <- false;
           Page_cache.clear w.page_cache; wv_set_html w.wid (page ()))
         windows);
  Callback.register "ol_wv_call" (fun packed id req ->
      match String.index_opt packed '/' with
      | Some i ->
          let wid = int_of_string (String.sub packed 0 i) in
          let name = String.sub packed (i + 1) (String.length packed - i - 1) in
          guarded (fun () -> on_call wid name id req)
      | None -> ());
  Callback.register "ol_wv_wake" (fun () -> guarded on_wake);
  Printf.printf "%s: %s\n%!" !app.Olart.app_name (String.concat "; " (a ()).Olart.report);
  Printf.printf "state in %s\n%!" data_dir;
  if declared "cli" then start_cli ();
  (* the first tick before any page has loaded: the app's processes start
     while the web view starts (it opens the app's windows, if it names
     them; otherwise the one window opens here) *)
  guarded (fun () -> tick []; load_scrollback ());
  if Hashtbl.length windows = 0 then guarded open_initial_windows;
  Option.iter (fun tp -> Desktop_engine.preload term_fuel tp.Olart.prog) !app.Olart.terminal;
  started := true;
  wv_run ();
  (* Include the last bytes already buffered before the window closed. *)
  flush_terms ();
  save_state ();
  save_scrollback ();
  save_terms ();
  (* the last window closed: no process outlives the app *)
  Hashtbl.iter (fun _ p -> if p.alive then pty_kill p.h) procs

(* On macOS the app runs on a thread of its own and the main thread only runs
   the windows (wv_host, which never returns): the web view's JavaScriptCore
   pauses the main thread to scan its stack, which it measures from the stack
   pointer, and OCaml's own stacks are elsewhere (host_stubs.cpp). The app's
   thread ends the process when the app is done. *)
let () =
  (match opt "--package" args with Some out -> package out; exit 0 | None -> ());
  (match cli_words with Some words -> run_cli words | None -> ());
  if os = "macos" then begin
    let app_thread () =
      (try main ()
       with e ->
         prerr_endline ("ol-desktop: " ^ Printexc.to_string e);
         exit 2);
      exit 0
    in
    ignore (Thread.create app_thread ());
    wv_host ()
  end
  else main ()
