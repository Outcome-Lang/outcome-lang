(* ol-desktop: the native host of desktop apps.

     ol build APP.ol APP.olapp       compile and prove the app (in the ol toolchain)
     ol-desktop APP.olapp [--data DIR] [--fresh] [--debug] [--watch]
     ol-desktop APP.olapp --package OUT.exe     the app as a program of its own: this
                                                host as OUT.exe, with the app's icon (on
                                                Windows), and the app beside it as OUT.olapp
     ol-desktop APP.olapp --package OUT.app     a Mac app (a bundle, with its icon)
     ... --host FILE                            package that host (one built for another OS)
     ol-desktop APP.olapp --native [...]        its windows drawn by olr, the renderer
                                                written in ol (runtime/olr), not by the web
                                                view (Windows so far; OL_NATIVE=1 too)
     ol-desktop APP.olapp --screenshot OUT.png [--size WxH] [--events "click X Y;move X Y;type TEXT;key K;dwell;..."]
                                                its first window drawn by olr into a PNG,
                                                headless, after the events (nothing saved,
                                                started or sent)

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

   With --native, olr (runtime/olr/olr.ol, built in) draws the pages instead:
   the host hands it each window's page facts and stylesheet, the pointer and
   keyboard, and glyph widths; it draws the display list olr derives
   (olr_win.cpp, Direct2D and DirectWrite), and hands the app the events olr
   reports (clicks, submissions, fields' text, keys). JavaScript widgets do
   not run there: terminals (<ol-term pty=ID>) are drawn by the host from a
   screen it keeps for each process (vt.ml), in the box olr gives them.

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

(* windows drawn by olr instead of the web view (olr_win.cpp; --native) *)
external nw_create : int -> string -> bool -> unit = "ol_nw_create"
external nw_size : int -> int * int = "ol_nw_size"
external nw_paint : int -> string -> unit = "ol_nw_paint"
external nw_measure : int -> string -> int = "ol_nw_measure"
external nw_cursor : int -> string -> unit = "ol_nw_cursor"
external nw_set_title : int -> string -> unit = "ol_nw_set_title"
external nw_close : int -> unit = "ol_nw_close"
external nw_raise : int -> unit = "ol_nw_raise"
external nw_window : int -> string -> unit = "ol_nw_window"
external nw_quit : unit -> unit = "ol_nw_quit"
external nw_set_clipboard : string -> unit = "ol_nw_set_clipboard"
external nw_screenshot : string -> int -> int -> string -> bool = "ol_nw_screenshot"
external nw_regions : int -> string -> unit = "ol_nw_regions"
external nw_anim : int -> int -> unit = "ol_nw_anim"
external nw_popup : int -> int -> int -> string -> unit = "ol_nw_popup"
external nw_web : int -> string -> string -> string -> unit = "ol_nw_web"
external nw_web_keep : int -> string -> unit = "ol_nw_web_keep"

(* --native (or OL_NATIVE=1): the app's windows are drawn by olr, the
   renderer written in ol (runtime/olr), not by the OS's web view; browser
   windows stay web views *)
let native =
  Array.exists (fun a -> a = "--native" || a = "--screenshot") Sys.argv || Sys.getenv_opt "OL_NATIVE" = Some "1"

(* The major GC works through the whole heap (every relation of each
   window's renderer) each cycle; letting it run less often (space_overhead
   400, not 120) took a fifth off olr's ticks without a larger peak heap. *)
(* (that is for olr, the renderer written in ol: OLR_OLC; Nui keeps little, and the default suits it) *)
let () = if native && Sys.getenv_opt "OLR_OLC" <> None then Gc.set { (Gc.get ()) with Gc.space_overhead = 400 }

let app_window wid = wid < 1_000_000_000_000_000
let wv_close wid = if native && app_window wid then nw_close wid else wv_close wid
let wv_raise wid = if native && app_window wid then nw_raise wid else wv_raise wid
let wv_set_title wid t = if native && app_window wid then nw_set_title wid t else wv_set_title wid t
let wv_window wid a = if native && app_window wid then nw_window wid a else wv_window wid a
let wv_quit () = if native then nw_quit () else wv_quit ()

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

let write_file f s =
  let tmp = f ^ ".tmp" in
  let oc = open_out_bin tmp in
  output_string oc s;
  close_out oc;
  Sys.rename tmp f

let args = Array.to_list Sys.argv
let flag f = List.mem f args
let rec opt name = function n :: v :: _ when n = name -> Some v | _ :: r -> opt name r | [] -> None

(* the app: the first argument, or else APP.olapp beside this executable
   (APP its own name), so a packaged app is the host renamed, and its app *)
(* the arguments that are not options; `cli` and what follows are the
   command line's words *)
let positionals =
  let rec values = function
    | ("--data" | "--package" | "--host" | "--show" | "--render-json" | "--screenshot" | "--size" | "--events") :: _ :: r -> values r
    | a :: r when String.length a > 0 && a.[0] = '-' && a <> "-" -> values r
    | a :: r -> a :: values r
    | [] -> []
  in
  values (List.tl args)

let rec split_cli = function "cli" :: words -> ([], Some words) | a :: r -> let b, w = split_cli r in (a :: b, w) | [] -> ([], None)
let cli_words = snd (split_cli positionals)

let app_file =
  let beside = Filename.remove_extension Sys.executable_name ^ ".olapp" in
  match fst (split_cli positionals) with
  | f :: _ -> f
  | [] when Sys.file_exists beside -> beside
  | [] ->
      prerr_endline "usage: ol-desktop APP.olapp [--data DIR] [--fresh] [--debug]   (ol build APP.ol APP.olapp makes one)";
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
    try Sys.mkdir d 0o755 with Sys_error _ -> ()
  end

let state_file () = Filename.concat data_dir "state.olstate"

(* ---------- state: saved, and checked when loaded ---------- *)

let state_ok (st : C.db) =
  C.inv_check !app.Olart.state_props [] st
  && List.for_all (fun (r, ks) -> C.key_check st r ks) !app.Olart.state_keys

(* the state relations, as saved beside the facts: a relation the saved state
   never had starts from the app's initial facts *)
let schema_sx () =
  Olart.L
    (List.filter_map
       (fun (d : C.reldecl) ->
         if d.C.rrole = C.State then Some (Olart.decl_sx d) else None)
       (a ()).Olart.prog.C.decls)

(* the saved facts the app can have: of its state relations, well typed, and
   meeting its properties and keys of state; otherwise its initial facts *)
let load_state () : C.db =
  let init () = C.add_facts (a ()).Olart.init [] in
  let f = state_file () in
  if flag "--fresh" || not (Sys.file_exists f) then init ()
  else
    let decls = (a ()).Olart.prog.C.decls in
    let saved_had =
      ref (fun (d : C.reldecl) facts -> List.exists (fun ((r, _) : C.fact) -> r = d.C.rname) facts)
    in
    (* the state relations as saved, when the file says *)
    let saved_decls = ref None in
    let parsed =
      match Olart.of_string (read_file f) with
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
        (* relations new since the state was saved start from their initial facts *)
        let fresh_rels =
          List.filter
            (fun (d : C.reldecl) ->
              d.C.rrole = C.State && (not (!saved_had d mine)) && not (List.exists (fun (_, r) -> r = d.C.rname) migrating))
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
        | None ->
            let aside = f ^ ".rejected" in
            (try Sys.rename f aside with Sys_error _ -> ());
            Printf.printf "saved state set aside as %s; starting fresh\n%!" aside;
            init ()
        | Some st ->
        if List.length mine < List.length facts - List.length old then
          Printf.printf "saved state: %d facts of relations this version does not have (or of another type) left out\n%!"
            (List.length facts - List.length mine);
        if state_ok st then st
        else begin
          let aside = f ^ ".rejected" in
          (try Sys.rename f aside with Sys_error _ -> ());
          Printf.printf "saved state breaks a property or key of this version: set aside as %s; starting fresh\n%!" aside;
          init ()
        end)
    | _ ->
        Printf.printf "saved state unreadable; starting fresh\n%!";
        init ()

(* the saved state, only when the app runs: packaging, the command line and
   the self-test do not read (or set aside) the running app's state *)
let state =
  ref (if Array.mem "--package" Sys.argv || Array.mem "--selftest" Sys.argv || Array.mem "cli" Sys.argv then C.add_facts [] [] else load_state ())

(* --load-only: load the saved state (migrating it, or setting it aside, as a
   start would), say how many facts of each state relation it has (and, with
   --show r, the facts of r), and exit: no window, no process, nothing saved *)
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
    exit 0
  end

let save_state () =
  try
    mkdir_p data_dir;
    write_file (state_file ())
      (Olart.to_string (Olart.L [ Olart.A "ol-state-2"; schema_sx (); Olart.L (List.map Olart.fact_sx !state) ]))

  with Sys_error m -> Printf.eprintf "could not save the state: %s\n%!" m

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
external pclock : unit -> float = "ol_clock"
let t_started = now ()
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


(* each terminal's last size, so a restarted process starts at it *)
let sizes : (int, int * int) Hashtbl.t = Hashtbl.create 8

(* ---------- windows ---------- *)

type win = { wid : int; mutable wtitle : string; mutable primed : bool (* its page has what was printed *); mutable sent : string; page_cache : Page_cache.t }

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

(* --native: each process's screen (see "--native: terminals" below) *)
let vts : (int, Vt.t) Hashtbl.t = Hashtbl.create 8
let terms_dirty = ref false

let page_data id bytes =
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
  if native then begin
    (* OL_VT_LOG=FILE (tests): what the processes print, as it comes *)
    (match Sys.getenv_opt "OL_VT_LOG" with
     | Some f -> Out_channel.with_open_gen [ Open_append; Open_creat; Open_binary ] 0o644 f (fun oc -> output_string oc bytes)
     | None -> ());
    (match Hashtbl.find_opt vts id with
     | Some v -> Vt.feed v bytes
     | None ->
         let c, r = match Hashtbl.find_opt sizes id with Some s -> s | None -> (100, 30) in
         let v = Vt.create c r in
         Hashtbl.replace vts id v;
         Vt.feed v bytes);
    terms_dirty := true
  end
  else
    let js = data_js id bytes in
    Hashtbl.iter (fun _ w -> if w.primed then wv_eval w.wid js) windows

(* What each terminal printed, kept across runs: saved in the data directory
   when the app quits (and every minute), and shown again, above a line,
   when it starts. Its processes start afresh; only what they printed stays. *)
let scroll_dir () = Filename.concat data_dir "scrollback"
let last_scroll_save = ref (Unix.gettimeofday ())

(* a terminal's text as its widget last drew it (olhost.pty.snapshot): what
   is saved, when there is one; otherwise what the process printed, which a
   program that redraws the screen (ConPTY does) makes a jumble of *)
let snapshots : (int, string) Hashtbl.t = Hashtbl.create 8

let save_scrollback () =
  last_scroll_save := Unix.gettimeofday ();
  try
    let d = scroll_dir () in
    mkdir_p d;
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
        match Hashtbl.find_opt snapshots id with
        | Some t ->
            write_file (Filename.concat d (string_of_int id ^ ".txt")) t;
            (try Sys.remove (Filename.concat d (string_of_int id ^ ".log")) with Sys_error _ -> ())
        | None ->
            write_file (Filename.concat d (string_of_int id ^ ".log")) (String.concat "" (List.of_seq (Queue.to_seq q)));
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
    Hashtbl.iter
      (fun id (q, _) -> wv_eval w.wid (data_js id (String.concat "" (List.of_seq (Queue.to_seq q)))))
      hist;
    Hashtbl.iter (fun id s -> wv_eval w.wid (text_js id s)) texts
  end

let load_scrollback () =
  let d = scroll_dir () in
  Array.iter
    (fun f ->
      (* .term is serialized emulator state, never terminal output. *)
      if Filename.check_suffix f ".txt" ||
         (Filename.check_suffix f ".log" &&
          not (Sys.file_exists (Filename.concat d (Filename.remove_extension f ^ ".txt")))) then
      match int_of_string_opt (Filename.remove_extension f) with
      | Some id -> (
          match read_file (Filename.concat d f) with
          | s when s <> "" ->
              let s = if String.length s > hist_max then String.sub s (String.length s - hist_max) hist_max else s in
              (* a snapshot is plain lines *)
              let snap = Filename.check_suffix f ".txt" in
              let s = if snap then String.concat "\r\n" (String.split_on_char '\n' s) else s in
              page_data id (restored ~raw:(not snap) s)
          | _ -> ()
          | exception Sys_error _ -> ())
      | None -> ())
    (try Sys.readdir d with Sys_error _ -> [||])

(* when each terminal's process started (the trace's timings) *)
let born : (int, float) Hashtbl.t = Hashtbl.create 8
let first_out : (int, unit) Hashtbl.t = Hashtbl.create 8

let spawn id cmd asked =
  (* the proc keeps the folder asked for, which reconcile compares *)
  let cwd = if asked = "" || not (Sys.file_exists asked) then home else asked in
  let env =
    [ "OL_PTY=" ^ string_of_int id; "OL_APP=" ^ Sys.executable_name; "OL_DATA=" ^ data_dir; "TERM=xterm-256color"; "COLORTERM=truecolor";
      "TERM_PROGRAM=" ^ !app.Olart.app_name ]
  in
  let cols, rows = match Hashtbl.find_opt sizes id with Some s -> s | None -> (100, 30) in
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

let exec ?(input = "") ?(to_page = false) id cmd cwd =
  let cwd = if cwd = "" || not (Sys.file_exists cwd) then home else cwd in
  (* git status takes no index lock beside the agents' own git commands *)
  match exec_spawn cmd cwd [ "GIT_OPTIONAL_LOCKS=0"; "GIT_TERMINAL_PROMPT=0"; "OL_EXEC=" ^ string_of_int id ] input with
  | h -> Hashtbl.replace jobs h (id, to_page)
  | exception Failure m ->
      if to_page then Queue.add ("piped", [ vint id; vint (-1) ]) pending
      else Queue.add ("exec_done", [ vint id; vint (-1); vstr m ]) pending

let kill (p : proc) =
  Hashtbl.remove procs p.id;
  if p.alive then begin
    Hashtbl.add dying p.h ();
    pty_kill p.h
  end

(* the processes the app's pty facts ask for *)
let reconcile (want : (int * (string * string)) list) =
  Hashtbl.iter
    (fun id p ->
      match List.assoc_opt id want with
      | Some (cmd, cwd) when cmd = p.cmd && cwd = p.cwd -> ()
      | Some (cmd, cwd) ->
          if trace then Printf.printf "restarting %d: now %s (in %s)\n%!" id cmd cwd;
          kill p
      | None ->
          if trace then Printf.printf "stopping %d: no pty fact\n%!" id;
          kill p; Hashtbl.remove hist id; Hashtbl.remove snapshots id)
    (Hashtbl.copy procs);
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

let random_token () =
  Random.self_init ();
  String.init 32 (fun _ -> "0123456789abcdef".[Random.int 16])

let start_cli () =
  match cli_start () with
  | port ->
      cli_token := random_token ();
      (try
         mkdir_p data_dir;
         write_file (cli_file ()) (Printf.sprintf "{\"port\":%d,\"token\":\"%s\"}\n" port !cli_token)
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
  | tok :: words when tok = !cli_token && !cli_token <> "" -> (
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
            print_string out;
            exit (if String.length out >= 6 && String.sub out 0 6 = "error:" then 1 else 0)
          with Unix.Unix_error (e, _, _) ->
            Printf.eprintf "%s is not running (%s)\n" !app.Olart.app_name (Unix.error_message e);
            exit 1)
      | _ ->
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

let open_window wid title =
  if native then begin
    Hashtbl.replace windows wid { wid; wtitle = title; primed = true; sent = ""; page_cache = Page_cache.create () };
    nw_create wid title !started
  end
  else begin
  wv_create wid (flag "--debug") title !started;
  List.iter (wv_bind wid)
    [ "__ol_tick"; "__ol_pty_input"; "__ol_pty_resize"; "__ol_pty_snapshot"; "__ol_window"; "__ol_open"; "__ol_term" ];
  Hashtbl.replace windows wid { wid; wtitle = title; primed = false; sent = ""; page_cache = Page_cache.create () };
  unpaged := wid :: !unpaged
  end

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

let value_json = function
  | C.VInt z -> Z.to_string z
  | C.VStr s -> json_string s
  | C.VBool b -> if b then "true" else "false"
  | _ -> "null"

let fact name vs : C.fact = (Olart.intern name, vs)
let rows_of out name = List.filter_map (fun ((r, vs) : C.fact) -> if r = name then Some vs else None) out

(* how far local time is ahead of UTC, in ms (daylight saving included) *)
let tz_offset () =
  let t = Unix.time () in
  let l = fst (Unix.mktime (Unix.localtime t)) and g = fst (Unix.mktime (Unix.gmtime t)) in
  int_of_float (l -. g) * 1000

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

(* ---------- --native: terminals ----------

   A page in the web view draws a terminal with a widget (term.js, with
   xterm.js). Drawn by olr, a terminal is part of the page: each process's
   screen is kept here (Vt), and drawn into the <ol-term pty=ID> element as
   rows of runs of text, each run an element with its colors; olr lays them
   out and paints them like any other. The renderer reports the element's
   size (the process's terminal is resized to fit) and what is typed while it
   has the focus (written to the process). *)

let vt_of id =
  match Hashtbl.find_opt vts id with
  | Some v -> v
  | None ->
      let v = let c, r = match Hashtbl.find_opt sizes id with Some s -> s | None -> (100, 30) in Vt.create c r in
      Hashtbl.replace vts id v;
      (* OL_VT_DEMO (tests): what a terminal shows before its process prints *)
      (match Sys.getenv_opt "OL_VT_DEMO" with
       | Some s -> Vt.feed v (String.concat "\r\n" (String.split_on_char '|' s))
       | None -> ());
      v

let term_fs = 13 (* px *)
let term_lh = 17
let term_pad_x = 10
let term_pad_y = 6

(* a monospace cell's width, in 1/100 px *)
let cell_w = lazy (nw_measure 2 "M" * term_fs / 10)

(* term.js's themes: the palette, the text and the background *)
let dark =
  ( [| 0x1b2028; 0xf2777a; 0x99cc99; 0xffcc66; 0x6699cc; 0xcc99cc; 0x66cccc; 0xd3d0c8;
       0x5c6370; 0xff8f91; 0xb5e3a8; 0xffd98a; 0x8fb8e8; 0xe0b3e0; 0x8fe3e3; 0xf2f0ec |],
    0xd6dbe4, 0x0e1116 )

let light =
  ( [| 0x1f2430; 0xc8323c; 0x2e8a4a; 0xa86f0c; 0x2f63b4; 0x9a44a8; 0x1f8790; 0x8a909c;
       0x5c6370; 0xe0454f; 0x3aa35c; 0xc4841a; 0x4479cc; 0xb25cc0; 0x2aa1ab; 0xb8bdc7 |],
    0x1f2430, 0xfbfbfc )

(* the terminals drawn in the light theme (their element's theme="light") *)
let light_terms : (int, unit) Hashtbl.t = Hashtbl.create 4

(* a color of terminal id's screen as #rrggbb (-1, 256, 257: the defaults) *)
let rgb ?(id = 0) c ~fg =
  let palette, term_fg, term_bg = if Hashtbl.mem light_terms id then light else dark in
  let v =
    if c < 0 || c = 256 || c = 257 then (if (fg && c <> 256) || c = 257 then term_fg else term_bg)
    else if c >= 0x1000000 then c - 0x1000000
    else if c < 16 then palette.(c)
    else if c < 232 then
      let c = c - 16 in
      let lv x = if x = 0 then 0 else 55 + (x * 40) in
      (lv (c / 36) lsl 16) lor (lv (c / 6 mod 6) lsl 8) lor lv (c mod 6)
    else
      let g = 8 + ((c - 232) * 10) in
      (g lsl 16) lor (g lsl 8) lor g
  in
  Printf.sprintf "#%06x" v

(* each terminal's selection: where the pointer went down and where it is,
   in cells of the rows shown *)
let selections : (int, (int * int) * (int * int)) Hashtbl.t = Hashtbl.create 4

let ordered ((c0, r0), (c1, r1)) = if r0 < r1 || (r0 = r1 && c0 <= c1) then ((c0, r0), (c1, r1)) else ((c1, r1), (c0, r0))

(* the selected text, a line per row *)
let selected_text id =
  match Hashtbl.find_opt selections id with
  | None -> ""
  | Some sel ->
      let (c0, r0), (c1, r1) = ordered sel in
      let rows = Vt.shown_rows (vt_of id) in
      let line r a b =
        let row = rows.(r) in
        let buf = Buffer.create 80 in
        for c = max 0 a to min (Array.length row - 1) b do Buffer.add_string buf row.(c).Vt.ch done;
        let s = Buffer.contents buf in
        let n = ref (String.length s) in
        while !n > 0 && s.[!n - 1] = ' ' do decr n done;
        String.sub s 0 !n
      in
      String.concat "\r\n"
        (List.init (max 0 (min (Array.length rows - 1) r1 - r0 + 1)) (fun k ->
             let r = r0 + k in
             line r (if r = r0 then c0 else 0) (if r = r1 then c1 else max_int)))

(* A terminal's screen as display-list operations (as display_list makes
   them: (z, layer), line), drawn in the box the renderer gave its element:
   backgrounds, runs of text, the cursor. *)
let term_ops id ~z ~x ~y ~clip:(c0, c1, c2, c3) =
  let v = vt_of id in
  let cw = Lazy.force cell_w in
  let x0 = x + (term_pad_x * 100) and y0 = y + (term_pad_y * 100) and lh = term_lh * 100 in
  (* the box's own padding box clips it too *)
  let clip = Printf.sprintf "%d %d %d %d" (max c0 x) (max c1 y) c2 c3 in
  let col = ref 0 and ops = ref [] in
  let color c ~fg = 0xFF000000 lor int_of_string ("0x" ^ String.sub (rgb ~id c ~fg) 1 6) in
  List.iteri
    (fun r runs ->
      col := 0;
      List.iter
        (fun (text, fg, bg, bold) ->
          let n = Vt.glyph_count text in
          let rx = x0 + (!col * cw) and ry = y0 + (r * lh) in
          if bg <> -1 then
            ops := ((z, 3), Printf.sprintf "F %d %d %d %d %d 0 %s" rx ry (n * cw) lh (color bg ~fg:false) clip) :: !ops;
          if String.trim text <> "" then
            ops :=
              ( (z, 4),
                Printf.sprintf "T %d %d %d %d %d %d 0 %s %d:%s" rx ry lh (if bold then 3 else 2) (term_fs * 100)
                  (color fg ~fg:true) clip (String.length text) text )
              :: !ops;
          col := !col + n)
        runs)
    (Vt.runs v);
  (match Vt.cursor v with
   | Some (cx, cy) ->
       ops := ((z, 6), Printf.sprintf "F %d %d %d %d %d 0 %s" (x0 + (cx * cw)) (y0 + (cy * lh)) cw lh 0x8Cf5c06f clip) :: !ops
   | None -> ());
  (match Hashtbl.find_opt selections id with
   | Some sel when fst sel <> snd sel ->
       let (c0, r0), (c1, r1) = ordered sel in
       for r = r0 to r1 do
         let a = if r = r0 then c0 else 0 and b = if r = r1 then c1 else v.Vt.cols - 1 in
         ops := ((z, 5), Printf.sprintf "F %d %d %d %d %d 0 %s" (x0 + (a * cw)) (y0 + (r * lh)) ((b - a + 1) * cw) lh 0x662f6a9b clip) :: !ops
       done
   | _ -> ());
  !ops

(* every terminal on a page: (kind, key) -> process id *)
let terms_in page =
  let tags = Hashtbl.create 16 in
  List.iter
    (function
      | "pnode", [ C.VStr k; C.VInt y; _; _; _; C.VStr t ] when t = "ol-term" -> Hashtbl.replace tags (k, y) ()
      | _ -> ())
    page;
  List.filter_map
    (function
      | "pattr", [ C.VStr k; C.VInt y; C.VStr "pty"; C.VStr v ] when Hashtbl.mem tags (k, y) -> (
          match int_of_string_opt v with Some id -> Some ((k, y), id) | None -> None)
      | _ -> None)
    page

(* The OL terminal program is defined below the app renderer. These hooks
   embed its page and deliver widget inputs without a second emulator. *)
module Terminal_page = Olnative_term.Terminal_page
let native_term_page : (int -> C.fact list) ref = ref (fun _ -> [])
let native_term_event : (int -> (string * C.value list) list -> unit) ref = ref (fun _ _ -> ())
let native_terms_revision = ref 0
let program_terms page = if !app.Olart.terminal = None then [] else Terminal_page.mounts page
let embed_terms page =
  match program_terms page with
  | [] -> page
  | ts -> page @ List.concat_map (fun ((_, id) as mount) -> Terminal_page.embed mount (!native_term_page id)) ts

(* the terminals' boxes, each drawn by the host, with what the element shows
   behind it *)
let mark_light page ts =
  List.iter
    (fun ((k, y), id) ->
      if List.mem ("pattr", [ C.VStr k; C.VInt y; C.VStr "theme"; C.VStr "light" ]) page then Hashtbl.replace light_terms id ()
      else Hashtbl.remove light_terms id)
    ts

let term_styles ts =
  List.map
    (fun ((k, y), id) ->
      ( "pattr",
        [ C.VStr k; C.VInt y; vstr "style";
          vstr (Printf.sprintf "background-color: %s; color: %s" (rgb ~id (-1) ~fg:false) (rgb ~id (-1) ~fg:true)) ] ))
    ts

let with_terms page =
  let ts = terms_in page in
  mark_light page ts;
  embed_terms page @ term_styles ts

(* each window's renderer page, by the app's page it came from: the same
   list while neither it nor its terminals' colours change *)
let page_memo = Hashtbl.create 4

(* what the renderer said of the terminals: their sizes, and what was typed into them *)
(* a window is being resized (between WM_ENTERSIZEMOVE and WM_EXITSIZEMOVE),
   and the terminal sizes its processes get when it ends *)
let sizing = ref false
let held_sizes : (int, int * int) Hashtbl.t = Hashtbl.create 4

let term_focus : (int, int option) Hashtbl.t = Hashtbl.create 4
let term_cells : (int, int * int) Hashtbl.t = Hashtbl.create 8
let term_widths : (int, int) Hashtbl.t = Hashtbl.create 4
let term_wheels : ((int * int), int) Hashtbl.t = Hashtbl.create 8

let program_term_outputs ?(pasting = false) wid page out event =
  let ts = program_terms page in
  let id_of k y = List.assoc_opt (k, y) ts in
  let emit id name args = !native_term_event id [name, args] in
  let focus = List.find_map (function
    | "widget_focused", [C.VStr k; C.VInt y] -> id_of k y | _ -> None) out in
  let old = Option.value ~default:None (Hashtbl.find_opt term_focus wid) in
  if old <> focus then begin
    Option.iter (fun id -> emit id "focus" [C.VBool false]) old;
    Option.iter (fun id -> emit id "focus" [C.VBool true]) focus;
    Hashtbl.replace term_focus wid focus
  end;
  List.iter (function
    | "widget_cell", [C.VStr k; C.VInt y; C.VInt font; C.VInt size; C.VInt lh; C.VInt w; C.VInt h] ->
        Option.iter (fun id ->
          let font = Z.to_int font in
          let advance = match Hashtbl.find_opt term_widths font with
            | Some w -> w
            | None -> let w = nw_measure font "M" in Hashtbl.replace term_widths font w; w in
          let cw = max 1 (advance * Z.to_int size / 1000) in
          let lh = max 1 (Z.to_int lh) in
          Hashtbl.replace term_cells id (cw, lh);
          let cols = max 2 (Z.to_int w / cw) and rows = max 1 (Z.to_int h / lh) in
          if Hashtbl.find_opt sizes id <> Some (cols, rows) then begin
            Hashtbl.replace sizes id (cols, rows);
            emit id "size" [vint cols; vint rows];
            if !sizing then Hashtbl.replace held_sizes id (cols, rows)
            else match Hashtbl.find_opt procs id with Some p when p.alive -> pty_resize p.h cols rows | _ -> ()
          end) (id_of k y)
    | "widget_typed", [C.VStr k; C.VInt y; C.VStr text] ->
        Option.iter (fun id ->
          if pasting then emit id "paste" [vstr text]
          else emit id "key" [vstr ""; vint 0; vstr text]) (id_of k y)
    | "widget_key", [C.VStr k; C.VInt y; C.VStr combo] ->
        Option.iter (fun id ->
          if combo = "mod+v" || combo = "mod+shift+v" || combo = "shift+insert" then
            emit id "paste" [vstr (clipboard_text ())]
          else emit id "key" (Terminal_page.key combo)) (id_of k y)
    | "widget_wheel", [C.VStr k; C.VInt y; C.VInt dy] ->
        Option.iter (fun id ->
          let cw, lh = Option.value ~default:(800, 1600) (Hashtbl.find_opt term_cells id) in
          let point = List.find_map (function "wheel", [C.VInt x; C.VInt y; _] -> Some (Z.to_int x * 100, Z.to_int y * 100) | _ -> None) event in
          let origin = List.find_map (function
            | "widget_geo", [C.VStr k'; C.VInt y'; _; C.VInt x; C.VInt yy; _; _; _; _; _; _] when k = k' && Z.equal y y' -> Some (Z.to_int x, Z.to_int yy)
            | _ -> None) out in
          let col, row = match point, origin with Some (x,y), Some (x0,y0) -> max 0 ((x-x0)/cw), max 0 ((y-y0)/lh) | _ -> 0,0 in
          let d = Z.to_int dy in
          let old = Option.value ~default:0 (Hashtbl.find_opt term_wheels (wid,id)) in
          let old = if (old > 0 && d > 0) || (old < 0 && d < 0) then 0 else old in
          let delta = old - d * 100 and unit = max 1 (lh * 3 / 2) in
          let lines = delta / unit in
          Hashtbl.replace term_wheels (wid,id) (delta mod unit);
          if lines <> 0 then emit id "wheel" [vint lines; vint col; vint row]) (id_of k y)
    | _ -> ()) out

let term_outputs page out =
  let ts = terms_in page in
  let id_of k y = List.assoc_opt (k, y) ts in
  let proc id = match Hashtbl.find_opt procs id with Some p when p.alive -> Some p | _ -> None in
  List.iter
    (fun ((r, vs) : C.fact) ->
      match (r, vs) with
      | "widget_geo", [ C.VStr k; C.VInt y; _; _; _; C.VInt w; C.VInt h; _; _; _; _ ] -> (
          match id_of k y with
          | Some id ->
              let cw = max 1 (Lazy.force cell_w) in
              let cols = max 2 ((Z.to_int w - (2 * term_pad_x * 100)) / cw) in
              let rows = max 1 ((Z.to_int h - (2 * term_pad_y * 100)) / (term_lh * 100)) in
              let v = vt_of id in
              if cols <> v.Vt.cols || rows <> v.Vt.rows then begin
                Vt.resize v cols rows;
                Hashtbl.replace sizes id (cols, rows);
                (* while a window is being resized the process waits: each
                   size would have it draw its screen again *)
                if !sizing then Hashtbl.replace held_sizes id (cols, rows)
                else match proc id with Some p -> pty_resize p.h cols rows | None -> ()
              end
          | None -> ())
      | "widget_typed", [ C.VStr k; C.VInt y; C.VStr s ] -> (
          (match id_of k y with Some id -> (vt_of id).Vt.back <- 0; Hashtbl.remove selections id | None -> ());
          match Option.bind (id_of k y) proc with
          | Some p -> p.last_input <- now (); pty_write p.h s
          | None -> ())
      | "widget_pointer", [ C.VStr k; C.VInt y; C.VInt phase; C.VInt px; C.VInt py ] -> (
          match id_of k y with
          | Some id ->
              let v = vt_of id in
              let cw = max 1 (Lazy.force cell_w) in
              let cell =
                ( max 0 (min (v.Vt.cols - 1) ((Z.to_int px - (term_pad_x * 100)) / cw)),
                  max 0 (min (v.Vt.rows - 1) ((Z.to_int py - (term_pad_y * 100)) / (term_lh * 100))) )
              in
              (match (Z.to_int phase, Hashtbl.find_opt selections id) with
               | 0, _ -> Hashtbl.replace selections id (cell, cell)
               | _, Some (a, _) -> Hashtbl.replace selections id (a, cell)
               | _, None -> ());
              (match Hashtbl.find_opt selections id with
               | Some (a, b) when Z.to_int phase = 2 && a = b -> Hashtbl.remove selections id
               | _ -> ());
              terms_dirty := true
          | None -> ())
      | "widget_wheel", [ C.VStr k; C.VInt y; C.VInt dy ] -> (
          match id_of k y with
          | Some id ->
              let d = Z.to_int dy in
              Vt.scroll_back (vt_of id) (if d > 0 then - max 1 (d / 16) else if d < 0 then max 1 (- d / 16) else 0);
              terms_dirty := true
          | None -> ())
      | "widget_key", [ C.VStr k; C.VInt y; C.VStr "mod+c" ] when (match id_of k y with Some id -> Hashtbl.mem selections id | None -> false) -> (
          (* Ctrl+C with a selection copies it (and sends nothing) *)
          match id_of k y with
          | Some id ->
              nw_set_clipboard (selected_text id);
              Hashtbl.remove selections id;
              terms_dirty := true
          | None -> ())
      | "widget_key", [ C.VStr k; C.VInt y; C.VStr combo ] -> (
          match id_of k y with
          | Some id -> (
              match (proc id, Vt.key_bytes (vt_of id) combo) with
              | Some p, Some b -> p.last_input <- now (); pty_write p.h b
              | _ -> ())
          | None -> ())
      | _ -> ())
    out

(* ---------- --native: pages drawn by olr ----------

   Each window has its own copy of the renderer (its own pointer, focus,
   scroll offsets and typed text), run with incremental ticks. A window's
   tick gives it the app's page for that window, the page shell's stylesheet
   (on its first tick), the window's size, every glyph width measured so far
   and at most one event; it gives back a display list, glyphs to measure
   (measured, then it runs again), and events for the app. *)

(* the compiled renderer (ol build olr.ol olr.olc): OLR_OLC, or olr.olc beside
   the program *)
let olr =
  lazy
    (let path =
       match Sys.getenv_opt "OLR_OLC" with
       | Some p -> p
       | None -> Filename.concat (Filename.dirname Sys.executable_name) "olr.olc"
     in
     Olart.decode (read_file path))

(* The renderer's engine is chosen apart from the app's: OLR_BACKEND (native:
   the incremental evaluator; wasm; check: wasm, each tick compared with the
   reference tick), and OLR_WASM_DIR, a directory of modules compiled ahead
   (ol_wasm). Desktop_engine reads its mode and directory when it is called. *)
let olr_mode =
  match Sys.getenv_opt "OLR_BACKEND" with
  | Some "wasm" -> Desktop_engine.Wasm
  | Some "check" -> Desktop_engine.Check
  | Some "native" | None -> Desktop_engine.Native
  | Some x -> failwith ("unknown OLR_BACKEND: " ^ x)

let with_olr_engine f =
  let m = !Desktop_engine.mode and dir = !Desktop_engine.module_dir in
  Desktop_engine.mode := olr_mode;
  Desktop_engine.module_dir := Sys.getenv_opt "OLR_WASM_DIR";
  Fun.protect ~finally:(fun () -> Desktop_engine.mode := m; Desktop_engine.module_dir := dir) f

(* the page shell's stylesheets, in order *)
let shell_css () =
  let p = !app.Olart.page in
  let low = String.lowercase_ascii p in
  let b = Buffer.create 4096 in
  let find sub i =
    let n = String.length sub in
    let rec go i = if i + n > String.length low then -1 else if String.sub low i n = sub then i else go (i + 1) in
    go i
  in
  let rec go i =
    match find "<style" i with
    | -1 -> ()
    | j -> (
        match String.index_from_opt low j '>' with
        | None -> ()
        | Some e -> (
            match find "</style" (e + 1) with
            | -1 -> ()
            | k ->
                Buffer.add_string b (String.sub p (e + 1) (k - e - 1));
                Buffer.add_char b '\n';
                go k))
  in
  go 0;
  Buffer.contents b

type rwin = {
  mutable engine : Desktop_engine.t option;
  mutable fresh : bool;
  mutable maxd : bool;
  mutable sent_page : (string * C.value list) list option; (* the page it last got *)
  mutable sent_glyphs : int; (* how many glyph widths it last got *)
  mutable again_due : bool; (* its hover is to be settled by another draw *)
}

let rwins : (int, rwin) Hashtbl.t = Hashtbl.create 4

let rwin_of wid =
  match Hashtbl.find_opt rwins wid with
  | Some r -> r
  | None ->
      let r = { engine = None; fresh = true; maxd = false; sent_page = None; sent_glyphs = -1; again_due = false } in
      Hashtbl.replace rwins wid r;
      r

(* glyph widths (1/1000 em) by font and glyph, as the host measured them *)
let glyph_cache = Olglyphs.Glyph_cache.create nw_measure
let glyph_w = Olglyphs.Glyph_cache.widths glyph_cache

(* Glyphs measured, in each of the renderer's four fonts, before it asks for
   them: printable ASCII, the other characters of the page's text and
   attributes, and the characters and escapes of the shell's stylesheet
   (icons as CSS content, "\E921", kept as written). A page is then laid out
   once, with its widths, not again when they come. *)
let measure_all g = Olglyphs.Glyph_cache.premeasure glyph_cache g

let ascii_measured = ref false
let css_scanned = ref ""

let premeasured = ref []

let premeasure ~css page =
  (* a page already scanned has nothing new *)
  if page != !premeasured then begin
  premeasured := page;
  if not !ascii_measured then begin
    ascii_measured := true;
    for c = 32 to 126 do measure_all (String.make 1 (Char.chr c)) done
  end;
  (* each character (UTF-8 sequence) past ASCII, as olr's glyphs splits text *)
  let scan s =
    let n = String.length s in
    let i = ref 0 in
    while !i < n do
      let c = Char.code s.[!i] in
      let len = if c < 0x80 then 1 else if c < 0xE0 then 2 else if c < 0xF0 then 3 else 4 in
      if c >= 0x80 && !i + len <= n then measure_all (String.sub s !i len);
      i := !i + len
    done
  in
  List.iter
    (fun (r, vs) ->
      match (r, vs) with
      | "ptext", [ _; _; C.VStr s ] | "pattr", [ _; _; _; C.VStr s ] -> scan s
      | _ -> ())
    page;
  if css != !css_scanned then begin
    css_scanned := css;
    scan css;
    let hex c = (c >= '0' && c <= '9') || (c >= 'a' && c <= 'f') || (c >= 'A' && c <= 'F') in
    let n = String.length css in
    String.iteri
      (fun i c ->
        if c = '\\' then begin
          let j = ref (i + 1) in
          while !j < n && !j - i <= 6 && hex css.[!j] do incr j done;
          if !j > i + 1 then measure_all (String.sub css i (!j - i))
        end)
      css
  end
  end

let rtrace = Sys.getenv_opt "OL_NATIVE_TRACE" <> None

(* the app's page for a window, as the renderer's inputs *)
let page_facts out =
  List.filter_map
    (fun ((r, vs) : C.fact) ->
      match r with "node" -> Some ("pnode", vs) | "text" -> Some ("ptext", vs) | "attr" -> Some ("pattr", vs) | _ -> None)
    out

(* One draw of a window: renderer ticks until it has every glyph it needs
   and its hover and focus have settled (at most five); the last one's
   outputs, and the app's events from all of them. *)

(* the clock olr's animations run by (ms since the start). OL_ANIM_MS (for
   screenshots): a fixed time, a whole number of the page's cycles (17.6 s:
   1.1 s and 1.6 s) further each draw, so one-off animations are over and
   repeating ones are where that time puts them *)
let anim_epoch = pclock ()
let anim_fixed = Option.bind (Sys.getenv_opt "OL_ANIM_MS") int_of_string_opt
let anim_draws = ref 0
let anim_now () =
  match anim_fixed with
  | Some t -> t + (!anim_draws * 176000)
  | None -> int_of_float ((pclock () -. anim_epoch) *. 1000.)

let olr_draw ?(defer = false) wid ~size ~page ~event =
  let rw = rwin_of wid in
  let t0 = pclock () in
  let prog = (Lazy.force olr).Olart.prog in
  if rtrace && rw.fresh then Printf.printf "olr decoded: %.1f ms\n%!" ((pclock () -. t0) *. 1000.);
  let measure_needs out =
    List.iter
      (fun ((r, vs) : C.fact) ->
        match (r, vs) with
        | "need_glyph", [ C.VInt f; C.VStr g ] ->
            let f = Z.to_int f in
            Olglyphs.Glyph_cache.need glyph_cache f g
        | _ -> ())
      out
  in
  let t0 = pclock () in
  let css = if rw.fresh then shell_css () else !css_scanned in
  premeasure ~css page;
  if rtrace then Printf.printf "olr glyphs measured: %.1f ms (%d)\n%!" ((pclock () -. t0) *. 1000.) (Hashtbl.length glyph_w);
  let rec go n ev acc =
    let r = vint (next_rid ()) in
    let w, h = size in
    let facts =
      (if rw.fresh then [ ("sheet", [ vstr css ]) ] else [])
      @ [ ("viewport", [ vint w; vint h ]); ("anow", [ vint (incr anim_draws; anim_now ()) ]) ]
      @ (if rw.maxd then [ ("maximized", []) ] else [])
      (* the glyph widths and the page when they changed (olr keeps the last ones) *)
      @ (if Hashtbl.length glyph_w = rw.sent_glyphs then []
         else begin
           rw.sent_glyphs <- Hashtbl.length glyph_w;
           ("glyphs_sent", []) :: Hashtbl.fold (fun (f, g) gw l -> ("glyph", [ vint f; vstr g; vint gw ]) :: l) glyph_w []
         end)
      @ (if (match rw.sent_page with Some p -> p == page || p = page | None -> false) then []
         else begin
           rw.sent_page <- Some page;
           ("page_sent", []) :: page
         end)
      @ ev
    in
    let inputs = List.map (fun (nm, vs) -> (Olart.intern nm, r :: vs)) facts in
    (* OL_NATIVE_DUMP=FILE: each tick's facts, as olr_tool reads them *)
    (match Sys.getenv_opt "OL_NATIVE_DUMP" with
     | Some f ->
         let oc = open_out_gen [ Open_append; Open_creat; Open_binary ] 0o644 f in
         output_string oc
           ("(" ^ String.concat "
" (List.map (fun (nm, vs) -> Olart.to_string (Olart.L (Olart.A nm :: List.map Olart.value_sx vs))) facts) ^ ")
");
         close_out oc
     | None -> ());
    let t0 = pclock () in
    let gc0 = if rtrace then Some (Gc.quick_stat ()) else None in
    let res =
      with_olr_engine (fun () ->
          let e =
            match rw.engine with
            | Some e -> e
            | None -> Desktop_engine.create fuel prog (C.add_facts (Lazy.force olr).Olart.init [])
          in
          match Desktop_engine.tick e inputs with
          | Some (((e', _), _), out) ->
              rw.engine <- Some e';
              Some out
          | None -> None)
    in
    match res with
    | None ->
        prerr_endline "olr: a tick did not reach a fixpoint";
        (acc, [])
    | Some out ->
        rw.fresh <- false;
        if rtrace then
          Printf.printf "olr tick (window %d): %.1f ms, %d outputs%s\n%!" wid ((pclock () -. t0) *. 1000.) (List.length out)
            (match gc0 with
             | Some g0 ->
                 let g1 = Gc.quick_stat () in
                 Printf.sprintf " (gc: %d major, %d minor, heap %d MB)" (g1.Gc.major_collections - g0.Gc.major_collections)
                   (g1.Gc.minor_collections - g0.Gc.minor_collections) (g1.Gc.heap_words * 8 / 1048576)
             | None -> "");
        let mine ((r, _) : C.fact) =
          (String.length r > 4 && String.sub r 0 4 = "app_") || r = "win_action" || r = "widget_typed" || r = "widget_key"
          || r = "widget_wheel" || r = "widget_pointer"
        in
        let acc = acc @ List.filter mine out in
        let needs = List.exists (fun ((r, _) : C.fact) -> r = "need_glyph") out in
        let again = List.exists (fun ((r, _) : C.fact) -> r = "again") out in
        if needs then measure_needs out;
        if rtrace && (needs || again) then
          Printf.printf "  again:%s\n%!"
            (String.concat ""
               (List.filter_map
                  (fun ((r, vs) : C.fact) ->
                    match (r, vs) with
                    | "need_glyph", [ C.VInt f; C.VStr g ] -> Some (Printf.sprintf " glyph %s %S" (Z.to_string f) g)
                    | "again", _ -> Some " again"
                    | _ -> None)
                  out));
        (* ~defer: drawn as it is, hover settled by the next draw *)
        if (needs || (again && not defer)) && n < 4 then go (n + 1) [] acc
        else begin
          rw.again_due <- defer && again && not needs;
          (acc, out)
        end
  in
  go 0 event []

(* ---------- --native: pages of typed tags, drawn by Nui ----------

   A page written in typed tags (<Row>, <Label>, <Terminal>: Uitags) is laid
   out and painted by Nui (runtime/nativeui), with no HTML or CSS and no
   renderer program. It reports what olr does (the app's events, where the
   terminals are, the cursor), so the rest of this file is the same for both.
   OLR_OLC names olr's compiled program: with it set, olr draws instead. *)
let use_nui = Sys.getenv_opt "OLR_OLC" = None
let nuis : (int, Nui.t) Hashtbl.t = Hashtbl.create 4
let nui_ops : (int, string list) Hashtbl.t = Hashtbl.create 4
let nui_settled = ref false

let nui_of wid =
  match Hashtbl.find_opt nuis wid with
  | Some u -> u
  | None ->
      let u = Nui.create ~measure:nw_measure in
      u.Nui.set_clipboard <- nw_set_clipboard;
      (* A terminal's screen, from its program's page (std/term.ol): a row is
         the element trow[y], and holds its runs of text, tsp[y * 1000 + k],
         each with its style. A run starts where the ones before it end. Kept
         while the page is the same list. *)
      let last : (int, C.fact list * (int * int * string * string) list) Hashtbl.t = Hashtbl.create 4 in
      u.Nui.term_spans <-
        (fun id ->
          let pg = !native_term_page id in
          match Hashtbl.find_opt last id with
          | Some (pg0, spans) when pg0 == pg -> spans
          | _ ->
              let texts = Hashtbl.create 64 and styles = Hashtbl.create 64 in
              List.iter
                (function
                  | "text", [ C.VStr "tsp"; C.VInt k; C.VStr t ] -> Hashtbl.replace texts (Z.to_int k) t
                  | "attr", [ C.VStr "tsp"; C.VInt k; C.VStr "style"; C.VStr st ] -> Hashtbl.replace styles (Z.to_int k) st
                  | _ -> ())
                pg;
              let keys = List.sort compare (Hashtbl.fold (fun k _ acc -> k :: acc) texts []) in
              let glyphs t = let n = ref 0 in String.iter (fun c -> if Char.code c land 0xc0 <> 0x80 then incr n) t; !n in
              let row = ref (-1) and col = ref 0 in
              let spans =
                List.map
                  (fun k ->
                    let y = k / 1000 in
                    if y <> !row then (row := y; col := 0);
                    let t = Hashtbl.find texts k in
                    let at = !col in
                    col := !col + glyphs t;
                    (y, at, t, Option.value ~default:"" (Hashtbl.find_opt styles k)))
                  keys
              in
              if Sys.getenv_opt "OL_NUI_TERM_TRACE" <> None then
                Printf.printf "terminal %d: %d facts, %d runs%s
%!" id (List.length pg) (List.length spans)
                  (match List.find_opt (fun (_, _, t, _) -> String.trim t <> "") spans with
                   | Some (y, c, t, st) -> Printf.sprintf "; first: row %d col %d %S style %S" y c t st
                   | None -> "; all blank");
              Hashtbl.replace last id (pg, spans);
              spans);
      Hashtbl.replace nuis wid u;
      u

let nui_draw ?(pasting = false) ?(set_text = []) wid ~size ~page ~event =
  let u = nui_of wid in
  let i = function C.VInt z -> Z.to_int z | _ -> 0 in
  let events =
    List.filter_map
      (fun ((name, vs) : string * C.value list) ->
        match (name, vs) with
        | "mouse", [ x; y ] -> Some (Nui.Move (i x, i y))
        | "press", [ x; y ] -> Some (Nui.Press (i x, i y))
        | "release", [ x; y ] -> Some (Nui.Release (i x, i y))
        | "dblpress", [ x; y ] -> Some (Nui.Double (i x, i y))
        | "wheel", [ x; y; d ] -> Some (Nui.Wheel (i x, i y, i d))
        | "leave", [] -> Some Nui.Leave
        | "typed", [ C.VStr t ] -> Some (if pasting then Nui.Paste t else Nui.Typed t)
        | "keypress", [ C.VStr k ] -> Some (Nui.Key k)
        | "select_pick", [ C.VStr k; C.VInt y; C.VStr v ] -> Some (Nui.Pick (k, Z.to_string y, v))
        | _ -> None)
      event
  in
  (* (the page first: a field the app sets may be new on it) *)
  if set_text <> [] then begin
    Nui.set_page u page;
    List.iter
      (function
        | C.VStr k :: C.VInt key :: C.VStr v :: rest ->
            let a, b = match rest with [ C.VInt a; C.VInt b ] -> (Z.to_int a, Z.to_int b) | _ -> (String.length v, String.length v) in
            Nui.set_text u k (Z.to_string key) v a b
        | _ -> ())
      set_text
  end;
  u.Nui.now <- anim_now ();
  let ops, out = Nui.draw u ~size ~page ~events in
  if rtrace then begin
    let g = if Sys.getenv_opt "OL_NUI_LIVE" <> None then Gc.stat () else Gc.quick_stat () in
    if Sys.getenv_opt "OL_NUI_LIVE" <> None then Printf.printf "live %d MB; " (g.Gc.live_words * 8 / 1048576);
    Printf.printf "nui: %d page facts, %d operations; OCaml heap %d MB (top %d MB), %d major collections
%!" (List.length page) (List.length ops)
      (g.Gc.heap_words * 8 / 1048576) (g.Gc.top_heap_words * 8 / 1048576) g.Gc.major_collections
  end;
  Hashtbl.replace nui_ops wid ops;
  (* once the first page is drawn: what starting took (reading the app, its first ticks) is given back *)
  if not !nui_settled then begin
    nui_settled := true;
    Gc.compact ()
  end;
  (* each <Web> on the page: the system's web view in its box (hidden while something lies over the window:
     a dialog, a menu); those the page no longer has are closed. Not for a picture (no window). *)
  if Hashtbl.mem windows wid then begin
    let covered = List.exists (fun ((n : Nui.node), _) -> Nui.on_top n) u.Nui.painted in
    let webs =
      List.filter_map
        (function
          | "web_geo", [ C.VStr k; C.VInt key; x; y; w; h; C.VStr src ] ->
              let id = k ^ ":" ^ Z.to_string key in
              let low = String.lowercase_ascii src in
              let ok = String.length low > 7 && (String.sub low 0 7 = "http://" || String.sub low 0 8 = "https://") in
              if ok then begin
                nw_web wid id (if covered then "0 0 0 0" else Printf.sprintf "%d %d %d %d" (i x) (i y) (i w) (i h)) src;
                Some id
              end
              else None
          | _ -> None)
        out
    in
    nw_web_keep wid (String.concat "
" webs)
  end;
  let mine ((r, _) : C.fact) =
    (String.length r > 4 && String.sub r 0 4 = "app_") || r = "win_action" || r = "widget_typed" || r = "widget_key"
    || r = "widget_wheel" || r = "widget_pointer"
  in
  (List.filter mine out, out)

let nui_display wid = List.mapi (fun k line -> ((Z.of_int k, 0), line)) (Option.value ~default:[] (Hashtbl.find_opt nui_ops wid))

(* a display list, as olr_win.cpp reads it: operations in paint order *)
(* The renderer's layers (what scrolling boxes hold): each one's clip, in
   the layer it is in, and its offset; and the layer of what each box paints
   (by its z). An op of a layer is moved by the offsets of its layer and
   those around it, and clipped to what they let through on the screen. *)
type layers = {
  lmove : (string * Z.t) -> int;                       (* how far up a layer is moved *)
  lclip : (string * Z.t) -> (int * int * int * int) option;  (* its clip on the screen; None: not shown *)
  zlay : Z.t -> string * Z.t;                         (* the layer of a box's ops *)
}

let layers_of out =
  let rects = Hashtbl.create 8 and offs = Hashtbl.create 8 and zl = Hashtbl.create 64 in
  let i = function C.VInt z -> Z.to_int z | _ -> 0 in
  List.iter
    (fun ((r, vs) : C.fact) ->
      match (r, vs) with
      | "layer", [ C.VStr lk; C.VInt ly; C.VStr pk; C.VInt py; x0; y0; x1; y1 ] ->
          Hashtbl.replace rects (lk, ly) ((pk, py), (i x0, i y0, i x1, i y1))
      | "layer_off", [ C.VStr lk; C.VInt ly; dy ] -> Hashtbl.replace offs (lk, ly) (i dy)
      | "zlayer", [ C.VInt z; C.VStr lk; C.VInt ly ] -> Hashtbl.replace zl z (lk, ly)
      | _ -> ())
    out;
  let root = ("", Z.zero) in
  let rec lmove l =
    if l = root then 0
    else
      match Hashtbl.find_opt rects l with
      | Some (p, _) -> (match Hashtbl.find_opt offs l with Some d -> d | None -> 0) + lmove p
      | None -> 0
  in
  let rec lclip l =
    if l = root then Some (min_int / 2, min_int / 2, max_int / 2, max_int / 2)
    else
      match Hashtbl.find_opt rects l with
      | None -> None
      | Some (p, (x0, y0, x1, y1)) -> (
          match lclip p with
          | None -> None
          | Some (a0, b0, a1, b1) ->
              let d = lmove p in
              Some (max x0 a0, max (y0 - d) b0, min x1 a1, min (y1 - d) b1))
  in
  let zlay z = match Hashtbl.find_opt zl (Z.shift_left (Z.shift_right z 2) 2) with Some l -> l | None -> root in
  { lmove; lclip; zlay }

(* an op's place and clip, moved into its layer on the screen (None: not shown) *)
let in_layer ly z ~y ~clip:(c0, c1, c2, c3) =
  let l = ly.zlay z in
  match ly.lclip l with
  | None -> None
  | Some (a0, b0, a1, b1) ->
      let d = ly.lmove l in
      let c = (max c0 a0, max (c1 - d) b0, min c2 a1, min (c3 - d) b1) in
      let c0, c1, c2, c3 = c in
      if c0 >= c2 || c1 >= c3 then None else Some (y - d, c)

let display_ops ?ly out =
  let ly = match ly with Some ly -> ly | None -> layers_of out in
  let i = function C.VInt z -> Z.to_int z | C.VBool b -> if b then 1 else 0 | _ -> 0 in
  let s = string_of_int in
  (* the text runs drawn in grayscale (olr's gray_text), by paint order *)
  let gray = Hashtbl.create 16 in
  List.iter (fun ((r, vs) : C.fact) -> match (r, vs) with "gray_text", [ C.VInt z ] -> Hashtbl.replace gray z () | _ -> ()) out;
  let ops =
    List.filter_map
      (fun ((r, vs) : C.fact) ->
        match (r, vs) with
        | "fill", [ C.VInt z; x; y; w; h; color; rad; c0; c1; c2; c3 ] -> (
            match in_layer ly z ~y:(i y) ~clip:(i c0, i c1, i c2, i c3) with
            | Some (y, (c0, c1, c2, c3)) ->
                Some ((z, 0), String.concat " " ("F" :: List.map s [ i x; y; i w; i h; i color; i rad; c0; c1; c2; c3 ]))
            | None -> None)
        | "gfill", [ C.VInt z; x; y; w; h; rad; kind; a; gx; gy; C.VStr st; o; c0; c1; c2; c3 ] -> (
            match in_layer ly z ~y:(i y) ~clip:(i c0, i c1, i c2, i c3) with
            | Some (y, (c0, c1, c2, c3)) ->
                Some
                  ( (z, 0),
                    Printf.sprintf "G %s %d:%s"
                      (String.concat " " (List.map s [ i x; y; i w; i h; i rad; i kind; i a; i gx; i gy; i o; c0; c1; c2; c3 ]))
                      (String.length st) st )
            | None -> None)
        | "backdrop", [ C.VInt z; x; y; w; h; rad; blur; c0; c1; c2; c3 ] -> (
            (* (before the box's own background: it draws over the blur) *)
            match in_layer ly z ~y:(i y) ~clip:(i c0, i c1, i c2, i c3) with
            | Some (y, (c0, c1, c2, c3)) ->
                Some ((z, -1), String.concat " " ("K" :: List.map s [ i x; y; i w; i h; i rad; i blur; c0; c1; c2; c3 ]))
            | None -> None)
        | "bshadow", [ C.VInt z; x; y; w; h; rad; blur; color; c0; c1; c2; c3 ] -> (
            match in_layer ly z ~y:(i y) ~clip:(i c0, i c1, i c2, i c3) with
            | Some (y, (c0, c1, c2, c3)) ->
                Some ((z, 0), String.concat " " ("B" :: List.map s [ i x; y; i w; i h; i rad; i blur; i color; c0; c1; c2; c3 ]))
            | None -> None)
        | "icon", [ C.VInt z; x; y; w; h; color; C.VStr src; c0; c1; c2; c3 ] -> (
            match in_layer ly z ~y:(i y) ~clip:(i c0, i c1, i c2, i c3) with
            | Some (y, (c0, c1, c2, c3)) ->
                Some
                  ( (z, 0),
                    Printf.sprintf "I %s %d:%s"
                      (String.concat " " (List.map s [ i x; y; i w; i h; i color; c0; c1; c2; c3 ]))
                      (String.length src) src )
            | None -> None)
        | "dstroke", [ C.VInt z; x; y; w; h; width; color; rad; st; c0; c1; c2; c3 ] -> (
            match in_layer ly z ~y:(i y) ~clip:(i c0, i c1, i c2, i c3) with
            | Some (y, (c0, c1, c2, c3)) ->
                Some ((z, 1), String.concat " " ("D" :: List.map s [ i x; y; i w; i h; i width; i color; i rad; i st; c0; c1; c2; c3 ]))
            | None -> None)
        | "stroke", [ C.VInt z; x; y; w; h; width; color; rad; c0; c1; c2; c3 ] -> (
            match in_layer ly z ~y:(i y) ~clip:(i c0, i c1, i c2, i c3) with
            | Some (y, (c0, c1, c2, c3)) ->
                Some ((z, 1), String.concat " " ("S" :: List.map s [ i x; y; i w; i h; i width; i color; i rad; c0; c1; c2; c3 ]))
            | None -> None)
        | "text_run", [ C.VInt z; x; y; lh; C.VStr t; font; size; color; esc; c0; c1; c2; c3; ls ] -> (
            match in_layer ly z ~y:(i y) ~clip:(i c0, i c1, i c2, i c3) with
            | Some (y, (c0, c1, c2, c3)) ->
                (* U: a run with letter spacing, or in grayscale *)
                let g = Hashtbl.mem gray z in
                let sp = if i ls = 0 && not g then "" else " " ^ s (i ls) ^ (if g then " 1" else " 0") in
                Some
                  ( (z, 2),
                    Printf.sprintf "%s %s%s %d:%s" (if sp = "" then "T" else "U")
                      (String.concat " " (List.map s [ i x; y; i lh; i font; i size; i color; i esc; c0; c1; c2; c3 ]))
                      sp (String.length t) t )
            | None -> None)
        | _ -> None)
      out
  in
  List.stable_sort (fun (a, _) (b, _) -> compare a b) ops

let cursor_of out =
  match List.find_map (fun ((r, vs) : C.fact) -> match (r, vs) with "cursor", [ C.VStr c ] -> Some c | _ -> None) out with
  | Some c -> c
  | None -> "default"

(* what each window shows: the renderer's display list, and its terminals
   (process id, paint order, where, clip) *)
let shown : (int, ((Z.t * int) * string) list * (int * Z.t * int * int * (int * int * int * int)) list) Hashtbl.t =
  Hashtbl.create 4

(* the terminals the renderer placed on a page *)
let placed_terms ?ts ?ly page rout =
  let ts = match ts with Some ts -> ts | None -> terms_in page in
  let ly = match ly with Some ly -> ly | None -> layers_of rout in
  List.filter_map
    (fun ((r, vs) : C.fact) ->
      match (r, vs) with
      | "widget_geo", [ C.VStr k; C.VInt y; C.VInt z; C.VInt x; C.VInt yy; C.VInt w; C.VInt h; C.VInt c0; C.VInt c1; C.VInt c2; C.VInt c3 ]
        -> (
          let x = Z.to_int x and yy = Z.to_int yy in
          match List.assoc_opt (k, y) ts with
          | Some id -> (
              let clip = (Z.to_int c0, Z.to_int c1, min (Z.to_int c2) (x + Z.to_int w), min (Z.to_int c3) (yy + Z.to_int h)) in
              match in_layer ly z ~y:yy ~clip with
              | Some (yy, clip) -> Some (id, z, x, yy, clip)
              | None -> None)
          | None -> None)
      | _ -> None)
    rout

(* Widgets other than terminals draw with JavaScript, which runs only in the
   web view: their boxes say so *)
let widget_notes ?(ts = []) page rout =
  let tag_of k y =
    List.find_map
      (function "pnode", [ C.VStr k'; C.VInt y'; _; _; _; C.VStr t ] when k' = k && Z.equal y' y -> Some t | _ -> None)
      page
  in
  List.filter_map
    (fun ((r, vs) : C.fact) ->
      match (r, vs) with
      | "widget_geo", [ C.VStr k; C.VInt y; C.VInt z; C.VInt x; C.VInt yy; C.VInt w; C.VInt h; C.VInt c0; C.VInt c1; C.VInt c2; C.VInt c3 ]
        when Z.to_int w > 4000 && Z.to_int h > 3000 && not (List.mem_assoc (k, y) ts) -> (
          match tag_of k y with
          | Some t when t <> "ol-term" ->
              let msg = Printf.sprintf "<%s> is drawn by a script, which runs in the web view: open the app without --native to see it" t in
              Some
                ( (z, 3),
                  Printf.sprintf "T %d %d 2000 0 1250 %d 0 %s %s %s %s %d:%s" (Z.to_int x + 2000) (Z.to_int yy + 1600) 0x99808898
                    (Z.to_string c0) (Z.to_string c1) (Z.to_string c2) (Z.to_string c3) (String.length msg) msg )
          | _ -> None)
      | _ -> None)
    rout

(* the display list with each terminal's screen in its place *)
let compose (ops, terms) =
  let tops =
    List.concat_map
      (fun (id, z, x, y, clip) -> List.map (fun ((_, layer), l) -> ((z, layer), l)) (term_ops id ~z:0 ~x ~y ~clip))
      terms
  in
  String.concat "\n" (List.map snd (List.stable_sort (fun (a, _) (b, _) -> compare a b) (ops @ tops)))

let paint wid =
  match Hashtbl.find_opt shown wid with
  | Some sh ->
      let t0 = pclock () in
      let l = compose sh in
      let t1 = pclock () in
      (* OL_NATIVE_DLIST=FILE (tests): the last display list drawn *)
      (match Sys.getenv_opt "OL_NATIVE_DLIST" with
       | Some f -> Out_channel.with_open_bin f (fun oc -> output_string oc l)
       | None -> ());
      (* OL_NATIVE_PNG=FILE (tests): the last frame drawn, as a PNG *)
      (match Sys.getenv_opt "OL_NATIVE_PNG" with
       | Some f -> let w, h = nw_size wid in ignore (nw_screenshot l w h f)
       | None -> ());
      nw_paint wid l;
      if rtrace then
        Printf.printf "  compose %.1f ms (%d bytes), draw %.1f ms\n%!" ((t1 -. t0) *. 1000.) (String.length l)
          ((pclock () -. t1) *. 1000.)
  | None -> ()

(* the terminals printed: each window shows them again, as they are now *)
let repaint_terms () = Hashtbl.iter (fun wid _ -> paint wid) shown

(* draw window w, after an event (or none: the app's page changed); the
   app's events that gives *)
(* the title bar's regions, as olr_win.cpp reads them: "D x y w h" where the
   window moves, "N x y w h" where it does not after all *)
let regions_of out =
  String.concat "
"
    (List.filter_map
       (fun ((r, vs) : C.fact) ->
         let nums () = List.map (function C.VInt z -> Z.to_string z | _ -> "0") vs in
         match r with
         | "drag_area" -> Some (String.concat " " ("D" :: nums ()))
         | "no_drag" -> Some (String.concat " " ("N" :: nums ()))
         | _ -> None)
       out)

(* each window's page, kept while the app's program and state stay the same:
   a pointer move or a resize changes neither, only what olr draws *)
let page_cache = Hashtbl.create 4

let window_page wid =
  match Hashtbl.find_opt page_cache wid with
  | Some (a0, s0, out) when a0 == !app && s0 == !state -> Some out
  | _ -> (
      match compute ~boot:false ~viewer:wid [] with
      | None -> None
      | Some (_, _, out) ->
          Hashtbl.replace page_cache wid (!app, !state, out);
          Some out)

let last_rout : (int, C.fact list) Hashtbl.t = Hashtbl.create 4

let rec native_render ?(depth = 0) ?(pasting = false) ?(event = []) ?(set_text = []) (w : win) =
  let t0 = pclock () in
  match window_page w.wid with
  | None -> []
  | Some out ->
      if rtrace then Printf.printf "page: %.1f ms\n%!" ((pclock () -. t0) *. 1000.);
      let st = List.filter_map (function k :: key :: v :: _ -> Some ("settext", [ k; key; v ]) | _ -> None) set_text in
      let page, ts, tpage =
        match Hashtbl.find_opt page_memo w.wid with
        | Some (o, revision, page, ts, sty, tpage) when o == out && revision = !native_terms_revision ->
            let sty' = term_styles ts in
            if sty' = sty then (page, ts, tpage)
            else begin
              let tpage = embed_terms page @ sty' in
              Hashtbl.replace page_memo w.wid (out, !native_terms_revision, page, ts, sty', tpage);
              (page, ts, tpage)
            end
        | _ ->
            let page = page_facts out in
            let ts = terms_in page in
            mark_light page ts;
            let sty = term_styles ts in
            let tpage = embed_terms page @ sty in
            Hashtbl.replace page_memo w.wid (out, !native_terms_revision, page, ts, sty, tpage);
            (page, ts, tpage)
      in
      let terms_revision = !native_terms_revision in
      let tq = pclock () in
      let app_evs, rout =
        if use_nui then nui_draw ~pasting ~set_text w.wid ~size:(nw_size w.wid) ~page ~event
        else olr_draw ~defer:true w.wid ~size:(nw_size w.wid) ~page:tpage ~event:(st @ event)
      in
      let ta = pclock () in
      term_outputs page (List.filter (fun ((r, _) : C.fact) -> r = "widget_geo") rout @ app_evs);
      let widget_state = List.filter (fun (r, _) -> r = "widget_geo" || r = "widget_cell" || r = "widget_focused") rout in
      program_term_outputs ~pasting w.wid page (widget_state @ app_evs) event;
      Hashtbl.replace last_rout w.wid rout;
      let tb = pclock () in
      let ly = layers_of rout in
      let dops = if use_nui then nui_display w.wid else display_ops ~ly rout in
      let tc = pclock () in
      let wn = if use_nui then [] else widget_notes ~ts:(ts @ program_terms page) page rout in
      let td = pclock () in
      let pt = if use_nui then [] else placed_terms ~ts ~ly page rout in
      let te = pclock () in
      Hashtbl.replace shown w.wid (dops @ wn, pt);
      let rg = regions_of rout in
      let tf = pclock () in
      nw_regions w.wid rg;
      let t1 = pclock () in
      if rtrace then
        Printf.printf "  host: before %.2f, draw %.2f, terms %.2f, ops %.2f, notes %.2f, placed %.2f, regions %.2f + %.2f ms
%!" ((tq -. t0) *. 1000.)
          ((ta -. tq) *. 1000.) ((tb -. ta) *. 1000.) ((tc -. tb) *. 1000.) ((td -. tc) *. 1000.) ((te -. td) *. 1000.)
          ((tf -. te) *. 1000.) ((t1 -. tf) *. 1000.);
      paint w.wid;
      if rtrace then Printf.printf "paint: %.1f ms, total %.1f ms (%.0f ms since start)\n%!" ((pclock () -. t1) *. 1000.) ((pclock () -. t0) *. 1000.) ((now () -. t_started) *. 1000.);
      nw_cursor w.wid (cursor_of rout);
      (* a select's menu, where the pointer came up (not for background runs: a
         menu waits for a pick) *)
      if Sys.getenv_opt "OL_DESKTOP_BACKGROUND" = None then
        List.iter
          (fun ((r, vs) : C.fact) ->
            match (r, vs) with
            | "select_menu", [ C.VInt x; C.VInt y; C.VStr items ] -> nw_popup w.wid (Z.to_int x) (Z.to_int y) items
            | _ -> ())
          rout;
      (* an animation's next frame: the window draws again then *)
      nw_anim w.wid
        (List.fold_left
           (fun acc ((r, vs) : C.fact) ->
             match (r, vs) with "anim_wake", [ C.VInt t ] -> max 1 (Z.to_int t - anim_now ()) | _ -> acc)
           (-1) rout);
      let rw = rwin_of w.wid in
      if (rw.again_due || terms_revision <> !native_terms_revision) && depth < 4 then begin
        rw.again_due <- false;
        app_evs @ native_render ~depth:(depth + 1) w
      end
      else app_evs

(* A window's page: what a tick for it derives, its state and outputs dropped;
   with the set_text a tick asked for (sent to every window: only one with
   the field has it). *)
let render_json ?(set_text = []) out =
        let b = Buffer.create 4096 in
        let rel name rows =
          Buffer.add_string b (json_string name);
          Buffer.add_string b ":[";
          List.iteri
            (fun j vs ->
              if j > 0 then Buffer.add_char b ',';
              Buffer.add_char b '[';
              Buffer.add_string b (String.concat "," (List.map value_json vs));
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

let render ?(set_text = []) (w : win) =
  if native then ignore (native_render ~set_text w)
  else if w.primed then
    match Page_cache.resolve ~check:check_page_cache w.page_cache
      ~prog:(a ()).Olart.prog ~state:!state
      ~compute:(fun () -> Option.map (fun (_, _, out) -> out) (compute ~boot:false ~viewer:w.wid [])) with
    | None -> ()
    | Some out ->
        let page = render_json out in
        (* The cache is the page, never transient commands. Repeated set_text
           commands must still be delivered, without invalidating the page. *)
        if page <> w.sent || set_text <> [] then begin
          let js = "olhost._result(" ^ (if set_text = [] then page else render_json ~set_text out) ^ ")" in
          w.sent <- page;
          wv_eval w.wid js
        end

let render_all ?set_text () = Hashtbl.iter (fun _ w -> render ?set_text w) windows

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
      if trace then Printf.printf "tick %s: %.1f ms (with the pages)\n%!" (String.concat "," (List.map fst given)) ((Unix.gettimeofday () -. t0) *. 1000.))
  @@ fun () ->
  match compute ~boot:(not !booted) ?viewer given with
  | None -> prerr_endline "a tick did not reach a fixpoint within the fuel bound (rolled back)"
  | Some (i, st', out) ->
      booted := true;
      last_real := now ();
      let changed = st' <> !state in
      state := st';
      carried := Some (i, (a ()).Olart.prog, st');
      if changed then save_state ();
      let rows = rows_of out in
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
      List.iter
        (function
          | [ _; C.VInt key; C.VStr t; C.VStr body ] -> wv_notify t body (ticket key) !app.Olart.app_name
          | _ -> ())
        (rows "notify");
      List.iter
        (function [ _; C.VInt id; C.VStr cmd; C.VStr cwd ] -> Option.iter (fun id -> exec id cmd cwd) (small id) | _ -> ())
        (rows "exec");
      List.iter
        (function
          | [ _; C.VInt id; C.VStr cmd; C.VStr cwd; C.VStr input ] -> Option.iter (fun id -> exec ~input id cmd cwd) (small id)
          | _ -> ())
        (rows "exec_input");
      List.iter
        (function
          | [ _; C.VInt id; C.VStr cmd; C.VStr cwd ] -> Option.iter (fun id -> exec ~to_page:true id cmd cwd) (small id)
          | _ -> ())
        (rows "pipe");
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
      reconcile_windows out;
      reconcile_browsers out;
      List.iter (function [ _; C.VInt w ] -> Option.iter wv_raise (window_id w) | _ -> ()) (rows "raise_window");
      render_all ~set_text:(rows "set_text") ()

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
  mutable page : C.fact list;
  mutable dirty : bool;
}

let vterms : (int, vterm) Hashtbl.t = Hashtbl.create 8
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
            write_file (term_file id)
              (Olart.to_string
                 (Olart.L
                    [ Olart.A "ol-term-1"; Olart.L (List.map Olart.decl_sx (term_state_decls tp));
                      Olart.L (List.map Olart.fact_sx t.ist.Desktop_engine.ist_db) ]))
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
        Some (C.add_facts (List.map Olart.sx_fact facts @ seeded) [])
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
            { ist = Desktop_engine.create term_fuel tp.Olart.prog db; trid = 0; tbuf = Buffer.create 4096; tail = ""; drawn = ""; page = []; dirty = true }
          in
          Hashtbl.replace vterms id t;
          (* what it showed before goes to its scrollback: the new process starts on a clear screen;
             a terminal saved before it had a terminal program (its text only) has that text *)
          let was_restoring = !restoring_term in
          restoring_term := true;
          Fun.protect ~finally:(fun () -> restoring_term := was_restoring) (fun () ->
          if saved <> None then term_tick id t [ ("resume", []) ]
           else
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
                 feed (String.sub s 0 (utf8_cut s))
             | _ -> ());
          Some t)

let term_feed id data =
  match vterm id with
  | Some t -> Buffer.add_string t.tbuf data
  | None -> ()

(* A terminal's HTML facts, shared by the web view and native renderer. *)
let term_page (t : vterm) =
  match !app.Olart.terminal with
  | None -> None
  | Some tp -> (
      (* incrementally, from its carried state (IncrState.ist_tick_spec: the
         same outputs as a full tick); a draw changes nothing, so the carried
         state stays as it was *)
      let facts = if term_declared "draw" then [ fact "draw" [ vint 0 ] ] else [] in
      match Olart.input_error tp.Olart.input_contracts tp.Olart.input_keys facts with
      | Some error -> prerr_endline ("terminal render refused: " ^ error); None
      | None ->
      match Desktop_engine.tick t.ist facts with
      | None -> None
      | Some (_, out) ->
          Some (List.filter (fun (r, _) -> List.mem r page_rels) out))

let term_json out =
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
                  Buffer.add_string b (String.concat "," (List.map value_json vs));
                  Buffer.add_char b ']')
                (rows_of out name);
              Buffer.add_char b ']')
            page_rels;
          Buffer.add_char b '}';
          Buffer.contents b

let term_js id page = Printf.sprintf "olhost._term(%d,%s)" id page

let refresh_term id (t : vterm) =
  if t.dirty then begin
    t.dirty <- false;
    match term_page t with
    | None -> ()
    | Some page when page = t.page -> ()
    | Some page ->
        t.page <- page;
        if native then begin
          incr native_terms_revision;
          terms_dirty := true
        end else begin
          t.drawn <- term_json page;
          Hashtbl.iter (fun _ w -> if w.primed then wv_eval w.wid (term_js id t.drawn)) windows
        end
  end

let () = native_term_page := fun id ->
  match vterm id with Some t -> refresh_term id t; t.page | None -> []

(* what came for each terminal since the last wake, a tick each; then each
   page that changed, to every window *)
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
      if t.dirty then begin
        incr drew;
        if trace && t.page = [] then
          (match Hashtbl.find_opt born id with
           | Some b -> Printf.printf "[%d ms] %d drawn first, %d ms after it started\n%!" (since boot_time) id (since b)
           | None -> ());
        refresh_term id t
      end)
    vterms;
  if trace && !drew > 0 then
    Printf.printf "drew %d of %d terminals: %.1f ms\n%!" !drew (Hashtbl.length vterms) ((now () -. t0) *. 1000.)

let () = prime_terms := fun w -> Hashtbl.iter (fun id (t : vterm) -> if t.drawn <> "" then wv_eval w.wid (term_js id t.drawn)) vterms

(* an event from a terminal's element *)
let term_event id given =
  match vterm id with
  | Some t ->
      if List.exists (fun (name, _) -> name = "key" || name = "paste") given then
        (match Hashtbl.find_opt procs id with Some p -> p.last_input <- now () | None -> ());
      term_tick id t given;
      flush_terms ()
  | None -> ()

let () = native_term_event := term_event

let pumping = ref false

(* every event waiting, one tick each; a command line's request the app did
   not answer gets an answer saying so *)
let pump () =
  if not !pumping then begin
    pumping := true;
    Fun.protect ~finally:(fun () -> pumping := false) (fun () ->
        if Unix.gettimeofday () -. !last_scroll_save > 60. then (save_scrollback (); save_terms ());
        flush_titles ();
        flush_terms ();
        while not (Queue.is_empty pending) do
          let name, vs = Queue.pop pending in
          cli_answered := false;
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

(* what the processes and windows did since the last wake *)

let rec on_wake () =
  drain ();
  pump ();
  (* --native: terminals that printed are drawn again *)
  if native && !terms_dirty then begin
    terms_dirty := false;
    if !app.Olart.terminal <> None then render_all () else repaint_terms ()
  end

and drain () =
  let evs = pty_poll () in
  if trace && evs <> [] then
    Printf.printf "events: %s\n%!"
      (String.concat ", " (List.map (fun (k, h, c, d) -> Printf.sprintf "%d/%d/%d/%dB" k h c (String.length d)) evs));
  List.iter
    (fun (kind, h, code, data) ->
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
            Queue.add ("exec_done", [ vint id; vint code; vstr (exec_text data) ]) pending
        | Some (id, true) ->
            Hashtbl.remove jobs h;
            let text = exec_text data in
            Hashtbl.replace texts id text;
            let js = text_js id text in
            Hashtbl.iter (fun _ w -> if w.primed then wv_eval w.wid js) windows;
            Queue.add ("piped", [ vint id; vint code ]) pending
        | None -> ())
    evs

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
             if facts = [] && Queue.is_empty pending && now () -. !last_real < 0.9 then render w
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
     | "__ol_term", JArr [ JNum id; JStr "size"; JNum cols; JNum rows ] ->
         let id = int_of_float id and cols = int_of_float cols and rows = int_of_float rows in
         if cols >= 2 && rows >= 1 then begin
           Hashtbl.replace sizes id (cols, rows);
           term_event id [ ("size", [ vint cols; vint rows ]) ];
           match Hashtbl.find_opt procs id with
           | Some p when p.alive -> pty_resize p.h cols rows
           | _ -> ()
         end
     | "__ol_pty_snapshot", JArr [ JNum id; JStr text ] ->
         if Hashtbl.mem procs (int_of_float id) then begin
           Hashtbl.replace snapshots (int_of_float id) text;
           Hashtbl.remove printed_since_snap (int_of_float id)
         end
     | "__ol_pty_resize", JArr [ JNum id; JNum cols; JNum rows ] -> (
         if cols >= 2. && rows >= 1. then Hashtbl.replace sizes (int_of_float id) (int_of_float cols, int_of_float rows);
         match Hashtbl.find_opt procs (int_of_float id) with
         | Some p when p.alive && cols >= 2. && rows >= 1. ->
             p.last_input <- now ();
             pty_resize p.h (int_of_float cols) (int_of_float rows)
         | _ -> ())
     | _ -> ()
   with Bad_json -> prerr_endline ("ol-desktop: a malformed call from the page: " ^ name));
  wv_return wid id 0 ""

(* ---------- --native: events in a window ----------

   What the pointer and keyboard do in a window goes to its renderer, which
   says what the app hears of it: a click, a form submitted (with its
   fields), a field's text, a key the page asked for. *)

let renderer_event kind a b c s =
  match kind with
  | 1 -> [ ("mouse", [ vint a; vint b ]) ]
  | 2 -> [ ("press", [ vint a; vint b ]) ]
  | 3 -> [ ("release", [ vint a; vint b ]) ]
  | 4 -> [ ("wheel", [ vint a; vint b; vint c ]) ]
  | 5 -> [ ("leave", []) ]
  | 6 | 15 -> [ ("typed", [ vstr s ]) ]
  | 7 -> [ ("keypress", [ vstr s ]) ]
  | 9 -> [ ("dblpress", [ vint a; vint b ]) ]
  | 10 -> [ ("dwell", []) ]
  (* 13: an animation's next frame (a draw, nothing more) *)
  | 14 -> (
      (* an option picked from a select's menu: "KIND\tKEY\tVALUE" *)
      match String.split_on_char '\t' s with
      | k :: key :: v -> (
          match int_of_string_opt key with
          | Some y -> [ ("select_pick", [ vstr k; vint y; vstr (String.concat "\t" v) ]) ]
          | None -> [])
      | _ -> [])
  | _ -> []

(* the app's events among what the renderer reported, each one tick *)
let app_events evs =
  let one name = List.filter_map (fun ((r, vs) : C.fact) -> if r = name then Some vs else None) evs in
  (match one "app_click" with vs :: _ -> [ [ ("click", vs) ] ] | [] -> [])
  @ (match one "app_submitted" with
     | vs :: _ -> [ ("submitted", vs) :: List.map (fun f -> ("field", f)) (one "app_field") ]
     | [] -> [])
  (* (a key a field listens for comes with the field's text, in one tick) *)
  @ (match (one "app_edited", one "app_keydown") with vs :: _, [] -> [ [ ("edited", vs) ] ] | _ -> [])
  @ (match one "app_dropped" with vs :: _ -> [ [ ("dropped", vs) ] ] | [] -> [])
  @ (match one "app_dragged_out" with vs :: _ -> [ [ ("dragged_out", vs) ] ] | [] -> [])
  @ match one "app_keydown" with
    | vs :: _ -> [ ("keydown", vs) :: (match one "app_edited" with e :: _ -> [ ("edited", e) ] | [] -> []) ]
    | [] -> []

let native_event wid kind a b c s =
  match Hashtbl.find_opt windows wid with
  | None -> ()
  | Some w ->
      if kind = 11 then sizing := true
      else if kind = 12 then begin
        sizing := false;
        Hashtbl.iter (fun id (cols, rows) -> match Hashtbl.find_opt procs id with
          | Some p when p.alive -> pty_resize p.h cols rows
          | _ -> ()) held_sizes;
        Hashtbl.reset held_sizes
      end
      else begin
      drain ();
      flush_titles ();
      if kind = 8 then (rwin_of wid).maxd <- c = 1;
      let evs = native_render ~pasting:(kind = 15) ~event:(renderer_event kind a b c s) w in
      List.iter
        (fun ((r, vs) : C.fact) ->
          match (r, vs) with
          | "app_open_url", [ C.VStr u ] -> open_web u
          | "win_action", [ C.VStr act ] -> nw_window wid act
          | _ -> ())
        evs;
      List.iter (fun given -> tick ~viewer:wid given) (app_events evs);
      pump ()
      end

(* --screenshot OUT.png [--size WxH] [--events "press 10 20;release 10 20"]:
   the first window's page drawn by olr into a PNG, after the events (their
   ticks change the app's state in memory only: nothing is saved, started
   or sent); no window opens *)
let screenshot out =
  let w, h = match opt "--size" args with Some sz -> Scanf.sscanf sz "%dx%d" (fun a b -> (a, b)) | None -> (1280, 800) in
  let wid =
    match compute ~boot:false [] with
    | Some (_, _, o) -> (match rows_of o "window" with [ C.VInt id; _ ] :: _ -> Z.to_int id | _ -> 0)
    | None -> 0
  in
  let page () = match compute ~boot:false ~viewer:wid [] with Some (_, _, o) -> with_terms (page_facts o) | None -> [] in
  let draw ev = if use_nui then nui_draw wid ~size:(w, h) ~page:(page ()) ~event:ev else olr_draw wid ~size:(w, h) ~page:(page ()) ~event:ev in
  ignore (draw []);
  let evs = match opt "--events" args with Some e -> String.split_on_char ';' e | None -> [] in
  List.iter
    (fun e ->
      let ws = List.filter (( <> ) "") (String.split_on_char ' ' (String.trim e)) in
      let n i = match List.nth_opt ws i with Some x -> int_of_string x | None -> 0 in
      let str i = match List.nth_opt ws i with Some x -> x | None -> "" in
      let ev =
        match str 0 with
        | "move" -> renderer_event 1 (n 1) (n 2) 0 ""
        | "press" -> renderer_event 2 (n 1) (n 2) 0 ""
        | "release" -> renderer_event 3 (n 1) (n 2) 0 ""
        | "click" -> renderer_event 2 (n 1) (n 2) 0 ""
        | "wheel" -> renderer_event 4 (n 1) (n 2) (n 3) ""
        | "type" -> renderer_event 6 0 0 0 (String.concat " " (List.tl ws))
        | "key" -> renderer_event 7 0 0 0 (str 1)
        | "dwell" -> renderer_event 10 0 0 0 ""
        | _ -> []
      in
      let evs, _ = draw ev in
      let evs = if str 0 = "click" then evs @ fst (draw (renderer_event 3 (n 1) (n 2) 0 "")) else evs in
      List.iter
        (fun ((r, vs) : C.fact) ->
          match (r, vs) with
          | "win_action", [ C.VStr a ] -> Printf.printf "window: %s\n%!" a
          | "app_open_url", [ C.VStr u ] -> Printf.printf "open: %s\n%!" u
          | _ -> ())
        evs;
      List.iter
        (fun given ->
          Printf.printf "app: %s\n%!" (String.concat ", " (List.map fst given));
          match compute ~boot:false ~viewer:wid given with
          | Some (i, st', _) -> state := st'; carried := Some (i, (a ()).Olart.prog, st')
          | None -> ())
        (app_events evs))
    evs;
  let pg = page () in
  let _, o = draw [] in
  term_outputs pg (List.filter (fun ((r, _) : C.fact) -> r = "widget_geo") o);
  let revision = !native_terms_revision in
  program_term_outputs wid pg o [];
  let pg, o = if revision = !native_terms_revision then pg, o else
    let pg = page () in pg, snd (draw []) in
  let picture =
    if use_nui then String.concat "\n" (Option.value ~default:[] (Hashtbl.find_opt nui_ops wid))
    else compose (display_ops o @ widget_notes ~ts:(terms_in pg @ program_terms pg) pg o, placed_terms pg o)
  in
  if nw_screenshot picture w h out then Printf.printf "wrote %s (%dx%d)\n%!" out w h
  else (prerr_endline "could not write the screenshot"; exit 1)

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
  let id = String.map (fun c -> match c with 'a' .. 'z' | 'A' .. 'Z' | '0' .. '9' | '.' | '-' -> c | _ -> '-') name in
  Printf.sprintf
    {|<?xml version="1.0" encoding="UTF-8"?>
<!DOCTYPE plist PUBLIC "-//Apple//DTD PLIST 1.0//EN" "http://www.apple.com/DTDs/PropertyList-1.0.dtd">
<plist version="1.0">
<dict>
  <key>CFBundleExecutable</key><string>%s</string>
  <key>CFBundleIdentifier</key><string>dev.outcome-lang.%s</string>
  <key>CFBundleName</key><string>%s</string>
  <key>CFBundleDisplayName</key><string>%s</string>
  <key>CFBundlePackageType</key><string>APPL</string>
  <key>CFBundleIconFile</key><string>%s</string>
  <key>CFBundleShortVersionString</key><string>1.0</string>
  <key>CFBundleVersion</key><string>1</string>
  <key>LSMinimumSystemVersion</key><string>11.0</string>
  <key>NSHighResolutionCapable</key><true/>
  <key>NSSupportsAutomaticGraphicsSwitching</key><true/>
</dict>
</plist>
|}
    (esc name) id (esc name) (esc name) (esc name)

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
  if Array.mem "--wasm" Sys.argv then begin
    let dir = base ^ ".olapp.wasm" in
    Desktop_engine.export dir 100_000 !app.Olart.client.Olart.prog;
    Option.iter (fun term -> Desktop_engine.export dir 100_000 term.Olart.prog) !app.Olart.terminal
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
  Printf.printf "wrote %s\n%!" (if bundle then out else exe ^ " and " ^ base ^ ".olapp")

let main () =
  (match opt "--screenshot" args with Some out -> screenshot out; exit 0 | None -> ());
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
       (match Olart.decode_app (read_file app_file) with
        | a' -> Desktop_engine.clear_programs (); app := a'
        | exception (Sys_error m | Olart.Bad m) -> Printf.eprintf "not reloaded: %s\n%!" m);
       state := load_state ();
       if native then begin
         (* new renderers: the stylesheet may be new *)
         Hashtbl.reset rwins;
         render_all ()
       end
       else Hashtbl.iter (fun _ w -> w.primed <- false; w.sent <- ""; Page_cache.clear w.page_cache; wv_set_html w.wid (page ())) windows);
  Callback.register "ol_wv_call" (fun packed id req ->
      match String.index_opt packed '/' with
      | Some i ->
          let wid = int_of_string (String.sub packed 0 i) in
          let name = String.sub packed (i + 1) (String.length packed - i - 1) in
          guarded (fun () -> on_call wid name id req)
      | None -> ());
  Callback.register "ol_wv_wake" (fun () -> guarded on_wake);
  Callback.register "ol_nw_event" (fun wid kind a b c s -> guarded (fun () -> native_event wid kind a b c s));
  Printf.printf "%s: %s\n%!" !app.Olart.app_name (String.concat "; " (a ()).Olart.report);
  Printf.printf "state in %s\n%!" data_dir;
  load_scrollback ();
  if declared "cli" then start_cli ();
  (* the first tick before any page has loaded: the app's processes start
     while the web view starts (it opens the app's windows, if it names
     them; otherwise the one window opens here) *)
  guarded (fun () -> tick []);
  if Hashtbl.length windows = 0 then guarded open_initial_windows;
  (* --native: no page asks for the first tick (ol-dom.js does, as it loads),
     nor for one every second: the host does *)
  if native then begin
    (* OL_NATIVE_BENCH=FILE (benchmarks): one step of the file per clock tick,
       on the first window, through the same path as the OS's events:
       "click KIND KEY", "move KIND KEY", "wheel KIND KEY DY", "type TEXT",
       "key K", "wait"; an element's place from its box in the last draw;
       "clickat X Y", "moveat X Y" at a place, px *)
    let bench_steps = ref (match Sys.getenv_opt "OL_NATIVE_BENCH" with
      | Some f -> List.filter (fun l -> String.trim l <> "") (String.split_on_char '\n' (In_channel.with_open_bin f In_channel.input_all))
      | None -> []) in
    let bench_step () =
      match !bench_steps with
      | [] -> ()
      | st :: rest ->
          bench_steps := rest;
          let wid = match Hashtbl.fold (fun k _ acc -> k :: acc) windows [] with w :: _ -> w | [] -> 0 in
          let ws = List.filter (( <> ) "") (String.split_on_char ' ' (String.trim st)) in
          let at kind key =
            let out = Option.value ~default:[] (Hashtbl.find_opt last_rout wid) in
            List.find_map (fun ((r, vs) : C.fact) -> match r, vs with
              | "elgeo", [ C.VStr b; C.VInt y; C.VInt x; C.VInt yy; C.VInt w; C.VInt h ] when b = kind && Z.to_int y = key ->
                  Some ((Z.to_int x + Z.to_int w / 2) / 100, (Z.to_int yy + Z.to_int h / 2) / 100)
              | _ -> None) out
          in
          let n i = int_of_string (List.nth ws i) in
          Printf.printf "bench step: %s\n%!" st;
          let t0 = now () in
          (match ws with
           | [ "click"; k; key ] -> (match at k (int_of_string key) with
               | Some (x, y) -> native_event wid 2 x y 0 ""; native_event wid 3 x y 0 ""
               | None -> Printf.printf "bench: no %s %s\n%!" k key)
           | [ "move"; k; key ] -> (match at k (int_of_string key) with
               | Some (x, y) -> native_event wid 1 x y 0 ""
               | None -> Printf.printf "bench: no %s %s\n%!" k key)
           | [ "wheel"; k; key; _ ] -> (match at k (int_of_string key) with
               | Some (x, y) -> native_event wid 4 x y (n 3) ""
               | None -> Printf.printf "bench: no %s %s\n%!" k key)
           | [ "clickat"; _; _ ] -> native_event wid 2 (n 1) (n 2) 0 ""; native_event wid 3 (n 1) (n 2) 0 ""
           | [ "moveat"; _; _ ] -> native_event wid 1 (n 1) (n 2) 0 ""
           | "type" :: rest -> native_event wid 6 0 0 0 (String.concat " " rest)
           | [ "key"; k ] -> native_event wid 7 0 0 0 k
           | _ -> ());
          Printf.printf "bench done: %.1f ms\n%!" ((now () -. t0) *. 1000.)
    in
    Callback.register "ol_nw_clock" (fun () ->
        guarded (fun () ->
            bench_step ();
            (* --watch: a rebuilt app is loaded (a page's tick checks, in the web view) *)
            (if flag "--watch" then
               let m = try (Unix.stat app_file).Unix.st_mtime with Unix.Unix_error _ -> !app_mtime in
               if m <> !app_mtime then begin
                 app_mtime := m;
                 !reload ()
               end);
            drain ();
            flush_titles ();
            tick [];
            pump ()));
    guarded pump
  end;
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
