(* The desktop host's natives for processes, commands, the event queue and
   the command line (pty_stubs.c, cli_stubs.c), and the small pieces of the
   host that carry their values: the ticket table, the 4 MB cut, the
   environment scrub. A library of its own, so the self-test
   (Shim_selftest, `ol-desktop --selftest`, runtime/desktop/shim_check.ml)
   runs them without the windows. Their contracts: docs/language.md, "What is
   trusted", the desktop host. *)

external pty_spawn : string -> string -> string list -> int -> int -> int = "ol_pty_spawn"
external pty_write : int -> string -> unit = "ol_pty_write"
external pty_resize : int -> int -> int -> unit = "ol_pty_resize"
external pty_kill : int -> unit = "ol_pty_kill"
external pty_free : int -> unit = "ol_pty_free"
external pty_poll : unit -> (int * int * int * string) list = "ol_pty_poll"
external exec_spawn : string -> string -> string list -> string -> int = "ol_exec_spawn"
external unsetenv : string -> unit = "ol_unsetenv"
external cli_start : unit -> int = "ol_cli_start"
external cli_reply : int -> string -> unit = "ol_cli_reply"
external cli_random_hex : unit -> string = "ol_cli_random_hex"

(* for the self-test only *)
external test_push : int -> int -> string -> int -> unit = "ol_shim_push"
external test_burst : int -> int -> int -> unit = "ol_shim_burst"
external test_console_utf8 : unit -> unit = "ol_shim_console_utf8"
external test_term_size : unit -> int * int = "ol_shim_term_size"

(* the kinds of events (pty_stubs.c, cli_stubs.c, host_stubs.cpp) *)
let ev_data = 0
let ev_exit = 1
let ev_notice = 2
let ev_exec = 4
let ev_picked = 5
let ev_closed = 6
let ev_cli = 7

(* The keys natives carry back (a folder dialog's, a notification's): an
   app's keys are any integers (its ids are tick ids, wider than the natives'
   C ints), so a native carries a small ticket, and the host the key. *)
let tickets : (int, Z.t) Hashtbl.t = Hashtbl.create 8
let next_ticket = ref 0

let ticket k =
  incr next_ticket;
  Hashtbl.replace tickets !next_ticket k;
  !next_ticket

(* the key a ticket stands for; a folder's ticket is used once, a
   notification's for every click on it *)
let redeem ?(keep = false) t =
  let k = Hashtbl.find_opt tickets t in
  if not keep then Hashtbl.remove tickets t;
  k

(* Started from inside an agent's session (Claude Code's shell), the app
   would pass that session's markers on to everything its terminals run, and
   an agent started there would take itself for that session's child (Claude
   Code then keeps no transcript, so the session cannot be resumed). The app
   is a program of its own: the markers go, and so do the settings that
   session's shell makes for an agent (no colors, git never prompting). *)
let agent_vars =
  [ "CLAUDECODE"; "CLAUDE_CODE_CHILD_SESSION"; "CLAUDE_CODE_SESSION_ID"; "CLAUDE_CODE_ENTRYPOINT"; "CLAUDE_CODE_EXECPATH";
    "CLAUDE_CODE_SESSION_ATTENDED"; "CLAUDE_CODE_MESSAGING_SOCKET"; "CLAUDE_CODE_MESSAGING_TOKEN"; "CLAUDE_PID";
    "CLAUDE_EFFORT"; "AI_AGENT"; "NO_COLOR"; "GIT_TERMINAL_PROMPT" ]

let scrub_agent_env () = if Sys.getenv_opt "CLAUDECODE" <> None then List.iter unsetenv agent_vars

(* where s stops being whole characters: a sequence its last bytes start
   but do not finish waits for the next chunk *)
let utf8_cut s =
  let n = String.length s in
  let rec back i k =
    if i < 0 || k > 3 then n
    else
      let c = Char.code s.[i] in
      if c land 0xC0 = 0x80 then back (i - 1) (k + 1)
      else if c >= 0xC0 then
        let need = if c >= 0xF0 then 4 else if c >= 0xE0 then 3 else 2 in
        if n - i < need then i else n
      else n
  in
  back (n - 1) 0

(* what a command printed, as the natives keep it: at most this many bytes *)
let exec_max = 4 * 1024 * 1024

(* What a command prints, as text: at most 4 MB, cut where a character ends
   (the natives cut at the byte), without carriage returns. *)
let exec_text s =
  let s = if String.length s >= exec_max then String.sub s 0 (utf8_cut (String.sub s 0 exec_max)) else s in
  String.concat "" (String.split_on_char '\r' s)
