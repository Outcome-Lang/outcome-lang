(* Cross-platform OS helpers shared across ol, olcoord, instance_host, and remote. *)

external random_bytes : int -> string = "ol_random_bytes"
external boot_uptime : unit -> float option = "ol_boot_uptime"
external boot_id : unit -> string option = "ol_boot_id"
external set_ipv6_v6only : Unix.file_descr -> bool -> unit = "ol_set_ipv6_v6only"
(* a pipe's end whose writes take what fits and return: [Unix.set_nonblock]
   is for sockets only on Windows *)
external set_nonblock_pipe : Unix.file_descr -> unit = "ol_set_nonblock_pipe"
external fd_limit : unit -> int = "ol_fd_limit"
external own_port : Unix.file_descr -> unit = "ol_own_port"
external install_ctrl_handler : unit -> unit = "ol_install_ctrl_handler"
external shutdown_requested : unit -> bool = "ol_shutdown_requested"
external request_shutdown : unit -> unit = "ol_request_shutdown"
external reset_shutdown : unit -> unit = "ol_reset_shutdown"

let ignore_sigpipe () =
  if not Sys.win32 then
    Sys.set_signal Sys.sigpipe Sys.Signal_ignore

let install_shutdown_handlers () =
  reset_shutdown ();
  install_ctrl_handler ();
  let handler _ = request_shutdown () in
  (try Sys.set_signal Sys.sigint (Sys.Signal_handle handler) with Invalid_argument _ -> ());
  if not Sys.win32 then
    (try Sys.set_signal Sys.sigterm (Sys.Signal_handle handler) with Invalid_argument _ -> ())

let is_loopback_addr (addr : Unix.inet_addr) =
  addr = Unix.inet_addr_loopback
  || addr = Unix.inet6_addr_loopback
  ||
  let s = String.lowercase_ascii (Unix.string_of_inet_addr addr) in
  s = "::1"
  || (String.length s >= 4 && String.sub s 0 4 = "127.")
  || (String.length s >= 11 && String.sub s 0 11 = "::ffff:127.")

(* Who a connection is from, for limits per client: its IPv4 address, or the
   first 64 bits of its IPv6 address, since a client commonly has all of
   those to choose from. ([Unix.inet_addr] is the address's 4 or 16 bytes.) *)
let addr_key = function
  | Unix.ADDR_UNIX _ -> "unix"
  | Unix.ADDR_INET (a, _) ->
      let s : string = Obj.magic (a : Unix.inet_addr) in
      if String.length s <> 16 then s
      else if String.sub s 0 12 = "\000\000\000\000\000\000\000\000\000\000\255\255" then String.sub s 12 4
      else String.sub s 0 8

let strip_brackets s =
  let n = String.length s in
  if n >= 2 && s.[0] = '[' && s.[n - 1] = ']' then String.sub s 1 (n - 2) else s

let resolve_bind_addr host =
  let h = strip_brackets (String.trim host) in
  if h = "" || h = "0.0.0.0" then Unix.inet_addr_any
  else if h = "::" then Unix.inet6_addr_any
  else if h = "::1" then Unix.inet6_addr_loopback
  else if h = "127.0.0.1" then Unix.inet_addr_loopback
  else
    try Unix.inet_addr_of_string h
    with Failure _ -> (
      match Unix.getaddrinfo h "0" [ Unix.AI_SOCKTYPE Unix.SOCK_STREAM ] with
      | { Unix.ai_addr = Unix.ADDR_INET (a, _); _ } :: _ -> a
      | _ -> failwith (Printf.sprintf "cannot resolve bind address %S" host))

let format_host_port host port =
  let h = strip_brackets (String.trim host) in
  if h = "" || h = "0.0.0.0" then Printf.sprintf "localhost:%d" port
  else if h = "::" then Printf.sprintf "[::1]:%d" port
  else if String.contains h ':' then Printf.sprintf "[%s]:%d" h port
  else Printf.sprintf "%s:%d" h port

let listen_socket ?(backlog = 64) ~host ~port () =
  let addr = resolve_bind_addr host in
  let domain = Unix.domain_of_sockaddr (Unix.ADDR_INET (addr, port)) in
  (* not for the port handlers, which are started again while it listens *)
  let sock = Unix.socket ~cloexec:true domain Unix.SOCK_STREAM 0 in
  Fun.protect
    ~finally:ignore
    (fun () ->
      try
        own_port sock;
        if domain = Unix.PF_INET6 && addr = Unix.inet6_addr_any then
          set_ipv6_v6only sock false;
        Unix.bind sock (Unix.ADDR_INET (addr, port));
        Unix.listen sock backlog;
        Unix.set_nonblock sock;
        sock
      with e ->
        (try Unix.close sock with _ -> ());
        raise e)
