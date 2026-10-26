(* A standby: a second server that keeps a copy of the stored state and
   takes over when the primary is gone.

     ol run app.ol --db b.sqlite --standby 9100 --port 8081           (the standby)
     ol run app.ol --db a.sqlite --replicate-to host:9100 --port 8080 (the primary)

   The primary sends the standby its whole state when it connects, then the
   changes of every commit (Storage.on_commit: one tick's, or a batch's), and
   waits for the standby to say it has stored them before anything those
   ticks send goes out. So a tick whose reply anyone has seen is in the
   standby's database too: killing the primary loses no committed tick.
   The standby applies the changes to its own database (it does not run the
   ticks again: time, random numbers and replies are the primary's), and
   when the primary's connection ends it starts serving, from that state.

   If the standby goes away, the primary says so and goes on alone. The two
   are the same program: the standby refuses a primary whose state relations
   differ. This is part of the trusted platform, like Storage. *)

open Oc_core

type msg = Snapshot of db * int | Changes of (db * db) list * int

(* what the two servers must agree on: the state relations and their columns *)
let schema_id (p : Elab.program) =
  Digest.to_hex
    (Digest.string
       (String.concat ";"
          (List.filter_map
             (fun (n, (ri : Elab.rel_info)) ->
               if ri.Elab.role = Ast.RState then
                 Some (n ^ "(" ^ String.concat "," (List.map (fun (_, t) -> Ast.show_sty t) ri.Elab.cols) ^ ")")
               else None)
             p.Elab.rels)))

let send oc (m : msg) =
  Marshal.to_channel oc m [];
  flush oc

(* ---------- the primary ---------- *)

let standby : (in_channel * out_channel) option ref = ref None

let lost why =
  Printf.printf "  lost the standby (%s): running without one\n%!" why;
  (match !standby with Some (ic, _) -> (try close_in ic with _ -> ()) | None -> ());
  standby := None

let ship changes last_rid =
  match !standby with
  | None -> ()
  | Some (ic, oc) -> (
      try
        send oc (Changes (changes, last_rid));
        match input_line ic with "ok" -> () | other -> lost ("it answered " ^ other)
      with e -> lost (Printexc.to_string e))

(* Connects to the standby at [host:port] and hands it the current state;
   from then on every commit waits for it. *)
let connect (p : Elab.program) (target : string) (state : db) (last_rid : int) =
  let host, port =
    match String.rindex_opt target ':' with
    | Some i -> (String.sub target 0 i, int_of_string (String.sub target (i + 1) (String.length target - i - 1)))
    | None -> ("127.0.0.1", int_of_string target)
  in
  match
    let addr = (Unix.gethostbyname host).Unix.h_addr_list.(0) in
    let sock = Unix.socket Unix.PF_INET Unix.SOCK_STREAM 0 in
    Unix.setsockopt sock Unix.TCP_NODELAY true;
    Unix.connect sock (Unix.ADDR_INET (addr, port));
    let ic = Unix.in_channel_of_descr sock and oc = Unix.out_channel_of_descr sock in
    output_string oc (schema_id p ^ "\n");
    flush oc;
    (match input_line ic with "ok" -> () | why -> failwith why);
    send oc (Snapshot (state, last_rid));
    (match input_line ic with "ok" -> () | why -> failwith why);
    (ic, oc)
  with
  | io ->
      standby := Some io;
      Storage.on_commit := ship;
      Printf.printf "standby at %s: has the state (%d facts); every commit waits for it\n%!" target (List.length state)
  | exception e ->
      Printf.printf "no standby at %s (%s): running without one\n%!" target
        (match e with Failure m -> m | e -> Printexc.to_string e)

(* ---------- the standby ---------- *)

(* [a] without the facts of [dels]; both strictly sorted *)
let remove (a : db) (dels : db) : db =
  let rec go a d acc =
    match (a, d) with
    | [], _ -> List.rev acc
    | rest, [] -> List.rev_append acc rest
    | x :: a', y :: d' -> (
        match fact_cmp x y with Eq -> go a' d' acc | Lt -> go a' d (x :: acc) | Gt -> go a d' acc)
  in
  go a dels []

let apply (state : db) (dels, adds) = add_facts adds (remove state (add_facts dels []))

(* Waits on [port] for a primary, keeps its state in [store] as it commits,
   and returns the state when the primary's connection ends. *)
let serve_standby (p : Elab.program) ~port ~(store : Storage.t option) (state : db) (last_rid : int) : db * int =
  let sock = Unix.socket Unix.PF_INET Unix.SOCK_STREAM 0 in
  Unix.setsockopt sock Unix.SO_REUSEADDR true;
  Unix.bind sock (Unix.ADDR_INET (Unix.inet_addr_any, port));
  Unix.listen sock 1;
  Printf.printf "standby: waiting for the primary on port %d\n%!" port;
  let state = ref state and last_rid = ref last_rid in
  let store_change old_state new_state rid =
    match store with
    | Some s -> ignore (Storage.write s ~old_state ~new_state ~last_rid:rid)
    | None -> ()
  in
  let rec accept_primary () =
    let fd, _ = Unix.accept sock in
    let ic = Unix.in_channel_of_descr fd and oc = Unix.out_channel_of_descr fd in
    let ok () = output_string oc "ok\n"; flush oc in
    match input_line ic with
    | exception (End_of_file | Sys_error _ | Unix.Unix_error _) ->
        (* not a primary: something that connected and went away *)
        (try Unix.close fd with _ -> ());
        accept_primary ()
    | id when id <> schema_id p ->
        output_string oc "a different program (its state relations differ)\n";
        flush oc;
        Unix.close fd;
        Printf.printf "standby: refused a primary running a different program\n%!";
        accept_primary ()
    | _ ->
        ok ();
        Printf.printf "standby: the primary connected\n%!";
        let n = ref 0 in
        (try
           while true do
             match (Marshal.from_channel ic : msg) with
             | Snapshot (db, rid) ->
                 let db = add_facts db [] in
                 store_change !state db rid;
                 state := db;
                 last_rid := rid;
                 Printf.printf "standby: has the primary's state (%d facts)\n%!" (List.length db);
                 ok ()
             | Changes (cs, rid) ->
                 let next = List.fold_left apply !state cs in
                 store_change !state next rid;
                 state := next;
                 last_rid := rid;
                 incr n;
                 ok ()
           done
         with End_of_file | Sys_error _ | Unix.Unix_error _ | Failure _ -> ());
        (try Unix.close fd with _ -> ());
        Printf.printf "standby: the primary is gone after %d commits; taking over (%d state facts, last tick %d)\n%!" !n
          (List.length !state) !last_rid
  in
  accept_primary ();
  Unix.close sock;
  (!state, !last_rid)
