(* Storage where SQLite says no: a transaction that ends in the middle of a
   group, a value it cannot take, names it would mix, and a database half made. *)
open Oc_core
open Olc

let ensure b msg = if not b then failwith msg
let fact n s = (Lexer.intern "note", [ VInt (Zint.z_of_int n); VStr s ])
let prog = "state note(n: int, s: str)\nkey note(n).\nkeep note.\n"

let with_db f =
  let path = Filename.temp_file "ol_storage" ".sqlite" in
  Fun.protect
    ~finally:(fun () -> List.iter (fun x -> try Sys.remove (path ^ x) with Sys_error _ -> ()) [ ""; "-wal"; "-shm"; ".lock" ])
    (fun () -> f path)

let errors f = match f () with _ -> None | exception Storage.Error e -> Some e
let has s sub =
  let n = String.length sub in
  let rec go i = i + n <= String.length s && (String.sub s i n = sub || go (i + 1)) in
  go 0

(* A full disk ends SQLite's whole transaction, savepoints and all. The ticks
   after it in the group must not then commit one by one, on their own. *)
let full_disk () =
  with_db @@ fun path ->
  let p = Elab.compile prog in
  let store, _, _, _ = Storage.open_db path p in
  let add n s = Storage.write_delta store ~dels:[] ~adds:[ fact n s ] ~last_rid:n in
  ignore (add 1 "kept");
  Storage.exec store.Storage.db "PRAGMA cache_size=1";
  Storage.exec store.Storage.db "PRAGMA max_page_count=12";
  Storage.begin_group store;
  ignore (add 2 "small");
  ensure (errors (fun () -> add 3 (String.make 200_000 'x')) <> None) "a value larger than the disk";
  let third = errors (fun () -> add 4 "small") in
  let group = errors (fun () -> Storage.end_group store) in
  Storage.exec store.Storage.db "PRAGMA max_page_count=100000";
  Storage.close store;
  let store, rows, rid, _ = Storage.open_db path p in
  Storage.close store;
  let rows = norm rows in
  if group = None then
    (* SQLite undid the one tick only: the others are stored, together *)
    ensure (third = None && rows = [ fact 1 "kept"; fact 2 "small"; fact 4 "small" ] && rid = 4) "a group without its failed tick"
  else ensure (rows = [ fact 1 "kept" ] && rid = 1) "ticks of a group that failed were stored"

let names () =
  List.iter
    (fun (src, word) ->
      with_db @@ fun path ->
      match errors (fun () -> Storage.open_db path (Elab.compile src)) with
      | Some e -> ensure (has e word) e
      | None -> failwith ("stored under names SQLite would mix: " ^ src))
    [ ("state note(n: int) { key n. keep. }\nstate noTe(n: int) { key n. keep. }\n", "differ only in case");
      ("state ol_meta(n: int) { key n. keep. }\n", "ol_meta");
      ("state sqlite_x(n: int) { key n. keep. }\n", "sqlite_x") ]

(* The binding's own exceptions are storage errors, and name the file. *)
let bad_file () =
  with_db @@ fun path ->
  let oc = open_out_bin path in
  output_string oc (String.make 4096 'z');
  close_out oc;
  match errors (fun () -> Storage.open_db path (Elab.compile prog)) with
  | Some e -> ensure (has e path && has e "restore a backup") e
  | None -> failwith "opened a file that is no database"

(* Ids are set aside before they are given out, in a group too. *)
let ids () =
  with_db @@ fun path ->
  let p = Elab.compile prog in
  let st = Server.load_state p ~db_path:(Some path) in
  let first = Server.next_rid st in
  Server.in_group st (fun () -> for _ = 1 to 20_000 do ignore (Server.next_rid st) done);
  let last = st.Server.last_rid in
  ensure (last = first + 20_000) "ids count up by one";
  Storage.close (Option.get st.Server.store);
  let st = Server.load_state p ~db_path:(Some path) in
  let again = Server.next_rid st in
  Storage.close (Option.get st.Server.store);
  ensure (again > last) (Printf.sprintf "id %d was given out before (last %d)" again last)

let () =
  let failed = ref false in
  List.iter
    (fun (what, f) ->
      try f () with e -> failed := true; Printf.printf "FAILED: %s: %s\n" what (Printexc.to_string e))
    [ ("a full disk in a group", full_disk); ("names in one table", names); ("a file that is no database", bad_file);
      ("ids after a restart", ids) ];
  if !failed then exit 1;
  print_endline "storage: a full disk in a group, names in one table, a file that is no database, ids after a restart"
