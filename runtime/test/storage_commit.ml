(* Real SQLite COMMIT failures, including an exception from the group body.
   Deferred foreign-key constraints fail at COMMIT, after every tick savepoint
   has succeeded. Neither replies nor effects may escape a failed commit. *)
open Oc_core
open Olc

exception Drain_failed

let ensure b msg = if not b then failwith msg
let fact n = (Lexer.intern "number", [VInt (Zint.z_of_int n)])

let run ~fail_commit ~raise_body =
  let p = Elab.compile "state number(n: int)\nkey number(n).\nkeep number.\n" in
  let path = Filename.temp_file "ol_commit" ".sqlite" in
  let st = Server.load_state p ~db_path:(Some path) ~import:None in
  let store = Option.get st.Server.store in
  Storage.exec store.db "PRAGMA foreign_keys=ON";
  Storage.exec store.db "CREATE TABLE commit_parent (id INTEGER PRIMARY KEY)";
  Storage.exec store.db "CREATE TABLE commit_child (id INTEGER REFERENCES commit_parent(id) DEFERRABLE INITIALLY DEFERRED)";
  let before = st.Server.cur in
  let replies = ref [] and effects = ref 0 and commits = ref 0 in
  let old_after = !Server.after_commit and old_commit = !Storage.on_commit in
  Server.after_commit := (fun _ -> incr effects);
  Storage.on_commit := (fun changes _ ->
    ensure (List.length changes = 2) "lost a tick's delta"; incr commits);
  let caught = try
    Server.in_group st (fun () ->
      List.iter (fun n ->
        st.Server.last_rid <- n;
        let result = Server.commit st ([fact n], []) in
        let queue = Option.get !Server.deferred in
        Queue.add (Server.Reply ((fun r -> replies := r :: !replies), result, st.Server.written)) queue;
        ensure (!effects = 0 && !replies = [] && !commits = 0) "published before COMMIT") [1; 2];
      if fail_commit then Storage.exec store.db "INSERT INTO commit_child VALUES (123)";
      if raise_body then raise Drain_failed);
    false
  with Drain_failed -> true in
  Server.after_commit := old_after;
  Storage.on_commit := old_commit;
  ensure (caught = raise_body) "lost original drain exception";
  ensure (!Server.deferred = None && not !Storage.in_group) "left transaction active";
  ensure (List.length !replies = 2) "lost queued replies";
  if fail_commit then begin
    ensure (List.for_all (function Server.Failed _ -> true | _ -> false) !replies) "acknowledged a failed COMMIT";
    ensure (!effects = 0 && !commits = 0) "published failed effects";
    ensure (Server.Cur.same st.Server.cur before && st.Server.ticks = 0 && st.Server.nfacts = 0) "did not restore memory"
  end else begin
    ensure (List.for_all (function Server.Committed _ -> true | _ -> false) !replies) "lost committed replies";
    ensure (!effects = 2 && !commits = 1 && st.Server.ticks = 2) "lost committed ticks"
  end;
  let expected = if fail_commit then [] else [fact 2] in
  ensure (Server.db_of st = expected) "wrong memory state";
  Storage.close store;
  let reopened, rows, rid, _ = Storage.open_db path p in
  ensure (norm rows = expected && rid = (if fail_commit then 0 else 2)) "restart differs from acknowledged state";
  (* Recovery after the failed group must allow a standalone durable tick. *)
  ignore (Storage.write_delta reopened ~dels:expected ~adds:[fact 3] ~last_rid:3);
  Storage.close reopened;
  let reopened, rows, rid, _ = Storage.open_db path p in
  ensure (norm rows = [fact 3] && rid = 3) "standalone recovery failed";
  Storage.close reopened;
  Sys.remove path

let optimized_ticks () =
  let p = Elab.compile {|
input put(k: int, v: int) { checked key k. }
input ask(k: int)
state cell(k: int, v: int) { key k. }
output found(k: int, v: int)
found(k, v) :- ask(k), cell(k, v).
next cell(k, v) :- cell(k, v), not put(k, _).
next cell(k, v) :- put(k, v).
|} in
  let path = Filename.temp_file "ol_persistent_commit" ".sqlite" in
  let st = Server.load_state p ~db_path:(Some path) ~import:None in
  Server.gen_on := false;
  let value n = VInt (Zint.z_of_int n) in
  let cell k v = (Lexer.intern "cell", [value k;value v]) in
  let put k v = (Lexer.intern "put", [value k;value v]) in
  let expected = Array.init 64 Fun.id in
  ignore (Server.commit st (norm (List.init 64 (fun k -> cell k k)), []));
  let apply j =
    let k = j mod 64 in
    st.Server.last_rid <- j+1;
    match Server.run_tick st [put k (j+100)] with
    | Server.Committed _ -> expected.(k) <- j+100
    | Server.Failed e -> failwith e in
  (* First establish carried tables, then exercise both commit modes. *)
  apply 0; apply 1;
  ensure (Server.Cur.carried st.Server.cur) "optimized state was not retained";
  for j = 2 to 31 do apply j done;
  Server.in_group st (fun () -> for j = 32 to 95 do apply j done);
  let want = norm (List.init 64 (fun k -> cell k expected.(k))) in
  ensure (Server.db_of st = want) "persistent evaluator differs from expected values";
  Storage.close (Option.get st.Server.store);
  let reopened, rows, rid, _ = Storage.open_db path p in
  ensure (norm rows = want && rid = 96) "persistent evaluator did not survive reopen";
  Storage.close reopened;
  Sys.remove path

let process_recovery () =
  if Sys.os_type <> "Win32" then begin
    let p = Elab.compile "state number(n: int)\nkey number(n).\nkeep number.\n" in
    let path = Filename.temp_file "ol_process_recovery" ".sqlite" in
    match Unix.fork () with
    | 0 ->
        (try
          let st = Server.load_state p ~db_path:(Some path) ~import:None in
          st.Server.last_rid <- 1;
          ensure (Server.commit st ([fact 1], []) = Server.Committed []) "first tick failed";
          Storage.begin_group (Option.get st.Server.store);
          st.Server.last_rid <- 2;
          ensure (Server.commit st ([fact 2], []) = Server.Committed []) "uncommitted tick failed";
          (* No Storage.close/end_group, no OCaml finalizers or exit hooks. *)
          Unix._exit 0
        with _ -> Unix._exit 42)
    | pid ->
        ensure (snd (Unix.waitpid [] pid) = Unix.WEXITED 0) "recovery child failed";
        let reopened, rows, rid, _ = Storage.open_db path p in
        ensure (norm rows = [fact 1] && rid = 1) "process exit lost committed state or exposed uncommitted tail";
        Storage.close reopened;
        Sys.remove path
  end

let () =
  List.iter (fun fail_commit -> List.iter (fun raise_body -> run ~fail_commit ~raise_body) [false; true]) [false; true];
  optimized_ticks ();
  process_recovery ();
  print_endline "storage commit: normal/exceptional groups, real COMMIT failure, effects, replies and restart recovery"
