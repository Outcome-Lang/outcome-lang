(* Full serial server path, including validation and one SQLite WAL/FULL
   COMMIT per changed tick. Run only through benchq; seed/reopen checks are
   outside timing. This is intentionally separate from evaluator appbench. *)
open Olc
module C = Oc_core
let v n = C.VInt (Zint.z_of_int n)
let stock k = Lexer.intern "stock", [v k;v 100]
let ensure b why = if not b then failwith why
let read_file p = let c = open_in_bin p in
  Fun.protect ~finally:(fun () -> close_in c) (fun () -> really_input_string c (in_channel_length c))
let () =
  let n = int_of_string Sys.argv.(1) in
  ensure (n>0 && n<=100000) "expected 1..100000 rows";
  ensure (Sys.getenv_opt "OL_SQLITE_MODE" = Some "wal") "set OL_SQLITE_MODE=wal (WAL/FULL)";
  Server.gen_on := false; Server.dev_mode := false; Server.incr_on := true; Server.quiet := true;
  Elab.proving := false;
  let p = Elab.compile ~file:"bench/apps/stock.ol" (read_file "bench/apps/stock.ol") in
  let seed = C.norm (List.init n stock) in
  let stage phase = Printf.eprintf "DURABLE_STAGE rows=%d phase=%s\n%!" n phase in
  stage "sqlite-seed";
  let path = Filename.temp_file "ol_durable_stock" ".sqlite" in
  let store,_,_,_ = Storage.open_db path p in
  Storage.write_all store seed ~last_rid:1;
  stage "server-init";
  let st = Server.load_state p ~db_path:None ~import:None in
  st.Server.cur <- Server.new_cur (Server.fuel ()) p seed;
  stage "warmup";
  st.Server.store <- Some store; st.Server.nfacts <- n;
  let commits = ref 0 and effects = ref 0 in
  Storage.on_commit := (fun _ _ -> incr commits);
  Server.after_commit := (fun _ -> incr effects; ensure (!effects = !commits) "effect before COMMIT");
  let rid = ref 1 in
  let cycle () =
    for j = 0 to 49 do
      incr rid;
      let k = ((j/2)*1543) mod n and delta = if j mod 2 = 0 then 1 else -1 in
      st.Server.last_rid <- !rid;
      let ins = [Lexer.intern "adjust", [v !rid;v k;v delta]] in
      match Server.run_tick st ins with
      | Server.Failed e -> failwith e
      | Server.Committed out ->
          ensure (out=[Lexer.intern "adjusted", [v !rid; C.VBool true; v (if delta=1 then 101 else 100)]]) "incorrect response"
    done in
  cycle ();
  Gc.full_major ();
  stage "measure";
  let samples = List.init 5 (fun _ ->
    let bytes=Gc.allocated_bytes () and t=Unix.gettimeofday () in
    cycle ();
    (Unix.gettimeofday () -. t) *. 1e6 /. 50., (Gc.allocated_bytes () -. bytes) /. 50.) in
  ensure (Server.db_of st = seed && !commits = 300 && !effects = 300) "final state/commit count mismatch";
  Storage.close store;
  stage "reopen";
  let reopened,rows,last,_ = Storage.open_db path p in
  ensure (C.norm rows=seed && last = !rid) "restart disagrees with acknowledged state";
  Storage.close reopened; Sys.remove path;
  let median xs = List.nth (List.sort compare xs) 2 in
  Printf.printf "DURABLE_STOCK rows=%d median_us=%.3f allocated_bytes=%.0f samples=5 ticks_per_sample=50 commits=300 sqlite=wal-full group=1 restart=passed\n%!"
    n (median (List.map fst samples)) (median (List.map snd samples))
