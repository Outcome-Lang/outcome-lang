(* Server ticks through generated code agree with ticks without it
   (Server.Cur over GirServer.gst, OL_GEN=check: each generated tick is also
   compared with ist_tick in the server). Random events through the serial
   server path, once with the compiled modules (linked below) and once
   without, give the same outcome for every tick (outputs, or why it was
   rolled back) and the same state after it. In between, as a server does:
   ticks rolled back (a key check fails), states put back to the carried
   state of a few ticks before (as a failed group commit does: its tables
   may since have been updated in place by later ticks, so it must reload
   them), states set from outside (dev tools) and reloads. Programs: a todo
   list whose key check rolls ticks back (gen_server.ol), bench/rooms.ol and
   bench/timers.ol. *)

open Oc_core
open Olc

let () =
  Gen_s_todo.registered;
  Gen_s_rooms.registered;
  Gen_s_timers.registered

let read f = let ic = open_in_bin f in let s = really_input_string ic (in_channel_length ic) in close_in ic; s
let compile file = Elab.compile ~file (read file)

let failed_n = ref 0 and putback_n = ref 0

let run gen p evs =
  Server.gen_on := gen;
  Server.gen_choice := None;
  let st = Server.load_state p ~db_path:None ~import:None in
  st.Server.last_rid <- 10_000_000_000_000;
  Server.pool := None;
  if gen && Server.Cur.gen st.Server.cur = None then failwith "gen_server: no generated code for the program";
  let out = ref [] in
  let curs = ref [] and dbs = ref [] in
  List.iteri
    (fun i mk ->
      curs := st.Server.cur :: !curs;
      dbs := Server.db_of st :: !dbs;
      (* a failed group commit puts back the state from before its batch *)
      if i mod 23 = 11 && List.length !curs > 4 then begin
        st.Server.cur <- List.nth !curs 3;
        incr putback_n
      end
      else if i mod 37 = 17 then Server.set_db st (List.nth !dbs (min 5 (List.length !dbs - 1)))
      else if i mod 53 = 29 then Server.swap st ~db_path:None p;
      match mk st with
      | None -> st.Server.last_rid <- st.Server.last_rid + 61_000
      | Some ev ->
          let rid = Server.next_rid st in
          Server.enqueue st ~what:"" ~rid (ev rid) (fun res ->
              let shown =
                match res with
                | Server.Committed o -> List.sort compare (List.map Zint.show_fact (Server.mine rid o))
                | Server.Failed m -> incr failed_n; [ "failed: " ^ m ]
              in
              out := (shown, List.map Zint.show_fact (Server.db_of st)) :: !out);
          Server.drain st)
    evs;
  Server.gen_on := true;
  List.rev !out

let z = Zint.z_of_int

let todo_events n =
  List.init n (fun i ->
      let tag = string_of_int (Random.int 50) in
      match Random.int 10 with
      | 0 | 1 | 2 -> fun _ -> Some (fun rid -> EvHttp (z rid, z rid, "POST", "/add", "application/x-www-form-urlencoded", "title=" ^ tag, [], ""))
      | 3 -> fun _ -> Some (fun rid -> EvHttp (z rid, z rid, "POST", "/slot", "application/x-www-form-urlencoded", "title=" ^ tag, [], ""))
      | 4 -> fun _ -> Some (fun rid -> EvHttp (z rid, z rid, "POST", "/noop", "", "", [], ""))
      | 5 -> fun _ -> Some (fun rid -> EvHttp (z rid, z rid, "GET", "/x" ^ string_of_int i, "", "", [], ""))
      | _ -> fun _ -> Some (fun rid -> EvHttp (z rid, z rid, "GET", "/", "", "", [], "")))

let rooms_events n =
  List.init n (fun _ ->
      let room = Printf.sprintf "r%d" (Random.int 5) and c = 2 + Random.int 8 in
      let note = "note" ^ string_of_int (Random.int 100) in
      let msg name vs rid = EvWsMsg (z rid, z rid, z c, encode name vs) in
      match Random.int 30 with
      | 0 | 1 -> fun _ -> Some (msg "make" [ VStr room ])
      | 2 | 3 | 4 -> fun _ -> Some (msg "enter" [ VStr room ])
      | 5 -> fun _ -> Some (fun rid -> EvClock (z rid, z rid))
      | 6 -> fun _ -> Some (fun rid -> EvWsClose (z rid, z rid, z c))
      | 7 -> fun _ -> None
      | _ -> fun _ -> Some (msg "add" [ VStr note ]))

let timers_events n =
  List.init n (fun _ ->
      let name = Printf.sprintf "t%d" (Random.int 12) and c = 2 + Random.int 6 in
      let gap = Random.int 2000 and after = Random.int 5000 - 100 in
      let msg name vs rid = EvWsMsg (z rid, z rid, z c, encode name vs) in
      let ev =
        match Random.int 12 with
        | 0 | 1 | 2 -> Some (msg "arm" [ VStr name; VInt (z after) ])
        | 3 -> Some (msg "disarm" [ VStr name ])
        | 4 | 5 -> Some (msg "renew" [ VInt (z (Random.int 4000)) ])
        | 6 -> Some (fun rid -> EvWsClose (z rid, z rid, z c))
        | _ -> Some (fun rid -> EvClock (z rid, z rid))
      in
      fun st -> st.Server.last_rid <- st.Server.last_rid + gap; ev)

(* each kind of generated code in turn (Server.gen_mode: OL_GEN_KIND) *)
let kinds = [ ("in place", "h"); ("skipping strata", "m"); ("carried tables", "c") ]

let rec check name p evs = List.iter (fun (kname, kd) -> check_kind (name ^ ", " ^ kname) kd p evs) kinds

and check_kind name kd p evs =
  Unix.putenv "OL_GEN_KIND" kd;
  let plain = run false p evs in
  let t0 = !Server.Cur.gen_ticks and r0 = !Server.Cur.gen_reloads and f0 = !failed_n and b0 = !putback_n in
  let gen = run true p evs in
  let ticks = !Server.Cur.gen_ticks - t0 and reloads = !Server.Cur.gen_reloads - r0 in
  if plain <> gen then begin
    Printf.printf "gen_server: %s: ticks through generated code differ from ticks without it\n" name;
    (try
       List.iteri
         (fun i ((o1, s1), (o2, s2)) ->
           if o1 <> o2 || s1 <> s2 then begin
             Printf.printf "first at tick %d:\n plain: %s\n  [%s]\n gen:   %s\n  [%s]\n" i (String.concat "; " o1)
               (String.concat "; " s1) (String.concat "; " o2) (String.concat "; " s2);
             raise Exit
           end)
         (List.combine plain gen)
     with Exit | Invalid_argument _ -> ());
    exit 1
  end;
  Printf.printf
    "gen_server: %s: %d ticks agree (%d through generated code, %d rolled back, %d states put back, %d reloads of tables)\n%!"
    name (List.length gen) ticks (!failed_n - f0) (!putback_n - b0) reloads;
  if ticks = 0 then (Printf.printf "gen_server: no tick ran through generated code\n"; exit 1)

let () =
  Server.quiet := true;
  if not Gir_hook.enabled then (print_endline "gen_server: needs OL_GEN"; exit 1);
  Random.init 12;
  let todo = compile "gen_server.ol"
  and rooms = compile "../../../../bench/rooms.ol"
  and timers = compile "../../../../bench/timers.ol" in
  for _ = 1 to 4 do check "todo" todo (todo_events 150) done;
  for _ = 1 to 3 do check "rooms" rooms (rooms_events 200) done;
  for _ = 1 to 3 do check "timers" timers (timers_events 200) done;
  if !Server.Cur.gen_reloads = 0 then (print_endline "gen_server: no state reloaded its tables"; exit 1);
  (* the Wasm backend's in-place code (OL_GEN_KIND=w, Girwasm.register_server,
     registered after the printed modules, so it is the one found), with
     wasmtime only *)
  if not Wasmrt.available then print_endline "gen_server: built without wasmtime, Wasm kind skipped"
  else begin
    List.iter
      (fun (name, p, evs) ->
        match Girwasm.register_server p.Elab.prog 100000 with
        | Error e -> Printf.printf "gen_server: %s: the Wasm backend does not compile it (%s)\n%!" name e; exit 1
        | Ok () ->
            let r0 = !Server.Cur.gen_reloads in
            for _ = 1 to 2 do check_kind (name ^ ", Wasm in place") "w" p (evs ()) done;
            Printf.printf "gen_server: %s, Wasm in place: %d reloads of tables\n%!" name (!Server.Cur.gen_reloads - r0))
      [ ("todo", todo, fun () -> todo_events 150); ("rooms", rooms, fun () -> rooms_events 200);
        ("timers", timers, fun () -> timers_events 200) ];
    (* a step that traps (an integer past the native range) after it may
       have inserted rows in place: the tick falls back to the interpreter,
       the tables are undefined until the next load, and the next tick
       through the module reloads them and is right (every tick checked
       against the run without generated code, and against ist_tick) *)
    let trap = compile "gen_server_trap.ol" in
    let trap_events n =
      List.init n (fun i ->
          let tag = "t" ^ string_of_int (Random.int 50) in
          match Random.int 8 with
          | 0 -> fun _ -> Some (fun rid -> EvHttp (z rid, z rid, "POST", "/big", "application/x-www-form-urlencoded", "title=" ^ tag, [], ""))
          | 1 | 2 | 3 -> fun _ -> Some (fun rid -> EvHttp (z rid, z rid, "POST", "/add", "application/x-www-form-urlencoded", "title=" ^ tag, [], ""))
          | _ -> fun _ -> Some (fun rid -> EvHttp (z rid, z rid, "GET", (if i mod 9 = 0 then "/x" else "/"), "", "", [], "")))
    in
    match Girwasm.register_server trap.Elab.prog 100000 with
    | Error e -> Printf.printf "gen_server: trap: the Wasm backend does not compile it (%s)\n%!" e; exit 1
    | Ok () ->
        let t0 = !Girwasm.traps and r0 = !Server.Cur.gen_reloads and a0 = !Girwasm.traps_after_insert in
        for _ = 1 to 2 do check_kind "trap, Wasm in place" "w" trap (trap_events 150) done;
        let traps = !Girwasm.traps - t0 and after = !Girwasm.traps_after_insert - a0 in
        Printf.printf "gen_server: trap, Wasm in place: %d steps trapped (%d after an in-place insertion), %d reloads of tables\n%!"
          traps after (!Server.Cur.gen_reloads - r0);
        if traps = 0 then (print_endline "gen_server: trap: no Wasm step trapped"; exit 1);
        (* genh's step inserts in place last (the tables close its result
           tuple), so a real trap after an insertion can only come from the
           epilogue (an allocation past the memory limit, the time limit);
           the glue's fault injection fails every other step that grew a
           table, after the insertion, the same way: the tables are then
           undefined, and the next tick must reload them *)
        match Girwasm.register_server ~fault:true trap.Elab.prog 100000 with
        | Error e -> Printf.printf "gen_server: trap: %s\n%!" e; exit 1
        | Ok () ->
            let a0 = !Girwasm.traps_after_insert and r0 = !Server.Cur.gen_reloads in
            for _ = 1 to 2 do check_kind "failed after insertion, Wasm in place" "w" trap (trap_events 150) done;
            let after = !Girwasm.traps_after_insert - a0 in
            Printf.printf "gen_server: failed after insertion, Wasm in place: %d steps failed after an in-place insertion, %d reloads of tables\n%!"
              after (!Server.Cur.gen_reloads - r0);
            if after = 0 then (print_endline "gen_server: no step failed after an in-place insertion"; exit 1)
  end
