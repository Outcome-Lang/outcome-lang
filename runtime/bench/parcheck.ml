(* Parallel ticks against serial ones on any WebSocket program: random
   typed messages from several connections (their fields drawn from the
   values in the current state, so that they name real lobbies, players and
   so on), clock ticks and closes, in chunks; each chunk is drained one tick
   at a time and with worker domains, and every tick's outputs and the final
   state must agree.

     parcheck FILE RUNS EVENTS [SEED] *)

open Oc_core
open Olc

let read f =
  let ic = open_in_bin f in
  let s = really_input_string ic (in_channel_length ic) in
  close_in ic;
  s

let () =
  let file = Sys.argv.(1) and runs = int_of_string Sys.argv.(2) and events = int_of_string Sys.argv.(3) in
  let seed = if Array.length Sys.argv > 4 then int_of_string Sys.argv.(4) else 1 in
  Server.quiet := true;
  Server.adaptive := false;
  let p = Elab.compile ~file (read file) in
  let msgs = p.Elab.msgs_in in
  let has n = List.mem_assoc n p.Elab.rels in
  Printf.printf "%s: %d messages, partitioned: %s\n%!" file (List.length msgs)
    (if p.Elab.pspec = [] then "no" else String.concat ", " (List.map fst p.Elab.pspec));
  let pl = Pool.create 4 in
  (* OL_REMOTE=host:port,... with OL_REMOTE_KEY=FILE (the workers' --worker-key):
     the parallel runs also use remote workers (Remote) *)
  (match Sys.getenv_opt "OL_REMOTE", Sys.getenv_opt "OL_REMOTE_KEY" with
   | Some l, Some kf ->
       (match Remote.read_key kf with
        | Ok key -> Remote.connect ~key p (String.split_on_char ',' l)
        | Error msg -> prerr_endline msg; exit 2)
   | Some _, None -> prerr_endline "OL_REMOTE needs OL_REMOTE_KEY=FILE (the workers' --worker-key)"; exit 2
   | None, _ -> ());
  let fresh () =
    let st = Server.load_state p ~db_path:None in
    st.Server.last_rid <- 10_000_000_000_000;
    st
  in
  let total = ref 0 and patched = ref 0 and rerun = ref 0 in
  for run = 1 to runs do
    Random.init (seed * 1000 + run);
    let s1 = fresh () and s2 = fresh () in
    let out1 = ref [] and out2 = ref [] in
    let left = ref events in
    while !left > 0 do
      (* the values in the state, for the fields *)
      let secret = "0123456789abcdef0123" in
      let strs = ref [ "royale"; "party"; "royale"; "party"; "vote"; "judge"; "alice"; "bob"; "carol"; "x"; ""; secret; secret; secret ]
      and ints = ref [ 0; 1; 2; 3; 5; 10; 30; 100; -1 ] in
      let rec add_v = function
        | VStr s -> strs := s :: !strs
        | VInt z -> ints := Zint.int_of_z z :: !ints
        | VPair (a, b) -> add_v a; add_v b
        | _ -> ()
      in
      List.iter (fun (_, vs) -> List.iter add_v vs) (Server.db_of s1);
      let pick l = List.nth l (Random.int (List.length l)) in
      let codes = List.filter (fun s -> String.length s = 5) !strs in
      let strs = Array.of_list !strs and ints = Array.of_list !ints in
      let any_int () = ints.(Random.int (Array.length ints)) in
      (* a field's value, often a sensible one for its name *)
      let value c (col, ty) =
        let often v other = if Random.int 4 > 0 then v else other () in
        match (ty, col) with
        | TStr, "secret" -> VStr (often (Printf.sprintf "secret-of-conn-%02d-abcdef" c) (fun () -> strs.(Random.int (Array.length strs))))
        | TStr, "name" -> VStr (often (Printf.sprintf "player%d" c) (fun () -> "x"))
        | TStr, "code" when codes <> [] -> VStr (often (pick codes) (fun () -> "ZZZZZ"))
        | TStr, "mode" -> VStr (pick [ "royale"; "party" ])
        | TStr, "method" -> VStr (pick [ "vote"; "vote"; "judge" ])
        | TInt, "hp" -> VInt (Zint.z_of_int (often 100 any_int))
        | TInt, ("between" | "results") -> VInt (Zint.z_of_int (often 3 any_int))
        | TInt, "count" -> VInt (Zint.z_of_int (often 2 any_int))
        | TInt, ("teams" | "per_team" | "quantity") -> VInt (Zint.z_of_int (often 0 any_int))
        | TInt, "loss" -> VInt (Zint.z_of_int (often 10 any_int))
        | TInt, _ -> VInt (Zint.z_of_int (any_int ()))
        | TStr, _ -> VStr strs.(Random.int (Array.length strs))
        | _ -> VBool (Random.bool ())
      in
      let fields name =
        match List.assoc_opt name p.Elab.rels with
        | Some ri -> (match ri.Elab.cols with _ :: _ :: cols -> List.map (fun (cn, t) -> (cn, Elab.core_ty t)) cols | _ -> [])
        | None -> []
      in
      let chunk = List.init (min !left (2 + Random.int 12)) (fun _ ->
          match Random.int 30 with
          | 0 when has "clock" -> `Clock
          | 1 when has "ws_close" -> `Close (2 + Random.int 10)
          | 2 -> `Idle
          | _ ->
              let name, _ = pick msgs in
              let c = 2 + Random.int 10 in
              `Msg (c, name, List.map (value c) (fields name)))
      in
      left := !left - List.length chunk;
      let enqueue st out =
        List.iter
          (fun e ->
            match e with
            | `Idle -> st.Server.last_rid <- st.Server.last_rid + 61_000
            | _ ->
                let rid = Server.next_rid st in
                let z = Zint.z_of_int in
                let ev =
                  match e with
                  | `Clock -> EvClock (z rid, z rid)
                  | `Close c -> EvWsClose (z rid, z rid, z c)
                  | `Msg (c, name, vs) -> EvWsMsg (z rid, z rid, z c, encode name vs)
                  | `Idle -> assert false
                in
                Server.enqueue st ~what:"" ~rid ev (fun res ->
                    let shown =
                      match res with
                      | Server.Committed o -> List.map Zint.show_fact (Server.mine rid o)
                      | Server.Failed m -> [ "failed: " ^ m ]
                    in
                    out := (rid, shown) :: !out))
          chunk
      in
      Server.pool := None;
      enqueue s1 out1;
      Server.drain s1;
      let pa = !Server.patched_n and re = !Server.rerun_n in
      Server.pool := Some pl;
      enqueue s2 out2;
      Server.drain s2;
      patched := !patched + (!Server.patched_n - pa);
      rerun := !rerun + (!Server.rerun_n - re);
      Server.pool := None
    done;
    total := !total + List.length !out1;
    if !out1 <> !out2 || not (db_eqb (Server.db_of s1) (Server.db_of s2)) then begin
      Printf.printf "run %d: parallel differs from serial%s\n" run (if db_eqb (Server.db_of s1) (Server.db_of s2) then "" else " (final state too)");
      List.iter2
        (fun (r1, a) (r2, b) -> if (r1, a) <> (r2, b) then Printf.printf "  rid %d: %s\n  vs rid %d: %s\n" r1 (String.concat " " a) r2 (String.concat " " b))
        (List.rev !out1) (List.rev !out2);
      exit 1
    end
  done;
  Printf.printf "%d runs, %d ticks: parallel agrees with serial (outputs and final state); %d ticks brought up to date on the partitions that changed, %d run again%s\n%!"
    runs !total !patched !rerun
    (match !Remote.workers with
     | [] -> ""
     | ws -> Printf.sprintf "; remote workers %s" (String.concat ", " (List.map (fun w -> w.Remote.name ^ if w.Remote.alive then "" else " (lost)") ws)))
