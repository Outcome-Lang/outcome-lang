(* Ticks on the partitions they may touch (Plocal) against full ticks, on
   any WebSocket program with partitions: random typed messages from several
   connections (their fields drawn from the values in the current state, as
   in parcheck.ml), clock ticks, closes and idle time. Every tick runs
   serially with OL_PLOCAL=check (the server stops if a tick's next state or
   outputs differ from the full tick's), and the outputs and final state
   must also agree with a server that runs every tick in full.

     plcheck FILE RUNS EVENTS [SEED] *)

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
  let p = Elab.compile ~file (read file) in
  let msgs = p.Elab.msgs_in in
  let has n = List.mem_assoc n p.Elab.rels in
  Printf.printf "%s: %d messages, partitioned: %s\n%!" file (List.length msgs)
    (if p.Elab.pspec = [] then "no" else String.concat ", " (List.map fst p.Elab.pspec));
  let fresh () =
    let st = Server.load_state p ~db_path:None ~import:None in
    st.Server.last_rid <- 10_000_000_000_000;
    st
  in
  let total = ref 0 and changed = ref 0 in
  for run = 1 to runs do
    Random.init (seed * 1000 + run);
    let s1 = fresh () and s2 = fresh () in
    let out1 = ref [] and out2 = ref [] in
    let left = ref events in
    while !left > 0 do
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
      let chunk =
        List.init (min !left (2 + Random.int 12)) (fun _ ->
            match Random.int 20 with
            | 0 | 1 when has "clock" -> `Clock
            | 2 when has "ws_close" -> `Close (2 + Random.int 14)
            | 3 -> `Idle
            | _ ->
                let name, _ = pick msgs in
                let c = 2 + Random.int 14 in
                `Msg (c, name, List.map (value c) (fields name)))
      in
      left := !left - List.length chunk;
      let enqueue st out =
        List.iter
          (fun e ->
            match e with
            | `Idle -> st.Server.last_rid <- st.Server.last_rid + 1_000 + Random.int 60_000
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
      (* the same random choices for both: replay the chunk *)
      let state = Random.get_state () in
      let before = (Server.db_of s1) in
      Server.incr_on := false;
      Server.plocal_mode := `Check;
      enqueue s1 out1;
      Server.drain s1;
      if not (db_eqb before (Server.db_of s1)) then incr changed;
      Random.set_state state;
      Server.plocal_mode := `Off;
      enqueue s2 out2;
      Server.drain s2
    done;
    total := !total + List.length !out1;
    if !out1 <> !out2 || not (db_eqb (Server.db_of s1) (Server.db_of s2)) then begin
      Printf.printf "run %d: Plocal differs from full ticks\n" run;
      exit 1
    end
  done;
  Printf.printf
    "%d runs, %d ticks (%d checked tick by tick against the full tick): Plocal agrees with full ticks (outputs and final state); %d chunks changed the state\n%!"
    runs !total !Server.plocal_checked !changed;
  match !Server.plocal with
  | Some pl ->
      Printf.printf "  of the checked ticks: %d on the partitions they may touch (%d partitions in all), %d in full\n"
        pl.Plocal.fast pl.Plocal.touched pl.Plocal.full
  | None -> ()
