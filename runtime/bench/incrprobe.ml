(* Where an incremental tick's time goes on Friendzi (the driver of fzprof.ml):
   strata re-run or kept, the next step, per kind of event; and the strata
   that cost the most when re-run.  incrprobe FILE LOBBIES PLAYERS ROUNDS *)
open Oc_core
open Olc

let read f =
  let ic = open_in_bin f in
  let s = really_input_string ic (in_channel_length ic) in
  close_in ic;
  s

let z = Zint.z_of_int
let int_of = function VInt n -> Zint.int_of_z n | _ -> -1
let str_of = function VStr s -> s | _ -> ""
let rows st r = List.filter_map (fun (n, vs) -> if n = r then Some vs else None) (Server.db_of st)

(* time spent per step, by kind of event *)
let acc : (string, float array) Hashtbl.t = Hashtbl.create 8
let parts = [| "tick"; "violations"; "persist+share"; "deliver" |]
let add kind i dt =
  let a = match Hashtbl.find_opt acc kind with Some a -> a | None -> let a = Array.make 5 0. in Hashtbl.add acc kind a; a in
  a.(i) <- a.(i) +. dt
let count kind = add kind 4 1.

let () =
  let file = Sys.argv.(1) in
  let lobbies = int_of_string Sys.argv.(2) and players = int_of_string Sys.argv.(3) in
  let rounds = int_of_string Sys.argv.(4) in
  let db_path = if Array.length Sys.argv > 5 then Some Sys.argv.(5) else None in
  Gcconf.apply ();
  Server.quiet := true;
  let p = Elab.compile ~file (read file) in
  let st = Server.load_state p ~db_path in
  if Sys.getenv_opt "FZ_NOSHARE" = None then Server.install_sharing st;
  let share_t = ref 0. in
  let inner = !Server.after_commit in
  Server.after_commit := (fun sp -> let t0 = Unix.gettimeofday () in inner sp; share_t := !share_t +. (Unix.gettimeofday () -. t0));
  let null = Unix.openfile "/dev/null" [ Unix.O_WRONLY ] 0 in
  let clock = ref 1_800_000_000_000 in
  let rid () = incr clock; !clock in
  (* one event, through the steps of Server.run_tick *)
  (* probe: where an incremental tick's time goes (strata re-run or kept,
     the next step), per kind of event *)
  let pl = iplan_of p.Elab.prog in
  let ps = ref (pst_init (Server.db_of st)) in
  let fuel = Server.fuel () in
  let stats : (string, float array) Hashtbl.t = Hashtbl.create 8 in
  let slow : (int, float * int) Hashtbl.t = Hashtbl.create 64 in
  let bump kind i v =
    let a = match Hashtbl.find_opt stats kind with Some a -> a | None -> let a = Array.make 8 0. in Hashtbl.add stats kind a; a in
    a.(i) <- a.(i) +. v
  in
  at_exit (fun () ->
      Printf.printf "%-10s %6s %9s %9s %9s %9s %9s\n" "event" "count" "strata" "run/kept" "ms run" "ms next" "ms rest";
      Hashtbl.iter
        (fun k a ->
          Printf.printf "%-10s %6.0f %9.1f %4.1f/%4.1f %9.3f %9.3f %9.3f\n" k a.(0) (a.(1) /. a.(0)) (a.(2) /. a.(0))
            (a.(3) /. a.(0)) (a.(4) /. a.(0) *. 1e3) (a.(5) /. a.(0) *. 1e3) (a.(6) /. a.(0) *. 1e3))
        stats;
      let l = Hashtbl.fold (fun i (t, n) acc -> (t, n, i) :: acc) slow [] in
      let l = List.sort compare l |> List.rev in
      Printf.printf "slowest re-run strata (total ms, runs, heads):\n";
      List.iteri
        (fun j (t, n, i) ->
          if j < 12 then
            Printf.printf "  %8.1f %6d  %s\n" (t *. 1e3) n (String.concat "," (List.nth pl.ip_strata i).sp_heads))
        l);
  let event kind ev rid =
    let inputs = Server.event_inputs st ev in
    let t0 = Unix.gettimeofday () in
    let ps0 = !ps in
    let irs = fact_rels inputs in
    let dirty = ref (Option.map (fun ch -> rs_of (irs @ ch)) ps0.ps_dirty) in
    let m = ref (rm_add inputs ps0.ps_map) in
    let run = ref 0 and kept = ref 0 and trun = ref 0. in
    List.iteri
      (fun i sp ->
        if dirty_in !dirty sp.sp_reads then begin
          let ts = Unix.gettimeofday () in
          (match stratum_m fuel sp (rm_clear sp.sp_heads !m) with
           | Some m1 ->
               let ch = List.filter (fun r -> not (facts_eqb (rfacts !m r) (rfacts m1 r))) sp.sp_heads in
               dirty := Option.map (rs_add_all ch) !dirty;
               m := m1
           | None -> failwith "fuel");
          let dt = Unix.gettimeofday () -. ts in
          trun := !trun +. dt;
          let t, n = Option.value ~default:(0., 0) (Hashtbl.find_opt slow i) in
          Hashtbl.replace slow i (t +. dt, n + 1);
          incr run
        end
        else incr kept)
      pl.ip_strata;
    let t1 = Unix.gettimeofday () in
    let m1 = rm_index pl.ip_nix !m in
    ignore (Sys.opaque_identity (next_step m1 pl.ip_next m1));
    let t2 = Unix.gettimeofday () in
    (* the real tick, for the next state (and to check) *)
    match itick pl fuel ps0 inputs with
    | None -> failwith "out of fuel"
    | Some (((ps', _), _), out) ->
        let t3 = Unix.gettimeofday () in
        ps := ps';
        let state' = pst_db pl ps' in
        bump kind 0 1.; bump kind 1 (float (!run + !kept)); bump kind 2 (float !run); bump kind 3 (float !kept);
        bump kind 4 !trun; bump kind 5 (t2 -. t1); bump kind 6 ((t3 -. t2) -. (t2 -. t0));
        let errs = Server.violations p ~before:(Server.db_of st) inputs state' out in
        if errs <> [] then failwith (String.concat "; " errs);
        ignore (Server.commit st (state', out));
        Server.deliver st rid out;
        add kind 0 (t1 -. t0); count kind
  in
  let opened () =
    let c = rid () in
    Hashtbl.replace Server.conns c
      { Server.fd = null; tls = None; inbuf = Buffer.create 16; outq = ""; out_since = 0.;
        last_rx = 0.; last_ping = 0.; frag = Buffer.create 16; frag_op = 1; synced = false; closing = false };
    event "open" (EvWsOpen (z c, z c, z c)) c;
    (Hashtbl.find Server.conns c).Server.synced <- true;
    c
  in
  let say kind c name vs = let r = rid () in event kind (EvWsMsg (z r, z r, z c, encode name vs)) r in
  let secret c = Printf.sprintf "secret-of-connection-%d" c in
  let t_start = Unix.gettimeofday () in
  (* hosts, then every player joining, a few lobbies at a time *)
  let hosts =
    Array.init lobbies (fun _ ->
        let c = opened () in
        say "host" c "host" [ VStr "royale"; VStr (secret c); VInt (z 1000); VInt (z 3); VInt (z 3) ];
        c)
  in
  let code_of_conn c =
    match List.find_opt (fun vs -> int_of (List.hd vs) = c) (rows st "at") with
    | Some (_ :: l :: _) -> str_of l
    | _ -> failwith "no lobby"
  in
  let codes = Array.map code_of_conn hosts in
  let pid_conn = Hashtbl.create 64 in
  for k = 0 to players - 1 do
    Array.iteri
      (fun i code ->
        let c = opened () in
        say "join" c "join" [ VStr code; VStr (Printf.sprintf "player%d_%d" i k); VStr (secret c) ];
        match List.find_opt (fun vs -> int_of (List.hd vs) = c) (rows st "at") with
        | Some [ _; _; pid ] -> Hashtbl.replace pid_conn (codes.(i), int_of pid) c
        | _ -> failwith "join failed")
      codes
  done;
  Array.iter
    (fun h ->
      say "add_game" h "add_game"
        [ VStr "Arm wrestling"; VStr "Best of three"; VStr "vote"; VInt (z 2); VInt (z 0); VInt (z 0); VInt (z 0); VInt (z 10) ];
      say "add_game" h "add_game"
        [ VStr "Dance-off"; VStr "The crowd decides"; VStr "vote"; VInt (z 3); VInt (z 0); VInt (z 0); VInt (z 0); VInt (z 10) ])
    hosts;
  Array.iter (fun h -> say "start" h "start" []) hosts;
  let t_setup = Unix.gettimeofday () in
  Printf.printf "setup: %d lobbies x %d players, %d state facts, %.2f s\n%!" lobbies players (List.length (Server.db_of st))
    (t_setup -. t_start);
  for _ = 1 to rounds do
    (* every open matchup gets one report, round-robin over lobbies *)
    let seats = rows st "seat" and dones = rows st "done" in
    let todo =
      List.filter_map
        (fun vs ->
          match vs with
          | [ l; mid; _; _ ] when not (List.exists (fun d -> d = [ l; mid ]) dones) -> Some (str_of l, int_of mid)
          | _ -> None)
        (rows st "matchup")
    in
    List.iter
      (fun (l, mid) ->
        match List.filter (fun vs -> str_of (List.hd vs) = l && int_of (List.nth vs 1) = mid) seats with
        | (_ :: _ :: w :: _) :: _ as ss ->
            let reporter = List.nth (List.nth ss (List.length ss - 1)) 2 in
            (match Hashtbl.find_opt pid_conn (l, int_of reporter) with
             | Some c -> say "report" c "report" [ VInt (z mid); w ]
             | None -> ())
        | _ -> ())
      todo;
    (* the results timers run out *)
    for _ = 1 to 4 do
      clock := !clock + 1000;
      let r = rid () in
      event "clock" (EvClock (z r, z r)) r
    done
  done;
  let t_end = Unix.gettimeofday () in
  let phases = List.map (fun vs -> str_of (List.nth vs 1)) (rows st "stage") in
  let n ph = List.length (List.filter (( = ) ph) phases) in
  Printf.printf "rounds: %.2f s; %d state facts; lobbies playing %d, results %d, finished %d\n" (t_end -. t_setup)
    (List.length (Server.db_of st)) (n "playing") (n "results") (n "finished");
  Printf.printf "%-14s %7s %10s %10s %10s %10s %10s\n" "event" "count" "tick ms" "viol ms" "commit ms" "deliver ms" "total ms";
  Hashtbl.iter
    (fun kind a ->
      let c = a.(4) in
      let tot = a.(0) +. a.(1) +. a.(2) +. a.(3) in
      Printf.printf "%-14s %7.0f %10.3f %10.3f %10.3f %10.3f %10.3f\n" kind c (a.(0) /. c *. 1e3) (a.(1) /. c *. 1e3)
        (a.(2) /. c *. 1e3) (a.(3) /. c *. 1e3) (tot /. c *. 1e3))
    acc;
  ignore parts
