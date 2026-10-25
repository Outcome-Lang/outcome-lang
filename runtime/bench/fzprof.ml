(* Friendzi under load, to see where a server tick's time goes: LOBBIES
   Battle Royale lobbies, each with a host screen and PLAYERS phones, play
   ROUNDS rounds (every matchup reported by one of its players, then the
   results timer runs out on the clock). Every event goes through the
   serial server path (Server.run_tick's steps, timed one by one), with
   every connection synced to its share of the lobby.

     fzprof FILE LOBBIES PLAYERS ROUNDS [DB]

   DB: store the state in SQLite there (default: in memory).
   FZ_INCR=1 times incremental ticks (Incr.itick) instead of tick;
   FZ_INCR=check runs both on every event and fails if they differ. *)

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
let rows st r = List.filter_map (fun (n, vs) -> if n = r then Some vs else None) st.Server.db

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
  let st = Server.load_state p ~db_path ~import:None in
  if Sys.getenv_opt "FZ_NOSHARE" = None then Server.install_sharing st;
  let share_t = ref 0. in
  let inner = !Server.after_commit in
  Server.after_commit := (fun a b -> let t0 = Unix.gettimeofday () in inner a b; share_t := !share_t +. (Unix.gettimeofday () -. t0));
  let null = Unix.openfile "/dev/null" [ Unix.O_WRONLY ] 0 in
  let clock = ref 1_800_000_000_000 in
  let rid () = incr clock; !clock in
  (* FZ_PLOCAL=1: ticks on the partitions they touch (Plocal); FZ_CHECK=1:
     also the full tick, which must agree on the next state and outputs.
     FZ_INCR=1: the incremental tick (Incr.itick) instead of tick;
     FZ_INCR=check: run both on every event and compare. Not both modes:
     their combination is not proved. *)
  let plocal = Sys.getenv_opt "FZ_PLOCAL" <> None and check = Sys.getenv_opt "FZ_CHECK" <> None in
  let incr_mode = Sys.getenv_opt "FZ_INCR" in
  if plocal && incr_mode <> None then failwith "FZ_PLOCAL and FZ_INCR cannot both be set";
  Printf.printf "mode: %s\n%!"
    (match (plocal, incr_mode) with true, _ -> "plocal" | _, Some m -> "incr " ^ m | _ -> "full");
  let pl = if plocal then Some (Plocal.create p st.Server.db) else None in
  let checked = ref 0 in
  let rsize : (string, int * int) Hashtbl.t = Hashtbl.create 8 in
  let changed : (string, int * int) Hashtbl.t = Hashtbl.create 8 in
  let ipl = lazy (iplan_of p.Elab.prog) in
  let ps = ref None in
  let pst () = match !ps with Some x -> x | None -> pst_init st.Server.db in
  let iticks = ref 0 and ichecked = ref 0 in
  at_exit (fun () ->
      if incr_mode <> None then
        Printf.printf "incr: %d incremental ticks, %d checked against tick, all equal\n" !iticks !ichecked);
  let run_tick kind inputs =
    match (pl, incr_mode) with
    | Some pl, _ ->
        let r = Plocal.tick pl st.Server.db inputs in
        let n, k = try Hashtbl.find rsize kind with Not_found -> (0, 0) in
        Hashtbl.replace rsize kind (n + 1, k + Plocal.stats.last_r);
        Option.map (fun (s', out) -> ((fun () -> s'), out)) r
    | None, None -> Option.map (fun (s', out) -> ((fun () -> s'), out)) (tick (Server.fuel ()) p.Elab.prog st.Server.db inputs)
    | None, Some "check" -> (
        let s = st.Server.db and pl = Lazy.force ipl in
        incr iticks;
        match (tick (Server.fuel ()) p.Elab.prog s inputs, itick pl (Server.fuel ()) (pst ()) inputs) with
        | Some (s', out), Some (((ps', adds), dels), out') ->
            if not (db_eqb (pst_db pl ps') s' && db_eqb out out' && db_eqb adds (fresh s' s) && db_eqb dels (fresh s s'))
            then failwith "incremental tick differs";
            ps := Some ps';
            incr ichecked;
            Some ((fun () -> s'), out)
        | None, None -> None
        | _ -> failwith "incremental tick differs (fuel)")
    | None, Some _ -> (
        let pl = Lazy.force ipl in
        incr iticks;
        match itick pl (Server.fuel ()) (pst ()) inputs with
        | Some (((ps', _), _), out) -> ps := Some ps'; Some ((fun () -> pst_db pl ps'), out)
        | None -> None)
  in
  let verify kind inputs r =
    if check then begin
      let full = tick (Server.fuel ()) p.Elab.prog st.Server.db inputs in
      (match (full, r) with
       | Some (s1, o1), Some (s2, o2) when db_eqb s1 (s2 ()) && db_eqb o1 o2 ->
           let d = match dirty p.Elab.pspec st.Server.db s1 with Some d -> List.length d | None -> -1 in
           let n, k = try Hashtbl.find changed kind with Not_found -> (0, 0) in
           Hashtbl.replace changed kind (n + 1, k + d)
       | None, None -> ()
       | _ -> Printf.printf "MISMATCH on a %s tick\n%!" kind; exit 2);
      incr checked
    end
  in
  (* one event, through the steps of Server.run_tick *)
  let event kind ev rid =
    let inputs = Server.event_inputs st ev in
    let t0 = Unix.gettimeofday () in
    let r = run_tick kind inputs in
    let t0' = Unix.gettimeofday () in
    verify kind inputs r;
    let t0 = t0 +. (Unix.gettimeofday () -. t0') in
    match r with
    | None -> failwith "out of fuel"
    | Some (state', out) ->
        let t1 = Unix.gettimeofday () in
        (* the list of the state, outside the timed tick *)
        let state' = state' () in
        let errs = Server.violations p inputs state' out in
        let t2 = Unix.gettimeofday () in
        if errs <> [] then failwith (String.concat "; " errs);
        share_t := 0.;
        ignore (Server.commit st (state', out));
        let t3 = Unix.gettimeofday () in
        Server.deliver st rid out;
        let t4 = Unix.gettimeofday () in
        add kind 0 (t1 -. t0); add kind 1 (t2 -. t1); add kind 2 (t3 -. t2); add kind 3 (t4 -. t3);
        add "(share alone)" 2 !share_t; count kind; count "(share alone)"
  in
  let opened () =
    let c = rid () in
    Hashtbl.replace Server.conns c { Server.fd = null; buf = ""; frag = Buffer.create 16; frag_op = 1; synced = false };
    event "open" (EvWsOpen (z c, z c)) c;
    (Hashtbl.find Server.conns c).Server.synced <- true;
    c
  in
  let say kind c name vs = let r = rid () in event kind (EvWsMsg (z r, z c, encode name vs)) r in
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
  Printf.printf "setup: %d lobbies x %d players, %d state facts, %.2f s\n%!" lobbies players (List.length st.Server.db)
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
      event "clock" (EvClock (z r)) r
    done
  done;
  let t_end = Unix.gettimeofday () in
  let phases = List.map (fun vs -> str_of (List.nth vs 1)) (rows st "stage") in
  let n ph = List.length (List.filter (( = ) ph) phases) in
  Printf.printf "rounds: %.2f s; %d state facts; lobbies between %d, playing %d, results %d, finished %d\n" (t_end -. t_setup)
    (List.length st.Server.db) (n "between") (n "playing") (n "results") (n "finished");
  Printf.printf "%-14s %7s %10s %10s %10s %10s %10s\n" "event" "count" "tick ms" "viol ms" "commit ms" "deliver ms" "total ms";
  Hashtbl.iter
    (fun kind a ->
      let c = a.(4) in
      let tot = a.(0) +. a.(1) +. a.(2) +. a.(3) in
      Printf.printf "%-14s %7.0f %10.3f %10.3f %10.3f %10.3f %10.3f\n" kind c (a.(0) /. c *. 1e3) (a.(1) /. c *. 1e3)
        (a.(2) /. c *. 1e3) (a.(3) /. c *. 1e3) (tot /. c *. 1e3))
    acc;
  (match pl with
   | Some pl ->
       Printf.printf "plocal: %s\n" (Plocal.describe pl);
       let s = Plocal.stats and n = float (max 1 pl.Plocal.fast) in
       let all = float (max 1 (pl.Plocal.fast + pl.Plocal.full)) in
       Printf.printf "plocal: pl_tick %.3f ms per fast tick, %.3f per full one; quiet ticks kept up to date: %.3f ms per tick\n"
         (s.t_run /. n *. 1e3) (s.t_full /. float (max 1 pl.Plocal.full) *. 1e3) (s.t_after /. all *. 1e3);
       Printf.printf "plocal: %d fast, %d full ticks; %d checked against the full tick\n" pl.Plocal.fast pl.Plocal.full
         !checked;
       Hashtbl.iter
         (fun kind (n, k) -> Printf.printf "  %-10s partitions run on: %.2f per tick (-1: full)\n" kind (float k /. float n))
         rsize;
       Hashtbl.iter
         (fun kind (n, k) -> Printf.printf "  %-10s partitions changed: %.2f per tick\n" kind (float k /. float n))
         changed
   | None -> ());
  ignore parts
