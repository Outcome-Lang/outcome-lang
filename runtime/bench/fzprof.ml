(* Friendzi under load, to see where a server tick's time goes: LOBBIES
   Battle Royale lobbies, each with a host screen and PLAYERS phones, play
   ROUNDS rounds (every matchup reported by one of its players, then the
   results timer runs out on the clock). Every event goes through the
   serial server path (Server.run_tick's steps, timed one by one), with
   every connection synced to its share of the lobby.

     fzprof FILE LOBBIES PLAYERS ROUNDS [DB]

   DB: store the state in SQLite there (default: in memory).
   FZ_INCR=1 times incremental ticks (Incr.itick) instead of tick;
   FZ_INCR=check runs both on every event and fails if they differ.
   FZ_FORCE_SNAPSHOT=1 includes reading the full resulting state in the
   tick time, including on the incremental and generated paths.
   FZ_EVENTS=KIND prints each KIND event's tick and commit times and how
   many state facts it changed; FZ_STRATA=KIND also times the incremental
   tick's strata on KIND events (per stratum, with FZ_STRATA_V=1 per
   event too), its next step, and building the state's list (pst_db). *)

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

(* OL_GEN_KIND=w: the events whose Wasm step trapped (a bail, the tick
   falls back), by kind *)
let wasm_traps : (string, int) Hashtbl.t = Hashtbl.create 8
let wasm_trap_at : (string * string, unit) Hashtbl.t = Hashtbl.create 8
let () =
  at_exit (fun () ->
    if Hashtbl.length wasm_traps > 0 then
      Printf.printf "wasm steps trapped: %s
"
        (String.concat ", " (Hashtbl.fold (fun k n a -> Printf.sprintf "%s %d" k n :: a) wasm_traps [])))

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
  let force_snapshot = Sys.getenv_opt "FZ_FORCE_SNAPSHOT" = Some "1" in
  let db_path = if Array.length Sys.argv > 5 then Some Sys.argv.(5) else None in
  Gcconf.apply ();
  Server.quiet := true;
  (* FZ_NOPROVE=1: skip the checker's proofs (the program as written, evaluated as usual) *)
  if Sys.getenv_opt "FZ_NOPROVE" <> None then Elab.proving := false;
  let p = Elab.compile ~file (read file) in
  (* FZ_GEN=PLUGIN.cmxs (ol gen code FILE PLUGIN.cmxs), with OL_GEN=1 and
     FZ_INCR=1: incremental ticks run through the generated code
     (Server.Cur over GirServer.gst) *)
  (match Sys.getenv_opt "FZ_GEN" with
   | Some f -> ( try Dynlink.loadfile f with Dynlink.Error e -> failwith (Dynlink.error_message e))
   | None -> ());
  (* OL_GEN=1 (or check) OL_GEN_KIND=w: the in-place code compiled to Wasm
     (Girwasm.register_server), ticking as 'h' does *)
  let wasm = Gir_hook.enabled && Gir_hook.wasm_wanted in
  if wasm then
    (match Girwasm.register_server p.Elab.prog (Server.fuel ()) with
     | Ok () -> Printf.printf "OL_GEN_KIND=w: Wasm module registered\n%!"
     | Error e -> Printf.printf "OL_GEN_KIND=w: not compiled (%s)\n%!" e);
  let st = Server.load_state p ~db_path in
  if Sys.getenv_opt "FZ_GEN" <> None || wasm then
    Printf.printf "generated code: %s\n%!"
      (match Server.Cur.gen st.Server.cur with Some KH -> "in place" | Some KM -> "strata skipped" | Some KW -> "strata skipped, in place" | Some KD -> "strata skipped, state as base and overlays" | Some KA -> "strata skipped, state as base and overlays, aggregate stores" | Some KAK -> "strata skipped, state as base and overlays, aggregate stores and pages" | Some KK -> "strata skipped, state as base and overlays, pages kept in order" | Some KC -> "carried tables" | None -> "none for this program");
  at_exit (fun () -> if Sys.getenv_opt "FZ_GEN" <> None || wasm then Printf.printf "generated code: %d ticks ran through it\n" !Server.Cur.gen_ticks);
  if Sys.getenv_opt "FZ_NOSHARE" = None then Server.install_sharing st;
  let share_t = ref 0. in
  let inner = !Server.after_commit in
  Server.after_commit := (fun sp -> let t0 = Unix.gettimeofday () in inner sp; share_t := !share_t +. (Unix.gettimeofday () -. t0));
  let null = Unix.openfile Filename.null [ Unix.O_WRONLY ] 0 in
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
  let pl = if plocal then Some (Plocal.create p (Server.db_of st)) else None in
  let checked = ref 0 in
  let rsize : (string, int * int) Hashtbl.t = Hashtbl.create 8 in
  let changed : (string, int * int) Hashtbl.t = Hashtbl.create 8 in
  (* the next carried state of an incremental tick, committed with it *)
  let pending = ref None in
  let iticks = ref 0 and ichecked = ref 0 in
  let dump_n = ref 0 and dumped_prev = ref None in
  let rounds_started = ref false and traced = ref [] and trace_written = ref false in
  at_exit (fun () ->
      if incr_mode <> None then
        Printf.printf "incr: %d incremental ticks, %d checked against tick, all equal\n" !iticks !ichecked);
  (* events whose tick did not run through generated code (it bailed) *)
  let gen_fallbacks : (string, int) Hashtbl.t = Hashtbl.create 8 in
  at_exit (fun () ->
      Hashtbl.iter (fun k n -> Printf.printf "generated code: %d %s ticks fell back to the interpreter\n" n k) gen_fallbacks);
  (* allocation per tick, by kind of event: minor words, words promoted to
     the major heap, words allocated directly in the major heap *)
  let gcacc : (string, float array) Hashtbl.t = Hashtbl.create 8 in
  let gc_add kind (a : Gc.stat) (b : Gc.stat) =
    let x = match Hashtbl.find_opt gcacc kind with Some x -> x | None -> let x = Array.make 4 0. in Hashtbl.add gcacc kind x; x in
    x.(0) <- x.(0) +. (b.Gc.minor_words -. a.Gc.minor_words);
    x.(1) <- x.(1) +. (b.Gc.promoted_words -. a.Gc.promoted_words);
    x.(2) <- x.(2) +. (b.Gc.major_words -. a.Gc.major_words -. (b.Gc.promoted_words -. a.Gc.promoted_words));
    x.(3) <- x.(3) +. 1.
  in
  at_exit (fun () ->
      Printf.printf "%-14s %7s %12s %12s %12s  (words per tick)\n" "gc" "count" "minor" "promoted" "major direct";
      Hashtbl.iter (fun k x -> Printf.printf "%-14s %7.0f %12.0f %12.0f %12.0f\n" k x.(3) (x.(0) /. x.(3)) (x.(1) /. x.(3)) (x.(2) /. x.(3))) gcacc);
  let run_tick kind inputs =
    match (pl, incr_mode) with
    | Some pl, _ ->
        let r = Plocal.tick pl (Server.db_of st) inputs in
        let n, k = try Hashtbl.find rsize kind with Not_found -> (0, 0) in
        Hashtbl.replace rsize kind (n + 1, k + Plocal.stats.last_r);
        Option.map (fun (s', out) -> ((fun () -> s'), out)) r
    | None, None -> Option.map (fun (s', out) -> ((fun () -> s'), out)) (tick (Server.fuel ()) p.Elab.prog (Server.db_of st) inputs)
    | None, Some "check" -> (
        let s = Server.db_of st in
        incr iticks;
        match (tick (Server.fuel ()) p.Elab.prog s inputs, Server.incr_tick st inputs) with
        | Some (s', out), Some (next, out') ->
            if not (db_eqb (Server.Cur.db (Server.Cur.next next)) s' && db_eqb out out') then failwith "incremental tick differs";
            pending := Some next;
            incr ichecked;
            Some ((fun () -> s'), out)
        | None, None -> None
        | _ -> failwith "incremental tick differs (fuel)")
    | None, Some _ -> (
        incr iticks;
        let g0 = !Server.Cur.gen_ticks in
        let r = Server.incr_tick st inputs in
        if Server.Cur.gen st.Server.cur <> None && !Server.Cur.gen_ticks = g0 then
          Hashtbl.replace gen_fallbacks kind (1 + Option.value ~default:0 (Hashtbl.find_opt gen_fallbacks kind));
        match r with
        | Some (next, out) -> pending := Some next; Some ((fun () -> Server.Cur.db (Server.Cur.next next)), out)
        | None -> None)
  in
  (* FZ_STRATA=KIND: on every KIND event, the incremental tick's strata
     again (an untrusted copy of Plan.run_strata_cp, timed per stratum), on a
     pstate of its own kept up to date with Incr.itick on every event *)
  let strata_kind = Sys.getenv_opt "FZ_STRATA" in
  let ipl = iplan_of p.Elab.prog in
  let myps = ref (pst_init (Server.db_of st)) in
  let nstrata = List.length ipl.ip_strata in
  let s_time = Array.make nstrata 0. and s_runs = Array.make nstrata 0 and s_changed = Array.make nstrata 0 in
  let s_facts = Array.make nstrata 0 and s_events = ref 0 and s_next = ref 0. and s_all = ref 0. in
  let last_prof = ref "" and nrun = ref 0 in
  let profile_strata kind inputs =
    if strata_kind = Some kind then begin
      incr s_events;
      nrun := 0;
      let ps = !myps in
      let fuel = Server.fuel () in
      let t0 = Unix.gettimeofday () in
      let dirty = Option.map (fun ch -> rs_of (fact_rels inputs @ ch)) ps.ps_dirty in
      let rec go i sps dirty m =
        match sps with
        | [] -> m
        | (sp, prs) :: sps' ->
            if dirty_in dirty sp.sp_reads then begin
              let ta = Unix.gettimeofday () in
              match stratum_mp fuel sp prs (rm_clear sp.sp_heads m) with
              | Some m1 ->
                  let ch = List.filter (fun r -> not (facts_eqb (rfacts m r) (rfacts m1 r))) sp.sp_heads in
                  s_time.(i) <- s_time.(i) +. (Unix.gettimeofday () -. ta);
                  s_runs.(i) <- s_runs.(i) + 1;
                  incr nrun;
                  if ch <> [] then s_changed.(i) <- s_changed.(i) + 1;
                  if Sys.getenv_opt "FZ_STRATA_V" <> None then
                    Printf.printf "    #%d %.3f ms%s: %s\n" i ((Unix.gettimeofday () -. ta) *. 1e3) (if ch <> [] then " CHANGED" else "")
                      (String.concat " " (List.map (fun r -> Printf.sprintf "%s=%d" r (List.length (rfacts m1 r))) (List.sort_uniq compare sp.sp_heads)));
                  s_facts.(i) <- s_facts.(i) + List.fold_left (fun n r -> n + List.length (rfacts m1 r)) 0 sp.sp_heads;
                  go (i + 1) sps' (Option.map (rs_add_all ch) dirty) m1
              | None -> failwith "fuel"
            end
            else go (i + 1) sps' dirty m
      in
      let mf = go 0 (plans_of ipl.ip_strata) dirty (rm_add inputs ps.ps_map) in
      let t1 = Unix.gettimeofday () in
      let m1 = rm_index ipl.ip_nix mf in
      let t1' = Unix.gettimeofday () in
      ignore (next_step m1 ipl.ip_next m1);
      let t2 = Unix.gettimeofday () in
      if Sys.getenv_opt "FZ_NEXT_V" <> None then begin
        Printf.printf "    next: index %.3f ms\n" ((t1' -. t1) *. 1e3);
        List.iter
          (fun np ->
            let ta = Unix.gettimeofday () in
            let a, r = rel_delta m1 np in
            let dt = Unix.gettimeofday () -. ta in
            if dt > 2e-6 then
              Printf.printf "    next %s: %.3f ms, mode %s, %d facts, +%d -%d\n" np.np_rel (dt *. 1e3)
                (match np.np_mode with KAll -> "all" | KAnti _ -> "anti" | KScan -> "scan")
                (List.length (rfacts m1 np.np_rel)) (List.length a) (List.length r))
          ipl.ip_next
      end;
      s_next := !s_next +. (t2 -. t1);
      last_prof := Printf.sprintf " [strata %.3f, next step %.3f, %d strata run]" ((t1 -. t0) *. 1e3) ((t2 -. t1) *. 1e3) !nrun;
      s_all := !s_all +. (t2 -. t0)
    end;
    if strata_kind <> None then begin
      let ta = Unix.gettimeofday () in
      match itick ipl (Server.fuel ()) !myps inputs with
      | Some (((ps', _), _), _) ->
          let tb = Unix.gettimeofday () in
          myps := ps';
          if strata_kind = Some kind then begin
            ignore (pst_db ipl ps');
            let tc = Unix.gettimeofday () in
            ignore (db_okb p.Elab.prog.decls inputs);
            let td = Unix.gettimeofday () in
            last_prof := Printf.sprintf "%s [itick %.3f, then pst_db %.3f, db_okb inputs %.3f]" !last_prof
                ((tb -. ta) *. 1e3) ((tc -. tb) *. 1e3) ((td -. tc) *. 1e3)
          end
      | None -> failwith "fuel"
    end
  in
  at_exit (fun () ->
      if strata_kind <> None && !s_events > 0 then begin
        let n = float !s_events in
        Printf.printf "strata on %d %s events: %.3f ms per event (strata+next), next step %.3f ms\n" !s_events
          (Option.get strata_kind) (!s_all /. n *. 1e3) (!s_next /. n *. 1e3);
        let idx = List.init nstrata Fun.id |> List.filter (fun i -> s_runs.(i) > 0) in
        let idx = List.sort (fun a b -> compare s_time.(b) s_time.(a)) idx in
        Printf.printf "  %d of %d strata run at least once\n" (List.length idx) nstrata;
        List.iteri
          (fun k i ->
            if k < 25 then
              let sp = List.nth ipl.ip_strata i in
              Printf.printf "  #%-3d %7.3f ms  runs %3d changed %3d  facts/run %6.0f  reads [%s] heads [%s]\n" i
                (s_time.(i) /. n *. 1e3) s_runs.(i) s_changed.(i)
                (float s_facts.(i) /. float s_runs.(i))
                (String.concat " " (List.sort_uniq compare sp.sp_reads))
                (String.concat " " sp.sp_heads))
          idx
      end);
  let verify kind inputs r =
    if check then begin
      let full = tick (Server.fuel ()) p.Elab.prog (Server.db_of st) inputs in
      (match (full, r) with
       | Some (s1, o1), Some (s2, o2) when db_eqb s1 (s2 ()) && db_eqb o1 o2 ->
           let d = match dirty p.Elab.pspec (Server.db_of st) s1 with Some d -> List.length d | None -> -1 in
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
    let before = Server.db_of st in
    profile_strata kind inputs;
    (* FZ_DUMP=FILE: the state and inputs of the event before the Nth event
       of kind K (FZ_DUMP_KIND, default report; FZ_DUMP_N, default 101) and
       of that event, for bench/ceiling.exe *)
    (* FZ_TRACE=FILE: every event's state and inputs from the first event of
       the rounds (FZ_TRACE_FROM events after setup, default 0) for FZ_TRACE_LEN
       events (default 300), with each event's kind, for bench/ceiling.exe *)
    (match Sys.getenv_opt "FZ_TRACE" with
     | Some f when !rounds_started ->
         let len = Option.value ~default:300 (Option.bind (Sys.getenv_opt "FZ_TRACE_LEN") int_of_string_opt) in
         if List.length !traced < len then traced := (kind, Server.db_of st, inputs) :: !traced;
         if List.length !traced = len && not !trace_written then begin
           trace_written := true;
           let oc = open_out_bin f in
           Marshal.to_channel oc (List.rev !traced : (string * db * db) list) [];
           close_out oc
         end
     | _ -> ());
    (match Sys.getenv_opt "FZ_DUMP" with
     | Some f ->
         let dk = Option.value ~default:"report" (Sys.getenv_opt "FZ_DUMP_KIND") in
         let dn = Option.value ~default:101 (Option.bind (Sys.getenv_opt "FZ_DUMP_N") int_of_string_opt) in
         let cur = (Server.db_of st, inputs) in
         if kind = dk then begin
           incr dump_n;
           if !dump_n = dn then begin
             let oc = open_out_bin f in
             Marshal.to_channel oc ([ Option.get !dumped_prev; cur ] : (db * db) list) [];
             close_out oc
           end
         end;
         dumped_prev := Some cur
     | None -> ());
    let g0 = Gc.quick_stat () in
    let t0 = Unix.gettimeofday () in
    let traps0 = !Girwasm.traps in
    let r = run_tick kind inputs in
    (match r with Some (next, _) when force_snapshot -> ignore (next ()) | _ -> ());
    if !Girwasm.traps > traps0 then begin
      Hashtbl.replace wasm_traps kind (1 + Option.value ~default:0 (Hashtbl.find_opt wasm_traps kind));
      (* where it trapped (the backtrace's first frame), once per kind and place *)
      let msg = Wasmrt.last_error () in
      let frame =
        let n = String.length msg in
        let rec find i = if i + 1 >= n then None else if msg.[i] = '0' && msg.[i + 1] = 'x' then Some i else find (i + 1) in
        match find 0 with
        | Some i ->
            let j = ref (i + 2) in
            while !j < n && (match msg.[!j] with '0' .. '9' | 'a' .. 'f' -> true | _ -> false) do incr j done;
            String.sub msg i (!j - i)
        | None -> "?" in
      if not (Hashtbl.mem wasm_trap_at (kind, frame)) then begin
        Hashtbl.replace wasm_trap_at (kind, frame) ();
        if Sys.getenv_opt "FZ_TRAPS" = Some "1" then Printf.printf "wasm trap in %s at %s (inputs: %d facts)
%!" kind frame (List.length inputs)
      end
    end;
    let t0' = Unix.gettimeofday () in
    gc_add kind g0 (Gc.quick_stat ());
    verify kind inputs r;
    let t0 = t0 +. (Unix.gettimeofday () -. t0') in
    match r with
    | None -> failwith "out of fuel"
    | Some (state', out) ->
        let t1 = Unix.gettimeofday () in
        (* the list of the state, only if a check reads it (as Server.run_tick) *)
        let errs = match !pending with Some sp -> Server.violations_step p inputs sp out | None -> Server.violations p ~before inputs (state' ()) out in
        let t2 = Unix.gettimeofday () in
        if errs <> [] then failwith (String.concat "; " errs);
        share_t := 0.;
        ignore (match !pending with Some sp -> Server.commit_step st sp out | None -> Server.commit st (state' (), out));
        pending := None;
        let t3 = Unix.gettimeofday () in
        Server.deliver st rid out;
        let t4 = Unix.gettimeofday () in
        add kind 0 (t1 -. t0); add kind 1 (t2 -. t1); add kind 2 (t3 -. t2); add kind 3 (t4 -. t3);
        if Sys.getenv_opt "FZ_EVENTS" = Some kind then begin
          let after = Server.db_of st in
          let ch = List.length (fresh after before) + List.length (fresh before after) in
          Printf.printf "  %s: tick %.3f ms, commit %.3f ms (share %.3f), %d state facts changed, %d outputs%s\n%!" kind
            ((t1 -. t0) *. 1e3) ((t3 -. t2) *. 1e3) (!share_t *. 1e3) ch (List.length out) !last_prof
        end;
        add "(share alone)" 2 !share_t; count kind; count "(share alone)"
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
  rounds_started := true;
  (* a trace shorter than FZ_TRACE_LEN (the rounds ended first) is written at exit *)
  at_exit (fun () ->
      match Sys.getenv_opt "FZ_TRACE" with
      | Some f when not !trace_written && !traced <> [] ->
          let oc = open_out_bin f in
          Marshal.to_channel oc (List.rev !traced : (string * db * db) list) [];
          close_out oc
      | _ -> ());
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
  Printf.printf "rounds: %.2f s; %d state facts; lobbies between %d, playing %d, results %d, finished %d\n" (t_end -. t_setup)
    (List.length (Server.db_of st)) (n "between") (n "playing") (n "results") (n "finished");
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
