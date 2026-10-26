(* Incremental ticks (Incr.itick) against the full tick on any program:
   random HTTP requests, WebSocket messages (fields drawn from the values in
   the current state), opens, closes and clock ticks. Every tick's next
   state, delta and outputs must agree; the full tick's result is committed.

     incrcheck FILE RUNS EVENTS [SEED] *)

open Oc_core
open Olc

let read f =
  let ic = open_in_bin f in
  let s = really_input_string ic (in_channel_length ic) in
  close_in ic;
  s

let z = Zint.z_of_int
let vint i = VInt (z i)
let rel = Lexer.intern

(* a starting state for the benchmark programs *)
let seed_state file =
  match Filename.basename file with
  | "app.ol" ->
      List.init 40 (fun k -> (rel "todo", [ vint (k + 1); VStr (Printf.sprintf "item <%d>" k); VBool (k mod 3 = 0) ]))
  | "reach.ol" ->
      let n = 30 in
      List.concat
        (List.init n (fun k ->
             let i = k + 1 in
             (if i < n then [ (rel "edge", [ vint i; vint (i + 1) ]) ] else []) @ [ (rel "edge", [ vint i; vint ((i * 7 mod n) + 1) ]) ]))
  | "report.ol" ->
      List.init 20 (fun k -> (rel "customer", [ vint (k + 1); VStr ("c" ^ string_of_int k) ]))
      @ List.init 60 (fun k -> (rel "order", [ vint (k + 1); vint ((k * 13 mod 20) + 1); vint (k mod 7) ]))
  | _ -> []

let () =
  let file = Sys.argv.(1) and runs = int_of_string Sys.argv.(2) and events = int_of_string Sys.argv.(3) in
  let seed = if Array.length Sys.argv > 4 then int_of_string Sys.argv.(4) else 1 in
  Server.quiet := true;
  let p = Elab.compile ~file (read file) in
  let prog = p.Elab.prog in
  let pl = iplan_of prog in
  let msgs = p.Elab.msgs_in in
  let has n = List.mem_assoc n p.Elab.rels in
  let fuel = Server.fuel () in
  let ticks = ref 0 and full = ref 0 and bad = ref 0 and changed = ref 0 and fallback = ref 0 in
  for run = 1 to runs do
    Random.init ((seed * 1000) + run);
    let st = Server.load_state p ~db_path:None ~import:None in
    Server.set_db st (add_facts (seed_state file) (Server.db_of st));
    st.Server.last_rid <- 10_000_000_000_000;
    let ps = ref (pst_init (Server.db_of st)) in
    let conns = ref [] in
    for _ = 1 to events do
      let strs = ref [ "royale"; "party"; "vote"; "judge"; "alice"; "x"; ""; "1"; "2"; "add"; "reach"; "report" ]
      and ints = ref [ 0; 1; 2; 3; 5; 10; 100; -1 ] in
      let rec add_v = function
        | VStr s -> strs := s :: !strs
        | VInt n -> ints := Zint.int_of_z n :: !ints
        | VPair (a, b) | VCons (a, b) -> add_v a; add_v b
        | VInl a | VInr a -> add_v a
        | _ -> ()
      in
      List.iter (fun (_, vs) -> List.iter add_v vs) (Server.db_of st);
      let strs = Array.of_list !strs and ints = Array.of_list !ints in
      let any_s () = strs.(Random.int (Array.length strs)) and any_i () = ints.(Random.int (Array.length ints)) in
      let value (_, ty) =
        match ty with
        | TInt -> vint (any_i ())
        | TStr -> VStr (any_s ())
        | TBool -> VBool (Random.bool ())
        | _ -> VUnit
      in
      let fields name =
        match List.assoc_opt name p.Elab.rels with
        | Some ri -> (match ri.Elab.cols with _ :: _ :: cols -> List.map (fun (cn, t) -> (cn, Elab.core_ty t)) cols | _ -> [])
        | None -> []
      in
      let rid = Server.next_rid st in
      let ev =
        match Random.int 12 with
        | 0 when has "clock" -> Some (EvClock (z rid, z rid))
        | 1 | 2 when has "request" ->
            let seg () = if Random.bool () then any_s () else string_of_int (any_i ()) in
            let path =
              match Random.int 6 with
              | 0 -> "/"
              | 1 -> "/add"
              | 2 -> "/" ^ seg ()
              | 3 -> "/report"
              | _ -> "/" ^ seg () ^ "/" ^ seg ()
            in
            let meth = if Random.int 3 = 0 then "POST" else "GET" in
            let body = Printf.sprintf "title=%s&id=%d&text=%s" (any_s ()) (any_i ()) (any_s ()) in
            Some (EvHttp (z rid, z rid, meth, path, "application/x-www-form-urlencoded", body, [], ""))
        | 3 when msgs <> [] || has "ws_close" ->
            let c = rid in
            conns := c :: !conns;
            Some (EvWsOpen (z rid, z rid, z c))
        | 4 when !conns <> [] && has "ws_close" ->
            let c = List.nth !conns (Random.int (List.length !conns)) in
            Some (EvWsClose (z rid, z rid, z c))
        | _ when msgs <> [] ->
            let name, _ = List.nth msgs (Random.int (List.length msgs)) in
            let c = if !conns = [] || Random.int 8 = 0 then 2 + Random.int 5 else List.nth !conns (Random.int (List.length !conns)) in
            Some (EvWsMsg (z rid, z rid, z c, encode name (List.map value (fields name))))
        | _ when has "request" ->
            Some (EvHttp (z rid, z rid, "GET", "/", "", "", [], ""))
        | _ -> None
      in
      match ev with
      | None -> ()
      | Some ev ->
          let inputs = Server.event_inputs st ev in
          let s = (Server.db_of st) in
          incr ticks;
          let r1 = tick fuel prog s inputs and r2 = itick pl fuel !ps inputs in
          let fail what =
            incr bad;
            if !bad <= 5 then Printf.printf "MISMATCH run %d tick %d: %s\n%!" run !ticks what
          in
          (match (r1, r2) with
          | None, None -> ()
          | Some (s', out), Some (((ps', adds), dels), out') ->
              if (!ps).ps_dirty = None then incr full;
              if ps'.ps_dirty = None then incr fallback;
              if adds <> [] || dels <> [] then incr changed;
              if not (db_eqb (pst_db pl ps') s') then fail "next state";
              if not (db_eqb out out') then fail "outputs";
              if not (db_eqb adds (fresh s' s)) then fail "added";
              if not (db_eqb dels (fresh s s')) then fail "removed";
              if Server.violations p ~before:(Server.db_of st) inputs s' out = [] then begin
                ignore (Server.commit st (s', out));
                ps := ps'
              end
          | _ -> fail "one tick failed")
    done
  done;
  Printf.printf "%s: %d ticks compared (%d changed the state, %d without a previous tick, %d full), %d mismatches\n"
    file !ticks !changed !full !fallback !bad;
  if !bad > 0 then exit 1
