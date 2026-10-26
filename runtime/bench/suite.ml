(* Benchmark suite on the verified ol core: one tick per request, no HTTP.
   usage: suite DIR      (DIR holds app.ol and suite/*.ol)
   Prints, per benchmark: "suite NAME hash=... median_us=..." *)

open Olc
open Benchlib
module C = Oc_core

let read_file f =
  let ic = open_in_bin f in
  let s = really_input_string ic (in_channel_length ic) in
  close_in ic;
  s

let vint i = C.VInt (Zint.z_of_int i)
let vstr s = C.VStr s
let rid = vint 2_000_000_000
let rel = Lexer.intern
let fuel = 1_000_000

let body_of out =
  List.find_map
    (function "response", [ _; _; _; C.VStr b ] -> Some b | "redirect", [ _; C.VStr l ] -> Some ("redirect " ^ l) | _ -> None)
    out

(* OL_INCR=1 times the incremental tick (Incr.itick) instead: on the state
   as a previous tick left it (a GET that matched nothing), when that tick
   keeps the state; otherwise (programs whose state no next rule keeps) on
   the state alone, with no previous tick. OL_INCR=ist times the tick the
   server runs ([IncrState.ist_tick]: also checks the inputs' types and
   builds the next state's list), from the carried state of such a tick. *)
let incr = Sys.getenv_opt "OL_INCR" = Some "1"
let incr_ist = Sys.getenv_opt "OL_INCR" = Some "ist"

let run name file state inputs =
  let p = Elab.compile (read_file file) in
  let state = C.add_facts state [] in
  (* one tick: its outputs, and whether it is the same as the full tick *)
  let tick =
    if incr_ist then begin
      let cold = C.ist_new fuel p.Elab.prog state in
      let warm_in = [ (rel "request", [ vint 1_999_999_999; vstr "GET"; vstr "/warm" ]) ] in
      let i =
        match C.ist_tick cold warm_in with
        | Some (((i, _), _), _) when C.db_eqb i.C.ist_db state && i.C.ist_ps <> None ->
            Printf.printf "suite %s incremental (ist), warm\n" name; i
        | _ -> Printf.printf "suite %s incremental (ist), cold\n" name; cold
      in
      (match (C.tick fuel p.Elab.prog state inputs, C.ist_tick i inputs) with
       | Some (s', out), Some (((i', _), _), out') when C.db_eqb s' i'.C.ist_db && C.db_eqb out out' -> ()
       | _ -> failwith "incremental tick differs");
      fun () -> Option.map snd (C.ist_tick i inputs)
    end
    else if not incr then fun () -> Option.map snd (C.tick fuel p.Elab.prog state inputs)
    else begin
      let pl = C.iplan_of p.Elab.prog in
      let cold = C.pst_init state in
      let warm_in = [ (rel "request", [ vint 1_999_999_999; vstr "GET"; vstr "/warm" ]) ] in
      let ps =
        match C.itick pl fuel cold warm_in with
        | Some (((ps, _), _), _) when C.db_eqb (C.pst_db pl ps) state -> Printf.printf "suite %s incremental, warm\n" name; ps
        | _ -> Printf.printf "suite %s incremental, cold\n" name; cold
      in
      (match (C.tick fuel p.Elab.prog state inputs, C.itick pl fuel ps inputs) with
       | Some (s', out), Some (((ps', _), _), out') when C.db_eqb s' (C.pst_db pl ps') && C.db_eqb out out' -> ()
       | _ -> failwith "incremental tick differs");
      fun () -> Option.map snd (C.itick pl fuel ps inputs)
    end
  in
  (* OL_TICK_BUDGET=N times each tick within a budget of N (the server's
     --tick-budget), and prints what one tick cost *)
  let tick =
    match Option.bind (Sys.getenv_opt "OL_TICK_BUDGET") int_of_string_opt with
    | None -> tick
    | Some n ->
        let r, left = Ol_budget.with_budget n tick in
        Printf.printf "suite %s budget used=%d
" name (n - left);
        ignore r;
        fun () -> fst (Ol_budget.with_budget n tick)
  in
  let body =
    match tick () with
    | Some out -> Option.value ~default:"<no response>" (body_of out)
    | None -> "<out of fuel>"
  in
  Printf.printf "suite %s hash bytes=%d fnv=%016Lx\n%!" name (String.length body) (fnv body);
  measure "suite" name 0 (fun () -> ignore (Sys.opaque_identity (tick ())));
  (* OL_LOOP_SECS=S keeps ticking for S seconds, for an external profiler *)
  match Sys.getenv_opt "OL_LOOP_SECS" with
  | Some secs ->
      let stop = Unix.gettimeofday () +. float_of_string secs in
      while Unix.gettimeofday () < stop do
        for _ = 1 to 20 do ignore (Sys.opaque_identity (tick ())) done
      done
  | None -> ()

let todos n =
  List.init n (fun k ->
      let i = k + 1 in
      (rel "todo", [ vint i; vstr (title i); C.VBool (i mod 3 = 0) ]))

let () =
  Gcconf.apply ();
  let dir = Sys.argv.(1) in
  let only = if Array.length Sys.argv > 2 then Some Sys.argv.(2) else None in
  let want n = match only with None -> true | Some o -> o = n in
  let get path = [ (rel "request", [ rid; vstr "GET"; vstr path ]) ] in
  if want "todo-get-10" then run "todo-get-10" (dir ^ "/app.ol") (todos 10) (get "/");
  if want "todo-get-100" then run "todo-get-100" (dir ^ "/app.ol") (todos 100) (get "/");
  if want "todo-get-1000" then run "todo-get-1000" (dir ^ "/app.ol") (todos 1000) (get "/");
  if want "todo-post-1000" then
    run "todo-post-1000" (dir ^ "/app.ol") (todos 1000)
      [ (rel "request", [ rid; vstr "POST"; vstr "/add" ]); (rel "form", [ rid; vstr "title"; vstr "New item" ]) ];
  if want "reach-200" then begin
    let n = 200 in
    let edges =
      List.concat
        (List.init n (fun k ->
             let i = k + 1 in
             (if i < n then [ (rel "edge", [ vint i; vint (i + 1) ]) ] else [])
             @ [ (rel "edge", [ vint i; vint ((i * 7 mod n) + 1) ]) ]))
    in
    run "reach-200" (dir ^ "/suite/reach.ol") edges
      (get "/reach/1" @ [ (rel "segment", [ rid; vint 0; vstr "reach" ]); (rel "segment", [ rid; vint 1; vstr "1" ]) ])
  end;
  if want "report-300x1500" then begin
    let c = 300 and m = 1500 in
    let customers = List.init c (fun k -> (rel "customer", [ vint (k + 1); vstr ("cust" ^ string_of_int (k + 1)) ])) in
    let orders =
      List.init m (fun k ->
          let o = k + 1 in
          (rel "order", [ vint o; vint ((o * 13 mod c) + 1); vint ((o * 37 mod 100) + 1) ]))
    in
    run "report-300x1500" (dir ^ "/suite/report.ol") (customers @ orders) (get "/report")
  end
