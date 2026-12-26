(* Two opt-in ways to do less work per tick give the same server:
   - OL_REUSE (Page_reuse, theories/Reuse.v): a request answered from an
     earlier one's outputs while the state stays as it is;
   - OL_DEMAND (Demand_plan, theories/Demand.v): views evaluated only for the
     keys a tick asks about.
   Random requests through the serial server path, with each, both and
   neither, give the same replies and the same states; states are also set
   from outside in between (a rolled back group, dev tools). Every kept
   answer is compared with the tick's as well (OL_REUSE=check). *)
open Oc_core
open Olc

let z = Zint.z_of_int
let read f = let ic = open_in_bin f in let s = really_input_string ic (in_channel_length ic) in close_in ic; s

let rec root dir =
  if Sys.file_exists (Filename.concat dir "examples/todo/todo.ol") then dir
  else if Filename.dirname dir = dir then failwith "no examples directory"
  else root (Filename.dirname dir)
let at_root f = Filename.concat (root (Sys.getcwd ())) f

type req = { meth : string; path : string; body : string; back : bool }

let run p reqs =
  Server.reuse := None;
  let st = Server.load_state p ~db_path:None in
  st.Server.last_rid <- 10_000_000_000_000;
  Server.pool := None;
  let out = ref [] and curs = ref [] in
  List.iteri (fun i r ->
    curs := st.Server.cur :: !curs;
    if r.back && i > 5 then st.Server.cur <- List.nth !curs 3;
    let rid = Server.next_rid st in
    let ctype = if r.body = "" then "" else "application/x-www-form-urlencoded" in
    (* the time and the random bytes are new in every request *)
    let ev = EvHttp (z rid, z (1_800_000_000_000 + (7 * i)), r.meth, r.path, ctype, r.body, [ ("host", "localhost") ], Printf.sprintf "%032x" (i * 7919)) in
    Server.enqueue st ~what:"" ~rid ev (fun res ->
      let shown = match res with
        | Server.Committed o -> List.sort compare (List.map Zint.show_fact o)
        | Server.Failed m -> [ "failed: " ^ m ] in
      out := (shown, List.map Zint.show_fact (Server.db_of st)) :: !out);
    Server.drain st) reqs;
  List.rev !out

let pick l = List.nth l (Random.int (List.length l))
let num () = string_of_int (1 + Random.int 4)

(* what a page view may do with the time decides whether its outputs can be
   kept: the guestbook's rate limits forget old attempts in whatever tick
   comes next, so there every request's result depends on when it came and
   none may be reused *)
let by_the_clock = [ "guestbook.ol" ]

(* not reused yet, though it could be: [now(t) :- time(_, t)] is derived in
   every tick, and [reuse_req_ok] asks that no live rule reads the time, not
   whether a page view reads [now] *)
let too_careful = [ "jobs.ol" ]

let programs =
  [ ("examples/todo/todo.ol", [ "/"; "/nope" ], (fun () -> pick [ ("/add", "title=a" ^ num ()); ("/toggle/" ^ num (), ""); ("/delete/" ^ num (), ""); ("/add", "title=") ]));
    ("examples/shop/shop.ol", [ "/cart"; "/quote?price=2.50&qty=3&tax=825"; "/quote?price=x"; "/nope" ], (fun () -> pick [ ("/add", "item=tea&price=2." ^ num () ^ "0"); ("/add", "item=&price=1") ]));
    ("examples/guestbook/guestbook.ol", [ "/"; "/nope" ], (fun () -> ("/sign", "name=n" ^ num () ^ "&text=hello")));
    ("examples/projects/projects.ol", [ "/projects/1/draft"; "/nope" ], (fun () -> pick [ ("/projects", "name=p" ^ num ()); ("/projects/" ^ num () ^ "/draft", "text=t" ^ num ()); ("/projects/" ^ num () ^ "/close", "") ]));
    ("examples/epochs/epochs.ol", [ "/"; "/status"; "/llm"; "/nope" ], (fun () -> pick [ ("/score/" ^ num () ^ "/12" ^ num (), ""); ("/result/" ^ num () ^ "/get/10/" ^ num (), "") ]));
    ("examples/deadlines/jobs.ol", [ "/"; "/nope" ], (fun () -> pick [ ("/jobs", "title=j" ^ num ()); ("/jobs/1/done", "") ])) ]

let () =
  Random.init 26;
  Server.quiet := true;
  let hits = ref 0 and asked = ref 0 in
  List.iter (fun (file, gets, post) ->
    let file = at_root file in
    let p = Elab.compile ~file (read file) in
    let reqs = List.init 400 (fun _ ->
      let back = Random.int 40 = 0 in
      if Random.int 6 > 0 then { meth = "GET"; path = pick gets; body = ""; back }
      else let path, body = post () in { meth = "POST"; path; body; back }) in
    let name = Filename.basename file in
    let with_ reuse demand =
      Server.reuse_mode := (if reuse then Some "check" else None);
      Unix.putenv "OL_DEMAND" (if demand then "1" else "0");
      let q = Server.on_demand p in
      if demand && q.Elab.prog != p.Elab.prog then incr asked;
      run q reqs in
    let plain = with_ false false in
    let h0 = !Server.reuse_hits in
    List.iter (fun (r, d) ->
      if with_ r d <> plain then failwith (Printf.sprintf "%s: reuse %b, on demand %b: differs from the plain server" name r d))
      [ (true, false); (false, true); (true, true) ];
    let h = !Server.reuse_hits - h0 in
    if List.mem name by_the_clock then (if h > 0 then failwith (name ^ ": reused outputs that depend on the time"))
    else if h = 0 && not (List.mem name too_careful) then failwith (name ^ ": no request was answered from a kept one");
    Printf.printf "reuse: %s: %d of %d requests answered from a kept one\n%!" name (h / 2) (List.length reqs);
    hits := !hits + h) programs;

  (* Views on demand change few of the programs above, if any. Here is one
     they do change, driven by what its clients send, by connections that
     close and by a clock that makes rooms stale. *)
  let p = Elab.compile ~file:(at_root "bench/rooms.ol") (read (at_root "bench/rooms.ol")) in
  Unix.putenv "OL_DEMAND" "1";
  let q = Server.on_demand p in
  if q.Elab.prog == p.Elab.prog then failwith "rooms.ol: no view was put on demand";
  let events = List.init 1500 (fun i ->
    let rid = z (100 + i) and now = z (1_800_000_000_000 + (1500 * i)) and conn = z (1 + Random.int 6) in
    match Random.int 40 with
    | 0 -> EvClock (rid, now)
    | 1 | 2 -> EvWsClose (rid, now, conn)
    | n when n < 7 -> EvWsMsg (rid, now, conn, encode "make" [ VStr (pick [ "a"; "b"; "c" ]) ])
    | n when n < 14 -> EvWsMsg (rid, now, conn, encode "enter" [ VStr (pick [ "a"; "b"; "c"; "d" ]) ])
    | _ -> EvWsMsg (rid, now, conn, encode "add" [ VStr (pick [ "x"; "y"; "" ]) ])) in
  let play p =
    Server.reuse := None;
    let st = Server.load_state p ~db_path:None in
    Server.pool := None;
    List.map (fun ev ->
      let shown = ref [] in
      Server.enqueue st ~what:"" ~rid:0 ev (function
        | Server.Committed o -> shown := List.sort compare (List.map Zint.show_fact o)
        | Server.Failed m -> shown := [ "failed: " ^ m ]);
      Server.drain st;
      (!shown, List.map Zint.show_fact (Server.db_of st))) events in
  let a = play p and b = play q in
  if a <> b then failwith "rooms.ol: on demand differs from the plain server";
  let said w = List.exists (fun (o, _) -> List.exists (fun f -> String.length f >= String.length w && String.sub f 0 (String.length w) = w) o) a in
  if not (said "count(" && said "nope(") then failwith "rooms.ol: the events did not reach the rules";
  let most = List.fold_left (fun m (_, d) -> max m (List.length d)) 0 a in
  if most < 20 then failwith "rooms.ol: the state stayed almost empty";
  Printf.printf "on demand: rooms.ol: %d events agree, up to %d facts\n%!" (List.length events) most;

  (* wrong hints are refused *)
  let p = (Elab.compile ~file:"app.ol" (read (at_root "bench/app.ol"))).Elab.prog in
  let pages = Page_reuse.plan p in
  if not pages.Page_reuse.ok then failwith "app.ol: the plan was refused";
  (* with the [tick] fact every request comes with: without it the rules that
     read it cannot fire, and storing the id would not matter *)
  let tick = ("tick", [ VInt (z 7) ]) in
  let get = [ ("request", [ VInt (z 7); VStr "GET"; VStr "/" ]); tick ] in
  let post = [ tick; ("request", [ VInt (z 7); VStr "POST"; VStr "/add" ]); ("form", [ VInt (z 7); VStr "title"; VStr "t" ]) ] in
  let takes i = match Page_reuse.request pages i with Page_reuse.Takes _ -> true | _ -> false in
  if not (takes get) then failwith "app.ol: a GET should be reusable";
  if takes post then failwith "app.ol: a POST stores its id, so its outputs must not be reused";
  if reuse_prog_ok p (("todo", 0) :: pages.Page_reuse.rc) then failwith "a state column was taken for a request's id";
  (* a view that passes the id on, left out of the hint *)
  let rc = pages.Page_reuse.rc in
  if not (List.mem ("items", 0) rc) then failwith "app.ol: items passes the request's id on";
  if reuse_req_ok p (List.filter (fun c -> c <> ("items", 0)) rc) [] [] get then failwith "an id column left out was not noticed";
  (* with no id columns the check has nothing to refuse, and a request is alike only to itself *)
  let as_ rc b i = List.map (reuse_ren rc (z 7) (z b)) i in
  let get8 = [ ("request", [ VInt (z 8); VStr "GET"; VStr "/" ]); ("tick", [ VInt (z 8) ]) ] in
  if as_ [] 8 get = get8 then failwith "ids were swapped in columns that hold none";
  if as_ rc 8 get <> get8 then failwith "the same page under another id is not alike";
  if reuse_req_ok p pages.Page_reuse.rc [] [ "items" ] get then failwith "a relation that is not empty was taken for empty";
  if reuse_req_ok p pages.Page_reuse.rc [ "request" ] [] get then failwith "an input that is read was taken for unused";
  (* what clients send does not fill the memory: a large request is not
     remembered, and those that share their first values still spread out *)
  let pages = Page_reuse.plan p in
  let ask k path = [ ("request", [ VInt (z k); VStr "GET"; VStr path ]); ("tick", [ VInt (z k) ]) ] in
  let kinds () = Page_reuse.Kinds.stats pages.Page_reuse.kinds in
  for k = 1 to 50 do Page_reuse.keep pages (ask k (Printf.sprintf "/%d%s" k (String.make Page_reuse.max_request 'x'))) () [] done;
  if (kinds ()).Hashtbl.num_bindings <> 0 then failwith "a request over the limit was remembered";
  let headers k = List.init 40 (fun i -> ("header", [ VInt (z k); VStr (Printf.sprintf "h%d" i); VStr (if i = 39 then string_of_int k else "same") ])) in
  for k = 1 to 400 do Page_reuse.keep pages (ask k "/" @ headers k) () [] done;
  let s = kinds () in
  if s.Hashtbl.num_bindings <> 400 then failwith "a small request was not remembered";
  if s.Hashtbl.max_bucket_length > 20 then failwith "requests that differ late all have one hash";
  Printf.printf "reuse: %d kept answers equal the tick's; %d of the page programs have views on demand; wrong hints refused\n%!" !hits (!asked / 2)
