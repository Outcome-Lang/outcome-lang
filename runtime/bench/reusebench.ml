(* The same page asked again and again through the serial server path
   (Server.enqueue, drain): with and without kept outputs (OL_REUSE,
   Page_reuse). bench/app.ol with 10, 100 and 1000 todos; also a page asked
   after every write, where nothing kept can be used.
     reusebench [ROUNDS]     (from the repository's root) *)
open Oc_core
open Olc

let read f = let ic = open_in_bin f in let s = really_input_string ic (in_channel_length ic) in close_in ic; s
let z = Zint.z_of_int
let median l = let a = Array.of_list l in Array.sort compare a; a.(Array.length a / 2)

let () =
  let rounds = if Array.length Sys.argv > 1 then int_of_string Sys.argv.(1) else 2000 in
  Server.quiet := true;
  let file = "bench/app.ol" in
  let p = Elab.compile ~file (read file) in
  Printf.printf "| todos | requests | ticks: median us (fastest) | kept: median us (fastest) | kept answers |\n|---:|---|---:|---:|---:|\n%!";
  List.iter (fun n ->
    let init = List.init n (fun k -> let i = k + 1 in ("todo", [ VInt (z i); VStr (Printf.sprintf "Item %d <b>&</b>" i); VBool (i mod 3 = 0) ])) in
    let p = { p with Elab.init } in
    let once writes mode =
      Server.reuse_mode := mode;
      Server.reuse := None;
      let st = Server.load_state p ~db_path:None in
      st.Server.last_rid <- 10_000_000_000_000;
      let sizes = ref 0 in
      let ask meth path body =
        let rid = Server.next_rid st in
        let ctype = if body = "" then "" else "application/x-www-form-urlencoded" in
        let ev = EvHttp (z rid, z rid, meth, path, ctype, body, [], "") in
        let t0 = Bench_clock.now () in
        Server.enqueue st ~what:"" ~rid ev (function
          | Server.Committed o -> List.iter (function (_, vs) -> List.iter (function VStr s -> sizes := !sizes + String.length s | _ -> ()) vs) o
          | Server.Failed m -> failwith m);
        Server.drain st;
        (Bench_clock.now () -. t0) *. 1e6 in
      for _ = 1 to 20 do ignore (ask "GET" "/" "") done;
      sizes := 0;
      let h0 = !Server.reuse_hits in
      let rounds = if writes then rounds / 10 else rounds in
      let ts = List.init rounds (fun _ -> if writes then ignore (ask "POST" "/add" "title=x"); ask "GET" "/" "") in
      ((median ts, List.fold_left min infinity ts), !sizes, !Server.reuse_hits - h0) in
    List.iter (fun writes ->
      (* the two in turn, each first as often as the other: the heap a run leaves is the next one's *)
      let off = ref [] and on = ref [] and hits = ref 0 in
      let run mode l = Gc.compact (); let t, sz, h = once writes mode in l := (t, sz) :: !l; if mode <> None then hits := h in
      for k = 1 to 6 do
        if k land 1 = 0 then (run None off; run (Some "1") on) else (run (Some "1") on; run None off)
      done;
      if List.exists (fun (_, x) -> x <> snd (List.hd !off)) (!off @ !on) then failwith "the replies differ in size";
      let of_ l = (median (List.map (fun (t, _) -> fst t) l), List.fold_left (fun m ((_, x), _) -> min m x) infinity l) in
      let (a, a0) = of_ !off and (b, b0) = of_ !on and h = !hits in
      Printf.printf "| %d | %s | %.2f (%.2f) | %.2f (%.2f) | %d |\n%!" n (if writes then "GET after a POST" else "GET again") a a0 b b0 h) [ false; true ])
    [ 10; 100; 1000 ]
