(* How ticks scale over domains, without I/O: GET / of bench/app.ol on N
   todos, computed by the verified core's [Parallel.step] on 1, 2, 4, ...
   domains of the server's pool.

     parcpu APP.ol TODOS SECONDS DOMAINS... *)

open Oc_core
open Olc

let () =
  Gcconf.apply ();
  (match Sys.getenv_opt "PAR_MINOR" with
   | Some w -> Gc.set { (Gc.get ()) with Gc.minor_heap_size = int_of_string w }
   | None -> ());
  (match Sys.getenv_opt "PAR_SPACE" with
   | Some o -> Gc.set { (Gc.get ()) with Gc.space_overhead = int_of_string o }
   | None -> ());
  let file = Sys.argv.(1) and n = int_of_string Sys.argv.(2) and secs = float_of_string Sys.argv.(3) in
  let doms = List.map int_of_string (Array.to_list (Array.sub Sys.argv 4 (Array.length Sys.argv - 4))) in
  let ic = open_in_bin file in
  let src = really_input_string ic (in_channel_length ic) in
  close_in ic;
  let p = Elab.compile ~file src in
  let sch = Server.schema p in
  let inputs rid ev = List.map (fun (r, vs) -> (Lexer.intern r, vs)) (inputs_of p.Elab.prog.decls sch (ev (Zint.z_of_int rid))) in
  let st = ref (add_facts p.Elab.init []) in
  for i = 1 to n do
    let inp = inputs i (fun r -> EvHttp (r, r, "POST", "/add", "application/x-www-form-urlencoded", Printf.sprintf "title=todo+%d+%%3Cb%%3E" i, [], "")) in
    match tick 100_000 p.Elab.prog !st inp with Some (s, _) -> st := s | None -> failwith "tick"
  done;
  let s = !st in
  let ok _ _ _ = true in
  let pl = Pool.create (List.fold_left max 1 doms) in
  List.iter
    (fun d ->
      let batch = Array.init d (fun i -> inputs (n + 1 + i) (fun r -> EvHttp (r, r, "GET", "/", "", "", [], ""))) in
      let res = Array.make d None in
      let t0 = Unix.gettimeofday () and k = ref 0 in
      while Unix.gettimeofday () -. t0 < secs do
        Pool.run pl d (fun i -> res.(i) <- step ok 100_000 p.Elab.prog s batch.(i));
        k := !k + d
      done;
      let dt = Unix.gettimeofday () -. t0 in
      Printf.printf "%d todos, %d domains: %.0f ticks/s (%.0f us each per domain)\n%!" n d (float !k /. dt)
        (dt /. float !k *. float d *. 1e6))
    doms
