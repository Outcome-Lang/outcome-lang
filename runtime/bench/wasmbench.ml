(* The hand-written Wasm modules of bench/wasmceiling run from OCaml through
   runtime/wasmrt (wasmtime's C API), as the server will run compiled
   modules: checks each output against the Rust suite's bytes and FNV hash
   (bench/wasmceiling/check.mjs), then times the tick calls with the
   suite's method (adaptive batch of at least 2 ms, median of 11 samples;
   three runs, their median), and a bare call (tick_len, which only reads a
   global) for the OCaml-to-Wasm call overhead.

   usage: wasmbench DIR [NAME]   (DIR holds todo.wasm, reach.wasm, report.wasm:
   bench/wasmceiling/build.sh). Exit 1 on a mismatch. *)

let benches =
  [ ("todo-get-10", "todo", 10, "tick", 671, "81b48c5489d81138");
    ("todo-get-100", "todo", 100, "tick", 6793, "1b2c615d5c494172");
    ("todo-get-1000", "todo", 1000, "tick", 69795, "01519b348c895290");
    ("todo-post-1000", "todo", 1000, "post", 10, "3a16827d2bbad5e4");
    ("reach-200", "reach", 200, "tick", 23, "6ff19184838e4cdc");
    ("report-300x1500", "report", 0, "tick", 3432, "c19a650576cd9a77") ]

let fnv (s : string) =
  let h = ref (-3750763034362895579L) (* 14695981039346656037 *) in
  String.iter (fun c -> h := Int64.mul (Int64.logxor !h (Int64.of_int (Char.code c))) 1099511628211L) s;
  Printf.sprintf "%016Lx" !h

let read_file f =
  let ic = open_in_bin f in
  let s = really_input_string ic (in_channel_length ic) in
  close_in ic;
  s

let ok = function Ok x -> x | Error e -> failwith e

(* median and min microseconds per call over 11 samples of an adaptive batch *)
let time_op (op : unit -> unit) : float * float =
  let reps = ref 1 in
  let continue = ref true in
  while !continue do
    let t0 = Unix.gettimeofday () in
    for _ = 1 to !reps do op () done;
    if Unix.gettimeofday () -. t0 > 0.002 || !reps > 1 lsl 30 then continue := false else reps := !reps * 2
  done;
  let s =
    Array.init 11 (fun _ ->
        let t0 = Unix.gettimeofday () in
        for _ = 1 to !reps do op () done;
        (Unix.gettimeofday () -. t0) /. float_of_int !reps)
  in
  Array.sort compare s;
  (s.(5) *. 1e6, s.(0) *. 1e6)

(* the median (by median) of three runs *)
let three op =
  let r = List.sort compare [ time_op op; time_op op; time_op op ] in
  List.nth r 1

let () =
  let dir = Sys.argv.(1) in
  let only = if Array.length Sys.argv > 2 then Some Sys.argv.(2) else None in
  if not Wasmrt.available then (prerr_endline "wasmbench: built without wasmtime (use the ol-dev:wasmrt image)"; exit 2);
  Printf.printf "wasmtime %s (OCaml host, runtime/wasmrt)\n%!" Wasmrt.version;
  let cache = Filename.concat (Filename.get_temp_dir_name ()) "wasmbench-cache" in
  let mods = Hashtbl.create 3 in
  let modl name =
    match Hashtbl.find_opt mods name with
    | Some m -> m
    | None ->
        let m = ok (Wasmrt.compile ~cache_dir:cache (read_file (Filename.concat dir (name ^ ".wasm")))) in
        Hashtbl.add mods name m;
        m
  in
  let bad = ref 0 in
  List.iter
    (fun (name, m, n, op, want_len, want_fnv) ->
      if only = None || only = Some name then begin
        let i = ok (Wasmrt.instantiate (modl m)) in
        let setup = ok (Wasmrt.func i "setup" "i:") in
        let tick = ok (Wasmrt.func i op ":i") in
        let tick_len = ok (Wasmrt.func i "tick_len" ":i") in
        ignore (Wasmrt.call setup [| n |]);
        let run () = match Wasmrt.call tick [||] with Some p -> p | None -> failwith ("trap: " ^ Wasmrt.last_error ()) in
        ignore (run ());
        let p = run () in
        let len = Option.get (Wasmrt.call tick_len [||]) in
        let out = Option.get (Wasmrt.read i p len) in
        let h = fnv out in
        let good = String.length out = want_len && h = want_fnv in
        if not good then incr bad;
        Printf.printf "%s: bytes=%d fnv=%s %s\n%!" name (String.length out) h
          (if good then "EQUAL" else Printf.sprintf "MISMATCH (want bytes=%d fnv=%s)" want_len want_fnv);
        if good then begin
          let none = [||] in
          let tm, tmin = three (fun () -> ignore (Sys.opaque_identity (Wasmrt.call tick none))) in
          let cm, cmin = three (fun () -> ignore (Sys.opaque_identity (Wasmrt.call tick_len none))) in
          Printf.printf "%s: ocaml-wasmtime %.3f (%.3f) us median (min) | bare call %.4f (%.4f) us\n%!" name tm tmin cm cmin
        end
      end)
    benches;
  exit (if !bad > 0 then 1 else 0)
