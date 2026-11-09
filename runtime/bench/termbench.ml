(* Feeds a recorded terminal session to a program on the verified core, one
   tick per chunk as it came (input data(rid, bytes)), carrying the state
   from tick to tick; times the whole run.
   usage: termbench FILE.ol SESSION.rec [REPEAT] [show]
   SESSION.rec is what ol-desktop writes with OL_DESKTOP_RECORD: each chunk
   its length in decimal, a newline, and its bytes. With show, prints the
   program's output relation `line(row, text)` after the run. *)

open Benchlib
module C = Oc_core

let read_file f =
  let ic = open_in_bin f in
  let s = really_input_string ic (in_channel_length ic) in
  close_in ic;
  s

let chunks_of s =
  let rec go i acc =
    if i >= String.length s then List.rev acc
    else
      let j = String.index_from s i '\n' in
      let n = int_of_string (String.sub s i (j - i)) in
      go (j + 1 + n) (String.sub s (j + 1) n :: acc)
  in
  go 0 []

(* termbench FILE.ol --olc OUT: writes the program compiled for ol.js instead *)
let () =
  if Array.length Sys.argv > 3 && Sys.argv.(2) = "--olc" then begin
    let p = Elab.compile (read_file Sys.argv.(1)) in
    let a =
      { Olart.prog = p.Elab.prog; init = []; inputs = [ ("data", [ C.TStr ]) ]; shared = []; msgs_in = []; msgs_out = [];
        report = []; keys = []; answers = []; input_contracts = []; input_keys = [] }
    in
    let oc = open_out_bin Sys.argv.(3) in
    output_string oc (Olart.encode a);
    close_out oc;
    exit 0
  end

let () =
  let file = Sys.argv.(1) and session = Sys.argv.(2) in
  let repeat = if Array.length Sys.argv > 3 then int_of_string Sys.argv.(3) else 1 in
  let show = Array.length Sys.argv > 4 && Sys.argv.(4) = "show" in
  let t0 = now () in
  let p = Elab.compile (read_file file) in
  Printf.printf "compiled in %.2f s\n%!" (now () -. t0);
  let chunks = chunks_of (read_file session) in
  let bytes = List.fold_left (fun a c -> a + String.length c) 0 chunks in
  let fuel = 100_000 in
  let vint i = C.VInt (Zint.z_of_int i) in
  let last_out = ref [] in
  (* TB_FULL=1: the full tick (C.tick) instead of the incremental one the
     server runs (IncrState.ist_tick) *)
  let full = Sys.getenv_opt "TB_FULL" = Some "1" in
  let run () =
    let state = ref (C.add_facts [] []) and rid = ref 0 in
    let ist = ref (C.ist_new fuel p.Elab.prog !state) in
    List.iter
      (fun c ->
        incr rid;
        let inputs = [ ("data", [ vint !rid; C.VStr c ]) ] in
        if full then
          match C.tick fuel p.Elab.prog !state inputs with
          | Some (st, out) -> state := st; last_out := out
          | None -> failwith (Printf.sprintf "tick %d ran out of fuel" !rid)
        else
          match C.ist_tick !ist inputs with
          | Some (((i, _), _), out) -> ist := i; last_out := out
          | None -> failwith (Printf.sprintf "tick %d ran out of fuel" !rid))
      chunks
  in
  let times =
    List.init repeat (fun _ ->
        let t = now () in
        run ();
        now () -. t)
  in
  let best = List.fold_left min infinity times in
  let n = List.length chunks in
  Printf.printf "%d chunks, %d bytes: best %.3f s = %.1f us/chunk, %.2f MB/s (of %d runs)\n%!" n bytes best
    (best /. float n *. 1e6)
    (float bytes /. best /. 1e6)
    repeat;
  if show then
    List.iter
      (function
        | "line", [ C.VInt r; C.VStr t ] -> Printf.printf "%3s|%s\n" (Z.to_string r) t
        | "line", [ _; C.VInt r; C.VStr t ] -> Printf.printf "%3s|%s\n" (Z.to_string r) t
        | _ -> ())
      !last_out
