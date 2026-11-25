(* corpus FILE RECORDING: replays a recording (ol run --record) of FILE
   through the server's tick path (Server.run_tick: the incremental tick,
   generated code when registered, OL_GEN=check's comparison with ist_tick,
   the declared outcomes, the commit), from the program's initial state, for
   bench/corpus.sh (docs/archive/research/wasm_backend.md, "Corpus").

   The kind of ticks comes from the environment as for ol run: nothing set
   is the default path; OL_GEN=1 (or check) with OL_GEN_KIND=w registers the
   carried Wasm module (Girwasm.register_server; OL_WASM_DIAG=1 says why
   one is refused); CORPUS_GEN=PLUGIN.cmxs (ol gen code FILE PLUGIN.cmxs)
   with OL_GEN=1 OL_GEN_KIND=h loads the printed OCaml code.

   CORPUS_REPS=N (default 1) replays the whole recording N times, each from
   a fresh state; the time per event is the mean over all but the first
   replay (when N > 1). Prints one summary line:
     corpus FILE: kind K; E events; F failed; T trapped [reasons]; G through
     generated code; C checked; mean US per event; outputs DIGEST
   The digest covers every event's outputs (sorted facts), so two kinds
   agree on what they answered when their digests are equal. Measurement
   only: nothing here is trusted. *)

open Oc_core
open Olc

let read f =
  let ic = open_in_bin f in
  let s = really_input_string ic (in_channel_length ic) in
  close_in ic;
  s

let () =
  let file = Sys.argv.(1) and recf = Sys.argv.(2) in
  let reps = match Option.bind (Sys.getenv_opt "CORPUS_REPS") int_of_string_opt with Some n when n > 0 -> n | _ -> 1 in
  (* the checker's proofs are not what is measured: skip them unless asked *)
  if Sys.getenv_opt "CORPUS_PROVE" <> Some "1" then Elab.proving := false;
  Server.quiet := true;
  let p = Elab.compile ~file (read file) in
  (match Sys.getenv_opt "CORPUS_GEN" with
   | Some f -> ( try Dynlink.loadfile f with Dynlink.Error e -> failwith (Dynlink.error_message e))
   | None -> ());
  let wasm = Gir_hook.enabled && Gir_hook.wasm_wanted in
  let compiled =
    if not wasm then "-"
    else
      match Girwasm.register_server p.Elab.prog (Server.fuel ()) with
      | Ok () -> "yes"
      | Error e -> "no (" ^ e ^ ")" in
  let r = Devtools.load_recording recf in
  let traps = Hashtbl.create 8 in
  let total = ref 0. and timed = ref 0 and failed = ref 0 and events = ref 0 in
  let digest = ref "" and kind = ref "none" in
  for rep = 1 to reps do
    let st = Server.load_state p ~db_path:None in
    kind := (match Server.Cur.gen st.Server.cur with Some KH -> "h (in place)" | Some KM -> "m" | Some KW -> "w (skipping)" | Some KD -> "w (overlays)" | Some KA -> "w (overlays, aggregate stores)" | Some KAK -> "w (overlays, aggregate stores and kept pages)" | Some KK -> "w (overlays, kept pages)" | Some KC -> "c" | None -> "default");
    let outs = Buffer.create 4096 in
    List.iter
      (fun (rid, ev) ->
        let inputs = Server.event_inputs st ev in
        let traps0 = !Girwasm.traps in
        let t0 = Unix.gettimeofday () in
        let res = Server.run_tick st inputs in
        let dt = Unix.gettimeofday () -. t0 in
        if !Girwasm.traps > traps0 then begin
          (* the trap's message without its backtrace *)
          let m = Wasmrt.last_error () in
          let m = match String.index_opt m '\n' with Some i -> String.sub m 0 i | None -> m in
          Hashtbl.replace traps m (1 + Option.value ~default:0 (Hashtbl.find_opt traps m))
        end;
        if rep = 1 then incr events;
        if reps = 1 || rep > 1 then (total := !total +. dt; incr timed);
        match res with
        | Server.Committed out ->
            Buffer.add_string outs (string_of_int rid);
            List.iter (fun f -> Buffer.add_string outs (Zint.show_fact f); Buffer.add_char outs '\n')
              (List.sort compare (Server.mine rid out))
        | Server.Failed m -> if rep = 1 then incr failed; Buffer.add_string outs ("failed " ^ m))
      r.Devtools.events;
    if rep = 1 then digest := Digest.to_hex (Digest.string (Buffer.contents outs))
    else if Digest.to_hex (Digest.string (Buffer.contents outs)) <> !digest then
      Printf.printf "corpus %s: replay %d answered differently from replay 1\n" file rep
  done;
  let tr = Hashtbl.fold (fun m n acc -> Printf.sprintf "%d x %s" n m :: acc) traps [] in
  Printf.printf "corpus %s: kind %s; wasm compiled %s; %d events; %d failed; %d trapped%s; %d through generated code; %d checked; mean %.1f us per event; outputs %s\n%!"
    file !kind compiled !events !failed
    (Hashtbl.fold (fun _ n a -> a + n) traps 0 / reps)
    (if tr = [] then "" else " [" ^ String.concat "; " tr ^ "]")
    (!Server.Cur.gen_ticks / reps) (!Server.gen_checked / reps)
    (!total /. float (max 1 !timed) *. 1e6) !digest
