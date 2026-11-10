(* What drawing a terminal costs: feeds a recorded session to std/term.ol
   (as the desktop host does), then times the tick that draws its screen,
   full (C.tick, as the host draws) and incremental (IncrState.ist_tick);
   with prof, samples the OCaml stack every millisecond while it draws and
   prints where the time goes (self and total, by function).
   usage: termdraw SESSION.rec [N] [prof] *)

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

(* the stack, sampled: function names from the backtrace's lines *)
let self = Hashtbl.create 64 and total = Hashtbl.create 64 and samples = ref 0
let bump t k = Hashtbl.replace t k (1 + try Hashtbl.find t k with Not_found -> 0)

let frame_name line =
  (* "Called from Oc_core.eval in file ..." / "Raised by primitive operation at Oc_core.x in file" *)
  let words = String.split_on_char ' ' line in
  let rec after = function "from" :: n :: _ | "at" :: n :: _ -> Some n | _ :: r -> after r | [] -> None in
  match after words with Some n -> n | None -> "?"

let sample _ =
  incr samples;
  let bt = Printexc.raw_backtrace_to_string (Printexc.get_callstack 64) in
  let lines = List.filter (fun l -> l <> "") (String.split_on_char '\n' bt) in
  (* the first line is this handler *)
  let frames = match lines with _ :: r -> List.map frame_name r | [] -> [] in
  (match frames with f :: _ -> bump self f | [] -> ());
  List.iter (bump total) (List.sort_uniq compare frames)

let report () =
  let top t n =
    let l = List.sort (fun (_, a) (_, b) -> compare b a) (List.of_seq (Hashtbl.to_seq t)) in
    List.iteri (fun i (f, c) -> if i < n then Printf.printf "  %5.1f%%  %s\n" (100. *. float c /. float !samples) f) l
  in
  Printf.printf "%d samples\nself:\n" !samples;
  top self 25;
  Printf.printf "total:\n";
  top total 40

let () =
  let session = Sys.argv.(1) in
  let n = if Array.length Sys.argv > 2 then int_of_string Sys.argv.(2) else 50 in
  let prof = Array.length Sys.argv > 3 && Sys.argv.(3) = "prof" in
  let file = match Sys.getenv_opt "TD_FILE" with Some f -> f | None -> Filename.concat (Elab.std_dir ()) "term.ol" in
  let p = Elab.compile ~file (read_file file) in
  let prog = p.Elab.prog in
  let vint i = C.VInt (Zint.z_of_int i) in
  let fuel = 100_000 in
  let ist = ref (C.ist_new fuel prog (C.add_facts [] [])) and rid = ref 0 in
  let tick inputs =
    incr rid;
    match C.ist_tick !ist (List.map (fun (r, vs) -> (r, vint !rid :: vs)) inputs) with
    | Some (((i, _), _), _) -> ist := i
    | None -> failwith "out of fuel"
  in
  tick [ ("size", [ vint 120; vint 40 ]) ];
  List.iter (fun c -> tick [ ("data", [ C.VStr c ]) ]) (chunks_of (read_file session));
  let db = (C.ist_db !ist) in
  let draw = [ ("draw", [ vint 0 ]) ] in
  let spans = match C.tick fuel prog db draw with Some (_, out) -> List.length (List.filter (fun (r, _) -> r = "span") out) | None -> 0 in
  Printf.printf "a 120x40 screen after %s: %d spans a draw\n%!" (Filename.basename session) spans;
  (* TD_DUMP=FILE: one draw's outputs, sorted, to compare two versions of the program *)
  (match Sys.getenv_opt "TD_DUMP" with
   | Some f -> (
       match C.tick fuel prog db draw with
       | Some (_, out) ->
           let v = function C.VStr x -> x | C.VInt z -> Z.to_string z | C.VBool b -> string_of_bool b | _ -> "?" in
           let oc = open_out_bin f in
           List.iter (fun (r, vs) -> output_string oc (r ^ " " ^ String.concat " | " (List.map v vs) ^ "\n")) (List.sort compare out);
           close_out oc
       | None -> ())
   | None -> ());
  measure "termdraw" "draw (C.tick)" n (fun () -> ignore (Sys.opaque_identity (C.tick fuel prog db draw)));
  measure "termdraw" "draw (ist_tick)" n (fun () -> ignore (Sys.opaque_identity (C.ist_tick !ist draw)));
  measure "termdraw" "no input (C.tick)" n (fun () -> ignore (Sys.opaque_identity (C.tick fuel prog db [])));
  if prof then begin
    Sys.set_signal Sys.sigprof (Sys.Signal_handle sample);
    ignore (Unix.setitimer Unix.ITIMER_PROF { Unix.it_interval = 0.001; it_value = 0.001 });
    for _ = 1 to n do ignore (Sys.opaque_identity (C.tick fuel prog db draw)) done;
    ignore (Unix.setitimer Unix.ITIMER_PROF { Unix.it_interval = 0.; it_value = 0. });
    report ()
  end
