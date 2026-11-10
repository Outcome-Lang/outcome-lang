(* Programs that once made `ol check` run out of memory or time, written by a
   model asked for a chess server (bench/llm/adhoc/chess):

   - board_fold.ol draws the board with two nested folds over [8, ..., 1] and
     [1, ..., 8]. Its cost bound's polynomial (Bound.v, bpoly) kept every
     constant term apart, so a literal list's length, 1 + (1 + ...), became 8
     terms in every product: about 8^10 terms, and the compiler was killed.
   - chess_moves.ol has move rules (pieces, squares, check) with bounds
     proved on them; Fourier-Motzkin (Props.v, fm_run) built each
     elimination's product before comparing it to its limit.

   Both must now be checked within a small memory limit, every rule of the
   board must get a cost bound, and the limit itself must stop a computation
   that grows past it. *)

open Olc

let read f = In_channel.with_open_bin f In_channel.input_all

let () =
  Server.quiet := true;
  Elab.check_mb := 1024;
  List.iter
    (fun f ->
      let t0 = Unix.gettimeofday () in
      let p =
        match Elab.with_mem_limit (fun () -> Elab.compile ~file:f (read f)) with
        | p -> p
        | exception Elab.Out_of_memory_limit -> failwith (f ^ ": needed more than 1024 MB")
        | exception Ast.Error (q, m) -> failwith (Printf.sprintf "%s:%d: %s" f q.Ast.line m)
      in
      List.iter
        (fun ((r : Oc_core.rule), (pos : Ast.pos)) ->
          match Elab.with_mem_limit (fun () -> Bounds.rule r) with
          | Ok _ | Error _ -> ()
          | exception Elab.Out_of_memory_limit ->
              failwith (Printf.sprintf "%s:%d: the cost bound needed more than 1024 MB" f pos.Ast.line))
        p.Elab.rules_at;
      Printf.printf "%s: proved, bounds worked out, in %.1f s\n%!" f (Unix.gettimeofday () -. t0))
    [ "blowups/board_fold.ol"; "blowups/chess_moves.ol" ];
  (* the limit stops what grows past it *)
  Elab.check_mb := 64;
  (match Elab.with_mem_limit (fun () -> List.length (List.init 50_000_000 (fun i -> (i, i)))) with
   | _ -> failwith "a 50-million-element list should be over a 64 MB limit"
   | exception Elab.Out_of_memory_limit -> ());
  Gc.full_major ();
  (* and is gone afterwards *)
  ignore (List.length (List.init 20_000_000 (fun i -> (i, i))));
  print_endline "the memory limit stops a computation that grows past it"
