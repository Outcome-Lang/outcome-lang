(* Proofs in parallel: [map f xs] computes [f] of each element, on the
   worker domains when a program that can run them (ol, with OCaml 5) has
   set [run]; otherwise one after another. [f] must be pure (the compiler
   only maps the verified checker's [ob_ok] over proof obligations), and the
   results come back in order; an element whose [f] raised is [None].

   [deadline]: a wall-clock time after which elements not yet started are
   not computed ([None]), so a batch of proofs keeps the compiler's time
   limit (Elab.proof_secs) as a whole. *)

let run : (int -> (int -> unit) -> unit) option ref = ref None

let map ?deadline (f : 'a -> 'b) (xs : 'a array) : 'b option array =
  let n = Array.length xs in
  let out = Array.make n None in
  let one i =
    match deadline with
    | Some t when Unix.gettimeofday () > t -> ()
    | _ -> out.(i) <- (try Some (f xs.(i)) with _ -> None)
  in
  (* a few proofs gain nothing on other domains (and one heavy proof runs
     slower there): only large batches go parallel *)
  (match !run with Some r when n >= 32 -> r n one | _ -> for i = 0 to n - 1 do one i done);
  out
