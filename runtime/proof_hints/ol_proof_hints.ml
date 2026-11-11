(* Evidence transport, deliberately independent of Oc_core. A lookup selects
   candidate derivations; only the extracted refutation checker can accept one.
   These scopes are process-local, like Ol_budget; admission uses isolated workers. *)
type evidence = (int * int list) list
type mode = Search | Record | Check of int list option
type session = { recording : bool; mutable cursor : int; trees : (int, int list) Hashtbl.t }
let current : session option ref = ref None

(* Each checker call has a deterministic ordinal. It is only a routing hint;
   a proof moved to another ordinal must still prove that call's actual query.
   Failed searches have no entry. No runtime-object serialization is involved. *)
let next () = match !current with
  | None -> Search
  | Some s ->
      let i = s.cursor in
      s.cursor <- i + 1;
      if s.recording then Record else
        let p = Hashtbl.find_opt s.trees i in
        Hashtbl.remove s.trees i;
        Check p

let record tokens = match !current with
  | Some s when s.recording -> Hashtbl.replace s.trees (s.cursor - 1) tokens
  | _ -> ()

let scoped s f =
  let previous = !current in
  current := Some s;
  Fun.protect ~finally:(fun () -> current := previous) f

let collect f =
  let s = { recording = true; cursor = 0; trees = Hashtbl.create 128 } in
  let value = scoped s f in
  let evidence = Hashtbl.fold (fun k p acc -> (k, p) :: acc) s.trees [] in
  value, List.sort (fun (a,_) (b,_) -> Int.compare a b) evidence

let check evidence f =
  let trees = Hashtbl.create (List.length evidence) in
  List.iter (fun (k, ps) ->
    if Hashtbl.mem trees k then invalid_arg "duplicate refutation query";
    Hashtbl.add trees k ps) evidence;
  scoped { recording = false; cursor = 0; trees } (fun () ->
    let value = f () in
    if Hashtbl.length trees <> 0 then invalid_arg "unused refutation evidence";
    value)
