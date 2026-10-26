(* How much memory state takes: N facts of todo(id: int, title: str, done:
   bool), with 20-byte titles, as the server holds them (a sorted list of
   facts, Oc_core.db), and the live heap per fact.

     statemem N... *)

open Oc_core

let () =
  for a = 1 to Array.length Sys.argv - 1 do
    let n = int_of_string Sys.argv.(a) in
    Gc.compact ();
    let before = (Gc.stat ()).Gc.live_words in
    let db =
      add_facts
        (List.init n (fun i ->
             ("todo", [ VInt (Zint.z_of_int (1_800_000_000_000 + i)); VStr (Printf.sprintf "todo number %08d" i); VBool (i mod 3 = 0) ])))
        []
    in
    Gc.compact ();
    let words = (Gc.stat ()).Gc.live_words - before in
    Printf.printf "%9d facts: %8.1f MB live, %5.0f bytes per fact\n%!" (List.length db)
      (float (words * 8) /. 1e6) (float (words * 8) /. float n);
    ignore (Sys.opaque_identity db)
  done
