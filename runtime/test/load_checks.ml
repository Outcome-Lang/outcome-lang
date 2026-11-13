(* Server.load_state: a starting state holds state facts only (the proofs
   assume it of the state a run starts from, as the compiler checks of init
   facts). A starting state with a well-typed fact of an input relation is
   refused. *)

open Oc_core

let src =
  {|input tick(rid: int)
state item(id: int, title: str)
key item(id).
init item(1, "one").
next item(id, t) :- item(id, t).
|}

let fail fmt = Printf.ksprintf (fun m -> print_endline ("load: " ^ m); exit 1) fmt

let expect_exit what f =
  (* the server refuses by printing why and exiting: run it in a child *)
  match Unix.fork () with
  | 0 -> (try f () with _ -> exit 3); exit 0
  | pid -> (
      match Unix.waitpid [] pid with
      | _, Unix.WEXITED 0 -> fail "%s was not refused" what
      | _ -> ())

let () =
  let p = Elab.compile ~file:"load.ol" src in
  let z n = VInt (Zint.z_of_int n) in
  let path = Filename.temp_file "ol_load" ".sqlite" in
  Sys.remove path;
  let st = Olc.Server.load_state p ~db_path:(Some path) in
  if Olc.Server.db_of st <> [ ("item", [ z 1; VStr "one" ]) ] then fail "a new database did not start from the init facts";
  expect_exit "a starting state with a fact of an input relation" (fun () ->
      ignore (Olc.Server.load_state { p with Elab.init = ("tick", [ z 5 ]) :: p.Elab.init } ~db_path:None));
  print_endline "load: a starting state with facts of relations that are not state is refused";
  try Sys.remove path with _ -> ()
