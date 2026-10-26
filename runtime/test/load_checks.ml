(* Server.load_state: a starting state holds state facts only (the proofs
   assume it of the state a run starts from, as the compiler checks of init
   facts). An imported snapshot with a well-typed fact of an input relation
   is refused, one of state facts is taken as it is. *)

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
  let snap facts =
    let f = Filename.temp_file "ol_load" ".snap" in
    let oc = open_out_bin f in
    Marshal.to_channel oc ((facts, 1000) : db * int) [];
    close_out oc;
    f
  in
  let fresh () =
    let f = Filename.temp_file "ol_load" ".sqlite" in
    Sys.remove f;
    f
  in
  let good = snap [ ("item", [ z 7; VStr "seven" ]) ] and bad = snap [ ("item", [ z 7; VStr "seven" ]); ("tick", [ z 5 ]) ] in
  let path1 = fresh () and path2 = fresh () in
  let st = Olc.Server.load_state p ~db_path:(Some path1) ~import:(Some good) in
  if Olc.Server.db_of st <> [ ("item", [ z 7; VStr "seven" ]) ] then fail "an imported state of state facts was not taken as it is";
  expect_exit "an imported state with a fact of an input relation" (fun () ->
      ignore (Olc.Server.load_state p ~db_path:(Some path2) ~import:(Some bad)));
  expect_exit "a starting state with a fact of an input relation" (fun () ->
      ignore (Olc.Server.load_state { p with Elab.init = ("tick", [ z 5 ]) :: p.Elab.init } ~db_path:None ~import:None));
  print_endline "load: a stored or imported state with facts of relations that are not state is refused";
  List.iter (fun f -> try Sys.remove f with _ -> ()) [ path1; path2; good; bad ]
