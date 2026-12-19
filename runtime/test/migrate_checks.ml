(* Migrations (Storage.migration, Server.migrate): a database written by one
   version of a program, opened by the next, whose state has another shape. *)

open Oc_core

let v1 =
  {|input tick(rid: int)
state item(id: int, title: str)
state note(text: str)
key item(id).
always item(id, title) => title != "".
init item(1, "one"). init item(2, "two"). init item(3, "three").
init note("kept as it is").
next item(id, t) :- item(id, t).
next note(t) :- note(t).
|}

(* v2 adds a column with a default, and keeps note as it is *)
let v2 =
  {|input tick(rid: int)
input old_item(id: int, title: str) from stored item
always old_item(id, title) => title != "".
key old_item(id).
state item(id: int, title: str, prio: int)
state note(text: str)
key item(id).
always item(id, title, prio) => title != "" && prio >= 0 && prio <= 9.
next item(id, t, 5) :- old_item(id, t).
next item(id, t, p) :- item(id, t, p), not old_item(id, _).
next note(t) :- note(t).
|}

let fail fmt = Printf.ksprintf (fun m -> print_endline ("migrate: " ^ m); exit 1) fmt

let compile name src =
  try Elab.compile ~file:name src with Ast.Error (pos, m) -> fail "%s does not compile: %s: %s" name (Ast.show_pos pos) m

let expect_exit what f =
  if Sys.win32 then ()
  else
  (* the server refuses by printing why and exiting: run it in a child *)
  match Unix.fork () with
  | 0 -> (try f () with _ -> exit 3); exit 0
  | pid -> (
      match Unix.waitpid [] pid with
      | _, Unix.WEXITED 0 -> fail "%s was not refused" what
      | _ -> ())

let () =
  let path = Filename.temp_file "ol_migrate" ".sqlite" in
  Sys.remove path;
  let p1 = compile "v1.ol" v1 in
  ignore (Olc.Server.load_state p1 ~db_path:(Some path));
  let p2 = compile "v2.ol" v2 in
  let st = Olc.Server.load_state p2 ~db_path:(Some path) in
  let items = List.sort compare (List.filter (fun (r, _) -> r = "item") (Olc.Server.db_of st)) in
  let z n = VInt (Zint.z_of_int n) in
  let want = [ ("item", [ z 1; VStr "one"; z 5 ]); ("item", [ z 2; VStr "two"; z 5 ]); ("item", [ z 3; VStr "three"; z 5 ]) ] in
  if items <> want then fail "items after migrating: %s" (String.concat " " (List.map Zint.show_fact items));
  if not (List.mem ("note", [ VStr "kept as it is" ]) (Olc.Server.db_of st)) then fail "the unchanged relation was not kept";
  (* opening it again: nothing more to migrate, and the same state *)
  let st' = Olc.Server.load_state p2 ~db_path:(Some path) in
  if List.sort compare (Olc.Server.db_of st') <> List.sort compare (Olc.Server.db_of st) then fail "reopening changed the state";
  print_endline "migrate: a new column with a default, every fact kept, the other relations as they were";
  (* a migration that breaks a property does not compile *)
  (match Elab.compile ~file:"v3.ol" (v2 ^ "next item(id, t, 10) :- old_item(id, t).\n") with
   | _ -> fail "a migration that breaks a property compiles"
   | exception Ast.Error _ -> ());
  print_endline "migrate: a migration that breaks a property is a compile error";
  (* a changed relation nothing reads is refused, and the database is left as it was *)
  let path2 = Filename.temp_file "ol_migrate" ".sqlite" in
  Sys.remove path2;
  ignore (Olc.Server.load_state p1 ~db_path:(Some path2));
  let no_input =
    compile "v4.ol"
      {|input tick(rid: int)
input old_note(text: str) from stored note
state item(id: int, title: str, prio: int)
state note(text: str)
next item(id, t, p) :- item(id, t, p).
next note(t) :- note(t).
next note(t) :- old_note(t).
|}
  in
  expect_exit "a changed table no input reads" (fun () -> ignore (Olc.Server.load_state no_input ~db_path:(Some path2)));
  let again = Olc.Server.load_state p1 ~db_path:(Some path2) in
  if List.length (List.filter (fun (r, _) -> r = "item") (Olc.Server.db_of again)) <> 3 then fail "a refused migration changed the database";
  print_endline "migrate: a changed table that no input reads is refused, and the database is left as it was";
  (* stored facts that break what the program says of them are refused *)
  let path3 = Filename.temp_file "ol_migrate" ".sqlite" in
  Sys.remove path3;
  (* an earlier version that let an empty title in *)
  let loose =
    compile "v0.ol"
      {|input tick(rid: int)
state item(id: int, title: str)
state note(text: str)
init item(1, "one"). init item(4, "").
next item(id, t) :- item(id, t).
next note(t) :- note(t).
|}
  in
  ignore (Olc.Server.load_state loose ~db_path:(Some path3));
  expect_exit "stored facts that break the old input's properties" (fun () ->
      ignore (Olc.Server.load_state p2 ~db_path:(Some path3)));
  print_endline "migrate: stored facts that break what the program says of them are refused";
  (* multi-version migration: v3 declares inputs for BOTH v1 and v2 stored shapes *)
  let v3 =
    {|input tick(rid: int)
input old_v1(id: int, title: str) from stored item
input old_v2(id: int, title: str, prio: int) from stored item
always old_v1(id, title) => title != "".
always old_v2(id, title, prio) => title != "" && prio >= 0 && prio <= 9.
key old_v1(id).
key old_v2(id).
state item(id: int, title: str, prio: int, archived: bool)
state note(text: str)
key item(id).
always item(id, title, prio, _) => title != "" && prio >= 0 && prio <= 9.
next item(id, t, 5, false) :- old_v1(id, t), not old_v2(id, _, _).
next item(id, t, p, false) :- old_v2(id, t, p).
next item(id, t, p, a) :- item(id, t, p, a), not old_v1(id, _), not old_v2(id, _, _).
next note(t) :- note(t).
|}
  in
  let p3 = compile "v3_multi.ol" v3 in
  (* upgrade directly from v2 -> v3 on [path] *)
  let st3a = Olc.Server.load_state p3 ~db_path:(Some path) in
  let items3a = List.sort compare (List.filter (fun (r, _) -> r = "item") (Olc.Server.db_of st3a)) in
  let want3 =
    [ ("item", [ z 1; VStr "one"; z 5; VBool false ]);
      ("item", [ z 2; VStr "two"; z 5; VBool false ]);
      ("item", [ z 3; VStr "three"; z 5; VBool false ]) ]
  in
  if items3a <> want3 then fail "v2->v3 items: %s" (String.concat " " (List.map Zint.show_fact items3a));
  (* upgrade directly from v1 -> v3 on a fresh DB *)
  let path4 = Filename.temp_file "ol_migrate_v1_v3" ".sqlite" in
  Sys.remove path4;
  ignore (Olc.Server.load_state p1 ~db_path:(Some path4));
  let st3b = Olc.Server.load_state p3 ~db_path:(Some path4) in
  let items3b = List.sort compare (List.filter (fun (r, _) -> r = "item") (Olc.Server.db_of st3b)) in
  if items3b <> want3 then fail "v1->v3 items: %s" (String.concat " " (List.map Zint.show_fact items3b));
  print_endline "migrate: multi-version migration upgrades both v1 and v2 directly to v3";
  List.iter (fun f -> try Sys.remove f with _ -> ()) [ path; path2; path3; path4 ]
