(* Cold relations ([cold R.], theories/Cold.v): a server that keeps only
   part of a cold relation in memory, reading the rest from its database
   when a tick asks for it, answers every request as a server holding the
   whole state does, and its database ends up holding that server's state.
   The cache is kept far smaller than the state, and the server is restarted
   on the way. Some rules read a cold relation before what gives its key or
   index: the compiler orders them (theories/ColdOrder.v). Then: what the
   compiler says of the other relations, and the programs it refuses. *)

open Oc_core
open Olc

let src =
  {|input tick(rid: int)
input post(rid: int, id: int, room: int, text: str) { checked key rid. }
input remove(rid: int, id: int) { checked key rid. }
input rename(rid: int, id: int, text: str) { checked key rid. }
input read(rid: int, id: int) { checked key rid. }
input list(rid: int, room: int) { checked key rid. }
input clear(rid: int, room: int) { checked key rid. }
output got(rid: int, id: int, text: str)
output missing(rid: int, id: int)
output listed(rid: int, id: int, text: str)
output size(rid: int, room: int, n: int)
output busy(rid: int, room: int)

state message(id: int, room: int, text: str) {
  key id.
  keep.
  prefer delete.
  index room.
  cold.
}
state log(rid: int, id: int) {
  key rid, id.
  keep.
  cold.
}
state room(room: int) {
  key room.
  keep.
}
view in_room(rid: int, id: int, text: str)

add message(id, room, text) :- tick(rid), post(rid, id, room, text).
delete message(id, _, _) :- tick(rid), remove(rid, id).
delete message(id, _, _) :- message(id, room, _), tick(rid), clear(rid, room).
update message(id, room, text) :- tick(rid), rename(rid, id, text), message(id, room, _).
add log(rid, id) :- tick(rid), post(rid, id, _, _).
add room(r) :- tick(rid), post(rid, _, r, _).

got(rid, id, t) :- message(id, _, t), read(rid, id).
missing(rid, id) :- read(rid, id), not message(id, _, _).
in_room(rid, id, t) :- list(rid, room), message(id, room, t).
listed(rid, id, t) :- in_room(rid, id, t).
size(rid, room, n: count()) :- message(_, room, _), list(rid, room).
busy(rid, r) :- list(rid, r), room(r).
|}

let fail fmt = Printf.ksprintf (fun m -> print_endline ("cold: " ^ m); exit 1) fmt
let z n = VInt (Zint.z_of_int n)
let f r vs = (Lexer.intern r, vs)

let refused what src needle =
  match Elab.compile ~file:"cold.ol" src with
  | _ -> fail "%s was not refused" what
  | exception Ast.Error (_, msg) ->
      let has =
        let n = String.length needle and m = String.length msg in
        let rec go i = i + n <= m && (String.sub msg i n = needle || go (i + 1)) in
        go 0
      in
      if not has then fail "%s was refused, but for another reason: %s" what msg

let () =
  Server.quiet := true;
  let p = Elab.compile ~file:"cold.ol" src in
  if List.sort compare p.Elab.cold <> [ ("log", [ 0; 1 ]); ("message", [ 0 ]); ("message", [ 1 ]) ] then
    fail "the cold relations and their locators are not the declared ones";
  (* the rules written with message first read it after what gives its key or room *)
  List.iter
    (fun (r : rule) ->
      match r.body with
      | LPos (n, _) :: _ :: _ when n = "message" && r.head <> "message" -> fail "a rule of %s still reads message first" r.head
      | _ -> ())
    (List.concat p.Elab.prog.strata @ p.Elab.prog.next_rules);
  if not (List.mem "could be cold: room, found by (room)" p.Elab.cold_report) then
    fail "ol check does not say that room could be cold:\n%s" (String.concat "\n" p.Elab.cold_report);
  let path = Filename.temp_file "ol_cold" ".sqlite" in
  Sys.remove path;
  let budget = 700 in
  let full = Server.load_state p ~db_path:None in
  let open_cold () =
    let st = Server.load_state ~on_demand:true p ~db_path:(Some path) in
    Server.cold_enable st ~budget;
    st
  in
  let cold = ref (open_cold ()) in
  let fetches = ref 0 and dropped = ref 0 and reruns = ref 0 in
  let tally () =
    let c = Option.get !cold.Server.cold in
    fetches := !fetches + c.Server.c_fetches;
    dropped := !dropped + c.Server.c_dropped;
    reruns := !reruns + c.Server.c_reruns
  in
  let smallest = ref 1.0 in
  Random.init 20261219;
  let text () = String.make (1 + Random.int 20) (Char.chr (97 + Random.int 26)) in
  for rid = 1 to 1500 do
    let id () = 1 + Random.int 80 and room () = 1 + Random.int 7 in
    let one () =
      match Random.int 12 with
      | 0 | 1 | 2 | 3 -> f "post" [ z rid; z (id ()); z (room ()); VStr (text ()) ]
      | 4 -> f "remove" [ z rid; z (id ()) ]
      | 5 | 6 -> f "rename" [ z rid; z (id ()); VStr (text ()) ]
      | 7 | 8 -> f "read" [ z rid; z (id ()) ]
      | 9 | 10 -> f "list" [ z rid; z (room ()) ]
      | _ -> f "clear" [ z rid; z (room ()) ]
    in
    (* one or two requests in a tick, of different kinds (an input's key is its rid) *)
    let a = one () in
    let inputs = f "tick" [ z rid ] :: a :: (if Random.bool () then (let b = one () in if fst b = fst a then [] else [ b ]) else []) in
    full.Server.last_rid <- rid;
    !cold.Server.last_rid <- rid;
    (match (Server.run_tick full inputs, Server.run_tick !cold inputs) with
     | Server.Committed a, Server.Committed b ->
         if norm a <> norm b then
           fail "tick %d: the outputs differ\n  whole state: %s\n  cache:       %s" rid
             (String.concat " " (List.map Zint.show_fact (norm a)))
             (String.concat " " (List.map Zint.show_fact (norm b)))
     | Server.Failed a, Server.Failed b -> if a <> b then fail "tick %d fails differently: %s / %s" rid a b
     | Server.Committed _, Server.Failed m -> fail "tick %d failed on the cache only: %s" rid m
     | Server.Failed m, Server.Committed _ -> fail "tick %d failed on the whole state only: %s" rid m);
    let whole = List.length (Server.db_of full) and held = List.length (Server.db_of !cold) in
    if whole > 0 then smallest := min !smallest (float held /. float whole);
    (* what the cache holds is part of the state *)
    if rid mod 100 = 0 then begin
      let all = Server.db_of full in
      List.iter (fun x -> if not (List.mem x all) then fail "tick %d: the cache holds %s, which is not in the state" rid (Zint.show_fact x)) (Server.db_of !cold)
    end;
    if rid mod 400 = 0 then begin
      (* a restart: the database alone has the state *)
      tally ();
      Storage.close (Option.get !cold.Server.store);
      let store, rows, _, _ = Storage.open_db path p in
      Storage.close store;
      if norm rows <> Server.db_of full then fail "tick %d: the database does not hold the whole state" rid;
      cold := open_cold ()
    end
  done;
  (* a server that only writes keeps to its budget too: 300 posts of new messages, no read *)
  for rid = 1501 to 1800 do
    let inputs = [ f "tick" [ z rid ]; f "post" [ z rid; z (1000 + rid); z (1 + (rid mod 7)); VStr (text ()) ] ] in
    full.Server.last_rid <- rid;
    !cold.Server.last_rid <- rid;
    (match (Server.run_tick full inputs, Server.run_tick !cold inputs) with
     | Server.Committed a, Server.Committed b -> if norm a <> norm b then fail "tick %d (writes only): the outputs differ" rid
     | _ -> fail "tick %d (writes only) failed" rid);
    let held = List.length (List.filter (fun (r, _) -> r = "message" || r = "log") (Server.db_of !cold)) in
    if held > 20 then fail "tick %d: a server that only writes holds %d cold facts in memory, over its budget" rid held
  done;
  tally ();
  Storage.close (Option.get !cold.Server.store);
  let store, rows, _, _ = Storage.open_db path p in
  Storage.close store;
  if norm rows <> Server.db_of full then fail "the database does not hold the whole state at the end";
  if !fetches = 0 || !dropped = 0 || !reruns = 0 then
    fail "the run never read from the database or never dropped a fact (%d reads, %d reruns, %d dropped)" !fetches !reruns !dropped;
  if !smallest > 0.5 then fail "the cache was never under half of the state (%.2f)" !smallest;
  Printf.printf
    "cold: 1800 ticks agree with the whole state in memory (%d facts at the end; cache down to %.0f%% of it; %d reads, %d reruns, %d facts dropped; 3 restarts)\n"
    (List.length rows) (100. *. !smallest) !fetches !reruns !dropped;
  (try Sys.remove path with _ -> ());
  (* what the compiler refuses *)
  let base = "input tick(rid: int)\ninput ask(rid: int, k: int)\ninput del(rid: int, k: int)\noutput o(rid: int, v: int)\n" in
  refused "a rule that reads all of a cold relation"
    (base ^ "state s(k: int, v: int) {\n  key k.\n  keep.\n  cold.\n}\no(rid, v) :- ask(rid, _), s(_, v).\n")
    "reads all of s";
  refused "a cold relation that is not kept"
    (base ^ "state s(k: int, v: int) {\n  key k.\n  cold.\n}\nnext s(k, 1) :- ask(_, k).\n")
    "stay until a rule deletes them";
  refused "a cold relation that is rebuilt"
    (base ^ "state s(k: int, v: int) {\n  key k.\n  rebuild.\n  cold.\n}\nadd s(k, 1) :- ask(_, k).\n")
    "stay until a rule deletes them";
  (* keep is the default: a cold relation need not say it *)
  ignore (Elab.compile ~file:"t.ol" (base ^ "state s(k: int, v: int) {\n  key k.\n  cold.\n}\nadd s(k, 1) :- ask(_, k).\no(rid, v) :- ask(rid, k), s(k, v).\n"));
  (* a carry-over rule written out, which drops facts by a column that is no key or index *)
  let drops = "view gone(v: int)\ngone(v) :- del(_, v).\nnext s(k, v) :- s(k, v), not gone(v).\n" in
  refused "a cold relation whose facts go by a column that is no key or index"
    (base ^ "state s(k: int, v: int) {\n  key k.\n  cold.\n}\n" ^ drops)
    "names them by other columns";
  refused "a cold relation with a limit"
    (base ^ "state s(k: int, v: int) {\n  key k.\n  keep.\n  cold.\n  limit 10.\n}\n")
    "limit s";
  refused "a cold view" (base ^ "view w(k: int)\ncold w.\nw(k) :- ask(_, k).\n") "only a state relation";
  refused "an index of a view" (base ^ "view w(k: int)\nindex w(k).\nw(k) :- ask(_, k).\n") "only a state relation has indexes";
  refused "an index on a column the relation does not have"
    (base ^ "state s(k: int, v: int) {\n  key k.\n  keep.\n  index w.\n}\n")
    "has no column w";
  refused "a cold relation with no key and no index"
    (base ^ "state s(k: int, v: int) {\n  cold.\n}\nnext s(k, 1) :- ask(_, k).\n")
    "no key or index";
  (* and what it accepts: any order of a rule's conditions, and deletes by an index *)
  let accepted what src =
    match Elab.compile ~file:"cold.ol" src with
    | p -> p
    | exception Ast.Error (_, msg) -> fail "%s was refused: %s" what msg
  in
  ignore
    (accepted "a rule that reads a cold relation before what gives its key"
       (base ^ "state s(k: int, v: int) {\n  key k.\n  keep.\n  cold.\n}\no(rid, v) :- s(k, v), ask(rid, k).\n"));
  ignore
    (accepted "a cold relation whose facts go by an index"
       (base ^ "state s(k: int, v: int) {\n  key k.\n  index v.\n  cold.\n}\n" ^ drops));
  (* what ol check says of relations that are not cold *)
  let p =
    accepted "a program with an index and no cold relation"
      (base
     ^ "state a(k: int, v: int) {\n  key k.\n  keep.\n  index v.\n}\nstate b(k: int, v: int) {\n  key k.\n  keep.\n}\nstate c(k: int)\nnext c(k) :- ask(_, k).\n"
     ^ "o(rid, k) :- a(k, v), ask(rid, v).\no(rid, v) :- ask(rid, _), b(_, v).\n")
  in
  if p.Elab.cold <> [] then fail "a relation with an index and no cold line is cold";
  let says l = List.mem l p.Elab.cold_report in
  if not (says "could be cold: a, found by (k) or (v)") then
    fail "ol check does not say that a could be cold:\n%s" (String.concat "\n" p.Elab.cold_report);
  if not (says "held in memory: b (the rule at line 17 reads all of it); c (it has no key or index)") then
    fail "ol check does not say what keeps b and c in memory:\n%s" (String.concat "\n" p.Elab.cold_report);
  print_endline "cold: rules are ordered, ol check says what could be cold, and scans, missing keeps, deletes by other columns, limits and views are refused"
