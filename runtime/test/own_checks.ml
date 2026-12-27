(* own R(cols) by O(key): what it does on random ticks, and the mistakes it is
   meant to catch, which are compile errors. On every tick, every owned fact
   has its owner (what the compiler proves: always next R(...) => O#next(key));
   owned facts go with their owner, in the same tick, chains of owners too; and
   an owned fact whose owner stays, and that nothing updates or deletes, is
   kept. *)

module C = Oc_core

let src =
  {|input ev(rid: int, op: str, id: int, v: int)
state tab(id: int, name: str)
key tab(id).
add tab(id, "t") :- ev(_, "open", id, _).
delete tab(id, _) :- ev(_, "close", id, _).
keep tab.
state buf(id: int, text: int)
checked key buf(id).
own buf(id) by tab(id).
add buf(id, 0) :- ev(_, "open", id, _), tab#next(id).
upsert buf(id, v) :- ev(_, "put", id, v), tab#next(id).
update buf(id, v) :- ev(_, "set", id, v).
delete buf(id, _) :- ev(_, "clear", id, _).
prefer delete buf.
keep buf.
state mark(b: int, k: int)
key mark(b, k).
own mark(b) by buf(id).
add mark(b, k) :- ev(_, "mark", b, k), buf#next(b).
keep mark.
|}

let z n = C.VInt (Big_int_Z.big_int_of_int n)
let int_of = function C.VInt n -> Big_int_Z.int_of_big_int n | _ -> -1
let fail fmt = Printf.ksprintf (fun m -> print_endline ("own: " ^ m); exit 1) fmt

let has s sub =
  let n = String.length sub in
  let rec go i = i + n <= String.length s && (String.sub s i n = sub || go (i + 1)) in
  go 0

let () =
  let p = try Elab.compile ~file:"own.ol" src with Ast.Error (pos, m) -> fail "%s: %s" (Ast.show_pos pos) m in
  if not (List.exists (fun ((d : Ast.prop_decl), _) -> has d.Ast.ptext "own buf(id) by tab(id)") p.Elab.next_report) then
    fail "own buf by tab is not reported proved";
  Random.init 11;
  let state = ref [] in
  let ops = [| "open"; "close"; "put"; "set"; "clear"; "mark"; "noop" |] in
  let keys r st = List.filter_map (fun (r', vs) -> if r' = r then Some (int_of (List.hd vs)) else None) st in
  let gone_with_owner = ref 0 in
  for t = 1 to 4000 do
    let rid = 1000 + t in
    let evs =
      List.init (1 + Random.int 3) (fun _ ->
          ("ev", [ z rid; C.VStr ops.(Random.int (Array.length ops)); z (Random.int 4); z (Random.int 3) ]))
    in
    let evs = C.norm evs in
    let old = !state in
    match C.tick 1000 p.Elab.prog old evs with
    | None -> fail "tick failed"
    | Some (st', _) ->
        let ev_ids op = List.filter_map (fun (_, vs) -> match vs with [ _; C.VStr o; id; _ ] when o = op -> Some (int_of id) | _ -> None) evs in
        (* every owned fact has its owner *)
        List.iter (fun b -> if not (List.mem b (keys "tab" st')) then fail "tick %d: buf %d has no tab" t b) (keys "buf" st');
        List.iter (fun b -> if not (List.mem b (keys "buf" st')) then fail "tick %d: mark of %d has no buf" t b) (keys "mark" st');
        (* a tab that goes takes its buf and marks with it *)
        List.iter
          (fun i ->
            if List.mem i (keys "tab" old) && not (List.mem i (keys "tab" st')) then begin
              if List.mem i (keys "buf" old) then incr gone_with_owner;
              if List.mem i (keys "buf" st') || List.mem i (keys "mark" st') then fail "tick %d: tab %d went, its facts did not" t i
            end)
          (ev_ids "close");
        (* a fact whose owners stay, and that nothing touches, is kept *)
        let touched i = List.exists (fun op -> List.mem i (ev_ids op)) [ "put"; "set"; "clear"; "close" ] in
        List.iter
          (fun (r, vs) ->
            let i = int_of (List.hd vs) in
            if (r = "buf" || r = "mark") && (not (touched i)) && not (List.mem (r, vs) st') then
              fail "tick %d dropped an untouched %s fact of %d" t r i)
          old;
        if C.key_check st' "buf" [ 0 ] then state := st'
  done;
  if !gone_with_owner < 50 then fail "only %d bufs went with their tab: the ticks did not exercise it" !gone_with_owner;
  Printf.printf "own: 4000 random ticks: every buf has its tab and every mark its buf; %d bufs went with their tab, marks too; untouched facts kept\n"
    !gone_with_owner;
  let rejects what text needle =
    match Elab.compile ~file:"bad.ol" text with
    | _ -> fail "%s compiles" what
    | exception Ast.Error (_, m) -> if not (has m needle) then fail "%s: unexpected message %s" what m
  in
  let base =
    "input ev(rid: int, op: str, id: int)\nstate tab(id: int, name: str)\nkey tab(id).\n"
    ^ "add tab(id, \"t\") :- ev(_, \"open\", id).\ndelete tab(id, _) :- ev(_, \"close\", id).\nkeep tab.\n"
    ^ "state buf(id: int, text: str)\nkey buf(id).\nkeep buf.\n"
  in
  (* an add that does not make sure its owner is there after the tick *)
  rejects "an add without its owner" (base ^ "own buf(id) by tab(id).\nadd buf(id, \"\") :- ev(_, \"edit\", id).\n")
    "The rule at line 11 produces buf facts";
  rejects "an add without its owner (the message)" (base ^ "own buf(id) by tab(id).\nadd buf(id, \"\") :- ev(_, \"edit\", id).\n")
    "own buf(id) by tab(id).";
  (* the owner exists now, and may be closing in this very tick: own implies
     tab#next(id) so owner deletion wins on the same tick without forcing the
     programmer to repeat tab#next(id) on every write rule *)
  (let p_ow =
     try Elab.compile ~file:"own_wins.ol" (base ^ "own buf(id) by tab(id).\nadd buf(id, \"\") :- ev(_, \"edit\", id), tab(id, _).\n")
     with Ast.Error (pos, m) -> fail "owner-wins add with existing tab failed: %s: %s" (Ast.show_pos pos) m
   in
   let st0 = [ ("tab", [ z 1; C.VStr "t" ]) ] in
   (* edit alone adds buf *)
   (match C.tick 1000 p_ow.Elab.prog st0 (C.norm [ ("ev", [ z 1; C.VStr "edit"; z 1 ]) ]) with
    | Some (st1, _) when List.mem ("buf", [ z 1; C.VStr "" ]) st1 -> ()
    | _ -> fail "owner-wins: edit on live tab did not add buf");
   (* edit + close in the same tick: owner deletion wins, buf is NOT added *)
   match
     C.tick 1000 p_ow.Elab.prog st0
       (C.norm [ ("ev", [ z 2; C.VStr "edit"; z 1 ]); ("ev", [ z 2; C.VStr "close"; z 1 ]) ])
   with
   | Some (st2, _) when not (List.mem ("tab", [ z 1; C.VStr "t" ]) st2) && not (List.mem ("buf", [ z 1; C.VStr "" ]) st2) -> ()
   | _ -> fail "owner-wins: same-tick close did not prevent buf add");
  rejects "an upsert without its owner" (base ^ "own buf(id) by tab(id).\nupsert buf(id, \"x\") :- ev(_, \"edit\", id).\n")
    "cannot prove this property";
  rejects "no such owner" (base ^ "own buf(id) by tabs(id).\n") "there is no relation tabs";
  rejects "an owner that is not state" (base ^ "view v(id: int)\nv(i) :- ev(_, _, i).\nown buf(id) by v(id).\n") "must be a state relation";
  rejects "an owner without a key"
    (base ^ "state t2(id: int)\nnext t2(i) :- t2(i).\nown buf(id) by t2(id).\n") "the owner needs a key";
  rejects "an owner's column that is not its key" (base ^ "own buf(text) by tab(name).\n") "must be its key";
  rejects "a column the owned relation does not have" (base ^ "own buf(tab) by tab(id).\n") "buf has no column tab";
  rejects "columns of different types" (base ^ "own buf(text) by tab(id).\n") "is a str but tab.id is a int";
  rejects "an owned relation without keep"
    ("input ev(rid: int, id: int)\nstate tab(id: int)\nkey tab(id).\nadd tab(i) :- ev(_, i).\nkeep tab.\n"
     ^ "state b(id: int)\nnext b(i) :- b(i).\nown b(id) by tab(id).\n")
    "must be written with add";
  rejects "an initial fact without its owner" (base ^ "own buf(id) by tab(id).\ninit tab(1, \"a\").\ninit buf(2, \"\").\n")
    "has no initial tab fact";
  (* a rule of the program's for a view the compiler makes would forge what is
     proved with it: here, that every buf has its tab after the tick *)
  let made = "is a view the compiler makes" in
  let forged = base ^ "own buf(id) by tab(id).\nadd buf(id, \"\") :- ev(_, \"edit\", id), tab#next(id).\n" in
  rejects "a rule for tab#next" (forged ^ "tab#next(id) :- ev(_, \"edit\", id).\n") made;
  rejects "a next rule for tab#next" (forged ^ "next tab#next(id) :- ev(_, \"edit\", id).\n") made;
  rejects "a declaration of tab#next" (forged ^ "view tab#next(id: int)\n") made;
  rejects "an initial tab#next fact" (forged ^ "init tab#next(7).\n") made;
  rejects "a function named tab#next" (forged ^ "fn tab#next(id: int) = true.\n") made;
  rejects "a rule for tab#deleted" (forged ^ "tab#deleted(id) :- ev(_, \"edit\", id).\n") made;
  rejects "a rule for tab#next in an on block" (forged ^ "on ev(_, \"edit\", id) {\n  tab#next(id).\n}\n") made;
  rejects "a default answer that is a compiler's view"
    (forged ^ "answers ev(rid) by tab#next(rid) else tab#next(rid).\n") made;
  (* and so would a module's, given the view as its parameter *)
  let dir = Filename.temp_file "ol_own_" "" in
  Sys.remove dir;
  Unix.mkdir dir 0o700;
  let modf = Filename.concat dir "m.ol" and sub = Filename.concat dir "sub.ol" in
  Out_channel.with_open_bin modf (fun oc ->
      output_string oc "param on(id: int).\nparam src(rid: int, op: str, id: int).\non(id) :- src(_, \"edit\", id).\n");
  Out_channel.with_open_bin sub (fun oc -> output_string oc "tab#next(id) :- ev(_, \"edit\", id).\n");
  let in_dir what text =
    match Elab.compile ~file:(Filename.concat dir "main.ol") text with
    | _ -> fail "%s compiles" what
    | exception Ast.Error (_, m) -> if not (has m made) then fail "%s: unexpected message %s" what m
  in
  in_dir "a module that writes tab#next, its parameter" (forged ^ "use \"m.ol\" as m with on = tab#next, src = ev.\n");
  in_dir "a used file's rule for tab#next" (forged ^ "use \"sub.ol\".\n");
  List.iter Sys.remove [ modf; sub ];
  Unix.rmdir dir;
  (* reading them is what they are for *)
  (match Elab.compile ~file:"ok.ol" (forged ^ "view gone(id: int)\ngone(id) :- tab#deleted(id).\n") with
   | _ -> ()
   | exception Ast.Error (_, m) -> fail "reading tab#next and tab#deleted: %s" m);
  (match Elab.compile ~file:"ok.ol" (base ^ "own buf(id) by tab(id).\ninit tab(1, \"a\").\ninit buf(1, \"\").\n") with
   | _ -> ()
   | exception Ast.Error (_, m) -> fail "an owned initial fact with its owner: %s" m);
  print_endline
    "own: an add or upsert without its owner (or with one that may be going), a missing or keyless owner, wrong columns, orphan initial facts and rules for the compiler's own views are compile errors"
