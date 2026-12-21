(* update, upsert, delete, add, keep, rebuild and prefer: what they do on
   random ticks, and the mistakes they are meant to catch, which are compile
   errors. On every tick, every old fact whose key no update or delete
   accepted is still there (Keep.tick_keeps, checked here on the ticks). *)

module C = Oc_core

let src =
  {|input ev(rid: int, op: str, id: int, v: int)
state item(id: int, v: int)
checked key item(id).
output answer(rid: int, what: str)
add item(id, v) :- ev(_, "add", id, v).
update item(id, v) :- ev(_, "set", id, v).
upsert item(id, v) :- ev(_, "put", id, v).
delete item(id, _) :- ev(_, "del", id, _).
prefer delete item.
keep item.
answer(rid, "missing") :- ev(rid, _, id, _), item#missing(id).
answer(rid, "exists") :- ev(rid, _, id, _), item#exists(id).
answer(rid, "updated") :- ev(rid, _, id, _), item#updated(id).
answer(rid, "deleted") :- ev(rid, _, id, _), item#deleted(id).
|}

let z n = C.VInt (Big_int_Z.big_int_of_int n)
let int_of = function C.VInt n -> Big_int_Z.int_of_big_int n | _ -> -1
let fail fmt = Printf.ksprintf (fun m -> print_endline ("mutation: " ^ m); exit 1) fmt

let has s sub =
  let n = String.length sub in
  let rec go i = i + n <= String.length s && (String.sub s i n = sub || go (i + 1)) in
  go 0

let () =
  let p = try Elab.compile ~file:"mut.ol" src with Ast.Error (pos, m) -> fail "%s: %s" (Ast.show_pos pos) m in
  if not (List.exists (fun l -> has l "proved: keep item") p.Elab.keys_report) then fail "keep item is not reported proved";
  Random.init 7;
  let state = ref [] in
  let ops = [| "add"; "set"; "put"; "del"; "noop" |] in
  for t = 1 to 3000 do
    let rid = 1000 + t in
    (* one or two events a tick, on a few keys, so they meet *)
    let evs =
      List.init (1 + Random.int 2) (fun _ -> ("ev", [ z rid; C.VStr ops.(Random.int 5); z (Random.int 4); z (Random.int 9) ]))
    in
    let evs = C.norm evs in
    let old = !state in
    match C.tick 1000 p.Elab.prog old evs with
    | None -> fail "tick failed"
    | Some (st', out) ->
        let ev_of op = List.filter_map (fun (_, vs) -> match vs with [ _; C.VStr o; id; v ] when o = op -> Some (int_of id, int_of v) | _ -> None) evs in
        let old_v id = List.find_map (fun (_, vs) -> match vs with [ i; v ] when int_of i = id -> Some (int_of v) | _ -> None) old in
        let dels = List.map fst (ev_of "del") in
        let updated id = List.mem_assoc id (ev_of "put") || (List.mem_assoc id (ev_of "set") && old_v id <> None) in
        (* untouched keys keep their facts (Keep.tick_keeps) *)
        List.iter
          (fun (_, vs) ->
            let id = int_of (List.hd vs) in
            if (not (List.mem id dels)) && (not (updated id)) && not (List.mem ("item", vs) st') then
              fail "tick %d dropped an untouched fact item(%d, ...)" t id)
          old;
        (* a deleted fact is gone, even when it is also updated (prefer delete);
           a delete of a key with no fact does not stop an add of it *)
        List.iter
          (fun id -> if old_v id <> None && List.exists (fun (_, vs) -> int_of (List.hd vs) = id) st' then fail "tick %d kept deleted %d" t id)
          dels;
        (* an update of a missing key does nothing, and says so *)
        List.iter
          (fun (id, _) ->
            if old_v id = None && not (List.mem_assoc id (ev_of "put") || List.mem_assoc id (ev_of "add")) then begin
              if List.exists (fun (_, vs) -> int_of (List.hd vs) = id) st' then fail "tick %d: an update made %d" t id;
              if not (List.exists (fun (r, vs) -> r = "answer" && List.nth vs 1 = C.VStr "missing") out) then
                fail "tick %d: no missing answer for %d" t id
            end)
          (ev_of "set");
        (* an add of a taken key says so *)
        List.iter
          (fun (id, _) ->
            if old_v id <> None && not (List.exists (fun (r, vs) -> r = "answer" && List.nth vs 1 = C.VStr "exists") out) then
              fail "tick %d: no exists answer for %d" t id)
          (ev_of "add");
        (* the key holds whatever came: a tick that breaks it is one that two
           updates of a key with different values made; the server rolls those
           back, so do that here *)
        if C.key_check st' "item" [ 0 ] then state := st'
  done;
  print_endline "mutation: 3000 random ticks: untouched facts kept, deletes win, missing and taken keys answered";
  let rejects what text needle =
    match Elab.compile ~file:"bad.ol" text with
    | _ -> fail "%s compiles" what
    | exception Ast.Error (_, m) -> if not (has m needle) then fail "%s: unexpected message %s" what m
  in
  let base = "input ev(rid: int, id: int)\nstate item(id: int, v: int)\nkey item(id).\n" in
  (* no keep line: the relation is kept, by the rule [keep item.] stands for *)
  (let adds = base ^ "add item(id, 0) :- ev(_, id).\n" in
   let said = Elab.compile ~file:"kept.ol" ("input ev(rid: int, id: int)\nstate item(id: int, v: int)\nkeep item.\nkey item(id).\nadd item(id, 0) :- ev(_, id).\n") in
   let unsaid = Elab.compile ~file:"kept.ol" adds in
   if unsaid.Elab.prog <> said.Elab.prog then fail "a relation with no keep line is not compiled as one with keep";
   if not (List.exists (fun (u, l) -> (not u) && has l "item" && has l "keep (proved") unsaid.Elab.requirements) then
     fail "a relation with no keep line is not reported as kept";
   let rebuilt = Elab.compile ~file:"kept.ol" (adds ^ "rebuild item.\n") in
   if rebuilt.Elab.prog = said.Elab.prog then fail "rebuild item. keeps its facts";
   (* state no rule writes (its initial facts) stays, with a key or without; rules written by hand are all there is *)
   let nexts text = List.length (Elab.compile ~file:"kept.ol" text).Elab.prog.C.next_rules in
   if nexts "state cfg(k: int, v: int)\ninit cfg(1, 2).\n" <> 1 then fail "state with no rules is not kept";
   if nexts "state cfg(k: int, v: int)\nrebuild cfg.\ninit cfg(1, 2).\n" <> 0 then fail "rebuild cfg. keeps its facts";
   if nexts (base ^ "next item(id, 0) :- ev(_, id).\n") <> 1 then fail "a relation with next rules of its own is given another");
  rejects "keep twice" (base ^ "add item(id, 0) :- ev(_, id).\nkeep item.\nrebuild item.\n") "more than once";
  rejects "next rules beside them" (base ^ "add item(id, 0) :- ev(_, id).\nkeep item.\nnext item(id, 1) :- ev(_, id).\n")
    "cannot also have `next item` rules";
  rejects "change" (base ^ "change item(id, 0) :- ev(_, id).\nkeep item.\n") "change is now update";
  rejects "an update and a delete that may meet"
    (base ^ "update item(id, 1) :- ev(_, id).\ndelete item(id, _) :- ev(_, id).\nkeep item.\n")
    "an update and a delete of item could both apply to one key";
  rejects "prefer without both" (base ^ "add item(id, 0) :- ev(_, id).\nprefer delete item.\nkeep item.\n") "prefer is for";
  (* exclusive conditions need no policy; rebuild keeps nothing *)
  (match
     Elab.compile ~file:"ok.ol"
       (base ^ "input other(rid: int, id: int)\nupdate item(id, 1) :- ev(_, id), not other(_, id).\ndelete item(id, _) :- other(_, id).\nkeep item.\n")
   with
   | p -> if not (List.exists (fun l -> has l "no update and delete of item") p.Elab.keys_report) then fail "exclusive update/delete not reported"
   | exception Ast.Error (_, m) -> fail "exclusive update and delete: %s" m);
  (match Elab.compile ~file:"rb.ol" (base ^ "add item(id, 0) :- ev(_, id).\nrebuild item.\n") with
   | p -> (
       match C.tick 100 p.Elab.prog [ ("item", [ z 1; z 5 ]) ] [ ("ev", [ z 9; z 2 ]) ] with
       | Some (st', _) -> if st' <> [ ("item", [ z 2; z 0 ]) ] then fail "rebuild kept an untouched fact"
       | None -> fail "rebuild tick failed")
   | exception Ast.Error (_, m) -> fail "rebuild: %s" m);
  print_endline "mutation: no keep line keeps, and mixed next rules, change, unresolved update/delete and stray prefer are compile errors"
