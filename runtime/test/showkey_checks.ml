(* The keyed-lookup pass (theories/ShowKey.v, applied by Elab): a scan
   filtered by [s == show(x)] becomes [x = parse_int(s), s == show(x)] and a
   lookup by key. Checks that the pass fires on the shapes it should (and
   only those), and that the rewritten program's ticks are the program's on
   strings that are and are not an integer's canonical form. The proof is
   ShowKey.key_checked_tick; this guards the wiring. *)

module C = Oc_core

let fail fmt = Printf.ksprintf (fun m -> print_endline ("showkey: " ^ m); exit 1) fmt
let vi n = C.VInt (Zint.z_of_int n)
let vs s = C.VStr s

let compile ~keyed src =
  Unix.putenv "OL_SHOWKEY" (if keyed then "1" else "0");
  let p = Elab.compile src in
  Unix.putenv "OL_SHOWKEY" "1";
  p

let rules (p : Elab.program) = List.concat p.Elab.prog.C.strata @ p.Elab.prog.C.next_rules

(* a rule whose body starts by binding from parse_int *)
let keyed_rule (r : C.rule) =
  List.exists (function C.LBind (_, C.EUn (C.OParseInt, C.EVar _)) -> true | _ -> false) r.C.body

let lookup = {|input ask(rid: int, s: str)
output hit(rid: int, id: int, name: str)
state item(id: int, name: str)
next item(i, n) :- item(i, n).
hit(rid, id, n) :- ask(rid, s), item(id, n), s == show(id).
|}

let flipped = {|input ask(rid: int, s: str)
output hit(rid: int, id: int, name: str)
state item(id: int, name: str)
next item(i, n) :- item(i, n).
hit(rid, id, n) :- ask(rid, s), item(id, n), show(id) == s.
|}

(* the key is not the atom's first column: left as written *)
let second = {|input ask(rid: int, s: str)
output hit(rid: int, id: int, name: str)
state item(name: str, id: int)
next item(n, i) :- item(n, i).
hit(rid, id, n) :- ask(rid, s), item(n, id), s == show(id).
|}

(* a rule that reads its own stratum: binding a value there is not allowed,
   so it is left as written *)
let recursive = {|input ask(rid: int, s: str)
output out(rid: int, s: str)
state edge(a: int, b: str)
next edge(a, b) :- edge(a, b).
view walk(rid: int, s: str)
walk(rid, s) :- ask(rid, s).
walk(rid, t) :- walk(rid, s), edge(x, t), s == show(x).
out(rid, s) :- walk(rid, s).
|}

let () =
  let items = C.add_facts (List.map (fun (i, n) -> ("item", [ vi i; vs n ])) [ (0, "zero"); (1, "one"); (7, "seven"); (10, "ten"); (-5, "minus five"); (123456789, "big") ]) [] in
  let asks = [ "0"; "1"; "7"; "10"; "-5"; "123456789"; "01"; "-0"; "+1"; ""; " 1"; "1 "; "1x"; "x"; "-"; "007"; "2"; "--5"; "1.0" ] in
  List.iter
    (fun (name, src) ->
      let k = compile ~keyed:true src and o = compile ~keyed:false src in
      if not (List.exists keyed_rule (rules k)) then fail "%s: the pass did not fire" name;
      if List.exists keyed_rule (rules o) then fail "%s: OL_SHOWKEY=0 still rewrites" name;
      if not (C.wf_prog k.Elab.prog) then fail "%s: the rewritten program is not well-formed" name;
      (* each rewritten rule keeps its source position *)
      List.iter (fun r -> if not (List.exists (fun (r', _) -> r' == r) k.Elab.rules_at) then fail "%s: a rule lost its position" name) (rules k);
      List.iteri
        (fun i s ->
          let ins = C.add_facts [ ("ask", [ vi (100 + i); vs s ]) ] [] in
          match C.tick 1000 k.Elab.prog items ins, C.tick 1000 o.Elab.prog items ins with
          | Some (s1, o1), Some (s2, o2) ->
              if not (C.db_eqb s1 s2 && C.db_eqb o1 o2) then fail "%s: ticks differ on %S" name s;
              let want = List.mem s [ "0"; "1"; "7"; "10"; "-5"; "123456789" ] in
              if (o1 <> []) <> want then fail "%s: %S %s" name s (if want then "found nothing" else "matched")
          | _ -> fail "%s: a tick failed on %S" name s)
        asks;
      (* all of them in one tick *)
      let ins = C.add_facts (List.mapi (fun i s -> ("ask", [ vi (200 + i); vs s ])) asks) [] in
      (match C.tick 1000 k.Elab.prog items ins, C.tick 1000 o.Elab.prog items ins with
       | Some (s1, o1), Some (s2, o2) when C.db_eqb s1 s2 && C.db_eqb o1 o2 && List.length o1 = 6 -> ()
       | _ -> fail "%s: the batch tick differs" name))
    [ ("lookup", lookup); ("flipped", flipped) ];
  List.iter
    (fun (name, src) ->
      let k = compile ~keyed:true src in
      if List.exists keyed_rule (rules k) then fail "%s: the pass fired where it must not" name)
    [ ("second column", second); ("recursive", recursive) ];
  (* a program the pass does not change is handed on as it is *)
  let plain = compile ~keyed:true second and plain0 = compile ~keyed:false second in
  if plain.Elab.prog <> plain0.Elab.prog then fail "an unchanged program differs";
  print_endline "showkey: keyed lookups agree with scans"
