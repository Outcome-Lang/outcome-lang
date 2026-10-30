(* [limit r n.]: the state holds at most n facts of r. A tick that would
   hold more is rolled back like one that breaks a key, and a sandbox's
   tick bound (CostCheck.sandbox_tick) counts r's facts as at most n, so
   capping a relation lowers the bound. A limit on anything but a state
   relation is a compile error. *)

module ZZ = Z
open Oc_core
open Olc

let src cap =
  {|
input  request(rid: int, method: str, path: str)
output response(rid: int, status: int, ctype: str, body: str)
state  todo(id: int)
|}
  ^ cap
  ^ {|
response(rid, 200, "text/plain", "ok") :- request(rid, _, _).
next todo(rid) :- request(rid, "POST", _).
next todo(r) :- todo(r).
|}

let z n = VInt (Zint.z_of_int n)
let todo = Lexer.intern "todo"

let () =
  Server.quiet := true;
  let p = Elab.compile ~file:"limit.ol" (src "limit todo 2.\n") in
  if p.Elab.caps <> [ ("todo", 2) ] then failwith "limit todo 2 should be the program's cap";
  let run before m rid =
    let inputs = add_facts [ (Lexer.intern "tick", [ z rid ]);
                            (Lexer.intern "request", [ z rid; VStr m; VStr "/" ]) ] [] in
    match tick 100_000 p.Elab.prog before inputs with
    | Some (st', out) -> Server.violations p ~before inputs st' out
    | None -> failwith "out of fuel"
  in
  let broke errs = List.exists (fun e -> String.length e >= 12 && String.sub e 0 12 = "limit todo 2") errs in
  let s1 = add_facts [ (todo, [ z 1 ]) ] [] and s2 = add_facts [ (todo, [ z 1 ]); (todo, [ z 2 ]) ] [] in
  if broke (run s1 "POST" 2) then failwith "a second todo is within the limit";
  if not (broke (run s2 "POST" 3)) then failwith "a third todo is past the limit";
  if broke (run s2 "GET" 3) then failwith "a tick that adds nothing keeps the state within the limit";
  (* the bound: the cap, not the state's quota, counts todo's facts *)
  let bound (p : Elab.program) =
    let cp = cplan_of p.Elab.prog in
    let keys = List.sort_uniq compare (Server.state_keys p) @ input_keys and lims = Server.column_limits p in
    let caps = Server.caps_of p in
    if not (an_ok cp keys lims) then failwith "the program should be within what the bound covers";
    let n = Big_int_Z.big_int_of_int in
    let sg = sandbox_symbols cp keys lims caps (n 256) (n 16) (n (Server.state_quota p 10_000)) (n max_int) in
    if not (sandbox_ok cp keys lims caps sg) then failwith "the symbols should meet the constraints";
    if caps <> [] then begin
      if not (state_okb cp keys lims caps sg s2) then failwith "two todos are within the limit";
      if state_okb cp keys lims caps sg (add_facts [ (todo, [ z 3 ]) ] s2) then failwith "three todos are past the limit"
    end;
    sandbox_W cp keys lims sg
  in
  let capped = bound p and free = bound (Elab.compile ~file:"free.ol" (src "")) in
  if Big_int_Z.ge_big_int capped free then failwith "a cap should lower the tick bound";
  (* Exercise the extracted cost model on the exact path covered by
     CostCheck.sandbox_tick, including a cold start and carried ticks. *)
  let cp = cplan_of p.Elab.prog in
  let keys = List.sort_uniq compare (Server.state_keys p) @ input_keys in
  let lims = Server.column_limits p and caps = Server.caps_of p in
  let sg = sandbox_symbols cp keys lims caps (ZZ.of_int 256) (ZZ.of_int 16)
    (ZZ.of_int (Server.state_quota p 10_000)) (ZZ.of_int max_int) in
  let measured = ref 0 in
  let previous_ids = !Ol_budget.ids_on in
  Ol_budget.ids_on := false;
  let current = ref (ist_new 100_000 p.Elab.prog []) in
  for n = 1 to 50 do
    let rid = 1 + n mod 2 in
    let inputs = norm [ ("tick", [ z rid ]);
      ("request", [ z rid; VStr (if n mod 3 = 0 then "GET" else "POST"); VStr "/" ]) ] in
    if not (inputs_okb cp keys lims sg inputs && fast_path !current inputs) then
      failwith "the measured tick is outside the sandbox's fast path";
    let work = max (fast_path_c !current inputs) (ist_tick_c !current inputs) in
    if work < 0 || ZZ.gt (ZZ.of_int work) capped then failwith "tick cost exceeded its static bound";
    measured := max !measured work;
    match ist_tick !current inputs with
    | Some (((next, adds), _dels), _out) ->
        if not (commit_okb cp keys lims caps sg next.ist_db adds) then failwith "bounded commit";
        current := next
    | None -> failwith "bounded tick failed"
  done;
  Ol_budget.ids_on := previous_ids;
  Printf.printf "tick cost: 50 cold/carried ticks, maximum %d work units <= %s static bound\n"
    !measured (ZZ.to_string capped);
  let huge = string_of_int max_int in
  let p_huge = Elab.compile ("state a(n: int)\nstate b(n: int)\nlimit a " ^ huge ^
    ".\nlimit b " ^ huge ^ ".\nnext a(n) :- a(n).\nnext b(n) :- b(n).\n") in
  if Server.state_quota p_huge 10_000 <> 10_000 then failwith "state quota overflow";
  let p_long = Elab.compile
    "state payload(s: str)\nnext payload(s) :- payload(s).\nalways payload(s) => len(s) <= 1000000000.\n" in
  if Server.column_limits p_long <> [ (("payload", 0), 1000000001) ] then failwith "large column limit";
  List.iter
    (fun (decl, want) ->
      match Elab.compile ~file:"bad.ol" (src decl) with
      | _ -> failwith (decl ^ " should not compile")
      | exception Ast.Error (_, m) ->
          let has =
            let n = String.length want in
            let rec at i = i + n <= String.length m && (String.sub m i n = want || at (i + 1)) in
            at 0
          in
          if not has then failwith (decl ^ ": unexpected message " ^ m))
    [ ("limit request 2.\n", "only a state relation"); ("limit nothing 2.\n", "there is no relation");
      ("limit todo 999999999999999999999999999.\n", "too large") ];
  Printf.printf "limit: a tick past a limit is caught; a limit lowers the tick bound (%s to %s); a limit on anything but the state is a compile error\n"
    (Big_int_Z.string_of_big_int free) (Big_int_Z.string_of_big_int capped)
