open Oc_core

let forms = [
  "input num(rid: int, n: int)\nchecked num(n) => n > 0 && n < 100.";
  "input num(rid: int, n: int)\nchecked num(_, n) => n > 0 && n < 100.";
  "input num(rid: int, n: int) { checked n > 0. checked n < 100. }";
  "input num(rid: int, n: int) { checked always n > 0 && n < 100. }";
]
let body = "\nstate accepted(n: int) { key n. keep. }\nadd accepted(n) :- num(_, n)."
let z n = VInt (Zint.z_of_int n)
let () =
  List.iter (fun src ->
    let p = Elab.compile (src ^ body) in
    assert (p.Elab.keys <> []);
    List.iter (fun ns ->
      let inputs = List.map (fun n -> (Lexer.intern "num", [z 1; z n])) ns @ [(Lexer.intern "tick", [z 1])] in
      match tick 100000 p.Elab.prog p.Elab.init inputs with
      | None -> failwith "tick did not finish"
      | Some (st, out) ->
          let errors = Olc.Server.violations p ~before:p.Elab.init inputs st out in
          assert ((errors = []) = List.for_all (fun n -> n > 0 && n < 100) ns);
          List.iter (fun e -> assert (String.starts_with ~prefix:"checked input condition failed: num" e)) errors
    ) [[]; [1]; [99]; [1;99]; [0]; [-1]; [100]; [2;100]; [100;2]]
  ) forms;
  let reject src =
    match Elab.compile src with
    | _ -> failwith ("unexpectedly accepted: " ^ src)
    | exception Ast.Error _ -> () in
  List.iter reject [
    "input num(rid: int, n: int) { checked n + 1. }";
    "input num(rid: int, n: int)\nchecked num(missing) => missing > 0.";
    "input num(rid: int, n: int)\nchecked num(n,n) => n > 0.";
    "state num(n: int) { checked n > 0. }";
    "input num(rid: int, n: int)\nchecked always next num(_,n) => n > 0.";
    "input num(rid: int, n: int) { checked n > 0. }\noutput out(n:int)\nout(n) :- num(_,n).\nalways out(n) => n > 0."
  ];
  print_endline "checked input conditions: flat, selected columns, blocks, mixed batches, diagnostics, and no unproved assumptions"
