(* The extracted zwords against its definition, the evaluation budget
   stopping runaway expressions, and the static bounds in a sandbox. *)
module Zz = Z (* Zarith's, before Oc_core's Z hides it *)
open Oc_core

let () =
  Random.init 11;
  (* zwords is proved equal to zwords_def (Bound.zwords_eq); this checks the
     extracted code agrees, around the word boundaries where it switches
     from one path to the other *)
  let check z =
    let got = zwords z and want = zwords_def z in
    if got <> want then failwith (Printf.sprintf "zwords %s gave %d, not %d" (Zz.to_string z) got want)
  in
  let edges = [ 0; 1; 2; 61; 62; 63; 64; 65; 127; 128; 129; 4095; 4096; 4097 ] in
  List.iter
    (fun k ->
      let p = Zz.shift_left Zz.one k in
      List.iter check [ p; Zz.pred p; Zz.succ p; Zz.neg p; Zz.neg (Zz.pred p) ])
    edges;
  check Zz.zero;
  for _ = 1 to 2_000 do
    let z = Zz.shift_left (Zz.of_int (Random.bits ())) (Random.int 3000) in
    check (if Random.bool () then z else Zz.neg z)
  done;
  print_endline "zwords: the extracted code agrees with zwords_def on 2000 integers and the word boundaries";
  (* fold chars(s) from 2 with (c, n) => n * n: about 2^|s| bits *)
  let square s =
    EFold (EUn (OChars, EConst (VStr s, TStr)), EConst (VInt (Zz.of_int 2), TInt), "c", "n",
           EBin (OMul, EVar "n", EVar "n"))
  in
  (* a small one finishes, within the budget, with the right answer *)
  (match Ol_budget.with_budget 1_000_000 (fun () -> eval [] (square "abcd")) with
   | Some (VInt z), left when Zz.equal z (Zz.pow (Zz.of_int 2) 16) && left < 1_000_000 -> ()
   | _ -> failwith "square \"abcd\" should be 2^16 within the budget");
  (* a 40-character one would need 2^40 bits: the budget stops it at once *)
  let t0 = Unix.gettimeofday () in
  (match Ol_budget.with_budget 10_000_000 (fun () -> eval [] (square (String.make 40 'x'))) with
   | _ -> failwith "a 2^40-bit integer should exceed the budget"
   | exception Ol_budget.Over -> ());
  let dt = Unix.gettimeofday () -. t0 in
  if dt > 1.0 then failwith (Printf.sprintf "giving up took %.2fs" dt);
  (* the budget from before is back, unlimited *)
  if Ol_budget.left () <> max_int then failwith "with_budget did not restore the budget";
  Printf.printf "budget: a 2^40-bit fold gives up in %.3fs under a budget of 10^7\n" dt

(* The static bounds (Bound.ebound): a sandbox refuses a fold that squares its
   accumulator, and accepts a tuple accumulator whose parts grow by amounts
   that depend on other parts (rows that show the best number so far). *)
let () =
  let base =
    "input request(rid: int, method: str, path: str)\n\
     output response(rid: int, status: int, ctype: str, body: str)\n\
     key response(rid).\n\
     answers request(rid) by response(rid).\n"
  in
  let compile body =
    Elab.sandbox := true;
    match Elab.compile (base ^ body) with
    | _ -> Elab.sandbox := false; None
    | exception Ast.Error (_, msg) -> Elab.sandbox := false; Some msg
  in
  (match compile "response(rid, 200, \"t\", show(fold chars(p) from 2 with (c, n) => n * n)) :- request(rid, _, p).\n" with
   | Some msg when String.length msg > 0 -> ()
   | _ -> failwith "a sandbox should refuse a fold that squares its accumulator");
  (match
     compile
       "fn walk(p: str) = fold chars(p) from (0, \"\") with (c, acc) =>\n\
       \  (if len(c) > acc.0 then len(c) else acc.0, \"<li>\" ++ show(acc.0) ++ c ++ \"</li>\" ++ acc.1).\n\
        response(rid, 200, \"t\", walk(p).1) :- request(rid, _, p).\n"
   with
   | None -> ()
   | Some msg -> failwith ("a sandbox should accept a tuple fold whose parts grow additively: " ^ msg));
  print_endline "bounds: a sandbox refuses a squaring fold and accepts a growing tuple fold"
