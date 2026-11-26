open Oc_core

let expression source =
  let p = Elab.compile ("input sample(n:int)\noutput probe(v:int)\nprobe(" ^
                        source ^ ") :- sample(n).") in
  List.hd (List.find (fun r -> r.head = "probe") (List.concat p.prog.strata)).head_args

let int i = VInt (Zint.z_of_int i)
let run source inputs =
  let e = expression source in
  List.iter (fun (n, answer) ->
    let env = ["n", int n] in
    if eval env e <> Some (int answer) then failwith source) inputs

let check_stack_code e =
  let gir = Option.get (cg_ce 1 Fun.id (cexp ["n"] e)) in
  let initial = { c_locals = [I64]; c_insts = []; c_data = [] } in
  match cexp0 proved_lib_st Big_int_Z.zero_big_int [] [YI, 0] gir initial with
  | Some ((YI, code), ctx) when local_code code && ctx.c_data = [] && ctx.c_insts = [] ->
      if List.length ctx.c_locals <= 1 then failwith "expected Wasm frame locals"
  | _ -> failwith "scalar scratch kernel emitted nonlocal Wasm instructions"

let check_histogram () =
  let source = {|stack bins[10] {
    for i in 8 {
      let k = (n + i * i) % 13 - 2.
      bins[k] = bins[k] * 2 + i + 1.
    }
    return bins[n % 13 - 2]. }|} in
  let cases = List.init 160 (fun n ->
    let bins = Array.make 10 0 in
    for i = 0 to 7 do
      let k = (n + i * i) mod 13 - 2 in
      if k >= 0 && k < 10 then bins.(k) <- bins.(k) * 2 + i + 1
    done;
    let k = n mod 13 - 2 in
    n, (if k >= 0 && k < 10 then bins.(k) else 0)) in
  run source cases;
  check_stack_code (expression source)

let check_dense_lookup capacity =
  let stores = List.init capacity (fun i -> Printf.sprintf "a[%d] = %d." i (i + 1)) in
  let source = Printf.sprintf "stack a[%d] { %s return a[n]. }" capacity (String.concat " " stores) in
  let cases = List.init (capacity + 2) (fun j ->
    let n = j - 1 in n, (if n >= 0 && n < capacity then n + 1 else 0)) in
  run source ((max_int, 0) :: (min_int, 0) :: cases);
  let rec branch_depth = function
    | ELet (_, a, b) -> max (branch_depth a) (branch_depth b)
    | EIf (_, a, b) -> 1 + max (branch_depth a) (branch_depth b)
    | _ -> 0 in
  let rec height n = if n <= 1 then 0 else 1 + height ((n + 1) / 2) in
  let code = expression source in
  if branch_depth code > 1 + height capacity then failwith "dense index did not halve its range";
  check_stack_code code

(* Opposite guards make two different response values compatible with a key.
   Dependency facts alone cannot prove this pair. The full pass must still
   succeed, and an overlapping pair must still fail. *)
let check_key_fallback () =
  let chain = List.fold_left (fun body i -> Printf.sprintf "let x%d = n in %s" i body)
    "n + 3" (List.init 8 Fun.id) in
  let pair guard =
    let p = (Elab.compile (Printf.sprintf
      "input sample(id:int,n:int)\noutput result(id:int,v:int)\nresult(id,%s) :- sample(id,n), n >= 0.\nresult(id,2) :- sample(id,n), %s."
      chain guard)).prog in
    let rs = List.filter (fun r -> r.head = "result") (List.concat p.strata) in
    match rs with
    | [a;b] -> p.decls, rs, a, b
    | _ -> failwith "expected two result rules" in
  let verify guard expected =
    let decls, rs, a, b = pair guard in
    let keys = ["sample", [0]] in
    if not (uses_deep_lets a || uses_deep_lets b) then failwith "missing dependency pass";
    if key_pair_pass true decls [] keys rs [0] a b = None then failwith "compact pass used a missing guard";
    let check () = key_pair0 decls [] keys rs [0] a b = None in
    if check () <> expected then failwith "incorrect output key";
    let recorded, evidence = Ol_proof_hints.collect check in
    if recorded <> expected || Ol_proof_hints.check evidence check <> expected then
      failwith "incorrect output key on evidence replay" in
  verify "n < 0" true;
  verify "n <= 0" false

let refused source =
  match expression source with
  | _ -> failwith ("accepted: " ^ source)
  | exception Ast.Error _ -> ()

let () =
  run "u8_at([0, 128, 255], n)" [-1,-1; 0,0; 1,128; 2,255; 3,-1; max_int,-1];
  run "u8_at(nil<int>, n)" [-1,-1; 0,-1];
  run "bounded_iter(4, 0, x, x >= n, x + 1)" [-2,0; 0,0; 2,2; 4,4; 6,4];
  run "bounded_iter(3, n + 1, n, false, n * 2)" [1,16];
  run "(bounded_iter(3, (i: 0, sum: n), a, a.i == 2, (i: a.i + 1, sum: a.sum + 3))).sum" [4,10];
  run {|let r = bounded_iter(4, (lo: 0, hi: 8), a, a.lo == a.hi,
          let m = (a.lo + a.hi) / 2 in
          if u8_at([3, 7, 7, 19, 33, 81, 128, 255], m) < n
          then (lo: m + 1, hi: a.hi) else (lo: a.lo, hi: m)) in r.lo|}
    [-1,0; 3,0; 7,1; 8,3; 127,6; 255,7; 256,8];
  List.iter refused ["u8_at([256], n)"; "u8_at([n], n)"; "u8_at([1], true)";
    "bounded_iter(65, 0, x, true, x)"; "bounded_iter(n, 0, x, true, x)";
    "bounded_iter(1, n, x, x, x)"; "bounded_iter(1, n, x, false, true)";
    "bounded_iter(64, n, x, false, bounded_iter(64, x, y, false, bounded_iter(2, y, z, false, z+1)))"];
  check_key_fallback ();
  check_histogram ();
  List.iter check_dense_lookup [8; 9; 17; 64];
  (* A write inside a nested expression is visible in its continuation.
     The outer expression resumes with the history it had on entry. *)
  run {|stack a[10] {
    a[n] = 3. let x = stack b[5] { a[n] = 7. b[n] = a[n]. return b[n]. }.
    a[n] = a[n] + x. return a[n]. }|} [-1,0; 0,10; 4,10; 5,3; 10,0];
  let sort = {|stack a[4] {
    a[0] = n. a[1] = 4. a[2] = -1. a[3] = 6.
    for pass in 3 { for j in 3 {
      let x = a[j]. let y = a[j + 1].
      a[j] = if x < y then x else y.
      a[j + 1] = if x < y then y else x.
    } }
    return a[1]. }|} in
  run sort [-7,-1; 2,2; 4,4; 9,4];
  check_stack_code (expression sort);
  run {|stack a[4] {
    for i in 3 { a[i + 1] = i + 4. let i = n. a[i] = 9. }
    return a[0] * 100 + a[2] * 10 + a[3]. }|} [0,956; 2,96; 4,56];
  run {|stack a[2] { a[0] = 7. a[n] = a[0] + 4. return a[0] * 100 + a[1]. }|}
    [-1,700; 0,1100; 1,711; 2,700; max_int,700];
  run {|stack a[2] {
    let i = 17. for i in 3 { let a0 = a[0]. a[0] = a0 + 1.
      if i == n return a[0]. } return i. }|} [0,1; 1,2; 2,3; 3,17];
  run {|stack a[1] { a[0] = n. let y = stack a[1] { a[0] = 3. return a[0]. }.
    return a[0] + y. }|} [5,8];
  run {|fold (stack a[2] { a[1] = n. return [a[1]]. }) from 0 with (v, t) => v + t|} [42,42];
  ignore (Elab.compile {|input p(n:int)
    output q(n:int) { always stack a[1] { a[0] = n. return a[0] == n. }. }
    q(n) :- p(n).|});
  List.iter refused [
    "stack a[0] { return 0. }"; "stack a[65] { return 0. }";
    "stack a[n] { return 0. }"; "stack a[2] { a[0] = 1. }";
    "stack a[1] { a[4] = true. return 0. }"; "stack a[1] { return a[true]. }";
    "stack a[1] { return a. }"; "stack a[1] { b[0] = 1. return 0. }";
    "stack a[10] { a[true] = 1. return 0. }";
    "stack a[10] { a[n] = true. return a[-1]. }";
    "stack a[1] { for k in n { a[0] = k. } return a[0]. }";
    "stack a[1] { for k in 1 { let hidden = 0. } return hidden. }";
    "stack a[64] { for i in 64 { for j in 64 { a[n] = j. } } return 0. }"];
  (* Extra iterations cost nothing after early exit, even with almost no fuel. *)
  let budget = 100 in
  let early n = eval_b ["n", int 1] (expression
    (Printf.sprintf "bounded_iter(%d, n, a, true, a + 1)" n)) budget in
  match early 1, early 64 with
  | ROk (v, b), ROk (w, c) when v = int 1 && w = v && b = c -> ()
  | _ -> failwith "early exit consumed the unused iteration budget"
