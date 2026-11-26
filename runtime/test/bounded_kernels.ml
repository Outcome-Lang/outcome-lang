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
  (* Extra iterations cost nothing after early exit, even with almost no fuel. *)
  let budget = 100 in
  let early n = eval_b ["n", int 1] (expression
    (Printf.sprintf "bounded_iter(%d, n, a, true, a + 1)" n)) budget in
  match early 1, early 64 with
  | ROk (v, b), ROk (w, c) when v = int 1 && w = v && b = c -> ()
  | _ -> failwith "early exit consumed the unused iteration budget"
