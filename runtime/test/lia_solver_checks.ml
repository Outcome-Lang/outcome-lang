(* Tests for the untrusted LIA solver (Ol_lia_solver), the Rocq-verified
   certificate checker (Oc_core.lia_cert_ok), symbolic constructor disjointness
   (Props.cls_clash), and RFLia refutation certificate roundtrips. *)

module C = Oc_core

let fail fmt = Printf.ksprintf (fun m -> prerr_endline ("lia_solver_checks: " ^ m); exit 1) fmt
let require cond msg = if not cond then fail "%s" msg

let z = Z.of_int

let rec conv_cert = function
  | Ol_lia_solver.Farkas ws -> C.LCFarkas ws
  | Ol_lia_solver.Cut (ws, d, next) -> C.LCCut (ws, d, conv_cert next)
  | Ol_lia_solver.Split (v, b, l, r) -> C.LCSplit (v, b, conv_cert l, conv_cert r)

let check_unsat label nvars cs =
  let vars = List.init nvars (fun i -> C.TA (C.AV ("x" ^ string_of_int i))) in
  let polys =
    List.map (fun (ts, c) -> (List.map (fun (i, k) -> (List.nth vars i, k)) ts, c)) cs
  in
  match Ol_lia_solver.solve nvars cs with
  | Ol_lia_solver.Unsat cert ->
      let ccert = conv_cert cert in
      require (C.lia_cert_ok vars polys ccert) (label ^ ": Rocq lia_cert_ok rejected solver certificate!")
  | Ol_lia_solver.Sat -> fail "%s: solver claimed SAT on UNSAT instance" label
  | Ol_lia_solver.Unknown -> fail "%s: solver returned Unknown on UNSAT instance" label

let check_sat label nvars cs =
  match Ol_lia_solver.solve nvars cs with
  | Ol_lia_solver.Sat -> ()
  | Ol_lia_solver.Unsat _ -> fail "%s: solver claimed UNSAT on SAT instance" label
  | Ol_lia_solver.Unknown -> fail "%s: solver returned Unknown on SAT instance" label

let () =
  (* 1. Direct Farkas (simple bounds + multi-variable LP infeasibility) *)
  check_unsat "simple contradiction x >= 5 /\\ x <= 4" 1
    [ ([ (0, z 1) ], z (-5)); ([ (0, z (-1)) ], z 4) ];

  check_unsat "3-var LP infeasibility" 3
    [ ([ (0, z 1); (1, z 1) ], z (-10));      (* x + y >= 10 *)
      ([ (1, z (-1)); (2, z 1) ], z (-5));    (* z - y >= 5 *)
      ([ (0, z (-1)); (2, z (-1)) ], z 14) ]; (* x + z <= 14 -> contradiction: x+z >= 15 *)

  (* 2. Pure integer contradictions that rational Fourier-Motzkin CANNOT solve! *)
  check_unsat "parity 2x == 1" 1
    [ ([ (0, z 2) ], z (-1)); ([ (0, z (-2)) ], z 1) ];

  check_unsat "integer gap 2x + 2y == 5" 2
    [ ([ (0, z 2); (1, z 2) ], z (-5)); ([ (0, z (-2)); (1, z (-2)) ], z 5) ];

  check_unsat "gcd 3x + 6y == 2" 2
    [ ([ (0, z 3); (1, z 6) ], z (-2)); ([ (0, z (-3)); (1, z (-6)) ], z 2) ];

  check_unsat "diamond with no integer point (x+y>=1, x-y>=1, -x+y>=0, -x-y>=-1)" 2
    [ ([ (0, z 2); (1, z 2) ], z (-1));    (* x + y >= 1/2 *)
      ([ (0, z 2); (1, z (-2)) ], z (-1)); (* x - y >= 1/2 *)
      ([ (0, z (-2)); (1, z 2) ], z 0);    (* -x + y >= 0  -> impossible with x-y>=1/2 *)
      ([ (0, z (-2)); (1, z (-2)) ], z 3) ];

  (* Classic integer diamond: 2x+2y >= 1, 2x-2y <= 1, -2x+2y <= 1, 2x+2y <= 1 -> only (1/2, 0) *)
  check_unsat "2D integer-only empty polytope around (1/2, 0)" 2
    [ ([ (0, z 2); (1, z 2) ], z (-1));
      ([ (0, z (-2)); (1, z (-2)) ], z 1);
      ([ (0, z 2); (1, z (-2)) ], z (-1));
      ([ (0, z (-2)); (1, z 2) ], z 1) ];

  (* 3. 12-variable chain (fast Farkas, where raw FM would explode!) *)
  let chain =
    ([ (0, z 1) ], z (-1))
    :: List.init 11 (fun i -> ([ (i, z (-1)); (i + 1, z 1) ], z (-1)))
    @ [ ([ (11, z (-1)) ], z 10) ] (* x0 >= 1, x_{i+1} >= x_i + 1 => x11 >= 12, but x11 <= 10 *)
  in
  check_unsat "12-var chain" 12 chain;

  (* 4. Satisfiable integer systems *)
  check_sat "simple sat" 2
    [ ([ (0, z 1) ], z (-1)); ([ (1, z 1) ], z (-2)); ([ (0, z (-1)); (1, z (-1)) ], z 10) ];
  check_sat "2x + 2y == 6 is sat" 2
    [ ([ (0, z 2); (1, z 2) ], z (-6)); ([ (0, z (-2)); (1, z (-2)) ], z 6) ];

  (* 5. End-to-end OL compilation: integer parity + symbolic constructor disjointness *)
  let int_src = {|
input ev(rid: int, x: int, y: int)
output bad(rid: int)
always bad(_) => false.
bad(rid) :- ev(rid, x, y), 2 * x + 2 * y == 5.
|} in
  ignore (Elab.compile ~file:"parity.ol" int_src);

  let ctor_src = {|
enum shape = Circle(r: int) | Rect(w: int, h: int) | Empty.
input ev(rid: int, a: int, b: int)
output impossible(rid: int)
always impossible(_) => false.
impossible(rid) :- ev(rid, a, b), Circle(a) == Rect(a, b).
impossible(rid) :- ev(rid, a, _), some(a) == none<int>.
impossible(rid) :- ev(rid, a, b), ok<str>(a) == err<int>("boom").
|} in
  ignore (Elab.compile ~file:"ctor_disjoint.ol" ctor_src);

  (* 6. Refutation certificate roundtrip with RFLia *)
  let x = C.TA (C.AV "x") in
  let lits =
    [ C.LTrue (C.TBin (C.OLe, C.TC (C.VInt (z 1)), C.TBin (C.OMul, C.TC (C.VInt (z 2)), x)));
      C.LTrue (C.TBin (C.OLe, C.TBin (C.OMul, C.TC (C.VInt (z 2)), x), C.TC (C.VInt (z 1)))) ]
  in
  let ans, ev = Ol_proof_hints.collect (fun () -> C.refute 100 (fun _ -> Some C.TInt) lits []) in
  require (ans = None) "RFLia collect must refute 2x == 1";
  require (ev <> []) "RFLia collect must record non-empty evidence";
  let checked = Ol_proof_hints.check ev (fun () -> C.refute 0 (fun _ -> Some C.TInt) lits []) in
  require (checked = None) "RFLia check with fuel=0 must verify recorded certificate";

  print_endline "lia_solver_checks: Simplex+Farkas, Chvatal-Gomory cuts, B&B, constructor disjointness, and RFLia certificates all passed"
